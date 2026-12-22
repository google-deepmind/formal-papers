module

public import PaperLib.MeasureTheory.OptimalTransport.DiscreteCoupling
public import PaperLib.Probability.Control.MeanFieldControl.LionsCalculus
public import PaperLib.Probability.Control.MeanFieldControl.RichSampling
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import Mathlib.Analysis.Convex.Birkhoff
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.MeasureTheory.Measure.AtomlessStandardBorel.Transport
import TauCeti.MeasureTheory.Measure.Typeclasses.NoAtoms
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.FiniteSupport

/-!
# Hilbert-Space Lifting of the 2-Wasserstein Space and Empirical Measures

This module develops the Hilbert-space lifting correspondence between square-integrable random
variables `Lp E 2 P` and the 2-Wasserstein space `TauCeti.WassersteinSpace 2 E`
($\mathcal{P}_2(E)$), including the canonical unit-volume Euclidean ball probability space,
surjectivity and optimal coupling attainment of `PaperLib.ProbabilityTheory.wassersteinLawOfLp`,
the lifted Moreau / JKO infimum identity, empirical measures in $\mathcal{P}_2(E)$ with the
Birkhoff permutation formula for $W_2^2$, the finite-dimensional Lions gradient formula, and the
two-way equivalence between displacement convexity via `PaperLib.ProbabilityTheory.wassersteinLift`
and convexity of all empirical lifts:

1. **Canonical Unit-Volume Ball Probability Space (`MeasureTheory.unitVolumeBallMeasure`)**:
   for $d > 0$, `unitVolumeBallRadius d` gives the radius $r_d > 0$ of the closed origin ball
   `unitVolumeBall d` in $\mathbb{R}^d$ (`EuclideanSpace ℝ (Fin d)`) of unit Lebesgue volume,
   inducing an atomless (`NullSingletonClass`) Borel probability measure `unitVolumeBallMeasure d`
   with radial pushforward $b \mapsto (\lVert b \rVert / r_d)^d$ to $\mathrm{Unif}([0, 1])$ and
   `PaperLib.ProbabilityTheory.IsRichSubSigmaAlgebra` richness for all target dimensions.
2. **Surjectivity and Optimal Coupling Attainment on `Lp E 2 P`**:
   whenever $P$ admits a measurable pushforward to $\mathrm{Unif}([0, 1])$ (in particular under
   `IsRichSubSigmaAlgebra P 𝒢 1` or on `unitVolumeBallMeasure d`), every $\mu \in \mathcal{P}_2(E)$
   on a second-countable standard Borel normed space $E$ is realized as `wassersteinLawOfLp P X`
   (`surjective_wassersteinLawOfLp`), and on Polish normed spaces $E$ every pair
   $\mu, \nu \in \mathcal{P}_2(E)$ admits coupled lifts $X, Y \in L^2(P; E)$ attaining
   $W_2(\mu, \nu)^2 = \lVert X - Y \rVert_{L^2(P)}^2$ (`exists_lp_eq_law_dist_sq`,
   `wassersteinDist_sq_eq_iInf_norm_sq`).
3. **Lifted Moreau / JKO Infimum Equality (`iInf_lifted_moreau_eq`)**:
   for any fixed $X \in L^2(P; E)$ with law $m_0 = \mathcal{L}(X)$, $c > 0$, and continuous
   $G : \mathcal{P}_2(E) \to \mathbb{R}$ on an atomless standard Borel probability space,
   $\inf_m (c \, W_2(m_0, m)^2 + G(m)) =
   \inf_Y (c \, \lVert X - Y \rVert_{L^2}^2 + G(\mathcal{L}(Y)))$, proved via simple-function
   quantization, finite-support $W_2$ approximation, discrete optimal transport, and Sierpiński
   measurable set splitting.
4. **Empirical Measures, Birkhoff Isometry, Lions Gradient, and Displacement Convexity**:
   `empiricalMeasureP2 hn x` embeds $\frac{1}{n} \sum_{j=1}^n \delta_{x_j}$ into
   `TauCeti.WassersteinSpace 2 E`; Birkhoff's theorem yields
   $W_2(m_{\mathbf{x}}^n, m_{\mathbf{y}}^n)^2 =
   \min_{\sigma \in S_n} \frac{1}{n} \sum_j d(x_j, y_{\sigma(j)})^2$
   (`wassersteinDist_sq_empiricalMeasureP2_eq_min_perm`); piecewise-constant $L^2$ embeddings give
   $D_{x_j} F_n(\mathbf{x}) = \frac{1}{n} D_\mu F(m_{\mathbf{x}}^n, x_j)$
   (`hasFDerivAt_empiricalLift`) and empirical convexity
   (`convexOn_empiricalLift_of_isDisplacementConvex`); and joint quantization on $E \times E$
   proves `isDisplacementConvex_of_forall_convexOn_empiricalLift`.
5. **Non-Vacuity and Counterexample Witnesses**:
   an explicit `Fin 2` permutation witness (`exists_finTwo_empiricalMeasureP2_perm_witness`) and an
   explicit counterexample (`not_exists_bijOn_comp_eq_of_map_eq`,
   `not_exists_equiv_comp_eq_of_map_eq`) refuting bijection factorization between equal-law random
   variables.

## Main declarations

- `MeasureTheory.unitVolumeBallRadius`, `MeasureTheory.unitVolumeBall`,
  `MeasureTheory.unitVolumeBallMeasure`, `MeasureTheory.volume_unitVolumeBall`,
  `MeasureTheory.isProbabilityMeasure_unitVolumeBallMeasure`,
  `MeasureTheory.nullSingletonClass_unitVolumeBallMeasure`,
  `MeasureTheory.exists_measurable_map_unitVolumeBallMeasure_eq_volume_Icc`,
  `MeasureTheory.isRichSubSigmaAlgebra_unitVolumeBallMeasure`.
- `MeasureTheory.surjective_wassersteinLawOfLp`, `MeasureTheory.exists_lp_eq_law_dist_sq`,
  `MeasureTheory.surjective_wassersteinLawOfLp_of_isRich`,
  `MeasureTheory.wassersteinDist_sq_eq_iInf_norm_sq`, `MeasureTheory.iInf_lifted_moreau_eq`.
- `MeasureTheory.empiricalMeasureP2`, `MeasureTheory.empiricalMeasureP2_toMeasure`,
  `MeasureTheory.exists_perm_wassersteinDist_sq_empiricalMeasureP2_eq`,
  `MeasureTheory.wassersteinDist_sq_empiricalMeasureP2_eq_min_perm`,
  `MeasureTheory.hasFDerivAt_empiricalLift`,
  `MeasureTheory.convexOn_empiricalLift_of_isDisplacementConvex`,
  `MeasureTheory.isDisplacementConvex_of_forall_convexOn_empiricalLift`.
- `MeasureTheory.exists_finTwo_empiricalMeasureP2_perm_witness`,
  `MeasureTheory.not_exists_bijOn_comp_eq_of_map_eq`,
  `MeasureTheory.not_exists_equiv_comp_eq_of_map_eq`.

## References

* P. Jameson Graber, *Remarks on potential mean field games*, arXiv:2405.15921 (2024) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Function PaperLib.ProbabilityTheory ProbabilityTheory Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace MeasureTheory

/-! ### 1. Canonical unit-volume ball probability space -/

section UnitVolumeBall

/-- Radius $r_d = \Gamma(d/2 + 1)^{1/d} / \sqrt{\pi}$ of the closed Euclidean ball around $0$ in
$\mathbb{R}^d$ having unit Lebesgue volume for $d > 0$. -/
def unitVolumeBallRadius (d : ℕ) : ℝ :=
  Real.Gamma ((d : ℝ) / 2 + 1) ^ ((d : ℝ)⁻¹) / √Real.pi

/-- Definitional equation for `MeasureTheory.unitVolumeBallRadius`. -/
theorem unitVolumeBallRadius_def (d : ℕ) :
    unitVolumeBallRadius d = Real.Gamma ((d : ℝ) / 2 + 1) ^ ((d : ℝ)⁻¹) / √Real.pi := rfl

/-- For every $d \in \mathbb{N}$, `MeasureTheory.unitVolumeBallRadius d` is strictly positive. -/
theorem unitVolumeBallRadius_pos (d : ℕ) : 0 < unitVolumeBallRadius d := by
  rw [unitVolumeBallRadius_def]
  exact div_pos (Real.rpow_pos_of_pos (Real.Gamma_pos_of_pos (by positivity)) _)
    (Real.sqrt_pos.2 Real.pi_pos)

/-- The closed origin ball in `EuclideanSpace ℝ (Fin d)` of radius `unitVolumeBallRadius d`. -/
def unitVolumeBall (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  Metric.closedBall 0 (unitVolumeBallRadius d)

/-- Definitional equation for `MeasureTheory.unitVolumeBall`. -/
theorem unitVolumeBall_def (d : ℕ) :
    unitVolumeBall d = Metric.closedBall 0 (unitVolumeBallRadius d) := rfl

/-- `MeasureTheory.unitVolumeBall d` is a Borel measurable set. -/
theorem measurableSet_unitVolumeBall (d : ℕ) : MeasurableSet (unitVolumeBall d) :=
  measurableSet_closedBall

/-- Lebesgue measure restricted to `MeasureTheory.unitVolumeBall d`. -/
def unitVolumeBallMeasure (d : ℕ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  volume.restrict (unitVolumeBall d)

/-- Definitional equation for `MeasureTheory.unitVolumeBallMeasure`. -/
theorem unitVolumeBallMeasure_def (d : ℕ) :
    unitVolumeBallMeasure d = volume.restrict (unitVolumeBall d) := rfl

/-- For $d > 0$, the closed ball `MeasureTheory.unitVolumeBall d` has Lebesgue volume $1$. -/
theorem volume_unitVolumeBall {d : ℕ} (hd : 0 < d) : volume (unitVolumeBall d) = 1 := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.1 hd
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hd.ne'
  have hr_pos : 0 < unitVolumeBallRadius d := unitVolumeBallRadius_pos d
  have hgam_pos : 0 < Real.Gamma ((d : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hpi_pos : 0 < √Real.pi ^ d := pow_pos (Real.sqrt_pos.2 Real.pi_pos) d
  rw [unitVolumeBall_def, EuclideanSpace.volume_closedBall, Fintype.card_fin,
    ← ENNReal.ofReal_pow hr_pos.le, ← ENNReal.ofReal_mul (pow_nonneg hr_pos.le d)]
  have hpow : unitVolumeBallRadius d ^ d = Real.Gamma ((d : ℝ) / 2 + 1) / √Real.pi ^ d := by
    rw [unitVolumeBallRadius_def, div_pow, ← Real.rpow_natCast,
      ← Real.rpow_mul hgam_pos.le, inv_mul_cancel₀ hd_ne, Real.rpow_one]
  rw [hpow, div_mul_div_comm, mul_comm (Real.Gamma _),
    div_self (mul_ne_zero hpi_pos.ne' hgam_pos.ne'), ENNReal.ofReal_one]

/-- For $d > 0$, `MeasureTheory.unitVolumeBallMeasure d` is a probability measure. -/
theorem isProbabilityMeasure_unitVolumeBallMeasure {d : ℕ} (hd : 0 < d) :
    IsProbabilityMeasure (unitVolumeBallMeasure d) :=
  ⟨by rw [unitVolumeBallMeasure_def, Measure.restrict_apply_univ, volume_unitVolumeBall hd]⟩

/-- For $d > 0$, `MeasureTheory.unitVolumeBallMeasure d` has no atoms (`NullSingletonClass`). -/
theorem nullSingletonClass_unitVolumeBallMeasure {d : ℕ} (hd : 0 < d) :
    NullSingletonClass (unitVolumeBallMeasure d) := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.1 hd
  rw [unitVolumeBallMeasure_def]
  infer_instance

/-- For $d > 0$, the radial map $\Gamma(b) = (\lVert b \rVert / r_d)^d$ pushes
`MeasureTheory.unitVolumeBallMeasure d` forward to `volume.restrict (Icc 0 1)`. -/
theorem exists_measurable_map_unitVolumeBallMeasure_eq_volume_Icc {d : ℕ} (hd : 0 < d) :
    ∃ Γ : EuclideanSpace ℝ (Fin d) → ℝ,
      Measurable Γ ∧ (unitVolumeBallMeasure d).map Γ = volume.restrict (Icc (0 : ℝ) 1) := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.1 hd
  let _ : IsProbabilityMeasure (unitVolumeBallMeasure d) :=
    isProbabilityMeasure_unitVolumeBallMeasure hd
  set r := unitVolumeBallRadius d
  have hr_pos : 0 < r := unitVolumeBallRadius_pos d
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.2 hd
  let Γ : EuclideanSpace ℝ (Fin d) → ℝ := fun b ↦ (‖b‖ / r) ^ d
  have hΓ_meas : Measurable Γ := ((continuous_norm.div_const r).pow d).measurable
  refine ⟨Γ, hΓ_meas, ?_⟩
  have hvol_ball : ∀ s : ℝ, 0 ≤ s →
      volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (s * r)) =
        ENNReal.ofReal (s ^ d) := fun s hs ↦ by
    have h1 := volume_unitVolumeBall hd
    rw [unitVolumeBall_def, EuclideanSpace.volume_closedBall, Fintype.card_fin] at h1
    rw [EuclideanSpace.volume_closedBall, Fintype.card_fin,
      ENNReal.ofReal_mul hs, mul_pow, mul_assoc, h1, mul_one, ENNReal.ofReal_pow hs]
  refine Measure.ext_of_Iic ((unitVolumeBallMeasure d).map Γ) (volume.restrict (Icc (0 : ℝ) 1))
    fun t ↦ ?_
  rw [Measure.map_apply hΓ_meas measurableSet_Iic, unitVolumeBallMeasure_def,
    Measure.restrict_apply (hΓ_meas measurableSet_Iic), Measure.restrict_apply measurableSet_Iic]
  rcases lt_or_ge t 0 with ht | ht
  · have hemp1 : Γ ⁻¹' Iic t ∩ unitVolumeBall d = ∅ := by
      ext b
      simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_and]
      intro hle _
      linarith [pow_nonneg (div_nonneg (norm_nonneg b) hr_pos.le) d]
    have hemp2 : Iic t ∩ Icc (0 : ℝ) 1 = ∅ := by
      ext x
      simp only [mem_inter_iff, mem_Iic, mem_Icc, mem_empty_iff_false, iff_false, not_and]
      intro hx1 hx2 _; linarith
    rw [hemp1, hemp2, measure_empty, measure_empty]
  · rcases le_or_gt t 1 with ht1 | ht1
    · set s := t ^ ((d : ℝ)⁻¹)
      have hs_nonneg : 0 ≤ s := Real.rpow_nonneg ht _
      have hs_pow : s ^ d = t := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul ht, inv_mul_cancel₀ hd_pos.ne', Real.rpow_one]
      have hs_le_one : s ≤ 1 :=
        (Real.rpow_le_rpow ht ht1 (inv_nonneg.2 hd_pos.le)).trans_eq (Real.one_rpow _)
      have hset1 : Γ ⁻¹' Iic t ∩ unitVolumeBall d =
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (s * r) := by
        ext b
        simp only [mem_inter_iff, mem_preimage, mem_Iic, unitVolumeBall_def,
          Metric.mem_closedBall, dist_zero_right, Γ]
        have hq_nn : 0 ≤ ‖b‖ / r := div_nonneg (norm_nonneg b) hr_pos.le
        rw [← hs_pow, pow_le_pow_iff_left₀ hq_nn hs_nonneg hd.ne', div_le_iff₀ hr_pos]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h.trans (by nlinarith [hr_pos])⟩⟩
      have hset2 : Iic t ∩ Icc (0 : ℝ) 1 = Icc 0 t := by
        ext x; simp only [mem_inter_iff, mem_Iic, mem_Icc]
        exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans ht1⟩⟩
      rw [hset1, hset2, hvol_ball s hs_nonneg, hs_pow, Real.volume_Icc, sub_zero]
    · have hset1 : Γ ⁻¹' Iic t ∩ unitVolumeBall d = unitVolumeBall d := by
        refine inter_eq_right.2 fun b hb ↦ ?_
        rw [unitVolumeBall_def, Metric.mem_closedBall, dist_zero_right] at hb
        simp only [mem_preimage, mem_Iic, Γ]
        exact (pow_le_one₀ (div_nonneg (norm_nonneg b) hr_pos.le)
          ((div_le_one hr_pos).2 hb)).trans ht1.le
      have hset2 : Iic t ∩ Icc (0 : ℝ) 1 = Icc 0 1 :=
        inter_eq_right.2 fun x hx ↦ hx.2.trans ht1.le
      rw [hset1, hset2, volume_unitVolumeBall hd, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]

/-- For $d > 0$, `MeasureTheory.unitVolumeBallMeasure d` with its Borel $\sigma$-algebra is
$d'$-rich (`PaperLib.ProbabilityTheory.IsRichSubSigmaAlgebra`) for every target dimension
$d' \in \mathbb{N}$. -/
theorem isRichSubSigmaAlgebra_unitVolumeBallMeasure {d : ℕ} (hd : 0 < d) (d' : ℕ) :
    IsRichSubSigmaAlgebra (unitVolumeBallMeasure d) inferInstance d' := by
  let _ : IsProbabilityMeasure (unitVolumeBallMeasure d) :=
    isProbabilityMeasure_unitVolumeBallMeasure hd
  obtain ⟨Γ, hΓ_meas, hΓ_law⟩ := exists_measurable_map_unitVolumeBallMeasure_eq_volume_Icc hd
  refine ⟨le_rfl, fun μ ↦ ?_⟩
  obtain ⟨ξ, hξ_meas, hξ_mem, hξ_law⟩ := (isRichSubSigmaAlgebra_volume_Icc d').exists_law μ
  have hcomp_law :
      (unitVolumeBallMeasure d).map (ξ ∘ Γ) =
        ((μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d'))) :
          Measure (EuclideanSpace ℝ (Fin d'))) := by
    rw [← Measure.map_map hξ_meas hΓ_meas, hΓ_law, hξ_law]
  have hmem_Icc : MemLp ξ 2 ((unitVolumeBallMeasure d).map Γ) := by rwa [hΓ_law]
  exact ⟨ξ ∘ Γ, hξ_meas.comp hΓ_meas, hmem_Icc.comp_of_map hΓ_meas.aemeasurable, hcomp_law⟩

end UnitVolumeBall

/-! ### 2. Surjectivity and optimal coupling attainment on `Lp E 2 P` -/

section SurjectivityAndAttainment

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [MeasurableSpace E]
  [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
private lemma norm_lp_two_sq_eq_integral {P : Measure Ω} (Z : Lp E 2 P) :
    ‖Z‖ ^ 2 = ∫ ω, ‖Z ω‖ ^ 2 ∂P := by
  rw [Lp.norm_def]
  have h0 : (eLpNorm Z 2 P) ^ (2 : ℝ≥0∞).toReal =
      ∫⁻ ω, ‖Z ω‖ₑ ^ (2 : ℝ≥0∞).toReal ∂P := by
    rw [← eLpNorm_eNorm Z (Lp.aestronglyMeasurable Z)]
    exact TauCeti.eLpNorm_rpow_eq_lintegral two_ne_zero ENNReal.ofNat_ne_top
      (Lp.aestronglyMeasurable Z).eNorm
  have h1 : ∫⁻ ω, ‖Z ω‖ₑ ^ (2 : ℝ≥0∞).toReal ∂P =
      ENNReal.ofReal (∫ ω, ‖Z ω‖ ^ 2 ∂P) := by
    rw [ofReal_integral_eq_lintegral_ofReal
      ((Lp.memLp Z).integrable_norm_pow two_ne_zero) (ae_of_all _ fun _ ↦ sq_nonneg _)]
    exact lintegral_congr_ae (.of_forall fun ω ↦ by simp [ENNReal.ofReal_pow (norm_nonneg _)])
  rw [h1] at h0
  have hreal := congrArg ENNReal.toReal h0
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two, ENNReal.toReal_pow] at hreal
  rw [hreal, ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)]

private lemma dist_wassersteinLawOfLp_le [SecondCountableTopology E] [StandardBorelSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] (X Y : Lp E 2 P) :
    dist (wassersteinLawOfLp P X) (wassersteinLawOfLp P Y) ≤ ‖X - Y‖ := by
  rw [TauCeti.WassersteinSpace.dist_def, Lp.norm_def]
  have hle :
      TauCeti.wassersteinEDist 2
          ((wassersteinLawOfLp P X : ProbabilityMeasure E) : Measure E)
          ((wassersteinLawOfLp P Y : ProbabilityMeasure E) : Measure E) ≤
        eLpNorm (X - Y) 2 P := by
    rw [wassersteinLawOfLp_toMeasure, wassersteinLawOfLp_toMeasure]
    refine (TauCeti.wassersteinEDist_map_le_eLpNorm (p := 2) P.isCoupling_diagonalCoupling
      (Lp.aestronglyMeasurable X) (Lp.aestronglyMeasurable Y)).trans_eq ?_
    have hmeas :
        AEStronglyMeasurable (fun q : Ω × Ω ↦ edist (X q.1) (Y q.2)) P.diagonalCoupling :=
      continuous_edist.comp_aestronglyMeasurable₂
        ((Lp.aestronglyMeasurable X).comp_quasiMeasurePreserving
          P.isCoupling_diagonalCoupling.measurePreserving_fst.quasiMeasurePreserving)
        ((Lp.aestronglyMeasurable Y).comp_quasiMeasurePreserving
          P.isCoupling_diagonalCoupling.measurePreserving_snd.quasiMeasurePreserving)
    rw [← eLpNorm_comp_measurePreserving hmeas P.measurePreserving_diagonal]
    refine eLpNorm_congr_eNorm_ae
      (continuous_edist.comp_aestronglyMeasurable₂
        (Lp.aestronglyMeasurable X) (Lp.aestronglyMeasurable Y))
      (Lp.aestronglyMeasurable (X - Y)) ((Lp.coeFn_sub X Y).mono fun ω hω ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [eNorm_eq_self, eDist_eq_eNorm_sub, hω, Pi.sub_apply]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top (X - Y)) hle

/-- **Surjectivity of the Hilbert lift**: if $(Ω, P)$ admits a measurable uniform $[0, 1]$ random
variable $\Gamma$, then `wassersteinLawOfLp P : Lp E 2 P → TauCeti.WassersteinSpace 2 E` is
surjective for every second-countable standard Borel normed space $E$. -/
theorem surjective_wassersteinLawOfLp [SecondCountableTopology E] [StandardBorelSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (hU : ∃ Γ : Ω → ℝ, Measurable Γ ∧ P.map Γ = volume.restrict (Icc (0 : ℝ) 1)) :
    Function.Surjective (wassersteinLawOfLp (E := E) P) := by
  intro μ
  have : Nonempty E := ⟨0⟩
  obtain ⟨Γ, hΓ_meas, hΓ_law⟩ := hU
  obtain ⟨ξ, hξ_meas, hξ_law⟩ :=
    exists_measurable_map_volume_Icc_eq (((μ : ProbabilityMeasure E) : Measure E))
  have hmap : P.map (ξ ∘ Γ) = ((μ : ProbabilityMeasure E) : Measure E) := by
    rw [← Measure.map_map hξ_meas hΓ_meas, hΓ_law, hξ_law]
  have hmem : MemLp (ξ ∘ Γ) 2 P :=
    TauCeti.memLp_of_hasFiniteMoment_map (hξ_meas.comp hΓ_meas).aemeasurable
      (hmap.symm ▸ μ.hasFiniteMoment)
  refine ⟨hmem.toLp (ξ ∘ Γ), ?_⟩
  rw [wassersteinLawOfLp_toLp]
  exact TauCeti.WassersteinSpace.ext <| ProbabilityMeasure.toMeasure_injective <| by
    simpa [wassersteinLaw_toMeasure] using hmap

/-- **Surjectivity of the Hilbert lift on a $1$-rich probability space**: if $(Ω, P)$ carries a
$1$-rich sub-$\sigma$-algebra, then `wassersteinLawOfLp P` is surjective onto
`TauCeti.WassersteinSpace 2 E`. -/
theorem surjective_wassersteinLawOfLp_of_isRich {Ω' : Type*} {mΩ' : MeasurableSpace Ω'}
    [SecondCountableTopology E] [StandardBorelSpace E]
    (P : @Measure Ω' mΩ') [@IsProbabilityMeasure Ω' mΩ' P] (𝒢 : MeasurableSpace Ω')
    (hR : @IsRichSubSigmaAlgebra Ω' mΩ' P 𝒢 1) :
    Function.Surjective (@wassersteinLawOfLp Ω' E mΩ' _ _ _ P _) := by
  obtain ⟨Γ, hΓ_meas, hΓ_law⟩ := hR.exists_uniform_Icc Nat.one_pos
  exact @surjective_wassersteinLawOfLp Ω' E mΩ' _ _ _ _ _ P _
    ⟨Γ, hΓ_meas.mono hR.le le_rfl, hΓ_law⟩

/-- **Optimal coupling attainment in `Lp E 2 P`**: on a Polish normed space $E$, if $(Ω, P)$ admits
a measurable uniform $[0, 1]$ random variable, then for all $\mu, \nu \in \mathcal{P}_2(E)$ there
exist $X, Y \in L^2(P; E)$ with laws $\mu$ and $\nu$ attaining
$W_2(\mu, \nu)^2 = \lVert X - Y \rVert_{L^2(P)}^2$. -/
theorem exists_lp_eq_law_dist_sq [PolishSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (hU : ∃ Γ : Ω → ℝ, Measurable Γ ∧ P.map Γ = volume.restrict (Icc (0 : ℝ) 1))
    (μ ν : TauCeti.WassersteinSpace 2 E) :
    ∃ X Y : Lp E 2 P,
      wassersteinLawOfLp P X = μ ∧
      wassersteinLawOfLp P Y = ν ∧
      dist μ ν ^ 2 = ‖X - Y‖ ^ 2 := by
  have : Nonempty (E × E) := ⟨(0, 0)⟩
  obtain ⟨Γ, hΓ_meas, hΓ_law⟩ := hU
  let μM : Measure E := ((μ : ProbabilityMeasure E) : Measure E)
  let νM : Measure E := ((ν : ProbabilityMeasure E) : Measure E)
  obtain ⟨π, hπ_opt⟩ := TauCeti.exists_isOptimalCoupling_edist_rpow μM νM 2
  have hπ_coup : TauCeti.IsCoupling π μM νM := hπ_opt.toIsCoupling
  let _ : IsProbabilityMeasure π := hπ_coup.isProbabilityMeasure
  obtain ⟨Φ, hΦ_meas, hΦ_law⟩ := exists_measurable_map_volume_Icc_eq π
  let Z : Ω → E × E := Φ ∘ Γ
  have hZ_meas : Measurable Z := hΦ_meas.comp hΓ_meas
  have hZ_law : P.map Z = π := by rw [← Measure.map_map hΦ_meas hΓ_meas, hΓ_law, hΦ_law]
  let Xfn : Ω → E := fun ω ↦ (Z ω).1
  let Yfn : Ω → E := fun ω ↦ (Z ω).2
  have hX_meas : Measurable Xfn := measurable_fst.comp hZ_meas
  have hY_meas : Measurable Yfn := measurable_snd.comp hZ_meas
  have hX_map : P.map Xfn = μM := by
    change P.map (Prod.fst ∘ Z) = μM
    rw [← Measure.map_map measurable_fst hZ_meas, hZ_law]
    exact hπ_coup.fst_eq
  have hY_map : P.map Yfn = νM := by
    change P.map (Prod.snd ∘ Z) = νM
    rw [← Measure.map_map measurable_snd hZ_meas, hZ_law]
    exact hπ_coup.snd_eq
  have hX_mem : MemLp Xfn 2 P :=
    TauCeti.memLp_of_hasFiniteMoment_map hX_meas.aemeasurable (hX_map.symm ▸ μ.hasFiniteMoment)
  have hY_mem : MemLp Yfn 2 P :=
    TauCeti.memLp_of_hasFiniteMoment_map hY_meas.aemeasurable (hY_map.symm ▸ ν.hasFiniteMoment)
  let X : Lp E 2 P := hX_mem.toLp Xfn
  let Y : Lp E 2 P := hY_mem.toLp Yfn
  have hX_law : wassersteinLawOfLp P X = μ := by
    rw [wassersteinLawOfLp_toLp]
    exact TauCeti.WassersteinSpace.ext <| ProbabilityMeasure.toMeasure_injective <| by
      simpa [wassersteinLaw_toMeasure] using hX_map
  have hY_law : wassersteinLawOfLp P Y = ν := by
    rw [wassersteinLawOfLp_toLp]
    exact TauCeti.WassersteinSpace.ext <| ProbabilityMeasure.toMeasure_injective <| by
      simpa [wassersteinLaw_toMeasure] using hY_map
  refine ⟨X, Y, hX_law, hY_law, ?_⟩
  have hint_π : Integrable (fun z : E × E ↦ ‖z.1 - z.2‖ ^ 2) π :=
    TauCeti.integrable_norm_sub_sq_of_hasFiniteMoment
      (hπ_coup.fst_eq.symm ▸ μ.hasFiniteMoment) (hπ_coup.snd_eq.symm ▸ ν.hasFiniteMoment)
  have hl_π : ∫⁻ z, edist z.1 z.2 ^ (2 : ℝ) ∂π = ENNReal.ofReal (∫ z, ‖z.1 - z.2‖ ^ 2 ∂π) := by
    simpa [ENNReal.rpow_two] using TauCeti.lintegral_edist_sq_eq_ofReal_integral hint_π
  have hopt_eq : ∫⁻ z, edist z.1 z.2 ^ (2 : ℝ) ∂π = TauCeti.wassersteinEDist 2 μM νM ^ (2 : ℝ) := by
    simpa using hπ_opt.lintegral_edist_rpow_eq measurable_edist two_ne_zero ENNReal.ofNat_ne_top
  have hdist_sq : dist μ ν ^ 2 = ∫ z, ‖z.1 - z.2‖ ^ 2 ∂π := by
    have hreal := congrArg ENNReal.toReal (hl_π.symm.trans hopt_eq)
    simp only [ENNReal.rpow_two, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)] at hreal
    rw [TauCeti.WassersteinSpace.dist_def]
    exact hreal.symm
  rw [hdist_sq, norm_lp_two_sq_eq_integral (X - Y)]
  have hae : (fun ω ↦ ‖(X - Y) ω‖ ^ 2) =ᵐ[P] fun ω ↦ ‖(Z ω).1 - (Z ω).2‖ ^ 2 := by
    filter_upwards [Lp.coeFn_sub X Y, hX_mem.coeFn_toLp, hY_mem.coeFn_toLp] with ω hsub hx hy
    rw [hsub, Pi.sub_apply, hx, hy]
  rw [integral_congr_ae hae, ← hZ_law]
  exact integral_map hZ_meas.aemeasurable (f := fun z : E × E ↦ ‖z.1 - z.2‖ ^ 2)
    (by rw [hZ_law]; exact hint_π.aestronglyMeasurable)

/-- **Hilbert-space infimum formula for $W_2^2$**: on a Polish normed space $E$, if $(Ω, P)$
admits a measurable uniform $[0, 1]$ random variable, then $W_2(\mu, \nu)^2$ equals the infimum of
$\lVert X - Y \rVert_{L^2(P)}^2$ over all pairs $(X, Y) \in L^2(P; E)^2$ with laws $\mu, \nu$. -/
theorem wassersteinDist_sq_eq_iInf_norm_sq [PolishSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (hU : ∃ Γ : Ω → ℝ, Measurable Γ ∧ P.map Γ = volume.restrict (Icc (0 : ℝ) 1))
    (μ ν : TauCeti.WassersteinSpace 2 E) :
    dist μ ν ^ 2 =
      ⨅ p : {q : Lp E 2 P × Lp E 2 P //
        wassersteinLawOfLp P q.1 = μ ∧ wassersteinLawOfLp P q.2 = ν},
        ‖p.val.1 - p.val.2‖ ^ 2 := by
  obtain ⟨X, Y, hX, hY, hXY⟩ := exists_lp_eq_law_dist_sq P hU μ ν
  have hne : Nonempty {q : Lp E 2 P × Lp E 2 P //
      wassersteinLawOfLp P q.1 = μ ∧ wassersteinLawOfLp P q.2 = ν} := ⟨⟨(X, Y), hX, hY⟩⟩
  have hbdd : BddBelow (Set.range fun p : {q : Lp E 2 P × Lp E 2 P //
      wassersteinLawOfLp P q.1 = μ ∧ wassersteinLawOfLp P q.2 = ν} ↦ ‖p.val.1 - p.val.2‖ ^ 2) :=
    ⟨0, Set.forall_mem_range.2 fun _ ↦ sq_nonneg _⟩
  refine le_antisymm ?_ ((ciInf_le hbdd ⟨(X, Y), hX, hY⟩).trans_eq hXY.symm)
  refine le_ciInf fun p ↦ ?_
  have hd : dist μ ν = dist (wassersteinLawOfLp P p.val.1) (wassersteinLawOfLp P p.val.2) := by
    rw [p.property.1, p.property.2]
  rw [hd]
  exact pow_le_pow_left₀ dist_nonneg (dist_wassersteinLawOfLp_le P p.val.1 p.val.2) 2

end SurjectivityAndAttainment

/-! ### 3. Lifted Moreau / JKO infimum equality -/

section LiftedMoreau

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [MeasurableSpace E]
  [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
private lemma memLp_finset_sum_fun {ι : Type*} (I : Finset ι) {P : Measure Ω} {p : ℝ≥0∞}
    {f : ι → Ω → E} (hf : ∀ i ∈ I, MemLp (f i) p P) :
    MemLp (fun ω ↦ ∑ i ∈ I, f i ω) p P := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [MemLp.zero']
  | @insert i₀ J hi₀ ih =>
      simp_rw [Finset.sum_insert hi₀]
      exact (hf i₀ (Finset.mem_insert_self i₀ J)).add
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

omit [MeasurableSpace Ω] [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] in
private lemma sum_indicator_eq_of_mem {ι α : Type*} [Fintype ι] [AddCommMonoid α]
    {A : ι → Set Ω} (hA_disj : Pairwise (Disjoint on A)) (c : ι → α)
    {i : ι} {ω : Ω} (hω : ω ∈ A i) :
    ∑ k : ι, (A k).indicator (fun _ ↦ c k) ω = c i := by
  classical
  rw [Finset.sum_eq_single i]
  · exact indicator_of_mem hω _
  · intro k _ hki; exact indicator_of_notMem (Set.disjoint_right.1 (hA_disj hki) hω) _
  · intro hi; exact (hi (Finset.mem_univ i)).elim

private lemma measurable_sum_indicator_disjoint {Ω' α' ι : Type*} [MeasurableSpace Ω']
    [MeasurableSpace α'] [Fintype ι] [AddCommMonoid α']
    {A : ι → Set Ω'} (hA_meas : ∀ i, MeasurableSet (A i))
    (hA_disj : Pairwise (Disjoint on A)) (c : ι → α') :
    Measurable (fun ω ↦ ∑ i : ι, (A i).indicator (fun _ ↦ c i) ω) := fun B _ ↦ by
  classical
  let fn : Ω' → α' := fun ω ↦ ∑ i : ι, (A i).indicator (fun _ ↦ c i) ω
  let U := ⋃ i : ι, A i
  have hU_meas : MeasurableSet U := MeasurableSet.iUnion hA_meas
  have hpre : fn ⁻¹' B =
      (⋃ i : ι, A i ∩ {_ω | c i ∈ B}) ∪ (Uᶜ ∩ {_ω | (0 : α') ∈ B}) := by
    ext ω
    by_cases hω : ω ∈ U
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hω
      have hnotUc : ω ∉ Uᶜ := fun h ↦ h hω
      simp only [mem_preimage, fn, sum_indicator_eq_of_mem hA_disj c hi, mem_union, mem_iUnion,
        mem_inter_iff, mem_ofPred_eq]
      refine ⟨fun hB ↦ Or.inl ⟨i, hi, hB⟩, ?_⟩
      rintro (⟨k, hk, hck⟩ | ⟨hUc, _⟩)
      · obtain rfl : k = i := by
          by_contra hne; exact Set.disjoint_left.1 (hA_disj hne) hk hi
        exact hck
      · exact (hnotUc hUc).elim
    · have hall : ∀ i, ω ∉ A i := fun i hi ↦ hω (mem_iUnion.2 ⟨i, hi⟩)
      have hfn0 : fn ω = 0 := Finset.sum_eq_zero fun i _ ↦ indicator_of_notMem (hall i) _
      simp only [mem_preimage, hfn0, mem_union, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
      refine ⟨fun h0 ↦ Or.inr ⟨hω, h0⟩, ?_⟩
      rintro (⟨k, hk, _⟩ | ⟨_, h0⟩)
      · exact (hall k hk).elim
      · exact h0
  rw [hpre]
  exact (MeasurableSet.iUnion fun i ↦ (hA_meas i).inter (MeasurableSet.const _)).union
    (hU_meas.compl.inter (MeasurableSet.const _))

private lemma finiteProbMeasure_of_compl_null {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {ν : Measure α} [IsProbabilityMeasure ν] {s : Finset α}
    (hnull : ν (s : Set α)ᶜ = 0) :
    IsWeightVec (fun b : {y : α // y ∈ s} ↦ ν.real {b.val}) ∧
      ν = finiteProbMeasure (Subtype.val : {y : α // y ∈ s} → α)
        (fun b : {y : α // y ∈ s} ↦ ν.real {b.val}) := by
  classical
  have hdirac : ν = ∑ y ∈ s, ν {y} • Measure.dirac y :=
    Measure.ae_mem_finset_iff.1 (mem_ae_iff.2 hnull)
  refine ⟨⟨fun _ ↦ measureReal_nonneg, ?_⟩, ?_⟩
  · have h1 : ν Set.univ = 1 := measure_univ
    rw [hdirac] at h1
    simp only [sum_apply, smul_apply, Measure.dirac_apply_of_mem (mem_univ _), smul_eq_mul,
      mul_one] at h1
    have hreal := congrArg ENNReal.toReal h1
    rw [ENNReal.toReal_sum (fun y _ ↦ measure_ne_top ν _), ENNReal.toReal_one] at hreal
    rw [Finset.univ_eq_attach, Finset.sum_attach s (fun y ↦ ν.real {y})]
    exact hreal
  · conv_lhs => rw [hdirac]
    rw [finiteProbMeasure_def, Finset.univ_eq_attach,
      Finset.sum_attach s (fun y ↦ ENNReal.ofReal (ν.real {y}) • Measure.dirac y)]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top ν _)]

private lemma exists_disjoint_subsets_measure_eq {ι : Type*} [Fintype ι] {P : Measure Ω}
    (hsplit : ∀ s, MeasurableSet s → ∀ a ≤ P s, ∃ t ⊆ s, MeasurableSet t ∧ P t = a)
    {s : Set Ω} (hs : MeasurableSet s) (hPs : P s ≠ ∞)
    (a : ι → ℝ≥0∞) (hsum : ∑ i, a i = P s) :
    ∃ t : ι → Set Ω,
      (∀ i, t i ⊆ s) ∧ (∀ i, MeasurableSet (t i)) ∧
      Pairwise (Disjoint on t) ∧ (∀ i, P (t i) = a i) := by
  classical
  suffices h : ∀ (I : Finset ι) {u : Set Ω}, MeasurableSet u → P u ≠ ∞ → ∑ i ∈ I, a i ≤ P u →
      ∃ t : ι → Set Ω,
        (∀ i ∈ I, t i ⊆ u) ∧ (∀ i, MeasurableSet (t i)) ∧
        (I : Set ι).PairwiseDisjoint t ∧ (∀ i ∈ I, P (t i) = a i) by
    obtain ⟨t, hsub, hmeas, hdisj, heq⟩ := h Finset.univ hs hPs hsum.le
    exact ⟨t, fun i ↦ hsub i (Finset.mem_univ i), hmeas,
      fun i j hij ↦ hdisj (Finset.mem_univ i) (Finset.mem_univ j) hij,
      fun i ↦ heq i (Finset.mem_univ i)⟩
  intro I
  induction I using Finset.induction_on with
  | empty =>
      intro u _ _ _
      exact ⟨fun _ ↦ ∅, by simp, fun _ ↦ MeasurableSet.empty, by simp, by simp⟩
  | @insert i₀ J hi₀ ih =>
      intro u hu hPu hle
      rw [Finset.sum_insert hi₀] at hle
      obtain ⟨t₀, ht₀_sub, ht₀_meas, ht₀_eq⟩ := hsplit u hu (a i₀) (le_self_add.trans hle)
      have ht₀_fin : P t₀ ≠ ∞ := ne_top_of_le_ne_top hPu (measure_mono ht₀_sub)
      have hdiff_meas : MeasurableSet (u \ t₀) := hu.diff ht₀_meas
      have hdiff_fin : P (u \ t₀) ≠ ∞ := ne_top_of_le_ne_top hPu (measure_mono sdiff_subset)
      have hsumJ : ∑ j ∈ J, a j ≤ P (u \ t₀) := by
        rw [measure_sdiff ht₀_sub ht₀_meas.nullMeasurableSet ht₀_fin, ht₀_eq]
        exact ENNReal.le_sub_of_add_le_left (ht₀_eq ▸ ht₀_fin) (by simpa [add_comm] using hle)
      obtain ⟨tJ, htJ_sub, htJ_meas, htJ_disj, htJ_eq⟩ := ih hdiff_meas hdiff_fin hsumJ
      refine ⟨Function.update tJ i₀ t₀, ?_, ?_, ?_, ?_⟩
      · intro i hi
        rcases Finset.mem_insert.1 hi with rfl | hiJ
        · simpa using ht₀_sub
        · have hij : i ≠ i₀ := fun h ↦ hi₀ (h ▸ hiJ)
          simpa [hij] using (htJ_sub i hiJ).trans sdiff_subset
      · intro i
        by_cases hij : i = i₀
        · subst hij; simpa using ht₀_meas
        · simpa [hij] using htJ_meas i
      · rw [Finset.coe_insert, Set.pairwiseDisjoint_insert]
        refine ⟨?_, fun j hj _ ↦ ?_⟩
        · intro j hj k hk hjk
          have hj0 : j ≠ i₀ := fun h ↦ hi₀ (h ▸ hj)
          have hk0 : k ≠ i₀ := fun h ↦ hi₀ (h ▸ hk)
          change Disjoint (Function.update tJ i₀ t₀ j) (Function.update tJ i₀ t₀ k)
          rw [Function.update_of_ne hj0, Function.update_of_ne hk0]
          exact htJ_disj hj hk hjk
        · have hj0 : j ≠ i₀ := fun h ↦ hi₀ (h ▸ hj)
          change Disjoint (Function.update tJ i₀ t₀ i₀) (Function.update tJ i₀ t₀ j)
          rw [Function.update_self, Function.update_of_ne hj0]
          exact Disjoint.mono_right (htJ_sub j hj) disjoint_sdiff_self_right
      · intro i hi
        rcases Finset.mem_insert.1 hi with rfl | hiJ
        · simp [ht₀_eq]
        · have hij : i ≠ i₀ := fun h ↦ hi₀ (h ▸ hiJ)
          simpa [hij] using htJ_eq i hiJ

/-- **Lifted Moreau / JKO infimum equality from subset measure splitting**: if every measurable set
in $(Ω, P)$ admits measurable subsets of arbitrary intermediate measure, then for any fixed
$X \in L^2(P; E)$, $c > 0$, and continuous $G : \mathcal{P}_2(E) \to \mathbb{R}$,
$\inf_{m} (c \, W_2(\mathcal{L}(X), m)^2 + G(m)) =
\inf_{Y \in L^2(P; E)} (c \, \lVert X - Y \rVert_{L^2(P)}^2 + G(\mathcal{L}(Y)))$. -/
theorem iInf_lifted_moreau_eq_of_split [SecondCountableTopology E] [StandardBorelSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (hsplit : ∀ s, MeasurableSet s → ∀ a ≤ P s, ∃ t ⊆ s, MeasurableSet t ∧ P t = a)
    (X : Lp E 2 P) {c : ℝ} (hc : 0 < c)
    {G : TauCeti.WassersteinSpace 2 E → ℝ} (hG : Continuous G) :
    (⨅ mT : TauCeti.WassersteinSpace 2 E, c * dist (wassersteinLawOfLp P X) mT ^ 2 + G mT) =
      ⨅ Y : Lp E 2 P, c * ‖X - Y‖ ^ 2 + G (wassersteinLawOfLp P Y) := by
  classical
  set m₀ := wassersteinLawOfLp P X
  have : Nonempty (TauCeti.WassersteinSpace 2 E) := ⟨m₀⟩
  let f : TauCeti.WassersteinSpace 2 E → ℝ := fun mT ↦ c * dist m₀ mT ^ 2 + G mT
  let g : Lp E 2 P → ℝ := fun Y ↦ c * ‖X - Y‖ ^ 2 + G (wassersteinLawOfLp P Y)
  have hle_Y : ∀ Y : Lp E 2 P, f (wassersteinLawOfLp P Y) ≤ g Y := fun Y ↦ by
    dsimp only [f, g]; gcongr; exact dist_wassersteinLawOfLp_le P X Y
  have happrox : ∀ (mT : TauCeti.WassersteinSpace 2 E) (ε : ℝ), 0 < ε →
      ∃ Y : Lp E 2 P, g Y < f mT + ε := by
    intro mT ε hε
    have hε2 : 0 < ε / 2 := half_pos hε
    obtain ⟨δ₁, hδ₁, hG_near⟩ :=
      Metric.continuousAt_iff.1 (hG.continuousAt (x := mT)) (ε / 2) hε2
    let φ : ℝ → ℝ := fun r ↦ c * (r + dist m₀ mT) ^ 2
    have hφ_cont : Continuous φ := continuous_const.mul ((continuous_id.add continuous_const).pow 2)
    obtain ⟨δ₂, hδ₂, hφ_near⟩ :=
      Metric.continuousAt_iff.1 (hφ_cont.continuousAt (x := 0)) (ε / 2) hε2
    set δ := min δ₁ δ₂ / 2
    have hδ : 0 < δ := half_pos (lt_min hδ₁ hδ₂)
    have hδ4 : 0 < δ / 4 := by positivity
    obtain ⟨gs, hgs_lt, hgs_mem⟩ := (Lp.memLp X).exists_simpleFunc_eLpNorm_sub_lt
      ENNReal.ofNat_ne_top (ENNReal.ofReal_pos.2 hδ4).ne'
    have hgs_norm_lt : ‖X - hgs_mem.toLp gs‖ < δ / 4 := by
      have hae_sub : ((X - hgs_mem.toLp gs : Lp E 2 P) : Ω → E) =ᵐ[P] fun ω ↦ X ω - gs ω := by
        filter_upwards [Lp.coeFn_sub X (hgs_mem.toLp gs), hgs_mem.coeFn_toLp] with ω h1 h2
        rw [h1, Pi.sub_apply, h2]
      rw [Lp.norm_def]
      have heq_norm : eLpNorm (X - hgs_mem.toLp gs) 2 P = eLpNorm (⇑X - ⇑gs) 2 P :=
        eLpNorm_congr_ae hae_sub
      rw [heq_norm]
      exact ((ENNReal.toReal_lt_toReal (heq_norm ▸ Lp.eLpNorm_ne_top _)
        ENNReal.ofReal_ne_top).2 hgs_lt).trans_eq (ENNReal.toReal_ofReal hδ4.le)
    obtain ⟨s, ν, hν_prob, hν_null, hν_mom, hν_le⟩ :=
      TauCeti.exists_ae_mem_finset_wassersteinEDist_le (p := 2) one_le_two ENNReal.ofNat_ne_top
        mT.hasFiniteMoment (ε := ENNReal.ofReal (δ / 4)) (ENNReal.ofReal_pos.2 hδ4).ne'
    let _ : IsProbabilityMeasure ν := hν_prob
    let νP2 : TauCeti.WassersteinSpace 2 E :=
      TauCeti.WassersteinSpace.mk (⟨ν, hν_prob⟩ : ProbabilityMeasure E) hν_mom
    have hνP2_coe : ((νP2 : ProbabilityMeasure E) : Measure E) = ν :=
      congrArg ProbabilityMeasure.toMeasure (TauCeti.WassersteinSpace.coe_mk _ _)
    have hνP2_dist : dist νP2 mT ≤ δ / 4 := by
      rw [dist_comm, TauCeti.WassersteinSpace.dist_def, hνP2_coe]
      exact ENNReal.toReal_le_of_le_ofReal hδ4.le hν_le
    let ι := {x : E // x ∈ gs.range}
    let xPt : ι → E := Subtype.val
    let w : ι → ℝ := fun a ↦ P.real (gs ⁻¹' {a.val})
    have hw : IsWeightVec w := by
      refine ⟨fun _ ↦ measureReal_nonneg, ?_⟩
      have hdisj : (gs.range : Set E).PairwiseDisjoint (fun x ↦ gs ⁻¹' {x}) :=
        fun x _ y _ hxy ↦ Disjoint.preimage gs (disjoint_singleton.2 hxy)
      have huniv : ⋃ x ∈ gs.range, gs ⁻¹' {x} = Set.univ := by ext ω; simp [SimpleFunc.mem_range]
      have hsum_P : ∑ a : ι, P (gs ⁻¹' {a.val}) = 1 := by
        rw [Finset.univ_eq_attach, Finset.sum_attach gs.range (fun x ↦ P (gs ⁻¹' {x})),
          ← measure_biUnion_finset hdisj (fun x _ ↦ gs.measurableSet_fiber x), huniv, measure_univ]
      have hreal := congrArg ENNReal.toReal hsum_P
      rwa [ENNReal.toReal_sum (fun a _ ↦ measure_ne_top P _), ENNReal.toReal_one] at hreal
    have hmap_gs : P.map gs = finiteProbMeasure xPt w := by
      refine Measure.ext fun A hA ↦ ?_
      rw [Measure.map_apply gs.measurable hA, finiteProbMeasure_apply _ _ hA]
      have hpre : gs ⁻¹' A = ⋃ x ∈ gs.range.filter (· ∈ A), gs ⁻¹' {x} := by
        ext ω; simp [SimpleFunc.mem_range]
      have hdisj : ((gs.range.filter (· ∈ A) : Finset E) : Set E).PairwiseDisjoint
          (fun x ↦ gs ⁻¹' {x}) :=
        fun x _ y _ hxy ↦ Disjoint.preimage gs (disjoint_singleton.2 hxy)
      rw [hpre, measure_biUnion_finset hdisj (fun x _ ↦ gs.measurableSet_fiber x),
        Finset.sum_filter, Finset.univ_eq_attach,
        Finset.sum_attach gs.range
          (fun x ↦ ENNReal.ofReal (P.real (gs ⁻¹' {x})) * A.indicator 1 x)]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top P _)]
      by_cases hx : x ∈ A <;> simp [hx]
    let κ := {y : E // y ∈ s}
    let yPt : κ → E := Subtype.val
    obtain ⟨hv, hν_eq⟩ := finiteProbMeasure_of_compl_null hν_null
    have hs_ne : s.Nonempty := ⟨hv.nonempty.some.val, hv.nonempty.some.property⟩
    obtain ⟨W, hW, hW_opt⟩ := exists_isDiscreteCoupling_wassersteinDist_two_sq_eq xPt yPt hw hv
    have hcell : ∀ a : ι,
        ∃ t : κ → Set Ω,
          (∀ b, t b ⊆ gs ⁻¹' {a.val}) ∧ (∀ b, MeasurableSet (t b)) ∧
          Pairwise (Disjoint on t) ∧ (∀ b, P (t b) = ENNReal.ofReal (W a b)) := fun a ↦ by
      refine exists_disjoint_subsets_measure_eq hsplit (gs.measurableSet_fiber a.val)
        (measure_ne_top P _) (fun b ↦ ENNReal.ofReal (W a b)) ?_
      rw [← ENNReal.ofReal_sum_of_nonneg (fun b _ ↦ hW.nonneg a b), hW.sum_snd a]
      simp [w, Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top P _)]
    choose t ht_sub ht_meas ht_disj ht_eq using hcell
    have hdisj_all : Pairwise (Disjoint on fun p : ι × κ ↦ t p.1 p.2) := by
      rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ hp
      by_cases ha : a₁ = a₂
      · subst ha; exact ht_disj a₁ (fun hb ↦ hp (Prod.ext rfl hb))
      · exact Disjoint.mono (ht_sub a₁ b₁) (ht_sub a₂ b₂)
          (Disjoint.preimage gs (disjoint_singleton.2 fun h ↦ ha (Subtype.ext h)))
    let b₀ : κ := ⟨hs_ne.choose, hs_ne.choose_spec⟩
    let U := ⋃ p : ι × κ, t p.1 p.2
    have hU_meas : MeasurableSet U := MeasurableSet.iUnion fun p ↦ ht_meas p.1 p.2
    have hU_prob : P U = 1 := by
      rw [measure_iUnion hdisj_all (fun p ↦ ht_meas p.1 p.2), tsum_fintype, Fintype.sum_prod_type]
      simp_rw [ht_eq, ← ENNReal.ofReal_sum_of_nonneg (fun b _ ↦ hW.nonneg _ b), hW.sum_snd]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ hw.nonneg a), hw.sum_eq_one, ENNReal.ofReal_one]
    have hUc_null : P Uᶜ = 0 := (prob_compl_eq_zero_iff hU_meas).2 hU_prob
    let Yfn : Ω → E := fun ω ↦
      (∑ p : ι × κ, (t p.1 p.2).indicator (fun _ ↦ yPt p.2) ω) + Uᶜ.indicator (fun _ ↦ yPt b₀) ω
    have hY_meas : Measurable Yfn :=
      (measurable_sum_indicator_disjoint (fun p : ι × κ ↦ ht_meas p.1 p.2) hdisj_all
        (fun p ↦ yPt p.2)).add (measurable_const.indicator hU_meas.compl)
    have hY_on_t : ∀ (p : ι × κ) {ω : Ω}, ω ∈ t p.1 p.2 → Yfn ω = yPt p.2 := fun p ω hω ↦ by
      have hnotUc : ω ∉ Uᶜ := fun h ↦ h (mem_iUnion.2 ⟨p, hω⟩)
      simp only [Yfn, sum_indicator_eq_of_mem hdisj_all (fun q : ι × κ ↦ yPt q.2) hω,
        indicator_of_notMem hnotUc, add_zero]
    have hY_mem : MemLp Yfn 2 P :=
      (memLp_finset_sum_fun Finset.univ fun p _ ↦
        memLp_indicator_const 2 (ht_meas p.1 p.2).nullMeasurableSet (yPt p.2)
          (Or.inr (measure_ne_top P _))).add
        (memLp_indicator_const 2 hU_meas.compl.nullMeasurableSet (yPt b₀)
          (Or.inr (measure_ne_top P _)))
    have hY_law : P.map Yfn = ν := by
      rw [hν_eq]
      refine Measure.ext fun A hA ↦ ?_
      rw [Measure.map_apply hY_meas hA, finiteProbMeasure_apply _ _ hA]
      have hpart : P (Yfn ⁻¹' A) = P ((Yfn ⁻¹' A) ∩ U) := by
        have hdiff : ((Yfn ⁻¹' A) \ ((Yfn ⁻¹' A) ∩ U)) ⊆ Uᶜ := fun ω hω hωU ↦ hω.2 ⟨hω.1, hωU⟩
        exact (measure_eq_measure_of_null_sdiff inter_subset_left
          (measure_mono_null hdiff hUc_null)).symm
      have hinter : (Yfn ⁻¹' A) ∩ U = ⋃ p : ι × κ, t p.1 p.2 ∩ Yfn ⁻¹' A := by
        ext ω; simp only [mem_inter_iff, mem_preimage, mem_iUnion, U]
        exact ⟨fun ⟨h1, p, hp⟩ ↦ ⟨p, hp, h1⟩, fun ⟨p, hp, h1⟩ ↦ ⟨h1, p, hp⟩⟩
      rw [hpart, hinter,
        measure_iUnion (hdisj_all.mono fun _ _ h ↦ h.mono inter_subset_left inter_subset_left)
          (fun p ↦ (ht_meas p.1 p.2).inter (hY_meas hA)),
        tsum_fintype, Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      have hterm : ∀ a : ι, P (t a b ∩ Yfn ⁻¹' A) =
          ENNReal.ofReal (W a b) * A.indicator 1 (yPt b) := fun a ↦ by
        by_cases hb : yPt b ∈ A
        · have heq : t a b ∩ Yfn ⁻¹' A = t a b := Set.inter_eq_left.2 fun ω hω ↦ by
            change Yfn ω ∈ A; rw [hY_on_t (a, b) hω]; exact hb
          rw [heq, ht_eq a b, indicator_of_mem hb, Pi.one_apply, mul_one]
        · have heq : t a b ∩ Yfn ⁻¹' A = ∅ := eq_empty_of_forall_notMem fun ω ⟨h1, h2⟩ ↦ by
            have h2' : Yfn ω ∈ A := h2; rw [hY_on_t (a, b) h1] at h2'; exact hb h2'
          rw [heq, measure_empty, indicator_of_notMem hb, mul_zero]
      simp_rw [hterm, ← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ hW.nonneg a b),
        hW.sum_fst b]
      rfl
    let Y := hY_mem.toLp Yfn
    have hY_law_P2 : wassersteinLawOfLp P Y = νP2 := by
      rw [wassersteinLawOfLp_toLp]
      exact TauCeti.WassersteinSpace.ext <| ProbabilityMeasure.toMeasure_injective <| by
        rw [wassersteinLaw_toMeasure, hνP2_coe, hY_law]
    have hdist_gs_ν_sq :
        dist (wassersteinLawOfLp P (hgs_mem.toLp gs)) νP2 ^ 2 =
          ∑ a : ι, ∑ b : κ, W a b * dist (xPt a) (yPt b) ^ 2 := by
      rw [TauCeti.WassersteinSpace.dist_def, wassersteinLawOfLp_toLp, wassersteinLaw_toMeasure,
        hνP2_coe, hmap_gs, hν_eq]
      exact hW_opt
    have hnorm_gs_Y_sq : ‖hgs_mem.toLp gs - Y‖ ^ 2 =
        ∑ a : ι, ∑ b : κ, W a b * dist (xPt a) (yPt b) ^ 2 := by
      rw [norm_lp_two_sq_eq_integral (hgs_mem.toLp gs - Y)]
      have hae_sub : (fun ω ↦ ‖(hgs_mem.toLp gs - Y) ω‖ ^ 2) =ᵐ[P]
          fun ω ↦ dist (gs ω) (Yfn ω) ^ 2 := by
        filter_upwards [Lp.coeFn_sub (hgs_mem.toLp gs) Y, hgs_mem.coeFn_toLp,
          hY_mem.coeFn_toLp] with ω hsub h1 h2
        rw [hsub, Pi.sub_apply, h1, h2, dist_eq_norm]
      have hint_sq : Integrable (fun ω ↦ dist (gs ω) (Yfn ω) ^ 2) P := by
        simpa [dist_eq_norm] using (hgs_mem.sub hY_mem).integrable_norm_pow two_ne_zero
      rw [integral_congr_ae hae_sub]
      have hU_int : ∫ ω, dist (gs ω) (Yfn ω) ^ 2 ∂P =
          ∫ ω in U, dist (gs ω) (Yfn ω) ^ 2 ∂P := by
        rw [← setIntegral_univ, ← integral_indicator MeasurableSet.univ,
          ← integral_indicator hU_meas]
        refine integral_congr_ae ?_
        filter_upwards [mem_ae_iff.2 hUc_null] with ω hω
        have hωU : ω ∈ U := by simpa using hω
        simp [hωU]
      rw [hU_int, integral_iUnion_fintype (s := fun p : ι × κ ↦ t p.1 p.2)
        (fun p ↦ ht_meas p.1 p.2) hdisj_all (fun _ ↦ hint_sq.integrableOn),
        Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      have hconst : ∫ ω in t a b, dist (gs ω) (Yfn ω) ^ 2 ∂P =
          ∫ _ in t a b, dist (xPt a) (yPt b) ^ 2 ∂P := by
        refine setIntegral_congr_fun (ht_meas a b) fun ω hω ↦ ?_
        have hgs_eq : gs ω = xPt a := by simpa [xPt] using ht_sub a b hω
        rw [hgs_eq, hY_on_t (a, b) hω]
      rw [hconst, setIntegral_const, smul_eq_mul, Measure.real_def, ht_eq a b,
        ENNReal.toReal_ofReal (hW.nonneg a b)]
    have hnorm_gs_Y :
        ‖hgs_mem.toLp gs - Y‖ = dist (wassersteinLawOfLp P (hgs_mem.toLp gs)) νP2 := by
      have hsq := hnorm_gs_Y_sq.trans hdist_gs_ν_sq.symm
      nlinarith [hsq, norm_nonneg (hgs_mem.toLp gs - Y),
        dist_nonneg (x := wassersteinLawOfLp P (hgs_mem.toLp gs)) (y := νP2)]
    have hdist_gs_m0 :
        dist (wassersteinLawOfLp P (hgs_mem.toLp gs)) m₀ ≤ ‖X - hgs_mem.toLp gs‖ := by
      rw [dist_comm]; exact dist_wassersteinLawOfLp_le P X (hgs_mem.toLp gs)
    have htri_dist : dist (wassersteinLawOfLp P (hgs_mem.toLp gs)) νP2 ≤
        dist m₀ mT + ‖X - hgs_mem.toLp gs‖ + dist νP2 mT := by
      have h1 := dist_triangle (wassersteinLawOfLp P (hgs_mem.toLp gs)) m₀ νP2
      have h2 := dist_triangle m₀ mT νP2
      rw [dist_comm mT νP2] at h2; linarith
    have hXY_lt : ‖X - Y‖ < dist m₀ mT + δ := by
      have htri := norm_sub_le_norm_sub_add_norm_sub X (hgs_mem.toLp gs) Y
      linarith [hnorm_gs_Y, htri_dist, hgs_norm_lt, hνP2_dist]
    have hcXY : c * ‖X - Y‖ ^ 2 < c * dist m₀ mT ^ 2 + ε / 2 := by
      have hle : c * ‖X - Y‖ ^ 2 ≤ c * (dist m₀ mT + δ) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hXY_lt.le 2) hc.le
      have hδ_lt_δ2 : δ < δ₂ :=
        (half_lt_self (lt_min hδ₁ hδ₂)).trans_le (min_le_right _ _)
      have hφ_lt : |φ δ - φ 0| < ε / 2 :=
        hφ_near (by simpa [Real.dist_eq, abs_of_pos hδ] using hδ_lt_δ2)
      have hφ0 : φ 0 = c * dist m₀ mT ^ 2 := by simp [φ]
      have hφδ : φ δ = c * (δ + dist m₀ mT) ^ 2 := rfl
      rw [hφ0, hφδ] at hφ_lt
      have hlin : c * (dist m₀ mT + δ) ^ 2 < c * dist m₀ mT ^ 2 + ε / 2 := by
        linarith [(abs_lt.1 hφ_lt).2, show (dist m₀ mT + δ) ^ 2 = (δ + dist m₀ mT) ^ 2 by ring]
      exact hle.trans_lt hlin
    have hG_lt : G (wassersteinLawOfLp P Y) < G mT + ε / 2 := by
      rw [hY_law_P2]
      have hδ4_lt : δ / 4 < δ₁ := by
        have hlt1 : δ < δ₁ := (half_lt_self (lt_min hδ₁ hδ₂)).trans_le (min_le_left _ _)
        linarith
      have hnear := hG_near (hνP2_dist.trans_lt hδ4_lt); rw [Real.dist_eq] at hnear
      linarith [(abs_lt.1 hnear).2]
    refine ⟨Y, ?_⟩
    dsimp only [g, f]; linarith
  by_cases hbdd : BddBelow (Set.range f)
  · have hbdd_g : BddBelow (Set.range g) := by
      obtain ⟨L, hL⟩ := hbdd
      exact ⟨L, Set.forall_mem_range.2 fun Y ↦ (hL ⟨wassersteinLawOfLp P Y, rfl⟩).trans (hle_Y Y)⟩
    refine le_antisymm (le_ciInf fun Y ↦ (ciInf_le hbdd (wassersteinLawOfLp P Y)).trans (hle_Y Y))
      (le_ciInf fun mT ↦ le_of_forall_pos_le_add fun ε hε ↦ ?_)
    obtain ⟨Y, hY⟩ := happrox mT ε hε
    exact (ciInf_le hbdd_g Y).trans hY.le
  · have hnbdd_g : ¬ BddBelow (Set.range g) := by
      rintro ⟨L, hL⟩
      exact hbdd ⟨L, Set.forall_mem_range.2 fun mT ↦ le_of_forall_pos_le_add fun ε hε ↦
        let ⟨Y, hY⟩ := happrox mT ε hε; (hL ⟨Y, rfl⟩).trans hY.le⟩
    rw [Real.iInf_of_not_bddBelow hbdd, Real.iInf_of_not_bddBelow hnbdd_g]

/-- **Lifted Moreau / JKO infimum equality**: on any atomless standard Borel probability space
$(Ω, P)$, for any fixed $X \in L^2(P; E)$, $c > 0$, and continuous
$G : \mathcal{P}_2(E) \to \mathbb{R}$,
$\inf_{m} (c \, W_2(\mathcal{L}(X), m)^2 + G(m)) =
\inf_{Y \in L^2(P; E)} (c \, \lVert X - Y \rVert_{L^2(P)}^2 + G(\mathcal{L}(Y)))$. -/
theorem iInf_lifted_moreau_eq [StandardBorelSpace Ω]
    [SecondCountableTopology E] [StandardBorelSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] [NullSingletonClass P]
    (X : Lp E 2 P) {c : ℝ} (hc : 0 < c)
    {G : TauCeti.WassersteinSpace 2 E → ℝ} (hG : Continuous G) :
    (⨅ mT : TauCeti.WassersteinSpace 2 E, c * dist (wassersteinLawOfLp P X) mT ^ 2 + G mT) =
      ⨅ Y : Lp E 2 P, c * ‖X - Y‖ ^ 2 + G (wassersteinLawOfLp P Y) :=
  iInf_lifted_moreau_eq_of_split P
    (fun _ hs _ ha ↦ Measure.exists_subset_measure_eq_of_nullSingleton P hs (measure_ne_top P _) ha)
    X hc hG

end LiftedMoreau

/-! ### 4. Empirical measures, Birkhoff permutation formula, Lions gradient, and convexity -/

section EmpiricalMeasures

/-- The empirical probability measure $\frac{1}{n} \sum_{j=1}^n \delta_{x_j}$ of a configuration
`x : Fin n → E` ($n > 0$) as a point of `TauCeti.WassersteinSpace 2 E`. -/
def empiricalMeasureP2 {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {n : ℕ} (hn : 0 < n) (x : Fin n → E) :
    TauCeti.WassersteinSpace 2 E :=
  let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.1 hn
  TauCeti.WassersteinSpace.mk
    (⟨uniformProbMeasure x, isProbabilityMeasure_uniformProbMeasure x⟩ : ProbabilityMeasure E)
    (by
      rw [ProbabilityMeasure.coe_mk, uniformProbMeasure_def]
      exact (isWeightVec_uniform (ι := Fin n)).hasFiniteMoment_finiteProbMeasure x 2)

/-- Definitional equation for `MeasureTheory.empiricalMeasureP2`. -/
theorem empiricalMeasureP2_def {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {n : ℕ} (hn : 0 < n) (x : Fin n → E) :
    ((empiricalMeasureP2 hn x : ProbabilityMeasure E) : Measure E) = uniformProbMeasure x :=
  congrArg ProbabilityMeasure.toMeasure (TauCeti.WassersteinSpace.coe_mk _ _)

/-- The underlying `Measure E` of `MeasureTheory.empiricalMeasureP2 hn x` is
`MeasureTheory.uniformProbMeasure x`. -/
@[simp, grind =]
theorem empiricalMeasureP2_toMeasure {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {n : ℕ} (hn : 0 < n) (x : Fin n → E) :
    ((empiricalMeasureP2 hn x : ProbabilityMeasure E) : Measure E) = uniformProbMeasure x :=
  empiricalMeasureP2_def hn x

/-- Every permutation $\sigma \in S_n$ gives an upper bound
$W_2(m_{\mathbf{x}}^n, m_{\mathbf{y}}^n)^2 \le \frac{1}{n} \sum_{j=1}^n d(x_j, y_{\sigma(j)})^2$. -/
theorem wassersteinDist_sq_empiricalMeasureP2_le_perm {E : Type*} [PseudoMetricSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [StandardBorelSpace E]
    {n : ℕ} (hn : 0 < n) (x y : Fin n → E) (σ : Equiv.Perm (Fin n)) :
    dist (empiricalMeasureP2 hn x) (empiricalMeasureP2 hn y) ^ 2 ≤
      (n : ℝ)⁻¹ * ∑ j : Fin n, dist (x j) (y (σ j)) ^ 2 := by
  let W : Fin n → Fin n → ℝ := fun i j ↦ if j = σ i then (n : ℝ)⁻¹ else 0
  have hW : IsDiscreteCoupling (fun _ : Fin n ↦ (Fintype.card (Fin n) : ℝ)⁻¹)
      (fun _ : Fin n ↦ (Fintype.card (Fin n) : ℝ)⁻¹) W := by
    simp only [Fintype.card_fin]
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
    · dsimp only [W]; split_ifs <;> positivity
    · simp [W]
    · have hiff : ∀ i : Fin n, (j = σ i) ↔ (i = σ.symm j) :=
        fun i ↦ ⟨fun h ↦ σ.injective (by simpa using h.symm), fun h ↦ by simp [h]⟩
      simp [W, hiff]
  rw [TauCeti.WassersteinSpace.dist_def, empiricalMeasureP2_toMeasure,
    empiricalMeasureP2_toMeasure, uniformProbMeasure_def, uniformProbMeasure_def]
  refine (wassersteinEDist_two_finiteProbMeasure_toReal_sq_le_of_isDiscreteCoupling x y hW).trans_eq
    ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [W]

/-- **Birkhoff attainment for empirical $W_2^2$**: for $n > 0$ and configurations
`x y : Fin n → E`, there exists a permutation $\sigma \in S_n$ attaining
$W_2(m_{\mathbf{x}}^n, m_{\mathbf{y}}^n)^2 = \frac{1}{n} \sum_{j=1}^n d(x_j, y_{\sigma(j)})^2$. -/
theorem exists_perm_wassersteinDist_sq_empiricalMeasureP2_eq {E : Type*} [PseudoMetricSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [StandardBorelSpace E]
    {n : ℕ} (hn : 0 < n) (x y : Fin n → E) :
    ∃ σ : Equiv.Perm (Fin n),
      dist (empiricalMeasureP2 hn x) (empiricalMeasureP2 hn y) ^ 2 =
        (n : ℝ)⁻¹ * ∑ j : Fin n, dist (x j) (y (σ j)) ^ 2 := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.1 hn
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.2 hn
  obtain ⟨σ₀, -, hσ₀_min⟩ := Finset.exists_min_image Finset.univ
    (fun σ : Equiv.Perm (Fin n) ↦ (n : ℝ)⁻¹ * ∑ j : Fin n, dist (x j) (y (σ j)) ^ 2)
    Finset.univ_nonempty
  refine ⟨σ₀, le_antisymm (wassersteinDist_sq_empiricalMeasureP2_le_perm hn x y σ₀) ?_⟩
  obtain ⟨W, hW, hW_eq⟩ := exists_isDiscreteCoupling_wassersteinDist_two_sq_eq x y
    (isWeightVec_uniform (ι := Fin n)) (isWeightVec_uniform (ι := Fin n))
  have hdist_eq :
      dist (empiricalMeasureP2 hn x) (empiricalMeasureP2 hn y) ^ 2 =
        ∑ i : Fin n, ∑ j : Fin n, W i j * dist (x i) (y j) ^ 2 := by
    rw [TauCeti.WassersteinSpace.dist_def, empiricalMeasureP2_toMeasure,
      empiricalMeasureP2_toMeasure, uniformProbMeasure_def, uniformProbMeasure_def]
    exact hW_eq
  rw [hdist_eq]
  let M : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ (n : ℝ) * W i j
  have hM : M ∈ doublyStochastic ℝ (Fin n) := by
    rw [mem_doublyStochastic_iff_sum]
    refine ⟨fun i j ↦ mul_nonneg hn_pos.le (hW.nonneg i j), fun i ↦ ?_, fun j ↦ ?_⟩
    · simp only [M, Matrix.of_apply, ← Finset.mul_sum, hW.sum_snd i, Fintype.card_fin,
        mul_inv_cancel₀ hn_pos.ne']
    · simp only [M, Matrix.of_apply, ← Finset.mul_sum, hW.sum_fst j, Fintype.card_fin,
        mul_inv_cancel₀ hn_pos.ne']
  obtain ⟨α, hα_nn, hα_sum, hα_eq⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hM
  have hW_entry : ∀ i j : Fin n,
      W i j = (n : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin n), α σ * σ.permMatrix ℝ i j := fun i j ↦ by
    have hentry := congr_fun (congr_fun hα_eq i) j
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, M, Matrix.of_apply] at hentry
    calc
      W i j = (n : ℝ)⁻¹ * ((n : ℝ) * W i j) := (inv_mul_cancel_left₀ hn_pos.ne' (W i j)).symm
      _ = (n : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin n), α σ * σ.permMatrix ℝ i j :=
            congrArg ((n : ℝ)⁻¹ * ·) hentry.symm
  have hcost_eq :
      ∑ i : Fin n, ∑ j : Fin n, W i j * dist (x i) (y j) ^ 2 =
        ∑ σ : Equiv.Perm (Fin n),
          α σ * ((n : ℝ)⁻¹ * ∑ i : Fin n, dist (x i) (y (σ i)) ^ 2) := by
    calc
      ∑ i : Fin n, ∑ j : Fin n, W i j * dist (x i) (y j) ^ 2
          = ∑ i : Fin n, ∑ j : Fin n,
              ∑ σ : Equiv.Perm (Fin n),
                α σ * ((n : ℝ)⁻¹ * (σ.permMatrix ℝ i j * dist (x i) (y j) ^ 2)) := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            rw [hW_entry i j, Finset.mul_sum, Finset.sum_mul]
            exact Finset.sum_congr rfl fun σ _ ↦ by ring
      _ = ∑ i : Fin n, ∑ σ : Equiv.Perm (Fin n),
            ∑ j : Fin n, α σ * ((n : ℝ)⁻¹ * (σ.permMatrix ℝ i j * dist (x i) (y j) ^ 2)) :=
            Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
      _ = ∑ σ : Equiv.Perm (Fin n), ∑ i : Fin n,
            ∑ j : Fin n, α σ * ((n : ℝ)⁻¹ * (σ.permMatrix ℝ i j * dist (x i) (y j) ^ 2)) :=
            Finset.sum_comm
      _ = ∑ σ : Equiv.Perm (Fin n),
            α σ * ((n : ℝ)⁻¹ * ∑ i : Fin n, dist (x i) (y (σ i)) ^ 2) := by
            refine Finset.sum_congr rfl fun σ _ ↦ ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.sum_eq_single (σ i)]
            · simp [Equiv.toPEquiv_apply]
            · intro j _ hj
              have h0 : σ.permMatrix ℝ i j = 0 := by simp [Equiv.toPEquiv_apply, Ne.symm hj]
              rw [h0, zero_mul, mul_zero, mul_zero]
            · intro hi; exact (hi (Finset.mem_univ _)).elim
  rw [hcost_eq]
  calc
    (n : ℝ)⁻¹ * ∑ j : Fin n, dist (x j) (y (σ₀ j)) ^ 2
        = (∑ σ : Equiv.Perm (Fin n), α σ) *
            ((n : ℝ)⁻¹ * ∑ j : Fin n, dist (x j) (y (σ₀ j)) ^ 2) := by rw [hα_sum, one_mul]
    _ = ∑ σ : Equiv.Perm (Fin n),
          α σ * ((n : ℝ)⁻¹ * ∑ j : Fin n, dist (x j) (y (σ₀ j)) ^ 2) := Finset.sum_mul _ _ _
    _ ≤ ∑ σ : Equiv.Perm (Fin n),
          α σ * ((n : ℝ)⁻¹ * ∑ i : Fin n, dist (x i) (y (σ i)) ^ 2) :=
        Finset.sum_le_sum fun σ hσ ↦ mul_le_mul_of_nonneg_left (hσ₀_min σ hσ) (hα_nn σ)

/-- **Birkhoff permutation formula for empirical $W_2^2$**: for $n > 0$ and configurations
`x y : Fin n → E`,
$W_2(m_{\mathbf{x}}^n, m_{\mathbf{y}}^n)^2 =
\inf_{\sigma \in S_n} \frac{1}{n} \sum_{j=1}^n d(x_j, y_{\sigma(j)})^2$. -/
theorem wassersteinDist_sq_empiricalMeasureP2_eq_min_perm {E : Type*} [PseudoMetricSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [StandardBorelSpace E]
    {n : ℕ} (hn : 0 < n) (x y : Fin n → E) :
    dist (empiricalMeasureP2 hn x) (empiricalMeasureP2 hn y) ^ 2 =
      ⨅ σ : Equiv.Perm (Fin n), (n : ℝ)⁻¹ * ∑ j : Fin n, dist (x j) (y (σ j)) ^ 2 := by
  obtain ⟨σ₀, hσ₀⟩ := exists_perm_wassersteinDist_sq_empiricalMeasureP2_eq hn x y
  refine le_antisymm (le_ciInf (wassersteinDist_sq_empiricalMeasureP2_le_perm hn x y)) ?_
  exact (ciInf_le ⟨0, Set.forall_mem_range.2 fun _ ↦ by positivity⟩ σ₀).trans_eq hσ₀.symm

section EmpiricalLionsAndConvexity

private def indicatorConstCLM {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {P : Measure Ω} {s : Set Ω} (hs : MeasurableSet s) (hPs : P s ≠ ∞) :
    E →L[ℝ] Lp E 2 P :=
  LinearMap.mkContinuous
    { toFun := fun c ↦ indicatorConstLp 2 hs hPs c
      map_add' := fun c₁ c₂ ↦ indicatorConstLp_add.symm
      map_smul' := fun r c ↦ by
        simp only [RingHom.id_apply]
        refine Lp.ext_iff.2 ?_
        filter_upwards [@indicatorConstLp_coeFn _ _ _ 2 P _ s hs hPs (r • c),
          Lp.coeFn_smul r (indicatorConstLp 2 hs hPs c),
          @indicatorConstLp_coeFn _ _ _ 2 P _ s hs hPs c] with ω h1 h2 h3
        rw [h1, h2, Pi.smul_apply, h3]
        by_cases hω : ω ∈ s <;> simp [hω] }
    (P.real s ^ ((2 : ℝ)⁻¹))
    (fun c ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      refine norm_indicatorConstLp_le.trans_eq ?_
      rw [ENNReal.toReal_ofNat, one_div, mul_comm])

private def empiricalEmbedCLM {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {P : Measure Ω} {n : ℕ} {A : Fin n → Set Ω}
    (hA_meas : ∀ j, MeasurableSet (A j)) (hA_fin : ∀ j, P (A j) ≠ ∞) :
    (Fin n → E) →L[ℝ] Lp E 2 P :=
  ∑ j : Fin n, (indicatorConstCLM (P := P) (E := E) (hA_meas j) (hA_fin j)).comp
    (ContinuousLinearMap.proj j)

private lemma empiricalEmbedCLM_apply {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {P : Measure Ω} {n : ℕ} {A : Fin n → Set Ω}
    (hA_meas : ∀ j, MeasurableSet (A j)) (hA_fin : ∀ j, P (A j) ≠ ∞) (x : Fin n → E) :
    empiricalEmbedCLM hA_meas hA_fin x =
      ∑ j : Fin n, indicatorConstLp 2 (hA_meas j) (hA_fin j) (x j) := by
  simp [empiricalEmbedCLM, indicatorConstCLM]

private lemma lp_coeFn_finset_sum {Ω E ι : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {P : Measure Ω} (I : Finset ι) (f : ι → Lp E 2 P) :
    ((∑ i ∈ I, f i : Lp E 2 P) : Ω → E) =ᵐ[P] fun ω ↦ ∑ i ∈ I, f i ω := by
  classical
  induction I using Finset.induction_on with
  | empty =>
      rw [Finset.sum_empty]
      filter_upwards [Lp.coeFn_zero E 2 P] with ω hω
      simpa using hω
  | @insert i₀ J hi₀ ih =>
      rw [Finset.sum_insert hi₀]
      filter_upwards [Lp.coeFn_add (f i₀) (∑ j ∈ J, f j), ih] with ω h1 h2
      rw [h1, Pi.add_apply, h2, Finset.sum_insert hi₀]

private lemma empiricalEmbedCLM_coeFn {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {P : Measure Ω} {n : ℕ} {A : Fin n → Set Ω}
    (hA_meas : ∀ j, MeasurableSet (A j)) (hA_fin : ∀ j, P (A j) ≠ ∞) (x : Fin n → E) :
    (empiricalEmbedCLM hA_meas hA_fin x : Ω → E) =ᵐ[P]
      fun ω ↦ ∑ j : Fin n, (A j).indicator (fun _ ↦ x j) ω := by
  rw [empiricalEmbedCLM_apply]
  have hsum := lp_coeFn_finset_sum Finset.univ
    (fun j ↦ indicatorConstLp 2 (hA_meas j) (hA_fin j) (x j))
  have hall : ∀ᵐ ω ∂P, ∀ j : Fin n,
      indicatorConstLp 2 (hA_meas j) (hA_fin j) (x j) ω = (A j).indicator (fun _ ↦ x j) ω :=
    ae_all_iff.2 fun j ↦ indicatorConstLp_coeFn
  filter_upwards [hsum, hall] with ω h1 h2
  rw [h1]; exact Finset.sum_congr rfl fun j _ ↦ h2 j

private lemma wassersteinLawOfLp_empiricalEmbedCLM {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n) {A : Fin n → Set Ω}
    (hA_meas : ∀ j, MeasurableSet (A j)) (hA_disj : Pairwise (Disjoint on A))
    (hA_prob : ∀ j, P (A j) = (n : ℝ≥0∞)⁻¹) (x : Fin n → E) :
    wassersteinLawOfLp P (empiricalEmbedCLM hA_meas (fun j ↦ measure_ne_top P (A j)) x) =
      empiricalMeasureP2 hn x := by
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.2 hn
  have hfin : ∀ j, P (A j) ≠ ∞ := fun j ↦ measure_ne_top P (A j)
  let fn : Ω → E := fun ω ↦ ∑ j : Fin n, (A j).indicator (fun _ ↦ x j) ω
  have hfn_meas : Measurable fn := measurable_sum_indicator_disjoint hA_meas hA_disj x
  have hae_fn : (empiricalEmbedCLM hA_meas hfin x : Ω → E) =ᵐ[P] fn :=
    empiricalEmbedCLM_coeFn hA_meas hfin x
  let U := ⋃ j : Fin n, A j
  have hU_meas : MeasurableSet U := MeasurableSet.iUnion hA_meas
  have hU_prob : P U = 1 := by
    rw [measure_iUnion hA_disj hA_meas, tsum_fintype]
    simp_rw [hA_prob]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ENNReal.mul_inv_cancel (Nat.cast_ne_zero.2 hn.ne') (ENNReal.natCast_ne_top n)]
  have hUc_null : P Uᶜ = 0 := (prob_compl_eq_zero_iff hU_meas).2 hU_prob
  have hfn_on : ∀ (j : Fin n) {ω : Ω}, ω ∈ A j → fn ω = x j := fun j _ hω ↦
    sum_indicator_eq_of_mem hA_disj x hω
  have hmap_eq : P.map fn = uniformProbMeasure x := by
    refine Measure.ext fun B hB ↦ ?_
    rw [Measure.map_apply hfn_meas hB, uniformProbMeasure_def, finiteProbMeasure_apply _ _ hB]
    have hpart : P (fn ⁻¹' B) = P ((fn ⁻¹' B) ∩ U) := by
      have hdiff : ((fn ⁻¹' B) \ ((fn ⁻¹' B) ∩ U)) ⊆ Uᶜ := fun ω hω hωU ↦ hω.2 ⟨hω.1, hωU⟩
      exact (measure_eq_measure_of_null_sdiff inter_subset_left
        (measure_mono_null hdiff hUc_null)).symm
    have hinter : (fn ⁻¹' B) ∩ U = ⋃ j : Fin n, A j ∩ fn ⁻¹' B := by
      ext ω; simp only [mem_inter_iff, mem_preimage, mem_iUnion, U]
      exact ⟨fun ⟨h1, j, hj⟩ ↦ ⟨j, hj, h1⟩, fun ⟨j, hj, h1⟩ ↦ ⟨h1, j, hj⟩⟩
    rw [hpart, hinter,
      measure_iUnion (hA_disj.mono fun _ _ h ↦ h.mono inter_subset_left inter_subset_left)
        (fun j ↦ (hA_meas j).inter (hfn_meas hB)), tsum_fintype]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hinv : ENNReal.ofReal ((Fintype.card (Fin n) : ℝ)⁻¹) = (n : ℝ≥0∞)⁻¹ := by
      rw [Fintype.card_fin, ENNReal.ofReal_inv_of_pos hn_pos, ENNReal.ofReal_natCast]
    rw [hinv]
    by_cases hxj : x j ∈ B
    · have heq : A j ∩ fn ⁻¹' B = A j := Set.inter_eq_left.2 fun ω hω ↦ by
        change fn ω ∈ B; rw [hfn_on j hω]; exact hxj
      rw [heq, hA_prob j, indicator_of_mem hxj, Pi.one_apply, mul_one]
    · have heq : A j ∩ fn ⁻¹' B = ∅ := eq_empty_of_forall_notMem fun ω ⟨h1, h2⟩ ↦ by
        have h2' : fn ω ∈ B := h2; rw [hfn_on j h1] at h2'; exact hxj h2'
      rw [heq, measure_empty, indicator_of_notMem hxj, mul_zero]
  exact TauCeti.WassersteinSpace.ext <| ProbabilityMeasure.toMeasure_injective <| by
    rw [wassersteinLawOfLp_toMeasure, empiricalMeasureP2_toMeasure,
      Measure.map_congr hae_fn, hmap_eq]

private lemma exists_uniform_partition_of_nullSingleton {Ω : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] [NullSingletonClass P]
    {n : ℕ} (hn : 0 < n) :
    ∃ A : Fin n → Set Ω,
      (∀ j, MeasurableSet (A j)) ∧ Pairwise (Disjoint on A) ∧ (∀ j, P (A j) = (n : ℝ≥0∞)⁻¹) := by
  obtain ⟨A, -, hA_meas, hA_disj, hA_prob⟩ := exists_disjoint_subsets_measure_eq (P := P)
    (fun _ hs _ ha ↦ Measure.exists_subset_measure_eq_of_nullSingleton P hs (measure_ne_top P _) ha)
    MeasurableSet.univ (measure_ne_top P _) (fun _ : Fin n ↦ (n : ℝ≥0∞)⁻¹)
    (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ENNReal.mul_inv_cancel (Nat.cast_ne_zero.2 hn.ne') (ENNReal.natCast_ne_top n),
        measure_univ])
  exact ⟨A, hA_meas, hA_disj, hA_prob⟩

/-- **Finite-dimensional Lions derivative of an empirical lift (given a uniform partition)**:
if `HasLionsDerivOnSpace P F df` holds and $(Ω, P)$ admits $n$ pairwise disjoint measurable sets of
measure $1/n$, then $F_n(\mathbf{x}) = F(m_{\mathbf{x}}^n)$ has Fréchet derivative
$\mathbf{v} \mapsto \sum_{j=1}^n \frac{1}{n}
\langle D_\mu F(m_{\mathbf{x}}^n, x_j), v_j \rangle$. -/
theorem hasFDerivAt_empiricalLift_of_partition {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {F : TauCeti.WassersteinSpace 2 E → ℝ} {df : TauCeti.WassersteinSpace 2 E → E → E}
    (hF : HasLionsDerivOnSpace P F df) {n : ℕ} (hn : 0 < n)
    {A : Fin n → Set Ω} (hA_meas : ∀ j, MeasurableSet (A j))
    (hA_disj : Pairwise (Disjoint on A)) (hA_prob : ∀ j, P (A j) = (n : ℝ≥0∞)⁻¹)
    (x : Fin n → E) :
    HasFDerivAt (fun z : Fin n → E ↦ F (empiricalMeasureP2 hn z))
      (∑ j : Fin n,
        (n : ℝ)⁻¹ • (innerSL ℝ (df (empiricalMeasureP2 hn x) (x j))).comp
          (ContinuousLinearMap.proj j)) x := by
  let L := empiricalEmbedCLM (P := P) (E := E) hA_meas (fun j ↦ measure_ne_top P (A j))
  have hlaw : ∀ z : Fin n → E, wassersteinLawOfLp P (L z) = empiricalMeasureP2 hn z :=
    wassersteinLawOfLp_empiricalEmbedCLM hn hA_meas hA_disj hA_prob
  have hcomp_eq : (fun z : Fin n → E ↦ F (empiricalMeasureP2 hn z)) =
      (wassersteinLift P F) ∘ L := by ext z; simp [Function.comp_apply, hlaw z]
  obtain ⟨hmem, hfd⟩ := hF (L x)
  have hchain : HasFDerivAt (fun z : Fin n → E ↦ F (empiricalMeasureP2 hn z))
      ((innerSL ℝ (hmem.toLp _)).comp L) x := by
    rw [hcomp_eq]; exact hfd.comp x L.hasFDerivAt
  refine hchain.congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, sum_apply, smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul]
  rw [L2.inner_def]
  have hae_Lx := empiricalEmbedCLM_coeFn hA_meas (fun j ↦ measure_ne_top P (A j)) x
  have hae_Lv := empiricalEmbedCLM_coeFn hA_meas (fun j ↦ measure_ne_top P (A j)) v
  have hae_inner :
      (fun ω ↦ ⟪(hmem.toLp _) ω, (L v) ω⟫) =ᵐ[P]
        fun ω ↦ ∑ j : Fin n,
          (A j).indicator (fun _ ↦ ⟪df (empiricalMeasureP2 hn x) (x j), v j⟫) ω := by
    filter_upwards [hmem.coeFn_toLp, hae_Lx, hae_Lv] with ω h1 h2 h3
    rw [h1, hlaw x, h2, h3]
    by_cases hU : ∃ j : Fin n, ω ∈ A j
    · obtain ⟨j₀, hj₀⟩ := hU
      rw [sum_indicator_eq_of_mem hA_disj x hj₀, sum_indicator_eq_of_mem hA_disj v hj₀,
        sum_indicator_eq_of_mem hA_disj (fun j ↦ ⟪df (empiricalMeasureP2 hn x) (x j), v j⟫) hj₀]
    · have hall : ∀ j : Fin n, ω ∉ A j := fun j hj ↦ hU ⟨j, hj⟩
      have hsv : ∑ j : Fin n, (A j).indicator (fun _ ↦ v j) ω = 0 :=
        Finset.sum_eq_zero fun j _ ↦ indicator_of_notMem (hall j) _
      have hsrhs :
          ∑ j : Fin n, (A j).indicator (fun _ ↦ ⟪df (empiricalMeasureP2 hn x) (x j), v j⟫) ω = 0 :=
        Finset.sum_eq_zero fun j _ ↦ indicator_of_notMem (hall j) _
      rw [hsv, inner_zero_right, hsrhs]
  rw [integral_congr_ae hae_inner,
    integral_finsetSum Finset.univ (fun j _ ↦ (integrable_const _).indicator (hA_meas j))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_indicator (hA_meas j), setIntegral_const, smul_eq_mul, Measure.real_def, hA_prob j,
    ENNReal.toReal_inv, ENNReal.toReal_natCast]

/-- **Finite-dimensional Lions derivative formula**: on any atomless standard Borel probability
space $(Ω, P)$, if `HasLionsDerivOnSpace P F df` holds, then for every $n > 0$ and
`x : Fin n → E`, the empirical projection $F_n(\mathbf{x}) = F(m_{\mathbf{x}}^n)$ satisfies
$DF_n(\mathbf{x})(\mathbf{v}) = \sum_{j=1}^n \frac{1}{n}
\langle D_\mu F(m_{\mathbf{x}}^n, x_j), v_j \rangle$. -/
theorem hasFDerivAt_empiricalLift {Ω E : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] [NullSingletonClass P]
    {F : TauCeti.WassersteinSpace 2 E → ℝ} {df : TauCeti.WassersteinSpace 2 E → E → E}
    (hF : HasLionsDerivOnSpace P F df) {n : ℕ} (hn : 0 < n) (x : Fin n → E) :
    HasFDerivAt (fun z : Fin n → E ↦ F (empiricalMeasureP2 hn z))
      (∑ j : Fin n,
        (n : ℝ)⁻¹ • (innerSL ℝ (df (empiricalMeasureP2 hn x) (x j))).comp
          (ContinuousLinearMap.proj j)) x := by
  obtain ⟨A, hA_meas, hA_disj, hA_prob⟩ := exists_uniform_partition_of_nullSingleton P hn
  exact hasFDerivAt_empiricalLift_of_partition P hF hn hA_meas hA_disj hA_prob x

/-- **Convexity of empirical lifts from convexity of the Hilbert lift (given a partition)**:
if `wassersteinLift P F` is convex on `Lp E 2 P` and $(Ω, P)$ admits $n$ pairwise disjoint
measurable sets of measure $1/n$, then $\mathbf{x} \mapsto F(m_{\mathbf{x}}^n)$ is convex. -/
theorem convexOn_empiricalLift_of_isDisplacementConvex_of_partition {Ω E : Type*}
    [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] (P : Measure Ω) [IsProbabilityMeasure P]
    {F : TauCeti.WassersteinSpace 2 E → ℝ} (hconv : ConvexOn ℝ Set.univ (wassersteinLift P F))
    {n : ℕ} (hn : 0 < n) {A : Fin n → Set Ω}
    (hA_meas : ∀ j, MeasurableSet (A j)) (hA_disj : Pairwise (Disjoint on A))
    (hA_prob : ∀ j, P (A j) = (n : ℝ≥0∞)⁻¹) :
    ConvexOn ℝ Set.univ (fun x : Fin n → E ↦ F (empiricalMeasureP2 hn x)) := by
  let L := empiricalEmbedCLM (P := P) (E := E) hA_meas (fun j ↦ measure_ne_top P (A j))
  have hlaw : ∀ z : Fin n → E, wassersteinLawOfLp P (L z) = empiricalMeasureP2 hn z :=
    wassersteinLawOfLp_empiricalEmbedCLM hn hA_meas hA_disj hA_prob
  have hcomp_eq : (fun x : Fin n → E ↦ F (empiricalMeasureP2 hn x)) =
      (wassersteinLift P F) ∘ L.toLinearMap := by
    ext x; simp [Function.comp_apply, L, hlaw x]
  rw [hcomp_eq]
  simpa using hconv.comp_linearMap L.toLinearMap

/-- **Convexity of all empirical lifts from convexity of the Hilbert lift**: on any atomless
standard Borel probability space $(Ω, P)$, convexity of `wassersteinLift P F` implies convexity of
$\mathbf{x} \mapsto F(m_{\mathbf{x}}^n)$ for every $n > 0$. -/
theorem convexOn_empiricalLift_of_isDisplacementConvex {Ω E : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] (P : Measure Ω) [IsProbabilityMeasure P] [NullSingletonClass P]
    {F : TauCeti.WassersteinSpace 2 E → ℝ} (hconv : ConvexOn ℝ Set.univ (wassersteinLift P F))
    (n : ℕ) (hn : 0 < n) :
    ConvexOn ℝ Set.univ (fun x : Fin n → E ↦ F (empiricalMeasureP2 hn x)) := by
  obtain ⟨A, hA_meas, hA_disj, hA_prob⟩ := exists_uniform_partition_of_nullSingleton P hn
  exact convexOn_empiricalLift_of_isDisplacementConvex_of_partition P hconv hn
    hA_meas hA_disj hA_prob

/-- **Convexity of the Hilbert lift from convexity of all empirical lifts**: for any probability
space $(Ω, P)$ and any continuous functional $F : \mathcal{P}_2(E) \to \mathbb{R}$ on a
second-countable standard Borel normed space $E$, if every empirical lift
$\mathbf{x} \mapsto F(m_{\mathbf{x}}^n)$ ($n > 0$) is convex, then `wassersteinLift P F` is convex
on `Lp E 2 P`. -/
theorem isDisplacementConvex_of_forall_convexOn_empiricalLift {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [StandardBorelSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {F : TauCeti.WassersteinSpace 2 E → ℝ} (hF_cont : Continuous F)
    (hemp : ∀ (n : ℕ) (hn : 0 < n),
      ConvexOn ℝ Set.univ (fun x : Fin n → E ↦ F (empiricalMeasureP2 hn x))) :
    ConvexOn ℝ Set.univ (wassersteinLift P F) := by
  refine ⟨convex_univ, fun X _ Y _ a b ha hb hab ↦ ?_⟩
  simp only [wassersteinLift_apply, smul_eq_mul]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hε3 : 0 < ε / 3 := by positivity
  obtain ⟨δX, hδX, hFX⟩ :=
    Metric.continuousAt_iff.1 (hF_cont.continuousAt (x := wassersteinLawOfLp P X)) (ε / 3) hε3
  obtain ⟨δY, hδY, hFY⟩ :=
    Metric.continuousAt_iff.1 (hF_cont.continuousAt (x := wassersteinLawOfLp P Y)) (ε / 3) hε3
  obtain ⟨δC, hδC, hFC⟩ :=
    Metric.continuousAt_iff.1
      (hF_cont.continuousAt (x := wassersteinLawOfLp P (a • X + b • Y))) (ε / 3) hε3
  set δ := min δX (min δY δC)
  have hδ : 0 < δ := lt_min hδX (lt_min hδY hδC)
  have hδ4 : 0 < δ / 4 := by positivity
  let Zfn : Ω → E × E := fun ω ↦ (X ω, Y ω)
  have hZ_aem : AEStronglyMeasurable Zfn P :=
    (Lp.aestronglyMeasurable X).prodMk (Lp.aestronglyMeasurable Y)
  have hZ_mem : MemLp Zfn 2 P := by
    refine ((Lp.memLp X).norm.add (Lp.memLp Y).norm).mono' hZ_aem (.of_forall fun ω ↦ ?_)
    simp only [Zfn, Prod.norm_def, Pi.add_apply]
    exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
  let μZ : Measure (E × E) := P.map Zfn
  let _ : IsProbabilityMeasure μZ :=
    (Measure.isProbabilityMeasure_map_iff hZ_aem.aemeasurable).2 inferInstance
  have hμZ_mom : TauCeti.HasFiniteMoment 2 μZ := by
    rw [TauCeti.hasFiniteMoment_map_iff_memLp_edist hZ_aem.aemeasurable 0]
    exact (memLp_congr_eNorm hZ_aem
      (measurable_edist_left.comp_aemeasurable hZ_aem.aemeasurable).aestronglyMeasurable
      (.of_forall fun ω ↦ by simp [eDist_eq_eNorm_sub])).1 hZ_mem
  obtain ⟨s, ν₁, hν₁_prob, hν₁_null, -, hν₁_le⟩ :=
    TauCeti.exists_ae_mem_finset_wassersteinEDist_le (p := 2) one_le_two ENNReal.ofNat_ne_top
      hμZ_mom (ε := ENNReal.ofReal (δ / 4)) (ENNReal.ofReal_pos.2 hδ4).ne'
  let _ : IsProbabilityMeasure ν₁ := hν₁_prob
  let κ := {q : E × E // q ∈ s}
  let qPt : κ → E × E := Subtype.val
  obtain ⟨hv, hν₁_eq⟩ := finiteProbMeasure_of_compl_null hν₁_null
  obtain ⟨n, hn, z, -, hz_le⟩ := by
    classical
    exact exists_uniformProbMeasure_wassersteinEDist_le (p := 2) measurable_edist
      two_ne_zero ENNReal.ofNat_ne_top qPt hv
      (ε := ENNReal.ofReal (δ / 4)) (ENNReal.ofReal_pos.2 hδ4).ne'
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.1 hn
  let _ : IsProbabilityMeasure (uniformProbMeasure z) := isProbabilityMeasure_uniformProbMeasure z
  have hW_μZ_z : TauCeti.wassersteinEDist 2 μZ (uniformProbMeasure z) ≤
      ENNReal.ofReal (δ / 2) := by
    refine (TauCeti.wassersteinEDist_triangle measurable_edist one_le_two μZ ν₁
      (uniformProbMeasure z)).trans ?_
    rw [hν₁_eq] at hν₁_le ⊢
    refine (add_le_add hν₁_le hz_le).trans_eq ?_
    rw [← ENNReal.ofReal_add hδ4.le hδ4.le]; ring_nf
  let projC : E × E → E := fun p ↦ a • p.1 + b • p.2
  have hLipC : LipschitzWith 1 projC := LipschitzWith.of_dist_le_mul fun p q ↦ by
    simp only [projC, NNReal.coe_one, one_mul, dist_eq_norm]
    have hsub : a • p.1 + b • p.2 - (a • q.1 + b • q.2) = a • (p.1 - q.1) + b • (p.2 - q.2) := by
      simp [smul_sub, sub_add_sub_comm]
    rw [hsub]
    calc
      ‖a • (p.1 - q.1) + b • (p.2 - q.2)‖
          ≤ a * ‖p.1 - q.1‖ + b * ‖p.2 - q.2‖ := by
            simpa [norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb] using norm_add_le
              (a • (p.1 - q.1)) (b • (p.2 - q.2))
      _ ≤ a * ‖p - q‖ + b * ‖p - q‖ :=
            add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
              (mul_le_mul_of_nonneg_left (le_max_right _ _) hb)
      _ = ‖p - q‖ := by rw [← add_mul, hab, one_mul]
  let xn : Fin n → E := Prod.fst ∘ z
  let yn : Fin n → E := Prod.snd ∘ z
  have hLip_bound : ∀ (π : E × E → E) (X' : Lp E 2 P),
      Measurable π → LipschitzWith 1 π → μZ.map π = P.map X' →
      dist (empiricalMeasureP2 hn (π ∘ z)) (wassersteinLawOfLp P X') ≤ δ / 2 :=
    fun π X' hπ_m hπ_lip hπ_map ↦ by
      have hle : TauCeti.wassersteinEDist 2 (P.map X') (uniformProbMeasure (π ∘ z)) ≤
          ENNReal.ofReal (δ / 2) := by
        rw [← hπ_map, ← map_uniformProbMeasure z hπ_m]
        exact (TauCeti.wassersteinEDist_map_le_mul measurable_edist hπ_m hπ_lip μZ
          (uniformProbMeasure z)).trans (by simpa using hW_μZ_z)
      rw [dist_comm, TauCeti.WassersteinSpace.dist_def, wassersteinLawOfLp_toMeasure,
        empiricalMeasureP2_toMeasure]
      exact ENNReal.toReal_le_of_le_ofReal (by positivity) hle
  have hdist_X : dist (empiricalMeasureP2 hn xn) (wassersteinLawOfLp P X) < δX :=
    (hLip_bound Prod.fst X measurable_fst LipschitzWith.prod_fst
      (by rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable
            hZ_aem.aemeasurable]; rfl)).trans_lt
      ((half_lt_self hδ).trans_le (min_le_left _ _))
  have hdist_Y : dist (empiricalMeasureP2 hn yn) (wassersteinLawOfLp P Y) < δY :=
    (hLip_bound Prod.snd Y measurable_snd LipschitzWith.prod_snd
      (by rw [AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable
            hZ_aem.aemeasurable]; rfl)).trans_lt
      ((half_lt_self hδ).trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have hdist_C :
      dist (empiricalMeasureP2 hn (a • xn + b • yn)) (wassersteinLawOfLp P (a • X + b • Y)) <
        δC := by
    have hmap_C : μZ.map projC = P.map (a • X + b • Y) := by
      rw [AEMeasurable.map_map_of_aemeasurable hLipC.continuous.measurable.aemeasurable
        hZ_aem.aemeasurable]
      refine Measure.map_congr ?_
      filter_upwards [Lp.coeFn_add (a • X) (b • Y), Lp.coeFn_smul a X, Lp.coeFn_smul b Y]
        with ω hadd hsmX hsmY
      dsimp only [Function.comp_apply, projC, Zfn]
      rw [hadd, Pi.add_apply, hsmX, hsmY, Pi.smul_apply, Pi.smul_apply]
    exact (hLip_bound projC (a • X + b • Y) hLipC.continuous.measurable hLipC hmap_C).trans_lt
      ((half_lt_self hδ).trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  have hconv_n := (hemp n hn).2 (mem_univ xn) (mem_univ yn) ha hb hab
  simp only [smul_eq_mul] at hconv_n
  have hnearX := hFX hdist_X
  have hnearY := hFY hdist_Y
  have hnearC := hFC hdist_C
  rw [Real.dist_eq] at hnearX hnearY hnearC
  have h1 : F (wassersteinLawOfLp P (a • X + b • Y)) ≤
      F (empiricalMeasureP2 hn (a • xn + b • yn)) + ε / 3 := by linarith [(abs_lt.1 hnearC).1]
  have h2 : F (empiricalMeasureP2 hn xn) ≤ F (wassersteinLawOfLp P X) + ε / 3 := by
    linarith [(abs_lt.1 hnearX).2]
  have h3 : F (empiricalMeasureP2 hn yn) ≤ F (wassersteinLawOfLp P Y) + ε / 3 := by
    linarith [(abs_lt.1 hnearY).2]
  have h4 : a * F (empiricalMeasureP2 hn xn) + b * F (empiricalMeasureP2 hn yn) ≤
      a * F (wassersteinLawOfLp P X) + b * F (wassersteinLawOfLp P Y) + (a + b) * (ε / 3) := by
    nlinarith [ha, hb, h2, h3]
  rw [hab, one_mul] at h4
  linarith [h1, hconv_n, h4]

end EmpiricalLionsAndConvexity

end EmpiricalMeasures

/-! ### 5. Non-vacuity and counterexample witnesses -/

section Witnesses

/-- **Nontrivial `Fin 2` permutation optimal transport witness**: for $x = (0, 2)$ and $y = (2, 0)$
on $\mathbb{R}$, the transposition $\sigma = \mathrm{swap}(0, 1)$ achieves zero quadratic
Wasserstein cost while the identity permutation gives strictly positive cost $4$. -/
theorem exists_finTwo_empiricalMeasureP2_perm_witness :
    ∃ x y : Fin 2 → ℝ,
      dist (empiricalMeasureP2 (by decide : 0 < 2) x)
          (empiricalMeasureP2 (by decide : 0 < 2) y) ^ 2 = 0 ∧
      (2 : ℝ)⁻¹ * ∑ j : Fin 2, dist (x j) (y ((Equiv.swap 0 1 : Equiv.Perm (Fin 2)) j)) ^ 2 = 0 ∧
      (2 : ℝ)⁻¹ * ∑ j : Fin 2, dist (x j) (y j) ^ 2 = 4 := by
  let x : Fin 2 → ℝ := ![0, 2]
  let y : Fin 2 → ℝ := ![2, 0]
  refine ⟨x, y, ?_, by simp [Fin.sum_univ_two, x, y], ?_⟩
  · have hle := wassersteinDist_sq_empiricalMeasureP2_le_perm (by decide : 0 < 2) x y
      (Equiv.swap 0 1)
    have hcost0 :
        (2 : ℝ)⁻¹ * ∑ j : Fin 2, dist (x j) (y ((Equiv.swap 0 1 : Equiv.Perm (Fin 2)) j)) ^ 2 =
          0 := by simp [Fin.sum_univ_two, x, y]
    exact le_antisymm (hle.trans_eq hcost0) (sq_nonneg _)
  · simp [Fin.sum_univ_two, x, y, Real.dist_eq]; norm_num

/-- **Counterexample refuting bijection factorization between equal-law random variables**: on the
probability space $([-1/2, 1/2], \mathcal{B}, \mathcal{L}^1|_{[-1/2, 1/2]})$, the maps $X(t) = t$
and $X'(t) = 2\lvert t\rvert - 1/2$ have identical uniform pushforward law
`volume.restrict (Icc (-1/2) (1/2))`, yet there exists no bijection $S$ of $[-1/2, 1/2]$ (and
indeed no injective map on $[-1/2, 1/2]$) satisfying $X'(t) = X(S(t))$ for all
$t \in [-1/2, 1/2]$. -/
theorem not_exists_bijOn_comp_eq_of_map_eq :
    ∃ (X X' : ℝ → ℝ),
      Measurable X ∧ Measurable X' ∧
      (volume.restrict (Icc (-1 / 2 : ℝ) (1 / 2))).map X =
        volume.restrict (Icc (-1 / 2 : ℝ) (1 / 2)) ∧
      (volume.restrict (Icc (-1 / 2 : ℝ) (1 / 2))).map X' =
        volume.restrict (Icc (-1 / 2 : ℝ) (1 / 2)) ∧
      ¬ ∃ S : ℝ → ℝ,
          Set.BijOn S (Icc (-1 / 2 : ℝ) (1 / 2)) (Icc (-1 / 2 : ℝ) (1 / 2)) ∧
          ∀ t ∈ Icc (-1 / 2 : ℝ) (1 / 2), X' t = X (S t) := by
  let I : Set ℝ := Icc (-1 / 2 : ℝ) (1 / 2)
  let P : Measure ℝ := volume.restrict I
  have hP_prob : IsProbabilityMeasure P :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num⟩
  let X : ℝ → ℝ := fun t ↦ t
  let X' : ℝ → ℝ := fun t ↦ 2 * |t| - 1 / 2
  have hX_meas : Measurable X := measurable_id
  have hX'_meas : Measurable X' := ((continuous_abs.const_mul 2).sub continuous_const).measurable
  have hX'_law : P.map X' = P := by
    let _ : IsProbabilityMeasure (P.map X') :=
      (Measure.isProbabilityMeasure_map_iff hX'_meas.aemeasurable).2 hP_prob
    refine Measure.ext_of_Iic (P.map X') P fun u ↦ ?_
    rw [Measure.map_apply hX'_meas measurableSet_Iic,
      Measure.restrict_apply (hX'_meas measurableSet_Iic),
      Measure.restrict_apply measurableSet_Iic]
    rcases lt_or_ge u (-1 / 2) with hu | _hu
    · have hemp1 : X' ⁻¹' Iic u ∩ I = ∅ := eq_empty_of_forall_notMem fun t ⟨hle, _⟩ ↦ by
        simp only [mem_preimage, mem_Iic, X'] at hle; linarith [abs_nonneg t, hu]
      have hemp2 : Iic u ∩ I = ∅ := eq_empty_of_forall_notMem fun t ⟨h1, h2, _⟩ ↦ by
        simp only [mem_Iic] at h1; linarith [hu]
      simp [hemp1, hemp2]
    · rcases le_or_gt u (1 / 2) with hu1 | hu1
      · set r := (u + 1 / 2) / 2
        have hset1 : X' ⁻¹' Iic u ∩ I = Icc (-r) r := by
          ext t; simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Icc, X', I]
          refine ⟨fun ⟨h1, _⟩ ↦ abs_le.1 (by dsimp only [r]; linarith), fun ⟨h1, h2⟩ ↦ ?_⟩
          have habs : |t| ≤ r := abs_le.2 ⟨h1, h2⟩
          exact ⟨by dsimp only [r] at habs; linarith, by dsimp only [r] at *; linarith,
            by dsimp only [r] at *; linarith⟩
        have hset2 : Iic u ∩ I = Icc (-1 / 2) u := by
          ext t; simp only [mem_inter_iff, mem_Iic, mem_Icc, I]
          exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans hu1⟩⟩
        rw [hset1, hset2, Real.volume_Icc, Real.volume_Icc]; congr 1; dsimp only [r]; ring
      · have hset1 : X' ⁻¹' Iic u ∩ I = I := inter_eq_right.2 fun t ht ↦ by
          simp only [mem_preimage, mem_Iic, X']
          have habs : |t| ≤ 1 / 2 := abs_le.2 ⟨by linarith [ht.1], ht.2⟩
          linarith
        have hset2 : Iic u ∩ I = I := inter_eq_right.2 fun t ht ↦ ht.2.trans hu1.le
        rw [hset1, hset2]
  refine ⟨X, X', hX_meas, hX'_meas, Measure.map_id, hX'_law, fun ⟨S, hbij, hcomp⟩ ↦ ?_⟩
  have hm1 : (-1 / 4 : ℝ) ∈ I := ⟨by norm_num, by norm_num⟩
  have hm2 : (1 / 4 : ℝ) ∈ I := ⟨by norm_num, by norm_num⟩
  have heq : S (-1 / 4) = S (1 / 4) := by
    have h1 := hcomp (-1 / 4) hm1; have h2 := hcomp (1 / 4) hm2
    simp only [X, X'] at h1 h2
    linarith [show 2 * |(-1 / 4 : ℝ)| - 1 / 2 = 0 by norm_num,
      show 2 * |(1 / 4 : ℝ)| - 1 / 2 = 0 by norm_num]
  have hinj := hbij.injOn hm1 hm2 heq
  norm_num at hinj

/-- Subtype-equivalence form of `MeasureTheory.not_exists_bijOn_comp_eq_of_map_eq`: there exist
measurable maps $X, X' : \mathbb{R} \to \mathbb{R}$ with identical uniform law under normalized
Lebesgue measure on $[-1/2, 1/2]$ such that $X' \ne X \circ S$ on $[-1/2, 1/2]$ for every bijection
$S : [-1/2, 1/2] \simeq [-1/2, 1/2]$. -/
theorem not_exists_equiv_comp_eq_of_map_eq :
    ∃ (X X' : ℝ → ℝ),
      Measurable X ∧ Measurable X' ∧
      (volume.restrict (Icc (-1 / 2 : ℝ) (1 / 2))).map X =
        volume.restrict (Icc (-1 / 2 : ℝ) (1 / 2)) ∧
      (volume.restrict (Icc (-1 / 2 : ℝ) (1 / 2))).map X' =
        volume.restrict (Icc (-1 / 2 : ℝ) (1 / 2)) ∧
      ¬ ∃ S : Icc (-1 / 2 : ℝ) (1 / 2) ≃ Icc (-1 / 2 : ℝ) (1 / 2),
          ∀ t : Icc (-1 / 2 : ℝ) (1 / 2), X' t.val = X (S t).val := by
  obtain ⟨X, X', hXm, hX'm, hXl, hX'l, hno⟩ := not_exists_bijOn_comp_eq_of_map_eq
  refine ⟨X, X', hXm, hX'm, hXl, hX'l, fun ⟨S, hS⟩ ↦ hno ?_⟩
  classical
  let J : Set ℝ := Icc (-1 / 2 : ℝ) (1 / 2)
  let Sfn : ℝ → ℝ := fun t ↦ if ht : t ∈ J then (S ⟨t, ht⟩).val else t
  have hSfn : ∀ (t : ℝ) (ht : t ∈ J), Sfn t = (S ⟨t, ht⟩).val := fun _ ht ↦ by simp [Sfn, ht]
  refine ⟨Sfn, ⟨fun t ht ↦ hSfn t ht ▸ (S ⟨t, ht⟩).property,
      fun t₁ ht₁ t₂ ht₂ heq ↦ ?_, fun u hu ↦ ?_⟩,
    fun t ht ↦ by rw [hSfn t ht]; exact hS ⟨t, ht⟩⟩
  · rw [hSfn t₁ ht₁, hSfn t₂ ht₂] at heq
    exact congrArg Subtype.val (S.injective (Subtype.ext heq))
  · exact ⟨(S.symm ⟨u, hu⟩).val, (S.symm ⟨u, hu⟩).property,
      (hSfn _ (S.symm ⟨u, hu⟩).property).trans
        (congrArg Subtype.val (S.apply_symm_apply ⟨u, hu⟩))⟩

end Witnesses

end MeasureTheory
