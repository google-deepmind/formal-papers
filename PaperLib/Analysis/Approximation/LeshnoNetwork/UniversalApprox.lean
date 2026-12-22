module

public import PaperLib.Analysis.Approximation.LeshnoNetwork.Mollification
public import PaperLib.Analysis.Approximation.ShallowNetwork.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import PaperLib.Analysis.Approximation.ShallowNetwork.PolynomialSynthesis
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.Tietze
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.TietzeExtension
import TauCeti.RingTheory.MvPolynomial.Polarization

/-!
# Leshno–Lin–Pinkus–Schocken Universal Approximation Theorem

Formalization under standard Lean axioms of the Leshno–Lin–Pinkus–Schocken (1993) universal
approximation theorem in both settings, together with polynomial necessity converses and concrete
activation witnesses:

1. **$L^r(\mu)$ density (`exists_eval_eLpNorm_sub_lt`, `exists_eval_integral_rpow_sub_lt`)**: for
   every locally bounded Borel measurable activation $\sigma : \mathbb{R} \to \mathbb{R}$ that is
   not almost everywhere equal to a polynomial, every compactly supported finite measure
   $\mu \ll \mathrm{volume}$ on `EuclideanSpace ℝ (Fin d)`, and every $1 \le r < \infty$, shallow
   networks with activation $\sigma$ are dense in $L^r(\mu)$.
2. **Compact uniform $C(K)$ density (`exists_eval_sub_lt_of_continuousOn`)**: for every continuous
   non-polynomial activation $\sigma : \mathbb{R} \to \mathbb{R}$ and every compact set
   $K \subset \mathbb{R}^d$, shallow networks with activation $\sigma$ are dense in
   $C(K, \mathbb{R})$.
3. **Polynomial necessity converses (`witness_polynomial_not_dense_C`,
   `witness_polynomial_not_dense_Lp`)**: if $\sigma$ equals a polynomial everywhere (respectively
   almost everywhere), shallow networks fail to be dense on `closedBall 0 1` in $C(K)$
   (respectively $L^r(\mathrm{volume}|_{K})$).
4. **Positive and sharpness witnesses**: concrete density witnesses for ReLU ($L^2$) and the
   discontinuous unit step function ($L^1$).

## Main declarations

* `ShallowNetwork.memLp_ridgeAtom_of_isCompact_support`,
  `ShallowNetwork.memLp_eval_of_isCompact_support`: `MemLp` regularity on compactly supported
  finite measures for locally bounded measurable activations.
* `ShallowNetwork.exists_eval_eLpNorm_sub_mvPoly_lt`,
  `ShallowNetwork.exists_eval_eLpNorm_sub_lt`,
  `ShallowNetwork.exists_mem_hypothesisSpace_eLpNorm_sub_lt`,
  `ShallowNetwork.exists_eval_integral_rpow_sub_lt`,
  `ShallowNetwork.exists_eval_eLpNorm_sub_lt_of_continuous`: Leshno–Lin–Pinkus–Schocken $L^r(\mu)$
  universal approximation theorems.
* `ShallowNetwork.exists_eval_sub_lt_of_continuous`,
  `ShallowNetwork.exists_eval_sub_lt_of_continuousOn`: Leshno–Lin–Pinkus–Schocken compact uniform
  $C(K)$ universal approximation theorems.
* `ShallowNetwork.witness_relu_approx_sq_fin2_L2`,
  `ShallowNetwork.witness_indicator_approx_coord_fin2_L1`,
  `ShallowNetwork.witness_polynomial_not_dense_C`,
  `ShallowNetwork.witness_polynomial_not_dense_Lp`: positive and polynomial-obstruction witnesses.

## References

* Oxana A. Manita, Mark A. Peletier, Jacobus W. Portegies, Jaron Sanders, Albert Senen-Cerda,
  *Universal Approximation in Dropout Neural Networks*, arXiv:2012.10351 (2020) (source licensed
  under CC BY 4.0).
-/

public section
noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal InnerProductSpace Interval Real

namespace ShallowNetwork

section MemLpHelpers

variable {d : ℕ}

private lemma ridgeAtom_measurable {σ : ℝ → ℝ} (hσ : Measurable σ)
    (w : EuclideanSpace ℝ (Fin d)) (b : ℝ) : Measurable (ridgeAtom σ w b) := by
  have heq : ridgeAtom σ w b = fun x ↦ σ (⟪w, x⟫_ℝ + b) := funext fun _ ↦ ridgeAtom_def ..
  rw [heq]
  exact hσ.comp ((continuous_const.inner continuous_id).add continuous_const).measurable

/-- A ridge atom with locally bounded Borel measurable activation `σ` belongs to `L^r(μ)` for
every `r ≠ ∞` and every compactly supported finite measure `μ`. -/
theorem memLp_ridgeAtom_of_isCompact_support {σ : ℝ → ℝ} (hσ_meas : Measurable σ)
    (hσ_loc : ∀ R : ℝ, ∃ M : ℝ, ∀ t ∈ Icc (-R) R, |σ t| ≤ M)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ]
    (hμ_supp : IsCompact μ.support) {r : ℝ≥0∞}
    (w : EuclideanSpace ℝ (Fin d)) (b : ℝ) :
    MemLp (ridgeAtom σ w b) r μ := by
  obtain ⟨R₁, hR₁⟩ := hμ_supp.exists_bound_of_continuousOn
    ((continuous_const.inner continuous_id).add continuous_const :
      Continuous fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪w, x⟫_ℝ + b).continuousOn
  let R₀ : ℝ := max R₁ 0
  obtain ⟨M, hM⟩ := hσ_loc R₀
  refine MemLp.of_bound (ridgeAtom_measurable hσ_meas w b).aestronglyMeasurable M ?_
  have hae : ∀ᵐ x ∂μ, x ∈ μ.support := ae_iff.mpr μ.measure_compl_support
  filter_upwards [hae] with x hx
  have h1 : |⟪w, x⟫_ℝ + b| ≤ R₀ :=
    (by simpa [Real.norm_eq_abs] using hR₁ x hx : |⟪w, x⟫_ℝ + b| ≤ R₁).trans (le_max_left R₁ 0)
  simpa [Real.norm_eq_abs, ridgeAtom_def] using hM _ (abs_le.mp h1)

/-- Any finite-width shallow network with locally bounded Borel measurable activation `σ` belongs
to `L^r(μ)` for every `r` and every compactly supported finite measure `μ`. -/
theorem memLp_eval_of_isCompact_support {N : ℕ} {σ : ℝ → ℝ} (hσ_meas : Measurable σ)
    (hσ_loc : ∀ R : ℝ, ∃ M : ℝ, ∀ t ∈ Icc (-R) R, |σ t| ≤ M)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ]
    (hμ_supp : IsCompact μ.support) {r : ℝ≥0∞} (P : Params d N) :
    MemLp (eval σ P) r μ := by
  have heq : eval σ P =
      ∑ i : Fin N, P.weights i • ridgeAtom σ (P.dirs i) (P.biases i) := by
    funext x; simp [eval_def]
  rw [heq]
  exact memLp_finsetSum' Finset.univ fun i _ ↦
    (memLp_ridgeAtom_of_isCompact_support hσ_meas hσ_loc hμ_supp (P.dirs i) (P.biases i)).const_smul
      (P.weights i)

private lemma eLpNorm_le_of_bound_on_support {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {r : ℝ≥0∞} (hr0 : r ≠ 0) (hr_top : r ≠ ⊤)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : AEStronglyMeasurable f μ)
    {δ : ℝ} (hδ : 0 ≤ δ) (hbd : ∀ x ∈ μ.support, |f x| ≤ δ) :
    eLpNorm f r μ ≤ ENNReal.ofReal δ * μ univ ^ (1 / r.toReal) := by
  have hae : ∀ᵐ x ∂μ, x ∈ μ.support := ae_iff.mpr μ.measure_compl_support
  have hle : eLpNorm f r μ ≤ eLpNorm (fun _ : EuclideanSpace ℝ (Fin d) ↦ δ) r μ := by
    refine eLpNorm_mono_ae hf_meas ?_
    filter_upwards [hae] with x hx
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hδ]
    exact hbd x hx
  refine hle.trans_eq ?_
  rw [eLpNorm_const' δ hr0 hr_top, Real.eNorm_eq_ofReal_abs, abs_of_nonneg hδ]

end MemLpHelpers

section MvPolySpan

variable {d : ℕ}

private lemma mvPoly_eval_linComb (v : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    MvPolynomial.eval x.ofLp (∑ i : Fin d, v i • MvPolynomial.X i) = ⟪WithLp.toLp 2 v, x⟫_ℝ := by
  rw [map_sum, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_mul, MvPolynomial.eval_C,
    MvPolynomial.eval_X, mul_comm]

private lemma mvPoly_mem_span_ridgePowers (p : MvPolynomial (Fin d) ℝ) :
    (fun x : EuclideanSpace ℝ (Fin d) ↦ MvPolynomial.eval x.ofLp p) ∈
      Submodule.span ℝ {f : EuclideanSpace ℝ (Fin d) → ℝ |
        ∃ (w : EuclideanSpace ℝ (Fin d)) (m : ℕ), f = fun x ↦ ⟪w, x⟫_ℝ ^ m} := by
  let ev : MvPolynomial (Fin d) ℝ →ₗ[ℝ] (EuclideanSpace ℝ (Fin d) → ℝ) :=
    { toFun := fun q x ↦ MvPolynomial.eval x.ofLp q
      map_add' := fun q₁ q₂ ↦ funext fun _ ↦ map_add _ q₁ q₂
      map_smul' := fun _ _ ↦ funext fun _ ↦ by
        simp [Algebra.smul_def, MvPolynomial.algebraMap_eq] }
  change ev p ∈ _
  rw [← MvPolynomial.sum_homogeneousComponent p, map_sum]
  refine Submodule.sum_mem _ fun m _ ↦ ?_
  have hdense : ∀ q : MvPolynomial (Fin d) ℝ,
      (∀ x ∈ (Set.univ : Set (Fin d → ℝ)), MvPolynomial.eval x q = 0) → q = 0 :=
    fun q hq ↦ MvPolynomial.funext fun x ↦ by simpa using hq x (mem_univ x)
  have hmem : MvPolynomial.homogeneousComponent m p ∈ Submodule.span ℝ
      ((fun v : Fin d → ℝ ↦ (∑ i : Fin d, v i • MvPolynomial.X i) ^ m) '' Set.univ) := by
    rw [TauCeti.MvPolynomial.span_sum_smul_X_pow_eq_homogeneousSubmodule Set.univ hdense m]
    exact MvPolynomial.homogeneousComponent_isHomogeneous m p
  have hmap := Submodule.mem_map_of_mem (f := ev) hmem
  rw [Submodule.map_span] at hmap
  refine Submodule.span_mono ?_ hmap
  rintro _ ⟨_, ⟨v, -, rfl⟩, rfl⟩
  exact ⟨WithLp.toLp 2 v, m, funext fun x ↦ by
    change MvPolynomial.eval x.ofLp ((∑ i : Fin d, v i • MvPolynomial.X i) ^ m) = _
    rw [map_pow, mvPoly_eval_linComb]⟩

private lemma contDiff_mvPoly (p : MvPolynomial (Fin d) ℝ) :
    ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin d) ↦ MvPolynomial.eval x.ofLp p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simpa using (contDiff_const : ContDiff ℝ ∞ (fun _ : EuclideanSpace ℝ (Fin d) ↦ a))
  | add _ _ h1 h2 => simpa [map_add] using h1.add h2
  | mul_X _ i ih =>
    simpa [map_mul, MvPolynomial.eval_X] using ih.mul (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

end MvPolySpan

/-! ### Section 1: Leshno–Lin–Pinkus–Schocken $L^r(\mu)$ universal approximation -/

section LpUniversalApprox

variable {d : ℕ}

private lemma exists_eval_eLpNorm_sub_lt_of_span {σ : ℝ → ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {r : ℝ≥0∞} (hr1 : 1 ≤ r)
    {S : Set (EuclideanSpace ℝ (Fin d) → ℝ)}
    (hS_approx : ∀ f ∈ S, ∀ {η : ℝ≥0∞}, 0 < η → ∃ (N : ℕ) (P : Params d N),
      eLpNorm (fun x ↦ eval σ P x - f x) r μ < η)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : f ∈ Submodule.span ℝ S)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ (N : ℕ) (P : Params d N), eLpNorm (fun x ↦ eval σ P x - f x) r μ < ε := by
  induction hf using Submodule.span_induction generalizing ε with
  | mem v hv => exact hS_approx v hv hε
  | zero =>
    refine ⟨0, Params.zero d 0, ?_⟩
    rw [show (fun x : EuclideanSpace ℝ (Fin d) ↦
        eval σ (Params.zero d 0) x - (0 : EuclideanSpace ℝ (Fin d) → ℝ) x) = 0
      from funext fun x ↦ by simp, eLpNorm_zero]
    exact hε
  | add v₁ v₂ _ _ ih₁ ih₂ =>
    have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
    obtain ⟨N₁, P₁, h1⟩ := ih₁ hε2
    obtain ⟨N₂, P₂, h2⟩ := ih₂ hε2
    refine ⟨N₁ + N₂, P₁.append P₂, ?_⟩
    have heq : (fun x ↦ eval σ (P₁.append P₂) x - (v₁ + v₂) x) =
        (fun x ↦ eval σ P₁ x - v₁ x) + (fun x ↦ eval σ P₂ x - v₂ x) := by
      funext x; simp [eval_append]; ring
    rw [heq]
    calc eLpNorm ((fun x ↦ eval σ P₁ x - v₁ x) + (fun x ↦ eval σ P₂ x - v₂ x)) r μ
        ≤ eLpNorm (fun x ↦ eval σ P₁ x - v₁ x) r μ +
            eLpNorm (fun x ↦ eval σ P₂ x - v₂ x) r μ := eLpNorm_add_le hr1
      _ < ε / 2 + ε / 2 := ENNReal.add_lt_add h1 h2
      _ = ε := ENNReal.add_halves ε
  | smul c v _ ih =>
    by_cases hc : c = 0
    · subst hc
      refine ⟨0, Params.zero d 0, ?_⟩
      rw [show (fun x : EuclideanSpace ℝ (Fin d) ↦
          eval σ (Params.zero d 0) x - ((0 : ℝ) • v) x) = 0 from
        funext fun x ↦ by simp, eLpNorm_zero]
      exact hε
    · have hcn : ENNReal.ofReal |c| ≠ 0 := ENNReal.ofReal_pos.mpr (abs_pos.mpr hc) |>.ne'
      have hct : ENNReal.ofReal |c| ≠ ⊤ := ENNReal.ofReal_ne_top
      have hη : 0 < ε / ENNReal.ofReal |c| := ENNReal.div_pos hε.ne' hct
      obtain ⟨N, P, h1⟩ := ih hη
      refine ⟨N, P.withWeights (c • P.weights), ?_⟩
      have heq : (fun x ↦ eval σ (P.withWeights (c • P.weights)) x - (c • v) x) =
          c • (fun x ↦ eval σ P x - v x) := by
        funext x; simp_rw [eval_smul_weights, Pi.smul_apply, smul_eq_mul]; ring
      rw [heq, eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs]
      calc ENNReal.ofReal |c| * eLpNorm (fun x ↦ eval σ P x - v x) r μ
          < ENNReal.ofReal |c| * (ε / ENNReal.ofReal |c|) :=
            ENNReal.mul_lt_mul_right hcn hct h1
        _ = ε := ENNReal.mul_div_cancel hcn hct

/-- Multivariate polynomial approximation in `L^r(μ)` (`1 ≤ r < ∞`) by shallow networks with
locally bounded measurable a.e.-nonpolynomial activation `σ`. -/
theorem exists_eval_eLpNorm_sub_mvPoly_lt {σ : ℝ → ℝ} (hσ_meas : Measurable σ)
    (hσ_loc : ∀ R : ℝ, ∃ M : ℝ, ∀ t ∈ Icc (-R) R, |σ t| ≤ M)
    (hnp : ∀ p : Polynomial ℝ, ¬ (σ =ᵐ[volume] p.eval))
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ]
    (hμ_supp : IsCompact μ.support) (hμ_ac : μ ≪ volume)
    {r : ℝ≥0∞} (hr1 : 1 ≤ r) (hr_top : r ≠ ⊤)
    (p : MvPolynomial (Fin d) ℝ) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ (N : ℕ) (P : Params d N),
      eLpNorm (fun x ↦ eval σ P x - MvPolynomial.eval x.ofLp p) r μ < ε := by
  have hσ_ne := exists_ne_zero_of_ae_ne_polynomial hnp
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le hr1).ne'
  have hS_approx : ∀ f ∈ {f : EuclideanSpace ℝ (Fin d) → ℝ |
      ∃ (w : EuclideanSpace ℝ (Fin d)) (m : ℕ), f = fun x ↦ ⟪w, x⟫_ℝ ^ m},
      ∀ {η : ℝ≥0∞}, 0 < η → ∃ (N : ℕ) (P : Params d N),
        eLpNorm (fun x ↦ eval σ P x - f x) r μ < η := by
    rintro _ ⟨w, m, rfl⟩ η hη
    suffices hfin : ∀ η' : ℝ≥0∞, 0 < η' → η' ≠ ⊤ → ∃ (N : ℕ) (P : Params d N),
        eLpNorm (fun x ↦ eval σ P x - ⟪w, x⟫_ℝ ^ m) r μ < η' by
      by_cases htop : η = ⊤
      · subst htop
        obtain ⟨N, P, hP⟩ := hfin 1 zero_lt_one ENNReal.one_ne_top
        exact ⟨N, P, hP.trans_le le_top⟩
      · exact hfin η hη htop
    intro η' hη' hη'_top
    obtain ⟨n, b, hb⟩ := exists_mollifierSeq_iteratedDeriv_ne_zero hσ_meas hσ_loc hnp m
    have hρ := contDiff_mollifierSeq hσ_meas hσ_loc n
    have hη2 : 0 < η' / 2 := ENNReal.div_pos hη'.ne' (by norm_num)
    have hη2_top : η' / 2 ≠ ⊤ := ENNReal.div_ne_top hη'_top (by norm_num)
    let η₀ : ℝ := (η' / 2).toReal
    have hη₀_pos : 0 < η₀ := ENNReal.toReal_pos hη2.ne' hη2_top
    have hη₀_eq : ENNReal.ofReal η₀ = η' / 2 := ENNReal.ofReal_toReal hη2_top
    let μ_pow : ℝ := ((μ univ) ^ (1 / r.toReal)).toReal
    have hμ_pow_nn : 0 ≤ μ_pow := ENNReal.toReal_nonneg
    have hμ_pow_eq : μ univ ^ (1 / r.toReal) = ENNReal.ofReal μ_pow := by
      refine (ENNReal.ofReal_toReal ?_).symm
      exact ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_ne_top μ univ)
    let δ : ℝ := η₀ / (μ_pow + 1)
    have hδ_pos : 0 < δ := by positivity
    obtain ⟨M, Q, hQ⟩ :=
      exists_eval_iteratedFDeriv_sub_inner_pow_lt_of_iteratedDeriv_ne_zero
        hρ ⟨b, hb⟩ 0 hμ_supp w hδ_pos
    have hQ_supp : ∀ x ∈ μ.support, |eval (mollifierSeq σ n) Q x - ⟪w, x⟫_ℝ ^ m| ≤ δ := by
      intro x hx
      have h := hQ 0 le_rfl x hx
      rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
      exact h.le
    have hQ_lp :
        eLpNorm (fun x ↦ eval (mollifierSeq σ n) Q x - ⟪w, x⟫_ℝ ^ m) r μ < η' / 2 := by
      have haes : AEStronglyMeasurable
          (fun x ↦ eval (mollifierSeq σ n) Q x - ⟪w, x⟫_ℝ ^ m) μ :=
        ((continuous_eval hρ.continuous Q).sub
          ((continuous_const.inner continuous_id).pow m)).measurable.aestronglyMeasurable
      calc eLpNorm (fun x ↦ eval (mollifierSeq σ n) Q x - ⟪w, x⟫_ℝ ^ m) r μ
          ≤ ENNReal.ofReal δ * μ univ ^ (1 / r.toReal) :=
            eLpNorm_le_of_bound_on_support hr0 hr_top haes hδ_pos.le hQ_supp
        _ = ENNReal.ofReal (δ * μ_pow) := by
            rw [hμ_pow_eq, ← ENNReal.ofReal_mul hδ_pos.le]
        _ < ENNReal.ofReal η₀ := by
            refine (ENNReal.ofReal_lt_ofReal_iff hη₀_pos).mpr ?_
            calc δ * μ_pow < δ * (μ_pow + 1) :=
                  mul_lt_mul_of_pos_left (lt_add_one _) hδ_pos
              _ = η₀ := div_mul_cancel₀ _ (by positivity)
        _ = η' / 2 := hη₀_eq
    have hden_ne : ((M : ℝ≥0∞) + 1) ≠ 0 := by simp
    have hden_top : ((M : ℝ≥0∞) + 1) ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top M, ENNReal.one_ne_top⟩
    have hatom (i : Fin M) : ∃ (N_i : ℕ) (P_i : Params d N_i),
        eLpNorm (fun x ↦ eval σ P_i x -
          Q.weights i * ridgeAtom (mollifierSeq σ n) (Q.dirs i) (Q.biases i) x) r μ <
          (η' / 2) / ((M : ℝ≥0∞) + 1) := by
      by_cases hwi : Q.weights i = 0
      · refine ⟨0, Params.zero d 0, ?_⟩
        have h0 : (fun x ↦ eval σ (Params.zero d 0) x -
            Q.weights i * ridgeAtom (mollifierSeq σ n) (Q.dirs i) (Q.biases i) x) = 0 := by
          funext x; simp [hwi]
        rw [h0, eLpNorm_zero]
        exact ENNReal.div_pos hη2.ne' hden_top
      · have hw_pos : 0 < ENNReal.ofReal |Q.weights i| := ENNReal.ofReal_pos.mpr (abs_pos.mpr hwi)
        have hw_top : ENNReal.ofReal |Q.weights i| ≠ ⊤ := ENNReal.ofReal_ne_top
        have hsub_pos : 0 < ((η' / 2) / ((M : ℝ≥0∞) + 1)) / ENNReal.ofReal |Q.weights i| :=
          ENNReal.div_pos (ENNReal.div_pos hη2.ne' hden_top).ne' hw_top
        obtain ⟨N_i, R_i, hR_i⟩ := exists_eval_eLpNorm_sub_mollifier_ridge_lt hσ_meas hσ_loc hσ_ne
          hμ_supp hμ_ac hr1 hr_top n (Q.dirs i) (Q.biases i) hsub_pos
        refine ⟨N_i, R_i.withWeights (Q.weights i • R_i.weights), ?_⟩
        have heq : (fun x ↦ eval σ (R_i.withWeights (Q.weights i • R_i.weights)) x -
            Q.weights i * ridgeAtom (mollifierSeq σ n) (Q.dirs i) (Q.biases i) x) =
            Q.weights i • (fun x ↦ eval σ R_i x -
              ridgeAtom (mollifierSeq σ n) (Q.dirs i) (Q.biases i) x) := by
          funext x; rw [eval_smul_weights, Pi.smul_apply, smul_eq_mul]; ring
        rw [heq, eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs]
        calc ENNReal.ofReal |Q.weights i| *
              eLpNorm (fun x ↦ eval σ R_i x -
                ridgeAtom (mollifierSeq σ n) (Q.dirs i) (Q.biases i) x) r μ
            < ENNReal.ofReal |Q.weights i| *
                (((η' / 2) / ((M : ℝ≥0∞) + 1)) / ENNReal.ofReal |Q.weights i|) :=
              ENNReal.mul_lt_mul_right hw_pos.ne' hw_top hR_i
          _ = (η' / 2) / ((M : ℝ≥0∞) + 1) := ENNReal.mul_div_cancel hw_pos.ne' hw_top
    choose N_f P_f hP_f using hatom
    have hsum_approx : ∀ k ≤ M, ∃ (N' : ℕ) (P' : Params d N'),
        eLpNorm (fun x ↦ eval σ P' x -
          ∑ i : Fin M, if i.val < k then
            Q.weights i * ridgeAtom (mollifierSeq σ n) (Q.dirs i) (Q.biases i) x else 0) r μ ≤
          (k : ℝ≥0∞) * ((η' / 2) / ((M : ℝ≥0∞) + 1)) := by
      intro k
      induction k with
      | zero =>
        intro _
        refine ⟨0, Params.zero d 0, ?_⟩
        have h0 : (fun x ↦ eval σ (Params.zero d 0) x -
            ∑ i : Fin M, if i.val < 0 then
              Q.weights i * ridgeAtom (mollifierSeq σ n) (Q.dirs i) (Q.biases i) x else 0) =
            0 := by
          funext x; simp
        rw [h0, eLpNorm_zero]
        exact bot_le
      | succ k ih =>
        intro hk
        obtain ⟨N', P', hP'⟩ := ih (Nat.le_of_succ_le hk)
        let kFin : Fin M := ⟨k, hk⟩
        refine ⟨N' + N_f kFin, P'.append (P_f kFin), ?_⟩
        have heq_f : (fun x ↦ eval σ (P'.append (P_f kFin)) x -
              ∑ i : Fin M, if i.val < k + 1 then
                Q.weights i * ridgeAtom (mollifierSeq σ n) (Q.dirs i) (Q.biases i) x else 0) =
            (fun x ↦ eval σ P' x -
              ∑ i : Fin M, if i.val < k then
                Q.weights i * ridgeAtom (mollifierSeq σ n) (Q.dirs i) (Q.biases i) x else 0) +
            (fun x ↦ eval σ (P_f kFin) x -
              Q.weights kFin *
                ridgeAtom (mollifierSeq σ n) (Q.dirs kFin) (Q.biases kFin) x) := by
          funext x
          simp only [eval_append, Pi.add_apply]
          have hsplit :
              (∑ i : Fin M, if i.val < k + 1 then
                Q.weights i * ridgeAtom (mollifierSeq σ n) (Q.dirs i) (Q.biases i) x else 0) =
              (∑ i : Fin M, if i.val < k then
                Q.weights i * ridgeAtom (mollifierSeq σ n) (Q.dirs i) (Q.biases i) x else 0) +
              Q.weights kFin *
                ridgeAtom (mollifierSeq σ n) (Q.dirs kFin) (Q.biases kFin) x := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ kFin),
              ← Finset.add_sum_erase _ _ (Finset.mem_univ kFin)]
            have hk1 : kFin.val < k + 1 := Nat.lt_succ_self k
            have hk0 : ¬ kFin.val < k := Nat.lt_irrefl k
            simp only [hk1, ↓reduceIte, hk0, zero_add]
            have hrest :
                ∑ i ∈ Finset.univ.erase kFin, (if i.val < k + 1 then
                  Q.weights i * ridgeAtom (mollifierSeq σ n) (Q.dirs i) (Q.biases i) x else 0) =
                ∑ i ∈ Finset.univ.erase kFin, (if i.val < k then
                  Q.weights i * ridgeAtom (mollifierSeq σ n) (Q.dirs i) (Q.biases i) x else 0) := by
              refine Finset.sum_congr rfl fun i hi ↦ ?_
              have hne : i.val ≠ k := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)
              have hlt : i.val < k + 1 ↔ i.val < k := by omega
              simp [hlt]
            rw [hrest]; ring
          rw [hsplit]; ring
        rw [heq_f]
        calc eLpNorm _ r μ
            ≤ eLpNorm (fun x ↦ eval σ P' x -
                ∑ i : Fin M, if i.val < k then
                  Q.weights i * ridgeAtom (mollifierSeq σ n) (Q.dirs i) (Q.biases i) x else 0) r μ +
                eLpNorm (fun x ↦ eval σ (P_f kFin) x -
                  Q.weights kFin *
                    ridgeAtom (mollifierSeq σ n) (Q.dirs kFin) (Q.biases kFin) x) r μ :=
              eLpNorm_add_le hr1
          _ ≤ (k : ℝ≥0∞) * ((η' / 2) / ((M : ℝ≥0∞) + 1)) + (η' / 2) / ((M : ℝ≥0∞) + 1) :=
              add_le_add hP' (hP_f kFin).le
          _ = ((k + 1 : ℕ) : ℝ≥0∞) * ((η' / 2) / ((M : ℝ≥0∞) + 1)) := by
              rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    obtain ⟨N, P, hP⟩ := hsum_approx M le_rfl
    have heq_eval : (fun x ↦ eval σ P x - eval (mollifierSeq σ n) Q x) =
        fun x ↦ eval σ P x - ∑ i : Fin M, if i.val < M then
          Q.weights i * ridgeAtom (mollifierSeq σ n) (Q.dirs i) (Q.biases i) x else 0 := by
      funext x
      congr 1
      rw [eval_def]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [i.isLt]
    have hP_lt : eLpNorm (fun x ↦ eval σ P x - eval (mollifierSeq σ n) Q x) r μ < η' / 2 := by
      rw [heq_eval]
      refine hP.trans_lt ?_
      have hdiv_pos : 0 < (η' / 2) / ((M : ℝ≥0∞) + 1) := ENNReal.div_pos hη2.ne' hden_top
      have hdiv_top : (η' / 2) / ((M : ℝ≥0∞) + 1) ≠ ⊤ := ENNReal.div_ne_top hη2_top hden_ne
      calc (M : ℝ≥0∞) * ((η' / 2) / ((M : ℝ≥0∞) + 1))
          < ((M : ℝ≥0∞) + 1) * ((η' / 2) / ((M : ℝ≥0∞) + 1)) :=
            ENNReal.mul_lt_mul_left hdiv_pos.ne' hdiv_top
              (ENNReal.lt_add_right (ENNReal.natCast_ne_top M) one_ne_zero)
        _ = η' / 2 := ENNReal.mul_div_cancel hden_ne hden_top
    refine ⟨N, P, ?_⟩
    have htri : (fun x ↦ eval σ P x - ⟪w, x⟫_ℝ ^ m) =
        (fun x ↦ eval σ P x - eval (mollifierSeq σ n) Q x) +
          (fun x ↦ eval (mollifierSeq σ n) Q x - ⟪w, x⟫_ℝ ^ m) := by
      funext x; simp only [Pi.add_apply]; ring
    rw [htri]
    calc eLpNorm _ r μ
        ≤ eLpNorm (fun x ↦ eval σ P x - eval (mollifierSeq σ n) Q x) r μ +
            eLpNorm (fun x ↦ eval (mollifierSeq σ n) Q x - ⟪w, x⟫_ℝ ^ m) r μ :=
          eLpNorm_add_le hr1
      _ < η' / 2 + η' / 2 := ENNReal.add_lt_add hP_lt hQ_lp
      _ = η' := ENNReal.add_halves η'
  exact exists_eval_eLpNorm_sub_lt_of_span hr1 hS_approx (mvPoly_mem_span_ridgePowers p) hε

/-- **Leshno–Lin–Pinkus–Schocken $L^r(\mu)$ universal approximation theorem.** For any locally
bounded Borel measurable activation `σ : ℝ → ℝ` that is not almost everywhere equal to a
polynomial, any compactly supported finite measure `μ ≪ volume` on `EuclideanSpace ℝ (Fin d)`,
and any `1 ≤ r < ∞`, shallow networks with activation `σ` are dense in `L^r(μ)`. -/
theorem exists_eval_eLpNorm_sub_lt {σ : ℝ → ℝ} (hσ_meas : Measurable σ)
    (hσ_loc : ∀ R : ℝ, ∃ M : ℝ, ∀ t ∈ Icc (-R) R, |σ t| ≤ M)
    (hnp : ∀ p : Polynomial ℝ, ¬ (σ =ᵐ[volume] p.eval))
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ]
    (hμ_supp : IsCompact μ.support) (hμ_ac : μ ≪ volume)
    {r : ℝ≥0∞} (hr1 : 1 ≤ r) (hr_top : r ≠ ⊤)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : MemLp f r μ) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ (N : ℕ) (P : Params d N), eLpNorm (fun x ↦ eval σ P x - f x) r μ < ε := by
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le hr1).ne'
  suffices hfin : ∀ ε' : ℝ≥0∞, 0 < ε' → ε' ≠ ⊤ →
      ∃ (N : ℕ) (P : Params d N), eLpNorm (fun x ↦ eval σ P x - f x) r μ < ε' by
    by_cases htop : ε = ⊤
    · subst htop
      obtain ⟨N, P, hP⟩ := hfin 1 zero_lt_one ENNReal.one_ne_top
      exact ⟨N, P, hP.trans_le le_top⟩
    · exact hfin ε hε htop
  intro ε' hε' hε'_top
  have hε3 : 0 < ε' / 3 := ENNReal.div_pos hε'.ne' (by norm_num)
  have hε3_top : ε' / 3 ≠ ⊤ := ENNReal.div_ne_top hε'_top (by norm_num)
  obtain ⟨g, _, hg_dist, hg_cont, -⟩ :=
    hf.exists_hasCompactSupport_eLpNorm_sub_le hr_top hε3.ne'
  let η₀ : ℝ := (ε' / 3).toReal
  have hη₀_pos : 0 < η₀ := ENNReal.toReal_pos hε3.ne' hε3_top
  have hη₀_eq : ENNReal.ofReal η₀ = ε' / 3 := ENNReal.ofReal_toReal hε3_top
  let μ_pow : ℝ := ((μ univ) ^ (1 / r.toReal)).toReal
  have hμ_pow_nn : 0 ≤ μ_pow := ENNReal.toReal_nonneg
  have hμ_pow_eq : μ univ ^ (1 / r.toReal) = ENNReal.ofReal μ_pow := by
    refine (ENNReal.ofReal_toReal ?_).symm
    exact ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_ne_top μ univ)
  let δ : ℝ := η₀ / (μ_pow + 1)
  have hδ_pos : 0 < δ := by positivity
  obtain ⟨p, hp⟩ := exists_mvPolynomial_iteratedFDeriv_sub_lt (k := 0) hμ_supp
    (contDiff_zero.mpr hg_cont) hδ_pos
  have hp_supp : ∀ x ∈ μ.support, |MvPolynomial.eval x.ofLp p - g x| ≤ δ := by
    intro x hx
    have h := hp 0 le_rfl x hx
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
    exact h.le
  have hp_lp : eLpNorm (fun x ↦ MvPolynomial.eval x.ofLp p - g x) r μ < ε' / 3 := by
    have haes : AEStronglyMeasurable (fun x ↦ MvPolynomial.eval x.ofLp p - g x) μ :=
      ((contDiff_mvPoly p).continuous.sub hg_cont).measurable.aestronglyMeasurable
    calc eLpNorm (fun x ↦ MvPolynomial.eval x.ofLp p - g x) r μ
        ≤ ENNReal.ofReal δ * μ univ ^ (1 / r.toReal) :=
          eLpNorm_le_of_bound_on_support hr0 hr_top haes hδ_pos.le hp_supp
      _ = ENNReal.ofReal (δ * μ_pow) := by
          rw [hμ_pow_eq, ← ENNReal.ofReal_mul hδ_pos.le]
      _ < ENNReal.ofReal η₀ := by
          refine (ENNReal.ofReal_lt_ofReal_iff hη₀_pos).mpr ?_
          calc δ * μ_pow < δ * (μ_pow + 1) := mul_lt_mul_of_pos_left (lt_add_one _) hδ_pos
            _ = η₀ := div_mul_cancel₀ _ (by positivity)
      _ = ε' / 3 := hη₀_eq
  obtain ⟨N, P, hP⟩ := exists_eval_eLpNorm_sub_mvPoly_lt hσ_meas hσ_loc hnp hμ_supp hμ_ac
    hr1 hr_top p hε3
  refine ⟨N, P, ?_⟩
  have hsplit : (fun x ↦ eval σ P x - f x) =
      (fun x ↦ eval σ P x - MvPolynomial.eval x.ofLp p) +
        ((fun x ↦ MvPolynomial.eval x.ofLp p - g x) + (fun x ↦ g x - f x)) := by
    funext x; simp only [Pi.add_apply]; ring
  rw [hsplit]
  have hgf : eLpNorm (fun x ↦ g x - f x) r μ ≤ ε' / 3 := by
    rw [show (fun x ↦ g x - f x) = -(f - g) from
        funext fun x ↦ by simp only [Pi.neg_apply, Pi.sub_apply]; ring,
      eLpNorm_neg]
    exact hg_dist
  calc eLpNorm _ r μ
      ≤ eLpNorm (fun x ↦ eval σ P x - MvPolynomial.eval x.ofLp p) r μ +
          eLpNorm ((fun x ↦ MvPolynomial.eval x.ofLp p - g x) + (fun x ↦ g x - f x)) r μ :=
        eLpNorm_add_le hr1
    _ ≤ eLpNorm (fun x ↦ eval σ P x - MvPolynomial.eval x.ofLp p) r μ +
          (eLpNorm (fun x ↦ MvPolynomial.eval x.ofLp p - g x) r μ +
            eLpNorm (fun x ↦ g x - f x) r μ) :=
        add_le_add_right (eLpNorm_add_le hr1) _
    _ < ε' / 3 + (ε' / 3 + ε' / 3) := by
        refine ENNReal.add_lt_add hP ?_
        exact ENNReal.add_lt_add_of_lt_of_le (hgf.trans_lt (Ne.lt_top hε3_top)).ne hp_lp hgf
    _ = ε' := by
        calc ε' / 3 + (ε' / 3 + ε' / 3) = 3 * (ε' / 3) := by ring
          _ = ε' := ENNReal.mul_div_cancel (by norm_num) (by norm_num)

/-- Submodule formulation of `exists_eval_eLpNorm_sub_lt`: `hypothesisSpace d σ` is dense in
`L^r(μ)`. -/
theorem exists_mem_hypothesisSpace_eLpNorm_sub_lt {σ : ℝ → ℝ} (hσ_meas : Measurable σ)
    (hσ_loc : ∀ R : ℝ, ∃ M : ℝ, ∀ t ∈ Icc (-R) R, |σ t| ≤ M)
    (hnp : ∀ p : Polynomial ℝ, ¬ (σ =ᵐ[volume] p.eval))
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ]
    (hμ_supp : IsCompact μ.support) (hμ_ac : μ ≪ volume)
    {r : ℝ≥0∞} (hr1 : 1 ≤ r) (hr_top : r ≠ ⊤)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : MemLp f r μ) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ g ∈ hypothesisSpace d σ, eLpNorm (fun x ↦ g x - f x) r μ < ε := by
  obtain ⟨N, P, hP⟩ := exists_eval_eLpNorm_sub_lt hσ_meas hσ_loc hnp hμ_supp hμ_ac hr1 hr_top hf hε
  exact ⟨eval σ P, eval_mem_hypothesisSpace σ P, hP⟩

/-- Bochner-integral `L^q(μ)` version of the Leshno–Lin–Pinkus–Schocken universal approximation
theorem for real `1 ≤ q`. -/
theorem exists_eval_integral_rpow_sub_lt {σ : ℝ → ℝ} (hσ_meas : Measurable σ)
    (hσ_loc : ∀ R : ℝ, ∃ M : ℝ, ∀ t ∈ Icc (-R) R, |σ t| ≤ M)
    (hnp : ∀ p : Polynomial ℝ, ¬ (σ =ᵐ[volume] p.eval))
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ]
    (hμ_supp : IsCompact μ.support) (hμ_ac : μ ≪ volume)
    {q : ℝ} (hq : 1 ≤ q) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : MemLp f (ENNReal.ofReal q) μ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (P : Params d N), ∫ x, |eval σ P x - f x| ^ q ∂μ < ε := by
  have hq_pos : 0 < q := zero_lt_one.trans_le hq
  have hr1 : 1 ≤ ENNReal.ofReal q := by simpa using ENNReal.ofReal_le_ofReal hq
  have hr_top : ENNReal.ofReal q ≠ ⊤ := ENNReal.ofReal_ne_top
  have hr0 : ENNReal.ofReal q ≠ 0 := ENNReal.ofReal_pos.mpr hq_pos |>.ne'
  have hδ : 0 < ENNReal.ofReal (ε ^ (1 / q)) :=
    ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hε _)
  obtain ⟨N, P, hP⟩ := exists_eval_eLpNorm_sub_lt hσ_meas hσ_loc hnp hμ_supp hμ_ac
    hr1 hr_top hf hδ
  refine ⟨N, P, ?_⟩
  have hmem : MemLp (fun x ↦ eval σ P x - f x) (ENNReal.ofReal q) μ :=
    (memLp_eval_of_isCompact_support hσ_meas hσ_loc hμ_supp P).sub hf
  have heq := hmem.eLpNorm_eq_integral_rpow_norm hr0 hr_top
  rw [heq, ENNReal.toReal_ofReal hq_pos.le, one_div] at hP
  have hint_nn : 0 ≤ ∫ x, |eval σ P x - f x| ^ q ∂μ :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hP' : ENNReal.ofReal ((∫ x, |eval σ P x - f x| ^ q ∂μ) ^ q⁻¹) <
      ENNReal.ofReal (ε ^ q⁻¹) := by
    simpa only [Real.norm_eq_abs, one_div] using hP
  have hlt := (ENNReal.ofReal_lt_ofReal_iff (Real.rpow_pos_of_pos hε _)).mp hP'
  exact (Real.rpow_lt_rpow_iff hint_nn hε.le (inv_pos.mpr hq_pos)).mp hlt

private lemma eq_of_continuous_ae_eq {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hae : f =ᵐ[volume] g) : f = g := by
  funext t
  by_contra hne
  have hopen : IsOpen {s : ℝ | f s ≠ g s} := isOpen_ne_fun hf hg
  have hpos : 0 < volume {s : ℝ | f s ≠ g s} := hopen.measure_pos volume ⟨t, hne⟩
  exact hpos.ne' (ae_iff.mp hae)

/-- Specialization of `exists_eval_eLpNorm_sub_lt` for continuous non-polynomial activations `σ`. -/
theorem exists_eval_eLpNorm_sub_lt_of_continuous {σ : ℝ → ℝ} (hσ : Continuous σ)
    (hnp : ∀ p : Polynomial ℝ, σ ≠ p.eval)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ]
    (hμ_supp : IsCompact μ.support) (hμ_ac : μ ≪ volume)
    {r : ℝ≥0∞} (hr1 : 1 ≤ r) (hr_top : r ≠ ⊤)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : MemLp f r μ) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ (N : ℕ) (P : Params d N), eLpNorm (fun x ↦ eval σ P x - f x) r μ < ε :=
  exists_eval_eLpNorm_sub_lt hσ.measurable
    (fun _ ↦ isCompact_Icc.exists_bound_of_continuousOn hσ.continuousOn)
    (fun p hp ↦ hnp p (eq_of_continuous_ae_eq hσ p.continuous hp))
    hμ_supp hμ_ac hr1 hr_top hf hε

end LpUniversalApprox

/-! ### Section 2: Leshno–Lin–Pinkus–Schocken compact uniform $C(K)$ theorem -/

section UniformUniversalApprox

variable {d : ℕ}

private lemma exists_riemann_sum_uniform_mollifierSeq {σ : ℝ → ℝ} (hσ : Continuous σ)
    (n : ℕ) {R₀ : ℝ} (hR₀ : 0 ≤ R₀) {η : ℝ} (hη : 0 < η) :
    ∃ (M : ℕ) (c s : Fin M → ℝ),
      ∀ u ∈ Icc (-R₀) R₀,
        |(∑ i : Fin M, c i * σ (u - s i)) - mollifierSeq σ n u| < η := by
  obtain ⟨φ, r, hr_pos, hφ_cont, hφ_nonneg, hmoll⟩ := exists_mollifierSeq_kernel σ n
  obtain ⟨Cφ, hCφ⟩ :=
    (isCompact_Icc : IsCompact (Icc (-r) r)).exists_bound_of_continuousOn hφ_cont.continuousOn
  have hCφ_nn : 0 ≤ Cφ :=
    (norm_nonneg _).trans (hCφ 0 ⟨by linarith, hr_pos.le⟩)
  obtain ⟨Cσ, hCσ⟩ :=
    (isCompact_Icc : IsCompact (Icc (-(R₀ + r)) (R₀ + r))).exists_bound_of_continuousOn
      hσ.continuousOn
  have hCσ_nn : 0 ≤ Cσ :=
    (norm_nonneg _).trans (hCσ 0 ⟨by linarith, by linarith⟩)
  let denom : ℝ := 2 * r * (Cσ + Cφ) + 1
  have hdenom_pos : 0 < denom := by positivity
  let η' : ℝ := η / denom
  have hη'_pos : 0 < η' := div_pos hη hdenom_pos
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc : IsCompact (Icc (-r) r)).uniformContinuousOn_of_continuous
      hφ_cont.continuousOn) η' hη'_pos
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc : IsCompact (Icc (-(R₀ + r)) (R₀ + r))).uniformContinuousOn_of_continuous
      hσ.continuousOn) η' hη'_pos
  let δ : ℝ := min δ₁ δ₂
  have hδ_pos : 0 < δ := lt_min hδ₁_pos hδ₂_pos
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * r / δ)
  let M : ℕ := N₀ + 1
  have hM_pos : 0 < M := Nat.succ_pos N₀
  let h : ℝ := 2 * r / (M : ℝ)
  have hh_pos : 0 < h := by positivity
  have hh_lt : h < δ := by
    rw [show h = 2 * r / (M : ℝ) from rfl, div_lt_iff₀ (Nat.cast_pos.mpr hM_pos),
      mul_comm δ (M : ℝ)]
    exact (div_lt_iff₀ hδ_pos).mp (lt_of_lt_of_le hN₀ (Nat.cast_le.mpr (Nat.le_succ N₀)))
  let pt (i : ℕ) : ℝ := -r + (i : ℝ) * h
  have hpt_sub (i : ℕ) : pt (i + 1) - pt i = h := by simp [pt, Nat.cast_add]; ring
  have hptM : pt M = r := by
    simp only [pt, h]; field_simp [Nat.cast_ne_zero.mpr hM_pos.ne']; ring
  have hpt_mem {i : Fin M} {y : ℝ} (h1 : pt i.val ≤ y) (h2 : y ≤ pt (i.val + 1)) :
      y ∈ Icc (-r) r := by
    have hiM : (i.val + 1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast i.isLt
    have hpt0 : -r ≤ pt i.val := by simp only [pt]; nlinarith [Nat.cast_nonneg (α := ℝ) i.val]
    have hpt1 : pt (i.val + 1) ≤ r := by
      calc pt (i.val + 1) = -r + (i.val + 1 : ℝ) * h := by simp [pt]
        _ ≤ -r + (M : ℝ) * h := by gcongr
        _ = r := by simpa [pt] using hptM
    exact ⟨hpt0.trans h1, h2.trans hpt1⟩
  refine ⟨M, fun i ↦ h * φ (pt i.val), fun i ↦ pt i.val, fun u hu ↦ ?_⟩
  have hint_piece (i : ℕ) :
      IntervalIntegrable (fun y ↦ φ y * σ (u - y)) volume (pt i) (pt (i + 1)) :=
    (hφ_cont.mul (hσ.comp (continuous_const.sub continuous_id))).intervalIntegrable _ _
  have hsp : mollifierSeq σ n u =
      ∑ i : Fin M, ∫ y in pt i.val..pt (i.val + 1), φ y * σ (u - y) := by
    rw [hmoll u, Fin.sum_univ_eq_sum_range (fun i ↦ ∫ y in pt i..pt (i + 1), φ y * σ (u - y)),
      intervalIntegral.sum_integral_adjacent_intervals (fun i _ ↦ hint_piece i),
      show pt 0 = -r by simp [pt], hptM]
  have hsum_sub :
      (∑ i : Fin M, (h * φ (pt i.val)) * σ (u - pt i.val)) - mollifierSeq σ n u =
        ∑ i : Fin M, ∫ y in pt i.val..pt (i.val + 1),
          (φ (pt i.val) * σ (u - pt i.val) - φ y * σ (u - y)) := by
    rw [hsp, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [intervalIntegral.integral_sub intervalIntegrable_const (hint_piece i.val),
      intervalIntegral.integral_const, smul_eq_mul, hpt_sub]; ring
  have hpiece_bd (i : Fin M) :
      |∫ y in pt i.val..pt (i.val + 1), (φ (pt i.val) * σ (u - pt i.val) - φ y * σ (u - y))| ≤
        ((Cσ + Cφ) * η') * h := by
    have hle : pt i.val ≤ pt (i.val + 1) := by linarith [hpt_sub i.val]
    have hbd_y : ∀ y ∈ uIoc (pt i.val) (pt (i.val + 1)),
        ‖φ (pt i.val) * σ (u - pt i.val) - φ y * σ (u - y)‖ ≤ (Cσ + Cφ) * η' := by
      intro y hy
      rw [uIoc_of_le hle] at hy
      have hpti := hpt_mem (i := i) le_rfl hle
      have hy_icc := hpt_mem (i := i) hy.1.le hy.2
      have hup : u - pt i.val ∈ Icc (-(R₀ + r)) (R₀ + r) :=
        ⟨by linarith [hu.1, hpti.2], by linarith [hu.2, hpti.1]⟩
      have huy : u - y ∈ Icc (-(R₀ + r)) (R₀ + r) :=
        ⟨by linarith [hu.1, hy_icc.2], by linarith [hu.2, hy_icc.1]⟩
      have hdist1 : dist (pt i.val) y < δ₁ := by
        rw [Real.dist_eq, abs_of_neg (by linarith [hy.1]), neg_sub]
        exact (show y - pt i.val ≤ h by linarith [hy.2, hpt_sub i.val]).trans_lt
          (hh_lt.trans_le (min_le_left _ _))
      have hdist2 : dist (u - pt i.val) (u - y) < δ₂ := by
        rw [Real.dist_eq, show u - pt i.val - (u - y) = y - pt i.val by ring,
          abs_of_pos (sub_pos.mpr hy.1)]
        exact (show y - pt i.val ≤ h by linarith [hy.2, hpt_sub i.val]).trans_lt
          (hh_lt.trans_le (min_le_right _ _))
      have hφ_lt : |φ (pt i.val) - φ y| ≤ η' := by
        simpa [Real.dist_eq] using (hδ₁ (pt i.val) hpti y hy_icc hdist1).le
      have hσ_lt : |σ (u - pt i.val) - σ (u - y)| ≤ η' := by
        simpa [Real.dist_eq] using (hδ₂ (u - pt i.val) hup (u - y) huy hdist2).le
      have hφ_bd : φ y ≤ Cφ := by
        simpa [Real.norm_eq_abs, abs_of_nonneg (hφ_nonneg y)] using hCφ y hy_icc
      have hσ_bd : |σ (u - pt i.val)| ≤ Cσ := by
        simpa [Real.norm_eq_abs] using hCσ (u - pt i.val) hup
      rw [Real.norm_eq_abs, show φ (pt i.val) * σ (u - pt i.val) - φ y * σ (u - y) =
          (φ (pt i.val) - φ y) * σ (u - pt i.val) + φ y * (σ (u - pt i.val) - σ (u - y)) by ring]
      calc |(φ (pt i.val) - φ y) * σ (u - pt i.val) + φ y * (σ (u - pt i.val) - σ (u - y))|
          ≤ |(φ (pt i.val) - φ y) * σ (u - pt i.val)| +
              |φ y * (σ (u - pt i.val) - σ (u - y))| := abs_add_le _ _
        _ = |φ (pt i.val) - φ y| * |σ (u - pt i.val)| +
              φ y * |σ (u - pt i.val) - σ (u - y)| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (hφ_nonneg y)]
        _ ≤ η' * Cσ + Cφ * η' :=
            add_le_add (mul_le_mul hφ_lt hσ_bd (abs_nonneg _) hη'_pos.le)
              (mul_le_mul hφ_bd hσ_lt (abs_nonneg _) hCφ_nn)
        _ = (Cσ + Cφ) * η' := by ring
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hbd_y
    rwa [Real.norm_eq_abs, hpt_sub, abs_of_nonneg hh_pos.le] at hnorm
  calc |(∑ i : Fin M, (h * φ (pt i.val)) * σ (u - pt i.val)) - mollifierSeq σ n u|
      ≤ ∑ i : Fin M, |∫ y in pt i.val..pt (i.val + 1),
          (φ (pt i.val) * σ (u - pt i.val) - φ y * σ (u - y))| := by
        rw [hsum_sub]; exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin M, ((Cσ + Cφ) * η') * h := Finset.sum_le_sum fun i _ ↦ hpiece_bd i
    _ = 2 * r * (Cσ + Cφ) * η' := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, h]
        field_simp [Nat.cast_ne_zero.mpr hM_pos.ne']
    _ < (2 * r * (Cσ + Cφ) + 1) * η' := mul_lt_mul_of_pos_right (lt_add_one _) hη'_pos
    _ = η := mul_div_cancel₀ _ hdenom_pos.ne'

private lemma exists_eval_sub_mollifier_ridge_lt {σ : ℝ → ℝ} (hσ : Continuous σ)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) (n : ℕ)
    (w : EuclideanSpace ℝ (Fin d)) (b : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (P : Params d N),
      ∀ x ∈ K, |eval σ P x - ridgeAtom (mollifierSeq σ n) w b x| < ε := by
  obtain ⟨R₁, hR₁⟩ := hK.exists_bound_of_continuousOn
    ((continuous_const.inner continuous_id).add continuous_const :
      Continuous fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪w, x⟫_ℝ + b).continuousOn
  let R₀ : ℝ := max R₁ 0
  obtain ⟨M, c, s, hM⟩ := exists_riemann_sum_uniform_mollifierSeq hσ n (le_max_right R₁ 0) hε
  refine ⟨M, ⟨c, fun _ ↦ w, fun i ↦ b - s i⟩, fun x hx ↦ ?_⟩
  have hmem : ⟪w, x⟫_ℝ + b ∈ Icc (-R₀) R₀ :=
    abs_le.mp
      ((by simpa [Real.norm_eq_abs] using hR₁ x hx : |⟪w, x⟫_ℝ + b| ≤ R₁).trans (le_max_left R₁ 0))
  have h := hM (⟪w, x⟫_ℝ + b) hmem
  simpa [eval_def, ridgeAtom_def, sub_eq_add_neg, add_assoc] using h

private lemma exists_eval_sub_lt_of_span_compact {σ : ℝ → ℝ}
    {K : Set (EuclideanSpace ℝ (Fin d))}
    {S : Set (EuclideanSpace ℝ (Fin d) → ℝ)}
    (hS_approx : ∀ f ∈ S, ∀ {η : ℝ}, 0 < η →
      ∃ (N : ℕ) (P : Params d N), ∀ x ∈ K, |eval σ P x - f x| < η)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : f ∈ Submodule.span ℝ S)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (P : Params d N), ∀ x ∈ K, |eval σ P x - f x| < ε := by
  induction hf using Submodule.span_induction generalizing ε with
  | mem v hv => exact hS_approx v hv hε
  | zero =>
    refine ⟨0, Params.zero d 0, fun x _ ↦ ?_⟩
    simpa using hε
  | add v₁ v₂ _ _ ih₁ ih₂ =>
    obtain ⟨N₁, P₁, h1⟩ := ih₁ (half_pos hε)
    obtain ⟨N₂, P₂, h2⟩ := ih₂ (half_pos hε)
    refine ⟨N₁ + N₂, P₁.append P₂, fun x hx ↦ ?_⟩
    have heq : eval σ (P₁.append P₂) x - (v₁ + v₂) x =
        (eval σ P₁ x - v₁ x) + (eval σ P₂ x - v₂ x) := by
      simp [eval_append]; ring
    rw [heq]
    exact (abs_add_le _ _).trans_lt (by linarith [h1 x hx, h2 x hx])
  | smul c v _ ih =>
    have hden : 0 < |c| + 1 := by positivity
    obtain ⟨N, P, h1⟩ := ih (div_pos hε hden)
    refine ⟨N, P.withWeights (c • P.weights), fun x hx ↦ ?_⟩
    rw [eval_smul_weights, Pi.smul_apply, smul_eq_mul, ← mul_sub, abs_mul]
    calc |c| * |eval σ P x - v x|
        ≤ |c| * (ε / (|c| + 1)) := mul_le_mul_of_nonneg_left (h1 x hx).le (abs_nonneg c)
      _ < (|c| + 1) * (ε / (|c| + 1)) := mul_lt_mul_of_pos_right (lt_add_one _) (div_pos hε hden)
      _ = ε := mul_div_cancel₀ _ hden.ne'

/-- **Leshno–Lin–Pinkus–Schocken $C(K)$ universal approximation theorem (global `f`).** For any
continuous non-polynomial activation `σ : ℝ → ℝ`, any compact `K ⊂ ℝ^d`, and any continuous
`f : ℝ^d → ℝ`, shallow networks with activation `σ` approximate `f` uniformly on `K`. -/
theorem exists_eval_sub_lt_of_continuous {σ : ℝ → ℝ} (hσ : Continuous σ)
    (hnp : ∀ p : Polynomial ℝ, σ ≠ p.eval)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Continuous f) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (P : Params d N), ∀ x ∈ K, |eval σ P x - f x| < ε := by
  have hσ_loc : ∀ R : ℝ, ∃ M : ℝ, ∀ t ∈ Icc (-R) R, |σ t| ≤ M :=
    fun _ ↦ isCompact_Icc.exists_bound_of_continuousOn hσ.continuousOn
  have hnp_ae : ∀ p : Polynomial ℝ, ¬ (σ =ᵐ[volume] p.eval) :=
    fun p hp ↦ hnp p (eq_of_continuous_ae_eq hσ p.continuous hp)
  obtain ⟨p, hp⟩ := exists_mvPolynomial_iteratedFDeriv_sub_lt (k := 0) hK
    (contDiff_zero.mpr hf) (half_pos hε)
  have hS_approx : ∀ g ∈ {g : EuclideanSpace ℝ (Fin d) → ℝ |
      ∃ (w : EuclideanSpace ℝ (Fin d)) (m : ℕ), g = fun x ↦ ⟪w, x⟫_ℝ ^ m},
      ∀ {η : ℝ}, 0 < η → ∃ (N : ℕ) (P : Params d N), ∀ x ∈ K, |eval σ P x - g x| < η := by
    rintro _ ⟨w, m, rfl⟩ η hη
    obtain ⟨n, b, hb⟩ := exists_mollifierSeq_iteratedDeriv_ne_zero hσ.measurable hσ_loc hnp_ae m
    have hρ := contDiff_mollifierSeq hσ.measurable hσ_loc n
    obtain ⟨M, Q, hQ⟩ := exists_eval_iteratedFDeriv_sub_inner_pow_lt_of_iteratedDeriv_ne_zero
      hρ ⟨b, hb⟩ 0 hK w (half_pos hη)
    have hatom (i : Fin M) : ∃ (N_i : ℕ) (P_i : Params d N_i), ∀ x ∈ K,
        |eval σ P_i x -
          Q.weights i * ridgeAtom (mollifierSeq σ n) (Q.dirs i) (Q.biases i) x| <
          (η / 2) / ((M : ℝ) + 1) := by
      have hden : 0 < |Q.weights i| + 1 := by positivity
      obtain ⟨N_i, R_i, hR_i⟩ := exists_eval_sub_mollifier_ridge_lt hσ hK n (Q.dirs i)
        (Q.biases i) (div_pos (div_pos (half_pos hη) (Nat.cast_add_one_pos M)) hden)
      refine ⟨N_i, R_i.withWeights (Q.weights i • R_i.weights), fun x hx ↦ ?_⟩
      rw [eval_smul_weights, ← mul_sub, abs_mul]
      calc |Q.weights i| *
            |eval σ R_i x - ridgeAtom (mollifierSeq σ n) (Q.dirs i) (Q.biases i) x|
          ≤ |Q.weights i| * (((η / 2) / ((M : ℝ) + 1)) / (|Q.weights i| + 1)) :=
            mul_le_mul_of_nonneg_left (hR_i x hx).le (abs_nonneg _)
        _ < (|Q.weights i| + 1) * (((η / 2) / ((M : ℝ) + 1)) / (|Q.weights i| + 1)) :=
            mul_lt_mul_of_pos_right (lt_add_one _)
              (div_pos (div_pos (half_pos hη) (Nat.cast_add_one_pos M)) hden)
        _ = (η / 2) / ((M : ℝ) + 1) := mul_div_cancel₀ _ hden.ne'
    choose N_f P_f hP_f using hatom
    have hsum : ∀ k ≤ M, ∃ (N' : ℕ) (P' : Params d N'), ∀ x ∈ K,
        |eval σ P' x - ∑ i : Fin M, if i.val < k then
          Q.weights i * ridgeAtom (mollifierSeq σ n) (Q.dirs i) (Q.biases i) x else 0| ≤
          (k : ℝ) * ((η / 2) / ((M : ℝ) + 1)) := by
      intro k
      induction k with
      | zero =>
        intro _
        refine ⟨0, Params.zero d 0, fun x _ ↦ by simp⟩
      | succ k ih =>
        intro hk
        obtain ⟨N', P', hP'⟩ := ih (Nat.le_of_succ_le hk)
        let kFin : Fin M := ⟨k, hk⟩
        refine ⟨N' + N_f kFin, P'.append (P_f kFin), fun x hx ↦ ?_⟩
        have heq_s :
            (eval σ (P'.append (P_f kFin)) x - ∑ i : Fin M, if i.val < k + 1 then
              Q.weights i * ridgeAtom (mollifierSeq σ n) (Q.dirs i) (Q.biases i) x else 0) =
            (eval σ P' x - ∑ i : Fin M, if i.val < k then
              Q.weights i * ridgeAtom (mollifierSeq σ n) (Q.dirs i) (Q.biases i) x else 0) +
            (eval σ (P_f kFin) x -
              Q.weights kFin * ridgeAtom (mollifierSeq σ n) (Q.dirs kFin) (Q.biases kFin) x) := by
          rw [eval_append, ← Finset.add_sum_erase _ _ (Finset.mem_univ kFin),
            ← Finset.add_sum_erase _ _ (Finset.mem_univ kFin)]
          have hk1 : kFin.val < k + 1 := Nat.lt_succ_self k
          have hk0 : ¬ kFin.val < k := Nat.lt_irrefl k
          simp only [hk1, ↓reduceIte, hk0, zero_add]
          have hrest :
              ∑ i ∈ Finset.univ.erase kFin, (if i.val < k + 1 then
                Q.weights i * ridgeAtom (mollifierSeq σ n) (Q.dirs i) (Q.biases i) x else 0) =
              ∑ i ∈ Finset.univ.erase kFin, (if i.val < k then
                Q.weights i * ridgeAtom (mollifierSeq σ n) (Q.dirs i) (Q.biases i) x else 0) := by
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            have hne : i.val ≠ k := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)
            have hlt : i.val < k + 1 ↔ i.val < k := by omega
            simp [hlt]
          rw [hrest]; ring
        rw [heq_s]
        have h1 := hP' x hx
        have h2 := (hP_f kFin x hx).le
        rw [Nat.cast_add, Nat.cast_one]
        linarith [abs_add_le
          (eval σ P' x - ∑ i : Fin M, if i.val < k then
            Q.weights i * ridgeAtom (mollifierSeq σ n) (Q.dirs i) (Q.biases i) x else 0)
          (eval σ (P_f kFin) x -
            Q.weights kFin * ridgeAtom (mollifierSeq σ n) (Q.dirs kFin) (Q.biases kFin) x)]
    obtain ⟨N, P, hP⟩ := hsum M le_rfl
    refine ⟨N, P, fun x hx ↦ ?_⟩
    have hP_lt : |eval σ P x - eval (mollifierSeq σ n) Q x| < η / 2 := by
      have heq_eval : eval (mollifierSeq σ n) Q x = ∑ i : Fin M, if i.val < M then
          Q.weights i * ridgeAtom (mollifierSeq σ n) (Q.dirs i) (Q.biases i) x else 0 := by
        rw [eval_def]
        exact Finset.sum_congr rfl fun i _ ↦ by simp [i.isLt]
      rw [heq_eval]
      calc |eval σ P x - ∑ i : Fin M, if i.val < M then
              Q.weights i * ridgeAtom (mollifierSeq σ n) (Q.dirs i) (Q.biases i) x else 0|
          ≤ (M : ℝ) * ((η / 2) / ((M : ℝ) + 1)) := hP x hx
        _ < ((M : ℝ) + 1) * ((η / 2) / ((M : ℝ) + 1)) :=
            mul_lt_mul_of_pos_right (lt_add_one _)
              (div_pos (half_pos hη) (Nat.cast_add_one_pos M))
        _ = η / 2 := mul_div_cancel₀ _ (Nat.cast_add_one_pos M).ne'
    have hQx : |eval (mollifierSeq σ n) Q x - ⟪w, x⟫_ℝ ^ m| < η / 2 := by
      have h := hQ 0 le_rfl x hx
      rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
    calc |eval σ P x - ⟪w, x⟫_ℝ ^ m|
        ≤ |eval σ P x - eval (mollifierSeq σ n) Q x| +
            |eval (mollifierSeq σ n) Q x - ⟪w, x⟫_ℝ ^ m| := abs_sub_le _ _ _
      _ < η / 2 + η / 2 := add_lt_add hP_lt hQx
      _ = η := add_halves η
  obtain ⟨N, P, hP⟩ := exists_eval_sub_lt_of_span_compact hS_approx
    (mvPoly_mem_span_ridgePowers p) (half_pos hε)
  refine ⟨N, P, fun x hx ↦ ?_⟩
  have hpx : |MvPolynomial.eval x.ofLp p - f x| < ε / 2 := by
    have h := hp 0 le_rfl x hx
    rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
  calc |eval σ P x - f x|
      ≤ |eval σ P x - MvPolynomial.eval x.ofLp p| + |MvPolynomial.eval x.ofLp p - f x| :=
        abs_sub_le _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add (hP x hx) hpx
    _ = ε := add_halves ε

/-- **Leshno–Lin–Pinkus–Schocken $C(K)$ universal approximation theorem (`ContinuousOn`).**
Extends `exists_eval_sub_lt_of_continuous` via Tietze extension on `EuclideanSpace ℝ (Fin d)`. -/
theorem exists_eval_sub_lt_of_continuousOn {σ : ℝ → ℝ} (hσ : Continuous σ)
    (hnp : ∀ p : Polynomial ℝ, σ ≠ p.eval)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContinuousOn f K) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (P : Params d N), ∀ x ∈ K, |eval σ P x - f x| < ε := by
  let fK : C(K, ℝ) := ⟨fun x ↦ f x.val, continuousOn_iff_continuous_domRestrict.mp hf⟩
  obtain ⟨g, hg⟩ := fK.exists_restrict_eq hK.isClosed
  obtain ⟨N, P, hP⟩ := exists_eval_sub_lt_of_continuous hσ hnp hK g.continuous hε
  refine ⟨N, P, fun x hx ↦ ?_⟩
  have hgx : g x = f x := congrFun (congrArg DFunLike.coe hg) ⟨x, hx⟩
  rw [← hgx]; exact hP x hx

end UniformUniversalApprox

/-! ### Section 3: Polynomial necessity converses and concrete witnesses -/

section Witnesses

private def relu (t : ℝ) : ℝ := max 0 t

private lemma continuous_relu : Continuous relu := continuous_const.max continuous_id

private lemma relu_not_polynomial (p : Polynomial ℝ) : relu ≠ p.eval := by
  intro heq
  have hroots : Set.Ioo (0 : ℝ) 1 ⊆ ((p - Polynomial.X).roots.toFinset : Set ℝ) ∨
      p = Polynomial.X := by
    by_cases hne : p - Polynomial.X = 0
    · exact Or.inr (sub_eq_zero.mp hne)
    · refine Or.inl fun t ht ↦ ?_
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne,
        Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_X,
        ← congrFun heq t, relu, max_eq_right ht.1.le, sub_self]
  have hp : p = Polynomial.X := by
    rcases hroots with hsub | rfl
    · exact False.elim ((Set.Ioo_infinite zero_lt_one).mono hsub (Finset.finite_toSet _))
    · rfl
  have hneg := congrFun heq (-1)
  rw [hp, Polynomial.eval_X, relu] at hneg
  norm_num at hneg

private def unitStep (t : ℝ) : ℝ := Set.indicator (Ici 0) (fun _ ↦ 1) t

private lemma measurable_unitStep : Measurable unitStep :=
  measurable_const.indicator measurableSet_Ici

private lemma locallyBounded_unitStep :
    ∀ R : ℝ, ∃ M : ℝ, ∀ t ∈ Icc (-R) R, |unitStep t| ≤ M := by
  intro _
  refine ⟨1, fun t _ ↦ ?_⟩
  dsimp only [unitStep]
  by_cases ht : t ∈ Ici 0 <;> simp [ht]

private lemma unitStep_not_ae_polynomial (p : Polynomial ℝ) :
    ¬ (unitStep =ᵐ[volume] p.eval) := by
  intro hae
  have hneg_ae : (0 : Polynomial ℝ).eval =ᵐ[volume.restrict (Ioo (-1 : ℝ) 0)] p.eval := by
    have hsub := ae_restrict_of_ae (s := Ioo (-1 : ℝ) 0) hae
    filter_upwards [hsub, ae_restrict_mem measurableSet_Ioo] with t ht htI
    have h0 : unitStep t = 0 := Set.indicator_of_notMem (not_le.mpr htI.2) _
    simpa [h0] using ht
  have hp0 : p = 0 := by
    by_contra hne
    have hcont : ∀ t ∈ Ioo (-1 : ℝ) 0, (0 : Polynomial ℝ).eval t = p.eval t := by
      intro t ht
      by_contra hne_t
      have hopen : IsOpen (Ioo (-1 : ℝ) 0 ∩ {s | (0 : Polynomial ℝ).eval s ≠ p.eval s}) :=
        isOpen_Ioo.inter (isOpen_ne_fun (0 : Polynomial ℝ).continuous p.continuous)
      have hpos := hopen.measure_pos volume ⟨t, ht, hne_t⟩
      have h0 : volume (Ioo (-1 : ℝ) 0 ∩ {s | (0 : Polynomial ℝ).eval s ≠ p.eval s}) = 0 := by
        have hm := ae_iff.mp hneg_ae
        rw [Measure.restrict_apply (isOpen_ne_fun (0 : Polynomial ℝ).continuous
          p.continuous).measurableSet] at hm
        simpa [inter_comm] using hm
      exact hpos.ne' h0
    have hsub : Ioo (-1 : ℝ) 0 ⊆ (p.roots.toFinset : Set ℝ) := fun t ht ↦ by
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne,
        Polynomial.IsRoot.def, ← hcont t ht, Polynomial.eval_zero]
    exact (Set.Ioo_infinite (by norm_num : (-1 : ℝ) < 0)).mono hsub (Finset.finite_toSet _)
  have hpos_ae : (1 : ℝ) = 0 := by
    have hne0 : volume (Ioo (0 : ℝ) 1) ≠ 0 :=
      (isOpen_Ioo.measure_pos volume ⟨1 / 2, by norm_num, by norm_num⟩).ne'
    have hne_ae : ∃ t ∈ Ioo (0 : ℝ) 1, unitStep t = p.eval t := by
      by_contra h; push Not at h
      have hnull : volume (Ioo (0 : ℝ) 1) = 0 :=
        le_antisymm ((measure_mono fun t ht ↦ h t ht).trans_eq (ae_iff.mp hae)) bot_le
      exact hne0 hnull
    obtain ⟨t, ht, hteq⟩ := hne_ae
    have h1 : unitStep t = 1 := Set.indicator_of_mem ht.1.le _
    rw [h1, hp0, Polynomial.eval_zero] at hteq
    exact hteq
  norm_num at hpos_ae

/-- Positive witness 1: ReLU shallow networks approximate `x ↦ ‖x‖^2` in `L^2` on the unit
closed ball of `EuclideanSpace ℝ (Fin 2)`. -/
theorem witness_relu_approx_sq_fin2_L2 :
    ∃ (N : ℕ) (P : Params 2 N),
      eLpNorm (fun x : EuclideanSpace ℝ (Fin 2) ↦ eval (fun t : ℝ ↦ max 0 t) P x - ‖x‖ ^ 2)
        2 (volume.restrict (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)) < 1 / 10 := by
  let μ : Measure (EuclideanSpace ℝ (Fin 2)) :=
    volume.restrict (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
  have : IsFiniteMeasure μ := ⟨by
    rw [Measure.restrict_apply_univ]
    exact measure_closedBall_lt_top⟩
  have hsupp : IsCompact μ.support :=
    isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 |>.of_isClosed_subset
      μ.isClosed_support
      (Measure.support_restrict_subset.trans <|
        Set.inter_subset_left.trans_eq isClosed_closedBall.closure_eq)
  have hac : μ ≪ volume := Measure.restrict_le_self.absolutelyContinuous
  have hf : MemLp (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2) 2 μ := by
    refine MemLp.of_bound (continuous_norm.pow 2).measurable.aestronglyMeasurable 1 ?_
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hx1 : ‖x‖ ≤ 1 := by simpa [mem_closedBall, dist_zero_right] using hx
    exact pow_le_one₀ (norm_nonneg x) hx1
  exact exists_eval_eLpNorm_sub_lt_of_continuous continuous_relu relu_not_polynomial
    hsupp hac one_le_two (by norm_num) hf (by norm_num)

/-- Positive witness 2: discontinuous unit-step shallow networks approximate `x ↦ x.ofLp 0` in
`L^1` on the unit closed ball of `EuclideanSpace ℝ (Fin 2)`. -/
theorem witness_indicator_approx_coord_fin2_L1 :
    ∃ (N : ℕ) (P : Params 2 N),
      eLpNorm (fun x : EuclideanSpace ℝ (Fin 2) ↦
          eval (Set.indicator (Ici 0) fun _ ↦ (1 : ℝ)) P x - x.ofLp 0)
        1 (volume.restrict (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)) < 1 / 10 := by
  let μ : Measure (EuclideanSpace ℝ (Fin 2)) :=
    volume.restrict (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
  have : IsFiniteMeasure μ := ⟨by
    rw [Measure.restrict_apply_univ]
    exact measure_closedBall_lt_top⟩
  have hsupp : IsCompact μ.support :=
    isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 |>.of_isClosed_subset
      μ.isClosed_support
      (Measure.support_restrict_subset.trans <|
        Set.inter_subset_left.trans_eq isClosed_closedBall.closure_eq)
  have hac : μ ≪ volume := Measure.restrict_le_self.absolutelyContinuous
  have hf : MemLp (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 0) 1 μ := by
    refine MemLp.of_bound
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.measurable.aestronglyMeasurable 1 ?_
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with x hx
    rw [Real.norm_eq_abs]
    have h1 : |x.ofLp 0| ≤ ‖x‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x 0
    exact h1.trans (by simpa [mem_closedBall, dist_zero_right] using hx)
  exact exists_eval_eLpNorm_sub_lt measurable_unitStep locallyBounded_unitStep
    unitStep_not_ae_polynomial hsupp hac le_rfl ENNReal.one_ne_top hf (by norm_num)

private lemma poly_ridge_fin1_eq_sum (p : Polynomial ℝ) (w₀ b : ℝ)
    (x : EuclideanSpace ℝ (Fin 1)) :
    p.eval (w₀ * x.ofLp 0 + b) =
      ∑ i : Fin (p.natDegree + 1),
        (p.comp (Polynomial.C w₀ * Polynomial.X +
            Polynomial.C b)).coeff i.val * x.ofLp 0 ^ i.val := by
  let q : Polynomial ℝ := p.comp (Polynomial.C w₀ * Polynomial.X + Polynomial.C b)
  have hdeg : q.natDegree ≤ p.natDegree := by
    calc q.natDegree
        ≤ p.natDegree * (Polynomial.C w₀ * Polynomial.X + Polynomial.C b).natDegree :=
          Polynomial.natDegree_comp_le
      _ ≤ p.natDegree * 1 := by
          gcongr
          calc (Polynomial.C w₀ * Polynomial.X + Polynomial.C b).natDegree
              ≤ max (Polynomial.C w₀ * Polynomial.X).natDegree (Polynomial.C b).natDegree :=
                Polynomial.natDegree_add_le _ _
            _ ≤ max 1 0 := max_le_max
                ((Polynomial.natDegree_mul_le).trans (by simp)) (by simp)
            _ = 1 := by norm_num
      _ = p.natDegree := mul_one _
  have hcomp : p.eval (w₀ * x.ofLp 0 + b) = q.eval (x.ofLp 0) := by
    simp [q, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul]
  rw [hcomp, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg),
    ← Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ q.coeff i * x.ofLp 0 ^ i)]

private lemma poly_degree_bound_of_sum {k : ℕ} (c : Fin (k + 1) → ℝ) :
    (∑ i : Fin (k + 1), Polynomial.C (c i) * Polynomial.X ^ i.val).natDegree ≤ k := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ ↦ ?_
  calc (Polynomial.C (c i) * Polynomial.X ^ i.val).natDegree
      ≤ (Polynomial.C (c i)).natDegree + (Polynomial.X ^ i.val).natDegree :=
        Polynomial.natDegree_mul_le
    _ ≤ 0 + i.val := add_le_add (by simp) (by simp)
    _ ≤ k := by simpa using Nat.lt_succ_iff.mp i.isLt

private lemma poly_sub_X_pow_succ_ne_zero {k : ℕ} (c : Fin (k + 1) → ℝ) :
    (∑ i : Fin (k + 1), Polynomial.C (c i) * Polynomial.X ^ i.val) -
      Polynomial.X ^ (k + 1) ≠ 0 := by
  intro h0
  let q := ∑ i : Fin (k + 1), Polynomial.C (c i) * Polynomial.X ^ i.val
  have hcoeff : (q - Polynomial.X ^ (k + 1)).coeff (k + 1) = 0 := by
    rw [h0, Polynomial.coeff_zero]
  have hq0 : q.coeff (k + 1) = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le (poly_degree_bound_of_sum c))
  rw [Polynomial.coeff_sub, hq0, Polynomial.coeff_X_pow_self] at hcoeff
  norm_num at hcoeff

/-- Polynomial necessity converse (uniform `C(K)` version): if `σ = p.eval` for a polynomial `p`,
then shallow networks with activation `σ` cannot approximate `x ↦ (x.ofLp 0) ^ (p.natDegree + 1)`
arbitrarily closely in supremum norm on `closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1`. -/
theorem witness_polynomial_not_dense_C (p : Polynomial ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (N : ℕ) (P : Params 1 N),
      ∃ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1,
        ε ≤ |eval p.eval P x - (x.ofLp 0) ^ (p.natDegree + 1)| := by
  let K : Set (EuclideanSpace ℝ (Fin 1)) := closedBall 0 1
  have : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall 0 1)
  let atom (i : Fin (p.natDegree + 1)) : C(K, ℝ) :=
    ⟨fun x ↦ (x.val.ofLp 0) ^ i.val,
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.pow i.val).comp continuous_subtypeVal⟩
  let V : Submodule ℝ C(K, ℝ) := Submodule.span ℝ (Set.range atom)
  let target : C(K, ℝ) :=
    ⟨fun x ↦ (x.val.ofLp 0) ^ (p.natDegree + 1),
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.pow (p.natDegree + 1)).comp
        continuous_subtypeVal⟩
  have ht_notMem : target ∉ V := by
    intro ht
    rw [Submodule.mem_span_range_iff_exists_fun] at ht
    obtain ⟨c, hc⟩ := ht
    let q : Polynomial ℝ :=
      ∑ i : Fin (p.natDegree + 1), Polynomial.C (c i) * Polynomial.X ^ i.val
    have hdiff_ne := poly_sub_X_pow_succ_ne_zero c
    have hsub : Icc (-1 : ℝ) 1 ⊆
        ((q - Polynomial.X ^ (p.natDegree + 1)).roots.toFinset : Set ℝ) := by
      intro t ht
      let xt : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![t]
      have hxt : xt ∈ K := by
        rw [mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
        simpa [xt, Real.norm_eq_abs, abs_sq] using abs_le.mpr ht
      have hev := congrArg (fun f : C(K, ℝ) ↦ f ⟨xt, hxt⟩) hc
      simp only [Finset.sum_apply, FunLike.coe_sum, FunLike.coe_smul, Pi.smul_apply,
        smul_eq_mul] at hev
      change (∑ i : Fin (p.natDegree + 1), c i * (xt.ofLp 0) ^ i.val) =
        (xt.ofLp 0) ^ (p.natDegree + 1) at hev
      have hxt0 : xt.ofLp 0 = t := rfl
      rw [hxt0] at hev
      have hqev : q.eval t = ∑ i : Fin (p.natDegree + 1), c i * t ^ i.val := by
        change Polynomial.evalRingHom t q = _
        simp [q, map_sum, map_mul, map_pow]
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hdiff_ne,
        Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, hqev]
      linarith [hev]
    exact (Set.Icc_infinite (by norm_num : (-1 : ℝ) < 1)).mono hsub (Finset.finite_toSet _)
  have : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ (Set.finite_range atom)
  have hclosed : IsClosed (V : Set C(K, ℝ)) := Submodule.isClosed_of_finiteDimensional V
  obtain ⟨ε, hε_pos, hε⟩ :=
    Metric.mem_nhds_iff.mp (hclosed.isOpen_compl.mem_nhds ht_notMem)
  refine ⟨ε, hε_pos, fun N P ↦ ?_⟩
  let fP : C(K, ℝ) := ⟨fun x ↦ eval p.eval P x.val,
    (continuous_eval p.continuous P).comp continuous_subtypeVal⟩
  have hfP_mem : fP ∈ V := by
    have heq_f : fP = ∑ j : Fin N, P.weights j • ∑ i : Fin (p.natDegree + 1),
        (p.comp (Polynomial.C ((P.dirs j).ofLp 0) * Polynomial.X +
          Polynomial.C (P.biases j))).coeff i.val • atom i := by
      ext ⟨x, hx⟩
      dsimp only [fP, atom]
      simp only [ContinuousMap.coe_mk, FunLike.coe_sum, Finset.sum_apply,
        FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, eval_def, ridgeAtom_def]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      congr 1
      have hinner : ⟪P.dirs j, x⟫_ℝ + P.biases j = (P.dirs j).ofLp 0 * x.ofLp 0 + P.biases j := by
        simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
      rw [hinner, poly_ridge_fin1_eq_sum]
      rfl
    rw [heq_f]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _
      (Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
  have hnot : fP ∉ ball target ε := fun hmem ↦ hε hmem hfP_mem
  have hge : ε ≤ ‖fP - target‖ := by
    rwa [mem_ball, dist_eq_norm, not_lt] at hnot
  by_contra hlt; push Not at hlt
  have hnorm_lt : ‖fP - target‖ < ε := (ContinuousMap.norm_lt_iff _ hε_pos).mpr fun ⟨x, hx⟩ ↦ by
    change |eval p.eval P x - (x.ofLp 0) ^ (p.natDegree + 1)| < ε
    exact hlt x hx
  exact (not_le_of_gt hnorm_lt) hge

private lemma ae_ridge_eq_poly_fin1 {σ : ℝ → ℝ} {p : Polynomial ℝ}
    (hσ_ae : σ =ᵐ[volume] p.eval) (w : EuclideanSpace ℝ (Fin 1)) (b : ℝ) :
    ∃ (c : Fin (p.natDegree + 1) → ℝ),
      ridgeAtom σ w b =ᵐ[volume] fun x ↦ ∑ i : Fin (p.natDegree + 1), c i * x.ofLp 0 ^ i.val := by
  by_cases hw : w.ofLp 0 = 0
  · refine ⟨fun i ↦ if i.val = 0 then σ b else 0, Eventually.of_forall fun x ↦ ?_⟩
    have hinner : ⟪w, x⟫_ℝ + b = b := by
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, hw]
    rw [ridgeAtom_def, hinner]
    change σ b = ∑ i : Fin (p.natDegree + 1), (if i.val = 0 then σ b else 0) * x.ofLp 0 ^ i.val
    rw [Finset.sum_eq_single ⟨0, Nat.succ_pos _⟩]
    · simp
    · intro i _ hi
      have hi0 : i.val ≠ 0 := fun h ↦ hi (Fin.ext h)
      simp [hi0]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  · refine ⟨fun i ↦
        (p.comp (Polynomial.C (w.ofLp 0) * Polynomial.X + Polynomial.C b)).coeff i.val, ?_⟩
    let Z : Set ℝ := {t : ℝ | σ t ≠ p.eval t}
    have hZ0 : volume Z = 0 := ae_iff.mp hσ_ae
    let A : Set ℝ := (fun t : ℝ ↦ w.ofLp 0 * t + b) ⁻¹' Z
    have hA0 : volume A = 0 := by
      change volume ((fun t : ℝ ↦ w.ofLp 0 * t) ⁻¹' ((fun s : ℝ ↦ s + b) ⁻¹' Z)) = 0
      rw [Real.volume_preimage_mul_left hw, measure_preimage_add_right, hZ0, mul_zero]
    let B : Set (Fin 1 → ℝ) := (fun v : Fin 1 → ℝ ↦ v 0) ⁻¹' A
    have hB0 : volume B = 0 := by
      have heqB : B = ⇑(MeasurableEquiv.funUnique (Fin 1) ℝ) ⁻¹' A := by
        ext v; rfl
      rw [heqB]
      exact (volume_preserving_funUnique (Fin 1) ℝ).preimage_null hA0
    let C : Set (EuclideanSpace ℝ (Fin 1)) := WithLp.ofLp ⁻¹' B
    have hC0 : volume C = 0 := (PiLp.volume_preserving_ofLp (Fin 1)).preimage_null hB0
    have hae_C : ∀ᵐ x ∂volume, x ∉ C := ae_iff.mpr (by simpa using hC0)
    filter_upwards [hae_C] with x hx
    have hnotZ : w.ofLp 0 * x.ofLp 0 + b ∉ Z := hx
    have hσ_eq : σ (w.ofLp 0 * x.ofLp 0 + b) = p.eval (w.ofLp 0 * x.ofLp 0 + b) :=
      not_not.mp hnotZ
    have hinner : ⟪w, x⟫_ℝ + b = w.ofLp 0 * x.ofLp 0 + b := by
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
    rw [ridgeAtom_def, hinner, hσ_eq, poly_ridge_fin1_eq_sum]

/-- Polynomial necessity converse (`L^r(μ)` version): if `σ =ᵐ[volume] p.eval` for a polynomial
`p`, then shallow networks with activation `σ` cannot approximate
`x ↦ (x.ofLp 0) ^ (p.natDegree + 1)` arbitrarily closely in `L^r` on
`closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1` (`1 ≤ r ≤ ∞`). -/
theorem witness_polynomial_not_dense_Lp (p : Polynomial ℝ) {σ : ℝ → ℝ}
    (hσ_ae : σ =ᵐ[volume] p.eval) {r : ℝ≥0∞} (hr1 : 1 ≤ r) :
    ∃ ε : ℝ≥0∞, 0 < ε ∧ ∀ (N : ℕ) (P : Params 1 N),
      ε ≤ eLpNorm (fun x : EuclideanSpace ℝ (Fin 1) ↦
        eval σ P x - (x.ofLp 0) ^ (p.natDegree + 1)) r
        (volume.restrict (closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1)) := by
  let K : Set (EuclideanSpace ℝ (Fin 1)) := closedBall 0 1
  let μ : Measure (EuclideanSpace ℝ (Fin 1)) := volume.restrict K
  have : IsFiniteMeasure μ := ⟨by
    rw [Measure.restrict_apply_univ]
    exact measure_closedBall_lt_top⟩
  have : Fact (1 ≤ r) := ⟨hr1⟩
  have hmem_pow (i : ℕ) : MemLp (fun x : EuclideanSpace ℝ (Fin 1) ↦ x.ofLp 0 ^ i) r μ := by
    refine MemLp.of_bound
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.pow i).measurable.aestronglyMeasurable
      1 ?_
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with x hx
    rw [Real.norm_eq_abs, abs_pow]
    have h0 : |x.ofLp 0| ≤ ‖x‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x 0
    have h1 : ‖x‖ ≤ 1 := by simpa [K, mem_closedBall, dist_zero_right] using hx
    exact pow_le_one₀ (abs_nonneg _) (h0.trans h1)
  let atom (i : Fin (p.natDegree + 1)) : Lp ℝ r μ :=
    (hmem_pow i.val).toLp (fun x ↦ x.ofLp 0 ^ i.val)
  let V : Submodule ℝ (Lp ℝ r μ) := Submodule.span ℝ (Set.range atom)
  let target : Lp ℝ r μ :=
    (hmem_pow (p.natDegree + 1)).toLp (fun x ↦ x.ofLp 0 ^ (p.natDegree + 1))
  have ht_notMem : target ∉ V := by
    intro ht
    rw [Submodule.mem_span_range_iff_exists_fun] at ht
    obtain ⟨c, hc⟩ := ht
    let q : Polynomial ℝ :=
      ∑ i : Fin (p.natDegree + 1), Polynomial.C (c i) * Polynomial.X ^ i.val
    have hdiff_ne := poly_sub_X_pow_succ_ne_zero c
    have hcoe_sum : ⇑(∑ i : Fin (p.natDegree + 1), c i • atom i) =ᵐ[μ]
        fun x : EuclideanSpace ℝ (Fin 1) ↦ q.eval (x.ofLp 0) := by
      have hterm (i : Fin (p.natDegree + 1)) :
          ⇑(c i • atom i) =ᵐ[μ] fun x : EuclideanSpace ℝ (Fin 1) ↦ c i * x.ofLp 0 ^ i.val := by
        filter_upwards [Lp.coeFn_smul (c i) (atom i),
          (hmem_pow i.val).coeFn_toLp] with x h1 h2
        rw [h1, Pi.smul_apply, h2, smul_eq_mul]
      classical
      have hsum : ⇑(∑ i : Fin (p.natDegree + 1), c i • atom i) =ᵐ[μ]
          fun x ↦ ∑ i : Fin (p.natDegree + 1), ⇑(c i • atom i) x := by
        filter_upwards [Lp.coeFn_finsetSum Finset.univ fun i ↦ c i • atom i] with x hx
        rw [hx, Finset.sum_apply]
      refine hsum.trans ?_
      filter_upwards [ae_all_iff.mpr hterm] with x hx
      have hqev : q.eval (x.ofLp 0) = ∑ i : Fin (p.natDegree + 1), c i * x.ofLp 0 ^ i.val := by
        change Polynomial.evalRingHom (x.ofLp 0) q = _
        simp [q, map_sum, map_mul, map_pow]
      rw [hqev]
      exact Finset.sum_congr rfl fun i _ ↦ hx i
    have hae_eq : (fun x : EuclideanSpace ℝ (Fin 1) ↦ x.ofLp 0 ^ (p.natDegree + 1)) =ᵐ[μ]
        fun x ↦ q.eval (x.ofLp 0) := by
      have ht_coe := (hmem_pow (p.natDegree + 1)).coeFn_toLp
      change ⇑target =ᵐ[μ] _ at ht_coe
      rw [← hc] at ht_coe
      exact ht_coe.symm.trans hcoe_sum
    have hball_eq : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin 1)) 1,
        x.ofLp 0 ^ (p.natDegree + 1) = q.eval (x.ofLp 0) := by
      intro x hx
      by_contra hne
      let U : Set (EuclideanSpace ℝ (Fin 1)) :=
        ball 0 1 ∩ {y | y.ofLp 0 ^ (p.natDegree + 1) ≠ q.eval (y.ofLp 0)}
      have hU_open : IsOpen U := isOpen_ball.inter (isOpen_ne_fun
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.pow (p.natDegree + 1))
        (q.continuous.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous))
      have hU_pos : 0 < volume U := hU_open.measure_pos volume ⟨x, hx, hne⟩
      have hU_null : volume U = 0 := by
        have hsub : U ⊆ K := inter_subset_left.trans ball_subset_closedBall
        have hS_meas : MeasurableSet
            {y : EuclideanSpace ℝ (Fin 1) | y.ofLp 0 ^ (p.natDegree + 1) ≠ q.eval (y.ofLp 0)} :=
          (isOpen_ne_fun
            ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.pow (p.natDegree + 1))
            (q.continuous.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous)).measurableSet
        have hμ0 : μ {y | y.ofLp 0 ^ (p.natDegree + 1) ≠ q.eval (y.ofLp 0)} = 0 := ae_iff.mp hae_eq
        rw [Measure.restrict_apply hS_meas] at hμ0
        exact measure_mono_null (fun y hy ↦ Set.mem_inter hy.2 (hsub hy)) hμ0
      exact hU_pos.ne' hU_null
    have hsub : Ioo (-1 : ℝ) 1 ⊆
        ((q - Polynomial.X ^ (p.natDegree + 1)).roots.toFinset : Set ℝ) := by
      intro t ht
      let xt : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![t]
      have hxt : xt ∈ ball (0 : EuclideanSpace ℝ (Fin 1)) 1 := by
        rw [mem_ball, dist_zero_right, EuclideanSpace.norm_eq]
        have ht1 : |t| < 1 := abs_lt.mpr ht
        simpa [xt, Real.norm_eq_abs, Real.sqrt_sq_eq_abs] using ht1
      have hev := hball_eq xt hxt
      have hxt0 : xt.ofLp 0 = t := rfl
      rw [hxt0] at hev
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hdiff_ne,
        Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X]
      linarith
    exact (Set.Ioo_infinite (by norm_num : (-1 : ℝ) < 1)).mono hsub (Finset.finite_toSet _)
  have : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ (Set.finite_range atom)
  have hclosed : IsClosed (V : Set (Lp ℝ r μ)) := Submodule.isClosed_of_finiteDimensional V
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.mem_nhds_iff.mp (hclosed.isOpen_compl.mem_nhds ht_notMem)
  refine ⟨ENNReal.ofReal δ, ENNReal.ofReal_pos.mpr hδ_pos, fun N P ↦ ?_⟩
  choose c_j hc_j using fun j : Fin N ↦ ae_ridge_eq_poly_fin1 hσ_ae (P.dirs j) (P.biases j)
  let c : Fin (p.natDegree + 1) → ℝ := fun i ↦ ∑ j : Fin N, P.weights j * c_j j i
  let v : Lp ℝ r μ := ∑ i : Fin (p.natDegree + 1), c i • atom i
  have hv_mem : v ∈ V := Submodule.sum_mem _ fun i _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hnot : v ∉ ball target δ := fun hmem ↦ hδ hmem hv_mem
  have hge : δ ≤ ‖v - target‖ := by
    rwa [mem_ball, dist_eq_norm, not_lt] at hnot
  have hv_ae : ⇑v =ᵐ[μ] eval σ P := by
    have hterm (i : Fin (p.natDegree + 1)) :
        ⇑(c i • atom i) =ᵐ[μ] fun x : EuclideanSpace ℝ (Fin 1) ↦ c i * x.ofLp 0 ^ i.val := by
      filter_upwards [Lp.coeFn_smul (c i) (atom i),
        (hmem_pow i.val).coeFn_toLp] with x h1 h2
      rw [h1, Pi.smul_apply, h2, smul_eq_mul]
    classical
    have hsum : ⇑v =ᵐ[μ] fun x ↦ ∑ i : Fin (p.natDegree + 1), ⇑(c i • atom i) x := by
      filter_upwards [Lp.coeFn_finsetSum Finset.univ fun i ↦ c i • atom i] with x hx
      change ⇑(∑ i : Fin (p.natDegree + 1), c i • atom i) x = _
      rw [hx, Finset.sum_apply]
    have hc_μ (j : Fin N) :
        ridgeAtom σ (P.dirs j) (P.biases j) =ᵐ[μ]
          fun x ↦ ∑ i : Fin (p.natDegree + 1), c_j j i * x.ofLp 0 ^ i.val :=
      ae_restrict_of_ae (hc_j j)
    refine hsum.trans ?_
    filter_upwards [ae_all_iff.mpr hterm, ae_all_iff.mpr hc_μ] with x htx hxσ
    rw [eval_def]
    calc ∑ i : Fin (p.natDegree + 1), ⇑(c i • atom i) x
        = ∑ i : Fin (p.natDegree + 1), (∑ j : Fin N, P.weights j * c_j j i) * x.ofLp 0 ^ i.val :=
          Finset.sum_congr rfl fun i _ ↦ htx i
      _ = ∑ j : Fin N, P.weights j * ∑ i : Fin (p.natDegree + 1), c_j j i * x.ofLp 0 ^ i.val := by
          simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
          exact Finset.sum_comm
      _ = ∑ j : Fin N, P.weights j * ridgeAtom σ (P.dirs j) (P.biases j) x := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hxσ j]
  have heq_elp : eLpNorm (fun x ↦ eval σ P x - (x.ofLp 0) ^ (p.natDegree + 1)) r μ =
      eLpNorm (⇑(v - target)) r μ := by
    refine eLpNorm_congr_ae ?_
    filter_upwards [hv_ae, Lp.coeFn_sub v target, (hmem_pow (p.natDegree + 1)).coeFn_toLp]
      with x h1 h2 h3
    rw [h2, Pi.sub_apply, h1, h3]
  have hnorm_eq : ENNReal.ofReal ‖v - target‖ = eLpNorm (⇑(v - target)) r μ := by
    rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.memLp (v - target)).eLpNorm_lt_top.ne]
  rw [heq_elp, ← hnorm_eq]
  exact ENNReal.ofReal_le_ofReal hge

end Witnesses

end ShallowNetwork

