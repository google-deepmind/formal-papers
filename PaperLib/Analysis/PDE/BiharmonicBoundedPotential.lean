module

public import PaperLib.Analysis.PDE.BiharmonicResolvent

import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.MeasureTheory.Function.Holder
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Trace
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Multilinear
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.Analysis.Sobolev.Wkp.Density
import TauCeti.Analysis.Sobolev.Wkp.Laplacian
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Bounded-Potential Biharmonic Perturbation via Neumann Series (`Lᵖ`, `L¹`, `W^{4,p}`)

Unconditional Neumann-series solvability for the constant-coefficient biharmonic operator perturbed
by a bounded measurable potential `V` (`‖V‖_∞ ≤ M`) in the half-plane `Re λ > 2 C(E) M`, where
`C(E) = biharmonicResolventConst E` is the uniform all-exponent sectorial constant from
`PaperLib.Analysis.PDE.BiharmonicResolvent`.

## Main declarations

- `TauCeti.PDE.potentialMulLp`, `TauCeti.PDE.potentialMulLp_ae`,
  `TauCeti.PDE.opNorm_potentialMulLp_le`:
  bounded multiplication operator by an essentially bounded real potential `V` on `Lᵖ(E, ℂ)`.
- `TauCeti.PDE.existsUnique_biharmonic_add_potential_lp`,
  `TauCeti.PDE.existsUnique_biharmonic_add_potential_l1`:
  unconditional distributional solvability and uniqueness for `Δ² u + λ u + V u = f` in
  `Lᵖ(E, ℂ)` (`1 ≤ p < ∞`, in particular `p = 1`) whenever `λ.re > 0` and `λ.re > 2 C(E) M`.
- `TauCeti.PDE.existsUnique_biharmonic_w4p_real`,
  `TauCeti.PDE.existsUnique_biharmonic_add_potential_w4p_real`:
  real whole-space `W^{4,p}(E)` strong solvability for `1 < p < ∞` and real `λ > 2 C(E) M`.
- `TauCeti.PDE.exists_nontrivial_biharmonic_add_potential_l1_witness`:
  non-vacuity witness on `ℝ` with `V = 1` and Gaussian right-hand side.
-/

@[expose] public section

noncomputable section

namespace TauCeti.PDE

open ContinuousLinearMap Filter InnerProductSpace Laplacian LineDeriv
  MeasureTheory Metric Module Set TopologicalSpace
open scoped ContDiff Distributions ENNReal LineDeriv NNReal Real RealInnerProductSpace
  SchwartzMap Topology

/-! ### Bounded-Potential Perturbation via Neumann Series (`Lᵖ`, `W^{4,p}`, `L¹`) -/

section BoundedPotential

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- `L^∞`-norm bound for `hmem.toLp f` from an a.e. bound `‖f x‖ ≤ M` (`0 ≤ M`). -/
private lemma norm_toLp_top_le_of_ae_bound {F : Type*} [NormedAddCommGroup F] {μ : Measure E}
    {f : E → F} {M : ℝ} (hM : 0 ≤ M) (hf : MemLp f ⊤ μ) (hfb : ∀ᵐ x ∂μ, ‖f x‖ ≤ M) :
    ‖hf.toLp f‖ ≤ M := by
  rw [Lp.norm_def, eLpNorm_congr_ae hf.coeFn_toLp, eLpNorm_exponent_top hf.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal hM (eLpNormEssSup_le_of_ae_bound hfb)

/-- Abstract Neumann-series perturbation lemma: if `‖B‖ * ‖R‖ ≤ 1 / 2` on a Banach space `X`,
then for every `f : X` there is a unique `u = R g` solving `u = R (f - B u)` with `g + B (R g) = f`
and `‖g‖ ≤ 2 * ‖f‖`. -/
private lemma existsUnique_neumann_perturbation {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    (R B : X →L[𝕜] X) (hBR : ‖B‖ * ‖R‖ ≤ 1 / 2) (f : X) :
    ∃ g : X, g + B (R g) = f ∧ ‖g‖ ≤ 2 * ‖f‖ ∧
      ∀ v : X, v = R (f - B v) → v = R g := by
  have hK : ‖-(B.comp R)‖ ≤ 1 / 2 := by
    rw [norm_neg]; exact (ContinuousLinearMap.opNorm_comp_le B R).trans hBR
  let U := Units.oneSub (-(B.comp R)) (lt_of_le_of_lt hK (by norm_num))
  let S : X →L[𝕜] X := ↑U⁻¹
  have h1 : (1 - -(B.comp R)) (S f) = f := by
    have : ((U : X →L[𝕜] X) * S) f = f := by rw [U.mul_inv]; rfl
    exact this
  have hUg : S f + B (R (S f)) = f := by
    simpa only [sub_neg_eq_add, add_apply, one_apply_eq_self,
      ContinuousLinearMap.comp_apply] using h1
  have hSnorm : ‖S f‖ ≤ 2 * ‖f‖ := by
    have hSf : S f = f + (-(B.comp R)) (S f) := by
      rw [sub_apply, one_apply_eq_self] at h1; exact eq_add_of_sub_eq h1
    have hnorm : ‖S f‖ ≤ ‖f‖ + (1 / 2 : ℝ) * ‖S f‖ := by
      calc ‖S f‖ = ‖f + (-(B.comp R)) (S f)‖ := congrArg norm hSf
        _ ≤ ‖f‖ + ‖(-(B.comp R)) (S f)‖ := norm_add_le _ _
        _ ≤ ‖f‖ + ‖-(B.comp R)‖ * ‖S f‖ := by gcongr; exact (-(B.comp R)).le_opNorm _
        _ ≤ ‖f‖ + (1 / 2 : ℝ) * ‖S f‖ := by gcongr
    linarith
  refine ⟨S f, hUg, hSnorm, fun v hv ↦ ?_⟩
  have hdiff : v - R (S f) = R (-(B (v - R (S f)))) := by
    have hf_sub : f - B (R (S f)) = S f := eq_sub_of_add_eq hUg |> Eq.symm
    have hu_eq : R (S f) = R (f - B (R (S f))) := congrArg R hf_sub.symm
    calc v - R (S f) = R (f - B v) - R (f - B (R (S f))) := by rw [← hv, ← hu_eq]
      _ = R ((f - B v) - (f - B (R (S f)))) := (map_sub R _ _).symm
      _ = R (-(B (v - R (S f)))) := by congr 1; rw [map_sub]; abel
  have hnorm_diff : ‖v - R (S f)‖ ≤ (1 / 2 : ℝ) * ‖v - R (S f)‖ := by
    calc ‖v - R (S f)‖ = ‖R (-(B (v - R (S f))))‖ := congrArg norm hdiff
      _ ≤ ‖R‖ * ‖B (v - R (S f))‖ := by rw [← norm_neg (B _)]; exact R.le_opNorm _
      _ ≤ ‖R‖ * (‖B‖ * ‖v - R (S f)‖) := by gcongr; exact B.le_opNorm _
      _ = (‖B‖ * ‖R‖) * ‖v - R (S f)‖ := by ring
      _ ≤ (1 / 2 : ℝ) * ‖v - R (S f)‖ := by gcongr
  exact sub_eq_zero.1 (norm_le_zero_iff.1 (by linarith [norm_nonneg (v - R (S f))]))

/-- Multiplication by a bounded measurable real potential `V` on `Lp ℂ p volume` (`1 ≤ p`). -/
def potentialMulLp (p : ℝ≥0∞) [Fact (1 ≤ p)] {V : E → ℝ} {M : ℝ}
    (hVm : AEStronglyMeasurable V volume) (hVb : ∀ᵐ x ∂(volume : Measure E), ‖V x‖ ≤ M) :
    Lp ℂ p (volume : Measure E) →L[ℂ] Lp ℂ p (volume : Measure E) :=
  (ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] ℂ →L[ℂ] ℂ).holderL volume ⊤ p p
    ((memLp_top_of_bound (Complex.continuous_ofReal.comp_aestronglyMeasurable hVm) M
      (hVb.mono fun x hx ↦ by simpa using hx)).toLp _)

/-- `potentialMulLp` acts pointwise by `(V x : ℂ) * f x` almost everywhere. -/
theorem potentialMulLp_ae {p : ℝ≥0∞} [Fact (1 ≤ p)] {V : E → ℝ} {M : ℝ}
    (hVm : AEStronglyMeasurable V volume) (hVb : ∀ᵐ x ∂(volume : Measure E), ‖V x‖ ≤ M)
    (f : Lp ℂ p (volume : Measure E)) :
    (potentialMulLp p hVm hVb f : E → ℂ) =ᵐ[volume] fun x ↦ (V x : ℂ) * f x := by
  have hmem := memLp_top_of_bound (Complex.continuous_ofReal.comp_aestronglyMeasurable hVm) M
    (hVb.mono fun x hx ↦ by simpa using hx)
  filter_upwards [(ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] ℂ →L[ℂ] ℂ).coeFn_holder (r := p)
    (hmem.toLp _) f, hmem.coeFn_toLp] with x hx hVx
  simp [potentialMulLp, hx, hVx]

/-- Operator-norm bound `‖potentialMulLp p hVm hVb‖ ≤ M` for `0 ≤ M`. -/
theorem opNorm_potentialMulLp_le {p : ℝ≥0∞} [Fact (1 ≤ p)] {V : E → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hVm : AEStronglyMeasurable V volume) (hVb : ∀ᵐ x ∂(volume : Measure E), ‖V x‖ ≤ M) :
    ‖potentialMulLp p hVm hVb‖ ≤ M := by
  refine ContinuousLinearMap.opNorm_le_bound _ hM fun f ↦ ?_
  have hmem := memLp_top_of_bound (Complex.continuous_ofReal.comp_aestronglyMeasurable hVm) M
    (hVb.mono fun x hx ↦ by simpa using hx)
  have hnorm_top : ‖hmem.toLp (fun x ↦ (V x : ℂ))‖ ≤ M :=
    norm_toLp_top_le_of_ae_bound hM hmem (hVb.mono fun x hx ↦ by simpa using hx)
  calc ‖potentialMulLp p hVm hVb f‖
      ≤ ‖(ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] ℂ →L[ℂ] ℂ)‖ *
          ‖hmem.toLp (fun x ↦ (V x : ℂ))‖ * ‖f‖ :=
        ContinuousLinearMap.norm_holder_apply_apply_le _ _ _
    _ ≤ 1 * M * ‖f‖ := by gcongr; exact ContinuousLinearMap.opNorm_lsmul_le
    _ = M * ‖f‖ := by rw [one_mul]

/-- **Unconditional `Lᵖ` (`1 ≤ p < ∞`) solvability for `Δ² + V + λ` with bounded potential.** -/
theorem existsUnique_biharmonic_add_potential_lp {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {V : E → ℝ} {M : ℝ} (hM : 0 ≤ M) (hVm : AEStronglyMeasurable V volume)
    (hVb : ∀ᵐ x ∂(volume : Measure E), ‖V x‖ ≤ M)
    {lam : ℂ} (hlam_re : 0 < lam.re) (hlam_big : 2 * biharmonicResolventConst E * M < lam.re)
    (f : Lp ℂ p (volume : Measure E)) :
    ∃! u : Lp ℂ p (volume : Measure E),
      (∀ φ : 𝓓((⊤ : Opens E), ℝ),
        (∫ x, (Δ (Δ (φ : E → ℝ)) x : ℝ) • u x) +
          (lam • ∫ x, (φ : E → ℝ) x • u x) +
          (∫ x, (φ : E → ℝ) x • (potentialMulLp p hVm hVb u x)) =
        ∫ x, (φ : E → ℝ) x • f x) ∧
      ‖lam‖ * ‖u‖ ≤ 2 * biharmonicResolventConst E * ‖f‖ := by
  have hlam_ne : lam ≠ 0 := fun h ↦ by simp [h] at hlam_re
  have hnorm_pos : 0 < ‖lam‖ := lt_of_lt_of_le hlam_re (Complex.re_le_norm lam)
  set R := biharmonicResolventLp (E := E) p lam
  set B := potentialMulLp (E := E) p hVm hVb
  have hR_le : ‖R‖ ≤ biharmonicResolventConst E / ‖lam‖ :=
    opNorm_biharmonicResolventLp_le hp hlam_re.le hlam_ne
  have hBR : ‖B‖ * ‖R‖ ≤ 1 / 2 := by
    calc ‖B‖ * ‖R‖ ≤ M * (biharmonicResolventConst E / ‖lam‖) :=
          mul_le_mul (opNorm_potentialMulLp_le hM hVm hVb) hR_le (norm_nonneg _) hM
      _ ≤ 1 / 2 := by
          rw [mul_div_assoc', div_le_iff₀ hnorm_pos]
          nlinarith [biharmonicResolventConst_pos (E := E), Complex.re_le_norm lam]
  obtain ⟨g, hUg, hg_norm, huniq⟩ := existsUnique_neumann_perturbation R B hBR f
  refine ⟨R g, ⟨fun φ ↦ ?_, ?_⟩, fun v ⟨hv_sol, _⟩ ↦ huniq v ?_⟩
  · have hdist : (∫ x, (Δ (Δ (φ : E → ℝ)) x : ℝ) • R g x) +
        (lam • ∫ x, (φ : E → ℝ) x • R g x) = ∫ x, (φ : E → ℝ) x • g x :=
      integral_laplacian_laplacian_smul_biharmonicResolventLp hp hlam_re.le hlam_ne g φ
    calc (∫ x, (Δ (Δ (φ : E → ℝ)) x : ℝ) • R g x) + (lam • ∫ x, (φ : E → ℝ) x • R g x) +
            (∫ x, (φ : E → ℝ) x • (B (R g) x))
        = (∫ x, (φ : E → ℝ) x • g x) + ∫ x, (φ : E → ℝ) x • (B (R g) x) := by rw [hdist]
      _ = ∫ x, (φ : E → ℝ) x • g x + (φ : E → ℝ) x • (B (R g) x) :=
          (integral_add
            (φ.integrable_smul (((Lp.memLp g).locallyIntegrable
              (Fact.out : 1 ≤ p)).locallyIntegrableOn _))
            (φ.integrable_smul (((Lp.memLp (B (R g))).locallyIntegrable
              (Fact.out : 1 ≤ p)).locallyIntegrableOn _))).symm
      _ = ∫ x, (φ : E → ℝ) x • f x := by
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_add g (B (R g))] with x hx
          have hx' : g x + B (R g) x = (g + B (R g)) x := hx.symm
          rw [← smul_add, hx', hUg]
  · have hCpos : 0 ≤ biharmonicResolventConst E / ‖lam‖ :=
      div_nonneg biharmonicResolventConst_pos.le hnorm_pos.le
    calc ‖lam‖ * ‖R g‖ ≤ ‖lam‖ * (‖R‖ * ‖g‖) :=
          mul_le_mul_of_nonneg_left (R.le_opNorm g) hnorm_pos.le
      _ ≤ ‖lam‖ * ((biharmonicResolventConst E / ‖lam‖) * (2 * ‖f‖)) := by gcongr
      _ = 2 * biharmonicResolventConst E * ‖f‖ := by field_simp [hnorm_pos.ne']
  · refine eq_biharmonicResolventLp_of_forall_integral hp hlam_re.le hlam_ne fun φ ↦ ?_
    have hsub : ∫ x, (φ : E → ℝ) x • (f - B v) x =
        (∫ x, (φ : E → ℝ) x • f x) - ∫ x, (φ : E → ℝ) x • B v x := by
      rw [← integral_sub
        (φ.integrable_smul (((Lp.memLp f).locallyIntegrable
          (Fact.out : 1 ≤ p)).locallyIntegrableOn _))
        (φ.integrable_smul (((Lp.memLp (B v)).locallyIntegrable
          (Fact.out : 1 ≤ p)).locallyIntegrableOn _))]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub f (B v)] with x hx
      rw [show (f - B v) x = f x - B v x from hx, smul_sub]
    rw [hsub]
    exact eq_sub_of_add_eq (hv_sol φ)

/-- **Unconditional `L¹` solvability for `Δ² + V + λ` with bounded potential `V`.** -/
theorem existsUnique_biharmonic_add_potential_l1
    {V : E → ℝ} {M : ℝ} (hM : 0 ≤ M) (hVm : AEStronglyMeasurable V volume)
    (hVb : ∀ᵐ x ∂(volume : Measure E), ‖V x‖ ≤ M)
    {lam : ℂ} (hlam_re : 0 < lam.re) (hlam_big : 2 * biharmonicResolventConst E * M < lam.re)
    (f : Lp ℂ 1 (volume : Measure E)) :
    ∃! u : Lp ℂ 1 (volume : Measure E),
      (∀ φ : 𝓓((⊤ : Opens E), ℝ),
        (∫ x, (Δ (Δ (φ : E → ℝ)) x : ℝ) • u x) +
          (lam • ∫ x, (φ : E → ℝ) x • u x) +
          (∫ x, (φ : E → ℝ) x • (potentialMulLp 1 hVm hVb u x)) =
        ∫ x, (φ : E → ℝ) x • f x) ∧
      ‖lam‖ * ‖u‖ ≤ 2 * biharmonicResolventConst E * ‖f‖ :=
  existsUnique_biharmonic_add_potential_lp (p := 1) ENNReal.one_ne_top hM hVm hVb hlam_re hlam_big f

/-- Symmetry of the iterated Laplacian against a compactly supported test function. -/
private lemma integral_laplacian_laplacian_smul_eq_of_contDiff {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {u : E → F} (hu : ContDiff ℝ 4 u) (φ : 𝓓((⊤ : Opens E), ℝ)) :
    ∫ x, (Δ (Δ (φ : E → ℝ)) x : ℝ) • u x = ∫ x, (φ : E → ℝ) x • Δ (Δ u) x := by
  let Δφ : 𝓓((⊤ : Opens E), ℝ) :=
    ⟨Δ (φ : E → ℝ), φ.contDiff.laplacian (by simp), φ.hasCompactSupport.laplacian,
      fun _ _ ↦ trivial⟩
  exact ((hu.of_le (by norm_num)).contDiffOn.integral_laplacian_smul_eq_integral_smul_laplacian
    (μ := (volume : Measure E)) Δφ).trans
    ((hu.laplacian (by norm_num)).contDiffOn.integral_laplacian_smul_eq_integral_smul_laplacian
      (μ := (volume : Measure E)) φ)

/-- Helper: `Δ² φ` as a test function on `⊤`. -/
private def laplacianLaplacianTest (φ : 𝓓((⊤ : Opens E), ℝ)) : 𝓓((⊤ : Opens E), ℝ) :=
  ⟨Δ (Δ (φ : E → ℝ)), (φ.contDiff.laplacian (m := (∞ : ℕ∞ω)) (by simp)).laplacian (by simp),
    φ.hasCompactSupport.laplacian.laplacian, fun _ _ ↦ trivial⟩

/-- Every iterated derivative of a real Schwartz function lies in `Lᵖ(volume)`. -/
private lemma memLp_iteratedFDeriv_schwartz (w : 𝓢(E, ℝ)) (k : ℕ) {p : ℝ≥0∞} (hp : p ≠ 0) :
    MemLp (iteratedFDeriv ℝ k (w : E → ℝ)) p volume := by
  set b := stdOrthonormalBasis ℝ E
  refine MemLp.mono' (g := fun x : E ↦ ∑ r : Fin k → Fin (finrank ℝ E),
      ‖(∂^{fun j ↦ b (r j)} w : 𝓢(E, ℝ)) x‖)
    (memLp_finsetSum Finset.univ fun r _ ↦
      ((∂^{fun j ↦ b (r j)} w : 𝓢(E, ℝ)).memLp p hp volume).norm)
    ((w.smooth ⊤).continuous_iteratedFDeriv (by simp)).aestronglyMeasurable
    (ae_of_all _ fun x ↦
      ((iteratedFDeriv ℝ k (w : E → ℝ) x).opNorm_le_sum_norm_apply_orthonormalBasis
        (fun _ ↦ b)).trans_eq (Finset.sum_congr (by ext; simp) fun r _ ↦ by
          rw [← SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv]))

/-- Lift a real Schwartz function `w` to `W^{4,p}(E)` with `biharmonicWeakLp p u = Δ² w` a.e. -/
private lemma exists_wkp_of_schwartz_real {p : ℝ≥0∞} [Fact (1 ≤ p)] (w : 𝓢(E, ℝ)) :
    ∃ u : Wkp (volume : Measure E) ⊤ p 4,
      (Wkp.value 4 u : E → ℝ) =ᵐ[(volume : Measure E).restrict ((⊤ : Opens E) : Set E)]
        (w : E → ℝ) ∧
      (biharmonicWeakLp p u : E → ℝ) =ᵐ[(volume : Measure E).restrict ((⊤ : Opens E) : Set E)]
        Δ (Δ (w : E → ℝ)) := by
  have hvol : (volume : Measure E).restrict ((⊤ : Opens E) : Set E) = volume := by
    rw [Opens.coe_top, Measure.restrict_univ]
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  obtain ⟨u, hu⟩ := Wkp.exists_value_ae_eq_of_contDiffOn (mu := (volume : Measure E))
    (Omega := ⊤) (p := p) 4 (w.smooth 4).contDiffOn
    (fun i _ ↦ by rw [hvol]; exact memLp_iteratedFDeriv_schwartz w i hp0)
  refine ⟨u, hu, ?_⟩
  rw [biharmonicWeakLp_apply]
  filter_upwards [(biharmonicContraction E).coeFn_compLpL (Wkp.iteratedGradient 3 u),
    Wkp.iteratedGradient_ae_eq_of_contDiffOn 3 u (w.smooth 4).contDiffOn hu] with x hx h3x
  rw [hx, h3x]
  have hcd4 : ContDiff ℝ 4 (w : E → ℝ) := w.smooth 4
  set b := stdOrthonormalBasis ℝ E
  have hΔ : Δ (w : E → ℝ) = fun y ↦ traceCLM ℝ E (iteratedGradientChain (w : E → ℝ) 1 y) :=
    funext fun y ↦ (TauCeti.laplacian_eq_trace_iteratedGradientChain_one (w : E → ℝ) y).trans
      (traceCLM_apply _).symm
  have h1 : ContDiff ℝ 2 (iteratedGradientChain (w : E → ℝ) 1) :=
    contDiff_iff_contDiffAt.mpr fun y ↦
      contDiffAt_iteratedGradientChain hcd4.contDiffAt 1 (by norm_num)
  have h2 : ContDiff ℝ 1 (iteratedGradientChain (w : E → ℝ) 2) :=
    contDiff_iff_contDiffAt.mpr fun y ↦
      contDiffAt_iteratedGradientChain hcd4.contDiffAt 2 (by norm_num)
  let compL : (E →L[ℝ] IteratedGradient E 1) →L[ℝ] (E →L[ℝ] ℝ) :=
    ContinuousLinearMap.compL ℝ E (IteratedGradient E 1) ℝ (traceCLM ℝ E)
  have hfd1 : fderiv ℝ (fun y ↦ traceCLM ℝ E (iteratedGradientChain (w : E → ℝ) 1 y)) =
      fun y ↦ (traceCLM ℝ E).comp (iteratedGradientChain (w : E → ℝ) 2 y) := funext fun y ↦ by
    simpa [Function.comp_def, iteratedGradientChain_succ] using
      ((traceCLM ℝ E).hasFDerivAt.comp y (h1.differentiable (by norm_num) y).hasFDerivAt).fderiv
  have hfd2 : fderiv ℝ (fun y ↦ (traceCLM ℝ E).comp (iteratedGradientChain (w : E → ℝ) 2 y)) x =
      compL.comp (iteratedGradientChain (w : E → ℝ) 3 x) := by
    simpa [compL, Function.comp_def, iteratedGradientChain_succ] using
      (compL.hasFDerivAt.comp x (h2.differentiable (by norm_num) x).hasFDerivAt).fderiv
  have hΔ_diff : DifferentiableAt ℝ (fderiv ℝ (Δ (w : E → ℝ))) x := by
    rw [hΔ, hfd1]; exact compL.differentiableAt.comp x (h2.differentiable (by norm_num) x)
  rw [laplacian_eq_sum_fderiv_fderiv_apply b hΔ_diff, biharmonicContraction_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hinner : fderiv ℝ (fun y ↦ fderiv ℝ (Δ (w : E → ℝ)) y (b i)) x (b i) =
      fderiv ℝ (fderiv ℝ (Δ (w : E → ℝ))) x (b i) (b i) := by
    rw [fderiv_clm_apply hΔ_diff (differentiableAt_const _)]; simp
  rw [hinner, hΔ, hfd1, hfd2, ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.comp_apply, traceCLM_apply, LinearMap.trace_eq_sum_inner _ b]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [real_inner_comm]; rfl

/-- Integration by parts for `biharmonicWeakLp p` on `W^{4,p}(E)` (`1 ≤ p < ∞`). -/
private lemma integral_laplacian_laplacian_smul_wkp {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ⊤)
    (w : Wkp (volume : Measure E) ⊤ p 4) (φ : 𝓓((⊤ : Opens E), ℝ)) :
    ∫ x, (Δ (Δ (φ : E → ℝ)) x : ℝ) • (Wkp.value 4 w x) =
      ∫ x, (φ : E → ℝ) x • (biharmonicWeakLp p w x) := by
  classical
  have hvol : (volume : Measure E).restrict ((⊤ : Opens E) : Set E) = volume := by
    rw [Opens.coe_top, Measure.restrict_univ]
  let q : ℝ≥0∞ := p.conjExponent
  have : p.HolderConjugate q := ENNReal.HolderConjugate.conjExponent (Fact.out : 1 ≤ p)
  have : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
  have hφ_m : MemLp (φ : E → ℝ) q ((volume : Measure E).restrict ((⊤ : Opens E) : Set E)) := by
    rw [hvol]; exact φ.contDiff.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport
  have hΔ2φ_m : MemLp (Δ (Δ (φ : E → ℝ))) q
      ((volume : Measure E).restrict ((⊤ : Opens E) : Set E)) := by
    rw [hvol]; exact (laplacianLaplacianTest φ).contDiff.continuous.memLp_of_hasCompactSupport
      (laplacianLaplacianTest φ).hasCompactSupport
  let L₁ : Wkp (volume : Measure E) ⊤ p 4 →L[ℝ] ℝ :=
    ((ContinuousLinearMap.mul ℝ ℝ).lpPairing _ q p (hΔ2φ_m.toLp _)).comp (Wkp.valueL 4)
  let L₂ : Wkp (volume : Measure E) ⊤ p 4 →L[ℝ] ℝ :=
    ((ContinuousLinearMap.mul ℝ ℝ).lpPairing _ q p (hφ_m.toLp _)).comp (biharmonicWeakLp p)
  have hL₁ : ∀ z : Wkp (volume : Measure E) ⊤ p 4,
      L₁ z = ∫ x, (Δ (Δ (φ : E → ℝ)) x : ℝ) • (Wkp.value 4 z x) := fun z ↦ by
    change (ContinuousLinearMap.mul ℝ ℝ).lpPairing _ q p (hΔ2φ_m.toLp _) (Wkp.valueL 4 z) = _
    rw [ContinuousLinearMap.lpPairing_eq_integral, Wkp.valueL_apply]
    have h1 : ∫ x in ((⊤ : Opens E) : Set E),
        (ContinuousLinearMap.mul ℝ ℝ ((hΔ2φ_m.toLp _) x)) (Wkp.value 4 z x) =
        ∫ x in ((⊤ : Opens E) : Set E), (Δ (Δ (φ : E → ℝ)) x : ℝ) • Wkp.value 4 z x :=
      integral_congr_ae (hΔ2φ_m.coeFn_toLp.mono fun x hx ↦ by
        change ((hΔ2φ_m.toLp _) x) * (Wkp.value 4 z x) =
          (Δ (Δ (φ : E → ℝ)) x : ℝ) • Wkp.value 4 z x
        rw [hx, smul_eq_mul])
    exact h1.trans (by simp only [Opens.coe_top, Measure.restrict_univ])
  have hL₂ : ∀ z : Wkp (volume : Measure E) ⊤ p 4,
      L₂ z = ∫ x, (φ : E → ℝ) x • (biharmonicWeakLp p z x) := fun z ↦ by
    change (ContinuousLinearMap.mul ℝ ℝ).lpPairing _ q p (hφ_m.toLp _) (biharmonicWeakLp p z) = _
    rw [ContinuousLinearMap.lpPairing_eq_integral]
    have h1 : ∫ x in ((⊤ : Opens E) : Set E),
        (ContinuousLinearMap.mul ℝ ℝ ((hφ_m.toLp _) x)) (biharmonicWeakLp p z x) =
        ∫ x in ((⊤ : Opens E) : Set E), (φ : E → ℝ) x • biharmonicWeakLp p z x :=
      integral_congr_ae (hφ_m.coeFn_toLp.mono fun x hx ↦ by
        change ((hφ_m.toLp _) x) * (biharmonicWeakLp p z x) =
          (φ : E → ℝ) x • biharmonicWeakLp p z x
        rw [hx, smul_eq_mul])
    exact h1.trans (by simp only [Opens.coe_top, Measure.restrict_univ])
  rw [← hL₁, ← hL₂]
  refine (Wkp.denseRange_ofTestFunctionₗ_top hp_top 4).induction_on w
    (isClosed_eq L₁.continuous L₂.continuous) fun ψ ↦ ?_
  rw [hL₁, hL₂]
  have hval : (Wkp.value 4 (Wkp.ofTestFunctionₗ (mu := volume) (p := p) 4 ψ) : E → ℝ) =ᵐ[volume]
      (ψ : E → ℝ) := by
    rw [Wkp.value_ofTestFunctionₗ]
    exact (testFunctionLp_apply_ae p ψ).filter_mono (le_of_eq (by rw [hvol]))
  have hbih : (biharmonicWeakLp p (Wkp.ofTestFunctionₗ (mu := volume) (p := p) 4 ψ) : E → ℝ)
      =ᵐ[volume] Δ (Δ (ψ : E → ℝ)) :=
    (biharmonicWeakLp_ofTestFunctionₗ_ae_eq ψ).filter_mono (le_of_eq (by rw [hvol]))
  rw [integral_congr_ae (hval.mono fun x hx ↦ congrArg ((Δ (Δ (φ : E → ℝ)) x : ℝ) • ·) hx),
    integral_congr_ae (hbih.mono fun x hx ↦ congrArg ((φ : E → ℝ) x • ·) hx)]
  exact integral_laplacian_laplacian_smul_eq_of_contDiff (ψ.contDiff.of_le (by norm_num)) φ

/-- Real all-exponent biharmonic resolvent specialization using `biharmonicResolventConst E`. -/
private lemma biharmonicResolventConst_real_zero_le {lam : ℝ} (hlam : 0 < lam) {p : ℝ≥0∞}
    (hp : 1 ≤ p) (u : 𝓢(E, ℝ)) :
    ENNReal.ofReal lam * eLpNorm (u : E → ℝ) p volume ≤
      ENNReal.ofReal (biharmonicResolventConst E) *
        eLpNorm (Δ (Δ (u : E → ℝ)) + lam • (u : E → ℝ)) p volume :=
  (biharmonicResolventConst_spec_real (E := E) hlam hp u).1

/-- **Real whole-space `W^{4,p}(E)` lifting of the biharmonic resolvent** for `1 < p < ∞` and
real `lam > 0`. -/
theorem existsUnique_biharmonic_w4p_real [Nontrivial E] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ⊤) {lam : ℝ} (hlam : 0 < lam)
    (f : Lp ℝ p ((volume : Measure E).restrict ((⊤ : Opens E) : Set E))) :
    (∃! u : Wkp (volume : Measure E) ⊤ p 4,
      biharmonicWeakLp p u + lam • Wkp.value 4 u = f) ∧
    ∀ u : Wkp (volume : Measure E) ⊤ p 4,
      biharmonicWeakLp p u + lam • Wkp.value 4 u = f →
      lam * ‖Wkp.value 4 u‖ ≤ biharmonicResolventConst E * ‖f‖ := by
  have hvol : (volume : Measure E).restrict ((⊤ : Opens E) : Set E) = volume := by
    rw [Opens.coe_top, Measure.restrict_univ]
  obtain ⟨C_w4p, hC_w4p_pos, hC_w4p⟩ :=
    exists_norm_wkp_four_le_mul_add_biharmonic (V := E) (p := p) hp hp_top
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hmem_μ : ∀ g : 𝓢(E, ℝ),
      MemLp (g : E → ℝ) p ((volume : Measure E).restrict ((⊤ : Opens E) : Set E)) := fun g ↦ by
    rw [hvol]; exact g.memLp p hp0 volume
  let toLpμ : 𝓢(E, ℝ) → Lp ℝ p ((volume : Measure E).restrict ((⊤ : Opens E) : Set E)) :=
    fun g ↦ (hmem_μ g).toLp g
  have hnorm_toLpμ : ∀ g : 𝓢(E, ℝ), ‖toLpμ g‖ = ‖g.toLp p volume‖ := fun g ↦ by
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (hmem_μ g).coeFn_toLp,
      eLpNorm_congr_ae (g.coeFn_toLp hp0 volume), hvol]
  have htoW4p : ∀ g : 𝓢(E, ℝ), ∃ u : Wkp (volume : Measure E) ⊤ p 4,
      (Wkp.value 4 u : E → ℝ) =ᵐ[(volume : Measure E).restrict ((⊤ : Opens E) : Set E)]
        (biharmonicResolventSchwartzReal lam g : E → ℝ) ∧
      biharmonicWeakLp p u + lam • Wkp.value 4 u = toLpμ g := fun g ↦ by
    obtain ⟨u, hu, hΔ2⟩ :=
      exists_wkp_of_schwartz_real (p := p) (biharmonicResolventSchwartzReal lam g)
    refine ⟨u, hu, Lp.ext ?_⟩
    filter_upwards [Lp.coeFn_add (biharmonicWeakLp p u) (lam • Wkp.value 4 u),
      Lp.coeFn_smul lam (Wkp.value 4 u), hΔ2, hu, (hmem_μ g).coeFn_toLp] with
      x hadd hsmul hΔx hux hgx
    rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, hΔx, hux, hgx]
    set w := biharmonicResolventSchwartzReal lam g
    have hinv : Δ (Δ w) + lam • w = g :=
      laplacian_laplacian_biharmonicResolventSchwartzReal_add hlam g
    have hΔw : (⇑(Δ w : 𝓢(E, ℝ)) : E → ℝ) = Δ (w : E → ℝ) := funext (SchwartzMap.laplacian_apply w)
    have hx := congrFun (congrArg DFunLike.coe hinv) x
    simpa only [add_apply, smul_apply, SchwartzMap.laplacian_apply, hΔw] using hx
  have hval_bd : ∀ g : 𝓢(E, ℝ), ∀ u : Wkp (volume : Measure E) ⊤ p 4,
      (Wkp.value 4 u : E → ℝ) =ᵐ[(volume : Measure E).restrict ((⊤ : Opens E) : Set E)]
        (biharmonicResolventSchwartzReal lam g : E → ℝ) →
      lam * ‖Wkp.value 4 u‖ ≤ biharmonicResolventConst E * ‖toLpμ g‖ := fun g u hu ↦ by
    set w := biharmonicResolventSchwartzReal lam g
    have hnorm_u : ‖Wkp.value 4 u‖ = ‖w.toLp p volume‖ := by
      rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hu, hvol,
        eLpNorm_congr_ae (w.coeFn_toLp hp0 volume)]
    rw [hnorm_u, hnorm_toLpμ, SchwartzMap.norm_toLp, SchwartzMap.norm_toLp]
    have hspec := biharmonicResolventConst_real_zero_le hlam (Fact.out : 1 ≤ p) w
    have hg_eq : Δ (Δ (w : E → ℝ)) + lam • (w : E → ℝ) = (g : E → ℝ) := by
      have hinv : Δ (Δ w) + lam • w = g :=
        laplacian_laplacian_biharmonicResolventSchwartzReal_add hlam g
      have hΔw : (⇑(Δ w : 𝓢(E, ℝ)) : E → ℝ) = Δ (w : E → ℝ) :=
        funext (SchwartzMap.laplacian_apply w)
      ext x
      have hx := congrFun (congrArg DFunLike.coe hinv) x
      simpa only [Pi.add_apply, Pi.smul_apply, add_apply, smul_apply,
        SchwartzMap.laplacian_apply, hΔw] using hx
    rw [hg_eq] at hspec
    have hto := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (g.eLpNorm_lt_top p volume).ne) hspec
    rwa [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hlam.le,
      ENNReal.toReal_ofReal biharmonicResolventConst_pos.le] at hto
  have hgn_exists : ∀ n : ℕ, ∃ g : 𝓢(E, ℝ), dist (toLpμ g) f < 1 / ((n : ℝ) + 1) := fun n ↦ by
    have hf_mem : MemLp (f : E → ℝ) p volume := by
      simpa [Opens.coe_top, Measure.restrict_univ] using Lp.memLp f
    obtain ⟨g, hg⟩ := Metric.denseRange_iff.1
      (SchwartzMap.denseRange_toLpCLM (E := E) (F := ℝ) (μ := volume) hp_top)
      (hf_mem.toLp f) (1 / ((n : ℝ) + 1)) (by positivity)
    refine ⟨g, ?_⟩
    rw [dist_comm, dist_eq_norm, Lp.norm_def, eLpNorm_congr_ae (Lp.coeFn_sub f (toLpμ g))]
    have hsub_eq : eLpNorm (⇑f - ⇑(toLpμ g)) p
        ((volume : Measure E).restrict ((⊤ : Opens E) : Set E)) =
        eLpNorm (fun x ↦ (hf_mem.toLp f) x - (g.toLp p volume) x) p volume := by
      have h1 : eLpNorm (⇑f - ⇑(toLpμ g)) p
          ((volume : Measure E).restrict ((⊤ : Opens E) : Set E)) =
          eLpNorm (⇑f - ⇑(toLpμ g)) p volume := by simp only [Opens.coe_top, Measure.restrict_univ]
      rw [h1]; refine eLpNorm_congr_ae ?_
      filter_upwards [(hmem_μ g).coeFn_toLp.filter_mono (le_of_eq (by rw [hvol])),
        g.coeFn_toLp hp0 volume, hf_mem.coeFn_toLp] with x h1g h2g h3f
      change f x - ((hmem_μ g).toLp g) x = (hf_mem.toLp f) x - (g.toLp p volume) x
      rw [h1g, h2g, h3f]
    rw [hsub_eq]
    rwa [dist_eq_norm, SchwartzMap.toLpCLM_apply, Lp.norm_def,
      eLpNorm_congr_ae (Lp.coeFn_sub (hf_mem.toLp f) (g.toLp p volume))] at hg
  choose gn hgn_dist using hgn_exists
  have hgn_tend : Tendsto (fun n ↦ toLpμ (gn n)) atTop (𝓝 f) := by
    rw [Metric.tendsto_atTop]; intro ε hε; obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    exact ⟨N, fun n hn ↦ (hgn_dist n).trans_le
      ((one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hn)).trans
        hN.le)⟩
  choose un hun_ae hun_eq using fun n ↦ htoW4p (gn n)
  have hval_sub : ∀ w₁ w₂ : Wkp (volume : Measure E) ⊤ p 4,
      Wkp.value 4 (w₁ - w₂) = Wkp.value 4 w₁ - Wkp.value 4 w₂ := fun w₁ w₂ ↦ by
    rw [← Wkp.valueL_apply, ← Wkp.valueL_apply, ← Wkp.valueL_apply, map_sub]
  have h_diff_val : ∀ m n, ‖Wkp.value 4 (un m - un n)‖ ≤
      (biharmonicResolventConst E / lam) * ‖toLpμ (gn m) - toLpμ (gn n)‖ := fun m n ↦ by
    have hae : (Wkp.value 4 (un m - un n) : E → ℝ) =ᵐ[(volume : Measure E).restrict
          ((⊤ : Opens E) : Set E)]
        (biharmonicResolventSchwartzReal lam (gn m - gn n) : E → ℝ) := by
      rw [hval_sub, map_sub]
      filter_upwards [Lp.coeFn_sub (Wkp.value 4 (un m)) (Wkp.value 4 (un n)),
        hun_ae m, hun_ae n] with x hsub hm hn
      rw [show (Wkp.value 4 (un m) - Wkp.value 4 (un n)) x =
        Wkp.value 4 (un m) x - Wkp.value 4 (un n) x from hsub, hm, hn]; rfl
    have hsub_g : toLpμ (gn m - gn n) = toLpμ (gn m) - toLpμ (gn n) := by
      refine Lp.ext ?_
      filter_upwards [(hmem_μ (gn m - gn n)).coeFn_toLp,
        Lp.coeFn_sub (toLpμ (gn m)) (toLpμ (gn n)),
        (hmem_μ (gn m)).coeFn_toLp, (hmem_μ (gn n)).coeFn_toLp] with x h1 h2 h3 h4
      change ((hmem_μ _).toLp _) x = _
      rw [h1, h2, Pi.sub_apply]
      change gn m x - gn n x = ((hmem_μ _).toLp _) x - ((hmem_μ _).toLp _) x
      rw [h3, h4]
    have h := hval_bd (gn m - gn n) (un m - un n) hae
    rw [hsub_g] at h; rw [div_mul_eq_mul_div, le_div_iff₀' hlam]; exact h
  have h_diff_bih : ∀ m n, ‖biharmonicWeakLp p (un m - un n)‖ ≤
      (biharmonicResolventConst E + 1) * ‖toLpμ (gn m) - toLpμ (gn n)‖ := fun m n ↦ by
    have heq : biharmonicWeakLp p (un m - un n) =
        (toLpμ (gn m) - toLpμ (gn n)) - lam • Wkp.value 4 (un m - un n) :=
      eq_sub_of_add_eq (by rw [map_sub, hval_sub, smul_sub, sub_add_sub_comm, hun_eq m, hun_eq n])
    rw [heq]
    calc ‖(toLpμ (gn m) - toLpμ (gn n)) - lam • Wkp.value 4 (un m - un n)‖
        ≤ ‖toLpμ (gn m) - toLpμ (gn n)‖ + ‖lam • Wkp.value 4 (un m - un n)‖ := norm_sub_le _ _
      _ = ‖toLpμ (gn m) - toLpμ (gn n)‖ + lam * ‖Wkp.value 4 (un m - un n)‖ := by
          rw [norm_smul, Real.norm_of_nonneg hlam.le]
      _ ≤ ‖toLpμ (gn m) - toLpμ (gn n)‖ +
            lam * ((biharmonicResolventConst E / lam) * ‖toLpμ (gn m) - toLpμ (gn n)‖) := by
          gcongr; exact h_diff_val m n
      _ = (biharmonicResolventConst E + 1) * ‖toLpμ (gn m) - toLpμ (gn n)‖ := by
          field_simp [hlam.ne']; ring
  have hcauchy_u : CauchySeq un := by
    rw [Metric.cauchySeq_iff]; intro ε hε
    set K : ℝ := C_w4p * (biharmonicResolventConst E / lam + (biharmonicResolventConst E + 1))
    have hKpos : 0 < K := by have := biharmonicResolventConst_pos (E := E); positivity
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hgn_tend.cauchySeq (ε / K) (div_pos hε hKpos)
    refine ⟨N, fun m hm n hn ↦ ?_⟩; rw [dist_eq_norm]
    have hdist : ‖toLpμ (gn m) - toLpμ (gn n)‖ < ε / K := by
      rw [← dist_eq_norm]; exact hN m hm n hn
    calc ‖un m - un n‖
        ≤ C_w4p * (‖Wkp.value 4 (un m - un n)‖ + ‖biharmonicWeakLp p (un m - un n)‖) :=
          hC_w4p (un m - un n)
      _ ≤ C_w4p * ((biharmonicResolventConst E / lam) * ‖toLpμ (gn m) - toLpμ (gn n)‖ +
            (biharmonicResolventConst E + 1) * ‖toLpμ (gn m) - toLpμ (gn n)‖) := by
          gcongr
          · exact h_diff_val m n
          · exact h_diff_bih m n
      _ = K * ‖toLpμ (gn m) - toLpμ (gn n)‖ := by dsimp only [K]; ring
      _ < K * (ε / K) := by gcongr
      _ = ε := mul_div_cancel₀ ε hKpos.ne'
  obtain ⟨u, hu_tend⟩ := cauchySeq_tendsto_of_complete hcauchy_u
  have hval_tend : Tendsto (fun n ↦ Wkp.value 4 (un n)) atTop (𝓝 (Wkp.value 4 u)) := by
    have h := ((Wkp.valueL (mu := (volume : Measure E)) (Omega := ⊤) (p := p) 4
      ).continuous.tendsto u).comp hu_tend
    exact h.congr (fun n ↦ Wkp.valueL_apply 4 (un n)) |> fun h' ↦ by
      rwa [Wkp.valueL_apply 4 u] at h'
  have hu_eq : biharmonicWeakLp p u + lam • Wkp.value 4 u = f := by
    have h1 : Tendsto (fun n ↦ biharmonicWeakLp p (un n)) atTop (𝓝 (biharmonicWeakLp p u)) :=
      ((biharmonicWeakLp (V := E) p).continuous.tendsto u).comp hu_tend
    exact tendsto_nhds_unique (h1.add (hval_tend.const_smul lam))
      (by simpa only [hun_eq] using hgn_tend)
  have hu_bd : lam * ‖Wkp.value 4 u‖ ≤ biharmonicResolventConst E * ‖f‖ :=
    le_of_tendsto_of_tendsto (hval_tend.norm.const_mul lam)
      (hgn_tend.norm.const_mul (biharmonicResolventConst E))
      (Eventually.of_forall fun n ↦ hval_bd (gn n) (un n) (hun_ae n))
  have huniq : ∀ v : Wkp (volume : Measure E) ⊤ p 4,
      biharmonicWeakLp p v + lam • Wkp.value 4 v = f → v = u := fun v hv_eq ↦ by
    suffices hzero : v - u = 0 from sub_eq_zero.1 hzero
    set w : Wkp (volume : Measure E) ⊤ p 4 := v - u
    have hw_eq : biharmonicWeakLp p w + lam • Wkp.value 4 w = 0 := by
      rw [map_sub, hval_sub, smul_sub, sub_add_sub_comm, hv_eq, hu_eq, sub_self]
    have hw_mem_real : MemLp (Wkp.value 4 w : E → ℝ) p volume := by
      simpa [Opens.coe_top, Measure.restrict_univ] using Lp.memLp (Wkp.value 4 w)
    have hloc_w_bih : LocallyIntegrable (biharmonicWeakLp p w : E → ℝ) volume :=
      (by simpa [Opens.coe_top, Measure.restrict_univ] using Lp.memLp (biharmonicWeakLp p w) :
        MemLp _ p volume).locallyIntegrable (Fact.out : 1 ≤ p)
    have hloc_w_val : LocallyIntegrable (Wkp.value 4 w : E → ℝ) volume :=
      hw_mem_real.locallyIntegrable (Fact.out : 1 ≤ p)
    have hw_dist : ∀ φ : 𝓓((⊤ : Opens E), ℝ),
        (∫ x, (Δ (Δ (φ : E → ℝ)) x : ℝ) • (Wkp.value 4 w x)) +
          lam • ∫ x, (φ : E → ℝ) x • (Wkp.value 4 w x) = 0 := fun φ ↦ by
      have hi1 : Integrable (fun x ↦ (φ : E → ℝ) x • (biharmonicWeakLp p w x)) volume :=
        φ.integrable_smul (hloc_w_bih.locallyIntegrableOn _)
      have hi2 : Integrable (fun x ↦ lam • ((φ : E → ℝ) x • (Wkp.value 4 w x))) volume :=
        (φ.integrable_smul (hloc_w_val.locallyIntegrableOn _)).smul lam
      rw [integral_laplacian_laplacian_smul_wkp hp_top w φ, ← integral_smul, ← integral_add hi1 hi2]
      refine (integral_congr_ae ?_).trans (integral_zero _ _)
      filter_upwards [(Lp.coeFn_add (biharmonicWeakLp p w) (lam • Wkp.value 4 w)).filter_mono
          (le_of_eq (by rw [hvol])),
        (Lp.coeFn_smul lam (Wkp.value 4 w)).filter_mono (le_of_eq (by rw [hvol])),
        (Lp.coeFn_zero ℝ p ((volume : Measure E).restrict ((⊤ : Opens E) : Set E))).filter_mono
          (le_of_eq (by rw [hvol]))] with x hadd hsmul h0
      have hx : biharmonicWeakLp p w x + lam • Wkp.value 4 w x = 0 := by
        rw [← show (lam • Wkp.value 4 w) x = lam • Wkp.value 4 w x from hsmul,
          ← show (biharmonicWeakLp p w + lam • Wkp.value 4 w) x =
            biharmonicWeakLp p w x + (lam • Wkp.value 4 w) x from hadd, hw_eq]
        exact h0
      rw [smul_comm lam, ← smul_add, hx, smul_zero]
    have hw_mem_vol : MemLp (fun x : E ↦ ((Wkp.value 4 w x : ℝ) : ℂ)) p volume :=
      hw_mem_real.congr_norm (Complex.continuous_ofReal.comp_aestronglyMeasurable
        hw_mem_real.aestronglyMeasurable) (ae_of_all _ fun x ↦ by simp)
    let wC : Lp ℂ p (volume : Measure E) := hw_mem_vol.toLp _
    have hwC_zero : wC = 0 := by
      have h := eq_biharmonicResolventLp_of_forall_integral (u := wC) (f := 0) hp_top
        (by simpa using hlam.le) (Complex.ofReal_ne_zero.2 hlam.ne') fun φ ↦ by
        have hlift : ∀ ψ : 𝓓((⊤ : Opens E), ℝ), ∫ x, (ψ : E → ℝ) x • wC x =
            ((∫ x, (ψ : E → ℝ) x • (Wkp.value 4 w x) : ℝ) : ℂ) := fun ψ ↦
          (integral_congr_ae (hw_mem_vol.coeFn_toLp.mono fun x hx ↦ by
            change (ψ : E → ℝ) x • wC x =
              Complex.ofRealCLM ((ψ : E → ℝ) x • Wkp.value 4 w x)
            rw [show wC x = ((Wkp.value 4 w x : ℝ) : ℂ) from hx]
            simp [Complex.real_smul])).trans
            (Complex.ofRealCLM.integral_comp_comm
              (ψ.integrable_smul (hloc_w_val.locallyIntegrableOn _)))
        have hzero_rhs : ∫ x, (φ : E → ℝ) x • (0 : Lp ℂ p (volume : Measure E)) x = 0 :=
          (integral_congr_ae ((Lp.coeFn_zero ℂ p volume).mono fun x hx ↦ by
            rw [show (0 : Lp ℂ p (volume : Measure E)) x = 0 from hx, smul_zero])).trans
            (integral_zero _ _)
        have h1 := hlift (laplacianLaplacianTest φ)
        change ∫ x, (Δ (Δ (φ : E → ℝ)) x : ℝ) • wC x =
          ((∫ x, (Δ (Δ (φ : E → ℝ)) x : ℝ) • (Wkp.value 4 w x) : ℝ) : ℂ) at h1
        rw [h1, hlift φ, hzero_rhs, smul_eq_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add,
          show (∫ x, (Δ (Δ (φ : E → ℝ)) x : ℝ) • Wkp.value 4 w x) +
            lam * ∫ x, (φ : E → ℝ) x • Wkp.value 4 w x = 0 from hw_dist φ, Complex.ofReal_zero]
      simpa using h
    refine Wkp.ext 4 (Lp.ext ?_)
    rw [show Wkp.value 4 (0 : Wkp (volume : Measure E) ⊤ p 4) = 0 by
      rw [← Wkp.valueL_apply, map_zero]]
    filter_upwards [hw_mem_vol.coeFn_toLp.filter_mono (le_of_eq (by rw [hvol])),
      (Lp.coeFn_zero ℂ p volume).filter_mono (le_of_eq (by rw [hvol])),
      Lp.coeFn_zero ℝ p ((volume : Measure E).restrict ((⊤ : Opens E) : Set E))] with x h1 h2 h3
    have hwCx : wC x = 0 := by rw [hwC_zero]; exact h2
    exact (Complex.ofReal_eq_zero.1 (h1.symm.trans hwCx)).trans h3.symm
  exact ⟨⟨u, hu_eq, huniq⟩, fun v hv ↦ by rw [huniq v hv]; exact hu_bd⟩

/-- **Unconditional `W^{4,p}(E)` solvability for `Δ² + V + λ` with bounded real potential `V`**
(`1 < p < ∞`, real `lam > 2 * biharmonicResolventConst E * M`). -/
theorem existsUnique_biharmonic_add_potential_w4p_real [Nontrivial E] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ⊤)
    {V : E → ℝ} {M : ℝ} (hM : 0 ≤ M) (hVm : AEStronglyMeasurable V volume)
    (hVb : ∀ᵐ x ∂(volume : Measure E), ‖V x‖ ≤ M)
    {lam : ℝ} (hlam : 0 < lam) (hlam_big : 2 * biharmonicResolventConst E * M < lam)
    (f : Lp ℝ p ((volume : Measure E).restrict ((⊤ : Opens E) : Set E))) :
    ∃! u : Wkp (volume : Measure E) ⊤ p 4,
      biharmonicWeakLp p u + lam • Wkp.value 4 u +
        (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).holderL
          ((volume : Measure E).restrict ((⊤ : Opens E) : Set E)) ⊤ p p
          ((memLp_top_of_bound (by rwa [Opens.coe_top, Measure.restrict_univ]) M
            (by rwa [Opens.coe_top, Measure.restrict_univ])).toLp V) (Wkp.value 4 u) = f := by
  have hres := fun g : Lp ℝ p ((volume : Measure E).restrict ((⊤ : Opens E) : Set E)) ↦
    existsUnique_biharmonic_w4p_real (E := E) hp hp_top hlam g
  choose Rw hRw_eq hRw_uniq using fun g ↦ (hres g).1
  have hRw_eq' : ∀ g, biharmonicWeakLp p (Rw g) + lam • Wkp.value 4 (Rw g) = g := hRw_eq
  have hRw_add : ∀ g₁ g₂, Rw (g₁ + g₂) = Rw g₁ + Rw g₂ := fun g₁ g₂ ↦
    (hRw_uniq (g₁ + g₂) (Rw g₁ + Rw g₂) (show biharmonicWeakLp p (Rw g₁ + Rw g₂) +
      lam • Wkp.value 4 (Rw g₁ + Rw g₂) = g₁ + g₂ by
      rw [map_add, Wkp.value_add, smul_add, add_add_add_comm, hRw_eq' g₁, hRw_eq' g₂])).symm
  have hRw_smul : ∀ (c : ℝ) g, Rw (c • g) = c • Rw g := fun c g ↦
    (hRw_uniq (c • g) (c • Rw g) (show biharmonicWeakLp p (c • Rw g) +
      lam • Wkp.value 4 (c • Rw g) = c • g by
      rw [map_smul, Wkp.value_smul, smul_comm lam c, ← smul_add, hRw_eq' g])).symm
  let R₀ : Lp ℝ p ((volume : Measure E).restrict ((⊤ : Opens E) : Set E)) →L[ℝ]
      Lp ℝ p ((volume : Measure E).restrict ((⊤ : Opens E) : Set E)) :=
    LinearMap.mkContinuous
      { toFun := fun g ↦ Wkp.value 4 (Rw g)
        map_add' := fun g₁ g₂ ↦ by rw [hRw_add, Wkp.value_add]
        map_smul' := fun c g ↦ by rw [hRw_smul, Wkp.value_smul]; rfl }
      (biharmonicResolventConst E / lam) fun g ↦ by
        change ‖Wkp.value 4 (Rw g)‖ ≤ (biharmonicResolventConst E / lam) * ‖g‖
        rw [div_mul_eq_mul_div, le_div_iff₀' hlam]; exact (hres g).2 (Rw g) (hRw_eq' g)
  have hVmem : MemLp V ⊤ ((volume : Measure E).restrict ((⊤ : Opens E) : Set E)) :=
    memLp_top_of_bound (by rwa [Opens.coe_top, Measure.restrict_univ]) M
      (by rwa [Opens.coe_top, Measure.restrict_univ])
  let B : Lp ℝ p ((volume : Measure E).restrict ((⊤ : Opens E) : Set E)) →L[ℝ]
      Lp ℝ p ((volume : Measure E).restrict ((⊤ : Opens E) : Set E)) :=
    (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).holderL _ ⊤ p p (hVmem.toLp V)
  have hB_le : ‖B‖ ≤ M := ContinuousLinearMap.opNorm_le_bound _ hM fun g ↦ by
    have hnorm_top := norm_toLp_top_le_of_ae_bound hM hVmem
      (by rwa [Opens.coe_top, Measure.restrict_univ])
    calc ‖B g‖ ≤ ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖ *
            ‖hVmem.toLp V‖ * ‖g‖ := ContinuousLinearMap.norm_holder_apply_apply_le _ _ _
      _ ≤ 1 * M * ‖g‖ := by gcongr; exact ContinuousLinearMap.opNorm_lsmul_le
      _ = M * ‖g‖ := by rw [one_mul]
  have hBR : ‖B‖ * ‖R₀‖ ≤ 1 / 2 := by
    calc ‖B‖ * ‖R₀‖ ≤ M * (biharmonicResolventConst E / lam) :=
          mul_le_mul hB_le (LinearMap.mkContinuous_norm_le _
            (div_nonneg biharmonicResolventConst_pos.le hlam.le) _) (norm_nonneg _) hM
      _ ≤ 1 / 2 := by
          rw [mul_div_assoc', div_le_iff₀ hlam]
          nlinarith [biharmonicResolventConst_pos (E := E)]
  obtain ⟨g, hUg, _, huniq⟩ := existsUnique_neumann_perturbation R₀ B hBR f
  refine ⟨Rw g, ?_, fun v hv ↦ ?_⟩
  · change biharmonicWeakLp p (Rw g) + lam • Wkp.value 4 (Rw g) + B (Wkp.value 4 (Rw g)) = f
    rw [hRw_eq' g]; exact hUg
  · have hv_eq : v = Rw (f - B (Wkp.value 4 v)) := hRw_uniq _ v (eq_sub_of_add_eq hv)
    have hval_eq : Wkp.value 4 v = Wkp.value 4 (Rw g) := huniq (Wkp.value 4 v) (by
      change Wkp.value 4 v = Wkp.value 4 (Rw (f - B (Wkp.value 4 v))); rw [← hv_eq])
    exact Wkp.ext 4 hval_eq

end BoundedPotential

/-! ### Non-Vacuity Witness -/

section Witnesses

/-- **Non-vacuity witness for bounded-potential `L¹` solvability**: on `ℝ` with `V ≡ 1` and
`λ = 2 C(ℝ) + 1`, the Gaussian right-hand side `f(x) = e^{-x²}` produces a unique nonzero `L¹`
distributional solution. -/
theorem exists_nontrivial_biharmonic_add_potential_l1_witness :
    ∃ (lam : ℂ) (f u : Lp ℂ 1 (volume : Measure ℝ)), f ≠ 0 ∧ u ≠ 0 ∧
      0 < lam.re ∧ 2 * biharmonicResolventConst ℝ * 1 < lam.re ∧
      ∀ φ : 𝓓((⊤ : Opens ℝ), ℝ),
        (∫ x, (Δ (Δ (φ : ℝ → ℝ)) x : ℝ) • u x) +
          (lam • ∫ x, (φ : ℝ → ℝ) x • u x) +
          (∫ x, (φ : ℝ → ℝ) x •
            (potentialMulLp (E := ℝ) 1 (V := fun _ ↦ (1 : ℝ)) (M := 1)
              aestronglyMeasurable_const (ae_of_all _ fun _ ↦ by norm_num) u x)) =
        ∫ x, (φ : ℝ → ℝ) x • f x := by
  have hb : (0 : ℝ) < (1 : ℂ).re := by norm_num
  set g : 𝓢(ℝ, ℂ) := SchwartzMap.gaussian hb
  set f : Lp ℂ 1 (volume : Measure ℝ) := g.toLp 1 volume
  set lam : ℂ := ((2 * biharmonicResolventConst ℝ + 1 : ℝ) : ℂ)
  have hCpos : 0 < biharmonicResolventConst ℝ := biharmonicResolventConst_pos
  have hre : 0 < lam.re := by simp [lam]; linarith
  have hbig : 2 * biharmonicResolventConst ℝ * 1 < lam.re := by simp [lam]
  obtain ⟨u, ⟨hu_sol, _⟩, _⟩ := existsUnique_biharmonic_add_potential_l1 (E := ℝ)
    (V := fun _ ↦ (1 : ℝ)) (M := 1) zero_le_one aestronglyMeasurable_const
    (ae_of_all _ fun _ ↦ by norm_num) hre hbig f
  have hf_ne : f ≠ 0 := fun hf0 ↦ by
    have hae : (g : ℝ → ℂ) =ᵐ[volume] 0 :=
      (g.coeFn_toLp one_ne_zero volume).symm.trans (by
        change (f : ℝ → ℂ) =ᵐ[volume] 0
        rw [hf0]; exact Lp.coeFn_zero ℂ 1 volume)
    have hpt := congrFun ((g.continuous.ae_eq_iff_eq volume continuous_zero).1 hae) 0
    simp [g] at hpt
  have hu_ne : u ≠ 0 := fun hu0 ↦ by
    have hzero : ∀ φ : 𝓓((⊤ : Opens ℝ), ℝ), ∫ x, (φ : ℝ → ℝ) x • f x = 0 := fun φ ↦ by
      have h := hu_sol φ
      rw [hu0, map_zero] at h
      have h0 : ∀ ψ : 𝓓((⊤ : Opens ℝ), ℝ),
          ∫ x, (ψ : ℝ → ℝ) x • (0 : Lp ℂ 1 (volume : Measure ℝ)) x = 0 := fun ψ ↦
        (integral_congr_ae ((Lp.coeFn_zero ℂ 1 volume).mono fun x hx ↦ by
          change (ψ : ℝ → ℝ) x • (0 : Lp ℂ 1 (volume : Measure ℝ)) x = 0
          rw [show (0 : Lp ℂ 1 (volume : Measure ℝ)) x = 0 from hx, smul_zero])).trans
          (integral_zero _ _)
      have h0a : ∫ x, (Δ (Δ (φ : ℝ → ℝ)) x : ℝ) • (0 : Lp ℂ 1 (volume : Measure ℝ)) x = 0 :=
        h0 (laplacianLaplacianTest φ)
      have h0b : ∫ x, (φ : ℝ → ℝ) x • (0 : Lp ℂ 1 (volume : Measure ℝ)) x = 0 := h0 φ
      rw [h0a, h0b, smul_zero, add_zero, add_zero] at h
      exact h.symm
    have hae := (⊤ : Opens ℝ).isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (((Lp.memLp f).locallyIntegrable le_rfl).locallyIntegrableOn _) fun φ hφ hφc _ ↦
        hzero ⟨φ, hφ, hφc, fun _ _ ↦ trivial⟩
    have hae0 : (f : ℝ → ℂ) =ᵐ[volume] 0 := hae.mono fun _ hx ↦ hx trivial
    exact hf_ne (Lp.ext (hae0.trans (Lp.coeFn_zero ℂ 1 volume).symm))
  exact ⟨lam, f, u, hf_ne, hu_ne, hre, hbig, hu_sol⟩

end Witnesses

end TauCeti.PDE
