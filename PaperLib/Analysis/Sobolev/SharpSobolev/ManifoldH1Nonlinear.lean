/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.SharpSobolev.ManifoldH1Ops

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Geometry.Manifold.Riemannian.Gradient.ChainRule
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.ContinuousMap
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic
import TauCeti.Topology.Algebra.Module.WeakSpace.DiagonalNet
import TauCeti.Topology.Algebra.Module.WeakSpace.GammaConvergence
import TauCeti.Topology.Algebra.Module.WeakSpace.Semicontinuity

/-!
# Nonlinear Composition, Lattice Operations, and Moser Truncations on `H¹(M)`

Nonlinear Stampacchia and Moser-iteration calculus on `TauCeti.Manifold.SobolevH1 I M`
for a compact smooth Riemannian manifold `(M, g)` without boundary, building on the weak/Rellich
compactness framework of `PaperLib.Analysis.Sobolev.SharpSobolev.ManifoldH1Ops`:

1. Smooth Lipschitz postcomposition `compSmoothLip` with `D(F ∘ u, F ∘ u) ≤ L² D(u, u)`.
2. Positive part `posPartH1`, negative part `negPartH1`, and absolute value `absH1`, with the
   Dirichlet energy splitting `D(u₊, u₊) + D(u₋, u₋) ≤ D(u, u)` and
   `‖|u|‖_{H¹} ≤ ‖u‖_{H¹}`.
3. Moser truncated power test functions `truncPowH1` (`u₊ (min u₊ L)^{s-1}`) and
   `truncPowTestH1` (`u₊ (min u₊ L)^{2s-2}`) for `s ≥ 1`, `L > 0`, satisfying
   `D(v, v) ≤ s² D(u, w)`.

## Main declarations

* `TauCeti.Manifold.SobolevH1.exists_compSmoothLip`,
  `TauCeti.Manifold.SobolevH1.compSmoothLip`,
  `TauCeti.Manifold.SobolevH1.toLp_compSmoothLip_ae`,
  `TauCeti.Manifold.SobolevH1.dirichletForm_compSmoothLip_le`
* `TauCeti.Manifold.SobolevH1.exists_posPart_negPart`,
  `TauCeti.Manifold.SobolevH1.posPartH1`, `TauCeti.Manifold.SobolevH1.negPartH1`,
  `TauCeti.Manifold.SobolevH1.absH1`,
  `TauCeti.Manifold.SobolevH1.dirichletForm_posPartH1_add_negPartH1_le`,
  `TauCeti.Manifold.SobolevH1.posPartH1_sub_negPartH1`,
  `TauCeti.Manifold.SobolevH1.dirichletForm_absH1_le`,
  `TauCeti.Manifold.SobolevH1.norm_absH1_le`
* `TauCeti.Manifold.SobolevH1.exists_moser_truncPow`,
  `TauCeti.Manifold.SobolevH1.truncPowH1`, `TauCeti.Manifold.SobolevH1.truncPowTestH1`,
  `TauCeti.Manifold.SobolevH1.toLp_truncPowH1_ae`,
  `TauCeti.Manifold.SobolevH1.toLp_truncPowTestH1_ae`,
  `TauCeti.Manifold.SobolevH1.dirichletForm_truncPowH1_le`

## References

* Juncheng Wei, Zetian Yan, Zikai Ye, *Sharp improved Sobolev inequalities on $\mathbb{S}^n$*,
  arXiv:2610.23069 (2026) (source licensed under CC BY 4.0).
-/

public section

open Bundle Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal Topology

noncomputable section

namespace TauCeti.Manifold.SobolevH1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [IsManifold I 1 M]
  [MeasurableSpace M] [BorelSpace M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

private theorem integrable_inner_mgradient_self (u : C^∞⟮I, M; ℝ⟯) :
    Integrable (fun x ↦ ⟪mgradient I u x, mgradient I u x⟫_ℝ) (riemannianVolume I M) :=
  (continuous_inner_mgradient (u.contMDiff.of_le (by simp))
    (u.contMDiff.of_le (by simp))).integrable_of_compactSpace

private theorem exists_seq_ofSmooth_tendsto (u : SobolevH1 I M) :
    ∃ s : ℕ → C^∞⟮I, M; ℝ⟯, Tendsto (fun n ↦ ofSmooth (s n)) atTop (𝓝 u) := by
  have hmem : u ∈ closure (range (ofSmooth (I := I) (M := M))) := by
    rw [denseRange_ofSmooth.closure_eq]; exact mem_univ u
  obtain ⟨f, hf, hlim⟩ := mem_closure_iff_seq_limit.1 hmem
  choose s hs using hf; exact ⟨s, by simpa only [hs] using hlim⟩

/-! ### Smooth Lipschitz composition on `H¹(M)` -/

section Nonlinear

variable [I.Boundaryless]

private def compSmoothMap (F : ℝ → ℝ) (hF : ContDiff ℝ ∞ F) (u : C^∞⟮I, M; ℝ⟯) :
    C^∞⟮I, M; ℝ⟯ :=
  ⟨F ∘ u, (contMDiff_iff_contDiff.2 hF).comp u.contMDiff⟩

omit [I.Boundaryless] in
private theorem dirichletForm_compSmoothMap_le (F : ℝ → ℝ) (hF : ContDiff ℝ ∞ F) {L : ℝ}
    (hFL : ∀ t, |deriv F t| ≤ L) (u : C^∞⟮I, M; ℝ⟯) :
    dirichletForm (ofSmooth (compSmoothMap F hF u)) (ofSmooth (compSmoothMap F hF u)) ≤
      L ^ 2 * dirichletForm (ofSmooth u) (ofSmooth u) := by
  rw [dirichletForm_ofSmooth, dirichletForm_ofSmooth, ← integral_const_mul]
  refine integral_mono (integrable_inner_mgradient_self _)
    ((integrable_inner_mgradient_self _).const_mul _) fun x ↦ ?_
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  have hd := mgradient_comp_deriv ((hF.differentiable (by simp)) (u x))
    ((u.contMDiff.of_le (n := ∞) (m := 1) (by simp)).mdifferentiable one_ne_zero x)
  change ‖mgradient I (F ∘ u) x‖ ^ 2 ≤ _
  rw [hd, norm_smul, Real.norm_eq_abs, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hFL _) 2) (sq_nonneg _)

/-- Weak-limit extraction for uniformly Lipschitz smooth postcompositions `F_n ∘ s_n`. -/
private theorem exists_weak_limit_of_compSmooth_approx {F : ℝ → ℝ}
    {F_seq : ℕ → ℝ → ℝ}
    (hF_smooth : ∀ n, ContDiff ℝ ∞ (F_seq n)) {L M₀ : ℝ} (hL : 0 ≤ L)
    (hF_deriv : ∀ n t, |deriv (F_seq n) t| ≤ L) (hF_zero : ∀ n, |F_seq n 0| ≤ M₀)
    (hF_lim : ∀ t, Tendsto (fun n ↦ F_seq n t) atTop (𝓝 (F t)))
    {s : ℕ → C^∞⟮I, M; ℝ⟯} {u : SobolevH1 I M}
    (hs : Tendsto (fun n ↦ ofSmooth (s n)) atTop (𝓝 u)) :
    ∃ (v : SobolevH1 I M) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun k ↦ toWeakSpace ℝ (SobolevH1 I M)
        (ofSmooth (compSmoothMap (F_seq (φ k)) (hF_smooth (φ k)) (s (φ k))))) atTop
        (𝓝 (toWeakSpace ℝ (SobolevH1 I M) v)) ∧
      (toLp v =ᵐ[riemannianVolume I M] fun x ↦ F (toLp u x)) := by
  have hLip (n : ℕ) (a b : ℝ) : |F_seq n a - F_seq n b| ≤ L * |a - b| := by
    let Lnn : ℝ≥0 := ⟨L, hL⟩
    have hL' : LipschitzWith Lnn (F_seq n) :=
      lipschitzWith_of_nnNorm_deriv_le ((hF_smooth n).differentiable (by simp)) fun x ↦ by
        rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs]; exact hF_deriv n x
    simpa only [Real.dist_eq, show (Lnn : ℝ) = L from rfl] using hL'.dist_le_mul a b
  obtain ⟨R, hR⟩ : ∃ R : ℝ, 0 ≤ R ∧ ∀ n, ‖ofSmooth (s n)‖ ≤ R := by
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hs) 1 zero_lt_one
    set R₀ := max (‖u‖ + 1)
      ((Finset.range (N + 1)).sup' ⟨0, by simp⟩ fun n ↦ ‖ofSmooth (s n)‖)
    refine ⟨max R₀ 0, le_max_right _ _, fun n ↦ ?_⟩
    by_cases hn : n < N + 1
    · exact (Finset.le_sup' (fun k ↦ ‖ofSmooth (s k)‖) (Finset.mem_range.2 hn)).trans
        ((le_max_right _ _).trans (le_max_left _ _))
    · have h1 : ‖ofSmooth (s n) - u‖ < 1 := by simpa only [dist_eq_norm] using hN n (by omega)
      exact (by linarith [norm_sub_norm_le (ofSmooth (s n)) u] :
        ‖ofSmooth (s n)‖ ≤ ‖u‖ + 1).trans ((le_max_left _ _).trans (le_max_left _ _))
  set V := (riemannianVolume I M).real univ
  set Csq := 2 * M₀ ^ 2 * V + 3 * L ^ 2 * R ^ 2
  have hbdd (n : ℕ) :
      ‖ofSmooth (compSmoothMap (F_seq n) (hF_smooth n) (s n))‖ ≤ Real.sqrt Csq := by
    apply Real.le_sqrt_of_sq_le
    rw [norm_sq_eq_dirichletForm_add, ← real_inner_self_eq_norm_sq, inner_toLp_ofSmooth]
    have hD := dirichletForm_compSmoothMap_le (F_seq n) (hF_smooth n) (hF_deriv n) (s n)
    have hL2 : ∫ x, (compSmoothMap (F_seq n) (hF_smooth n) (s n)) x *
        (compSmoothMap (F_seq n) (hF_smooth n) (s n)) x ∂riemannianVolume I M ≤
        2 * M₀ ^ 2 * V + 2 * L ^ 2 * ‖toLp (ofSmooth (s n))‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_toLp_ofSmooth]
      have h1 : Integrable (fun x ↦ (compSmoothMap (F_seq n) (hF_smooth n) (s n)) x *
          (compSmoothMap (F_seq n) (hF_smooth n) (s n)) x) (riemannianVolume I M) :=
        ((map_continuous _).mul (map_continuous _)).integrable_of_compactSpace
      have h2 : Integrable (fun _ : M ↦ 2 * M₀ ^ 2) (riemannianVolume I M) := integrable_const _
      have h3 : Integrable (fun x ↦ 2 * L ^ 2 * (s n x * s n x)) (riemannianVolume I M) :=
        ((map_continuous (s n)).mul (map_continuous (s n))).integrable_of_compactSpace.const_mul _
      calc _ ≤ ∫ x, (2 * M₀ ^ 2 + 2 * L ^ 2 * (s n x * s n x)) ∂riemannianVolume I M := by
            refine integral_mono h1 (h2.add h3) fun x ↦ ?_
            have hFx : |F_seq n (s n x)| ≤ M₀ + L * |s n x| := by
              have h := hLip n (s n x) 0; simp only [sub_zero] at h
              linarith [abs_sub_abs_le_abs_sub (F_seq n (s n x)) (F_seq n 0), hF_zero n]
            have hsq : F_seq n (s n x) ^ 2 ≤ (M₀ + L * |s n x|) ^ 2 := by
              rw [← sq_abs (F_seq n (s n x))]; exact pow_le_pow_left₀ (abs_nonneg _) hFx 2
            change F_seq n (s n x) * F_seq n (s n x) ≤ _
            nlinarith [sq_nonneg (M₀ - L * |s n x|), sq_abs (s n x)]
        _ = 2 * M₀ ^ 2 * V + 2 * L ^ 2 * ∫ x, s n x * s n x ∂riemannianVolume I M := by
            rw [integral_add h2 h3, integral_const, smul_eq_mul, integral_const_mul, mul_comm V]
    have hDs : dirichletForm (ofSmooth (s n)) (ofSmooth (s n)) ≤ R ^ 2 :=
      (by rw [norm_sq_eq_dirichletForm_add]; linarith [sq_nonneg ‖toLp (ofSmooth (s n))‖] :
        dirichletForm (ofSmooth (s n)) (ofSmooth (s n)) ≤ ‖ofSmooth (s n)‖ ^ 2).trans
        (pow_le_pow_left₀ (norm_nonneg _) (hR.2 n) 2)
    have hLs : ‖toLp (ofSmooth (s n))‖ ^ 2 ≤ R ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) ((norm_toLp_le _).trans (hR.2 n)) 2
    dsimp only [Csq]
    nlinarith [mul_le_mul_of_nonneg_left hLs (by positivity : (0 : ℝ) ≤ 2 * L ^ 2),
      mul_le_mul_of_nonneg_left hDs (sq_nonneg L)]
  obtain ⟨v, φ₁, hφ₁, hweak₁, -, hae₁⟩ :=
    exists_subseq_tendsto_weak_and_toLp_of_bounded hbdd
  obtain ⟨φ₂, hφ₂, hae_u⟩ := (tendstoInMeasure_of_tendsto_Lp
    (((toLp.continuous.tendsto u).comp hs).comp hφ₁.tendsto_atTop)).exists_seq_tendsto_ae
  refine ⟨v, φ₁ ∘ φ₂, hφ₁.comp hφ₂, hweak₁.comp hφ₂.tendsto_atTop, ?_⟩
  have hall_s : ∀ᵐ x ∂riemannianVolume I M, ∀ k,
      toLp (ofSmooth (s (φ₁ (φ₂ k)))) x = s (φ₁ (φ₂ k)) x :=
    ae_all_iff.2 fun k ↦ toLp_ofSmooth_ae_eq _
  have hall_F : ∀ᵐ x ∂riemannianVolume I M, ∀ k,
      toLp (ofSmooth (compSmoothMap (F_seq (φ₁ (φ₂ k))) (hF_smooth (φ₁ (φ₂ k)))
        (s (φ₁ (φ₂ k))))) x = F_seq (φ₁ (φ₂ k)) (s (φ₁ (φ₂ k)) x) :=
    ae_all_iff.2 fun k ↦ toLp_ofSmooth_ae_eq _
  filter_upwards [hae₁, hae_u, hall_s, hall_F] with x h1 hu hsx hFx
  have hv_lim : Tendsto (fun k ↦ F_seq (φ₁ (φ₂ k)) (s (φ₁ (φ₂ k)) x))
      atTop (𝓝 (toLp v x)) := (h1.comp hφ₂.tendsto_atTop).congr fun k ↦ hFx k
  have hu_lim : Tendsto (fun k ↦ s (φ₁ (φ₂ k)) x) atTop (𝓝 (toLp u x)) :=
    hu.congr fun k ↦ hsx k
  have hF_eval : Tendsto (fun k ↦ F_seq (φ₁ (φ₂ k)) (toLp u x))
      atTop (𝓝 (F (toLp u x))) := (hF_lim (toLp u x)).comp (hφ₁.comp hφ₂).tendsto_atTop
  have h0 : Tendsto (fun k ↦ L * |s (φ₁ (φ₂ k)) x - toLp u x|) atTop (𝓝 0) := by
    have ha : Tendsto (fun k ↦ |s (φ₁ (φ₂ k)) x - toLp u x|) atTop (𝓝 0) := by
      simpa only [sub_self, abs_zero] using
        (hu_lim.sub (tendsto_const_nhds (x := toLp u x))).abs
    simpa only [mul_zero] using ha.const_mul L
  have hdiff0 : Tendsto (fun k ↦ F_seq (φ₁ (φ₂ k)) (s (φ₁ (φ₂ k)) x) -
      F_seq (φ₁ (φ₂ k)) (toLp u x)) atTop (𝓝 0) :=
    squeeze_zero_norm (fun k ↦ by rw [Real.norm_eq_abs]; exact hLip (φ₁ (φ₂ k)) _ _) h0
  exact tendsto_nhds_unique hv_lim
    (by simpa only [sub_add_cancel, zero_add] using hdiff0.add hF_eval)

omit [I.Boundaryless] in
private theorem dirichletForm_le_mul_of_weak_approx {F_seq : ℕ → ℝ → ℝ}
    (hF_sm : ∀ n, ContDiff ℝ ∞ (F_seq n)) {L : ℝ}
    (hF_der : ∀ n t, |deriv (F_seq n) t| ≤ L)
    {s : ℕ → C^∞⟮I, M; ℝ⟯} {u v : SobolevH1 I M} {φ : ℕ → ℕ}
    (hφ : StrictMono φ) (hs : Tendsto (fun n ↦ ofSmooth (s n)) atTop (𝓝 u))
    (hweak : Tendsto (fun k ↦ toWeakSpace ℝ (SobolevH1 I M)
      (ofSmooth (compSmoothMap (F_seq (φ k)) (hF_sm (φ k)) (s (φ k))))) atTop
      (𝓝 (toWeakSpace ℝ (SobolevH1 I M) v))) :
    dirichletForm v v ≤ L ^ 2 * dirichletForm u u := by
  have hD_lim : Tendsto (fun k ↦ dirichletForm (ofSmooth (s (φ k))) (ofSmooth (s (φ k))))
      atTop (𝓝 (dirichletForm u u)) :=
    ((dirichletForm.continuous₂.comp (continuous_id.prodMk continuous_id)).tendsto u).comp
      (hs.comp hφ.tendsto_atTop)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hD_lim) (ε / (L ^ 2 + 1)) (by positivity)
  refine dirichletForm_le_of_tendsto_weak (hweak.comp (tendsto_add_atTop_nat N)) fun k ↦ ?_
  have hk : dirichletForm (ofSmooth (s (φ (k + N)))) (ofSmooth (s (φ (k + N)))) ≤
      dirichletForm u u + ε / (L ^ 2 + 1) := by
    have h := hN (k + N) (Nat.le_add_left N k); rw [Real.dist_eq] at h; linarith [(abs_lt.1 h).2]
  have hD := dirichletForm_compSmoothMap_le (F_seq (φ (k + N))) (hF_sm (φ (k + N)))
    (hF_der (φ (k + N))) (s (φ (k + N)))
  have hLrat : L ^ 2 * (ε / (L ^ 2 + 1)) ≤ ε := by
    calc L ^ 2 * (ε / (L ^ 2 + 1)) = (L ^ 2 / (L ^ 2 + 1)) * ε := by ring
      _ ≤ 1 * ε :=
          mul_le_mul_of_nonneg_right ((div_le_one (by positivity)).2 (by linarith)) hε.le
      _ = ε := one_mul ε
  linarith [mul_le_mul_of_nonneg_left hk (sq_nonneg L)]

/-- **Composition with a smooth Lipschitz function on `H¹(M)`.** -/
theorem exists_compSmoothLip (F : ℝ → ℝ) (hF : ContDiff ℝ ∞ F) {L : ℝ}
    (hL : 0 ≤ L) (hFL : ∀ t, |deriv F t| ≤ L) (u : SobolevH1 I M) :
    ∃ v : SobolevH1 I M,
      (toLp v =ᵐ[riemannianVolume I M] fun x ↦ F (toLp u x)) ∧
      dirichletForm v v ≤ L ^ 2 * dirichletForm u u := by
  obtain ⟨s, hs⟩ := exists_seq_ofSmooth_tendsto u
  obtain ⟨v, φ, hφ, hweak, hae⟩ := exists_weak_limit_of_compSmooth_approx
    (F := F) (F_seq := fun _ ↦ F) (fun _ ↦ hF) hL (fun _ ↦ hFL)
    (fun _ ↦ le_rfl) (fun _ ↦ tendsto_const_nhds) hs
  exact ⟨v, hae,
    dirichletForm_le_mul_of_weak_approx (fun _ ↦ hF) (fun _ ↦ hFL) hφ hs hweak⟩

/-- Smooth Lipschitz postcomposition `F ∘ u` in `SobolevH1 I M`. -/
def compSmoothLip (F : ℝ → ℝ) (hF : ContDiff ℝ ∞ F) {L : ℝ}
    (hL : 0 ≤ L) (hFL : ∀ t, |deriv F t| ≤ L) (u : SobolevH1 I M) : SobolevH1 I M :=
  (exists_compSmoothLip F hF hL hFL u).choose

/-- `toLp (compSmoothLip F hF hL hFL u)` agrees a.e. with `F ∘ toLp u`. -/
theorem toLp_compSmoothLip_ae (F : ℝ → ℝ) (hF : ContDiff ℝ ∞ F) {L : ℝ}
    (hL : 0 ≤ L) (hFL : ∀ t, |deriv F t| ≤ L) (u : SobolevH1 I M) :
    toLp (compSmoothLip F hF hL hFL u) =ᵐ[riemannianVolume I M] fun x ↦ F (toLp u x) :=
  (exists_compSmoothLip F hF hL hFL u).choose_spec.1

/-- The Dirichlet energy of `compSmoothLip F hF hL hFL u` is at most `L² * dirichletForm u u`. -/
theorem dirichletForm_compSmoothLip_le (F : ℝ → ℝ) (hF : ContDiff ℝ ∞ F) {L : ℝ}
    (hL : 0 ≤ L) (hFL : ∀ t, |deriv F t| ≤ L) (u : SobolevH1 I M) :
    dirichletForm (compSmoothLip F hF hL hFL u) (compSmoothLip F hF hL hFL u) ≤
      L ^ 2 * dirichletForm u u :=
  (exists_compSmoothLip F hF hL hFL u).choose_spec.2

/-! ### Positive part, negative part, and absolute value in `H¹(M)` -/

private def smoothPosPart (δ t : ℝ) : ℝ :=
  (t + Real.sqrt (t ^ 2 + δ ^ 2)) / 2 - δ / 2

private theorem contDiff_smoothPosPart {δ : ℝ} (hδ : 0 < δ) :
    ContDiff ℝ ∞ (smoothPosPart δ) := by
  unfold smoothPosPart
  exact ((contDiff_id.add
    (((contDiff_id.pow 2).add contDiff_const).sqrt fun t ↦ by positivity)).div_const 2).sub
    contDiff_const

private theorem hasDerivAt_sqrt_sq_add {δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ Real.sqrt (x ^ 2 + δ ^ 2)) (t / Real.sqrt (t ^ 2 + δ ^ 2)) t := by
  have h1 : HasDerivAt (fun x : ℝ ↦ x ^ 2 + δ ^ 2) (2 * t) t := by
    simpa using (hasDerivAt_pow 2 t).add_const (δ ^ 2)
  have h2 := (Real.hasDerivAt_sqrt (by positivity : t ^ 2 + δ ^ 2 ≠ 0)).comp t h1
  rwa [show 1 / (2 * Real.sqrt (t ^ 2 + δ ^ 2)) * (2 * t) =
    t / Real.sqrt (t ^ 2 + δ ^ 2) by field_simp] at h2

private theorem hasDerivAt_smoothPosPart {δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    HasDerivAt (smoothPosPart δ) ((1 + t / Real.sqrt (t ^ 2 + δ ^ 2)) / 2) t :=
  (((hasDerivAt_id t).add (hasDerivAt_sqrt_sq_add hδ t)).div_const 2).sub_const (δ / 2)

private theorem deriv_smoothPosPart_mem_Icc {δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    0 ≤ deriv (smoothPosPart δ) t ∧ deriv (smoothPosPart δ) t ≤ 1 := by
  rw [(hasDerivAt_smoothPosPart hδ t).deriv]
  have hs : 0 < Real.sqrt (t ^ 2 + δ ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hdiv : |t / Real.sqrt (t ^ 2 + δ ^ 2)| ≤ 1 := by
    rw [abs_div, abs_of_pos hs, div_le_one hs, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg δ])
  have hbd := abs_le.1 hdiv; constructor <;> linarith

private theorem tendsto_smoothPosPart (t : ℝ) :
    Tendsto (fun n : ℕ ↦ smoothPosPart (1 / (n + 1 : ℝ)) t) atTop (𝓝 (max t 0)) := by
  have hδ : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n + 1 : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hsq : Tendsto (fun n : ℕ ↦ Real.sqrt (t ^ 2 + (1 / (n + 1 : ℝ)) ^ 2))
      atTop (𝓝 |t|) := by
    have h1 : Tendsto (fun n : ℕ ↦ t ^ 2 + (1 / (n + 1 : ℝ)) ^ 2)
        atTop (𝓝 (t ^ 2 + 0 ^ 2)) := tendsto_const_nhds.add (hδ.pow 2)
    simpa only [Function.comp_def, zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs] using
      (Real.continuous_sqrt.tendsto _).comp h1
  have hlim := ((tendsto_const_nhds (x := t)).add hsq |>.div_const 2).sub (hδ.div_const 2)
  have heq : (t + |t|) / 2 - 0 / 2 = max t 0 := by
    rcases le_total t 0 with ht | ht
    · rw [abs_of_nonpos ht, max_eq_right ht]; ring
    · rw [abs_of_nonneg ht, max_eq_left ht]; ring
  rw [heq] at hlim; exact hlim

/-- **Existence of positive and negative parts in `H¹(M)`.** -/
theorem exists_posPart_negPart (u : SobolevH1 I M) :
    ∃ uPos uNeg : SobolevH1 I M,
      (toLp uPos =ᵐ[riemannianVolume I M] fun x ↦ max (toLp u x) 0) ∧
      (toLp uNeg =ᵐ[riemannianVolume I M] fun x ↦ max (-toLp u x) 0) ∧
      dirichletForm uPos uPos + dirichletForm uNeg uNeg ≤ dirichletForm u u := by
  obtain ⟨s, hs⟩ := exists_seq_ofSmooth_tendsto u
  let δ (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)
  have hδ (n : ℕ) : 0 < δ n := by dsimp [δ]; positivity
  let Fp (n : ℕ) : ℝ → ℝ := smoothPosPart (δ n)
  let Fn (n : ℕ) : ℝ → ℝ := fun t ↦ smoothPosPart (δ n) (-t)
  have hFp_sm (n : ℕ) : ContDiff ℝ ∞ (Fp n) := contDiff_smoothPosPart (hδ n)
  have hFn_sm (n : ℕ) : ContDiff ℝ ∞ (Fn n) :=
    (contDiff_smoothPosPart (hδ n)).comp contDiff_neg
  have hFp_der (n : ℕ) (t : ℝ) : |deriv (Fp n) t| ≤ 1 := by
    have ⟨h0, h1⟩ := deriv_smoothPosPart_mem_Icc (hδ n) t; rwa [abs_of_nonneg h0]
  have hFn_der_eq (n : ℕ) (t : ℝ) : deriv (Fn n) t = -deriv (Fp n) (-t) := by
    have h1 : HasDerivAt (Fn n) (deriv (Fp n) (-t) * (-1)) t :=
      ((hasDerivAt_smoothPosPart (hδ n) (-t)).deriv ▸
        hasDerivAt_smoothPosPart (hδ n) (-t)).comp t (hasDerivAt_neg t)
    simpa only [mul_neg_one] using h1.deriv
  have hFn_der (n : ℕ) (t : ℝ) : |deriv (Fn n) t| ≤ 1 := by
    rw [hFn_der_eq, abs_neg]; exact hFp_der n (-t)
  have hFp0 (n : ℕ) : |Fp n 0| ≤ 0 := by
    simp only [Fp, smoothPosPart, zero_pow two_ne_zero, zero_add,
      Real.sqrt_sq (hδ n).le, sub_self, abs_zero, le_rfl]
  have hFn0 (n : ℕ) : |Fn n 0| ≤ 0 := by simpa only [Fn, neg_zero] using hFp0 n
  obtain ⟨uPos, φ₁, hφ₁, hweak₁, hae₁⟩ := exists_weak_limit_of_compSmooth_approx
    (F := fun t ↦ max t 0) (F_seq := Fp) hFp_sm zero_le_one hFp_der hFp0
    tendsto_smoothPosPart hs
  obtain ⟨uNeg, φ₂, hφ₂, hweak₂, hae₂⟩ := exists_weak_limit_of_compSmooth_approx
    (F := fun t ↦ max (-t) 0) (F_seq := fun k ↦ Fn (φ₁ k)) (fun k ↦ hFn_sm (φ₁ k))
    zero_le_one (fun k ↦ hFn_der (φ₁ k)) (fun k ↦ hFn0 (φ₁ k))
    (fun t ↦ (tendsto_smoothPosPart (-t)).comp hφ₁.tendsto_atTop)
    (hs.comp hφ₁.tendsto_atTop)
  refine ⟨uPos, uNeg, hae₁, hae₂, ?_⟩
  set ψ := φ₁ ∘ φ₂
  have hD_lim : Tendsto (fun k ↦ dirichletForm (ofSmooth (s (ψ k))) (ofSmooth (s (ψ k))))
      atTop (𝓝 (dirichletForm u u)) :=
    ((dirichletForm.continuous₂.comp (continuous_id.prodMk continuous_id)).tendsto u).comp
      (hs.comp (hφ₁.comp hφ₂).tendsto_atTop)
  have hD_sum (k : ℕ) :
      dirichletForm (ofSmooth (compSmoothMap (Fp (ψ k)) (hFp_sm (ψ k)) (s (ψ k))))
        (ofSmooth (compSmoothMap (Fp (ψ k)) (hFp_sm (ψ k)) (s (ψ k)))) +
      dirichletForm (ofSmooth (compSmoothMap (Fn (ψ k)) (hFn_sm (ψ k)) (s (ψ k))))
        (ofSmooth (compSmoothMap (Fn (ψ k)) (hFn_sm (ψ k)) (s (ψ k)))) ≤
      dirichletForm (ofSmooth (s (ψ k))) (ofSmooth (s (ψ k))) := by
    rw [dirichletForm_ofSmooth, dirichletForm_ofSmooth, dirichletForm_ofSmooth,
      ← integral_add (integrable_inner_mgradient_self _) (integrable_inner_mgradient_self _)]
    refine integral_mono
      ((integrable_inner_mgradient_self _).add (integrable_inner_mgradient_self _))
      (integrable_inner_mgradient_self _) fun x ↦ ?_
    simp only [real_inner_self_eq_norm_sq]
    have hsm := ((s (ψ k)).contMDiff.of_le (n := ∞) (m := 1) (by simp)).mdifferentiable
      one_ne_zero x
    have hdp := mgradient_comp_deriv (((hFp_sm (ψ k)).differentiable (by simp)) _) hsm
    have hdn := mgradient_comp_deriv (((hFn_sm (ψ k)).differentiable (by simp)) _) hsm
    change ‖mgradient I (Fp (ψ k) ∘ s (ψ k)) x‖ ^ 2 +
      ‖mgradient I (Fn (ψ k) ∘ s (ψ k)) x‖ ^ 2 ≤ ‖mgradient I (s (ψ k)) x‖ ^ 2
    rw [hdp, hdn, hFn_der_eq, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg,
      mul_pow, mul_pow, sq_abs, sq_abs, ← add_mul]
    refine mul_le_of_le_one_left (sq_nonneg _) ?_
    set t := s (ψ k) x
    rw [(hasDerivAt_smoothPosPart (hδ (ψ k)) t).deriv,
      (hasDerivAt_smoothPosPart (hδ (ψ k)) (-t)).deriv]
    have hs0 : 0 < Real.sqrt (t ^ 2 + δ (ψ k) ^ 2) :=
      Real.sqrt_pos.2 (by have := hδ (ψ k); positivity)
    have hdiv : (t / Real.sqrt (t ^ 2 + δ (ψ k) ^ 2)) ^ 2 ≤ 1 := by
      rw [div_pow, div_le_one (sq_pos_of_pos hs0), Real.sq_sqrt (by have := hδ (ψ k); positivity)]
      linarith [sq_nonneg (δ (ψ k))]
    simp only [neg_sq, neg_div]; nlinarith
  have hsum_lim : Tendsto (fun k ↦
      dirichletForm uPos (ofSmooth (compSmoothMap (Fp (ψ k)) (hFp_sm (ψ k)) (s (ψ k)))) +
      dirichletForm uNeg (ofSmooth (compSmoothMap (Fn (ψ k)) (hFn_sm (ψ k)) (s (ψ k)))))
      atTop (𝓝 (dirichletForm uPos uPos + dirichletForm uNeg uNeg)) :=
    ((TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.1 (hweak₁.comp hφ₂.tendsto_atTop))
      (dirichletForm uPos)).add
      ((TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.1 hweak₂) (dirichletForm uNeg))
  have hsum_le (k : ℕ) :
      dirichletForm uPos (ofSmooth (compSmoothMap (Fp (ψ k)) (hFp_sm (ψ k)) (s (ψ k)))) +
      dirichletForm uNeg (ofSmooth (compSmoothMap (Fn (ψ k)) (hFn_sm (ψ k)) (s (ψ k)))) ≤
      Real.sqrt (dirichletForm uPos uPos + dirichletForm uNeg uNeg) *
        Real.sqrt (dirichletForm (ofSmooth (s (ψ k))) (ofSmooth (s (ψ k)))) := by
    set a₁ := Real.sqrt (dirichletForm uPos uPos)
    set a₂ := Real.sqrt (dirichletForm uNeg uNeg)
    set b₁ := Real.sqrt (dirichletForm
      (ofSmooth (compSmoothMap (Fp (ψ k)) (hFp_sm (ψ k)) (s (ψ k))))
      (ofSmooth (compSmoothMap (Fp (ψ k)) (hFp_sm (ψ k)) (s (ψ k)))))
    set b₂ := Real.sqrt (dirichletForm
      (ofSmooth (compSmoothMap (Fn (ψ k)) (hFn_sm (ψ k)) (s (ψ k))))
      (ofSmooth (compSmoothMap (Fn (ψ k)) (hFn_sm (ψ k)) (s (ψ k)))))
    have hcs2 : a₁ * b₁ + a₂ * b₂ ≤
        Real.sqrt ((a₁ ^ 2 + a₂ ^ 2) * (b₁ ^ 2 + b₂ ^ 2)) :=
      Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (a₁ * b₂ - a₂ * b₁)])
    have ha : a₁ ^ 2 + a₂ ^ 2 = dirichletForm uPos uPos + dirichletForm uNeg uNeg := by
      rw [Real.sq_sqrt (dirichletForm_self_nonneg _), Real.sq_sqrt (dirichletForm_self_nonneg _)]
    have hb : b₁ ^ 2 + b₂ ^ 2 ≤
        dirichletForm (ofSmooth (s (ψ k))) (ofSmooth (s (ψ k))) := by
      rw [Real.sq_sqrt (dirichletForm_self_nonneg _), Real.sq_sqrt (dirichletForm_self_nonneg _)]
      exact hD_sum k
    refine (add_le_add (dirichletForm_le_sqrt_mul_sqrt _ _)
      (dirichletForm_le_sqrt_mul_sqrt _ _)).trans (hcs2.trans ?_)
    rw [ha, Real.sqrt_mul (add_nonneg (dirichletForm_self_nonneg _) (dirichletForm_self_nonneg _))]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hb) (Real.sqrt_nonneg _)
  have hfinal := le_of_tendsto_of_tendsto hsum_lim
    (((Real.continuous_sqrt.tendsto _).comp hD_lim).const_mul _)
    (Filter.Eventually.of_forall hsum_le)
  have hS0 : 0 ≤ dirichletForm uPos uPos + dirichletForm uNeg uNeg :=
    add_nonneg (dirichletForm_self_nonneg _) (dirichletForm_self_nonneg _)
  rcases hS0.eq_or_lt with h0 | hpos
  · rw [← h0]; exact dirichletForm_self_nonneg u
  · have hsqrt_pos : 0 < Real.sqrt (dirichletForm uPos uPos + dirichletForm uNeg uNeg) :=
      Real.sqrt_pos.2 hpos
    have hsq := Real.sq_sqrt hS0
    have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _)
      (by nlinarith : Real.sqrt (dirichletForm uPos uPos + dirichletForm uNeg uNeg) ≤
        Real.sqrt (dirichletForm u u)) 2
    rwa [hsq, Real.sq_sqrt (dirichletForm_self_nonneg u)] at h2

/-- The **positive part** `u₊ ∈ H¹(M)` of `u ∈ H¹(M)`. -/
def posPartH1 (u : SobolevH1 I M) : SobolevH1 I M :=
  (exists_posPart_negPart u).choose

/-- The **negative part** `u₋ ∈ H¹(M)` of `u ∈ H¹(M)`. -/
def negPartH1 (u : SobolevH1 I M) : SobolevH1 I M :=
  (exists_posPart_negPart u).choose_spec.choose

/-- The **absolute value** `|u| = u₊ + u₋ ∈ H¹(M)` of `u ∈ H¹(M)`. -/
def absH1 (u : SobolevH1 I M) : SobolevH1 I M :=
  posPartH1 u + negPartH1 u

/-- `toLp (posPartH1 u)` agrees a.e. with `max (toLp u) 0`. -/
theorem toLp_posPartH1_ae (u : SobolevH1 I M) :
    toLp (posPartH1 u) =ᵐ[riemannianVolume I M] fun x ↦ max (toLp u x) 0 :=
  (exists_posPart_negPart u).choose_spec.choose_spec.1

/-- `toLp (negPartH1 u)` agrees a.e. with `max (-toLp u) 0`. -/
theorem toLp_negPartH1_ae (u : SobolevH1 I M) :
    toLp (negPartH1 u) =ᵐ[riemannianVolume I M] fun x ↦ max (-toLp u x) 0 :=
  (exists_posPart_negPart u).choose_spec.choose_spec.2.1

/-- `toLp (absH1 u)` agrees a.e. with `|toLp u|`. -/
theorem toLp_absH1_ae (u : SobolevH1 I M) :
    toLp (absH1 u) =ᵐ[riemannianVolume I M] fun x ↦ |toLp u x| := by
  rw [absH1, map_add]
  filter_upwards [Lp.coeFn_add (toLp (posPartH1 u)) (toLp (negPartH1 u)),
    toLp_posPartH1_ae u, toLp_negPartH1_ae u] with x hadd hp hn
  rw [hadd, Pi.add_apply, hp, hn]
  rcases le_total (toLp u x) 0 with h | h
  · rw [max_eq_right h, max_eq_left (neg_nonneg.2 h), zero_add, abs_of_nonpos h]
  · rw [max_eq_left h, max_eq_right (neg_nonpos.2 h), add_zero, abs_of_nonneg h]

/-- Dirichlet energy splitting: `D(u₊, u₊) + D(u₋, u₋) ≤ D(u, u)`. -/
theorem dirichletForm_posPartH1_add_negPartH1_le (u : SobolevH1 I M) :
    dirichletForm (posPartH1 u) (posPartH1 u) + dirichletForm (negPartH1 u) (negPartH1 u) ≤
      dirichletForm u u :=
  (exists_posPart_negPart u).choose_spec.choose_spec.2.2

/-- The Dirichlet energy of `posPartH1 u` is at most `dirichletForm u u`. -/
theorem dirichletForm_posPartH1_le (u : SobolevH1 I M) :
    dirichletForm (posPartH1 u) (posPartH1 u) ≤ dirichletForm u u := by
  linarith [dirichletForm_posPartH1_add_negPartH1_le u, dirichletForm_self_nonneg (negPartH1 u)]

/-- The Dirichlet energy of `negPartH1 u` is at most `dirichletForm u u`. -/
theorem dirichletForm_negPartH1_le (u : SobolevH1 I M) :
    dirichletForm (negPartH1 u) (negPartH1 u) ≤ dirichletForm u u := by
  linarith [dirichletForm_posPartH1_add_negPartH1_le u, dirichletForm_self_nonneg (posPartH1 u)]

/-- On a closed manifold with a `C¹` metric, `u = posPartH1 u - negPartH1 u`. -/
@[simp]
theorem posPartH1_sub_negPartH1 [IsManifold I ∞ M] [T2Space M]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    (u : SobolevH1 I M) : posPartH1 u - negPartH1 u = u := by
  apply toLp_injective; rw [map_sub]; apply Lp.ext
  filter_upwards [Lp.coeFn_sub (toLp (posPartH1 u)) (toLp (negPartH1 u)),
    toLp_posPartH1_ae u, toLp_negPartH1_ae u] with x hsub hp hn
  rw [hsub, Pi.sub_apply, hp, hn]
  rcases le_total (toLp u x) 0 with h | h
  · rw [max_eq_right h, max_eq_left (neg_nonneg.2 h)]; ring
  · rw [max_eq_left h, max_eq_right (neg_nonpos.2 h)]; ring

/-- On a closed manifold with a `C¹` metric, `posPartH1 0 = 0`. -/
@[simp]
theorem posPartH1_zero [IsManifold I ∞ M] [T2Space M]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)] :
    posPartH1 (0 : SobolevH1 I M) = 0 := by
  apply toLp_injective; rw [map_zero]; apply Lp.ext
  filter_upwards [toLp_posPartH1_ae (I := I) (M := M) 0,
    Lp.coeFn_zero ℝ 2 (riemannianVolume I M)] with x hp h0
  rw [hp, map_zero, h0, Pi.zero_apply, max_self]

/-- On a closed manifold with a `C¹` metric, `negPartH1 0 = 0`. -/
@[simp]
theorem negPartH1_zero [IsManifold I ∞ M] [T2Space M]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)] :
    negPartH1 (0 : SobolevH1 I M) = 0 := by
  apply toLp_injective; rw [map_zero]; apply Lp.ext
  filter_upwards [toLp_negPartH1_ae (I := I) (M := M) 0,
    Lp.coeFn_zero ℝ 2 (riemannianVolume I M)] with x hn h0
  rw [hn, map_zero, h0, Pi.zero_apply, neg_zero, max_self]

/-- On a closed manifold with a `C¹` metric, `absH1 0 = 0`. -/
@[simp]
theorem absH1_zero [IsManifold I ∞ M] [T2Space M]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)] :
    absH1 (0 : SobolevH1 I M) = 0 := by
  rw [absH1, posPartH1_zero, negPartH1_zero, add_zero]

/-- The Dirichlet energy of `absH1 u` is at most `dirichletForm u u` (for a `C¹` metric). -/
theorem dirichletForm_absH1_le [IsManifold I ∞ M] [T2Space M]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    (u : SobolevH1 I M) : dirichletForm (absH1 u) (absH1 u) ≤ dirichletForm u u := by
  obtain ⟨s, hs⟩ := exists_seq_ofSmooth_tendsto u
  let δ (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)
  have hδ (n : ℕ) : 0 < δ n := by dsimp [δ]; positivity
  let Fa (n : ℕ) : ℝ → ℝ := fun t ↦ Real.sqrt (t ^ 2 + δ n ^ 2) - δ n
  have hFa_sm (n : ℕ) : ContDiff ℝ ∞ (Fa n) :=
    (((contDiff_id.pow 2).add contDiff_const).sqrt (fun t ↦ by have := hδ n; positivity)).sub
      contDiff_const
  have hFa_der (n : ℕ) (t : ℝ) : |deriv (Fa n) t| ≤ 1 := by
    have hd : HasDerivAt (Fa n) (t / Real.sqrt (t ^ 2 + δ n ^ 2)) t :=
      (hasDerivAt_sqrt_sq_add (hδ n) t).sub_const (δ n)
    rw [hd.deriv, abs_div, abs_of_pos (Real.sqrt_pos.2 (by have := hδ n; positivity)),
      div_le_one (Real.sqrt_pos.2 (by have := hδ n; positivity)), ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (δ n)])
  have hFa0 (n : ℕ) : |Fa n 0| ≤ 0 := by
    simp only [Fa, zero_pow two_ne_zero, zero_add, Real.sqrt_sq (hδ n).le, sub_self, abs_zero,
      le_rfl]
  have hFa_lim (t : ℝ) : Tendsto (fun n ↦ Fa n t) atTop (𝓝 |t|) := by
    have hδ0 : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hsq : Tendsto (fun n ↦ Real.sqrt (t ^ 2 + δ n ^ 2)) atTop (𝓝 |t|) := by
      have h1 : Tendsto (fun n ↦ t ^ 2 + δ n ^ 2) atTop (𝓝 (t ^ 2 + 0 ^ 2)) :=
        tendsto_const_nhds.add (hδ0.pow 2)
      simpa only [Function.comp_def, zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs] using
        (Real.continuous_sqrt.tendsto _).comp h1
    simpa only [sub_zero] using hsq.sub hδ0
  obtain ⟨v, φ, hφ, hweak, hae⟩ := exists_weak_limit_of_compSmooth_approx
    (F := abs) (F_seq := Fa) hFa_sm zero_le_one hFa_der hFa0 hFa_lim hs
  rw [← toLp_injective (Lp.ext (hae.trans (toLp_absH1_ae u).symm))]
  simpa only [one_pow, one_mul] using
    dirichletForm_le_mul_of_weak_approx hFa_sm hFa_der hφ hs hweak

/-- The `H¹` norm of `absH1 u` is at most `‖u‖` (for a `C¹` metric). -/
theorem norm_absH1_le [IsManifold I ∞ M] [T2Space M]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    (u : SobolevH1 I M) : ‖absH1 u‖ ≤ ‖u‖ := by
  have hL2 : ‖toLp (absH1 u)‖ ^ 2 = ‖toLp u‖ ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq, ← Lp.integral_norm_sq_eq_norm_sq]
    refine integral_congr_ae ?_
    filter_upwards [toLp_absH1_ae u] with x hx
    rw [hx, Real.norm_eq_abs, Real.norm_eq_abs, abs_abs]
  have hsq : ‖absH1 u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [norm_sq_eq_dirichletForm_add, norm_sq_eq_dirichletForm_add, hL2]
    linarith [dirichletForm_absH1_le u]
  exact le_of_sq_le_sq hsq (norm_nonneg u)

/-! ### Truncated power test functions for Moser iteration -/

private theorem contDiff_infty_intervalIntegral {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun t : ℝ ↦ ∫ r in (0 : ℝ)..t, f r) := by
  have hderiv (t : ℝ) : HasDerivAt (fun x : ℝ ↦ ∫ r in (0 : ℝ)..x, f r) (f t) t :=
    intervalIntegral.integral_hasDerivAt_right (hf.continuous.intervalIntegrable 0 t)
      hf.continuous.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuous.continuousAt
  rw [contDiff_infty]; intro k; cases k with
  | zero => exact contDiff_zero.2 (Differentiable.continuous fun t ↦ (hderiv t).differentiableAt)
  | succ k =>
    rw [Nat.cast_add_one, contDiff_succ_iff_deriv]
    refine ⟨fun t ↦ (hderiv t).differentiableAt, by simp, ?_⟩
    rw [show deriv (fun x : ℝ ↦ ∫ r in (0 : ℝ)..x, f r) = f from
      funext fun t ↦ (hderiv t).deriv]
    exact hf.of_le (by simp)

private def smoothMinPos (L δ t : ℝ) : ℝ :=
  let p := (t + Real.sqrt (t ^ 2 + δ ^ 2)) / 2
  (p + L - Real.sqrt ((p - L) ^ 2 + δ ^ 2)) / 2 + δ

private theorem smoothMinPos_pos {L δ : ℝ} (hL : 0 < L) (hδ : 0 < δ) (t : ℝ) :
    0 < smoothMinPos L δ t := by
  dsimp only [smoothMinPos]
  set p := (t + Real.sqrt (t ^ 2 + δ ^ 2)) / 2
  have hp : 0 < p := by
    have h1 : |t| < Real.sqrt (t ^ 2 + δ ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith)
    dsimp only [p]; linarith [neg_le_abs t]
  have hsq : Real.sqrt ((p - L) ^ 2 + δ ^ 2) < p + L + δ :=
    (Real.sqrt_lt' (by linarith)).2 (by nlinarith [mul_pos hp hL])
  linarith

private theorem smoothMinPos_le (L δ t : ℝ) : smoothMinPos L δ t ≤ L + δ := by
  dsimp only [smoothMinPos]
  set p := (t + Real.sqrt (t ^ 2 + δ ^ 2)) / 2
  have h1 : p - L ≤ Real.sqrt ((p - L) ^ 2 + δ ^ 2) :=
    (le_abs_self _).trans ((Real.sqrt_sq_eq_abs _).symm.trans_le
      (Real.sqrt_le_sqrt (by linarith [sq_nonneg δ])))
  linarith

private theorem contDiff_smoothMinPos {L δ : ℝ} (hδ : 0 < δ) :
    ContDiff ℝ ∞ (smoothMinPos L δ) := by
  unfold smoothMinPos
  have hp : ContDiff ℝ ∞ (fun t : ℝ ↦ (t + Real.sqrt (t ^ 2 + δ ^ 2)) / 2) :=
    (contDiff_id.add (((contDiff_id.pow 2).add contDiff_const).sqrt
      fun t ↦ by positivity)).div_const 2
  exact (((hp.add contDiff_const).sub (((hp.sub contDiff_const).pow 2).add contDiff_const |>.sqrt
    fun t ↦ by positivity)).div_const 2).add contDiff_const

private theorem tendsto_smoothMinPos (L t : ℝ) :
    Tendsto (fun n : ℕ ↦ smoothMinPos L (1 / (n + 1 : ℝ)) t)
      atTop (𝓝 (min (max t 0) L)) := by
  have hδ : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n + 1 : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hp : Tendsto (fun n : ℕ ↦ (t + Real.sqrt (t ^ 2 + (1 / (n + 1 : ℝ)) ^ 2)) / 2)
      atTop (𝓝 (max t 0)) := by
    simpa [smoothPosPart] using (tendsto_smoothPosPart t).add (hδ.div_const 2)
  have hsq : Tendsto (fun n : ℕ ↦
      Real.sqrt (((t + Real.sqrt (t ^ 2 + (1 / (n + 1 : ℝ)) ^ 2)) / 2 - L) ^ 2 +
        (1 / (n + 1 : ℝ)) ^ 2)) atTop (𝓝 |max t 0 - L|) := by
    have h1 : Tendsto (fun n : ℕ ↦
        ((t + Real.sqrt (t ^ 2 + (1 / (n + 1 : ℝ)) ^ 2)) / 2 - L) ^ 2 + (1 / (n + 1 : ℝ)) ^ 2)
        atTop (𝓝 ((max t 0 - L) ^ 2 + 0 ^ 2)) :=
      ((hp.sub (tendsto_const_nhds (x := L))).pow 2).add (hδ.pow 2)
    simpa only [Function.comp_def, zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs] using
      (Real.continuous_sqrt.tendsto _).comp h1
  have hlim := (((hp.add (tendsto_const_nhds (x := L))).sub hsq).div_const 2).add hδ
  have heq : (max t 0 + L - |max t 0 - L|) / 2 + 0 = min (max t 0) L := by
    rcases le_total (max t 0) L with h | h
    · rw [abs_of_nonpos (sub_nonpos.2 h), min_eq_left h]; ring
    · rw [abs_of_nonneg (sub_nonneg.2 h), min_eq_right h]; ring
  rw [heq] at hlim; exact hlim

private def moserDeriv (q L δ r : ℝ) : ℝ :=
  (Real.smoothTransition (r / δ) +
    (q - 1) * (Real.smoothTransition (r / δ) * Real.smoothTransition ((L - r) / δ))) *
    (smoothMinPos L δ r) ^ (q - 1)

private theorem contDiff_moserDeriv {q L δ : ℝ} (hL : 0 < L) (hδ : 0 < δ) :
    ContDiff ℝ ∞ (moserDeriv q L δ) := by
  unfold moserDeriv
  have h1 : ContDiff ℝ ∞ (fun r ↦ Real.smoothTransition (r / δ)) :=
    (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp (contDiff_id.div_const δ)
  have h2 : ContDiff ℝ ∞ (fun r ↦ Real.smoothTransition ((L - r) / δ)) :=
    (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp
      ((contDiff_const.sub contDiff_id).div_const δ)
  have h3 : ContDiff ℝ ∞ (fun r ↦ (smoothMinPos L δ r) ^ (q - 1)) :=
    contDiff_iff_contDiffAt.2 fun r ↦
      (Real.contDiffAt_rpow_const_of_ne (smoothMinPos_pos hL hδ r).ne').comp r
        (contDiff_smoothMinPos hδ).contDiffAt
  exact (h1.add (contDiff_const.mul (h1.mul h2))).mul h3

private theorem moserDeriv_nonneg_and_le {q L δ : ℝ} (hq : 1 ≤ q) (hL : 0 < L)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (r : ℝ) :
    0 ≤ moserDeriv q L δ r ∧ moserDeriv q L δ r ≤ q * (L + 1) ^ (q - 1) := by
  unfold moserDeriv
  have ha0 := Real.smoothTransition.nonneg (r / δ)
  have ha1 := Real.smoothTransition.le_one (r / δ)
  have hb0 := Real.smoothTransition.nonneg ((L - r) / δ)
  have hb1 := Real.smoothTransition.le_one ((L - r) / δ)
  have hm0 := (smoothMinPos_pos hL hδ r).le
  have hm1 : smoothMinPos L δ r ≤ L + 1 := (smoothMinPos_le L δ r).trans (by linarith)
  have hc1 : Real.smoothTransition (r / δ) +
      (q - 1) * (Real.smoothTransition (r / δ) * Real.smoothTransition ((L - r) / δ)) ≤ q := by
    nlinarith [mul_le_mul_of_nonneg_left hb1 ha0]
  exact ⟨mul_nonneg (by nlinarith [mul_nonneg ha0 hb0]) (Real.rpow_nonneg hm0 _),
    mul_le_mul hc1 (Real.rpow_le_rpow hm0 hm1 (by linarith))
      (Real.rpow_nonneg hm0 _) (by linarith)⟩

private theorem intervalIntegral_moserDeriv_lim {q L : ℝ} (hq : 1 ≤ q) (hL : 0 < L) (t : ℝ) :
    ∫ r in (0 : ℝ)..t,
      (((if 0 < r then (1 : ℝ) else 0) + (q - 1) * (if 0 < r ∧ r < L then (1 : ℝ) else 0)) *
        (min (max r 0) L) ^ (q - 1)) =
      max t 0 * (min (max t 0) L) ^ (q - 1) := by
  set g : ℝ → ℝ := fun r ↦
    ((if 0 < r then (1 : ℝ) else 0) + (q - 1) * (if 0 < r ∧ r < L then (1 : ℝ) else 0)) *
      (min (max r 0) L) ^ (q - 1)
  have hpow_int (b : ℝ) (hb0 : 0 ≤ b) (hbL : b ≤ L) : ∫ r in (0 : ℝ)..b, g r = b ^ q := by
    have heq : EqOn g (fun r ↦ q * r ^ (q - 1)) (uIoo 0 b) := fun r hr ↦ by
      rw [uIoo_of_le hb0] at hr
      have hrL : r < L := hr.2.trans_le hbL
      simp only [g, ite_eq_left hr.1, ite_eq_left (And.intro hr.1 hrL), max_eq_left hr.1.le,
        min_eq_left hrL.le]
      ring
    rw [intervalIntegral.integral_congr_uIoo heq, intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.zero_rpow (by linarith),
      sub_zero, mul_div_cancel₀ _ (by linarith)]
  rcases le_or_gt t 0 with ht0 | ht0
  · rw [max_eq_right ht0, zero_mul]
    have h0 : ∫ r in (0 : ℝ)..t, g r = ∫ _r in (0 : ℝ)..t, (0 : ℝ) :=
      intervalIntegral.integral_congr_uIoo fun r hr ↦ by
        rw [uIoo_of_ge ht0] at hr
        have hnot : ¬(0 < r) := not_lt.2 hr.2.le
        simp [g, hnot]
    rw [h0, intervalIntegral.integral_zero]
  · rcases le_or_gt t L with htL | htL
    · rw [hpow_int t ht0.le htL, max_eq_left ht0.le, min_eq_left htL,
        ← Real.rpow_one_add' ht0.le (by linarith : 1 + (q - 1) ≠ 0), add_sub_cancel]
    · have hint1 : IntervalIntegrable g volume 0 L := by
        have hcont : Continuous (fun r : ℝ ↦ q * r ^ (q - 1)) :=
          continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr (by linarith))
        refine (hcont.intervalIntegrable 0 L).congr_ae ?_
        rw [uIoc_of_le hL.le, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
        simp only [g, ite_eq_left hr.1, ite_eq_left (And.intro hr.1 hr.2),
          max_eq_left hr.1.le, min_eq_left hr.2.le]
        ring
      have hint2 : IntervalIntegrable g volume L t := by
        refine (intervalIntegrable_const (c := L ^ (q - 1))).congr_ae ?_
        rw [uIoc_of_le htL.le]
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
        have hpos : 0 < r := hL.trans hr.1
        have hnotL : ¬(r < L) := not_lt.2 hr.1.le
        simp only [g, ite_eq_left hpos, ite_eq_right (fun h : 0 < r ∧ r < L ↦ hnotL h.2),
          max_eq_left hpos.le, min_eq_right hr.1.le, mul_zero, add_zero, one_mul]
      rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2,
        hpow_int L hL.le le_rfl]
      have h2 : ∫ r in L..t, g r = (t - L) * L ^ (q - 1) := by
        rw [intervalIntegral.integral_congr_uIoo (g := fun _ ↦ L ^ (q - 1)) fun r hr ↦ by
          rw [uIoo_of_le htL.le] at hr
          have hpos : 0 < r := hL.trans hr.1
          have hnotL : ¬(r < L) := not_lt.2 hr.1.le
          simp only [g, ite_eq_left hpos, ite_eq_right (fun h : 0 < r ∧ r < L ↦ hnotL h.2),
            max_eq_left hpos.le, min_eq_right hr.1.le, mul_zero, add_zero, one_mul],
          intervalIntegral.integral_const, smul_eq_mul]
      rw [h2, max_eq_left ht0.le, min_eq_right htL.le,
        show L ^ q = L * L ^ (q - 1) by
          rw [← Real.rpow_one_add' hL.le (by linarith : 1 + (q - 1) ≠ 0), add_sub_cancel]]
      ring

private theorem tendsto_moserApprox {q L : ℝ} (hq : 1 ≤ q) (hL : 0 < L) (t : ℝ) :
    Tendsto (fun n : ℕ ↦ ∫ r in (0 : ℝ)..t, moserDeriv q L (1 / (n + 1 : ℝ)) r)
      atTop (𝓝 (max t 0 * (min (max t 0) L) ^ (q - 1))) := by
  let δ (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)
  have hδ (n : ℕ) : 0 < δ n := by dsimp [δ]; positivity
  have hδ1 (n : ℕ) : δ n ≤ 1 := by dsimp [δ]; rw [div_le_one (by positivity)]; linarith
  let g (r : ℝ) : ℝ :=
    ((if 0 < r then (1 : ℝ) else 0) + (q - 1) * (if 0 < r ∧ r < L then (1 : ℝ) else 0)) *
      (min (max r 0) L) ^ (q - 1)
  have hstep (c : ℝ) (hc : c ≠ 0) : Tendsto (fun n ↦ Real.smoothTransition (c / δ n))
      atTop (𝓝 (if 0 < c then (1 : ℝ) else 0)) := by
    rcases lt_or_gt_of_ne hc with hlt | hgt
    · rw [ite_eq_right (not_lt.2 hlt.le)]
      exact tendsto_const_nhds.congr fun n ↦
        (Real.smoothTransition.zero_of_nonpos
          (div_nonpos_of_nonpos_of_nonneg hlt.le (hδ n).le)).symm
    · rw [ite_eq_left hgt]
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / c)
      refine tendsto_const_nhds.congr' ((eventually_ge_atTop N).mono fun n hn ↦
        (Real.smoothTransition.one_of_one_le ?_).symm)
      rw [one_le_div (hδ n)]; dsimp [δ]; rw [div_le_iff₀ (by positivity : (0 : ℝ) < n + 1)]
      have : 1 / c < (n : ℝ) + 1 := hN.trans_le (by exact_mod_cast hn.trans (Nat.le_succ n))
      linarith [(div_lt_iff₀ hgt).1 this]
  have hlim_int (a b : ℝ) : Tendsto (fun n ↦ ∫ r in Ioc a b, moserDeriv q L (δ n) r)
      atTop (𝓝 (∫ r in Ioc a b, g r)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ q * (L + 1) ^ (q - 1))
      (fun n ↦ (contDiff_moserDeriv hL (hδ n)).continuous.aestronglyMeasurable)
      (integrableOn_const (by simp))
      (fun n ↦ Filter.Eventually.of_forall fun r ↦ by
        have ⟨h0, h1⟩ := moserDeriv_nonneg_and_le hq hL (hδ n) (hδ1 n) r
        rwa [Real.norm_of_nonneg h0]) ?_
    filter_upwards
      [ae_restrict_of_ae (MeasureTheory.compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))),
        ae_restrict_of_ae (MeasureTheory.compl_mem_ae_iff.2 (measure_singleton L))] with r hr0 hrL
    have ha := hstep r hr0
    have hrL' : r ≠ L := fun h ↦ hrL (mem_singleton_iff.2 h)
    have hb := hstep (L - r) (sub_ne_zero.2 hrL'.symm)
    have hpow : Tendsto (fun n ↦ (smoothMinPos L (δ n) r) ^ (q - 1)) atTop
        (𝓝 ((min (max r 0) L) ^ (q - 1))) :=
      ((Real.continuous_rpow_const (by linarith)).tendsto _).comp (tendsto_smoothMinPos L r)
    have hmul : (if 0 < r then (1 : ℝ) else 0) * (if 0 < L - r then (1 : ℝ) else 0) =
        if 0 < r ∧ r < L then (1 : ℝ) else 0 := by
      split_ifs <;> simp_all [sub_pos]
    have hcomb := (ha.add ((ha.mul hb).const_mul (q - 1))).mul hpow
    rwa [hmul] at hcomb
  rw [← intervalIntegral_moserDeriv_lim hq hL t]
  exact (hlim_int 0 t).sub (hlim_int t 0)

/-- **Moser iteration truncated power functions in `H¹(M)`.**
For `s ≥ 1`, `L > 0`, and `u ∈ H¹(M)`, there exist `v, w ∈ H¹(M)` with
`toLp v =ᵐ max (toLp u) 0 * (min (max (toLp u) 0) L) ^ (s - 1)`,
`toLp w =ᵐ max (toLp u) 0 * (min (max (toLp u) 0) L) ^ (2 * s - 2)`, and
`dirichletForm v v ≤ s ^ 2 * dirichletForm u w`. -/
theorem exists_moser_truncPow {s L : ℝ} (hs : 1 ≤ s) (hL : 0 < L) (u : SobolevH1 I M) :
    ∃ v w : SobolevH1 I M,
      (toLp v =ᵐ[riemannianVolume I M]
        fun x ↦ max (toLp u x) 0 * (min (max (toLp u x) 0) L) ^ (s - 1)) ∧
      (toLp w =ᵐ[riemannianVolume I M]
        fun x ↦ max (toLp u x) 0 * (min (max (toLp u x) 0) L) ^ (2 * s - 2)) ∧
      dirichletForm v v ≤ s ^ 2 * dirichletForm u w := by
  obtain ⟨seq, hseq⟩ := exists_seq_ofSmooth_tendsto u
  let δ (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)
  have hδ (n : ℕ) : 0 < δ n := by dsimp [δ]; positivity
  have hδ1 (n : ℕ) : δ n ≤ 1 := by dsimp [δ]; rw [div_le_one (by positivity)]; linarith
  let mkFn (q : ℝ) (n : ℕ) (t : ℝ) : ℝ := ∫ r in (0 : ℝ)..t, moserDeriv q L (δ n) r
  have hFn_sm (q : ℝ) (n : ℕ) : ContDiff ℝ ∞ (mkFn q n) :=
    contDiff_infty_intervalIntegral (contDiff_moserDeriv hL (hδ n))
  have hFn_der (q : ℝ) (n : ℕ) (t : ℝ) : deriv (mkFn q n) t = moserDeriv q L (δ n) t :=
    (intervalIntegral.integral_hasDerivAt_right
      ((contDiff_moserDeriv hL (hδ n)).continuous.intervalIntegrable 0 t)
      (contDiff_moserDeriv hL (hδ n)).continuous.stronglyMeasurable.stronglyMeasurableAtFilter
      (contDiff_moserDeriv hL (hδ n)).continuous.continuousAt).deriv
  have hFn_bd (q : ℝ) (hq : 1 ≤ q) (n : ℕ) (t : ℝ) :
      |deriv (mkFn q n) t| ≤ q * (L + 1) ^ (q - 1) := by
    rw [hFn_der]
    have ⟨h0, h1⟩ := moserDeriv_nonneg_and_le hq hL (hδ n) (hδ1 n) t
    rwa [abs_of_nonneg h0]
  have hFn0 (q : ℝ) (n : ℕ) : |mkFn q n 0| ≤ 0 := by
    simp only [mkFn, intervalIntegral.integral_same, abs_zero, le_rfl]
  have h2s : 1 ≤ 2 * s - 1 := by linarith
  obtain ⟨v, φ₁, hφ₁, hweak₁, hae₁⟩ := exists_weak_limit_of_compSmooth_approx
    (F := fun t ↦ max t 0 * (min (max t 0) L) ^ (s - 1)) (F_seq := mkFn s)
    (hFn_sm s) (by positivity) (hFn_bd s hs) (hFn0 s) (tendsto_moserApprox hs hL) hseq
  obtain ⟨w, φ₂, hφ₂, hweak₂, hae₂⟩ := exists_weak_limit_of_compSmooth_approx
    (F := fun t ↦ max t 0 * (min (max t 0) L) ^ (2 * s - 2))
    (F_seq := fun k ↦ mkFn (2 * s - 1) (φ₁ k)) (fun k ↦ hFn_sm (2 * s - 1) (φ₁ k))
    (by positivity) (fun k ↦ hFn_bd (2 * s - 1) h2s (φ₁ k))
    (fun k ↦ hFn0 (2 * s - 1) (φ₁ k))
    (fun t ↦ by
      have h : Tendsto (fun k ↦ mkFn (2 * s - 1) (φ₁ k) t) atTop
          (𝓝 (max t 0 * (min (max t 0) L) ^ (2 * s - 1 - 1))) :=
        (tendsto_moserApprox h2s hL t).comp hφ₁.tendsto_atTop
      rwa [show 2 * s - 1 - 1 = 2 * s - 2 by ring] at h)
    (hseq.comp hφ₁.tendsto_atTop)
  refine ⟨v, w, hae₁, hae₂, ?_⟩
  set ψ := φ₁ ∘ φ₂
  have hmoser_pt (k : ℕ) (r : ℝ) :
      (moserDeriv s L (δ (ψ k)) r) ^ 2 ≤ s ^ 2 * moserDeriv (2 * s - 1) L (δ (ψ k)) r := by
    unfold moserDeriv
    set a := Real.smoothTransition (r / δ (ψ k))
    set b := a * Real.smoothTransition ((L - r) / δ (ψ k))
    set m := smoothMinPos L (δ (ψ k)) r
    have ha0 : 0 ≤ a := Real.smoothTransition.nonneg _
    have ha1 : a ≤ 1 := Real.smoothTransition.le_one _
    have hb0 : 0 ≤ b := mul_nonneg ha0 (Real.smoothTransition.nonneg _)
    have hba : b ≤ a := mul_le_of_le_one_right ha0 (Real.smoothTransition.le_one _)
    have hm : 0 < m := smoothMinPos_pos hL (hδ (ψ k)) r
    have hcoeff : (a + (s - 1) * b) ^ 2 ≤ s ^ 2 * (a + (2 * s - 1 - 1) * b) := by
      have h1 : a + (s - 1) * b ≤ s * a := by nlinarith
      have h2 : (a + (s - 1) * b) ^ 2 ≤ (s * a) ^ 2 := pow_le_pow_left₀ (by nlinarith) h1 2
      have h3 : (s * a) ^ 2 ≤ s ^ 2 * a := by
        rw [mul_pow]; exact mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg s)
      have h4 : s ^ 2 * a ≤ s ^ 2 * (a + (2 * s - 1 - 1) * b) :=
        mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg s)
      linarith
    have hpow : (m ^ (s - 1)) ^ 2 = m ^ (2 * s - 1 - 1) := by
      rw [← Real.rpow_natCast (m ^ (s - 1)) 2, ← Real.rpow_mul hm.le]; congr 1; push_cast; ring
    calc ((a + (s - 1) * b) * m ^ (s - 1)) ^ 2
        = (a + (s - 1) * b) ^ 2 * m ^ (2 * s - 1 - 1) := by rw [mul_pow, hpow]
      _ ≤ (s ^ 2 * (a + (2 * s - 1 - 1) * b)) * m ^ (2 * s - 1 - 1) :=
          mul_le_mul_of_nonneg_right hcoeff (Real.rpow_nonneg hm.le _)
      _ = s ^ 2 * ((a + (2 * s - 1 - 1) * b) * m ^ (2 * s - 1 - 1)) := by ring
  let Gseq (k : ℕ) : SobolevH1 I M :=
    ofSmooth (compSmoothMap (mkFn (2 * s - 1) (ψ k)) (hFn_sm (2 * s - 1) (ψ k)) (seq (ψ k)))
  have hD_step (k : ℕ) :
      dirichletForm (ofSmooth (compSmoothMap (mkFn s (ψ k)) (hFn_sm s (ψ k)) (seq (ψ k))))
        (ofSmooth (compSmoothMap (mkFn s (ψ k)) (hFn_sm s (ψ k)) (seq (ψ k)))) ≤
      s ^ 2 * dirichletForm (ofSmooth (seq (ψ k))) (Gseq k) := by
    rw [dirichletForm_ofSmooth, dirichletForm_ofSmooth, ← integral_const_mul]
    refine integral_mono (integrable_inner_mgradient_self _)
      ((continuous_inner_mgradient ((seq (ψ k)).contMDiff.of_le (by simp))
        ((compSmoothMap (mkFn (2 * s - 1) (ψ k)) (hFn_sm (2 * s - 1) (ψ k))
          (seq (ψ k))).contMDiff.of_le (by simp))).integrable_of_compactSpace.const_mul _)
      fun x ↦ ?_
    have hsm := ((seq (ψ k)).contMDiff.of_le (n := ∞) (m := 1) (by simp)).mdifferentiable
      one_ne_zero x
    have hdf := mgradient_comp_deriv (((hFn_sm s (ψ k)).differentiable (by simp)) _) hsm
    have hdg := mgradient_comp_deriv (((hFn_sm (2 * s - 1) (ψ k)).differentiable (by simp)) _) hsm
    change ⟪mgradient I (mkFn s (ψ k) ∘ seq (ψ k)) x,
      mgradient I (mkFn s (ψ k) ∘ seq (ψ k)) x⟫_ℝ ≤ s ^ 2 *
      ⟪mgradient I (seq (ψ k)) x, mgradient I (mkFn (2 * s - 1) (ψ k) ∘ seq (ψ k)) x⟫_ℝ
    rw [hdf, hdg, hFn_der, hFn_der, real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs, inner_smul_right, real_inner_self_eq_norm_sq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hmoser_pt k (seq (ψ k) x)) (sq_nonneg _)
  obtain ⟨CG, hCG⟩ := isBounded_iff_forall_norm_le.mp hweak₂.isBounded_range_of_toWeakSpace
  have hRHS_lim : Tendsto (fun k ↦ dirichletForm (ofSmooth (seq (ψ k))) (Gseq k))
      atTop (𝓝 (dirichletForm u w)) := by
    have h1 : Tendsto (fun k ↦ dirichletForm u (Gseq k)) atTop (𝓝 (dirichletForm u w)) :=
      (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.1 hweak₂) (dirichletForm u)
    have h2 : Tendsto (fun k ↦ dirichletForm (ofSmooth (seq (ψ k)) - u) (Gseq k))
        atTop (𝓝 0) := by
      have hseqψ : Tendsto (fun k ↦ ofSmooth (seq (ψ k))) atTop (𝓝 u) :=
        hseq.comp (hφ₁.comp hφ₂).tendsto_atTop
      have hnorm0 : Tendsto (fun k ↦ ‖ofSmooth (seq (ψ k)) - u‖) atTop (𝓝 0) := by
        simpa only [sub_self, norm_zero] using (hseqψ.sub (tendsto_const_nhds (x := u))).norm
      have hlim0 : Tendsto (fun k ↦ max CG 0 * ‖ofSmooth (seq (ψ k)) - u‖)
          atTop (𝓝 0) := by
        simpa only [mul_zero] using hnorm0.const_mul (max CG 0)
      refine squeeze_zero_norm (fun k ↦ ?_) hlim0
      have habs_le (a b : SobolevH1 I M) : |dirichletForm a b| ≤ ‖a‖ * ‖b‖ := by
        have hcs (x y : SobolevH1 I M) : dirichletForm x y ≤ ‖x‖ * ‖y‖ :=
          (dirichletForm_le_sqrt_mul_sqrt x y).trans (mul_le_mul
            (Real.sqrt_le_iff.2 ⟨norm_nonneg x, by
              rw [norm_sq_eq_dirichletForm_add]; linarith [sq_nonneg ‖toLp x‖]⟩)
            (Real.sqrt_le_iff.2 ⟨norm_nonneg y, by
              rw [norm_sq_eq_dirichletForm_add]; linarith [sq_nonneg ‖toLp y‖]⟩)
            (Real.sqrt_nonneg _) (norm_nonneg x))
        exact abs_le.2 ⟨by simpa only [map_neg, neg_apply, norm_neg, neg_le] using hcs (-a) b,
          hcs a b⟩
      rw [Real.norm_eq_abs, mul_comm]
      exact (habs_le _ _).trans (mul_le_mul_of_nonneg_left
        ((hCG _ ⟨k, rfl⟩).trans (le_max_left CG 0)) (norm_nonneg _))
    simpa only [add_zero, show ∀ k, dirichletForm u (Gseq k) +
      dirichletForm (ofSmooth (seq (ψ k)) - u) (Gseq k) =
      dirichletForm (ofSmooth (seq (ψ k))) (Gseq k) from fun k ↦ by
        rw [map_sub, sub_apply]; ring] using h1.add h2
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 (hRHS_lim.const_mul (s ^ 2))) ε hε
  refine dirichletForm_le_of_tendsto_weak
    ((hweak₁.comp hφ₂.tendsto_atTop).comp (tendsto_add_atTop_nat N)) fun k ↦ ?_
  have hk := hN (k + N) (Nat.le_add_left N k); rw [Real.dist_eq] at hk
  exact (hD_step (k + N)).trans (by linarith [(abs_lt.1 hk).2])

/-- The Moser truncated power function `u₊ * (min u₊ L) ^ (s - 1)` in `H¹(M)`. -/
def truncPowH1 {s L : ℝ} (hs : 1 ≤ s) (hL : 0 < L) (u : SobolevH1 I M) : SobolevH1 I M :=
  (exists_moser_truncPow hs hL u).choose

/-- The Moser test function `u₊ * (min u₊ L) ^ (2 * s - 2)` in `H¹(M)`. -/
def truncPowTestH1 {s L : ℝ} (hs : 1 ≤ s) (hL : 0 < L) (u : SobolevH1 I M) : SobolevH1 I M :=
  (exists_moser_truncPow hs hL u).choose_spec.choose

/-- `toLp (truncPowH1 hs hL u)` agrees a.e. with
`max (toLp u) 0 * (min (max (toLp u) 0) L) ^ (s - 1)`. -/
theorem toLp_truncPowH1_ae {s L : ℝ} (hs : 1 ≤ s) (hL : 0 < L) (u : SobolevH1 I M) :
    toLp (truncPowH1 hs hL u) =ᵐ[riemannianVolume I M]
      fun x ↦ max (toLp u x) 0 * (min (max (toLp u x) 0) L) ^ (s - 1) :=
  (exists_moser_truncPow hs hL u).choose_spec.choose_spec.1

/-- `toLp (truncPowTestH1 hs hL u)` agrees a.e. with
`max (toLp u) 0 * (min (max (toLp u) 0) L) ^ (2 * s - 2)`. -/
theorem toLp_truncPowTestH1_ae {s L : ℝ} (hs : 1 ≤ s) (hL : 0 < L) (u : SobolevH1 I M) :
    toLp (truncPowTestH1 hs hL u) =ᵐ[riemannianVolume I M]
      fun x ↦ max (toLp u x) 0 * (min (max (toLp u x) 0) L) ^ (2 * s - 2) :=
  (exists_moser_truncPow hs hL u).choose_spec.choose_spec.2.1

/-- **Moser iteration Dirichlet-form inequality**:
`D(truncPowH1 hs hL u, truncPowH1 hs hL u) ≤ s² * D(u, truncPowTestH1 hs hL u)`. -/
theorem dirichletForm_truncPowH1_le {s L : ℝ} (hs : 1 ≤ s) (hL : 0 < L) (u : SobolevH1 I M) :
    dirichletForm (truncPowH1 hs hL u) (truncPowH1 hs hL u) ≤
      s ^ 2 * dirichletForm u (truncPowTestH1 hs hL u) :=
  (exists_moser_truncPow hs hL u).choose_spec.choose_spec.2.2

end Nonlinear

end TauCeti.Manifold.SobolevH1

end
