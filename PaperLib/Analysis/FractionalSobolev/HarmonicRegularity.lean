module

public import PaperLib.Analysis.FractionalSobolev.HarmonicTrapping

import PaperLib.Analysis.FractionalSobolev.CosineGagliardo
import PaperLib.Analysis.FractionalSobolev.HarmonicMoser
import PaperLib.Analysis.FractionalSobolev.ResolventKernel
import PaperLib.Analysis.FractionalSobolev.ResolventPDE
import PaperLib.Analysis.FractionalSobolev.SmoothCutoff
import PaperLib.Analysis.FractionalSobolev.Truncation
import TauCeti.Analysis.PDE.Regularity.Inhomogeneous
import TauCeti.MeasureTheory.Function.Lp.Translation
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Continuous Representatives for Harmonic-Potential Fractional Schrödinger Equations

For a nontrivial finite-dimensional real inner product space `E` equipped with Lebesgue measure,
order `0 < s ≤ 1`, and Sobolev-subcritical exponent `2 < q < 2^*_s`, this module proves that every
weak solution `u ∈ HarmonicFracSobolev E hs` of
`(-Δ)^s u + ‖x‖² u - λ u = |u|^{q - 2} u`
admits a globally continuous representative on `E`.

## Method

Starting from the global `L^∞(E)` Moser bootstrap (`memLp_top_of_isHarmonicWeakSolution`), the proof
covers all `0 < s ≤ 1` and `[Nontrivial E]` (`N = finrank ℝ E ≥ 1`) in three exhaustive regimes:

1. **Local case (`s = 1`)**: since `u ∈ L^∞(E)`, the right-hand side
   `f(x) = (λ - ‖x‖²) u(x) + |u(x)|^{q - 2} u(x)` lies in `L^r_loc(E)` for `r = max 2 N > N / 2`,
   so `TauCeti.PDE.exists_continuousOn_ae_eq_of_forall_integral_inner_gradient_eq` yields a
   globally continuous representative on `E`.
2. **Nonlocal decay regime (`0 < s < 1` and `2 ≤ N + 2 s`)**: testing against the positive-part
   truncation `(u - φ)_+` of `u` minus a resolvent barrier `φ = ((-Δ)^s + 1)⁻¹(K M 1_{B(0, R₀)})`
   (which lies in `HarmonicFracSobolev E hs` since `2 < N + 4 s`) gives the pointwise exterior
   bound `|u(x)| ≤ C ‖x‖^{-N - 2 s}` a.e. for `‖x‖ ≥ 2 R₀`. Since `N + 2 s ≥ 2`, the effective
   source `f(x) = (1 + λ - ‖x‖²) u(x) + |u(x)|^{q - 2} u(x)` belongs to `L^∞(E)`. Testing `u`
   against `((-Δ)^s + 1)⁻¹(1_A)` for measurable `A ⊆ B(0, R)` identifies
   `u =ᵐ fracResolventConv s 1 f`, which is continuous by `L¹` translation continuity of the
   fractional resolvent kernel.
3. **Low-order localization regime (`0 < s < 1 / 2`)**: for each radius `R`, multiplying `u` by a
   compactly supported smooth radial cutoff `η_R` (`η_R = 1` on `B(0, R)`, `η_R = 0` outside
   `B(0, 2 R)`) produces a Gagliardo commutator kernel `(η_R(x) - η_R(y)) / ‖x - y‖^{N + 2 s}`
   that is uniformly `L¹`-integrable in each variable because `2 s < 1`. Hence `η_R u` solves
   `((-Δ)^s + 1)(η_R u) = g_R` globally in `RealFracSobolev E s` with `g_R ∈ L²(E) ∩ L^∞(E)`,
   giving a continuous representative on `B(0, R)`; patching across `R : ℕ` yields a global
   continuous representative.

## Main declarations

* `PaperLib.RealFracSobolev.exists_continuous_rep_of_isHarmonicWeakSolution`:
  every subcritical weak solution `u ∈ HarmonicFracSobolev E hs` (`0 < s ≤ 1`) admits a
  continuous representative on `E`.

## References

* L. Silvestre, *Regularity of the obstacle problem for a fractional power of the Laplace
  operator*, Comm. Pure Appl. Math. **60** (2007), no. 1, 67–112, Theorem 1.1.
* X. Cabré and Y. Sire, *Nonlinear equations for fractional Laplacians, I: Regularity, maximum
  principles, and Hamiltonian estimates*, Ann. Inst. H. Poincaré Anal. Non Linéaire **31** (2014),
  no. 1, 23–53, Section 4.
* H. Brézis and T. Kato, *Remarks on the Schrödinger operator with singular complex potentials*,
  J. Math. Pures Appl. (9) **58** (1979), no. 2, 137–151, Theorem 2.3.
* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer (2001), Ch. 8, Theorems 8.15 and 8.22.
* Hichem Hajaiej, Linjie Song, *Comment on the Uniqueness of the Ground State Solutions of a
  Fractional NLS with a Harmonic Potential*, arXiv:2209.05389 (2022) (source licensed under CC
  BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TauCeti TauCeti.RealFracSobolev TopologicalSpace
open PaperLib.FractionalSobolev
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal Real Topology

namespace PaperLib.RealFracSobolev

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ### 1. Continuity of Resolvent Convolutions and Ball Patching -/

section ResolventContinuityAndPatching

/-- Pointwise a.e. essential supremum bound for `f ∈ L^∞(E; ℝ)`. -/
private lemma ae_abs_le_of_memLp_top {f : E → ℝ} (hf : MemLp f ⊤ volume) :
    ∀ᵐ x : E ∂volume, |f x| ≤ (eLpNorm f ⊤ volume).toReal := by
  have hlt : eLpNormEssSup f (volume : Measure E) < ⊤ := by
    have h := hf.eLpNorm_lt_top
    rwa [eLpNorm_exponent_top hf.aestronglyMeasurable] at h
  filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := (volume : Measure E))] with x hx
  have hle := ENNReal.toReal_mono hlt.ne hx
  rw [← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _), Real.norm_eq_abs,
    ← eLpNorm_exponent_top hf.aestronglyMeasurable] at hle
  exact hle

/-- Integrability of the pointwise product of two real `L²(E)` functions. -/
private lemma integrable_mul_lp (f g : Lp ℝ 2 (volume : Measure E)) :
    Integrable (fun x : E ↦ f x * g x) volume :=
  (L2.integrable_inner (𝕜 := ℝ) f g).congr (.of_forall fun x ↦ by
    simp only [RCLike.inner_apply, conj_trivial]; ring)

/-- Integrability of `x ↦ ‖x‖² * u(x) * v(x)` for `u, v ∈ HarmonicFracSobolev E hs`. -/
private lemma integrable_harmonicPot_mul {s : ℝ} {hs : 0 < s} (u v : HarmonicFracSobolev E hs) :
    Integrable (fun x : E ↦ ‖x‖ ^ 2 * u.toFracSobolev.toLp x * v.toFracSobolev.toLp x) volume := by
  have hmeas : AEStronglyMeasurable
      (fun x : E ↦ ‖x‖ ^ 2 * u.toFracSobolev.toLp x * v.toFracSobolev.toLp x) volume :=
    ((continuous_norm.pow 2).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable _)).mul (Lp.aestronglyMeasurable _)
  refine ((u.integrable_potential_sq.add v.integrable_potential_sq).div_const 2).mono' hmeas
    (.of_forall fun x ↦ ?_)
  rw [norm_mul, norm_mul, Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs, Real.norm_eq_abs]
  have hab : |u.toFracSobolev.toLp x| * |v.toFracSobolev.toLp x| ≤
      (u.toFracSobolev.toLp x ^ 2 + v.toFracSobolev.toLp x ^ 2) / 2 := by
    nlinarith [sq_nonneg (|u.toFracSobolev.toLp x| - |v.toFracSobolev.toLp x|),
      sq_abs (u.toFracSobolev.toLp x), sq_abs (v.toFracSobolev.toLp x)]
  calc ‖x‖ ^ 2 * |u.toFracSobolev.toLp x| * |v.toFracSobolev.toLp x|
      = ‖x‖ ^ 2 * (|u.toFracSobolev.toLp x| * |v.toFracSobolev.toLp x|) := mul_assoc _ _ _
    _ ≤ ‖x‖ ^ 2 * ((u.toFracSobolev.toLp x ^ 2 + v.toFracSobolev.toLp x ^ 2) / 2) :=
        mul_le_mul_of_nonneg_left hab (sq_nonneg _)
    _ = (harmonicPot E x * u.toFracSobolev.toLp x ^ 2 +
          harmonicPot E x * v.toFracSobolev.toLp x ^ 2) / 2 := by
        simp only [harmonicPot_apply]; ring

/-- Unfolding helper for `harmonicSchrodingerForm`. -/
private lemma harmonicSchrodingerForm_eq {s : ℝ} {hs : 0 < s} (u v : HarmonicFracSobolev E hs) :
    harmonicSchrodingerForm u v = u.toFracSobolev.fracDirichletForm v.toFracSobolev +
      ∫ x : E, ‖x‖ ^ 2 * u.toFracSobolev.toLp x * v.toFracSobolev.toLp x := rfl

/-- Integrability of `|u|^{q - 2} * u * v` when `u, v ∈ L²(E)` and `|u| ≤ᵐ M` (`q > 2`). -/
private lemma integrable_rpow_mul_of_ae_le {u v : Lp ℝ 2 (volume : Measure E)} {q M : ℝ}
    (hq2 : 0 ≤ q - 2) (hu_bd : ∀ᵐ x : E ∂volume, |u x| ≤ M) :
    Integrable (fun x : E ↦ |u x| ^ (q - 2) * u x * v x) volume := by
  refine ((integrable_mul_lp u v).norm.const_mul (M ^ (q - 2))).mono'
    ((((Lp.aestronglyMeasurable u).norm.aemeasurable.pow_const
      (q - 2)).aestronglyMeasurable.mul (Lp.aestronglyMeasurable _)).mul
      (Lp.aestronglyMeasurable _)) ?_
  filter_upwards [hu_bd] with x hx
  rw [norm_mul, norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), mul_assoc,
    ← norm_mul]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (abs_nonneg _) hx hq2) (norm_nonneg _)

/-- Essential boundedness witness `∃ M ≥ 0, |u| ≤ᵐ M` for subcritical harmonic weak solutions. -/
private lemma exists_ae_abs_le_of_isHarmonicWeakSolution [Nontrivial E] {s q lam : ℝ}
    {hs : 0 < s} (hs₁ : s ≤ 1) (hq : IsHarmonicSobolevSubcritical E s q)
    {u : HarmonicFracSobolev E hs} (hu : IsHarmonicWeakSolution q lam u) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ x : E ∂volume, |u.toFracSobolev.toLp x| ≤ M :=
  ⟨(eLpNorm (u.toFracSobolev.toLp : E → ℝ) ⊤ volume).toReal, ENNReal.toReal_nonneg,
    ae_abs_le_of_memLp_top (memLp_top_of_isHarmonicWeakSolution hs₁ hq hu)⟩

/-- For `0 < s < 1`, `0 < η`, and any `f ∈ L^∞(E)`, the fractional resolvent convolution
`fracResolventConv s η f` is globally continuous on `E`. -/
private theorem continuous_fracResolventConv_of_memLp_top {s η : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (hη : 0 < η) {f : E → ℝ} (hf : MemLp f ⊤ volume) :
    Continuous (fracResolventConv s η f) := by
  have hk := integrable_fracResolventKernel (E := E) hs₀ hs₁ hη
  set M : ℝ := (eLpNorm f ⊤ volume).toReal
  have hM_nn : 0 ≤ M := ENNReal.toReal_nonneg
  have hf_bd : ∀ᵐ y : E ∂volume, ‖f y‖ ≤ M :=
    (ae_abs_le_of_memLp_top hf).mono fun _ hy ↦ by simpa [Real.norm_eq_abs] using hy
  have hint_prod : ∀ x : E, Integrable (fun y : E ↦ fracResolventKernel s η (x - y) * f y)
      volume := fun x ↦ by
    refine ((hk.comp_sub_left x).norm.const_mul M).mono'
      ((hk.comp_sub_left x).aestronglyMeasurable.mul hf.aestronglyMeasurable) ?_
    filter_upwards [hf_bd] with y hy
    rw [norm_mul, mul_comm M]
    exact mul_le_mul_of_nonneg_left hy (norm_nonneg _)
  rw [continuous_iff_continuousAt]
  intro x₀
  have htend_ker : Tendsto
      (fun x : E ↦ ∫ y : E, ‖fracResolventKernel s η (y - x) - fracResolventKernel s η (y - x₀)‖)
      (𝓝 x₀) (𝓝 0) := hk.tendsto_integral_norm_translate_sub tendsto_id
  have htend_mul : Tendsto
      (fun x : E ↦ M * ∫ y : E,
        ‖fracResolventKernel s η (y - x) - fracResolventKernel s η (y - x₀)‖)
      (𝓝 x₀) (𝓝 0) := by
    simpa using htend_ker.const_mul M
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun x ↦ ?_) htend_mul
  rw [fracResolventConv_apply, fracResolventConv_apply, ← integral_sub (hint_prod x) (hint_prod x₀)]
  have hsub_eq : (fun y : E ↦ fracResolventKernel s η (x - y) * f y -
      fracResolventKernel s η (x₀ - y) * f y) =
      fun y : E ↦ (fracResolventKernel s η (y - x) - fracResolventKernel s η (y - x₀)) * f y := by
    funext y
    rw [show x - y = -(y - x) by abel, show x₀ - y = -(y - x₀) by abel,
      fracResolventKernel_neg, fracResolventKernel_neg, sub_mul]
  rw [hsub_eq, ← integral_const_mul]
  have hdom_int : Integrable (fun y : E ↦ M *
      ‖fracResolventKernel s η (y - x) - fracResolventKernel s η (y - x₀)‖) volume :=
    ((hk.comp_sub_right x).sub (hk.comp_sub_right x₀)).norm.const_mul M
  calc ‖∫ y : E, (fracResolventKernel s η (y - x) - fracResolventKernel s η (y - x₀)) * f y‖
      ≤ ∫ y : E, ‖(fracResolventKernel s η (y - x) - fracResolventKernel s η (y - x₀)) * f y‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ y : E, M * ‖fracResolventKernel s η (y - x) - fracResolventKernel s η (y - x₀)‖ := by
        refine integral_mono_ae
          ((hint_prod x).sub (hint_prod x₀) |>.congr (.of_forall fun y ↦ by
            simpa using congrFun hsub_eq y)).norm hdom_int ?_
        filter_upwards [hf_bd] with y hy
        rw [norm_mul, mul_comm M]
        exact mul_le_mul_of_nonneg_left hy (norm_nonneg _)

/-- Patching continuous a.e. representatives given on an exhausting family of balls
`ball (0 : E) (n + 1)` into a single global continuous representative. -/
private theorem exists_continuous_rep_of_ball_reps {u : E → ℝ}
    (hballs : ∀ n : ℕ, ∃ f : E → ℝ, Continuous f ∧
      u =ᵐ[volume.restrict (ball (0 : E) ((n : ℝ) + 1))] f) :
    ∃ f : E → ℝ, Continuous f ∧ u =ᵐ[volume] f := by
  choose f hf_cont hf_ae using hballs
  have hagree : ∀ (m n : ℕ) (x : E),
      x ∈ ball (0 : E) ((min m n : ℝ) + 1) → f m x = f n x := by
    intro m n x hx
    set B : Set E := ball (0 : E) ((min m n : ℝ) + 1)
    have hBm : B ⊆ ball (0 : E) ((m : ℝ) + 1) :=
      ball_subset_ball (by gcongr; exact_mod_cast min_le_left m n)
    have hBn : B ⊆ ball (0 : E) ((n : ℝ) + 1) :=
      ball_subset_ball (by gcongr; exact_mod_cast min_le_right m n)
    have hae_mn : f m =ᵐ[volume.restrict B] f n :=
      ((Measure.restrict_mono hBm le_rfl).absolutelyContinuous.ae_eq (hf_ae m)).symm.trans
        ((Measure.restrict_mono hBn le_rfl).absolutelyContinuous.ae_eq (hf_ae n))
    exact Measure.eqOn_open_of_ae_eq hae_mn isOpen_ball (hf_cont m).continuousOn
      (hf_cont n).continuousOn hx
  let g : E → ℝ := fun x ↦ f (Nat.floor ‖x‖) x
  have hg_eq : ∀ (n : ℕ) (x : E), x ∈ ball (0 : E) ((n : ℝ) + 1) → g x = f n x := fun n x hx ↦ by
    have hfloor_lt : ‖x‖ < (Nat.floor ‖x‖ : ℝ) + 1 := Nat.lt_floor_add_one ‖x‖
    have hx_lt : ‖x‖ < (n : ℝ) + 1 := by simpa [mem_ball, dist_zero_right] using hx
    have hx_min : x ∈ ball (0 : E) ((min (Nat.floor ‖x‖) n : ℝ) + 1) := by
      rw [mem_ball, dist_zero_right]
      rcases le_total ((Nat.floor ‖x‖ : ℝ)) (n : ℝ) with h | h
      · rwa [min_eq_left h]
      · rwa [min_eq_right h]
    exact hagree (Nat.floor ‖x‖) n x hx_min
  refine ⟨g, continuous_iff_continuousAt.mpr fun x₀ ↦ ?_, ?_⟩
  · set N : ℕ := Nat.floor ‖x₀‖
    have hx₀_mem : x₀ ∈ ball (0 : E) ((N : ℝ) + 1) := by
      rw [mem_ball, dist_zero_right]; exact Nat.lt_floor_add_one ‖x₀‖
    have hev : g =ᶠ[𝓝 x₀] f N :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hx₀_mem) fun x hx ↦ hg_eq N x hx
    exact ((hf_cont N).continuousAt).congr hev.symm
  · have hunion : (⋃ n : ℕ, ball (0 : E) ((n : ℝ) + 1)) = univ := by
      ext x; simp only [mem_iUnion, mem_ball, dist_zero_right, mem_univ, iff_true]
      exact ⟨Nat.floor ‖x‖, Nat.lt_floor_add_one ‖x‖⟩
    have hball_ae : ∀ n : ℕ, ∀ᵐ x : E ∂volume, x ∈ ball (0 : E) ((n : ℝ) + 1) → u x = g x := by
      intro n
      have h1 := (ae_restrict_iff' isOpen_ball.measurableSet).mp (hf_ae n)
      filter_upwards [h1] with x hx hmem
      rw [hx hmem, hg_eq n x hmem]
    filter_upwards [ae_all_iff.mpr hball_ae] with x hx
    exact hx (Nat.floor ‖x‖) (by rw [mem_ball, dist_zero_right]; exact Nat.lt_floor_add_one ‖x‖)

end ResolventContinuityAndPatching

/-! ### 2. Local Regime (`s = 1`) -/

section LocalRegularity

/-- Every subcritical weak solution of the local harmonic Schrödinger equation (`s = 1`) admits a
globally continuous representative on `E`. -/
private theorem exists_continuous_rep_of_isHarmonicWeakSolution_one [Nontrivial E] {q lam : ℝ}
    (hq : IsHarmonicSobolevSubcritical E 1 q) {u : HarmonicFracSobolev E zero_lt_one}
    (hu : IsHarmonicWeakSolution q lam u) :
    ∃ f : E → ℝ, Continuous f ∧ (u.toFracSobolev.toLp : E → ℝ) =ᵐ[volume] f := by
  obtain ⟨M, hM_nn, hu_bd⟩ := exists_ae_abs_le_of_isHarmonicWeakSolution le_rfl hq hu
  have hq2 : 0 < q - 2 := sub_pos.mpr hq.1
  let f : E → ℝ := fun x ↦
    (lam - ‖x‖ ^ 2) * u.toFracSobolev.toLp x +
      |u.toFracSobolev.toLp x| ^ (q - 2) * u.toFracSobolev.toLp x
  have hf_meas : AEStronglyMeasurable f volume := by
    have h1 : AEStronglyMeasurable (fun x : E ↦ (lam - ‖x‖ ^ 2) * u.toFracSobolev.toLp x) volume :=
      (continuous_const.sub (continuous_norm.pow 2)).aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable _)
    have h2 : AEStronglyMeasurable
        (fun x : E ↦ |u.toFracSobolev.toLp x| ^ (q - 2) * u.toFracSobolev.toLp x) volume :=
      ((Lp.aestronglyMeasurable u.toFracSobolev.toLp).norm.aemeasurable.pow_const
        (q - 2)).aestronglyMeasurable.mul (Lp.aestronglyMeasurable _)
    exact h1.add h2
  set r : ℝ≥0 := max 2 (Module.finrank ℝ E : ℝ≥0)
  have hr2 : (2 : ℝ≥0) ≤ r := le_max_left _ _
  have hrn : (Module.finrank ℝ E : ℝ) < 2 * (r : ℝ) := by
    have hN_pos : (0 : ℝ) < (Module.finrank ℝ E : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
    have hN_le : (Module.finrank ℝ E : ℝ) ≤ (r : ℝ) := by exact_mod_cast le_max_right 2 _
    linarith
  set uW : W1p (volume : Measure E) (⊤ : Opens E) 2 :=
    W1p.toRealFracSobolevOne.symm u.toFracSobolev
  have huW_eq : W1p.toRealFracSobolevOne uW = u.toFracSobolev :=
    W1p.toRealFracSobolevOne.apply_symm_apply u.toFracSobolev
  have hf_loc : ∀ K : Set E, IsCompact K → K ⊆ ((⊤ : Opens E) : Set E) →
      MemLp f (r : ℝ≥0∞) (volume.restrict K) := by
    intro K hK _
    obtain ⟨R, hKR⟩ := hK.isBounded.subset_closedBall (0 : E)
    have hK_fin : volume K < ⊤ := hK.measure_lt_top
    have : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.mpr hK_fin.ne
    set C : ℝ := (|lam| + max R 0 ^ 2) * M + M ^ (q - 2) * M
    have hf_top : MemLp f ⊤ (volume.restrict K) := by
      refine memLp_top_of_bound hf_meas.restrict C ?_
      rw [ae_restrict_iff' hK.measurableSet]
      filter_upwards [hu_bd] with x habs_u hxK
      have hxR : ‖x‖ ≤ max R 0 := by
        have h1 : ‖x‖ ≤ R := by simpa [mem_closedBall, dist_zero_right] using hKR hxK
        exact h1.trans (le_max_left R 0)
      have hx_sq : ‖x‖ ^ 2 ≤ max R 0 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hxR 2
      have hpow_u : |u.toFracSobolev.toLp x| ^ (q - 2) ≤ M ^ (q - 2) :=
        Real.rpow_le_rpow (abs_nonneg _) habs_u hq2.le
      have h1 : |(lam - ‖x‖ ^ 2) * u.toFracSobolev.toLp x| ≤ (|lam| + max R 0 ^ 2) * M := by
        rw [abs_mul]
        refine mul_le_mul ?_ habs_u (abs_nonneg _) (by positivity)
        calc |lam - ‖x‖ ^ 2| ≤ |lam| + |‖x‖ ^ 2| := abs_sub lam (‖x‖ ^ 2)
          _ = |lam| + ‖x‖ ^ 2 := by rw [abs_of_nonneg (sq_nonneg ‖x‖)]
          _ ≤ |lam| + max R 0 ^ 2 := by linarith
      have h2 : |(|u.toFracSobolev.toLp x| ^ (q - 2) * u.toFracSobolev.toLp x)| ≤
          M ^ (q - 2) * M := by
        rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
        exact mul_le_mul hpow_u habs_u (abs_nonneg _) (Real.rpow_nonneg hM_nn _)
      rw [Real.norm_eq_abs]
      exact (abs_add_le _ _).trans (add_le_add h1 h2)
    exact hf_top.mono_exponent le_top
  have huW_weak : ∀ φ : 𝓓((⊤ : Opens E), ℝ),
      ∫ x in ((⊤ : Opens E) : Set E), ⟪W1p.gradient uW x, ∇ (φ : E → ℝ) x⟫_ℝ =
        ∫ x in ((⊤ : Opens E) : Set E), f x * φ x := by
    intro φ
    set vW : W1p (volume : Measure E) (⊤ : Opens E) 2 := W1p.ofTestFunctionₗ volume ⊤ 2 φ
    set v : RealFracSobolev E 1 := W1p.toRealFracSobolevOne vW
    have hv_ae : (v.toLp : E → ℝ) =ᵐ[volume] (φ : E → ℝ) := by
      filter_upwards [W1p.toLp_toRealFracSobolevOne_ae vW,
        W1p.value_ofTestFunctionₗ_top_ae (mu := volume) (p := 2) φ] with x h1 h2
      rw [h1, h2]
    have hv_pot : Integrable (fun x : E ↦ harmonicPot E x * v.toLp x ^ 2) volume := by
      have hcont : Continuous (fun x : E ↦ harmonicPot E x * (φ : E → ℝ) x ^ 2) :=
        (continuous_norm.pow 2).mul (φ.contDiff.continuous.pow 2)
      have hcs : HasCompactSupport (fun x : E ↦ harmonicPot E x * (φ : E → ℝ) x ^ 2) :=
        HasCompactSupport.of_support_subset_isCompact φ.hasCompactSupport fun x hx ↦
          subset_tsupport _ fun h0 ↦ hx (by simp only [h0, zero_pow two_ne_zero, mul_zero])
      refine (hcont.integrable_of_hasCompactSupport hcs).congr ?_
      filter_upwards [hv_ae] with x hx
      rw [hx]
    let vH : HarmonicFracSobolev E zero_lt_one := ⟨v, hv_pot⟩
    have htest := hu vH
    have hlhs : ∫ x in ((⊤ : Opens E) : Set E), ⟪W1p.gradient uW x, ∇ (φ : E → ℝ) x⟫_ℝ =
        u.toFracSobolev.fracDirichletForm v := by
      rw [← huW_eq, W1p.fracDirichletForm_toRealFracSobolevOne, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae
        (W1p.gradient_ofTestFunctionₗ_top_ae (mu := volume) (p := 2) φ)] with x hx
      rw [hx]
    have hpot_int : Integrable (fun x : E ↦ ‖x‖ ^ 2 * u.toFracSobolev.toLp x * v.toLp x) volume :=
      integrable_harmonicPot_mul u vH
    have hl2_int : Integrable (fun x : E ↦ u.toFracSobolev.toLp x * v.toLp x) volume :=
      integrable_mul_lp u.toFracSobolev.toLp v.toLp
    have hnl_int : Integrable (fun x : E ↦
        |u.toFracSobolev.toLp x| ^ (q - 2) * u.toFracSobolev.toLp x * v.toLp x) volume :=
      integrable_rpow_mul_of_ae_le hq2.le hu_bd
    rw [hlhs]
    conv_rhs => rw [W1p.volume_restrict_top]
    have hdir_eq : u.toFracSobolev.fracDirichletForm v =
        lam * (∫ x : E, u.toFracSobolev.toLp x * v.toLp x) -
          (∫ x : E, ‖x‖ ^ 2 * u.toFracSobolev.toLp x * v.toLp x) +
          ∫ x : E, |u.toFracSobolev.toLp x| ^ (q - 2) * u.toFracSobolev.toLp x * v.toLp x := by
      have hinner : ⟪u.toFracSobolev.toLp, v.toLp⟫_ℝ =
          ∫ x : E, u.toFracSobolev.toLp x * v.toLp x := by
        rw [L2.inner_def]
        exact integral_congr_ae (.of_forall fun x ↦ by
          simp only [RCLike.inner_apply, conj_trivial]; ring)
      rw [harmonicSchrodingerForm_eq] at htest
      dsimp only [vH] at htest
      rw [hinner] at htest
      linarith
    have h12 : Integrable (fun x : E ↦
        lam * (u.toFracSobolev.toLp x * v.toLp x) -
          ‖x‖ ^ 2 * u.toFracSobolev.toLp x * v.toLp x) volume :=
      (hl2_int.const_mul lam).sub hpot_int
    rw [hdir_eq, ← integral_const_mul, ← integral_sub (hl2_int.const_mul lam) hpot_int,
      ← integral_add h12 hnl_int]
    refine integral_congr_ae ?_
    filter_upwards [hv_ae] with x hx
    dsimp only [f]
    rw [hx]; ring
  obtain ⟨g, hg_contOn, hg_ae⟩ :=
    TauCeti.PDE.exists_continuousOn_ae_eq_of_forall_integral_inner_gradient_eq hr2 hrn hf_loc
      huW_weak
  refine ⟨g, continuousOn_univ.mp (by simpa using hg_contOn), ?_⟩
  have hae_top : ae ((volume : Measure E).restrict ((⊤ : Opens E) : Set E)) = ae volume := by
    rw [W1p.volume_restrict_top]
  have hg_ae' : (W1p.value uW : E → ℝ) =ᵐ[volume] g := by
    rwa [Filter.EventuallyEq, hae_top] at hg_ae
  have hu_val : (u.toFracSobolev.toLp : E → ℝ) =ᵐ[volume] (W1p.value uW : E → ℝ) := by
    rw [← huW_eq]
    exact W1p.toLp_toRealFracSobolevOne_ae uW
  exact hu_val.trans hg_ae'

end LocalRegularity

/-! ### 3. Nonlocal Decay Regime (`0 < s < 1` and `2 ≤ N + 2 s`) -/

section NonlocalDecayRegularity

/-- When `0 < s < 1` and `2 ≤ finrank ℝ E + 2 * s`, the resolvent `fracResolvent s 1 φ` of any
nonnegative `L²` function supported inside a closed ball lies in `HarmonicFracSobolev E hs`. -/
private lemma integrable_harmonicPot_sq_fracResolvent_of_supp [Nontrivial E] {s R : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (hN2s : 2 ≤ (Module.finrank ℝ E : ℝ) + 2 * s) (hR : 0 < R)
    {φ : Lp ℝ 2 (volume : Measure E)} (hφ_nn : 0 ≤ᵐ[volume] (φ : E → ℝ))
    (hφ_supp : ∀ᵐ y : E ∂volume, y ∉ closedBall (0 : E) R → φ y = 0) :
    Integrable (fun x : E ↦ harmonicPot E x * (fracResolvent s 1 φ).toLp x ^ 2) volume := by
  set v : RealFracSobolev E s := fracResolvent s 1 φ
  have hφ_int : Integrable (φ : E → ℝ) volume := by
    have hfin : volume (closedBall (0 : E) R) < ⊤ := measure_closedBall_lt_top
    have : IsFiniteMeasure (volume.restrict (closedBall (0 : E) R)) :=
      isFiniteMeasure_restrict.mpr hfin.ne
    have hon : IntegrableOn (φ : E → ℝ) (closedBall (0 : E) R) volume :=
      ((Lp.memLp φ).restrict _).integrable one_le_two
    refine (hon.integrable_indicator isClosed_closedBall.measurableSet).congr ?_
    filter_upwards [hφ_supp] with y hy
    by_cases hyB : y ∈ closedBall (0 : E) R
    · simp [hyB]
    · simp [hyB, hy hyB]
  obtain ⟨C, hC_pos, htail⟩ :=
    fracResolventConv_le_rpow_of_ae_zero_compl_closedBall (E := E) hs₀ hs₁ zero_lt_one hR
  set N : ℝ := (Module.finrank ℝ E : ℝ)
  set α : ℝ := 2 - 2 * (N + 2 * s)
  have hα_lt : α < -N := by dsimp only [α]; linarith
  have hR2_pos : 0 < 2 * R := by positivity
  have hmeas : AEStronglyMeasurable (fun x : E ↦ harmonicPot E x * v.toLp x ^ 2) volume :=
    (continuous_norm.pow 2).aestronglyMeasurable.mul ((Lp.aestronglyMeasurable v.toLp).pow 2)
  have hon_in : IntegrableOn (fun x : E ↦ harmonicPot E x * v.toLp x ^ 2)
      (closedBall (0 : E) (2 * R)) volume := by
    refine (((Lp.memLp v.toLp).integrable_sq.const_mul ((2 * R) ^ 2)).integrableOn).mono'
      hmeas.restrict ?_
    rw [ae_restrict_iff' isClosed_closedBall.measurableSet]
    refine .of_forall fun x hx ↦ ?_
    have hx_norm : ‖x‖ ≤ 2 * R := by simpa [mem_closedBall, dist_zero_right] using hx
    have hnn : 0 ≤ harmonicPot E x * v.toLp x ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
    rw [Real.norm_of_nonneg hnn]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hx_norm 2) (sq_nonneg _)
  have hon_out : IntegrableOn (fun x : E ↦ harmonicPot E x * v.toLp x ^ 2)
      (closedBall (0 : E) (2 * R))ᶜ volume := by
    have hker : IntegrableOn (fun x : E ↦ ‖x‖ ^ α) (closedBall (0 : E) (2 * R))ᶜ volume :=
      (TauCeti.integrableOn_norm_rpow_compl_closedBall_iff (mu := (volume : Measure E))
        hR2_pos).mpr hα_lt
    set D : ℝ := C * ∫ y : E, φ y
    have hD_nn : 0 ≤ D := mul_nonneg hC_pos.le (integral_nonneg_of_ae hφ_nn)
    refine (hker.const_mul (D ^ 2)).mono' hmeas.restrict ?_
    rw [ae_restrict_iff' isClosed_closedBall.measurableSet.compl]
    filter_upwards [fracResolvent_toLp_ae hs₀ hs₁ zero_lt_one φ,
      fracResolvent_nonneg_ae hs₀ hs₁ zero_lt_one hφ_nn] with x hx_conv hx_nn hx_out
    have hx_gt : 2 * R < ‖x‖ := by simpa [mem_closedBall, dist_zero_right] using hx_out
    have hx_pos : 0 < ‖x‖ := hR2_pos.trans hx_gt
    have hv_le : v.toLp x ≤ D * ‖x‖ ^ (-N - 2 * s) := by
      rw [hx_conv]
      exact htail hφ_nn hφ_int hφ_supp x hx_gt.le
    have hsq_le : v.toLp x ^ 2 ≤ D ^ 2 * ‖x‖ ^ (-2 * (N + 2 * s)) := by
      have h1 := pow_le_pow_left₀ hx_nn hv_le 2
      rw [mul_pow, ← Real.rpow_natCast (‖x‖ ^ (-N - 2 * s)) 2,
        ← Real.rpow_mul hx_pos.le] at h1
      refine h1.trans_eq ?_
      congr 2; push_cast; ring
    have hnn : 0 ≤ harmonicPot E x * v.toLp x ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
    rw [Real.norm_of_nonneg hnn]
    calc harmonicPot E x * v.toLp x ^ 2
        ≤ ‖x‖ ^ 2 * (D ^ 2 * ‖x‖ ^ (-2 * (N + 2 * s))) :=
          mul_le_mul_of_nonneg_left hsq_le (sq_nonneg _)
      _ = D ^ 2 * (‖x‖ ^ (2 : ℝ) * ‖x‖ ^ (-2 * (N + 2 * s))) := by
          rw [Real.rpow_two]; ring
      _ = D ^ 2 * ‖x‖ ^ α := by
          rw [← Real.rpow_add hx_pos]; dsimp only [α]; congr 2; ring
  rw [← integrableOn_univ, ← union_compl_self (closedBall (0 : E) (2 * R))]
  exact hon_in.union hon_out

/-- One-sided exterior decay `u ≤ᵐ C ‖x‖^{-N - 2 s}` for subcritical weak solutions in the
nonlocal regime `0 < s < 1`. -/
private theorem ae_le_rpow_of_isHarmonicWeakSolution_decay [Nontrivial E] {s q lam : ℝ}
    {hs : 0 < s} (hs₁ : s < 1) (hq : IsHarmonicSobolevSubcritical E s q)
    {u : HarmonicFracSobolev E hs} (hu : IsHarmonicWeakSolution q lam u) :
    ∃ (R₀ C : ℝ), 0 < R₀ ∧ 0 ≤ C ∧
      ∀ᵐ x : E ∂volume, 2 * R₀ ≤ ‖x‖ →
        u.toFracSobolev.toLp x ≤ C * ‖x‖ ^ (-(Module.finrank ℝ E : ℝ) - 2 * s) := by
  obtain ⟨M, hM_nn, hu_bd⟩ := exists_ae_abs_le_of_isHarmonicWeakSolution hs₁.le hq hu
  have hq2 : 0 < q - 2 := sub_pos.mpr hq.1
  set K : ℝ := max (1 + lam + M ^ (q - 2)) 0
  have hK_nn : 0 ≤ K := le_max_right _ _
  set R₀ : ℝ := Real.sqrt K + 1
  have hR₀_pos : 0 < R₀ := by positivity
  have hR₀_sq : K < R₀ ^ 2 := by
    have hsq : Real.sqrt K ^ 2 = K := Real.sq_sqrt hK_nn
    nlinarith [Real.sqrt_nonneg K]
  set f₀ : Lp ℝ 2 (volume : Measure E) :=
    indicatorConstLp 2 isClosed_closedBall.measurableSet measure_closedBall_lt_top.ne (K * M)
  have hf₀_ae : (f₀ : E → ℝ) =ᵐ[volume] (closedBall (0 : E) R₀).indicator (fun _ ↦ K * M) :=
    indicatorConstLp_coeFn
  have hf₀_nn : 0 ≤ᵐ[volume] (f₀ : E → ℝ) :=
    hf₀_ae.mono fun x hx ↦ by
      rw [Pi.zero_apply, hx]; exact indicator_nonneg (fun _ _ ↦ mul_nonneg hK_nn hM_nn) x
  have hf₀_supp : ∀ᵐ y : E ∂volume, y ∉ closedBall (0 : E) R₀ → f₀ y = 0 :=
    hf₀_ae.mono fun y hy hy_out ↦ by rw [hy, indicator_of_notMem hy_out]
  set φ : RealFracSobolev E s := fracResolvent s 1 f₀
  have hφ_nn : 0 ≤ᵐ[volume] (φ.toLp : E → ℝ) := fracResolvent_nonneg_ae hs hs₁ zero_lt_one hf₀_nn
  set w : RealFracSobolev E s := posPartSub hs hs₁ (le_refl 0) (u.toFracSobolev - φ)
  have hw_ae : (w.toLp : E → ℝ) =ᵐ[volume]
      fun x : E ↦ max (u.toFracSobolev.toLp x - φ.toLp x) 0 := by
    filter_upwards [posPartSub_toLp_ae hs hs₁ (le_refl 0) (u.toFracSobolev - φ),
      Lp.coeFn_sub u.toFracSobolev.toLp φ.toLp] with x h1 h2
    rw [h1, toLp_sub, h2, Pi.sub_apply, sub_zero]
  have hw_nn : 0 ≤ᵐ[volume] (w.toLp : E → ℝ) := posPartSub_nonneg_ae hs hs₁ (le_refl 0) _
  have hw_le_u : ∀ᵐ x : E ∂volume, w.toLp x ≤ max (u.toFracSobolev.toLp x) 0 := by
    filter_upwards [hw_ae, hφ_nn] with x hwx (hφx : 0 ≤ φ.toLp x)
    rw [hwx]
    exact max_le_max_right 0 (by linarith)
  have hw_pot : Integrable (fun x : E ↦ harmonicPot E x * w.toLp x ^ 2) volume := by
    refine u.integrable_potential_sq.mono'
      ((continuous_norm.pow 2).aestronglyMeasurable.mul ((Lp.aestronglyMeasurable w.toLp).pow 2)) ?_
    filter_upwards [hw_nn, hw_le_u] with x (hx_nn : 0 ≤ w.toLp x) hx_le
    simp only [harmonicPot_apply]
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    have hw_sq : w.toLp x ^ 2 ≤ u.toFracSobolev.toLp x ^ 2 := by
      have habs : max (u.toFracSobolev.toLp x) 0 ≤ |u.toFracSobolev.toLp x| :=
        max_le (le_abs_self _) (abs_nonneg _)
      exact (pow_le_pow_left₀ hx_nn (hx_le.trans habs) 2).trans_eq (sq_abs _)
    exact mul_le_mul_of_nonneg_left hw_sq (sq_nonneg _)
  let wH : HarmonicFracSobolev E hs := ⟨w, hw_pot⟩
  have hcoerc_dir : w.fracSeminormSq ≤ (u.toFracSobolev - φ).fracDirichletForm w :=
    fracSeminormSq_posPartSub_le_fracDirichletForm hs hs₁ (le_refl 0) (u.toFracSobolev - φ)
  have hcoerc_lp : ‖w.toLp‖ ^ 2 ≤ ⟪(u.toFracSobolev - φ).toLp, w.toLp⟫_ℝ := by
    dsimp only [w]
    rw [toLp_posPartSub]
    exact norm_posPartAbove_sq_le_inner (le_refl 0) (u.toFracSobolev - φ).toLp
  have hφ_eq : φ.fracDirichletForm w + 1 * ⟪φ.toLp, w.toLp⟫_ℝ = ⟪f₀, w.toLp⟫_ℝ :=
    fracDirichletForm_fracResolvent_add_inner hs hs₁ zero_lt_one f₀ w
  have hu_eq := hu wH
  have hpot_int : Integrable (fun x : E ↦ ‖x‖ ^ 2 * u.toFracSobolev.toLp x * w.toLp x) volume :=
    integrable_harmonicPot_mul u wH
  have hl2_int : Integrable (fun x : E ↦ u.toFracSobolev.toLp x * w.toLp x) volume :=
    integrable_mul_lp u.toFracSobolev.toLp w.toLp
  have hf0w_int : Integrable (fun x : E ↦ f₀ x * w.toLp x) volume :=
    integrable_mul_lp f₀ w.toLp
  have hnl_int : Integrable (fun x : E ↦
      |u.toFracSobolev.toLp x| ^ (q - 2) * u.toFracSobolev.toLp x * w.toLp x) volume :=
    integrable_rpow_mul_of_ae_le hq2.le hu_bd
  have hdiff_eq : (u.toFracSobolev - φ).fracDirichletForm w +
      ⟪(u.toFracSobolev - φ).toLp, w.toLp⟫_ℝ =
      ∫ x : E, ((1 + lam - ‖x‖ ^ 2) * u.toFracSobolev.toLp x +
        |u.toFracSobolev.toLp x| ^ (q - 2) * u.toFracSobolev.toLp x - f₀ x) * w.toLp x := by
    have h1 : (u.toFracSobolev - φ).fracDirichletForm w =
        u.toFracSobolev.fracDirichletForm w - φ.fracDirichletForm w :=
      fracDirichletForm_sub_left u.toFracSobolev φ w
    have h2 : ⟪(u.toFracSobolev - φ).toLp, w.toLp⟫_ℝ =
        ⟪u.toFracSobolev.toLp, w.toLp⟫_ℝ - ⟪φ.toLp, w.toLp⟫_ℝ := by
      rw [toLp_sub, inner_sub_left]
    have hinner_u : ⟪u.toFracSobolev.toLp, w.toLp⟫_ℝ =
        ∫ x : E, u.toFracSobolev.toLp x * w.toLp x := by
      rw [L2.inner_def]
      exact integral_congr_ae (.of_forall fun x ↦ by
        simp only [RCLike.inner_apply, conj_trivial]; ring)
    have hinner_f : ⟪f₀, w.toLp⟫_ℝ = ∫ x : E, f₀ x * w.toLp x := by
      rw [L2.inner_def]
      exact integral_congr_ae (.of_forall fun x ↦ by
        simp only [RCLike.inner_apply, conj_trivial]; ring)
    rw [harmonicSchrodingerForm_eq] at hu_eq; dsimp only [wH] at hu_eq
    have hsum : (u.toFracSobolev - φ).fracDirichletForm w +
        ⟪(u.toFracSobolev - φ).toLp, w.toLp⟫_ℝ =
        (1 + lam) * (∫ x : E, u.toFracSobolev.toLp x * w.toLp x) -
          (∫ x : E, ‖x‖ ^ 2 * u.toFracSobolev.toLp x * w.toLp x) +
          (∫ x : E, |u.toFracSobolev.toLp x| ^ (q - 2) * u.toFracSobolev.toLp x * w.toLp x) -
          ∫ x : E, f₀ x * w.toLp x := by
      rw [hinner_u] at hu_eq h2
      rw [hinner_f] at hφ_eq
      linarith [h1, h2, hφ_eq, hu_eq]
    have h12 : Integrable (fun x : E ↦
        (1 + lam) * (u.toFracSobolev.toLp x * w.toLp x) -
          ‖x‖ ^ 2 * u.toFracSobolev.toLp x * w.toLp x) volume :=
      (hl2_int.const_mul (1 + lam)).sub hpot_int
    have h123 : Integrable (fun x : E ↦
        (1 + lam) * (u.toFracSobolev.toLp x * w.toLp x) -
          ‖x‖ ^ 2 * u.toFracSobolev.toLp x * w.toLp x +
          |u.toFracSobolev.toLp x| ^ (q - 2) * u.toFracSobolev.toLp x * w.toLp x) volume :=
      h12.add hnl_int
    rw [hsum, ← integral_const_mul, ← integral_sub (hl2_int.const_mul (1 + lam)) hpot_int,
      ← integral_add h12 hnl_int, ← integral_sub h123 hf0w_int]
    exact integral_congr_ae (.of_forall fun x ↦ by ring)
  have hrhs_nonpos :
      ∫ x : E, ((1 + lam - ‖x‖ ^ 2) * u.toFracSobolev.toLp x +
        |u.toFracSobolev.toLp x| ^ (q - 2) * u.toFracSobolev.toLp x - f₀ x) * w.toLp x ≤ 0 := by
    refine integral_nonpos_of_ae ?_
    filter_upwards [hw_ae, hw_nn, hφ_nn, hu_bd, hf₀_ae] with x hwx (hwx_nn : 0 ≤ w.toLp x)
        (hφx_nn : 0 ≤ φ.toLp x) hx_bd hfx
    rcases le_or_gt (u.toFracSobolev.toLp x) 0 with hu_le | hu_pos
    · have hwx0 : w.toLp x = 0 := by rw [hwx]; exact max_eq_right (by linarith)
      simp [hwx0]
    · have hpow_le : |u.toFracSobolev.toLp x| ^ (q - 2) ≤ M ^ (q - 2) :=
        Real.rpow_le_rpow (abs_nonneg _) hx_bd hq2.le
      have hu_leM : u.toFracSobolev.toLp x ≤ M := (le_abs_self _).trans hx_bd
      have hcoef : (1 + lam - ‖x‖ ^ 2) * u.toFracSobolev.toLp x +
          |u.toFracSobolev.toLp x| ^ (q - 2) * u.toFracSobolev.toLp x - f₀ x ≤ 0 := by
        rw [hfx]
        by_cases hxB : x ∈ closedBall (0 : E) R₀
        · rw [indicator_of_mem hxB]
          have h1 : 1 + lam - ‖x‖ ^ 2 + |u.toFracSobolev.toLp x| ^ (q - 2) ≤ K := by
            have hK1 : 1 + lam + M ^ (q - 2) ≤ K := le_max_left _ _
            nlinarith [sq_nonneg ‖x‖]
          have h2 : (1 + lam - ‖x‖ ^ 2 + |u.toFracSobolev.toLp x| ^ (q - 2)) *
              u.toFracSobolev.toLp x ≤ K * M :=
            (mul_le_mul_of_nonneg_right h1 hu_pos.le).trans (mul_le_mul_of_nonneg_left hu_leM hK_nn)
          linarith
        · rw [indicator_of_notMem hxB]
          have hx_gt : R₀ < ‖x‖ := by simpa [mem_closedBall, dist_zero_right] using hxB
          have hsq_gt : K < ‖x‖ ^ 2 := hR₀_sq.trans (pow_lt_pow_left₀ hx_gt hR₀_pos.le two_ne_zero)
          have h1 : 1 + lam - ‖x‖ ^ 2 + |u.toFracSobolev.toLp x| ^ (q - 2) ≤ 0 := by
            have hK1 : 1 + lam + M ^ (q - 2) ≤ K := le_max_left _ _
            linarith
          have h2 : (1 + lam - ‖x‖ ^ 2 + |u.toFracSobolev.toLp x| ^ (q - 2)) *
              u.toFracSobolev.toLp x ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h1 hu_pos.le
          linarith
      exact mul_nonpos_of_nonpos_of_nonneg hcoef hwx_nn
  have hw_lp_zero : ‖w.toLp‖ = 0 := by
    have hsq_le : ‖w.toLp‖ ^ 2 ≤ 0 := by
      linarith [hcoerc_dir, hcoerc_lp, hdiff_eq, hrhs_nonpos, w.fracSeminormSq_nonneg]
    exact sq_eq_zero_iff.mp (le_antisymm hsq_le (sq_nonneg _))
  have hw_eq0 : w = 0 := RealFracSobolev.ext (norm_eq_zero.mp hw_lp_zero)
  have hu_le_φ : ∀ᵐ x : E ∂volume, u.toFracSobolev.toLp x ≤ φ.toLp x := by
    have hle := (posPartSub_eq_zero_iff_ae_le hs hs₁ (le_refl 0) (u.toFracSobolev - φ)).mp hw_eq0
    filter_upwards [hle, Lp.coeFn_sub u.toFracSobolev.toLp φ.toLp] with x h1 h2
    rw [toLp_sub, h2, Pi.sub_apply] at h1
    linarith
  have hf₀_int : Integrable (f₀ : E → ℝ) volume := by
    have hconst : IntegrableOn (fun _ : E ↦ K * M) (closedBall (0 : E) R₀) volume :=
      integrableOn_const measure_closedBall_lt_top.ne
    exact (hconst.integrable_indicator isClosed_closedBall.measurableSet).congr hf₀_ae.symm
  obtain ⟨C₁, hC₁_pos, htail⟩ :=
    fracResolventConv_le_rpow_of_ae_zero_compl_closedBall (E := E) hs hs₁ zero_lt_one hR₀_pos
  refine ⟨R₀, C₁ * ∫ y : E, f₀ y, hR₀_pos, mul_nonneg hC₁_pos.le (integral_nonneg_of_ae hf₀_nn), ?_⟩
  filter_upwards [hu_le_φ, fracResolvent_toLp_ae hs hs₁ zero_lt_one f₀] with x hle hconv hx
  calc u.toFracSobolev.toLp x
      ≤ φ.toLp x := hle
    _ = fracResolventConv s 1 (f₀ : E → ℝ) x := hconv
    _ ≤ C₁ * (∫ y : E, f₀ y) * ‖x‖ ^ (-(Module.finrank ℝ E : ℝ) - 2 * s) :=
        htail hf₀_nn hf₀_int hf₀_supp x hx

private theorem isHarmonicWeakSolution_neg {s q lam : ℝ} {hs : 0 < s}
    {u : HarmonicFracSobolev E hs} (hu : IsHarmonicWeakSolution q lam u) :
    IsHarmonicWeakSolution q lam (-u) := by
  intro v
  have h := hu (-v)
  have h1 : harmonicSchrodingerForm (-u) v = harmonicSchrodingerForm u (-v) := by
    rw [harmonicSchrodingerForm_eq, harmonicSchrodingerForm_eq]
    simp only [InhomogFracSobolev.toFracSobolev_neg,
      RealFracSobolev.fracDirichletForm_neg_left, RealFracSobolev.fracDirichletForm_neg_right,
      RealFracSobolev.toLp_neg]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_neg u.toFracSobolev.toLp, Lp.coeFn_neg v.toFracSobolev.toLp]
      with x hx hy
    simp only [hx, hy, Pi.neg_apply]; ring
  have h2 : ⟪(-u).toFracSobolev.toLp, v.toFracSobolev.toLp⟫_ℝ =
      ⟪u.toFracSobolev.toLp, (-v).toFracSobolev.toLp⟫_ℝ := by
    simp [InhomogFracSobolev.toFracSobolev_neg, RealFracSobolev.toLp_neg]
  have h3 : (∫ x : E, |(-u).toFracSobolev.toLp x| ^ (q - 2) * (-u).toFracSobolev.toLp x *
      v.toFracSobolev.toLp x) =
      ∫ x : E, |u.toFracSobolev.toLp x| ^ (q - 2) * u.toFracSobolev.toLp x *
        (-v).toFracSobolev.toLp x := by
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_neg u.toFracSobolev.toLp, Lp.coeFn_neg v.toFracSobolev.toLp]
      with x hx hy
    simp only [InhomogFracSobolev.toFracSobolev_neg, RealFracSobolev.toLp_neg, hx, hy,
      Pi.neg_apply, abs_neg]
    ring
  rw [h1, h2, h3]
  exact h

/-- Every subcritical weak solution of the harmonic fractional Schrödinger equation with
`0 < s < 1` and `2 ≤ finrank ℝ E + 2 * s` admits a globally continuous representative on `E`. -/
private theorem exists_continuous_rep_of_isHarmonicWeakSolution_decay [Nontrivial E] {s q lam : ℝ}
    {hs : 0 < s} (hs₁ : s < 1) (hN2s : 2 ≤ (Module.finrank ℝ E : ℝ) + 2 * s)
    (hq : IsHarmonicSobolevSubcritical E s q) {u : HarmonicFracSobolev E hs}
    (hu : IsHarmonicWeakSolution q lam u) :
    ∃ f : E → ℝ, Continuous f ∧ (u.toFracSobolev.toLp : E → ℝ) =ᵐ[volume] f := by
  obtain ⟨M, hM_nn, hu_bd⟩ := exists_ae_abs_le_of_isHarmonicWeakSolution hs₁.le hq hu
  obtain ⟨R₁, C₁, hR₁_pos, hC₁_nn, hpos_tail⟩ :=
    ae_le_rpow_of_isHarmonicWeakSolution_decay hs₁ hq hu
  obtain ⟨R₂, C₂, hR₂_pos, hC₂_nn, hneg_tail⟩ :=
    ae_le_rpow_of_isHarmonicWeakSolution_decay hs₁ hq (isHarmonicWeakSolution_neg hu)
  set R : ℝ := max (max R₁ R₂) 1
  have hR_ge1 : 1 ≤ R := le_max_right _ _
  have hR_pos : 0 < R := zero_lt_one.trans_le hR_ge1
  set C : ℝ := max C₁ C₂
  have hC_nn : 0 ≤ C := hC₁_nn.trans (le_max_left _ _)
  have hq2 : 0 < q - 2 := sub_pos.mpr hq.1
  let f : E → ℝ := fun x ↦
    (1 + lam - ‖x‖ ^ 2) * u.toFracSobolev.toLp x +
      |u.toFracSobolev.toLp x| ^ (q - 2) * u.toFracSobolev.toLp x
  have hf_meas : AEStronglyMeasurable f volume :=
    ((continuous_const.sub (continuous_norm.pow 2)).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable _)).add
      (((Lp.aestronglyMeasurable u.toFracSobolev.toLp).norm.aemeasurable.pow_const
        (q - 2)).aestronglyMeasurable.mul (Lp.aestronglyMeasurable _))
  have hf_top : MemLp f ⊤ volume := by
    set B : ℝ := (|1 + lam| + (2 * R) ^ 2) * M + C + M ^ (q - 2) * M
    refine memLp_top_of_bound hf_meas B ?_
    filter_upwards [hu_bd, hpos_tail, hneg_tail, Lp.coeFn_neg u.toFracSobolev.toLp] with
        x hx_bd hx_pos hx_neg hneg_eq
    have habs_x2u : ‖x‖ ^ 2 * |u.toFracSobolev.toLp x| ≤ (2 * R) ^ 2 * M + C := by
      rcases le_or_gt ‖x‖ (2 * R) with hle | hgt
      · have h1 : ‖x‖ ^ 2 * |u.toFracSobolev.toLp x| ≤ (2 * R) ^ 2 * M :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hle 2) hx_bd (abs_nonneg _) (by positivity)
        linarith
      · have h1 : 2 * R₁ ≤ ‖x‖ := by linarith [le_max_left R₁ R₂, le_max_left (max R₁ R₂) 1]
        have h2 : 2 * R₂ ≤ ‖x‖ := by linarith [le_max_right R₁ R₂, le_max_left (max R₁ R₂) 1]
        have hup : u.toFracSobolev.toLp x ≤ C * ‖x‖ ^ (-(Module.finrank ℝ E : ℝ) - 2 * s) :=
          (hx_pos h1).trans (mul_le_mul_of_nonneg_right (le_max_left C₁ C₂)
            (Real.rpow_nonneg (norm_nonneg _) _))
        have hun : -u.toFracSobolev.toLp x ≤ C * ‖x‖ ^ (-(Module.finrank ℝ E : ℝ) - 2 * s) := by
          have h := hx_neg h2
          rw [InhomogFracSobolev.toFracSobolev_neg, RealFracSobolev.toLp_neg, hneg_eq,
            Pi.neg_apply] at h
          exact h.trans (mul_le_mul_of_nonneg_right (le_max_right C₁ C₂)
            (Real.rpow_nonneg (norm_nonneg _) _))
        have habs_tail : |u.toFracSobolev.toLp x| ≤
            C * ‖x‖ ^ (-(Module.finrank ℝ E : ℝ) - 2 * s) := abs_le.mpr ⟨by linarith, hup⟩
        have hx_ge1 : 1 ≤ ‖x‖ := by linarith
        have hx_pos' : 0 < ‖x‖ := zero_lt_one.trans_le hx_ge1
        have hpow_le1 : ‖x‖ ^ (2 - (Module.finrank ℝ E : ℝ) - 2 * s) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos hx_ge1 (by linarith)
        have hprod : ‖x‖ ^ 2 * |u.toFracSobolev.toLp x| ≤ C := by
          calc ‖x‖ ^ 2 * |u.toFracSobolev.toLp x|
              ≤ ‖x‖ ^ 2 * (C * ‖x‖ ^ (-(Module.finrank ℝ E : ℝ) - 2 * s)) :=
                mul_le_mul_of_nonneg_left habs_tail (sq_nonneg _)
            _ = C * (‖x‖ ^ (2 : ℝ) * ‖x‖ ^ (-(Module.finrank ℝ E : ℝ) - 2 * s)) := by
                rw [Real.rpow_two]; ring
            _ = C * ‖x‖ ^ (2 - (Module.finrank ℝ E : ℝ) - 2 * s) := by
                rw [← Real.rpow_add hx_pos']; congr 2; ring
            _ ≤ C * 1 := mul_le_mul_of_nonneg_left hpow_le1 hC_nn
            _ = C := mul_one C
        have hnn : 0 ≤ (2 * R) ^ 2 * M := by positivity
        linarith
    have hpow_u : |u.toFracSobolev.toLp x| ^ (q - 2) ≤ M ^ (q - 2) :=
      Real.rpow_le_rpow (abs_nonneg _) hx_bd hq2.le
    rw [Real.norm_eq_abs]
    have hrew : f x = (1 + lam) * u.toFracSobolev.toLp x - ‖x‖ ^ 2 * u.toFracSobolev.toLp x +
        |u.toFracSobolev.toLp x| ^ (q - 2) * u.toFracSobolev.toLp x := by dsimp only [f]; ring
    rw [hrew]
    have h1 : |(1 + lam) * u.toFracSobolev.toLp x| ≤ |1 + lam| * M := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left hx_bd (abs_nonneg _)
    have h2 : |‖x‖ ^ 2 * u.toFracSobolev.toLp x| ≤ (2 * R) ^ 2 * M + C := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg ‖x‖)]; exact habs_x2u
    have h3 : |(|u.toFracSobolev.toLp x| ^ (q - 2) * u.toFracSobolev.toLp x)| ≤
        M ^ (q - 2) * M := by
      rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      exact mul_le_mul hpow_u hx_bd (abs_nonneg _) (Real.rpow_nonneg hM_nn _)
    have htri : |(1 + lam) * u.toFracSobolev.toLp x - ‖x‖ ^ 2 * u.toFracSobolev.toLp x +
        |u.toFracSobolev.toLp x| ^ (q - 2) * u.toFracSobolev.toLp x| ≤
        |(1 + lam) * u.toFracSobolev.toLp x| + |‖x‖ ^ 2 * u.toFracSobolev.toLp x| +
          |(|u.toFracSobolev.toLp x| ^ (q - 2) * u.toFracSobolev.toLp x)| := by
      linarith [abs_add_le ((1 + lam) * u.toFracSobolev.toLp x - ‖x‖ ^ 2 * u.toFracSobolev.toLp x)
        (|u.toFracSobolev.toLp x| ^ (q - 2) * u.toFracSobolev.toLp x),
        abs_sub ((1 + lam) * u.toFracSobolev.toLp x) (‖x‖ ^ 2 * u.toFracSobolev.toLp x)]
    dsimp only [B]; linarith
  refine ⟨fracResolventConv s 1 f,
    continuous_fracResolventConv_of_memLp_top hs hs₁ zero_lt_one hf_top, ?_⟩
  have hk := integrable_fracResolventKernel (E := E) hs hs₁ zero_lt_one
  have hconv_top : MemLp (fracResolventConv s 1 f) ⊤ volume :=
    (memLp_iff_eLpNorm_of_ne_zero ENNReal.top_ne_zero).mpr
      ((eLpNorm_fracResolventConv_le_inv_mul hs hs₁ zero_lt_one le_top
        hf_top.aestronglyMeasurable).trans_lt
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf_top.eLpNorm_lt_top))
  have hball_ae : ∀ n : ℕ, (u.toFracSobolev.toLp : E → ℝ) =ᵐ[
      volume.restrict (closedBall (0 : E) ((n : ℝ) + 1))] fracResolventConv s 1 f := by
    intro n
    set Rn : ℝ := (n : ℝ) + 1
    have hRn_pos : 0 < Rn := by positivity
    set Bn : Set E := closedBall (0 : E) Rn
    have hBn_fin : volume Bn < ⊤ := measure_closedBall_lt_top
    have : IsFiniteMeasure (volume.restrict Bn) := isFiniteMeasure_restrict.mpr hBn_fin.ne
    have hu_int : Integrable (u.toFracSobolev.toLp : E → ℝ) (volume.restrict Bn) :=
      ((Lp.memLp u.toFracSobolev.toLp).restrict Bn).integrable one_le_two
    have hconv_int : Integrable (fracResolventConv s 1 f) (volume.restrict Bn) :=
      (hconv_top.restrict Bn).integrable le_top
    refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite (μ := volume.restrict Bn)
      (fun A _ _ ↦ hu_int.integrableOn) (fun A _ _ ↦ hconv_int.integrableOn) fun A hA _ ↦ ?_
    set S : Set E := A ∩ Bn
    have hS_meas : MeasurableSet S := hA.inter isClosed_closedBall.measurableSet
    have hS_fin : volume S < ⊤ := (measure_mono inter_subset_right).trans_lt hBn_fin
    have hset_eq : ∀ g : E → ℝ, ∫ x in A, g x ∂(volume.restrict Bn) = ∫ x in S, g x := fun g ↦ by
      rw [Measure.restrict_restrict hA]
    rw [hset_eq, hset_eq]
    set χS : Lp ℝ 2 (volume : Measure E) := indicatorConstLp 2 hS_meas hS_fin.ne (1 : ℝ)
    set vS : RealFracSobolev E s := fracResolvent s 1 χS
    have hχS_ae : (χS : E → ℝ) =ᵐ[volume] S.indicator (1 : E → ℝ) := indicatorConstLp_coeFn
    have hχS_nn : 0 ≤ᵐ[volume] (χS : E → ℝ) :=
      hχS_ae.mono fun x hx ↦ by
        rw [Pi.zero_apply, hx]; exact indicator_nonneg (fun _ _ ↦ zero_le_one) x
    have hχS_supp : ∀ᵐ y : E ∂volume, y ∉ closedBall (0 : E) Rn → χS y = 0 :=
      hχS_ae.mono fun y hy hy_out ↦ by
        rw [hy, indicator_of_notMem (fun h : y ∈ S ↦ hy_out h.2)]
    have hvS_pot := integrable_harmonicPot_sq_fracResolvent_of_supp hs hs₁ hN2s hRn_pos
      hχS_nn hχS_supp
    let vSH : HarmonicFracSobolev E hs := ⟨vS, hvS_pot⟩
    have hlhs : ∫ x in S, u.toFracSobolev.toLp x =
        u.toFracSobolev.fracDirichletForm vS + 1 * ⟪u.toFracSobolev.toLp, vS.toLp⟫_ℝ := by
      rw [fracDirichletForm_fracResolvent_right_add_inner hs hs₁ zero_lt_one u.toFracSobolev χS,
        real_inner_comm, L2.inner_indicatorConstLp_one hS_meas hS_fin.ne u.toFracSobolev.toLp]
    have htest := hu vSH
    have hpot_int : Integrable (fun x : E ↦ ‖x‖ ^ 2 * u.toFracSobolev.toLp x * vS.toLp x) volume :=
      integrable_harmonicPot_mul u vSH
    have hl2_int : Integrable (fun x : E ↦ u.toFracSobolev.toLp x * vS.toLp x) volume :=
      integrable_mul_lp u.toFracSobolev.toLp vS.toLp
    have hnl_int : Integrable (fun x : E ↦
        |u.toFracSobolev.toLp x| ^ (q - 2) * u.toFracSobolev.toLp x * vS.toLp x) volume :=
      integrable_rpow_mul_of_ae_le hq2.le hu_bd
    have hfv : ∫ x in S, u.toFracSobolev.toLp x = ∫ x : E, f x * vS.toLp x := by
      rw [hlhs]
      have hinner : ⟪u.toFracSobolev.toLp, vS.toLp⟫_ℝ =
          ∫ x : E, u.toFracSobolev.toLp x * vS.toLp x := by
        rw [L2.inner_def]
        exact integral_congr_ae (.of_forall fun x ↦ by
          simp only [RCLike.inner_apply, conj_trivial]; ring)
      rw [harmonicSchrodingerForm_eq] at htest; dsimp only [vSH] at htest
      have h1 : u.toFracSobolev.fracDirichletForm vS + 1 * ⟪u.toFracSobolev.toLp, vS.toLp⟫_ℝ =
          (1 + lam) * (∫ x : E, u.toFracSobolev.toLp x * vS.toLp x) -
            (∫ x : E, ‖x‖ ^ 2 * u.toFracSobolev.toLp x * vS.toLp x) +
            ∫ x : E, |u.toFracSobolev.toLp x| ^ (q - 2) * u.toFracSobolev.toLp x * vS.toLp x := by
        rw [hinner] at htest ⊢; linarith
      have h12 : Integrable (fun x : E ↦
          (1 + lam) * (u.toFracSobolev.toLp x * vS.toLp x) -
            ‖x‖ ^ 2 * u.toFracSobolev.toLp x * vS.toLp x) volume :=
        (hl2_int.const_mul (1 + lam)).sub hpot_int
      rw [h1, ← integral_const_mul, ← integral_sub (hl2_int.const_mul (1 + lam)) hpot_int,
        ← integral_add h12 hnl_int]
      exact integral_congr_ae (.of_forall fun x ↦ by dsimp only [f]; ring)
    rw [hfv]
    set KS : E → ℝ := fracResolventConv s 1 (S.indicator (1 : E → ℝ))
    have hvS_ae : (vS.toLp : E → ℝ) =ᵐ[volume] KS :=
      fracResolvent_toLp_ae_of_ae hs hs₁ zero_lt_one χS hχS_ae
    have hKS_int : Integrable KS volume := by
      have h1S : Integrable (S.indicator (1 : E → ℝ)) volume :=
        (integrableOn_const hS_fin.ne).integrable_indicator hS_meas
      rw [show KS = fracResolventConv s 1 (S.indicator (1 : E → ℝ)) from rfl,
        fracResolventConv_eq_convolution]
      exact hk.integrable_convolution (ContinuousLinearMap.lsmul ℝ ℝ) h1S
    have hprod_int : Integrable (Function.uncurry fun (x y : E) ↦
        f x * fracResolventKernel s 1 (x - y)) (volume.prod (volume.restrict S)) := by
      have hmeas_p : AEStronglyMeasurable
          (Function.uncurry fun (x y : E) ↦ f x * fracResolventKernel s 1 (x - y))
          (volume.prod (volume.restrict S)) :=
        ((hf_top.aestronglyMeasurable.comp_fst).mul
          (hk.aestronglyMeasurable.comp_quasiMeasurePreserving
            (quasiMeasurePreserving_sub volume volume))).mono_measure
          (Measure.prod_mono le_rfl Measure.restrict_le_self)
      refine (integrable_prod_iff hmeas_p).mpr ⟨.of_forall fun x ↦
        ((hk.comp_sub_left x).const_mul (f x)).integrableOn, ?_⟩
      have hfKS_int : Integrable (fun x : E ↦ ‖f x‖ * KS x) volume :=
        memLp_one_iff_integrable.mp
          ((ContinuousLinearMap.mul ℝ ℝ).memLp_of_bilin 1 hf_top.norm
            (memLp_one_iff_integrable.mpr hKS_int))
      refine hfKS_int.mono' hmeas_p.norm.integral_prod_right' (.of_forall fun x ↦ ?_)
      simp only [Function.uncurry_apply_pair, norm_mul, integral_const_mul,
        Real.norm_of_nonneg (fracResolventKernel_nonneg s 1 _)]
      have hKS_eq : ∫ y in S, fracResolventKernel s 1 (x - y) = KS x := by
        simp only [KS, fracResolventConv_apply, ← integral_indicator hS_meas]
        exact integral_congr_ae (.of_forall fun y ↦ by by_cases hy : y ∈ S <;> simp [hy])
      have hKS_nn : 0 ≤ KS x :=
        fracResolventConv_nonneg_of_ae s 1
          (.of_forall fun y ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) y) x
      rw [hKS_eq, norm_norm, Real.norm_of_nonneg hKS_nn]
    have hcongr : (∫ x : E, f x * vS.toLp x) = ∫ x : E, f x * KS x :=
      integral_congr_ae (hvS_ae.mono fun x hx ↦ by dsimp only; rw [hx])
    have hKS_inner : ∀ x : E, f x * KS x = ∫ y in S, f x * fracResolventKernel s 1 (x - y) :=
      fun x ↦ by
        rw [integral_const_mul]; congr 1
        simp only [KS, fracResolventConv_apply, ← integral_indicator hS_meas]
        exact integral_congr_ae (.of_forall fun y ↦ by by_cases hy : y ∈ S <;> simp [hy])
    rw [hcongr, show (∫ x : E, f x * KS x) =
        ∫ x : E, ∫ y in S, f x * fracResolventKernel s 1 (x - y) from
        integral_congr_ae (.of_forall hKS_inner),
      integral_integral_swap hprod_int]
    refine setIntegral_congr_fun hS_meas fun y _ ↦ ?_
    simp only [fracResolventConv_apply]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only; rw [show x - y = -(y - x) by abel, fracResolventKernel_neg, mul_comm]
  have hall : ∀ n : ℕ, ∀ᵐ x : E ∂volume,
      x ∈ closedBall (0 : E) ((n : ℝ) + 1) →
        u.toFracSobolev.toLp x = fracResolventConv s 1 f x :=
    fun n ↦ (ae_restrict_iff' isClosed_closedBall.measurableSet).mp (hball_ae n)
  filter_upwards [ae_all_iff.mpr hall] with x hx
  exact hx (Nat.floor ‖x‖) (by
    rw [mem_closedBall, dist_zero_right]; exact (Nat.lt_floor_add_one ‖x‖).le)

end NonlocalDecayRegularity

/-! ### 4. Low-Order Localization Regime (`0 < s < 1 / 2`) -/

section LowOrderRegularity

/-- Uniform `L¹` bound on the commutator kernel `y ↦ |η x - η y| / ‖x - y‖^{N + 2 s}` when
`0 < s < 1 / 2` and `η` is bounded and `L`-Lipschitz. -/
private lemma commutator_kernel_l1_bound [Nontrivial E] {s : ℝ} (hs₀ : 0 < s) (hs_half : 2 * s < 1)
    {η : E → ℝ} {L : ℝ≥0} (hlip : LipschitzWith L η) (hbdd : ∀ x : E, |η x| ≤ 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x : E,
      Integrable (fun y : E ↦ |η x - η y| /
        ‖x - y‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s)) volume ∧
      ∫ y : E, |η x - η y| / ‖x - y‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s) ≤ K := by
  set N : ℝ := (Module.finrank ℝ E : ℝ)
  set α : ℝ := N + 2 * s
  set vol1 : ℝ := (volume : Measure E).real (ball (0 : E) 1)
  set K : ℝ := (L : ℝ) * (N * vol1 * (1 / (1 - 2 * s))) + 2 * (N * vol1 * (1 / (2 * s)))
  have h1m2s : 0 < 1 - 2 * s := sub_pos.mpr hs_half
  have hK_nn : 0 ≤ K := by dsimp only [K, N, vol1]; positivity
  refine ⟨K, hK_nn, fun x ↦ ?_⟩
  set g : E → ℝ := fun y ↦ |η x - η y| / ‖x - y‖ ^ α
  have hg_nn : ∀ y : E, 0 ≤ g y := fun _ ↦
    div_nonneg (abs_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)
  have hg_meas : AEStronglyMeasurable g volume :=
    ((continuous_const.sub hlip.continuous).abs.measurable.div
      ((continuous_const.sub continuous_id).norm.measurable.pow_const α)).aestronglyMeasurable
  have hball_ker : IntegrableOn (fun y : E ↦ ‖x - y‖ ^ (1 - α)) (ball x 1) volume :=
    TauCeti.integrableOn_norm_sub_rpow_ball (mu := volume) (by dsimp only [α]; linarith) x
  obtain ⟨hcompl_ker, hcompl_val⟩ :=
    integral_norm_sub_rpow_compl_ball (E := E) (α := -α) (R := 1) (by dsimp only [α]; linarith)
      zero_lt_one x
  have hpt_ball : ∀ y : E, g y ≤ (L : ℝ) * ‖x - y‖ ^ (1 - α) := fun y ↦ by
    by_cases hxy : x = y
    · subst hxy; simp only [g, sub_self, abs_zero, zero_div]; positivity
    · have hnp : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
      have hd : |η x - η y| ≤ (L : ℝ) * ‖x - y‖ := by
        simpa [Real.dist_eq, dist_eq_norm] using hlip.dist_le_mul x y
      calc g y ≤ ((L : ℝ) * ‖x - y‖) / ‖x - y‖ ^ α :=
            div_le_div_of_nonneg_right hd (Real.rpow_nonneg hnp.le _)
        _ = (L : ℝ) * (‖x - y‖ ^ (1 : ℝ) / ‖x - y‖ ^ α) := by
            rw [Real.rpow_one, mul_div_assoc]
        _ = (L : ℝ) * ‖x - y‖ ^ (1 - α) := by
            rw [← Real.rpow_sub hnp]
  have hpt_compl : ∀ y : E, g y ≤ 2 * ‖y - x‖ ^ (-α) := fun y ↦ by
    have habs : |η x - η y| ≤ 2 := by linarith [abs_sub (η x) (η y), hbdd x, hbdd y]
    calc g y ≤ 2 / ‖x - y‖ ^ α :=
          div_le_div_of_nonneg_right habs (Real.rpow_nonneg (norm_nonneg _) _)
      _ = 2 * ‖y - x‖ ^ (-α) := by
          rw [div_eq_mul_inv, Real.rpow_neg (norm_nonneg _), norm_sub_rev]
  have hg_ball : IntegrableOn g (ball x 1) volume :=
    (hball_ker.const_mul (L : ℝ)).mono' hg_meas.restrict
      (.of_forall fun y ↦ by rw [Real.norm_of_nonneg (hg_nn y)]; exact hpt_ball y)
  have hg_compl : IntegrableOn g (ball x 1)ᶜ volume :=
    (hcompl_ker.const_mul 2).mono' hg_meas.restrict
      (.of_forall fun y ↦ by rw [Real.norm_of_nonneg (hg_nn y)]; exact hpt_compl y)
  have hg_int : Integrable g volume := by
    rw [← integrableOn_univ, ← union_compl_self (ball x 1)]
    exact hg_ball.union hg_compl
  refine ⟨hg_int, ?_⟩
  rw [← integral_add_compl (s := ball x 1) isOpen_ball.measurableSet hg_int]
  have hI1 : ∫ y in ball x 1, g y ≤ (L : ℝ) * (N * vol1 * (1 / (1 - 2 * s))) := by
    calc ∫ y in ball x 1, g y
        ≤ ∫ y in ball x 1, (L : ℝ) * ‖x - y‖ ^ (1 - α) :=
          setIntegral_mono_on hg_ball (hball_ker.const_mul _) isOpen_ball.measurableSet
            fun y _ ↦ hpt_ball y
      _ = (L : ℝ) * (N * vol1 * ((1 : ℝ) ^ (N + (1 - α)) / (N + (1 - α)))) := by
          rw [integral_const_mul,
            TauCeti.integral_norm_sub_rpow_ball (mu := volume) (by dsimp only [α]; linarith)
              zero_le_one x]
      _ = (L : ℝ) * (N * vol1 * (1 / (1 - 2 * s))) := by
          rw [Real.one_rpow, show N + (1 - α) = 1 - 2 * s by dsimp only [α]; ring]
  have hI2 : ∫ y in (ball x 1)ᶜ, g y ≤ 2 * (N * vol1 * (1 / (2 * s))) := by
    calc ∫ y in (ball x 1)ᶜ, g y
        ≤ ∫ y in (ball x 1)ᶜ, 2 * ‖y - x‖ ^ (-α) :=
          setIntegral_mono_on hg_compl (hcompl_ker.const_mul _) isOpen_ball.measurableSet.compl
            fun y _ ↦ hpt_compl y
      _ = 2 * (N * vol1 * ((1 : ℝ) ^ (N + -α) / -(N + -α))) := by
          rw [integral_const_mul, hcompl_val]
      _ = 2 * (N * vol1 * (1 / (2 * s))) := by
          rw [Real.one_rpow, show -(N + -α) = 2 * s by dsimp only [α]; ring]
  exact add_le_add hI1 hI2

/-- Every subcritical weak solution of the harmonic fractional Schrödinger equation with
`0 < s < 1 / 2` admits a globally continuous representative on `E`. -/
private theorem exists_continuous_rep_of_isHarmonicWeakSolution_lowOrder [Nontrivial E]
    {s q lam : ℝ} {hs : 0 < s} (hs_half : 2 * s < 1)
    (hq : IsHarmonicSobolevSubcritical E s q) {u : HarmonicFracSobolev E hs}
    (hu : IsHarmonicWeakSolution q lam u) :
    ∃ f : E → ℝ, Continuous f ∧ (u.toFracSobolev.toLp : E → ℝ) =ᵐ[volume] f := by
  have hs₁ : s < 1 := by linarith
  obtain ⟨M, hM_nn, hu_bd⟩ := exists_ae_abs_le_of_isHarmonicWeakSolution hs₁.le hq hu
  have hq2 : 0 < q - 2 := sub_pos.mpr hq.1
  obtain ⟨φ₀, L₀, _, _, hφ₀_lip, hφ₀_01, hφ₀_one, hφ₀_zero⟩ :=
    exists_smoothCutoff_ball_one_two (E := E)
  refine exists_continuous_rep_of_ball_reps fun n ↦ ?_
  set R : ℝ := (n : ℝ) + 1
  have hR_pos : 0 < R := by positivity
  let η : E → ℝ := fun x ↦ φ₀ (R⁻¹ • x)
  set L : ℝ≥0 := Real.toNNReal R⁻¹ * L₀
  have hη_lip : LipschitzWith L η := lipschitzWith_rescale hφ₀_lip hR_pos
  have hη_bdd : ∀ x : E, |η x| ≤ 1 := fun x ↦
    abs_le.mpr ⟨by linarith [(hφ₀_01 (R⁻¹ • x)).1], (hφ₀_01 (R⁻¹ • x)).2⟩
  have hη_one : ∀ x : E, x ∈ ball (0 : E) R → η x = 1 := fun x hx ↦ by
    have hx_le : ‖x‖ ≤ R := (by simpa [mem_ball, dist_zero_right] using hx : ‖x‖ < R).le
    refine hφ₀_one (R⁻¹ • x) ?_
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hR_pos).le]
    exact (mul_le_mul_of_nonneg_left hx_le (inv_pos.mpr hR_pos).le).trans_eq
      (inv_mul_cancel₀ hR_pos.ne')
  have hη_zero : ∀ x : E, 2 * R < ‖x‖ → η x = 0 := fun x hx ↦ by
    refine hφ₀_zero (R⁻¹ • x) ?_
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hR_pos).le]
    have h1 : 2 < R⁻¹ * ‖x‖ := by
      rw [inv_mul_eq_div, lt_div_iff₀ hR_pos]; linarith
    exact h1
  set N : ℝ := (Module.finrank ℝ E : ℝ)
  set α : ℝ := N + 2 * s
  set c_s : ℝ := cosineGagliardoConst E s
  have hcs_pos : 0 < c_s := cosineGagliardoConst_pos (E := E) hs hs₁
  obtain ⟨K, hK_nn, hker_l1⟩ := commutator_kernel_l1_bound hs hs_half hη_lip hη_bdd
  let ker : E → E → ℝ := fun x y ↦ (η x - η y) / ‖x - y‖ ^ α
  have hker_abs : ∀ x y : E, |ker x y| = |η x - η y| / ‖x - y‖ ^ α := fun x y ↦ by
    dsimp only [ker]
    rw [abs_div, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  have hker_anti : ∀ x y : E, ker y x = -ker x y := fun x y ↦ by
    dsimp only [ker]; rw [norm_sub_rev, ← neg_sub (η x) (η y), neg_div]
  have hker_abs_symm : ∀ x y : E, |ker y x| = |ker x y| := fun x y ↦ by
    rw [hker_anti, abs_neg]
  have hker_meas : Measurable (Function.uncurry ker) :=
    ((hη_lip.continuous.comp continuous_fst).sub
      (hη_lip.continuous.comp continuous_snd)).measurable.div
      ((continuous_fst.sub continuous_snd).norm.measurable.pow_const α)
  let hcomm : E → ℝ := fun x ↦ c_s * ∫ y : E, ker x y * u.toFracSobolev.toLp y
  have hhcomm_meas : AEStronglyMeasurable hcomm volume := by
    have hprod_m : AEStronglyMeasurable
        (Function.uncurry fun x y : E ↦ ker x y * u.toFracSobolev.toLp y)
        (volume.prod volume) :=
      hker_meas.aestronglyMeasurable.mul (Lp.aestronglyMeasurable u.toFracSobolev.toLp).comp_snd
    exact hprod_m.integral_prod_right'.const_mul c_s
  have hhcomm_top : MemLp hcomm ⊤ volume := by
    refine memLp_top_of_bound hhcomm_meas (c_s * (K * M)) (.of_forall fun x ↦ ?_)
    dsimp only [hcomm]
    rw [norm_mul, Real.norm_of_nonneg hcs_pos.le]
    refine mul_le_mul_of_nonneg_left ?_ hcs_pos.le
    obtain ⟨hk_int, hk_le⟩ := hker_l1 x
    have hslice_int : Integrable (fun y : E ↦ ker x y * u.toFracSobolev.toLp y) volume := by
      refine (hk_int.const_mul M).mono'
        ((hker_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable.mul
          (Lp.aestronglyMeasurable _)) ?_
      filter_upwards [hu_bd] with y hy
      rw [norm_mul, Real.norm_eq_abs, hker_abs, Real.norm_eq_abs, mul_comm M]
      exact mul_le_mul_of_nonneg_left hy
        (div_nonneg (abs_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _))
    calc ‖∫ y : E, ker x y * u.toFracSobolev.toLp y‖
        ≤ ∫ y : E, ‖ker x y * u.toFracSobolev.toLp y‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ y : E, M * (|η x - η y| / ‖x - y‖ ^ α) := by
          refine integral_mono_ae hslice_int.norm (hk_int.const_mul M) ?_
          filter_upwards [hu_bd] with y hy
          rw [norm_mul, Real.norm_eq_abs, hker_abs, Real.norm_eq_abs, mul_comm M]
          exact mul_le_mul_of_nonneg_left hy
            (div_nonneg (abs_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _))
      _ = M * ∫ y : E, |η x - η y| / ‖x - y‖ ^ α := integral_const_mul _ _
      _ ≤ M * K := mul_le_mul_of_nonneg_left hk_le hM_nn
      _ = K * M := mul_comm _ _
  have hprod_ker_sq : ∀ w : Lp ℝ 2 (volume : Measure E),
      Integrable (fun p : E × E ↦ |ker p.1 p.2| * w p.2 ^ 2) (volume.prod volume) := by
    intro w
    have hsw : Integrable (fun p : E × E ↦ |ker p.2 p.1| * w p.1 ^ 2) (volume.prod volume) := by
      have hmeas_sw : AEStronglyMeasurable (fun p : E × E ↦ |ker p.2 p.1| * w p.1 ^ 2)
          (volume.prod volume) :=
        ((continuous_abs.measurable.comp
          (hker_meas.comp measurable_swap)).aestronglyMeasurable).mul
          ((Lp.aestronglyMeasurable w).comp_fst.pow 2)
      refine (integrable_prod_iff hmeas_sw).mpr ⟨.of_forall fun y ↦ ?_, ?_⟩
      · obtain ⟨hk_int, _⟩ := hker_l1 y
        refine (hk_int.const_mul (w y ^ 2)).congr (.of_forall fun x ↦ ?_)
        dsimp only; rw [hker_abs_symm, hker_abs, mul_comm]
      · refine (((Lp.memLp w).integrable_sq).const_mul K).mono'
          hmeas_sw.norm.integral_prod_right' (.of_forall fun y ↦ ?_)
        obtain ⟨_, hk_le⟩ := hker_l1 y
        have hnn : 0 ≤ ∫ x : E, ‖|ker x y| * w y ^ 2‖ :=
          integral_nonneg fun _ ↦ norm_nonneg _
        rw [Real.norm_of_nonneg hnn]
        have heq : (∫ x : E, ‖|ker x y| * w y ^ 2‖) =
            (∫ x : E, |η y - η x| / ‖y - x‖ ^ α) * w y ^ 2 := by
          rw [← integral_mul_const]
          exact integral_congr_ae (.of_forall fun x ↦ by
            dsimp only
            rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (sq_nonneg _)),
              hker_abs_symm, hker_abs])
        rw [heq]
        exact mul_le_mul_of_nonneg_right hk_le (sq_nonneg _)
    exact hsw.swap
  have hhcomm_lp2 : MemLp hcomm 2 volume := by
    have hprod_u := hprod_ker_sq u.toFracSobolev.toLp
    have hslice_int_ae : Integrable (fun x : E ↦ ∫ y : E, |ker x y| * u.toFracSobolev.toLp y ^ 2)
        volume := hprod_u.integral_prod_left
    have hsq_int : Integrable (fun x : E ↦ hcomm x ^ 2) volume := by
      refine (hslice_int_ae.const_mul (c_s ^ 2 * K)).mono' (hhcomm_meas.pow 2)
        (.of_forall fun x ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      obtain ⟨hk_int, hk_le⟩ := hker_l1 x
      have hker_x_meas : Measurable fun y : E ↦ |ker x y| :=
        continuous_abs.measurable.comp (hker_meas.comp (measurable_const.prodMk measurable_id))
      have h_int_u : Integrable (fun y : E ↦ |ker x y| * u.toFracSobolev.toLp y ^ 2) volume := by
        refine (hk_int.const_mul (M ^ 2)).mono'
          (hker_x_meas.aestronglyMeasurable.mul ((Lp.aestronglyMeasurable _).pow 2)) ?_
        filter_upwards [hu_bd] with y hy
        rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (sq_nonneg _)), hker_abs,
          mul_comm (M ^ 2)]
        exact mul_le_mul_of_nonneg_left
          ((sq_abs (u.toFracSobolev.toLp y)).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) hy 2))
          (div_nonneg (abs_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _))
      have h_int_k : Integrable (fun y : E ↦ |ker x y|) volume :=
        hk_int.congr (.of_forall fun y ↦ (hker_abs x y).symm)
      have h_int_ku : Integrable (fun y : E ↦ |ker x y| * |u.toFracSobolev.toLp y|) volume := by
        refine (hk_int.const_mul M).mono'
          (hker_x_meas.aestronglyMeasurable.mul
            (by simpa only [Real.norm_eq_abs] using
              (Lp.aestronglyMeasurable u.toFracSobolev.toLp).norm)) ?_
        filter_upwards [hu_bd] with y hy
        rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)), hker_abs, mul_comm M]
        exact mul_le_mul_of_nonneg_left hy
          (div_nonneg (abs_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _))
      have hcs : (∫ y : E, |ker x y| * |u.toFracSobolev.toLp y|) ^ 2 ≤
          (∫ y : E, |ker x y|) * ∫ y : E, |ker x y| * u.toFracSobolev.toLp y ^ 2 := by
        have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * (∫ y : E, |ker x y|) +
            2 * t * (∫ y : E, |ker x y| * |u.toFracSobolev.toLp y|) +
            ∫ y : E, |ker x y| * u.toFracSobolev.toLp y ^ 2 := fun t ↦ by
          have h12 : Integrable (fun y : E ↦
              t ^ 2 * |ker x y| + 2 * t * (|ker x y| * |u.toFracSobolev.toLp y|)) volume :=
            (h_int_k.const_mul (t ^ 2)).add (h_int_ku.const_mul (2 * t))
          rw [← integral_const_mul, ← integral_const_mul,
            ← integral_add (h_int_k.const_mul (t ^ 2)) (h_int_ku.const_mul (2 * t)),
            ← integral_add h12 h_int_u]
          refine integral_nonneg fun y ↦ ?_
          have hid : t ^ 2 * |ker x y| + 2 * t * (|ker x y| * |u.toFracSobolev.toLp y|) +
              |ker x y| * u.toFracSobolev.toLp y ^ 2 =
              |ker x y| * (t + |u.toFracSobolev.toLp y|) ^ 2 := by
            rw [add_sq, sq_abs]; ring
          rw [hid]
          exact mul_nonneg (abs_nonneg _) (sq_nonneg _)
        set a : ℝ := ∫ y : E, |ker x y|
        set b : ℝ := ∫ y : E, |ker x y| * |u.toFracSobolev.toLp y|
        set c : ℝ := ∫ y : E, |ker x y| * u.toFracSobolev.toLp y ^ 2
        by_cases ha : a = 0
        · have hb0 : b = 0 := by
            by_contra hb
            have hq := hquad (-(c + 1) / (2 * b))
            have hsimp : (-(c + 1) / (2 * b)) ^ 2 * a + 2 * (-(c + 1) / (2 * b)) * b + c = -1 := by
              rw [ha]; field_simp [hb]; ring
            linarith
          rw [hb0, zero_pow two_ne_zero, ha, zero_mul]
        · have ha_pos : 0 < a := lt_of_le_of_ne (integral_nonneg fun _ ↦ abs_nonneg _) (Ne.symm ha)
          have hq := hquad (-b / a)
          have hsimp : (-b / a) ^ 2 * a + 2 * (-b / a) * b + c = (a * c - b ^ 2) / a := by
            field_simp [ha_pos.ne']; ring
          rw [hsimp] at hq
          have hnum : 0 ≤ a * c - b ^ 2 := by
            have := mul_nonneg hq ha_pos.le
            rwa [div_mul_cancel₀ _ ha_pos.ne'] at this
          linarith
      have hnorm_le : |∫ y : E, ker x y * u.toFracSobolev.toLp y| ≤
          ∫ y : E, |ker x y| * |u.toFracSobolev.toLp y| := by
        simpa [Real.norm_eq_abs, abs_mul] using
          norm_integral_le_integral_norm (fun y : E ↦ ker x y * u.toFracSobolev.toLp y)
      have hk_int_le : ∫ y : E, |ker x y| ≤ K := by
        simpa [hker_abs] using hk_le
      dsimp only [hcomm]
      rw [mul_pow, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg c_s)
      calc (∫ y : E, ker x y * u.toFracSobolev.toLp y) ^ 2
          = |∫ y : E, ker x y * u.toFracSobolev.toLp y| ^ 2 := (sq_abs _).symm
        _ ≤ (∫ y : E, |ker x y| * |u.toFracSobolev.toLp y|) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) hnorm_le 2
        _ ≤ (∫ y : E, |ker x y|) * ∫ y : E, |ker x y| * u.toFracSobolev.toLp y ^ 2 := hcs
        _ ≤ K * ∫ y : E, |ker x y| * u.toFracSobolev.toLp y ^ 2 :=
            mul_le_mul_of_nonneg_right hk_int_le
              (integral_nonneg fun _ ↦ mul_nonneg (abs_nonneg _) (sq_nonneg _))
    exact (memLp_two_iff_integrable_sq hhcomm_meas).mpr hsq_int
  let g₁ : E → ℝ := fun x ↦
    η x * ((1 + lam - ‖x‖ ^ 2) * u.toFracSobolev.toLp x +
      |u.toFracSobolev.toLp x| ^ (q - 2) * u.toFracSobolev.toLp x)
  have hg₁_meas : AEStronglyMeasurable g₁ volume :=
    hη_lip.continuous.aestronglyMeasurable.mul
      (((continuous_const.sub (continuous_norm.pow 2)).aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable _)).add
        (((Lp.aestronglyMeasurable u.toFracSobolev.toLp).norm.aemeasurable.pow_const
          (q - 2)).aestronglyMeasurable.mul (Lp.aestronglyMeasurable _)))
  set C₁ : ℝ := |1 + lam| + (2 * R) ^ 2 + M ^ (q - 2)
  have hC₁_nn : 0 ≤ C₁ := by dsimp only [C₁]; positivity
  have hg₁_le_u : ∀ᵐ x : E ∂volume, ‖g₁ x‖ ≤ C₁ * ‖u.toFracSobolev.toLp x‖ := by
    filter_upwards [hu_bd] with x hx
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    by_cases hx_out : 2 * R < ‖x‖
    · simp only [g₁, hη_zero x hx_out, zero_mul, abs_zero]
      exact mul_nonneg hC₁_nn (abs_nonneg _)
    · have hx_le : ‖x‖ ≤ 2 * R := not_lt.mp hx_out
      have hpow : |u.toFracSobolev.toLp x| ^ (q - 2) ≤ M ^ (q - 2) :=
        Real.rpow_le_rpow (abs_nonneg _) hx hq2.le
      have hcoef : |(1 + lam - ‖x‖ ^ 2) + |u.toFracSobolev.toLp x| ^ (q - 2)| ≤ C₁ := by
        calc |(1 + lam - ‖x‖ ^ 2) + |u.toFracSobolev.toLp x| ^ (q - 2)|
            ≤ |1 + lam - ‖x‖ ^ 2| + |(|u.toFracSobolev.toLp x| ^ (q - 2))| := abs_add_le _ _
          _ ≤ |1 + lam| + |‖x‖ ^ 2| + M ^ (q - 2) := by
              rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
              linarith [abs_sub (1 + lam) (‖x‖ ^ 2)]
          _ ≤ C₁ := by
              rw [abs_of_nonneg (sq_nonneg ‖x‖)]
              dsimp only [C₁]; linarith [pow_le_pow_left₀ (norm_nonneg _) hx_le 2]
      have hrew : g₁ x = η x * ((1 + lam - ‖x‖ ^ 2 + |u.toFracSobolev.toLp x| ^ (q - 2)) *
          u.toFracSobolev.toLp x) := by dsimp only [g₁]; ring
      rw [hrew, abs_mul, abs_mul]
      calc |η x| * (|1 + lam - ‖x‖ ^ 2 + |u.toFracSobolev.toLp x| ^ (q - 2)| *
              |u.toFracSobolev.toLp x|)
          ≤ 1 * (C₁ * |u.toFracSobolev.toLp x|) :=
            mul_le_mul (hη_bdd x) (mul_le_mul_of_nonneg_right hcoef (abs_nonneg _))
              (by positivity) zero_le_one
        _ = C₁ * |u.toFracSobolev.toLp x| := one_mul _
  have hg₁_lp2 : MemLp g₁ 2 volume :=
    ((Lp.memLp u.toFracSobolev.toLp).norm.const_mul C₁).mono hg₁_meas
      (hg₁_le_u.mono fun x hx ↦ by
        rwa [Real.norm_of_nonneg (mul_nonneg hC₁_nn (norm_nonneg _))])
  have hg₁_top : MemLp g₁ ⊤ volume :=
    memLp_top_of_bound hg₁_meas (C₁ * M) (by
      filter_upwards [hg₁_le_u, hu_bd] with x h1 h2
      exact h1.trans (mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using h2) hC₁_nn))
  let g : E → ℝ := fun x ↦ g₁ x + hcomm x
  have hg_lp2 : MemLp g 2 volume := hg₁_lp2.add hhcomm_lp2
  have hg_top : MemLp g ⊤ volume := hg₁_top.add hhcomm_top
  set ηu : RealFracSobolev E s :=
    mulBoundedLipschitz hs hs₁ hη_lip zero_le_one hη_bdd u.toFracSobolev
  have hηu_eq : ηu = fracResolvent s 1 (hg_lp2.toLp g) := by
    refine (eq_fracResolvent_iff hs hs₁ zero_lt_one (hg_lp2.toLp g) ηu).mp fun v ↦ ?_
    set ηv : RealFracSobolev E s := mulBoundedLipschitz hs hs₁ hη_lip zero_le_one hη_bdd v
    have hηv_pot : Integrable (fun x : E ↦ harmonicPot E x * ηv.toLp x ^ 2) volume := by
      refine ((Lp.memLp v.toLp).integrable_sq.const_mul ((2 * R) ^ 2)).mono'
        ((continuous_norm.pow 2).aestronglyMeasurable.mul
          ((Lp.aestronglyMeasurable ηv.toLp).pow 2)) ?_
      filter_upwards [mulBoundedLipschitz_toLp_ae hs hs₁ hη_lip zero_le_one hη_bdd v] with x hx
      simp only [harmonicPot_apply]
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)), hx]
      by_cases hx_out : 2 * R < ‖x‖
      · rw [hη_zero x hx_out, zero_mul, zero_pow two_ne_zero, mul_zero]; positivity
      · have hx_le : ‖x‖ ≤ 2 * R := not_lt.mp hx_out
        have hη_sq : (η x * v.toLp x) ^ 2 ≤ v.toLp x ^ 2 := by
          rw [mul_pow]
          have h1 : η x ^ 2 ≤ 1 := by
            rw [← sq_abs (η x)]
            exact (pow_le_pow_left₀ (abs_nonneg _) (hη_bdd x) 2).trans_eq (by norm_num)
          exact (mul_le_mul_of_nonneg_right h1 (sq_nonneg _)).trans_eq (one_mul _)
        exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hx_le 2) hη_sq
          (sq_nonneg _) (by positivity)
    let ηvH : HarmonicFracSobolev E hs := ⟨ηv, hηv_pot⟩
    have hcomm_id : ηu.fracDirichletForm v - u.toFracSobolev.fracDirichletForm ηv =
        ∫ x : E, hcomm x * v.toLp x := by
      rw [fracDirichletForm_eq_cosineGagliardoConst_mul_integral hs hs₁ ηu v,
        fracDirichletForm_eq_cosineGagliardoConst_mul_integral hs hs₁ u.toFracSobolev ηv,
        ← mul_sub, ← integral_sub (integrable_gagliardo_mul hs hs₁ ηu v)
          (integrable_gagliardo_mul hs hs₁ u.toFracSobolev ηv)]
      have hcomm_prod_int : Integrable
          (fun p : E × E ↦ ker p.1 p.2 * u.toFracSobolev.toLp p.2 * v.toLp p.1)
          (volume.prod volume) := by
        have hmeas_c : AEStronglyMeasurable
            (fun p : E × E ↦ ker p.1 p.2 * u.toFracSobolev.toLp p.2 * v.toLp p.1)
            (volume.prod volume) :=
          (hker_meas.aestronglyMeasurable.mul
            (Lp.aestronglyMeasurable u.toFracSobolev.toLp).comp_snd).mul
            (Lp.aestronglyMeasurable v.toLp).comp_fst
        have hv_prod : Integrable (fun p : E × E ↦ |ker p.1 p.2| * v.toLp p.1 ^ 2)
            (volume.prod volume) := by
          refine (hprod_ker_sq v.toLp).swap.congr (.of_forall fun p ↦ ?_)
          dsimp only [Function.comp_apply, Prod.fst_swap, Prod.snd_swap]
          rw [hker_abs_symm]
        refine (((hprod_ker_sq u.toFracSobolev.toLp).add hv_prod).div_const 2).mono' hmeas_c
          (.of_forall fun p ↦ ?_)
        rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, mul_assoc]
        have hab : |u.toFracSobolev.toLp p.2| * |v.toLp p.1| ≤
            (u.toFracSobolev.toLp p.2 ^ 2 + v.toLp p.1 ^ 2) / 2 := by
          nlinarith [sq_nonneg (|u.toFracSobolev.toLp p.2| - |v.toLp p.1|),
            sq_abs (u.toFracSobolev.toLp p.2), sq_abs (v.toLp p.1)]
        calc |ker p.1 p.2| * (|u.toFracSobolev.toLp p.2| * |v.toLp p.1|)
            ≤ |ker p.1 p.2| * ((u.toFracSobolev.toLp p.2 ^ 2 + v.toLp p.1 ^ 2) / 2) :=
              mul_le_mul_of_nonneg_left hab (abs_nonneg _)
          _ = (|ker p.1 p.2| * u.toFracSobolev.toLp p.2 ^ 2 +
                |ker p.1 p.2| * v.toLp p.1 ^ 2) / 2 := by ring
      have hcomm_swap_int : Integrable
          (fun p : E × E ↦ ker p.1 p.2 * u.toFracSobolev.toLp p.1 * v.toLp p.2)
          (volume.prod volume) := by
        refine hcomm_prod_int.swap.neg.congr (.of_forall fun p ↦ ?_)
        dsimp only [Function.comp_apply, Pi.neg_apply, Prod.fst_swap, Prod.snd_swap]
        rw [hker_anti]; ring
      have hsub_ae : (fun p : E × E ↦
            (ηu.toLp p.1 - ηu.toLp p.2) * (v.toLp p.1 - v.toLp p.2) / ‖p.1 - p.2‖ ^ α -
            (u.toFracSobolev.toLp p.1 - u.toFracSobolev.toLp p.2) * (ηv.toLp p.1 - ηv.toLp p.2) /
              ‖p.1 - p.2‖ ^ α) =ᵐ[volume.prod volume]
          fun p : E × E ↦
            ker p.1 p.2 * u.toFracSobolev.toLp p.2 * v.toLp p.1 -
            ker p.1 p.2 * u.toFracSobolev.toLp p.1 * v.toLp p.2 := by
        have hηu_ae := mulBoundedLipschitz_toLp_ae hs hs₁ hη_lip zero_le_one hη_bdd u.toFracSobolev
        have hηv_ae := mulBoundedLipschitz_toLp_ae hs hs₁ hη_lip zero_le_one hη_bdd v
        filter_upwards [Measure.quasiMeasurePreserving_fst.ae hηu_ae,
          Measure.quasiMeasurePreserving_snd.ae hηu_ae,
          Measure.quasiMeasurePreserving_fst.ae hηv_ae,
          Measure.quasiMeasurePreserving_snd.ae hηv_ae] with p hu1 hu2 hv1 hv2
        simp only [ηu, ηv, hu1, hu2, hv1, hv2, ker]; ring
      have hswap_eq : (∫ p : E × E, ker p.1 p.2 * u.toFracSobolev.toLp p.1 * v.toLp p.2
            ∂(volume.prod volume)) =
          -(∫ p : E × E, ker p.1 p.2 * u.toFracSobolev.toLp p.2 * v.toLp p.1
            ∂(volume.prod volume)) := by
        rw [← integral_prod_swap, ← integral_neg]
        refine integral_congr_ae (.of_forall fun p ↦ ?_)
        dsimp only [Prod.fst_swap, Prod.snd_swap]
        rw [hker_anti]; ring
      rw [integral_congr_ae hsub_ae, integral_sub hcomm_prod_int hcomm_swap_int, hswap_eq,
        sub_neg_eq_add, ← two_mul, ← mul_assoc, div_mul_cancel₀ _ two_ne_zero,
        integral_prod _ hcomm_prod_int, ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      dsimp only [hcomm]
      rw [integral_mul_const, mul_assoc]
    have htest := hu ηvH
    have hpot_int : Integrable (fun x : E ↦ ‖x‖ ^ 2 * u.toFracSobolev.toLp x * ηv.toLp x) volume :=
      integrable_harmonicPot_mul u ηvH
    have hl2_int : Integrable (fun x : E ↦ u.toFracSobolev.toLp x * ηv.toLp x) volume :=
      integrable_mul_lp u.toFracSobolev.toLp ηv.toLp
    have hnl_int : Integrable (fun x : E ↦
        |u.toFracSobolev.toLp x| ^ (q - 2) * u.toFracSobolev.toLp x * ηv.toLp x) volume :=
      integrable_rpow_mul_of_ae_le hq2.le hu_bd
    have hηu_inner : ⟪ηu.toLp, v.toLp⟫_ℝ = ∫ x : E, u.toFracSobolev.toLp x * ηv.toLp x := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [mulBoundedLipschitz_toLp_ae hs hs₁ hη_lip zero_le_one hη_bdd u.toFracSobolev,
        mulBoundedLipschitz_toLp_ae hs hs₁ hη_lip zero_le_one hη_bdd v] with x hu1 hv1
      rw [hu1, hv1]; simp only [RCLike.inner_apply, conj_trivial]; ring
    have hg1v_eq : u.toFracSobolev.fracDirichletForm ηv + 1 * ⟪ηu.toLp, v.toLp⟫_ℝ =
        ∫ x : E, g₁ x * v.toLp x := by
      have hinner_u : ⟪u.toFracSobolev.toLp, ηv.toLp⟫_ℝ =
          ∫ x : E, u.toFracSobolev.toLp x * ηv.toLp x := by
        rw [L2.inner_def]
        exact integral_congr_ae (.of_forall fun x ↦ by
          simp only [RCLike.inner_apply, conj_trivial]; ring)
      rw [harmonicSchrodingerForm_eq] at htest; dsimp only [ηvH] at htest
      have h1 : u.toFracSobolev.fracDirichletForm ηv + 1 * ⟪ηu.toLp, v.toLp⟫_ℝ =
          (1 + lam) * (∫ x : E, u.toFracSobolev.toLp x * ηv.toLp x) -
            (∫ x : E, ‖x‖ ^ 2 * u.toFracSobolev.toLp x * ηv.toLp x) +
            ∫ x : E, |u.toFracSobolev.toLp x| ^ (q - 2) * u.toFracSobolev.toLp x * ηv.toLp x := by
        rw [hinner_u] at htest; linarith [hηu_inner]
      have h12 : Integrable (fun x : E ↦
          (1 + lam) * (u.toFracSobolev.toLp x * ηv.toLp x) -
            ‖x‖ ^ 2 * u.toFracSobolev.toLp x * ηv.toLp x) volume :=
        (hl2_int.const_mul (1 + lam)).sub hpot_int
      rw [h1, ← integral_const_mul, ← integral_sub (hl2_int.const_mul (1 + lam)) hpot_int,
        ← integral_add h12 hnl_int]
      refine integral_congr_ae ?_
      filter_upwards [mulBoundedLipschitz_toLp_ae hs hs₁ hη_lip zero_le_one hη_bdd v] with x hv1
      rw [hv1]; dsimp only [g₁]; ring
    have hg1v_int : Integrable (fun x : E ↦ g₁ x * v.toLp x) volume :=
      memLp_one_iff_integrable.mp ((ContinuousLinearMap.mul ℝ ℝ).memLp_of_bilin 1 hg₁_lp2
        (Lp.memLp v.toLp))
    have hhcommv_int : Integrable (fun x : E ↦ hcomm x * v.toLp x) volume :=
      memLp_one_iff_integrable.mp ((ContinuousLinearMap.mul ℝ ℝ).memLp_of_bilin 1 hhcomm_lp2
        (Lp.memLp v.toLp))
    have hrhs_eq : ⟪hg_lp2.toLp g, v.toLp⟫_ℝ =
        (∫ x : E, g₁ x * v.toLp x) + ∫ x : E, hcomm x * v.toLp x := by
      rw [L2.inner_def, ← integral_add hg1v_int hhcommv_int]
      refine integral_congr_ae ?_
      filter_upwards [hg_lp2.coeFn_toLp] with x hx
      rw [hx]; simp only [RCLike.inner_apply, conj_trivial]; dsimp only [g]; ring
    linarith [hcomm_id, hg1v_eq, hrhs_eq]
  refine ⟨fracResolventConv s 1 g,
    continuous_fracResolventConv_of_memLp_top hs hs₁ zero_lt_one hg_top, ?_⟩
  have hconv_ae : (ηu.toLp : E → ℝ) =ᵐ[volume] fracResolventConv s 1 g := by
    rw [hηu_eq]
    exact fracResolvent_toLp_ae_of_ae hs hs₁ zero_lt_one (hg_lp2.toLp g) hg_lp2.coeFn_toLp
  rw [Filter.EventuallyEq, ae_restrict_iff' isOpen_ball.measurableSet]
  filter_upwards [hconv_ae,
    mulBoundedLipschitz_toLp_ae hs hs₁ hη_lip zero_le_one hη_bdd u.toFracSobolev] with x h1 h2 hx
  rw [← h1, h2, hη_one x hx, one_mul]

end LowOrderRegularity

/-! ### 5. Main Theorem -/

section MainTheorem

/-- **Continuous representative for harmonic-potential fractional Schrödinger equations.**
For a nontrivial finite-dimensional real inner product space `E`, order `0 < s ≤ 1`, and
Sobolev-subcritical exponent `2 < q < 2^*_s`, every weak solution `u : HarmonicFracSobolev E hs`
of `(-Δ)^s u + ‖x‖² u - λ u = |u|^{q - 2} u` admits a globally continuous representative on `E`. -/
theorem exists_continuous_rep_of_isHarmonicWeakSolution [Nontrivial E] {s q lam : ℝ} {hs : 0 < s}
    (hs₁ : s ≤ 1) (hq : IsHarmonicSobolevSubcritical E s q) {u : HarmonicFracSobolev E hs}
    (hu : IsHarmonicWeakSolution q lam u) :
    ∃ f : E → ℝ, Continuous f ∧ (u.toFracSobolev.toLp : E → ℝ) =ᵐ[volume] f := by
  rcases eq_or_lt_of_le hs₁ with rfl | hs_lt
  · exact exists_continuous_rep_of_isHarmonicWeakSolution_one hq hu
  · by_cases hN2s : 2 ≤ (Module.finrank ℝ E : ℝ) + 2 * s
    · exact exists_continuous_rep_of_isHarmonicWeakSolution_decay hs_lt hN2s hq hu
    · have hN_ge1 : (1 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := by
        exact_mod_cast Module.finrank_pos (R := ℝ) (M := E)
      have hs_half : 2 * s < 1 := by linarith
      exact exists_continuous_rep_of_isHarmonicWeakSolution_lowOrder hs_half hq hu

end MainTheorem

end PaperLib.RealFracSobolev
