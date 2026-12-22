module

public import PaperLib.Analysis.PDE.ScalarLaxOleinik.LaxOleinikEntropy

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive

/-!
# General Strictly Convex $C^2$ Lax–Oleinik Solutions and $L^1_{\mathrm{loc}}$ Trace Continuity

Extends the one-dimensional Kružkov entropy inequality from uniformly strictly convex fluxes to
**arbitrary** strictly convex $C^2$ fluxes $f : \mathbb{R} \to \mathbb{R}$ (allowing degenerate
points where $f''(u) = 0$, such as $f(u) = |u|^{q+1}/(q + 1)$ for $q \in (1, 2)$) via the
quadratic perturbation $f_m(u) = f(u) + (m + 1)^{-1} u^2$, and constructs the canonical global
Lax–Oleinik solution `TauCeti.PDE.laxOleinikCanonicalSol` in
$C([0, \infty); L^1_{\mathrm{loc}}(\mathbb{R})) \cap L^\infty$.

## Main declarations

* `TauCeti.PDE.laxOleinikSol_kruzkov_entropy_ineq`: 1D Kružkov entropy inequality for any
  superlinear strictly convex $C^2$ flux $f$.
* `TauCeti.PDE.laxOleinikCanonicalSol`: canonical global Lax–Oleinik solution using
  `modifiedSuperlinearFlux f (max M 0 + 1)`.
* `TauCeti.PDE.lipschitzWith_primitive_of_ae_abs_le`: $M$-Lipschitz primitive for $L^\infty$ data.
* `TauCeti.PDE.abs_laxOleinikCanonicalSol_le`: sharp $L^\infty$ bound on $(0, \infty) \times
  \mathbb{R}$.
* `TauCeti.PDE.tendsto_l1_laxOleinikCanonicalSol`: $C([0, \infty); L^1_{\mathrm{loc}}(\mathbb{R}))$
  trace continuity at every $t_0 \ge 0$ (including $t_0 = 0$ via the Lebesgue differentiation
  theorem and strict Fenchel–Young duality).
-/

@[expose] public section

noncomputable section

namespace TauCeti.PDE

open Set Filter Topology MeasureTheory
open scoped ContDiff NNReal ENNReal

/-! ### Section 1: General Strictly Convex $C^2$ Flux Kružkov Entropy Inequality -/

section GeneralFluxEntropy

/-- **1D Kružkov entropy inequality for any superlinear strictly convex $C^2$ flux** (allowing
degenerate points where $f''(u) = 0$): proved by passing $m \to \infty$ in the uniformly strictly
convex perturbations $f_m(u) = f(u) + (m + 1)^{-1} u^2$. -/
theorem laxOleinikSol_kruzkov_entropy_ineq {f U₀ : ℝ → ℝ} {M : NNReal}
    (hf : ContDiff ℝ 2 f) (hfc : StrictConvexOn ℝ univ f)
    (hTop : Tendsto (deriv f) atTop atTop) (hBot : Tendsto (deriv f) atBot atBot)
    (hU₀ : LipschitzWith M U₀) (k : ℝ) {φ : ℝ × ℝ → ℝ}
    (hφ : IsNonnegSmoothCompactTestOn (Ioi (0 : ℝ) ×ˢ univ) φ) :
    0 ≤ ∫ p in Ioi (0 : ℝ) ×ˢ univ,
      (|laxOleinikSol (scalarLegendre f) U₀ p.1 p.2 - k| * deriv (fun s ↦ φ (s, p.2)) p.1 +
        kruzkovFlux f k (laxOleinikSol (scalarLegendre f) U₀ p.1 p.2) *
          deriv (fun w ↦ φ (p.1, w)) p.2) := by
  let L := scalarLegendre f
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hL1 : ContDiff ℝ 1 L := contDiff_scalarLegendre hf1 hfc hTop hBot
  have hLsc : StrictConvexOn ℝ univ L := strictConvexOn_scalarLegendre hf1 hfc hTop hBot
  have hf''_nn : ∀ u, 0 ≤ deriv (deriv f) u := deriv_deriv_nonneg_of_strictConvexOn hf hfc
  obtain ⟨C, hC⟩ := exists_linear_le_scalarLegendre hf1 hfc hTop hBot ((M : ℝ) + 1)
  have hφ1 : ContDiff ℝ 1 φ := hφ.isSmoothCompactTestOn.contDiff.of_le (by simp)
  have hts_comp : IsCompact (tsupport φ) := hφ.isSmoothCompactTestOn.hasCompactSupport.isCompact
  have hts_sub : tsupport φ ⊆ Ioi (0 : ℝ) ×ˢ univ := hφ.isSmoothCompactTestOn.tsupport_subset
  by_cases hts_empty : tsupport φ = ∅
  · have hφ0 : ∀ p, φ p = 0 := fun p ↦ eq_zero_of_notMem_tsupport (by simp [hts_empty])
    have hdt0 : ∀ p : ℝ × ℝ, deriv (fun s ↦ φ (s, p.2)) p.1 = 0 := fun p ↦ by
      simp [show (fun s ↦ φ (s, p.2)) = 0 from funext fun _ ↦ hφ0 _]
    have hdx0 : ∀ p : ℝ × ℝ, deriv (fun w ↦ φ (p.1, w)) p.2 = 0 := fun p ↦ by
      simp [show (fun w ↦ φ (p.1, w)) = 0 from funext fun _ ↦ hφ0 _]
    simp [hdt0, hdx0]
  have hts_ne : (tsupport φ).Nonempty := ne_empty_iff_nonempty.mp hts_empty
  obtain ⟨p_min, hp_min, hp_min_le⟩ := hts_comp.exists_isMinOn hts_ne continuous_fst.continuousOn
  obtain ⟨p_max, hp_max, hp_max_ge⟩ := hts_comp.exists_isMaxOn hts_ne continuous_fst.continuousOn
  obtain ⟨Rφ, hRφ⟩ := hts_comp.isBounded.subset_closedBall (0 : ℝ × ℝ)
  let t₁ : ℝ := p_min.1 / 2
  let t₂ : ℝ := p_max.1 + 1
  let K : ℝ := max Rφ 0 + 1
  have ht₁ : 0 < t₁ := half_pos (hts_sub hp_min).1
  let Kbox : Set (ℝ × ℝ) := Icc t₁ t₂ ×ˢ Icc (-K) K
  have hKbox_comp : IsCompact Kbox := isCompact_Icc.prod isCompact_Icc
  have hφ_sub : tsupport φ ⊆ Kbox := fun p hp ↦ by
    have h1 : p_min.1 ≤ p.1 := hp_min_le hp
    have h2 : p.1 ≤ p_max.1 := hp_max_ge hp
    have h3 : |p.2| ≤ Rφ := by
      have hm := hRφ hp
      rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs,
        Real.norm_eq_abs] at hm
      exact (le_max_right _ _).trans hm
    have hpos : 0 < p_min.1 := (hts_sub hp_min).1
    exact ⟨⟨by dsimp only [t₁]; linarith, by dsimp only [t₂]; linarith⟩,
      ⟨by dsimp only [K]; linarith [(abs_le.mp h3).1, le_max_left Rφ 0],
       by dsimp only [K]; linarith [(abs_le.mp h3).2, le_max_left Rφ 0]⟩⟩
  let εseq : ℕ → ℝ := fun m ↦ ((m : ℝ) + 1)⁻¹
  have hε_pos : ∀ m, 0 < εseq m := fun m ↦ by dsimp only [εseq]; positivity
  have hε_le1 : ∀ m, εseq m ≤ 1 := fun m ↦ by
    dsimp only [εseq]; exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) m])
  have hε_zero : Tendsto εseq atTop (𝓝 0) := tendsto_inv_atTop_zero.comp
    (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
  let fm : ℕ → ℝ → ℝ := fun m u ↦ f u + εseq m * u ^ 2
  have hfm_cd : ∀ m, ContDiff ℝ 2 (fm m) := fun m ↦
    hf.add (contDiff_const.mul (contDiff_id.pow 2))
  have hfm_d1 : ∀ m u, deriv (fm m) u = deriv f u + 2 * εseq m * u := fun m u ↦ by
    have h1 := (hf1.differentiable one_ne_zero u).hasDerivAt
    have h2 : HasDerivAt (fun v : ℝ ↦ εseq m * v ^ 2) (εseq m * (2 * u ^ 1)) u :=
      ((hasDerivAt_pow 2 u).const_mul (εseq m))
    have h3 : HasDerivAt (fm m) (deriv f u + εseq m * (2 * u ^ 1)) u := h1.add h2
    rw [h3.deriv]; ring
  have hfm_d2 : ∀ m u, 0 < deriv (deriv (fm m)) u := fun m u ↦ by
    have hf'1 : ContDiff ℝ 1 (deriv f) := by
      have h := (contDiff_succ_iff_deriv (n := 1)).mp
        (by simpa [show (2 : WithTop ℕ∞) = ((1 : ℕ) : WithTop ℕ∞) + 1 by norm_num] using hf)
      simpa using h.2.2
    have heq : deriv (fm m) = fun v ↦ deriv f v + 2 * εseq m * v := funext (hfm_d1 m)
    rw [heq]
    have h1 := (hf'1.differentiable one_ne_zero u).hasDerivAt
    have h2 : HasDerivAt (fun v : ℝ ↦ 2 * εseq m * v) (2 * εseq m * 1) u :=
      (hasDerivAt_id u).const_mul (2 * εseq m)
    have h3 : HasDerivAt (fun v : ℝ ↦ deriv f v + 2 * εseq m * v)
        (deriv (deriv f) u + 2 * εseq m * 1) u := h1.add h2
    rw [h3.deriv]
    linarith [hf''_nn u, hε_pos m]
  have hfm_sc : ∀ m, StrictConvexOn ℝ univ (fm m) := fun m ↦
    (strictMono_of_deriv_pos (hfm_d2 m)).strictConvexOn_univ_of_deriv (hfm_cd m).continuous
  have hfm_Top : ∀ m, Tendsto (deriv (fm m)) atTop atTop := fun m ↦ by
    rw [show deriv (fm m) = fun v ↦ deriv f v + 2 * εseq m * v from funext (hfm_d1 m)]
    rw [Filter.tendsto_atTop]
    intro b
    obtain ⟨A, hA⟩ := Filter.eventually_atTop.mp (hTop.eventually_ge_atTop b)
    exact Filter.eventually_atTop.mpr ⟨max A 0, fun v hv ↦ by
      have hv0 : 0 ≤ v := (le_max_right A 0).trans hv
      have hvA : A ≤ v := (le_max_left A 0).trans hv
      nlinarith [hA v hvA, hε_pos m]⟩
  have hfm_Bot : ∀ m, Tendsto (deriv (fm m)) atBot atBot := fun m ↦ by
    rw [show deriv (fm m) = fun v ↦ deriv f v + 2 * εseq m * v from funext (hfm_d1 m)]
    rw [Filter.tendsto_atBot]
    intro b
    obtain ⟨A, hA⟩ := Filter.eventually_atBot.mp (hBot.eventually_le_atBot b)
    exact Filter.eventually_atBot.mpr ⟨min A 0, fun v hv ↦ by
      have hv0 : v ≤ 0 := hv.trans (min_le_right A 0)
      have hvA : v ≤ A := hv.trans (min_le_left A 0)
      nlinarith [hA v hvA, hε_pos m]⟩
  let Lm : ℕ → ℝ → ℝ := fun m ↦ scalarLegendre (fm m)
  have hLm1 : ∀ m, ContDiff ℝ 1 (Lm m) := fun m ↦
    contDiff_scalarLegendre ((hfm_cd m).of_le (by norm_num)) (hfm_sc m) (hfm_Top m) (hfm_Bot m)
  have hLm_le : ∀ m v, Lm m v ≤ L v := fun m v ↦ by
    set u := scalarFluxDerivInv (fm m) v
    have h1 : Lm m v = v * u - fm m u := scalarLegendre_apply (fm m) v
    have h2 : u * v - f u ≤ L v := mul_sub_le_scalarLegendre hf1 hfc hTop hBot u v
    have h3 : f u ≤ fm m u := by dsimp only [fm]; nlinarith [hε_pos m, sq_nonneg u]
    linarith
  have hL_sub_le : ∀ m v, L v - εseq m * (scalarFluxDerivInv f v) ^ 2 ≤ Lm m v := fun m v ↦ by
    set u := scalarFluxDerivInv f v
    have h1 : u * v - fm m u ≤ Lm m v :=
      mul_sub_le_scalarLegendre ((hfm_cd m).of_le (by norm_num)) (hfm_sc m)
        (hfm_Top m) (hfm_Bot m) u v
    have h2 : L v = v * u - f u := scalarLegendre_apply f v
    dsimp only [fm] at h1; linarith
  let A : ℝ := (M : ℝ) + 1
  let Cunif : ℝ := max (f A) (f (-A)) + A ^ 2
  have hLm_coerc : ∀ m v, A * |v| - Cunif ≤ Lm m v := fun m v ↦ by
    have h1 : A * |v| - max (fm m A) (fm m (-A)) ≤ Lm m v := by
      rcases le_total 0 v with hv | hv
      · rw [abs_of_nonneg hv]
        have := mul_sub_le_scalarLegendre ((hfm_cd m).of_le (by norm_num)) (hfm_sc m)
          (hfm_Top m) (hfm_Bot m) A v
        linarith [le_max_left (fm m A) (fm m (-A))]
      · rw [abs_of_nonpos hv]
        have := mul_sub_le_scalarLegendre ((hfm_cd m).of_le (by norm_num)) (hfm_sc m)
          (hfm_Top m) (hfm_Bot m) (-A) v
        linarith [le_max_right (fm m A) (fm m (-A))]
    have h2 : max (fm m A) (fm m (-A)) ≤ Cunif := by
      refine max_le ?_ ?_
      · dsimp only [fm, Cunif]
        nlinarith [le_max_left (f A) (f (-A)), hε_le1 m, sq_nonneg A]
      · dsimp only [fm, Cunif]
        rw [neg_sq A]
        nlinarith [le_max_right (f A) (f (-A)), hε_le1 m, sq_nonneg A]
    linarith
  have hineq_m : ∀ m, 0 ≤ ∫ p in Ioi (0 : ℝ) ×ˢ univ,
      (|laxOleinikSol (Lm m) U₀ p.1 p.2 - k| * deriv (fun s ↦ φ (s, p.2)) p.1 +
        kruzkovFlux (fm m) k (laxOleinikSol (Lm m) U₀ p.1 p.2) *
          deriv (fun w ↦ φ (p.1, w)) p.2) :=
    fun m ↦ laxOleinikSol_kruzkov_entropy_ineq_of_deriv2_pos (hfm_cd m) (hfm_d2 m)
      (hfm_Top m) (hfm_Bot m) hU₀ k hφ
  have hMsol_m : ∀ m, ∀ p ∈ Ioi (0 : ℝ) ×ˢ (univ : Set ℝ),
      |laxOleinikSol (Lm m) U₀ p.1 p.2| ≤ M := fun m p hp ↦
    abs_laxOleinikSol_le (hLm1 m) hU₀ (hLm_coerc m) hp.1 p.2
  have hdt_c : Continuous (fun p : ℝ × ℝ ↦ deriv (fun s ↦ φ (s, p.2)) p.1) := by
    have heq : (fun p : ℝ × ℝ ↦ deriv (fun s ↦ φ (s, p.2)) p.1) = fun p ↦ fderiv ℝ φ p (1, 0) :=
      funext (deriv_fst_eq_fderiv hφ1)
    rw [heq]; fun_prop
  have hdx_c : Continuous (fun p : ℝ × ℝ ↦ deriv (fun w ↦ φ (p.1, w)) p.2) := by
    have heq : (fun p : ℝ × ℝ ↦ deriv (fun w ↦ φ (p.1, w)) p.2) = fun p ↦ fderiv ℝ φ p (0, 1) :=
      funext (deriv_snd_eq_fderiv hφ1)
    rw [heq]; fun_prop
  obtain ⟨Mdt, hMdt⟩ := hKbox_comp.exists_bound_of_continuousOn hdt_c.continuousOn
  obtain ⟨Mdx, hMdx⟩ := hKbox_comp.exists_bound_of_continuousOn hdx_c.continuousOn
  obtain ⟨Mf, hMf⟩ := (isCompact_Icc (a := -(M : ℝ)) (b := M)).exists_bound_of_continuousOn
    hf1.continuous.continuousOn
  let Fbd : ℝ := max Mf 0 + (M : ℝ) ^ 2 + |f k| + k ^ 2
  let B : ℝ := ((M : ℝ) + |k|) * max Mdt 0 + Fbd * max Mdx 0
  have hae_uniq := ae_laxOleinikMinArg_eq_maxArg hL1.continuous hLsc hU₀ hC
  have hlim_int : Tendsto (fun m ↦ ∫ p in Ioi (0 : ℝ) ×ˢ univ,
      (|laxOleinikSol (Lm m) U₀ p.1 p.2 - k| * deriv (fun s ↦ φ (s, p.2)) p.1 +
        kruzkovFlux (fm m) k (laxOleinikSol (Lm m) U₀ p.1 p.2) *
          deriv (fun w ↦ φ (p.1, w)) p.2)) atTop
      (𝓝 (∫ p in Ioi (0 : ℝ) ×ˢ univ,
        (|laxOleinikSol L U₀ p.1 p.2 - k| * deriv (fun s ↦ φ (s, p.2)) p.1 +
          kruzkovFlux f k (laxOleinikSol L U₀ p.1 p.2) * deriv (fun w ↦ φ (p.1, w)) p.2))) := by
    refine tendsto_integral_of_dominated_convergence (Kbox.indicator fun _ ↦ B) ?_
      (((integrableOn_const (C := B) hKbox_comp.measure_lt_top.ne
        ).integrable_indicator hKbox_comp.measurableSet).integrableOn) ?_ ?_
    · intro m
      let um : ℝ × ℝ → ℝ := fun p ↦ if 0 < p.1 then laxOleinikSol (Lm m) U₀ p.1 p.2 else 0
      have hum_m : Measurable um := measurable_laxOleinikSol (hLm1 m) hU₀ (hLm_coerc m)
      have hkf_m : Continuous (kruzkovFlux (fm m) k) :=
        continuous_kruzkovFlux (hfm_cd m).continuous k
      refine (((continuous_abs.measurable.comp (hum_m.sub (measurable_const (a := k)))).mul
        hdt_c.measurable).add
        ((hkf_m.measurable.comp hum_m).mul hdx_c.measurable)).aestronglyMeasurable.congr ?_
      filter_upwards [ae_restrict_mem (isOpen_Ioi.prod isOpen_univ).measurableSet] with p hp
      have hp1 : 0 < p.1 := hp.1
      simp [um, hp1]
    · intro m
      filter_upwards [ae_restrict_mem (isOpen_Ioi.prod isOpen_univ).measurableSet] with p hp_pos
      by_cases hp : p ∈ Kbox
      · rw [indicator_of_mem hp]
        set u := laxOleinikSol (Lm m) U₀ p.1 p.2
        have hu_bd : |u| ≤ M := hMsol_m m p hp_pos
        have h1 : |u - k| ≤ (M : ℝ) + |k| := (abs_sub u k).trans (by linarith)
        have h2 : |kruzkovFlux (fm m) k u| ≤ Fbd := by
          have habs : |kruzkovFlux (fm m) k u| = |fm m u - fm m k| := by
            rw [kruzkovFlux_apply]; split_ifs <;> simp [abs_sub_comm]
          rw [habs]
          have hfu : |f u| ≤ max Mf 0 := (hMf u (abs_le.mp hu_bd)).trans (le_max_left Mf 0)
          have hu2 : |εseq m * u ^ 2| ≤ (M : ℝ) ^ 2 := by
            rw [abs_mul, abs_of_pos (hε_pos m), abs_of_nonneg (sq_nonneg u)]
            have hsq : u ^ 2 ≤ (M : ℝ) ^ 2 := by nlinarith [abs_le.mp hu_bd, abs_nonneg u]
            nlinarith [hε_le1 m, sq_nonneg u]
          have hk2 : |εseq m * k ^ 2| ≤ k ^ 2 := by
            rw [abs_mul, abs_of_pos (hε_pos m), abs_of_nonneg (sq_nonneg k)]
            nlinarith [hε_le1 m, sq_nonneg k]
          have hfm_u : |fm m u| ≤ max Mf 0 + (M : ℝ) ^ 2 :=
            (abs_add_le _ _).trans (add_le_add hfu hu2)
          have hfm_k : |fm m k| ≤ |f k| + k ^ 2 :=
            (abs_add_le _ _).trans (add_le_add le_rfl hk2)
          exact (abs_sub _ _).trans (by dsimp only [Fbd]; linarith)
        have hdt_bd : |deriv (fun s ↦ φ (s, p.2)) p.1| ≤ max Mdt 0 :=
          (hMdt p hp).trans (le_max_left Mdt 0)
        have hdx_bd : |deriv (fun w ↦ φ (p.1, w)) p.2| ≤ max Mdx 0 :=
          (hMdx p hp).trans (le_max_left Mdx 0)
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_abs]
          exact mul_le_mul h1 hdt_bd (abs_nonneg _) (by positivity)
        · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
          exact mul_le_mul h2 hdx_bd (abs_nonneg _) (by dsimp only [Fbd]; positivity)
      · rw [indicator_of_notMem hp]
        have hnot : p ∉ tsupport φ := fun hm ↦ hp (hφ_sub hm)
        have hfd0 := fderiv_eq_zero_of_notMem_tsupport hnot
        have hdt0 : deriv (fun s ↦ φ (s, p.2)) p.1 = 0 := by
          rw [deriv_fst_eq_fderiv hφ1 p, hfd0]; simp
        have hdx0 : deriv (fun w ↦ φ (p.1, w)) p.2 = 0 := by
          rw [deriv_snd_eq_fderiv hφ1 p, hfd0]; simp
        simp [hdt0, hdx0]
    · filter_upwards [hae_uniq, ae_restrict_mem (isOpen_Ioi.prod isOpen_univ).measurableSet] with
        p hp_uniq hp_pos
      have hp1 : 0 < p.1 := hp_pos.1
      set yStar := laxOleinikMinArg L U₀ p.1 p.2
      have hyStar_mem : yStar ∈ laxOleinikArgmin L U₀ p.1 p.2 :=
        laxOleinikMinArg_mem hL1.continuous hU₀ hC hp1 p.2
      let ym : ℕ → ℝ := fun m ↦ laxOleinikMinArg (Lm m) U₀ p.1 p.2
      let Rym : ℝ := |p.2| + p.1 * (max (L 0) 0 + max Cunif 0) + 1
      have hym_mem : ∀ m, ym m ∈ Icc (-Rym) Rym := fun m ↦ by
        have hrad := (laxOleinikArgmin_compact_nonempty (hLm1 m).continuous hU₀ (hLm_coerc m)
          hp1 p.2).2.2 _ (laxOleinikMinArg_mem (hLm1 m).continuous hU₀ (hLm_coerc m) hp1 p.2)
        have hLm0 : Lm m 0 + Cunif ≤ max (L 0) 0 + max Cunif 0 :=
          add_le_add ((hLm_le m 0).trans (le_max_left _ _)) (le_max_left _ _)
        have h1 : |ym m| - |p.2| ≤ |p.2 - ym m| := by
          rw [abs_sub_comm]; exact abs_sub_abs_le_abs_sub _ _
        have h2 : p.1 * (Lm m 0 + Cunif) ≤ p.1 * (max (L 0) 0 + max Cunif 0) :=
          mul_le_mul_of_nonneg_left hLm0 hp1.le
        exact abs_le.mp (by dsimp only [Rym]; linarith)
      let Vp : ℝ := (|p.2| + Rym) / p.1
      obtain ⟨Mg, hMg⟩ := (isCompact_Icc (a := -Vp) (b := Vp)).exists_bound_of_continuousOn
        (continuous_scalarFluxDerivInv hf1 hfc hTop hBot).continuousOn
      have hG_cont_y : Continuous (laxOleinikFunctional L U₀ p.1 p.2) :=
        hU₀.continuous.add (continuous_const.mul
          (hL1.continuous.comp ((continuous_const.sub continuous_id).div_const p.1)))
      have hym_lim : Tendsto ym atTop (𝓝 yStar) := by
        refine tendsto_of_mem_Icc_of_subseq_eq hym_mem fun ψ z hψ_mono hz_lim ↦ ?_
        have hGz_lim : Tendsto (fun j ↦ laxOleinikFunctional L U₀ p.1 p.2 (ym (ψ j))) atTop
            (𝓝 (laxOleinikFunctional L U₀ p.1 p.2 z)) := (hG_cont_y.tendsto z).comp hz_lim
        have hupper : ∀ j, laxOleinikFunctional L U₀ p.1 p.2 (ym (ψ j)) ≤
            laxOleinikValue L U₀ p.1 p.2 + p.1 * εseq (ψ j) * (max Mg 0) ^ 2 := fun j ↦ by
          have hopt : laxOleinikFunctional (Lm (ψ j)) U₀ p.1 p.2 (ym (ψ j)) ≤
              laxOleinikFunctional (Lm (ψ j)) U₀ p.1 p.2 yStar := by
            have h1 := laxOleinikMinArg_mem (hLm1 (ψ j)).continuous hU₀ (hLm_coerc (ψ j)) hp1 p.2
            have h2 := laxOleinikValue_le hU₀ (hLm_coerc (ψ j)) hp1 p.2 yStar
            rw [mem_laxOleinikArgmin_iff] at h1; dsimp only [ym]; linarith
          have hstar_le : laxOleinikFunctional (Lm (ψ j)) U₀ p.1 p.2 yStar ≤
              laxOleinikValue L U₀ p.1 p.2 := by
            rw [← mem_laxOleinikArgmin_iff.mp hyStar_mem, laxOleinikFunctional_apply,
              laxOleinikFunctional_apply]
            nlinarith [hLm_le (ψ j) ((p.2 - yStar) / p.1), hp1]
          have hv_mem : (p.2 - ym (ψ j)) / p.1 ∈ Icc (-Vp) Vp := by
            refine abs_le.mp ?_
            rw [abs_div, abs_of_pos hp1]
            exact div_le_div_of_nonneg_right
              ((abs_sub _ _).trans (add_le_add le_rfl (abs_le.mpr (hym_mem (ψ j))))) hp1.le
          have hg_bd : (scalarFluxDerivInv f ((p.2 - ym (ψ j)) / p.1)) ^ 2 ≤ (max Mg 0) ^ 2 := by
            have h1 := (hMg _ hv_mem).trans (le_max_left Mg 0)
            rw [Real.norm_eq_abs] at h1
            nlinarith [abs_le.mp h1, abs_nonneg (scalarFluxDerivInv f ((p.2 - ym (ψ j)) / p.1))]
          have hdiff := hL_sub_le (ψ j) ((p.2 - ym (ψ j)) / p.1)
          have hmul1 : p.1 * (L ((p.2 - ym (ψ j)) / p.1) - εseq (ψ j) * (max Mg 0) ^ 2) ≤
              p.1 * Lm (ψ j) ((p.2 - ym (ψ j)) / p.1) :=
            mul_le_mul_of_nonneg_left (by nlinarith [hε_pos (ψ j)]) hp1.le
          rw [laxOleinikFunctional_apply] at hopt ⊢
          linarith
        have hrhs_lim : Tendsto (fun j ↦ laxOleinikValue L U₀ p.1 p.2 +
            p.1 * εseq (ψ j) * (max Mg 0) ^ 2) atTop (𝓝 (laxOleinikValue L U₀ p.1 p.2)) := by
          simpa using tendsto_const_nhds.add
            ((tendsto_const_nhds.mul (hε_zero.comp hψ_mono.tendsto_atTop)).mul tendsto_const_nhds)
        have hGz_eq : laxOleinikFunctional L U₀ p.1 p.2 z = laxOleinikValue L U₀ p.1 p.2 :=
          le_antisymm (le_of_tendsto_of_tendsto hGz_lim hrhs_lim (Eventually.of_forall hupper))
            (ge_of_tendsto hGz_lim (Eventually.of_forall fun j ↦
              laxOleinikValue_le hU₀ hC hp1 p.2 (ym (ψ j))))
        have hz_mem : z ∈ laxOleinikArgmin L U₀ p.1 p.2 := hGz_eq
        have hbd_z := laxOleinikMinArg_le_of_mem hL1.continuous hU₀ hC hp1 hz_mem
        linarith [hp_uniq, hbd_z.1, hbd_z.2]
      have hu_lim : Tendsto (fun m ↦ laxOleinikSol (Lm m) U₀ p.1 p.2) atTop
          (𝓝 (laxOleinikSol L U₀ p.1 p.2)) := by
        let um : ℕ → ℝ := fun m ↦ laxOleinikSol (Lm m) U₀ p.1 p.2
        have hv_lim : Tendsto (fun m ↦ (p.2 - ym m) / p.1) atTop (𝓝 ((p.2 - yStar) / p.1)) :=
          (tendsto_const_nhds.sub hym_lim).div_const p.1
        have hfm_deriv : ∀ m, deriv f (um m) = (p.2 - ym m) / p.1 - 2 * εseq m * um m := fun m ↦ by
          have h1 := deriv_flux_laxOleinikSol ((hfm_cd m).of_le (by norm_num)) (hfm_sc m)
            (hfm_Top m) (hfm_Bot m) (U₀ := U₀) p.1 p.2
          rw [hfm_d1 m] at h1; dsimp only [um, ym]; linarith
        have hterm0 : Tendsto (fun m ↦ 2 * εseq m * um m) atTop (𝓝 0) := by
          rw [Metric.tendsto_atTop]; intro ε hε
          obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hε_zero) (ε / (2 * ((M : ℝ) + 1)))
            (by positivity)
          refine ⟨N, fun m hm ↦ ?_⟩
          have hεm : εseq m < ε / (2 * ((M : ℝ) + 1)) := by
            simpa [Real.dist_eq, abs_of_pos (hε_pos m)] using hN m hm
          rw [Real.dist_eq, sub_zero, abs_mul, abs_mul, abs_of_pos two_pos,
            abs_of_pos (hε_pos m)]
          have hum_bd : |um m| ≤ M := hMsol_m m p hp_pos
          have hlt : 2 * εseq m * ((M : ℝ) + 1) < ε := by
            have := (lt_div_iff₀ (show (0 : ℝ) < 2 * ((M : ℝ) + 1) by positivity)).mp hεm
            linarith
          nlinarith [hε_pos m]
        have hdf_lim : Tendsto (fun m ↦ deriv f (um m)) atTop (𝓝 ((p.2 - yStar) / p.1)) := by
          rw [show (fun m ↦ deriv f (um m)) = fun m ↦ (p.2 - ym m) / p.1 - 2 * εseq m * um m from
            funext hfm_deriv]
          simpa using hv_lim.sub hterm0
        have heq_u : um = fun m ↦ scalarFluxDerivInv f (deriv f (um m)) :=
          funext fun m ↦ (scalarFluxDerivInv_deriv hf1 hfc (um m)).symm
        rw [show (fun m ↦ laxOleinikSol (Lm m) U₀ p.1 p.2) = um from rfl, heq_u,
          laxOleinikSol_apply, deriv_scalarLegendre hf1 hfc hTop hBot]
        exact ((continuous_scalarFluxDerivInv hf1 hfc hTop hBot).tendsto _).comp hdf_lim
      have hkf_lim : Tendsto (fun m ↦ kruzkovFlux (fm m) k (laxOleinikSol (Lm m) U₀ p.1 p.2)) atTop
          (𝓝 (kruzkovFlux f k (laxOleinikSol L U₀ p.1 p.2))) := by
        have hdiff : ∀ m, |kruzkovFlux (fm m) k (laxOleinikSol (Lm m) U₀ p.1 p.2) -
            kruzkovFlux f k (laxOleinikSol (Lm m) U₀ p.1 p.2)| ≤
            εseq m * ((M : ℝ) ^ 2 + k ^ 2) := fun m ↦ by
          set u := laxOleinikSol (Lm m) U₀ p.1 p.2
          have hu_bd : |u| ≤ M := hMsol_m m p hp_pos
          have hu2 : u ^ 2 ≤ (M : ℝ) ^ 2 := by nlinarith [abs_le.mp hu_bd, abs_nonneg u]
          have hval : |kruzkovFlux (fm m) k u - kruzkovFlux f k u| =
              |εseq m * (u ^ 2 - k ^ 2)| := by
            rw [kruzkovFlux_apply, kruzkovFlux_apply]
            split_ifs
            · congr 1; dsimp only [fm]; ring
            · rw [show (fm m k - fm m u) - (f k - f u) = -(εseq m * (u ^ 2 - k ^ 2)) by
                dsimp only [fm]; ring, abs_neg]
          rw [hval, abs_mul, abs_of_pos (hε_pos m)]
          exact mul_le_mul_of_nonneg_left
            ((abs_sub _ _).trans (by
              rw [abs_of_nonneg (sq_nonneg u), abs_of_nonneg (sq_nonneg k)]; linarith))
            (hε_pos m).le
        have hmain := ((continuous_kruzkovFlux hf1.continuous k).tendsto _).comp hu_lim
        have herr : Tendsto (fun m ↦ kruzkovFlux (fm m) k (laxOleinikSol (Lm m) U₀ p.1 p.2) -
            kruzkovFlux f k (laxOleinikSol (Lm m) U₀ p.1 p.2)) atTop (𝓝 0) :=
          squeeze_zero_norm (fun m ↦ by simpa [Real.norm_eq_abs] using hdiff m)
            (by simpa using hε_zero.mul tendsto_const_nhds)
        simpa using herr.add hmain
      exact ((((hu_lim.sub tendsto_const_nhds).abs).mul tendsto_const_nhds).add
        (hkf_lim.mul tendsto_const_nhds))
  exact ge_of_tendsto hlim_int (Eventually.of_forall hineq_m)

end GeneralFluxEntropy

/-! ### Section 2: Canonical Global Lax–Oleinik Solution and Trace Continuity -/

section CanonicalSolution

/-- Canonical global Lax–Oleinik solution `u(t, x)` for any strictly convex $C^2$ flux `f`,
$L^\infty$ bound `M`, and initial datum `u₀`, using the superlinear flux modification
`modifiedSuperlinearFlux f (max M 0 + 1)` on `(0, ∞)` and `u₀` at `t ≤ 0`. -/
def laxOleinikCanonicalSol (f : ℝ → ℝ) (M : ℝ) (u₀ : ℝ → ℝ) (t x : ℝ) : ℝ :=
  if t ≤ 0 then u₀ x
  else laxOleinikSol (scalarLegendre (modifiedSuperlinearFlux f (max M 0 + 1)))
    (fun y ↦ ∫ s in (0 : ℝ)..y, u₀ s) t x

@[simp, grind =]
lemma laxOleinikCanonicalSol_of_nonpos {f : ℝ → ℝ} {M : ℝ} {u₀ : ℝ → ℝ} {t : ℝ} (ht : t ≤ 0)
    (x : ℝ) : laxOleinikCanonicalSol f M u₀ t x = u₀ x := by
  simp [laxOleinikCanonicalSol, ht]

@[simp, grind =]
lemma laxOleinikCanonicalSol_of_pos {f : ℝ → ℝ} {M : ℝ} {u₀ : ℝ → ℝ} {t : ℝ} (ht : 0 < t)
    (x : ℝ) :
    laxOleinikCanonicalSol f M u₀ t x =
      laxOleinikSol (scalarLegendre (modifiedSuperlinearFlux f (max M 0 + 1)))
        (fun y ↦ ∫ s in (0 : ℝ)..y, u₀ s) t x := by
  simp [laxOleinikCanonicalSol, not_le.mpr ht]

/-- If `u₀` is locally integrable and `|u₀ x| ≤ M` a.e. (`0 ≤ M`), its primitive
`U₀(y) = ∫ s in 0..y, u₀ s` is `M`-Lipschitz on `ℝ`. -/
theorem lipschitzWith_primitive_of_ae_abs_le {u₀ : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hu₀_loc : LocallyIntegrable u₀ volume) (hu₀_bd : ∀ᵐ x ∂volume, |u₀ x| ≤ M) :
    LipschitzWith ⟨M, hM⟩ (fun y : ℝ ↦ ∫ s in (0 : ℝ)..y, u₀ s) :=
  TauCeti.intervalIntegral.lipschitzWith_primitive hu₀_loc
    (hu₀_bd.mono fun _ hx ↦ by rw [Real.norm_eq_abs]; exact hx) 0

/-- Sharp $L^\infty$ bound `|laxOleinikCanonicalSol f M u₀ t x| ≤ M` for all `t > 0, x ∈ ℝ`. -/
theorem abs_laxOleinikCanonicalSol_le {f : ℝ → ℝ} {M : ℝ} {u₀ : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (hfc : StrictConvexOn ℝ univ f) (hM : 0 ≤ M)
    (hu₀_loc : LocallyIntegrable u₀ volume) (hu₀_bd : ∀ᵐ x ∂volume, |u₀ x| ≤ M)
    {t : ℝ} (ht : 0 < t) (x : ℝ) :
    |laxOleinikCanonicalSol f M u₀ t x| ≤ M := by
  rw [laxOleinikCanonicalSol_of_pos ht]
  let R : ℝ := max M 0 + 1
  have hR : 0 < R := by dsimp only [R]; positivity
  let ft := modifiedSuperlinearFlux f R
  have hft1 : ContDiff ℝ 1 ft := (contDiff_modifiedSuperlinearFlux hf hR).of_le (by norm_num)
  have hft_sc : StrictConvexOn ℝ univ ft := strictConvexOn_modifiedSuperlinearFlux hf hfc hR
  have hft_Top := tendsto_deriv_modifiedSuperlinearFlux_atTop hf hfc hR
  have hft_Bot := tendsto_deriv_modifiedSuperlinearFlux_atBot hf hfc hR
  have hL1 : ContDiff ℝ 1 (scalarLegendre ft) :=
    contDiff_scalarLegendre hft1 hft_sc hft_Top hft_Bot
  obtain ⟨C, hC⟩ := exists_linear_le_scalarLegendre hft1 hft_sc hft_Top hft_Bot ((M : ℝ) + 1)
  have hU₀ : LipschitzWith ⟨M, hM⟩ (fun y : ℝ ↦ ∫ s in (0 : ℝ)..y, u₀ s) :=
    TauCeti.intervalIntegral.lipschitzWith_primitive hu₀_loc
      (hu₀_bd.mono fun _ hx ↦ by rw [Real.norm_eq_abs]; exact hx) 0
  exact abs_laxOleinikSol_le hL1 hU₀ hC ht x

/-- Pointwise convergence `laxOleinikSol (scalarLegendre f) U₀ t x → u₀ x` as `t → 0⁺` at any
differentiability point `HasDerivAt U₀ (u₀ x) x`. -/
private lemma tendsto_laxOleinikSol_zero_of_hasDerivAt {ft U₀ : ℝ → ℝ} {M : NNReal}
    (hft1 : ContDiff ℝ 1 ft) (hft_sc : StrictConvexOn ℝ univ ft)
    (hft_Top : Tendsto (deriv ft) atTop atTop) (hft_Bot : Tendsto (deriv ft) atBot atBot)
    (hU₀ : LipschitzWith M U₀) {x a : ℝ} (hU₀_d : HasDerivAt U₀ a x) :
    Tendsto (fun t ↦ laxOleinikSol (scalarLegendre ft) U₀ t x) (𝓝[>] 0) (𝓝 a) := by
  let L := scalarLegendre ft
  have hL1 : ContDiff ℝ 1 L := contDiff_scalarLegendre hft1 hft_sc hft_Top hft_Bot
  obtain ⟨C, hC⟩ := exists_linear_le_scalarLegendre hft1 hft_sc hft_Top hft_Bot ((M : ℝ) + 1)
  have hsm_f' : StrictMono (deriv ft) := strictMono_deriv_of_strictConvexOn hft1 hft_sc
  let v₀ : ℝ := deriv ft a
  have hv_lim : Tendsto (fun t ↦ (x - laxOleinikMinArg L U₀ t x) / t) (𝓝[>] 0) (𝓝 v₀) := by
    refine tendsto_of_seq_tendsto fun t_seq ht_lim ↦ ?_
    rw [tendsto_nhdsWithin_iff] at ht_lim
    obtain ⟨N, hN⟩ := eventually_atTop.mp ht_lim.2
    let s : ℕ → ℝ := fun m ↦ t_seq (m + N)
    have hs_pos : ∀ m, 0 < s m := fun m ↦ hN (m + N) (Nat.le_add_left N m)
    have hs_lim : Tendsto s atTop (𝓝 0) :=
      ht_lim.1.comp (tendsto_atTop_mono (fun m ↦ Nat.le_add_right m N) tendsto_id)
    let v : ℕ → ℝ := fun m ↦ (x - laxOleinikMinArg L U₀ (s m) x) / s m
    have hv_mem : ∀ m, v m ∈ Icc (deriv ft (-(M : ℝ))) (deriv ft M) := fun m ↦ by
      have hub := abs_laxOleinikSol_le hL1 hU₀ hC (hs_pos m) x
      have hv_eq : v m = deriv ft (laxOleinikSol L U₀ (s m) x) :=
        (deriv_flux_laxOleinikSol hft1 hft_sc hft_Top hft_Bot (s m) x).symm
      rw [hv_eq]
      exact ⟨hsm_f'.monotone (abs_le.mp hub).1, hsm_f'.monotone (abs_le.mp hub).2⟩
    have hdiff_quot : ∀ (w : ℕ → ℝ) (wStar : ℝ) (ψ : ℕ → ℕ), StrictMono ψ →
        Tendsto w atTop (𝓝 wStar) →
        Tendsto (fun k ↦ (U₀ (x - s (ψ k) * w k) - U₀ x) / s (ψ k)) atTop (𝓝 (-wStar * a)) := by
      intro w wStar ψ hψ hw
      have hsψ_lim : Tendsto (fun k ↦ s (ψ k)) atTop (𝓝 0) := hs_lim.comp hψ.tendsto_atTop
      have hsψ_pos : ∀ k, 0 < s (ψ k) := fun k ↦ hs_pos (ψ k)
      have hy_lim : Tendsto (fun k ↦ x - s (ψ k) * w k) atTop (𝓝 x) := by
        simpa using tendsto_const_nhds.sub (hsψ_lim.mul hw)
      have ho := (hasDerivAt_iff_isLittleO.mp hU₀_d).comp_tendsto hy_lim
      rw [Asymptotics.isLittleO_iff] at ho
      rw [Metric.tendsto_atTop]
      intro ε hε
      let Bw : ℝ := |wStar| + 1
      have hBw : 0 < Bw := by positivity
      have hw_bd : ∀ᶠ k in atTop, |w k| ≤ Bw := by
        obtain ⟨K1, hK1⟩ := (Metric.tendsto_atTop.mp hw) 1 one_pos
        exact eventually_atTop.mpr ⟨K1, fun k hk ↦ by
          have := hK1 k hk; rw [Real.dist_eq] at this
          have htri := abs_sub_abs_le_abs_sub (w k) wStar
          dsimp only [Bw]; linarith⟩
      have ha_near : ∀ᶠ k in atTop, |(-w k + wStar) * a| < ε / 2 := by
        have hlim : Tendsto (fun k ↦ (-w k + wStar) * a) atTop (𝓝 0) := by
          have h1 : Tendsto (fun k ↦ (-w k + wStar) * a) atTop (𝓝 ((-wStar + wStar) * a)) :=
            (hw.neg.add (tendsto_const_nhds (x := wStar))).mul (tendsto_const_nhds (x := a))
          rwa [neg_add_cancel, zero_mul] at h1
        exact (Metric.tendsto_atTop.mp hlim (ε / 2) (half_pos hε)).elim fun K2 hK2 ↦
          eventually_atTop.mpr ⟨K2, fun k hk ↦ by simpa [Real.dist_eq] using hK2 k hk⟩
      have ho_ev := ho (show 0 < ε / (2 * Bw) by positivity)
      rw [← eventually_atTop]
      filter_upwards [hw_bd, ha_near, ho_ev] with k hwk hnear hok
      have hsp : 0 < s (ψ k) := hsψ_pos k
      have hnorm : |U₀ (x - s (ψ k) * w k) - U₀ x - (-s (ψ k) * w k) * a| ≤
          (ε / (2 * Bw)) * (s (ψ k) * |w k|) := by
        have h1 : (x - s (ψ k) * w k) - x = -s (ψ k) * w k := by ring
        have h2 : ‖-s (ψ k) * w k‖ = s (ψ k) * |w k| := by
          rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos hsp]
        simpa [Function.comp_def, h1, h2, Real.norm_eq_abs, smul_eq_mul, abs_of_pos hsp] using hok
      have hdiv : |(U₀ (x - s (ψ k) * w k) - U₀ x) / s (ψ k) - (-w k * a)| ≤
          (ε / (2 * Bw)) * |w k| := by
        have heq : (U₀ (x - s (ψ k) * w k) - U₀ x) / s (ψ k) - (-w k * a) =
            (U₀ (x - s (ψ k) * w k) - U₀ x - (-s (ψ k) * w k) * a) / s (ψ k) := by
          have hne : s (ψ k) ≠ 0 := hsp.ne'; field_simp
        rw [heq, abs_div, abs_of_pos hsp, div_le_iff₀ hsp]
        linarith
      have h1 : (ε / (2 * Bw)) * |w k| ≤ ε / 2 := by
        calc (ε / (2 * Bw)) * |w k| ≤ (ε / (2 * Bw)) * Bw :=
              mul_le_mul_of_nonneg_left hwk (by positivity)
          _ = ε / 2 := by field_simp
      rw [Real.dist_eq]
      have htri : (U₀ (x - s (ψ k) * w k) - U₀ x) / s (ψ k) - -wStar * a =
          ((U₀ (x - s (ψ k) * w k) - U₀ x) / s (ψ k) - -w k * a) + (-w k + wStar) * a := by ring
      rw [htri]
      exact (abs_add_le _ _).trans_lt (by linarith)
    have hv_s_lim : Tendsto v atTop (𝓝 v₀) := by
      refine tendsto_of_mem_Icc_of_subseq_eq hv_mem fun ψ vStar hψ hvStar ↦ ?_
      have hLHS := (hdiff_quot (v ∘ ψ) vStar ψ hψ hvStar).add
        ((hL1.continuous.tendsto vStar).comp hvStar)
      have hRHS := (hdiff_quot (fun _ ↦ v₀) v₀ ψ hψ tendsto_const_nhds).add
        (tendsto_const_nhds (x := L v₀))
      have hle_k : ∀ k, (U₀ (x - s (ψ k) * v (ψ k)) - U₀ x) / s (ψ k) + L (v (ψ k)) ≤
          (U₀ (x - s (ψ k) * v₀) - U₀ x) / s (ψ k) + L v₀ := fun k ↦ by
        have hsp : 0 < s (ψ k) := hs_pos (ψ k)
        have hy_eq : x - s (ψ k) * v (ψ k) = laxOleinikMinArg L U₀ (s (ψ k)) x := by
          dsimp only [v]; have hne : s (ψ k) ≠ 0 := hsp.ne'; field_simp; ring
        have hopt : laxOleinikFunctional L U₀ (s (ψ k)) x (laxOleinikMinArg L U₀ (s (ψ k)) x) ≤
            laxOleinikFunctional L U₀ (s (ψ k)) x (x - s (ψ k) * v₀) := by
          have h1 := laxOleinikMinArg_mem hL1.continuous hU₀ hC hsp x
          have h2 := laxOleinikValue_le hU₀ hC hsp x (x - s (ψ k) * v₀)
          rw [mem_laxOleinikArgmin_iff] at h1; linarith
        rw [laxOleinikFunctional_apply, laxOleinikFunctional_apply] at hopt
        have hfrac : (x - (x - s (ψ k) * v₀)) / s (ψ k) = v₀ := by
          have hne : s (ψ k) ≠ 0 := hsp.ne'; field_simp; ring
        rw [hfrac] at hopt
        rw [hy_eq]
        have hmul : (U₀ (laxOleinikMinArg L U₀ (s (ψ k)) x) - U₀ x) + s (ψ k) * L (v (ψ k)) ≤
            (U₀ (x - s (ψ k) * v₀) - U₀ x) + s (ψ k) * L v₀ := by
          dsimp only [v]; linarith
        have := div_le_div_of_nonneg_right hmul hsp.le
        have hne : s (ψ k) ≠ 0 := hsp.ne'
        rw [add_div, add_div, mul_div_cancel_left₀ _ hne, mul_div_cancel_left₀ _ hne] at this
        exact this
      have hineq : -vStar * a + L vStar ≤ -v₀ * a + L v₀ :=
        le_of_tendsto_of_tendsto hLHS hRHS (Eventually.of_forall hle_k)
      have hLv₀ : L v₀ = v₀ * a - ft a := by
        dsimp only [L]; rw [scalarLegendre_apply, scalarFluxDerivInv_deriv hft1 hft_sc a]
      have hfy := mul_sub_le_scalarLegendre hft1 hft_sc hft_Top hft_Bot a vStar
      have heq_fy : a * vStar - ft a = L vStar := by linarith
      have hinv : scalarFluxDerivInv ft vStar = a :=
        ((mul_sub_eq_scalarLegendre_iff hft1 hft_sc hft_Top hft_Bot a vStar).mp heq_fy).symm
      have := congrArg (deriv ft) hinv
      rwa [deriv_scalarFluxDerivInv hft1 hft_Top hft_Bot] at this
    exact (tendsto_add_atTop_iff_nat N).mp hv_s_lim
  have hcomp := ((hL1.continuous_deriv le_rfl).tendsto v₀).comp hv_lim
  have hval : deriv L v₀ = a := by
    rw [deriv_scalarLegendre hft1 hft_sc hft_Top hft_Bot, scalarFluxDerivInv_deriv hft1 hft_sc a]
  simpa [Function.comp_def, laxOleinikSol_apply, hval] using hcomp

/-- $C([0, \infty); L^1_{\mathrm{loc}}(\mathbb{R}))$ trace continuity of `laxOleinikCanonicalSol`
at every `t₀ ≥ 0` (including the initial trace `t₀ = 0`). -/
theorem tendsto_l1_laxOleinikCanonicalSol {f : ℝ → ℝ} {M : ℝ} {u₀ : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (hfc : StrictConvexOn ℝ univ f) (hM : 0 ≤ M)
    (hu₀_loc : LocallyIntegrable u₀ volume) (hu₀_bd : ∀ᵐ x ∂volume, |u₀ x| ≤ M)
    {K : Set ℝ} (hK : IsCompact K) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) :
    Tendsto (fun t ↦ eLpNorm (fun x ↦ laxOleinikCanonicalSol f M u₀ t x -
        laxOleinikCanonicalSol f M u₀ t₀ x) 1 (volume.restrict K))
      (𝓝[Ici 0] t₀) (𝓝 0) := by
  let R : ℝ := max M 0 + 1
  have hR : 0 < R := by dsimp only [R]; positivity
  let ft := modifiedSuperlinearFlux f R
  have hft1 : ContDiff ℝ 1 ft := (contDiff_modifiedSuperlinearFlux hf hR).of_le (by norm_num)
  have hft_sc : StrictConvexOn ℝ univ ft := strictConvexOn_modifiedSuperlinearFlux hf hfc hR
  have hft_Top := tendsto_deriv_modifiedSuperlinearFlux_atTop hf hfc hR
  have hft_Bot := tendsto_deriv_modifiedSuperlinearFlux_atBot hf hfc hR
  let L := scalarLegendre ft
  have hL1 : ContDiff ℝ 1 L := contDiff_scalarLegendre hft1 hft_sc hft_Top hft_Bot
  have hLsc : StrictConvexOn ℝ univ L := strictConvexOn_scalarLegendre hft1 hft_sc hft_Top hft_Bot
  let U₀ : ℝ → ℝ := fun y ↦ ∫ s in (0 : ℝ)..y, u₀ s
  have hU₀ : LipschitzWith ⟨M, hM⟩ U₀ :=
    TauCeti.intervalIntegral.lipschitzWith_primitive hu₀_loc
      (hu₀_bd.mono fun _ hx ↦ by rw [Real.norm_eq_abs]; exact hx) 0
  obtain ⟨C, hC⟩ := exists_linear_le_scalarLegendre hft1 hft_sc hft_Top hft_Bot ((M : ℝ) + 1)
  let u := laxOleinikCanonicalSol f M u₀
  have hu_aem : ∀ t ≥ 0, AEStronglyMeasurable (u t) (volume.restrict K) := fun t ht ↦ by
    rcases eq_or_lt_of_le ht with rfl | hpos
    · exact (hu₀_loc.aestronglyMeasurable.mono_measure Measure.restrict_le_self).congr
        (Eventually.of_forall fun x ↦ (laxOleinikCanonicalSol_of_nonpos le_rfl x).symm)
    · have hmono : Monotone (laxOleinikMinArg L U₀ t) :=
        monotone_laxOleinikMinArg hL1.continuous hLsc hU₀ hC hpos
      have hm : Measurable (laxOleinikSol L U₀ t) :=
        (hL1.continuous_deriv le_rfl).measurable.comp
          ((measurable_id.sub hmono.measurable).div_const t)
      exact hm.aestronglyMeasurable.congr
        (Eventually.of_forall fun x ↦ (laxOleinikCanonicalSol_of_pos hpos x).symm)
  have hu_bd_all : ∀ t ≥ 0, ∀ᵐ x ∂volume.restrict K, |u t x| ≤ M := fun t ht ↦ by
    rcases eq_or_lt_of_le ht with rfl | hpos
    · exact (ae_restrict_of_ae hu₀_bd).mono fun x hx ↦ by simpa [u] using hx
    · exact Eventually.of_forall fun x ↦
        abs_laxOleinikCanonicalSol_le hf hfc hM hu₀_loc hu₀_bd hpos x
  have hint_lim : Tendsto (fun t ↦ ∫ x in K, |u t x - u t₀ x|) (𝓝[Ici 0] t₀) (𝓝 0) := by
    suffices h : Tendsto (fun t ↦ ∫ x in K, |u t x - u t₀ x|) (𝓝[Ici 0] t₀)
        (𝓝 (∫ _ in K, (0 : ℝ))) by
      simpa using h
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ 2 * M) ?_ ?_
      (integrableOn_const hK.measure_lt_top.ne) ?_
    · exact Filter.eventually_of_mem self_mem_nhdsWithin fun t (ht : 0 ≤ t) ↦
        ((hu_aem t ht).sub (hu_aem t₀ ht₀)).norm
    · exact Filter.eventually_of_mem self_mem_nhdsWithin fun t (ht : 0 ≤ t) ↦ by
        filter_upwards [hu_bd_all t ht, hu_bd_all t₀ ht₀] with x h1 h2
        rw [Real.norm_eq_abs, abs_abs]
        exact (abs_sub _ _).trans (by linarith)
    · rcases eq_or_lt_of_le ht₀ with rfl | ht₀_pos
      · filter_upwards [ae_restrict_of_ae (LocallyIntegrable.ae_hasDerivAt_integral hu₀_loc)] with
          x hx_d
        have hpos_lim : Tendsto (fun t ↦ u t x) (𝓝[>] 0) (𝓝 (u₀ x)) := by
          have h1 := tendsto_laxOleinikSol_zero_of_hasDerivAt hft1 hft_sc hft_Top hft_Bot hU₀
            (hx_d 0)
          exact h1.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun t (ht : 0 < t) ↦
            (laxOleinikCanonicalSol_of_pos ht x).symm)
        have h0_lim : Tendsto (fun t ↦ u t x) (𝓝[{(0 : ℝ)}] 0) (𝓝 (u₀ x)) := by
          rw [nhdsWithin_singleton]
          simpa [u] using tendsto_pure_nhds (fun t ↦ u t x) 0
        have hu_lim : Tendsto (fun t ↦ u t x) (𝓝[Ici 0] 0) (𝓝 (u₀ x)) := by
          have huni : Ici (0 : ℝ) = {0} ∪ Ioi 0 := by ext t; simp [le_iff_eq_or_lt, eq_comm]
          rw [huni, nhdsWithin_union]
          exact h0_lim.sup hpos_lim
        have hsub_lim := (hu_lim.sub (tendsto_const_nhds (x := u₀ x))).abs
        simpa [u, sub_self] using hsub_lim
      · have hcnt := countable_laxOleinikMinArg_ne_maxArg hL1.continuous hLsc hU₀ hC ht₀_pos
        have hae_eq : ∀ᵐ x ∂volume, laxOleinikMinArg L U₀ t₀ x = laxOleinikMaxArg L U₀ t₀ x := by
          rw [ae_iff]; simpa [not_not] using hcnt.measure_zero volume
        filter_upwards [ae_restrict_of_ae hae_eq] with x hx_eq
        have huniq : ∀ y ∈ laxOleinikArgmin L U₀ t₀ x, y = laxOleinikMinArg L U₀ t₀ x := by
          intro y hy
          have hbd := laxOleinikMinArg_le_of_mem hL1.continuous hU₀ hC ht₀_pos hy
          linarith [hbd.1, hbd.2]
        have hy_lim : Tendsto (fun t ↦ laxOleinikMinArg L U₀ t x) (𝓝 t₀)
            (𝓝 (laxOleinikMinArg L U₀ t₀ x)) :=
          tendsto_argmin_of_unique hL1.continuous hU₀ hC ht₀_pos huniq tendsto_id
            tendsto_const_nhds
            (Filter.eventually_of_mem (Ioi_mem_nhds ht₀_pos) fun t ht ↦
              laxOleinikMinArg_mem hL1.continuous hU₀ hC ht x)
        have hu_lim : Tendsto (fun t ↦ u t x) (𝓝[Ici 0] t₀) (𝓝 (u t₀ x)) := by
          have hpos_lim : Tendsto (fun t ↦ laxOleinikSol L U₀ t x) (𝓝[Ici 0] t₀)
              (𝓝 (laxOleinikSol L U₀ t₀ x)) := by
            have h1 := ((hL1.continuous_deriv le_rfl).tendsto _).comp
              (((tendsto_const_nhds (x := x)).sub hy_lim).div tendsto_id ht₀_pos.ne')
            exact h1.mono_left nhdsWithin_le_nhds
          rw [show u t₀ x = laxOleinikSol L U₀ t₀ x from laxOleinikCanonicalSol_of_pos ht₀_pos x]
          refine hpos_lim.congr' ?_
          exact Filter.eventually_of_mem (nhdsWithin_le_nhds (Ioi_mem_nhds ht₀_pos)) fun t ht ↦
            (laxOleinikCanonicalSol_of_pos ht x).symm
        have hsub_lim := (hu_lim.sub (tendsto_const_nhds (x := u t₀ x))).abs
        simpa [sub_self] using hsub_lim
  have hconv : Tendsto (fun t ↦ ENNReal.ofReal (∫ x in K, |u t x - u t₀ x|))
      (𝓝[Ici 0] t₀) (𝓝 0) := by
    simpa [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp hint_lim
  refine hconv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 ≤ t)
  have hint_diff : Integrable (fun x ↦ u t x - u t₀ x) (volume.restrict K) := by
    refine Integrable.mono' (integrableOn_const (C := 2 * M) hK.measure_lt_top.ne)
      ((hu_aem t ht).sub (hu_aem t₀ ht₀)) ?_
    filter_upwards [hu_bd_all t ht, hu_bd_all t₀ ht₀] with x h1 h2
    rw [Real.norm_eq_abs]; exact (abs_sub _ _).trans (by linarith)
  rw [eLpNorm_one_eq_lintegral_eNorm]
  · simpa [Real.norm_eq_abs] using ofReal_integral_norm_eq_lintegral_eNorm hint_diff
  · exact (hu_aem t ht).sub (hu_aem t₀ ht₀)

end CanonicalSolution

end TauCeti.PDE
