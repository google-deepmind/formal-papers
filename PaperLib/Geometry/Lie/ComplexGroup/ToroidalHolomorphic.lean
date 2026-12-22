module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Fourier.AddCircle

/-!
# Holomorphic Constancy on Toroidal Complex Lie Groups

This file proves the Cousin--Morimoto Fourier constancy theorem for toroidal complex Lie groups
under standard Lean axioms: if `Γ₀ ≤ V₀` is a discrete additive subgroup of a finite-dimensional
complex normed space `V₀` whose `ℂ`-span is all of `V₀` and which admits no nonzero `ℤ`-valued
`ℝ`-linear functional on `span ℝ Γ₀` vanishing on `span ℝ Γ₀ ∩ I • span ℝ Γ₀`, then every
`Γ₀`-periodic entire function `f : V₀ → ℂ` is constant.

## Main declarations

* `LieGroup.torusFourierCoeff`: recursive `s`-dimensional Fourier coefficients on the unit
  `s`-torus `[0, 1]^s` with values in a complex normed space.
* `LieGroup.continuous_torusFourierCoeff`: continuity of `torusFourierCoeff` in an external
  topological parameter.
* `LieGroup.torusFourierCoeff_comp_add`: translation equivariance of `torusFourierCoeff` for
  continuous `ℤ^s`-periodic functions.
* `LieGroup.differentiable_torusFourierCoeff`: complex differentiability of `torusFourierCoeff`
  under a continuous family of Fréchet derivatives.
* `LieGroup.eq_const_of_forall_torusFourierCoeff_eq_zero`: multivariate Fourier uniqueness for
  continuous `ℤ^s`-periodic functions.
* `LieGroup.eq_const_of_differentiable_eq_on_real`: an entire function `ℂ → ℂ` that is constant
  on `ℝ` is constant on `ℂ`.
* `LieGroup.eq_const_of_holomorphic_periodic`: the Cousin--Morimoto holomorphic constancy theorem
  for toroidal groups.

## References

* Oleg Aristov, *The structure of the linearizer of a connected complex Lie group*,
  arXiv:2203.04145 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace LieGroup

open Filter MeasureTheory Topology

/-! ### Multivariate torus Fourier coefficients -/

/-- The `n`-th Fourier coefficient of a function `g : (Fin s → ℝ) → E` on the unit `s`-torus
`[0, 1]^s`, defined recursively by iterated integration against `u ↦ exp (-2πi n₀ u)`. -/
noncomputable def torusFourierCoeff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] :
    (s : ℕ) → ((Fin s → ℝ) → E) → (Fin s → ℤ) → E
  | 0, g, _ => g 0
  | s + 1, g, n =>
    ∫ u in (0 : ℝ)..1,
      Complex.exp (-2 * Real.pi * Complex.I * (n 0 : ℂ) * (u : ℂ)) •
        torusFourierCoeff s (fun t' ↦ g (Fin.cons u t')) (Fin.tail n)

@[simp]
theorem torusFourierCoeff_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (g : (Fin 0 → ℝ) → E) (n : Fin 0 → ℤ) :
    torusFourierCoeff 0 g n = g 0 := by
  rw [torusFourierCoeff]

@[simp]
theorem torusFourierCoeff_succ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {s : ℕ} (g : (Fin (s + 1) → ℝ) → E) (n : Fin (s + 1) → ℤ) :
    torusFourierCoeff (s + 1) g n =
      ∫ u in (0 : ℝ)..1,
        Complex.exp (-2 * Real.pi * Complex.I * (n 0 : ℂ) * (u : ℂ)) •
          torusFourierCoeff s (fun t' ↦ g (Fin.cons u t')) (Fin.tail n) := by
  rw [torusFourierCoeff]

private lemma continuous_finCons {s : ℕ} :
    Continuous (fun p : ℝ × (Fin s → ℝ) ↦ (Fin.cons p.1 p.2 : Fin (s + 1) → ℝ)) :=
  continuous_pi fun i ↦ Fin.cases continuous_fst
    (fun j ↦ (continuous_apply j).comp continuous_snd) i

private lemma finCons_add {s : ℕ} (u : ℝ) (t' : Fin s → ℝ) (a : Fin (s + 1) → ℝ) :
    (Fin.cons u t' : Fin (s + 1) → ℝ) + a =
      (Fin.cons (u + a 0) (t' + Fin.tail a) : Fin (s + 1) → ℝ) := by
  ext i; refine Fin.cases ?_ ?_ i <;> simp [Fin.tail]

private lemma finCons_add_single_zero {s : ℕ} (u : ℝ) (t' : Fin s → ℝ) :
    (Fin.cons (u + 1) t' : Fin (s + 1) → ℝ) =
      (Fin.cons u t' : Fin (s + 1) → ℝ) + Pi.single 0 1 := by
  ext i; refine Fin.cases ?_ ?_ i <;> simp

private lemma finCons_add_single_succ {s : ℕ} (u : ℝ) (t' : Fin s → ℝ) (j : Fin s) :
    (Fin.cons u (t' + Pi.single j 1) : Fin (s + 1) → ℝ) =
      (Fin.cons u t' : Fin (s + 1) → ℝ) + Pi.single j.succ 1 := by
  ext i; refine Fin.cases (by simp) (fun k ↦ by by_cases h : k = j <;> simp [h]) i

private lemma exp_neg_two_pi_I_mul_periodic (m : ℤ) :
    Function.Periodic
      (fun u : ℝ ↦ Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (u : ℂ))) 1 := by
  intro u; dsimp only
  have h1 : -2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * ((u + 1 : ℝ) : ℂ) =
      -2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (u : ℂ) +
        ((-m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
  rw [h1, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Continuity of `torusFourierCoeff` with respect to an external topological parameter. -/
theorem continuous_torusFourierCoeff {X E : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℂ E] :
    ∀ {s : ℕ} {F : X → (Fin s → ℝ) → E},
      Continuous (Function.uncurry F) →
      ∀ (n : Fin s → ℤ), Continuous (fun x ↦ torusFourierCoeff s (F x) n)
  | 0, _, hF, _ => by
    simp only [torusFourierCoeff_zero]
    exact hF.comp (continuous_id.prodMk continuous_const)
  | s + 1, F, hF, n => by
    simp only [torusFourierCoeff_succ]
    let G : (X × ℝ) → (Fin s → ℝ) → E := fun p t' ↦ F p.1 (Fin.cons p.2 t')
    have hmap : Continuous (fun q : (X × ℝ) × (Fin s → ℝ) ↦
        (q.1.1, (Fin.cons q.1.2 q.2 : Fin (s + 1) → ℝ))) :=
      (continuous_fst.comp continuous_fst).prodMk
        (continuous_finCons.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
    have hG : Continuous (Function.uncurry G) := hF.comp hmap
    have hinner := continuous_torusFourierCoeff hG (Fin.tail n)
    have hexp : Continuous (fun p : X × ℝ ↦
        Complex.exp (-2 * Real.pi * Complex.I * (n 0 : ℂ) * (p.2 : ℂ))) :=
      Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd))
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun x u ↦ Complex.exp (-2 * Real.pi * Complex.I * (n 0 : ℂ) * (u : ℂ)) •
        torusFourierCoeff s (G (x, u)) (Fin.tail n))
      (hexp.smul hinner) (0 : ℝ) 1

/-- Translation equivariance of `torusFourierCoeff` for continuous `ℤ^s`-periodic functions. -/
theorem torusFourierCoeff_comp_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] :
    ∀ {s : ℕ} {g : (Fin s → ℝ) → E},
      Continuous g →
      (∀ t j, g (t + Pi.single j 1) = g t) →
      ∀ (a : Fin s → ℝ) (n : Fin s → ℤ),
        torusFourierCoeff s (fun t ↦ g (t + a)) n =
          Complex.exp (2 * Real.pi * Complex.I * ∑ j : Fin s, (n j : ℂ) * (a j : ℂ)) •
            torusFourierCoeff s g n
  | 0, _, _, _, _, _ => by simp
  | s + 1, g, hg, hper, a, n => by
    simp only [torusFourierCoeff_succ]
    let e : ℝ → ℂ := fun v ↦ Complex.exp (-2 * Real.pi * Complex.I * (n 0 : ℂ) * (v : ℂ))
    let H : ℝ → E := fun v ↦
      e v • torusFourierCoeff s (fun t' ↦ g (Fin.cons v t')) (Fin.tail n)
    let c₀ : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((n 0 : ℂ) * (a 0 : ℂ)))
    let c₁ : ℂ :=
      Complex.exp (2 * Real.pi * Complex.I * ∑ j : Fin s, (n j.succ : ℂ) * (a j.succ : ℂ))
    have hstep : ∀ u : ℝ,
        e u • torusFourierCoeff s (fun t' ↦ g (Fin.cons u t' + a)) (Fin.tail n) =
        (c₀ * c₁) • H (u + a 0) := by
      intro u
      have hsc : Continuous (fun t' : Fin s → ℝ ↦ g (Fin.cons (u + a 0) t')) :=
        hg.comp (continuous_finCons.comp (continuous_const.prodMk continuous_id))
      have hsp : ∀ t' j, g (Fin.cons (u + a 0) (t' + Pi.single j 1)) =
          g (Fin.cons (u + a 0) t') := fun t' j ↦ by rw [finCons_add_single_succ, hper]
      have hrew : (fun t' : Fin s → ℝ ↦ g (Fin.cons u t' + a)) =
          (fun t' : Fin s → ℝ ↦ g (Fin.cons (u + a 0) (t' + Fin.tail a))) := by
        ext t'; rw [finCons_add]
      rw [hrew, torusFourierCoeff_comp_add hsc hsp (Fin.tail a) (Fin.tail n)]
      change e u • (c₁ • torusFourierCoeff s (fun t' ↦ g (Fin.cons (u + a 0) t')) (Fin.tail n)) =
        (c₀ * c₁) • (e (u + a 0) •
          torusFourierCoeff s (fun t' ↦ g (Fin.cons (u + a 0) t')) (Fin.tail n))
      rw [smul_smul, smul_smul]; congr 1
      dsimp only [e, c₀, c₁]
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
      congr 1; push_cast; ring
    have hH_per : Function.Periodic H 1 := by
      intro v; dsimp only [H, e]
      have hcoef : torusFourierCoeff s (fun t' ↦ g (Fin.cons (v + 1) t')) (Fin.tail n) =
          torusFourierCoeff s (fun t' ↦ g (Fin.cons v t')) (Fin.tail n) := by
        congr 1; ext t'; rw [finCons_add_single_zero, hper]
      have hexp := exp_neg_two_pi_I_mul_periodic (n 0) v
      dsimp only at hexp; rw [hexp, hcoef]
    change ∫ u in (0 : ℝ)..1,
        e u • torusFourierCoeff s (fun t' ↦ g (Fin.cons u t' + a)) (Fin.tail n) =
      Complex.exp (2 * Real.pi * Complex.I * ∑ j : Fin (s + 1), (n j : ℂ) * (a j : ℂ)) •
        ∫ u in (0 : ℝ)..1, H u
    simp_rw [hstep]
    rw [intervalIntegral.integral_smul, intervalIntegral.integral_comp_add_right H (a 0)]
    have hint : ∫ v in (0 + a 0)..(1 + a 0), H v = ∫ v in (0 : ℝ)..1, H v := by
      simpa [add_comm] using hH_per.intervalIntegral_add_eq (a 0) 0
    rw [hint]; congr 1
    dsimp only [c₀, c₁]
    rw [← Complex.exp_add, Fin.sum_univ_succ, mul_add]

private lemma exists_local_norm_bound_Icc {V F : Type*}
    [NormedAddCommGroup V] [NormedAddCommGroup F]
    {G : V → ℝ → F} (hG : Continuous (Function.uncurry G)) (z₀ : V) :
    ∃ δ > 0, ∃ M : ℝ, ∀ w ∈ Metric.ball z₀ δ, ∀ u ∈ Set.Icc (0 : ℝ) 1, ‖G w u‖ ≤ M := by
  have hnorm : Continuous (fun p : V × ℝ ↦ ‖G p.1 p.2‖) := continuous_norm.comp hG
  have hloc : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      ∃ r > 0, ∀ w ∈ Metric.ball z₀ r, ∀ v ∈ Metric.ball u r,
        ‖G w v‖ ≤ ‖G z₀ u‖ + 1 := by
    intro u _
    have hmem : {p : V × ℝ | ‖G p.1 p.2‖ < ‖G z₀ u‖ + 1} ∈ 𝓝 (z₀, u) :=
      hnorm.continuousAt.preimage_mem_nhds (Iio_mem_nhds (lt_add_one _))
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hmem
    rcases hmem with ⟨U, hU, W, hW, hUW⟩
    rcases Metric.mem_nhds_iff.mp hU with ⟨r₁, hr₁, hsub₁⟩
    rcases Metric.mem_nhds_iff.mp hW with ⟨r₂, hr₂, hsub₂⟩
    refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun w hw v hv ↦ ?_⟩
    have hp : (w, v) ∈ U ×ˢ W :=
      ⟨hsub₁ (Metric.ball_subset_ball (min_le_left _ _) hw),
        hsub₂ (Metric.ball_subset_ball (min_le_right _ _) hv)⟩
    exact le_of_lt (hUW hp)
  choose r hr_pos hr_bound using hloc
  have hcover : Set.Icc (0 : ℝ) 1 ⊆ ⋃ u : Set.Icc (0 : ℝ) 1,
    Metric.ball u.val (r u.val u.property) :=
    fun u hu ↦ Set.mem_iUnion.mpr ⟨⟨u, hu⟩, Metric.mem_ball_self (hr_pos u hu)⟩
  rcases isCompact_Icc.elim_finite_subcover
      (fun u : Set.Icc (0 : ℝ) 1 ↦ Metric.ball u.val (r u.val u.property))
      (fun _ ↦ Metric.isOpen_ball) hcover with ⟨t, ht⟩
  have ht_ne : t.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have := ht (show (0 : ℝ) ∈ Set.Icc 0 1 from ⟨le_rfl, zero_le_one⟩)
    simp [hemp] at this
  refine ⟨t.inf' ht_ne (fun u ↦ r u.val u.property),
    (Finset.lt_inf'_iff ht_ne).mpr (fun u _ ↦ hr_pos u.val u.property),
    t.sup' ht_ne (fun u ↦ ‖G z₀ u.val‖ + 1), fun w hw u hu ↦ ?_⟩
  rcases Set.mem_iUnion₂.mp (ht hu) with ⟨v, hv_mem, huv⟩
  have hwv : w ∈ Metric.ball z₀ (r v.val v.property) :=
    Metric.ball_subset_ball (Finset.inf'_le (fun x : Set.Icc (0 : ℝ) 1 ↦
      r x.val x.property) hv_mem) hw
  exact (hr_bound v.val v.property w hwv u huv).trans
    (Finset.le_sup' (fun x : Set.Icc (0 : ℝ) 1 ↦ ‖G z₀ x.val‖ + 1) hv_mem)

private lemma hasFDerivAt_torusFourierCoeff {V E : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] :
    ∀ {s : ℕ} {F : V → (Fin s → ℝ) → E} {F' : V → (Fin s → ℝ) → (V →L[ℂ] E)},
      Continuous (Function.uncurry F) →
      Continuous (Function.uncurry F') →
      (∀ z t, HasFDerivAt (fun w ↦ F w t) (F' z t) z) →
      ∀ (n : Fin s → ℤ) (z₀ : V),
        HasFDerivAt (fun w ↦ torusFourierCoeff s (F w) n) (torusFourierCoeff s (F' z₀) n) z₀
  | 0, _, _, _, _, hderiv, _, z₀ => by
    simpa only [torusFourierCoeff_zero] using hderiv z₀ 0
  | s + 1, F, F', hF, hF', hderiv, n, z₀ => by
    let e : ℝ → ℂ := fun u ↦ Complex.exp (-2 * Real.pi * Complex.I * (n 0 : ℂ) * (u : ℂ))
    let G : (V × ℝ) → (Fin s → ℝ) → E := fun p t' ↦ F p.1 (Fin.cons p.2 t')
    let G' : (V × ℝ) → (Fin s → ℝ) → (V →L[ℂ] E) := fun p t' ↦ F' p.1 (Fin.cons p.2 t')
    let H : V → ℝ → E := fun w u ↦ torusFourierCoeff s (G (w, u)) (Fin.tail n)
    let H' : V → ℝ → (V →L[ℂ] E) := fun w u ↦ torusFourierCoeff s (G' (w, u)) (Fin.tail n)
    have hmap : Continuous (fun q : (V × ℝ) × (Fin s → ℝ) ↦
        (q.1.1, (Fin.cons q.1.2 q.2 : Fin (s + 1) → ℝ))) :=
      (continuous_fst.comp continuous_fst).prodMk
        (continuous_finCons.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
    have hG_cont : Continuous (Function.uncurry G) := hF.comp hmap
    have hG'_cont : Continuous (Function.uncurry G') := hF'.comp hmap
    have hH_cont : Continuous (Function.uncurry H) :=
      continuous_torusFourierCoeff hG_cont (Fin.tail n)
    have hH'_cont : Continuous (Function.uncurry H') :=
      continuous_torusFourierCoeff hG'_cont (Fin.tail n)
    have he_cont : Continuous e :=
      Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
    have he_norm : ∀ u : ℝ, ‖e u‖ = 1 := fun u ↦ by
      have harg : -2 * (Real.pi : ℂ) * Complex.I * (n 0 : ℂ) * (u : ℂ) =
          ((-2 * Real.pi * (n 0 : ℝ) * u : ℝ) : ℂ) * Complex.I := by push_cast; ring
      dsimp only [e]; rw [harg, Complex.norm_exp_ofReal_mul_I]
    have hH_deriv : ∀ w u, HasFDerivAt (fun w' ↦ H w' u) (H' w u) w := fun w u ↦ by
      have hslice : Continuous (fun q : V × (Fin s → ℝ) ↦
          (q.1, (Fin.cons u q.2 : Fin (s + 1) → ℝ))) :=
        continuous_fst.prodMk (continuous_finCons.comp (continuous_const.prodMk continuous_snd))
      have hFu : Continuous (Function.uncurry fun w' (t' : Fin s → ℝ) ↦ F w' (Fin.cons u t')) :=
        hF.comp hslice
      have hF'u : Continuous (Function.uncurry fun w' (t' : Fin s → ℝ) ↦ F' w' (Fin.cons u t')) :=
        hF'.comp hslice
      exact hasFDerivAt_torusFourierCoeff hFu hF'u
        (fun z t' ↦ hderiv z (Fin.cons u t')) (Fin.tail n) w
    rcases exists_local_norm_bound_Icc hH'_cont z₀ with ⟨δ, hδ, M, hM⟩
    let μ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
    have hF_meas : ∀ᶠ w in 𝓝 z₀, AEStronglyMeasurable (fun u ↦ e u • H w u) μ :=
      Filter.Eventually.of_forall fun w ↦
        (he_cont.smul (hH_cont.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable
    have hF_int : Integrable (fun u ↦ e u • H z₀ u) μ := by
      have hc : Continuous (fun u ↦ e u • H z₀ u) :=
        he_cont.smul (hH_cont.comp (continuous_const.prodMk continuous_id))
      exact hc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have hF'_meas : AEStronglyMeasurable (fun u ↦ e u • H' z₀ u) μ :=
      (he_cont.smul (hH'_cont.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable
    have hbound : ∀ᵐ u ∂μ, ∀ w ∈ Metric.ball z₀ δ, ‖e u • H' w u‖ ≤ M :=
      (ae_restrict_mem measurableSet_Ioc).mono fun u hu w hw ↦ by
        rw [norm_smul, he_norm u, one_mul]; exact hM w hw u (Set.Ioc_subset_Icc_self hu)
    have hdiff : ∀ᵐ u ∂μ, ∀ w ∈ Metric.ball z₀ δ,
        HasFDerivAt (fun w' ↦ e u • H w' u) (e u • H' w u) w :=
      Filter.Eventually.of_forall fun u w _ ↦ (hH_deriv w u).const_smul (e u)
    have hmain := hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F := fun w u ↦ e u • H w u) (F' := fun w u ↦ e u • H' w u) (bound := fun _ ↦ M)
      (Metric.ball_mem_nhds z₀ hδ) hF_meas hF_int hF'_meas hbound
      (integrableOn_const (by simp)) hdiff
    have hfun_eq : (fun w ↦ ∫ u, e u • H w u ∂μ) =
        (fun w ↦ torusFourierCoeff (s + 1) (F w) n) := by
      ext w; rw [torusFourierCoeff_succ, intervalIntegral.integral_of_le zero_le_one]
    have hderiv_eq : ∫ u, e u • H' z₀ u ∂μ = torusFourierCoeff (s + 1) (F' z₀) n := by
      rw [torusFourierCoeff_succ, intervalIntegral.integral_of_le zero_le_one]
    rwa [hfun_eq, hderiv_eq] at hmain

/-- Complex differentiability of `torusFourierCoeff` in a complex Banach-space parameter under
a continuous family of Fréchet derivatives. -/
theorem differentiable_torusFourierCoeff {V E : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {s : ℕ} {F : V → (Fin s → ℝ) → E} {F' : V → (Fin s → ℝ) → (V →L[ℂ] E)}
    (hF : Continuous (Function.uncurry F))
    (hF' : Continuous (Function.uncurry F'))
    (hderiv : ∀ z t, HasFDerivAt (fun w ↦ F w t) (F' z t) z)
    (n : Fin s → ℤ) :
    Differentiable ℂ (fun z ↦ torusFourierCoeff s (F z) n) :=
  fun z ↦ (hasFDerivAt_torusFourierCoeff hF hF' hderiv n z).differentiableAt

private lemma fourier_neg_one_coe_eq_exp (m : ℤ) (u : ℝ) :
    AddCircle.fourier (T := (1 : ℝ)) (-m) (u : AddCircle (1 : ℝ)) =
      Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (u : ℂ)) := by
  rw [AddCircle.fourier_coe_apply]; congr 1; push_cast; ring

private lemma eq_zero_of_forall_integral_exp_eq_zero {h : ℝ → ℂ}
    (hh : Continuous h) (hper : Function.Periodic h 1)
    (hcoeff : ∀ m : ℤ,
      ∫ u in (0 : ℝ)..1,
        Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (u : ℂ)) * h u = 0)
    (u : ℝ) : h u = 0 := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  have h01 : h 0 = h 1 := by simpa using (hper 0).symm
  let H : C(AddCircle (1 : ℝ), ℂ) :=
    ⟨AddCircle.liftIco 1 0 h, AddCircle.liftIco_zero_continuous h01 hh.continuousOn⟩
  have hH_Icc : ∀ x ∈ Set.Icc (0 : ℝ) 1, H (x : AddCircle (1 : ℝ)) = h x := by
    intro x hx
    rcases eq_or_lt_of_le hx.2 with rfl | hlt
    · have h10 : ((1 : ℝ) : AddCircle (1 : ℝ)) = ((0 : ℝ) : AddCircle (1 : ℝ)) := by
        simp [AddCircle.coe_period]
      change AddCircle.liftIco 1 0 h ((1 : ℝ) : AddCircle (1 : ℝ)) = h 1
      rw [h10, AddCircle.liftIco_zero_coe_apply ⟨le_rfl, zero_lt_one⟩, h01]
    · exact AddCircle.liftIco_zero_coe_apply ⟨hx.1, hlt⟩
  have hH_zero : H = 0 := by
    apply (ContinuousMap.eq_zero_iff_forall_fourierCoeff_eq_zero H).mpr
    intro m
    rw [AddCircle.fourierCoeff_eq_intervalIntegral (⇑H) m 0]
    simp only [div_one, one_smul, zero_add]
    have hcongr :
        ∫ x in (0 : ℝ)..1,
          AddCircle.fourier (T := (1 : ℝ)) (-m) (x : AddCircle (1 : ℝ)) •
            H (x : AddCircle (1 : ℝ)) =
        ∫ x in (0 : ℝ)..1,
          Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (x : ℂ)) * h x :=
      intervalIntegral.integral_congr fun x hx ↦ by
        rw [Set.uIcc_of_le zero_le_one] at hx
        rw [smul_eq_mul, fourier_neg_one_coe_eq_exp, hH_Icc x hx]
    rw [hcongr, hcoeff m]
  have hfract : Int.fract u ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨Int.fract_nonneg u, le_of_lt (Int.fract_lt_one u)⟩
  have hper_u : h u = h (Int.fract u) := by
    have hu_eq : u = Int.fract u + (Int.floor u : ℝ) * 1 := by rw [mul_one, Int.fract_add_floor]
    conv_lhs => rw [hu_eq]
    simpa [mul_one] using hper.int_mul (Int.floor u) (Int.fract u)
  rw [hper_u, ← hH_Icc (Int.fract u) hfract, hH_zero]; rfl

private lemma integral_exp_neg_two_pi_I_mul_eq_zero {m : ℤ} (hm : m ≠ 0) :
    ∫ u in (0 : ℝ)..1, Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (u : ℂ)) = 0 := by
  let c : ℂ := -2 * Real.pi * Complex.I * (m : ℂ)
  have hc : c ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
      (Int.cast_ne_zero.mpr hm)
  change ∫ u in (0 : ℝ)..1, Complex.exp (c * (u : ℂ)) = 0
  rw [integral_exp_mul_complex hc]
  have hexp1 : Complex.exp c = 1 := by
    have h1 : c = ((-m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by dsimp only [c]; push_cast; ring
    rw [h1, Complex.exp_int_mul_two_pi_mul_I]
  simp [hexp1]

/-- Multivariate Fourier uniqueness: a continuous `ℤ^s`-periodic function whose non-zero
`torusFourierCoeff` values all vanish is constant and equal to its zeroth Fourier coefficient. -/
theorem eq_const_of_forall_torusFourierCoeff_eq_zero :
    ∀ {s : ℕ} {g : (Fin s → ℝ) → ℂ},
      Continuous g →
      (∀ t j, g (t + Pi.single j 1) = g t) →
      (∀ n : Fin s → ℤ, n ≠ 0 → torusFourierCoeff s g n = 0) →
      ∀ t : Fin s → ℝ, g t = torusFourierCoeff s g 0
  | 0, _, _, _, _, t => by simp [Subsingleton.elim t 0]
  | s + 1, g, hg, hper, hzero, t => by
    let S : (Fin s → ℤ) → ℝ → ℂ := fun n' u ↦
      torusFourierCoeff s (fun t' ↦ g (Fin.cons u t')) n'
    have hS_cont : ∀ n', Continuous (S n') := fun n' ↦ by
      have hG : Continuous (Function.uncurry fun (u : ℝ) (t' : Fin s → ℝ) ↦ g (Fin.cons u t')) :=
        hg.comp continuous_finCons
      exact continuous_torusFourierCoeff hG n'
    have hS_per : ∀ n', Function.Periodic (S n') 1 := fun n' u ↦ by
      dsimp only [S]; congr 1; ext t'; rw [finCons_add_single_zero, hper]
    have hnonzero_slice : ∀ n' ≠ 0, ∀ u : ℝ, S n' u = 0 := fun n' hn' u ↦ by
      apply eq_zero_of_forall_integral_exp_eq_zero (hS_cont n') (hS_per n')
      intro m
      have hne : (Fin.cons m n' : Fin (s + 1) → ℤ) ≠ 0 := fun h0 ↦ hn' <| by
        have htail := congrArg Fin.tail h0
        have htail0 : Fin.tail (0 : Fin (s + 1) → ℤ) = 0 := rfl
        rwa [Fin.tail_cons, htail0] at htail
      simpa [S, torusFourierCoeff_succ] using hzero (Fin.cons m n' : Fin (s + 1) → ℤ) hne
    have hzero_slice : ∀ u : ℝ, S 0 u = torusFourierCoeff (s + 1) g 0 := fun u ↦ by
      let c : ℂ := torusFourierCoeff (s + 1) g 0
      suffices h : S 0 u - c = 0 from sub_eq_zero.mp h
      apply eq_zero_of_forall_integral_exp_eq_zero ((hS_cont 0).sub continuous_const)
        (fun v ↦ by change S 0 (v + 1) - c = S 0 v - c; rw [hS_per 0 v])
      intro m
      let em : ℝ → ℂ := fun v ↦ Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (v : ℂ))
      have hem : Continuous em :=
        Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
      have hint1 : IntervalIntegrable (fun v ↦ em v * S 0 v) volume 0 1 :=
        (hem.mul (hS_cont 0)).intervalIntegrable 0 1
      have hint2 : IntervalIntegrable (fun v ↦ em v * c) volume 0 1 :=
        (hem.mul continuous_const).intervalIntegrable 0 1
      have hsub : ∫ v in (0 : ℝ)..1, em v * (S 0 v - c) =
          (∫ v in (0 : ℝ)..1, em v * S 0 v) - (∫ v in (0 : ℝ)..1, em v) * c := by
        simp_rw [mul_sub]
        rw [intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_mul_const]
      change ∫ v in (0 : ℝ)..1, em v * (S 0 v - c) = 0
      rw [hsub]
      by_cases hm : m = 0
      · subst hm
        have htail0 : Fin.tail (0 : Fin (s + 1) → ℤ) = 0 := rfl
        have hc_eq : c = ∫ v in (0 : ℝ)..1, S 0 v := by
          dsimp only [c, S]; simp [torusFourierCoeff_succ, htail0]
        simp [em, hc_eq]
      · have hne : (Fin.cons m (0 : Fin s → ℤ) : Fin (s + 1) → ℤ) ≠ 0 := fun h0 ↦ by
          have := congrFun h0 0; simp [hm] at this
        have hfirst : ∫ v in (0 : ℝ)..1, em v * S 0 v = 0 := by
          simpa [em, S, torusFourierCoeff_succ] using
            hzero (Fin.cons m (0 : Fin s → ℤ) : Fin (s + 1) → ℤ) hne
        rw [hfirst, integral_exp_neg_two_pi_I_mul_eq_zero hm]; ring
    have hgc : Continuous (fun t' : Fin s → ℝ ↦ g (Fin.cons (t 0) t')) :=
      hg.comp (continuous_finCons.comp (continuous_const.prodMk continuous_id))
    have hrec := eq_const_of_forall_torusFourierCoeff_eq_zero hgc
      (fun t' j ↦ by rw [finCons_add_single_succ, hper])
      (fun n' hn' ↦ hnonzero_slice n' hn' (t 0)) (Fin.tail t)
    rw [Fin.cons_self_tail] at hrec
    exact hrec.trans (hzero_slice (t 0))

/-! ### Entire function constant along the real axis -/

/-- An entire function `h : ℂ → ℂ` that is constant on `ℝ` is constant on all of `ℂ`. -/
theorem eq_const_of_differentiable_eq_on_real {h : ℂ → ℂ}
    (hh : Differentiable ℂ h) (hreal : ∀ t : ℝ, h (t : ℂ) = h 0) (z : ℂ) :
    h z = h 0 := by
  have hana : AnalyticOnNhd ℂ h Set.univ := hh.differentiableOn.analyticOnNhd isOpen_univ
  let u : ℕ → ℂ := fun n ↦ (((1 : ℝ) / ((n : ℝ) + 1) : ℝ) : ℂ)
  have hu_tendsto : Tendsto u atTop (𝓝 (0 : ℂ)) := by
    rw [← Complex.ofReal_zero]
    exact (Complex.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
  have hu_within : Tendsto u atTop (𝓝[≠] (0 : ℂ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u hu_tendsto
      (Filter.Eventually.of_forall fun n ↦ Complex.ofReal_ne_zero.mpr (by positivity))
  have hfreq : ∃ᶠ w in 𝓝[≠] (0 : ℂ), h w = h 0 :=
    hu_within.frequently (Filter.Eventually.of_forall fun n ↦ hreal _).frequently
  exact hana.eqOn_of_preconnected_of_frequently_eq analyticOnNhd_const isPreconnected_univ
    (Set.mem_univ 0) hfreq (Set.mem_univ z)

/-! ### Cousin--Morimoto holomorphic constancy on toroidal groups -/

private lemma hasDerivAt_exp_linear_mul (a c : ℂ) :
    HasDerivAt (fun t : ℝ ↦ Complex.exp (a * (t : ℂ)) * c) (a * c) 0 := by
  have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) (1 : ℂ) 0 :=
    (hasDerivAt_id (0 : ℂ)).comp_ofReal
  have h2 : HasDerivAt (fun t : ℝ ↦ a * (t : ℂ)) a 0 := by simpa using h1.const_mul a
  have h3 : HasDerivAt (fun t : ℝ ↦ Complex.exp (a * (t : ℂ))) a 0 := by simpa using h2.cexp
  simpa using h3.mul_const c

private lemma vanishing_real_functional_of_holomorphic_eigenfun {V₀ : Type*}
    [NormedAddCommGroup V₀] [NormedSpace ℂ V₀]
    (Vℝ : Submodule ℝ V₀) (ψR : Vℝ →ₗ[ℝ] ℝ) {g : V₀ → ℂ}
    (hg : Differentiable ℂ g) {z₀ : V₀} (hz₀ : g z₀ ≠ 0)
    (heig : ∀ (v : Vℝ) (t : ℝ),
      g (z₀ + t • v.val) = Complex.exp (2 * Real.pi * Complex.I * (ψR v : ℂ) * (t : ℂ)) * g z₀)
    (w : V₀) (hw : w ∈ Vℝ) (hiw : Complex.I • w ∈ Vℝ) :
    ψR ⟨w, hw⟩ = 0 := by
  let h : ℂ → ℂ := fun ζ ↦ g (z₀ + ζ • w)
  have hh0 : HasDerivAt h (deriv h 0) 0 :=
    ((hg.comp ((differentiable_id.smul_const w).const_add z₀)) 0).hasDerivAt
  have hreal1 : (fun t : ℝ ↦ h (t : ℂ)) =
      (fun t : ℝ ↦
        Complex.exp (2 * Real.pi * Complex.I * (ψR ⟨w, hw⟩ : ℂ) * (t : ℂ)) * g z₀) := by
    ext t; dsimp only [h]; rw [Complex.coe_smul]; exact heig ⟨w, hw⟩ t
  have hd1 : deriv h 0 = 2 * Real.pi * Complex.I * (ψR ⟨w, hw⟩ : ℂ) * g z₀ := by
    have hA : HasDerivAt (fun t : ℝ ↦ h (t : ℂ)) (deriv h 0) 0 := hh0.comp_ofReal
    rw [hreal1] at hA; exact hA.unique (hasDerivAt_exp_linear_mul _ _)
  have hreal2 : (fun t : ℝ ↦ h (Complex.I * (t : ℂ))) =
      (fun t : ℝ ↦
        Complex.exp (2 * Real.pi * Complex.I * (ψR ⟨Complex.I • w, hiw⟩ : ℂ) * (t : ℂ)) *
          g z₀) := by
    ext t; dsimp only [h]
    rw [show (Complex.I * (t : ℂ)) • w = t • (Complex.I • w) by
      rw [mul_comm, mul_smul, Complex.coe_smul]]
    exact heig ⟨Complex.I • w, hiw⟩ t
  have hd2 : deriv h 0 * Complex.I =
      2 * Real.pi * Complex.I * (ψR ⟨Complex.I • w, hiw⟩ : ℂ) * g z₀ := by
    have hmul : HasDerivAt (fun ζ : ℂ ↦ Complex.I * ζ) Complex.I 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).const_mul Complex.I
    have hh0' : HasDerivAt h (deriv h 0) (Complex.I * 0) := by simpa using hh0
    have hB : HasDerivAt (fun t : ℝ ↦ h (Complex.I * (t : ℂ))) (deriv h 0 * Complex.I) 0 :=
      (hh0'.comp 0 hmul).comp_ofReal
    rw [hreal2] at hB; exact hB.unique (hasDerivAt_exp_linear_mul _ _)
  rw [hd1] at hd2
  have hfactor : (2 * (Real.pi : ℂ) * g z₀) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) hz₀
  have hcancel :
      (2 * (Real.pi : ℂ) * g z₀) * (-(ψR ⟨w, hw⟩ : ℂ)) =
      (2 * (Real.pi : ℂ) * g z₀) * (Complex.I * (ψR ⟨Complex.I • w, hiw⟩ : ℂ)) := by
    calc
      (2 * (Real.pi : ℂ) * g z₀) * (-(ψR ⟨w, hw⟩ : ℂ))
          = 2 * Real.pi * Complex.I * (ψR ⟨w, hw⟩ : ℂ) * g z₀ * Complex.I := by
            have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
            linear_combination (2 * (Real.pi : ℂ) * (ψR ⟨w, hw⟩ : ℂ) * g z₀) * (-hI2)
      _ = 2 * Real.pi * Complex.I * (ψR ⟨Complex.I • w, hiw⟩ : ℂ) * g z₀ := hd2
      _ = (2 * (Real.pi : ℂ) * g z₀) * (Complex.I * (ψR ⟨Complex.I • w, hiw⟩ : ℂ)) := by ring
  have hre := congrArg Complex.re (mul_left_cancel₀ hfactor hcancel)
  simp only [Complex.neg_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, zero_mul, mul_zero, sub_zero, neg_eq_zero] at hre
  exact hre

private lemma eq_const_of_real_span_invariant {V₀ : Type*}
    [NormedAddCommGroup V₀] [NormedSpace ℂ V₀]
    (Γ₀ : AddSubgroup V₀) (hspan : Submodule.span ℂ (Γ₀ : Set V₀) = ⊤)
    {f : V₀ → ℂ} (hf : Differentiable ℂ f)
    (hreal_inv : ∀ (z : V₀) (v : Submodule.span ℝ (Γ₀ : Set V₀)), f (z + v.val) = f z)
    (z : V₀) : f z = f 0 := by
  have hcomplex_inv : ∀ (w : V₀) (v : Submodule.span ℝ (Γ₀ : Set V₀)) (ζ : ℂ),
      f (w + ζ • v.val) = f w := fun w v ζ ↦ by
    let h : ℂ → ℂ := fun ξ ↦ f (w + ξ • v.val)
    have hh : Differentiable ℂ h := hf.comp ((differentiable_id.smul_const v.val).const_add w)
    have hreal : ∀ t : ℝ, h (t : ℂ) = h 0 := fun t ↦ by
      dsimp only [h]; rw [Complex.coe_smul, zero_smul, add_zero]; exact hreal_inv w (t • v)
    simpa [h] using eq_const_of_differentiable_eq_on_real hh hreal ζ
  have hall : ∀ x : V₀, ∀ (w : V₀) (ζ : ℂ), f (w + ζ • x) = f w := fun x ↦ by
    have hx : x ∈ Submodule.span ℂ (Γ₀ : Set V₀) := by rw [hspan]; trivial
    refine Submodule.span_induction
      (p := fun x _ ↦ ∀ (w : V₀) (ζ : ℂ), f (w + ζ • x) = f w) ?_ ?_ ?_ ?_ hx
    · exact fun g hg w ζ ↦ hcomplex_inv w ⟨g, Submodule.subset_span hg⟩ ζ
    · exact fun w ζ ↦ by simp
    · exact fun x y _ _ hx hy w ζ ↦ by rw [smul_add, ← add_assoc, hy (w + ζ • x) ζ, hx w ζ]
    · exact fun c x _ hx w ζ ↦ by rw [smul_smul]; exact hx w (ζ * c)
  simpa using hall z 0 1

private lemma real_span_invariant_of_basis {V₀ : Type*}
    [NormedAddCommGroup V₀] [NormedSpace ℂ V₀] [FiniteDimensional ℂ V₀]
    (Γ₀ : AddSubgroup V₀)
    {L : Submodule ℤ (Submodule.span ℝ (Γ₀ : Set V₀))}
    (hL_mem : ∀ v : Submodule.span ℝ (Γ₀ : Set V₀), v ∈ L ↔ v.val ∈ Γ₀)
    [DiscreteTopology L] [IsZLattice ℝ L]
    {s : ℕ} (bL : Module.Basis (Fin s) ℤ L)
    (hno_char : ∀ (ψ : Γ₀ →ₗ[ℤ] ℤ) (ψR : Submodule.span ℝ (Γ₀ : Set V₀) →ₗ[ℝ] ℝ),
      (∀ g : Γ₀, ψR ⟨g.val, Submodule.subset_span g.property⟩ = (ψ g : ℝ)) →
      (∀ w : V₀, ∀ hw : w ∈ Submodule.span ℝ (Γ₀ : Set V₀),
        Complex.I • w ∈ Submodule.span ℝ (Γ₀ : Set V₀) → ψR ⟨w, hw⟩ = 0) →
      ψ = 0)
    {f : V₀ → ℂ} (hf : Differentiable ℂ f)
    (hper : ∀ z : V₀, ∀ g : Γ₀, f (z + g.val) = f z)
    (z : V₀) (v : Submodule.span ℝ (Γ₀ : Set V₀)) : f (z + v.val) = f z := by
  let Vℝ : Submodule ℝ V₀ := Submodule.span ℝ (Γ₀ : Set V₀)
  let bR : Module.Basis (Fin s) ℝ Vℝ := bL.ofZLatticeBasis ℝ L
  let ι : (Fin s → ℝ) →ₗ[ℝ] V₀ := Vℝ.subtype.comp bR.equivFun.symm.toLinearMap
  have hι_apply : ∀ t : Fin s → ℝ, ι t = ∑ j : Fin s, t j • (bR j : V₀) := fun t ↦ by
    change ((bR.equivFun.symm t : Vℝ) : V₀) = _
    rw [Module.Basis.equivFun_symm_apply]; simp
  have hι_single : ∀ j : Fin s, ι (Pi.single j 1) = ((bL j : Vℝ) : V₀) := fun j ↦ by
    rw [hι_apply, Finset.sum_eq_single j]
    · simp [bR, Module.Basis.ofZLatticeBasis_apply]
    · exact fun k _ hkj ↦ by simp [Pi.single_eq_of_ne hkj]
    · exact fun hj ↦ absurd (Finset.mem_univ j) hj
  have hι_cont : Continuous ι := ι.continuous_of_finiteDimensional
  have hι_repr : ∀ u : Vℝ, ι (bR.repr u) = u.val := fun u ↦ by
    change ((bR.equivFun.symm (bR.repr u) : Vℝ) : V₀) = u.val
    simp [Module.Basis.equivFun_symm_apply, bR.sum_repr]
  let F : V₀ → (Fin s → ℝ) → ℂ := fun w t ↦ f (w + ι t)
  let F' : V₀ → (Fin s → ℝ) → (V₀ →L[ℂ] ℂ) := fun w t ↦ fderiv ℂ f (w + ι t)
  have hF_cont : Continuous (Function.uncurry F) :=
    hf.continuous.comp (continuous_fst.add (hι_cont.comp continuous_snd))
  have hF'_cont : Continuous (Function.uncurry F') :=
    (hf.fderiv_of_finiteDimensional).continuous.comp
      (continuous_fst.add (hι_cont.comp continuous_snd))
  have hF_deriv : ∀ w t, HasFDerivAt (fun w' ↦ F w' t) (F' w t) w := fun w t ↦ by
    have hc := (hf (w + ι t)).hasFDerivAt.comp w ((hasFDerivAt_id w).add_const (ι t))
    rwa [ContinuousLinearMap.comp_id] at hc
  have hF_per : ∀ w t j, F w (t + Pi.single j 1) = F w t := fun w t j ↦ by
    dsimp only [F]; rw [map_add, ← add_assoc, hι_single j]
    exact hper (w + ι t) ⟨((bL j : Vℝ) : V₀), (hL_mem (bL j : Vℝ)).mp (bL j).property⟩
  let fn : (Fin s → ℤ) → V₀ → ℂ := fun n w ↦ torusFourierCoeff s (F w) n
  have hfn_diff : ∀ n : Fin s → ℤ, Differentiable ℂ (fn n) :=
    fun n ↦ differentiable_torusFourierCoeff hF_cont hF'_cont hF_deriv n
  have hfn_trans : ∀ (n : Fin s → ℤ) (w : V₀) (a : Fin s → ℝ),
      fn n (w + ι a) =
        Complex.exp (2 * Real.pi * Complex.I * ∑ j : Fin s, (n j : ℂ) * (a j : ℂ)) *
          fn n w := fun n w a ↦ by
    have hFw_cont : Continuous (F w) := hF_cont.comp (continuous_const.prodMk continuous_id)
    have heq : F (w + ι a) = fun t ↦ F w (t + a) := by
      ext t; dsimp only [F]; rw [map_add, add_assoc, add_comm (ι a) (ι t), ← add_assoc]
    dsimp only [fn]; rw [heq, torusFourierCoeff_comp_add hFw_cont (hF_per w) a n, smul_eq_mul]
  have hfn_zero : ∀ (n : Fin s → ℤ), n ≠ 0 → ∀ z₀ : V₀, fn n z₀ = 0 := fun n hn z₀ ↦ by
    by_contra hval
    let toL : Γ₀ →+ L :=
      { toFun := fun g ↦ ⟨⟨g.val, Submodule.subset_span g.property⟩, (hL_mem _).mpr g.property⟩
        map_zero' := rfl
        map_add' := fun _ _ ↦ rfl }
    let ψ : Γ₀ →ₗ[ℤ] ℤ :=
      (Finsupp.linearCombination ℤ n).comp (bL.repr.toLinearMap.comp toL.toIntLinearMap)
    let ψR : Vℝ →ₗ[ℝ] ℝ :=
      (Finsupp.linearCombination ℝ (fun j : Fin s ↦ (n j : ℝ))).comp bR.repr.toLinearMap
    have hψ_eval : ∀ g : Γ₀, ψ g = ∑ j : Fin s, bL.repr (toL g) j * n j := fun g ↦ by
      simp [ψ, Finsupp.linearCombination_apply, Finsupp.sum_fintype]
    have hψR_eval : ∀ u : Vℝ, ψR u = ∑ j : Fin s, bR.repr u j * (n j : ℝ) := fun u ↦ by
      simp [ψR, Finsupp.linearCombination_apply, Finsupp.sum_fintype]
    have hψ_compat : ∀ g : Γ₀, ψR ⟨g.val, Submodule.subset_span g.property⟩ = (ψ g : ℝ) :=
      fun g ↦ by
      rw [hψR_eval, hψ_eval]; push_cast
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hrepr : bR.repr (toL g : Vℝ) j = (bL.repr (toL g) j : ℝ) :=
        Module.Basis.ofZLatticeBasis_repr_apply ℝ L bL (toL g) j
      exact congrArg (fun x : ℝ ↦ x * (n j : ℝ)) hrepr
    have hfn_real : ∀ (u : Vℝ) (t : ℝ),
        fn n (z₀ + t • u.val) =
          Complex.exp (2 * Real.pi * Complex.I * (ψR u : ℂ) * (t : ℂ)) * fn n z₀ := fun u t ↦ by
      rw [show t • u.val = ι (t • bR.repr u) by rw [map_smul, hι_repr],
        hfn_trans n z₀ (t • bR.repr u)]
      congr 2
      rw [hψR_eval]; push_cast
      rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]; ring
    have hψ_zero : ψ = 0 := hno_char ψ ψR hψ_compat
      (vanishing_real_functional_of_holomorphic_eigenfun Vℝ ψR (hfn_diff n) hval hfn_real)
    apply hn; ext j
    let gj : Γ₀ := ⟨((bL j : Vℝ) : V₀), (hL_mem (bL j : Vℝ)).mp (bL j).property⟩
    have hj : ψ gj = 0 := by rw [hψ_zero]; rfl
    have htoL_gj : toL gj = bL j := Subtype.ext (Subtype.ext rfl)
    rw [hψ_eval, htoL_gj, bL.repr_self] at hj
    simpa [Finsupp.single_apply] using hj
  have hFz_cont : Continuous (F z) :=
    hF_cont.comp (continuous_const.prodMk continuous_id)
  have huniq := eq_const_of_forall_torusFourierCoeff_eq_zero hFz_cont (hF_per z)
    (fun n hn ↦ hfn_zero n hn z)
  have h0 := huniq 0
  have ht := huniq (bR.repr v)
  dsimp only [F] at h0 ht
  rw [map_zero, add_zero] at h0
  rw [hι_repr] at ht
  exact ht.trans h0.symm

/-- **Cousin--Morimoto holomorphic constancy on toroidal groups**:
if `Γ₀ ≤ V₀` is a discrete additive subgroup of a finite-dimensional complex normed space `V₀`
whose `ℂ`-span is all of `V₀` and such that no nonzero `ℤ`-valued `ℝ`-linear functional on
`span ℝ Γ₀` vanishes on `span ℝ Γ₀ ∩ I • span ℝ Γ₀`, then every `Γ₀`-periodic entire function
`f : V₀ → ℂ` is constant. -/
theorem eq_const_of_holomorphic_periodic {V₀ : Type*}
    [NormedAddCommGroup V₀] [NormedSpace ℂ V₀] [FiniteDimensional ℂ V₀]
    (Γ₀ : AddSubgroup V₀) [DiscreteTopology Γ₀]
    (hspan : Submodule.span ℂ (Γ₀ : Set V₀) = ⊤)
    (hno_char : ∀ (ψ : Γ₀ →ₗ[ℤ] ℤ) (ψR : Submodule.span ℝ (Γ₀ : Set V₀) →ₗ[ℝ] ℝ),
      (∀ g : Γ₀, ψR ⟨g.val, Submodule.subset_span g.property⟩ = (ψ g : ℝ)) →
      (∀ w : V₀, ∀ hw : w ∈ Submodule.span ℝ (Γ₀ : Set V₀),
        Complex.I • w ∈ Submodule.span ℝ (Γ₀ : Set V₀) → ψR ⟨w, hw⟩ = 0) →
      ψ = 0)
    {f : V₀ → ℂ} (hf : Differentiable ℂ f)
    (hper : ∀ z : V₀, ∀ g : Γ₀, f (z + g.val) = f z) :
    ∀ z : V₀, f z = f 0 := by
  let Vℝ : Submodule ℝ V₀ := Submodule.span ℝ (Γ₀ : Set V₀)
  let L : Submodule ℤ Vℝ :=
    { carrier := {v : Vℝ | v.val ∈ Γ₀}
      add_mem' := fun {a b} ha hb ↦ Γ₀.add_mem ha hb
      zero_mem' := Γ₀.zero_mem
      smul_mem' := fun n {a} ha ↦ Γ₀.zsmul_mem ha n }
  have hL_disc : DiscreteTopology L := by
    let φ : L → Γ₀ := fun v ↦ ⟨v.val.val, v.property⟩
    have hφ_cont : Continuous φ :=
      (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _
    have hφ_inj : Function.Injective φ := fun a b h ↦
      Subtype.ext (Subtype.ext (congrArg (fun x : Γ₀ ↦ (x : V₀)) h))
    refine discreteTopology_iff_isOpen_singleton.mpr fun x ↦ ?_
    have hpre : φ ⁻¹' {φ x} = {x} := by ext y; simp [hφ_inj.eq_iff]
    rw [← hpre]; exact (isOpen_discrete {φ x}).preimage hφ_cont
  have hL_span : Submodule.span ℝ (L : Set Vℝ) = ⊤ := by
    rw [eq_top_iff]; intro v _
    refine Submodule.span_induction
      (p := fun x hx ↦ (⟨x, hx⟩ : Vℝ) ∈ Submodule.span ℝ (L : Set Vℝ))
      (fun g hg ↦ Submodule.subset_span (show (⟨g, Submodule.subset_span hg⟩ : Vℝ) ∈ L from hg))
      (Submodule.zero_mem _) (fun _ _ _ _ ↦ Submodule.add_mem _)
      (fun r _ _ ↦ Submodule.smul_mem _ r) v.property
  have hL_lat : IsZLattice ℝ L := ⟨hL_span⟩
  have : FiniteDimensional ℝ V₀ := Module.Finite.trans ℂ V₀
  have : Module.Free ℤ L := ZLattice.module_free ℝ L
  have : Module.Finite ℤ L := ZLattice.module_finite ℝ L
  let bL : Module.Basis (Fin (Fintype.card (Module.Free.ChooseBasisIndex ℤ L))) ℤ L :=
    (Module.Free.chooseBasis ℤ L).reindex
      (Fintype.equivFin (Module.Free.ChooseBasisIndex ℤ L))
  exact eq_const_of_real_span_invariant Γ₀ hspan hf
    (real_span_invariant_of_basis Γ₀ (fun _ ↦ Iff.rfl) bL hno_char hf hper)

end LieGroup
