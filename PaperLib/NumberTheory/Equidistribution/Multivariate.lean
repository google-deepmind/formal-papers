module

public import PaperLib.Dynamics.Torus.KroneckerClosure
public import PaperLib.NumberTheory.Equidistribution.Polynomial

import TauCeti.Analysis.Fourier.Kronecker
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Multivariate Weyl Equidistribution and Polynomial Density on Tori

This module develops the multivariate Weyl criterion for sequences on `UnitAddTorus d = (ℝ / ℤ)^d`
over a finite index type `d`, its Cramér--Wold equivalence with one-dimensional equidistribution
modulo one of all nontrivial integer linear combinations, the multivariate Weyl polynomial
equidistribution and density theorems, one-dimensional density corollaries on `UnitAddCircle`, and
positive and negative sharpness witnesses on `UnitAddTorus (Fin 2)`.

## Main declarations

- `UnitAddTorus.mFourier_torusMk_eq_stdExp`: character bridge to `CircleMethod.stdExp`.
- `UnitAddTorus.tendsto_cesaro_continuousMap_of_tendsto_mFourier`,
  `UnitAddTorus.tendsto_cesaro_continuousMap_iff_tendsto_mFourier`,
  `UnitAddTorus.denseRange_of_tendsto_mFourier`: multivariate Weyl criterion and density on
  `UnitAddTorus d`.
- `UnitAddTorus.tendsto_cesaro_mFourier_of_forall_isEquidistributedModOne`,
  `UnitAddTorus.tendsto_cesaro_continuousMap_of_forall_isEquidistributedModOne`,
  `UnitAddTorus.forall_isEquidistributedModOne_iff_tendsto_continuousMap`,
  `UnitAddTorus.denseRange_torusMk_of_forall_isEquidistributedModOne`,
  `UnitAddTorus.denseRange_torusMk_shift_of_forall_isEquidistributedModOne`: Cramér--Wold reduction
  from toral equidistribution and shifted-tail density to scalar equidistribution modulo one.
- `UnitAddTorus.tendsto_cesaro_continuousMap_polynomial_eval`,
  `UnitAddTorus.denseRange_torusMk_polynomial_eval`,
  `UnitAddTorus.denseRange_torusMk_polynomial_eval_iff`,
  `UnitAddTorus.denseRange_torusMk_polynomial_eval_shift`: multivariate Weyl polynomial
  equidistribution and density on `UnitAddTorus d`.
- `Real.denseRange_polynomial_eval_unitAddCircle`,
  `Real.denseRange_polynomial_eval_unitAddCircle_iff`,
  `Real.dense_image_pnat_polynomial_eval_unitAddCircle`: 1D Weyl polynomial density on
  `UnitAddCircle`.
- `UnitAddTorus.denseRange_torusMk_sqrt_two_linear_sq`,
  `UnitAddTorus.not_denseRange_torusMk_sqrt_two_diag`: positive and negative sharpness witnesses
  on `UnitAddTorus (Fin 2)`.

## References

* Nikos Frantzikinakis, Bernard Host, Bryna Kra, *Bohr recurrence and density of non-lacunary
  semigroups of $\mathbb{N}$*, arXiv:2406.01353 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace UnitAddTorus

section MultivariateWeyl

open Filter MeasureTheory Submodule
open scoped Topology

variable {d : Type*} [Fintype d]

/-- Expressing the multivariate Fourier character `mFourier k` at `torusMk y` via the
one-dimensional standard additive character `CircleMethod.stdExp`. -/
theorem mFourier_torusMk_eq_stdExp (k : d → ℤ) (y : d → ℝ) :
    mFourier k (torusMk y) = CircleMethod.stdExp (∑ i, (k i : ℝ) * y i) := by
  rw [mFourier_torusMk, CircleMethod.stdExp_def]; congr 1; push_cast; rfl

private lemma integrable_continuousMap_unitAddTorus (f : C(UnitAddTorus d, ℂ)) : Integrable f :=
  f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)

private lemma sum_Icc_one_eq_sum_range_succ {E : Type*} [AddCommMonoid E] (N : ℕ) (f : ℕ → E) :
    ∑ n ∈ Finset.Icc 1 N, f n = ∑ m ∈ Finset.range N, f (m + 1) := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 N), ih, Finset.sum_range_succ]

private lemma tendsto_cesaro_range_sub_Icc_zero {g : ℕ → ℂ} (hg : ∀ n, ‖g n‖ ≤ 1) :
    Tendsto
      (fun N : ℕ ↦
        (N : ℂ)⁻¹ * (∑ m ∈ Finset.range N, g m) - (N : ℂ)⁻¹ * (∑ n ∈ Finset.Icc 1 N, g n))
      atTop (𝓝 0) := by
  have hlim : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * (2 : ℝ)) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const (2 : ℝ)
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_ge_atTop 1] with N hN
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hN)
  have hsub : (∑ m ∈ Finset.range (k + 1), g m) - (∑ n ∈ Finset.Icc 1 (k + 1), g n) =
      g 0 - g (k + 1) := by
    rw [sum_Icc_one_eq_sum_range_succ, Finset.sum_range_succ', Finset.sum_range_succ]; abel
  rw [← mul_sub, hsub, norm_mul, norm_inv, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left
    ((norm_sub_le _ _).trans ((add_le_add (hg 0) (hg (k + 1))).trans_eq (by norm_num)))
    (by positivity)

private lemma tendsto_cesaro_range_iff_Icc {g : ℕ → ℂ} (hg : ∀ n, ‖g n‖ ≤ 1) {L : ℂ} :
    Tendsto (fun N : ℕ ↦ (N : ℂ)⁻¹ * ∑ m ∈ Finset.range N, g m) atTop (𝓝 L) ↔
      Tendsto (fun N : ℕ ↦ (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, g n) atTop (𝓝 L) := by
  have hdiff := tendsto_cesaro_range_sub_Icc_zero hg
  exact ⟨fun h ↦ by simpa only [sub_zero, sub_sub_cancel] using h.sub hdiff,
    fun h ↦ by simpa only [add_zero, add_sub_cancel] using h.add hdiff⟩

private lemma tendsto_cesaro_span_mFourier {x : ℕ → UnitAddTorus d}
    (hx : ∀ k : d → ℤ, k ≠ 0 →
      Tendsto (fun N : ℕ ↦ (N : ℂ)⁻¹ * ∑ m ∈ Finset.range N, mFourier k (x m))
        atTop (𝓝 0))
    {P : C(UnitAddTorus d, ℂ)} (hP : P ∈ span ℂ (Set.range (mFourier (d := d)))) :
    Tendsto (fun N : ℕ ↦ (N : ℂ)⁻¹ * ∑ m ∈ Finset.range N, P (x m))
      atTop (𝓝 (∫ y : UnitAddTorus d, P y)) := by
  induction hP using Submodule.span_induction with
  | mem g hg =>
    rcases hg with ⟨k, rfl⟩
    rw [TauCeti.UnitAddTorus.integral_mFourier]
    by_cases hk : k = 0
    · subst hk
      simp only [↓reduceIte, mFourier_zero, one_apply, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul, mul_one]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with N hN
      exact (inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hN.ne')).symm
    · simpa only [hk, ↓reduceIte] using hx k hk
  | zero => simp
  | add f g _ _ ihf ihg =>
    simp only [add_apply, Finset.sum_add_distrib, mul_add,
      integral_add (integrable_continuousMap_unitAddTorus f)
        (integrable_continuousMap_unitAddTorus g)]
    exact ihf.add ihg
  | smul c f _ ihf =>
    have h_int : (∫ y : UnitAddTorus d, (c • f) y) = c * ∫ y, f y := by
      simpa only [smul_apply, smul_eq_mul] using
        integral_const_mul c (fun y : UnitAddTorus d ↦ f y)
    rw [h_int]; refine (ihf.const_mul c).congr fun N ↦ ?_
    simp only [smul_apply, smul_eq_mul, ← Finset.mul_sum, mul_left_comm]

/-- **Multivariate Weyl criterion (sufficiency)**: if every nontrivial Fourier character
`mFourier k` ($k \ne 0$) has vanishing Cesàro averages along $x : \mathbb{N} \to \mathbb{T}^d$,
then the Cesàro averages of every continuous observable $F \in C(\mathbb{T}^d, \mathbb{C})$
converge to its Haar integral $\int_{\mathbb{T}^d} F$. -/
theorem tendsto_cesaro_continuousMap_of_tendsto_mFourier {x : ℕ → UnitAddTorus d}
    (hx : ∀ k : d → ℤ, k ≠ 0 →
      Tendsto (fun N : ℕ ↦ (N : ℂ)⁻¹ * ∑ m ∈ Finset.range N, mFourier k (x m))
        atTop (𝓝 0))
    (F : C(UnitAddTorus d, ℂ)) :
    Tendsto (fun N : ℕ ↦ (N : ℂ)⁻¹ * ∑ m ∈ Finset.range N, F (x m))
      atTop (𝓝 (∫ y : UnitAddTorus d, F y)) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  have hcl : F ∈ (span ℂ (Set.range (mFourier (d := d)))).topologicalClosure := by
    rw [span_mFourier_closure_eq_top]; trivial
  obtain ⟨P, hP_mem, hFP⟩ := Metric.mem_closure_iff.mp hcl (ε / 3) (by positivity)
  rw [dist_eq_norm] at hFP
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp
    (tendsto_cesaro_span_mFourier hx hP_mem) (ε / 3) (by positivity)
  refine ⟨max N₀ 1, fun N hN ↦ ?_⟩
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (zero_lt_one.trans_le (le_of_max_le_right hN))
  have hP_N : ‖(N : ℂ)⁻¹ * (∑ m ∈ Finset.range N, P (x m)) - ∫ y, P y‖ < ε / 3 := by
    simpa [dist_eq_norm] using hN₀ N (le_of_max_le_left hN)
  have h1 : ‖(N : ℂ)⁻¹ * ∑ m ∈ Finset.range N, (F - P) (x m)‖ ≤ ‖F - P‖ := by
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    have hsum : ‖∑ m ∈ Finset.range N, (F - P) (x m)‖ ≤ (N : ℝ) * ‖F - P‖ :=
      (norm_sum_le _ _).trans ((Finset.sum_le_sum fun m _ ↦ (F - P).norm_coe_le_norm _).trans_eq
        (by simp))
    exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq
      (inv_mul_cancel_left₀ hN_pos.ne' _)
  have h2 : ‖∫ y : UnitAddTorus d, (F - P) y‖ ≤ ‖F - P‖ := by
    simpa only [probReal_univ, mul_one] using
      norm_integral_le_of_norm_le_const (μ := (volume : Measure (UnitAddTorus d)))
        (C := ‖F - P‖) (Eventually.of_forall fun y ↦ (F - P).norm_coe_le_norm y)
  have he1 : (N : ℂ)⁻¹ * ∑ m ∈ Finset.range N, (F - P) (x m) =
      (N : ℂ)⁻¹ * (∑ m ∈ Finset.range N, F (x m)) -
      (N : ℂ)⁻¹ * (∑ m ∈ Finset.range N, P (x m)) := by
    simp only [sub_apply, Finset.sum_sub_distrib, mul_sub]
  have he2 : ∫ y : UnitAddTorus d, (F - P) y = (∫ y, F y) - ∫ y, P y :=
    integral_sub (integrable_continuousMap_unitAddTorus F)
      (integrable_continuousMap_unitAddTorus P)
  rw [dist_eq_norm]
  calc ‖(N : ℂ)⁻¹ * (∑ m ∈ Finset.range N, F (x m)) - ∫ y, F y‖
      = ‖((N : ℂ)⁻¹ * ∑ m ∈ Finset.range N, (F - P) (x m)) +
          ((N : ℂ)⁻¹ * (∑ m ∈ Finset.range N, P (x m)) - ∫ y, P y) -
          ∫ y, (F - P) y‖ := by rw [he1, he2]; ring_nf
    _ ≤ ‖(N : ℂ)⁻¹ * ∑ m ∈ Finset.range N, (F - P) (x m)‖ +
          ‖(N : ℂ)⁻¹ * (∑ m ∈ Finset.range N, P (x m)) - ∫ y, P y‖ +
          ‖∫ y, (F - P) y‖ := norm_sub_le_of_le (norm_add_le _ _) le_rfl
    _ < ε := by linarith

/-- **Multivariate Weyl criterion**: a sequence $x : \mathbb{N} \to \mathbb{T}^d$ is
equidistributed on `UnitAddTorus d` against all continuous observables
$F \in C(\mathbb{T}^d, \mathbb{C})$ if and only if every nontrivial Fourier character
`mFourier k` ($k \ne 0$) has vanishing Cesàro averages along $x$. -/
theorem tendsto_cesaro_continuousMap_iff_tendsto_mFourier (x : ℕ → UnitAddTorus d) :
    (∀ F : C(UnitAddTorus d, ℂ),
      Tendsto (fun N : ℕ ↦ (N : ℂ)⁻¹ * ∑ m ∈ Finset.range N, F (x m))
        atTop (𝓝 (∫ y : UnitAddTorus d, F y))) ↔
    (∀ k : d → ℤ, k ≠ 0 →
      Tendsto (fun N : ℕ ↦ (N : ℂ)⁻¹ * ∑ m ∈ Finset.range N, mFourier k (x m))
        atTop (𝓝 0)) :=
  ⟨fun hF k hk ↦ by simpa [TauCeti.UnitAddTorus.integral_mFourier, hk] using hF (mFourier k),
    tendsto_cesaro_continuousMap_of_tendsto_mFourier⟩

/-- Any sequence $x : \mathbb{N} \to \mathbb{T}^d$ whose nontrivial Fourier averages vanish has
dense range in `UnitAddTorus d`. -/
theorem denseRange_of_tendsto_mFourier {x : ℕ → UnitAddTorus d}
    (hx : ∀ k : d → ℤ, k ≠ 0 →
      Tendsto (fun N : ℕ ↦ (N : ℂ)⁻¹ * ∑ m ∈ Finset.range N, mFourier k (x m))
        atTop (𝓝 0)) :
    DenseRange x := by
  rw [denseRange_iff_closure_range]; ext z₀; simp only [Set.mem_univ, iff_true]; by_contra hz₀
  obtain ⟨f, hf_zero, hf_one, hf_Icc⟩ := exists_continuous_zero_one_of_isClosed
    isClosed_closure isClosed_singleton (Set.disjoint_singleton_right.mpr hz₀)
  have hf_z₀ : f z₀ ≠ 0 := by rw [hf_one (Set.mem_singleton z₀)]; exact one_ne_zero
  have hint_pos : 0 < ∫ z : UnitAddTorus d, f z :=
    f.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero
      (.of_compactSpace _) (fun z ↦ (hf_Icc z).1) hf_z₀
  let Fc : C(UnitAddTorus d, ℂ) := ⟨fun y ↦ (f y : ℂ), Complex.continuous_ofReal.comp f.continuous⟩
  have h_avg_zero (N : ℕ) : (N : ℂ)⁻¹ * ∑ m ∈ Finset.range N, Fc (x m) = 0 := by
    rw [Finset.sum_eq_zero fun m _ ↦ by
      simp only [Fc, ContinuousMap.coe_mk, Complex.ofReal_eq_zero]
      exact hf_zero (subset_closure ⟨m, rfl⟩), mul_zero]
  have hint_zero_c : ∫ z : UnitAddTorus d, Fc z = 0 :=
    tendsto_nhds_unique (tendsto_cesaro_continuousMap_of_tendsto_mFourier hx Fc)
      (tendsto_const_nhds.congr fun N ↦ (h_avg_zero N).symm)
  exact hint_pos.ne' (Complex.ofReal_eq_zero.mp (integral_ofReal.symm.trans hint_zero_c))

/-- If every nontrivial integer linear combination $n \mapsto \sum_i k_i u_n(i)$ ($k \ne 0$) is
equidistributed modulo $1$, then every nontrivial character `mFourier k` has vanishing Cesàro
averages along `n ↦ torusMk (u n)`. -/
theorem tendsto_cesaro_mFourier_of_forall_isEquidistributedModOne {u : ℕ → d → ℝ}
    (hu : ∀ k : d → ℤ, k ≠ 0 →
      Real.IsEquidistributedModOne (fun n ↦ ∑ i, (k i : ℝ) * u n i))
    {k : d → ℤ} (hk : k ≠ 0) :
    Tendsto (fun N : ℕ ↦ (N : ℂ)⁻¹ * ∑ m ∈ Finset.range N, mFourier k (torusMk (u m)))
      atTop (𝓝 0) := by
  simp_rw [mFourier_torusMk_eq_stdExp]
  rw [tendsto_cesaro_range_iff_Icc (fun n ↦ (CircleMethod.norm_stdExp _).le)]
  simpa only [Nat.cast_one, one_mul] using (hu k hk).tendsto_stdExp (h := 1) le_rfl

/-- **Cramér--Wold multivariate Weyl equidistribution**: if every nontrivial integer linear
combination $n \mapsto \sum_i k_i u_n(i)$ ($k \ne 0$) is equidistributed modulo $1$, then the
Cesàro averages of every $F \in C(\mathbb{T}^d, \mathbb{C})$ along `torusMk (u m)` converge to
$\int_{\mathbb{T}^d} F$. -/
theorem tendsto_cesaro_continuousMap_of_forall_isEquidistributedModOne {u : ℕ → d → ℝ}
    (hu : ∀ k : d → ℤ, k ≠ 0 →
      Real.IsEquidistributedModOne (fun n ↦ ∑ i, (k i : ℝ) * u n i))
    (F : C(UnitAddTorus d, ℂ)) :
    Tendsto (fun N : ℕ ↦ (N : ℂ)⁻¹ * ∑ m ∈ Finset.range N, F (torusMk (u m)))
      atTop (𝓝 (∫ y : UnitAddTorus d, F y)) :=
  tendsto_cesaro_continuousMap_of_tendsto_mFourier
    (fun _ hk ↦ tendsto_cesaro_mFourier_of_forall_isEquidistributedModOne hu hk) F

/-- **Multivariate Weyl--Cramér--Wold equivalence**: a sequence $u : \mathbb{N} \to \mathbb{R}^d$
is equidistributed on `UnitAddTorus d` against all continuous observables if and only if every
nontrivial integer linear combination $n \mapsto \sum_i k_i u_n(i)$ ($k \ne 0$) is
equidistributed modulo $1$. -/
theorem forall_isEquidistributedModOne_iff_tendsto_continuousMap (u : ℕ → d → ℝ) :
    (∀ k : d → ℤ, k ≠ 0 →
      Real.IsEquidistributedModOne (fun n ↦ ∑ i, (k i : ℝ) * u n i)) ↔
    (∀ F : C(UnitAddTorus d, ℂ),
      Tendsto (fun N : ℕ ↦ (N : ℂ)⁻¹ * ∑ m ∈ Finset.range N, F (torusMk (u m)))
        atTop (𝓝 (∫ y : UnitAddTorus d, F y))) := by
  refine ⟨tendsto_cesaro_continuousMap_of_forall_isEquidistributedModOne, fun hF k hk ↦ ?_⟩
  rw [tendsto_cesaro_continuousMap_iff_tendsto_mFourier] at hF
  refine Real.isEquidistributedModOne_of_tendsto_stdExp fun h hh ↦ ?_
  have hhk : (h : ℤ) • k ≠ 0 := fun h0 ↦ hk (funext fun i ↦ by
    have hi := congr_fun h0 i
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_eq_zero] at hi
    exact hi.resolve_left (by omega))
  have hlim := hF ((h : ℤ) • k) hhk
  simp_rw [mFourier_torusMk_eq_stdExp] at hlim
  rw [tendsto_cesaro_range_iff_Icc (fun n ↦ (CircleMethod.norm_stdExp _).le)] at hlim
  refine hlim.congr fun N ↦ ?_
  congr 1; refine Finset.sum_congr rfl fun n _ ↦ ?_; congr 1
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Pi.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_natCast, mul_assoc]

/-- If every nontrivial integer linear combination $n \mapsto \sum_i k_i u_n(i)$ ($k \ne 0$) is
equidistributed modulo $1$, then `n ↦ torusMk (u n)` has dense range in `UnitAddTorus d`. -/
theorem denseRange_torusMk_of_forall_isEquidistributedModOne {u : ℕ → d → ℝ}
    (hu : ∀ k : d → ℤ, k ≠ 0 →
      Real.IsEquidistributedModOne (fun n ↦ ∑ i, (k i : ℝ) * u n i)) :
    DenseRange (fun n : ℕ ↦ torusMk (u n)) :=
  denseRange_of_tendsto_mFourier
    (fun _ hk ↦ tendsto_cesaro_mFourier_of_forall_isEquidistributedModOne hu hk)

/-- Under the multivariate equidistribution hypothesis, every shifted tail
`n ↦ torusMk (u (n + n₀))` has dense range in `UnitAddTorus d`. -/
theorem denseRange_torusMk_shift_of_forall_isEquidistributedModOne {u : ℕ → d → ℝ}
    (hu : ∀ k : d → ℤ, k ≠ 0 →
      Real.IsEquidistributedModOne (fun n ↦ ∑ i, (k i : ℝ) * u n i))
    (n₀ : ℕ) :
    DenseRange (fun n : ℕ ↦ torusMk (u (n + n₀))) :=
  denseRange_torusMk_of_forall_isEquidistributedModOne (u := fun n ↦ u (n + n₀)) fun k hk ↦
    (hu k hk).shift n₀

/-! ### Multivariate Weyl polynomial equidistribution and density -/

private lemma eval_sum_C_intCast_mul (k : d → ℤ) (P : d → Polynomial ℝ) (x : ℝ) :
    (∑ i, Polynomial.C (k i : ℝ) * P i).eval x = ∑ i, (k i : ℝ) * (P i).eval x := by
  rw [← Polynomial.coe_evalRingHom, map_sum]; simp

private lemma forall_isEquidistributedModOne_polynomial_eval {P : d → Polynomial ℝ}
    (hP : ∀ k : d → ℤ, k ≠ 0 →
      ∃ l : ℕ, 1 ≤ l ∧ Irrational ((∑ i, Polynomial.C (k i : ℝ) * P i).coeff l))
    (k : d → ℤ) (hk : k ≠ 0) :
    Real.IsEquidistributedModOne (fun n : ℕ ↦ ∑ i, (k i : ℝ) * (P i).eval (n : ℝ)) := by
  simp_rw [← eval_sum_C_intCast_mul]
  exact (Real.isEquidistributedModOne_polynomial_eval_iff _).mpr (hP k hk)

/-- **Multivariate Weyl polynomial equidistribution**: if for every nonzero $k \in \mathbb{Z}^d$
the integer linear combination $\sum_i k_i P_i \in \mathbb{R}[X]$ has an irrational coefficient
of degree $\ge 1$, then `n ↦ torusMk (fun i ↦ (P i).eval (n : ℝ))` is equidistributed on
`UnitAddTorus d` against all continuous observables. -/
theorem tendsto_cesaro_continuousMap_polynomial_eval {P : d → Polynomial ℝ}
    (hP : ∀ k : d → ℤ, k ≠ 0 →
      ∃ l : ℕ, 1 ≤ l ∧ Irrational ((∑ i, Polynomial.C (k i : ℝ) * P i).coeff l))
    (F : C(UnitAddTorus d, ℂ)) :
    Tendsto
      (fun N : ℕ ↦
        (N : ℂ)⁻¹ * ∑ m ∈ Finset.range N, F (torusMk (fun i ↦ (P i).eval (m : ℝ))))
      atTop (𝓝 (∫ y : UnitAddTorus d, F y)) :=
  tendsto_cesaro_continuousMap_of_forall_isEquidistributedModOne
    (forall_isEquidistributedModOne_polynomial_eval hP) F

/-- **Multivariate Weyl polynomial density**: if for every nonzero $k \in \mathbb{Z}^d$ the
polynomial $\sum_i k_i P_i \in \mathbb{R}[X]$ has an irrational coefficient of degree $\ge 1$,
then `n ↦ torusMk (fun i ↦ (P i).eval (n : ℝ))` has dense range in `UnitAddTorus d`. -/
theorem denseRange_torusMk_polynomial_eval {P : d → Polynomial ℝ}
    (hP : ∀ k : d → ℤ, k ≠ 0 →
      ∃ l : ℕ, 1 ≤ l ∧ Irrational ((∑ i, Polynomial.C (k i : ℝ) * P i).coeff l)) :
    DenseRange (fun n : ℕ ↦ torusMk (fun i ↦ (P i).eval (n : ℝ))) :=
  denseRange_torusMk_of_forall_isEquidistributedModOne
    (forall_isEquidistributedModOne_polynomial_eval hP)

/-- Shifted multivariate Weyl polynomial density: under the joint non-resonance hypothesis on
`P : d → Polynomial ℝ`, every shifted tail
`n ↦ torusMk (fun i ↦ (P i).eval ((n + n₀ : ℕ) : ℝ))` has dense range in `UnitAddTorus d`. -/
theorem denseRange_torusMk_polynomial_eval_shift {P : d → Polynomial ℝ}
    (hP : ∀ k : d → ℤ, k ≠ 0 →
      ∃ l : ℕ, 1 ≤ l ∧ Irrational ((∑ i, Polynomial.C (k i : ℝ) * P i).coeff l))
    (n₀ : ℕ) :
    DenseRange (fun n : ℕ ↦ torusMk (fun i ↦ (P i).eval ((n + n₀ : ℕ) : ℝ))) :=
  denseRange_torusMk_shift_of_forall_isEquidistributedModOne
    (forall_isEquidistributedModOne_polynomial_eval hP) n₀

private lemma finite_range_stdExp_eval_of_forall_not_irrational {Q : Polynomial ℝ}
    (hrat : ∀ l : ℕ, 1 ≤ l → ¬ Irrational (Q.coeff l)) :
    (Set.range fun n : ℕ ↦ CircleMethod.stdExp (Q.eval (n : ℝ))).Finite := by
  classical
  choose q hq using fun j : Fin Q.natDegree ↦
    exists_rat_of_not_irrational (hrat (j.val + 1) (by omega))
  let M : ℕ := ∏ j : Fin Q.natDegree, (q j).den
  have hM_pos : 0 < M := Finset.prod_pos fun j _ ↦ (q j).pos
  have hM_int (j : Fin Q.natDegree) : ∃ p : ℤ, (M : ℝ) * Q.coeff (j.val + 1) = (p : ℝ) := by
    obtain ⟨c, hc⟩ :=
      Finset.dvd_prod_of_mem (fun i : Fin Q.natDegree ↦ (q i).den) (Finset.mem_univ j)
    have hden : ((q j).den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (q j).pos.ne'
    exact ⟨(q j).num * (c : ℤ), by
      dsimp only [M]; rw [hc, hq j, Rat.cast_def]; push_cast; field_simp⟩
  have hper (n : ℕ) :
      CircleMethod.stdExp (Q.eval ((n + M : ℕ) : ℝ)) = CircleMethod.stdExp (Q.eval (n : ℝ)) := by
    have hdiff_j (j : Fin Q.natDegree) : ∃ z : ℤ,
        Q.coeff (j.val + 1) * (((n + M : ℕ) : ℝ) ^ (j.val + 1) - (n : ℝ) ^ (j.val + 1)) =
            (z : ℝ) := by
      obtain ⟨p, hp⟩ := hM_int j
      obtain ⟨m, hm⟩ : (M : ℤ) ∣ (((n + M : ℕ) : ℤ) ^ (j.val + 1) - (n : ℤ) ^ (j.val + 1)) := by
        rw [← Int.modEq_iff_dvd]
        exact (Int.modEq_iff_dvd.mpr ⟨1, by push_cast; ring⟩).pow (j.val + 1)
      have hmR : (((n + M : ℕ) : ℝ) ^ (j.val + 1) - (n : ℝ) ^ (j.val + 1)) = (M : ℝ) * (m : ℝ) := by
        exact_mod_cast hm
      exact ⟨p * m, by
        rw [hmR, ← mul_assoc, mul_comm (Q.coeff (j.val + 1)) (M : ℝ), hp]; push_cast; ring⟩
    choose z hz using hdiff_j
    have hQ_sub : Q.eval ((n + M : ℕ) : ℝ) - Q.eval (n : ℝ) =
        ∑ j : Fin Q.natDegree,
          Q.coeff (j.val + 1) * (((n + M : ℕ) : ℝ) ^ (j.val + 1) - (n : ℝ) ^ (j.val + 1)) := by
      rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, ← Finset.sum_sub_distrib,
        Finset.sum_range_succ', pow_zero, pow_zero, sub_self, add_zero,
        Fin.sum_univ_eq_sum_range (fun k ↦
          Q.coeff (k + 1) * (((n + M : ℕ) : ℝ) ^ (k + 1) - (n : ℝ) ^ (k + 1)))]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hZ : Q.eval ((n + M : ℕ) : ℝ) =
        Q.eval (n : ℝ) + ((∑ j : Fin Q.natDegree, z j : ℤ) : ℝ) := by
      rw [Int.cast_sum]; simp_rw [← hz]; linarith [hQ_sub]
    rw [hZ, CircleMethod.stdExp_add_intCast]
  have hmul : ∀ q r : ℕ,
      CircleMethod.stdExp (Q.eval ((r + M * q : ℕ) : ℝ)) = CircleMethod.stdExp (Q.eval (r : ℝ)) :=
    fun q r ↦ by
      induction q with
      | zero => simp
      | succ q ih => rw [show r + M * (q + 1) = (r + M * q) + M by ring, hper, ih]
  refine ((Set.finite_univ (α := Fin M)).image
    (fun r : Fin M ↦ CircleMethod.stdExp (Q.eval (r.val : ℝ)))).subset ?_
  rintro _ ⟨n, rfl⟩
  refine ⟨⟨n % M, Nat.mod_lt n hM_pos⟩, Set.mem_univ _, ?_⟩
  conv_rhs => rw [← Nat.div_add_mod n M, add_comm]
  exact (hmul (n / M) (n % M)).symm

private lemma infinite_range_mFourier_of_ne_zero {k : d → ℤ} (hk : k ≠ 0) :
    (Set.range (mFourier k)).Infinite := by
  classical
  have hex : ∃ i₀ : d, k i₀ ≠ 0 := by by_contra! hall; exact hk (funext hall)
  rcases hex with ⟨i₀, hi₀⟩
  have hi₀R : (k i₀ : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hi₀
  let g : ℕ → UnitAddTorus d :=
    fun m ↦ torusMk (Pi.single i₀ (1 / ((k i₀ : ℝ) * ((m + 2 : ℕ) : ℝ))))
  have hg_eval (m : ℕ) : mFourier k (g m) = CircleMethod.stdExp (1 / ((m + 2 : ℕ) : ℝ)) := by
    dsimp only [g]; rw [mFourier_torusMk_eq_stdExp]; congr 1
    rw [Finset.sum_eq_single i₀]
    · simp only [Pi.single_eq_same]; field_simp
    · intro j _ hj; simp [Pi.single_eq_of_ne hj]
    · simp
  have hinj : Function.Injective (fun m : ℕ ↦ mFourier k (g m)) := by
    intro m₁ m₂ hm; dsimp only at hm
    rw [hg_eval, hg_eval, CircleMethod.stdExp_def, CircleMethod.stdExp_def,
      Complex.exp_eq_exp_iff_exists_int] at hm
    obtain ⟨z, hz⟩ := hm
    have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
    have hsub : (1 / ((m₁ + 2 : ℕ) : ℝ) - 1 / ((m₂ + 2 : ℕ) : ℝ) : ℝ) = (z : ℝ) := by
      refine Complex.ofReal_inj.mp (mul_left_cancel₀ h2pi ?_)
      rw [Complex.ofReal_sub, mul_sub, Complex.ofReal_intCast]; linear_combination hz
    have hm_b (m : ℕ) : 0 < 1 / ((m + 2 : ℕ) : ℝ) ∧ 1 / ((m + 2 : ℕ) : ℝ) ≤ 1 / 2 :=
      ⟨by positivity,
        one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (by omega : 2 ≤ m + 2))⟩
    have hz0 : z = 0 := by
      by_contra hne
      have h1 : (1 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast Int.one_le_abs hne
      have hle : |(z : ℝ)| ≤ 1 / 2 := by
        rw [← hsub, abs_le]; constructor <;> linarith [hm_b m₁, hm_b m₂]
      linarith
    subst hz0; simp only [Int.cast_zero, sub_eq_zero, one_div, inv_inj] at hsub
    have hnat : m₁ + 2 = m₂ + 2 := Nat.cast_injective hsub; omega
  exact (Set.infinite_range_of_injective hinj).mono
    (by rintro _ ⟨m, rfl⟩; exact Set.mem_range_self (g m))

/-- Complete characterization of dense polynomial orbits on `UnitAddTorus d`:
`n ↦ torusMk (fun i ↦ (P i).eval (n : ℝ))` has dense range in `UnitAddTorus d` if and only if
every nontrivial integer combination $\sum_i k_i P_i$ ($k \ne 0$) has an irrational coefficient
of degree $\ge 1$. -/
theorem denseRange_torusMk_polynomial_eval_iff (P : d → Polynomial ℝ) :
    DenseRange (fun n : ℕ ↦ torusMk (fun i ↦ (P i).eval (n : ℝ))) ↔
      ∀ k : d → ℤ, k ≠ 0 →
        ∃ l : ℕ, 1 ≤ l ∧ Irrational ((∑ i, Polynomial.C (k i : ℝ) * P i).coeff l) := by
  refine ⟨fun hdense k hk ↦ ?_, denseRange_torusMk_polynomial_eval⟩
  by_contra hnot; push Not at hnot
  set x : ℕ → UnitAddTorus d := fun n ↦ torusMk (fun i ↦ (P i).eval (n : ℝ))
  have hfin_im : (mFourier k '' Set.range x).Finite := by
    have heq : mFourier k '' Set.range x =
        Set.range fun n : ℕ ↦
          CircleMethod.stdExp ((∑ i, Polynomial.C (k i : ℝ) * P i).eval (n : ℝ)) := by
      ext z
      simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and, x,
        mFourier_torusMk_eq_stdExp, eval_sum_C_intCast_mul]
    rw [heq]; exact finite_range_stdExp_eval_of_forall_not_irrational hnot
  have hsub : Set.range (mFourier k) ⊆ mFourier k '' Set.range x := by
    calc Set.range (mFourier k)
        = mFourier k '' Set.univ := Set.image_univ.symm
      _ = mFourier k '' closure (Set.range x) := by rw [hdense.closure_eq]
      _ ⊆ closure (mFourier k '' Set.range x) :=
          image_closure_subset_closure_image (mFourier k).continuous
      _ = mFourier k '' Set.range x := hfin_im.isClosed.closure_eq
  exact infinite_range_mFourier_of_ne_zero hk (hfin_im.subset hsub)

/-! ### Positive and negative sharpness witnesses on `UnitAddTorus (Fin 2)` -/

/-- Positive witness on `UnitAddTorus (Fin 2)`: the polynomial pair
$(P_0(X), P_1(X)) = (\sqrt{2}\,X, \sqrt{2}\,X^2)$ satisfies the multivariate Weyl non-resonance
criterion and therefore has dense range in `UnitAddTorus (Fin 2)`. -/
theorem denseRange_torusMk_sqrt_two_linear_sq :
    DenseRange (fun n : ℕ ↦
      torusMk (fun i : Fin 2 ↦
        (![Polynomial.C √2 * Polynomial.X,
           Polynomial.C √2 * Polynomial.X ^ 2] i).eval (n : ℝ))) := by
  refine denseRange_torusMk_polynomial_eval fun k hk ↦ ?_
  have hsum : (∑ i : Fin 2, Polynomial.C (k i : ℝ) *
        ![Polynomial.C √2 * Polynomial.X, Polynomial.C √2 * Polynomial.X ^ 2] i) =
      Polynomial.C ((k 0 : ℝ) * √2) * Polynomial.X +
      Polynomial.C ((k 1 : ℝ) * √2) * Polynomial.X ^ 2 := by
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, map_mul]; ring
  by_cases hk0 : k 0 = 0
  · have hk1 : k 1 ≠ 0 := fun h1 ↦ hk (funext fun i ↦ by fin_cases i <;> assumption)
    refine ⟨2, by omega, ?_⟩
    rw [hsum, Polynomial.coeff_add, Polynomial.coeff_C_mul_X, Polynomial.coeff_C_mul_X_pow]
    simp only [show (2 : ℕ) ≠ 1 by omega, ↓reduceIte, zero_add]
    exact irrational_sqrt_two.intCast_mul hk1
  · refine ⟨1, le_rfl, ?_⟩
    rw [hsum, Polynomial.coeff_add, Polynomial.coeff_C_mul_X, Polynomial.coeff_C_mul_X_pow]
    simp only [show (1 : ℕ) ≠ 2 by omega, ↓reduceIte, add_zero]
    exact irrational_sqrt_two.intCast_mul hk0

/-- Negative sharpness witness on `UnitAddTorus (Fin 2)`: although both coordinates of
$(P_0(X), P_1(X)) = (\sqrt{2}\,X, \sqrt{2}\,X)$ are individually equidistributed modulo $1$, the
orbit lies in the closed diagonal $\{z \in \mathbb{T}^2 : z_0 = z_1\}$ which misses
`torusMk ![0, 1 / 2]`, so the joint orbit is not dense in `UnitAddTorus (Fin 2)`. -/
theorem not_denseRange_torusMk_sqrt_two_diag :
    ¬ DenseRange (fun n : ℕ ↦
      torusMk (fun i : Fin 2 ↦
        (![Polynomial.C √2 * Polynomial.X,
           Polynomial.C √2 * Polynomial.X] i).eval (n : ℝ))) := by
  intro hdense
  let D : Set (UnitAddTorus (Fin 2)) := {z | z 0 = z 1}
  have hD_closed : IsClosed D := isClosed_eq (continuous_apply 0) (continuous_apply 1)
  have hsub : Set.range (fun n : ℕ ↦
      torusMk (fun i : Fin 2 ↦
        (![Polynomial.C √2 * Polynomial.X,
           Polynomial.C √2 * Polynomial.X] i).eval (n : ℝ))) ⊆ D := by
    rintro _ ⟨n, rfl⟩; simp [D]
  have huniv : (Set.univ : Set (UnitAddTorus (Fin 2))) ⊆ D := by
    rw [← hdense.closure_eq]; exact closure_minimal hsub hD_closed
  have hmem : torusMk ![(0 : ℝ), (1 / 2 : ℝ)] ∈ D := huniv (Set.mem_univ _)
  simp only [D, Set.mem_ofPred_eq, torusMk_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] at hmem
  have hhalf : ((1 / 2 : ℝ) : UnitAddCircle) = 0 := by
    simpa only [QuotientAddGroup.mk_zero] using hmem.symm
  rw [AddCircle.coe_eq_zero_iff] at hhalf
  rcases hhalf with ⟨m, hm⟩; simp only [zsmul_eq_mul, mul_one] at hm
  have h2m : 2 * m = 1 :=
    Int.cast_injective (by push_cast; linarith : ((2 * m : ℤ) : ℝ) = ((1 : ℤ) : ℝ))
  omega

end MultivariateWeyl

end UnitAddTorus

namespace Real

/-! ### One-dimensional Weyl polynomial density corollaries on `UnitAddCircle` -/

private lemma finOne_polynomial_nonresonant {P : Polynomial ℝ}
    (hP : ∃ l : ℕ, 1 ≤ l ∧ Irrational (P.coeff l)) :
    ∀ k : Fin 1 → ℤ, k ≠ 0 →
      ∃ l : ℕ, 1 ≤ l ∧ Irrational ((∑ i : Fin 1, Polynomial.C (k i : ℝ) * P).coeff l) := by
  rcases hP with ⟨l, hl, hIrr⟩
  intro k hk
  have hk0 : k 0 ≠ 0 := fun h0 ↦ hk (funext fun i ↦ by rw [Fin.eq_zero i, h0]; rfl)
  refine ⟨l, hl, ?_⟩
  rw [Fin.sum_univ_one, Polynomial.coeff_C_mul]
  exact hIrr.intCast_mul hk0

private lemma denseRange_unitAddCircle_iff_finOne (f : ℕ → ℝ) :
    DenseRange (fun n : ℕ ↦ ((f n : ℝ) : UnitAddCircle)) ↔
      DenseRange (fun n : ℕ ↦ UnitAddTorus.torusMk (fun _ : Fin 1 ↦ f n)) := by
  let e : UnitAddTorus (Fin 1) ≃ₜ UnitAddCircle := Homeomorph.funUnique (Fin 1) UnitAddCircle
  exact ⟨fun h ↦ e.symm.surjective.denseRange.comp h e.symm.continuous,
    fun h ↦ e.surjective.denseRange.comp h e.continuous⟩

/-- One-dimensional Weyl polynomial density on `UnitAddCircle`: if $P \in \mathbb{R}[X]$ has an
irrational coefficient of degree $\ge 1$, then the image of $\mathbb{N}$ under $P$ modulo $1$ is
dense in `UnitAddCircle`. -/
theorem denseRange_polynomial_eval_unitAddCircle {P : Polynomial ℝ}
    (hP : ∃ l : ℕ, 1 ≤ l ∧ Irrational (P.coeff l)) :
    DenseRange (fun n : ℕ ↦ ((P.eval (n : ℝ) : ℝ) : UnitAddCircle)) :=
  (denseRange_unitAddCircle_iff_finOne _).mpr <|
    UnitAddTorus.denseRange_torusMk_polynomial_eval (P := fun _ : Fin 1 ↦ P)
      (finOne_polynomial_nonresonant hP)

/-- Complete characterization of dense polynomial orbits in `UnitAddCircle`:
`n ↦ ((P.eval (n : ℝ) : ℝ) : UnitAddCircle)` has dense range if and only if $P$ has an irrational
coefficient of degree $\ge 1$. -/
theorem denseRange_polynomial_eval_unitAddCircle_iff (P : Polynomial ℝ) :
    DenseRange (fun n : ℕ ↦ ((P.eval (n : ℝ) : ℝ) : UnitAddCircle)) ↔
      ∃ l : ℕ, 1 ≤ l ∧ Irrational (P.coeff l) := by
  refine ⟨fun hdense ↦ ?_, denseRange_polynomial_eval_unitAddCircle⟩
  have h1 := (denseRange_unitAddCircle_iff_finOne _).mp hdense
  have hcond := (UnitAddTorus.denseRange_torusMk_polynomial_eval_iff (fun _ : Fin 1 ↦ P)).mp h1
    (fun _ ↦ 1) (fun h0 ↦ one_ne_zero (congr_fun h0 0))
  simpa only [Fin.sum_univ_one, Int.cast_one, map_one, one_mul] using hcond

/-- Positive-integer Weyl polynomial density on `UnitAddCircle`: if $P \in \mathbb{R}[X]$ has an
irrational coefficient of degree $\ge 1$, then $\{P(n) \bmod 1 : n \in \mathbb{N}^+\}$ is dense
in `UnitAddCircle`. -/
theorem dense_image_pnat_polynomial_eval_unitAddCircle {P : Polynomial ℝ}
    (hP : ∃ l : ℕ, 1 ≤ l ∧ Irrational (P.coeff l)) :
    Dense {x : UnitAddCircle | ∃ n : ℕ+, x = ((P.eval ((n : ℕ) : ℝ) : ℝ) : UnitAddCircle)} := by
  have hshift : DenseRange (fun n : ℕ ↦ ((P.eval ((n + 1 : ℕ) : ℝ) : ℝ) : UnitAddCircle)) :=
    (denseRange_unitAddCircle_iff_finOne _).mpr <|
      UnitAddTorus.denseRange_torusMk_polynomial_eval_shift (P := fun _ : Fin 1 ↦ P)
        (finOne_polynomial_nonresonant hP) 1
  have hset : Set.range (fun n : ℕ ↦ ((P.eval ((n + 1 : ℕ) : ℝ) : ℝ) : UnitAddCircle)) =
      {x : UnitAddCircle | ∃ n : ℕ+, x = ((P.eval ((n : ℕ) : ℝ) : ℝ) : UnitAddCircle)} := by
    ext x; simp only [Set.mem_range, Set.mem_ofPred_eq]
    refine ⟨fun ⟨n, hn⟩ ↦ ⟨⟨n + 1, Nat.succ_pos n⟩, hn.symm⟩, fun ⟨n, hn⟩ ↦ ?_⟩
    exact ⟨(n : ℕ) - 1, by rw [Nat.sub_add_cancel n.pos, hn]⟩
  rwa [DenseRange, hset] at hshift

end Real
