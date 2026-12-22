/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Fourier.LuxemburgKorevaar.Distance
public import PaperLib.Analysis.InnerProductSpace.ExactSystem
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Luxemburg--Korevaar Biorthogonal Duals and Half-Plane Dirichlet Series

This module constructs the canonical biorthogonal dual family $\{r_n\}_{n \in \mathbb{N}} \subset
\mathcal{H}_\Lambda(a, b)$ of the exponential system $\{e^{\Lambda_n t}\}_{n \in \mathbb{N}}$ in
$L^2((a, b), \mathbb{C})$ under the Luxemburg--Korevaar exponent condition
(`MeasureTheory.IsMuntzExpCondition`), proves exponential norm decay of the dual vectors, and
establishes Luxemburg--Korevaar's (1971, Theorem 8.2) characterization of closed exponential spans
$\mathcal{H}_{\Lambda, S}(a, b)$ via half-plane Dirichlet series on $\{\mathrm{Re}\,z < b\}$:
1. **Canonical biorthogonal duals** (`MeasureTheory.expIntervalDual`):
   orthogonal remainder normalization $r_n = \|w_n\|^{-2} w_n$ ($w_n = e_{\Lambda_n} -
   P_{V_n} e_{\Lambda_n}$, $V_n = \mathcal{H}_{\Lambda, \mathbb{N} \setminus \{n\}}(a, b)$),
   membership $r_n \in \mathcal{H}_\Lambda(a, b)$, biorthogonality, vanishing against
   $\mathcal{H}_{\Lambda, S}(a, b)$ for $n \notin S$, and exponential norm bound
   $\|r_n\|_{L^2(a, b)} \le M_\varepsilon e^{(-b + \varepsilon)\Lambda_n}$.
2. **Half-plane Dirichlet series characterization**
   (`MeasureTheory.IsHalfPlaneDirichletSeries`, `MeasureTheory.mem_expIntervalSubSpanClosure_iff`,
   `MeasureTheory.mem_expIntervalSpanClosure_iff`):
   $f \in \mathcal{H}_{\Lambda, S}(a, b)$ ($S \subseteq \mathbb{N}$) if and only if $f$ agrees
   almost everywhere on $(a, b)$ with an analytic function $g(z) = \sum_{n=0}^\infty c_n
   e^{\Lambda_n z}$ on $\{\mathrm{Re}\,z < b\}$ ($c_n = 0$ for $n \notin S$) converging
   uniformly on compact subsets.
3. **Witnesses**: explicit quadratic-exponent membership (`luxemburgKorevaar_dirichlet_witness`)
   and non-membership (`not_mem_expIntervalSpanClosure_one_sub_witness`).

## Main declarations

* `MeasureTheory.expIntervalDual`, `MeasureTheory.expIntervalDual_def`,
  `MeasureTheory.IsHalfPlaneDirichletSeries`, `MeasureTheory.isHalfPlaneDirichletSeries_def`,
  `MeasureTheory.isHalfPlaneDirichletSeries_iff`
* `MeasureTheory.expIntervalDual_mem_expIntervalSpanClosure`,
  `MeasureTheory.expIntervalDual_inner_expIntervalLp`,
  `MeasureTheory.expIntervalLp_inner_expIntervalDual`,
  `MeasureTheory.isBiorthogonal_expIntervalLp_expIntervalDual`,
  `MeasureTheory.expIntervalDual_inner_eq_zero_of_notMem`,
  `MeasureTheory.norm_expIntervalDual_le`
* `MeasureTheory.mem_expIntervalSubSpanClosure_iff`,
  `MeasureTheory.mem_expIntervalSpanClosure_iff`,
  `MeasureTheory.luxemburgKorevaar_dirichlet_witness`,
  `MeasureTheory.not_mem_expIntervalSpanClosure_one_sub_witness`

## References

* Elias Zikkos, Gajath Gunatillake, *Hereditary completeness of Exponential systems
  $\{e^{\lambda_n t}\}_{n=1}^{\infty}$ in their closed span in $L^2 (a, b)$ and Spectral
  Synthesis*, arXiv:2401.01132 (2024) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Filter Set Topology
open scoped InnerProductSpace

namespace MeasureTheory

/-! ### 1. Biorthogonal Duals and Half-Plane Dirichlet Series -/

section BiorthogonalDualAndDirichletDefs

/-- The `n`-th canonical biorthogonal dual vector `r_n` of the exponential system
`{expIntervalLp a b (Λ k)}` in `L²((a, b), ℂ)`, defined by normalizing the orthogonal remainder
`e_{Λ n} - P_{V_n} e_{Λ n}` onto `V_n = expIntervalSubSpanClosure a b Λ {k | k ≠ n}` by its
squared `L²` norm. -/
@[expose]
def expIntervalDual (a b : ℝ) (Λ : ℕ → ℝ) (n : ℕ) :
    Lp ℂ 2 (volume.restrict (Set.Ioo a b)) :=
  let V : Submodule ℂ (Lp ℂ 2 (volume.restrict (Set.Ioo a b))) :=
    expIntervalSubSpanClosure a b Λ {k : ℕ | k ≠ n}
  have : CompleteSpace V := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  let w : Lp ℂ 2 (volume.restrict (Set.Ioo a b)) :=
    expIntervalLp a b (Λ n) - V.starProjection (expIntervalLp a b (Λ n))
  (((‖w‖ ^ 2 : ℝ) : ℂ))⁻¹ • w

/-- Definitional unfolding of `MeasureTheory.expIntervalDual`. -/
theorem expIntervalDual_def (a b : ℝ) (Λ : ℕ → ℝ) (n : ℕ) :
    expIntervalDual a b Λ n =
      let V : Submodule ℂ (Lp ℂ 2 (volume.restrict (Set.Ioo a b))) :=
        expIntervalSubSpanClosure a b Λ {k : ℕ | k ≠ n}
      have : CompleteSpace V := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
      let w : Lp ℂ 2 (volume.restrict (Set.Ioo a b)) :=
        expIntervalLp a b (Λ n) - V.starProjection (expIntervalLp a b (Λ n))
      (((‖w‖ ^ 2 : ℝ) : ℂ))⁻¹ • w := rfl

/-- Predicate stating that `g : ℂ → ℂ` is analytic on the open left half-plane `{z | z.re < b}`
and equals the limit of the Dirichlet partial sums `∑ n ∈ Finset.range N, c n * exp (Λ n * z)`
uniformly on every compact subset `K ⊆ {z | z.re < b}`. -/
@[expose]
def IsHalfPlaneDirichletSeries (b : ℝ) (Λ : ℕ → ℝ) (c : ℕ → ℂ) (g : ℂ → ℂ) : Prop :=
  AnalyticOnNhd ℂ g {z : ℂ | z.re < b} ∧
    ∀ K : Set ℂ, IsCompact K → K ⊆ {z : ℂ | z.re < b} →
      TendstoUniformlyOn
        (fun N : ℕ ↦ fun z : ℂ ↦ ∑ n ∈ Finset.range N, c n * Complex.exp ((Λ n : ℂ) * z))
        g atTop K

/-- Definitional unfolding of `MeasureTheory.IsHalfPlaneDirichletSeries`. -/
theorem isHalfPlaneDirichletSeries_def (b : ℝ) (Λ : ℕ → ℝ) (c : ℕ → ℂ) (g : ℂ → ℂ) :
    IsHalfPlaneDirichletSeries b Λ c g =
      (AnalyticOnNhd ℂ g {z : ℂ | z.re < b} ∧
        ∀ K : Set ℂ, IsCompact K → K ⊆ {z : ℂ | z.re < b} →
          TendstoUniformlyOn
            (fun N : ℕ ↦ fun z : ℂ ↦ ∑ n ∈ Finset.range N, c n * Complex.exp ((Λ n : ℂ) * z))
            g atTop K) := rfl

/-- Characterization of `MeasureTheory.IsHalfPlaneDirichletSeries`. -/
theorem isHalfPlaneDirichletSeries_iff (b : ℝ) (Λ : ℕ → ℝ) (c : ℕ → ℂ) (g : ℂ → ℂ) :
    IsHalfPlaneDirichletSeries b Λ c g ↔
      AnalyticOnNhd ℂ g {z : ℂ | z.re < b} ∧
        ∀ K : Set ℂ, IsCompact K → K ⊆ {z : ℂ | z.re < b} →
          TendstoUniformlyOn
            (fun N : ℕ ↦ fun z : ℂ ↦ ∑ n ∈ Finset.range N, c n * Complex.exp ((Λ n : ℂ) * z))
            g atTop K := Iff.rfl

end BiorthogonalDualAndDirichletDefs

/-! ### 2. Properties of the Biorthogonal Dual Family -/

section BiorthogonalDualProperties

private lemma dual_remainder_mem_span (a b : ℝ) (Λ : ℕ → ℝ) (n : ℕ) :
    let V : Submodule ℂ (Lp ℂ 2 (volume.restrict (Set.Ioo a b))) :=
      expIntervalSubSpanClosure a b Λ {k : ℕ | k ≠ n}
    have : CompleteSpace V := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
    expIntervalLp a b (Λ n) - V.starProjection (expIntervalLp a b (Λ n)) ∈
      expIntervalSpanClosure a b Λ := by
  let V : Submodule ℂ (Lp ℂ 2 (volume.restrict (Set.Ioo a b))) :=
    expIntervalSubSpanClosure a b Λ {k : ℕ | k ≠ n}
  have : CompleteSpace V := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  have hV_le : V ≤ expIntervalSpanClosure a b Λ := by
    rw [← expIntervalSubSpanClosure_univ]
    exact expIntervalSubSpanClosure_mono (Set.subset_univ _)
  have he_mem := expIntervalLp_mem_expIntervalSpanClosure a b Λ n
  have hproj_mem : V.starProjection (expIntervalLp a b (Λ n)) ∈ expIntervalSpanClosure a b Λ :=
    hV_le (V.starProjection_apply_mem _)
  exact Submodule.sub_mem _ he_mem hproj_mem

private lemma dual_remainder_ne_zero {a b : ℝ} (hab : a < b) {Λ : ℕ → ℝ}
    (hΛ : IsMuntzExpCondition Λ) (n : ℕ) :
    let V : Submodule ℂ (Lp ℂ 2 (volume.restrict (Set.Ioo a b))) :=
      expIntervalSubSpanClosure a b Λ {k : ℕ | k ≠ n}
    have : CompleteSpace V := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
    expIntervalLp a b (Λ n) - V.starProjection (expIntervalLp a b (Λ n)) ≠ 0 := by
  let V : Submodule ℂ (Lp ℂ 2 (volume.restrict (Set.Ioo a b))) :=
    expIntervalSubSpanClosure a b Λ {k : ℕ | k ≠ n}
  have : CompleteSpace V := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  obtain ⟨m, hm, hdist⟩ := luxemburgKorevaar_dist_ge hab hΛ zero_lt_one
  have hlow := hdist n _ (V.starProjection_apply_mem (expIntervalLp a b (Λ n)))
  have hpos_low : 0 < m * Real.exp ((b - 1) * Λ n) := mul_pos hm (Real.exp_pos _)
  exact norm_pos_iff.mp (lt_of_lt_of_le hpos_low hlow)

/-- Every dual vector `expIntervalDual a b Λ n` lies in the closed exponential span
`expIntervalSpanClosure a b Λ`. -/
theorem expIntervalDual_mem_expIntervalSpanClosure (a b : ℝ) (Λ : ℕ → ℝ) (n : ℕ) :
    expIntervalDual a b Λ n ∈ expIntervalSpanClosure a b Λ := by
  rw [expIntervalDual_def]
  exact Submodule.smul_mem _ _ (dual_remainder_mem_span a b Λ n)

/-- Left biorthogonality: `⟪expIntervalDual a b Λ n, expIntervalLp a b (Λ k)⟫_ℂ` equals `1` if
`k = n` and `0` otherwise. -/
theorem expIntervalDual_inner_expIntervalLp {a b : ℝ} (hab : a < b) {Λ : ℕ → ℝ}
    (hΛ : IsMuntzExpCondition Λ) (n k : ℕ) :
    ⟪expIntervalDual a b Λ n, expIntervalLp a b (Λ k)⟫_ℂ =
      if k = n then (1 : ℂ) else 0 := by
  let V : Submodule ℂ (Lp ℂ 2 (volume.restrict (Set.Ioo a b))) :=
    expIntervalSubSpanClosure a b Λ {j : ℕ | j ≠ n}
  have : CompleteSpace V := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  let Φ : Lp ℂ 2 (volume.restrict (Set.Ioo a b)) := V.starProjection (expIntervalLp a b (Λ n))
  let w : Lp ℂ 2 (volume.restrict (Set.Ioo a b)) := expIntervalLp a b (Λ n) - Φ
  have hw_orth : w ∈ Vᗮ := V.sub_starProjection_mem_orthogonal (expIntervalLp a b (Λ n))
  have hw_ne : w ≠ 0 := dual_remainder_ne_zero hab hΛ n
  have hnorm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  change ⟪(((‖w‖ ^ 2 : ℝ) : ℂ))⁻¹ • w, expIntervalLp a b (Λ k)⟫_ℂ = _
  rw [inner_smul_left]
  have hconj : starRingEnd ℂ (((‖w‖ ^ 2 : ℝ) : ℂ)⁻¹) = (((‖w‖ ^ 2 : ℝ) : ℂ)⁻¹) := by
    simp [Complex.conj_ofReal]
  rw [hconj]
  by_cases hkn : k = n
  · subst hkn
    have hΦ_orth : ⟪w, Φ⟫_ℂ = 0 :=
      inner_eq_zero_symm.mp
        ((Submodule.mem_orthogonal V w).mp hw_orth Φ (V.starProjection_apply_mem _))
    have hwe : ⟪w, expIntervalLp a b (Λ k)⟫_ℂ = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
      have hdecomp : expIntervalLp a b (Λ k) = w + Φ := by dsimp only [w, Φ]; abel
      rw [hdecomp, inner_add_right, hΦ_orth, add_zero, inner_self_eq_norm_sq_to_K]
      simp
    have hsq_ne : ((‖w‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 hnorm_pos.ne')
    rw [hwe, inv_mul_cancel₀ hsq_ne]
    simp
  · have hek_mem : expIntervalLp a b (Λ k) ∈ V :=
      expIntervalLp_mem_expIntervalSubSpanClosure a b Λ (by simpa using hkn)
    have hwek : ⟪w, expIntervalLp a b (Λ k)⟫_ℂ = 0 :=
      inner_eq_zero_symm.mp ((Submodule.mem_orthogonal V w).mp hw_orth _ hek_mem)
    simp [hkn, hwek]

/-- Right biorthogonality: `⟪expIntervalLp a b (Λ k), expIntervalDual a b Λ n⟫_ℂ` equals `1` if
`k = n` and `0` otherwise. -/
theorem expIntervalLp_inner_expIntervalDual {a b : ℝ} (hab : a < b) {Λ : ℕ → ℝ}
    (hΛ : IsMuntzExpCondition Λ) (k n : ℕ) :
    ⟪expIntervalLp a b (Λ k), expIntervalDual a b Λ n⟫_ℂ =
      if k = n then (1 : ℂ) else 0 := by
  rw [← inner_conj_symm, expIntervalDual_inner_expIntervalLp hab hΛ n k]
  by_cases hkn : k = n
  · subst hkn; simp
  · simp [hkn]

/-- The exponential system and its canonical duals form a biorthogonal pair in `L²((a, b), ℂ)`. -/
theorem isBiorthogonal_expIntervalLp_expIntervalDual {a b : ℝ} (hab : a < b) {Λ : ℕ → ℝ}
    (hΛ : IsMuntzExpCondition Λ) :
    InnerProductSpace.IsBiorthogonal ℂ (fun n : ℕ ↦ expIntervalLp a b (Λ n))
      (expIntervalDual a b Λ) := by
  rw [InnerProductSpace.isBiorthogonal_iff_ite]
  intro k n
  convert expIntervalLp_inner_expIntervalDual hab hΛ k n

/-- If `n ∉ S`, then `expIntervalDual a b Λ n` is orthogonal to every element of
`expIntervalSubSpanClosure a b Λ S`. -/
theorem expIntervalDual_inner_eq_zero_of_notMem {a b : ℝ} {Λ : ℕ → ℝ} {S : Set ℕ} {n : ℕ}
    (hn : n ∉ S) {f : Lp ℂ 2 (volume.restrict (Set.Ioo a b))}
    (hf : f ∈ expIntervalSubSpanClosure a b Λ S) :
    ⟪expIntervalDual a b Λ n, f⟫_ℂ = 0 := by
  let V : Submodule ℂ (Lp ℂ 2 (volume.restrict (Set.Ioo a b))) :=
    expIntervalSubSpanClosure a b Λ {k : ℕ | k ≠ n}
  have : CompleteSpace V := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  let w : Lp ℂ 2 (volume.restrict (Set.Ioo a b)) :=
    expIntervalLp a b (Λ n) - V.starProjection (expIntervalLp a b (Λ n))
  have hw_orth : w ∈ Vᗮ := V.sub_starProjection_mem_orthogonal (expIntervalLp a b (Λ n))
  have hS_sub : S ⊆ {k : ℕ | k ≠ n} := fun k hk hkn ↦ hn (hkn ▸ hk)
  have hfV : f ∈ V := expIntervalSubSpanClosure_mono hS_sub hf
  have hwf : ⟪w, f⟫_ℂ = 0 :=
    inner_eq_zero_symm.mp ((Submodule.mem_orthogonal V w).mp hw_orth f hfV)
  change ⟪(((‖w‖ ^ 2 : ℝ) : ℂ))⁻¹ • w, f⟫_ℂ = 0
  rw [inner_smul_left, hwf, mul_zero]

/-- Exponential norm decay of the canonical biorthogonal dual vectors: for every `ε > 0`, there
exists `M > 0` independent of `n` with `‖expIntervalDual a b Λ n‖ ≤ M * exp ((-b + ε) * Λ n)`. -/
theorem norm_expIntervalDual_le {a b : ℝ} (hab : a < b) {Λ : ℕ → ℝ}
    (hΛ : IsMuntzExpCondition Λ) {ε : ℝ} (hε : 0 < ε) :
    ∃ M > 0, ∀ n : ℕ, ‖expIntervalDual a b Λ n‖ ≤ M * Real.exp ((-b + ε) * Λ n) := by
  obtain ⟨m, hm, hdist⟩ := luxemburgKorevaar_dist_ge hab hΛ hε
  refine ⟨m⁻¹, inv_pos.mpr hm, fun n ↦ ?_⟩
  let V : Submodule ℂ (Lp ℂ 2 (volume.restrict (Set.Ioo a b))) :=
    expIntervalSubSpanClosure a b Λ {k : ℕ | k ≠ n}
  have : CompleteSpace V := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  let w : Lp ℂ 2 (volume.restrict (Set.Ioo a b)) :=
    expIntervalLp a b (Λ n) - V.starProjection (expIntervalLp a b (Λ n))
  have hw_ne : w ≠ 0 := dual_remainder_ne_zero hab hΛ n
  have hnorm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  have hlow : m * Real.exp ((b - ε) * Λ n) ≤ ‖w‖ :=
    hdist n _ (V.starProjection_apply_mem (expIntervalLp a b (Λ n)))
  have hnorm_dual : ‖expIntervalDual a b Λ n‖ = ‖w‖⁻¹ := by
    change ‖(((‖w‖ ^ 2 : ℝ) : ℂ))⁻¹ • w‖ = ‖w‖⁻¹
    rw [norm_smul, norm_inv, Complex.norm_of_nonneg (sq_nonneg _), sq, mul_inv, mul_assoc,
      inv_mul_cancel₀ hnorm_pos.ne', mul_one]
  rw [hnorm_dual]
  have hm_pos : 0 < m * Real.exp ((b - ε) * Λ n) := mul_pos hm (Real.exp_pos _)
  calc ‖w‖⁻¹ ≤ (m * Real.exp ((b - ε) * Λ n))⁻¹ := inv_anti₀ hm_pos hlow
    _ = m⁻¹ * Real.exp ((-b + ε) * Λ n) := by
        rw [mul_inv, ← Real.exp_neg]
        congr 2; ring

end BiorthogonalDualProperties

/-! ### 3. The Luxemburg--Korevaar Half-Plane Dirichlet Series Characterization -/

section DirichletSpanTheorem

private lemma coeFn_finset_sum_expIntervalLp (a b : ℝ) (Λ : ℕ → ℝ) (F : Finset ℕ) (d : ℕ → ℂ) :
    ((∑ n ∈ F, d n • expIntervalLp a b (Λ n) :
        Lp ℂ 2 (volume.restrict (Set.Ioo a b))) : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioo a b)]
      fun t : ℝ ↦ ∑ n ∈ F, d n * Complex.exp ((Λ n : ℂ) * (t : ℂ)) := by
  induction F using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      filter_upwards [Lp.coeFn_zero ℂ 2 (volume.restrict (Set.Ioo a b))] with t ht
      rw [ht]; rfl
  | @insert n F hn ih =>
      rw [Finset.sum_insert hn]
      filter_upwards [Lp.coeFn_add (d n • expIntervalLp a b (Λ n))
          (∑ m ∈ F, d m • expIntervalLp a b (Λ m)),
        Lp.coeFn_smul (d n) (expIntervalLp a b (Λ n)),
        coeFn_expIntervalLp_ae a b (Λ n), ih] with t hadd hsmul hexp hih
      rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, hexp,
        expIntervalFun_eq_cexp, hih, Finset.sum_insert hn]

private lemma norm_dual_coeff_exp_le {a b A : ℝ} (hab : a < b) (hAb : A < b) {Λ : ℕ → ℝ}
    (hΛ : IsMuntzExpCondition Λ) :
    ∃ M > 0, ∀ (h : Lp ℂ 2 (volume.restrict (Set.Ioo a b))) (n : ℕ) (z : ℂ),
      z.re ≤ A →
        ‖⟪expIntervalDual a b Λ n, h⟫_ℂ * Complex.exp ((Λ n : ℂ) * z)‖ ≤
          (M * ‖h‖) * Real.exp (-((b - A) / 2) * Λ n) := by
  have hε : 0 < (b - A) / 2 := by linarith
  obtain ⟨M, hM, hbd⟩ := norm_expIntervalDual_le hab hΛ hε
  refine ⟨M, hM, fun h n z hz ↦ ?_⟩
  have hcs : ‖⟪expIntervalDual a b Λ n, h⟫_ℂ‖ ≤ M * Real.exp ((-b + (b - A) / 2) * Λ n) * ‖h‖ :=
    (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hbd n) (norm_nonneg _))
  have hexp_norm : ‖Complex.exp ((Λ n : ℂ) * z)‖ ≤ Real.exp (Λ n * A) := by
    rw [Complex.norm_exp]
    refine Real.exp_le_exp.mpr ?_
    have hre : ((Λ n : ℂ) * z).re = Λ n * z.re := by simp [Complex.mul_re]
    rw [hre]
    exact mul_le_mul_of_nonneg_left hz (hΛ.pos n).le
  rw [norm_mul]
  calc ‖⟪expIntervalDual a b Λ n, h⟫_ℂ‖ * ‖Complex.exp ((Λ n : ℂ) * z)‖
      ≤ (M * Real.exp ((-b + (b - A) / 2) * Λ n) * ‖h‖) * Real.exp (Λ n * A) :=
        mul_le_mul hcs hexp_norm (norm_nonneg _) (by positivity)
    _ = (M * ‖h‖) * (Real.exp ((-b + (b - A) / 2) * Λ n) * Real.exp (Λ n * A)) := by ring
    _ = (M * ‖h‖) * Real.exp (-((b - A) / 2) * Λ n) := by
        rw [← Real.exp_add]
        congr 2; ring

private lemma dirichlet_series_compact_uniform {a b : ℝ} (hab : a < b) {Λ : ℕ → ℝ}
    (hΛ : IsMuntzExpCondition Λ) (c : ℕ → ℂ)
    (hc_bd : ∃ f : Lp ℂ 2 (volume.restrict (Set.Ioo a b)),
      ∀ n : ℕ, c n = ⟪expIntervalDual a b Λ n, f⟫_ℂ) :
    IsHalfPlaneDirichletSeries b Λ c
      (fun z : ℂ ↦ ∑' n : ℕ, c n * Complex.exp ((Λ n : ℂ) * z)) := by
  obtain ⟨f, hcf⟩ := hc_bd
  let F : ℕ → ℂ → ℂ := fun N z ↦ ∑ n ∈ Finset.range N, c n * Complex.exp ((Λ n : ℂ) * z)
  let g : ℂ → ℂ := fun z ↦ ∑' n : ℕ, c n * Complex.exp ((Λ n : ℂ) * z)
  have hunif : ∀ K : Set ℂ, IsCompact K → K ⊆ {z : ℂ | z.re < b} →
      TendstoUniformlyOn F g atTop K := fun K hK hKb ↦ by
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · exact tendstoUniformlyOn_empty
    · obtain ⟨z₀, hz₀K, hz₀max⟩ := hK.exists_isMaxOn hKne Complex.continuous_re.continuousOn
      have hAb : z₀.re < b := hKb hz₀K
      have hε : 0 < (b - z₀.re) / 2 := by linarith
      obtain ⟨M, _, hMbd⟩ := norm_dual_coeff_exp_le hab hAb hΛ
      have hu : Summable (fun n : ℕ ↦ (M * ‖f‖) * Real.exp (-((b - z₀.re) / 2) * Λ n)) :=
        (hΛ.summable_exp_neg_mul hε).mul_left (M * ‖f‖)
      refine tendstoUniformlyOn_tsum_nat hu fun n z hzK ↦ ?_
      rw [hcf n]
      exact hMbd f n z (hz₀max hzK)
  have hopen : IsOpen {z : ℂ | z.re < b} := isOpen_lt Complex.continuous_re continuous_const
  have hloc : TendstoLocallyUniformlyOn F g atTop {z : ℂ | z.re < b} :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact hopen).mpr fun K hKb hK ↦ hunif K hK hKb
  have hFdiff : ∀ᶠ N in atTop, DifferentiableOn ℂ (F N) {z : ℂ | z.re < b} :=
    Eventually.of_forall fun N ↦ (by
      dsimp only [F]
      fun_prop : Differentiable ℂ (F N)).differentiableOn
  have hdiff : DifferentiableOn ℂ g {z : ℂ | z.re < b} :=
    hloc.differentiableOn hFdiff hopen
  exact ⟨hdiff.analyticOnNhd hopen, hunif⟩

private lemma sq_sub_norm_integral_le_of_mem_span {a b b' : ℝ} (hab' : a < b') (hb'b : b' < b)
    {Λ : ℕ → ℝ} (hΛ : IsMuntzExpCondition Λ) (f : Lp ℂ 2 (volume.restrict (Set.Ioo a b)))
    {g : ℂ → ℂ} (hg_eq : g = fun z : ℂ ↦ ∑' n : ℕ,
      ⟪expIntervalDual a b Λ n, f⟫_ℂ * Complex.exp ((Λ n : ℂ) * z))
    (hg_series : IsHalfPlaneDirichletSeries b Λ (fun n : ℕ ↦ ⟪expIntervalDual a b Λ n, f⟫_ℂ) g) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h ∈ Submodule.span ℂ (Set.range fun n : ℕ ↦ expIntervalLp a b (Λ n)),
      ∫ t : ℝ in Set.Ioo a b', ‖(f : ℝ → ℂ) t - g (t : ℂ)‖ ^ 2 ≤ C * ‖f - h‖ ^ 2 := by
  have hab : a < b := hab'.trans hb'b
  have hε : 0 < (b - b') / 2 := by linarith
  obtain ⟨M, _, hMbd⟩ := norm_dual_coeff_exp_le hab hb'b hΛ
  have hu_sum : Summable (fun n : ℕ ↦ M * Real.exp (-((b - b') / 2) * Λ n)) :=
    (hΛ.summable_exp_neg_mul hε).mul_left M
  let B : ℝ := ∑' n : ℕ, M * Real.exp (-((b - b') / 2) * Λ n)
  have hB_nn : 0 ≤ B := tsum_nonneg fun _ ↦ by positivity
  refine ⟨2 + 2 * B ^ 2 * (b' - a), by positivity, fun h hh_span ↦ ?_⟩
  obtain ⟨d, hd_eq⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hh_span
  have hh_eq_sum : h = ∑ n ∈ d.support, d n • expIntervalLp a b (Λ n) := hd_eq.symm
  let dh : ℕ → ℂ := fun n ↦ ⟪expIntervalDual a b Λ n, h⟫_ℂ
  have hdh_eval : ∀ k : ℕ, dh k = if k ∈ d.support then d k else 0 := fun k ↦ by
    dsimp only [dh]
    rw [hh_eq_sum, inner_sum]
    have hterm : ∀ n ∈ d.support, ⟪expIntervalDual a b Λ k, d n • expIntervalLp a b (Λ n)⟫_ℂ =
        if n = k then d k else 0 := fun n _ ↦ by
      rw [inner_smul_right, expIntervalDual_inner_expIntervalLp hab hΛ k n]
      by_cases hnk : n = k
      · subst hnk; simp
      · simp [hnk]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  have h_ae_sub : ((f - h : Lp ℂ 2 (volume.restrict (Set.Ioo a b))) : ℝ → ℂ) =ᵐ[
      volume.restrict (Set.Ioo a b')] fun t : ℝ ↦ (f : ℝ → ℂ) t - (h : ℝ → ℂ) t :=
    ae_restrict_of_ae_restrict_of_subset (Set.Ioo_subset_Ioo_right hb'b.le) (Lp.coeFn_sub f h)
  have hh_ae : (h : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioo a b')] fun t : ℝ ↦
      ∑' n : ℕ, dh n * Complex.exp ((Λ n : ℂ) * (t : ℂ)) := by
    have hh_ae0 := ae_restrict_of_ae_restrict_of_subset (Set.Ioo_subset_Ioo_right hb'b.le)
      (coeFn_finset_sum_expIntervalLp a b Λ d.support d)
    filter_upwards [hh_ae0] with t ht
    rw [← hh_eq_sum] at ht
    rw [ht]
    have hts : ∑' n : ℕ, dh n * Complex.exp ((Λ n : ℂ) * (t : ℂ)) =
        ∑ n ∈ d.support, dh n * Complex.exp ((Λ n : ℂ) * (t : ℂ)) := by
      refine tsum_eq_sum fun n hn ↦ ?_
      simp [hdh_eval n, hn]
    rw [hts]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    simp [hdh_eval n, hn]
  have hpt_bd : ∀ t ∈ Set.Ioo a b',
      ‖(∑' n : ℕ, dh n * Complex.exp ((Λ n : ℂ) * (t : ℂ))) - g (t : ℂ)‖ ≤ B * ‖f - h‖ :=
    fun t ht ↦ by
    have hts_h : Summable (fun n : ℕ ↦ dh n * Complex.exp ((Λ n : ℂ) * (t : ℂ))) := by
      refine summable_of_ne_finset_zero (s := d.support) fun n hn ↦ ?_
      simp [hdh_eval n, hn]
    have hts_f : Summable (fun n : ℕ ↦
        ⟪expIntervalDual a b Λ n, f⟫_ℂ * Complex.exp ((Λ n : ℂ) * (t : ℂ))) := by
      have hu_f : Summable (fun n : ℕ ↦ (M * ‖f‖) * Real.exp (-((b - b') / 2) * Λ n)) :=
        (hΛ.summable_exp_neg_mul hε).mul_left (M * ‖f‖)
      refine Summable.of_norm_bounded hu_f fun n ↦ ?_
      exact hMbd f n (t : ℂ) (by simpa using ht.2.le)
    have hdiff_tsum : (∑' n : ℕ, dh n * Complex.exp ((Λ n : ℂ) * (t : ℂ))) - g (t : ℂ) =
        ∑' n : ℕ, ⟪expIntervalDual a b Λ n, h - f⟫_ℂ * Complex.exp ((Λ n : ℂ) * (t : ℂ)) := by
      rw [hg_eq, ← hts_h.tsum_sub hts_f]
      refine tsum_congr fun n ↦ ?_
      dsimp only [dh]
      rw [← sub_mul, ← inner_sub_right]
    have hterm_bd : ∀ n : ℕ,
        ‖⟪expIntervalDual a b Λ n, h - f⟫_ℂ * Complex.exp ((Λ n : ℂ) * (t : ℂ))‖ ≤
          (M * Real.exp (-((b - b') / 2) * Λ n)) * ‖f - h‖ := fun n ↦ by
      have h1 := hMbd (h - f) n (t : ℂ) (by simpa using ht.2.le)
      rw [norm_sub_rev] at h1
      linarith
    have hsum_diff : Summable (fun n : ℕ ↦
        ‖⟪expIntervalDual a b Λ n, h - f⟫_ℂ * Complex.exp ((Λ n : ℂ) * (t : ℂ))‖) :=
      (hu_sum.mul_right ‖f - h‖).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_bd
    rw [hdiff_tsum]
    calc ‖∑' n : ℕ, ⟪expIntervalDual a b Λ n, h - f⟫_ℂ * Complex.exp ((Λ n : ℂ) * (t : ℂ))‖
        ≤ ∑' n : ℕ, ‖⟪expIntervalDual a b Λ n, h - f⟫_ℂ * Complex.exp ((Λ n : ℂ) * (t : ℂ))‖ :=
          norm_tsum_le_tsum_norm hsum_diff
      _ ≤ ∑' n : ℕ, (M * Real.exp (-((b - b') / 2) * Λ n)) * ‖f - h‖ :=
          hsum_diff.tsum_le_tsum hterm_bd (hu_sum.mul_right ‖f - h‖)
      _ = B * ‖f - h‖ := tsum_mul_right
  have hg_cont : ContinuousOn (fun t : ℝ ↦ g (t : ℂ)) (Set.Icc a b') := by
    have hcont_g : ContinuousOn g {z : ℂ | z.re < b} := hg_series.1.continuousOn
    refine hcont_g.comp Complex.continuous_ofReal.continuousOn fun t ht ↦ ?_
    simp only [Set.mem_ofPred_eq, Complex.ofReal_re]
    exact ht.2.trans_lt hb'b
  have hg_mem : MemLp (fun t : ℝ ↦ g (t : ℂ)) 2 (volume.restrict (Set.Ioo a b')) := by
    have hae : AEStronglyMeasurable (fun t : ℝ ↦ g (t : ℂ)) (volume.restrict (Set.Ioo a b')) :=
      (hg_cont.mono Set.Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
    rw [memLp_two_iff_integrable_sq_norm hae]
    have hcont_sq : ContinuousOn (fun t : ℝ ↦ ‖g (t : ℂ)‖ ^ 2) (Set.Icc a b') :=
      (hg_cont.norm.pow 2)
    exact (hcont_sq.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
  have hf_mem : MemLp (f : ℝ → ℂ) 2 (volume.restrict (Set.Ioo a b')) :=
    (Lp.memLp f).mono_measure (Measure.restrict_mono (Set.Ioo_subset_Ioo_right hb'b.le) (le_refl _))
  have hfg_int : IntegrableOn (fun t : ℝ ↦ ‖(f : ℝ → ℂ) t - g (t : ℂ)‖ ^ 2)
      (Set.Ioo a b') volume :=
    (memLp_two_iff_integrable_sq_norm (hf_mem.sub hg_mem).aestronglyMeasurable).mp
      (hf_mem.sub hg_mem)
  have hfh_mem : MemLp (fun t : ℝ ↦ ((f - h : Lp ℂ 2 (volume.restrict (Set.Ioo a b))) : ℝ → ℂ) t)
      2 (volume.restrict (Set.Ioo a b')) :=
    (Lp.memLp (f - h)).mono_measure
      (Measure.restrict_mono (Set.Ioo_subset_Ioo_right hb'b.le) (le_refl _))
  have hfh_int : IntegrableOn (fun t : ℝ ↦
        ‖((f - h : Lp ℂ 2 (volume.restrict (Set.Ioo a b))) : ℝ → ℂ) t‖ ^ 2)
      (Set.Ioo a b') volume :=
    (memLp_two_iff_integrable_sq_norm hfh_mem.aestronglyMeasurable).mp hfh_mem
  have hconst_int : IntegrableOn (fun _ : ℝ ↦ 2 * B ^ 2 * ‖f - h‖ ^ 2) (Set.Ioo a b') volume :=
    integrableOn_const (hs := measure_Ioo_lt_top.ne)
  have hbound_ae : (fun t : ℝ ↦ ‖(f : ℝ → ℂ) t - g (t : ℂ)‖ ^ 2) ≤ᵐ[
      volume.restrict (Set.Ioo a b')] fun t : ℝ ↦
        2 * ‖((f - h : Lp ℂ 2 (volume.restrict (Set.Ioo a b))) : ℝ → ℂ) t‖ ^ 2 +
          2 * B ^ 2 * ‖f - h‖ ^ 2 := by
    have hmem_ae : ∀ᵐ t ∂volume.restrict (Set.Ioo a b'), t ∈ Set.Ioo a b' :=
      ae_restrict_mem measurableSet_Ioo
    filter_upwards [h_ae_sub, hh_ae, hmem_ae] with t hsub_t hh_t ht_mem
    have htri : ‖(f : ℝ → ℂ) t - g (t : ℂ)‖ ≤
        ‖((f - h : Lp ℂ 2 (volume.restrict (Set.Ioo a b))) : ℝ → ℂ) t‖ + B * ‖f - h‖ := by
      have hsplit : (f : ℝ → ℂ) t - g (t : ℂ) =
          ((f - h : Lp ℂ 2 (volume.restrict (Set.Ioo a b))) : ℝ → ℂ) t +
            ((∑' n : ℕ, dh n * Complex.exp ((Λ n : ℂ) * (t : ℂ))) - g (t : ℂ)) := by
        rw [hsub_t, ← hh_t]
        ring
      rw [hsplit]
      exact (norm_add_le _ _).trans (add_le_add le_rfl (hpt_bd t ht_mem))
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖((f - h : Lp ℂ 2 (volume.restrict (Set.Ioo a b))) : ℝ → ℂ) t‖ -
      B * ‖f - h‖)]
  have hint_le : ∫ t : ℝ in Set.Ioo a b', ‖(f : ℝ → ℂ) t - g (t : ℂ)‖ ^ 2 ≤
      ∫ t : ℝ in Set.Ioo a b',
        (2 * ‖((f - h : Lp ℂ 2 (volume.restrict (Set.Ioo a b))) : ℝ → ℂ) t‖ ^ 2 +
          2 * B ^ 2 * ‖f - h‖ ^ 2) :=
    integral_mono_ae hfg_int ((hfh_int.const_mul 2).add hconst_int) hbound_ae
  have hfh_full : ∫ t : ℝ in Set.Ioo a b',
        ‖((f - h : Lp ℂ 2 (volume.restrict (Set.Ioo a b))) : ℝ → ℂ) t‖ ^ 2 ≤
      ‖f - h‖ ^ 2 := by
    have hfull_int : IntegrableOn (fun t : ℝ ↦
          ‖((f - h : Lp ℂ 2 (volume.restrict (Set.Ioo a b))) : ℝ → ℂ) t‖ ^ 2)
        (Set.Ioo a b) volume :=
      (memLp_two_iff_integrable_sq_norm (Lp.memLp (f - h)).aestronglyMeasurable).mp (Lp.memLp _)
    have hmono := setIntegral_mono_set hfull_int (.of_forall fun _ ↦ sq_nonneg _)
      (Eventually.of_forall (Set.Ioo_subset_Ioo_right hb'b.le))
    have hnorm_eq : ∫ t : ℝ in Set.Ioo a b,
          ‖((f - h : Lp ℂ 2 (volume.restrict (Set.Ioo a b))) : ℝ → ℂ) t‖ ^ 2 =
        ‖f - h‖ ^ 2 := by
      rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def]
      have hae : (fun t : ℝ ↦ ⟪(f - h) t, (f - h) t⟫_ℂ) =ᵐ[volume.restrict (Set.Ioo a b)]
          fun t : ℝ ↦ ((‖(f - h) t‖ ^ 2 : ℝ) : ℂ) :=
        .of_forall fun t ↦ by dsimp only; rw [inner_self_eq_norm_sq_to_K]; simp
      rw [integral_congr_ae hae, RCLike.re_to_complex, integral_complex_ofReal, Complex.ofReal_re]
    exact hmono.trans_eq hnorm_eq
  have hconst_eval : ∫ _t : ℝ in Set.Ioo a b', (2 * B ^ 2 * ‖f - h‖ ^ 2) =
      (b' - a) * (2 * B ^ 2 * ‖f - h‖ ^ 2) := by
    rw [setIntegral_const, Real.volume_real_Ioo_of_le hab'.le, smul_eq_mul]
  rw [integral_add (hfh_int.const_mul 2) hconst_int, integral_const_mul, hconst_eval] at hint_le
  calc ∫ t : ℝ in Set.Ioo a b', ‖(f : ℝ → ℂ) t - g (t : ℂ)‖ ^ 2
      ≤ (2 * ∫ t : ℝ in Set.Ioo a b', ‖(f - h) t‖ ^ 2) +
          (b' - a) * (2 * B ^ 2 * ‖f - h‖ ^ 2) := hint_le
    _ ≤ 2 * ‖f - h‖ ^ 2 + (b' - a) * (2 * B ^ 2 * ‖f - h‖ ^ 2) := by gcongr
    _ = (2 + 2 * B ^ 2 * (b' - a)) * ‖f - h‖ ^ 2 := by ring

private lemma mem_expIntervalSubSpanClosure_forward {a b : ℝ} (hab : a < b) {Λ : ℕ → ℝ}
    (hΛ : IsMuntzExpCondition Λ) {S : Set ℕ} {f : Lp ℂ 2 (volume.restrict (Set.Ioo a b))}
    (hf : f ∈ expIntervalSubSpanClosure a b Λ S) :
    ∃ (c : ℕ → ℂ) (g : ℂ → ℂ), (∀ n ∉ S, c n = 0) ∧
      IsHalfPlaneDirichletSeries b Λ c g ∧
      (f : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioo a b)] fun t : ℝ ↦ g (t : ℂ) := by
  let c : ℕ → ℂ := fun n ↦ ⟪expIntervalDual a b Λ n, f⟫_ℂ
  let g : ℂ → ℂ := fun z ↦ ∑' n : ℕ, c n * Complex.exp ((Λ n : ℂ) * z)
  have hc_zero : ∀ n ∉ S, c n = 0 := fun n hn ↦ expIntervalDual_inner_eq_zero_of_notMem hn hf
  have hg_series : IsHalfPlaneDirichletSeries b Λ c g :=
    dirichlet_series_compact_uniform hab hΛ c ⟨f, fun _ ↦ rfl⟩
  have hf_span : f ∈ expIntervalSpanClosure a b Λ := by
    rw [← expIntervalSubSpanClosure_univ]
    exact expIntervalSubSpanClosure_mono (Set.subset_univ S) hf
  let bseq : ℕ → ℝ := fun m ↦ b - (b - a) / ((m : ℝ) + 2)
  have hsub_ae : ∀ m : ℕ,
      (f : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioo a (bseq m))] fun t : ℝ ↦ g (t : ℂ) := fun m ↦ by
    have hm_pos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    have habm : a < bseq m := by
      dsimp only [bseq]
      have hdiv : (b - a) / ((m : ℝ) + 2) < b - a :=
        div_lt_self (sub_pos.mpr hab) (by linarith [Nat.cast_nonneg (α := ℝ) m])
      linarith
    have hbmb : bseq m < b := by
      dsimp only [bseq]
      linarith [div_pos (sub_pos.mpr hab) hm_pos]
    obtain ⟨C, hC0, hCbd⟩ :=
      sq_sub_norm_integral_le_of_mem_span habm hbmb hΛ f rfl hg_series
    have hint0 : ∫ t : ℝ in Set.Ioo a (bseq m), ‖(f : ℝ → ℂ) t - g (t : ℂ)‖ ^ 2 = 0 := by
      refine le_antisymm ?_ (integral_nonneg fun _ ↦ sq_nonneg _)
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      rw [zero_add]
      let δ : ℝ := Real.sqrt (ε / (C + 1))
      have hδ : 0 < δ := Real.sqrt_pos.mpr (div_pos hε (by linarith))
      rw [expIntervalSpanClosure_def, ← SetLike.mem_coe, Submodule.topologicalClosure_coe,
        Metric.mem_closure_iff] at hf_span
      obtain ⟨h, hh_span, hdist⟩ := hf_span δ hδ
      rw [dist_eq_norm] at hdist
      calc ∫ t : ℝ in Set.Ioo a (bseq m), ‖(f : ℝ → ℂ) t - g (t : ℂ)‖ ^ 2
          ≤ C * ‖f - h‖ ^ 2 := hCbd h hh_span
        _ ≤ C * δ ^ 2 := mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg _) hdist.le 2) hC0
        _ = C * (ε / (C + 1)) := by rw [Real.sq_sqrt (div_pos hε (by linarith)).le]
        _ ≤ ε := by
            have hC1 : C ≤ C + 1 := by linarith
            calc C * (ε / (C + 1)) ≤ (C + 1) * (ε / (C + 1)) :=
                  mul_le_mul_of_nonneg_right hC1 (div_pos hε (by linarith)).le
              _ = ε := mul_div_cancel₀ ε (by linarith)
    have hcont_g : ContinuousOn (fun t : ℝ ↦ g (t : ℂ)) (Set.Icc a (bseq m)) :=
      hg_series.1.continuousOn.comp Complex.continuous_ofReal.continuousOn fun t ht ↦ by
        simp only [Set.mem_ofPred_eq, Complex.ofReal_re]
        exact ht.2.trans_lt hbmb
    have hg_mem : MemLp (fun t : ℝ ↦ g (t : ℂ)) 2 (volume.restrict (Set.Ioo a (bseq m))) := by
      have hae : AEStronglyMeasurable (fun t : ℝ ↦ g (t : ℂ))
          (volume.restrict (Set.Ioo a (bseq m))) :=
        (hcont_g.mono Set.Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
      rw [memLp_two_iff_integrable_sq_norm hae]
      exact ((hcont_g.norm.pow 2).integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
    have hf_mem : MemLp (f : ℝ → ℂ) 2 (volume.restrict (Set.Ioo a (bseq m))) :=
      (Lp.memLp f).mono_measure
        (Measure.restrict_mono (Set.Ioo_subset_Ioo_right hbmb.le) (le_refl _))
    have hfg_int : IntegrableOn (fun t : ℝ ↦ ‖(f : ℝ → ℂ) t - g (t : ℂ)‖ ^ 2)
        (Set.Ioo a (bseq m)) volume :=
      (memLp_two_iff_integrable_sq_norm (hf_mem.sub hg_mem).aestronglyMeasurable).mp
        (hf_mem.sub hg_mem)
    have hae_sq : (fun t : ℝ ↦ ‖(f : ℝ → ℂ) t - g (t : ℂ)‖ ^ 2) =ᵐ[
        volume.restrict (Set.Ioo a (bseq m))] 0 :=
      (setIntegral_eq_zero_iff_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _) hfg_int).mp hint0
    filter_upwards [hae_sq] with t ht
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp ht))
  have hunion : (⋃ m : ℕ, Set.Ioo a (bseq m)) = Set.Ioo a b := by
    ext t
    simp only [Set.mem_iUnion, Set.mem_Ioo]
    constructor
    · rintro ⟨m, hta, htb⟩
      have hdiv_pos : 0 < (b - a) / ((m : ℝ) + 2) := div_pos (sub_pos.mpr hab) (by positivity)
      exact ⟨hta, by linarith⟩
    · rintro ⟨hta, htb⟩
      obtain ⟨m, hm⟩ := exists_nat_gt ((b - a) / (b - t))
      refine ⟨m, hta, ?_⟩
      have hbt : 0 < b - t := sub_pos.mpr htb
      have hm2 : (b - a) / (b - t) < (m : ℝ) + 2 := lt_trans hm (by linarith)
      have hdiv : (b - a) / ((m : ℝ) + 2) < b - t := (div_lt_comm₀ hbt (by positivity)).mp hm2
      dsimp only [bseq]
      linarith
  have hae_full : (f : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioo a b)] fun t : ℝ ↦ g (t : ℂ) := by
    have hev : ∀ᵐ t ∂volume.restrict (⋃ m : ℕ, Set.Ioo a (bseq m)),
        (f : ℝ → ℂ) t = g (t : ℂ) :=
      (ae_restrict_iUnion_iff (fun m ↦ Set.Ioo a (bseq m))
        (fun t ↦ (f : ℝ → ℂ) t = g (t : ℂ))).mpr hsub_ae
    rwa [hunion] at hev
  exact ⟨c, g, hc_zero, hg_series, hae_full⟩

private lemma shift_integral_tendsto_zero {a b : ℝ} (hab : a < b)
    (f_ext : ℝ → ℂ) (hf_ext : MemLp f_ext 2 volume) {δ : ℕ → ℝ}
    (hδ_pos : ∀ k : ℕ, 0 < δ k) (hδ_le : ∀ k : ℕ, δ k ≤ (b - a) / 2)
    (hδ_tend : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun k : ℕ ↦ ∫ t : ℝ, ‖f_ext (t - δ k) - f_ext t‖ ^ 2) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε9 : 0 < ε / 9 := by linarith
  have h2 : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
  obtain ⟨h, hh_supp, hh_le, hh_cont, hh_mem_ofReal⟩ :=
    MemLp.exists_hasCompactSupport_integral_rpow_sub_le (p := 2) zero_lt_two
      (by simpa [h2] using hf_ext) hε9
  have hh_mem : MemLp h 2 volume := by rwa [h2] at hh_mem_ofReal
  have hh_sq : ∫ x : ℝ, ‖f_ext x - h x‖ ^ 2 ≤ ε / 9 := by
    simpa [Real.rpow_two] using hh_le
  obtain ⟨R, hR_pos, hR_supp⟩ : ∃ R : ℝ, 0 < R ∧ ∀ x : ℝ, R < |x| → h x = 0 := by
    obtain ⟨R₀, hR₀⟩ := hh_supp.isBounded.subset_closedBall (0 : ℝ)
    refine ⟨max R₀ 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun x hx ↦ ?_⟩
    by_contra hne
    have hx_mem : x ∈ tsupport h := subset_tsupport h hne
    have hdist : dist x 0 ≤ R₀ := Metric.mem_closedBall.mp (hR₀ hx_mem)
    rw [Real.dist_eq, sub_zero] at hdist
    linarith [le_max_left R₀ 1]
  let L : ℝ := R + (b - a) / 2 + 1
  have hL_pos : 0 < L := by dsimp only [L]; linarith
  have hh_unif : UniformContinuous h := hh_supp.uniformContinuous_of_continuous hh_cont
  let η : ℝ := Real.sqrt (ε / (18 * (2 * L)))
  have hη : 0 < η := Real.sqrt_pos.mpr (by positivity)
  obtain ⟨d, hd_pos, hd⟩ := Metric.uniformContinuous_iff.mp hh_unif η hη
  obtain ⟨K, hK⟩ := (Metric.tendsto_nhds.mp hδ_tend d hd_pos).exists_forall_of_atTop
  refine eventually_atTop.mpr ⟨K, fun k hk ↦ ?_⟩
  rw [Real.dist_0_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
  have hk_dist : |δ k| < d := by simpa [Real.dist_eq, sub_zero] using hK k hk
  have hpt_h : ∀ t : ℝ, ‖h (t - δ k) - h t‖ ≤ η := fun t ↦ by
    have htd : dist (t - δ k) t < d := by
      rw [Real.dist_eq, show (t - δ k) - t = -δ k by ring, abs_neg]
      exact hk_dist
    rw [← dist_eq_norm]
    exact (hd htd).le
  have hsupp_diff : ∀ t : ℝ, t ∉ Set.Icc (-L) L → ‖h (t - δ k) - h t‖ ^ 2 = 0 := fun t ht ↦ by
    have hfar : R + (b - a) / 2 < |t| := by
      by_contra hle
      have habs : |t| ≤ R + (b - a) / 2 := not_lt.mp hle
      have hmem : t ∈ Set.Icc (-L) L := by
        have h1 := abs_le.mp habs
        exact ⟨by dsimp only [L]; linarith, by dsimp only [L]; linarith⟩
      exact ht hmem
    have h1 : h t = 0 := hR_supp t (by linarith [sub_pos.mpr hab])
    have h2' : h (t - δ k) = 0 := by
      refine hR_supp (t - δ k) ?_
      have htri : |t| - |δ k| ≤ |t - δ k| := abs_sub_abs_le_abs_sub t (δ k)
      have hδa : |δ k| ≤ (b - a) / 2 := by
        rw [abs_of_pos (hδ_pos k)]
        exact hδ_le k
      linarith
    simp [h1, h2']
  have hh_diff_mem : MemLp (fun t : ℝ ↦ h (t - δ k) - h t) 2 volume :=
    (hh_mem.comp_measurePreserving (measurePreserving_sub_right volume (δ k))).sub hh_mem
  have hh_diff_int : Integrable (fun t : ℝ ↦ ‖h (t - δ k) - h t‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm hh_diff_mem.aestronglyMeasurable).mp hh_diff_mem
  have hh_diff_sq : ∫ t : ℝ, ‖h (t - δ k) - h t‖ ^ 2 ≤ ε / 18 := by
    have hIcc_eq : ∫ t : ℝ, ‖h (t - δ k) - h t‖ ^ 2 =
        ∫ t : ℝ in Set.Icc (-L) L, ‖h (t - δ k) - h t‖ ^ 2 :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero hsupp_diff).symm
    have hconst_int : IntegrableOn (fun _ : ℝ ↦ η ^ 2) (Set.Icc (-L) L) volume :=
      integrableOn_const (hs := measure_Icc_lt_top.ne)
    have hmono : ∫ t : ℝ in Set.Icc (-L) L, ‖h (t - δ k) - h t‖ ^ 2 ≤
        ∫ _t : ℝ in Set.Icc (-L) L, η ^ 2 :=
      integral_mono_ae hh_diff_int.integrableOn hconst_int
        (.of_forall fun t ↦ pow_le_pow_left₀ (norm_nonneg _) (hpt_h t) 2)
    have hconst_eval : ∫ _t : ℝ in Set.Icc (-L) L, η ^ 2 = (2 * L) * η ^ 2 := by
      rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]
      congr 1; ring
    rw [hIcc_eq]
    calc ∫ t : ℝ in Set.Icc (-L) L, ‖h (t - δ k) - h t‖ ^ 2
        ≤ (2 * L) * η ^ 2 := hmono.trans_eq hconst_eval
      _ = (2 * L) * (ε / (18 * (2 * L))) := by
          rw [Real.sq_sqrt (by positivity)]
      _ = ε / 18 := by field_simp [hL_pos.ne']
  have hshift_sq : ∫ t : ℝ, ‖f_ext (t - δ k) - h (t - δ k)‖ ^ 2 ≤ ε / 9 := by
    have heq := integral_sub_right_eq_self (μ := volume) (fun u : ℝ ↦ ‖f_ext u - h u‖ ^ 2) (δ k)
    exact heq.trans_le hh_sq
  have hmem_sub1 : MemLp (fun t : ℝ ↦ f_ext (t - δ k) - h (t - δ k)) 2 volume :=
    (hf_ext.comp_measurePreserving (measurePreserving_sub_right volume (δ k))).sub
      (hh_mem.comp_measurePreserving (measurePreserving_sub_right volume (δ k)))
  have hmem_sub2 : MemLp (fun t : ℝ ↦ h t - f_ext t) 2 volume := hh_mem.sub hf_ext
  have hint1 : Integrable (fun t : ℝ ↦ ‖f_ext (t - δ k) - h (t - δ k)‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm hmem_sub1.aestronglyMeasurable).mp hmem_sub1
  have hint2 : Integrable (fun t : ℝ ↦ ‖h t - f_ext t‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm hmem_sub2.aestronglyMeasurable).mp hmem_sub2
  have htot_mem : MemLp (fun t : ℝ ↦ f_ext (t - δ k) - f_ext t) 2 volume :=
    (hf_ext.comp_measurePreserving (measurePreserving_sub_right volume (δ k))).sub hf_ext
  have htot_int : Integrable (fun t : ℝ ↦ ‖f_ext (t - δ k) - f_ext t‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm htot_mem.aestronglyMeasurable).mp htot_mem
  have hpt3 : ∀ t : ℝ, ‖f_ext (t - δ k) - f_ext t‖ ^ 2 ≤
      3 * (‖f_ext (t - δ k) - h (t - δ k)‖ ^ 2 + ‖h (t - δ k) - h t‖ ^ 2 +
        ‖h t - f_ext t‖ ^ 2) := fun t ↦ by
    set u := ‖f_ext (t - δ k) - h (t - δ k)‖
    set v := ‖h (t - δ k) - h t‖
    set w := ‖h t - f_ext t‖
    have hsplit : f_ext (t - δ k) - f_ext t =
        (f_ext (t - δ k) - h (t - δ k)) + (h (t - δ k) - h t) + (h t - f_ext t) := by ring
    have hle : ‖f_ext (t - δ k) - f_ext t‖ ≤ u + v + w := by
      calc ‖f_ext (t - δ k) - f_ext t‖
          = ‖(f_ext (t - δ k) - h (t - δ k)) + (h (t - δ k) - h t) + (h t - f_ext t)‖ := by
            rw [hsplit]
        _ ≤ ‖(f_ext (t - δ k) - h (t - δ k)) + (h (t - δ k) - h t)‖ + w := norm_add_le _ _
        _ ≤ u + v + w := add_le_add (norm_add_le _ _) le_rfl
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hle 2
    nlinarith [sq_nonneg (u - v), sq_nonneg (v - w), sq_nonneg (w - u)]
  have hadd12 : Integrable (fun t : ℝ ↦
      ‖f_ext (t - δ k) - h (t - δ k)‖ ^ 2 + ‖h (t - δ k) - h t‖ ^ 2) volume :=
    hint1.add hh_diff_int
  have hadd123 : Integrable (fun t : ℝ ↦
      (‖f_ext (t - δ k) - h (t - δ k)‖ ^ 2 + ‖h (t - δ k) - h t‖ ^ 2) +
        ‖h t - f_ext t‖ ^ 2) volume :=
    hadd12.add hint2
  have hmono3 : ∫ t : ℝ, ‖f_ext (t - δ k) - f_ext t‖ ^ 2 ≤
      ∫ t : ℝ, 3 * ((‖f_ext (t - δ k) - h (t - δ k)‖ ^ 2 + ‖h (t - δ k) - h t‖ ^ 2) +
        ‖h t - f_ext t‖ ^ 2) :=
    integral_mono htot_int (hadd123.const_mul 3) hpt3
  rw [integral_const_mul, integral_add hadd12 hint2, integral_add hint1 hh_diff_int] at hmono3
  have hsymm : ∫ t : ℝ, ‖h t - f_ext t‖ ^ 2 = ∫ t : ℝ, ‖f_ext t - h t‖ ^ 2 := by
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    dsimp only
    rw [norm_sub_rev]
  rw [hsymm] at hmono3
  calc ∫ t : ℝ, ‖f_ext (t - δ k) - f_ext t‖ ^ 2
      ≤ 3 * (((∫ t : ℝ, ‖f_ext (t - δ k) - h (t - δ k)‖ ^ 2) +
          ∫ t : ℝ, ‖h (t - δ k) - h t‖ ^ 2) + ∫ t : ℝ, ‖f_ext t - h t‖ ^ 2) := hmono3
    _ ≤ 3 * ((ε / 9 + ε / 18) + ε / 9) := by gcongr
    _ < ε := by linarith

private lemma mem_expIntervalSubSpanClosure_backward {a b : ℝ} (hab : a < b) {Λ : ℕ → ℝ}
    {S : Set ℕ} {f : Lp ℂ 2 (volume.restrict (Set.Ioo a b))}
    {c : ℕ → ℂ} (hcS : ∀ n ∉ S, c n = 0) {g : ℂ → ℂ}
    (hg : IsHalfPlaneDirichletSeries b Λ c g)
    (hfg : (f : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioo a b)] fun t : ℝ ↦ g (t : ℂ)) :
    f ∈ expIntervalSubSpanClosure a b Λ S := by
  let δ : ℕ → ℝ := fun k ↦ (b - a) / (2 * ((k : ℝ) + 2))
  have hδ_pos : ∀ k : ℕ, 0 < δ k := fun k ↦ by dsimp only [δ]; positivity
  have hδ_le : ∀ k : ℕ, δ k ≤ (b - a) / 4 := fun k ↦ by
    dsimp only [δ]
    have hden : (4 : ℝ) ≤ 2 * ((k : ℝ) + 2) := by linarith [Nat.cast_nonneg (α := ℝ) k]
    exact div_le_div_of_nonneg_left (sub_pos.mpr hab).le (by norm_num) hden
  let gk_fun : ℕ → ℝ → ℂ := fun k t ↦ g ((t - δ k : ℝ) : ℂ)
  have hgk_cont : ∀ k : ℕ, ContinuousOn (gk_fun k) (Set.Icc a b) := fun k ↦ by
    refine hg.1.continuousOn.comp (Complex.continuous_ofReal.comp
      (continuous_id.sub continuous_const)).continuousOn fun t ht ↦ ?_
    simp only [Set.mem_ofPred_eq, Complex.ofReal_re]
    linarith [ht.2, hδ_pos k]
  have hgk_mem : ∀ k : ℕ, MemLp (gk_fun k) 2 (volume.restrict (Set.Ioo a b)) := fun k ↦ by
    have hae : AEStronglyMeasurable (gk_fun k) (volume.restrict (Set.Ioo a b)) :=
      ((hgk_cont k).mono Set.Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
    rw [memLp_two_iff_integrable_sq_norm hae]
    exact (((hgk_cont k).norm.pow 2).integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
  let gk : ℕ → Lp ℂ 2 (volume.restrict (Set.Ioo a b)) := fun k ↦ (hgk_mem k).toLp (gk_fun k)
  have hgk_in_span : ∀ k : ℕ, gk k ∈ expIntervalSubSpanClosure a b Λ S := fun k ↦ by
    rw [expIntervalSubSpanClosure_def, ← SetLike.mem_coe, Submodule.topologicalClosure_coe,
      Metric.mem_closure_iff]
    intro ε hε
    let K : Set ℂ := (fun t : ℝ ↦ ((t - δ k : ℝ) : ℂ)) '' Set.Icc a b
    have hK_comp : IsCompact K := isCompact_Icc.image
      (Complex.continuous_ofReal.comp (continuous_id.sub continuous_const))
    have hK_sub : K ⊆ {z : ℂ | z.re < b} := by
      rintro _ ⟨t, ht, rfl⟩
      simp only [Set.mem_ofPred_eq, Complex.ofReal_re]
      linarith [ht.2, hδ_pos k]
    have hunif := hg.2 K hK_comp hK_sub
    let η : ℝ := Real.sqrt (ε ^ 2 / (2 * (b - a)))
    have hη : 0 < η := Real.sqrt_pos.mpr (div_pos (sq_pos_of_pos hε) (by linarith))
    obtain ⟨N, hN⟩ := (Metric.tendstoUniformlyOn_iff.mp hunif η hη).exists_forall_of_atTop
    let PN : Lp ℂ 2 (volume.restrict (Set.Ioo a b)) :=
      ∑ n ∈ Finset.range N, (c n * Complex.exp (-((Λ n : ℂ) * (δ k : ℂ)))) • expIntervalLp a b (Λ n)
    have hPN_mem : PN ∈ Submodule.span ℂ ((fun n : ℕ ↦ expIntervalLp a b (Λ n)) '' S) := by
      refine Submodule.sum_mem _ fun n _ ↦ ?_
      by_cases hnS : n ∈ S
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, hnS, rfl⟩)
      · rw [hcS n hnS, zero_mul, zero_smul]
        exact Submodule.zero_mem _
    refine ⟨PN, hPN_mem, ?_⟩
    have hPN_ae : (PN : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioo a b)] fun t : ℝ ↦
        ∑ n ∈ Finset.range N, c n * Complex.exp ((Λ n : ℂ) * ((t - δ k : ℝ) : ℂ)) := by
      filter_upwards [coeFn_finset_sum_expIntervalLp a b Λ (Finset.range N)
        (fun n ↦ c n * Complex.exp (-((Λ n : ℂ) * (δ k : ℂ))))] with t ht
      rw [ht]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [mul_assoc, ← Complex.exp_add]
      congr 2; push_cast; ring
    have hsq_lt : ‖gk k - PN‖ ^ 2 < ε ^ 2 := by
      have hsq_eq : ‖gk k - PN‖ ^ 2 = ∫ t : ℝ in Set.Ioo a b, ‖gk k t - PN t‖ ^ 2 := by
        rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def]
        have hae : (fun t : ℝ ↦ ⟪(gk k - PN) t, (gk k - PN) t⟫_ℂ) =ᵐ[
            volume.restrict (Set.Ioo a b)] fun t : ℝ ↦ ((‖gk k t - PN t‖ ^ 2 : ℝ) : ℂ) := by
          filter_upwards [Lp.coeFn_sub (gk k) PN] with t ht
          rw [ht, Pi.sub_apply, inner_self_eq_norm_sq_to_K]
          simp
        rw [integral_congr_ae hae, RCLike.re_to_complex, integral_complex_ofReal, Complex.ofReal_re]
      have hae_le : (fun t : ℝ ↦ ‖gk k t - PN t‖ ^ 2) ≤ᵐ[volume.restrict (Set.Ioo a b)]
          fun _ : ℝ ↦ ε ^ 2 / (2 * (b - a)) := by
        have hmem_ae : ∀ᵐ t ∂volume.restrict (Set.Ioo a b), t ∈ Set.Ioo a b :=
          ae_restrict_mem measurableSet_Ioo
        filter_upwards [(hgk_mem k).coeFn_toLp, hPN_ae, hmem_ae] with t hgk_t hPN_t ht_mem
        rw [hgk_t, hPN_t]
        have hmemK : ((t - δ k : ℝ) : ℂ) ∈ K := ⟨t, Set.Ioo_subset_Icc_self ht_mem, rfl⟩
        have hd := hN N le_rfl ((t - δ k : ℝ) : ℂ) hmemK
        rw [Complex.dist_eq] at hd
        have hsq := pow_le_pow_left₀ (norm_nonneg _) hd.le 2
        rwa [Real.sq_sqrt (div_pos (sq_pos_of_pos hε) (by linarith)).le] at hsq
      have hfg_int : IntegrableOn (fun t : ℝ ↦ ‖gk k t - PN t‖ ^ 2) (Set.Ioo a b) volume :=
        (memLp_two_iff_integrable_sq_norm
          ((Lp.memLp (gk k)).sub (Lp.memLp PN)).aestronglyMeasurable).mp
          ((Lp.memLp (gk k)).sub (Lp.memLp PN))
      have hconst_int : IntegrableOn (fun _ : ℝ ↦ ε ^ 2 / (2 * (b - a))) (Set.Ioo a b) volume :=
        integrableOn_const (hs := measure_Ioo_lt_top.ne)
      have hmono := integral_mono_ae hfg_int hconst_int hae_le
      have hconst_eval : ∫ _t : ℝ in Set.Ioo a b, ε ^ 2 / (2 * (b - a)) =
          (b - a) * (ε ^ 2 / (2 * (b - a))) := by
        rw [setIntegral_const, Real.volume_real_Ioo_of_le hab.le, smul_eq_mul]
      rw [hsq_eq]
      calc ∫ t : ℝ in Set.Ioo a b, ‖gk k t - PN t‖ ^ 2
          ≤ (b - a) * (ε ^ 2 / (2 * (b - a))) := hmono.trans_eq hconst_eval
        _ = ε ^ 2 / 2 := by field_simp [(sub_pos.mpr hab).ne']
        _ < ε ^ 2 := half_lt_self (sq_pos_of_pos hε)
    rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg (gk k - PN)), ← Real.sqrt_sq hε.le]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq_lt
  have htend_l2 : Tendsto gk atTop (𝓝 f) := by
    let f_ext : ℝ → ℂ := (Set.Ioo a b).indicator (f : ℝ → ℂ)
    have hf_ext : MemLp f_ext 2 volume :=
      (memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet).mpr (Lp.memLp f)
    let K₀ : Set ℂ := (fun t : ℝ ↦ (t : ℂ)) '' Set.Icc (a - (b - a) / 4) ((a + b) / 2)
    have hK₀_comp : IsCompact K₀ := isCompact_Icc.image Complex.continuous_ofReal
    have hK₀_sub : K₀ ⊆ {z : ℂ | z.re < b} := by
      rintro _ ⟨t, ht, rfl⟩
      simp only [Set.mem_ofPred_eq, Complex.ofReal_re]
      linarith [ht.2]
    have hg_cont₀ : ContinuousOn g K₀ := hg.1.continuousOn.mono hK₀_sub
    obtain ⟨M₀, hM₀⟩ : ∃ M₀ : ℝ, 0 ≤ M₀ ∧ ∀ z ∈ K₀, ‖g z‖ ≤ M₀ := by
      rcases hK₀_comp.bddAbove_image hg_cont₀.norm with ⟨M₁, hM₁⟩
      refine ⟨max M₁ 0, le_max_right _ _, fun z hz ↦ (hM₁ ⟨z, hz, rfl⟩).trans (le_max_left _ _)⟩
    have htend_shift : Tendsto (fun k : ℕ ↦ ∫ t : ℝ, ‖f_ext (t - δ k) - f_ext t‖ ^ 2)
        atTop (𝓝 0) :=
      shift_integral_tendsto_zero hab f_ext hf_ext hδ_pos
        (fun k ↦ (hδ_le k).trans (by linarith))
        (tendsto_const_nhds.div_atTop
          ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop zero_lt_two))
    have htend_bd1 : Tendsto (fun k : ℕ ↦ M₀ ^ 2 * δ k) atTop (𝓝 0) := by
      have h0 : Tendsto δ atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop zero_lt_two)
      simpa using h0.const_mul (M₀ ^ 2)
    have hsq_tend : Tendsto (fun k : ℕ ↦ ‖gk k - f‖ ^ 2) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using (htend_bd1.const_mul 2).add (htend_shift.const_mul 2))
        (fun _ ↦ sq_nonneg _) fun k ↦ ?_
      have hsq_eq : ‖gk k - f‖ ^ 2 =
          ∫ t : ℝ in Set.Ioo a b, ‖gk_fun k t - f_ext t‖ ^ 2 := by
        rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def]
        have hmem_ae : ∀ᵐ t ∂volume.restrict (Set.Ioo a b), t ∈ Set.Ioo a b :=
          ae_restrict_mem measurableSet_Ioo
        have hae : (fun t : ℝ ↦ ⟪(gk k - f) t, (gk k - f) t⟫_ℂ) =ᵐ[volume.restrict (Set.Ioo a b)]
            fun t : ℝ ↦ ((‖gk_fun k t - f_ext t‖ ^ 2 : ℝ) : ℂ) := by
          filter_upwards [Lp.coeFn_sub (gk k) f, (hgk_mem k).coeFn_toLp, hmem_ae]
            with t hsub hgk_t ht_mem
          rw [hsub, Pi.sub_apply, inner_self_eq_norm_sq_to_K, hgk_t]
          simp [f_ext, ht_mem]
        rw [integral_congr_ae hae, RCLike.re_to_complex, integral_complex_ofReal, Complex.ofReal_re]
      have hfg_vol : ∀ᵐ u ∂volume, u ∈ Set.Ioo a b → (f : ℝ → ℂ) u = g (u : ℂ) := by
        have h := hfg
        rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo] at h
        exact h
      have h_ae_shift :
          ∀ᵐ t ∂volume, t - δ k ∈ Set.Ioo a b →
            (f : ℝ → ℂ) (t - δ k) = g ((t - δ k : ℝ) : ℂ) :=
        (measurePreserving_sub_right volume (δ k)).quasiMeasurePreserving.ae hfg_vol
      have h_ae_sub :
          ∀ᵐ t ∂volume.restrict (Set.Ioo a b),
            ‖gk_fun k t - f_ext (t - δ k)‖ ^ 2 ≤
              (Set.Ioc a (a + δ k)).indicator (fun _ : ℝ ↦ M₀ ^ 2) t := by
        have hmem_ae : ∀ᵐ t ∂volume.restrict (Set.Ioo a b), t ∈ Set.Ioo a b :=
          ae_restrict_mem measurableSet_Ioo
        filter_upwards [ae_restrict_of_ae h_ae_shift, hmem_ae] with t ht_eq ht_mem
        by_cases ht_gt : a + δ k < t
        · have hsub_mem : t - δ k ∈ Set.Ioo a b :=
            ⟨by linarith, by linarith [ht_mem.2, hδ_pos k]⟩
          have hfx : f_ext (t - δ k) = (f : ℝ → ℂ) (t - δ k) := Set.indicator_of_mem hsub_mem _
          have heq : gk_fun k t = f_ext (t - δ k) := by
            dsimp only [gk_fun]
            rw [hfx, ht_eq hsub_mem]
          rw [heq, sub_self, norm_zero, zero_pow two_ne_zero]
          exact Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) _
        · have ht_le : t ≤ a + δ k := not_lt.mp ht_gt
          have hsub_nmem : t - δ k ∉ Set.Ioo a b := fun hmem ↦ by linarith [hmem.1]
          have hfx : f_ext (t - δ k) = 0 := Set.indicator_of_notMem hsub_nmem _
          have ht_ioc : t ∈ Set.Ioc a (a + δ k) := ⟨ht_mem.1, ht_le⟩
          have hmem_K₀ : ((t - δ k : ℝ) : ℂ) ∈ K₀ := by
            refine ⟨t - δ k, ⟨?_, ?_⟩, rfl⟩
            · linarith [ht_mem.1, hδ_le k]
            · linarith [hδ_le k]
          rw [hfx, sub_zero, Set.indicator_of_mem ht_ioc]
          exact pow_le_pow_left₀ (norm_nonneg _) (hM₀.2 _ hmem_K₀) 2
      have hterm1_mem : MemLp (fun t : ℝ ↦ gk_fun k t - f_ext (t - δ k)) 2
          (volume.restrict (Set.Ioo a b)) :=
        (hgk_mem k).sub ((hf_ext.comp_measurePreserving
          (measurePreserving_sub_right volume (δ k))).mono_measure Measure.restrict_le_self)
      have hterm1_int : IntegrableOn (fun t : ℝ ↦ ‖gk_fun k t - f_ext (t - δ k)‖ ^ 2)
          (Set.Ioo a b) volume :=
        (memLp_two_iff_integrable_sq_norm hterm1_mem.aestronglyMeasurable).mp hterm1_mem
      have hind_int : Integrable ((Set.Ioc a (a + δ k)).indicator fun _ : ℝ ↦ M₀ ^ 2) volume :=
        (integrableOn_const (hs := measure_Ioc_lt_top.ne)).integrable_indicator measurableSet_Ioc
      have hterm1_le : ∫ t : ℝ in Set.Ioo a b, ‖gk_fun k t - f_ext (t - δ k)‖ ^ 2 ≤
          M₀ ^ 2 * δ k := by
        have h1 : ∫ t : ℝ in Set.Ioo a b, ‖gk_fun k t - f_ext (t - δ k)‖ ^ 2 ≤
            ∫ t : ℝ in Set.Ioo a b, (Set.Ioc a (a + δ k)).indicator (fun _ : ℝ ↦ M₀ ^ 2) t :=
          integral_mono_ae hterm1_int hind_int.integrableOn h_ae_sub
        have h2 : ∫ t : ℝ in Set.Ioo a b,
              (Set.Ioc a (a + δ k)).indicator (fun _ : ℝ ↦ M₀ ^ 2) t ≤
            ∫ t : ℝ, (Set.Ioc a (a + δ k)).indicator (fun _ : ℝ ↦ M₀ ^ 2) t :=
          setIntegral_le_integral hind_int (.of_forall fun _ ↦
            Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) _)
        have h3 : ∫ t : ℝ, (Set.Ioc a (a + δ k)).indicator (fun _ : ℝ ↦ M₀ ^ 2) t =
            M₀ ^ 2 * δ k := by
          rw [integral_indicator measurableSet_Ioc, setIntegral_const,
            Real.volume_real_Ioc_of_le (by linarith [hδ_pos k]), smul_eq_mul]
          ring
        exact h1.trans (h2.trans_eq h3)
      have hterm2_mem : MemLp (fun t : ℝ ↦ f_ext (t - δ k) - f_ext t) 2 volume :=
        (hf_ext.comp_measurePreserving (measurePreserving_sub_right volume (δ k))).sub hf_ext
      have hterm2_int : Integrable (fun t : ℝ ↦ ‖f_ext (t - δ k) - f_ext t‖ ^ 2) volume :=
        (memLp_two_iff_integrable_sq_norm hterm2_mem.aestronglyMeasurable).mp hterm2_mem
      have hterm2_le : ∫ t : ℝ in Set.Ioo a b, ‖f_ext (t - δ k) - f_ext t‖ ^ 2 ≤
          ∫ t : ℝ, ‖f_ext (t - δ k) - f_ext t‖ ^ 2 :=
        setIntegral_le_integral hterm2_int (.of_forall fun _ ↦ sq_nonneg _)
      have htot_mem : MemLp (fun t : ℝ ↦ gk_fun k t - f_ext t) 2 (volume.restrict (Set.Ioo a b)) :=
        (hgk_mem k).sub (hf_ext.mono_measure Measure.restrict_le_self)
      have htot_int : IntegrableOn (fun t : ℝ ↦ ‖gk_fun k t - f_ext t‖ ^ 2)
          (Set.Ioo a b) volume :=
        (memLp_two_iff_integrable_sq_norm htot_mem.aestronglyMeasurable).mp htot_mem
      have hpt2 : ∀ t : ℝ, ‖gk_fun k t - f_ext t‖ ^ 2 ≤
          2 * ‖gk_fun k t - f_ext (t - δ k)‖ ^ 2 +
            2 * ‖f_ext (t - δ k) - f_ext t‖ ^ 2 := fun t ↦ by
        set u := ‖gk_fun k t - f_ext (t - δ k)‖
        set v := ‖f_ext (t - δ k) - f_ext t‖
        have hsplit : gk_fun k t - f_ext t =
            (gk_fun k t - f_ext (t - δ k)) + (f_ext (t - δ k) - f_ext t) := by ring
        have hle : ‖gk_fun k t - f_ext t‖ ≤ u + v := by
          rw [hsplit]
          exact norm_add_le _ _
        have hsq := pow_le_pow_left₀ (norm_nonneg _) hle 2
        nlinarith [sq_nonneg (u - v)]
      have hsum2 : IntegrableOn (fun t : ℝ ↦
          2 * ‖gk_fun k t - f_ext (t - δ k)‖ ^ 2 + 2 * ‖f_ext (t - δ k) - f_ext t‖ ^ 2)
          (Set.Ioo a b) volume :=
        (hterm1_int.const_mul 2).add (hterm2_int.integrableOn.const_mul 2)
      have hmono2 : ∫ t : ℝ in Set.Ioo a b, ‖gk_fun k t - f_ext t‖ ^ 2 ≤
          ∫ t : ℝ in Set.Ioo a b,
            2 * ‖gk_fun k t - f_ext (t - δ k)‖ ^ 2 + 2 * ‖f_ext (t - δ k) - f_ext t‖ ^ 2 :=
        integral_mono htot_int hsum2 hpt2
      rw [integral_add (hterm1_int.const_mul 2) (hterm2_int.integrableOn.const_mul 2),
        integral_const_mul, integral_const_mul] at hmono2
      rw [hsq_eq]
      calc ∫ t : ℝ in Set.Ioo a b, ‖gk_fun k t - f_ext t‖ ^ 2
          ≤ 2 * (∫ t : ℝ in Set.Ioo a b, ‖gk_fun k t - f_ext (t - δ k)‖ ^ 2) +
              2 * (∫ t : ℝ in Set.Ioo a b, ‖f_ext (t - δ k) - f_ext t‖ ^ 2) := hmono2
        _ ≤ 2 * (M₀ ^ 2 * δ k) + 2 * ∫ t : ℝ, ‖f_ext (t - δ k) - f_ext t‖ ^ 2 := by gcongr
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hε2 := (Metric.tendsto_nhds.mp hsq_tend) (ε ^ 2) (sq_pos_of_pos hε)
    refine hε2.mono fun k hk ↦ ?_
    rw [Real.dist_0_eq_abs, abs_of_nonneg (sq_nonneg _)] at hk
    rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg (gk k - f)), ← Real.sqrt_sq hε.le]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hk
  exact (Submodule.isClosed_topologicalClosure _).mem_of_tendsto htend_l2
    (Eventually.of_forall hgk_in_span)

/-- **Luxemburg--Korevaar Theorem 8.2 (subset form)**: for `a < b`, `Λ` satisfying
`IsMuntzExpCondition Λ`, and any `S : Set ℕ`, `f ∈ expIntervalSubSpanClosure a b Λ S` if and
only if `f` agrees almost everywhere on `(a, b)` with a half-plane Dirichlet series
`∑' n, c n * exp (Λ n * z)` on `{z | z.re < b}` supported on `S` (`∀ n ∉ S, c n = 0`). -/
theorem mem_expIntervalSubSpanClosure_iff {a b : ℝ} (hab : a < b) {Λ : ℕ → ℝ}
    (hΛ : IsMuntzExpCondition Λ) (S : Set ℕ)
    (f : Lp ℂ 2 (volume.restrict (Set.Ioo a b))) :
    f ∈ expIntervalSubSpanClosure a b Λ S ↔
      ∃ (c : ℕ → ℂ) (g : ℂ → ℂ), (∀ n ∉ S, c n = 0) ∧
        IsHalfPlaneDirichletSeries b Λ c g ∧
        (f : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioo a b)] fun t : ℝ ↦ g (t : ℂ) :=
  ⟨mem_expIntervalSubSpanClosure_forward hab hΛ, fun ⟨_, _, hcS, hg, hfg⟩ ↦
    mem_expIntervalSubSpanClosure_backward hab hcS hg hfg⟩

/-- **Luxemburg--Korevaar Theorem 8.2**: for `a < b` and `Λ` satisfying
`IsMuntzExpCondition Λ`, `f ∈ expIntervalSpanClosure a b Λ` if and only if `f` agrees almost
everywhere on `(a, b)` with a half-plane Dirichlet series `∑' n, c n * exp (Λ n * z)` on
`{z | z.re < b}`. -/
theorem mem_expIntervalSpanClosure_iff {a b : ℝ} (hab : a < b) {Λ : ℕ → ℝ}
    (hΛ : IsMuntzExpCondition Λ) (f : Lp ℂ 2 (volume.restrict (Set.Ioo a b))) :
    f ∈ expIntervalSpanClosure a b Λ ↔
      ∃ (c : ℕ → ℂ) (g : ℂ → ℂ),
        IsHalfPlaneDirichletSeries b Λ c g ∧
        (f : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioo a b)] fun t : ℝ ↦ g (t : ℂ) := by
  rw [← expIntervalSubSpanClosure_univ, mem_expIntervalSubSpanClosure_iff hab hΛ Set.univ]
  simp only [Set.mem_univ, not_true_eq_false, IsEmpty.forall_iff, implies_true, true_and]

private lemma isMuntzExpCondition_sq_add_one :
    IsMuntzExpCondition (fun k : ℕ ↦ ((k : ℝ) + 1) ^ 2) := by
  refine ⟨fun k ↦ by positivity, ⟨1, zero_lt_one, fun k ↦ ?_⟩, ?_⟩
  · push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  · have hp : Summable (fun k : ℕ ↦ (k : ℝ) ^ (-2 : ℝ)) :=
      Real.summable_nat_rpow.mpr (by norm_num)
    have hp' := (summable_nat_add_iff 1).mpr hp
    refine hp'.hasSum.congr_fun (fun k ↦ ?_) |>.summable
    have hpos_k : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
    rw [Nat.cast_add, Nat.cast_one, Real.rpow_neg hpos_k, show (2 : ℝ) = ((2 : ℕ) : ℝ) by
      norm_num, Real.rpow_natCast]

/-- Positive witness for `mem_expIntervalSpanClosure_iff`: for `Λ k = (k + 1) ^ 2` on `(0, 1)`,
`expIntervalLp 0 1 (Λ 0)` lies in `expIntervalSpanClosure 0 1 Λ` and admits the single-term
Dirichlet series `z ↦ exp ((Λ 0 : ℂ) * z)` on `{z | z.re < 1}`. -/
theorem luxemburgKorevaar_dirichlet_witness :
    let Λ : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1) ^ 2
    IsMuntzExpCondition Λ ∧
      expIntervalLp 0 1 (Λ 0) ∈ expIntervalSpanClosure 0 1 Λ ∧
      IsHalfPlaneDirichletSeries 1 Λ (fun n : ℕ ↦ if n = 0 then 1 else 0)
        (fun z : ℂ ↦ Complex.exp ((Λ 0 : ℂ) * z)) := by
  intro Λ
  have hdiff : Differentiable ℂ (fun z : ℂ ↦ Complex.exp ((Λ 0 : ℂ) * z)) := by fun_prop
  refine ⟨isMuntzExpCondition_sq_add_one, expIntervalLp_mem_expIntervalSpanClosure 0 1 Λ 0,
    ⟨hdiff.differentiableOn.analyticOnNhd (isOpen_lt Complex.continuous_re continuous_const),
      fun K _ _ ↦ ?_⟩⟩
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  refine eventually_atTop.mpr ⟨1, fun N hN z _ ↦ ?_⟩
  have hsum : ∑ n ∈ Finset.range N, (if n = 0 then (1 : ℂ) else 0) *
      Complex.exp ((Λ n : ℂ) * z) = Complex.exp ((Λ 0 : ℂ) * z) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
    rw [Finset.sum_range_succ']
    simp
  rw [hsum]
  simpa using hε

/-- Negative witness for `mem_expIntervalSpanClosure_iff`: for `Λ k = (k + 1) ^ 2` on `(0, 1)`,
the mode `expIntervalLp 0 1 (1 / 2)` does not lie in `expIntervalSpanClosure 0 1 Λ`. -/
theorem not_mem_expIntervalSpanClosure_one_sub_witness :
    let Λ : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1) ^ 2
    expIntervalLp 0 1 (1 / 2) ∉ expIntervalSpanClosure 0 1 Λ := by
  intro Λ hmem
  let Λ' : ℕ → ℝ := fun k ↦ if k = 0 then (1 / 2 : ℝ) else (k : ℝ) ^ 2
  have hpos' : ∀ k : ℕ, 0 < Λ' k := fun k ↦ by
    cases k with
    | zero => norm_num [Λ']
    | succ m =>
        simp only [Λ', Nat.succ_ne_zero, ↓reduceIte]
        positivity
  have hsep' : ∀ k : ℕ, (1 / 2 : ℝ) ≤ Λ' (k + 1) - Λ' k := fun k ↦ by
    cases k with
    | zero => norm_num [Λ']
    | succ m =>
        simp only [Λ', Nat.succ_ne_zero, ↓reduceIte]
        push_cast
        nlinarith [Nat.cast_nonneg (α := ℝ) m]
  have hsum' : Summable (fun k : ℕ ↦ (Λ' k)⁻¹) := by
    rw [← summable_nat_add_iff 1]
    have heq : (fun k : ℕ ↦ (Λ' (k + 1))⁻¹) = fun k : ℕ ↦ (Λ k)⁻¹ := by
      ext k
      simp only [Λ', Λ, Nat.succ_ne_zero, ↓reduceIte]
      push_cast
      rfl
    rw [heq]
    exact isMuntzExpCondition_sq_add_one.summable_inv
  have hΛ' : IsMuntzExpCondition Λ' := ⟨hpos', ⟨1 / 2, by norm_num, hsep'⟩, hsum'⟩
  have hsub_eq :
      expIntervalSpanClosure 0 1 Λ = expIntervalSubSpanClosure 0 1 Λ' {k : ℕ | k ≠ 0} := by
    rw [expIntervalSpanClosure_def, expIntervalSubSpanClosure_def]
    congr 2
    ext v
    simp only [Set.mem_range, Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨m, rfl⟩
      refine ⟨m + 1, Nat.succ_ne_zero m, ?_⟩
      congr 1
      simp only [Λ', Λ, Nat.succ_ne_zero, ↓reduceIte]
      push_cast
      rfl
    · rintro ⟨k, hk, rfl⟩
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
      refine ⟨m, ?_⟩
      congr 1
      simp only [Λ', Λ, Nat.succ_ne_zero, ↓reduceIte]
      push_cast
      rfl
  rw [hsub_eq] at hmem
  obtain ⟨m, hm, hdist⟩ := luxemburgKorevaar_dist_ge zero_lt_one hΛ' one_pos
  have hlow := hdist 0 (expIntervalLp 0 1 (1 / 2)) hmem
  have h0 : Λ' 0 = 1 / 2 := by simp [Λ']
  simp only [h0, sub_self, norm_zero] at hlow
  have hm_pos : 0 < m * Real.exp ((1 - 1) * (1 / 2)) := mul_pos hm (Real.exp_pos _)
  linarith

end DirichletSpanTheorem

end MeasureTheory
