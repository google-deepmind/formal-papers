/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.WeightedGraph.StochasticCompleteness
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Green Kernels and Mean Exit Times on Weighted Graphs

This module develops finite-domain, general-domain, and global Green kernels and mean exit times
for locally finite weighted graphs $(X, b, m)$ over `WeightedGraph.dirichletHeatKernel`,
`WeightedGraph.domainHeatKernel`, and `WeightedGraph.minimalHeatKernel`, using only standard Lean
axioms.

## Main declarations

- **Countability**: `WeightedGraph.countable_of_connected_of_isLocallyFiniteWeight`.
- **Finite Dirichlet Green kernel**: `WeightedGraph.dirichletGreenKernelFin`,
  `WeightedGraph.dirichletGreenKernelFinReal`, Neumann series
  `WeightedGraph.dirichletGreenKernelFin_eq_tsum_uniformized`, finiteness, heat-kernel decay
  (`WeightedGraph.tendsto_dirichletHeatKernel_atTop_zero`), finite Poisson equations
  (`WeightedGraph.weightedFormalLaplacian_dirichletGreenKernelFinReal`,
  `WeightedGraph.formalLaplacian_dirichletGreenKernelFinReal`), uniqueness, conformal invariance,
  and diagonal positivity.
- **Domain and global Green kernels**: `WeightedGraph.dirichletGreenKernel`,
  `WeightedGraph.greenKernel`, `WeightedGraph.IsNonParabolic`, exhaustion convergence,
  connectedness dichotomy, conformal invariance, domain/global Poisson equations, and
  `WeightedGraph.isStochasticallyComplete_of_not_isNonParabolic`.
- **Mean exit times**: `WeightedGraph.dirichletMeanExitTimeFin`,
  `WeightedGraph.dirichletMeanExitTimeFinReal`, `WeightedGraph.dirichletMeanExitTime`,
  `WeightedGraph.meanExitTime`, finite/domain/global Poisson equations, exhaustion convergence,
  Tonelli identities, finiteness dichotomy, and minimality.
- **Concrete benchmarks**: `WeightedGraph.meanExitTime_pathWeight_eq_top`,
  `WeightedGraph.dirichletGreenKernelFinReal_pathWeight_singleton_zero`,
  `WeightedGraph.isNonParabolic_natExplosiveWeight`.

## References

- M. Keller, D. Lenz, and R. K. Wojciechowski, *Graphs and Discrete Dirichlet Spaces*,
  Grundlehren der mathematischen Wissenschaften 358, Springer, 2021.
- W. Woess, *Random Walks on Infinite Graphs and Groups*,
  Cambridge Tracts in Mathematics 138, Cambridge University Press, 2000.
* Andrea Adriani, Alberto G. Setti, *The $ L^1 $-Liouville property on graphs*, arXiv:2305.01300
  (2023) (CC BY 4.0). -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace WeightedGraph

variable {X : Type*} {b : X → X → ℝ} {m : X → ℝ}

/-! ### 1. Countability of Connected Locally Finite Graphs -/

private def stepBall (b : X → X → ℝ) (x₀ : X) : ℕ → Set X
  | 0 => {x₀}
  | n + 1 => stepBall b x₀ n ∪ ⋃ y ∈ stepBall b x₀ n, {z | b y z ≠ 0}

private lemma stepBall_finite (hfin : IsLocallyFiniteWeight b) (x₀ : X) :
    ∀ n : ℕ, (stepBall b x₀ n).Finite
  | 0 => Set.finite_singleton x₀
  | n + 1 =>
    (stepBall_finite hfin x₀ n).union ((stepBall_finite hfin x₀ n).biUnion fun y _ ↦ hfin y)

private lemma mem_stepBall_of_walk {hb : IsGraphWeight b} {x₀ a c : X}
    (w : (supportGraph b hb).Walk a c) :
    ∀ k : ℕ, a ∈ stepBall b x₀ k → c ∈ stepBall b x₀ (k + w.length) := by
  induction w with
  | nil => intro k hk; simpa using hk
  | @cons a u c hadj _ ih =>
    intro k ha
    have hu : u ∈ stepBall b x₀ (k + 1) :=
      Or.inr (Set.mem_biUnion ha ((supportGraph_adj b hb a u).mp hadj).ne')
    simpa [SimpleGraph.Walk.length_cons, Nat.add_assoc, Nat.add_comm 1] using ih (k + 1) hu

private lemma countable_reachable (hb : IsGraphWeight b) (hfin : IsLocallyFiniteWeight b)
    (x₀ : X) : {y : X | (supportGraph b hb).Reachable x₀ y}.Countable := by
  refine (Set.countable_iUnion fun n ↦ (stepBall_finite hfin x₀ n).countable).mono ?_
  rintro y ⟨w⟩
  exact Set.mem_iUnion.mpr
    ⟨w.length, by simpa using mem_stepBall_of_walk (x₀ := x₀) w 0 (Set.mem_singleton x₀)⟩

/-- Every connected locally finite weighted graph has a countable vertex set. -/
theorem countable_of_connected_of_isLocallyFiniteWeight (hb : IsGraphWeight b)
    (hfin : IsLocallyFiniteWeight b) (hconn : (supportGraph b hb).Connected) : Countable X := by
  obtain ⟨x₀⟩ := hconn.nonempty
  have huniv : (Set.univ : Set X) = {y : X | (supportGraph b hb).Reachable x₀ y} := by
    ext y; simp [hconn x₀ y]
  exact Set.countable_univ_iff.mp (huniv ▸ countable_reachable hb hfin x₀)

private lemma exists_exiting_exhaustion (hb : IsGraphWeight b) (hfin : IsLocallyFiniteWeight b)
    (hconn : (supportGraph b hb).Connected) {U : Set X} (hU : Uᶜ.Nonempty ∨ Infinite X) :
    ∃ S : ℕ → Finset X, Monotone S ∧ (⋃ n, (S n : Set X)) = U ∧
      ∀ n, ExitsFinset b hb (S n) := by
  classical
  have hUc : U.Countable := (Set.countable_univ_iff.mpr
    (countable_of_connected_of_isLocallyFiniteWeight hb hfin hconn)).mono (Set.subset_univ U)
  have hEx : ∃ S : ℕ → Finset X, Monotone S ∧ (⋃ n, (S n : Set X)) = U := by
    by_cases hne : U.Nonempty
    · obtain ⟨f, hf⟩ := hUc.exists_eq_range hne
      refine ⟨fun n ↦ (Finset.range (n + 1)).image f, fun _ _ hmn ↦
        Finset.image_subset_image (Finset.range_mono (Nat.add_le_add_right hmn 1)), ?_⟩
      ext x; simp only [Set.mem_iUnion, Finset.mem_coe, Finset.mem_image, Finset.mem_range]
      refine ⟨fun ⟨_, k, _, hk⟩ ↦ hf ▸ hk ▸ Set.mem_range_self k, fun hx ↦ ?_⟩
      rw [hf] at hx; obtain ⟨k, rfl⟩ := hx; exact ⟨k, k, Nat.lt_succ_self k, rfl⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hne; subst hne
      exact ⟨fun _ ↦ ∅, fun _ _ _ ↦ Finset.Subset.refl _, by simp⟩
  obtain ⟨S, hmono, huniv⟩ := hEx
  refine ⟨S, hmono, huniv, fun n ↦ ?_⟩
  rcases hU with ⟨z, hz⟩ | hinf
  · exact ExitsFinset.of_connected_of_compl_nonempty hconn
      ⟨z, fun hm ↦ hz (huniv ▸ Set.mem_iUnion.mpr ⟨n, hm⟩)⟩
  · exact ExitsFinset.of_connected_of_infinite hconn (S n)

private lemma tendsto_weightedFormalLaplacian_of_pointwise {α : Type*} {l : Filter α}
    (hfin : IsLocallyFiniteWeight b) (m : X → ℝ) {f : α → X → ℝ} {g : X → ℝ} {y : X}
    (hy : Tendsto (fun a ↦ f a y) l (nhds (g y)))
    (hnb : ∀ z ∈ (hfin y).toFinset, Tendsto (fun a ↦ f a z) l (nhds (g z))) :
    Tendsto (fun a ↦ weightedFormalLaplacian b m (f a) y) l
      (nhds (weightedFormalLaplacian b m g y)) := by
  simp_rw [weightedFormalLaplacian_eq_sum_toFinset hfin]
  exact (tendsto_finsetSum _ fun z hz ↦
    tendsto_const_nhds.mul (hy.sub (hnb z hz))).const_mul (m y)⁻¹

private lemma uniformBound_pos (hb : IsGraphWeight b) (hm : ∀ z, 0 < m z) (S : Finset X) :
    0 < 1 + ∑ z ∈ S, normWeightedDegree b m z := by
  linarith [Finset.sum_nonneg fun z (_ : z ∈ S) ↦
    normWeightedDegree_nonneg hb (fun w ↦ (hm w).le) z]

private lemma normWeightedDegree_le_uniformBound (hb : IsGraphWeight b) (hm : ∀ z, 0 < m z)
    {S : Finset X} {z : X} (hz : z ∈ S) :
    normWeightedDegree b m z ≤ 1 + ∑ w ∈ S, normWeightedDegree b m w := by
  linarith [Finset.single_le_sum
    (fun w (_ : w ∈ S) ↦ normWeightedDegree_nonneg hb (fun y ↦ (hm y).le) w) hz]

private lemma eq_of_weightedFormalLaplacian_eq_on (hb : IsGraphWeight b)
    (hfin : IsLocallyFiniteWeight b) (hm : ∀ z, 0 < m z) {S : Finset X}
    (hexit : ExitsFinset b hb S) {u v : X → ℝ}
    (hlap : ∀ z ∈ S, weightedFormalLaplacian b m u z = weightedFormalLaplacian b m v z)
    (hout : ∀ z, z ∉ S → u z = v z) : u = v := by
  ext y; by_cases hy : y ∈ S
  · exact le_antisymm
      (le_of_weightedFormalLaplacian_le_on hb hfin hm hexit (fun z hz ↦ (hlap z hz).le)
        (fun _ _ w hw _ ↦ (hout w hw).le) y hy)
      (le_of_weightedFormalLaplacian_le_on hb hfin hm hexit (fun z hz ↦ (hlap z hz).symm.le)
        (fun _ _ w hw _ ↦ (hout w hw).symm.le) y hy)
  · exact hout y hy

/-! ### 2. Finite Dirichlet Green Kernel -/

/-- The finite Dirichlet Green kernel
$G_S(x, y) = \int_0^\infty p_t^S(x, y)\,dt \in [0, \infty]$ on a finite set $S \subseteq X$. -/
noncomputable def dirichletGreenKernelFin (b : X → X → ℝ) (m : X → ℝ) (S : Finset X)
    (x y : X) : ℝ≥0∞ :=
  ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (dirichletHeatKernel b m S t x y)

lemma dirichletGreenKernelFin_def (b : X → X → ℝ) (m : X → ℝ) (S : Finset X) (x y : X) :
    dirichletGreenKernelFin b m S x y =
      ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (dirichletHeatKernel b m S t x y) := by rfl

/-- Symmetry of the finite Dirichlet Green kernel: $G_S(x, y) = G_S(y, x)$. -/
theorem dirichletGreenKernelFin_symm (hb : IsGraphWeight b) (m : X → ℝ) (S : Finset X)
    (x y : X) : dirichletGreenKernelFin b m S x y = dirichletGreenKernelFin b m S y x := by
  simp only [dirichletGreenKernelFin_def]; congr 1; ext t; rw [dirichletHeatKernel_symm hb m]

/-- Domain monotonicity of the finite Dirichlet Green kernel: if $S_1 \subseteq S_2$, then
$G_{S_1}(x, y) \le G_{S_2}(x, y)$. -/
theorem dirichletGreenKernelFin_mono (hb : IsGraphWeight b) (hm : ∀ z, 0 < m z)
    {S₁ S₂ : Finset X} (hsub : S₁ ⊆ S₂) (x y : X) :
    dirichletGreenKernelFin b m S₁ x y ≤ dirichletGreenKernelFin b m S₂ x y := by
  simp only [dirichletGreenKernelFin_def]
  exact lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦
    ENNReal.ofReal_le_ofReal (dirichletHeatKernel_mono hb hm hsub ht.le x y))

@[simp] lemma dirichletGreenKernelFin_of_notMem_left (b : X → X → ℝ) (m : X → ℝ) (S : Finset X)
    {x : X} (hx : x ∉ S) (y : X) : dirichletGreenKernelFin b m S x y = 0 := by
  simp [dirichletGreenKernelFin_def, dirichletHeatKernel_of_notMem_left b m _ hx y]

@[simp] lemma dirichletGreenKernelFin_of_notMem_right (b : X → X → ℝ) (m : X → ℝ) (S : Finset X)
    (x : X) {y : X} (hy : y ∉ S) : dirichletGreenKernelFin b m S x y = 0 := by
  simp [dirichletGreenKernelFin_def, dirichletHeatKernel_of_notMem_right b m _ x hy]

private lemma lintegral_poissonTerm {Λ : ℝ} (hΛ : 0 < Λ) (n : ℕ) :
    ∫⁻ t in Set.Ioi (0 : ℝ),
      ENNReal.ofReal (Real.exp (-(t * Λ)) * ((t * Λ) ^ n / (Nat.factorial n : ℝ))) =
    ENNReal.ofReal Λ⁻¹ := by
  let g : ℝ → ℝ := fun t ↦ Real.exp (-(t * Λ)) * ((t * Λ) ^ n / (Nat.factorial n : ℝ))
  let F : ℝ → ℝ := fun t ↦
    -Λ⁻¹ * Real.exp (-(t * Λ)) * ∑ k ∈ Finset.range (n + 1), (t * Λ) ^ k / (Nat.factorial k : ℝ)
  have hderiv : ∀ t : ℝ, HasDerivAt F (g t) t := fun t ↦ by
    have h1 : HasDerivAt (fun s ↦ -Λ⁻¹ * Real.exp (-(s * Λ))) (Real.exp (-(t * Λ))) t := by
      have ha : HasDerivAt (fun s ↦ -(s * Λ)) (-Λ) t := by
        simpa [mul_comm] using (hasDerivAt_id' t).const_mul (-Λ)
      convert ha.exp.const_mul (-Λ⁻¹) using 1; field_simp [hΛ.ne']
    have h2 : HasDerivAt
        (fun s ↦ ∑ k ∈ Finset.range (n + 1), (s * Λ) ^ k / (Nat.factorial k : ℝ))
        (Λ * ∑ k ∈ Finset.range n, (t * Λ) ^ k / (Nat.factorial k : ℝ)) t := by
      have hterm : ∀ k ∈ Finset.range (n + 1),
          HasDerivAt (fun s ↦ (s * Λ) ^ k / (Nat.factorial k : ℝ))
            (if k = 0 then 0 else Λ * ((t * Λ) ^ (k - 1) / (Nat.factorial (k - 1) : ℝ))) t := by
        intro k _; cases k with
        | zero => simp [hasDerivAt_const]
        | succ r =>
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
          have hlin : HasDerivAt (fun s : ℝ ↦ s * Λ) Λ t := by
            simpa using (hasDerivAt_id' t).mul_const Λ
          convert (hlin.fun_pow (r + 1)).div_const (Nat.factorial (r + 1) : ℝ) using 1
          rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
          have hrf : (Nat.factorial r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
          have hr1 : ((r : ℝ) + 1) ≠ 0 := by positivity
          field_simp [hrf, hr1]
      convert HasDerivAt.fun_sum hterm using 1; rw [Finset.sum_range_succ']; simp [Finset.mul_sum]
    convert h1.mul h2 using 1; dsimp [g]; rw [Finset.sum_range_succ]; field_simp [hΛ.ne']; ring
  have hFtend : Tendsto F atTop (nhds 0) := by
    have hterm : ∀ k ∈ Finset.range (n + 1), Tendsto
        (fun t : ℝ ↦ Real.exp (-(t * Λ)) * ((t * Λ) ^ k / (Nat.factorial k : ℝ)))
        atTop (nhds 0) := fun k _ ↦ by
      have hdiv := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp
        (Filter.Tendsto.atTop_mul_const hΛ tendsto_id)).div_const (Nat.factorial k : ℝ)
      rw [zero_div] at hdiv; exact hdiv.congr fun t ↦ by dsimp [Function.comp_def]; ring
    have hsum := (tendsto_finsetSum (Finset.range (n + 1)) hterm).const_mul (-Λ⁻¹)
    simp only [Finset.sum_const_zero, mul_zero] at hsum
    exact hsum.congr fun t ↦ by simp [F, Finset.mul_sum, mul_assoc]
  have hg_nn : ∀ t ∈ Set.Ioi (0 : ℝ), 0 ≤ g t := fun t ht ↦ by
    have ht0 := le_of_lt ht; dsimp [g]; positivity
  have hint := integrableOn_Ioi_deriv_of_nonneg' (a := 0) (fun t _ ↦ hderiv t) hg_nn hFtend
  have heq := integral_Ioi_of_hasDerivAt_of_nonneg' (a := 0) (fun t _ ↦ hderiv t) hg_nn hFtend
  have hF0 : F 0 = -Λ⁻¹ := by simp [F, Finset.sum_range_succ']
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (ae_restrict_of_forall_mem measurableSet_Ioi hg_nn), heq, hF0, zero_sub, neg_neg]

/-- **Uniformized Neumann series for the finite Dirichlet Green kernel**: for $x, y \in S$ and
$\Lambda > 0$ bounding $\mathrm{Deg}_{b, m}$ on $S$,
$G_S(x, y) = \sum_{n = 0}^\infty (\Lambda \, m(y))^{-1} P_{S, \Lambda}^n(x, y)$. -/
theorem dirichletGreenKernelFin_eq_tsum_uniformized [DecidableEq X] (hb : IsGraphWeight b)
    (hm : ∀ z, 0 < m z) {S : Finset X} {Λ : ℝ} (hΛ : 0 < Λ)
    (hdeg : ∀ z ∈ S, normWeightedDegree b m z ≤ Λ) {x y : X} (hx : x ∈ S) (hy : y ∈ S) :
    dirichletGreenKernelFin b m S x y =
      ∑' n : ℕ, ENNReal.ofReal
        ((Λ * m y)⁻¹ * (uniformizedMatrix b m S Λ ^ n) ⟨x, hx⟩ ⟨y, hy⟩) := by
  have hPnn := isEntrywiseNonneg_uniformizedMatrix hb hm hΛ hdeg
  rw [dirichletGreenKernelFin_def]
  have hpt : ∀ t ∈ Set.Ioi (0 : ℝ),
      ENNReal.ofReal (dirichletHeatKernel b m S t x y) =
        ∑' n : ℕ, ENNReal.ofReal (Real.exp (-(t * Λ)) * ((t * Λ) ^ n / (Nat.factorial n : ℝ)) *
          (uniformizedMatrix b m S Λ ^ n) ⟨x, hx⟩ ⟨y, hy⟩ / m y) := fun t ht ↦ by
    have hsum := hasSum_dirichletHeatKernel_uniformized hb hm S hΛ.ne' (le_of_lt ht) hx hy
    rw [← hsum.tsum_eq, ENNReal.ofReal_tsum_of_nonneg _ hsum.summable]
    intro n; have hpn := (hPnn.pow n) ⟨x, hx⟩ ⟨y, hy⟩; have ht0 := le_of_lt ht
    have hmy := hm y; positivity
  rw [setLIntegral_congr_fun measurableSet_Ioi hpt, lintegral_tsum fun n ↦
    (show Measurable fun t : ℝ ↦ Real.exp (-(t * Λ)) * ((t * Λ) ^ n / (Nat.factorial n : ℝ)) *
      (uniformizedMatrix b m S Λ ^ n) ⟨x, hx⟩ ⟨y, hy⟩ / m y by
        fun_prop).ennreal_ofReal.aemeasurable]
  refine tsum_congr fun n ↦ ?_
  have hsplit : ∀ t ∈ Set.Ioi (0 : ℝ),
      ENNReal.ofReal (Real.exp (-(t * Λ)) * ((t * Λ) ^ n / (Nat.factorial n : ℝ)) *
          (uniformizedMatrix b m S Λ ^ n) ⟨x, hx⟩ ⟨y, hy⟩ / m y) =
        ENNReal.ofReal (Real.exp (-(t * Λ)) * ((t * Λ) ^ n / (Nat.factorial n : ℝ))) *
          ENNReal.ofReal ((uniformizedMatrix b m S Λ ^ n) ⟨x, hx⟩ ⟨y, hy⟩ / m y) := fun t ht ↦ by
    have ht0 := le_of_lt ht; rw [mul_div_assoc, ENNReal.ofReal_mul (by positivity)]
  rw [setLIntegral_congr_fun measurableSet_Ioi hsplit, lintegral_mul_const _
    (show Measurable fun t : ℝ ↦
      Real.exp (-(t * Λ)) * ((t * Λ) ^ n / (Nat.factorial n : ℝ)) by fun_prop).ennreal_ofReal,
    lintegral_poissonTerm hΛ n, ← ENNReal.ofReal_mul (inv_nonneg.mpr hΛ.le)]
  congr 1; rw [div_eq_mul_inv, mul_inv_rev]; ring

private lemma uniformizedMatrix_rowSum_eq (hb : IsGraphWeight b) (m : X → ℝ) (S : Finset X)
    (Λ : ℝ) (u : S) : ∑ v : S, uniformizedMatrix b m S Λ u v =
      1 - weightedDegree b u.val / (Λ * m u.val) + (∑ v ∈ S, b u.val v) / (Λ * m u.val) := by
  classical
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u), uniformizedMatrix_apply_self,
    normWeightedDegree_apply, div_div, mul_comm (m u.val) Λ]
  congr 1
  calc ∑ v ∈ Finset.univ.erase u, uniformizedMatrix b m S Λ u v
      = (∑ v ∈ Finset.univ.erase u, b u.val v.val) / (Λ * m u.val) := by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun v hv ↦
          uniformizedMatrix_apply_ne b m S Λ (Finset.ne_of_mem_erase hv).symm
    _ = (∑ v : S, b u.val v.val) / (Λ * m u.val) := by
        congr 1; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u), hb.diag, zero_add]
    _ = (∑ v ∈ S, b u.val v) / (Λ * m u.val) := by rw [Finset.sum_coe_sort S (fun v ↦ b u.val v)]

private lemma uniformizedMatrix_rowSum_lt_one_of_exit (hb : IsGraphWeight b)
    (hfin : IsLocallyFiniteWeight b) (hm : ∀ z, 0 < m z) {S : Finset X} {Λ : ℝ} (hΛ : 0 < Λ)
    {u : S} {z : X} (hz : z ∉ S) (hadj : (supportGraph b hb).Adj u.val z) :
    ∑ v : S, uniformizedMatrix b m S Λ u v < 1 := by
  classical
  rw [uniformizedMatrix_rowSum_eq hb m S Λ u]
  have hbz_pos : 0 < b u.val z := (supportGraph_adj b hb u.val z).mp hadj
  have hlt : ∑ v ∈ S, b u.val v < weightedDegree b u.val := by
    rw [weightedDegree_eq_sum_of_subset (S := insert z (S ∪ (hfin u.val).toFinset)) fun y hy ↦
      Finset.mem_insert_of_mem (Finset.mem_union_right _ ((hfin u.val).mem_toFinset.mpr hy))]
    calc ∑ v ∈ S, b u.val v < b u.val z + ∑ v ∈ S, b u.val v := by linarith
      _ = ∑ v ∈ insert z S, b u.val v := (Finset.sum_insert hz).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.insert_subset_insert z Finset.subset_union_left) fun w _ _ ↦ hb.nonneg _ w
  linarith [div_lt_div_of_pos_right hlt (mul_pos hΛ (hm u.val))]

private lemma rowSum_mul_le_at {ι : Type*} [Fintype ι] {A B : Matrix ι ι ℝ}
    (hA : A.IsEntrywiseNonneg) {cB : ℝ} (hrB : ∀ w, ∑ v, B w v ≤ cB) (u : ι) :
    ∑ v, (A * B) u v ≤ (∑ w, A u w) * cB := by
  calc ∑ v, (A * B) u v = ∑ w, A u w * ∑ v, B w v := by
        simp only [Matrix.mul_apply]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun w _ ↦ (Finset.mul_sum _ _ _).symm
    _ ≤ ∑ w, A u w * cB := Finset.sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_left (hrB w) (hA u w)
    _ = (∑ w, A u w) * cB := (Finset.sum_mul _ _ _).symm

private lemma pow_pos_of_walk [DecidableEq X] {hb : IsGraphWeight b} (hm : ∀ z, 0 < m z)
    {S : Finset X} {Λ : ℝ} (hΛ : 0 < Λ) (hdeg : ∀ z ∈ S, normWeightedDegree b m z ≤ Λ) {u w : S}
    (p : ((supportGraph b hb).induce (S : Set X)).Walk u w) :
    0 < (uniformizedMatrix b m S Λ ^ p.length) u w := by
  have hPnn := isEntrywiseNonneg_uniformizedMatrix hb hm hΛ hdeg
  induction p with
  | nil => simp
  | @cons a c d hadj q ih =>
    rw [SimpleGraph.Walk.length_cons, pow_succ', Matrix.mul_apply]
    have hPac : 0 < uniformizedMatrix b m S Λ a c := by
      rw [uniformizedMatrix_apply_ne b m S Λ hadj.ne]
      exact div_pos ((supportGraph_adj b hb a.val c.val).mp hadj) (mul_pos hΛ (hm a.val))
    exact lt_of_lt_of_le (mul_pos hPac ih) (Finset.single_le_sum
      (fun z _ ↦ mul_nonneg (hPnn a z) ((hPnn.pow q.length) z d)) (Finset.mem_univ c))

private lemma uniformizedMatrix_pow_le_geom [DecidableEq X] (hb : IsGraphWeight b)
    (hfin : IsLocallyFiniteWeight b) (hm : ∀ z, 0 < m z) {S : Finset X}
    (hexit : ExitsFinset b hb S) {Λ : ℝ} (hΛ : 0 < Λ)
    (hdeg : ∀ z ∈ S, normWeightedDegree b m z ≤ Λ) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ n : ℕ, ∀ u v : S,
      (uniformizedMatrix b m S Λ ^ n) u v ≤ ρ ^ (n / S.card) := by
  let P := uniformizedMatrix b m S Λ
  have hPnn := isEntrywiseNonneg_uniformizedMatrix hb hm hΛ hdeg
  have hr1 := uniformizedMatrix_rowSum_le_one hb hm S hΛ
  have hrp := uniformizedMatrix_pow_rowSum_le_one hb hm hΛ hdeg
  have hlt_card : ∀ u : S, ∑ v : S, (P ^ S.card) u v < 1 := fun u ↦ by
    obtain ⟨_, y, hy, z, hzS, ⟨walk⟩, hadj⟩ := hexit u.val u.property
    let path := walk.toPath
    have hlen : path.val.length + 1 ≤ S.card := by
      simpa [Fintype.card_coe, SimpleGraph.Walk.length_support] using
        path.property.support_nodup.length_le_card
    have hstep : ∑ v : S, (P ^ (path.val.length + 1)) u v < 1 := by
      calc ∑ v : S, (P ^ (path.val.length + 1)) u v
          = ∑ w : S, (P ^ path.val.length) u w * ∑ v : S, P w v := by
            simp only [pow_succ, Matrix.mul_apply]; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun w _ ↦ (Finset.mul_sum _ _ _).symm
        _ < ∑ w : S, (P ^ path.val.length) u w * 1 := Finset.sum_lt_sum
            (fun w _ ↦ mul_le_mul_of_nonneg_left (hr1 w) ((hPnn.pow path.val.length) u w))
            ⟨⟨y, hy⟩, Finset.mem_univ _, mul_lt_mul_of_pos_left
              (uniformizedMatrix_rowSum_lt_one_of_exit hb hfin hm hΛ hzS hadj)
              (pow_pos_of_walk hm hΛ hdeg path.val)⟩
        _ ≤ 1 := by simpa using hrp path.val.length u
    have hrem : S.card = path.val.length + 1 + (S.card - (path.val.length + 1)) := by omega
    rw [hrem, pow_add]
    exact (rowSum_mul_le_at (hPnn.pow (path.val.length + 1))
      (hrp _) u).trans_lt (by simpa using hstep)
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ : ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ u : S, ∑ v : S, (P ^ S.card) u v ≤ ρ := by
    by_cases hne : (Finset.univ : Finset S).Nonempty
    · obtain ⟨u₀, _, hu₀⟩ := Finset.exists_max_image Finset.univ
        (fun u : S ↦ ∑ v : S, (P ^ S.card) u v) hne
      exact ⟨_, Finset.sum_nonneg fun v _ ↦ (hPnn.pow S.card) u₀ v, hlt_card u₀,
        fun u ↦ hu₀ u (Finset.mem_univ u)⟩
    · exact ⟨0, le_rfl, zero_lt_one, fun u ↦ False.elim (hne ⟨u, Finset.mem_univ u⟩)⟩
  have hmul : ∀ q : ℕ, ∀ u : S, ∑ v : S, (P ^ (q * S.card)) u v ≤ ρ ^ q := fun q ↦ by
    induction q with
    | zero => intro u; simp [Matrix.one_apply]
    | succ q ih =>
      intro u; rw [Nat.succ_mul, pow_add, pow_succ]
      exact (rowSum_mul_le_at (hPnn.pow (q * S.card)) hρ u).trans
        (mul_le_mul_of_nonneg_right (ih u) hρ0)
  refine ⟨ρ, hρ0, hρ1, fun n u v ↦ ?_⟩
  have hdiv : n = (n / S.card) * S.card + n % S.card := by
    rw [mul_comm]; exact (Nat.div_add_mod n S.card).symm
  have hrow : ∑ w : S, (P ^ n) u w ≤ ρ ^ (n / S.card) := by
    conv_lhs => rw [hdiv, pow_add]
    exact (rowSum_mul_le_at (hPnn.pow ((n / S.card) * S.card))
      (hrp (n % S.card)) u).trans (by simpa using hmul (n / S.card) u)
  exact (Finset.single_le_sum (fun w _ ↦ (hPnn.pow n) u w) (Finset.mem_univ v)).trans hrow

private lemma summable_pow_div {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) {d : ℕ} (hd : 0 < d) :
    Summable (fun n : ℕ ↦ ρ ^ (n / d)) := by
  refine summable_of_sum_range_le (c := (d : ℝ) * (1 - ρ)⁻¹) (fun n ↦ pow_nonneg hρ0 _) ?_
  have hblock : ∀ Q : ℕ, ∑ n ∈ Finset.range (Q * d), ρ ^ (n / d) =
      (d : ℝ) * ∑ q ∈ Finset.range Q, ρ ^ q := fun Q ↦ by
    induction Q with
    | zero => simp
    | succ Q ih =>
      rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ, mul_add]; congr 1
      have hconst : ∀ r ∈ Finset.range d, ρ ^ ((Q * d + r) / d) = ρ ^ Q := fun r hr ↦ by
        rw [mul_comm Q d, Nat.mul_add_div hd, Nat.div_eq_of_lt (Finset.mem_range.mp hr), add_zero]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  intro N
  calc ∑ n ∈ Finset.range N, ρ ^ (n / d)
      ≤ ∑ n ∈ Finset.range ((N + 1) * d), ρ ^ (n / d) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by nlinarith))
          fun _ _ _ ↦ pow_nonneg hρ0 _
    _ = (d : ℝ) * ∑ q ∈ Finset.range (N + 1), ρ ^ q := hblock (N + 1)
    _ ≤ (d : ℝ) * (1 - ρ)⁻¹ := by
        have hgeom := hasSum_geometric_of_lt_one hρ0 hρ1
        exact mul_le_mul_of_nonneg_left ((hgeom.summable.sum_le_tsum (Finset.range (N + 1))
          fun k _ ↦ pow_nonneg hρ0 k).trans_eq hgeom.tsum_eq) (Nat.cast_nonneg d)

/-- Under `ExitsFinset b hb S`, the finite Dirichlet Green kernel is everywhere finite. -/
theorem dirichletGreenKernelFin_lt_top (hb : IsGraphWeight b) (hfin : IsLocallyFiniteWeight b)
    (hm : ∀ z, 0 < m z) {S : Finset X} (hexit : ExitsFinset b hb S) (x y : X) :
    dirichletGreenKernelFin b m S x y < ⊤ := by
  classical
  by_cases hx : x ∈ S
  · by_cases hy : y ∈ S
    · let Λ := 1 + ∑ z ∈ S, normWeightedDegree b m z
      have hΛ := uniformBound_pos hb hm S
      have hdeg : ∀ z ∈ S, normWeightedDegree b m z ≤ Λ :=
        fun _ hz ↦ normWeightedDegree_le_uniformBound hb hm hz
      obtain ⟨ρ, hρ0, hρ1, hρ⟩ := uniformizedMatrix_pow_le_geom hb hfin hm hexit hΛ hdeg
      have hPnn := isEntrywiseNonneg_uniformizedMatrix hb hm hΛ hdeg
      have hnn : ∀ n, 0 ≤ (Λ * m y)⁻¹ * (uniformizedMatrix b m S Λ ^ n) ⟨x, hx⟩ ⟨y, hy⟩ :=
        fun n ↦ mul_nonneg (inv_nonneg.mpr (mul_nonneg hΛ.le (hm y).le)) ((hPnn.pow n) _ _)
      have hsum : Summable (fun n ↦
          (Λ * m y)⁻¹ * (uniformizedMatrix b m S Λ ^ n) ⟨x, hx⟩ ⟨y, hy⟩) :=
        Summable.of_nonneg_of_le hnn
          (fun n ↦ mul_le_mul_of_nonneg_left (hρ n _ _)
            (inv_nonneg.mpr (mul_nonneg hΛ.le (hm y).le)))
          ((summable_pow_div hρ0 hρ1 (Finset.Nonempty.card_pos ⟨x, hx⟩)).mul_left _)
      rw [dirichletGreenKernelFin_eq_tsum_uniformized hb hm hΛ hdeg hx hy,
        ← ENNReal.ofReal_tsum_of_nonneg hnn hsum]
      exact ENNReal.ofReal_lt_top
    · rw [dirichletGreenKernelFin_of_notMem_right b m S x hy]; exact ENNReal.zero_lt_top
  · rw [dirichletGreenKernelFin_of_notMem_left b m S hx y]; exact ENNReal.zero_lt_top

/-- Real-valued finite Dirichlet Green kernel $g_S(x, y) := (G_S(x, y)).\mathrm{toReal}$. -/
noncomputable def dirichletGreenKernelFinReal (b : X → X → ℝ) (m : X → ℝ) (S : Finset X)
    (x y : X) : ℝ := (dirichletGreenKernelFin b m S x y).toReal

lemma dirichletGreenKernelFinReal_def (b : X → X → ℝ) (m : X → ℝ) (S : Finset X) (x y : X) :
    dirichletGreenKernelFinReal b m S x y = (dirichletGreenKernelFin b m S x y).toReal := by rfl

/-- Nonnegativity of the real-valued finite Dirichlet Green kernel: $0 \le g_S(x, y)$. -/
lemma dirichletGreenKernelFinReal_nonneg (b : X → X → ℝ) (m : X → ℝ) (S : Finset X) (x y : X) :
    0 ≤ dirichletGreenKernelFinReal b m S x y := ENNReal.toReal_nonneg

/-- Symmetry of the real-valued finite Dirichlet Green kernel: $g_S(x, y) = g_S(y, x)$. -/
theorem dirichletGreenKernelFinReal_symm (hb : IsGraphWeight b) (m : X → ℝ)
    (S : Finset X) (x y : X) :
    dirichletGreenKernelFinReal b m S x y = dirichletGreenKernelFinReal b m S y x := by
  simp only [dirichletGreenKernelFinReal_def, dirichletGreenKernelFin_symm hb m]

@[simp] lemma dirichletGreenKernelFinReal_of_notMem_left (b : X → X → ℝ) (m : X → ℝ) (S : Finset X)
    {x : X} (hx : x ∉ S) (y : X) : dirichletGreenKernelFinReal b m S x y = 0 := by
  simp [dirichletGreenKernelFinReal_def, dirichletGreenKernelFin_of_notMem_left b m S hx y]

@[simp] lemma dirichletGreenKernelFinReal_of_notMem_right (b : X → X → ℝ) (m : X → ℝ)
    (S : Finset X) (x : X) {y : X} (hy : y ∉ S) : dirichletGreenKernelFinReal b m S x y = 0 := by
  simp [dirichletGreenKernelFinReal_def, dirichletGreenKernelFin_of_notMem_right b m S x hy]

/-- Domain monotonicity of the real-valued finite Dirichlet Green kernel: if $S_1 \subseteq S_2$
and $S_2$ satisfies `ExitsFinset`, then $g_{S_1}(x, y) \le g_{S_2}(x, y)$. -/
theorem dirichletGreenKernelFinReal_mono (hb : IsGraphWeight b) (hfin : IsLocallyFiniteWeight b)
    (hm : ∀ z, 0 < m z) {S₁ S₂ : Finset X} (hsub : S₁ ⊆ S₂) (hexit₂ : ExitsFinset b hb S₂)
    (x y : X) :
    dirichletGreenKernelFinReal b m S₁ x y ≤ dirichletGreenKernelFinReal b m S₂ x y :=
  ENNReal.toReal_mono (dirichletGreenKernelFin_lt_top hb hfin hm hexit₂ x y).ne
    (dirichletGreenKernelFin_mono hb hm hsub x y)

private lemma integrableOn_dirichletHeatKernel (hb : IsGraphWeight b)
    (hfin : IsLocallyFiniteWeight b) (hm : ∀ z, 0 < m z) {S : Finset X}
    (hexit : ExitsFinset b hb S) (x y : X) :
    IntegrableOn (fun t ↦ dirichletHeatKernel b m S t x y) (Set.Ioi (0 : ℝ)) := by
  refine ⟨(continuous_dirichletHeatKernel hb hm S x y).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦
      dirichletHeatKernel_nonneg hb hm S ht.le x y)]
  exact dirichletGreenKernelFin_lt_top hb hfin hm hexit x y

private lemma dirichletGreenKernelFinReal_eq_integral (hb : IsGraphWeight b)
    (hfin : IsLocallyFiniteWeight b) (hm : ∀ z, 0 < m z) {S : Finset X}
    (hexit : ExitsFinset b hb S) (x y : X) :
    dirichletGreenKernelFinReal b m S x y =
      ∫ t in Set.Ioi (0 : ℝ), dirichletHeatKernel b m S t x y := by
  have hint := integrableOn_dirichletHeatKernel hb hfin hm hexit x y
  rw [dirichletGreenKernelFinReal_def, dirichletGreenKernelFin_def,
    ← ofReal_integral_eq_lintegral_ofReal hint
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦
        dirichletHeatKernel_nonneg hb hm S ht.le x y),
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioi
      fun t ht ↦ dirichletHeatKernel_nonneg hb hm S ht.le x y)]

/-- Under `ExitsFinset b hb S`, the finite Dirichlet heat kernel decays to $0$ as $t \to \infty$. -/
theorem tendsto_dirichletHeatKernel_atTop_zero (hb : IsGraphWeight b)
    (hfin : IsLocallyFiniteWeight b) (hm : ∀ z, 0 < m z) {S : Finset X}
    (hexit : ExitsFinset b hb S) (x y : X) :
    Tendsto (fun t ↦ dirichletHeatKernel b m S t x y) atTop (nhds 0) := by
  have hint := integrableOn_dirichletHeatKernel hb hfin hm hexit x y
  let L : ℝ := 2 * normWeightedDegree b m y * (m x)⁻¹ + 1
  have hL : 0 < L := by
    have : 0 ≤ 2 * normWeightedDegree b m y * (m x)⁻¹ := mul_nonneg (mul_nonneg (by norm_num)
      (normWeightedDegree_nonneg hb (fun z ↦ (hm z).le) y)) (inv_nonneg.mpr (hm x).le)
    linarith
  rw [Metric.tendsto_atTop]; intro ε hε
  let δ : ℝ := ε / (2 * L); have hδ : 0 < δ := div_pos hε (by positivity)
  have hF := intervalIntegral_tendsto_integral_Ioi 0 hint tendsto_id
  have hdiff : Tendsto (fun t : ℝ ↦ (∫ s in (0 : ℝ)..(t + δ), dirichletHeatKernel b m S s x y) -
      ∫ s in (0 : ℝ)..t, dirichletHeatKernel b m S s x y) atTop (nhds 0) := by
    simpa using (hF.comp (tendsto_id.atTop_add tendsto_const_nhds)).sub hF
  obtain ⟨T, hT⟩ := (Metric.tendsto_atTop.mp hdiff) (ε / 2 * δ) (by positivity)
  refine ⟨max T 0, fun t ht ↦ ?_⟩
  have ht0 : 0 ≤ t := le_trans (le_max_right T 0) ht
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (dirichletHeatKernel_nonneg hb hm S ht0 x y)]
  by_contra hge; push Not at hge
  have hlow : ∀ s ∈ Set.Icc t (t + δ), ε / 2 ≤ dirichletHeatKernel b m S s x y := fun s hs ↦ by
    have hst : |s - t| ≤ δ := by rw [abs_of_nonneg (sub_nonneg.mpr hs.1)]; linarith [hs.2]
    have hbd : |dirichletHeatKernel b m S s x y -
        dirichletHeatKernel b m S t x y| ≤ ε / 2 :=
      (abs_dirichletHeatKernel_sub_le hb hfin hm S ht0 (le_trans ht0 hs.1) x y).trans
        ((mul_le_mul (by dsimp [L]; linarith) hst (abs_nonneg _) hL.le).trans_eq
          (by dsimp [δ]; field_simp [hL.ne']))
    linarith [(abs_le.mp hbd).1]
  have hint_t : IntervalIntegrable (fun s ↦ dirichletHeatKernel b m S s x y) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht0).mpr (hint.mono_set Set.Ioc_subset_Ioi_self)
  have hint_td : IntervalIntegrable (fun s ↦ dirichletHeatKernel b m S s x y) volume
      t (t + δ) := ((continuousOn_dirichletHeatKernel hb hm S x y).mono fun s hs ↦ by
    rw [Set.uIcc_of_le (by linarith : t ≤ t + δ)] at hs; exact le_trans ht0 hs.1).intervalIntegrable
  have h1 := intervalIntegral.integral_mono_on (by linarith : t ≤ t + δ)
    intervalIntegrable_const hint_td hlow
  simp only [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left] at h1
  have hsub : (∫ s in (0 : ℝ)..(t + δ), dirichletHeatKernel b m S s x y) -
      (∫ s in (0 : ℝ)..t, dirichletHeatKernel b m S s x y) =
      ∫ s in t..(t + δ), dirichletHeatKernel b m S s x y := by
    linarith [intervalIntegral.integral_add_adjacent_intervals hint_t hint_td]
  have hlt := hT t (le_trans (le_max_left T 0) ht); rw [Real.dist_eq, sub_zero, hsub] at hlt
  linarith [le_abs_self (∫ s in t..(t + δ), dirichletHeatKernel b m S s x y)]

/-- **Finite Dirichlet Poisson equation** for $\Delta_{b, m}$: under `ExitsFinset b hb S`, for
$x, y \in S$, $(\Delta_{b, m} g_S(x, \cdot))(y) = m(x)^{-1} \mathbf{1}_{x = y}$. -/
theorem weightedFormalLaplacian_dirichletGreenKernelFinReal [DecidableEq X] (hb : IsGraphWeight b)
    (hfin : IsLocallyFiniteWeight b) (hm : ∀ z, 0 < m z) {S : Finset X}
    (hexit : ExitsFinset b hb S) {x y : X} (hx : x ∈ S) (hy : y ∈ S) :
    weightedFormalLaplacian b m (dirichletGreenKernelFinReal b m S x) y =
      if x = y then (m x)⁻¹ else 0 := by
  let g : ℝ → ℝ := fun t ↦ -weightedFormalLaplacian b m (dirichletHeatKernel b m S t x) y
  have hg_eq : g = fun t ↦ -((m y)⁻¹ * ∑ z ∈ (hfin y).toFinset,
      b y z * (dirichletHeatKernel b m S t x y - dirichletHeatKernel b m S t x z)) := by
    ext t; dsimp [g]; rw [weightedFormalLaplacian_eq_sum_toFinset hfin]
  have hterm_int : ∀ z ∈ (hfin y).toFinset, IntegrableOn (fun t ↦
      b y z * (dirichletHeatKernel b m S t x y - dirichletHeatKernel b m S t x z))
      (Set.Ioi (0 : ℝ)) := fun z _ ↦
    ((integrableOn_dirichletHeatKernel hb hfin hm hexit x y).sub
      (integrableOn_dirichletHeatKernel hb hfin hm hexit x z)).const_mul (b y z)
  have hg_int : IntegrableOn g (Set.Ioi (0 : ℝ)) := by
    rw [hg_eq]; exact Integrable.neg ((integrable_finsetSum _ hterm_int).const_mul (m y)⁻¹)
  have hFTC : ∀ T : ℝ, 0 ≤ T → ∫ t in (0 : ℝ)..T, g t =
      dirichletHeatKernel b m S T x y - dirichletHeatKernel b m S 0 x y := fun T hT ↦
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT
      ((continuousOn_dirichletHeatKernel hb hm S x y).mono fun _ h ↦ h.1)
      (fun t _ ↦ hasDerivAt_dirichletHeatKernel_weightedFormalLaplacian hb hm x hy t)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr
        (hg_int.mono_set Set.Ioc_subset_Ioi_self))
  have hint_val : ∫ t in Set.Ioi (0 : ℝ), g t = -dirichletHeatKernel b m S 0 x y := by
    have h0 : Tendsto (fun T : ℝ ↦
        dirichletHeatKernel b m S T x y - dirichletHeatKernel b m S 0 x y) atTop
        (nhds (-dirichletHeatKernel b m S 0 x y)) := by
      simpa using (tendsto_dirichletHeatKernel_atTop_zero hb hfin hm hexit x y).sub
        (tendsto_const_nhds (x := dirichletHeatKernel b m S 0 x y))
    refine tendsto_nhds_unique (intervalIntegral_tendsto_integral_Ioi 0 hg_int tendsto_id)
      (h0.congr' ?_)
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT; exact (hFTC T hT).symm
  have hlap_int : ∫ t in Set.Ioi (0 : ℝ), g t =
      -weightedFormalLaplacian b m (dirichletGreenKernelFinReal b m S x) y := by
    rw [hg_eq, integral_neg, integral_const_mul, integral_finsetSum _ hterm_int,
      weightedFormalLaplacian_eq_sum_toFinset hfin]
    congr 2; refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [integral_const_mul, integral_sub (integrableOn_dirichletHeatKernel hb hfin hm hexit x y)
      (integrableOn_dirichletHeatKernel hb hfin hm hexit x z),
      dirichletGreenKernelFinReal_eq_integral hb hfin hm hexit x y,
      dirichletGreenKernelFinReal_eq_integral hb hfin hm hexit x z]
  have h0 : dirichletHeatKernel b m S 0 x y = if x = y then (m x)⁻¹ else 0 := by
    rw [dirichletHeatKernel_zero b hm]; simp [hx]
  linarith

/-- **Finite Dirichlet Poisson equation** for the formal Laplacian $L_b$. -/
theorem formalLaplacian_dirichletGreenKernelFinReal [DecidableEq X] (hb : IsGraphWeight b)
    (hfin : IsLocallyFiniteWeight b) (hm : ∀ z, 0 < m z) {S : Finset X}
    (hexit : ExitsFinset b hb S) {x y : X} (hx : x ∈ S) (hy : y ∈ S) :
    formalLaplacian b (dirichletGreenKernelFinReal b m S x) y = if x = y then 1 else 0 := by
  rw [← mul_weightedFormalLaplacian_eq_formalLaplacian b _ (hm y),
    weightedFormalLaplacian_dirichletGreenKernelFinReal hb hfin hm hexit hx hy]
  split_ifs with hxy
  · subst hxy; exact mul_inv_cancel₀ (hm x).ne'
  · ring

/-- **Uniqueness of the finite Dirichlet Green kernel**. -/
theorem eq_dirichletGreenKernelFinReal_of_formalLaplacian [DecidableEq X] (hb : IsGraphWeight b)
    (hfin : IsLocallyFiniteWeight b) (hm : ∀ z, 0 < m z) {S : Finset X}
    (hexit : ExitsFinset b hb S) {x : X} (hx : x ∈ S) {u : X → ℝ} (hout : ∀ y, y ∉ S → u y = 0)
    (hlap : ∀ y ∈ S, formalLaplacian b u y = if x = y then 1 else 0) :
    u = dirichletGreenKernelFinReal b m S x :=
  eq_of_weightedFormalLaplacian_eq_on hb hfin hm hexit
    (fun z hz ↦ by
      rw [weightedFormalLaplacian_apply, weightedFormalLaplacian_apply, hlap z hz,
        formalLaplacian_dirichletGreenKernelFinReal hb hfin hm hexit hx hz])
    (fun z hz ↦ by rw [hout z hz, dirichletGreenKernelFinReal_of_notMem_right b m S x hz])

/-- **Conformal invariance of the finite Dirichlet Green kernel**: under `ExitsFinset b hb S`,
$G_S(x, y)$ is independent of the choice of strictly positive vertex measure $m$. -/
theorem dirichletGreenKernelFin_conformal (hb : IsGraphWeight b) (hfin : IsLocallyFiniteWeight b)
    {m₁ m₂ : X → ℝ} (hm₁ : ∀ z, 0 < m₁ z) (hm₂ : ∀ z, 0 < m₂ z) {S : Finset X}
    (hexit : ExitsFinset b hb S) (x y : X) :
    dirichletGreenKernelFin b m₁ S x y = dirichletGreenKernelFin b m₂ S x y := by
  classical
  by_cases hx : x ∈ S
  · have heq := eq_dirichletGreenKernelFinReal_of_formalLaplacian hb hfin hm₂ hexit hx
      (fun z hz ↦ dirichletGreenKernelFinReal_of_notMem_right b m₁ S x hz)
      (fun z hz ↦ formalLaplacian_dirichletGreenKernelFinReal hb hfin hm₁ hexit hx hz)
    exact (ENNReal.toReal_eq_toReal_iff'
      (dirichletGreenKernelFin_lt_top hb hfin hm₁ hexit x y).ne
      (dirichletGreenKernelFin_lt_top hb hfin hm₂ hexit x y).ne).mp (congr_fun heq y)
  · simp [dirichletGreenKernelFin_of_notMem_left _ _ _ hx]

/-- Strict diagonal positivity: under `ExitsFinset b hb S`, $0 < g_S(x, x)$ for $x \in S$. -/
theorem dirichletGreenKernelFinReal_self_pos (hb : IsGraphWeight b)
    (hfin : IsLocallyFiniteWeight b) (hm : ∀ z, 0 < m z) {S : Finset X}
    (hexit : ExitsFinset b hb S) {x : X} (hx : x ∈ S) :
    0 < dirichletGreenKernelFinReal b m S x x := by
  classical
  by_contra hle; push Not at hle
  have hz := le_antisymm hle (dirichletGreenKernelFinReal_nonneg b m S x x)
  have hlap1 : formalLaplacian b (dirichletGreenKernelFinReal b m S x) x = 1 := by
    simpa using formalLaplacian_dirichletGreenKernelFinReal hb hfin hm hexit hx hx
  have hlap0 : formalLaplacian b (dirichletGreenKernelFinReal b m S x) x ≤ 0 := by
    rw [← mul_weightedFormalLaplacian_eq_formalLaplacian b _ (hm x),
      weightedFormalLaplacian_eq_sum_toFinset hfin, mul_inv_cancel_left₀ (hm x).ne']
    exact Finset.sum_nonpos fun z _ ↦ by
      rw [hz, zero_sub]; exact mul_nonpos_of_nonneg_of_nonpos (hb.nonneg x z)
        (neg_nonpos.mpr (dirichletGreenKernelFinReal_nonneg b m S x z))
  linarith

/-! ### 3. Domain and Global Green Kernels -/

/-- The Dirichlet Green kernel on an arbitrary subset $U \subseteq X$. -/
noncomputable def dirichletGreenKernel (b : X → X → ℝ) (m : X → ℝ) (U : Set X) (x y : X) :
    ℝ≥0∞ := ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (domainHeatKernel b m U t x y)

/-- The global Green kernel $G(x, y) := G_X(x, y) = \int_0^\infty p_t(x, y)\,dt$. -/
noncomputable def greenKernel (b : X → X → ℝ) (m : X → ℝ) (x y : X) : ℝ≥0∞ :=
  dirichletGreenKernel b m Set.univ x y

lemma dirichletGreenKernel_def (b : X → X → ℝ) (m : X → ℝ) (U : Set X) (x y : X) :
    dirichletGreenKernel b m U x y =
      ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (domainHeatKernel b m U t x y) := by rfl

lemma greenKernel_def (b : X → X → ℝ) (m : X → ℝ) (x y : X) :
    greenKernel b m x y = dirichletGreenKernel b m Set.univ x y := by rfl

/-- Symmetry of the Dirichlet Green kernel on $U$: $G_U(x, y) = G_U(y, x)$. -/
theorem dirichletGreenKernel_symm (hb : IsGraphWeight b) (m : X → ℝ) (U : Set X)
    (x y : X) : dirichletGreenKernel b m U x y = dirichletGreenKernel b m U y x := by
  simp only [dirichletGreenKernel_def]; congr 1; ext t; rw [domainHeatKernel_symm hb m]

/-- Symmetry of the global Green kernel: $G(x, y) = G(y, x)$. -/
theorem greenKernel_symm (hb : IsGraphWeight b) (m : X → ℝ) (x y : X) :
    greenKernel b m x y = greenKernel b m y x := dirichletGreenKernel_symm hb m Set.univ x y

/-- Domain monotonicity of the Dirichlet Green kernel: if $U \subseteq V$, then
$G_U(x, y) \le G_V(x, y)$. -/
theorem dirichletGreenKernel_mono (hb : IsGraphWeight b) (hm : ∀ z, 0 < m z)
    {U V : Set X} (hUV : U ⊆ V) (x y : X) :
    dirichletGreenKernel b m U x y ≤ dirichletGreenKernel b m V x y := by
  simp only [dirichletGreenKernel_def]
  exact lintegral_mono fun t ↦
    ENNReal.ofReal_le_ofReal (domainHeatKernel_mono hb hm hUV t x y)

@[simp] lemma dirichletGreenKernel_of_notMem_left (b : X → X → ℝ) (m : X → ℝ) (U : Set X)
    {x : X} (hx : x ∉ U) (y : X) : dirichletGreenKernel b m U x y = 0 := by
  simp [dirichletGreenKernel_def, domainHeatKernel_of_notMem_left b m U _ hx y]

@[simp] lemma dirichletGreenKernel_of_notMem_right (b : X → X → ℝ) (m : X → ℝ) (U : Set X)
    (x : X) {y : X} (hy : y ∉ U) : dirichletGreenKernel b m U x y = 0 := by
  simp [dirichletGreenKernel_def, domainHeatKernel_of_notMem_right b m U _ x hy]

/-- Monotonicity from a finite subset $S \subseteq U$ to the domain Green kernel $G_U$. -/
theorem dirichletGreenKernelFin_le_dirichletGreenKernel (hb : IsGraphWeight b)
    (hm : ∀ z, 0 < m z) {U : Set X} {S : Finset X} (hSU : (S : Set X) ⊆ U) (x y : X) :
    dirichletGreenKernelFin b m S x y ≤ dirichletGreenKernel b m U x y := by
  simp only [dirichletGreenKernelFin_def, dirichletGreenKernel_def]
  exact lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦
    ENNReal.ofReal_le_ofReal (dirichletHeatKernel_le_domainHeatKernel hb hm hSU ht.le x y))

/-- Any domain Dirichlet Green kernel is bounded above by the global Green kernel. -/
theorem dirichletGreenKernel_le_greenKernel (hb : IsGraphWeight b) (hm : ∀ z, 0 < m z)
    (U : Set X) (x y : X) : dirichletGreenKernel b m U x y ≤ greenKernel b m x y :=
  dirichletGreenKernel_mono hb hm (Set.subset_univ U) x y

/-- **Exhaustion supremum identity**: along $S_n \uparrow U$, $G_U(x, y) = \sup_n G_{S_n}(x, y)$. -/
theorem dirichletGreenKernel_eq_iSup_of_exhaustion (hb : IsGraphWeight b) (hm : ∀ z, 0 < m z)
    {U : Set X} {S : ℕ → Finset X} (hmono : Monotone S) (huniv : (⋃ n, (S n : Set X)) = U)
    (x y : X) :
    dirichletGreenKernel b m U x y = ⨆ n, dirichletGreenKernelFin b m (S n) x y := by
  rw [dirichletGreenKernel_def]
  have hpt : ∀ t ∈ Set.Ioi (0 : ℝ), ENNReal.ofReal (domainHeatKernel b m U t x y) =
      ⨆ n, ENNReal.ofReal (dirichletHeatKernel b m (S n) t x y) := fun t ht ↦
    tendsto_nhds_unique ((ENNReal.continuous_ofReal.tendsto _).comp
        (tendsto_dirichletHeatKernel_of_exhaustion hb hm hmono huniv ht.le x y))
      (tendsto_atTop_iSup fun _ _ hij ↦
        ENNReal.ofReal_le_ofReal (dirichletHeatKernel_mono hb hm (hmono hij) ht.le x y))
  rw [setLIntegral_congr_fun measurableSet_Ioi hpt]
  rw [lintegral_iSup' (fun n ↦ (continuous_dirichletHeatKernel hb hm (S n) x y).measurable
      |>.ennreal_ofReal.aemeasurable)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht _ _ hij ↦
      ENNReal.ofReal_le_ofReal (dirichletHeatKernel_mono hb hm (hmono hij) ht.le x y))]
  rfl

/-- Along any monotone finite exhaustion $S_n \uparrow U$, $G_{S_n}(x, y) \to G_U(x, y)$. -/
theorem tendsto_dirichletGreenKernelFin_of_exhaustion (hb : IsGraphWeight b) (hm : ∀ z, 0 < m z)
    {U : Set X} {S : ℕ → Finset X} (hmono : Monotone S) (huniv : (⋃ n, (S n : Set X)) = U)
    (x y : X) :
    Tendsto (fun n ↦ dirichletGreenKernelFin b m (S n) x y) atTop
      (nhds (dirichletGreenKernel b m U x y)) := by
  rw [dirichletGreenKernel_eq_iSup_of_exhaustion hb hm hmono huniv x y]
  exact tendsto_atTop_iSup fun _ _ hij ↦ dirichletGreenKernelFin_mono hb hm (hmono hij) x y

/-- A weighted graph $(X, b, m)$ is **non-parabolic** if $G(x, y) < \infty$ everywhere. -/
def IsNonParabolic (b : X → X → ℝ) (m : X → ℝ) : Prop := ∀ x y : X, greenKernel b m x y < ⊤

lemma isNonParabolic_def (b : X → X → ℝ) (m : X → ℝ) :
    IsNonParabolic b m = ∀ x y : X, greenKernel b m x y < ⊤ := by rfl

@[simp, grind =] lemma isNonParabolic_iff (b : X → X → ℝ) (m : X → ℝ) :
    IsNonParabolic b m ↔ ∀ x y : X, greenKernel b m x y < ⊤ := by rfl

private lemma dirichletHeatKernel_pos_self (hb : IsGraphWeight b) (hm : ∀ z, 0 < m z)
    {S : Finset X} {t : ℝ} (ht : 0 ≤ t) {x : X} (hx : x ∈ S) :
    0 < dirichletHeatKernel b m S t x x := by
  classical
  let Λ := 1 + ∑ z ∈ S, normWeightedDegree b m z
  have hΛ := uniformBound_pos hb hm S
  have hPnn := isEntrywiseNonneg_uniformizedMatrix hb hm hΛ fun _ hz ↦
    normWeightedDegree_le_uniformBound hb hm hz
  have hsum := hasSum_dirichletHeatKernel_uniformized hb hm S hΛ.ne' ht hx hx
  have h0 : 0 < Real.exp (-(t * Λ)) * ((t * Λ) ^ 0 / (Nat.factorial 0 : ℝ)) *
      (uniformizedMatrix b m S Λ ^ 0) ⟨x, hx⟩ ⟨x, hx⟩ / m x := by
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one, Matrix.one_apply_eq]
    exact div_pos (Real.exp_pos _) (hm x)
  exact lt_of_lt_of_le h0 (hsum.tsum_eq ▸ hsum.summable.le_tsum 0 fun n _ ↦ by
    have hpn := (hPnn.pow n) ⟨x, hx⟩ ⟨x, hx⟩; have hmx := hm x; positivity)

private lemma dirichletHeatKernel_pos_of_adj (hb : IsGraphWeight b) (hm : ∀ z, 0 < m z)
    {S : Finset X} {t : ℝ} (ht : 0 < t) {u v : X} (hu : u ∈ S) (hv : v ∈ S)
    (hadj : (supportGraph b hb).Adj u v) : 0 < dirichletHeatKernel b m S t u v := by
  classical
  let Λ := 1 + ∑ z ∈ S, normWeightedDegree b m z
  have hΛ := uniformBound_pos hb hm S
  have hPnn := isEntrywiseNonneg_uniformizedMatrix hb hm hΛ fun _ hz ↦
    normWeightedDegree_le_uniformBound hb hm hz
  have hsum := hasSum_dirichletHeatKernel_uniformized hb hm S hΛ.ne' ht.le hu hv
  have hP1 : 0 < (uniformizedMatrix b m S Λ ^ 1) ⟨u, hu⟩ ⟨v, hv⟩ := by
    rw [pow_one, uniformizedMatrix_apply_ne b m S Λ fun h ↦ hadj.ne (congr_arg Subtype.val h)]
    exact div_pos ((supportGraph_adj b hb u v).mp hadj) (mul_pos hΛ (hm u))
  have h1 : 0 < Real.exp (-(t * Λ)) * ((t * Λ) ^ 1 / (Nat.factorial 1 : ℝ)) *
      (uniformizedMatrix b m S Λ ^ 1) ⟨u, hu⟩ ⟨v, hv⟩ / m v := by have hmv := hm v; positivity
  exact lt_of_lt_of_le h1 (hsum.tsum_eq ▸ hsum.summable.le_tsum 1 fun n _ ↦ by
    have hpn := (hPnn.pow n) ⟨u, hu⟩ ⟨v, hv⟩; have hmv := hm v; positivity)

private lemma greenKernel_harnack_adj (hb : IsGraphWeight b) (hfin : IsLocallyFiniteWeight b)
    (hm : ∀ z, 0 < m z) {U : Set X} {u v : X} (hu : u ∈ U) (hv : v ∈ U)
    (hadj : (supportGraph b hb).Adj u v) :
    ∃ c : ℝ≥0∞, 0 < c ∧ c < ⊤ ∧ ∀ x : X,
      c * dirichletGreenKernel b m U x u ≤ dirichletGreenKernel b m U x v := by
  classical
  let S₀ : Finset X := {u, v}
  have hS₀U : (S₀ : Set X) ⊆ U := by
    intro z hz; simp only [S₀, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hz; rcases hz with rfl | rfl <;> assumption
  have huS₀ : u ∈ S₀ := Finset.mem_insert_self u {v}
  let c₀ : ℝ := dirichletHeatKernel b m S₀ 1 u v * m u
  have hc₀_pos : 0 < c₀ := mul_pos (dirichletHeatKernel_pos_of_adj hb hm zero_lt_one huS₀
    (Finset.mem_insert_of_mem (Finset.mem_singleton_self v)) hadj) (hm u)
  refine ⟨ENNReal.ofReal c₀, ENNReal.ofReal_pos.mpr hc₀_pos, ENNReal.ofReal_lt_top, fun x ↦ ?_⟩
  have hpt : ∀ t : ℝ, 0 ≤ t →
      c₀ * domainHeatKernel b m U t x u ≤ domainHeatKernel b m U (t + 1) x v := fun t ht ↦ by
    rw [domainHeatKernel_def, ite_eq_left_iff.mpr fun h ↦ absurd ht h]
    by_cases hne : ({r : ℝ | ∃ S : Finset X, (S : Set X) ⊆ U ∧
        r = dirichletHeatKernel b m S t x u}).Nonempty
    · rw [mul_comm, ← le_div_iff₀ hc₀_pos]; refine csSup_le hne ?_
      rintro _ ⟨S, hSU, rfl⟩; rw [le_div_iff₀ hc₀_pos, mul_comm]
      let S' : Finset X := S ∪ S₀
      have hS'U : (S' : Set X) ⊆ U := by rw [Finset.coe_union]; exact Set.union_subset hSU hS₀U
      have hmul := mul_le_mul
        (dirichletHeatKernel_mono hb hm (Finset.subset_union_left (s₁ := S) (s₂ := S₀)) ht x u)
        (dirichletHeatKernel_mono hb hm (Finset.subset_union_right (s₁ := S) (s₂ := S₀))
          zero_le_one u v)
        (dirichletHeatKernel_nonneg hb hm S₀ zero_le_one u v)
        (dirichletHeatKernel_nonneg hb hm S' ht x u)
      have h4 : c₀ * dirichletHeatKernel b m S t x u ≤
          m u * dirichletHeatKernel b m S' t x u * dirichletHeatKernel b m S' 1 u v := by
        have := mul_le_mul_of_nonneg_left hmul (hm u).le; dsimp [c₀]; linarith
      have hsingle : m u * dirichletHeatKernel b m S' t x u * dirichletHeatKernel b m S' 1 u v ≤
          dirichletHeatKernel b m S' (t + 1) x v := by
        rw [dirichletHeatKernel_add hb hm S' t 1 x v]
        exact Finset.single_le_sum (fun z _ ↦ mul_nonneg (mul_nonneg (hm z).le
          (dirichletHeatKernel_nonneg hb hm S' ht x z))
          (dirichletHeatKernel_nonneg hb hm S' zero_le_one z v)) (Finset.mem_union_right S huS₀)
      exact h4.trans (hsingle.trans
        (dirichletHeatKernel_le_domainHeatKernel hb hm hS'U (by linarith) x v))
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty, mul_zero]
      exact domainHeatKernel_nonneg hb hm U (t + 1) x v
  rw [dirichletGreenKernel_def, dirichletGreenKernel_def, ← lintegral_const_mul _
    (measurable_domainHeatKernel hb hfin hm U x u).ennreal_ofReal]
  calc ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal c₀ * ENNReal.ofReal (domainHeatKernel b m U t x u)
      ≤ ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (domainHeatKernel b m U (t + 1) x v) :=
        setLIntegral_mono' measurableSet_Ioi fun t ht ↦ by
          rw [← ENNReal.ofReal_mul hc₀_pos.le]; exact ENNReal.ofReal_le_ofReal (hpt t (le_of_lt ht))
    _ = ∫⁻ t in Set.Ioi (1 : ℝ), ENNReal.ofReal (domainHeatKernel b m U t x v) := by
        let f : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (domainHeatKernel b m U t x v)
        rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi,
          ← lintegral_add_right_eq_self ((Set.Ioi (1 : ℝ)).indicator f) (1 : ℝ)]
        congr 1; ext t; by_cases ht : (0 : ℝ) < t
        · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr ht),
            Set.indicator_of_mem (Set.mem_Ioi.mpr (by linarith : (1 : ℝ) < t + 1))]
        · rw [Set.indicator_of_notMem (Set.mem_Ioi.not.mpr ht),
            Set.indicator_of_notMem (Set.mem_Ioi.not.mpr (by linarith : ¬ (1 : ℝ) < t + 1))]
    _ ≤ _ := lintegral_mono_set (Set.Ioi_subset_Ioi zero_le_one)

private lemma dirichletGreenKernel_self_pos (hb : IsGraphWeight b) (hm : ∀ z, 0 < m z)
    {U : Set X} {x : X} (hx : x ∈ U) : 0 < dirichletGreenKernel b m U x x := by
  refine lt_of_lt_of_le ?_ (dirichletGreenKernelFin_le_dirichletGreenKernel hb hm (S := {x})
    (by simpa using hx) x x)
  rw [dirichletGreenKernelFin_def, pos_iff_ne_zero]; intro hzero
  have hnull := measure_mono_null (fun t (ht : t ∈ Set.Ioi (0 : ℝ)) ↦ (ENNReal.ofReal_pos.mpr
      (dirichletHeatKernel_pos_self hb hm (le_of_lt ht) (Finset.mem_singleton_self x))).ne')
    ((lintegral_eq_zero_iff
      (continuous_dirichletHeatKernel hb hm {x} x x).measurable.ennreal_ofReal).mp hzero)
  rw [Measure.restrict_apply_self, Real.volume_Ioi] at hnull; exact ENNReal.top_ne_zero hnull

private lemma walk_prop_of_adj {V : Type*} {G : SimpleGraph V} {P : V → Prop}
    (hstep : ∀ u v, G.Adj u v → P u → P v) {u v : V} (w : G.Walk u v) (hu : P u) : P v := by
  induction w with
  | nil => exact hu
  | cons hadj _ ih => exact ih (hstep _ _ hadj hu)

/-- On a connected locally finite graph, finiteness of $G(x_0, y_0)$ implies non-parabolicity. -/
theorem isNonParabolic_of_greenKernel_lt_top (hb : IsGraphWeight b)
    (hfin : IsLocallyFiniteWeight b) (hm : ∀ z, 0 < m z)
    (hconn : (supportGraph b hb).Connected) {x₀ y₀ : X} (hlt : greenKernel b m x₀ y₀ < ⊤) :
    IsNonParabolic b m := by
  have hstep : ∀ x u v : X, (supportGraph b hb).Adj u v →
      greenKernel b m x u < ⊤ → greenKernel b m x v < ⊤ := fun x u v hadj hu ↦ by
    obtain ⟨c₀, hc₀_pos, _, hle⟩ := greenKernel_harnack_adj hb hfin hm
      (Set.mem_univ v) (Set.mem_univ u) hadj.symm
    have hmul : c₀ * greenKernel b m x v < ⊤ := lt_of_le_of_lt (hle x) hu
    by_contra htop; rw [not_lt_top_iff] at htop
    rw [htop, ENNReal.mul_top hc₀_pos.ne'] at hmul; exact lt_irrefl ⊤ hmul
  intro x y
  obtain ⟨w₁⟩ := hconn.preconnected y₀ y; obtain ⟨w₂⟩ := hconn.preconnected x₀ x
  have hx0_y := walk_prop_of_adj (P := fun z ↦ greenKernel b m x₀ z < ⊤) (hstep x₀) w₁ hlt
  have hy_x := walk_prop_of_adj (P := fun z ↦ greenKernel b m y z < ⊤) (hstep y) w₂
    (greenKernel_symm hb m x₀ y ▸ hx0_y)
  rwa [greenKernel_symm hb m]

/-- On a connected locally finite weighted graph, $G(x, y) > 0$ for all $x, y \in X$. -/
theorem greenKernel_pos (hb : IsGraphWeight b) (hfin : IsLocallyFiniteWeight b)
    (hm : ∀ z, 0 < m z) (hconn : (supportGraph b hb).Connected) (x y : X) :
    0 < greenKernel b m x y := by
  obtain ⟨w⟩ := hconn.preconnected x y
  exact walk_prop_of_adj (P := fun z ↦ 0 < greenKernel b m x z)
    (fun a c hadj ha ↦ by
      obtain ⟨c₀, hc₀_pos, _, hle⟩ := greenKernel_harnack_adj hb hfin hm
        (Set.mem_univ a) (Set.mem_univ c) hadj
      exact lt_of_lt_of_le (ENNReal.mul_pos hc₀_pos.ne' ha.ne') (hle x))
    w (dirichletGreenKernel_self_pos hb hm (Set.mem_univ x))

/-- On a non-parabolic connected graph, $0 < G(x, y).\mathrm{toReal}$ for all $x, y \in X$. -/
theorem greenKernel_toReal_pos (hb : IsGraphWeight b) (hfin : IsLocallyFiniteWeight b)
    (hm : ∀ z, 0 < m z) (hconn : (supportGraph b hb).Connected) (hnp : IsNonParabolic b m)
    (x y : X) : 0 < (greenKernel b m x y).toReal :=
  ENNReal.toReal_pos (greenKernel_pos hb hfin hm hconn x y).ne' (hnp x y).ne

/-- On a finite connected weighted graph, the global Green kernel is identically $\infty$. -/
theorem greenKernel_eq_top_of_finite [Finite X] (hb : IsGraphWeight b)
    (hfin : IsLocallyFiniteWeight b) (hm : ∀ z, 0 < m z)
    (hconn : (supportGraph b hb).Connected) (x y : X) : greenKernel b m x y = ⊤ := by
  classical
  have : Fintype X := Fintype.ofFinite X
  by_contra hne
  have hnp := isNonParabolic_of_greenKernel_lt_top hb hfin hm hconn (lt_top_iff_ne_top.mpr hne)
  have hsum_lt : ∑ z : X, greenKernel b m x z * ENNReal.ofReal (m z) < ⊤ :=
    ENNReal.sum_lt_top.mpr fun z _ ↦ ENNReal.mul_lt_top (hnp x z) ENNReal.ofReal_lt_top
  have hterm : ∀ z : X, greenKernel b m x z * ENNReal.ofReal (m z) =
      ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (domainHeatKernel b m Set.univ t x z * m z) :=
    fun z ↦ by
      rw [greenKernel_def, dirichletGreenKernel_def, ← lintegral_mul_const _
        (measurable_domainHeatKernel hb hfin hm Set.univ x z).ennreal_ofReal]
      exact setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦
        (ENNReal.ofReal_mul (domainHeatKernel_nonneg hb hm Set.univ t x z)).symm
  have hsum_eq : ∑ z : X, greenKernel b m x z * ENNReal.ofReal (m z) = ⊤ := by
    simp_rw [hterm]
    rw [← lintegral_finsetSum _ fun z _ ↦
      ((measurable_domainHeatKernel hb hfin hm Set.univ x z).mul_const (m z)).ennreal_ofReal]
    have hone : ∀ t ∈ Set.Ioi (0 : ℝ),
        (∑ z : X, ENNReal.ofReal (domainHeatKernel b m Set.univ t x z * m z)) = 1 :=
      fun t ht ↦ by
        rw [← ENNReal.ofReal_sum_of_nonneg fun z _ ↦ mul_nonneg
            (domainHeatKernel_nonneg hb hm Set.univ t x z) (hm z).le,
          show (∑ z : X, domainHeatKernel b m Set.univ t x z * m z) =
            ∑' z : X, minimalHeatKernel b m t x z * m z by
              rw [tsum_fintype]
              exact Finset.sum_congr rfl fun z _ ↦ by rw [domainHeatKernel_univ b m ht.le],
          isStochasticallyComplete_of_finite hb hm x t ht.le, ENNReal.ofReal_one]
    rw [setLIntegral_congr_fun measurableSet_Ioi hone]; simp [Real.volume_Ioi]
  exact hsum_lt.ne hsum_eq

/-- **Conformal invariance of $G_U$**: on a connected locally finite graph with $U \ne X$ or
$X$ infinite, $G_U(x, y)$ is independent of the strictly positive vertex measure $m$. -/
theorem dirichletGreenKernel_conformal (hb : IsGraphWeight b) (hfin : IsLocallyFiniteWeight b)
    (hconn : (supportGraph b hb).Connected) {U : Set X} (hU : Uᶜ.Nonempty ∨ Infinite X)
    {m₁ m₂ : X → ℝ} (hm₁ : ∀ z, 0 < m₁ z) (hm₂ : ∀ z, 0 < m₂ z) (x y : X) :
    dirichletGreenKernel b m₁ U x y = dirichletGreenKernel b m₂ U x y := by
  obtain ⟨S, hmono, huniv, hexit⟩ := exists_exiting_exhaustion hb hfin hconn hU
  rw [dirichletGreenKernel_eq_iSup_of_exhaustion hb hm₁ hmono huniv x y,
    dirichletGreenKernel_eq_iSup_of_exhaustion hb hm₂ hmono huniv x y]
  exact iSup_congr fun n ↦ dirichletGreenKernelFin_conformal hb hfin hm₁ hm₂ (hexit n) x y

/-- **Conformal invariance of $G$**: on any connected locally finite graph (finite or infinite),
$G(x, y)$ is independent of the strictly positive vertex measure $m$. -/
theorem greenKernel_conformal (hb : IsGraphWeight b) (hfin : IsLocallyFiniteWeight b)
    (hconn : (supportGraph b hb).Connected) {m₁ m₂ : X → ℝ} (hm₁ : ∀ z, 0 < m₁ z)
    (hm₂ : ∀ z, 0 < m₂ z) (x y : X) : greenKernel b m₁ x y = greenKernel b m₂ x y := by
  rcases finite_or_infinite X with hfinX | hinfX
  · rw [greenKernel_eq_top_of_finite hb hfin hm₁ hconn x y,
      greenKernel_eq_top_of_finite hb hfin hm₂ hconn x y]
  · exact dirichletGreenKernel_conformal hb hfin hconn (Or.inr hinfX) hm₁ hm₂ x y

/-- **Domain Dirichlet Poisson equation** for $\Delta_{b, m}$ along an exiting exhaustion. -/
theorem weightedFormalLaplacian_dirichletGreenKernel_toReal [DecidableEq X] (hb : IsGraphWeight b)
    (hfin : IsLocallyFiniteWeight b) (hm : ∀ z, 0 < m z) {U : Set X} {S : ℕ → Finset X}
    (hmono : Monotone S) (huniv : (⋃ n, (S n : Set X)) = U) (hexit : ∀ n, ExitsFinset b hb (S n))
    {x y : X} (hx : x ∈ U) (hy : y ∈ U) (hfinG : ∀ z, dirichletGreenKernel b m U x z < ⊤) :
    weightedFormalLaplacian b m (fun z ↦ (dirichletGreenKernel b m U x z).toReal) y =
      if x = y then (m x)⁻¹ else 0 := by
  rw [← huniv, Set.mem_iUnion] at hx hy; obtain ⟨nx, hnx⟩ := hx; obtain ⟨ny, hny⟩ := hy
  have htend_z : ∀ z : X, Tendsto (fun n ↦ dirichletGreenKernelFinReal b m (S n) x z) atTop
      (nhds (dirichletGreenKernel b m U x z).toReal) := fun z ↦
    (ENNReal.tendsto_toReal (hfinG z).ne).comp
      (tendsto_dirichletGreenKernelFin_of_exhaustion hb hm hmono huniv x z)
  have hlimL := tendsto_weightedFormalLaplacian_of_pointwise hfin m (htend_z y) fun z _ ↦ htend_z z
  have hev : (fun n ↦
      weightedFormalLaplacian b m (dirichletGreenKernelFinReal b m (S n) x) y) =ᶠ[atTop]
      fun _ ↦ if x = y then (m x)⁻¹ else 0 := by
    filter_upwards [eventually_ge_atTop (max nx ny)] with n hn
    exact weightedFormalLaplacian_dirichletGreenKernelFinReal hb hfin hm (hexit n)
      (hmono (le_trans (le_max_left nx ny) hn) hnx) (hmono (le_trans (le_max_right nx ny) hn) hny)
  exact tendsto_nhds_unique (hlimL.congr' hev) tendsto_const_nhds

/-- **Domain Dirichlet Poisson equation** for the formal Laplacian $L_b$. -/
theorem formalLaplacian_dirichletGreenKernel_toReal [DecidableEq X] (hb : IsGraphWeight b)
    (hfin : IsLocallyFiniteWeight b) (hm : ∀ z, 0 < m z) {U : Set X} {S : ℕ → Finset X}
    (hmono : Monotone S) (huniv : (⋃ n, (S n : Set X)) = U) (hexit : ∀ n, ExitsFinset b hb (S n))
    {x y : X} (hx : x ∈ U) (hy : y ∈ U) (hfinG : ∀ z, dirichletGreenKernel b m U x z < ⊤) :
    formalLaplacian b (fun z ↦ (dirichletGreenKernel b m U x z).toReal) y =
      if x = y then 1 else 0 := by
  rw [← mul_weightedFormalLaplacian_eq_formalLaplacian b _ (hm y),
    weightedFormalLaplacian_dirichletGreenKernel_toReal hb hfin hm hmono huniv hexit hx hy hfinG]
  split_ifs with hxy
  · subst hxy; exact mul_inv_cancel₀ (hm x).ne'
  · ring

/-- **Global Poisson equation** for $\Delta_{b, m}$ on a non-parabolic connected graph. -/
theorem weightedFormalLaplacian_greenKernel_toReal [DecidableEq X] (hb : IsGraphWeight b)
    (hfin : IsLocallyFiniteWeight b) (hm : ∀ z, 0 < m z) (hconn : (supportGraph b hb).Connected)
    (hnp : IsNonParabolic b m) (x y : X) :
    weightedFormalLaplacian b m (fun z ↦ (greenKernel b m x z).toReal) y =
      if x = y then (m x)⁻¹ else 0 := by
  have hinf : Infinite X := by
    by_contra hnot; have : Finite X := not_infinite_iff_finite.mp hnot
    exact (hnp x y).ne (greenKernel_eq_top_of_finite hb hfin hm hconn x y)
  obtain ⟨S, hmono, huniv, hexit⟩ :=
    exists_exiting_exhaustion hb hfin hconn (U := Set.univ) (Or.inr hinf)
  exact weightedFormalLaplacian_dirichletGreenKernel_toReal hb hfin hm hmono huniv hexit
    (Set.mem_univ x) (Set.mem_univ y) (hnp x)

/-- **Global Poisson equation** for $L_b$ on a non-parabolic connected graph. -/
theorem formalLaplacian_greenKernel_toReal [DecidableEq X] (hb : IsGraphWeight b)
    (hfin : IsLocallyFiniteWeight b) (hm : ∀ z, 0 < m z) (hconn : (supportGraph b hb).Connected)
    (hnp : IsNonParabolic b m) (x y : X) :
    formalLaplacian b (fun z ↦ (greenKernel b m x z).toReal) y = if x = y then 1 else 0 := by
  rw [← mul_weightedFormalLaplacian_eq_formalLaplacian b _ (hm y),
    weightedFormalLaplacian_greenKernel_toReal hb hfin hm hconn hnp x y]
  split_ifs with hxy
  · subst hxy; exact mul_inv_cancel₀ (hm x).ne'
  · ring

/-- **Parabolicity implies stochastic completeness** on connected locally finite graphs. -/
theorem isStochasticallyComplete_of_not_isNonParabolic (hb : IsGraphWeight b)
    (hfin : IsLocallyFiniteWeight b) (hm : ∀ z, 0 < m z) (hconn : (supportGraph b hb).Connected)
    (hpar : ¬ IsNonParabolic b m) : IsStochasticallyComplete b m := by
  classical
  by_contra hnsc
  have hinf : Infinite X := by
    by_contra hnot; have : Finite X := not_infinite_iff_finite.mp hnot
    exact hnsc (isStochasticallyComplete_of_finite hb hm)
  rw [isStochasticallyComplete_iff_forall_eigenfunction_eq_zero hb hfin hm] at hnsc
  push Not at hnsc; obtain ⟨v, hv0, ⟨M, hM⟩, heig, x₀, hvne⟩ := hnsc
  have hvpos : 0 < v x₀ := lt_of_le_of_ne (hv0 x₀) (Ne.symm hvne)
  let c : ℝ := (v x₀ * m x₀)⁻¹; have hc_pos : 0 < c := inv_pos.mpr (mul_pos hvpos (hm x₀))
  let w : X → ℝ := fun z ↦ c * (M - v z)
  have hw0 : ∀ z, 0 ≤ w z := fun z ↦
    mul_nonneg hc_pos.le (sub_nonneg.mpr (hM (Set.mem_range_self z)))
  have hw_lap : ∀ z, weightedFormalLaplacian b m w z = c * v z := fun z ↦ by
    have hfun : w = c • ((fun _ ↦ M) - v) := by ext y; simp [w]
    have hvz : -weightedFormalLaplacian b m v z = v z := by linarith [heig z]
    rw [hfun, weightedFormalLaplacian_smul,
      weightedFormalLaplacian_sub hb m (hfin.inFormalDomain _) (hfin.inFormalDomain _),
      weightedFormalLaplacian_const, zero_sub, hvz]
  obtain ⟨S, hmono, huniv, hexit⟩ :=
    exists_exiting_exhaustion hb hfin hconn (U := Set.univ) (Or.inr hinf)
  have hbound : ∀ n, dirichletGreenKernelFin b m (S n) x₀ x₀ ≤ ENNReal.ofReal (w x₀) := fun n ↦ by
    by_cases hxS : x₀ ∈ S n
    · have hle_real : dirichletGreenKernelFinReal b m (S n) x₀ x₀ ≤ w x₀ := by
        refine le_of_weightedFormalLaplacian_le_on hb hfin hm (hexit n) (fun z hz ↦ ?_)
          (fun _ _ z hz _ ↦ by
            rw [dirichletGreenKernelFinReal_of_notMem_right b m (S n) x₀ hz]; exact hw0 z)
          x₀ hxS
        rw [weightedFormalLaplacian_dirichletGreenKernelFinReal hb hfin hm (hexit n) hxS hz,
          hw_lap z]
        split_ifs with hxz
        · subst hxz
          exact (by dsimp [c]; field_simp [hvpos.ne', (hm x₀).ne'] : (m x₀)⁻¹ = c * v x₀).le
        · exact mul_nonneg hc_pos.le (hv0 z)
      rw [← ENNReal.ofReal_toReal (dirichletGreenKernelFin_lt_top hb hfin hm (hexit n) x₀ x₀).ne]
      exact ENNReal.ofReal_le_ofReal hle_real
    · rw [dirichletGreenKernelFin_of_notMem_left b m (S n) hxS x₀]; exact zero_le
  have hlt : greenKernel b m x₀ x₀ < ⊤ := by
    rw [greenKernel_def, dirichletGreenKernel_eq_iSup_of_exhaustion hb hm hmono huniv]
    exact lt_of_le_of_lt (iSup_le hbound) ENNReal.ofReal_lt_top
  exact hpar (isNonParabolic_of_greenKernel_lt_top hb hfin hm hconn hlt)

/-! ### 4. Finite, Domain, and Global Mean Exit Times -/

/-- Finite-domain mean exit time $E_S(x) = \sum_{y \in S} G_S(x, y)\, m(y) \in [0, \infty]$. -/
noncomputable def dirichletMeanExitTimeFin (b : X → X → ℝ) (m : X → ℝ) (S : Finset X) (x : X) :
    ℝ≥0∞ := ∑ y ∈ S, dirichletGreenKernelFin b m S x y * ENNReal.ofReal (m y)

/-- Real-valued finite-domain mean exit time $e_S(x) = E_S(x).\mathrm{toReal}$. -/
noncomputable def dirichletMeanExitTimeFinReal (b : X → X → ℝ) (m : X → ℝ) (S : Finset X)
    (x : X) : ℝ := (dirichletMeanExitTimeFin b m S x).toReal

/-- Mean exit time from an arbitrary subset $U \subseteq X$: $E_U(x) = \sum_y G_U(x, y)\, m(y)$. -/
noncomputable def dirichletMeanExitTime (b : X → X → ℝ) (m : X → ℝ) (U : Set X) (x : X) :
    ℝ≥0∞ := ∑' y, dirichletGreenKernel b m U x y * ENNReal.ofReal (m y)

/-- Global mean exit time (mean lifetime) $E(x) = \sum_{y \in X} G(x, y)\, m(y)$. -/
noncomputable def meanExitTime (b : X → X → ℝ) (m : X → ℝ) (x : X) : ℝ≥0∞ :=
  ∑' y, greenKernel b m x y * ENNReal.ofReal (m y)

lemma dirichletMeanExitTimeFin_def (b : X → X → ℝ) (m : X → ℝ) (S : Finset X) (x : X) :
    dirichletMeanExitTimeFin b m S x =
      ∑ y ∈ S, dirichletGreenKernelFin b m S x y * ENNReal.ofReal (m y) := by rfl

lemma dirichletMeanExitTimeFinReal_def (b : X → X → ℝ) (m : X → ℝ) (S : Finset X) (x : X) :
    dirichletMeanExitTimeFinReal b m S x = (dirichletMeanExitTimeFin b m S x).toReal := by rfl

lemma dirichletMeanExitTime_def (b : X → X → ℝ) (m : X → ℝ) (U : Set X) (x : X) :
    dirichletMeanExitTime b m U x =
      ∑' y, dirichletGreenKernel b m U x y * ENNReal.ofReal (m y) := by rfl

lemma meanExitTime_def (b : X → X → ℝ) (m : X → ℝ) (x : X) :
    meanExitTime b m x = ∑' y, greenKernel b m x y * ENNReal.ofReal (m y) := by rfl

lemma meanExitTime_eq_dirichletMeanExitTime_univ (b : X → X → ℝ) (m : X → ℝ) (x : X) :
    meanExitTime b m x = dirichletMeanExitTime b m Set.univ x := by rfl

lemma dirichletMeanExitTimeFinReal_nonneg (b : X → X → ℝ) (m : X → ℝ) (S : Finset X) (x : X) :
    0 ≤ dirichletMeanExitTimeFinReal b m S x := ENNReal.toReal_nonneg

@[simp] lemma dirichletMeanExitTimeFin_of_notMem (b : X → X → ℝ) (m : X → ℝ) (S : Finset X)
    {x : X} (hx : x ∉ S) : dirichletMeanExitTimeFin b m S x = 0 := by
  simp [dirichletMeanExitTimeFin_def, dirichletGreenKernelFin_of_notMem_left b m S hx]

@[simp] lemma dirichletMeanExitTimeFinReal_of_notMem (b : X → X → ℝ) (m : X → ℝ) (S : Finset X)
    {x : X} (hx : x ∉ S) : dirichletMeanExitTimeFinReal b m S x = 0 := by
  simp [dirichletMeanExitTimeFinReal_def, dirichletMeanExitTimeFin_of_notMem b m S hx]

@[simp] lemma dirichletMeanExitTime_of_notMem (b : X → X → ℝ) (m : X → ℝ) (U : Set X)
    {x : X} (hx : x ∉ U) : dirichletMeanExitTime b m U x = 0 := by
  simp [dirichletMeanExitTime_def, dirichletGreenKernel_of_notMem_left b m U hx]

theorem dirichletMeanExitTimeFin_mono (hb : IsGraphWeight b) (hm : ∀ z, 0 < m z)
    {S₁ S₂ : Finset X} (hsub : S₁ ⊆ S₂) (x : X) :
    dirichletMeanExitTimeFin b m S₁ x ≤ dirichletMeanExitTimeFin b m S₂ x := by
  simp only [dirichletMeanExitTimeFin_def]
  refine (Finset.sum_le_sum fun y _ ↦ ?_).trans (Finset.sum_le_sum_of_subset hsub)
  have := dirichletGreenKernelFin_mono hb hm hsub x y; gcongr

theorem dirichletMeanExitTime_mono (hb : IsGraphWeight b) (hm : ∀ z, 0 < m z)
    {U V : Set X} (hUV : U ⊆ V) (x : X) :
    dirichletMeanExitTime b m U x ≤ dirichletMeanExitTime b m V x := by
  simp only [dirichletMeanExitTime_def]
  exact tsum_le_tsum fun y ↦ by have := dirichletGreenKernel_mono hb hm hUV x y; gcongr

theorem dirichletMeanExitTimeFin_le_dirichletMeanExitTime (hb : IsGraphWeight b)
    (hm : ∀ z, 0 < m z) {U : Set X} {S : Finset X} (hSU : (S : Set X) ⊆ U) (x : X) :
    dirichletMeanExitTimeFin b m S x ≤ dirichletMeanExitTime b m U x := by
  rw [dirichletMeanExitTimeFin_def, dirichletMeanExitTime_def]
  refine (Finset.sum_le_sum fun y _ ↦ ?_).trans (sum_le_tsum S)
  have := dirichletGreenKernelFin_le_dirichletGreenKernel hb hm hSU x y; gcongr

theorem dirichletMeanExitTime_le_meanExitTime (hb : IsGraphWeight b) (hm : ∀ z, 0 < m z)
    (U : Set X) (x : X) : dirichletMeanExitTime b m U x ≤ meanExitTime b m x :=
  dirichletMeanExitTime_mono hb hm (Set.subset_univ U) x

/-- Under `ExitsFinset b hb S`, the finite mean exit time $E_S(x)$ is finite. -/
theorem dirichletMeanExitTimeFin_lt_top (hb : IsGraphWeight b) (hfin : IsLocallyFiniteWeight b)
    (hm : ∀ z, 0 < m z) {S : Finset X} (hexit : ExitsFinset b hb S) (x : X) :
    dirichletMeanExitTimeFin b m S x < ⊤ := by
  rw [dirichletMeanExitTimeFin_def]
  exact ENNReal.sum_lt_top.mpr fun y _ ↦
    ENNReal.mul_lt_top (dirichletGreenKernelFin_lt_top hb hfin hm hexit x y) ENNReal.ofReal_lt_top

private lemma dirichletMeanExitTimeFinReal_eq_sum (hb : IsGraphWeight b)
    (hfin : IsLocallyFiniteWeight b) (hm : ∀ z, 0 < m z) {S : Finset X}
    (hexit : ExitsFinset b hb S) (x : X) :
    dirichletMeanExitTimeFinReal b m S x =
      ∑ y ∈ S, dirichletGreenKernelFinReal b m S x y * m y := by
  rw [dirichletMeanExitTimeFinReal_def, dirichletMeanExitTimeFin_def,
    ENNReal.toReal_sum fun y _ ↦ (ENNReal.mul_lt_top
      (dirichletGreenKernelFin_lt_top hb hfin hm hexit x y) ENNReal.ofReal_lt_top).ne]
  exact Finset.sum_congr rfl fun y _ ↦ by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hm y).le, dirichletGreenKernelFinReal_def]

/-- **Finite Poisson equation for the mean exit time**: $(\Delta_{b, m} e_S)(x) = 1$ on $S$. -/
theorem weightedFormalLaplacian_dirichletMeanExitTimeFinReal (hb : IsGraphWeight b)
    (hfin : IsLocallyFiniteWeight b) (hm : ∀ z, 0 < m z) {S : Finset X}
    (hexit : ExitsFinset b hb S) {x : X} (hx : x ∈ S) :
    weightedFormalLaplacian b m (dirichletMeanExitTimeFinReal b m S) x = 1 := by
  classical
  have hfun : dirichletMeanExitTimeFinReal b m S =
      fun z ↦ ∑ y ∈ S, (m y • dirichletGreenKernelFinReal b m S y) z := by
    ext z; rw [dirichletMeanExitTimeFinReal_eq_sum hb hfin hm hexit z]
    exact Finset.sum_congr rfl fun y _ ↦ by
      simp [dirichletGreenKernelFinReal_symm hb m S z y, mul_comm]
  rw [hfun, weightedFormalLaplacian_sum hb hfin m S _ x]
  have hterm : ∀ y ∈ S,
      weightedFormalLaplacian b m (m y • dirichletGreenKernelFinReal b m S y) x =
        if y = x then 1 else 0 := fun y hy ↦ by
    rw [weightedFormalLaplacian_smul,
      weightedFormalLaplacian_dirichletGreenKernelFinReal hb hfin hm hexit hy hx]
    split_ifs with hyx
    · exact mul_inv_cancel₀ (hm y).ne'
    · ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' S x, ite_eq_left_iff.mpr fun h ↦ absurd hx h]

/-- **Uniqueness of the finite mean exit time**. -/
theorem eq_dirichletMeanExitTimeFinReal_of_weightedFormalLaplacian (hb : IsGraphWeight b)
    (hfin : IsLocallyFiniteWeight b) (hm : ∀ z, 0 < m z) {S : Finset X}
    (hexit : ExitsFinset b hb S) {u : X → ℝ} (hout : ∀ x, x ∉ S → u x = 0)
    (hlap : ∀ x ∈ S, weightedFormalLaplacian b m u x = 1) :
    u = dirichletMeanExitTimeFinReal b m S :=
  eq_of_weightedFormalLaplacian_eq_on hb hfin hm hexit
    (fun z hz ↦ by
      rw [hlap z hz, weightedFormalLaplacian_dirichletMeanExitTimeFinReal hb hfin hm hexit hz])
    (fun z hz ↦ by rw [hout z hz, dirichletMeanExitTimeFinReal_of_notMem b m S hz])

/-- **Comparison principle for the finite mean exit time**. -/
theorem dirichletMeanExitTimeFinReal_le_of_weightedFormalLaplacian_ge (hb : IsGraphWeight b)
    (hfin : IsLocallyFiniteWeight b) (hm : ∀ z, 0 < m z) {S : Finset X}
    (hexit : ExitsFinset b hb S) {u : X → ℝ} (hout : ∀ x, x ∉ S → 0 ≤ u x)
    (hlap : ∀ x ∈ S, 1 ≤ weightedFormalLaplacian b m u x) (x : X) :
    dirichletMeanExitTimeFinReal b m S x ≤ u x := by
  by_cases hx : x ∈ S
  · exact le_of_weightedFormalLaplacian_le_on hb hfin hm hexit
      (fun z hz ↦ by
        rw [weightedFormalLaplacian_dirichletMeanExitTimeFinReal hb hfin hm hexit hz]
        exact hlap z hz)
      (fun _ _ z hz _ ↦ by rw [dirichletMeanExitTimeFinReal_of_notMem b m S hz]; exact hout z hz)
      x hx
  · rw [dirichletMeanExitTimeFinReal_of_notMem b m S hx]; exact hout x hx

private lemma tsum_iSup_of_monotone {ι : Type*} (f : ℕ → ι → ℝ≥0∞)
    (hmono : ∀ y, Monotone (fun n ↦ f n y)) : ∑' y, ⨆ n, f n y = ⨆ n, ∑' y, f n y := by
  have hfin : ∀ F : Finset ι, ∑ y ∈ F, ⨆ n, f n y = ⨆ n, ∑ y ∈ F, f n y := fun F ↦ by
    classical
    induction F using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, ih]
      refine le_antisymm ?_ (iSup_le fun n ↦ by
        rw [Finset.sum_insert ha]
        exact add_le_add (le_iSup (fun k ↦ f k a) n) (le_iSup (fun k ↦ ∑ y ∈ s, f k y) n))
      rw [ENNReal.iSup_add, iSup_le_iff]; intro m; rw [ENNReal.add_iSup, iSup_le_iff]; intro k
      refine le_trans ?_ (le_iSup (fun n ↦ ∑ y ∈ insert a s, f n y) (max m k))
      rw [Finset.sum_insert ha]
      exact add_le_add (hmono a (le_max_left m k))
        (Finset.sum_le_sum fun y _ ↦ hmono y (le_max_right m k))
  simp_rw [tsum_eq_iSup_sum]; exact (iSup_congr hfin).trans iSup_comm

/-- **Exhaustion supremum identity for mean exit times**: $E_U(x) = \sup_n E_{S_n}(x)$. -/
theorem dirichletMeanExitTime_eq_iSup_of_exhaustion (hb : IsGraphWeight b) (hm : ∀ z, 0 < m z)
    {U : Set X} {S : ℕ → Finset X} (hmono : Monotone S) (huniv : (⋃ n, (S n : Set X)) = U)
    (x : X) :
    dirichletMeanExitTime b m U x = ⨆ n, dirichletMeanExitTimeFin b m (S n) x := by
  rw [dirichletMeanExitTime_def]
  have hterm : ∀ y : X, dirichletGreenKernel b m U x y * ENNReal.ofReal (m y) =
      ⨆ n, dirichletGreenKernelFin b m (S n) x y * ENNReal.ofReal (m y) := fun y ↦ by
    rw [dirichletGreenKernel_eq_iSup_of_exhaustion hb hm hmono huniv x y, ENNReal.iSup_mul]
  simp_rw [hterm]
  rw [tsum_iSup_of_monotone (fun n y ↦ dirichletGreenKernelFin b m (S n) x y * ENNReal.ofReal (m y))
    (fun y _ _ hij ↦ by
      dsimp only; have := dirichletGreenKernelFin_mono hb hm (hmono hij) x y; gcongr)]
  refine iSup_congr fun n ↦ ?_
  rw [dirichletMeanExitTimeFin_def, tsum_eq_sum]
  intro y hy; rw [dirichletGreenKernelFin_of_notMem_right b m (S n) x hy, zero_mul]

/-- Along any monotone finite exhaustion $S_n \uparrow U$, $E_{S_n}(x) \to E_U(x)$. -/
theorem tendsto_dirichletMeanExitTimeFin_of_exhaustion (hb : IsGraphWeight b) (hm : ∀ z, 0 < m z)
    {U : Set X} {S : ℕ → Finset X} (hmono : Monotone S) (huniv : (⋃ n, (S n : Set X)) = U)
    (x : X) :
    Tendsto (fun n ↦ dirichletMeanExitTimeFin b m (S n) x) atTop
      (nhds (dirichletMeanExitTime b m U x)) := by
  rw [dirichletMeanExitTime_eq_iSup_of_exhaustion hb hm hmono huniv x]
  exact tendsto_atTop_iSup fun _ _ hij ↦ dirichletMeanExitTimeFin_mono hb hm (hmono hij) x

private lemma uniformizedMatrix_pow_eq_zero_of_not_reachable [DecidableEq X]
    (hb : IsGraphWeight b) {S : Finset X} {Λ : ℝ} :
    ∀ n : ℕ, ∀ u v : S, ¬ (supportGraph b hb).Reachable u.val v.val →
      (uniformizedMatrix b m S Λ ^ n) u v = 0
  | 0, u, v, hnr => by
    simp [Matrix.one_apply_ne (fun h : u = v ↦ hnr (h ▸ SimpleGraph.Reachable.refl _))]
  | n + 1, u, v, hnr => by
    rw [pow_succ, Matrix.mul_apply]; refine Finset.sum_eq_zero fun w _ ↦ ?_
    by_cases hr : (supportGraph b hb).Reachable u.val w.val
    · rw [uniformizedMatrix_apply_ne b m S Λ (fun h : w = v ↦ hnr (h ▸ hr))]
      have hbwv : b w.val v.val = 0 := by
        by_contra h0; exact hnr (hr.trans ((supportGraph_adj b hb w.val v.val).mpr
          (lt_of_le_of_ne (hb.nonneg w.val v.val) (Ne.symm h0))).reachable)
      simp [hbwv]
    · rw [uniformizedMatrix_pow_eq_zero_of_not_reachable hb n u w hr, zero_mul]

private lemma domainHeatKernel_eq_zero_of_not_reachable (hb : IsGraphWeight b) (hm : ∀ z, 0 < m z)
    (U : Set X) (t : ℝ) {x y : X} (hnr : ¬ (supportGraph b hb).Reachable x y) :
    domainHeatKernel b m U t x y = 0 := by
  rw [domainHeatKernel_def]; split_ifs with ht
  · have hfin0 : ∀ S : Finset X, dirichletHeatKernel b m S t x y = 0 := fun S ↦ by
      classical
      by_cases hx : x ∈ S
      · by_cases hy : y ∈ S
        · rw [← (hasSum_dirichletHeatKernel_uniformized hb hm S one_ne_zero ht hx hy).tsum_eq]
          convert tsum_zero with n
          rw [uniformizedMatrix_pow_eq_zero_of_not_reachable hb n ⟨x, hx⟩ ⟨y, hy⟩ hnr]; ring
        · exact dirichletHeatKernel_of_notMem_right b m t x hy
      · exact dirichletHeatKernel_of_notMem_left b m t hx y
    by_cases hne : ({r : ℝ | ∃ S : Finset X, (S : Set X) ⊆ U ∧
        r = dirichletHeatKernel b m S t x y}).Nonempty
    · have hsub : {r : ℝ | ∃ S : Finset X, (S : Set X) ⊆ U ∧
          r = dirichletHeatKernel b m S t x y} = {0} := by
        ext r; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
        refine ⟨fun ⟨S, _, hr⟩ ↦ hr.trans (hfin0 S), fun hr ↦ ?_⟩
        subst hr; obtain ⟨_, S, hSU, rfl⟩ := hne; exact ⟨S, hSU, (hfin0 S).symm⟩
      rw [hsub, csSup_singleton]
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
  · rfl

/-- **Tonelli identity for $E_U$** (without countability hypotheses on $X$):
$E_U(x) = \int_0^\infty \sum_{y \in X} p_t^U(x, y)\, m(y)\, dt$. -/
theorem dirichletMeanExitTime_eq_lintegral_tsum (hb : IsGraphWeight b)
    (hfin : IsLocallyFiniteWeight b) (hm : ∀ z, 0 < m z) (U : Set X) (x : X) :
    dirichletMeanExitTime b m U x =
      ∫⁻ t in Set.Ioi (0 : ℝ), ∑' y, ENNReal.ofReal (domainHeatKernel b m U t x y * m y) := by
  let C : Set X := {y : X | (supportGraph b hb).Reachable x y}
  have : Countable C := (countable_reachable hb hfin x).to_subtype
  rw [dirichletMeanExitTime_def, ← tsum_subtype_eq_of_support_subset (s := C) fun y hy ↦ by
    by_contra hnot; apply hy
    simp [dirichletGreenKernel_def, domainHeatKernel_eq_zero_of_not_reachable hb hm U _ hnot]]
  have hterm : ∀ y : C, dirichletGreenKernel b m U x y.val * ENNReal.ofReal (m y.val) =
      ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (domainHeatKernel b m U t x y.val * m y.val) :=
    fun y ↦ by
      rw [dirichletGreenKernel_def, ← lintegral_mul_const _
        (measurable_domainHeatKernel hb hfin hm U x y.val).ennreal_ofReal]
      exact setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦
        (ENNReal.ofReal_mul (domainHeatKernel_nonneg hb hm U t x y.val)).symm
  simp_rw [hterm]
  rw [← lintegral_tsum fun y : C ↦
    ((measurable_domainHeatKernel hb hfin hm U x y.val).mul_const
      (m y.val)).ennreal_ofReal.aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦
    tsum_subtype_eq_of_support_subset (s := C)
      (f := fun y ↦ ENNReal.ofReal (domainHeatKernel b m U t x y * m y)) fun y hy ↦ by
        by_contra hnot; apply hy; dsimp only
        rw [domainHeatKernel_eq_zero_of_not_reachable hb hm U t hnot, zero_mul,
          ENNReal.ofReal_zero]

/-- **Tonelli identity for $E$** (without countability hypotheses on $X$):
$E(x) = \int_0^\infty \sum_{y \in X} p_t(x, y)\, m(y)\, dt$. -/
theorem meanExitTime_eq_lintegral_tsum (hb : IsGraphWeight b) (hfin : IsLocallyFiniteWeight b)
    (hm : ∀ z, 0 < m z) (x : X) :
    meanExitTime b m x =
      ∫⁻ t in Set.Ioi (0 : ℝ), ∑' y, ENNReal.ofReal (minimalHeatKernel b m t x y * m y) := by
  rw [meanExitTime_eq_dirichletMeanExitTime_univ,
    dirichletMeanExitTime_eq_lintegral_tsum hb hfin hm Set.univ x]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ tsum_congr fun y ↦ ?_
  rw [domainHeatKernel_univ b m ht.le]

/-- On any stochastically complete locally finite weighted graph, $E(x) = \infty$ everywhere. -/
theorem meanExitTime_eq_top_of_isStochasticallyComplete (hb : IsGraphWeight b)
    (hfin : IsLocallyFiniteWeight b) (hm : ∀ z, 0 < m z) (hsc : IsStochasticallyComplete b m)
    (x : X) : meanExitTime b m x = ⊤ := by
  rw [meanExitTime_eq_lintegral_tsum hb hfin hm x]
  have hone : ∀ t ∈ Set.Ioi (0 : ℝ),
      (∑' y, ENNReal.ofReal (minimalHeatKernel b m t x y * m y)) = 1 := fun t ht ↦ by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun y ↦ mul_nonneg
        (minimalHeatKernel_nonneg hb hm ht.le x y) (hm y).le)
      ((summable_mul_minimalHeatKernel hb hm ht.le x).congr fun y ↦ mul_comm _ _),
      hsc x t ht.le, ENNReal.ofReal_one]
  rw [setLIntegral_congr_fun measurableSet_Ioi hone]; simp [Real.volume_Ioi]

/-- **Neighbor finiteness propagation for $E_U$** along an exiting exhaustion $S_n \uparrow U$. -/
theorem dirichletMeanExitTime_neighbor_lt_top (hb : IsGraphWeight b)
    (hfin : IsLocallyFiniteWeight b) (hm : ∀ z, 0 < m z) {U : Set X} {S : ℕ → Finset X}
    (hmono : Monotone S) (huniv : (⋃ n, (S n : Set X)) = U) (hexit : ∀ n, ExitsFinset b hb (S n))
    {x z : X} (hx : x ∈ U) (hbxz : b x z ≠ 0) (hlt : dirichletMeanExitTime b m U x < ⊤) :
    dirichletMeanExitTime b m U z < ⊤ := by
  rw [← huniv, Set.mem_iUnion] at hx; obtain ⟨N, hN⟩ := hx
  have hpos : 0 < b x z := lt_of_le_of_ne (hb.nonneg x z) (Ne.symm hbxz)
  let C : ℝ := weightedDegree b x * (dirichletMeanExitTime b m U x).toReal / b x z
  have hbound : ∀ n : ℕ, N ≤ n → dirichletMeanExitTimeFin b m (S n) z ≤ ENNReal.ofReal C :=
    fun n hn ↦ by
      have hlap := weightedFormalLaplacian_dirichletMeanExitTimeFinReal hb hfin hm (hexit n)
        (hmono hn hN)
      rw [weightedFormalLaplacian_eq_sum_toFinset hfin, inv_mul_eq_iff_eq_mul₀ (hm x).ne',
        mul_one] at hlap
      have hsplit : (∑ y ∈ (hfin x).toFinset, b x y * dirichletMeanExitTimeFinReal b m (S n) y) +
          m x = weightedDegree b x * dirichletMeanExitTimeFinReal b m (S n) x := by
        rw [weightedDegree_eq_sum_of_subset fun y hy ↦ (hfin x).mem_toFinset.mpr hy,
          Finset.sum_mul, ← hlap, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun y _ ↦ by ring
      have hsingle : b x z * dirichletMeanExitTimeFinReal b m (S n) z ≤
          weightedDegree b x * dirichletMeanExitTimeFinReal b m (S n) x := by
        have h1 := Finset.single_le_sum (fun y _ ↦ mul_nonneg (hb.nonneg x y)
          (dirichletMeanExitTimeFinReal_nonneg b m (S n) y)) ((hfin x).mem_toFinset.mpr hbxz)
        linarith [hm x]
      have hex_le : dirichletMeanExitTimeFinReal b m (S n) x ≤
          (dirichletMeanExitTime b m U x).toReal :=
        ENNReal.toReal_mono hlt.ne (dirichletMeanExitTimeFin_le_dirichletMeanExitTime hb hm
          (by rw [← huniv]; exact Set.subset_iUnion (fun k ↦ (S k : Set X)) n) x)
      have hreal : dirichletMeanExitTimeFinReal b m (S n) z ≤ C := (le_div_iff₀' hpos).mpr
        (hsingle.trans (mul_le_mul_of_nonneg_left hex_le (weightedDegree_nonneg hb x)))
      rw [← ENNReal.ofReal_toReal (dirichletMeanExitTimeFin_lt_top hb hfin hm (hexit n) z).ne]
      exact ENNReal.ofReal_le_ofReal hreal
  rw [dirichletMeanExitTime_eq_iSup_of_exhaustion hb hm hmono huniv z]
  exact lt_of_le_of_lt (iSup_le fun n ↦
    (dirichletMeanExitTimeFin_mono hb hm (hmono (le_max_right N n)) z).trans
      (hbound (max N n) (le_max_left N n))) ENNReal.ofReal_lt_top

/-- **Domain Poisson equation for $E_U$**: $(\Delta_{b, m} E_U.\mathrm{toReal})(x) = 1$. -/
theorem weightedFormalLaplacian_dirichletMeanExitTime_toReal (hb : IsGraphWeight b)
    (hfin : IsLocallyFiniteWeight b) (hm : ∀ z, 0 < m z) {U : Set X} {S : ℕ → Finset X}
    (hmono : Monotone S) (huniv : (⋃ n, (S n : Set X)) = U) (hexit : ∀ n, ExitsFinset b hb (S n))
    {x : X} (hx : x ∈ U) (hlt : dirichletMeanExitTime b m U x < ⊤) :
    weightedFormalLaplacian b m (fun z ↦ (dirichletMeanExitTime b m U z).toReal) x = 1 := by
  have hx' := hx; rw [← huniv, Set.mem_iUnion] at hx'; obtain ⟨N, hN⟩ := hx'
  have htend_x : Tendsto (fun n ↦ dirichletMeanExitTimeFinReal b m (S n) x) atTop
      (nhds (dirichletMeanExitTime b m U x).toReal) :=
    (ENNReal.tendsto_toReal hlt.ne).comp
      (tendsto_dirichletMeanExitTimeFin_of_exhaustion hb hm hmono huniv x)
  have htend_z : ∀ z ∈ (hfin x).toFinset,
      Tendsto (fun n ↦ dirichletMeanExitTimeFinReal b m (S n) z) atTop
        (nhds (dirichletMeanExitTime b m U z).toReal) := fun z hz ↦
    (ENNReal.tendsto_toReal (dirichletMeanExitTime_neighbor_lt_top hb hfin hm hmono huniv hexit hx
      ((hfin x).mem_toFinset.mp hz) hlt).ne).comp
      (tendsto_dirichletMeanExitTimeFin_of_exhaustion hb hm hmono huniv z)
  have hev : (fun n ↦
      weightedFormalLaplacian b m (dirichletMeanExitTimeFinReal b m (S n)) x) =ᶠ[atTop]
      fun _ ↦ (1 : ℝ) := by
    filter_upwards [eventually_ge_atTop N] with n hn
    exact weightedFormalLaplacian_dirichletMeanExitTimeFinReal hb hfin hm (hexit n) (hmono hn hN)
  exact tendsto_nhds_unique
    ((tendsto_weightedFormalLaplacian_of_pointwise hfin m htend_x htend_z).congr' hev)
    tendsto_const_nhds

/-- **Domain mean exit time dichotomy** on a connected domain $U$. -/
theorem forall_dirichletMeanExitTime_lt_top_of_exists (hb : IsGraphWeight b)
    (hfin : IsLocallyFiniteWeight b) (hm : ∀ z, 0 < m z) (hconn : (supportGraph b hb).Connected)
    {U : Set X} (hUconn : ((supportGraph b hb).induce U).Connected)
    (hU : Uᶜ.Nonempty ∨ Infinite X) (hex : ∃ x ∈ U, dirichletMeanExitTime b m U x < ⊤) :
    ∀ x ∈ U, dirichletMeanExitTime b m U x < ⊤ := by
  obtain ⟨S, hmono, huniv, hexit⟩ := exists_exiting_exhaustion hb hfin hconn hU
  obtain ⟨x₀, hx₀, hlt₀⟩ := hex; intro x hx
  obtain ⟨w⟩ := hUconn.preconnected ⟨x₀, hx₀⟩ ⟨x, hx⟩
  exact walk_prop_of_adj (u := ⟨x₀, hx₀⟩) (v := ⟨x, hx⟩)
    (P := fun u : U ↦ dirichletMeanExitTime b m U u.val < ⊤) (fun a c hadj ha ↦
      dirichletMeanExitTime_neighbor_lt_top hb hfin hm hmono huniv hexit a.property
        ((supportGraph_adj b hb a.val c.val).mp hadj).ne' ha) w hlt₀

/-- **Global mean exit time dichotomy** on a connected locally finite weighted graph. -/
theorem forall_meanExitTime_lt_top_of_exists (hb : IsGraphWeight b)
    (hfin : IsLocallyFiniteWeight b) (hm : ∀ z, 0 < m z) (hconn : (supportGraph b hb).Connected)
    (hex : ∃ x : X, meanExitTime b m x < ⊤) : ∀ x : X, meanExitTime b m x < ⊤ := by
  rcases finite_or_infinite X with hfinX | hinfX
  · obtain ⟨x₀, hlt₀⟩ := hex
    exact False.elim (hlt₀.ne (meanExitTime_eq_top_of_isStochasticallyComplete hb hfin hm
      (isStochasticallyComplete_of_finite hb hm) x₀))
  · obtain ⟨S, hmono, huniv, hexit⟩ :=
      exists_exiting_exhaustion hb hfin hconn (U := Set.univ) (Or.inr hinfX)
    obtain ⟨x₀, hlt₀⟩ := hex; intro x; obtain ⟨w⟩ := hconn.preconnected x₀ x
    exact walk_prop_of_adj (P := fun u : X ↦ meanExitTime b m u < ⊤)
      (fun a c hadj ha ↦ dirichletMeanExitTime_neighbor_lt_top hb hfin hm hmono huniv hexit
        (Set.mem_univ a) ((supportGraph_adj b hb a c).mp hadj).ne' ha) w hlt₀

/-- **Global Poisson equation for $E$**: $(\Delta_{b, m} E.\mathrm{toReal})(x) = 1$. -/
theorem weightedFormalLaplacian_meanExitTime_toReal (hb : IsGraphWeight b)
    (hfin : IsLocallyFiniteWeight b) (hm : ∀ z, 0 < m z) (hconn : (supportGraph b hb).Connected)
    {x : X} (hlt : meanExitTime b m x < ⊤) :
    weightedFormalLaplacian b m (fun z ↦ (meanExitTime b m z).toReal) x = 1 := by
  have hinf : Infinite X := by
    by_contra hnot; have : Finite X := not_infinite_iff_finite.mp hnot
    exact hlt.ne (meanExitTime_eq_top_of_isStochasticallyComplete hb hfin hm
      (isStochasticallyComplete_of_finite hb hm) x)
  obtain ⟨S, hmono, huniv, hexit⟩ :=
    exists_exiting_exhaustion hb hfin hconn (U := Set.univ) (Or.inr hinf)
  exact weightedFormalLaplacian_dirichletMeanExitTime_toReal hb hfin hm hmono huniv hexit
    (Set.mem_univ x) hlt

/-- **Minimality of the domain mean exit time** among nonnegative supersolutions on $U$. -/
theorem dirichletMeanExitTime_le_of_weightedFormalLaplacian_ge (hb : IsGraphWeight b)
    (hfin : IsLocallyFiniteWeight b) (hm : ∀ z, 0 < m z) {U : Set X} {S : ℕ → Finset X}
    (hmono : Monotone S) (huniv : (⋃ n, (S n : Set X)) = U) (hexit : ∀ n, ExitsFinset b hb (S n))
    {u : X → ℝ} (hu0 : ∀ z, 0 ≤ u z) (hlap : ∀ z ∈ U, 1 ≤ weightedFormalLaplacian b m u z)
    (x : X) : dirichletMeanExitTime b m U x ≤ ENNReal.ofReal (u x) := by
  rw [dirichletMeanExitTime_eq_iSup_of_exhaustion hb hm hmono huniv x]
  refine iSup_le fun n ↦ ?_
  have hsub : (S n : Set X) ⊆ U := by
    rw [← huniv]; exact Set.subset_iUnion (fun k ↦ (S k : Set X)) n
  rw [← ENNReal.ofReal_toReal (dirichletMeanExitTimeFin_lt_top hb hfin hm (hexit n) x).ne]
  exact ENNReal.ofReal_le_ofReal (dirichletMeanExitTimeFinReal_le_of_weightedFormalLaplacian_ge
    hb hfin hm (hexit n) (fun z _ ↦ hu0 z) (fun z hz ↦ hlap z (hsub hz)) x)

/-- **Minimality of the global mean exit time** among nonnegative supersolutions on $X$. -/
theorem meanExitTime_le_of_weightedFormalLaplacian_ge (hb : IsGraphWeight b)
    (hfin : IsLocallyFiniteWeight b) (hm : ∀ z, 0 < m z) (hconn : (supportGraph b hb).Connected)
    {u : X → ℝ} (hu0 : ∀ z, 0 ≤ u z) (hlap : ∀ z, 1 ≤ weightedFormalLaplacian b m u z) (x : X) :
    meanExitTime b m x ≤ ENNReal.ofReal (u x) := by
  rcases finite_or_infinite X with hfinX | hinfX
  · classical
    have : Fintype X := Fintype.ofFinite X
    obtain ⟨x_min, _, hmin⟩ := Finset.exists_min_image Finset.univ u ⟨x, Finset.mem_univ x⟩
    have hnonpos : weightedFormalLaplacian b m u x_min ≤ 0 := by
      rw [weightedFormalLaplacian_eq_sum_toFinset hfin]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (hm x_min).le)
        (Finset.sum_nonpos fun z _ ↦
          mul_nonpos_of_nonneg_of_nonpos (hb.nonneg x_min z)
            (sub_nonpos.mpr (hmin z (Finset.mem_univ z))))
    linarith [hlap x_min]
  · obtain ⟨S, hmono, huniv, hexit⟩ :=
      exists_exiting_exhaustion hb hfin hconn (U := Set.univ) (Or.inr hinfX)
    exact dirichletMeanExitTime_le_of_weightedFormalLaplacian_ge hb hfin hm hmono huniv hexit hu0
      (fun z _ ↦ hlap z) x

/-! ### 5. Concrete Half-Line Benchmarks -/

/-- The canonical unit-weight half-line $(\mathbb{N}, b_{\mathrm{path}}, 1)$ has $E(x) = \infty$. -/
theorem meanExitTime_pathWeight_eq_top (x : ℕ) :
    meanExitTime pathWeight (fun _ ↦ 1) x = ⊤ :=
  meanExitTime_eq_top_of_isStochasticallyComplete isGraphWeight_pathWeight
    isLocallyFiniteWeight_pathWeight (fun _ ↦ zero_lt_one)
    isStochasticallyComplete_pathWeight x

/-- On $\{0\} \subseteq \mathbb{N}$ of the canonical half-line, $g_{\{0\}}(0, 0) = 1$. -/
theorem dirichletGreenKernelFinReal_pathWeight_singleton_zero :
    dirichletGreenKernelFinReal pathWeight (fun _ ↦ 1) {0} 0 0 = 1 := by
  have hexit : ExitsFinset pathWeight isGraphWeight_pathWeight {0} :=
    ExitsFinset.of_connected_of_compl_nonempty connected_supportGraph_pathWeight ⟨1, by simp⟩
  let u : ℕ → ℝ := fun n ↦ if n = 0 then 1 else 0
  have heq : u = dirichletGreenKernelFinReal pathWeight (fun _ ↦ 1) {0} 0 := by
    refine eq_dirichletGreenKernelFinReal_of_formalLaplacian isGraphWeight_pathWeight
      isLocallyFiniteWeight_pathWeight (fun _ ↦ zero_lt_one) hexit
      (Finset.mem_singleton_self 0) (fun y hy ↦ by simp [u, Finset.mem_singleton.not.mp hy]) ?_
    intro y hy; rw [Finset.mem_singleton] at hy; subst hy
    rw [← mul_weightedFormalLaplacian_eq_formalLaplacian pathWeight u (m := fun _ ↦ 1) zero_lt_one,
      one_mul, weightedFormalLaplacian_eq_sum_of_subset (S := {1}) (fun _ ↦ 1) u fun j hj ↦ by
        rw [pathWeight_def] at hj; simp only [Finset.mem_singleton]
        by_contra hne; exact hj (ite_eq_right_iff.mpr fun h ↦ False.elim (hne (by omega)))]
    simp [u, pathWeight_def]
  simpa [u] using (congr_fun heq 0).symm

/-- The explosive half-line $(\mathbb{N}, b_{\mathrm{exp}}, 1)$ is non-parabolic. -/
theorem isNonParabolic_natExplosiveWeight : IsNonParabolic natExplosiveWeight (fun _ ↦ 1) := by
  by_contra hpar
  exact not_isStochasticallyComplete_natExplosiveWeight
    (isStochasticallyComplete_of_not_isNonParabolic isGraphWeight_natExplosiveWeight
      isLocallyFiniteWeight_natExplosiveWeight (fun _ ↦ zero_lt_one)
      connected_supportGraph_natExplosiveWeight hpar)

end WeightedGraph
