/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.WeightedGraph.DirichletHeatKernel
public import PaperLib.Combinatorics.WeightedGraph.IntrinsicMetricExt
public import PaperLib.LinearAlgebra.Matrix.Metzler

import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Finite Minimum Principles, Uniformized Generators, and Finite Dirichlet Heat Kernels

This module complements `WeightedGraph.IntrinsicMetricExt` and
`WeightedGraph.DirichletHeatKernel` on weighted graphs $(X, b, m)$ under standard Lean axioms.
Using the canonical normalized degree `WeightedGraph.normWeightedDegree`, measure-normalized
formal Laplacian `WeightedGraph.weightedFormalLaplacian`, and finite Dirichlet heat kernel
`WeightedGraph.dirichletHeatKernel`, we establish:

- conformal scaling, finite-sum, and truncation stability lemmas for `weightedFormalLaplacian`;
- shifted and unshifted finite-domain minimum, comparison, and strict-positivity principles on
  exiting finite subsets (`WeightedGraph.ExitsFinset`);
- the finite Dirichlet Metzler generator matrix `WeightedGraph.dirichletGenMatrix`, its
  Poisson uniformization matrix `WeightedGraph.uniformizedMatrix`, and the exact bridge identities
  `WeightedGraph.dirichletHeatKernel_eq_matrixExp`,
  `WeightedGraph.hasSum_dirichletHeatKernel_uniformized`, and
  `WeightedGraph.dirichletHeatKernel_eq_tsum_uniformized`;
- additional properties of `WeightedGraph.dirichletHeatKernel` not in `DirichletHeatKernel`:
  global continuity, pointwise upper bound $p_t^S(x, y) \le m(y)^{-1}$, row-sum ODE, conservation
  on closed finite components, and uniform-in-$S$ time Lipschitz continuity.

## Main declarations

- **Supplementary Laplacian API**: `WeightedGraph.weightedDegree_eq_sum_of_subset`,
  `WeightedGraph.normWeightedDegree_eq_sum_toFinset`,
  `WeightedGraph.mul_weightedFormalLaplacian_eq_formalLaplacian`,
  `WeightedGraph.weightedFormalLaplacian_eq_sum_of_subset`,
  `WeightedGraph.weightedFormalLaplacian_eq_normWeightedDegree_mul_sub`,
  `WeightedGraph.weightedFormalLaplacian_sum`,
  `WeightedGraph.weightedFormalLaplacian_conformal`,
  `WeightedGraph.weightedFormalLaplacian_max_sub_zero_le`,
  `WeightedGraph.weightedFormalLaplacian_max_sub_zero_nonpos`,
  `WeightedGraph.weightedFormalLaplacian_min_const_nonneg`.
- **Finite-domain minimum and comparison principles**:
  `WeightedGraph.nonneg_of_weightedFormalLaplacian_add_smul_nonneg_on`,
  `WeightedGraph.le_of_weightedFormalLaplacian_add_smul_le_on`,
  `WeightedGraph.ExitsFinset`,
  `WeightedGraph.ExitsFinset.of_connected_of_compl_nonempty`,
  `WeightedGraph.ExitsFinset.of_connected_of_infinite`,
  `WeightedGraph.nonneg_of_weightedFormalLaplacian_nonneg_on`,
  `WeightedGraph.le_of_weightedFormalLaplacian_le_on`,
  `WeightedGraph.pos_of_nonneg_of_weightedFormalLaplacian_nonneg_on`,
  `WeightedGraph.pos_of_weightedFormalLaplacian_nonneg_on`.
- **Uniformized generators and heat-kernel bridge**:
  `WeightedGraph.dirichletGenMatrix`, `WeightedGraph.isMetzler_dirichletGenMatrix`,
  `WeightedGraph.uniformizedMatrix`, `WeightedGraph.isEntrywiseNonneg_uniformizedMatrix`,
  `WeightedGraph.uniformizedMatrix_rowSum_le_one`,
  `WeightedGraph.uniformizedMatrix_pow_rowSum_le_one`,
  `WeightedGraph.hasSum_exp_smul_dirichletGenMatrix_uniformized`,
  `WeightedGraph.dirichletHeatKernel_eq_matrixExp`,
  `WeightedGraph.hasSum_dirichletHeatKernel_uniformized`,
  `WeightedGraph.dirichletHeatKernel_eq_tsum_uniformized`.
- **Additional finite Dirichlet heat-kernel bounds**:
  `WeightedGraph.dirichletHeatKernel_le_inv`,
  `WeightedGraph.continuous_dirichletHeatKernel`,
  `WeightedGraph.continuousOn_dirichletHeatKernel`,
  `WeightedGraph.hasDerivAt_sum_dirichletHeatKernel_mul`,
  `WeightedGraph.sum_dirichletHeatKernel_mul_eq_one_of_closed`,
  `WeightedGraph.abs_deriv_dirichletHeatKernel_le`,
  `WeightedGraph.abs_dirichletHeatKernel_sub_le`.

## References

- M. Keller and D. Lenz, *Dirichlet forms and stochastic completeness of graphs and subgraphs*,
  J. Reine Angew. Math. 666 (2012), 189–223.
- R. K. Wojciechowski, *Stochastic completeness of graphs*, Ph.D. thesis, CUNY, 2008.
- M. Keller, D. Lenz, and R. K. Wojciechowski, *Graphs and Discrete Dirichlet Spaces*,
  Grundlehren der mathematischen Wissenschaften 358, Springer, 2021.
* Andrea Adriani, Alberto G. Setti, *The $ L^1 $-Liouville property on graphs*, arXiv:2305.01300
  (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter
open scoped Matrix Topology

namespace WeightedGraph

/-! ### 1. Supplementary Normalized Degree and Formal Laplacian API -/

section NormalizedLaplacian

variable {X : Type*} {b : X → X → ℝ}

/-- Finite-sum expansion of `weightedDegree` over any finite set containing the support of
$b(x, \cdot)$. -/
theorem weightedDegree_eq_sum_of_subset {S : Finset X} {x : X}
    (hS : ∀ y, b x y ≠ 0 → y ∈ S) :
    weightedDegree b x = ∑ y ∈ S, b x y := by
  rw [weightedDegree_def]
  exact tsum_eq_sum fun y hy ↦ by by_contra hne; exact hy (hS y hne)

/-- Finite neighbor-sum formula for `normWeightedDegree` under `IsLocallyFiniteWeight`. -/
theorem normWeightedDegree_eq_sum_toFinset (hfin : IsLocallyFiniteWeight b) (m : X → ℝ) (x : X) :
    normWeightedDegree b m x = (∑ y ∈ (hfin x).toFinset, b x y) / m x := by
  rw [normWeightedDegree_apply,
    weightedDegree_eq_sum_of_subset fun _ hy ↦ (hfin x).mem_toFinset.mpr hy]

/-- Pointwise cancellation $m(x) (\mathcal{L}_{b, m} f)(x) = (L_b f)(x)$ whenever $m(x) > 0$. -/
lemma mul_weightedFormalLaplacian_eq_formalLaplacian (b : X → X → ℝ) {m : X → ℝ} (f : X → ℝ)
    {x : X} (hmx : 0 < m x) :
    m x * weightedFormalLaplacian b m f x = formalLaplacian b f x := by
  rw [weightedFormalLaplacian_apply, mul_inv_cancel_left₀ hmx.ne']

/-- Finite-sum expansion of `weightedFormalLaplacian` over any finite set containing
$\{y \mid b(x, y) \ne 0\}$. -/
theorem weightedFormalLaplacian_eq_sum_of_subset {S : Finset X} (m f : X → ℝ) {x : X}
    (hS : ∀ y, b x y ≠ 0 → y ∈ S) :
    weightedFormalLaplacian b m f x = (m x)⁻¹ * ∑ y ∈ S, b x y * (f x - f y) := by
  rw [weightedFormalLaplacian_apply, formalLaplacian_def, tsum_eq_sum (s := S)]
  intro y hy
  have h0 : b x y = 0 := by by_contra hne; exact hy (hS y hne)
  rw [h0, zero_mul]

/-- Splitting of `weightedFormalLaplacian` into normalized degree minus neighbor average. -/
theorem weightedFormalLaplacian_eq_normWeightedDegree_mul_sub (hb : IsGraphWeight b) {m f : X → ℝ}
    (hf : InFormalDomain b f) {x : X} (hmx : 0 < m x) :
    weightedFormalLaplacian b m f x =
      normWeightedDegree b m x * f x - (m x)⁻¹ * ∑' y, b x y * f y := by
  rw [weightedFormalLaplacian_apply, formalLaplacian_eq_deg_mul_sub hb hf x,
    normWeightedDegree_apply]
  have hx := hmx.ne'
  field_simp [hx]

/-- Linearity of `weightedFormalLaplacian` over finite sums on locally finite weighted graphs. -/
lemma weightedFormalLaplacian_sum {ι : Type*} (hb : IsGraphWeight b)
    (hfin : IsLocallyFiniteWeight b) (m : X → ℝ) (s : Finset ι) (f : ι → X → ℝ) (x : X) :
    weightedFormalLaplacian b m (fun y ↦ ∑ i ∈ s, f i y) x =
      ∑ i ∈ s, weightedFormalLaplacian b m (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hfun : (fun y ↦ ∑ j ∈ insert i s, f j y) = f i + fun y ↦ ∑ j ∈ s, f j y := by
      ext y; simp [Finset.sum_insert hi]
    rw [hfun, weightedFormalLaplacian_add hb m (hfin.inFormalDomain _) (hfin.inFormalDomain _),
      Finset.sum_insert hi, ih]

/-- Conformal measure scaling of the discrete Laplacian under change of strictly positive vertex
measure: $(\mathcal{L}_{b, m'} f)(x) = \frac{m(x)}{m'(x)} (\mathcal{L}_{b, m} f)(x)$. -/
theorem weightedFormalLaplacian_conformal (b : X → X → ℝ) {m m' : X → ℝ} (f : X → ℝ) {x : X}
    (hm : 0 < m x) (hm' : 0 < m' x) :
    weightedFormalLaplacian b m' f x = (m x / m' x) * weightedFormalLaplacian b m f x := by
  rw [weightedFormalLaplacian_apply, weightedFormalLaplacian_apply]
  have h1 := hm.ne'
  have h2 := hm'.ne'
  field_simp [h1, h2]

/-- Positive-part subharmonic comparison at a superlevel point: if $\gamma < f(x)$, then
$(\mathcal{L}_{b, m} \max(f - \gamma, 0))(x) \le (\mathcal{L}_{b, m} f)(x)$. -/
theorem weightedFormalLaplacian_max_sub_zero_le (hb : IsGraphWeight b)
    (hfin : IsLocallyFiniteWeight b) {m f : X → ℝ} {γ : ℝ} {x : X} (hmx : 0 < m x)
    (hγ : γ < f x) :
    weightedFormalLaplacian b m (fun y ↦ max (f y - γ) 0) x ≤
      weightedFormalLaplacian b m f x := by
  rw [weightedFormalLaplacian_eq_sum_toFinset hfin, weightedFormalLaplacian_eq_sum_toFinset hfin]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ ↦ ?_) (inv_nonneg.mpr hmx.le)
  refine mul_le_mul_of_nonneg_left ?_ (hb.nonneg x y)
  have hx : max (f x - γ) 0 = f x - γ := max_eq_left (by linarith)
  have hy : f y - γ ≤ max (f y - γ) 0 := le_max_left _ _
  linarith

/-- Below the threshold ($f(x) \le \gamma$), the positive part $\max(f - \gamma, 0)$ has
nonpositive weighted Laplacian at $x$. -/
theorem weightedFormalLaplacian_max_sub_zero_nonpos (hb : IsGraphWeight b)
    (hfin : IsLocallyFiniteWeight b) {m f : X → ℝ} {γ : ℝ} {x : X} (hmx : 0 < m x)
    (hγ : f x ≤ γ) :
    weightedFormalLaplacian b m (fun y ↦ max (f y - γ) 0) x ≤ 0 := by
  rw [weightedFormalLaplacian_eq_sum_toFinset hfin]
  refine mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hmx.le) (Finset.sum_nonpos fun y _ ↦ ?_)
  have hx : max (f x - γ) 0 = 0 := max_eq_right (by linarith)
  have hy : 0 ≤ max (f y - γ) 0 := le_max_right _ _
  exact mul_nonpos_of_nonneg_of_nonpos (hb.nonneg x y) (by linarith)

/-- Pointwise superharmonicity is preserved under upper truncation $u \mapsto \min(u, c)$: if
$(\mathcal{L}_{b, m} u)(x) \ge 0$, then $(\mathcal{L}_{b, m} \min(u, c))(x) \ge 0$. -/
theorem weightedFormalLaplacian_min_const_nonneg (hb : IsGraphWeight b)
    (hfin : IsLocallyFiniteWeight b) {m u : X → ℝ} {c : ℝ} {x : X} (hmx : 0 < m x)
    (hu : 0 ≤ weightedFormalLaplacian b m u x) :
    0 ≤ weightedFormalLaplacian b m (fun y ↦ min (u y) c) x := by
  rcases le_or_gt c (u x) with hcx | hxc
  · rw [weightedFormalLaplacian_eq_sum_toFinset hfin]
    refine mul_nonneg (inv_nonneg.mpr hmx.le) (Finset.sum_nonneg fun y _ ↦ ?_)
    have hx : min (u x) c = c := min_eq_right hcx
    have hy : min (u y) c ≤ c := min_le_right _ _
    exact mul_nonneg (hb.nonneg x y) (by linarith)
  · refine hu.trans ?_
    rw [weightedFormalLaplacian_eq_sum_toFinset hfin, weightedFormalLaplacian_eq_sum_toFinset hfin]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ ↦ ?_) (inv_nonneg.mpr hmx.le)
    have hx : min (u x) c = u x := min_eq_left hxc.le
    have hy : min (u y) c ≤ u y := min_le_left _ _
    exact mul_le_mul_of_nonneg_left (by linarith) (hb.nonneg x y)

end NormalizedLaplacian

/-! ### 2. Finite-Domain Minimum and Comparison Principles -/

section MinimumPrinciple

variable {X : Type*} {b : X → X → ℝ}

/-- **Shifted finite-domain minimum principle**: if $\alpha > 0$,
$(\mathcal{L}_{b, m} u)(x) + \alpha u(x) \ge 0$ for all $x \in S$, and $u(z) \ge 0$ for every
boundary neighbor $z \notin S$ of $S$, then $u(x) \ge 0$ for all $x \in S$. -/
theorem nonneg_of_weightedFormalLaplacian_add_smul_nonneg_on (hb : IsGraphWeight b)
    (hfin : IsLocallyFiniteWeight b) {m : X → ℝ} (hm : ∀ x, 0 < m x) {S : Finset X}
    {α : ℝ} (hα : 0 < α) {u : X → ℝ}
    (hu : ∀ x ∈ S, 0 ≤ weightedFormalLaplacian b m u x + α * u x)
    (hbdry : ∀ x ∈ S, ∀ z ∉ S, b x z ≠ 0 → 0 ≤ u z) :
    ∀ x ∈ S, 0 ≤ u x := by
  intro x₀ hx₀
  obtain ⟨x_min, hx_min, hmin⟩ := S.exists_min_image u ⟨x₀, hx₀⟩
  by_contra hneg
  push Not at hneg
  have hmin_neg : u x_min < 0 := lt_of_le_of_lt (hmin x₀ hx₀) hneg
  have hlap_nonpos : weightedFormalLaplacian b m u x_min ≤ 0 := by
    rw [weightedFormalLaplacian_eq_sum_toFinset hfin]
    refine mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (hm x_min).le)
      (Finset.sum_nonpos fun z hz ↦ ?_)
    have hbz : b x_min z ≠ 0 := (hfin x_min).mem_toFinset.mp hz
    by_cases hzS : z ∈ S
    · exact mul_nonpos_of_nonneg_of_nonpos (hb.nonneg x_min z) (sub_nonpos.mpr (hmin z hzS))
    · have huz := hbdry x_min hx_min z hzS hbz
      exact mul_nonpos_of_nonneg_of_nonpos (hb.nonneg x_min z) (by linarith)
  have hαu : α * u x_min < 0 := mul_neg_of_pos_of_neg hα hmin_neg
  linarith [hu x_min hx_min]

/-- **Shifted finite-domain comparison principle**: if $\alpha > 0$,
$(\mathcal{L}_{b, m} u)(x) + \alpha u(x) \le (\mathcal{L}_{b, m} v)(x) + \alpha v(x)$ on $S$, and
$u \le v$ at all boundary neighbors of $S$, then $u \le v$ on $S$. -/
theorem le_of_weightedFormalLaplacian_add_smul_le_on (hb : IsGraphWeight b)
    (hfin : IsLocallyFiniteWeight b) {m : X → ℝ} (hm : ∀ x, 0 < m x) {S : Finset X} {α : ℝ}
    (hα : 0 < α) {u v : X → ℝ}
    (huv : ∀ x ∈ S,
      weightedFormalLaplacian b m u x + α * u x ≤ weightedFormalLaplacian b m v x + α * v x)
    (hbdry : ∀ x ∈ S, ∀ z ∉ S, b x z ≠ 0 → u z ≤ v z) :
    ∀ x ∈ S, u x ≤ v x := by
  intro x hx
  have hdiff := nonneg_of_weightedFormalLaplacian_add_smul_nonneg_on hb hfin hm hα (S := S)
    (u := v - u)
    (fun y hy ↦ by
      rw [weightedFormalLaplacian_sub hb m (hfin.inFormalDomain v) (hfin.inFormalDomain u),
        Pi.sub_apply]
      linarith [huv y hy])
    (fun y hy z hz hbz ↦ sub_nonneg.mpr (hbdry y hy z hz hbz))
    x hx
  exact sub_nonneg.mp hdiff

/-- Every connected component of the finite set $S$ in `supportGraph b hb` has at least one exiting
edge into $X \setminus S$. -/
@[expose] def ExitsFinset (b : X → X → ℝ) (hb : IsGraphWeight b) (S : Finset X) : Prop :=
  ∀ x ∈ S, ∃ (hx : x ∈ S) (y : X) (hy : y ∈ S) (z : X),
    z ∉ S ∧ ((supportGraph b hb).induce (S : Set X)).Reachable ⟨x, hx⟩ ⟨y, hy⟩ ∧
      (supportGraph b hb).Adj y z

lemma exitsFinset_def (b : X → X → ℝ) (hb : IsGraphWeight b) (S : Finset X) :
    ExitsFinset b hb S = ∀ x ∈ S, ∃ (hx : x ∈ S) (y : X) (hy : y ∈ S) (z : X),
      z ∉ S ∧ ((supportGraph b hb).induce (S : Set X)).Reachable ⟨x, hx⟩ ⟨y, hy⟩ ∧
        (supportGraph b hb).Adj y z :=
  rfl

@[simp, grind =]
lemma exitsFinset_iff (b : X → X → ℝ) (hb : IsGraphWeight b) (S : Finset X) :
    ExitsFinset b hb S ↔ ∀ x ∈ S, ∃ (hx : x ∈ S) (y : X) (hy : y ∈ S) (z : X),
      z ∉ S ∧ ((supportGraph b hb).induce (S : Set X)).Reachable ⟨x, hx⟩ ⟨y, hy⟩ ∧
        (supportGraph b hb).Adj y z :=
  Iff.rfl

lemma exitsFinset_empty (b : X → X → ℝ) (hb : IsGraphWeight b) : ExitsFinset b hb ∅ := by
  simp

/-- On a connected support graph, every finite subset $S$ with nonempty complement $X \setminus S$
satisfies `ExitsFinset b hb S`. -/
theorem ExitsFinset.of_connected_of_compl_nonempty {hb : IsGraphWeight b} {S : Finset X}
    (hconn : (supportGraph b hb).Connected) (hcompl : ∃ z, z ∉ S) :
    ExitsFinset b hb S := by
  classical
  obtain ⟨z₀, hz₀⟩ := hcompl
  have hwalk : ∀ {a c : X}, (supportGraph b hb).Walk a c → (ha : a ∈ S) → c ∉ S →
      ∃ (y : X) (hy : y ∈ S) (z : X),
        z ∉ S ∧ ((supportGraph b hb).induce (S : Set X)).Reachable ⟨a, ha⟩ ⟨y, hy⟩ ∧
          (supportGraph b hb).Adj y z := by
    intro a c p
    induction p with
    | nil => intro ha hc; exact False.elim (hc ha)
    | @cons a w c hadj q ih =>
      intro ha hc
      by_cases hw : w ∈ S
      · obtain ⟨y, hy, z, hz, hreach, hadj'⟩ := ih hw hc
        have hadj_ind : ((supportGraph b hb).induce (S : Set X)).Adj ⟨a, ha⟩ ⟨w, hw⟩ := hadj
        exact ⟨y, hy, z, hz, hadj_ind.reachable.trans hreach, hadj'⟩
      · exact ⟨a, ha, w, hw, SimpleGraph.Reachable.refl _, hadj⟩
  intro x hx
  obtain ⟨p⟩ := hconn x z₀
  obtain ⟨y, hy, z, hz, hreach, hadj⟩ := hwalk p hx hz₀
  exact ⟨hx, y, hy, z, hz, hreach, hadj⟩

/-- On an infinite vertex set with connected support graph, every finite subset $S$ automatically
satisfies `ExitsFinset b hb S`. -/
theorem ExitsFinset.of_connected_of_infinite [Infinite X] {hb : IsGraphWeight b}
    (hconn : (supportGraph b hb).Connected) (S : Finset X) :
    ExitsFinset b hb S := by
  obtain ⟨z, hz⟩ := S.finite_toSet.infinite_compl.nonempty
  exact ExitsFinset.of_connected_of_compl_nonempty hconn ⟨z, Finset.mem_coe.not.mp hz⟩

/-- **Unshifted finite-domain minimum principle**: if every connected component of $S$ in the
support graph exits $S$, $(\mathcal{L}_{b, m} u)(x) \ge 0$ on $S$, and $u(z) \ge 0$ at all boundary
neighbors $z \notin S$ of $S$, then $u(x) \ge 0$ for all $x \in S$. -/
theorem nonneg_of_weightedFormalLaplacian_nonneg_on (hb : IsGraphWeight b)
    (hfin : IsLocallyFiniteWeight b) {m : X → ℝ} (hm : ∀ x, 0 < m x) {S : Finset X}
    (hexit : ExitsFinset b hb S) {u : X → ℝ}
    (hu : ∀ x ∈ S, 0 ≤ weightedFormalLaplacian b m u x)
    (hbdry : ∀ x ∈ S, ∀ z ∉ S, b x z ≠ 0 → 0 ≤ u z) :
    ∀ x ∈ S, 0 ≤ u x := by
  intro x₀ hx₀
  obtain ⟨x_min, hx_min, hmin⟩ := S.exists_min_image u ⟨x₀, hx₀⟩
  by_contra hneg
  push Not at hneg
  have hmin_neg : u x_min < 0 := lt_of_le_of_lt (hmin x₀ hx₀) hneg
  have hstep : ∀ {a w : X}, a ∈ S → u a = u x_min → (supportGraph b hb).Adj a w →
      u w = u x_min := by
    intro a w ha hua hadj
    have hlap : 0 ≤ ∑ z ∈ (hfin a).toFinset, b a z * (u a - u z) := by
      have h0 := mul_nonneg (hm a).le (hu a ha)
      rwa [mul_weightedFormalLaplacian_eq_formalLaplacian b u (hm a),
        formalLaplacian_eq_sum_toFinset hfin] at h0
    have hnonpos : ∀ z ∈ (hfin a).toFinset, b a z * (u a - u z) ≤ 0 := fun z hz ↦ by
      have hbz : b a z ≠ 0 := (hfin a).mem_toFinset.mp hz
      by_cases hzS : z ∈ S
      · exact mul_nonpos_of_nonneg_of_nonpos (hb.nonneg a z) (by linarith [hmin z hzS])
      · exact mul_nonpos_of_nonneg_of_nonpos (hb.nonneg a z)
          (by linarith [hbdry a ha z hzS hbz])
    have hall_zero : ∀ z ∈ (hfin a).toFinset, b a z * (u a - u z) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonpos hnonpos).mp (le_antisymm (Finset.sum_nonpos hnonpos) hlap)
    have hbw_pos : 0 < b a w := (supportGraph_adj b hb a w).mp hadj
    have hw_mem : w ∈ (hfin a).toFinset := (hfin a).mem_toFinset.mpr hbw_pos.ne'
    have hzero := (mul_eq_zero.mp (hall_zero w hw_mem)).resolve_left hbw_pos.ne'
    linarith
  have hwalk : ∀ {p q : (S : Set X)},
      ((supportGraph b hb).induce (S : Set X)).Walk p q →
      u p.val = u x_min → u q.val = u x_min := by
    intro p q w
    induction w with
    | nil => exact id
    | @cons p r q hadj w' ih =>
      intro hp
      exact ih (hstep p.property hp hadj)
  obtain ⟨hx_min', y, hy, z, hzS, ⟨w⟩, hadj_yz⟩ := hexit x_min hx_min
  have huy : u y = u x_min := hwalk w rfl
  have huz : u z = u x_min := hstep hy huy hadj_yz
  have hbyz_ne : b y z ≠ 0 := ((supportGraph_adj b hb y z).mp hadj_yz).ne'
  linarith [hbdry y hy z hzS hbyz_ne]

/-- **Unshifted finite-domain comparison principle**: if `ExitsFinset b hb S`,
$\mathcal{L}_{b, m} u \le \mathcal{L}_{b, m} v$ on $S$, and $u \le v$ at all boundary neighbors
of $S$, then $u \le v$ on $S$. -/
theorem le_of_weightedFormalLaplacian_le_on (hb : IsGraphWeight b)
    (hfin : IsLocallyFiniteWeight b) {m : X → ℝ} (hm : ∀ x, 0 < m x) {S : Finset X}
    (hexit : ExitsFinset b hb S) {u v : X → ℝ}
    (huv : ∀ x ∈ S, weightedFormalLaplacian b m u x ≤ weightedFormalLaplacian b m v x)
    (hbdry : ∀ x ∈ S, ∀ z ∉ S, b x z ≠ 0 → u z ≤ v z) :
    ∀ x ∈ S, u x ≤ v x := by
  intro x hx
  have hdiff := nonneg_of_weightedFormalLaplacian_nonneg_on hb hfin hm hexit (u := v - u)
    (fun y hy ↦ by
      rw [weightedFormalLaplacian_sub hb m (hfin.inFormalDomain v) (hfin.inFormalDomain u)]
      exact sub_nonneg.mpr (huv y hy))
    (fun y hy z hz hbz ↦ sub_nonneg.mpr (hbdry y hy z hz hbz))
    x hx
  exact sub_nonneg.mp hdiff

/-- **Strict positivity on a finite connected domain**: if $S$ is connected in `supportGraph b hb`,
$u \ge 0$ on $S$ and at boundary neighbors of $S$, $\mathcal{L}_{b, m} u \ge 0$ on $S$, and either
$u$ does not vanish identically on $S$ or $u(z) > 0$ at some boundary neighbor $z \notin S$ of $S$,
then $u(x) > 0$ for all $x \in S$. -/
theorem pos_of_nonneg_of_weightedFormalLaplacian_nonneg_on (hb : IsGraphWeight b)
    (hfin : IsLocallyFiniteWeight b) {m : X → ℝ} (hm : ∀ x, 0 < m x) {S : Finset X}
    (hconn : ((supportGraph b hb).induce (S : Set X)).Connected) {u : X → ℝ}
    (hu0 : ∀ x ∈ S, 0 ≤ u x) (hu : ∀ x ∈ S, 0 ≤ weightedFormalLaplacian b m u x)
    (hbdry : ∀ x ∈ S, ∀ z ∉ S, b x z ≠ 0 → 0 ≤ u z)
    (hpos : (∃ y ∈ S, u y ≠ 0) ∨ ∃ y ∈ S, ∃ z ∉ S, b y z ≠ 0 ∧ 0 < u z) :
    ∀ x ∈ S, 0 < u x := by
  have hstep : ∀ {a w : X}, a ∈ S → u a = 0 → b a w ≠ 0 → u w = 0 := by
    intro a w ha hua hbaw
    have hlap : 0 ≤ ∑ z ∈ (hfin a).toFinset, b a z * (u a - u z) := by
      have h0 := mul_nonneg (hm a).le (hu a ha)
      rwa [mul_weightedFormalLaplacian_eq_formalLaplacian b u (hm a),
        formalLaplacian_eq_sum_toFinset hfin] at h0
    have hnonpos : ∀ z ∈ (hfin a).toFinset, b a z * (u a - u z) ≤ 0 := fun z hz ↦ by
      have hbz : b a z ≠ 0 := (hfin a).mem_toFinset.mp hz
      by_cases hzS : z ∈ S
      · exact mul_nonpos_of_nonneg_of_nonpos (hb.nonneg a z) (by linarith [hu0 z hzS])
      · exact mul_nonpos_of_nonneg_of_nonpos (hb.nonneg a z)
          (by linarith [hbdry a ha z hzS hbz])
    have hall_zero : ∀ z ∈ (hfin a).toFinset, b a z * (u a - u z) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonpos hnonpos).mp (le_antisymm (Finset.sum_nonpos hnonpos) hlap)
    have hzero := (mul_eq_zero.mp (hall_zero w ((hfin a).mem_toFinset.mpr hbaw))).resolve_left hbaw
    linarith
  have hwalk : ∀ {p q : (S : Set X)},
      ((supportGraph b hb).induce (S : Set X)).Walk p q → u p.val = 0 → u q.val = 0 := by
    intro p q w
    induction w with
    | nil => exact id
    | @cons p r q hadj w' ih =>
      intro hp
      exact ih (hstep p.property hp ((supportGraph_adj b hb p.val r.val).mp hadj).ne')
  intro x hx
  refine lt_of_le_of_ne (hu0 x hx) fun hx0 ↦ ?_
  have hallS : ∀ y ∈ S, u y = 0 := fun y hy ↦ by
    obtain ⟨w⟩ := hconn ⟨x, hx⟩ ⟨y, hy⟩
    exact hwalk w hx0.symm
  rcases hpos with ⟨y, hy, hyne⟩ | ⟨y, hy, z, _, hbyz, huz⟩
  · exact hyne (hallS y hy)
  · linarith [hstep hy (hallS y hy) hbyz]

/-- **Strict positivity under `ExitsFinset`**: combining the unshifted minimum principle with
discrete Harnack propagation on connected finite $S$. -/
theorem pos_of_weightedFormalLaplacian_nonneg_on (hb : IsGraphWeight b)
    (hfin : IsLocallyFiniteWeight b) {m : X → ℝ} (hm : ∀ x, 0 < m x) {S : Finset X}
    (hexit : ExitsFinset b hb S)
    (hconn : ((supportGraph b hb).induce (S : Set X)).Connected) {u : X → ℝ}
    (hu : ∀ x ∈ S, 0 ≤ weightedFormalLaplacian b m u x)
    (hbdry : ∀ x ∈ S, ∀ z ∉ S, b x z ≠ 0 → 0 ≤ u z)
    (hpos : (∃ y ∈ S, u y ≠ 0) ∨ ∃ y ∈ S, ∃ z ∉ S, b y z ≠ 0 ∧ 0 < u z) :
    ∀ x ∈ S, 0 < u x :=
  pos_of_nonneg_of_weightedFormalLaplacian_nonneg_on hb hfin hm hconn
    (nonneg_of_weightedFormalLaplacian_nonneg_on hb hfin hm hexit hu hbdry) hu hbdry hpos

end MinimumPrinciple

/-! ### 3. Generator Matrix, Poisson Uniformization, and Heat-Kernel Bridge -/

section Uniformization

variable {X : Type*}

/-- The finite Dirichlet generator matrix $Q_S \in \mathbb{R}^{S \times S}$ with entries
$Q_S(x, x) = -\deg_{b, m}(x)$ and $Q_S(x, y) = b(x, y) / m(x)$ for $x \ne y$. -/
@[expose] noncomputable def dirichletGenMatrix (b : X → X → ℝ) (m : X → ℝ) (S : Finset X) :
    Matrix S S ℝ := by
  classical
  exact Matrix.of fun x y : S ↦
    if x = y then -normWeightedDegree b m x.val else b x.val y.val / m x.val

lemma dirichletGenMatrix_def (b : X → X → ℝ) (m : X → ℝ) (S : Finset X) :
    dirichletGenMatrix b m S = by
      classical
      exact Matrix.of fun x y : S ↦
        if x = y then -normWeightedDegree b m x.val else b x.val y.val / m x.val :=
  rfl

@[simp, grind =]
lemma dirichletGenMatrix_apply_self (b : X → X → ℝ) (m : X → ℝ) (S : Finset X) (x : S) :
    dirichletGenMatrix b m S x x = -normWeightedDegree b m x.val := by
  classical simp [dirichletGenMatrix_def]

@[simp, grind =]
lemma dirichletGenMatrix_apply_ne (b : X → X → ℝ) (m : X → ℝ) (S : Finset X) {x y : S}
    (hxy : x ≠ y) :
    dirichletGenMatrix b m S x y = b x.val y.val / m x.val := by
  classical simp [dirichletGenMatrix_def, hxy]

/-- The finite Dirichlet generator matrix $Q_S$ is Metzler whenever $b \ge 0$ and $m > 0$. -/
theorem isMetzler_dirichletGenMatrix {b : X → X → ℝ} (hb : IsGraphWeight b) {m : X → ℝ}
    (hm : ∀ x, 0 < m x) (S : Finset X) :
    (dirichletGenMatrix b m S).IsMetzler := by
  intro x y hxy
  rw [dirichletGenMatrix_apply_ne b m S hxy]
  exact div_nonneg (hb.nonneg x.val y.val) (hm x.val).le

/-- The uniformized transition matrix $P_{S, \Lambda} = I + \Lambda^{-1} Q_S$ on $S$. -/
@[expose] noncomputable def uniformizedMatrix (b : X → X → ℝ) (m : X → ℝ) (S : Finset X) (Λ : ℝ) :
    Matrix S S ℝ := by
  classical
  exact 1 + Λ⁻¹ • dirichletGenMatrix b m S

lemma uniformizedMatrix_def (b : X → X → ℝ) (m : X → ℝ) (S : Finset X) (Λ : ℝ) :
    uniformizedMatrix b m S Λ = by
      classical
      exact 1 + Λ⁻¹ • dirichletGenMatrix b m S :=
  rfl

@[simp, grind =]
lemma uniformizedMatrix_apply_self (b : X → X → ℝ) (m : X → ℝ) (S : Finset X) (Λ : ℝ) (x : S) :
    uniformizedMatrix b m S Λ x x = 1 - normWeightedDegree b m x.val / Λ := by
  classical
  rw [uniformizedMatrix_def, Matrix.add_apply, Matrix.one_apply_eq, Matrix.smul_apply, smul_eq_mul,
    dirichletGenMatrix_apply_self]
  ring

@[simp, grind =]
lemma uniformizedMatrix_apply_ne (b : X → X → ℝ) (m : X → ℝ) (S : Finset X) (Λ : ℝ) {x y : S}
    (hxy : x ≠ y) :
    uniformizedMatrix b m S Λ x y = b x.val y.val / (Λ * m x.val) := by
  classical
  rw [uniformizedMatrix_def, Matrix.add_apply, Matrix.one_apply_ne hxy, zero_add, Matrix.smul_apply,
    smul_eq_mul, dirichletGenMatrix_apply_ne b m S hxy]
  ring

/-- The uniformized matrix $P_{S, \Lambda}$ is entrywise nonnegative whenever
$\Lambda > 0$ bounds `normWeightedDegree` on $S$. -/
theorem isEntrywiseNonneg_uniformizedMatrix {b : X → X → ℝ} (hb : IsGraphWeight b) {m : X → ℝ}
    (hm : ∀ x, 0 < m x) {S : Finset X} {Λ : ℝ} (hΛ : 0 < Λ)
    (hdeg : ∀ x ∈ S, normWeightedDegree b m x ≤ Λ) :
    (uniformizedMatrix b m S Λ).IsEntrywiseNonneg := by
  intro x y
  by_cases hxy : x = y
  · subst hxy
    rw [uniformizedMatrix_apply_self, sub_nonneg]
    exact (div_le_one hΛ).mpr (hdeg x.val x.property)
  · rw [uniformizedMatrix_apply_ne b m S Λ hxy]
    exact div_nonneg (hb.nonneg x.val y.val) (mul_nonneg hΛ.le (hm x.val).le)

/-- Every row sum of $P_{S, \Lambda}$ is at most $1$ whenever $\Lambda > 0$. -/
theorem uniformizedMatrix_rowSum_le_one {b : X → X → ℝ} (hb : IsGraphWeight b) {m : X → ℝ}
    (hm : ∀ x, 0 < m x) (S : Finset X) {Λ : ℝ} (hΛ : 0 < Λ) (u : S) :
    ∑ v : S, uniformizedMatrix b m S Λ u v ≤ 1 := by
  classical
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u), uniformizedMatrix_apply_self,
    normWeightedDegree_apply, div_div, mul_comm (m u.val) Λ]
  have hoff : ∑ v ∈ Finset.univ.erase u, uniformizedMatrix b m S Λ u v =
      (∑ v ∈ S, b u.val v) / (Λ * m u.val) := by
    calc ∑ v ∈ Finset.univ.erase u, uniformizedMatrix b m S Λ u v
        = ∑ v ∈ Finset.univ.erase u, b u.val v.val / (Λ * m u.val) :=
          Finset.sum_congr rfl fun v hv ↦
            uniformizedMatrix_apply_ne b m S Λ (Finset.ne_of_mem_erase hv).symm
      _ = ∑ v : S, b u.val v.val / (Λ * m u.val) := by
          refine Finset.sum_subset (Finset.erase_subset _ _) fun v _ hv ↦ ?_
          have hvu : v = u := by
            by_contra hne; exact hv (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ v⟩)
          subst hvu; rw [hb.diag, zero_div]
      _ = (∑ v ∈ S, b u.val v) / (Λ * m u.val) := by
          rw [← Finset.sum_div, Finset.sum_coe_sort S (fun v ↦ b u.val v)]
  rw [hoff]
  have hle : ∑ v ∈ S, b u.val v ≤ weightedDegree b u.val := by
    rw [weightedDegree_def]
    exact (hb.summable u.val).sum_le_tsum S fun v _ ↦ hb.nonneg u.val v
  have hdiv := div_le_div_of_nonneg_right hle (mul_pos hΛ (hm u.val)).le
  linarith

/-- Every row sum of $P_{S, \Lambda}^n$ is at most $1$ whenever $\Lambda > 0$ bounds
`normWeightedDegree` on $S$. -/
theorem uniformizedMatrix_pow_rowSum_le_one [DecidableEq X] {b : X → X → ℝ} (hb : IsGraphWeight b)
    {m : X → ℝ} (hm : ∀ x, 0 < m x) {S : Finset X} {Λ : ℝ} (hΛ : 0 < Λ)
    (hdeg : ∀ x ∈ S, normWeightedDegree b m x ≤ Λ) (n : ℕ) (u : S) :
    ∑ v : S, (uniformizedMatrix b m S Λ ^ n) u v ≤ 1 := by
  have hnn := isEntrywiseNonneg_uniformizedMatrix hb hm hΛ hdeg
  induction n generalizing u with
  | zero =>
    rw [pow_zero]
    simp [Matrix.one_apply]
  | succ k ih =>
    calc ∑ v : S, (uniformizedMatrix b m S Λ ^ (k + 1)) u v
        = ∑ v : S, ∑ w : S,
            (uniformizedMatrix b m S Λ ^ k) u w * uniformizedMatrix b m S Λ w v := by
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          rw [pow_succ, Matrix.mul_apply]
      _ = ∑ w : S, (uniformizedMatrix b m S Λ ^ k) u w *
            ∑ v : S, uniformizedMatrix b m S Λ w v := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun w _ ↦ (Finset.mul_sum ..).symm
      _ ≤ ∑ w : S, (uniformizedMatrix b m S Λ ^ k) u w * 1 :=
          Finset.sum_le_sum fun w _ ↦
            mul_le_mul_of_nonneg_left (uniformizedMatrix_rowSum_le_one hb hm S hΛ w)
              ((hnn.pow k) u w)
      _ ≤ 1 := by simpa using ih u

/-- Entrywise agreement of uniformized matrices $P_{S_1, \Lambda}$ and $P_{S_2, \Lambda}$ on
$S_1 \subseteq S_2$. -/
theorem uniformizedMatrix_le_of_subset {b : X → X → ℝ} {m : X → ℝ}
    {S₁ S₂ : Finset X} (hsub : S₁ ⊆ S₂) (Λ : ℝ) (x y : S₁) :
    uniformizedMatrix b m S₁ Λ x y =
      uniformizedMatrix b m S₂ Λ ⟨x.val, hsub x.property⟩ ⟨y.val, hsub y.property⟩ := by
  by_cases hxy : x = y
  · subst hxy
    simp [uniformizedMatrix_apply_self]
  · have hxy' : (⟨x.val, hsub x.property⟩ : S₂) ≠ ⟨y.val, hsub y.property⟩ := fun h ↦
      hxy (Subtype.ext congr(($h).val))
    rw [uniformizedMatrix_apply_ne b m S₁ Λ hxy, uniformizedMatrix_apply_ne b m S₂ Λ hxy']

/-- Entrywise monotonicity of powers $P_{S_1, \Lambda}^n \le P_{S_2, \Lambda}^n$ for
$S_1 \subseteq S_2$. -/
theorem uniformizedMatrix_pow_le_of_subset [DecidableEq X] {b : X → X → ℝ} (hb : IsGraphWeight b)
    {m : X → ℝ} (hm : ∀ x, 0 < m x) {S₁ S₂ : Finset X} (hsub : S₁ ⊆ S₂) {Λ : ℝ} (hΛ : 0 < Λ)
    (hdeg : ∀ x ∈ S₂, normWeightedDegree b m x ≤ Λ) (n : ℕ) (x y : S₁) :
    (uniformizedMatrix b m S₁ Λ ^ n) x y ≤
      (uniformizedMatrix b m S₂ Λ ^ n) ⟨x.val, hsub x.property⟩ ⟨y.val, hsub y.property⟩ := by
  have hnn1 := isEntrywiseNonneg_uniformizedMatrix hb hm hΛ fun x hx ↦ hdeg x (hsub hx)
  have hnn2 := isEntrywiseNonneg_uniformizedMatrix hb hm hΛ hdeg
  induction n generalizing x y with
  | zero =>
    rw [pow_zero, pow_zero]
    by_cases hxy : x = y
    · subst hxy; simp
    · have hxy' : (⟨x.val, hsub x.property⟩ : S₂) ≠ ⟨y.val, hsub y.property⟩ := fun h ↦
        hxy (Subtype.ext congr(($h).val))
      rw [Matrix.one_apply_ne hxy, Matrix.one_apply_ne hxy']
  | succ k ih =>
    rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
    let f : S₁ → S₂ := fun z ↦ ⟨z.val, hsub z.property⟩
    have hf_inj : Function.Injective f := fun a b h ↦ Subtype.ext congr(($h).val)
    calc ∑ z : S₁, (uniformizedMatrix b m S₁ Λ ^ k) x z * uniformizedMatrix b m S₁ Λ z y
        ≤ ∑ z : S₁,
            (uniformizedMatrix b m S₂ Λ ^ k) ⟨x.val, hsub x.property⟩ ⟨z.val, hsub z.property⟩ *
              uniformizedMatrix b m S₂ Λ ⟨z.val, hsub z.property⟩ ⟨y.val, hsub y.property⟩ := by
          refine Finset.sum_le_sum fun z _ ↦ ?_
          rw [← uniformizedMatrix_le_of_subset hsub Λ z y]
          exact mul_le_mul_of_nonneg_right (ih x z) (hnn1 z y)
      _ = ∑ w ∈ Finset.univ.image f,
            (uniformizedMatrix b m S₂ Λ ^ k) ⟨x.val, hsub x.property⟩ w *
              uniformizedMatrix b m S₂ Λ w ⟨y.val, hsub y.property⟩ := by
          rw [Finset.sum_image (fun a _ b _ h ↦ hf_inj h)]
      _ ≤ ∑ w : S₂,
            (uniformizedMatrix b m S₂ Λ ^ k) ⟨x.val, hsub x.property⟩ w *
              uniformizedMatrix b m S₂ Λ w ⟨y.val, hsub y.property⟩ :=
          Finset.sum_le_univ_sum_of_nonneg fun w ↦ mul_nonneg ((hnn2.pow k) _ _) (hnn2 _ _)

/-- Uniformized Poisson series expansion of `exp (t • Q_S)`:
$\exp(t Q_S)(x, y) = \sum_{n = 0}^\infty e^{-t \Lambda} \frac{(t \Lambda)^n}{n!}
P_{S, \Lambda}^n(x, y)$ whenever $\Lambda \ne 0$. -/
theorem hasSum_exp_smul_dirichletGenMatrix_uniformized [DecidableEq X] (b : X → X → ℝ) (m : X → ℝ)
    (S : Finset X) {Λ : ℝ} (hΛ : Λ ≠ 0) (t : ℝ) (x y : S) :
    HasSum
      (fun n : ℕ ↦
        Real.exp (-(t * Λ)) * ((t * Λ) ^ n / (Nat.factorial n : ℝ)) *
          (uniformizedMatrix b m S Λ ^ n) x y)
      (NormedSpace.exp (t • dirichletGenMatrix b m S) x y) := by
  let P : Matrix S S ℝ := uniformizedMatrix b m S Λ
  have hQ : t • dirichletGenMatrix b m S = (-(t * Λ)) • (1 : Matrix S S ℝ) + (t * Λ) • P := by
    dsimp [P]
    rw [uniformizedMatrix_def, smul_add, smul_smul]
    ext a c
    simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    rw [mul_assoc t Λ Λ⁻¹, mul_inv_cancel₀ hΛ, mul_one]
    simp only [Matrix.one_apply]
    split_ifs <;> ring
  have hcomm : Commute ((-(t * Λ)) • (1 : Matrix S S ℝ)) ((t * Λ) • P) :=
    (Commute.one_left _).smul_left _
  have hexp_eq : NormedSpace.exp (t • dirichletGenMatrix b m S) =
      Real.exp (-(t * Λ)) • NormedSpace.exp ((t * Λ) • P) := by
    rw [hQ, Matrix.exp_add_of_commute _ _ hcomm, Matrix.exp_smul_one, Matrix.smul_mul,
      Matrix.one_mul]
  have heval : HasSum (fun n : ℕ ↦
      Real.exp (-(t * Λ)) * ((t * Λ) ^ n / (Nat.factorial n : ℝ)) * (P ^ n) x y)
      (Real.exp (-(t * Λ)) * NormedSpace.exp ((t * Λ) • P) x y) := by
    have hmul := (Matrix.exp_series_hasSum_exp_apply ((t * Λ) • P) x y).mul_left
      (Real.exp (-(t * Λ)))
    refine hmul.congr_fun fun n ↦ ?_
    rw [smul_pow, Matrix.smul_apply, smul_eq_mul, Rat.smul_def, Rat.cast_inv, Rat.cast_natCast,
      div_eq_mul_inv]
    ring
  change HasSum (fun n : ℕ ↦
    Real.exp (-(t * Λ)) * ((t * Λ) ^ n / (Nat.factorial n : ℝ)) * (P ^ n) x y)
    (NormedSpace.exp (t • dirichletGenMatrix b m S) x y)
  simpa [hexp_eq, Matrix.smul_apply, smul_eq_mul] using heval

private lemma hasDerivAt_matrixExpKernel [DecidableEq X] {b : X → X → ℝ} (hb : IsGraphWeight b)
    (m : X → ℝ) (S : Finset X) {x y : X} (hx : x ∈ S) (hy : y ∈ S) (t : ℝ) :
    let E : ℝ → X → ℝ := fun s z ↦
      if hz : z ∈ S then
        (m z)⁻¹ * NormedSpace.exp (s • dirichletGenMatrix b m S) ⟨x, hx⟩ ⟨z, hz⟩
      else 0
    HasDerivAt (fun s ↦ E s y) (-((m y)⁻¹ * formalLaplacian b (E t) y)) t := by
  intro E
  have hE_eq : (fun s ↦ E s y) = fun s ↦
      (m y)⁻¹ * NormedSpace.exp (s • dirichletGenMatrix b m S) ⟨x, hx⟩ ⟨y, hy⟩ := by
    ext s; simp [E, hy]
  rw [hE_eq]
  have hd : HasDerivAt
      (fun s ↦ (m y)⁻¹ * NormedSpace.exp (s • dirichletGenMatrix b m S) ⟨x, hx⟩ ⟨y, hy⟩)
      ((m y)⁻¹ * ((NormedSpace.exp (t • dirichletGenMatrix b m S) * dirichletGenMatrix b m S)
        ⟨x, hx⟩ ⟨y, hy⟩)) t :=
    (Matrix.hasDerivAt_exp_smul_apply (dirichletGenMatrix b m S) ⟨x, hx⟩ ⟨y, hy⟩ t).const_mul _
  refine hd.congr_deriv ?_
  have hdom : InFormalDomain b (E t) := fun v ↦
    summable_of_ne_finset_zero (s := S) fun z hz ↦ by simp [E, hz]
  rw [formalLaplacian_eq_deg_mul_sub hb hdom y, Matrix.mul_apply]
  have hsplit : ∑ z : S,
      NormedSpace.exp (t • dirichletGenMatrix b m S) ⟨x, hx⟩ z *
        dirichletGenMatrix b m S z ⟨y, hy⟩ =
      (∑ z ∈ Finset.univ.erase ⟨y, hy⟩,
        NormedSpace.exp (t • dirichletGenMatrix b m S) ⟨x, hx⟩ z *
          dirichletGenMatrix b m S z ⟨y, hy⟩) +
        NormedSpace.exp (t • dirichletGenMatrix b m S) ⟨x, hx⟩ ⟨y, hy⟩ *
          dirichletGenMatrix b m S ⟨y, hy⟩ ⟨y, hy⟩ :=
    (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ⟨y, hy⟩)).symm.trans (add_comm _ _)
  have hoff : ∑ z ∈ Finset.univ.erase ⟨y, hy⟩,
      NormedSpace.exp (t • dirichletGenMatrix b m S) ⟨x, hx⟩ z *
        dirichletGenMatrix b m S z ⟨y, hy⟩ =
      ∑' z, b y z * E t z := by
    rw [tsum_eq_sum (s := S) fun z hz ↦ by simp [E, hz]]
    calc ∑ z ∈ Finset.univ.erase (⟨y, hy⟩ : S),
          NormedSpace.exp (t • dirichletGenMatrix b m S) ⟨x, hx⟩ z *
            dirichletGenMatrix b m S z ⟨y, hy⟩
        = ∑ z ∈ Finset.univ.erase (⟨y, hy⟩ : S),
            b y z.val * ((m z.val)⁻¹ * NormedSpace.exp
                (t • dirichletGenMatrix b m S) ⟨x, hx⟩ z) := by
          refine Finset.sum_congr rfl fun z hz ↦ ?_
          rw [dirichletGenMatrix_apply_ne b m S (Finset.ne_of_mem_erase hz), hb.symm z.val y,
            div_eq_mul_inv]
          ring
      _ = ∑ z : S,
            b y z.val * ((m z.val)⁻¹ * NormedSpace.exp
                (t • dirichletGenMatrix b m S) ⟨x, hx⟩ z) := by
          refine Finset.sum_subset (Finset.erase_subset _ _) fun z _ hz ↦ ?_
          have hzy : z = ⟨y, hy⟩ := by
            by_contra hne; exact hz (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ z⟩)
          subst hzy; rw [hb.diag, zero_mul]
      _ = ∑ z ∈ S, b y z * E t z := by
          rw [← S.sum_attach]
          exact Finset.sum_congr rfl fun z _ ↦ by simp [E, z.property]
  rw [hsplit, hoff, dirichletGenMatrix_apply_self, normWeightedDegree_apply]
  have hEy : E t y = (m y)⁻¹ * NormedSpace.exp (t • dirichletGenMatrix b m S) ⟨x, hx⟩ ⟨y, hy⟩ := by
    simp [E, hy]
  rw [hEy, div_eq_mul_inv]
  ring

/-- **Matrix-exponential bridge for the canonical finite Dirichlet heat kernel**:
for $t \ge 0$ and $x, y \in S$,
$p_t^S(x, y) = m(y)^{-1} (\exp(t Q_S))(x, y)$. -/
theorem dirichletHeatKernel_eq_matrixExp [DecidableEq X] {b : X → X → ℝ} (hb : IsGraphWeight b)
    {m : X → ℝ} (hm : ∀ x, 0 < m x) (S : Finset X) {t : ℝ} (ht : 0 ≤ t) {x y : X}
    (hx : x ∈ S) (hy : y ∈ S) :
    dirichletHeatKernel b m S t x y =
      (m y)⁻¹ * NormedSpace.exp (t • dirichletGenMatrix b m S) ⟨x, hx⟩ ⟨y, hy⟩ := by
  let E : ℝ → X → ℝ := fun s z ↦
    if hz : z ∈ S then
      (m z)⁻¹ * NormedSpace.exp (s • dirichletGenMatrix b m S) ⟨x, hx⟩ ⟨z, hz⟩
    else 0
  have hE0 : ∀ z ∈ S, E 0 z = dirichletHeatKernel b m S 0 x z := fun z hz ↦ by
    simp only [E, hz, ↓reduceDIte, zero_smul, NormedSpace.exp_zero]
    by_cases hxz : x = z
    · subst hxz
      rw [Matrix.one_apply_eq, mul_one, dirichletHeatKernel_zero_self b hm hx]
    · have hne : (⟨x, hx⟩ : S) ≠ ⟨z, hz⟩ := fun h ↦ hxz (congrArg Subtype.val h)
      rw [Matrix.one_apply_ne hne, mul_zero, dirichletHeatKernel_zero_of_ne b m S hxz]
  have hE_dom : ∀ s : ℝ, InFormalDomain b (E s) := fun s v ↦
    summable_of_ne_finset_zero (s := S) fun z hz ↦ by simp [E, hz]
  have hp_dom : ∀ s : ℝ, InFormalDomain b (dirichletHeatKernel b m S s x) := fun s v ↦
    summable_of_ne_finset_zero (s := S) fun z hz ↦ by
      rw [dirichletHeatKernel_of_notMem_right b m s x hz, abs_zero, mul_zero]
  have hle₁ : 0 ≤ (dirichletHeatKernel b m S t x - E t) y :=
    parabolic_comparison_finset hb hm S ht
      (w := fun s ↦ dirichletHeatKernel b m S s x - E s)
      (g := fun s z ↦ -((m z)⁻¹ * formalLaplacian b (dirichletHeatKernel b m S s x) z) -
        (-((m z)⁻¹ * formalLaplacian b (E s) z)))
      (fun z hz ↦ (Differentiable.continuous fun s ↦
        ((hasDerivAt_dirichletHeatKernel hb hm x hz s).sub
          (hasDerivAt_matrixExpKernel hb m S hx hz s)).differentiableAt).continuousOn)
      (fun s _ v ↦ summable_of_ne_finset_zero (s := S) fun z hz ↦ by
        rw [Pi.sub_apply, dirichletHeatKernel_of_notMem_right b m s x hz]; simp [E, hz])
      (fun s _ z hz ↦ by
        rw [Pi.sub_apply, dirichletHeatKernel_of_notMem_right b m s x hz]; simp [E, hz])
      (fun z hz ↦ by rw [Pi.sub_apply, hE0 z hz, sub_self])
      (fun s _ z hz ↦ (hasDerivAt_dirichletHeatKernel hb hm x hz s).sub
        (hasDerivAt_matrixExpKernel hb m S hx hz s))
      (fun s _ z _ ↦ by
        rw [formalLaplacian_sub hb (hp_dom s) (hE_dom s)]
        linarith)
      t ⟨ht, le_rfl⟩ y hy
  have hle₂ : 0 ≤ (E t - dirichletHeatKernel b m S t x) y :=
    parabolic_comparison_finset hb hm S ht
      (w := fun s ↦ E s - dirichletHeatKernel b m S s x)
      (g := fun s z ↦ -((m z)⁻¹ * formalLaplacian b (E s) z) -
        (-((m z)⁻¹ * formalLaplacian b (dirichletHeatKernel b m S s x) z)))
      (fun z hz ↦ (Differentiable.continuous fun s ↦
        ((hasDerivAt_matrixExpKernel hb m S hx hz s).sub
          (hasDerivAt_dirichletHeatKernel hb hm x hz s)).differentiableAt).continuousOn)
      (fun s _ v ↦ summable_of_ne_finset_zero (s := S) fun z hz ↦ by
        rw [Pi.sub_apply, dirichletHeatKernel_of_notMem_right b m s x hz]; simp [E, hz])
      (fun s _ z hz ↦ by
        rw [Pi.sub_apply, dirichletHeatKernel_of_notMem_right b m s x hz]; simp [E, hz])
      (fun z hz ↦ by rw [Pi.sub_apply, hE0 z hz, sub_self])
      (fun s _ z hz ↦ (hasDerivAt_matrixExpKernel hb m S hx hz s).sub
        (hasDerivAt_dirichletHeatKernel hb hm x hz s))
      (fun s _ z _ ↦ by
        rw [formalLaplacian_sub hb (hE_dom s) (hp_dom s)]
        linarith)
      t ⟨ht, le_rfl⟩ y hy
  have heq : dirichletHeatKernel b m S t x y = E t y := by
    rw [Pi.sub_apply] at hle₁ hle₂
    linarith
  simpa [E, hy] using heq

/-- Uniformized Poisson series expansion of the canonical finite Dirichlet heat kernel
$p_t^S(x, y)$:
$p_t^S(x, y) = \sum_{n = 0}^\infty e^{-t \Lambda} \frac{(t \Lambda)^n}{n! \, m(y)}
P_{S, \Lambda}^n(x, y)$ for $t \ge 0$, $x, y \in S$, and $\Lambda \ne 0$. -/
theorem hasSum_dirichletHeatKernel_uniformized [DecidableEq X] {b : X → X → ℝ}
    (hb : IsGraphWeight b) {m : X → ℝ} (hm : ∀ x, 0 < m x) (S : Finset X) {Λ : ℝ} (hΛ : Λ ≠ 0)
    {t : ℝ} (ht : 0 ≤ t) {x y : X} (hx : x ∈ S) (hy : y ∈ S) :
    HasSum
      (fun n : ℕ ↦
        Real.exp (-(t * Λ)) * ((t * Λ) ^ n / (Nat.factorial n : ℝ)) *
          (uniformizedMatrix b m S Λ ^ n) ⟨x, hx⟩ ⟨y, hy⟩ / m y)
      (dirichletHeatKernel b m S t x y) := by
  rw [dirichletHeatKernel_eq_matrixExp hb hm S ht hx hy, inv_mul_eq_div]
  exact (hasSum_exp_smul_dirichletGenMatrix_uniformized b m S hΛ t ⟨x, hx⟩ ⟨y, hy⟩).div_const
    (m y)

/-- Explicit `tsum` form of the uniformized Poisson expansion for `dirichletHeatKernel`. -/
theorem dirichletHeatKernel_eq_tsum_uniformized [DecidableEq X] {b : X → X → ℝ}
    (hb : IsGraphWeight b) {m : X → ℝ} (hm : ∀ x, 0 < m x) (S : Finset X) {Λ : ℝ} (hΛ : Λ ≠ 0)
    {t : ℝ} (ht : 0 ≤ t) {x y : X} (hx : x ∈ S) (hy : y ∈ S) :
    dirichletHeatKernel b m S t x y =
      ∑' n : ℕ, Real.exp (-(t * Λ)) * ((t * Λ) ^ n / (Nat.factorial n : ℝ)) *
        (uniformizedMatrix b m S Λ ^ n) ⟨x, hx⟩ ⟨y, hy⟩ / m y :=
  (hasSum_dirichletHeatKernel_uniformized hb hm S hΛ ht hx hy).tsum_eq.symm

end Uniformization

/-! ### 4. Regularity, Conservation, and Uniform Lipschitz Bounds for `dirichletHeatKernel` -/

section FiniteHeatKernelBounds

variable {X : Type*} {b : X → X → ℝ}

/-- Pointwise upper bound $p_t^S(x, y) \le m(y)^{-1}$ for $t \ge 0$. -/
theorem dirichletHeatKernel_le_inv (hb : IsGraphWeight b) {m : X → ℝ} (hm : ∀ x, 0 < m x)
    (S : Finset X) {t : ℝ} (ht : 0 ≤ t) (x y : X) :
    dirichletHeatKernel b m S t x y ≤ (m y)⁻¹ := by
  by_cases hy : y ∈ S
  · have hle : m y * dirichletHeatKernel b m S t x y ≤
        ∑ z ∈ S, m z * dirichletHeatKernel b m S t x z :=
      Finset.single_le_sum (fun z _ ↦
        mul_nonneg (hm z).le (dirichletHeatKernel_nonneg hb hm S ht x z)) hy
    have h1 := hle.trans (sum_dirichletHeatKernel_le_one hb hm S ht x)
    rw [mul_comm] at h1
    exact (le_div_iff₀ (hm y)).mpr h1 |>.trans_eq (one_div (m y))
  · rw [dirichletHeatKernel_of_notMem_right b m t x hy]
    exact inv_nonneg.mpr (hm y).le

/-- Global continuity of $t \mapsto p_t^S(x, y)$ on $\mathbb{R}$. -/
theorem continuous_dirichletHeatKernel (hb : IsGraphWeight b) {m : X → ℝ} (hm : ∀ x, 0 < m x)
    (S : Finset X) (x y : X) :
    Continuous (fun t ↦ dirichletHeatKernel b m S t x y) := by
  by_cases hy : y ∈ S
  · exact Differentiable.continuous fun t ↦
      (hasDerivAt_dirichletHeatKernel hb hm x hy t).differentiableAt
  · simp_rw [dirichletHeatKernel_of_notMem_right b m _ x hy]
    exact continuous_const

/-- Continuity of $t \mapsto p_t^S(x, y)$ on $[0, \infty)$. -/
theorem continuousOn_dirichletHeatKernel (hb : IsGraphWeight b) {m : X → ℝ} (hm : ∀ x, 0 < m x)
    (S : Finset X) (x y : X) :
    ContinuousOn (fun t ↦ dirichletHeatKernel b m S t x y) (Set.Ici 0) :=
  (continuous_dirichletHeatKernel hb hm S x y).continuousOn

/-- Pointwise Dirichlet heat equation written directly in terms of `weightedFormalLaplacian`. -/
theorem hasDerivAt_dirichletHeatKernel_weightedFormalLaplacian (hb : IsGraphWeight b) {m : X → ℝ}
    (hm : ∀ x, 0 < m x) {S : Finset X} (x : X) {y : X} (hy : y ∈ S) (t : ℝ) :
    HasDerivAt (fun s ↦ dirichletHeatKernel b m S s x y)
      (-weightedFormalLaplacian b m (dirichletHeatKernel b m S t x) y) t :=
  hasDerivAt_dirichletHeatKernel hb hm x hy t

/-- Row-sum ODE for the finite Dirichlet heat kernel: if
$u_t^S(x) = \sum_{y \in S} p_t^S(x, y) m(y)$, then
$\partial_t u_t^S(x) = -\sum_{y \in S} \sum_{z \notin S} b(y, z) p_t^S(x, y)$. -/
theorem hasDerivAt_sum_dirichletHeatKernel_mul [DecidableEq X] (hb : IsGraphWeight b)
    (hfin : IsLocallyFiniteWeight b) {m : X → ℝ} (hm : ∀ x, 0 < m x) (S : Finset X) (t : ℝ)
    (x : X) :
    HasDerivAt (fun s ↦ ∑ y ∈ S, dirichletHeatKernel b m S s x y * m y)
      (-∑ y ∈ S, (∑ z ∈ (hfin y).toFinset with z ∉ S, b y z) *
        dirichletHeatKernel b m S t x y) t := by
  have hsum_deriv : HasDerivAt (fun s ↦ ∑ y ∈ S, dirichletHeatKernel b m S s x y * m y)
      (∑ y ∈ S, (-weightedFormalLaplacian b m (dirichletHeatKernel b m S t x) y) * m y) t := by
    simpa only [Finset.sum_fn] using
      HasDerivAt.sum fun y hy ↦
        (hasDerivAt_dirichletHeatKernel_weightedFormalLaplacian hb hm x hy t).mul_const (m y)
  refine hsum_deriv.congr_deriv ?_
  have hterm : (∑ y ∈ S, (-weightedFormalLaplacian b m (dirichletHeatKernel b m S t x) y) * m y) =
      -∑ y ∈ S, formalLaplacian b (dirichletHeatKernel b m S t x) y := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [neg_mul, mul_comm, mul_weightedFormalLaplacian_eq_formalLaplacian b _ (hm y)]
  rw [hterm]
  congr 1
  have hswap : (∑ y ∈ S, ∑ z ∈ S, b y z * dirichletHeatKernel b m S t x z) =
      ∑ y ∈ S, ∑ z ∈ S, b y z * dirichletHeatKernel b m S t x y := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    rw [hb.symm y z]
  have hsplit_all : ∀ y ∈ S,
      formalLaplacian b (dirichletHeatKernel b m S t x) y =
        (∑ z ∈ S, b y z * dirichletHeatKernel b m S t x y) +
          ((∑ z ∈ (hfin y).toFinset with z ∉ S, b y z) * dirichletHeatKernel b m S t x y) -
          ∑ z ∈ S, b y z * dirichletHeatKernel b m S t x z := by
    intro y _
    let K : Finset X := S ∪ (hfin y).toFinset
    have hK_lap : formalLaplacian b (dirichletHeatKernel b m S t x) y =
        ∑ z ∈ K, b y z *
          (dirichletHeatKernel b m S t x y - dirichletHeatKernel b m S t x z) := by
      rw [formalLaplacian_def, tsum_eq_sum (s := K)]
      intro z hz
      have hb0 : b y z = 0 := by
        by_contra hne
        exact hz (Finset.mem_union_right _ ((hfin y).mem_toFinset.mpr hne))
      rw [hb0, zero_mul]
    rw [hK_lap]
    have hK_split : ∀ g : X → ℝ,
        ∑ z ∈ K, g z = (∑ z ∈ S, g z) + ∑ z ∈ (hfin y).toFinset with z ∉ S, g z := by
      intro g
      have hdisj : Disjoint S (Finset.filter (fun z ↦ z ∉ S) (hfin y).toFinset) :=
        Finset.disjoint_left.mpr fun z hzS hzF ↦ (Finset.mem_filter.mp hzF).2 hzS
      have hunion : S ∪ Finset.filter (fun z ↦ z ∉ S) (hfin y).toFinset = K := by
        ext z; simp only [K, Finset.mem_union, Finset.mem_filter]; tauto
      rw [← hunion, Finset.sum_union hdisj]
    have hsub1 : (∑ z ∈ K, b y z * dirichletHeatKernel b m S t x y) =
        (∑ z ∈ S, b y z * dirichletHeatKernel b m S t x y) +
          (∑ z ∈ (hfin y).toFinset with z ∉ S, b y z) * dirichletHeatKernel b m S t x y := by
      rw [hK_split, Finset.sum_mul]
    have hsub2 : (∑ z ∈ K, b y z * dirichletHeatKernel b m S t x z) =
        ∑ z ∈ S, b y z * dirichletHeatKernel b m S t x z := by
      refine (Finset.sum_subset Finset.subset_union_left fun z _ hz ↦ ?_).symm
      rw [dirichletHeatKernel_of_notMem_right b m t x hz, mul_zero]
    have hring : (∑ z ∈ K,
        b y z * (dirichletHeatKernel b m S t x y - dirichletHeatKernel b m S t x z)) =
        (∑ z ∈ K, b y z * dirichletHeatKernel b m S t x y) -
          ∑ z ∈ K, b y z * dirichletHeatKernel b m S t x z := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hring, hsub1, hsub2]
  rw [Finset.sum_congr rfl hsplit_all, Finset.sum_sub_distrib, Finset.sum_add_distrib, hswap]
  ring

/-- **Conservation on a closed finite component**: if $C \subseteq S$ has no edges leaving $C$,
then $\sum_{y \in C} p_t^S(x, y) m(y) = 1$ for all $x \in C$ and $t \ge 0$. -/
theorem sum_dirichletHeatKernel_mul_eq_one_of_closed (hb : IsGraphWeight b) {m : X → ℝ}
    (hm : ∀ x, 0 < m x) {C S : Finset X} (hCS : C ⊆ S) (hclosed : ∀ y ∈ C, ∀ z ∉ C, b y z = 0)
    {t : ℝ} (ht : 0 ≤ t) {x : X} (hx : x ∈ C) :
    ∑ y ∈ C, dirichletHeatKernel b m S t x y * m y = 1 := by
  classical
  let u : ℝ → ℝ := fun s ↦ ∑ y ∈ C, dirichletHeatKernel b m S s x y * m y
  have hu0 : u 0 = 1 := by
    dsimp [u]
    have hterm : ∀ y ∈ C, dirichletHeatKernel b m S 0 x y * m y =
        if y = x then 1 else 0 := fun y _ ↦ by
      rw [dirichletHeatKernel_zero b hm]
      by_cases hyx : y = x
      · subst hyx; simp [hCS hx, inv_mul_cancel₀ (hm y).ne']
      · simp [Ne.symm hyx, hyx]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq', ite_eq_left_iff.mpr fun h ↦ absurd hx h]
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · exact hu0
  · have hcont : ContinuousOn u (Set.Icc 0 t) :=
      continuousOn_finsetSum C fun y _ ↦
        (continuous_dirichletHeatKernel hb hm S x y).continuousOn.mul continuousOn_const
    have hderiv_zero : ∀ s ∈ Set.Ioo 0 t, HasDerivAt u 0 s := fun s _ ↦ by
      have hsum : HasDerivAt u
          (∑ y ∈ C, (-weightedFormalLaplacian b m (dirichletHeatKernel b m S s x) y) * m y) s := by
        simpa only [Finset.sum_fn] using
          HasDerivAt.sum fun y hy ↦
            (hasDerivAt_dirichletHeatKernel_weightedFormalLaplacian hb hm x (hCS hy) s).mul_const
              (m y)
      refine hsum.congr_deriv ?_
      have hterm : (∑ y ∈ C,
            (-weightedFormalLaplacian b m (dirichletHeatKernel b m S s x) y) * m y) =
          -∑ y ∈ C, formalLaplacian b (dirichletHeatKernel b m S s x) y := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [neg_mul, mul_comm, mul_weightedFormalLaplacian_eq_formalLaplacian b _ (hm y)]
      rw [hterm, neg_eq_zero]
      have hlap_eq : ∀ y ∈ C, formalLaplacian b (dirichletHeatKernel b m S s x) y =
          ∑ z ∈ C, b y z *
            (dirichletHeatKernel b m S s x y - dirichletHeatKernel b m S s x z) := by
        intro y hy
        rw [formalLaplacian_def, tsum_eq_sum (s := C)]
        intro z hzC
        rw [hclosed y hy z hzC, zero_mul]
      rw [Finset.sum_congr rfl hlap_eq]
      have hsub : (∑ y ∈ C, ∑ z ∈ C,
          b y z * (dirichletHeatKernel b m S s x y - dirichletHeatKernel b m S s x z)) =
          (∑ y ∈ C, ∑ z ∈ C, b y z * dirichletHeatKernel b m S s x y) -
            ∑ y ∈ C, ∑ z ∈ C, b y z * dirichletHeatKernel b m S s x z := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hsub]
      have hswap : (∑ y ∈ C, ∑ z ∈ C, b y z * dirichletHeatKernel b m S s x z) =
          ∑ y ∈ C, ∑ z ∈ C, b y z * dirichletHeatKernel b m S s x y := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
        rw [hb.symm y z]
      rw [hswap, sub_self]
    obtain ⟨c, _, hslope⟩ := exists_hasDerivAt_eq_slope u (fun _ ↦ 0) ht_pos hcont
      fun s hs ↦ hderiv_zero s hs
    have hsub : u t - u 0 = 0 := by
      have h0 : (u t - u 0) / (t - 0) = 0 := hslope.symm
      rwa [div_eq_zero_iff, sub_zero, or_iff_left ht_pos.ne'] at h0
    change u t = 1
    linarith [hu0, hsub]

/-- Uniform derivative bound on $p_t^S(x, y)$ in terms of the local normalized degree at $y$,
yielding uniform Lipschitz continuity in $t \ge 0$ independently of $S$. -/
theorem abs_deriv_dirichletHeatKernel_le (hb : IsGraphWeight b) (hfin : IsLocallyFiniteWeight b)
    {m : X → ℝ} (hm : ∀ x, 0 < m x) (S : Finset X) {t : ℝ} (ht : 0 ≤ t) {x y : X} :
    |-weightedFormalLaplacian b m (dirichletHeatKernel b m S t x) y| ≤
      2 * normWeightedDegree b m y * (m x)⁻¹ := by
  rw [abs_neg, weightedFormalLaplacian_eq_sum_toFinset hfin, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr (hm y).le)]
  have hbound : ∀ z : X,
      |dirichletHeatKernel b m S t x y - dirichletHeatKernel b m S t x z| ≤ 2 * (m x)⁻¹ := by
    intro z
    have hxy0 : 0 ≤ dirichletHeatKernel b m S t x y :=
      dirichletHeatKernel_nonneg hb hm S ht x y
    have hxz0 : 0 ≤ dirichletHeatKernel b m S t x z :=
      dirichletHeatKernel_nonneg hb hm S ht x z
    have hxy1 : dirichletHeatKernel b m S t x y ≤ (m x)⁻¹ := by
      rw [dirichletHeatKernel_symm hb m S t x y]
      exact dirichletHeatKernel_le_inv hb hm S ht y x
    have hxz1 : dirichletHeatKernel b m S t x z ≤ (m x)⁻¹ := by
      rw [dirichletHeatKernel_symm hb m S t x z]
      exact dirichletHeatKernel_le_inv hb hm S ht z x
    rw [abs_le]
    constructor <;> linarith
  have hsum_le : |∑ z ∈ (hfin y).toFinset,
      b y z * (dirichletHeatKernel b m S t x y - dirichletHeatKernel b m S t x z)| ≤
      ∑ z ∈ (hfin y).toFinset, b y z * (2 * (m x)⁻¹) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z _ ↦ ?_)
    rw [abs_mul, abs_of_nonneg (hb.nonneg y z)]
    exact mul_le_mul_of_nonneg_left (hbound z) (hb.nonneg y z)
  refine (mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr (hm y).le)).trans_eq ?_
  rw [← Finset.sum_mul, normWeightedDegree_eq_sum_toFinset hfin, div_eq_mul_inv]
  ring

/-- Uniform Lipschitz continuity in time $t \ge 0$ for the canonical finite Dirichlet heat kernel
$p_t^S(x, y)$, with constant $2\,\deg_{b, m}(y)\,m(x)^{-1}$ independent of $S$. -/
theorem abs_dirichletHeatKernel_sub_le (hb : IsGraphWeight b) (hfin : IsLocallyFiniteWeight b)
    {m : X → ℝ} (hm : ∀ x, 0 < m x) (S : Finset X) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (x y : X) :
    |dirichletHeatKernel b m S t x y - dirichletHeatKernel b m S s x y| ≤
      2 * normWeightedDegree b m y * (m x)⁻¹ * |t - s| := by
  by_cases hy : y ∈ S
  · let f : ℝ → ℝ := fun r ↦ dirichletHeatKernel b m S r x y
    let C : ℝ := 2 * normWeightedDegree b m y * (m x)⁻¹
    wlog hst : s ≤ t generalizing s t
    · rw [abs_sub_comm (f t) (f s), abs_sub_comm t s]
      exact this ht hs (le_of_not_ge hst)
    rcases eq_or_lt_of_le hst with rfl | hlt
    · simp
    · have hcont : ContinuousOn f (Set.Icc s t) :=
        (continuousOn_dirichletHeatKernel hb hm S x y).mono (fun r hr ↦ hs.trans hr.1)
      have hderiv : ∀ r ∈ Set.Ioo s t,
          HasDerivAt f (-weightedFormalLaplacian b m (dirichletHeatKernel b m S r x) y) r :=
        fun r _ ↦ hasDerivAt_dirichletHeatKernel_weightedFormalLaplacian hb hm x hy r
      have hbound : ∀ r ∈ Set.Ioo s t,
          |-weightedFormalLaplacian b m (dirichletHeatKernel b m S r x) y| ≤ C := fun r hr ↦
        abs_deriv_dirichletHeatKernel_le hb hfin hm S (hs.trans hr.1.le)
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f
        (fun r ↦ -weightedFormalLaplacian b m (dirichletHeatKernel b m S r x) y) hlt hcont
        (fun r hr ↦ hderiv r hr)
      have hsub : f t - f s =
          (-weightedFormalLaplacian b m (dirichletHeatKernel b m S c x) y) * (t - s) := by
        rw [hslope]
        field_simp [sub_ne_zero.mpr hlt.ne']
      rw [show dirichletHeatKernel b m S t x y - dirichletHeatKernel b m S s x y =
          f t - f s by rfl, hsub, abs_mul]
      exact mul_le_mul_of_nonneg_right (hbound c hc) (abs_nonneg _)
  · rw [dirichletHeatKernel_of_notMem_right b m t x hy,
      dirichletHeatKernel_of_notMem_right b m s x hy, sub_self, abs_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
      (normWeightedDegree_nonneg hb (fun z ↦ (hm z).le) y)) (inv_nonneg.mpr (hm x).le))
      (abs_nonneg _)

end FiniteHeatKernelBounds

end WeightedGraph
