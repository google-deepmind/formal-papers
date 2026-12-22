module

public import PaperLib.AlgebraicTopology.FundamentalGroup.HypographComplement
public import PaperLib.Geometry.DiscreteConformal.EuclideanTriangle
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Degeneration Structure and Topology of Euclidean Discrete Conformal Triangles

This module analyzes the complement and boundary structure of the Euclidean single-triangle
admissible conformal factor space `{u : Fin 3 → ℝ | IsEuclidTriAdmissible ε η u}` under the weight
structure condition `EuclidTriStructCond`, establishing the sign trichotomy of edge weights,
pairwise disjointness of closed degeneration regions, real-analytic implicit threshold graphs,
nonemptiness, path-connectedness, and simple connectedness of the admissible domain, together with
the exact kernel and rank of the single-triangle angle Jacobian `euclidTriJacobian`.

## Main declarations

- `DiscreteConformal.euclidDegenCoeff`, `DiscreteConformal.euclidDegenIdx`,
  `DiscreteConformal.euclidDegenRegion`: degeneration coefficients
  $A_q = \eta_q^2 - \varepsilon_{q+1}\varepsilon_{q+2}$, active degeneration index set, and
  closed degeneration regions $V_q$.
- `DiscreteConformal.EuclidTriStructCond.sign_trichotomy`,
  `DiscreteConformal.EuclidTriStructCond.at_most_one_neg`: sign restrictions on negative edge
  weights under `EuclidTriStructCond`.
- `DiscreteConformal.euclidDegenRegion_nonempty_iff`,
  `DiscreteConformal.euclidDegenRegion_pairwise_disjoint`,
  `DiscreteConformal.compl_euclidTriAdmissible_eq_iUnion`: characterization of nonempty
  degeneration regions and decomposition of the non-admissible set as
  $\bigsqcup_{q \in \Lambda} V_q$.
- `DiscreteConformal.euclidDegenThreshold`,
  `DiscreteConformal.mem_euclidDegenRegion_iff_le_threshold`,
  `DiscreteConformal.contDiff_euclidDegenThreshold`,
  `DiscreteConformal.analyticOnNhd_euclidDegenThreshold`,
  `DiscreteConformal.mem_interior_euclidDegenRegion_iff`,
  `DiscreteConformal.mem_frontier_euclidDegenRegion_iff`: real-analytic threshold function
  $\varphi_q(u_{q+1}, u_{q+2})$ cutting out $V_q = \{u \mid u_q \le \varphi_q(u_{q+1}, u_{q+2})\}$.
- `DiscreteConformal.isEuclidTriAdmissible_nonempty`,
  `DiscreteConformal.isPathConnected_euclidTriAdmissible`,
  `DiscreteConformal.isSimplyConnected_euclidTriAdmissible`,
  `DiscreteConformal.simplyConnectedSpace_euclidTriAdmissible`: nonemptiness, path-connectedness,
  and simple connectedness of the Euclidean admissible domain.
- `DiscreteConformal.euclidTriJacobian_mulVec_eq_zero_iff`,
  `DiscreteConformal.euclidTriJacobian_ker_eq_span_const`,
  `DiscreteConformal.rank_euclidTriJacobian`: single-triangle Jacobian kernel $\mathbb{R}\mathbf{1}$
  and rank $2$.
-/

public section

namespace DiscreteConformal

open Set Filter
open scoped Topology ContDiff

/-! ### `Fin 3` Arithmetic Helpers -/

private lemma fin3_add_one_add_one (k : Fin 3) : k + 1 + 1 = k + 2 := by fin_cases k <;> rfl

private lemma fin3_add_one_add_two (k : Fin 3) : k + 1 + 2 = k := by fin_cases k <;> rfl

private lemma fin3_add_two_add_one (k : Fin 3) : k + 2 + 1 = k := by fin_cases k <;> rfl

private lemma fin3_add_two_add_two (k : Fin 3) : k + 2 + 2 = k + 1 := by fin_cases k <;> rfl

private lemma fin3_triple_eq {a b c : Fin 3} (h1 : b ≠ a) (h2 : c ≠ a) (h3 : b ≠ c) :
    (b = a + 1 ∧ c = a + 2) ∨ (b = a + 2 ∧ c = a + 1) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all

private lemma perm_fin3_pair (σ : Equiv.Perm (Fin 3)) (k : Fin 3) :
    (σ (k + 1) = σ k + 1 ∧ σ (k + 2) = σ k + 2) ∨
      (σ (k + 1) = σ k + 2 ∧ σ (k + 2) = σ k + 1) :=
  fin3_triple_eq
    (fun h ↦ by have := σ.injective h; fin_cases k <;> cases this)
    (fun h ↦ by have := σ.injective h; fin_cases k <;> cases this)
    (fun h ↦ by have := σ.injective h; fin_cases k <;> cases this)

private lemma update_comp_perm (u : Fin 3 → ℝ) (σ : Equiv.Perm (Fin 3)) (q : Fin 3) (s : ℝ) :
    Function.update (u ∘ σ) q s = Function.update u (σ q) s ∘ σ := by
  ext i
  by_cases hi : i = q
  · rw [hi]; simp
  · simp [Function.update_of_ne hi, Function.update_of_ne (fun h ↦ hi (σ.injective h))]

/-! ### Degeneration Coefficients, Regions, and Sign Trichotomy -/

/-- The degeneration coefficient $A_q = \eta_q^2 - \varepsilon_{q+1}\varepsilon_{q+2}$ associated
to vertex `q : Fin 3`. -/
def euclidDegenCoeff (ε η : Fin 3 → ℝ) (q : Fin 3) : ℝ :=
  η q ^ 2 - ε (q + 1) * ε (q + 2)

lemma euclidDegenCoeff_def (ε η : Fin 3 → ℝ) (q : Fin 3) :
    euclidDegenCoeff ε η q = η q ^ 2 - ε (q + 1) * ε (q + 2) := by rfl

/-- The finite set of vertex indices `q : Fin 3` for which the degeneration coefficient
`euclidDegenCoeff ε η q` is strictly positive. -/
noncomputable def euclidDegenIdx (ε η : Fin 3 → ℝ) : Finset (Fin 3) :=
  Finset.univ.filter (fun q ↦ 0 < euclidDegenCoeff ε η q)

lemma euclidDegenIdx_def (ε η : Fin 3 → ℝ) :
    euclidDegenIdx ε η = Finset.univ.filter (fun q ↦ 0 < euclidDegenCoeff ε η q) := by rfl

/-- The degeneration region $V_q = \{u \in \mathbb{R}^3 \mid l_{q+1}(u) + l_{q+2}(u) \le l_q(u)\}$
corresponding to vertex `q : Fin 3`. -/
def euclidDegenRegion (ε η : Fin 3 → ℝ) (q : Fin 3) : Set (Fin 3 → ℝ) :=
  {u | euclidEdgeLen ε η u (q + 1) + euclidEdgeLen ε η u (q + 2) ≤ euclidEdgeLen ε η u q}

lemma euclidDegenRegion_def (ε η : Fin 3 → ℝ) (q : Fin 3) :
    euclidDegenRegion ε η q =
      {u | euclidEdgeLen ε η u (q + 1) + euclidEdgeLen ε η u (q + 2) ≤
        euclidEdgeLen ε η u q} := by rfl

@[simp, grind =]
lemma mem_euclidDegenRegion_iff {ε η u : Fin 3 → ℝ} {q : Fin 3} :
    u ∈ euclidDegenRegion ε η q ↔
      euclidEdgeLen ε η u (q + 1) + euclidEdgeLen ε η u (q + 2) ≤ euclidEdgeLen ε η u q := by rfl

@[simp, grind =]
lemma mem_euclidDegenIdx_iff {ε η : Fin 3 → ℝ} {q : Fin 3} :
    q ∈ euclidDegenIdx ε η ↔ 0 < euclidDegenCoeff ε η q := by
  simp [euclidDegenIdx]

/-- Permutation equivariance of `euclidDegenCoeff`. -/
lemma euclidDegenCoeff_comp_perm (ε η : Fin 3 → ℝ) (σ : Equiv.Perm (Fin 3)) (q : Fin 3) :
    euclidDegenCoeff (ε ∘ σ) (η ∘ σ) q = euclidDegenCoeff ε η (σ q) := by
  simp only [euclidDegenCoeff, Function.comp_apply]
  rcases perm_fin3_pair σ q with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [rw [h1, h2]; rw [h1, h2, mul_comm]]

/-- Permutation equivariance of `euclidDegenRegion`. -/
lemma mem_euclidDegenRegion_comp_perm_iff (ε η u : Fin 3 → ℝ) (σ : Equiv.Perm (Fin 3))
    (q : Fin 3) :
    (u ∘ σ) ∈ euclidDegenRegion (ε ∘ σ) (η ∘ σ) q ↔ u ∈ euclidDegenRegion ε η (σ q) := by
  simp only [mem_euclidDegenRegion_iff, euclidEdgeLen_comp_perm]
  rcases perm_fin3_pair σ q with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [rw [h1, h2]; rw [h1, h2, add_comm]]

/-- Invariance of `euclidDegenRegion` under uniform conformal shifts $u \mapsto u + c\mathbf{1}$. -/
lemma mem_euclidDegenRegion_add_const_iff (ε η u : Fin 3 → ℝ) (c : ℝ) (q : Fin 3) :
    (fun i ↦ u i + c) ∈ euclidDegenRegion ε η q ↔ u ∈ euclidDegenRegion ε η q := by
  simp only [mem_euclidDegenRegion_iff, euclidEdgeLen_add_const, ← mul_add]
  exact mul_le_mul_iff_right₀ (Real.exp_pos c)

/-- Under `EuclidTriStructCond`, if `η k < 0`, then both adjacent vertex weights equal `1`,
`-1 < η k < 0`, and the other two edge weights are non-negative. -/
theorem EuclidTriStructCond.sign_trichotomy {ε η : Fin 3 → ℝ} (h : EuclidTriStructCond ε η)
    {k : Fin 3} (hk : η k < 0) :
    ε (k + 1) = 1 ∧ ε (k + 2) = 1 ∧ -1 < η k ∧ 0 ≤ η (k + 1) ∧ 0 ≤ η (k + 2) := by
  have he := h.2.1 k
  have hε1 : ε (k + 1) = 1 := by
    rcases h.1 (k + 1) with h10 | h11; · rw [h10, zero_mul, zero_add] at he; linarith
    · exact h11
  have hε2 : ε (k + 2) = 1 := by
    rcases h.1 (k + 2) with h20 | h21; · rw [h20, mul_zero, zero_add] at he; linarith
    · exact h21
  have hm1 : -1 < η k := by rw [hε1, hε2, mul_one] at he; linarith
  have hεk_of_neg : ∀ m : Fin 3, m ≠ k → η m < 0 → ε k = 1 := fun m hmk hm ↦ by
    rcases h.1 k with hk0 | hk1
    · exfalso; have hem := h.2.1 m
      rcases show m = k + 1 ∨ m = k + 2 by
          revert hmk; fin_cases k <;> fin_cases m <;> decide with rfl | rfl
      · rw [fin3_add_one_add_one, fin3_add_one_add_two, hk0, mul_zero, zero_add] at hem; linarith
      · rw [fin3_add_two_add_one, fin3_add_two_add_two, hk0, zero_mul, zero_add] at hem; linarith
    · exact hk1
  have hnn1 : 0 ≤ η (k + 1) := by
    by_contra! hlt
    have hεk := hεk_of_neg (k + 1) (by fin_cases k <;> decide) hlt
    have he1 := h.2.1 (k + 1)
    rw [fin3_add_one_add_one, fin3_add_one_add_two, hε2, hεk, mul_one] at he1
    have hf_k := h.2.2 k; have hf_k1 := h.2.2 (k + 1)
    rw [fin3_add_one_add_one, fin3_add_one_add_two, hε1, one_mul] at hf_k1
    rw [hεk, one_mul] at hf_k
    by_cases hk2 : 0 ≤ η (k + 2)
    · nlinarith
    · have he2 := h.2.1 (k + 2)
      rw [fin3_add_two_add_one, fin3_add_two_add_two, hεk, hε1, mul_one] at he2; nlinarith
  have hnn2 : 0 ≤ η (k + 2) := by
    by_contra! hlt
    have hεk := hεk_of_neg (k + 2) (by fin_cases k <;> decide) hlt
    have hf_k := h.2.2 k; rw [hεk, one_mul] at hf_k; nlinarith
  exact ⟨hε1, hε2, hm1, hnn1, hnn2⟩

/-- Under `EuclidTriStructCond`, at most one edge weight `η k` can be strictly negative. -/
theorem EuclidTriStructCond.at_most_one_neg {ε η : Fin 3 → ℝ} (h : EuclidTriStructCond ε η)
    {k₁ k₂ : Fin 3} (h1 : η k₁ < 0) (h2 : η k₂ < 0) : k₁ = k₂ := by
  by_contra hne
  have htri := h.sign_trichotomy h1
  rcases show k₂ = k₁ + 1 ∨ k₂ = k₁ + 2 by
      revert hne; fin_cases k₁ <;> fin_cases k₂ <;> decide with rfl | rfl <;>
    linarith [htri.2.2.2.1, htri.2.2.2.2]

private lemma eta_pos_of_degenCoeff_pos {ε η : Fin 3 → ℝ} (h : EuclidTriStructCond ε η)
    {q : Fin 3} (hq : 0 < euclidDegenCoeff ε η q) : 0 < η q := by
  by_contra! hle
  have htri := h.2.1 q
  have hcoeff : ε (q + 1) * ε (q + 2) < η q ^ 2 := by linarith [euclidDegenCoeff_def ε η q]
  rcases h.1 (q + 1) with h1 | h1 <;> rcases h.1 (q + 2) with h2 | h2 <;>
    rw [h1, h2] at htri hcoeff <;> nlinarith

private lemma edgeLen_lt_sum_of_degenCoeff_nonpos_zero {ε η : Fin 3 → ℝ}
    (h : EuclidTriStructCond ε η) (hq : euclidDegenCoeff ε η 0 ≤ 0) (u : Fin 3 → ℝ) :
    euclidEdgeLen ε η u 0 < euclidEdgeLen ε η u 1 + euclidEdgeLen ε η u 2 := by
  wlog h2nn : 0 ≤ η 2 generalizing ε η u
  · let σ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
    have hswap0 : σ 0 = 0 := Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
    have hlt := this (h.comp_perm σ) (by rwa [euclidDegenCoeff_comp_perm, hswap0]) (u ∘ σ)
      (by simpa [σ, show (2 : Fin 3) + 2 = 1 from rfl] using
            (h.sign_trichotomy (not_le.mp h2nn)).2.2.2.2)
    simpa [euclidEdgeLen_comp_perm, σ, hswap0, add_comm] using hlt
  have hcoeff : η 0 ^ 2 ≤ ε 1 * ε 2 := by
    rw [euclidDegenCoeff_def, show (0 : Fin 3) + 1 = 1 from rfl,
      show (0 : Fin 3) + 2 = 2 from rfl] at hq; linarith
  have he0 : 0 < ε 1 * ε 2 + η 0 := by simpa using h.2.1 0
  have hε1 : ε 1 = 1 := by
    rcases h.1 1 with h1 | h1; · rw [h1, zero_mul] at hcoeff he0; nlinarith
    · exact h1
  have hε2 : ε 2 = 1 := by
    rcases h.1 2 with h2 | h2; · rw [h2, mul_zero] at hcoeff he0; nlinarith
    · exact h2
  rw [hε1, hε2, mul_one] at hcoeff he0
  have hη0_le : η 0 ≤ 1 := by nlinarith
  have hr0 := Real.exp_pos (u 0); have hr1 := Real.exp_pos (u 1); have hr2 := Real.exp_pos (u 2)
  have hl0_le : euclidEdgeLen ε η u 0 ≤ Real.exp (u 1) + Real.exp (u 2) := by
    rw [euclidEdgeLen_def, ← Real.sqrt_sq (by positivity : 0 ≤ Real.exp (u 1) + Real.exp (u 2))]
    refine Real.sqrt_le_sqrt ?_
    rw [euclidEdgeLenSq_eq_exp, show (0 : Fin 3) + 1 = 1 from rfl,
      show (0 : Fin 3) + 2 = 2 from rfl, hε1, hε2, one_mul, one_mul]
    nlinarith [mul_pos hr1 hr2]
  by_cases h1neg : η 1 < 0
  · have htri := h.sign_trichotomy h1neg
    rw [show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl] at htri
    have hε0 : ε 0 = 1 := htri.2.1
    by_cases hη2 : η 2 ≤ 1
    · have hεeq : ε = fun _ ↦ 1 := by ext k; fin_cases k <;> simp [hε0, hε1, hε2]
      have hadm := isEuclidTriAdmissible_of_thurston (η := η) (fun k ↦ by
          fin_cases k
          · exact ⟨by change -1 < η 0; linarith, hη0_le⟩
          · exact ⟨htri.2.2.1, by change η 1 ≤ 1; linarith [htri.2.2.1]⟩
          · exact ⟨by change -1 < η 2; linarith, hη2⟩) (by rwa [← hεeq]) u
      simpa [← hεeq] using hadm.2 0
    · push Not at hη2
      have hl1_gt : Real.exp (u 2) - Real.exp (u 0) < euclidEdgeLen ε η u 1 := by
        by_cases hdiff : Real.exp (u 2) ≤ Real.exp (u 0)
        · linarith [h.edgeLen_pos u 1]
        · rw [euclidEdgeLen_def,
            ← Real.sqrt_sq (by linarith : 0 ≤ Real.exp (u 2) - Real.exp (u 0))]
          refine Real.sqrt_lt_sqrt (sq_nonneg _) ?_
          rw [euclidEdgeLenSq_eq_exp, show (1 : Fin 3) + 1 = 2 from rfl,
            show (1 : Fin 3) + 2 = 0 from rfl, hε2, hε0]
          nlinarith [mul_pos hr2 hr0, htri.2.2.1]
      have hl2_gt : Real.exp (u 0) + Real.exp (u 1) < euclidEdgeLen ε η u 2 := by
        rw [euclidEdgeLen_def, ← Real.sqrt_sq (by positivity : 0 ≤ Real.exp (u 0) + Real.exp (u 1))]
        refine Real.sqrt_lt_sqrt (sq_nonneg _) ?_
        rw [euclidEdgeLenSq_eq_exp, show (2 : Fin 3) + 1 = 0 from rfl,
          show (2 : Fin 3) + 2 = 1 from rfl, hε0, hε1]
        nlinarith [mul_pos hr0 hr1]
      linarith
  · push Not at h1neg
    have hl1_gt : Real.exp (u 2) < euclidEdgeLen ε η u 1 := by
      rw [euclidEdgeLen_def, ← Real.sqrt_sq hr2.le]
      refine Real.sqrt_lt_sqrt (sq_nonneg _) ?_
      rw [euclidEdgeLenSq_eq_exp, show (1 : Fin 3) + 1 = 2 from rfl,
        show (1 : Fin 3) + 2 = 0 from rfl, hε2, one_mul]
      rcases h.1 0 with h0z | h0z
      · have he1 := h.2.1 1
        rw [show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
          h0z, mul_zero, zero_add] at he1
        rw [h0z]; nlinarith [mul_pos hr2 hr0]
      · rw [h0z]; nlinarith [mul_pos hr2 hr0, sq_pos_of_pos hr0]
    have hl2_gt : Real.exp (u 1) < euclidEdgeLen ε η u 2 := by
      rw [euclidEdgeLen_def, ← Real.sqrt_sq hr1.le]
      refine Real.sqrt_lt_sqrt (sq_nonneg _) ?_
      rw [euclidEdgeLenSq_eq_exp, show (2 : Fin 3) + 1 = 0 from rfl,
        show (2 : Fin 3) + 2 = 1 from rfl, hε1, one_mul]
      rcases h.1 0 with h0z | h0z
      · have he2 := h.2.1 2
        rw [show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl,
          h0z, zero_mul, zero_add] at he2
        rw [h0z]; nlinarith [mul_pos hr0 hr1]
      · rw [h0z]; nlinarith [mul_pos hr0 hr1, sq_pos_of_pos hr0]
    linarith

/-- If `euclidDegenCoeff ε η q ≤ 0` under `EuclidTriStructCond`, then `euclidDegenRegion ε η q`
is empty. -/
theorem euclidDegenRegion_eq_empty_of_nonpos {ε η : Fin 3 → ℝ} (h : EuclidTriStructCond ε η)
    {q : Fin 3} (hq : euclidDegenCoeff ε η q ≤ 0) :
    euclidDegenRegion ε η q = ∅ := by
  ext u
  simp only [mem_euclidDegenRegion_iff, Set.mem_empty_iff_false, iff_false, not_le]
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 q
  have hlt := edgeLen_lt_sum_of_degenCoeff_nonpos_zero (h.comp_perm σ)
    (by rwa [euclidDegenCoeff_comp_perm, Equiv.swap_apply_left]) (u ∘ σ)
  simp only [euclidEdgeLen_comp_perm] at hlt
  rcases perm_fin3_pair σ 0 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp only [zero_add] at h1 h2
  · rwa [Equiv.swap_apply_left, h1, h2] at hlt
  · rw [Equiv.swap_apply_left, h1, h2, add_comm] at hlt; exact hlt

/-- Distinct degeneration regions `euclidDegenRegion ε η q₁` and `euclidDegenRegion ε η q₂`
(`q₁ ≠ q₂`) are disjoint under `EuclidTriStructCond`. -/
theorem euclidDegenRegion_pairwise_disjoint {ε η : Fin 3 → ℝ} (h : EuclidTriStructCond ε η)
    {q₁ q₂ : Fin 3} (hne : q₁ ≠ q₂) :
    Disjoint (euclidDegenRegion ε η q₁) (euclidDegenRegion ε η q₂) := by
  rw [Set.disjoint_left]
  intro u hu1 hu2
  rw [mem_euclidDegenRegion_iff] at hu1 hu2
  rcases show q₂ = q₁ + 1 ∨ q₂ = q₁ + 2 by
      revert hne; fin_cases q₁ <;> fin_cases q₂ <;> decide with rfl | rfl
  · rw [fin3_add_one_add_one, fin3_add_one_add_two] at hu2; linarith [h.edgeLen_pos u (q₁ + 2)]
  · rw [fin3_add_two_add_one, fin3_add_two_add_two] at hu2; linarith [h.edgeLen_pos u (q₁ + 1)]

private lemma continuous_euclidEdgeLenSq (ε η : Fin 3 → ℝ) (k : Fin 3) :
    Continuous (fun u : Fin 3 → ℝ ↦ euclidEdgeLenSq ε η u k) := by
  simp_rw [euclidEdgeLenSq_def]; fun_prop

private lemma continuous_euclidEdgeLen (ε η : Fin 3 → ℝ) (k : Fin 3) :
    Continuous (fun u : Fin 3 → ℝ ↦ euclidEdgeLen ε η u k) := by
  simp_rw [euclidEdgeLen_def]; exact (continuous_euclidEdgeLenSq ε η k).sqrt

/-- Each degeneration region `euclidDegenRegion ε η q` is closed in `Fin 3 → ℝ`. -/
theorem isClosed_euclidDegenRegion (ε η : Fin 3 → ℝ) (q : Fin 3) :
    IsClosed (euclidDegenRegion ε η q) :=
  isClosed_le ((continuous_euclidEdgeLen ε η (q + 1)).add (continuous_euclidEdgeLen ε η (q + 2)))
    (continuous_euclidEdgeLen ε η q)

/-- Under `EuclidTriStructCond`, the complement of the admissible domain is the union of the
degeneration regions indexed by `euclidDegenIdx ε η`. -/
theorem compl_euclidTriAdmissible_eq_iUnion {ε η : Fin 3 → ℝ} (h : EuclidTriStructCond ε η) :
    {u : Fin 3 → ℝ | IsEuclidTriAdmissible ε η u}ᶜ =
      ⋃ q ∈ euclidDegenIdx ε η, euclidDegenRegion ε η q := by
  ext u
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, isEuclidTriAdmissible_iff,
    not_and, not_forall, not_lt, Set.mem_iUnion, mem_euclidDegenIdx_iff, mem_euclidDegenRegion_iff]
  refine ⟨fun hu ↦ ?_, fun ⟨q, _, hq⟩ _ ↦ ⟨q, hq⟩⟩
  obtain ⟨q, hq⟩ := hu (h.edgeLenSq_pos u)
  exact ⟨q, not_le.mp fun hle ↦
    Set.eq_empty_iff_forall_notMem.mp (euclidDegenRegion_eq_empty_of_nonpos h hle) u hq, hq⟩

/-! ### Boundary Graph, Strict Monotonicity, and Smooth Threshold Function -/

private def triAssign (q : Fin 3) (t a b : ℝ) : Fin 3 → ℝ
  | i => if i = q then t else if i = q + 1 then a else b

@[simp]
private lemma triAssign_self (q : Fin 3) (t a b : ℝ) : triAssign q t a b q = t := by
  simp [triAssign]

@[simp]
private lemma triAssign_next (q : Fin 3) (t a b : ℝ) : triAssign q t a b (q + 1) = a := by
  simp [triAssign, show q + 1 ≠ q by fin_cases q <;> decide]

@[simp]
private lemma triAssign_prev (q : Fin 3) (t a b : ℝ) : triAssign q t a b (q + 2) = b := by
  simp [triAssign, show q + 2 ≠ q by fin_cases q <;> decide,
    show q + 2 ≠ q + 1 by fin_cases q <;> decide]

private lemma triAssign_eq_update (u : Fin 3 → ℝ) (q : Fin 3) (t : ℝ) :
    Function.update u q t = triAssign q t (u (q + 1)) (u (q + 2)) := by
  ext i
  rcases show i = q ∨ i = q + 1 ∨ i = q + 2 by
      fin_cases q <;> fin_cases i <;> decide with rfl | rfl | rfl
  · simp
  · simp [show q + 1 ≠ q by fin_cases q <;> decide]
  · simp [show q + 2 ≠ q by fin_cases q <;> decide]

private lemma update_ite_eq_triAssign (q : Fin 3) (t a b : ℝ) :
    Function.update (fun i ↦ if i = q + 1 then a else b) q t = triAssign q t a b := by
  ext i; by_cases hi : i = q <;> [rw [hi]; skip] <;> simp [triAssign, hi]

private lemma contDiff_triAssign (q : Fin 3) :
    ContDiff ℝ ⊤ (fun p : (ℝ × ℝ) × ℝ ↦ triAssign q p.2 p.1.1 p.1.2) := by
  rw [contDiff_pi]; intro i
  by_cases hiq : i = q
  · rw [hiq]; simpa [triAssign] using contDiff_snd
  · by_cases hiq1 : i = q + 1
    · rw [hiq1, show (fun p : (ℝ × ℝ) × ℝ ↦ triAssign q p.2 p.1.1 p.1.2 (q + 1)) =
        fun p ↦ p.1.1 by ext p; simp]; fun_prop
    · rw [show (fun p : (ℝ × ℝ) × ℝ ↦ triAssign q p.2 p.1.1 p.1.2 i) =
        fun p ↦ p.1.2 by ext p; simp [triAssign, hiq, hiq1]]; fun_prop

/-- Explicit derivative of the adjacent edge-length sum $s \mapsto l_{q+1} + l_{q+2}$ with respect
to `u q` under `EuclidTriStructCond`. -/
lemma hasDerivAt_sum_euclidEdgeLen_update {ε η : Fin 3 → ℝ} (h : EuclidTriStructCond ε η)
    (u : Fin 3 → ℝ) (q : Fin 3) (t : ℝ) :
    HasDerivAt (fun s ↦ euclidEdgeLen ε η (Function.update u q s) (q + 1) +
        euclidEdgeLen ε η (Function.update u q s) (q + 2))
      (Real.exp t *
        ((ε q * Real.exp t + η (q + 1) * Real.exp (u (q + 2))) /
            euclidEdgeLen ε η (Function.update u q t) (q + 1) +
          (ε q * Real.exp t + η (q + 2) * Real.exp (u (q + 1))) /
            euclidEdgeLen ε η (Function.update u q t) (q + 2))) t := by
  have hne2 : q + 2 ≠ q := by fin_cases q <;> decide
  have hne1 : q + 1 ≠ q := by fin_cases q <;> decide
  have h2e : HasDerivAt (fun s : ℝ ↦ Real.exp (2 * s)) (2 * Real.exp (2 * t)) t := by
    simpa [mul_comm] using ((hasDerivAt_id t).const_mul 2).exp
  have h2t : Real.exp (2 * t) = Real.exp t * Real.exp t := by rw [two_mul, Real.exp_add]
  have h1sq : HasDerivAt (fun s ↦ euclidEdgeLenSq ε η (Function.update u q s) (q + 1))
      (2 * Real.exp t * (ε q * Real.exp t + η (q + 1) * Real.exp (u (q + 2)))) t := by
    have heq : (fun s ↦ euclidEdgeLenSq ε η (Function.update u q s) (q + 1)) =
        fun s ↦ ε (q + 2) * Real.exp (2 * u (q + 2)) + ε q * Real.exp (2 * s) +
          2 * η (q + 1) * Real.exp (u (q + 2) + s) := by
      ext s; rw [euclidEdgeLenSq_def, fin3_add_one_add_one, fin3_add_one_add_two,
        Function.update_self, Function.update_of_ne hne2]
    rw [heq]
    refine (((hasDerivAt_const t _).add (h2e.const_mul (ε q))).add
      ((((hasDerivAt_id t).const_add (u (q + 2))).exp).const_mul
        (2 * η (q + 1)))).congr_deriv ?_
    dsimp only [id_eq]; rw [h2t, Real.exp_add]; ring
  have h2sq : HasDerivAt (fun s ↦ euclidEdgeLenSq ε η (Function.update u q s) (q + 2))
      (2 * Real.exp t * (ε q * Real.exp t + η (q + 2) * Real.exp (u (q + 1)))) t := by
    have heq : (fun s ↦ euclidEdgeLenSq ε η (Function.update u q s) (q + 2)) =
        fun s ↦ ε q * Real.exp (2 * s) + ε (q + 1) * Real.exp (2 * u (q + 1)) +
          2 * η (q + 2) * Real.exp (s + u (q + 1)) := by
      ext s; rw [euclidEdgeLenSq_def, fin3_add_two_add_one, fin3_add_two_add_two,
        Function.update_self, Function.update_of_ne hne1]
    rw [heq]
    refine (((h2e.const_mul (ε q)).add (hasDerivAt_const t _)).add
      ((((hasDerivAt_id t).add_const (u (q + 1))).exp).const_mul
        (2 * η (q + 2)))).congr_deriv ?_
    dsimp only [id_eq]; rw [h2t, Real.exp_add]; ring
  simp_rw [euclidEdgeLen_def]
  refine ((h1sq.sqrt (h.edgeLenSq_pos _ (q + 1)).ne').add
    (h2sq.sqrt (h.edgeLenSq_pos _ (q + 2)).ne')).congr_deriv ?_
  have hl1 := (h.edgeLen_pos (Function.update u q t) (q + 1)).ne'
  have hl2 := (h.edgeLen_pos (Function.update u q t) (q + 2)).ne'
  rw [euclidEdgeLen_def] at hl1 hl2; field_simp

private lemma sum_edgeLen_deriv_pos_aux {ε₁ ε₂ η₀ η₁ η₂ r₀ r₁ r₂ : ℝ}
    (hε₁ : ε₁ = 0 ∨ ε₁ = 1) (hε₂ : ε₂ = 0 ∨ ε₂ = 1) (h1pos : 0 < ε₂ * 1 + η₁)
    (hf2 : 0 ≤ ε₂ * η₂ + η₀ * η₁) (hA : 0 < η₀ ^ 2 - ε₁ * ε₂)
    (hη₁ : η₁ < 0) (hη₂ : 0 ≤ η₂) (hη₀ : 0 ≤ η₀)
    (hr₀ : 0 < r₀) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    let s₁ := ε₂ * r₂ ^ 2 + r₀ ^ 2 + 2 * η₁ * r₂ * r₀
    let s₂ := r₀ ^ 2 + ε₁ * r₁ ^ 2 + 2 * η₂ * r₀ * r₁
    0 < (r₀ + η₁ * r₂) / Real.sqrt s₁ + (r₀ + η₂ * r₁) / Real.sqrt s₂ := by
  intro s₁ s₂
  have hε₂_1 : ε₂ = 1 := by
    rcases hε₂ with h2 | h2; · rw [h2, zero_mul, zero_add] at h1pos; linarith
    · exact h2
  subst hε₂_1
  have hs₁_pos : 0 < s₁ := by dsimp [s₁]; nlinarith [mul_pos hr₂ hr₀, sq_nonneg (r₂ - r₀)]
  have hs₂_pos : 0 < s₂ := by
    dsimp [s₂]; rcases hε₁ with h1 | h1 <;> [rw [h1]; rw [h1]] <;> positivity
  have hl₁_pos := Real.sqrt_pos.mpr hs₁_pos; have hl₂_pos := Real.sqrt_pos.mpr hs₂_pos
  by_cases hnum1 : 0 ≤ r₀ + η₁ * r₂
  · positivity
  · push Not at hnum1
    have hnum2 : 0 < r₀ + η₂ * r₁ := by positivity
    have hlt1 : η₁ ^ 2 < 1 := by nlinarith
    have hbound1 : (r₀ + η₁ * r₂) ^ 2 < η₁ ^ 2 * s₁ := by
      have hid : η₁ ^ 2 * s₁ - (r₀ + η₁ * r₂) ^ 2 =
          (1 - η₁ ^ 2) * r₀ * (-(r₀ + η₁ * r₂) - η₁ * r₂) := by dsimp [s₁]; ring
      have : 0 < -(r₀ + η₁ * r₂) - η₁ * r₂ := by linarith
      have : 0 < 1 - η₁ ^ 2 := by linarith
      linarith [show 0 < (1 - η₁ ^ 2) * r₀ * (-(r₀ + η₁ * r₂) - η₁ * r₂) by positivity]
    have hbound2 : η₁ ^ 2 * s₂ < (r₀ + η₂ * r₁) ^ 2 := by
      rcases hε₁ with rfl | rfl
      · have h1 : s₂ ≤ (r₀ + η₂ * r₁) ^ 2 := by dsimp [s₂]; linarith [sq_nonneg (η₂ * r₁)]
        linarith [mul_lt_mul_of_pos_right hlt1 hs₂_pos]
      · have hη₀_gt : 1 < η₀ := by nlinarith
        have hη₂_gt : -η₁ < η₂ := by
          rw [one_mul] at hf2
          linarith [mul_lt_mul_of_pos_left hη₀_gt (by linarith : 0 < -η₁)]
        by_cases hη₂_ge : 1 ≤ η₂
        · have hid : (r₀ + η₂ * r₁) ^ 2 - s₂ = (η₂ ^ 2 - 1) * r₁ ^ 2 := by dsimp [s₂]; ring
          have : 0 ≤ (η₂ ^ 2 - 1) * r₁ ^ 2 := mul_nonneg (by nlinarith) (sq_nonneg r₁)
          linarith [mul_lt_mul_of_pos_right hlt1 hs₂_pos]
        · have hid : (r₀ + η₂ * r₁) ^ 2 - η₂ ^ 2 * s₂ =
              (1 - η₂ ^ 2) * r₀ * (r₀ + 2 * η₂ * r₁) := by dsimp [s₂]; ring
          have : 0 < 1 - η₂ ^ 2 := by nlinarith
          have : 0 < (1 - η₂ ^ 2) * r₀ * (r₀ + 2 * η₂ * r₁) := by positivity
          linarith [mul_lt_mul_of_pos_right (by nlinarith : η₁ ^ 2 < η₂ ^ 2) hs₂_pos]
    have hratio1 : -(r₀ + η₁ * r₂) / Real.sqrt s₁ < -η₁ := by
      rw [div_lt_iff₀ hl₁_pos, ← Real.sqrt_sq (mul_nonneg (by linarith) hl₁_pos.le),
        ← Real.sqrt_sq (by linarith : 0 ≤ -(r₀ + η₁ * r₂))]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) (by rw [mul_pow, Real.sq_sqrt hs₁_pos.le]; linarith)
    have hratio2 : -η₁ < (r₀ + η₂ * r₁) / Real.sqrt s₂ := by
      rw [lt_div_iff₀ hl₂_pos, ← Real.sqrt_sq (mul_nonneg (by linarith) hl₂_pos.le),
        ← Real.sqrt_sq hnum2.le]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) (by rw [mul_pow, Real.sq_sqrt hs₂_pos.le]; linarith)
    rw [neg_div] at hratio1; linarith

private lemma sum_edgeLen_deriv_pos_zero {ε η : Fin 3 → ℝ} (h : EuclidTriStructCond ε η)
    (hq : 0 < euclidDegenCoeff ε η 0) (u : Fin 3 → ℝ) (t : ℝ) :
    0 < deriv (fun s ↦ euclidEdgeLen ε η (Function.update u 0 s) 1 +
        euclidEdgeLen ε η (Function.update u 0 s) 2) t := by
  wlog h2nn : 0 ≤ η 2 generalizing ε η u
  · let σ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
    have hswap0 : σ 0 = 0 := Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
    have heq : (fun s ↦ euclidEdgeLen ε η (Function.update u 0 s) 1 +
          euclidEdgeLen ε η (Function.update u 0 s) 2) =
        fun s ↦ euclidEdgeLen (ε ∘ σ) (η ∘ σ) (Function.update (u ∘ σ) 0 s) 1 +
          euclidEdgeLen (ε ∘ σ) (η ∘ σ) (Function.update (u ∘ σ) 0 s) 2 := by
      ext s; rw [update_comp_perm, hswap0, euclidEdgeLen_comp_perm, euclidEdgeLen_comp_perm,
        Equiv.swap_apply_left, Equiv.swap_apply_right, add_comm]
    rw [heq]
    exact this (h.comp_perm σ) (by rwa [euclidDegenCoeff_comp_perm, hswap0]) (u ∘ σ)
      (by simpa [Function.comp_apply, σ, show (2 : Fin 3) + 2 = 1 from rfl] using
        (h.sign_trichotomy (not_le.mp h2nn)).2.2.2.2)
  have hd := hasDerivAt_sum_euclidEdgeLen_update h u 0 t
  rw [show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl] at hd
  rw [hd.deriv]
  set u' := Function.update u 0 t
  have hr₀ := Real.exp_pos t
  have hu'0 : u' 0 = t := Function.update_self 0 t u
  have hu'1 : u' 1 = u 1 := Function.update_of_ne (by decide) _ _
  have hu'2 : u' 2 = u 2 := Function.update_of_ne (by decide) _ _
  have hl₁_def : euclidEdgeLen ε η u' 1 = Real.sqrt (ε 2 * Real.exp (u 2) ^ 2 +
      ε 0 * Real.exp t ^ 2 + 2 * η 1 * Real.exp (u 2) * Real.exp t) := by
    rw [euclidEdgeLen_def, euclidEdgeLenSq_eq_exp,
      show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl, hu'2, hu'0]
  have hl₂_def : euclidEdgeLen ε η u' 2 = Real.sqrt (ε 0 * Real.exp t ^ 2 +
      ε 1 * Real.exp (u 1) ^ 2 + 2 * η 2 * Real.exp t * Real.exp (u 1)) := by
    rw [euclidEdgeLen_def, euclidEdgeLenSq_eq_exp,
      show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl, hu'1, hu'0]
  rw [hl₁_def, hl₂_def]
  refine mul_pos hr₀ ?_
  by_cases hneg1 : η 1 < 0
  · have htri := h.sign_trichotomy hneg1
    rw [show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl] at htri
    rw [htri.2.1, one_mul]
    have h1pos : 0 < ε 2 * 1 + η 1 := by
      have := h.2.1 1
      rwa [show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl, htri.2.1] at this
    have hf2 : 0 ≤ ε 2 * η 2 + η 0 * η 1 := by
      have := h.2.2 2
      rwa [show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl] at this
    simpa [one_mul] using sum_edgeLen_deriv_pos_aux (h.1 1) (h.1 2) h1pos hf2
      (by simpa [euclidDegenCoeff_def] using hq) hneg1 htri.2.2.2.1 htri.2.2.2.2
      hr₀ (Real.exp_pos _) (Real.exp_pos _)
  · push Not at hneg1
    have hp1 : 0 < ε 0 * Real.exp t + η 1 * Real.exp (u 2) := by
      rcases h.1 0 with h0 | h0
      · have he1 := h.2.1 1
        rw [show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
          h0, mul_zero, zero_add] at he1
        rw [h0, zero_mul, zero_add]; exact mul_pos he1 (Real.exp_pos _)
      · rw [h0, one_mul]; positivity
    have hp2 : 0 < ε 0 * Real.exp t + η 2 * Real.exp (u 1) := by
      rcases h.1 0 with h0 | h0
      · have he2 := h.2.1 2
        rw [show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl,
          h0, zero_mul, zero_add] at he2
        rw [h0, zero_mul, zero_add]; exact mul_pos he2 (Real.exp_pos _)
      · rw [h0, one_mul]; positivity
    have hs1_pos : 0 < Real.sqrt (ε 2 * Real.exp (u 2) ^ 2 + ε 0 * Real.exp t ^ 2 +
        2 * η 1 * Real.exp (u 2) * Real.exp t) := hl₁_def ▸ h.edgeLen_pos _ 1
    have hs2_pos : 0 < Real.sqrt (ε 0 * Real.exp t ^ 2 + ε 1 * Real.exp (u 1) ^ 2 +
        2 * η 2 * Real.exp t * Real.exp (u 1)) := hl₂_def ▸ h.edgeLen_pos _ 2
    positivity

/-- When `0 < euclidDegenCoeff ε η q` under `EuclidTriStructCond`, the derivative of
$s \mapsto l_{q+1} + l_{q+2}$ with respect to `u q` is strictly positive everywhere. -/
lemma deriv_sum_euclidEdgeLen_update_pos {ε η : Fin 3 → ℝ} (h : EuclidTriStructCond ε η)
    {q : Fin 3} (hq : 0 < euclidDegenCoeff ε η q) (u : Fin 3 → ℝ) (t : ℝ) :
    0 < deriv (fun s ↦ euclidEdgeLen ε η (Function.update u q s) (q + 1) +
        euclidEdgeLen ε η (Function.update u q s) (q + 2)) t := by
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 q
  have heq : (fun s ↦ euclidEdgeLen ε η (Function.update u q s) (q + 1) +
        euclidEdgeLen ε η (Function.update u q s) (q + 2)) =
      (fun s ↦ euclidEdgeLen (ε ∘ σ) (η ∘ σ) (Function.update (u ∘ σ) 0 s) 1 +
        euclidEdgeLen (ε ∘ σ) (η ∘ σ) (Function.update (u ∘ σ) 0 s) 2) := by
    ext s
    rw [update_comp_perm, Equiv.swap_apply_left, euclidEdgeLen_comp_perm, euclidEdgeLen_comp_perm]
    rcases perm_fin3_pair σ 0 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      simp only [zero_add, Equiv.swap_apply_left, σ] at h1 h2
    · rw [h1, h2]
    · rw [h1, h2, add_comm]
  rw [heq]
  exact sum_edgeLen_deriv_pos_zero (h.comp_perm σ)
    (by rwa [euclidDegenCoeff_comp_perm, Equiv.swap_apply_left]) (u ∘ σ) t

private lemma continuous_update_coord (u : Fin 3 → ℝ) (q : Fin 3) :
    Continuous (Function.update u q : ℝ → Fin 3 → ℝ) :=
  continuous_pi fun i ↦ by
    by_cases hi : i = q
    · rw [hi]; exact continuous_id.congr fun t ↦ (Function.update_self q t u).symm
    · exact continuous_const.congr fun t ↦ (Function.update_of_ne hi t u).symm

/-- When `0 < euclidDegenCoeff ε η q` under `EuclidTriStructCond`, varying `u q` strictly
increases the sum of the two adjacent edge lengths `l_{q+1} + l_{q+2}`. -/
theorem strictMono_sum_edgeLen_update {ε η : Fin 3 → ℝ} (h : EuclidTriStructCond ε η)
    {q : Fin 3} (hq : 0 < euclidDegenCoeff ε η q) (u : Fin 3 → ℝ) :
    StrictMono (fun t ↦ euclidEdgeLen ε η (Function.update u q t) (q + 1) +
      euclidEdgeLen ε η (Function.update u q t) (q + 2)) := by
  have hcont : Continuous (fun t ↦ euclidEdgeLen ε η (Function.update u q t) (q + 1) +
      euclidEdgeLen ε η (Function.update u q t) (q + 2)) :=
    ((continuous_euclidEdgeLen ε η (q + 1)).comp (continuous_update_coord u q)).add
      ((continuous_euclidEdgeLen ε η (q + 2)).comp (continuous_update_coord u q))
  simpa [strictMonoOn_univ] using strictMonoOn_of_deriv_pos convex_univ hcont.continuousOn
    fun t _ ↦ deriv_sum_euclidEdgeLen_update_pos h hq u t

private noncomputable def degenGap (ε η : Fin 3 → ℝ) (q : Fin 3) (p : ℝ × ℝ) (t : ℝ) : ℝ :=
  euclidEdgeLen ε η (triAssign q t p.1 p.2) (q + 1) +
    euclidEdgeLen ε η (triAssign q t p.1 p.2) (q + 2) -
    euclidEdgeLen ε η (triAssign q t p.1 p.2) q

private lemma degenGap_eq_update (ε η : Fin 3 → ℝ) (q : Fin 3) (u : Fin 3 → ℝ) (t : ℝ) :
    degenGap ε η q (u (q + 1), u (q + 2)) t =
      euclidEdgeLen ε η (Function.update u q t) (q + 1) +
        euclidEdgeLen ε η (Function.update u q t) (q + 2) -
        euclidEdgeLen ε η (Function.update u q t) q := by
  simp only [degenGap, triAssign_eq_update]

private lemma edgeLen_q_triAssign_const (ε η : Fin 3 → ℝ) (q : Fin 3) (a b t : ℝ) :
    euclidEdgeLen ε η (triAssign q t a b) q =
      Real.sqrt (ε (q + 1) * Real.exp (2 * a) + ε (q + 2) * Real.exp (2 * b) +
        2 * η q * Real.exp (a + b)) := by
  rw [euclidEdgeLen_def, euclidEdgeLenSq_def, triAssign_next, triAssign_prev]

private lemma strictMono_degenGap {ε η : Fin 3 → ℝ} (h : EuclidTriStructCond ε η)
    {q : Fin 3} (hq : 0 < euclidDegenCoeff ε η q) (p : ℝ × ℝ) :
    StrictMono (degenGap ε η q p) := by
  have heq : degenGap ε η q p = fun t ↦
      (euclidEdgeLen ε η (Function.update (triAssign q 0 p.1 p.2) q t) (q + 1) +
        euclidEdgeLen ε η (Function.update (triAssign q 0 p.1 p.2) q t) (q + 2)) -
      Real.sqrt (ε (q + 1) * Real.exp (2 * p.1) + ε (q + 2) * Real.exp (2 * p.2) +
        2 * η q * Real.exp (p.1 + p.2)) := by
    ext t; rw [degenGap, ← edgeLen_q_triAssign_const ε η q p.1 p.2 t,
      triAssign_eq_update (triAssign q 0 p.1 p.2) q t, triAssign_next, triAssign_prev]
  rw [heq]
  exact fun a b hab ↦ sub_lt_sub_right (strictMono_sum_edgeLen_update h hq _ hab) _

private lemma tendsto_degenGap_atBot {ε η : Fin 3 → ℝ} (h : EuclidTriStructCond ε η)
    {q : Fin 3} (hq : 0 < euclidDegenCoeff ε η q) (p : ℝ × ℝ) :
    ∃ L < 0, Tendsto (degenGap ε η q p) atBot (𝓝 L) := by
  have hηq : 0 < η q := eta_pos_of_degenCoeff_pos h hq
  have hnn1 : 0 ≤ ε (q + 1) := by rcases h.1 (q + 1) with h1 | h1 <;> linarith
  have hnn2 : 0 ≤ ε (q + 2) := by rcases h.1 (q + 2) with h2 | h2 <;> linarith
  set r1 := Real.exp p.1; set r2 := Real.exp p.2
  have hr1 : 0 < r1 := Real.exp_pos p.1; have hr2 : 0 < r2 := Real.exp_pos p.2
  set L1 := Real.sqrt (ε (q + 2)) * r2 + Real.sqrt (ε (q + 1)) * r1
  set L2 := Real.sqrt (ε (q + 1) * Real.exp (2 * p.1) + ε (q + 2) * Real.exp (2 * p.2) +
    2 * η q * Real.exp (p.1 + p.2))
  have hlt : L1 < L2 := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ L1)]
    refine Real.sqrt_lt_sqrt (sq_nonneg _) ?_
    have h2a : Real.exp (2 * p.1) = r1 ^ 2 := by rw [two_mul, Real.exp_add, sq]
    have h2b : Real.exp (2 * p.2) = r2 ^ 2 := by rw [two_mul, Real.exp_add, sq]
    rw [h2a, h2b, Real.exp_add]
    have hsq1 := Real.sq_sqrt hnn1; have hsq2 := Real.sq_sqrt hnn2
    have hmul : Real.sqrt (ε (q + 1)) * Real.sqrt (ε (q + 2)) < η q := by
      rw [← Real.sqrt_mul hnn1]
      exact (Real.sqrt_lt' hηq).mpr (by linarith [euclidDegenCoeff_def ε η q])
    nlinarith [mul_pos hr1 hr2]
  refine ⟨L1 - L2, sub_neg.mpr hlt, ?_⟩
  have hz2 : Tendsto (fun t : ℝ ↦ Real.exp (2 * t)) atBot (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot (by positivity))
  have h1 : Tendsto (fun t ↦ euclidEdgeLen ε η (triAssign q t p.1 p.2) (q + 1))
      atBot (𝓝 (Real.sqrt (ε (q + 2)) * r2)) := by
    rw [show Real.sqrt (ε (q + 2)) * r2 = Real.sqrt (ε (q + 2) * Real.exp (2 * p.2)) by
      rw [Real.sqrt_mul hnn2, show Real.exp (2 * p.2) = r2 ^ 2 by rw [two_mul, Real.exp_add, sq],
        Real.sqrt_sq hr2.le]]
    simp only [euclidEdgeLen_def]; refine Real.continuous_sqrt.continuousAt.tendsto.comp ?_
    simp_rw [euclidEdgeLenSq_def, fin3_add_one_add_one, fin3_add_one_add_two,
      triAssign_prev, triAssign_self]
    simpa using (tendsto_const_nhds.add (tendsto_const_nhds.mul hz2)).add
      (tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp
        (tendsto_atBot_add_const_left _ p.2 tendsto_id)))
  have h2 : Tendsto (fun t ↦ euclidEdgeLen ε η (triAssign q t p.1 p.2) (q + 2))
      atBot (𝓝 (Real.sqrt (ε (q + 1)) * r1)) := by
    rw [show Real.sqrt (ε (q + 1)) * r1 = Real.sqrt (ε (q + 1) * Real.exp (2 * p.1)) by
      rw [Real.sqrt_mul hnn1, show Real.exp (2 * p.1) = r1 ^ 2 by rw [two_mul, Real.exp_add, sq],
        Real.sqrt_sq hr1.le]]
    simp only [euclidEdgeLen_def]; refine Real.continuous_sqrt.continuousAt.tendsto.comp ?_
    simp_rw [euclidEdgeLenSq_def, fin3_add_two_add_one, fin3_add_two_add_two,
      triAssign_self, triAssign_next]
    simpa using ((tendsto_const_nhds.mul hz2).add tendsto_const_nhds).add
      (tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp
        (tendsto_atBot_add_const_right _ p.1 tendsto_id)))
  exact ((h1.add h2).sub (tendsto_const_nhds (x := L2))).congr fun x ↦ by
    simp [degenGap, edgeLen_q_triAssign_const, L2]

/-- If `0 < euclidDegenCoeff ε η q` under `EuclidTriStructCond`, then `euclidDegenRegion ε η q`
is nonempty. -/
theorem euclidDegenRegion_nonempty_of_pos {ε η : Fin 3 → ℝ} (h : EuclidTriStructCond ε η)
    {q : Fin 3} (hq : 0 < euclidDegenCoeff ε η q) :
    (euclidDegenRegion ε η q).Nonempty := by
  obtain ⟨L, hL, htend⟩ := tendsto_degenGap_atBot h hq (0, 0)
  obtain ⟨t, ht⟩ := (htend.eventually_lt_const (by linarith : L < 0)).exists
  exact ⟨triAssign q t 0 0, mem_euclidDegenRegion_iff.mpr (sub_nonpos.mp ht.le)⟩

/-- Under `EuclidTriStructCond`, `euclidDegenRegion ε η q` is nonempty if and only if
`0 < euclidDegenCoeff ε η q`. -/
theorem euclidDegenRegion_nonempty_iff {ε η : Fin 3 → ℝ} (h : EuclidTriStructCond ε η)
    (q : Fin 3) :
    (euclidDegenRegion ε η q).Nonempty ↔ 0 < euclidDegenCoeff ε η q :=
  ⟨fun hne ↦ not_le.mp fun hle ↦ by
      rw [euclidDegenRegion_eq_empty_of_nonpos h hle] at hne
      exact Set.not_nonempty_empty hne,
    euclidDegenRegion_nonempty_of_pos h⟩

private lemma tendsto_edgeLen_triAssign_atTop {ε η : Fin 3 → ℝ} (h : EuclidTriStructCond ε η)
    (q : Fin 3) (a b : ℝ) :
    Tendsto (fun t ↦ euclidEdgeLen ε η (triAssign q t a b) (q + 1)) atTop atTop := by
  refine tendsto_atTop_atTop.mpr fun M ↦ ?_
  have hsq_tend : Tendsto (fun t ↦ euclidEdgeLenSq ε η (triAssign q t a b) (q + 1))
      atTop atTop := by
    have heq : (fun t ↦ euclidEdgeLenSq ε η (triAssign q t a b) (q + 1)) =
        fun t ↦ Real.exp t * (ε q * Real.exp t + 2 * η (q + 1) * Real.exp b) +
          ε (q + 2) * Real.exp (2 * b) := by
      ext t; rw [euclidEdgeLenSq_eq_exp, fin3_add_one_add_one, fin3_add_one_add_two,
        triAssign_prev, triAssign_self,
        show Real.exp (2 * b) = Real.exp b ^ 2 by rw [two_mul, Real.exp_add, sq]]; ring
    rw [heq]
    rcases h.1 q with hq0 | hq1
    · have he := h.2.1 (q + 1)
      rw [fin3_add_one_add_one, fin3_add_one_add_two, hq0, mul_zero, zero_add] at he
      simp_rw [hq0, zero_mul, zero_add]
      exact (Real.tendsto_exp_atTop.atTop_mul_const (by positivity)).atTop_add tendsto_const_nhds
    · simp_rw [hq1, one_mul]
      exact (Real.tendsto_exp_atTop.atTop_mul_atTop₀
        (Real.tendsto_exp_atTop.atTop_add tendsto_const_nhds)).atTop_add tendsto_const_nhds
  obtain ⟨T, hT⟩ := tendsto_atTop_atTop.mp hsq_tend (max M 0 ^ 2)
  refine ⟨T, fun t ht ↦ (le_max_left M 0).trans ?_⟩
  rw [← Real.sqrt_sq (le_max_right M 0), euclidEdgeLen_def]
  exact Real.sqrt_le_sqrt (hT t ht)

private lemma tendsto_degenGap_atTop {ε η : Fin 3 → ℝ} (h : EuclidTriStructCond ε η)
    (q : Fin 3) (p : ℝ × ℝ) :
    Tendsto (degenGap ε η q p) atTop atTop := by
  have heq : degenGap ε η q p = fun t ↦
      euclidEdgeLen ε η (triAssign q t p.1 p.2) (q + 1) +
        euclidEdgeLen ε η (triAssign q t p.1 p.2) (q + 2) -
      Real.sqrt (ε (q + 1) * Real.exp (2 * p.1) + ε (q + 2) * Real.exp (2 * p.2) +
        2 * η q * Real.exp (p.1 + p.2)) := by
    ext t; rw [degenGap, edgeLen_q_triAssign_const]
  rw [heq]
  exact (tendsto_atTop_mono (fun t ↦ le_add_of_nonneg_right (euclidEdgeLen_nonneg _ _ _ _))
    (tendsto_edgeLen_triAssign_atTop h q p.1 p.2)).atTop_add tendsto_const_nhds

private lemma existsUnique_degenGap_zero {ε η : Fin 3 → ℝ} (h : EuclidTriStructCond ε η)
    {q : Fin 3} (hq : 0 < euclidDegenCoeff ε η q) (p : ℝ × ℝ) :
    ∃! t : ℝ, degenGap ε η q p t = 0 := by
  have ha : Continuous (fun t ↦ triAssign q t p.1 p.2) :=
    continuous_pi fun i ↦ by
      by_cases hi : i = q
      · rw [hi]; exact continuous_id.congr fun t ↦ (triAssign_self q t p.1 p.2).symm
      · by_cases hi1 : i = q + 1
        · rw [hi1]; exact continuous_const.congr fun t ↦ (triAssign_next q t p.1 p.2).symm
        · simp [triAssign, hi, hi1, continuous_const]
  have hcont : Continuous (degenGap ε η q p) :=
    (((continuous_euclidEdgeLen ε η (q + 1)).comp ha).add
      ((continuous_euclidEdgeLen ε η (q + 2)).comp ha)).sub
      ((continuous_euclidEdgeLen ε η q).comp ha)
  obtain ⟨L, hL, hbot⟩ := tendsto_degenGap_atBot h hq p
  obtain ⟨t₁, ht₁⟩ := (hbot.eventually_lt_const (by linarith : L < 0)).exists
  obtain ⟨t₂, ht₂⟩ := tendsto_atTop_atTop.mp (tendsto_degenGap_atTop h q p) 1
  have hle : t₁ ≤ t₂ := by
    by_contra! hgt; linarith [(strictMono_degenGap h hq p) hgt, ht₂ t₁ hgt.le]
  obtain ⟨t₀, _, ht₀⟩ :=
    intermediate_value_Icc hle hcont.continuousOn ⟨ht₁.le, by linarith [ht₂ t₂ le_rfl]⟩
  exact ⟨t₀, ht₀, fun t ht ↦ (strictMono_degenGap h hq p).injective (ht.trans ht₀.symm)⟩

@[irreducible]
private noncomputable def thresholdAux (ε η : Fin 3 → ℝ) (q : Fin 3) (a b : ℝ) : ℝ := by
  classical
  exact if h : EuclidTriStructCond ε η ∧ 0 < euclidDegenCoeff ε η q then
    (existsUnique_degenGap_zero h.1 h.2 (a, b)).choose
  else 0

/-- Smooth threshold function $\varphi_q(u_{q+1}, u_{q+2})$ characterizing the degeneration region
$V_q = \{u \mid u_q \le \varphi_q(u_{q+1}, u_{q+2})\}$ whenever `0 < euclidDegenCoeff ε η q`. -/
noncomputable def euclidDegenThreshold (ε η : Fin 3 → ℝ) (q : Fin 3) (a b : ℝ) : ℝ :=
  thresholdAux ε η q a b

private lemma euclidDegenThreshold_eq_choose {ε η : Fin 3 → ℝ} (h : EuclidTriStructCond ε η)
    {q : Fin 3} (hq : 0 < euclidDegenCoeff ε η q) (a b : ℝ) :
    euclidDegenThreshold ε η q a b = (existsUnique_degenGap_zero h hq (a, b)).choose := by
  classical
  unfold euclidDegenThreshold thresholdAux
  split_ifs with hc
  · rfl
  · exfalso; exact hc ⟨h, hq⟩

private lemma degenGap_threshold_eq_zero {ε η : Fin 3 → ℝ} (h : EuclidTriStructCond ε η)
    {q : Fin 3} (hq : 0 < euclidDegenCoeff ε η q) (p : ℝ × ℝ) :
    degenGap ε η q p (euclidDegenThreshold ε η q p.1 p.2) = 0 := by
  rw [euclidDegenThreshold_eq_choose h hq p.1 p.2]
  exact (existsUnique_degenGap_zero h hq p).choose_spec.1

/-- Defining boundary identity for `euclidDegenThreshold`: at `u q = φ_q(a, b)`,
`l_{q+1} + l_{q+2} = l_q`. -/
lemma euclidDegenThreshold_spec {ε η : Fin 3 → ℝ} (h : EuclidTriStructCond ε η)
    {q : Fin 3} (hq : 0 < euclidDegenCoeff ε η q) (a b : ℝ) :
    euclidEdgeLen ε η (Function.update (fun i ↦ if i = q + 1 then a else b) q
        (euclidDegenThreshold ε η q a b)) (q + 1) +
      euclidEdgeLen ε η (Function.update (fun i ↦ if i = q + 1 then a else b) q
        (euclidDegenThreshold ε η q a b)) (q + 2) =
      euclidEdgeLen ε η (Function.update (fun i ↦ if i = q + 1 then a else b) q
        (euclidDegenThreshold ε η q a b)) q := by
  rw [update_ite_eq_triAssign]
  exact sub_eq_zero.mp (degenGap_threshold_eq_zero h hq (a, b))

/-- Uniqueness of `euclidDegenThreshold`: `t = euclidDegenThreshold ε η q a b` is the unique root
of `l_{q+1} + l_{q+2} = l_q` for fixed `(a, b) = (u_{q+1}, u_{q+2})`. -/
lemma euclidDegenThreshold_unique {ε η : Fin 3 → ℝ} (h : EuclidTriStructCond ε η)
    {q : Fin 3} (hq : 0 < euclidDegenCoeff ε η q) {a b t : ℝ} :
    euclidEdgeLen ε η (Function.update (fun i ↦ if i = q + 1 then a else b) q t) (q + 1) +
        euclidEdgeLen ε η (Function.update (fun i ↦ if i = q + 1 then a else b) q t) (q + 2) =
      euclidEdgeLen ε η (Function.update (fun i ↦ if i = q + 1 then a else b) q t) q ↔
      t = euclidDegenThreshold ε η q a b := by
  rw [update_ite_eq_triAssign, ← sub_eq_zero]
  change degenGap ε η q (a, b) t = 0 ↔ t = euclidDegenThreshold ε η q a b
  rw [← degenGap_threshold_eq_zero h hq (a, b)]
  exact (strictMono_degenGap h hq (a, b)).injective.eq_iff

/-- Uniform translation equivariance of `euclidDegenThreshold` under `(a, b) ↦ (a + c, b + c)`. -/
lemma euclidDegenThreshold_add_const {ε η : Fin 3 → ℝ} (h : EuclidTriStructCond ε η)
    {q : Fin 3} (hq : 0 < euclidDegenCoeff ε η q) (a b c : ℝ) :
    euclidDegenThreshold ε η q (a + c) (b + c) = euclidDegenThreshold ε η q a b + c := by
  symm
  rw [← euclidDegenThreshold_unique h hq]
  have hshift : Function.update (fun i ↦ if i = q + 1 then a + c else b + c) q
      (euclidDegenThreshold ε η q a b + c) =
      fun i ↦ Function.update (fun j ↦ if j = q + 1 then a else b) q
        (euclidDegenThreshold ε η q a b) i + c := by
    ext i
    by_cases hi : i = q
    · rw [hi]; simp
    · rw [Function.update_of_ne hi, Function.update_of_ne hi]; split_ifs <;> rfl
  rw [hshift, euclidEdgeLen_add_const, euclidEdgeLen_add_const, euclidEdgeLen_add_const,
    ← mul_add, euclidDegenThreshold_spec h hq a b]

/-- Under `EuclidTriStructCond` and `0 < euclidDegenCoeff ε η q`, `u ∈ euclidDegenRegion ε η q`
if and only if `u q ≤ euclidDegenThreshold ε η q (u (q + 1)) (u (q + 2))`. -/
theorem mem_euclidDegenRegion_iff_le_threshold {ε η : Fin 3 → ℝ} (h : EuclidTriStructCond ε η)
    {q : Fin 3} (hq : 0 < euclidDegenCoeff ε η q) (u : Fin 3 → ℝ) :
    u ∈ euclidDegenRegion ε η q ↔
      u q ≤ euclidDegenThreshold ε η q (u (q + 1)) (u (q + 2)) := by
  have hzero := degenGap_threshold_eq_zero h hq (u (q + 1), u (q + 2))
  have hsm := strictMono_degenGap h hq (u (q + 1), u (q + 2))
  have hu_eq : degenGap ε η q (u (q + 1), u (q + 2)) (u q) =
      euclidEdgeLen ε η u (q + 1) + euclidEdgeLen ε η u (q + 2) - euclidEdgeLen ε η u q := by
    rw [degenGap_eq_update, Function.update_eq_self]
  rw [mem_euclidDegenRegion_iff, ← sub_nonpos, ← hu_eq, ← hzero]
  exact hsm.le_iff_le

private lemma contDiff_degenGap (ε η : Fin 3 → ℝ) (h : EuclidTriStructCond ε η) (q : Fin 3) :
    ContDiff ℝ ⊤ (fun p : (ℝ × ℝ) × ℝ ↦ degenGap ε η q p.1 p.2) := by
  have hs : ∀ k : Fin 3, ContDiff ℝ ⊤
      (fun p : (ℝ × ℝ) × ℝ ↦ euclidEdgeLenSq ε η (triAssign q p.2 p.1.1 p.1.2) k) := fun k ↦ by
    have ha := contDiff_triAssign q
    have h1 := (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) (k + 1)).comp ha
    have h2 := (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) (k + 2)).comp ha
    simp_rw [euclidEdgeLenSq_def]
    exact ((contDiff_const.mul ((contDiff_const.mul h1).exp)).add
      (contDiff_const.mul ((contDiff_const.mul h2).exp))).add
      (contDiff_const.mul ((h1.add h2).exp))
  have hl : ∀ k : Fin 3, ContDiff ℝ ⊤
      (fun p : (ℝ × ℝ) × ℝ ↦ euclidEdgeLen ε η (triAssign q p.2 p.1.1 p.1.2) k) := fun k ↦ by
    simp_rw [euclidEdgeLen_def]; exact (hs k).sqrt fun _ ↦ (h.edgeLenSq_pos _ k).ne'
  exact ((hl (q + 1)).add (hl (q + 2))).sub (hl q)

private lemma continuous_degenGap_left (ε η : Fin 3 → ℝ) (q : Fin 3) (s : ℝ) :
    Continuous (fun q' : ℝ × ℝ ↦ degenGap ε η q q' s) := by
  have ha : Continuous (fun q' : ℝ × ℝ ↦ triAssign q s q'.1 q'.2) :=
    continuous_pi fun i ↦ by
      by_cases hi : i = q
      · rw [hi]; exact continuous_const.congr fun q' ↦ (triAssign_self q s q'.1 q'.2).symm
      · by_cases hi1 : i = q + 1
        · rw [hi1]; exact continuous_fst.congr fun q' ↦ (triAssign_next q s q'.1 q'.2).symm
        · exact continuous_snd.congr fun q' ↦ by simp [triAssign, hi, hi1]
  exact (((continuous_euclidEdgeLen ε η (q + 1)).comp ha).add
    ((continuous_euclidEdgeLen ε η (q + 2)).comp ha)).sub
    ((continuous_euclidEdgeLen ε η q).comp ha)

/-- Continuity of `euclidDegenThreshold` on `ℝ × ℝ` when `0 < euclidDegenCoeff ε η q`. -/
lemma continuous_euclidDegenThreshold {ε η : Fin 3 → ℝ} (h : EuclidTriStructCond ε η)
    {q : Fin 3} (hq : 0 < euclidDegenCoeff ε η q) :
    Continuous (fun p : ℝ × ℝ ↦ euclidDegenThreshold ε η q p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  intro p
  refine Metric.tendsto_nhds.mpr fun ε₀ hε₀ ↦ ?_
  obtain ⟨t, ht⟩ : ∃ t, euclidDegenThreshold ε η q p.1 p.2 = t := ⟨_, rfl⟩
  dsimp only
  rw [ht]
  have hsm := strictMono_degenGap h hq p
  have hzero : degenGap ε η q p t = 0 := by rw [← ht]; exact degenGap_threshold_eq_zero h hq p
  have hlt : degenGap ε η q p (t - ε₀) < 0 := by rw [← hzero]; exact hsm (by linarith)
  have hgt : 0 < degenGap ε η q p (t + ε₀) := by rw [← hzero]; exact hsm (by linarith)
  have hc1 := (continuous_degenGap_left ε η q (t - ε₀)).continuousAt (x := p)
  have hc2 := (continuous_degenGap_left ε η q (t + ε₀)).continuousAt (x := p)
  filter_upwards [hc1.eventually_lt continuousAt_const hlt,
    continuousAt_const.eventually_lt hc2 hgt] with q' hq1 hq2
  have hsm' := strictMono_degenGap h hq q'
  have hzero' := degenGap_threshold_eq_zero h hq q'
  have ha : t - ε₀ < euclidDegenThreshold ε η q q'.1 q'.2 :=
    hsm'.lt_iff_lt.mp (by rwa [← hzero'] at hq1)
  have hb : euclidDegenThreshold ε η q q'.1 q'.2 < t + ε₀ :=
    hsm'.lt_iff_lt.mp (by rwa [← hzero'] at hq2)
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

private lemma continuous_threshold_coord {ε η : Fin 3 → ℝ} (h : EuclidTriStructCond ε η)
    {q : Fin 3} (hq : 0 < euclidDegenCoeff ε η q) :
    Continuous (fun v : Fin 3 → ℝ ↦ euclidDegenThreshold ε η q (v (q + 1)) (v (q + 2))) :=
  (continuous_euclidDegenThreshold h hq).comp
    (Continuous.prodMk (continuous_apply (A := fun _ : Fin 3 ↦ ℝ) (q + 1))
      (continuous_apply (A := fun _ : Fin 3 ↦ ℝ) (q + 2)))

/-- Under `EuclidTriStructCond` and `0 < euclidDegenCoeff ε η q`, the threshold function
`euclidDegenThreshold ε η q` is real-analytic (`ContDiff ℝ ⊤`, and hence `ContDiff ℝ n` for all
`n : ℕ∞ω`) on `ℝ × ℝ`. -/
theorem contDiff_euclidDegenThreshold {ε η : Fin 3 → ℝ} (h : EuclidTriStructCond ε η)
    {q : Fin 3} (hq : 0 < euclidDegenCoeff ε η q) {n : ℕ∞ω} :
    ContDiff ℝ n (fun p : ℝ × ℝ ↦ euclidDegenThreshold ε η q p.1 p.2) := by
  rw [contDiff_iff_contDiffAt]
  intro p₀
  obtain ⟨t₀, ht₀⟩ : ∃ t₀, euclidDegenThreshold ε η q p₀.1 p₀.2 = t₀ := ⟨_, rfl⟩
  let F : (ℝ × ℝ) × ℝ → ℝ := fun p ↦ degenGap ε η q p.1 p.2
  have hF_cd : ContDiffAt ℝ ⊤ F (p₀, t₀) := (contDiff_degenGap ε η h q).contDiffAt
  have hderiv_pos : 0 < deriv (fun t ↦ F (p₀, t)) t₀ := by
    have heq : (fun t ↦ F (p₀, t)) =
        fun t ↦ (euclidEdgeLen ε η (Function.update (triAssign q 0 p₀.1 p₀.2) q t) (q + 1) +
          euclidEdgeLen ε η (Function.update (triAssign q 0 p₀.1 p₀.2) q t) (q + 2)) -
        Real.sqrt (ε (q + 1) * Real.exp (2 * p₀.1) + ε (q + 2) * Real.exp (2 * p₀.2) +
          2 * η q * Real.exp (p₀.1 + p₀.2)) := by
      ext t; rw [show F (p₀, t) = degenGap ε η q p₀ t from rfl, degenGap,
        ← edgeLen_q_triAssign_const ε η q p₀.1 p₀.2 t,
        triAssign_eq_update (triAssign q 0 p₀.1 p₀.2) q t, triAssign_next, triAssign_prev]
    rw [heq, deriv_sub_const]
    exact deriv_sum_euclidEdgeLen_update_pos h hq (triAssign q 0 p₀.1 p₀.2) t₀
  have hinv : (fderiv ℝ F (p₀, t₀) ∘L ContinuousLinearMap.inr ℝ (ℝ × ℝ) ℝ).IsInvertible := by
    have hcomp : fderiv ℝ F (p₀, t₀) ∘L ContinuousLinearMap.inr ℝ (ℝ × ℝ) ℝ =
        deriv (fun t ↦ F (p₀, t)) t₀ • ContinuousLinearMap.id ℝ ℝ := by
      ext
      have hfd := ((hF_cd.differentiableAt (by simp)).hasFDerivAt.comp t₀
        ((hasFDerivAt_const p₀ t₀).prodMk (hasFDerivAt_id t₀))).hasDerivAt
      have h1 : deriv (fun t ↦ F (p₀, t)) t₀ = fderiv ℝ F (p₀, t₀) (0, 1) := hfd.deriv
      simp [ContinuousLinearMap.inr_apply, h1, smul_eq_mul]
    rw [hcomp]
    refine ContinuousLinearMap.IsInvertible.of_inverse
      (g := (deriv (fun t ↦ F (p₀, t)) t₀)⁻¹ • ContinuousLinearMap.id ℝ ℝ)
      (by ext; simp [inv_mul_cancel₀ hderiv_pos.ne'])
      (by ext; simp [mul_inv_cancel₀ hderiv_pos.ne'])
  have hψ_cd := hF_cd.contDiffAt_implicitFunction (by simp) hinv
  have hev : (fun p : ℝ × ℝ ↦ euclidDegenThreshold ε η q p.1 p.2) =ᶠ[𝓝 p₀]
      hF_cd.implicitFunction (by simp) hinv := by
    have hev_prod := hF_cd.eventually_apply_eq_iff_implicitFunction (by simp) hinv
    have htend : Tendsto (fun p : ℝ × ℝ ↦ (p, euclidDegenThreshold ε η q p.1 p.2))
        (𝓝 p₀) (𝓝 (p₀, t₀)) := by
      rw [← ht₀]
      exact (Continuous.prodMk continuous_id (continuous_euclidDegenThreshold h hq)).continuousAt
    filter_upwards [htend.eventually hev_prod] with p hp
    exact (hp.mp ((degenGap_threshold_eq_zero h hq p).trans
      (ht₀ ▸ degenGap_threshold_eq_zero h hq p₀).symm)).symm
  exact (hψ_cd.of_le le_top).congr_of_eventuallyEq hev

/-- Under `EuclidTriStructCond` and `0 < euclidDegenCoeff ε η q`, the threshold function
`euclidDegenThreshold ε η q` is real-analytic (`AnalyticOnNhd ℝ`) on `ℝ × ℝ`. -/
theorem analyticOnNhd_euclidDegenThreshold {ε η : Fin 3 → ℝ} (h : EuclidTriStructCond ε η)
    {q : Fin 3} (hq : 0 < euclidDegenCoeff ε η q) :
    AnalyticOnNhd ℝ (fun p : ℝ × ℝ ↦ euclidDegenThreshold ε η q p.1 p.2) Set.univ :=
  (contDiff_euclidDegenThreshold h hq).analyticOnNhd

private lemma update_add_half_mem_ball (u : Fin 3 → ℝ) (q : Fin 3) {r : ℝ} (hr : 0 < r) :
    Function.update u q (u q + r / 2) ∈ Metric.ball u r := by
  rw [Metric.mem_ball, dist_pi_lt_iff hr]; intro i
  by_cases hi : i = q
  · rw [hi, Function.update_self, Real.dist_eq, show u q + r / 2 - u q = r / 2 by ring,
      abs_of_pos (half_pos hr)]; linarith
  · rw [Function.update_of_ne hi, dist_self]; exact hr

/-- When `0 < euclidDegenCoeff ε η q`, a point `u` lies in the interior of `euclidDegenRegion ε η q`
if and only if `u q < euclidDegenThreshold ε η q (u (q + 1)) (u (q + 2))`. -/
lemma mem_interior_euclidDegenRegion_iff {ε η : Fin 3 → ℝ} (h : EuclidTriStructCond ε η)
    {q : Fin 3} (hq : 0 < euclidDegenCoeff ε η q) (u : Fin 3 → ℝ) :
    u ∈ interior (euclidDegenRegion ε η q) ↔
      u q < euclidDegenThreshold ε η q (u (q + 1)) (u (q + 2)) := by
  let g : (Fin 3 → ℝ) → ℝ := fun v ↦
    euclidDegenThreshold ε η q (v (q + 1)) (v (q + 2)) - v q
  have hg_cont : Continuous g :=
    (continuous_threshold_coord h hq).sub (continuous_apply (A := fun _ : Fin 3 ↦ ℝ) q)
  have hsub : {v : Fin 3 → ℝ | 0 < g v} ⊆ euclidDegenRegion ε η q := fun v hv ↦
    (mem_euclidDegenRegion_iff_le_threshold h hq v).mpr (sub_pos.mp hv).le
  constructor
  · intro hu
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hu)
    have hmem := (mem_euclidDegenRegion_iff_le_threshold h hq _).mp
      (hball (update_add_half_mem_ball u q hr))
    have hne1 : q + 1 ≠ q := by fin_cases q <;> decide
    have hne2 : q + 2 ≠ q := by fin_cases q <;> decide
    simp only [Function.update_self, Function.update_of_ne hne1, Function.update_of_ne hne2] at hmem
    linarith
  · exact fun hu ↦ interior_maximal hsub (isOpen_lt continuous_const hg_cont)
      (by simpa [g, sub_pos] using hu)

/-- When `0 < euclidDegenCoeff ε η q`, a point `u` lies on `frontier (euclidDegenRegion ε η q)`
if and only if `u q = euclidDegenThreshold ε η q (u (q + 1)) (u (q + 2))`. -/
lemma mem_frontier_euclidDegenRegion_iff {ε η : Fin 3 → ℝ} (h : EuclidTriStructCond ε η)
    {q : Fin 3} (hq : 0 < euclidDegenCoeff ε η q) (u : Fin 3 → ℝ) :
    u ∈ frontier (euclidDegenRegion ε η q) ↔
      u q = euclidDegenThreshold ε η q (u (q + 1)) (u (q + 2)) := by
  rw [frontier_eq_closure_inter_closure, (isClosed_euclidDegenRegion ε η q).closure_eq,
    Set.mem_inter_iff, mem_euclidDegenRegion_iff_le_threshold h hq]
  constructor
  · rintro ⟨hle, hcl⟩
    refine le_antisymm hle ?_
    by_contra! hlt
    have hint := (mem_interior_euclidDegenRegion_iff h hq u).mpr hlt
    rw [closure_eq_compl_interior_compl, compl_compl] at hcl
    exact hcl hint
  · intro heq
    refine ⟨heq.le, mem_closure_iff_nhds.mpr fun s hs ↦ ?_⟩
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hs
    refine ⟨Function.update u q (u q + r / 2), hball (update_add_half_mem_ball u q hr), ?_⟩
    rw [Set.mem_compl_iff, mem_euclidDegenRegion_iff_le_threshold h hq]
    have hne1 : q + 1 ≠ q := by fin_cases q <;> decide
    have hne2 : q + 2 ≠ q := by fin_cases q <;> decide
    simp only [Function.update_self, Function.update_of_ne hne1, Function.update_of_ne hne2]
    linarith

/-- At any boundary point `u ∈ frontier (euclidDegenRegion ε η q)`, the degeneration inequality is
an equality `l_{q+1}(u) + l_{q+2}(u) = l_q(u)`. -/
lemma edgeLen_eq_sum_on_frontier {ε η u : Fin 3 → ℝ} (h : EuclidTriStructCond ε η)
    {q : Fin 3} (hu : u ∈ frontier (euclidDegenRegion ε η q)) :
    euclidEdgeLen ε η u (q + 1) + euclidEdgeLen ε η u (q + 2) = euclidEdgeLen ε η u q := by
  have hq : 0 < euclidDegenCoeff ε η q := not_le.mp fun hle ↦ by
    rw [euclidDegenRegion_eq_empty_of_nonpos h hle, frontier_empty] at hu; exact hu
  have heq := (mem_frontier_euclidDegenRegion_iff h hq u).mp hu
  have hspec := euclidDegenThreshold_spec h hq (u (q + 1)) (u (q + 2))
  have hup : Function.update (fun i ↦ if i = q + 1 then u (q + 1) else u (q + 2)) q
      (euclidDegenThreshold ε η q (u (q + 1)) (u (q + 2))) = u := by
    rw [update_ite_eq_triAssign, ← heq, ← triAssign_eq_update, Function.update_eq_self]
  rwa [hup] at hspec

/-- Every boundary point of `euclidDegenRegion ε η q` lies in the closure of the admissible set. -/
lemma frontier_euclidDegenRegion_subset_closure_admissible {ε η : Fin 3 → ℝ}
    (h : EuclidTriStructCond ε η) (q : Fin 3) :
    frontier (euclidDegenRegion ε η q) ⊆ closure {u | IsEuclidTriAdmissible ε η u} := by
  intro u hu
  have hq : 0 < euclidDegenCoeff ε η q := not_le.mp fun hle ↦ by
    rw [euclidDegenRegion_eq_empty_of_nonpos h hle, frontier_empty] at hu; exact hu
  have huV : u ∈ euclidDegenRegion ε η q := (isClosed_euclidDegenRegion ε η q).closure_eq ▸ hu.1
  let S : Set (Fin 3 → ℝ) := ⋃ r ∈ (Finset.univ.erase q : Set (Fin 3)), euclidDegenRegion ε η r
  have hS_closed : IsClosed S :=
    (Finset.finite_toSet _).isClosed_biUnion fun r _ ↦ isClosed_euclidDegenRegion ε η r
  have hu_notS : u ∉ S := by
    simp only [S, Set.mem_iUnion, Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true,
      not_exists]
    exact fun r hr hur ↦
      Set.disjoint_left.mp (euclidDegenRegion_pairwise_disjoint h hr.symm) huV hur
  rw [mem_closure_iff_nhds]
  intro t ht
  obtain ⟨r, hr, hball⟩ :=
    Metric.mem_nhds_iff.mp (Filter.inter_mem ht (hS_closed.isOpen_compl.mem_nhds hu_notS))
  have hv_mem := hball (update_add_half_mem_ball u q hr)
  refine ⟨Function.update u q (u q + r / 2), hv_mem.1, ?_⟩
  by_contra hnot
  have hc : Function.update u q (u q + r / 2) ∈ {w | IsEuclidTriAdmissible ε η w}ᶜ := hnot
  rw [compl_euclidTriAdmissible_eq_iUnion h, Set.mem_iUnion₂] at hc
  rcases hc with ⟨m, _, hm⟩
  by_cases hmq : m = q
  · rw [hmq, mem_euclidDegenRegion_iff_le_threshold h hq] at hm
    have heq := (mem_frontier_euclidDegenRegion_iff h hq u).mp hu
    have hne1 : q + 1 ≠ q := by fin_cases q <;> decide
    have hne2 : q + 2 ≠ q := by fin_cases q <;> decide
    simp only [Function.update_self, Function.update_of_ne hne1, Function.update_of_ne hne2] at hm
    linarith
  · exact hv_mem.2 (Set.mem_iUnion₂.mpr ⟨m, Finset.mem_erase.mpr ⟨hmq, Finset.mem_univ m⟩, hm⟩)

/-! ### Nonemptiness and Path-Connectedness of the Admissible Domain -/

/-- Under `EuclidTriStructCond`, the Euclidean admissible domain `{u | IsEuclidTriAdmissible ε η u}`
is nonempty. -/
theorem isEuclidTriAdmissible_nonempty {ε η : Fin 3 → ℝ} (h : EuclidTriStructCond ε η) :
    {u : Fin 3 → ℝ | IsEuclidTriAdmissible ε η u}.Nonempty := by
  by_cases hex : ∃ q : Fin 3, 0 < euclidDegenCoeff ε η q
  · obtain ⟨q, hq⟩ := hex
    let u₀ : Fin 3 → ℝ := Function.update (fun _ ↦ 0) q (euclidDegenThreshold ε η q 0 0)
    have hne1 : q + 1 ≠ q := by fin_cases q <;> decide
    have hne2 : q + 2 ≠ q := by fin_cases q <;> decide
    have hu₀ : u₀ ∈ frontier (euclidDegenRegion ε η q) := by
      rw [mem_frontier_euclidDegenRegion_iff h hq]
      simp [u₀, hne1, hne2]
    exact closure_nonempty_iff.mp
      ⟨u₀, frontier_euclidDegenRegion_subset_closure_admissible h q hu₀⟩
  · push Not at hex
    refine ⟨fun _ ↦ 0, ?_⟩
    by_contra hnot
    have hmem : (fun _ : Fin 3 ↦ (0 : ℝ)) ∈ {u | IsEuclidTriAdmissible ε η u}ᶜ := hnot
    rw [compl_euclidTriAdmissible_eq_iUnion h, Set.mem_iUnion₂] at hmem
    obtain ⟨q, hq_idx, _⟩ := hmem
    exact not_lt_of_ge (hex q) (mem_euclidDegenIdx_iff.mp hq_idx)

private lemma path_pushout_avoiding_degen {ε η : Fin 3 → ℝ} (h : EuclidTriStructCond ε η)
    (q : Fin 3) (S : Set (Fin 3 → ℝ)) (hS_closed : IsClosed S)
    (hS_disj : Disjoint S (euclidDegenRegion ε η q))
    {u v : Fin 3 → ℝ} (hu : u ∉ S ∪ euclidDegenRegion ε η q)
    (hv : v ∉ S ∪ euclidDegenRegion ε η q)
    (γ : Path u v) (hγ : ∀ t : unitInterval, γ t ∉ S) :
    ∃ γ' : Path u v, ∀ t : unitInterval, γ' t ∉ S ∪ euclidDegenRegion ε η q := by
  by_cases hq : 0 < euclidDegenCoeff ε η q
  · let φ : (Fin 3 → ℝ) → ℝ := fun w ↦ euclidDegenThreshold ε η q (w (q + 1)) (w (q + 2))
    have hφ_cont : Continuous φ := continuous_threshold_coord h hq
    let bdry : unitInterval → Fin 3 → ℝ := fun t ↦ Function.update (γ t) q (φ (γ t))
    have hbdry_cont : Continuous bdry := continuous_pi fun i ↦ by
      by_cases hi : i = q
      · rw [hi]; exact (hφ_cont.comp γ.continuous).congr fun t ↦ by simp [bdry]
      · exact ((continuous_apply (A := fun _ : Fin 3 ↦ ℝ) i).comp γ.continuous).congr fun t ↦ by
          simp [bdry, Function.update_of_ne hi]
    have hbdry_notS : ∀ t : unitInterval, bdry t ∉ S := fun t ht ↦ by
      refine Set.disjoint_left.mp hS_disj ht
        ((mem_euclidDegenRegion_iff_le_threshold h hq _).mpr ?_)
      have hne1 : q + 1 ≠ q := by fin_cases q <;> decide
      have hne2 : q + 2 ≠ q := by fin_cases q <;> decide
      simp [bdry, hne1, hne2, φ]
    have hδ_graph : ∃ δ₀ > 0, ∀ t : unitInterval, ∀ s : ℝ, |s - φ (γ t)| ≤ δ₀ →
        Function.update (γ t) q s ∉ S := by
      choose δ hδ_pos hδ_sub using fun t ↦
        Metric.isOpen_iff.mp hS_closed.isOpen_compl (bdry t) (hbdry_notS t)
      obtain ⟨sfin, hsf⟩ :=
        (isCompact_univ : IsCompact (Set.univ : Set unitInterval)).elim_finite_subcover
          (fun t ↦ bdry ⁻¹' Metric.ball (bdry t) (δ t / 2))
          (fun t ↦ Metric.isOpen_ball.preimage hbdry_cont)
          (fun t _ ↦ Set.mem_iUnion.mpr ⟨t, Metric.mem_ball_self (half_pos (hδ_pos t))⟩)
      obtain ⟨t₀, ht₀, _⟩ := Set.mem_iUnion₂.mp (hsf (Set.mem_univ (0 : unitInterval)))
      let δ₀ : ℝ := sfin.inf' ⟨t₀, ht₀⟩ (fun t ↦ δ t / 2)
      have hδ₀_pos : 0 < δ₀ := (Finset.lt_inf'_iff _).mpr fun t _ ↦ half_pos (hδ_pos t)
      refine ⟨δ₀ / 2, half_pos hδ₀_pos, fun t s hs hmem ↦ ?_⟩
      obtain ⟨t', ht', htmem⟩ := Set.mem_iUnion₂.mp (hsf (Set.mem_univ t))
      have hd1 : dist (bdry t) (bdry t') < δ t' / 2 := htmem
      have hd2 : dist (Function.update (γ t) q s) (bdry t) ≤ δ₀ / 2 := by
        rw [dist_pi_le_iff (half_pos hδ₀_pos).le]; intro i; by_cases hi : i = q
        · rw [hi]; simpa [bdry, Real.dist_eq] using hs
        · simp [bdry, Function.update_of_ne hi, (half_pos hδ₀_pos).le]
      have hδ₀_le : δ₀ ≤ δ t' / 2 := Finset.inf'_le _ ht'
      exact hδ_sub t' ((dist_triangle _ (bdry t) _).trans_lt (by linarith)) hmem
    obtain ⟨δ₀, hδ₀, hnotS⟩ := hδ_graph
    have hu_gt : φ u < u q := not_le.mp fun hle ↦
      hu (Or.inr ((mem_euclidDegenRegion_iff_le_threshold h hq u).mpr hle))
    have hv_gt : φ v < v q := not_le.mp fun hle ↦
      hv (Or.inr ((mem_euclidDegenRegion_iff_le_threshold h hq v).mpr hle))
    set δ := min δ₀ (min ((u q - φ u) / 2) ((v q - φ v) / 2))
    have hδ_pos : 0 < δ := lt_min hδ₀ (lt_min (by linarith) (by linarith))
    have hδ_le : δ ≤ δ₀ := min_le_left _ _
    let γ'fun : unitInterval → Fin 3 → ℝ := fun t ↦
      Function.update (γ t) q (max (γ t q) (φ (γ t) + δ))
    have hγ'0 : γ'fun 0 = u := by
      simp only [γ'fun, γ.source]
      have hδu : δ ≤ (u q - φ u) / 2 := (min_le_right _ _).trans (min_le_left _ _)
      rw [max_eq_left (by linarith), Function.update_eq_self]
    have hγ'1 : γ'fun 1 = v := by
      simp only [γ'fun, γ.target]
      have hδv : δ ≤ (v q - φ v) / 2 := (min_le_right _ _).trans (min_le_right _ _)
      rw [max_eq_left (by linarith), Function.update_eq_self]
    have hγ'_cont : Continuous γ'fun := continuous_pi fun i ↦ by
      by_cases hi : i = q
      · rw [hi]
        exact (((continuous_apply (A := fun _ : Fin 3 ↦ ℝ) q).comp γ.continuous).max
          ((hφ_cont.comp γ.continuous).add (continuous_const : Continuous fun _ ↦ δ))).congr
          fun t ↦ by simp [γ'fun]
      · exact ((continuous_apply (A := fun _ : Fin 3 ↦ ℝ) i).comp γ.continuous).congr fun t ↦ by
          simp [γ'fun, Function.update_of_ne hi]
    refine ⟨⟨⟨γ'fun, hγ'_cont⟩, hγ'0, hγ'1⟩, fun t ht ↦ ?_⟩
    rcases ht with htS | htV
    · change γ'fun t ∈ S at htS
      by_cases hcase : γ t q ≤ φ (γ t) + δ
      · rw [show γ'fun t = Function.update (γ t) q (φ (γ t) + δ) by
          simp [γ'fun, max_eq_right hcase]] at htS
        exact hnotS t (φ (γ t) + δ) (by simpa [abs_of_pos hδ_pos] using hδ_le) htS
      · rw [show γ'fun t = γ t by simp [γ'fun, max_eq_left (not_le.mp hcase).le]] at htS
        exact hγ t htS
    · change γ'fun t ∈ euclidDegenRegion ε η q at htV
      rw [mem_euclidDegenRegion_iff_le_threshold h hq] at htV
      have hne1 : q + 1 ≠ q := by fin_cases q <;> decide
      have hne2 : q + 2 ≠ q := by fin_cases q <;> decide
      simp only [γ'fun, Function.update_self, Function.update_of_ne hne1,
        Function.update_of_ne hne2] at htV
      linarith [le_max_right (γ t q) (φ (γ t) + δ)]
  · refine ⟨γ, fun t ht ↦ ?_⟩
    rcases ht with htS | htV
    · exact hγ t htS
    · rw [euclidDegenRegion_eq_empty_of_nonpos h (not_lt.mp hq)] at htV; exact htV

/-- Under `EuclidTriStructCond`, the Euclidean admissible domain `{u | IsEuclidTriAdmissible ε η u}`
is path-connected. -/
theorem isPathConnected_euclidTriAdmissible {ε η : Fin 3 → ℝ} (h : EuclidTriStructCond ε η) :
    IsPathConnected {u : Fin 3 → ℝ | IsEuclidTriAdmissible ε η u} := by
  refine ⟨(isEuclidTriAdmissible_nonempty h).some,
    (isEuclidTriAdmissible_nonempty h).some_mem, fun {v} hv ↦ ?_⟩
  set u := (isEuclidTriAdmissible_nonempty h).some
  have hu : IsEuclidTriAdmissible ε η u := (isEuclidTriAdmissible_nonempty h).some_mem
  have hmem : ∀ q : Fin 3, ∀ w, IsEuclidTriAdmissible ε η w → w ∉ euclidDegenRegion ε η q :=
    fun q w hw hV ↦ by rw [mem_euclidDegenRegion_iff] at hV; linarith [hw.2 q]
  let γ0 : Path u v := Path.ofLine (f := fun t ↦ (1 - (t : ℝ)) • u + (t : ℝ) • v)
    (by fun_prop) (by simp) (by simp)
  obtain ⟨γ1, hγ1⟩ := path_pushout_avoiding_degen h 0 ∅ isClosed_empty (empty_disjoint _)
    (fun hm ↦ hmem 0 u hu (by simpa using hm))
    (fun hm ↦ hmem 0 v hv (by simpa using hm)) γ0 (fun _ ↦ id)
  obtain ⟨γ2, hγ2⟩ := path_pushout_avoiding_degen h 1 (euclidDegenRegion ε η 0)
    (isClosed_euclidDegenRegion ε η 0) (euclidDegenRegion_pairwise_disjoint h (by decide))
    (fun hm ↦ by rcases hm with hm | hm <;> [exact hmem 0 u hu hm; exact hmem 1 u hu hm])
    (fun hm ↦ by rcases hm with hm | hm <;> [exact hmem 0 v hv hm; exact hmem 1 v hv hm])
    γ1 (fun t ht ↦ hγ1 t (Or.inr ht))
  have hS2_disj : Disjoint (euclidDegenRegion ε η 0 ∪ euclidDegenRegion ε η 1)
      (euclidDegenRegion ε η 2) :=
    disjoint_union_left.mpr ⟨euclidDegenRegion_pairwise_disjoint h (by decide),
      euclidDegenRegion_pairwise_disjoint h (by decide)⟩
  obtain ⟨γ3, hγ3⟩ := path_pushout_avoiding_degen h 2
    (euclidDegenRegion ε η 0 ∪ euclidDegenRegion ε η 1)
    ((isClosed_euclidDegenRegion ε η 0).union (isClosed_euclidDegenRegion ε η 1)) hS2_disj
    (fun hm ↦ by rcases hm with (hm | hm) | hm <;>
      [exact hmem 0 u hu hm; exact hmem 1 u hu hm; exact hmem 2 u hu hm])
    (fun hm ↦ by rcases hm with (hm | hm) | hm <;>
      [exact hmem 0 v hv hm; exact hmem 1 v hv hm; exact hmem 2 v hv hm])
    γ2 (fun t ht ↦ hγ2 t (by tauto))
  refine ⟨γ3, fun t ↦ ?_⟩
  by_contra hnot
  have hc : γ3 t ∈ {w | IsEuclidTriAdmissible ε η w}ᶜ := hnot
  rw [compl_euclidTriAdmissible_eq_iUnion h, Set.mem_iUnion₂] at hc
  rcases hc with ⟨q, _, hq⟩
  rcases show q = 0 ∨ q = 1 ∨ q = 2 by fin_cases q <;> decide with rfl | rfl | rfl
  · exact hγ3 t (Or.inl (Or.inl hq))
  · exact hγ3 t (Or.inl (Or.inr hq))
  · exact hγ3 t (Or.inr hq)

private lemma euclidTriAdmissible_eq_hypographComplement {ε η : Fin 3 → ℝ}
    (h : EuclidTriStructCond ε η) :
    {u : Fin 3 → ℝ | IsEuclidTriAdmissible ε η u} =
      TauCeti.hypographComplement (euclidDegenIdx ε η)
        (fun q u ↦ euclidDegenThreshold ε η q (u (q + 1)) (u (q + 2))) := by
  rw [← TauCeti.compl_hypographUnion, ← compl_inj_iff, compl_compl,
    compl_euclidTriAdmissible_eq_iUnion h]
  ext u
  simp only [TauCeti.mem_hypographUnion, Set.mem_iUnion]
  exact ⟨fun ⟨q, hq, hu⟩ ↦
      ⟨q, hq, (mem_euclidDegenRegion_iff_le_threshold h (mem_euclidDegenIdx_iff.mp hq) u).mp hu⟩,
    fun ⟨q, hq, hu⟩ ↦
      ⟨q, hq, (mem_euclidDegenRegion_iff_le_threshold h (mem_euclidDegenIdx_iff.mp hq) u).mpr hu⟩⟩

/-- Under `EuclidTriStructCond`, the Euclidean admissible domain
`{u | IsEuclidTriAdmissible ε η u}` is simply connected. -/
theorem isSimplyConnected_euclidTriAdmissible {ε η : Fin 3 → ℝ} (h : EuclidTriStructCond ε η) :
    IsSimplyConnected {u : Fin 3 → ℝ | IsEuclidTriAdmissible ε η u} := by
  let φ : Fin 3 → (Fin 3 → ℝ) → ℝ := fun q u ↦ euclidDegenThreshold ε η q (u (q + 1)) (u (q + 2))
  have hregion : ∀ q ∈ euclidDegenIdx ε η,
      TauCeti.coordHypograph φ q = euclidDegenRegion ε η q := by
    intro q hq
    ext u
    exact (mem_euclidDegenRegion_iff_le_threshold h (mem_euclidDegenIdx_iff.mp hq) u).symm
  rw [euclidTriAdmissible_eq_hypographComplement h]
  refine TauCeti.isSimplyConnected_hypographComplement
    (fun q hq ↦ continuous_threshold_coord h (mem_euclidDegenIdx_iff.mp hq))
    (fun q _ u s ↦ ?_) (fun p hp q hq hpq ↦ ?_)
  · have hne1 : q + 1 ≠ q := by fin_cases q <;> decide
    have hne2 : q + 2 ≠ q := by fin_cases q <;> decide
    simp [hne1, hne2]
  · rw [hregion p hp, hregion q hq]
    exact euclidDegenRegion_pairwise_disjoint h hpq

/-- Under `EuclidTriStructCond`, `{u : Fin 3 → ℝ // IsEuclidTriAdmissible ε η u}` is a
`SimplyConnectedSpace`. -/
theorem simplyConnectedSpace_euclidTriAdmissible {ε η : Fin 3 → ℝ} (h : EuclidTriStructCond ε η) :
    SimplyConnectedSpace {u : Fin 3 → ℝ // IsEuclidTriAdmissible ε η u} :=
  (isSimplyConnected_euclidTriAdmissible h).simplyConnectedSpace

/-! ### Single-Triangle Angle Jacobian Kernel and Rank -/

/-- Under `EuclidTriStructCond` on an admissible conformal factor `u`, a vector `v : Fin 3 → ℝ`
lies in the nullspace of `euclidTriJacobian ε η u` if and only if `v` is constant. -/
theorem euclidTriJacobian_mulVec_eq_zero_iff {ε η u : Fin 3 → ℝ} (h : EuclidTriStructCond ε η)
    (hu : IsEuclidTriAdmissible ε η u) (v : Fin 3 → ℝ) :
    (euclidTriJacobian ε η u).mulVec v = 0 ↔ ∃ c : ℝ, v = fun _ ↦ c := by
  constructor
  · intro hv
    have hconst := (euclidTriJacobian_quadForm_eq_zero_iff h hu v).mp (by rw [hv, dotProduct_zero])
    exact ⟨v 0, funext fun i ↦ hconst i 0⟩
  · rintro ⟨c, rfl⟩
    have hc : (fun _ : Fin 3 ↦ c) = c • (fun _ : Fin 3 ↦ (1 : ℝ)) := by ext; simp
    rw [hc, Matrix.mulVec_smul, euclidTriJacobian_mulVec_one, smul_zero]

/-- Under `EuclidTriStructCond` on an admissible conformal factor `u`, the kernel of
`(euclidTriJacobian ε η u).mulVecLin` is the 1-dimensional span of `(1, 1, 1)`. -/
theorem euclidTriJacobian_ker_eq_span_const {ε η u : Fin 3 → ℝ} (h : EuclidTriStructCond ε η)
    (hu : IsEuclidTriAdmissible ε η u) :
    LinearMap.ker (euclidTriJacobian ε η u).mulVecLin =
      Submodule.span ℝ {fun _ : Fin 3 ↦ (1 : ℝ)} := by
  ext v
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, euclidTriJacobian_mulVec_eq_zero_iff h hu,
    Submodule.mem_span_singleton]
  exact ⟨fun ⟨c, hc⟩ ↦ ⟨c, by ext i; simp [hc]⟩,
    fun ⟨c, hc⟩ ↦ ⟨c, by ext i; simpa using congrFun hc.symm i⟩⟩

/-- Under `EuclidTriStructCond` on an admissible conformal factor `u`, the single-triangle
Euclidean angle Jacobian `euclidTriJacobian ε η u` has rank `2`. -/
theorem rank_euclidTriJacobian {ε η u : Fin 3 → ℝ} (h : EuclidTriStructCond ε η)
    (hu : IsEuclidTriAdmissible ε η u) :
    Matrix.rank (euclidTriJacobian ε η u) = 2 := by
  have h1ne : (fun _ : Fin 3 ↦ (1 : ℝ)) ≠ 0 := fun h0 ↦ by
    have := congrFun h0 0; norm_num at this
  have hfin_ker : Module.finrank ℝ (LinearMap.ker (euclidTriJacobian ε η u).mulVecLin) = 1 := by
    rw [euclidTriJacobian_ker_eq_span_const h hu, finrank_span_singleton h1ne]
  have hrn := (euclidTriJacobian ε η u).mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, hfin_ker] at hrn
  rw [Matrix.range_mulVecLin, Matrix.finrank_span_range_col] at hrn
  omega

/-! ### Concrete `[Nontrivial]` and Separation Witnesses -/

/-- Witness: unit vertex-scaling weights ($\varepsilon \equiv 0$, $\eta \equiv 1$) have active
degeneration index set `euclidDegenIdx = Finset.univ`. -/
lemma euclidDegenIdx_vertexScaling_eq_univ :
    euclidDegenIdx (fun _ ↦ 0) (fun _ ↦ 1) = Finset.univ := by
  ext q; simp [euclidDegenCoeff_def]

/-- Positive witness: for unit vertex-scaling weights ($\varepsilon \equiv 0$, $\eta \equiv 1$),
$u = (0, 0, -2)$ belongs to `euclidDegenRegion (fun _ ↦ 0) (fun _ ↦ 1) 2`. -/
lemma mem_euclidDegenRegion_vertexScaling_witness :
    ![0, 0, -2] ∈ euclidDegenRegion (fun _ ↦ 0) (fun _ ↦ 1) 2 := by
  rw [mem_euclidDegenRegion_iff]
  have h2m : (2 : ℝ) * 1 * Real.exp (-2) = 2 * Real.exp (-1) ^ 2 := by
    rw [show (-2 : ℝ) = -1 + -1 by norm_num, Real.exp_add]; ring
  have h0 : euclidEdgeLen (fun _ ↦ 0) (fun _ ↦ 1) ![0, 0, -2] 0 = Real.sqrt 2 * Real.exp (-1) := by
    rw [euclidEdgeLen_def, euclidEdgeLenSq_def]
    simp only [show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl,
      Matrix.cons_val_one, Matrix.cons_val, zero_mul, zero_add, h2m]
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (Real.exp_pos _).le]
  have h1 : euclidEdgeLen (fun _ ↦ 0) (fun _ ↦ 1) ![0, 0, -2] 1 = Real.sqrt 2 * Real.exp (-1) := by
    rw [euclidEdgeLen_def, euclidEdgeLenSq_def]
    simp only [show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
      Matrix.cons_val_zero, Matrix.cons_val, zero_mul, zero_add, add_zero, h2m]
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (Real.exp_pos _).le]
  have h2 : euclidEdgeLen (fun _ ↦ 0) (fun _ ↦ 1) ![0, 0, -2] 2 = Real.sqrt 2 := by
    rw [euclidEdgeLen_def, euclidEdgeLenSq_def]
    simp [show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl]
  rw [show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl, h0, h1, h2]
  have hexp : (2 : ℝ) < Real.exp 1 := by
    have := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0); linarith
  have hinv : Real.exp (-1) < 1 / 2 := by
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]; linarith
  nlinarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]

/-- Non-tautology witness: for unit vertex-scaling weights ($\varepsilon \equiv 0$,
$\eta \equiv 1$), $u = 0$ does not belong to `euclidDegenRegion (fun _ ↦ 0) (fun _ ↦ 1) 2`. -/
lemma not_mem_euclidDegenRegion_vertexScaling_zero :
    (fun _ ↦ 0) ∉ euclidDegenRegion (fun _ ↦ 0) (fun _ ↦ 1) 2 := by
  rw [mem_euclidDegenRegion_iff, not_le]
  have hl : ∀ k : Fin 3, euclidEdgeLen (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 0) k = Real.sqrt 2 := by
    intro k; rw [euclidEdgeLen_def, euclidEdgeLenSq_def]; simp
  rw [hl, hl, hl]
  linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]

/-- Separation witness: tangential circle-packing weights ($\varepsilon \equiv 1$, $\eta \equiv 1$)
have empty active degeneration index set `euclidDegenIdx = ∅`. -/
lemma euclidDegenIdx_equilateral_eq_empty :
    euclidDegenIdx (fun _ ↦ 1) (fun _ ↦ 1) = ∅ := by
  ext q; simp [euclidDegenCoeff_def]

end DiscreteConformal
