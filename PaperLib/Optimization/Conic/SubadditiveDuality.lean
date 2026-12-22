/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Subadditive.Basic
public import PaperLib.Optimization.Conic.ProperCone

/-!
# Subadditive Duality for Conic Mixed-Integer Programs

This module develops subadditive duality for conic mixed-integer linear programs over proper convex
cones in real inner product spaces, establishing upper right directional-derivative homogeneity
bounds, conic monotonicity, linear dual embedding, unconditional weak duality in `EReal`, strong
subadditive duality under continuous conic dual feasibility, and unconditional base cases and
hypothesis-sharpness counterexamples under standard Lean axioms:

1. **Upper right directional derivatives of subadditive functionals**: `Subadditive.upperDirDeriv`,
   origin and linear-functional evaluations, positive-ray majorization
   `Subadditive.map_smul_le_mul_upperDirDeriv`, non-`⊥` lower finiteness
   `Subadditive.upperDirDeriv_ne_bot`, and two-sided line majorization
   `Subadditive.real_smul_le_of_upperDirDeriv_eq`.
2. **Conic monotonicity and conic mixed-integer primal–dual programs**:
   `ProperCone.IsNondecreasing`, `ProperCone.conicMIPFeasible`, `ProperCone.conicMIPObj`,
   `ProperCone.conicMIPOptVal`, `ProperCone.HasContConicDualFeasible`,
   `ProperCone.IsConicMIPSubadditiveDualFeasible`, and `ProperCone.conicMIPSubadditiveDualOptVal`.
3. **Linear dual embedding and weak subadditive duality**:
   `ProperCone.isConicMIPSubadditiveDualFeasible_inner`,
   `ProperCone.conicMIPSubadditiveDual_weak_duality`, and
   `ProperCone.conicMIPSubadditiveDualOptVal_le_conicMIPOptVal`.
4. **Strong conic mixed-integer subadditive duality (Kocuk–Morán, 2019)**:
   `ProperCone.exists_optimal_conicMIPSubadditiveDual` and zero duality gap
   `ProperCone.conicMIPSubadditiveDualOptVal_eq_conicMIPOptVal`.
5. **Unconditional base cases and hypothesis sharpness**: zero-integrality-gap linear attainment
   `ProperCone.exists_optimal_conicMIPSubadditiveDual_of_int_feasible`, nonlinear ceiling-rounding
   strong duality with strict integrality gap
   `ProperCone.nonnegOrthant_ceil_strong_conicMIPSubadditiveDual`, unboundedness sharpness when
   continuous conic dual feasibility is omitted
   `ProperCone.not_exists_conicMIPSubadditiveDualFeasible_of_unbounded`, and primal-infeasibility
   sharpness `ProperCone.not_exists_optimal_conicMIPSubadditiveDual_of_infeasible`.

## Main declarations

- `Subadditive.upperDirDeriv`, `Subadditive.upperDirDeriv_zero`, `Subadditive.upperDirDeriv_linear`,
  `Subadditive.map_smul_le_mul_upperDirDeriv`, `Subadditive.upperDirDeriv_ne_bot`,
  `Subadditive.map_smul_le_mul_toReal_upperDirDeriv`,
  `Subadditive.real_smul_le_of_upperDirDeriv_eq`.
- `ProperCone.IsNondecreasing`, `ProperCone.conicMIPFeasible`, `ProperCone.conicMIPObj`,
  `ProperCone.conicMIPOptVal`, `ProperCone.HasContConicDualFeasible`,
  `ProperCone.IsConicMIPSubadditiveDualFeasible`, `ProperCone.conicMIPSubadditiveDualOptVal`.
- `ProperCone.isConicMIPSubadditiveDualFeasible_inner`,
  `ProperCone.conicMIPSubadditiveDual_weak_duality`,
  `ProperCone.conicMIPSubadditiveDualOptVal_le_conicMIPOptVal`,
  `ProperCone.exists_optimal_conicMIPSubadditiveDual`,
  `ProperCone.conicMIPSubadditiveDualOptVal_eq_conicMIPOptVal`.
- `ProperCone.exists_optimal_conicMIPSubadditiveDual_of_int_feasible`,
  `ProperCone.nonnegOrthant_ceil_strong_conicMIPSubadditiveDual`,
  `ProperCone.not_exists_conicMIPSubadditiveDualFeasible_of_unbounded`,
  `ProperCone.not_exists_optimal_conicMIPSubadditiveDual_of_infeasible`.

## References

* Gustavo Ivan Angulo Olivares, Burak Kocuk, Diego Moran Ramirez, *Generator Subadditive
  Functions for Mixed-Integer Programs*, arXiv:2410.21467 (2024) (source licensed under CC BY
  4.0).
-/

public section

open Filter Set
open scoped Topology

namespace Subadditive

/-! ### 1. Upper right directional derivative of subadditive functionals -/

section UpperDirDeriv

/-- The upper right directional derivative
$\bar{H}(w) = \limsup_{\delta \to 0^+} H(\delta w) / \delta \in [-\infty, +\infty]$. -/
noncomputable def upperDirDeriv {E : Type*} [SMul ℝ E] (H : E → ℝ) (w : E) : EReal :=
  limsup (fun δ : ℝ ↦ ((H (δ • w) / δ : ℝ) : EReal)) (𝓝[>] (0 : ℝ))

/-- Definitional unfolding for `Subadditive.upperDirDeriv`. -/
lemma upperDirDeriv_def {E : Type*} [SMul ℝ E] (H : E → ℝ) (w : E) :
    upperDirDeriv H w = limsup (fun δ : ℝ ↦ ((H (δ • w) / δ : ℝ) : EReal)) (𝓝[>] (0 : ℝ)) := by
  rfl

/-- If $H(0) = 0$, then $\bar{H}(0) = 0$. -/
theorem upperDirDeriv_zero {E : Type*} [AddCommMonoid E] [Module ℝ E] {H : E → ℝ}
    (h0 : H 0 = 0) : upperDirDeriv H 0 = 0 := by
  rw [upperDirDeriv_def]
  have hfun : (fun δ : ℝ ↦ ((H (δ • (0 : E)) / δ : ℝ) : EReal)) = fun _ ↦ (0 : EReal) := by
    ext δ; simp [h0]
  rw [hfun]; exact limsup_const (0 : EReal)

/-- For any $\mathbb{R}$-linear functional $L : E \to \mathbb{R}$, $\bar{L}(w) = L(w)$. -/
theorem upperDirDeriv_linear {E : Type*} [AddCommMonoid E] [Module ℝ E] (L : E →ₗ[ℝ] ℝ) (w : E) :
    upperDirDeriv L w = (L w : EReal) := by
  rw [upperDirDeriv_def]
  have hev : (fun δ : ℝ ↦ ((L (δ • w) / δ : ℝ) : EReal)) =ᶠ[𝓝[>] (0 : ℝ)]
      fun _ ↦ (L w : EReal) := by
    filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
    simp [map_smul, smul_eq_mul, mul_div_cancel_left₀ _ hδ.ne']
  rw [limsup_congr hev]; exact limsup_const (L w : EReal)

/-- Positive-ray majorization: if $H : E \to \mathbb{R}$ is subadditive with $H(0) = 0$, then
$H(\lambda w) \le \lambda \bar{H}(w)$ in `EReal` for every $\lambda \ge 0$. -/
theorem map_smul_le_mul_upperDirDeriv {E : Type*} [AddCommMonoid E] [Module ℝ E] {H : E → ℝ}
    (hH : Subadditive H) (h0 : H 0 = 0) (w : E) {lam : ℝ} (hlam : 0 ≤ lam) :
    ((H (lam • w) : ℝ) : EReal) ≤ (lam : EReal) * upperDirDeriv H w := by
  rcases eq_or_lt_of_le hlam with rfl | hpos
  · simp [h0]
  · set r : ℝ := H (lam • w) / lam
    have hr_le : (r : EReal) ≤ upperDirDeriv H w := by
      rw [upperDirDeriv_def]
      refine le_of_forall_gt_imp_ge_of_dense fun u hu ↦ ?_
      by_contra! hlt
      have hev := eventually_lt_of_limsup_lt hu
      have htend : Tendsto (fun k : ℕ ↦ lam / ((k + 1 : ℕ) : ℝ)) atTop (𝓝[>] (0 : ℝ)) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨Metric.tendsto_atTop.mpr fun ε hε ↦ ⟨⌈lam / ε⌉₊, fun n hn ↦ ?_⟩,
          Eventually.of_forall fun k ↦ div_pos hpos (by exact_mod_cast Nat.succ_pos k)⟩
        have hn' : lam / ε ≤ (n : ℝ) := Nat.le_of_ceil_le hn
        have hpos_n : (0 : ℝ) < (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        rw [Real.dist_eq, sub_zero, abs_of_pos (div_pos hpos (by exact_mod_cast hpos_n))]
        rw [div_lt_iff₀ (by exact_mod_cast hpos_n)]
        have hlt_n : lam / ε < (n : ℝ) + 1 := by linarith
        have h1 : lam < ((n : ℝ) + 1) * ε := (div_lt_iff₀ hε).mp hlt_n
        simpa [mul_comm] using h1
      obtain ⟨k, hk⟩ := (htend.eventually hev).exists
      set δ : ℝ := lam / ((k + 1 : ℕ) : ℝ)
      have hδ_pos : 0 < δ := div_pos hpos (by exact_mod_cast Nat.succ_pos k)
      have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
      have hsmul : ((k + 1 : ℕ) : ℝ) • (δ • w) = lam • w := by
        rw [smul_smul]; dsimp only [δ]; rw [mul_div_cancel₀ _ hk_pos.ne']
      have hstep : H (lam • w) ≤ ((k + 1 : ℕ) : ℝ) * H (δ • w) := by
        rw [← hsmul]; exact hH.map_natCast_smul_le (Nat.succ_pos k) (δ • w)
      have hdiv : r ≤ H (δ • w) / δ := by
        rw [le_div_iff₀ hδ_pos]
        calc r * δ = H (lam • w) / ((k + 1 : ℕ) : ℝ) := by
              dsimp only [r, δ]; field_simp [hpos.ne', hk_pos.ne']
          _ ≤ H (δ • w) := (div_le_iff₀ hk_pos).mpr (by linarith)
      have h1 : (u : EReal) < (r : EReal) := hlt
      have h2 : (r : EReal) ≤ ((H (δ • w) / δ : ℝ) : EReal) := by exact_mod_cast hdiv
      exact not_lt_of_ge (h1.le.trans h2) hk
    have hmul : ((H (lam • w) : ℝ) : EReal) = (lam : EReal) * (r : EReal) := by
      rw [← EReal.coe_mul]; congr 1; dsimp only [r]; field_simp [hpos.ne']
    rw [hmul]
    cases hD : upperDirDeriv H w with
    | bot => rw [hD] at hr_le; simp at hr_le
    | top => rw [EReal.coe_mul_top_of_pos hpos]; exact le_top
    | coe d =>
      rw [hD] at hr_le
      simp only [← EReal.coe_mul, EReal.coe_le_coe_iff] at hr_le ⊢
      exact mul_le_mul_of_nonneg_left hr_le hpos.le

/-- For any subadditive $H : E \to \mathbb{R}$ with $H(0) = 0$, $\bar{H}(w) \ne -\infty$. -/
theorem upperDirDeriv_ne_bot {E : Type*} [AddCommMonoid E] [Module ℝ E] {H : E → ℝ}
    (hH : Subadditive H) (h0 : H 0 = 0) (w : E) : upperDirDeriv H w ≠ ⊥ := by
  intro hbot
  have hle := map_smul_le_mul_upperDirDeriv hH h0 w zero_le_one
  rw [one_smul, EReal.coe_one, one_mul, hbot] at hle
  exact EReal.coe_ne_bot _ (le_bot_iff.mp hle)

/-- Real-valued positive-ray bound when $\bar{H}(w) < +\infty$: $H(\lambda w) \le \lambda
\bar{H}(w).\mathrm{toReal}$ for $\lambda \ge 0$. -/
theorem map_smul_le_mul_toReal_upperDirDeriv {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {H : E → ℝ} (hH : Subadditive H) (h0 : H 0 = 0) {w : E} (htop : upperDirDeriv H w ≠ ⊤)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    H (lam • w) ≤ lam * (upperDirDeriv H w).toReal := by
  have hbot := upperDirDeriv_ne_bot hH h0 w
  have hle := map_smul_le_mul_upperDirDeriv hH h0 w hlam
  rw [← EReal.coe_toReal htop hbot, ← EReal.coe_mul, EReal.coe_le_coe_iff] at hle
  exact hle

/-- Two-sided line majorization: if $\bar{H}(u) = d$ and $-\bar{H}(-u) = d$, then $H(y u) \le d y$
for every $y \in \mathbb{R}$. -/
theorem real_smul_le_of_upperDirDeriv_eq {E : Type*} [AddCommGroup E] [Module ℝ E] {H : E → ℝ}
    (hH : Subadditive H) (h0 : H 0 = 0) {u : E} {d : ℝ}
    (hpos : upperDirDeriv H u = (d : EReal)) (hneg : -upperDirDeriv H (-u) = (d : EReal))
    (y : ℝ) : H (y • u) ≤ d * y := by
  rcases le_total 0 y with hy | hy
  · have hle := map_smul_le_mul_upperDirDeriv hH h0 u hy
    rw [hpos, ← EReal.coe_mul, EReal.coe_le_coe_iff] at hle; linarith
  · have hneg' : upperDirDeriv H (-u) = ((-d : ℝ) : EReal) := by
      have h1 : -(-upperDirDeriv H (-u)) = -(d : EReal) := congrArg Neg.neg hneg
      rwa [neg_neg, ← EReal.coe_neg] at h1
    have hsmul : y • u = (-y) • (-u) := by simp
    rw [hsmul]
    have hle := map_smul_le_mul_upperDirDeriv hH h0 (-u) (neg_nonneg.mpr hy)
    rw [hneg', ← EReal.coe_mul, EReal.coe_le_coe_iff] at hle; linarith

end UpperDirDeriv

end Subadditive

namespace ProperCone

/-! ### 2. Cone monotonicity and conic mixed-integer primal–dual programs -/

section Monotonicity

/-- A function $H : E \to \mathbb{R}$ is *nondecreasing with respect to* a proper cone $C$ if
$u - v \in C$ implies $H(v) \le H(u)$ for all $u, v \in E$. -/
def IsNondecreasing {E : Type*} [AddCommGroup E] [TopologicalSpace E] [Module ℝ E]
    (C : ProperCone ℝ E) (H : E → ℝ) : Prop :=
  ∀ ⦃u v : E⦄, u - v ∈ C → H v ≤ H u

/-- Definitional unfolding for `ProperCone.IsNondecreasing`. -/
lemma isNondecreasing_def {E : Type*} [AddCommGroup E] [TopologicalSpace E] [Module ℝ E]
    (C : ProperCone ℝ E) (H : E → ℝ) :
    C.IsNondecreasing H = ∀ ⦃u v : E⦄, u - v ∈ C → H v ≤ H u := by
  rfl

/-- Characterization of `ProperCone.IsNondecreasing`. -/
lemma isNondecreasing_iff {E : Type*} [AddCommGroup E] [TopologicalSpace E]
    [Module ℝ E] {C : ProperCone ℝ E} {H : E → ℝ} :
    C.IsNondecreasing H ↔ ∀ ⦃u v : E⦄, u - v ∈ C → H v ≤ H u := by
  rfl

/-- Every dual cone element $\lambda \in C^*$ induces a $C$-nondecreasing inner-product functional
$w \mapsto \langle \lambda, w \rangle$. -/
theorem IsNondecreasing.inner_right {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {C : ProperCone ℝ E} {lam : E} (hlam : lam ∈ ProperCone.innerDual C) :
    C.IsNondecreasing (fun w ↦ inner ℝ lam w) := by
  rw [isNondecreasing_iff]
  intro u v huv
  have hnn : 0 ≤ inner ℝ lam (u - v) := by
    rw [real_inner_comm]; exact ProperCone.mem_innerDual.mp hlam huv
  rw [inner_sub_right] at hnn; linarith

end Monotonicity

section SubadditiveDualDefs

universe u v w

variable {E : Type u} [AddCommGroup E] [TopologicalSpace E] [Module ℝ E]
  {n₁ : Type v} {n₂ : Type w}

/-- Subadditive dual feasibility for a conic mixed-integer program: $H : E \to \mathbb{R}$ is
subadditive, vanishes at $0$, is nondecreasing with respect to $C$, satisfies
$H(a_i) = -H(-a_i) = c_i$ on integer columns, and satisfies
$\bar{H}(g_j) = -\bar{H}(-g_j) = d_j$ on continuous columns. -/
def IsConicMIPSubadditiveDualFeasible (C : ProperCone ℝ E) (a : n₁ → E) (g : n₂ → E)
    (c : n₁ → ℝ) (d : n₂ → ℝ) (H : E → ℝ) : Prop :=
  Subadditive H ∧ H 0 = 0 ∧ C.IsNondecreasing H ∧
    (∀ i, H (a i) = c i ∧ -H (-a i) = c i) ∧
    (∀ j, Subadditive.upperDirDeriv H (g j) = (d j : EReal) ∧
      -Subadditive.upperDirDeriv H (-g j) = (d j : EReal))

/-- Definitional equality for `ProperCone.IsConicMIPSubadditiveDualFeasible`. -/
lemma isConicMIPSubadditiveDualFeasible_def (C : ProperCone ℝ E) (a : n₁ → E) (g : n₂ → E)
    (c : n₁ → ℝ) (d : n₂ → ℝ) (H : E → ℝ) :
    C.IsConicMIPSubadditiveDualFeasible a g c d H =
      (Subadditive H ∧ H 0 = 0 ∧ C.IsNondecreasing H ∧
        (∀ i, H (a i) = c i ∧ -H (-a i) = c i) ∧
        (∀ j, Subadditive.upperDirDeriv H (g j) = (d j : EReal) ∧
          -Subadditive.upperDirDeriv H (-g j) = (d j : EReal))) := by
  rfl

/-- Characterization of `ProperCone.IsConicMIPSubadditiveDualFeasible`. -/
lemma isConicMIPSubadditiveDualFeasible_iff {C : ProperCone ℝ E} {a : n₁ → E}
    {g : n₂ → E} {c : n₁ → ℝ} {d : n₂ → ℝ} {H : E → ℝ} :
    C.IsConicMIPSubadditiveDualFeasible a g c d H ↔
      Subadditive H ∧ H 0 = 0 ∧ C.IsNondecreasing H ∧
        (∀ i, H (a i) = c i ∧ -H (-a i) = c i) ∧
        (∀ j, Subadditive.upperDirDeriv H (g j) = (d j : EReal) ∧
          -Subadditive.upperDirDeriv H (-g j) = (d j : EReal)) := by
  rfl

/-- Extended-real optimal value $\rho^* = \sup \{ H(h) : H \text{ subadditive dual feasible} \} \in
[-\infty, +\infty]$ of the subadditive dual. -/
noncomputable def conicMIPSubadditiveDualOptVal (C : ProperCone ℝ E) (a : n₁ → E) (g : n₂ → E)
    (h : E) (c : n₁ → ℝ) (d : n₂ → ℝ) : EReal :=
  sSup ((fun H : E → ℝ ↦ (H h : EReal)) ''
    { H | C.IsConicMIPSubadditiveDualFeasible a g c d H })

/-- Definitional equality for `ProperCone.conicMIPSubadditiveDualOptVal`. -/
lemma conicMIPSubadditiveDualOptVal_def (C : ProperCone ℝ E) (a : n₁ → E) (g : n₂ → E)
    (h : E) (c : n₁ → ℝ) (d : n₂ → ℝ) :
    C.conicMIPSubadditiveDualOptVal a g h c d =
      sSup ((fun H : E → ℝ ↦ (H h : EReal)) ''
        { H | C.IsConicMIPSubadditiveDualFeasible a g c d H }) := by
  rfl

end SubadditiveDualDefs

section ContDualDefs

universe u v w

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {n₁ : Type v} {n₂ : Type w}

/-- Feasibility of the conic dual of the continuous relaxation: there exists $\lambda \in C^*$ such
that $\langle \lambda, a_i \rangle = c_i$ for all $i$ and $\langle \lambda, g_j \rangle = d_j$ for
all $j$. -/
def HasContConicDualFeasible (C : ProperCone ℝ E) (a : n₁ → E) (g : n₂ → E)
    (c : n₁ → ℝ) (d : n₂ → ℝ) : Prop :=
  ∃ lam ∈ ProperCone.innerDual C,
    (∀ i, inner ℝ lam (a i) = c i) ∧ (∀ j, inner ℝ lam (g j) = d j)

/-- Definitional equality for `ProperCone.HasContConicDualFeasible`. -/
lemma hasContConicDualFeasible_def (C : ProperCone ℝ E) (a : n₁ → E) (g : n₂ → E)
    (c : n₁ → ℝ) (d : n₂ → ℝ) :
    C.HasContConicDualFeasible a g c d =
      ∃ lam ∈ ProperCone.innerDual C,
        (∀ i, inner ℝ lam (a i) = c i) ∧ (∀ j, inner ℝ lam (g j) = d j) := by
  rfl

/-- Characterization of `ProperCone.HasContConicDualFeasible`. -/
lemma hasContConicDualFeasible_iff {C : ProperCone ℝ E} {a : n₁ → E}
    {g : n₂ → E} {c : n₁ → ℝ} {d : n₂ → ℝ} :
    C.HasContConicDualFeasible a g c d ↔
      ∃ lam ∈ ProperCone.innerDual C,
        (∀ i, inner ℝ lam (a i) = c i) ∧ (∀ j, inner ℝ lam (g j) = d j) := by
  rfl

/-- Every continuous conic dual witness $\lambda \in C^*$ satisfying $\langle \lambda, a_i \rangle
= c_i$ and $\langle \lambda, g_j \rangle = d_j$ induces a subadditive dual feasible linear
functional $w \mapsto \langle \lambda, w \rangle$. -/
theorem isConicMIPSubadditiveDualFeasible_inner {C : ProperCone ℝ E} {a : n₁ → E} {g : n₂ → E}
    {c : n₁ → ℝ} {d : n₂ → ℝ} {lam : E} (hlam : lam ∈ ProperCone.innerDual C)
    (ha : ∀ i, inner ℝ lam (a i) = c i) (hg : ∀ j, inner ℝ lam (g j) = d j) :
    C.IsConicMIPSubadditiveDualFeasible a g c d (fun w ↦ inner ℝ lam w) := by
  rw [isConicMIPSubadditiveDualFeasible_iff]
  let L : E →ₗ[ℝ] ℝ := innerₛₗ ℝ lam
  refine ⟨fun u v ↦ (inner_add_right lam u v).le, inner_zero_right lam,
    IsNondecreasing.inner_right hlam, fun i ↦ ?_, fun j ↦ ?_⟩
  · refine ⟨ha i, ?_⟩
    rw [inner_neg_right, neg_neg, ha i]
  · have hL : (fun w ↦ inner ℝ lam w) = L := rfl
    rw [hL, Subadditive.upperDirDeriv_linear, Subadditive.upperDirDeriv_linear]
    simp [L, hg j]

end ContDualDefs

section PrimalAndWeakDuality

universe u v w

variable {E : Type u} [AddCommGroup E] [TopologicalSpace E] [Module ℝ E]
  {n₁ : Type v} [Fintype n₁] {n₂ : Type w} [Fintype n₂]

/-- Primal feasible set $\{(x, y) \in \mathbb{Z}^{n_1} \times \mathbb{R}^{n_2} :
\sum_i x_i a_i + \sum_j y_j g_j - h \in C\}$ of a conic mixed-integer program in conic inequality
form. -/
def conicMIPFeasible (C : ProperCone ℝ E) (a : n₁ → E) (g : n₂ → E) (h : E) :
    Set ((n₁ → ℤ) × (n₂ → ℝ)) :=
  { p | (∑ i, (p.1 i : ℝ) • a i + ∑ j, p.2 j • g j) - h ∈ C }

/-- Definitional equality for `ProperCone.conicMIPFeasible`. -/
lemma conicMIPFeasible_def (C : ProperCone ℝ E) (a : n₁ → E) (g : n₂ → E) (h : E) :
    C.conicMIPFeasible a g h =
      { p | (∑ i, (p.1 i : ℝ) • a i + ∑ j, p.2 j • g j) - h ∈ C } := by
  rfl

/-- Membership characterization for `ProperCone.conicMIPFeasible`. -/
@[simp, grind =] lemma mem_conicMIPFeasible_iff {C : ProperCone ℝ E} {a : n₁ → E} {g : n₂ → E}
    {h : E} {p : (n₁ → ℤ) × (n₂ → ℝ)} :
    p ∈ C.conicMIPFeasible a g h ↔
      (∑ i, (p.1 i : ℝ) • a i + ∑ j, p.2 j • g j) - h ∈ C := by
  rfl

/-- Linear objective $\sum_i c_i x_i + \sum_j d_j y_j$ of a conic mixed-integer program. -/
def conicMIPObj (c : n₁ → ℝ) (d : n₂ → ℝ) (p : (n₁ → ℤ) × (n₂ → ℝ)) : ℝ :=
  ∑ i, c i * (p.1 i : ℝ) + ∑ j, d j * p.2 j

/-- Definitional equality for `ProperCone.conicMIPObj`. -/
lemma conicMIPObj_def (c : n₁ → ℝ) (d : n₂ → ℝ) (p : (n₁ → ℤ) × (n₂ → ℝ)) :
    conicMIPObj c d p = ∑ i, c i * (p.1 i : ℝ) + ∑ j, d j * p.2 j := by
  rfl

/-- Extended-real optimal value
$z^* = \inf_{(x, y) \in \mathcal{F}_{\mathrm{MIP}}} \Phi_{c, d}(x, y) \in [-\infty, +\infty]$ of a
conic mixed-integer program. -/
noncomputable def conicMIPOptVal (C : ProperCone ℝ E) (a : n₁ → E) (g : n₂ → E) (h : E)
    (c : n₁ → ℝ) (d : n₂ → ℝ) : EReal :=
  sInf ((fun p ↦ (conicMIPObj c d p : EReal)) '' C.conicMIPFeasible a g h)

/-- Definitional equality for `ProperCone.conicMIPOptVal`. -/
lemma conicMIPOptVal_def (C : ProperCone ℝ E) (a : n₁ → E) (g : n₂ → E) (h : E)
    (c : n₁ → ℝ) (d : n₂ → ℝ) :
    C.conicMIPOptVal a g h c d =
      sInf ((fun p ↦ (conicMIPObj c d p : EReal)) '' C.conicMIPFeasible a g h) := by
  rfl

/-! ### 3. Linear dual embedding and subadditive weak duality -/

private lemma subadditive_finset_sum_le {M : Type*} [AddCommMonoid M] {H : M → ℝ}
    (hH : Subadditive H) (h0 : H 0 = 0) {ι : Type*} (s : Finset ι) (f : ι → M) :
    H (∑ i ∈ s, f i) ≤ ∑ i ∈ s, H (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [h0]
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx]
    exact (hH _ _).trans (add_le_add_right ih _)

private lemma subadditive_int_smul_le {M : Type*} [AddCommGroup M] [Module ℝ M] {H : M → ℝ}
    (hH : Subadditive H) (h0 : H 0 = 0) {w : M} {c : ℝ} (hpos : H w = c) (hneg : -H (-w) = c)
    (z : ℤ) : H ((z : ℝ) • w) ≤ c * (z : ℝ) := by
  rcases le_or_gt 0 z with hz | hz
  · set k : ℕ := z.toNat
    have hk : (z : ℝ) = (k : ℝ) := by exact_mod_cast (Int.toNat_of_nonneg hz).symm
    rw [hk, Nat.cast_smul_eq_nsmul]
    rcases Nat.eq_zero_or_pos k with hk0 | hkpos
    · rw [hk0]; simp [h0]
    · exact (hH.map_nsmul_le hkpos w).trans_eq (by rw [hpos, mul_comm])
  · set k : ℕ := (-z).toNat
    have hk : (z : ℝ) = -(k : ℝ) := by
      have hk' : (-z : ℝ) = (k : ℝ) := by exact_mod_cast (Int.toNat_of_nonneg (by omega)).symm
      linarith
    have hkpos : 1 ≤ k := Int.lt_toNat.mpr (by omega)
    have hsmul : (-(k : ℝ)) • w = k • (-w) := by
      rw [neg_smul, ← smul_neg, Nat.cast_smul_eq_nsmul]
    have hneg' : H (-w) = -c := by linarith
    rw [hk, hsmul]
    exact (hH.map_nsmul_le hkpos (-w)).trans_eq (by rw [hneg']; ring)

/-- Pointwise subadditive weak duality: for every primal feasible $(x, y) \in
\mathcal{F}_{\mathrm{MIP}}(C; a, g, h)$ and every subadditive dual feasible $H : E \to \mathbb{R}$,
$H(h) \le \Phi_{c, d}(x, y)$. -/
theorem conicMIPSubadditiveDual_weak_duality {C : ProperCone ℝ E} {a : n₁ → E} {g : n₂ → E}
    {h : E} {c : n₁ → ℝ} {d : n₂ → ℝ} {p : (n₁ → ℤ) × (n₂ → ℝ)}
    (hp : p ∈ C.conicMIPFeasible a g h) {H : E → ℝ}
    (hH : C.IsConicMIPSubadditiveDualFeasible a g c d H) :
    H h ≤ conicMIPObj c d p := by
  rw [isConicMIPSubadditiveDualFeasible_iff] at hH
  rcases hH with ⟨hSub, h0, hMono, ha, hg⟩
  have hle1 : H h ≤ H (∑ i, (p.1 i : ℝ) • a i + ∑ j, p.2 j • g j) :=
    (isNondecreasing_iff.mp hMono) (mem_conicMIPFeasible_iff.mp hp)
  have hle2 := hle1.trans (hSub _ _)
  have hsumA : H (∑ i, (p.1 i : ℝ) • a i) ≤ ∑ i, c i * (p.1 i : ℝ) :=
    (subadditive_finset_sum_le hSub h0 Finset.univ _).trans
      (Finset.sum_le_sum fun i _ ↦ subadditive_int_smul_le hSub h0 (ha i).1 (ha i).2 (p.1 i))
  have hsumG : H (∑ j, p.2 j • g j) ≤ ∑ j, d j * p.2 j :=
    (subadditive_finset_sum_le hSub h0 Finset.univ _).trans
      (Finset.sum_le_sum fun j _ ↦
        Subadditive.real_smul_le_of_upperDirDeriv_eq hSub h0 (hg j).1 (hg j).2 (p.2 j))
  rw [conicMIPObj_def]; linarith

/-- Extended-real subadditive weak duality: $\rho^*(C; a, g, h, c, d) \le z^*(C; a, g, h, c, d)$. -/
theorem conicMIPSubadditiveDualOptVal_le_conicMIPOptVal (C : ProperCone ℝ E) (a : n₁ → E)
    (g : n₂ → E) (h : E) (c : n₁ → ℝ) (d : n₂ → ℝ) :
    C.conicMIPSubadditiveDualOptVal a g h c d ≤ C.conicMIPOptVal a g h c d := by
  rw [conicMIPSubadditiveDualOptVal_def, conicMIPOptVal_def]
  refine sSup_le ?_
  rintro _ ⟨H, hH, rfl⟩
  refine le_sInf ?_
  rintro _ ⟨p, hp, rfl⟩
  exact EReal.coe_le_coe_iff.mpr (conicMIPSubadditiveDual_weak_duality hp hH)

end PrimalAndWeakDuality

section StrongDualityHelpers

universe u v w

variable {E : Type u} [AddCommGroup E] [TopologicalSpace E] [Module ℝ E]
  {n₁ : Type v} [Fintype n₁] {n₂ : Type w} [Fintype n₂]

private lemma conicMIPFeasible_mono_of_mem_cone {C : ProperCone ℝ E} {a : n₁ → E} {g : n₂ → E}
    {u v : E} (huv : u - v ∈ C) :
    C.conicMIPFeasible a g u ⊆ C.conicMIPFeasible a g v := by
  intro p hp
  rw [mem_conicMIPFeasible_iff] at hp ⊢
  have hsum : (∑ i, (p.1 i : ℝ) • a i + ∑ j, p.2 j • g j) - v =
      ((∑ i, (p.1 i : ℝ) • a i + ∑ j, p.2 j • g j) - u) + (u - v) := by abel
  rw [hsum]
  exact C.add_mem hp huv

private lemma conicMIPOptVal_mono_of_mem_cone {C : ProperCone ℝ E} {a : n₁ → E} {g : n₂ → E}
    {c : n₁ → ℝ} {d : n₂ → ℝ} {u v : E} (huv : u - v ∈ C) :
    C.conicMIPOptVal a g v c d ≤ C.conicMIPOptVal a g u c d := by
  rw [conicMIPOptVal_def, conicMIPOptVal_def]
  exact sInf_le_sInf (Set.image_mono (conicMIPFeasible_mono_of_mem_cone huv))

private lemma conicMIPFeasible_add_mem {C : ProperCone ℝ E} {a : n₁ → E} {g : n₂ → E}
    {u v : E} {p q : (n₁ → ℤ) × (n₂ → ℝ)} (hp : p ∈ C.conicMIPFeasible a g u)
    (hq : q ∈ C.conicMIPFeasible a g v) :
    p + q ∈ C.conicMIPFeasible a g (u + v) := by
  rw [mem_conicMIPFeasible_iff] at hp hq ⊢
  have hsum : (∑ i, ((p + q).1 i : ℝ) • a i + ∑ j, (p + q).2 j • g j) - (u + v) =
      ((∑ i, (p.1 i : ℝ) • a i + ∑ j, p.2 j • g j) - u) +
      ((∑ i, (q.1 i : ℝ) • a i + ∑ j, q.2 j • g j) - v) := by
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Int.cast_add, add_smul,
      Finset.sum_add_distrib]
    abel
  rw [hsum]
  exact C.add_mem hp hq

private lemma conicMIPOptVal_add_le {C : ProperCone ℝ E} {a : n₁ → E} {g : n₂ → E}
    {c : n₁ → ℝ} {d : n₂ → ℝ} {u v : E}
    (hu_ne : (C.conicMIPFeasible a g u).Nonempty)
    (hv_ne : (C.conicMIPFeasible a g v).Nonempty)
    (hu_bot : C.conicMIPOptVal a g u c d ≠ ⊥)
    (hv_bot : C.conicMIPOptVal a g v c d ≠ ⊥)
    (huv_bot : C.conicMIPOptVal a g (u + v) c d ≠ ⊥) :
    (C.conicMIPOptVal a g (u + v) c d).toReal ≤
      (C.conicMIPOptVal a g u c d).toReal + (C.conicMIPOptVal a g v c d).toReal := by
  have hu_top : C.conicMIPOptVal a g u c d ≠ ⊤ := by
    obtain ⟨p, hp⟩ := hu_ne
    rw [conicMIPOptVal_def]
    exact ((sInf_le (Set.mem_image_of_mem _ hp)).trans_lt (EReal.coe_lt_top _)).ne
  have hv_top : C.conicMIPOptVal a g v c d ≠ ⊤ := by
    obtain ⟨q, hq⟩ := hv_ne
    rw [conicMIPOptVal_def]
    exact ((sInf_le (Set.mem_image_of_mem _ hq)).trans_lt (EReal.coe_lt_top _)).ne
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hlt_u : C.conicMIPOptVal a g u c d <
      (((C.conicMIPOptVal a g u c d).toReal + ε / 2 : ℝ) : EReal) := by
    rw [← EReal.coe_toReal hu_top hu_bot, EReal.coe_lt_coe_iff]
    change (C.conicMIPOptVal a g u c d).toReal < (C.conicMIPOptVal a g u c d).toReal + ε / 2
    linarith
  have hlt_v : C.conicMIPOptVal a g v c d <
      (((C.conicMIPOptVal a g v c d).toReal + ε / 2 : ℝ) : EReal) := by
    rw [← EReal.coe_toReal hv_top hv_bot, EReal.coe_lt_coe_iff]
    change (C.conicMIPOptVal a g v c d).toReal < (C.conicMIPOptVal a g v c d).toReal + ε / 2
    linarith
  have hlt_u' : sInf ((fun p ↦ (conicMIPObj c d p : EReal)) '' C.conicMIPFeasible a g u) <
      (((C.conicMIPOptVal a g u c d).toReal + ε / 2 : ℝ) : EReal) := by
    rwa [← conicMIPOptVal_def]
  have hlt_v' : sInf ((fun p ↦ (conicMIPObj c d p : EReal)) '' C.conicMIPFeasible a g v) <
      (((C.conicMIPOptVal a g v c d).toReal + ε / 2 : ℝ) : EReal) := by
    rwa [← conicMIPOptVal_def]
  obtain ⟨_, ⟨p, hp, rfl⟩, hp_lt⟩ := sInf_lt_iff.mp hlt_u'
  obtain ⟨_, ⟨q, hq, rfl⟩, hq_lt⟩ := sInf_lt_iff.mp hlt_v'
  rw [EReal.coe_lt_coe_iff] at hp_lt hq_lt
  have huv_le : C.conicMIPOptVal a g (u + v) c d ≤ (conicMIPObj c d (p + q) : EReal) := by
    rw [conicMIPOptVal_def]
    exact sInf_le (Set.mem_image_of_mem _ (conicMIPFeasible_add_mem hp hq))
  have huv_real : (C.conicMIPOptVal a g (u + v) c d).toReal ≤ conicMIPObj c d (p + q) := by
    have h1 := EReal.toReal_le_toReal huv_le huv_bot (EReal.coe_ne_top _)
    simpa using h1
  have hobj_add : conicMIPObj c d (p + q) = conicMIPObj c d p + conicMIPObj c d q := by
    simp only [conicMIPObj_def, Prod.fst_add, Prod.snd_add, Pi.add_apply, Int.cast_add, mul_add,
      Finset.sum_add_distrib]
    ring
  rw [hobj_add] at huv_real
  linarith

end StrongDualityHelpers

section StrongDuality

universe u v w

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {n₁ : Type v} [Fintype n₁] {n₂ : Type w} [Fintype n₂]

/-! ### 4. Strong subadditive duality for conic mixed-integer programs (Kocuk–Morán, 2019) -/

/-- **Strong subadditive duality for conic mixed-integer programs** (B. Kocuk and D. A. Morán R.,
*SIAM Journal on Optimization* 29(3):2320–2336, 2019, Theorem 1 and Corollary 1): whenever the
conic mixed-integer program over a proper cone $C \subseteq E$ in a Hilbert space is primal feasible
and the conic dual of its continuous relaxation is feasible, there exists a subadditive dual
feasible function $H : E \to \mathbb{R}$ attaining $H(h) = z^*(C; a, g, h, c, d)$. -/
theorem exists_optimal_conicMIPSubadditiveDual {C : ProperCone ℝ E}
    {a : n₁ → E} {g : n₂ → E} {h : E} {c : n₁ → ℝ} {d : n₂ → ℝ}
    (hfeas : (C.conicMIPFeasible a g h).Nonempty) (hdual : C.HasContConicDualFeasible a g c d) :
    ∃ H : E → ℝ, C.IsConicMIPSubadditiveDualFeasible a g c d H ∧
      (H h : EReal) = C.conicMIPOptVal a g h c d := by
  classical
  obtain ⟨lam, hlam, ha, hg⟩ := hdual
  have hlin := isConicMIPSubadditiveDualFeasible_inner hlam ha hg
  have hz_ge : ∀ w, ((inner ℝ lam w : ℝ) : EReal) ≤ C.conicMIPOptVal a g w c d := by
    intro w; rw [conicMIPOptVal_def]; refine le_sInf ?_
    rintro _ ⟨p, hp, rfl⟩
    exact EReal.coe_le_coe_iff.mpr (conicMIPSubadditiveDual_weak_duality hp hlin)
  have hz_ne_bot : ∀ w, C.conicMIPOptVal a g w c d ≠ ⊥ := fun w hw ↦ by
    have hle := hz_ge w
    rw [hw] at hle
    exact EReal.coe_ne_bot _ (le_bot_iff.mp hle)
  have hz_ne_top_of_feas : ∀ w, (C.conicMIPFeasible a g w).Nonempty →
      C.conicMIPOptVal a g w c d ≠ ⊤ := by
    rintro w ⟨p, hp⟩
    rw [conicMIPOptVal_def]
    exact ((sInf_le (Set.mem_image_of_mem _ hp)).trans_lt (EReal.coe_lt_top _)).ne
  have hz_real_ge : ∀ w, (C.conicMIPFeasible a g w).Nonempty →
      inner ℝ lam w ≤ (C.conicMIPOptVal a g w c d).toReal := by
    intro w hw
    have hle := hz_ge w
    rw [← EReal.coe_toReal (hz_ne_top_of_feas w hw) (hz_ne_bot w), EReal.coe_le_coe_iff] at hle
    exact hle
  let M : ℝ := (C.conicMIPOptVal a g h c d).toReal - inner ℝ lam h
  have hM_nn : 0 ≤ M := sub_nonneg.mpr (hz_real_ge h hfeas)
  let psi : E → ℝ := fun w ↦
    if (C.conicMIPFeasible a g w).Nonempty then
      min M ((C.conicMIPOptVal a g w c d).toReal - inner ℝ lam w)
    else M
  let H : E → ℝ := fun w ↦ inner ℝ lam w + psi w
  have hpsi_nn : ∀ w, 0 ≤ psi w := by
    intro w; dsimp only [psi]; split_ifs with hw
    · exact le_min hM_nn (sub_nonneg.mpr (hz_real_ge w hw))
    · exact hM_nn
  have hpsi_le_M : ∀ w, psi w ≤ M := by
    intro w; dsimp only [psi]; split_ifs
    · exact min_le_left _ _
    · exact le_rfl
  have hpsi_le_diff : ∀ w, (C.conicMIPFeasible a g w).Nonempty →
      psi w ≤ (C.conicMIPOptVal a g w c d).toReal - inner ℝ lam w := by
    intro w hw; dsimp only [psi]; simp only [hw, ↓reduceIte]; exact min_le_right _ _
  have hH_le_opt : ∀ w, (C.conicMIPFeasible a g w).Nonempty →
      H w ≤ (C.conicMIPOptVal a g w c d).toReal := fun w hw ↦ by
    dsimp only [H]; linarith [hpsi_le_diff w hw]
  have hH_eq_of_feas_le : ∀ (w : E) (p : (n₁ → ℤ) × (n₂ → ℝ)),
      p ∈ C.conicMIPFeasible a g w → conicMIPObj c d p = inner ℝ lam w → H w = inner ℝ lam w := by
    intro w p hp hobj
    have hw_ne : (C.conicMIPFeasible a g w).Nonempty := ⟨p, hp⟩
    have hopt_le : (C.conicMIPOptVal a g w c d).toReal ≤ inner ℝ lam w := by
      have hle : C.conicMIPOptVal a g w c d ≤ (conicMIPObj c d p : EReal) := by
        rw [conicMIPOptVal_def]; exact sInf_le (Set.mem_image_of_mem _ hp)
      rw [← EReal.coe_toReal (hz_ne_top_of_feas w hw_ne) (hz_ne_bot w),
        EReal.coe_le_coe_iff] at hle
      linarith
    have hpsi0 : psi w = 0 :=
      le_antisymm ((hpsi_le_diff w hw_ne).trans (by linarith)) (hpsi_nn w)
    dsimp only [H]; linarith
  have h0_feas : (0 : (n₁ → ℤ) × (n₂ → ℝ)) ∈ C.conicMIPFeasible a g 0 := by
    rw [mem_conicMIPFeasible_iff]; simp
  have hH0 : H 0 = 0 := by
    have h := hH_eq_of_feas_le 0 0 h0_feas (by simp [conicMIPObj_def])
    simpa using h
  have hH_sub : Subadditive H := by
    intro u v
    by_cases hu_feas : (C.conicMIPFeasible a g u).Nonempty
    · by_cases hv_feas : (C.conicMIPFeasible a g v).Nonempty
      · by_cases hu_cap : psi u = M
        · have huv_le : H (u + v) ≤ inner ℝ lam (u + v) + M := by
            dsimp only [H]; linarith [hpsi_le_M (u + v)]
          have hu_eq : H u = inner ℝ lam u + M := by dsimp only [H]; linarith
          have hv_ge : inner ℝ lam v ≤ H v := by dsimp only [H]; linarith [hpsi_nn v]
          rw [inner_add_right] at huv_le; linarith
        · by_cases hv_cap : psi v = M
          · have huv_le : H (u + v) ≤ inner ℝ lam (u + v) + M := by
              dsimp only [H]; linarith [hpsi_le_M (u + v)]
            have hv_eq : H v = inner ℝ lam v + M := by dsimp only [H]; linarith
            have hu_ge : inner ℝ lam u ≤ H u := by dsimp only [H]; linarith [hpsi_nn u]
            rw [inner_add_right] at huv_le; linarith
          · have hu_eq : psi u = (C.conicMIPOptVal a g u c d).toReal - inner ℝ lam u := by
              dsimp only [psi] at hu_cap ⊢; simp only [hu_feas, ↓reduceIte] at hu_cap ⊢
              exact (min_choice M _).resolve_left hu_cap
            have hv_eq : psi v = (C.conicMIPOptVal a g v c d).toReal - inner ℝ lam v := by
              dsimp only [psi] at hv_cap ⊢; simp only [hv_feas, ↓reduceIte] at hv_cap ⊢
              exact (min_choice M _).resolve_left hv_cap
            have huv_feas : (C.conicMIPFeasible a g (u + v)).Nonempty := by
              obtain ⟨p, hp⟩ := hu_feas; obtain ⟨q, hq⟩ := hv_feas
              exact ⟨p + q, conicMIPFeasible_add_mem hp hq⟩
            have hle_uv := conicMIPOptVal_add_le hu_feas hv_feas
              (hz_ne_bot u) (hz_ne_bot v) (hz_ne_bot (u + v))
            have hHuv := hH_le_opt (u + v) huv_feas
            dsimp only [H] at hHuv ⊢; linarith
      · have hv_eq : H v = inner ℝ lam v + M := by
          dsimp only [H, psi]; simp [hv_feas]
        have huv_le : H (u + v) ≤ inner ℝ lam (u + v) + M := by
          dsimp only [H]; linarith [hpsi_le_M (u + v)]
        have hu_ge : inner ℝ lam u ≤ H u := by dsimp only [H]; linarith [hpsi_nn u]
        rw [inner_add_right] at huv_le; linarith
    · have hu_eq : H u = inner ℝ lam u + M := by
        dsimp only [H, psi]; simp [hu_feas]
      have huv_le : H (u + v) ≤ inner ℝ lam (u + v) + M := by
        dsimp only [H]; linarith [hpsi_le_M (u + v)]
      have hv_ge : inner ℝ lam v ≤ H v := by dsimp only [H]; linarith [hpsi_nn v]
      rw [inner_add_right] at huv_le; linarith
  have hH_mono : C.IsNondecreasing H := by
    rw [isNondecreasing_iff]; intro u v huv
    have hlam_uv : inner ℝ lam v ≤ inner ℝ lam u :=
      isNondecreasing_iff.mp (IsNondecreasing.inner_right hlam) huv
    have hfeas_sub : C.conicMIPFeasible a g u ⊆ C.conicMIPFeasible a g v :=
      conicMIPFeasible_mono_of_mem_cone huv
    dsimp only [H, psi]
    by_cases hu_feas : (C.conicMIPFeasible a g u).Nonempty
    · have hv_feas : (C.conicMIPFeasible a g v).Nonempty := hu_feas.mono hfeas_sub
      simp only [hu_feas, hv_feas, ↓reduceIte]
      have hz_mono : C.conicMIPOptVal a g v c d ≤ C.conicMIPOptVal a g u c d :=
        conicMIPOptVal_mono_of_mem_cone huv
      have hz_real_mono : (C.conicMIPOptVal a g v c d).toReal ≤
          (C.conicMIPOptVal a g u c d).toReal :=
        EReal.toReal_le_toReal hz_mono (hz_ne_bot v) (hz_ne_top_of_feas u hu_feas)
      rcases min_choice M ((C.conicMIPOptVal a g u c d).toReal - inner ℝ lam u) with hu | hu <;>
        rw [hu]
      · linarith [min_le_left M ((C.conicMIPOptVal a g v c d).toReal - inner ℝ lam v)]
      · linarith [min_le_right M ((C.conicMIPOptVal a g v c d).toReal - inner ℝ lam v)]
    · simp only [hu_feas, ↓reduceIte]
      split_ifs
      · linarith [min_le_left M ((C.conicMIPOptVal a g v c d).toReal - inner ℝ lam v)]
      · linarith
  have hH_int : ∀ i : n₁, H (a i) = c i ∧ -H (-a i) = c i := fun i ↦ by
    have hp_pos : (Pi.single i (1 : ℤ), (0 : n₂ → ℝ)) ∈ C.conicMIPFeasible a g (a i) := by
      rw [mem_conicMIPFeasible_iff]
      simp [Pi.single_apply, sub_self]
    have hp_neg : (Pi.single i (-1 : ℤ), (0 : n₂ → ℝ)) ∈ C.conicMIPFeasible a g (-a i) := by
      rw [mem_conicMIPFeasible_iff]
      simp [Pi.single_apply]
    have hpos := hH_eq_of_feas_le (a i) (Pi.single i 1, 0) hp_pos (by
      simp [conicMIPObj_def, Pi.single_apply, ha i])
    have hneg := hH_eq_of_feas_le (-a i) (Pi.single i (-1), 0) hp_neg (by
      simp [conicMIPObj_def, Pi.single_apply, inner_neg_right, ha i])
    rw [ha i] at hpos
    rw [inner_neg_right, ha i] at hneg
    exact ⟨hpos, by linarith⟩
  have hH_ray : ∀ (j : n₂) (t : ℝ), H (t • g j) = t * d j := fun j t ↦ by
    have hp_t : ((0 : n₁ → ℤ), Pi.single j t) ∈ C.conicMIPFeasible a g (t • g j) := by
      rw [mem_conicMIPFeasible_iff]; simp [Pi.single_apply]
    have h := hH_eq_of_feas_le (t • g j) (0, Pi.single j t) hp_t (by
      simp [conicMIPObj_def, Pi.single_apply, real_inner_smul_right, hg j, mul_comm])
    rwa [real_inner_smul_right, hg j] at h
  have hH_cont : ∀ j : n₂, Subadditive.upperDirDeriv H (g j) = (d j : EReal) ∧
      -Subadditive.upperDirDeriv H (-g j) = (d j : EReal) := fun j ↦ by
    have hpos_ev : (fun δ : ℝ ↦ ((H (δ • g j) / δ : ℝ) : EReal)) =ᶠ[𝓝[>] (0 : ℝ)]
        fun _ ↦ (d j : EReal) := by
      filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
      rw [hH_ray j δ, mul_div_cancel_left₀ _ hδ.ne']
    have hneg_ev : (fun δ : ℝ ↦ ((H (δ • (-g j)) / δ : ℝ) : EReal)) =ᶠ[𝓝[>] (0 : ℝ)]
        fun _ ↦ ((-d j : ℝ) : EReal) := by
      filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
      rw [smul_neg, ← neg_smul, hH_ray j (-δ), neg_mul, neg_div, mul_div_cancel_left₀ _ hδ.ne']
    refine ⟨?_, ?_⟩
    · rw [Subadditive.upperDirDeriv_def, Filter.limsup_congr hpos_ev, Filter.limsup_const]
    · rw [Subadditive.upperDirDeriv_def, Filter.limsup_congr hneg_ev, Filter.limsup_const,
        ← EReal.coe_neg, neg_neg]
  refine ⟨H, isConicMIPSubadditiveDualFeasible_iff.mpr ⟨hH_sub, hH0, hH_mono, hH_int, hH_cont⟩,
    ?_⟩
  have hHh : H h = (C.conicMIPOptVal a g h c d).toReal := by
    dsimp only [H, psi]; simp only [hfeas, ↓reduceIte]
    rw [min_eq_right (le_refl M)]
    dsimp only [M]
    ring
  rw [hHh, EReal.coe_toReal (hz_ne_top_of_feas h hfeas) (hz_ne_bot h)]

/-- **Zero subadditive duality gap for conic mixed-integer programs**: under primal feasibility and
continuous conic dual feasibility, $\rho^*(C; a, g, h, c, d) = z^*(C; a, g, h, c, d)$. -/
theorem conicMIPSubadditiveDualOptVal_eq_conicMIPOptVal
    {C : ProperCone ℝ E} {a : n₁ → E} {g : n₂ → E} {h : E}
    {c : n₁ → ℝ} {d : n₂ → ℝ} (hfeas : (C.conicMIPFeasible a g h).Nonempty)
    (hdual : C.HasContConicDualFeasible a g c d) :
    C.conicMIPSubadditiveDualOptVal a g h c d = C.conicMIPOptVal a g h c d := by
  obtain ⟨H, hH, hval⟩ := exists_optimal_conicMIPSubadditiveDual hfeas hdual
  refine le_antisymm (conicMIPSubadditiveDualOptVal_le_conicMIPOptVal C a g h c d) ?_
  rw [← hval, conicMIPSubadditiveDualOptVal_def]
  exact le_sSup ⟨H, hH, rfl⟩

end StrongDuality

/-! ### 5. Unconditional base cases and hypothesis sharpness under standard Lean axioms -/

section LinearBaseCase

universe u v w

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {n₁ : Type v} [Fintype n₁] {n₂ : Type w} [Fintype n₂]

/-- Unconditional zero-integrality-gap base case: whenever a primal feasible point $p$ and a
continuous conic dual witness $\lambda \in C^*$ satisfy $\langle \lambda, h \rangle =
\Phi_{c, d}(p)$, the linear functional $w \mapsto \langle \lambda, w \rangle$ attains strong
subadditive duality without assuming finite dimensionality. -/
theorem exists_optimal_conicMIPSubadditiveDual_of_int_feasible {C : ProperCone ℝ E} {a : n₁ → E}
    {g : n₂ → E} {h : E} {c : n₁ → ℝ} {d : n₂ → ℝ} {p : (n₁ → ℤ) × (n₂ → ℝ)}
    (hp : p ∈ C.conicMIPFeasible a g h) {lam : E} (hlam : lam ∈ ProperCone.innerDual C)
    (ha : ∀ i, inner ℝ lam (a i) = c i) (hg : ∀ j, inner ℝ lam (g j) = d j)
    (heq : inner ℝ lam h = conicMIPObj c d p) :
    C.IsConicMIPSubadditiveDualFeasible a g c d (fun w ↦ inner ℝ lam w) ∧
      ((inner ℝ lam h : ℝ) : EReal) = C.conicMIPOptVal a g h c d ∧
      C.conicMIPSubadditiveDualOptVal a g h c d = C.conicMIPOptVal a g h c d := by
  have hfeasH := isConicMIPSubadditiveDualFeasible_inner hlam ha hg
  have hprimal_le : C.conicMIPOptVal a g h c d ≤ (conicMIPObj c d p : EReal) := by
    rw [conicMIPOptVal_def]
    exact sInf_le ⟨p, hp, rfl⟩
  have hdual_ge : ((inner ℝ lam h : ℝ) : EReal) ≤ C.conicMIPSubadditiveDualOptVal a g h c d := by
    rw [conicMIPSubadditiveDualOptVal_def]
    exact le_sSup ⟨fun w ↦ inner ℝ lam w, hfeasH, rfl⟩
  have hweak := conicMIPSubadditiveDualOptVal_le_conicMIPOptVal C a g h c d
  have hopt : ((inner ℝ lam h : ℝ) : EReal) = C.conicMIPOptVal a g h c d := by
    refine le_antisymm (hdual_ge.trans hweak) ?_
    rwa [heq]
  exact ⟨hfeasH, hopt, le_antisymm hweak (hopt ▸ hdual_ge)⟩

end LinearBaseCase

section BaseCasesAndSharpness

/-- Unconditional nonlinear ceiling-rounding base case with strict integrality gap: for the
1-dimensional pure-integer conic program $\inf \{ x_0 \in \mathbb{Z} : x_0 - 1/2 \ge 0 \}$ over
`nonnegOrthant (Fin 1)`, the ceiling functional $H(w) = \lceil w_0 \rceil$ is subadditive dual
feasible and attains $H(1/2) = \rho^* = z^* = 1 > 1/2$. -/
theorem nonnegOrthant_ceil_strong_conicMIPSubadditiveDual :
    let C := ProperCone.nonnegOrthant (Fin 1)
    let a : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
    let g : Fin 0 → EuclideanSpace ℝ (Fin 1) := Fin.elim0
    let h : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 / 2 : ℝ))
    let c : Fin 1 → ℝ := fun _ ↦ 1
    let d : Fin 0 → ℝ := Fin.elim0
    let H : EuclideanSpace ℝ (Fin 1) → ℝ := fun w ↦ (⌈w.ofLp 0⌉ : ℝ)
    C.IsRegular ∧ (C.conicMIPFeasible a g h).Nonempty ∧ C.HasContConicDualFeasible a g c d ∧
      C.IsConicMIPSubadditiveDualFeasible a g c d H ∧
      (H h : EReal) = C.conicMIPOptVal a g h c d ∧
      C.conicMIPSubadditiveDualOptVal a g h c d = (1 : EReal) ∧
      ((1 / 2 : ℝ) : EReal) < C.conicMIPOptVal a g h c d := by
  intro C a g h c d H
  have hreg : C.IsRegular := ProperCone.isRegular_nonnegOrthant (Fin 1)
  let p₁ : (Fin 1 → ℤ) × (Fin 0 → ℝ) := (fun _ ↦ 1, Fin.elim0)
  have hp₁ : p₁ ∈ C.conicMIPFeasible a g h := by
    rw [mem_conicMIPFeasible_iff, ProperCone.mem_nonnegOrthant_iff]
    intro i; fin_cases i
    simp only [Fin.sum_univ_one, Fin.sum_univ_zero, add_zero, a, h, p₁]
    norm_num
  have hdual_cont : C.HasContConicDualFeasible a g c d := by
    rw [hasContConicDualFeasible_iff]
    refine ⟨a 0, ?_, fun i ↦ ?_, fun j ↦ Fin.elim0 j⟩
    · rw [(ProperCone.isSelfDual_nonnegOrthant (Fin 1)).innerDual_eq,
        ProperCone.mem_nonnegOrthant_iff]
      intro i; simp [a]
    · fin_cases i; rw [PiLp.inner_apply]; simp [a, c]
  have hH_feas : C.IsConicMIPSubadditiveDualFeasible a g c d H := by
    rw [isConicMIPSubadditiveDualFeasible_iff]
    refine ⟨fun u v ↦ ?_, ?_, ?_, fun i ↦ ?_, fun j ↦ Fin.elim0 j⟩
    · dsimp [H]
      exact_mod_cast Int.ceil_add_le (u.ofLp 0) (v.ofLp 0)
    · simp [H]
    · rw [isNondecreasing_iff]
      intro u v huv
      rw [ProperCone.mem_nonnegOrthant_iff] at huv
      have huv0 : v.ofLp 0 ≤ u.ofLp 0 := by
        have := huv 0; simp at this; linarith
      dsimp [H]; exact_mod_cast Int.ceil_le_ceil huv0
    · fin_cases i
      refine ⟨by simp [H, a, c], ?_⟩
      dsimp [H, a, c]
      have hc : (⌈(-1 : ℝ)⌉ : ℤ) = -1 := Int.ceil_eq_iff.mpr ⟨by norm_num, by norm_num⟩
      rw [hc]; norm_num
  have hHh : H h = 1 := by
    dsimp [H, h]
    have hc : (⌈(1 / 2 : ℝ)⌉ : ℤ) = 1 :=
      Int.ceil_eq_iff.mpr ⟨by norm_num, by norm_num⟩
    exact_mod_cast hc
  have hopt : C.conicMIPOptVal a g h c d = (1 : EReal) := by
    rw [conicMIPOptVal_def]
    refine le_antisymm ?_ ?_
    · refine (sInf_le (Set.mem_image_of_mem _ hp₁)).trans_eq ?_
      simp [conicMIPObj_def, c, d, p₁]
    · refine le_sInf ?_
      rintro _ ⟨p, hp, rfl⟩
      have hweak := conicMIPSubadditiveDual_weak_duality hp hH_feas
      rw [hHh] at hweak
      exact EReal.coe_le_coe_iff.mpr hweak
  have hrho : C.conicMIPSubadditiveDualOptVal a g h c d = (1 : EReal) := by
    refine le_antisymm
      ((conicMIPSubadditiveDualOptVal_le_conicMIPOptVal C a g h c d).trans_eq hopt) ?_
    have hle : (H h : EReal) ≤ C.conicMIPSubadditiveDualOptVal a g h c d := by
      rw [conicMIPSubadditiveDualOptVal_def]
      exact le_sSup (Set.mem_image_of_mem _ hH_feas)
    rwa [hHh, EReal.coe_one] at hle
  refine ⟨hreg, ⟨p₁, hp₁⟩, hdual_cont, hH_feas, ?_, hrho, ?_⟩
  · rw [hHh, EReal.coe_one, hopt]
  · rw [hopt]; exact_mod_cast (by norm_num : (1 / 2 : ℝ) < 1)

/-- Sharpness of `HasContConicDualFeasible`: on `nonnegOrthant (Fin 1)` with $a_0 = 1$, $c_0 = -1$,
and $h = 0$, the cone is regular and the primal is feasible with $z^* = -\infty$, yet no
subadditive dual feasible function exists and no real-valued $H$ satisfies $H(h) = z^*$. -/
theorem not_exists_conicMIPSubadditiveDualFeasible_of_unbounded :
    let C := ProperCone.nonnegOrthant (Fin 1)
    let a : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
    let g : Fin 0 → EuclideanSpace ℝ (Fin 1) := Fin.elim0
    let h : EuclideanSpace ℝ (Fin 1) := 0
    let c : Fin 1 → ℝ := fun _ ↦ -1
    let d : Fin 0 → ℝ := Fin.elim0
    C.IsRegular ∧ (C.conicMIPFeasible a g h).Nonempty ∧ ¬ C.HasContConicDualFeasible a g c d ∧
      C.conicMIPOptVal a g h c d = ⊥ ∧
      (¬ ∃ H : EuclideanSpace ℝ (Fin 1) → ℝ, C.IsConicMIPSubadditiveDualFeasible a g c d H) ∧
      (¬ ∃ H : EuclideanSpace ℝ (Fin 1) → ℝ, (H h : EReal) = C.conicMIPOptVal a g h c d) := by
  intro C a g h c d
  have hreg : C.IsRegular := ProperCone.isRegular_nonnegOrthant (Fin 1)
  let p₀ : (Fin 1 → ℤ) × (Fin 0 → ℝ) := (0, Fin.elim0)
  have hp₀ : p₀ ∈ C.conicMIPFeasible a g h := by
    rw [mem_conicMIPFeasible_iff]; simp [a, g, h, p₀]
  have hnodual : ¬ C.HasContConicDualFeasible a g c d := by
    rw [hasContConicDualFeasible_iff]
    rintro ⟨lam, hlam, ha, _⟩
    rw [(ProperCone.isSelfDual_nonnegOrthant (Fin 1)).innerDual_eq,
      ProperCone.mem_nonnegOrthant_iff] at hlam
    have h0 := hlam 0
    have ha0 := ha 0
    rw [PiLp.inner_apply] at ha0
    simp [a, c] at ha0
    linarith
  have hbot : C.conicMIPOptVal a g h c d = ⊥ := by
    rw [conicMIPOptVal_def, eq_bot_iff]
    refine le_of_forall_gt_imp_ge_of_dense fun u hu ↦ ?_
    cases u with
    | bot => exact (lt_irrefl ⊥ hu).elim
    | top => exact (sInf_le (Set.mem_image_of_mem _ hp₀)).trans le_top
    | coe r =>
      let k : ℕ := ⌈-r⌉₊ + 1
      let pk : (Fin 1 → ℤ) × (Fin 0 → ℝ) := (fun _ ↦ (k : ℤ), Fin.elim0)
      have hpk : pk ∈ C.conicMIPFeasible a g h := by
        rw [mem_conicMIPFeasible_iff, ProperCone.mem_nonnegOrthant_iff]
        intro i; fin_cases i
        simp only [Fin.sum_univ_one, Fin.sum_univ_zero, add_zero, sub_zero, a, h, pk,
          WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, mul_one]
        positivity
      refine (sInf_le (Set.mem_image_of_mem _ hpk)).trans ?_
      simp only [conicMIPObj_def, Fin.sum_univ_one, Fin.sum_univ_zero, add_zero, c, pk,
        Int.cast_natCast, EReal.coe_le_coe_iff]
      have hkr : -r ≤ (⌈-r⌉₊ : ℝ) := Nat.le_ceil (-r)
      push_cast [k]; linarith
  have hnoH : ¬ ∃ H : EuclideanSpace ℝ (Fin 1) → ℝ,
      C.IsConicMIPSubadditiveDualFeasible a g c d H := by
    rintro ⟨H, hH⟩
    rw [isConicMIPSubadditiveDualFeasible_iff] at hH
    rcases hH with ⟨_, h0, hMono, ha, _⟩
    have ha0_mem : a 0 - 0 ∈ C := by
      rw [sub_zero, ProperCone.mem_nonnegOrthant_iff]; intro i; simp [a]
    have hle : H 0 ≤ H (a 0) := (isNondecreasing_iff.mp hMono) ha0_mem
    have ha0_eq : H (a 0) = -1 := (ha 0).1
    linarith
  refine ⟨hreg, ⟨p₀, hp₀⟩, hnodual, hbot, hnoH, ?_⟩
  rintro ⟨H, hEq⟩
  rw [hbot] at hEq
  exact EReal.coe_ne_bot (H h) hEq

/-- Sharpness of `(C.conicMIPFeasible a g h).Nonempty`: whenever the primal feasible set is empty,
$z^*(C; a, g, h, c, d) = +\infty$, so no real-valued $H : E \to \mathbb{R}$ can satisfy
$(H(h) : \mathrm{EReal}) = z^*(C; a, g, h, c, d)$, even when $C$ is regular and the continuous
conic dual is feasible. -/
theorem not_exists_optimal_conicMIPSubadditiveDual_of_infeasible :
    let C := ProperCone.nonnegOrthant (Fin 1)
    let a : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let g : Fin 0 → EuclideanSpace ℝ (Fin 1) := Fin.elim0
    let h : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
    let c : Fin 1 → ℝ := fun _ ↦ 0
    let d : Fin 0 → ℝ := Fin.elim0
    C.IsRegular ∧ C.HasContConicDualFeasible a g c d ∧ C.conicMIPFeasible a g h = ∅ ∧
      C.conicMIPOptVal a g h c d = ⊤ ∧
      ¬ ∃ H : EuclideanSpace ℝ (Fin 1) → ℝ, (H h : EReal) = C.conicMIPOptVal a g h c d := by
  intro C a g h c d
  have hreg : C.IsRegular := ProperCone.isRegular_nonnegOrthant (Fin 1)
  have hdual : C.HasContConicDualFeasible a g c d := by
    rw [hasContConicDualFeasible_iff]
    exact ⟨0, ProperCone.mem_innerDual.mpr (by simp), fun _ ↦ by simp [a, c], fun j ↦ Fin.elim0 j⟩
  have hemp : C.conicMIPFeasible a g h = ∅ := by
    ext p; simp only [mem_conicMIPFeasible_iff, mem_empty_iff_false, iff_false]
    rw [ProperCone.mem_nonnegOrthant_iff]
    intro hp
    have h0 := hp 0
    simp [a, g, h] at h0
    linarith
  have htop : C.conicMIPOptVal a g h c d = ⊤ := by
    rw [conicMIPOptVal_def, hemp, image_empty, sInf_empty]
  refine ⟨hreg, hdual, hemp, htop, ?_⟩
  rintro ⟨H, hEq⟩
  rw [htop] at hEq
  exact EReal.coe_ne_top (H h) hEq

end BaseCasesAndSharpness

end ProperCone
