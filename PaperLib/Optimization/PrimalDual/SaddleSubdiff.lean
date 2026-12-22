/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.VariationalAnalysis.ProximalCalculus
public import Mathlib.Analysis.InnerProductSpace.ProdL2

import TauCeti.Analysis.Convex.EffectiveDomain.Basic

/-!
# Saddle-Point Subdifferentials, Cesàro Averages, and Smooth-Convex Bridges

Foundation for primal–dual splitting methods: Cesàro (ergodic) averages in real modules,
constrained and unconstrained saddle-point subdifferentials, extended-real structured saddle
Lagrangians and subdifferentials with affine-bilinear shift calculus, smooth-plus-nonsmooth convex
Fermat optimality, the smooth-convex three-point inequality, and concrete non-vacuity witnesses on
`EuclideanSpace ℝ (Fin 2)`.

## Main declarations

* `PaperLib.Optimization.cesaroAvg`, `PaperLib.Optimization.cesaroAvg_def`,
  `PaperLib.Optimization.cesaroAvg_zero`, `PaperLib.Optimization.cesaroAvg_one`,
  `PaperLib.Optimization.cesaroAvg_eq_sum_range`, `PaperLib.Optimization.ofLp_fst_cesaroAvg`,
  `PaperLib.Optimization.ofLp_snd_cesaroAvg`, `PaperLib.Optimization.linearMap_cesaroAvg`,
  `PaperLib.Optimization.cesaroAvg_mem_of_convex`,
  `PaperLib.Optimization.cesaroAvg_mem_of_convex_succ`,
  `PaperLib.Optimization.convexOn_cesaroAvg_le`, `PaperLib.Optimization.concaveOn_le_cesaroAvg`,
  `PaperLib.Optimization.ereal_cesaroAvg_le_of_convex_epigraph`: Cesàro averages and finite Jensen
  inequalities for convex, concave, and extended-real convex functions.
* `PaperLib.Optimization.constrainedSaddleSubdiff`,
  `PaperLib.Optimization.mem_constrainedSaddleSubdiff_iff`,
  `PaperLib.Optimization.mem_of_mem_constrainedSaddleSubdiff`,
  `PaperLib.Optimization.gap_le_inner_of_mem_constrainedSaddleSubdiff`,
  `PaperLib.Optimization.saddleSubdiff`, `PaperLib.Optimization.mem_saddleSubdiff_iff`,
  `PaperLib.Optimization.constrainedSaddleSubdiff_univ_eq_saddleSubdiff`,
  `PaperLib.Optimization.gap_le_inner_of_mem_saddleSubdiff`: constrained and unconstrained
  saddle-point subdifferentials and one-step variational gap bounds.
* `PaperLib.Optimization.erealSaddleLag`, `PaperLib.Optimization.erealSaddleSubdiff`,
  `PaperLib.Optimization.mem_erealSaddleSubdiff_iff`,
  `PaperLib.Optimization.mem_erealSaddleSubdiff_affine_iff`,
  `PaperLib.Optimization.mem_erealSaddleSubdiff_bilinear_iff`,
  `PaperLib.Optimization.toReal_erealSaddleLag_sub_le_inner`,
  `PaperLib.Optimization.erealSaddleLag_sub_le_coe_inner`: extended-real structured saddle
  Lagrangians, affine-bilinear shift formulas, and one-step gap bounds.
* `PaperLib.Optimization.isMinOn_ereal_add_iff_neg_mem_subdifferential`,
  `PaperLib.Optimization.isMinOn_add_iff_neg_mem_subdifferential`,
  `PaperLib.Optimization.sub_le_inner_add_half_norm_sq_of_convexOn_hasLipschitzGrad`:
  smooth-plus-nonsmooth Fermat optimality and the smooth-convex three-point inequality.
* `PaperLib.Optimization.zero_mem_saddleSubdiff_iff`: zero-subgradient saddle characterization.

## References

* Haihao Lu, Jinwen Yang, *On a Unified and Simplified Proof for the Ergodic Convergence Rates
  of PPM, PDHG and ADMM*, arXiv:2305.02165 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter Set Topology
open scoped InnerProductSpace

namespace PaperLib.Optimization

/-! ### Cesàro / ergodic averages and Jensen bounds -/

section ErgodicAverage

/-- The Cesàro (ergodic) average $\bar z_k = \frac{1}{k} \sum_{i=1}^k z_i$ of a sequence
`z : ℕ → E` in a real module (`0` when `k = 0`). -/
@[expose] noncomputable def cesaroAvg {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (z : ℕ → E) (k : ℕ) : E :=
  (k : ℝ)⁻¹ • ∑ i ∈ Finset.Icc 1 k, z i

/-- Definitional formula of `PaperLib.Optimization.cesaroAvg`. -/
theorem cesaroAvg_def {E : Type*} [AddCommMonoid E] [Module ℝ E] (z : ℕ → E) (k : ℕ) :
    cesaroAvg z k = (k : ℝ)⁻¹ • ∑ i ∈ Finset.Icc 1 k, z i := rfl

/-- At `k = 0`, `cesaroAvg z 0 = 0`. -/
@[simp]
theorem cesaroAvg_zero {E : Type*} [AddCommMonoid E] [Module ℝ E] (z : ℕ → E) :
    cesaroAvg z 0 = 0 := by
  simp [cesaroAvg_def]

/-- At `k = 1`, `cesaroAvg z 1 = z 1`. -/
@[simp]
theorem cesaroAvg_one {E : Type*} [AddCommMonoid E] [Module ℝ E] (z : ℕ → E) :
    cesaroAvg z 1 = z 1 := by
  simp [cesaroAvg_def]

/-- Reindexing `cesaroAvg z k` as a sum over `Finset.range k` shifted by `+ 1`. -/
theorem cesaroAvg_eq_sum_range {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (z : ℕ → E) (k : ℕ) :
    cesaroAvg z k = (k : ℝ)⁻¹ • ∑ i ∈ Finset.range k, z (i + 1) := by
  rw [cesaroAvg_def]
  congr 1
  induction k with
  | zero => simp
  | succ n ih =>
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext i
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hIcc, Finset.sum_insert (by simp), Finset.sum_range_succ, ih, add_comm]

/-- First coordinate of `cesaroAvg` on `WithLp 2 (X × Λ)` via `ofLp`. -/
theorem ofLp_fst_cesaroAvg {X Λ : Type*} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Λ] [Module ℝ Λ] (z : ℕ → WithLp 2 (X × Λ)) (k : ℕ) :
    (cesaroAvg z k).ofLp.1 = cesaroAvg (fun i ↦ (z i).ofLp.1) k := by
  simp only [cesaroAvg_def, WithLp.ofLp_smul, Prod.smul_fst, WithLp.ofLp_sum, Prod.fst_sum]

/-- Second coordinate of `cesaroAvg` on `WithLp 2 (X × Λ)` via `ofLp`. -/
theorem ofLp_snd_cesaroAvg {X Λ : Type*} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Λ] [Module ℝ Λ] (z : ℕ → WithLp 2 (X × Λ)) (k : ℕ) :
    (cesaroAvg z k).ofLp.2 = cesaroAvg (fun i ↦ (z i).ofLp.2) k := by
  simp only [cesaroAvg_def, WithLp.ofLp_smul, Prod.smul_snd, WithLp.ofLp_sum, Prod.snd_sum]

/-- An `ℝ`-linear map commutes with `cesaroAvg`. -/
theorem linearMap_cesaroAvg {E F : Type*} [AddCommMonoid E] [Module ℝ E]
    [AddCommMonoid F] [Module ℝ F] (f : E →ₗ[ℝ] F) (z : ℕ → E) (k : ℕ) :
    f (cesaroAvg z k) = cesaroAvg (fun i ↦ f (z i)) k := by
  rw [cesaroAvg_def, cesaroAvg_def, map_smul, map_sum]

private lemma cesaroAvg_mem_of_convex_range_aux {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {S : Set E} (hS : Convex ℝ S) (z : ℕ → E) :
    ∀ n : ℕ, 1 ≤ n → (∀ i < n, z (i + 1) ∈ S) → cesaroAvg z n ∈ S := by
  intro n
  induction n with
  | zero => intro h0; omega
  | succ m ih =>
    intro _ hz
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simpa using hz 0 Nat.zero_lt_one
    · have hm_mem : cesaroAvg z m ∈ S := ih hm fun i hi ↦ hz i (Nat.lt_succ_of_lt hi)
      have hz_last : z (m + 1) ∈ S := hz m (Nat.lt_succ_self m)
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 hm
      have ha : (0 : ℝ) ≤ (m : ℝ) / ((m : ℝ) + 1) := by positivity
      have hb : (0 : ℝ) ≤ 1 / ((m : ℝ) + 1) := by positivity
      have hab : (m : ℝ) / ((m : ℝ) + 1) + 1 / ((m : ℝ) + 1) = 1 := by
        field_simp [show (m : ℝ) + 1 ≠ 0 by positivity]
      have hcomb := hS hm_mem hz_last ha hb hab
      rw [cesaroAvg_eq_sum_range] at hcomb ⊢
      have hsum : ∑ i ∈ Finset.range (m + 1), z (i + 1) =
          ∑ i ∈ Finset.range m, z (i + 1) + z (m + 1) := Finset.sum_range_succ _ m
      have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
      have hc1 : (m : ℝ) / ((m : ℝ) + 1) * (m : ℝ)⁻¹ = ((m : ℝ) + 1)⁻¹ := by
        field_simp [hm_pos.ne', show (m : ℝ) + 1 ≠ 0 by positivity]
      have hc2 : (1 : ℝ) / ((m : ℝ) + 1) = ((m : ℝ) + 1)⁻¹ := one_div _
      rw [smul_smul, hc1, hc2, ← smul_add] at hcomb
      rwa [hsum, hcast]

/-- For `k ≥ 1`, the Cesàro average of a sequence in a convex set `S` belongs to `S`. -/
theorem cesaroAvg_mem_of_convex {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {S : Set E} (hS : Convex ℝ S) {z : ℕ → E} {k : ℕ} (hk : 1 ≤ k)
    (hz : ∀ i ∈ Finset.Icc 1 k, z i ∈ S) : cesaroAvg z k ∈ S :=
  cesaroAvg_mem_of_convex_range_aux hS z k hk fun i hi ↦
    hz (i + 1) (Finset.mem_Icc.2 ⟨Nat.succ_le_succ (Nat.zero_le i), hi⟩)

/-- Shifted-index corollary of `cesaroAvg_mem_of_convex` over `i < k`. -/
theorem cesaroAvg_mem_of_convex_succ {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {S : Set E} (hS : Convex ℝ S) {z : ℕ → E} {k : ℕ} (hk : 1 ≤ k)
    (hz : ∀ i < k, z (i + 1) ∈ S) : cesaroAvg z k ∈ S :=
  cesaroAvg_mem_of_convex_range_aux hS z k hk hz

/-- Finite Jensen inequality for a convex real function at an ergodic average (`k ≥ 1`). -/
theorem convexOn_cesaroAvg_le {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {S : Set E} {f : E → ℝ} (hf : ConvexOn ℝ S f) {z : ℕ → E} {k : ℕ} (hk : 1 ≤ k)
    (hz : ∀ i < k, z (i + 1) ∈ S) :
    f (cesaroAvg z k) ≤ (k : ℝ)⁻¹ * ∑ i ∈ Finset.range k, f (z (i + 1)) := by
  have hepi := cesaroAvg_mem_of_convex_succ hf.convex_epigraph hk
    (z := fun i ↦ (z i, f (z i))) fun i hi ↦ ⟨hz i hi, le_rfl⟩
  have h1 : (cesaroAvg (fun i ↦ (z i, f (z i))) k).1 = cesaroAvg z k := by
    simp only [cesaroAvg_def, Prod.smul_fst, Prod.fst_sum]
  have h2 : (cesaroAvg (fun i ↦ (z i, f (z i))) k).2 =
      (k : ℝ)⁻¹ * ∑ i ∈ Finset.range k, f (z (i + 1)) := by
    simp only [cesaroAvg_eq_sum_range, Prod.smul_snd, Prod.snd_sum, smul_eq_mul]
  have hepi' : (cesaroAvg (fun i ↦ (z i, f (z i))) k).1 ∈ S ∧
      f (cesaroAvg (fun i ↦ (z i, f (z i))) k).1 ≤
        (cesaroAvg (fun i ↦ (z i, f (z i))) k).2 := hepi
  rw [h1, h2] at hepi'
  exact hepi'.2

/-- Finite Jensen inequality for a concave real function at an ergodic average (`k ≥ 1`). -/
theorem concaveOn_le_cesaroAvg {E : Type*} [AddCommGroup E] [Module ℝ E]
    {S : Set E} {g : E → ℝ} (hg : ConcaveOn ℝ S g) {z : ℕ → E} {k : ℕ} (hk : 1 ≤ k)
    (hz : ∀ i < k, z (i + 1) ∈ S) :
    (k : ℝ)⁻¹ * ∑ i ∈ Finset.range k, g (z (i + 1)) ≤ g (cesaroAvg z k) := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hle := hg.le_map_sum (t := Finset.range k) (w := fun _ ↦ (k : ℝ)⁻¹)
    (p := fun i ↦ z (i + 1)) (fun _ _ ↦ by positivity)
    (by simp [hk_ne]) (fun i hi ↦ hz i (Finset.mem_range.1 hi))
  rw [cesaroAvg_eq_sum_range, Finset.smul_sum]
  simpa only [smul_eq_mul, Finset.mul_sum] using hle

/-- Finite Jensen inequality for an extended-real function `f : E → EReal` with convex real
epigraph and no `⊥` values (`k ≥ 1`). -/
theorem ereal_cesaroAvg_le_of_convex_epigraph {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {f : E → EReal} (hbot : ∀ x, f x ≠ ⊥) (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2})
    {z : ℕ → E} {k : ℕ} (hk : 1 ≤ k) (hz : ∀ i < k, f (z (i + 1)) ≠ ⊤) :
    f (cesaroAvg z k) ≠ ⊤ ∧
      (f (cesaroAvg z k)).toReal ≤ (k : ℝ)⁻¹ * ∑ i ∈ Finset.range k, (f (z (i + 1))).toReal :=
  ⟨cesaroAvg_mem_of_convex_succ (TauCeti.convex_setOf_ne_top hf) hk hz,
    convexOn_cesaroAvg_le (TauCeti.convexOn_toReal hf hbot) hk hz⟩

end ErgodicAverage

/-! ### Constrained, unconstrained, and extended-real saddle subdifferentials -/

section SaddleSubdifferentials

variable {X Λ : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Λ] [InnerProductSpace ℝ Λ]

/-- Constrained saddle-point subdifferential $\mathcal{F}_{S_X, S_\Lambda}(x, \lambda) =
\partial(L(\cdot, \lambda) + \delta_{S_X})(x) \times
\partial(-L(x, \cdot) + \delta_{S_\Lambda})(\lambda)$ on `WithLp 2 (X × Λ)`. -/
@[expose] def constrainedSaddleSubdiff (S_X : Set X) (S_Λ : Set Λ) (L : X → Λ → ℝ)
    (z : WithLp 2 (X × Λ)) : Set (WithLp 2 (X × Λ)) := by
  classical
  exact {w |
    w.ofLp.1 ∈ TauCeti.subdifferential (innerₗ X)
      (fun x' ↦ if x' ∈ S_X then (L x' z.ofLp.2 : EReal) else ⊤) z.ofLp.1 ∧
    w.ofLp.2 ∈ TauCeti.subdifferential (innerₗ Λ)
      (fun lam' ↦ if lam' ∈ S_Λ then (-L z.ofLp.1 lam' : EReal) else ⊤) z.ofLp.2}

/-- Definitional unfolding of `PaperLib.Optimization.constrainedSaddleSubdiff`. -/
theorem constrainedSaddleSubdiff_def (S_X : Set X) (S_Λ : Set Λ) (L : X → Λ → ℝ)
    (z : WithLp 2 (X × Λ)) :
    constrainedSaddleSubdiff S_X S_Λ L z =
      (by
        classical
        exact {w |
          w.ofLp.1 ∈ TauCeti.subdifferential (innerₗ X)
            (fun x' ↦ if x' ∈ S_X then (L x' z.ofLp.2 : EReal) else ⊤) z.ofLp.1 ∧
          w.ofLp.2 ∈ TauCeti.subdifferential (innerₗ Λ)
            (fun lam' ↦ if lam' ∈ S_Λ then (-L z.ofLp.1 lam' : EReal) else ⊤) z.ofLp.2}) :=
  rfl

/-- Characterization of membership in `Optimization.constrainedSaddleSubdiff` via feasibility of
`z` in `S_X × S_Λ` and primal-convex / dual-concave supporting inequalities. -/
theorem mem_constrainedSaddleSubdiff_iff {S_X : Set X} {S_Λ : Set Λ} {L : X → Λ → ℝ}
    {z w : WithLp 2 (X × Λ)} :
    w ∈ constrainedSaddleSubdiff S_X S_Λ L z ↔
      z.ofLp.1 ∈ S_X ∧ z.ofLp.2 ∈ S_Λ ∧
        (∀ x' ∈ S_X, L z.ofLp.1 z.ofLp.2 + ⟪x' - z.ofLp.1, w.ofLp.1⟫_ℝ ≤ L x' z.ofLp.2) ∧
        (∀ lam' ∈ S_Λ,
          -L z.ofLp.1 z.ofLp.2 + ⟪lam' - z.ofLp.2, w.ofLp.2⟫_ℝ ≤ -L z.ofLp.1 lam') := by
  classical
  rw [constrainedSaddleSubdiff_def, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hw1, hw2⟩
    have hx : z.ofLp.1 ∈ S_X := by
      by_contra hnx
      exact TauCeti.ne_top_of_mem_subdifferential (innerₗ X) hw1
        (by split_ifs; rfl)
    have hlam : z.ofLp.2 ∈ S_Λ := by
      by_contra hnlam
      exact TauCeti.ne_top_of_mem_subdifferential (innerₗ Λ) hw2
        (by split_ifs; rfl)
    have hlam_fun : (fun lam' ↦ if lam' ∈ S_Λ then (-L z.ofLp.1 lam' : EReal) else ⊤) =
        fun lam' ↦ if lam' ∈ S_Λ then ((-L z.ofLp.1 lam' : ℝ) : EReal) else ⊤ := by
      funext lam'; split_ifs <;> simp [← EReal.coe_neg]
    rw [TauCeti.mem_subdifferential_ite_iff (innerₗ X) hx] at hw1
    rw [hlam_fun, TauCeti.mem_subdifferential_ite_iff (innerₗ Λ) hlam] at hw2
    refine ⟨hx, hlam, fun x' hx' ↦ ?_, fun lam' hlam' ↦ ?_⟩
    · simpa only [innerₗ_apply_apply] using hw1 x' hx'
    · simpa only [innerₗ_apply_apply] using hw2 lam' hlam'
  · rintro ⟨hx, hlam, h1, h2⟩
    have hlam_fun : (fun lam' ↦ if lam' ∈ S_Λ then (-L z.ofLp.1 lam' : EReal) else ⊤) =
        fun lam' ↦ if lam' ∈ S_Λ then ((-L z.ofLp.1 lam' : ℝ) : EReal) else ⊤ := by
      funext lam'; split_ifs <;> simp [← EReal.coe_neg]
    refine ⟨(TauCeti.mem_subdifferential_ite_iff (innerₗ X) hx).2 fun x' hx' ↦ ?_, ?_⟩
    · simpa only [innerₗ_apply_apply] using h1 x' hx'
    · rw [hlam_fun, TauCeti.mem_subdifferential_ite_iff (innerₗ Λ) hlam]
      intro lam' hlam'
      simpa only [innerₗ_apply_apply] using h2 lam' hlam'

/-- Any point with a nonempty constrained saddle subdifferential is feasible in `S_X × S_Λ`. -/
theorem mem_of_mem_constrainedSaddleSubdiff {S_X : Set X} {S_Λ : Set Λ} {L : X → Λ → ℝ}
    {z w : WithLp 2 (X × Λ)} (hw : w ∈ constrainedSaddleSubdiff S_X S_Λ L z) :
    z.ofLp.1 ∈ S_X ∧ z.ofLp.2 ∈ S_Λ :=
  let h := mem_constrainedSaddleSubdiff_iff.1 hw
  ⟨h.1, h.2.1⟩

/-- One-step variational gap bound for `Optimization.constrainedSaddleSubdiff`:
`L x_next lam - L x lam_next ≤ ⟪w, z_next - z⟫`. -/
theorem gap_le_inner_of_mem_constrainedSaddleSubdiff {S_X : Set X} {S_Λ : Set Λ}
    {L : X → Λ → ℝ} {w z_next : WithLp 2 (X × Λ)}
    (hw : w ∈ constrainedSaddleSubdiff S_X S_Λ L z_next) {z : WithLp 2 (X × Λ)}
    (hx : z.ofLp.1 ∈ S_X) (hlam : z.ofLp.2 ∈ S_Λ) :
    L z_next.ofLp.1 z.ofLp.2 - L z.ofLp.1 z_next.ofLp.2 ≤ ⟪w, z_next - z⟫_ℝ := by
  obtain ⟨_, _, h1, h2⟩ := mem_constrainedSaddleSubdiff_iff.1 hw
  have hx' := h1 z.ofLp.1 hx
  have hlam' := h2 z.ofLp.2 hlam
  have hinner : ⟪w, z_next - z⟫_ℝ =
      ⟪w.ofLp.1, z_next.ofLp.1 - z.ofLp.1⟫_ℝ + ⟪w.ofLp.2, z_next.ofLp.2 - z.ofLp.2⟫_ℝ := by
    simp only [WithLp.prod_inner_apply, WithLp.sub_fst, WithLp.sub_snd, WithLp.ofLp_fst,
      WithLp.ofLp_snd]
  have hswap1 : ⟪z.ofLp.1 - z_next.ofLp.1, w.ofLp.1⟫_ℝ =
      -⟪w.ofLp.1, z_next.ofLp.1 - z.ofLp.1⟫_ℝ := by
    rw [real_inner_comm, ← neg_sub z_next.ofLp.1 z.ofLp.1, inner_neg_right]
  have hswap2 : ⟪z.ofLp.2 - z_next.ofLp.2, w.ofLp.2⟫_ℝ =
      -⟪w.ofLp.2, z_next.ofLp.2 - z.ofLp.2⟫_ℝ := by
    rw [real_inner_comm, ← neg_sub z_next.ofLp.2 z.ofLp.2, inner_neg_right]
  rw [hswap1] at hx'
  rw [hswap2] at hlam'
  rw [hinner]
  linarith

/-- Unconstrained saddle-point subdifferential
$\mathcal{F}(x, \lambda) = \partial_x L(x, \lambda) \times \partial_\lambda(-L(x, \lambda))$
on `WithLp 2 (X × Λ)`. -/
@[expose] def saddleSubdiff (L : X → Λ → ℝ) (z : WithLp 2 (X × Λ)) : Set (WithLp 2 (X × Λ)) :=
  {w |
    w.ofLp.1 ∈ TauCeti.subdifferential (innerₗ X) (fun x' ↦ (L x' z.ofLp.2 : EReal)) z.ofLp.1 ∧
    w.ofLp.2 ∈ TauCeti.subdifferential (innerₗ Λ) (fun lam' ↦ (-L z.ofLp.1 lam' : EReal)) z.ofLp.2}

/-- Definitional formula of `PaperLib.Optimization.saddleSubdiff`. -/
theorem saddleSubdiff_def (L : X → Λ → ℝ) (z : WithLp 2 (X × Λ)) :
    saddleSubdiff L z =
      {w |
        w.ofLp.1 ∈ TauCeti.subdifferential (innerₗ X) (fun x' ↦ (L x' z.ofLp.2 : EReal)) z.ofLp.1 ∧
        w.ofLp.2 ∈ TauCeti.subdifferential (innerₗ Λ)
          (fun lam' ↦ (-L z.ofLp.1 lam' : EReal)) z.ofLp.2} := rfl

/-- Membership characterization for `PaperLib.Optimization.saddleSubdiff`. -/
@[simp, grind =]
theorem mem_saddleSubdiff_iff {L : X → Λ → ℝ} {z w : WithLp 2 (X × Λ)} :
    w ∈ saddleSubdiff L z ↔
      w.ofLp.1 ∈ TauCeti.subdifferential (innerₗ X) (fun x' ↦ (L x' z.ofLp.2 : EReal)) z.ofLp.1 ∧
      w.ofLp.2 ∈ TauCeti.subdifferential (innerₗ Λ)
        (fun lam' ↦ (-L z.ofLp.1 lam' : EReal)) z.ofLp.2 :=
  Iff.rfl

/-- Unconstrained `saddleSubdiff` coincides with `constrainedSaddleSubdiff Set.univ Set.univ`. -/
theorem constrainedSaddleSubdiff_univ_eq_saddleSubdiff (L : X → Λ → ℝ) :
    constrainedSaddleSubdiff Set.univ Set.univ L = saddleSubdiff L := by
  ext z w
  classical
  simp only [constrainedSaddleSubdiff_def, saddleSubdiff_def, Set.mem_univ, ↓reduceIte]

/-- One-step variational gap bound for `PaperLib.Optimization.saddleSubdiff`:
`L x_next lam - L x lam_next ≤ ⟪w, z_next - z⟫`. -/
theorem gap_le_inner_of_mem_saddleSubdiff {L : X → Λ → ℝ} {w z_next : WithLp 2 (X × Λ)}
    (hw : w ∈ saddleSubdiff L z_next) (z : WithLp 2 (X × Λ)) :
    L z_next.ofLp.1 z.ofLp.2 - L z.ofLp.1 z_next.ofLp.2 ≤ ⟪w, z_next - z⟫_ℝ := by
  rw [← constrainedSaddleSubdiff_univ_eq_saddleSubdiff] at hw
  exact gap_le_inner_of_mem_constrainedSaddleSubdiff hw (Set.mem_univ _) (Set.mem_univ _)

end SaddleSubdifferentials

section ErealSaddleLag

variable {X Λ : Type*}

/-- Structured extended-real saddle Lagrangian $L(x, \lambda) = f(x) + \Phi(x, \lambda) -
h(\lambda)$. -/
@[expose] noncomputable def erealSaddleLag (f : X → EReal) (Φ : X → Λ → ℝ) (h : Λ → EReal)
    (x : X) (lam : Λ) : EReal :=
  f x + (Φ x lam : EReal) - h lam

/-- Definitional formula of `PaperLib.Optimization.erealSaddleLag`. -/
theorem erealSaddleLag_def (f : X → EReal) (Φ : X → Λ → ℝ) (h : Λ → EReal)
    (x : X) (lam : Λ) :
    erealSaddleLag f Φ h x lam = f x + (Φ x lam : EReal) - h lam := rfl

/-- Evaluation of `PaperLib.Optimization.erealSaddleLag` on real-valued potentials `f` and `h`. -/
@[simp]
theorem erealSaddleLag_coe (f : X → ℝ) (Φ : X → Λ → ℝ) (h : Λ → ℝ) (x : X) (lam : Λ) :
    erealSaddleLag (fun x' ↦ (f x' : EReal)) Φ (fun lam' ↦ (h lam' : EReal)) x lam =
      ((f x + Φ x lam - h lam : ℝ) : EReal) := by
  simp only [erealSaddleLag_def, ← EReal.coe_add, ← EReal.coe_sub]

end ErealSaddleLag

section ErealSaddleSubdiff

variable {X Λ : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Λ] [InnerProductSpace ℝ Λ]

/-- Saddle subdifferential of the extended-real structured Lagrangian `erealSaddleLag f Φ h`:
pairs `(w₁, w₂)` with `f x` and `h lam` finite, `w₁ ∈ ∂_x (f + Φ(·, lam)) x`, and
`w₂ ∈ ∂_λ (h - Φ(x, ·)) lam`. -/
@[expose] def erealSaddleSubdiff (f : X → EReal) (Φ : X → Λ → ℝ) (h : Λ → EReal)
    (z : WithLp 2 (X × Λ)) : Set (WithLp 2 (X × Λ)) :=
  {w | h z.ofLp.2 ≠ ⊥ ∧ h z.ofLp.2 ≠ ⊤ ∧ f z.ofLp.1 ≠ ⊥ ∧ f z.ofLp.1 ≠ ⊤ ∧
    w.ofLp.1 ∈ TauCeti.subdifferential (innerₗ X)
      (fun x' ↦ f x' + (Φ x' z.ofLp.2 : EReal)) z.ofLp.1 ∧
    w.ofLp.2 ∈ TauCeti.subdifferential (innerₗ Λ)
      (fun lam' ↦ h lam' - (Φ z.ofLp.1 lam' : EReal)) z.ofLp.2}

/-- Definitional formula of `PaperLib.Optimization.erealSaddleSubdiff`. -/
theorem erealSaddleSubdiff_def (f : X → EReal) (Φ : X → Λ → ℝ) (h : Λ → EReal)
    (z : WithLp 2 (X × Λ)) :
    erealSaddleSubdiff f Φ h z =
      {w | h z.ofLp.2 ≠ ⊥ ∧ h z.ofLp.2 ≠ ⊤ ∧ f z.ofLp.1 ≠ ⊥ ∧ f z.ofLp.1 ≠ ⊤ ∧
        w.ofLp.1 ∈ TauCeti.subdifferential (innerₗ X)
          (fun x' ↦ f x' + (Φ x' z.ofLp.2 : EReal)) z.ofLp.1 ∧
        w.ofLp.2 ∈ TauCeti.subdifferential (innerₗ Λ)
          (fun lam' ↦ h lam' - (Φ z.ofLp.1 lam' : EReal)) z.ofLp.2} := rfl

/-- Membership characterization for `PaperLib.Optimization.erealSaddleSubdiff`. -/
@[grind =]
theorem mem_erealSaddleSubdiff_iff {f : X → EReal} {Φ : X → Λ → ℝ} {h : Λ → EReal}
    {z w : WithLp 2 (X × Λ)} :
    w ∈ erealSaddleSubdiff f Φ h z ↔
      h z.ofLp.2 ≠ ⊥ ∧ h z.ofLp.2 ≠ ⊤ ∧ f z.ofLp.1 ≠ ⊥ ∧ f z.ofLp.1 ≠ ⊤ ∧
        w.ofLp.1 ∈ TauCeti.subdifferential (innerₗ X)
          (fun x' ↦ f x' + (Φ x' z.ofLp.2 : EReal)) z.ofLp.1 ∧
        w.ofLp.2 ∈ TauCeti.subdifferential (innerₗ Λ)
          (fun lam' ↦ h lam' - (Φ z.ofLp.1 lam' : EReal)) z.ofLp.2 :=
  Iff.rfl

/-- Affine-bilinear shift characterization of `Optimization.erealSaddleSubdiff` for
`Φ x lam = -⟪lam, A x - b⟫_ℝ`, shifting the primal subgradient by `A_adj z.ofLp.2` and the dual
subgradient by `-(A z.ofLp.1 - b)`. -/
theorem mem_erealSaddleSubdiff_affine_iff {f : X → EReal} {h : Λ → EReal}
    (A : X →ₗ[ℝ] Λ) (A_adj : Λ →ₗ[ℝ] X) (b : Λ)
    (h_adj : ∀ x lam, ⟪A x, lam⟫_ℝ = ⟪x, A_adj lam⟫_ℝ)
    (hbot_f : ∀ x', f x' ≠ ⊥) (hbot_h : ∀ lam', h lam' ≠ ⊥) {z w : WithLp 2 (X × Λ)} :
    w ∈ erealSaddleSubdiff f (fun x lam ↦ -⟪lam, A x - b⟫_ℝ) h z ↔
      h z.ofLp.2 ≠ ⊤ ∧ f z.ofLp.1 ≠ ⊤ ∧
        w.ofLp.1 + A_adj z.ofLp.2 ∈ TauCeti.subdifferential (innerₗ X) f z.ofLp.1 ∧
        w.ofLp.2 - (A z.ofLp.1 - b) ∈ TauCeti.subdifferential (innerₗ Λ) h z.ofLp.2 := by
  have h1_fun :
      (fun x' ↦ f x' + ((-⟪z.ofLp.2, A x' - b⟫_ℝ : ℝ) : EReal)) =
        fun x' ↦ f x' + (((innerₗ X) x' (-A_adj z.ofLp.2) + ⟪z.ofLp.2, b⟫_ℝ : ℝ) : EReal) := by
    funext x'
    congr 2
    rw [innerₗ_apply_apply, inner_sub_right, real_inner_comm (A x') z.ofLp.2,
      h_adj x' z.ofLp.2, inner_neg_right]
    ring
  have h2_fun :
      (fun lam' ↦ h lam' - ((-⟪lam', A z.ofLp.1 - b⟫_ℝ : ℝ) : EReal)) =
        fun lam' ↦ h lam' + (((innerₗ Λ) lam' (A z.ofLp.1 - b) + 0 : ℝ) : EReal) := by
    funext lam'
    rw [EReal.coe_neg, sub_eq_add_neg, neg_neg, innerₗ_apply_apply, add_zero]
  rw [mem_erealSaddleSubdiff_iff, h1_fun, h2_fun,
    TauCeti.mem_subdifferential_add_affine_iff (innerₗ X) (-A_adj z.ofLp.2) ⟪z.ofLp.2, b⟫_ℝ,
    TauCeti.mem_subdifferential_add_affine_iff (innerₗ Λ) (A z.ofLp.1 - b) 0, sub_neg_eq_add]
  refine ⟨fun ⟨_, hh_top, _, hf_top, hw1, hw2⟩ ↦ ⟨hh_top, hf_top, hw1, hw2⟩,
    fun ⟨hh_top, hf_top, hw1, hw2⟩ ↦
      ⟨hbot_h z.ofLp.2, hh_top, hbot_f z.ofLp.1, hf_top, hw1, hw2⟩⟩

/-- Bilinear specialization (`b = 0`) of `Optimization.mem_erealSaddleSubdiff_affine_iff`. -/
theorem mem_erealSaddleSubdiff_bilinear_iff {f : X → EReal} {h : Λ → EReal}
    (A : X →ₗ[ℝ] Λ) (A_adj : Λ →ₗ[ℝ] X)
    (h_adj : ∀ x lam, ⟪A x, lam⟫_ℝ = ⟪x, A_adj lam⟫_ℝ)
    (hbot_f : ∀ x', f x' ≠ ⊥) (hbot_h : ∀ lam', h lam' ≠ ⊥) {z w : WithLp 2 (X × Λ)} :
    w ∈ erealSaddleSubdiff f (fun x lam ↦ -⟪lam, A x⟫_ℝ) h z ↔
      h z.ofLp.2 ≠ ⊤ ∧ f z.ofLp.1 ≠ ⊤ ∧
        w.ofLp.1 + A_adj z.ofLp.2 ∈ TauCeti.subdifferential (innerₗ X) f z.ofLp.1 ∧
        w.ofLp.2 - A z.ofLp.1 ∈ TauCeti.subdifferential (innerₗ Λ) h z.ofLp.2 := by
  simpa only [sub_zero] using
    mem_erealSaddleSubdiff_affine_iff A A_adj 0 h_adj hbot_f hbot_h

private lemma toReal_add_coe_eq {u : EReal} (hb : u ≠ ⊥) (ht : u ≠ ⊤) (r : ℝ) :
    (u + (r : EReal)).toReal = u.toReal + r := by
  conv_lhs => rw [← EReal.coe_toReal ht hb, ← EReal.coe_add, EReal.toReal_coe]

private lemma toReal_sub_coe_eq {u : EReal} (hb : u ≠ ⊥) (ht : u ≠ ⊤) (r : ℝ) :
    (u - (r : EReal)).toReal = u.toReal - r := by
  conv_lhs => rw [← EReal.coe_toReal ht hb, ← EReal.coe_sub, EReal.toReal_coe]

/-- Real-representative one-step gap bound for `Optimization.erealSaddleSubdiff` at any comparison
point `(x, lam)` where `f x ≠ ⊤` and `h lam ≠ ⊤`. -/
theorem toReal_erealSaddleLag_sub_le_inner {f : X → EReal} {Φ : X → Λ → ℝ} {h : Λ → EReal}
    {w z_next : WithLp 2 (X × Λ)} (hw : w ∈ erealSaddleSubdiff f Φ h z_next)
    {x : X} {lam : Λ} (hx : f x ≠ ⊤) (hlam : h lam ≠ ⊤) :
    ((f z_next.ofLp.1).toReal + Φ z_next.ofLp.1 lam - (h lam).toReal) -
        ((f x).toReal + Φ x z_next.ofLp.2 - (h z_next.ofLp.2).toReal) ≤
      ⟪w, z_next - WithLp.toLp 2 (x, lam)⟫_ℝ := by
  obtain ⟨hh_bot, hh_top, hf_bot, hf_top, hw1, hw2⟩ :=
    mem_erealSaddleSubdiff_iff.1 hw
  have hx_bot : f x ≠ ⊥ := fun hbx ↦
    TauCeti.apply_ne_bot_of_mem_subdifferential (innerₗ X) hw1 x (by simp [hbx])
  have hlam_bot : h lam ≠ ⊥ := fun hbl ↦
    TauCeti.apply_ne_bot_of_mem_subdifferential (innerₗ Λ) hw2 lam (by simp [hbl])
  have hx_sum_top : f x + (Φ x z_next.ofLp.2 : EReal) ≠ ⊤ :=
    EReal.add_ne_top hx (EReal.coe_ne_top _)
  have hlam_sub_top : h lam - (Φ z_next.ofLp.1 lam : EReal) ≠ ⊤ := by
    rw [sub_eq_add_neg, ← EReal.coe_neg]
    exact EReal.add_ne_top hlam (EReal.coe_ne_top _)
  have h1 := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ X) hw1 hx_sum_top
  have h2 := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ Λ) hw2 hlam_sub_top
  rw [innerₗ_apply_apply, toReal_add_coe_eq hf_bot hf_top, toReal_add_coe_eq hx_bot hx] at h1
  rw [innerₗ_apply_apply, toReal_sub_coe_eq hh_bot hh_top, toReal_sub_coe_eq hlam_bot hlam] at h2
  have hinner : ⟪w, z_next - WithLp.toLp 2 (x, lam)⟫_ℝ =
      ⟪w.ofLp.1, z_next.ofLp.1 - x⟫_ℝ + ⟪w.ofLp.2, z_next.ofLp.2 - lam⟫_ℝ := by
    simp only [WithLp.prod_inner_apply, WithLp.sub_fst, WithLp.sub_snd, WithLp.toLp_fst,
      WithLp.toLp_snd, WithLp.ofLp_fst, WithLp.ofLp_snd]
  have hswap1 : ⟪x - z_next.ofLp.1, w.ofLp.1⟫_ℝ = -⟪w.ofLp.1, z_next.ofLp.1 - x⟫_ℝ := by
    rw [real_inner_comm, ← neg_sub z_next.ofLp.1 x, inner_neg_right]
  have hswap2 : ⟪lam - z_next.ofLp.2, w.ofLp.2⟫_ℝ = -⟪w.ofLp.2, z_next.ofLp.2 - lam⟫_ℝ := by
    rw [real_inner_comm, ← neg_sub z_next.ofLp.2 lam, inner_neg_right]
  rw [hswap1] at h1
  rw [hswap2] at h2
  rw [hinner]
  linarith

/-- Full extended-real one-step gap bound for `Optimization.erealSaddleSubdiff`, valid at every
comparison point `(x, lam) : X × Λ` when `f` and `h` never take `⊥`. -/
theorem erealSaddleLag_sub_le_coe_inner {f : X → EReal} {Φ : X → Λ → ℝ} {h : Λ → EReal}
    {w z_next : WithLp 2 (X × Λ)} (hw : w ∈ erealSaddleSubdiff f Φ h z_next)
    (hbot_f : ∀ x', f x' ≠ ⊥) (hbot_h : ∀ lam', h lam' ≠ ⊥) (x : X) (lam : Λ) :
    erealSaddleLag f Φ h z_next.ofLp.1 lam - erealSaddleLag f Φ h x z_next.ofLp.2 ≤
      (⟪w, z_next - WithLp.toLp 2 (x, lam)⟫_ℝ : EReal) := by
  obtain ⟨hh_bot, hh_top, hf_bot, hf_top, -⟩ :=
    mem_erealSaddleSubdiff_iff.1 hw
  rcases eq_or_ne (h lam) ⊤ with hlam_top | hlam_top
  · have hleft : erealSaddleLag f Φ h z_next.ofLp.1 lam = ⊥ := by
      rw [erealSaddleLag_def, hlam_top, ← EReal.coe_toReal hf_top hf_bot, ← EReal.coe_add,
        sub_eq_add_neg, EReal.neg_top, EReal.add_bot]
    rw [hleft, sub_eq_add_neg, EReal.bot_add]
    exact bot_le
  · rcases eq_or_ne (f x) ⊤ with hx_top | hx_top
    · have hh_coe : h lam = ((h lam).toReal : EReal) :=
        (EReal.coe_toReal hlam_top (hbot_h lam)).symm
      have hf_coe : f z_next.ofLp.1 = ((f z_next.ofLp.1).toReal : EReal) :=
        (EReal.coe_toReal hf_top hf_bot).symm
      have hh2_coe : h z_next.ofLp.2 = ((h z_next.ofLp.2).toReal : EReal) :=
        (EReal.coe_toReal hh_top hh_bot).symm
      have hleft : erealSaddleLag f Φ h z_next.ofLp.1 lam =
          (((f z_next.ofLp.1).toReal + Φ z_next.ofLp.1 lam - (h lam).toReal : ℝ) : EReal) := by
        conv_lhs => rw [erealSaddleLag_def, hf_coe, hh_coe, ← EReal.coe_add, ← EReal.coe_sub]
      have hright : erealSaddleLag f Φ h x z_next.ofLp.2 = ⊤ := by
        rw [erealSaddleLag_def, hx_top, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _),
          hh2_coe, EReal.top_sub_coe]
      rw [hleft, hright, sub_eq_add_neg, EReal.neg_top, EReal.add_bot]
      exact bot_le
    · have hreal := toReal_erealSaddleLag_sub_le_inner hw hx_top hlam_top
      rw [erealSaddleLag_def, erealSaddleLag_def,
        ← EReal.coe_toReal hf_top hf_bot, ← EReal.coe_toReal hlam_top (hbot_h lam),
        ← EReal.coe_toReal hx_top (hbot_f x), ← EReal.coe_toReal hh_top hh_bot,
        ← EReal.coe_add, ← EReal.coe_sub, ← EReal.coe_add, ← EReal.coe_sub, ← EReal.coe_sub,
        EReal.coe_le_coe_iff]
      exact hreal

end ErealSaddleSubdiff

/-! ### Smooth-plus-nonsmooth Fermat rule and smooth-convex three-point inequality -/

section SmoothConvexCalculus

/-- **Smooth-plus-nonsmooth convex Fermat rule** for an extended-real proper convex potential `φ`
and a convex differentiable real potential `ψ` with gradient `g` at `x`:
`x` globally minimizes `φ + ψ` if and only if `-g ∈ ∂φ(x)`. -/
theorem isMinOn_ereal_add_iff_neg_mem_subdifferential {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {φ : H → EReal} {ψ : H → ℝ} {x g : H}
    (hφ : VariationalAnalysis.IsProperPotential φ)
    (hφ_conv : Convex ℝ {q : H × ℝ | φ q.1 ≤ q.2})
    (hψ_conv : ConvexOn ℝ Set.univ ψ) (hψ_deriv : HasFDerivAt ψ (innerSL ℝ g) x) :
    IsMinOn (fun y ↦ φ y + (ψ y : EReal)) Set.univ x ↔
      -g ∈ TauCeti.subdifferential (innerₗ H) φ x := by
  constructor
  · intro hmin
    have hmin_univ : ∀ y : H, φ x + (ψ x : EReal) ≤ φ y + (ψ y : EReal) :=
      fun y ↦ hmin (Set.mem_univ y)
    have hx_bot : φ x ≠ ⊥ := hφ.ne_bot x
    have hx_top : φ x ≠ ⊤ := by
      obtain ⟨z₀, hz₀⟩ := hφ.exists_ne_top
      intro hxt
      have hle := hmin_univ z₀
      rw [hxt, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _), top_le_iff] at hle
      exact EReal.add_ne_top hz₀ (EReal.coe_ne_top _) hle
    refine (TauCeti.mem_subdifferential_iff (innerₗ H)).2 ⟨hx_bot, hx_top, fun y ↦ ?_⟩
    rcases eq_or_ne (φ y) ⊤ with hy_top | hy_top
    · rw [hy_top]; exact le_top
    have hy_bot : φ y ≠ ⊥ := hφ.ne_bot y
    have hslope_lim : Tendsto (fun t : ℝ ↦ t⁻¹ * (ψ (x + t • (y - x)) - ψ x))
        (𝓝[>] (0 : ℝ)) (𝓝 ⟪g, y - x⟫_ℝ) := by
      have hpath : HasDerivAt (fun t : ℝ ↦ x + t • (y - x)) (y - x) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (y - x)).const_add x
      have hd : HasDerivAt (fun t : ℝ ↦ ψ (x + t • (y - x))) ⟪g, y - x⟫_ℝ 0 := by
        have hf0 : HasFDerivAt ψ (innerSL ℝ g) (x + (0 : ℝ) • (y - x)) := by
          simpa only [zero_smul, add_zero] using hψ_deriv
        simpa [Function.comp_def] using hf0.comp_hasDerivAt (0 : ℝ) hpath
      have hts := (hasDerivAt_iff_tendsto_slope_zero.1 hd).mono_left
        (nhdsWithin_mono (0 : ℝ) (s := Set.Ioi 0) (t := {(0 : ℝ)}ᶜ) fun _ ht ↦
          ne_of_gt (Set.mem_Ioi.1 ht))
      simpa [smul_eq_mul] using hts
    have hev : ∀ᶠ t : ℝ in 𝓝[>] 0,
        (φ x).toReal - (φ y).toReal ≤ t⁻¹ * (ψ (x + t • (y - x)) - ψ x) := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      set w : H := (1 - t) • x + t • y
      have hw_eq : w = x + t • (y - x) := by dsimp only [w]; module
      have hcomb := TauCeti.le_coe_of_convex_epigraph hφ_conv hx_top hy_top
        (sub_nonneg.2 ht.2.le) ht.1.le (sub_add_cancel 1 t)
      have hw_top : φ w ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) hcomb
      have hw_real : (φ w).toReal ≤ (1 - t) * (φ x).toReal + t * (φ y).toReal := by
        simpa only [EReal.toReal_coe] using
          EReal.toReal_le_toReal hcomb (hφ.ne_bot w) (EReal.coe_ne_top _)
      have hmin_w := hmin_univ w
      rw [← EReal.coe_toReal hx_top hx_bot, ← EReal.coe_toReal hw_top (hφ.ne_bot w),
        ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hmin_w
      have hmul : t * ((φ x).toReal - (φ y).toReal) ≤ ψ (x + t • (y - x)) - ψ x := by
        rw [← hw_eq]; linarith
      have hmul' := mul_le_mul_of_nonneg_left hmul (inv_nonneg.2 ht.1.le)
      rwa [← mul_assoc, inv_mul_cancel₀ ht.1.ne', one_mul] at hmul'
    have hlim : (φ x).toReal - (φ y).toReal ≤ ⟪g, y - x⟫_ℝ :=
      ge_of_tendsto hslope_lim hev
    rw [← EReal.coe_toReal hx_top hx_bot, ← EReal.coe_toReal hy_top hy_bot,
      innerₗ_apply_apply, inner_neg_right, real_inner_comm, ← EReal.coe_add, EReal.coe_le_coe_iff]
    linarith
  · intro hsub
    rw [isMinOn_univ_iff]
    intro y
    have hsub_y := TauCeti.add_le_of_mem_subdifferential (innerₗ H) hsub y
    have hconv_y := hψ_conv.add_inner_le_of_hasFDerivAt (g := fun _ ↦ g) hψ_deriv y
    rw [innerₗ_apply_apply, inner_neg_right, real_inner_comm] at hsub_y
    have hx_bot : φ x ≠ ⊥ := TauCeti.ne_bot_of_mem_subdifferential (innerₗ H) hsub
    have hx_top : φ x ≠ ⊤ := TauCeti.ne_top_of_mem_subdifferential (innerₗ H) hsub
    rcases eq_or_ne (φ y) ⊤ with hy_top | hy_top
    · rw [hy_top, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]; exact le_top
    have hy_bot : φ y ≠ ⊥ := TauCeti.apply_ne_bot_of_mem_subdifferential (innerₗ H) hsub y
    rw [← EReal.coe_toReal hx_top hx_bot, ← EReal.coe_toReal hy_top hy_bot,
      ← EReal.coe_add] at hsub_y
    rw [EReal.coe_le_coe_iff] at hsub_y
    rw [← EReal.coe_toReal hx_top hx_bot, ← EReal.coe_toReal hy_top hy_bot,
      ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
    linarith

/-- Real-valued corollary of `Optimization.isMinOn_ereal_add_iff_neg_mem_subdifferential`:
for convex `φ, ψ : H → ℝ` with `ψ` differentiable with gradient `g` at `x`,
`x` minimizes `φ + ψ` if and only if `-g ∈ ∂φ(x)`. -/
theorem isMinOn_add_iff_neg_mem_subdifferential {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {φ ψ : H → ℝ} {x g : H}
    (hf_conv : ConvexOn ℝ Set.univ φ) (hψ_conv : ConvexOn ℝ Set.univ ψ)
    (hψ_deriv : HasFDerivAt ψ (innerSL ℝ g) x) :
    IsMinOn (fun y ↦ φ y + ψ y) Set.univ x ↔
      -g ∈ TauCeti.subdifferential (innerₗ H) (fun y ↦ (φ y : EReal)) x := by
  have hφ_prop : VariationalAnalysis.IsProperPotential (fun y ↦ (φ y : EReal)) :=
    VariationalAnalysis.isProperPotential_iff.2
      ⟨fun _ ↦ EReal.coe_ne_bot _, x, EReal.coe_ne_top _⟩
  have hφ_epi : Convex ℝ {q : H × ℝ | (φ q.1 : EReal) ≤ q.2} := by
    convert hf_conv.convex_epigraph using 1
    ext ⟨q, r⟩
    simp [EReal.coe_le_coe_iff]
  have hmin_eq : IsMinOn (fun y ↦ φ y + ψ y) Set.univ x ↔
      IsMinOn (fun y ↦ (φ y : EReal) + (ψ y : EReal)) Set.univ x := by
    simp only [isMinOn_univ_iff, ← EReal.coe_add, EReal.coe_le_coe_iff]
  exact hmin_eq.trans
    (isMinOn_ereal_add_iff_neg_mem_subdifferential hφ_prop hφ_epi hψ_conv hψ_deriv)

/-- **Smooth-convex three-point inequality:** if `f : H → ℝ` is convex on `Set.univ` and
`L`-smooth with gradient `grad_f`, then for all `x y z : H`,
`f y - f x ≤ ⟪grad_f z, y - x⟫_ℝ + (L / 2) * ‖z - y‖ ^ 2`. -/
theorem sub_le_inner_add_half_norm_sq_of_convexOn_hasLipschitzGrad {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {L : ℝ} {f : H → ℝ} {grad_f : H → H}
    (hf : ConvexOn ℝ Set.univ f) (hsmooth : TauCeti.HasLipschitzGrad L f grad_f) (x y z : H) :
    f y - f x ≤ ⟪grad_f z, y - x⟫_ℝ + (L / 2) * ‖z - y‖ ^ 2 := by
  have hdesc := hsmooth.apply_le_add_inner_add_div_norm_sq z y
  have hconv := hf.add_inner_le_of_hasFDerivAt (hsmooth.hasFDerivAt z) x
  have hsplit : ⟪grad_f z, y - z⟫_ℝ - ⟪grad_f z, x - z⟫_ℝ = ⟪grad_f z, y - x⟫_ℝ := by
    rw [← inner_sub_right, show (y - z) - (x - z) = y - x by abel]
  rw [norm_sub_rev y z] at hdesc
  linarith

end SmoothConvexCalculus

/-! ### Concrete `EuclideanSpace ℝ (Fin 2)` non-vacuity witnesses -/

section Witnesses

/-- Zero belongs to `Optimization.saddleSubdiff L z` if and only if `z` is a global saddle point
of `L`. -/
theorem zero_mem_saddleSubdiff_iff {X Λ : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [NormedAddCommGroup Λ] [InnerProductSpace ℝ Λ]
    {L : X → Λ → ℝ} {z : WithLp 2 (X × Λ)} :
    (0 : WithLp 2 (X × Λ)) ∈ saddleSubdiff L z ↔
      (∀ x', L z.ofLp.1 z.ofLp.2 ≤ L x' z.ofLp.2) ∧
        (∀ lam', L z.ofLp.1 lam' ≤ L z.ofLp.1 z.ofLp.2) := by
  have hneg_fun : (fun lam' ↦ (-L z.ofLp.1 lam' : EReal)) =
      fun lam' ↦ ((-L z.ofLp.1 lam' : ℝ) : EReal) :=
    funext fun _ ↦ (EReal.coe_neg _).symm
  rw [mem_saddleSubdiff_iff, WithLp.ofLp_zero, Prod.fst_zero, Prod.snd_zero, hneg_fun,
    TauCeti.mem_subdifferential_coe_iff (innerₗ X),
    TauCeti.mem_subdifferential_coe_iff (innerₗ Λ)]
  simp [innerₗ_apply_apply]

/-- Positive benchmark witness on `EuclideanSpace ℝ (Fin 2)`: for the 2-dimensional
bilinear-quadratic Lagrangian
`L x lam = (1 / 2) * ‖x‖ ^ 2 - ⟪lam, A x - b⟫_ℝ - (1 / 2) * ‖lam‖ ^ 2`
with non-diagonal symmetric operator `A (x₀, x₁) = (x₀ + x₁, x₀ - x₁)` and `b = (3, 0)`,
`zStar = ((1, 1), (1, 0)) ≠ 0` is a saddle point satisfying `0 ∈ saddleSubdiff L zStar`,
`0 ∈ erealSaddleSubdiff f Φ h zStar`, and the shifted subdifferential inclusion
`A lamStar ∈ ∂f(xStar)` and `-(A xStar - b) ∈ ∂h(lamStar)`. -/
private theorem euclideanFin2_bilinear_quadratic_saddle_witness :
    let A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
      { toFun := fun x ↦ WithLp.toLp 2 ![x 0 + x 1, x 0 - x 1]
        map_add' := fun x y ↦ by
          apply WithLp.ofLp_injective 2
          ext i
          fin_cases i <;> simp <;> ring
        map_smul' := fun c x ↦ by
          apply WithLp.ofLp_injective 2
          ext i
          fin_cases i <;> simp <;> ring }
    let xStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let lamStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3, 0]
    let zStar : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
      WithLp.toLp 2 (xStar, lamStar)
    let f : EuclideanSpace ℝ (Fin 2) → EReal :=
      fun x ↦ (((1 / 2 : ℝ) * ‖x‖ ^ 2 : ℝ) : EReal)
    let h : EuclideanSpace ℝ (Fin 2) → EReal :=
      fun lam ↦ (((1 / 2 : ℝ) * ‖lam‖ ^ 2 : ℝ) : EReal)
    let Φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun x lam ↦ -⟪lam, A x - b⟫_ℝ
    let L : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun x lam ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2 + Φ x lam - (1 / 2 : ℝ) * ‖lam‖ ^ 2
    zStar ≠ 0 ∧
      (0 : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) ∈
        saddleSubdiff L zStar ∧
      (0 : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) ∈
        erealSaddleSubdiff f Φ h zStar ∧
      A lamStar ∈ TauCeti.subdifferential (innerₗ _) f xStar ∧
      -(A xStar - b) ∈ TauCeti.subdifferential (innerₗ _) h lamStar := by
  intro A xStar lamStar b zStar f h Φ L
  have hA_symm : ∀ x y : EuclideanSpace ℝ (Fin 2), ⟪A x, y⟫_ℝ = ⟪x, A y⟫_ℝ := by
    intro x y
    simp only [PiLp.inner_apply, Fin.sum_univ_two, A, LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply, conj_trivial]
    ring
  have hx_eq : A lamStar = xStar := by
    apply WithLp.ofLp_injective 2
    ext i
    fin_cases i <;> simp [A, lamStar, xStar]
  have hlam_eq : A xStar - b = -lamStar := by
    apply WithLp.ofLp_injective 2
    ext i
    fin_cases i <;> simp [A, xStar, b, lamStar]
    norm_num
  have hne : zStar ≠ 0 := by
    intro h0
    have h0' := congrArg (fun p ↦ (p.ofLp.1).ofLp 0) h0
    simp [zStar, xStar] at h0'
  have hsad_x : ∀ x', L xStar lamStar ≤ L x' lamStar := fun x' ↦ by
    have h_diff : L x' lamStar - L xStar lamStar = (1 / 2 : ℝ) * ‖x' - xStar‖ ^ 2 := by
      have h_lin : ⟪lamStar, A x'⟫_ℝ - ⟪lamStar, A xStar⟫_ℝ = ⟪xStar, x' - xStar⟫_ℝ := by
        rw [real_inner_comm (A x') lamStar, hA_symm, hx_eq, real_inner_comm xStar x',
          real_inner_comm (A xStar) lamStar, hA_symm, hx_eq, ← inner_sub_right]
      have hnorm := norm_sub_sq_real x' xStar
      rw [real_inner_comm xStar x'] at hnorm
      dsimp only [L, Φ]
      rw [inner_sub_right, real_inner_self_eq_norm_sq] at h_lin
      rw [inner_sub_right, inner_sub_right]
      linarith
    linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) * ‖x' - xStar‖ ^ 2 by positivity]
  have hsad_lam : ∀ lam', L xStar lam' ≤ L xStar lamStar := fun lam' ↦ by
    have h_diff : L xStar lamStar - L xStar lam' = (1 / 2 : ℝ) * ‖lam' - lamStar‖ ^ 2 := by
      have hnorm := norm_sub_sq_real lam' lamStar
      have hcomm : ⟪lam', lamStar⟫_ℝ = ⟪lamStar, lam'⟫_ℝ := real_inner_comm lamStar lam'
      dsimp only [L, Φ]
      rw [hlam_eq, inner_neg_right, inner_neg_right, real_inner_self_eq_norm_sq]
      linarith
    linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) * ‖lam' - lamStar‖ ^ 2 by positivity]
  have h0_sad :
      (0 : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) ∈
        saddleSubdiff L zStar :=
    zero_mem_saddleSubdiff_iff.2 ⟨hsad_x, hsad_lam⟩
  have h0_esad :
      (0 : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) ∈
        erealSaddleSubdiff f Φ h zStar := by
    refine mem_erealSaddleSubdiff_iff.2
      ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, EReal.coe_ne_bot _, EReal.coe_ne_top _, ?_, ?_⟩
    · rw [WithLp.ofLp_zero, Prod.fst_zero, TauCeti.mem_subdifferential_iff]
      refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun x' ↦ ?_⟩
      rw [innerₗ_apply_apply, inner_zero_right, EReal.coe_zero, add_zero]
      have hle := hsad_x x'
      dsimp only [L] at hle
      simp only [f, zStar, ← EReal.coe_add, EReal.coe_le_coe_iff]
      linarith
    · rw [WithLp.ofLp_zero, Prod.snd_zero, TauCeti.mem_subdifferential_iff]
      refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun lam' ↦ ?_⟩
      rw [innerₗ_apply_apply, inner_zero_right, EReal.coe_zero, add_zero]
      have hle := hsad_lam lam'
      dsimp only [L] at hle
      simp only [h, zStar, ← EReal.coe_sub, EReal.coe_le_coe_iff]
      linarith
  have hshift := (mem_erealSaddleSubdiff_affine_iff A A b
    hA_symm (fun _ ↦ EReal.coe_ne_bot _) (fun _ ↦ EReal.coe_ne_bot _)).1 h0_esad
  simp only [WithLp.ofLp_zero, Prod.fst_zero, Prod.snd_zero, zero_add, zero_sub, zStar] at hshift
  exact ⟨hne, h0_sad, h0_esad, hshift.2.2.1, hshift.2.2.2⟩

/-- Negative benchmark witness on `EuclideanSpace ℝ (Fin 2)`: for the same bilinear-quadratic
Lagrangian as in `euclideanFin2_bilinear_quadratic_saddle_witness`, `0` is not a saddle point:
`0 ∉ saddleSubdiff L 0` and `0 ∉ erealSaddleSubdiff f Φ h 0`. -/
private theorem euclideanFin2_bilinear_quadratic_not_saddle_witness :
    let A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
      { toFun := fun x ↦ WithLp.toLp 2 ![x 0 + x 1, x 0 - x 1]
        map_add' := fun x y ↦ by
          apply WithLp.ofLp_injective 2
          ext i
          fin_cases i <;> simp <;> ring
        map_smul' := fun c x ↦ by
          apply WithLp.ofLp_injective 2
          ext i
          fin_cases i <;> simp <;> ring }
    let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3, 0]
    let zBad : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) := 0
    let f : EuclideanSpace ℝ (Fin 2) → EReal :=
      fun x ↦ (((1 / 2 : ℝ) * ‖x‖ ^ 2 : ℝ) : EReal)
    let h : EuclideanSpace ℝ (Fin 2) → EReal :=
      fun lam ↦ (((1 / 2 : ℝ) * ‖lam‖ ^ 2 : ℝ) : EReal)
    let Φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun x lam ↦ -⟪lam, A x - b⟫_ℝ
    let L : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun x lam ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2 + Φ x lam - (1 / 2 : ℝ) * ‖lam‖ ^ 2
    (0 : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) ∉
        saddleSubdiff L zBad ∧
      (0 : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) ∉
        erealSaddleSubdiff f Φ h zBad := by
  intro A b zBad f h Φ L
  let lamTest : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hlam_norm : ‖lamTest‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [lamTest, Fin.sum_univ_two]
  have hlam_b : ⟪lamTest, b⟫_ℝ = 3 := by
    simp [PiLp.inner_apply, Fin.sum_univ_two, lamTest, b]
  have hgt : L 0 0 < L 0 lamTest := by
    have h00 : L 0 0 = 0 := by simp [L, Φ]
    have h01 : L 0 lamTest = 5 / 2 := by
      dsimp only [L, Φ]
      rw [norm_zero, zero_pow two_ne_zero, mul_zero, zero_add, map_zero, zero_sub,
        inner_neg_right, neg_neg, hlam_b, hlam_norm]
      norm_num
    linarith
  have hnot_sad :
      (0 : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) ∉
        saddleSubdiff L zBad := by
    intro h0
    have hle := (zero_mem_saddleSubdiff_iff.1 h0).2 lamTest
    simp only [zBad, WithLp.ofLp_zero, Prod.fst_zero, Prod.snd_zero] at hle
    linarith
  have hnot_esad :
      (0 : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) ∉
        erealSaddleSubdiff f Φ h zBad := by
    intro h0
    have hw2 := (mem_erealSaddleSubdiff_iff.1 h0).2.2.2.2.2
    rw [TauCeti.mem_subdifferential_iff] at hw2
    have hle := hw2.2.2 lamTest
    simp only [zBad, WithLp.ofLp_zero, Prod.fst_zero, Prod.snd_zero, h, Φ,
      EReal.coe_zero, add_zero, sub_zero, map_zero, zero_sub, inner_neg_right, neg_neg,
      hlam_b, hlam_norm, norm_zero, zero_pow two_ne_zero, mul_zero, ← EReal.coe_sub] at hle
    simp only [inner_zero_left, EReal.coe_zero, neg_zero] at hle
    norm_num at hle
  exact ⟨hnot_sad, hnot_esad⟩

end Witnesses

end PaperLib.Optimization
