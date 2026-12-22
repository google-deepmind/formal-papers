module

public import PaperLib.MeasureTheory.OptimalTransport.Zolotarev.Equilibrium

import PaperLib.Probability.ConvexOrder.MultidimStrassen
import Mathlib.MeasureTheory.Measure.Prokhorov
import TauCeti.MeasureTheory.Measure.LowerSemicontinuousLintegral
import TauCeti.MeasureTheory.OptimalTransport.Gluing

/-!
# Strong Duality, Martingale Gluing, and Optimality Criteria for Zolotarev-2

This module establishes the Bołbotowski–Bouchitté strong duality theorem and pointwise
optimality criteria for `MeasureTheory.zolotarev2Dist` on finite-dimensional real inner
product spaces $E$:

1. **Convexification preserving $2$-semiconcavity** (`MeasureTheory.convexHullQuadSub`,
   `MeasureTheory.hasOneLipGrad_convexHullQuadSub_sub_half_norm_sq`).
2. **Martingale gluing along a common third marginal**
   (`MeasureTheory.exists_isEquilibriumThreePlan_of_convexOrder`,
   `MeasureTheory.exists_isEquilibriumThreePlan_third_eq_iff`).
3. **Strong duality and convex-dominance variance infimum**
   (`MeasureTheory.zolotarev2Dist_eq_threePointCost_of_isMinOn`,
   `MeasureTheory.exists_isEquilibriumThreePlan_zolotarev2Dist_eq`,
   `MeasureTheory.zolotarev2Dist_eq_sInf_threePointCost`,
   `MeasureTheory.zolotarev2Dist_eq_sInf_measureVariance_sub`,
   `MeasureTheory.exists_convexOrder_measureVariance_eq`,
   `MeasureTheory.zolotarev2Dist_eq_half_variance_sub_of_convexOrder`).
4. **Non-vacuity and sharpness witnesses**
   (`MeasureTheory.exists_ne_zolotarev2Dist_eq_threePointCost`,
   `MeasureTheory.not_exists_isEquilibriumThreePlan_of_measureMean_ne`).

## References

* Bihan Chatterjee, Siva Theja Maguluri, Debankur Mukherjee, *Higher-Order Approximations of
  Sojourn Times in M/G/1 Queues via Stein's Method*, arXiv:2601.12197 (2026) (source licensed
  under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped BoundedContinuousFunction ENNReal NNReal RealInnerProductSpace Topology

namespace MeasureTheory

/-! ### Convexification preserving $2$-semiconcavity -/

section ConvexificationSemiconcavity

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Convex envelope of $z \mapsto \|z\|^2 - \Phi(z)$ defined via finite convex combinations:
$\tilde{\Psi}(x) = \inf \{ \sum_i \alpha_i (\|z_i\|^2 - \Phi(z_i)) : \alpha_i \ge 0,\;
\sum_i \alpha_i = 1,\; \sum_i \alpha_i z_i = x \}$. -/
noncomputable def convexHullQuadSub (Φ : E → ℝ) (x : E) : ℝ :=
  sInf { y : ℝ | ∃ (n : ℕ) (α : Fin (n + 1) → ℝ) (z : Fin (n + 1) → E),
    (∀ i, 0 ≤ α i) ∧ (∑ i, α i = 1) ∧ (∑ i, α i • z i = x) ∧
      y = ∑ i, α i * (‖z i‖ ^ 2 - Φ (z i)) }

/-- Definitional unfolding of `MeasureTheory.convexHullQuadSub`. -/
lemma convexHullQuadSub_def (Φ : E → ℝ) (x : E) :
    convexHullQuadSub Φ x =
      sInf { y : ℝ | ∃ (n : ℕ) (α : Fin (n + 1) → ℝ) (z : Fin (n + 1) → E),
        (∀ i, 0 ≤ α i) ∧ (∑ i, α i = 1) ∧ (∑ i, α i • z i = x) ∧
          y = ∑ i, α i * (‖z i‖ ^ 2 - Φ (z i)) } := by rfl

private lemma convexHullQuadSub_set_nonempty (Φ : E → ℝ) (x : E) :
    { y : ℝ | ∃ (n : ℕ) (α : Fin (n + 1) → ℝ) (z : Fin (n + 1) → E),
      (∀ i, 0 ≤ α i) ∧ (∑ i, α i = 1) ∧ (∑ i, α i • z i = x) ∧
        y = ∑ i, α i * (‖z i‖ ^ 2 - Φ (z i)) }.Nonempty :=
  ⟨‖x‖ ^ 2 - Φ x, 0, fun _ ↦ 1, fun _ ↦ x, fun _ ↦ zero_le_one, by simp, by simp, by simp⟩

private lemma psi_le_of_mem_convexHullQuadSub_set {Φ ψ : E → ℝ} (hψ : ConvexOn ℝ Set.univ ψ)
    (hle : ∀ z : E, Φ z + ψ z ≤ ‖z‖ ^ 2) {x : E} {y : ℝ}
    (hy : y ∈ { y : ℝ | ∃ (n : ℕ) (α : Fin (n + 1) → ℝ) (z : Fin (n + 1) → E),
      (∀ i, 0 ≤ α i) ∧ (∑ i, α i = 1) ∧ (∑ i, α i • z i = x) ∧
        y = ∑ i, α i * (‖z i‖ ^ 2 - Φ (z i)) }) :
    ψ x ≤ y := by
  obtain ⟨n, α, z, hα_nn, hα_sum, hxz, rfl⟩ := hy
  have hj := hψ.map_sum_le (t := Finset.univ) (p := z) (fun i _ ↦ hα_nn i) hα_sum
    (fun _ _ ↦ mem_univ _)
  rw [hxz] at hj
  exact hj.trans (Finset.sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_left (by linarith [hle (z i)]) (hα_nn i))

private lemma convexHullQuadSub_set_bddBelow {Φ ψ : E → ℝ} (hψ : ConvexOn ℝ Set.univ ψ)
    (hle : ∀ z : E, Φ z + ψ z ≤ ‖z‖ ^ 2) (x : E) :
    BddBelow { y : ℝ | ∃ (n : ℕ) (α : Fin (n + 1) → ℝ) (z : Fin (n + 1) → E),
      (∀ i, 0 ≤ α i) ∧ (∑ i, α i = 1) ∧ (∑ i, α i • z i = x) ∧
        y = ∑ i, α i * (‖z i‖ ^ 2 - Φ (z i)) } :=
  ⟨ψ x, fun _ hy ↦ psi_le_of_mem_convexHullQuadSub_set hψ hle hy⟩

/-- Lower bound $\psi(x) \le \tilde{\Psi}(x)$ whenever $\psi$ is convex and
$\Phi(z) + \psi(z) \le \|z\|^2$ everywhere. -/
theorem le_convexHullQuadSub {Φ ψ : E → ℝ} (hψ : ConvexOn ℝ Set.univ ψ)
    (hle : ∀ z : E, Φ z + ψ z ≤ ‖z‖ ^ 2) (x : E) :
    ψ x ≤ convexHullQuadSub Φ x := by
  rw [convexHullQuadSub_def]
  exact le_csInf (convexHullQuadSub_set_nonempty Φ x)
    fun _ hy ↦ psi_le_of_mem_convexHullQuadSub_set hψ hle hy

/-- Upper bound $\tilde{\Psi}(x) \le \|x\|^2 - \Phi(x)$ whenever $z \mapsto \|z\|^2 - \Phi(z)$
is bounded below by a convex function $\psi$. -/
theorem convexHullQuadSub_le {Φ ψ : E → ℝ} (hψ : ConvexOn ℝ Set.univ ψ)
    (hle : ∀ z : E, Φ z + ψ z ≤ ‖z‖ ^ 2) (x : E) :
    convexHullQuadSub Φ x ≤ ‖x‖ ^ 2 - Φ x := by
  rw [convexHullQuadSub_def]
  exact csInf_le (convexHullQuadSub_set_bddBelow hψ hle x)
    ⟨0, fun _ ↦ 1, fun _ ↦ x, fun _ ↦ zero_le_one, by simp, by simp, by simp⟩

/-- Convexity of the convexified envelope `MeasureTheory.convexHullQuadSub Φ` on `Set.univ`. -/
theorem convexOn_convexHullQuadSub {Φ ψ : E → ℝ} (hψ : ConvexOn ℝ Set.univ ψ)
    (hle : ∀ z : E, Φ z + ψ z ≤ ‖z‖ ^ 2) :
    ConvexOn ℝ Set.univ (convexHullQuadSub Φ) := by
  refine ⟨convex_univ, fun x₁ _ x₂ _ a b ha hb hab ↦ ?_⟩
  rw [smul_eq_mul, smul_eq_mul]
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  have h1 : convexHullQuadSub Φ x₁ < convexHullQuadSub Φ x₁ + ε / 2 := by linarith
  have h2 : convexHullQuadSub Φ x₂ < convexHullQuadSub Φ x₂ + ε / 2 := by linarith
  rw [convexHullQuadSub_def] at h1 h2
  obtain ⟨y₁, ⟨n₁, α₁, z₁, hα₁_nn, hα₁_sum, hxz₁, rfl⟩, hy₁⟩ :=
    exists_lt_of_csInf_lt (convexHullQuadSub_set_nonempty Φ x₁) h1
  obtain ⟨y₂, ⟨n₂, α₂, z₂, hα₂_nn, hα₂_sum, hxz₂, rfl⟩, hy₂⟩ :=
    exists_lt_of_csInf_lt (convexHullQuadSub_set_nonempty Φ x₂) h2
  rw [← convexHullQuadSub_def] at hy₁ hy₂
  let e : Fin (n₁ + 1) ⊕ Fin (n₂ + 1) ≃ Fin ((n₁ + n₂ + 1) + 1) :=
    finSumFinEquiv.trans (finCongr (by omega))
  let α := Sum.elim (fun i ↦ a * α₁ i) (fun j ↦ b * α₂ j) ∘ e.symm
  let z := Sum.elim z₁ z₂ ∘ e.symm
  have hα_nn : ∀ k, 0 ≤ α k := fun k ↦ by
    rcases hk : e.symm k with i | j
    · simp only [α, Function.comp_apply, hk, Sum.elim_inl]; exact mul_nonneg ha (hα₁_nn i)
    · simp only [α, Function.comp_apply, hk, Sum.elim_inr]; exact mul_nonneg hb (hα₂_nn j)
  have hα_sum : ∑ k, α k = 1 := by
    rw [show (∑ k, α k) = ∑ s, Sum.elim (fun i ↦ a * α₁ i) (fun j ↦ b * α₂ j) s from
        Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl, Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, ← Finset.mul_sum, hα₁_sum, hα₂_sum, mul_one, hab]
  have hxz : ∑ k, α k • z k = a • x₁ + b • x₂ := by
    rw [show (∑ k, α k • z k) =
          ∑ s, Sum.elim (fun i ↦ (a * α₁ i) • z₁ i) (fun j ↦ (b * α₂ j) • z₂ j) s from
        Fintype.sum_equiv e.symm _ _ fun k ↦ by
          rcases hk : e.symm k with i | j <;> simp [α, z, hk], Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, mul_smul, ← Finset.smul_sum, hxz₁, hxz₂]
  have hle_inf := csInf_le (convexHullQuadSub_set_bddBelow hψ hle (a • x₁ + b • x₂))
    ⟨n₁ + n₂ + 1, α, z, hα_nn, hα_sum, hxz, rfl⟩
  have hsum_eq : ∑ k, α k * (‖z k‖ ^ 2 - Φ (z k)) =
      a * (∑ i, α₁ i * (‖z₁ i‖ ^ 2 - Φ (z₁ i))) +
        b * (∑ j, α₂ j * (‖z₂ j‖ ^ 2 - Φ (z₂ j))) := by
    rw [show (∑ k, α k * (‖z k‖ ^ 2 - Φ (z k))) =
          ∑ s, Sum.elim (fun i ↦ a * (α₁ i * (‖z₁ i‖ ^ 2 - Φ (z₁ i))))
            (fun j ↦ b * (α₂ j * (‖z₂ j‖ ^ 2 - Φ (z₂ j)))) s from
        Fintype.sum_equiv e.symm _ _ fun k ↦ by
          rcases hk : e.symm k with i | j <;> simp [α, z, hk, mul_assoc], Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, ← Finset.mul_sum]
  rw [← convexHullQuadSub_def] at hle_inf
  have h1' := mul_le_mul_of_nonneg_left hy₁.le ha
  have h2' := mul_le_mul_of_nonneg_left hy₂.le hb
  linarith [show a * (convexHullQuadSub Φ x₁ + ε / 2) + b * (convexHullQuadSub Φ x₂ + ε / 2) =
      a * convexHullQuadSub Φ x₁ + b * convexHullQuadSub Φ x₂ + (a + b) * (ε / 2) by ring,
    show (a + b) * (ε / 2) = ε / 2 by rw [hab, one_mul]]

private lemma convexOn_nonneg_fin_comb {m : ℕ} (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i)
    (f : Fin m → E → ℝ) (hf : ∀ i, ConvexOn ℝ Set.univ (f i)) :
    ConvexOn ℝ Set.univ (fun x : E ↦ ∑ i : Fin m, w i * f i x) := by
  refine ⟨convex_univ, fun x _ y _ c d hc hd hcd ↦ ?_⟩
  simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hi := (hf i).2 (mem_univ x) (mem_univ y) hc hd hcd
  rw [smul_eq_mul, smul_eq_mul] at hi
  calc w i * f i (c • x + d • y) ≤ w i * (c * f i x + d * f i y) :=
        mul_le_mul_of_nonneg_left hi (hw i)
    _ = c * (w i * f i x) + d * (w i * f i y) := by ring

end Normed

section InnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Convexity of $x \mapsto \|x\|^2 - \tilde{\Psi}(x)$ on `Set.univ`, preserving $2$-semiconcavity
under convexification when $\Phi$ and $\psi$ are convex with $\Phi + \psi \le \|\cdot\|^2$. -/
theorem convexOn_norm_sq_sub_convexHullQuadSub {Φ ψ : E → ℝ} (hΦ : ConvexOn ℝ Set.univ Φ)
    (hψ : ConvexOn ℝ Set.univ ψ) (hle : ∀ z : E, Φ z + ψ z ≤ ‖z‖ ^ 2) :
    ConvexOn ℝ Set.univ (fun x ↦ ‖x‖ ^ 2 - convexHullQuadSub Φ x) := by
  refine ⟨convex_univ, fun x₁ _ x₂ _ a b ha hb hab ↦ ?_⟩
  rw [smul_eq_mul, smul_eq_mul]
  let x : E := a • x₁ + b • x₂
  let v : E := x₂ - x₁
  have hx_sub : x - b • v = x₁ := by
    calc a • x₁ + b • x₂ - b • (x₂ - x₁) = (a + b) • x₁ := by module
      _ = x₁ := by rw [hab, one_smul]
  have hx_add : x + a • v = x₂ := by
    calc a • x₁ + b • x₂ + a • (x₂ - x₁) = (a + b) • x₂ := by module
      _ = x₂ := by rw [hab, one_smul]
  have hquad : ∀ z : E, ‖z‖ ^ 2 =
      a * ‖z - b • v‖ ^ 2 + b * ‖z + a • v‖ ^ 2 - a * b * ‖v‖ ^ 2 := fun z ↦ by
    rw [norm_sub_sq_real, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs,
      Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs, real_inner_smul_right,
      real_inner_smul_right]
    linear_combination (-(‖z‖ ^ 2 + a * b * ‖v‖ ^ 2)) * hab
  have hconv_val : a * convexHullQuadSub Φ x₁ + b * convexHullQuadSub Φ x₂ - a * b * ‖v‖ ^ 2 ≤
      convexHullQuadSub Φ x := by
    rw [convexHullQuadSub_def]
    refine le_csInf (convexHullQuadSub_set_nonempty Φ x) ?_
    rintro y ⟨n, α, z, hα_nn, hα_sum, hxz, rfl⟩
    let z₁ : Fin (n + 1) → E := fun i ↦ z i - b • v
    let z₂ : Fin (n + 1) → E := fun i ↦ z i + a • v
    have hxz₁ : ∑ i, α i • z₁ i = x₁ := by
      simpa [z₁, smul_sub, Finset.sum_sub_distrib, hxz, ← Finset.sum_smul, hα_sum] using hx_sub
    have hxz₂ : ∑ i, α i • z₂ i = x₂ := by
      simpa [z₂, smul_add, Finset.sum_add_distrib, hxz, ← Finset.sum_smul, hα_sum] using hx_add
    have hy₁ := csInf_le (convexHullQuadSub_set_bddBelow hψ hle x₁)
      ⟨n, α, z₁, hα_nn, hα_sum, hxz₁, rfl⟩
    have hy₂ := csInf_le (convexHullQuadSub_set_bddBelow hψ hle x₂)
      ⟨n, α, z₂, hα_nn, hα_sum, hxz₂, rfl⟩
    rw [← convexHullQuadSub_def] at hy₁ hy₂
    have hpt : ∀ i, a * (‖z₁ i‖ ^ 2 - Φ (z₁ i)) + b * (‖z₂ i‖ ^ 2 - Φ (z₂ i)) -
        a * b * ‖v‖ ^ 2 ≤ ‖z i‖ ^ 2 - Φ (z i) := fun i ↦ by
      have hz_comb : z i = a • z₁ i + b • z₂ i := by
        calc z i = (a + b) • z i := by rw [hab, one_smul]
          _ = a • (z i - b • v) + b • (z i + a • v) := by module
      have hΦi := hΦ.2 (mem_univ (z₁ i)) (mem_univ (z₂ i)) ha hb hab
      rw [← hz_comb, smul_eq_mul, smul_eq_mul] at hΦi
      linarith [hquad (z i)]
    calc a * convexHullQuadSub Φ x₁ + b * convexHullQuadSub Φ x₂ - a * b * ‖v‖ ^ 2
        ≤ a * (∑ i, α i * (‖z₁ i‖ ^ 2 - Φ (z₁ i))) +
            b * (∑ i, α i * (‖z₂ i‖ ^ 2 - Φ (z₂ i))) -
            (∑ i, α i) * (a * b * ‖v‖ ^ 2) := by
          rw [hα_sum, one_mul]
          linarith [mul_le_mul_of_nonneg_left hy₁ ha, mul_le_mul_of_nonneg_left hy₂ hb]
      _ = ∑ i, α i * (a * (‖z₁ i‖ ^ 2 - Φ (z₁ i)) + b * (‖z₂ i‖ ^ 2 - Φ (z₂ i)) -
            a * b * ‖v‖ ^ 2) := by
          simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib,
            ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ ≤ ∑ i, α i * (‖z i‖ ^ 2 - Φ (z i)) :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hpt i) (hα_nn i)
  have hx_sq : ‖x‖ ^ 2 = a * ‖x₁‖ ^ 2 + b * ‖x₂‖ ^ 2 - a * b * ‖v‖ ^ 2 := by
    have hq := hquad x; rwa [hx_sub, hx_add] at hq
  change ‖x‖ ^ 2 - convexHullQuadSub Φ x ≤ _
  linarith

/-- Whenever $\Phi, \psi : E \to \mathbb{R}$ are convex with $\Phi + \psi \le \|\cdot\|^2$ on a
finite-dimensional real inner product space $E$, the shifted envelope
$u(x) = \tilde{\Psi}(x) - \frac{1}{2}\|x\|^2$ satisfies `MeasureTheory.HasOneLipGrad`. -/
theorem hasOneLipGrad_convexHullQuadSub_sub_half_norm_sq [FiniteDimensional ℝ E]
    {Φ ψ : E → ℝ} (hΦ : ConvexOn ℝ Set.univ Φ) (hψ : ConvexOn ℝ Set.univ ψ)
    (hle : ∀ z : E, Φ z + ψ z ≤ ‖z‖ ^ 2) :
    HasOneLipGrad (fun x ↦ convexHullQuadSub Φ x - ‖x‖ ^ 2 / 2) := by
  rw [hasOneLipGrad_iff_convexOn]
  have h1 : (fun x ↦ ‖x‖ ^ 2 / 2 - (convexHullQuadSub Φ x - ‖x‖ ^ 2 / 2)) =
      fun x ↦ ‖x‖ ^ 2 - convexHullQuadSub Φ x := by ext x; ring
  have h2 : (fun x ↦ ‖x‖ ^ 2 / 2 + (convexHullQuadSub Φ x - ‖x‖ ^ 2 / 2)) =
      convexHullQuadSub Φ := by ext x; ring
  rw [h1, h2]
  exact ⟨convexOn_norm_sq_sub_convexHullQuadSub hΦ hψ hle, convexOn_convexHullQuadSub hψ hle⟩

end InnerProduct

end ConvexificationSemiconcavity

/-! ### Martingale gluing along a common third marginal -/

section MartingaleGluing

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma norm_triple_sq_le (p : E × E × E) :
    ‖p‖ ^ 2 ≤ ‖p.1‖ ^ 2 + ‖p.2.1‖ ^ 2 + ‖p.2.2‖ ^ 2 := by
  rw [Prod.norm_def, Prod.norm_def]
  rcases le_total ‖p.1‖ (max ‖p.2.1‖ ‖p.2.2‖) with h1 | h1
  · rw [max_eq_right h1]
    rcases le_total ‖p.2.1‖ ‖p.2.2‖ with h2 | h2
    · rw [max_eq_right h2]; linarith [sq_nonneg ‖p.1‖, sq_nonneg ‖p.2.1‖]
    · rw [max_eq_left h2]; linarith [sq_nonneg ‖p.1‖, sq_nonneg ‖p.2.2‖]
  · rw [max_eq_left h1]; linarith [sq_nonneg ‖p.2.1‖, sq_nonneg ‖p.2.2‖]

/-- **Martingale gluing along a common third marginal**: if $\mu, \nu, \rho \in \mathcal{P}_2(E)$
satisfy `ConvexOrder μ ρ` and `ConvexOrder ν ρ`, then there exists an equilibrium three-plan
$\pi \in \Sigma(\mu, \nu)$ whose third marginal is $\rho$. -/
theorem exists_isEquilibriumThreePlan_of_convexOrder {μ ν ρ : Measure E}
    (hμ : MemLp (id : E → E) 2 μ) (hν : MemLp (id : E → E) 2 ν)
    (hρ : MemLp (id : E → E) 2 ρ) (hμρ : ProbabilityTheory.ConvexOrder μ ρ)
    (hνρ : ProbabilityTheory.ConvexOrder ν ρ) :
    ∃ π : Measure (E × E × E), IsEquilibriumThreePlan π μ ν ∧
      π.map (fun p : E × E × E ↦ p.2.2) = ρ := by
  have : IsProbabilityMeasure μ := hμρ.hasFiniteFirstMoment_left.isProbabilityMeasure
  have : IsProbabilityMeasure ν := hνρ.hasFiniteFirstMoment_left.isProbabilityMeasure
  have : IsProbabilityMeasure ρ := hμρ.hasFiniteFirstMoment_right.isProbabilityMeasure
  obtain ⟨γ₁, hγ₁⟩ := ProbabilityTheory.exists_isMartingaleCouplingMeasure_of_convexOrder hμρ
  obtain ⟨γ₂, hγ₂⟩ := ProbabilityTheory.exists_isMartingaleCouplingMeasure_of_convexOrder hνρ
  let γ₁' := γ₁.map Prod.swap
  let γ₂' := γ₂.map Prod.swap
  have : IsFiniteMeasure γ₂ := hγ₂.isFiniteMeasure
  have : IsFiniteMeasure γ₂' := Measure.isFiniteMeasure_map γ₂ Prod.swap
  have hfst_eq : γ₁'.fst = γ₂'.fst := by
    rw [Measure.fst_map_swap, Measure.fst_map_swap, hγ₁.snd_eq, hγ₂.snd_eq]
  obtain ⟨γ, hγ_left, hγ_right⟩ := Measure.exists_glue_of_fst_eq γ₁' hfst_eq
  let perm : E × E × E → E × E × E := fun q ↦ (q.2.1, q.2.2, q.1)
  have hperm_meas : Measurable perm := by unfold perm; fun_prop
  let π := γ.map perm
  have h13 : π.map (fun p : E × E × E ↦ (p.1, p.2.2)) = γ₁ := by
    dsimp only [π]
    rw [Measure.map_map (by fun_prop) hperm_meas,
      show (fun p : E × E × E ↦ (p.1, p.2.2)) ∘ perm = Prod.swap ∘ Prod.map id Prod.fst from rfl,
      ← Measure.map_map measurable_swap (by fun_prop), hγ_left,
      Measure.map_map measurable_swap measurable_swap, Prod.swap_swap_eq, Measure.map_id]
  have h23 : π.map (fun p : E × E × E ↦ (p.2.1, p.2.2)) = γ₂ := by
    dsimp only [π]
    rw [Measure.map_map (by fun_prop) hperm_meas,
      show (fun p : E × E × E ↦ (p.2.1, p.2.2)) ∘ perm = Prod.swap ∘ Prod.map id Prod.snd from rfl,
      ← Measure.map_map measurable_swap (by fun_prop), hγ_right,
      Measure.map_map measurable_swap measurable_swap, Prod.swap_swap_eq, Measure.map_id]
  have hπ_fst : π.map Prod.fst = μ := by
    rw [show (Prod.fst : E × E × E → E) = Prod.fst ∘ (fun p : E × E × E ↦ (p.1, p.2.2)) from rfl,
      ← Measure.map_map measurable_fst (by fun_prop), h13, ← Measure.fst, hγ₁.fst_eq]
  have hπ_snd : π.map (fun p : E × E × E ↦ p.2.1) = ν := by
    rw [show (fun p : E × E × E ↦ p.2.1) = Prod.fst ∘ (fun p : E × E × E ↦ (p.2.1, p.2.2)) from rfl,
      ← Measure.map_map measurable_fst (by fun_prop), h23, ← Measure.fst, hγ₂.fst_eq]
  have hπ_trd : π.map (fun p : E × E × E ↦ p.2.2) = ρ := by
    rw [show (fun p : E × E × E ↦ p.2.2) = Prod.snd ∘ (fun p : E × E × E ↦ (p.1, p.2.2)) from rfl,
      ← Measure.map_map measurable_snd (by fun_prop), h13, ← Measure.snd, hγ₁.snd_eq]
  have hπ_prob : IsProbabilityMeasure π := ⟨by
    rw [← Set.preimage_univ (f := Prod.fst),
      ← Measure.map_apply measurable_fst MeasurableSet.univ, hπ_fst, measure_univ]⟩
  have hsq_of : ∀ {f : E × E × E → E} {η : Measure E}, Measurable f → π.map f = η →
      MemLp (id : E → E) 2 η → Integrable (fun p : E × E × E ↦ ‖f p‖ ^ 2) π :=
    fun {f η} hf hmap hη ↦ (integrable_map_measure (continuous_norm.pow 2).aestronglyMeasurable
      hf.aemeasurable).mp (hmap ▸ hη.integrable_norm_pow two_ne_zero)
  have hπ_lp : MemLp (id : E × E × E → E × E × E) 2 π := by
    refine (memLp_two_iff_integrable_sq_norm continuous_id.aestronglyMeasurable).mpr ?_
    refine (((hsq_of measurable_fst hπ_fst hμ).add
      (hsq_of (by fun_prop) hπ_snd hν)).add (hsq_of (by fun_prop) hπ_trd hρ)).mono'
      (continuous_norm.pow 2).aestronglyMeasurable (ae_of_all π fun p ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact norm_triple_sq_le p
  refine ⟨π, (isEquilibriumThreePlan_iff_isMartingaleCouplingMeasure hπ_lp).mpr ?_, hπ_trd⟩
  rw [h13, h23, hπ_trd]
  exact ⟨hγ₁, hγ₂⟩

/-- Characterization of feasible third marginals of equilibrium three-plans: $\rho$ is the third
marginal of some $\pi \in \Sigma(\mu, \nu)$ iff $\mu, \nu, \rho \in \mathcal{P}_2(E)$ and
$\mu \preceq_{\mathrm{cx}} \rho$, $\nu \preceq_{\mathrm{cx}} \rho$. -/
theorem exists_isEquilibriumThreePlan_third_eq_iff {μ ν ρ : Measure E} :
    (∃ π : Measure (E × E × E), IsEquilibriumThreePlan π μ ν ∧
        π.map (fun p : E × E × E ↦ p.2.2) = ρ) ↔
      MemLp (id : E → E) 2 μ ∧ MemLp (id : E → E) 2 ν ∧ MemLp (id : E → E) 2 ρ ∧
        ProbabilityTheory.ConvexOrder μ ρ ∧ ProbabilityTheory.ConvexOrder ν ρ :=
  ⟨fun ⟨_, hπ, htrd⟩ ↦ htrd ▸ ⟨hπ.memLp_left, hπ.memLp_right, hπ.memLp_third,
      hπ.convexOrder_left, hπ.convexOrder_right⟩,
    fun ⟨hμ, hν, hρ, hμρ, hνρ⟩ ↦ exists_isEquilibriumThreePlan_of_convexOrder hμ hν hρ hμρ hνρ⟩

end MartingaleGluing

/-! ### Strong duality helpers (Prokhorov compactness and Hahn–Banach separation) -/

section RadialRetract

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private noncomputable def radialRetract (r : ℝ) (z : E) : E := (r / max r ‖z‖) • z

private lemma continuous_radialRetract {r : ℝ} (hr : 0 < r) :
    Continuous (radialRetract r : E → E) :=
  (continuous_const.div (continuous_const.max continuous_norm) fun z ↦
    (hr.trans_le (le_max_left r ‖z‖)).ne').smul continuous_id

private lemma norm_radialRetract_le {r : ℝ} (hr : 0 < r) (z : E) : ‖radialRetract r z‖ ≤ r := by
  rw [radialRetract, norm_smul,
    Real.norm_of_nonneg (div_nonneg hr.le (hr.le.trans (le_max_left r ‖z‖)))]
  rcases le_total ‖z‖ r with hz | hz
  · rw [max_eq_left hz, div_self hr.ne', one_mul]; exact hz
  · rw [max_eq_right hz, div_mul_cancel₀ r (hr.trans_le hz).ne']

private lemma norm_sub_radialRetract_le {r : ℝ} (hr : 0 < r) (z : E) :
    ‖z - radialRetract r z‖ ≤ if r < ‖z‖ then ‖z‖ else 0 := by
  rw [radialRetract]
  rcases lt_or_ge r ‖z‖ with hz | hz
  · simp only [hz, ↓reduceIte, max_eq_right hz.le]
    rw [show z - (r / ‖z‖) • z = ((‖z‖ - r) / ‖z‖) • z by
        rw [sub_div, div_self (hr.trans hz).ne', sub_smul, one_smul],
      norm_smul, Real.norm_of_nonneg (div_nonneg (sub_nonneg.mpr hz.le) (norm_nonneg z)),
      div_mul_cancel₀ _ (hr.trans hz).ne']
    linarith
  · simp only [not_lt.mpr hz, ↓reduceIte, max_eq_left hz, div_self hr.ne', one_smul, sub_self,
      norm_zero, le_rfl]

end RadialRetract

section StrongDualityDefs

private noncomputable def secondMomentBall (E : Type*) [NormedAddCommGroup E] [MeasurableSpace E]
    (M : ℝ) : Set (ProbabilityMeasure E) :=
  {ρ : ProbabilityMeasure E |
    ∫⁻ z : E, ENNReal.ofReal (‖z‖ ^ 2) ∂ρ.toMeasure ≤ ENNReal.ofReal M}

private abbrev LipConvexFn (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  {f : E → ℝ // ConvexOn ℝ Set.univ f ∧ ∃ K : ℝ≥0, LipschitzWith K f}

private def sepCone {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    (μ ν : Measure E) {m n : ℕ} (φ : Fin m → LipConvexFn E) (ψ : Fin n → LipConvexFn E) :
    Set (ℝ × (Fin m → ℝ) × (Fin n → ℝ)) :=
  {p | ∃ ρ : Measure E, IsProbabilityMeasure ρ ∧ MemLp (id : E → E) 2 ρ ∧
    ∫ z : E, ‖z‖ ^ 2 ∂ρ ≤ p.1 ∧
    (∀ i : Fin m, ∫ x : E, (φ i).val x ∂μ - ∫ z : E, (φ i).val z ∂ρ ≤ p.2.1 i) ∧
    (∀ j : Fin n, ∫ y : E, (ψ j).val y ∂ν - ∫ z : E, (ψ j).val z ∂ρ ≤ p.2.2 j)}

end StrongDualityDefs

section StrongDualityHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma integrable_and_integral_finset_sum {α ι : Type*} [MeasurableSpace α]
    (η : Measure α) (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) η) :
    Integrable (fun a ↦ ∑ i ∈ s, f i a) η ∧
      ∫ a, (∑ i ∈ s, f i a) ∂η = ∑ i ∈ s, ∫ a, f i a ∂η := by
  classical
  induction s using Finset.cons_induction_on with
  | empty => simp
  | cons i t _ ih =>
    rw [Finset.forall_mem_cons] at hf
    obtain ⟨ht_int, ht_eq⟩ := ih hf.2
    simp_rw [Finset.sum_cons]
    exact ⟨hf.1.add ht_int, by rw [integral_add hf.1 ht_int, ht_eq]⟩

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private lemma lintegral_ofReal_norm_sq_eq {η : Measure E}
    (hη : MemLp (id : E → E) 2 η) :
    ∫⁻ z : E, ENNReal.ofReal (‖z‖ ^ 2) ∂η = ENNReal.ofReal (∫ z : E, ‖z‖ ^ 2 ∂η) :=
  (ofReal_integral_eq_lintegral_ofReal (hη.integrable_norm_pow two_ne_zero)
    (ae_of_all _ fun _ ↦ sq_nonneg _)).symm

private lemma memLp_and_integral_sq_le_of_mem_secondMomentBall {M : ℝ} (hM_nn : 0 ≤ M)
    {ρ : ProbabilityMeasure E} (hρ : ρ ∈ secondMomentBall E M) :
    MemLp (id : E → E) 2 ρ.toMeasure ∧ ∫ z : E, ‖z‖ ^ 2 ∂ρ.toMeasure ≤ M := by
  have hsq_int : Integrable (fun z : E ↦ ‖z‖ ^ 2) ρ.toMeasure := by
    refine ⟨(continuous_norm.pow 2).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, show (fun z : E ↦ ‖‖z‖ ^ 2‖ₑ) = fun z ↦ ENNReal.ofReal (‖z‖ ^ 2) by
      ext z; simp only [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg ‖z‖)]]
    exact hρ.trans_lt ENNReal.ofReal_lt_top
  have hlp : MemLp (id : E → E) 2 ρ.toMeasure :=
    (memLp_two_iff_integrable_sq_norm continuous_id.aestronglyMeasurable).mpr hsq_int
  refine ⟨hlp, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff hM_nn, ← lintegral_ofReal_norm_sq_eq hlp]
  exact hρ

private lemma isCompact_secondMomentBall {M : ℝ} (hM_nn : 0 ≤ M) :
    IsCompact (secondMomentBall E M) := by
  have hclosed : IsClosed (secondMomentBall E M) :=
    TauCeti.isClosed_setOfPred_lintegral_le_probabilityMeasure
      (ENNReal.continuous_ofReal.comp (continuous_norm.pow 2)).lowerSemicontinuous
      (ENNReal.ofReal M)
  have htight : IsTightMeasureSet (ProbabilityMeasure.toMeasure '' secondMomentBall E M) := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    rcases eq_or_ne ε ⊤ with rfl | hε_top
    · exact ⟨∅, isCompact_empty, fun _ _ ↦ le_top⟩
    have hε_pos : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hε_top
    let R : ℝ := Real.sqrt (M / ε.toReal) + 1
    have hR_pos : 0 < R := by positivity
    refine ⟨Metric.closedBall (0 : E) R, isCompact_closedBall _ _, ?_⟩
    rintro _ ⟨ρ, hρ, rfl⟩
    have hmarkov := mul_meas_ge_le_lintegral (μ := ρ.toMeasure)
      ((continuous_norm.pow 2).measurable.ennreal_ofReal) (ENNReal.ofReal (R ^ 2))
    have hsub : (Metric.closedBall (0 : E) R)ᶜ ⊆
        {z : E | ENNReal.ofReal (R ^ 2) ≤ ENNReal.ofReal (‖z‖ ^ 2)} := fun z hz ↦ by
      rw [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hz
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hR_pos.le hz.le 2)
    have hmul := (mul_le_mul_of_nonneg_left (measure_mono hsub) (by positivity)).trans
      (hmarkov.trans hρ)
    have hdiv : ρ.toMeasure (Metric.closedBall (0 : E) R)ᶜ ≤
        ENNReal.ofReal M / ENNReal.ofReal (R ^ 2) :=
      (ENNReal.le_div_iff_mul_le
        (Or.inl (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hR_pos)).ne')
        (Or.inl ENNReal.ofReal_ne_top)).mpr (by rw [mul_comm]; exact hmul)
    refine hdiv.trans ?_
    rw [← ENNReal.ofReal_div_of_pos (sq_pos_of_pos hR_pos), ← ENNReal.ofReal_toReal hε_top,
      ENNReal.ofReal_le_ofReal_iff hε_pos.le, div_le_iff₀ (sq_pos_of_pos hR_pos)]
    have hsqR : M / ε.toReal ≤ R ^ 2 := by
      rw [← Real.sq_sqrt (div_nonneg hM_nn hε_pos.le)]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (by linarith) 2
    calc M = ε.toReal * (M / ε.toReal) := by field_simp [hε_pos.ne']
      _ ≤ ε.toReal * R ^ 2 := mul_le_mul_of_nonneg_left hsqR hε_pos.le
  simpa only [hclosed.closure_eq] using isCompact_closure_of_isTightMeasureSet htight

private lemma continuousOn_integral_of_lipschitzWith {M : ℝ} (hM_nn : 0 ≤ M)
    {K : ℝ≥0} {φ : E → ℝ} (hlip : LipschitzWith K φ) :
    ContinuousOn (fun ρ : ProbabilityMeasure E ↦ ∫ z : E, φ z ∂ρ.toMeasure)
      (secondMomentBall E M) := by
  let G : ℕ → E →ᵇ ℝ := fun n ↦
    let r : ℝ := (n : ℝ) + 1
    have hr : 0 < r := by positivity
    { toFun := fun z ↦ φ (radialRetract r z)
      continuous_toFun := hlip.continuous.comp (continuous_radialRetract hr)
      map_bounded' := by
        have hbd : ∀ z : E, |φ (radialRetract r z)| ≤ |φ 0| + (K : ℝ) * r := fun z ↦ by
          have hd : |φ (radialRetract r z) - φ 0| ≤ (K : ℝ) * ‖radialRetract r z‖ := by
            simpa only [Real.dist_eq, dist_zero_right] using hlip.dist_le_mul (radialRetract r z) 0
          calc |φ (radialRetract r z)| = |φ 0 + (φ (radialRetract r z) - φ 0)| := by ring_nf
            _ ≤ |φ 0| + |φ (radialRetract r z) - φ 0| := abs_add_le _ _
            _ ≤ |φ 0| + (K : ℝ) * r := add_le_add le_rfl
                (hd.trans (mul_le_mul_of_nonneg_left (norm_radialRetract_le hr z) K.val_nonneg))
        exact ⟨2 * (|φ 0| + (K : ℝ) * r), fun x y ↦
          Real.dist_eq _ _ ▸ (abs_sub _ _).trans (by linarith [hbd x, hbd y])⟩ }
  intro ρ₀ hρ₀
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_gt (3 * (K : ℝ) * (M + 1) / ε)
  let r : ℝ := (n : ℝ) + 1
  have hr : 0 < r := by positivity
  have herr : ∀ ρ ∈ secondMomentBall E M,
      |∫ z, φ z ∂ρ.toMeasure - ∫ z, G n z ∂ρ.toMeasure| ≤ ε / 3 := fun ρ hρ ↦ by
    have := ρ.prop
    obtain ⟨hρ_lp, hρ_sq⟩ := memLp_and_integral_sq_le_of_mem_secondMomentBall hM_nn hρ
    have hφ_int := ProbabilityTheory.integrable_of_lipschitzWith_of_integrable_id
      (hρ_lp.integrable one_le_two) hlip
    have hG_int : Integrable (G n) ρ.toMeasure := (G n).integrable ρ.toMeasure
    rw [← integral_sub hφ_int hG_int, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hpt : ∀ z : E, ‖φ z - G n z‖ ≤ ((K : ℝ) / r) * ‖z‖ ^ 2 := fun z ↦ by
      rw [Real.norm_eq_abs, ← Real.dist_eq]
      calc dist (φ z) (φ (radialRetract r z))
          ≤ (K : ℝ) * ‖z - radialRetract r z‖ := by
            simpa only [dist_eq_norm] using hlip.dist_le_mul z (radialRetract r z)
        _ ≤ (K : ℝ) * (if r < ‖z‖ then ‖z‖ else 0) :=
            mul_le_mul_of_nonneg_left (norm_sub_radialRetract_le hr z) K.val_nonneg
        _ ≤ ((K : ℝ) / r) * ‖z‖ ^ 2 := by
            split_ifs with hgt
            · have hzr : ‖z‖ ≤ ‖z‖ ^ 2 / r := by rw [le_div_iff₀ hr]; nlinarith [norm_nonneg z]
              calc (K : ℝ) * ‖z‖ ≤ (K : ℝ) * (‖z‖ ^ 2 / r) :=
                  mul_le_mul_of_nonneg_left hzr K.val_nonneg
                _ = ((K : ℝ) / r) * ‖z‖ ^ 2 := by ring
            · simp only [mul_zero]; positivity
    refine (integral_mono (hφ_int.sub hG_int).norm
      ((hρ_lp.integrable_norm_pow two_ne_zero).const_mul ((K : ℝ) / r)) hpt).trans ?_
    rw [integral_const_mul]
    calc ((K : ℝ) / r) * ∫ z : E, ‖z‖ ^ 2 ∂ρ.toMeasure
        ≤ ((K : ℝ) / r) * M := mul_le_mul_of_nonneg_left hρ_sq (by positivity)
      _ ≤ ε / 3 := by
          rw [div_mul_eq_mul_div, div_le_iff₀ hr]
          have hlt := (div_lt_iff₀ hε).mp (hn.trans (lt_add_one (n : ℝ)))
          nlinarith [K.val_nonneg, hM_nn, hε]
  have hG_tend : Tendsto (fun ρ : ProbabilityMeasure E ↦ ∫ z, G n z ∂ρ.toMeasure)
      (𝓝[secondMomentBall E M] ρ₀) (𝓝 (∫ z, G n z ∂ρ₀.toMeasure)) :=
    (ProbabilityMeasure.continuous_integral (G n)).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  filter_upwards [Metric.tendsto_nhds.mp hG_tend (ε / 3) (by positivity), self_mem_nhdsWithin]
    with ρ hρ_near hρ
  rw [Real.dist_eq] at hρ_near ⊢
  have htri : |∫ z, φ z ∂ρ.toMeasure - ∫ z, φ z ∂ρ₀.toMeasure| ≤
      |∫ z, φ z ∂ρ.toMeasure - ∫ z, G n z ∂ρ.toMeasure| +
      |∫ z, G n z ∂ρ.toMeasure - ∫ z, G n z ∂ρ₀.toMeasure| +
      |∫ z, G n z ∂ρ₀.toMeasure - ∫ z, φ z ∂ρ₀.toMeasure| := by
    calc _ = |(∫ z, φ z ∂ρ.toMeasure - ∫ z, G n z ∂ρ.toMeasure) +
          (∫ z, G n z ∂ρ.toMeasure - ∫ z, G n z ∂ρ₀.toMeasure) +
          (∫ z, G n z ∂ρ₀.toMeasure - ∫ z, φ z ∂ρ₀.toMeasure)| := by ring_nf
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  rw [abs_sub_comm (∫ z, G n z ∂ρ₀.toMeasure)] at htri
  linarith [herr ρ hρ, herr ρ₀ hρ₀]

private lemma exists_fin_lipConvex_sep {μ ν : Measure E} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : MemLp (id : E → E) 2 μ) (hν : MemLp (id : E → E) 2 ν)
    {α : ℝ} (hα_lt : α < sInf ((fun ρ : Measure E ↦ ∫ z : E, ‖z‖ ^ 2 ∂ρ) ''
      {ρ : Measure E | MemLp (id : E → E) 2 ρ ∧
        ProbabilityTheory.ConvexOrder μ ρ ∧ ProbabilityTheory.ConvexOrder ν ρ})) :
    ∃ (m n : ℕ) (φ : Fin m → LipConvexFn E) (ψ : Fin n → LipConvexFn E),
      ∀ ρ : ProbabilityMeasure E, MemLp (id : E → E) 2 ρ.toMeasure →
        ∫ z : E, ‖z‖ ^ 2 ∂ρ.toMeasure ≤ α →
        (∀ i : Fin m, ∫ x : E, (φ i).val x ∂μ ≤ ∫ z : E, (φ i).val z ∂ρ.toMeasure) →
        (∀ j : Fin n, ∫ y : E, (ψ j).val y ∂ν ≤ ∫ z : E, (ψ j).val z ∂ρ.toMeasure) → False := by
  classical
  by_cases hα_neg : α < 0
  · refine ⟨0, 0, Fin.elim0, Fin.elim0, fun ρ _ hρ_sq _ _ ↦ ?_⟩
    linarith [integral_nonneg (μ := ρ.toMeasure) fun z : E ↦ sq_nonneg ‖z‖]
  have hα_nn : 0 ≤ α := not_lt.mp hα_neg
  let Pα := secondMomentBall E α
  have hμ_ffm : ProbabilityTheory.HasFiniteFirstMoment μ :=
    ProbabilityTheory.hasFiniteFirstMoment_iff.mpr ⟨inferInstance, hμ.integrable one_le_two⟩
  have hν_ffm : ProbabilityTheory.HasFiniteFirstMoment ν :=
    ProbabilityTheory.hasFiniteFirstMoment_iff.mpr ⟨inferInstance, hν.integrable one_le_two⟩
  let F : LipConvexFn E ⊕ LipConvexFn E → Set (ProbabilityMeasure E) := Sum.elim
    (fun φ ↦ Pα ∩ {ρ : ProbabilityMeasure E | ∫ x, φ.val x ∂μ ≤ ∫ z, φ.val z ∂ρ.toMeasure})
    (fun ψ ↦ Pα ∩ {ρ : ProbabilityMeasure E | ∫ y, ψ.val y ∂ν ≤ ∫ z, ψ.val z ∂ρ.toMeasure})
  have hPα_closed : IsClosed Pα :=
    TauCeti.isClosed_setOfPred_lintegral_le_probabilityMeasure
      (ENNReal.continuous_ofReal.comp (continuous_norm.pow 2)).lowerSemicontinuous
      (ENNReal.ofReal α)
  have hF_closed : ∀ s, IsClosed (F s) := fun s ↦ by
    rcases s with φ | ψ <;> obtain ⟨_, hlip⟩ := (by assumption : LipConvexFn E).property.2
    · exact (continuousOn_integral_of_lipschitzWith hα_nn hlip).preimage_isClosed_of_isClosed
        hPα_closed isClosed_Ici
    · exact (continuousOn_integral_of_lipschitzWith hα_nn hlip).preimage_isClosed_of_isClosed
        hPα_closed isClosed_Ici
  have hF_empty : Disjoint Pα (⋂ s, F s) := by
    rw [Set.disjoint_left]
    intro ρ hρ_mem hmem
    rw [mem_iInter] at hmem
    have := ρ.prop
    obtain ⟨hρ_lp, hρ_sq⟩ := memLp_and_integral_sq_le_of_mem_secondMomentBall hα_nn hρ_mem
    have hρ_ffm : ProbabilityTheory.HasFiniteFirstMoment ρ.toMeasure :=
      ProbabilityTheory.hasFiniteFirstMoment_iff.mpr ⟨inferInstance, hρ_lp.integrable one_le_two⟩
    have hcx_μ : ProbabilityTheory.ConvexOrder μ ρ.toMeasure :=
      ProbabilityTheory.convexOrder_iff_forall_lipschitz.mpr ⟨hμ_ffm, hρ_ffm, fun K f hf hlip ↦
        (hmem (Sum.inl ⟨f, hf, K, hlip⟩)).2⟩
    have hcx_ν : ProbabilityTheory.ConvexOrder ν ρ.toMeasure :=
      ProbabilityTheory.convexOrder_iff_forall_lipschitz.mpr ⟨hν_ffm, hρ_ffm, fun K f hf hlip ↦
        (hmem (Sum.inr ⟨f, hf, K, hlip⟩)).2⟩
    have hV_le : sInf ((fun η : Measure E ↦ ∫ z : E, ‖z‖ ^ 2 ∂η) ''
        {η : Measure E | MemLp (id : E → E) 2 η ∧
          ProbabilityTheory.ConvexOrder μ η ∧ ProbabilityTheory.ConvexOrder ν η}) ≤
        ∫ z : E, ‖z‖ ^ 2 ∂ρ.toMeasure :=
      csInf_le ⟨0, by rintro _ ⟨η, _, rfl⟩; exact integral_nonneg fun _ ↦ sq_nonneg _⟩
        ⟨ρ.toMeasure, ⟨hρ_lp, hcx_μ, hcx_ν⟩, rfl⟩
    linarith
  obtain ⟨t, ht_empty⟩ :=
    (isCompact_secondMomentBall hα_nn).elim_finite_subfamily_closed F hF_closed hF_empty
  let t₁ := t.preimage Sum.inl Sum.inl_injective.injOn
  let t₂ := t.preimage Sum.inr Sum.inr_injective.injOn
  let e₁ := t₁.equivFin.symm
  let e₂ := t₂.equivFin.symm
  refine ⟨t₁.card, t₂.card, fun i ↦ (e₁ i).val, fun j ↦ (e₂ j).val,
    fun ρ hρ_lp hρ_sq hφ hψ ↦ ?_⟩
  have hρ_mem : ρ ∈ Pα := by
    have := ρ.prop
    change ∫⁻ z, ENNReal.ofReal (‖z‖ ^ 2) ∂ρ.toMeasure ≤ ENNReal.ofReal α
    rw [lintegral_ofReal_norm_sq_eq hρ_lp]
    exact ENNReal.ofReal_le_ofReal hρ_sq
  have hnot : ρ ∈ ⋂ s ∈ t, F s := mem_iInter₂.mpr fun s hs ↦ by
    rcases s with φ | ψ
    · exact ⟨hρ_mem, by simpa [F, e₁] using hφ (e₁.symm ⟨φ, Finset.mem_preimage.mpr hs⟩)⟩
    · exact ⟨hρ_mem, by simpa [F, e₂] using hψ (e₂.symm ⟨ψ, Finset.mem_preimage.mpr hs⟩)⟩
  exact Set.disjoint_left.mp ht_empty hρ_mem hnot

omit [FiniteDimensional ℝ E] in
private lemma convex_sepCone {μ ν : Measure E} {m n : ℕ}
    (φ : Fin m → LipConvexFn E) (ψ : Fin n → LipConvexFn E) :
    Convex ℝ (sepCone μ ν φ ψ) := by
  rintro p₁ ⟨ρ₁, h1_p, h1_lp, h1_sq, h1_φ, h1_ψ⟩
    p₂ ⟨ρ₂, h2_p, h2_lp, h2_sq, h2_φ, h2_ψ⟩ a b ha hb hab
  let ρ : Measure E := ENNReal.ofReal a • ρ₁ + ENNReal.ofReal b • ρ₂
  have hρ_prob : IsProbabilityMeasure ρ := ⟨by
    simp only [ρ, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      measure_univ, mul_one, ← ENNReal.ofReal_add ha hb, hab, ENNReal.ofReal_one]⟩
  have hρ_lp : MemLp (id : E → E) 2 ρ :=
    (h1_lp.smul_measure ENNReal.ofReal_ne_top).add_measure
      (h2_lp.smul_measure ENNReal.ofReal_ne_top)
  have hmix : ∀ f : E → ℝ, Integrable f ρ₁ → Integrable f ρ₂ →
      ∫ z, f z ∂ρ = a * ∫ z, f z ∂ρ₁ + b * ∫ z, f z ∂ρ₂ := fun f hf₁ hf₂ ↦ by
    rw [integral_add_measure (hf₁.smul_measure ENNReal.ofReal_ne_top)
      (hf₂.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
      ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb, smul_eq_mul, smul_eq_mul]
  refine ⟨ρ, hρ_prob, hρ_lp, ?_, fun i ↦ ?_, fun j ↦ ?_⟩
  · rw [hmix (fun z : E ↦ ‖z‖ ^ 2) (h1_lp.integrable_norm_pow two_ne_zero)
      (h2_lp.integrable_norm_pow two_ne_zero)]
    exact add_le_add (mul_le_mul_of_nonneg_left h1_sq ha) (mul_le_mul_of_nonneg_left h2_sq hb)
  · obtain ⟨_, hK₁⟩ := (φ i).property.2
    rw [hmix _ (ProbabilityTheory.integrable_of_lipschitzWith_of_integrable_id
        (h1_lp.integrable one_le_two) hK₁)
      (ProbabilityTheory.integrable_of_lipschitzWith_of_integrable_id
        (h2_lp.integrable one_le_two) hK₁)]
    have h1m := mul_le_mul_of_nonneg_left (h1_φ i) ha
    have h2m := mul_le_mul_of_nonneg_left (h2_φ i) hb
    have hsum : a * ∫ x, (φ i).val x ∂μ + b * ∫ x, (φ i).val x ∂μ = ∫ x, (φ i).val x ∂μ := by
      rw [← add_mul, hab, one_mul]
    change _ ≤ a * p₁.2.1 i + b * p₂.2.1 i; linarith
  · obtain ⟨_, hK₂⟩ := (ψ j).property.2
    rw [hmix _ (ProbabilityTheory.integrable_of_lipschitzWith_of_integrable_id
        (h1_lp.integrable one_le_two) hK₂)
      (ProbabilityTheory.integrable_of_lipschitzWith_of_integrable_id
        (h2_lp.integrable one_le_two) hK₂)]
    have h1m := mul_le_mul_of_nonneg_left (h1_ψ j) ha
    have h2m := mul_le_mul_of_nonneg_left (h2_ψ j) hb
    have hsum : a * ∫ y, (ψ j).val y ∂ν + b * ∫ y, (ψ j).val y ∂ν = ∫ y, (ψ j).val y ∂ν := by
      rw [← add_mul, hab, one_mul]
    change _ ≤ a * p₁.2.2 j + b * p₂.2.2 j; linarith

private lemma isClosed_sepCone {μ ν : Measure E} {m n : ℕ}
    (φ : Fin m → LipConvexFn E) (ψ : Fin n → LipConvexFn E) :
    IsClosed (sepCone μ ν φ ψ) := by
  refine IsSeqClosed.isClosed fun p p₀ hp_mem hp_tend ↦ ?_
  choose ρ hp_prob hp_lp hp_sq hp_φ hp_ψ using hp_mem
  have hp1_tend : Tendsto (fun k ↦ (p k).1) atTop (𝓝 p₀.1) :=
    continuous_fst.continuousAt.tendsto.comp hp_tend
  obtain ⟨k₀, hk₀⟩ := Metric.tendsto_atTop.mp hp1_tend 1 one_pos
  let M : ℝ := max (p₀.1 + 1) 0
  have hM_nn : 0 ≤ M := le_max_right _ _
  let ρP : ℕ → ProbabilityMeasure E := fun k ↦ ⟨ρ k, hp_prob k⟩
  have hmem_PM : ∀ k ≥ k₀, ρP k ∈ secondMomentBall E M := fun k hk ↦ by
    have hk_le : (p k).1 ≤ M := (by
      linarith [(abs_lt.mp (Real.dist_eq _ _ ▸ hk₀ k hk)).2] : (p k).1 ≤ p₀.1 + 1).trans
      (le_max_left _ _)
    change ∫⁻ z, ENNReal.ofReal (‖z‖ ^ 2) ∂ρ k ≤ ENNReal.ofReal M
    rw [lintegral_ofReal_norm_sq_eq (hp_lp k)]
    exact ENNReal.ofReal_le_ofReal ((hp_sq k).trans hk_le)
  obtain ⟨ρ₀, hρ₀_mem, hρ₀_cl⟩ :=
    (isCompact_secondMomentBall hM_nn).exists_mapClusterPt_of_frequently
      (Eventually.frequently (eventually_atTop.mpr ⟨k₀, hmem_PM⟩))
  obtain ⟨U, hU_le, hU_tend⟩ := mapClusterPt_iff_ultrafilter.mp hρ₀_cl
  have := ρ₀.prop
  obtain ⟨hρ₀_lp, _⟩ := memLp_and_integral_sq_le_of_mem_secondMomentBall hM_nn hρ₀_mem
  have hp_U : Tendsto p U (𝓝 p₀) := hp_tend.mono_left hU_le
  have hp₀_nn : 0 ≤ p₀.1 := ge_of_tendsto hp1_tend
    (Eventually.of_forall fun k ↦ (integral_nonneg fun _ ↦ sq_nonneg _).trans (hp_sq k))
  have hlint_le : ∫⁻ z, ENNReal.ofReal (‖z‖ ^ 2) ∂ρ₀.toMeasure ≤ ENNReal.ofReal p₀.1 := by
    refine (TauCeti.le_liminf_lintegral_of_tendsto_probabilityMeasure
      (ENNReal.continuous_ofReal.comp (continuous_norm.pow 2)).lowerSemicontinuous
      hU_tend).trans ?_
    have hev_le : ∀ᶠ k in U, ∫⁻ z, ENNReal.ofReal (‖z‖ ^ 2) ∂(ρP k).toMeasure ≤
        ENNReal.ofReal (p k).1 := Eventually.of_forall fun k ↦ by
      change ∫⁻ z, ENNReal.ofReal (‖z‖ ^ 2) ∂ρ k ≤ ENNReal.ofReal (p k).1
      rw [lintegral_ofReal_norm_sq_eq (hp_lp k)]
      exact ENNReal.ofReal_le_ofReal (hp_sq k)
    have h_ev_tend : Tendsto (fun k ↦ ENNReal.ofReal (p k).1) U (𝓝 (ENNReal.ofReal p₀.1)) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (continuous_fst.continuousAt.tendsto.comp hp_U)
    exact (liminf_le_liminf hev_le).trans_eq h_ev_tend.liminf_eq
  have hρ₀_sq : ∫ z : E, ‖z‖ ^ 2 ∂ρ₀.toMeasure ≤ p₀.1 := by
    rw [← ENNReal.ofReal_le_ofReal_iff hp₀_nn, ← lintegral_ofReal_norm_sq_eq hρ₀_lp]
    exact hlint_le
  have hρP_within : Tendsto ρP U (𝓝[secondMomentBall E M] ρ₀) :=
    tendsto_nhdsWithin_iff.mpr ⟨hU_tend, (eventually_atTop.mpr ⟨k₀, hmem_PM⟩).filter_mono hU_le⟩
  refine ⟨ρ₀.toMeasure, inferInstance, hρ₀_lp, hρ₀_sq, fun i ↦ ?_, fun j ↦ ?_⟩
  · obtain ⟨_, hK₁⟩ := (φ i).property.2
    exact le_of_tendsto_of_tendsto (tendsto_const_nhds.sub
        ((continuousOn_integral_of_lipschitzWith hM_nn hK₁ ρ₀ hρ₀_mem).tendsto.comp hρP_within))
      (((continuous_apply i).comp (continuous_fst.comp continuous_snd)).continuousAt.tendsto.comp
        hp_U)
      (Eventually.of_forall fun k ↦ hp_φ k i)
  · obtain ⟨_, hK₂⟩ := (ψ j).property.2
    exact le_of_tendsto_of_tendsto (tendsto_const_nhds.sub
        ((continuousOn_integral_of_lipschitzWith hM_nn hK₂ ρ₀ hρ₀_mem).tendsto.comp hρP_within))
      (((continuous_apply j).comp (continuous_snd.comp continuous_snd)).continuousAt.tendsto.comp
        hp_U)
      (Eventually.of_forall fun k ↦ hp_ψ k j)

private lemma dual_convex_strict_lt_of_sep {μ ν : Measure E} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : MemLp (id : E → E) 2 μ) (hν : MemLp (id : E → E) 2 ν)
    (hmean : measureMean μ = measureMean ν)
    {α : ℝ} (hα_lt : α < sInf ((fun ρ : Measure E ↦ ∫ z : E, ‖z‖ ^ 2 ∂ρ) ''
      {ρ : Measure E | MemLp (id : E → E) 2 ρ ∧
        ProbabilityTheory.ConvexOrder μ ρ ∧ ProbabilityTheory.ConvexOrder ν ρ})) :
    ∃ Φ Ψ : E → ℝ, ConvexOn ℝ Set.univ Φ ∧ ConvexOn ℝ Set.univ Ψ ∧
      (∀ z : E, Φ z + Ψ z ≤ ‖z‖ ^ 2) ∧
      Integrable Φ μ ∧ Integrable Ψ ν ∧
      α < (∫ x : E, Φ x ∂μ) + (∫ y : E, Ψ y ∂ν) := by
  classical
  obtain ⟨m, n, φ, ψ, hno⟩ := exists_fin_lipConvex_sep hμ hν hα_lt
  let W := ℝ × (Fin m → ℝ) × (Fin n → ℝ)
  let K : Set W := sepCone μ ν φ ψ
  have hnot_mem : (α, (0 : Fin m → ℝ), (0 : Fin n → ℝ)) ∉ K := by
    rintro ⟨ρ, hρ_prob, hρ_lp, hsq, hφ, hψ⟩
    exact hno ⟨ρ, hρ_prob⟩ hρ_lp hsq
      (fun i ↦ by have hi := hφ i; simp only [Pi.zero_apply, sub_nonpos] at hi; exact hi)
      (fun j ↦ by have hj := hψ j; simp only [Pi.zero_apply, sub_nonpos] at hj; exact hj)
  obtain ⟨L, u, hLu_lt, hu_lt⟩ :=
    geometric_hahn_banach_point_closed (convex_sepCone φ ψ) (isClosed_sepCone φ ψ) hnot_mem
  let lam0 : ℝ := L (1, 0, 0)
  let a : Fin m → ℝ := fun i ↦ L (0, Pi.single i 1, 0)
  let b : Fin n → ℝ := fun j ↦ L (0, 0, Pi.single j 1)
  have hL_decomp : ∀ (r : ℝ) (v : Fin m → ℝ) (w : Fin n → ℝ),
      L (r, v, w) = lam0 * r + (∑ i, a i * v i) + (∑ j, b j * w j) := fun r v w ↦ by
    have hpt : (r, v, w) = r • ((1 : ℝ), (0 : Fin m → ℝ), (0 : Fin n → ℝ)) +
        (∑ i : Fin m, v i • ((0 : ℝ), Pi.single i (1 : ℝ), (0 : Fin n → ℝ))) +
        (∑ j : Fin n, w j • ((0 : ℝ), (0 : Fin m → ℝ), Pi.single j (1 : ℝ))) := by
      refine Prod.ext ?_ (Prod.ext (funext fun i ↦ ?_) (funext fun j ↦ ?_)) <;>
        simp [Prod.fst_sum, Prod.snd_sum, Pi.single_apply]
    conv_lhs => rw [hpt]
    simp only [map_add, map_sum, map_smul, smul_eq_mul, lam0, a, b]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (mul_comm _ _) ?_) ?_
    · exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    · exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  obtain ⟨π₀, hπ₀, _⟩ := exists_isEquilibriumThreePlan_of_measureMean_eq hμ hν hmean
  let ρ₀ : Measure E := π₀.map (fun p : E × E × E ↦ p.2.2)
  have : IsProbabilityMeasure ρ₀ := hπ₀.isProbabilityMeasure_third
  have hρ₀_lp : MemLp (id : E → E) 2 ρ₀ := hπ₀.memLp_third
  have hcx_le : ∀ {η : Measure E} (hη : MemLp (id : E → E) 2 η)
      (hcx : ProbabilityTheory.ConvexOrder η ρ₀) (f : LipConvexFn E),
      ∫ x : E, f.val x ∂η - ∫ z : E, f.val z ∂ρ₀ ≤ 0 := fun {η} hη hcx f ↦ by
    have := hcx.hasFiniteFirstMoment_left.isProbabilityMeasure
    obtain ⟨_, hK⟩ := f.property.2
    linarith [hcx.integral_le f.property.1 hK.continuous
      (ProbabilityTheory.integrable_of_lipschitzWith_of_integrable_id
        (hη.integrable one_le_two) hK)
      (ProbabilityTheory.integrable_of_lipschitzWith_of_integrable_id
        (hρ₀_lp.integrable one_le_two) hK)]
  have hφ₀_le := fun i ↦ hcx_le hμ hπ₀.convexOrder_left (φ i)
  have hψ₀_le := fun j ↦ hcx_le hν hπ₀.convexOrder_right (ψ j)
  have hp₀_mem : (∫ z : E, ‖z‖ ^ 2 ∂ρ₀, (0 : Fin m → ℝ), (0 : Fin n → ℝ)) ∈ K :=
    ⟨ρ₀, inferInstance, hρ₀_lp, le_rfl, hφ₀_le, hψ₀_le⟩
  have ha_nn : ∀ i, 0 ≤ a i := fun i ↦ by
    by_contra! hneg
    let t : ℝ := (|u - lam0 * ∫ z : E, ‖z‖ ^ 2 ∂ρ₀| + 1) / (-a i)
    have ht_pos : 0 < t := div_pos (by positivity) (neg_pos.mpr hneg)
    have hlt := hu_lt _ (⟨ρ₀, inferInstance, hρ₀_lp, le_rfl,
      fun k ↦ (hφ₀_le k).trans (by by_cases hk : k = i <;> simp [hk, ht_pos.le]),
      hψ₀_le⟩ : (∫ z : E, ‖z‖ ^ 2 ∂ρ₀, Pi.single (M := fun _ ↦ ℝ) i t, (0 : Fin n → ℝ)) ∈ K)
    rw [hL_decomp, Finset.sum_eq_single i (fun k _ hk ↦ by simp [hk]) (by simp)] at hlt
    simp only [Pi.single_eq_same, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero] at hlt
    have hat : a i * t = -(|u - lam0 * ∫ z : E, ‖z‖ ^ 2 ∂ρ₀| + 1) := by
      dsimp only [t]; field_simp [hneg.ne]
    linarith [neg_abs_le (u - lam0 * ∫ z : E, ‖z‖ ^ 2 ∂ρ₀)]
  have hb_nn : ∀ j, 0 ≤ b j := fun j ↦ by
    by_contra! hneg
    let t : ℝ := (|u - lam0 * ∫ z : E, ‖z‖ ^ 2 ∂ρ₀| + 1) / (-b j)
    have ht_pos : 0 < t := div_pos (by positivity) (neg_pos.mpr hneg)
    have hlt := hu_lt _ (⟨ρ₀, inferInstance, hρ₀_lp, le_rfl, hφ₀_le,
      fun k ↦ (hψ₀_le k).trans (by by_cases hk : k = j <;> simp [hk, ht_pos.le])⟩ :
      (∫ z : E, ‖z‖ ^ 2 ∂ρ₀, (0 : Fin m → ℝ), Pi.single (M := fun _ ↦ ℝ) j t) ∈ K)
    rw [hL_decomp, Finset.sum_eq_single j (fun k _ hk ↦ by simp [hk]) (by simp)] at hlt
    simp only [Pi.single_eq_same, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero] at hlt
    have hbt : b j * t = -(|u - lam0 * ∫ z : E, ‖z‖ ^ 2 ∂ρ₀| + 1) := by
      dsimp only [t]; field_simp [hneg.ne]
    linarith [neg_abs_le (u - lam0 * ∫ z : E, ‖z‖ ^ 2 ∂ρ₀)]
  have hV_le : sInf ((fun η : Measure E ↦ ∫ z : E, ‖z‖ ^ 2 ∂η) ''
      {η : Measure E | MemLp (id : E → E) 2 η ∧
        ProbabilityTheory.ConvexOrder μ η ∧ ProbabilityTheory.ConvexOrder ν η}) ≤
      ∫ z : E, ‖z‖ ^ 2 ∂ρ₀ :=
    csInf_le ⟨0, by rintro _ ⟨η, _, rfl⟩; exact integral_nonneg fun _ ↦ sq_nonneg _⟩
      ⟨ρ₀, ⟨hρ₀_lp, hπ₀.convexOrder_left, hπ₀.convexOrder_right⟩, rfl⟩
  have hlam0_pos : 0 < lam0 := by
    have h1 : lam0 * α < u := by simpa [hL_decomp] using hLu_lt
    have h2 : u < lam0 * ∫ z : E, ‖z‖ ^ 2 ∂ρ₀ := by simpa [hL_decomp] using hu_lt _ hp₀_mem
    have hdiff : 0 < lam0 * (∫ z : E, ‖z‖ ^ 2 ∂ρ₀ - α) := by linarith
    have hpos_diff : 0 < ∫ z : E, ‖z‖ ^ 2 ∂ρ₀ - α := by linarith
    by_contra! hle
    linarith [mul_nonpos_of_nonpos_of_nonneg hle hpos_diff.le]
  let Φ₀ : E → ℝ := fun x ↦ ∑ i : Fin m, (a i / lam0) * (φ i).val x
  let Ψ : E → ℝ := fun y ↦ ∑ j : Fin n, (b j / lam0) * (ψ j).val y
  have hΦ₀_conv := convexOn_nonneg_fin_comb _ (fun i ↦ div_nonneg (ha_nn i) hlam0_pos.le) _
    fun i ↦ (φ i).property.1
  have hΨ_conv := convexOn_nonneg_fin_comb _ (fun j ↦ div_nonneg (hb_nn j) hlam0_pos.le) _
    fun j ↦ (ψ j).property.1
  obtain ⟨hΦ₀_int, hΦ₀_sum⟩ := integrable_and_integral_finset_sum μ Finset.univ
    (f := fun i x ↦ (a i / lam0) * (φ i).val x) fun i _ ↦
      let ⟨_, hK⟩ := (φ i).property.2
      (ProbabilityTheory.integrable_of_lipschitzWith_of_integrable_id
        (hμ.integrable one_le_two) hK).const_mul _
  obtain ⟨hΨ_int, hΨ_sum⟩ := integrable_and_integral_finset_sum ν Finset.univ
    (f := fun j y ↦ (b j / lam0) * (ψ j).val y) fun j _ ↦
      let ⟨_, hK⟩ := (ψ j).property.2
      (ProbabilityTheory.integrable_of_lipschitzWith_of_integrable_id
        (hν.integrable one_le_two) hK).const_mul _
  have hΦ₀_int_eq : ∫ x : E, Φ₀ x ∂μ = ∑ i : Fin m, (a i / lam0) * ∫ x : E, (φ i).val x ∂μ := by
    change ∫ x, (∑ i ∈ Finset.univ, (a i / lam0) * (φ i).val x) ∂μ = _
    rw [hΦ₀_sum]; exact Finset.sum_congr rfl fun i _ ↦ integral_const_mul _ _
  have hΨ_int_eq : ∫ y : E, Ψ y ∂ν = ∑ j : Fin n, (b j / lam0) * ∫ y : E, (ψ j).val y ∂ν := by
    change ∫ y, (∑ j ∈ Finset.univ, (b j / lam0) * (ψ j).val y) ∂ν = _
    rw [hΨ_sum]; exact Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _
  let c₀ : ℝ := u / lam0 - (∫ x : E, Φ₀ x ∂μ) - (∫ y : E, Ψ y ∂ν)
  let Φ : E → ℝ := fun x ↦ Φ₀ x + c₀
  have hz_bound : ∀ z : E, Φ z + Ψ z ≤ ‖z‖ ^ 2 := fun z ↦ by
    have hlt := hu_lt (‖z‖ ^ 2, fun i ↦ ∫ x, (φ i).val x ∂μ - (φ i).val z,
        fun j ↦ ∫ y, (ψ j).val y ∂ν - (ψ j).val z)
      ⟨Measure.dirac z, inferInstance,
        MemLp.of_bound continuous_id.aestronglyMeasurable ‖z‖
          ((ae_eq_dirac' measurable_id).mono fun _ hx ↦ le_of_eq (congrArg norm hx)),
        by rw [integral_dirac], fun _ ↦ by rw [integral_dirac], fun _ ↦ by rw [integral_dirac]⟩
    rw [hL_decomp] at hlt
    have hdiv : u / lam0 < ‖z‖ ^ 2 + (∑ i, (a i / lam0) * (∫ x, (φ i).val x ∂μ - (φ i).val z)) +
        (∑ j, (b j / lam0) * (∫ y, (ψ j).val y ∂ν - (ψ j).val z)) := by
      rw [div_lt_iff₀ hlam0_pos]
      calc u < lam0 * ‖z‖ ^ 2 + (∑ i, a i * (∫ x, (φ i).val x ∂μ - (φ i).val z)) +
            (∑ j, b j * (∫ y, (ψ j).val y ∂ν - (ψ j).val z)) := hlt
        _ = (‖z‖ ^ 2 + (∑ i, (a i / lam0) * (∫ x, (φ i).val x ∂μ - (φ i).val z)) +
            (∑ j, (b j / lam0) * (∫ y, (ψ j).val y ∂ν - (ψ j).val z))) * lam0 := by
            simp only [add_mul, Finset.sum_mul, mul_assoc]
            refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (by ring) ?_) ?_
            · exact Finset.sum_congr rfl fun i _ ↦ by field_simp [hlam0_pos.ne']
            · exact Finset.sum_congr rfl fun j _ ↦ by field_simp [hlam0_pos.ne']
    have hsum1 : ∑ i : Fin m, (a i / lam0) * (∫ x, (φ i).val x ∂μ - (φ i).val z) =
        ∫ x, Φ₀ x ∂μ - Φ₀ z := by simp only [mul_sub, Finset.sum_sub_distrib, hΦ₀_int_eq, Φ₀]
    have hsum2 : ∑ j : Fin n, (b j / lam0) * (∫ y, (ψ j).val y ∂ν - (ψ j).val z) =
        ∫ y, Ψ y ∂ν - Ψ z := by simp only [mul_sub, Finset.sum_sub_distrib, hΨ_int_eq, Ψ]
    rw [hsum1, hsum2] at hdiv
    dsimp only [Φ, c₀]
    linarith
  have hα_lt_u : α < u / lam0 := by
    have h1 : lam0 * α < u := by simpa [hL_decomp] using hLu_lt
    rwa [lt_div_iff₀ hlam0_pos, mul_comm]
  have hobj : ∫ x, Φ x ∂μ + ∫ y, Ψ y ∂ν = u / lam0 := by
    have hΦ_eq : ∫ x, Φ x ∂μ = ∫ x, Φ₀ x ∂μ + c₀ := by
      simpa [Φ] using integral_add hΦ₀_int (integrable_const c₀)
    rw [hΦ_eq]; dsimp only [c₀]; ring
  exact ⟨Φ, Ψ, hΦ₀_conv.add (convexOn_const c₀ convex_univ), hΨ_conv, hz_bound,
    hΦ₀_int.add (integrable_const c₀), hΨ_int, hobj ▸ hα_lt_u⟩

end StrongDualityHelpers

/-! ### Bołbotowski–Bouchitté strong duality -/

section StrongDuality

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Bołbotowski–Bouchitté strong duality** for any minimal-cost equilibrium three-plan `π`:
if `IsEquilibriumThreePlan π μ ν` minimizes `threePointCost` over all equilibrium three-plans
between `μ` and `ν`, then `zolotarev2Dist μ ν = threePointCost π`. -/
theorem zolotarev2Dist_eq_threePointCost_of_isMinOn {π : Measure (E × E × E)} {μ ν : Measure E}
    (hπ : IsEquilibriumThreePlan π μ ν)
    (hmin : IsMinOn threePointCost
      {π' : Measure (E × E × E) | IsEquilibriumThreePlan π' μ ν} π) :
    zolotarev2Dist μ ν = threePointCost π := by
  refine le_antisymm (zolotarev2Dist_le_threePointCost hπ) ?_
  have := hπ.isProbabilityMeasure
  have := hπ.isProbabilityMeasure_left
  have := hπ.isProbabilityMeasure_right
  have hμ := hπ.memLp_left
  have hν := hπ.memLp_right
  have hmean := hπ.measureMean_eq
  let M₂ : ℝ := ((∫ x : E, ‖x‖ ^ 2 ∂μ) + (∫ y : E, ‖y‖ ^ 2 ∂ν)) / 2
  let S_cx : Set (Measure E) := {ρ : Measure E | MemLp (id : E → E) 2 ρ ∧
    ProbabilityTheory.ConvexOrder μ ρ ∧ ProbabilityTheory.ConvexOrder ν ρ}
  let V : ℝ := sInf ((fun ρ : Measure E ↦ ∫ z : E, ‖z‖ ^ 2 ∂ρ) '' S_cx)
  have hfin : zolotarev2EDist μ ν ≠ ⊤ := zolotarev2EDist_ne_top_of_measureMean_eq hμ hν hmean
  have hV_le : V ≤ zolotarev2Dist μ ν + M₂ := by
    refine le_of_forall_lt_imp_le_of_dense fun α hα ↦ ?_
    obtain ⟨Φ, Ψ, hΦ_conv, hΨ_conv, hz_le, hΦ_int, hΨ_int, hα_lt⟩ :=
      dual_convex_strict_lt_of_sep hμ hν hmean hα
    let u : E → ℝ := fun x ↦ convexHullQuadSub Φ x - ‖x‖ ^ 2 / 2
    have hu : HasOneLipGrad u :=
      hasOneLipGrad_convexHullQuadSub_sub_half_norm_sq hΦ_conv hΨ_conv hz_le
    have hu_μ := hu.integrable hμ
    have hu_ν := hu.integrable hν
    have hsq_μ : Integrable (fun x : E ↦ ‖x‖ ^ 2) μ := hμ.integrable_norm_pow two_ne_zero
    have hsq_ν : Integrable (fun y : E ↦ ‖y‖ ^ 2) ν := hν.integrable_norm_pow two_ne_zero
    have hΨ_tilde_μ : Integrable (convexHullQuadSub Φ) μ :=
      (hu_μ.add (hsq_μ.div_const 2)).congr (ae_of_all μ fun x ↦ by simp [u])
    have hΨ_tilde_ν : Integrable (convexHullQuadSub Φ) ν :=
      (hu_ν.add (hsq_ν.div_const 2)).congr (ae_of_all ν fun y ↦ by simp [u])
    have hΦ_le_int : ∫ x : E, Φ x ∂μ ≤ ∫ x : E, (‖x‖ ^ 2 - convexHullQuadSub Φ x) ∂μ :=
      integral_mono hΦ_int (hsq_μ.sub hΨ_tilde_μ) fun x ↦ by
        linarith [convexHullQuadSub_le hΨ_conv hz_le x]
    have hΨ_le_int : ∫ y : E, Ψ y ∂ν ≤ ∫ y : E, convexHullQuadSub Φ y ∂ν :=
      integral_mono hΨ_int hΨ_tilde_ν fun y ↦ le_convexHullQuadSub hΨ_conv hz_le y
    have h_rew : (∫ x : E, (‖x‖ ^ 2 - convexHullQuadSub Φ x) ∂μ) +
        (∫ y : E, convexHullQuadSub Φ y ∂ν) =
        ((∫ y : E, u y ∂ν) - (∫ x : E, u x ∂μ)) + M₂ := by
      have h1 : (fun x : E ↦ ‖x‖ ^ 2 - convexHullQuadSub Φ x) = fun x ↦ ‖x‖ ^ 2 / 2 - u x := by
        ext x; simp only [u]; ring
      have h2 : convexHullQuadSub Φ = fun y ↦ u y + ‖y‖ ^ 2 / 2 := by ext y; simp only [u]; ring
      rw [h1, h2, integral_sub (hsq_μ.div_const 2) hu_μ, integral_add hu_ν (hsq_ν.div_const 2),
        integral_div, integral_div]
      dsimp only [M₂]; ring
    linarith [integral_sub_le_zolotarev2Dist hu hfin]
  have hcost_le_V : threePointCost π ≤ V - M₂ := by
    rw [le_sub_iff_add_le]
    refine le_csInf ⟨_, ⟨π.map (fun p : E × E × E ↦ p.2.2),
        ⟨hπ.memLp_third, hπ.convexOrder_left, hπ.convexOrder_right⟩, rfl⟩⟩ ?_
    rintro _ ⟨ρ, ⟨hρ_lp, hμρ, hνρ⟩, rfl⟩
    obtain ⟨π', hπ', hπ'_trd⟩ := exists_isEquilibriumThreePlan_of_convexOrder hμ hν hρ_lp hμρ hνρ
    have hmin' : threePointCost π ≤ threePointCost π' := hmin hπ'
    have hcost' := threePointCost_eq_variance_sub hπ'
    rw [hπ'_trd] at hcost'
    have : IsProbabilityMeasure ρ := hμρ.hasFiniteFirstMoment_right.isProbabilityMeasure
    have hm_μ : measureMean μ = measureMean ρ := by
      rw [measureMean_def, measureMean_def]; exact hμρ.integral_id_eq
    have hm_ν : measureMean ν = measureMean ρ := by
      rw [measureMean_def, measureMean_def]; exact hνρ.integral_id_eq
    have hv_μ := measureVariance_eq_integral_norm_sq_sub μ hμ
    have hv_ν := measureVariance_eq_integral_norm_sq_sub ν hν
    have hv_ρ := measureVariance_eq_integral_norm_sq_sub ρ hρ_lp
    rw [hm_μ] at hv_μ; rw [hm_ν] at hv_ν; dsimp only [M₂]; linarith
  linarith

/-- **Existence of an optimal equilibrium three-plan** attaining `MeasureTheory.zolotarev2Dist`:
for any $\mu, \nu \in \mathcal{P}_2(E)$ with equal means, there exists $\pi \in \Sigma(\mu, \nu)$
satisfying `threePointCost π = zolotarev2Dist μ ν`. -/
theorem exists_isEquilibriumThreePlan_zolotarev2Dist_eq {μ ν : Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp (id : E → E) 2 μ) (hν : MemLp (id : E → E) 2 ν)
    (hmean : measureMean μ = measureMean ν) :
    ∃ π : Measure (E × E × E), IsEquilibriumThreePlan π μ ν ∧
      threePointCost π = zolotarev2Dist μ ν := by
  obtain ⟨π, hπ, hmin⟩ := exists_isEquilibriumThreePlan_isMin hμ hν hmean
  exact ⟨π, hπ, (zolotarev2Dist_eq_threePointCost_of_isMinOn hπ hmin).symm⟩

/-- **Strong duality (infimum over equilibrium three-plans)**: for $\mu, \nu \in \mathcal{P}_2(E)$
with equal means, $Z_2(\mu, \nu) = \inf \{ J(\pi) : \pi \in \Sigma(\mu, \nu) \}$. -/
theorem zolotarev2Dist_eq_sInf_threePointCost {μ ν : Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp (id : E → E) 2 μ) (hν : MemLp (id : E → E) 2 ν)
    (hmean : measureMean μ = measureMean ν) :
    zolotarev2Dist μ ν =
      sInf (threePointCost '' {π : Measure (E × E × E) | IsEquilibriumThreePlan π μ ν}) := by
  obtain ⟨π₀, hπ₀, hcost⟩ := exists_isEquilibriumThreePlan_zolotarev2Dist_eq hμ hν hmean
  refine le_antisymm ?_ ?_
  · refine le_csInf ⟨threePointCost π₀, π₀, hπ₀, rfl⟩ ?_
    rintro _ ⟨π, hπ, rfl⟩; exact zolotarev2Dist_le_threePointCost hπ
  · rw [← hcost]
    exact csInf_le ⟨0, by rintro _ ⟨π, _, rfl⟩; exact threePointCost_nonneg π⟩ ⟨π₀, hπ₀, rfl⟩

/-- **Attainment of optimal convex-dominating measure**: for $\mu, \nu \in \mathcal{P}_2(E)$ with
equal means, there exists $\rho \in \mathcal{P}_2(E)$ with $\mu \preceq_{\mathrm{cx}} \rho$,
$\nu \preceq_{\mathrm{cx}} \rho$ minimizing `measureVariance` and satisfying
$Z_2(\mu, \nu) = V(\rho) - \frac{1}{2}(V(\mu) + V(\nu))$. -/
theorem exists_convexOrder_measureVariance_eq {μ ν : Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp (id : E → E) 2 μ) (hν : MemLp (id : E → E) 2 ν)
    (hmean : measureMean μ = measureMean ν) :
    ∃ ρ : Measure E, MemLp (id : E → E) 2 ρ ∧
      ProbabilityTheory.ConvexOrder μ ρ ∧ ProbabilityTheory.ConvexOrder ν ρ ∧
      IsMinOn measureVariance {η : Measure E | MemLp (id : E → E) 2 η ∧
        ProbabilityTheory.ConvexOrder μ η ∧ ProbabilityTheory.ConvexOrder ν η} ρ ∧
      zolotarev2Dist μ ν = measureVariance ρ - (measureVariance μ + measureVariance ν) / 2 := by
  obtain ⟨π₀, hπ₀, hcost⟩ := exists_isEquilibriumThreePlan_zolotarev2Dist_eq hμ hν hmean
  let ρ₀ := π₀.map (fun p : E × E × E ↦ p.2.2)
  have hvar₀ := threePointCost_eq_variance_sub hπ₀
  refine ⟨ρ₀, hπ₀.memLp_third, hπ₀.convexOrder_left, hπ₀.convexOrder_right, ?_, ?_⟩
  · rintro η ⟨hη_lp, hμη, hνη⟩
    obtain ⟨π, hπ, hπ_trd⟩ := exists_isEquilibriumThreePlan_of_convexOrder hμ hν hη_lp hμη hνη
    have hle := zolotarev2Dist_le_threePointCost hπ
    rw [threePointCost_eq_variance_sub hπ, hπ_trd, ← hcost, hvar₀] at hle
    exact (sub_le_sub_iff_right _).mp hle
  · rw [← hcost, hvar₀]

/-- **Strong duality (infimum over convex-dominating measures)**: for
$\mu, \nu \in \mathcal{P}_2(E)$ with equal means,
$Z_2(\mu, \nu) = \inf \{ V(\rho) : \rho \in \mathcal{P}_2(E),\; \mu \preceq_{\mathrm{cx}} \rho,\;
\nu \preceq_{\mathrm{cx}} \rho \} - \frac{1}{2}(V(\mu) + V(\nu))$. -/
theorem zolotarev2Dist_eq_sInf_measureVariance_sub {μ ν : Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp (id : E → E) 2 μ) (hν : MemLp (id : E → E) 2 ν)
    (hmean : measureMean μ = measureMean ν) :
    zolotarev2Dist μ ν =
      sInf (measureVariance '' {ρ : Measure E | MemLp (id : E → E) 2 ρ ∧
        ProbabilityTheory.ConvexOrder μ ρ ∧ ProbabilityTheory.ConvexOrder ν ρ}) -
      (measureVariance μ + measureVariance ν) / 2 := by
  obtain ⟨ρ₀, hρ₀_lp, hμρ₀, hνρ₀, hmin, heq⟩ :=
    exists_convexOrder_measureVariance_eq hμ hν hmean
  have hρ₀_mem : ρ₀ ∈ {ρ : Measure E | MemLp (id : E → E) 2 ρ ∧
      ProbabilityTheory.ConvexOrder μ ρ ∧ ProbabilityTheory.ConvexOrder ν ρ} :=
    ⟨hρ₀_lp, hμρ₀, hνρ₀⟩
  have hinf_eq : sInf (measureVariance '' {ρ : Measure E | MemLp (id : E → E) 2 ρ ∧
      ProbabilityTheory.ConvexOrder μ ρ ∧ ProbabilityTheory.ConvexOrder ν ρ}) =
      measureVariance ρ₀ :=
    le_antisymm
      (csInf_le ⟨0, by rintro _ ⟨ρ, _, rfl⟩; exact measureVariance_nonneg ρ⟩ ⟨ρ₀, hρ₀_mem, rfl⟩)
      (le_csInf ⟨measureVariance ρ₀, ρ₀, hρ₀_mem, rfl⟩ (by rintro _ ⟨η, hη, rfl⟩; exact hmin hη))
  rw [hinf_eq, heq]

/-- **Exact convex-order formula**: whenever `ConvexOrder μ ν` holds in $\mathcal{P}_2(E)$,
$Z_2(\mu, \nu) = \frac{1}{2}\bigl(V(\nu) - V(\mu)\bigr)$. -/
theorem zolotarev2Dist_eq_half_variance_sub_of_convexOrder {μ ν : Measure E}
    (hcx : ProbabilityTheory.ConvexOrder μ ν) (hμ : MemLp (id : E → E) 2 μ)
    (hν : MemLp (id : E → E) 2 ν) :
    zolotarev2Dist μ ν = (measureVariance ν - measureVariance μ) / 2 := by
  have : IsProbabilityMeasure μ := hcx.hasFiniteFirstMoment_left.isProbabilityMeasure
  have : IsProbabilityMeasure ν := hcx.hasFiniteFirstMoment_right.isProbabilityMeasure
  have hle : zolotarev2Dist μ ν ≤ (measureVariance ν - measureVariance μ) / 2 := by
    obtain ⟨π, hπ, hπ_trd⟩ := exists_isEquilibriumThreePlan_of_convexOrder hμ hν hν hcx
      (ProbabilityTheory.ConvexOrder.refl hcx.hasFiniteFirstMoment_right)
    have h1 := zolotarev2Dist_le_threePointCost hπ
    rw [threePointCost_eq_variance_sub hπ, hπ_trd] at h1
    linarith
  exact le_antisymm hle (zolotarev2Dist_ge_half_variance_sub_of_convexOrder hcx hμ hν)

end StrongDuality

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Positive non-vacuity witness for strong duality: on any nontrivial finite-dimensional real
inner product space, there exist distinct probability measures $\mu \neq \nu$ and an equilibrium
three-plan $\pi \in \Sigma(\mu, \nu)$ attaining $0 < Z_2(\mu, \nu) = J(\pi)$. -/
theorem exists_ne_zolotarev2Dist_eq_threePointCost [Nontrivial E] :
    ∃ (π : Measure (E × E × E)) (μ ν : Measure E),
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧ μ ≠ ν ∧
        IsEquilibriumThreePlan π μ ν ∧ 0 < zolotarev2Dist μ ν ∧
        threePointCost π = zolotarev2Dist μ ν := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  let μ : Measure E := Measure.dirac 0
  let ν : Measure E := (2 : ℝ≥0∞)⁻¹ • Measure.dirac v + (2 : ℝ≥0∞)⁻¹ • Measure.dirac (-v)
  have hν_prob : IsProbabilityMeasure ν := ⟨by
    simp only [ν, add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      indicator_univ, Pi.one_apply, smul_eq_mul, mul_one, ENNReal.inv_two_add_inv_two]⟩
  have hmem_dirac : ∀ a : E, MemLp (id : E → E) 2 (Measure.dirac a) := fun a ↦
    MemLp.of_bound measurable_id.aestronglyMeasurable ‖a‖
      ((ae_eq_dirac' measurable_id).mono fun _ hx ↦ le_of_eq (congrArg norm hx))
  have hμ_lp := hmem_dirac 0
  have hν_lp : MemLp (id : E → E) 2 ν :=
    ((hmem_dirac v).smul_measure (by simp)).add_measure ((hmem_dirac (-v)).smul_measure (by simp))
  have hν_mean : measureMean ν = 0 := by
    have hi : ∀ a : E, Integrable (fun x : E ↦ x) ((2 : ℝ≥0∞)⁻¹ • Measure.dirac a) := fun a ↦
      (integrable_dirac (f := fun x : E ↦ x) (by simp)).smul_measure (by simp)
    rw [measureMean_def, integral_add_measure (hi v) (hi (-v)), integral_smul_measure,
      integral_smul_measure, integral_dirac, integral_dirac]
    simp [ENNReal.toReal_inv, smul_neg]
  have hmean : measureMean μ = measureMean ν := by rw [measureMean_dirac, hν_mean]
  have hcx : ProbabilityTheory.ConvexOrder μ ν :=
    ProbabilityTheory.convexOrder_dirac_of_integral_id_eq
      (ProbabilityTheory.hasFiniteFirstMoment_iff.mpr ⟨hν_prob, hν_lp.integrable one_le_two⟩)
      (by simpa [measureMean_def] using hν_mean)
  have hpos : 0 < zolotarev2Dist μ ν := by
    have hvar_ν : measureVariance ν = ‖v‖ ^ 2 := by
      have hi : ∀ a : E, Integrable (fun x : E ↦ ‖x‖ ^ 2) ((2 : ℝ≥0∞)⁻¹ • Measure.dirac a) :=
        fun a ↦ (integrable_dirac (f := fun x : E ↦ ‖x‖ ^ 2) (by simp)).smul_measure (by simp)
      rw [measureVariance_def, hν_mean]
      simp_rw [sub_zero]
      rw [integral_add_measure (hi v) (hi (-v)), integral_smul_measure, integral_smul_measure,
        integral_dirac, integral_dirac, norm_neg, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
      ring
    rw [zolotarev2Dist_eq_half_variance_sub_of_convexOrder hcx hμ_lp hν_lp,
      measureVariance_dirac, hvar_ν, sub_zero]
    exact div_pos (sq_pos_of_pos (norm_pos_iff.mpr hv)) two_pos
  have hne : μ ≠ ν := fun heq ↦ by
    have hval := congrArg (fun η : Measure E ↦ η ({0} : Set E)) heq
    simp only [μ, ν, add_apply, smul_apply,
      Measure.dirac_apply' _ (measurableSet_singleton (0 : E)), smul_eq_mul,
      Set.indicator_of_mem (Set.mem_singleton (0 : E)),
      Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hv),
      Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr fun h ↦ hv (neg_eq_zero.mp h))]
      at hval
    simp at hval
  obtain ⟨π, hπ, hcost⟩ := exists_isEquilibriumThreePlan_zolotarev2Dist_eq hμ_lp hν_lp hmean
  exact ⟨π, μ, ν, inferInstance, hν_prob, hne, hπ, hpos, hcost⟩

/-- Sharpness witness: measures with unequal means admit no equilibrium three-plan. -/
theorem not_exists_isEquilibriumThreePlan_of_measureMean_ne {μ ν : Measure E}
    (hne : measureMean μ ≠ measureMean ν) :
    ¬ ∃ π : Measure (E × E × E), IsEquilibriumThreePlan π μ ν :=
  fun h ↦ h.elim fun _ hπ ↦ hne hπ.measureMean_eq

end Witnesses

end MeasureTheory
