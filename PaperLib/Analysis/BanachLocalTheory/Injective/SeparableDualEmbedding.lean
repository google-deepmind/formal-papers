module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Analysis.RCLike.Basic

import PaperLib.Topology.Connected.Pelczynski

/-!
# Isometric Embedding of Strong Duals of Separable Normed Spaces into $\ell_\infty$

This module constructs the canonical evaluation linear isometry from the continuous dual $V^*$ of a
separable seminormed $\mathbb{K}$-vector space ($\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$) into
the bounded sequence space $\ell_\infty(\mathbb{N}, \mathbb{K})$ by evaluating functionals on a
countable dense subset of the closed unit ball of $V$.

All definitions and theorems are established under standard Lean axioms.

## Main declarations

- `NormedSpace.strongDualToLpInfty`: given a sequence `v : ℕ → V` in the closed unit ball whose
  range is dense in `Metric.closedBall (0 : V) 1`, the linear isometric embedding
  `StrongDual 𝕜 V →ₗᵢ[𝕜] lp (fun _ : ℕ ↦ 𝕜) ∞` sending `φ ↦ (φ (v n))_{n ∈ ℕ}`, together with
  `NormedSpace.strongDualToLpInfty_def` and `NormedSpace.strongDualToLpInfty_apply`.
- `NormedSpace.nonempty_linearIsometry_strongDual_lp_infty`: for every separable seminormed
  $\mathbb{K}$-space $V$, there exists a linear isometric embedding
  `StrongDual 𝕜 V →ₗᵢ[𝕜] lp (fun _ : ℕ ↦ 𝕜) ∞`.

## References

* Tomasz Kania, Grzegorz Lewicki, *$(λ^+)$-injective Banach spaces*, arXiv:2603.09710 (2026)
  (source licensed under CC BY 4.0).
-/

public section

open scoped ENNReal

universe u

namespace NormedSpace

section SeparableDualEmbedding

/-- Evaluation on a countable dense sequence `v : ℕ → V` in the closed unit ball of a seminormed
`𝕜`-space `V` defines a linear isometric embedding of `StrongDual 𝕜 V` into
`lp (fun _ : ℕ ↦ 𝕜) ∞`. -/
noncomputable def strongDualToLpInfty (𝕜 : Type u) [RCLike 𝕜] {V : Type*}
    [SeminormedAddCommGroup V] [NormedSpace 𝕜 V] (v : ℕ → V)
    (hv_norm : ∀ n, ‖v n‖ ≤ 1)
    (hv_dense : Metric.closedBall (0 : V) 1 ⊆ closure (Set.range v)) :
    StrongDual 𝕜 V →ₗᵢ[𝕜] lp (fun _ : ℕ ↦ 𝕜) ∞ where
  toLinearMap :=
    { toFun := fun φ ↦
        ⟨fun n ↦ φ (v n),
          lp.memℓp_infty_of_forall_le ‖φ‖ fun n ↦
            (φ.le_opNorm (v n)).trans (mul_le_of_le_one_right (norm_nonneg φ) (hv_norm n))⟩
      map_add' := fun _ _ ↦ by ext n; rfl
      map_smul' := fun _ _ ↦ by ext n; rfl }
  norm_map' := fun φ ↦ by
    set f : lp (fun _ : ℕ ↦ 𝕜) ∞ :=
      ⟨fun n ↦ φ (v n),
        lp.memℓp_infty_of_forall_le ‖φ‖ fun n ↦
          (φ.le_opNorm (v n)).trans (mul_le_of_le_one_right (norm_nonneg φ) (hv_norm n))⟩
    refine le_antisymm ?_ ?_
    · refine lp.norm_le_of_forall_le (norm_nonneg φ) fun n ↦ ?_
      exact (φ.le_opNorm (v n)).trans (mul_le_of_le_one_right (norm_nonneg φ) (hv_norm n))
    · refine ContinuousLinearMap.opNorm_le_bound φ (norm_nonneg f) fun x ↦ ?_
      rcases eq_or_lt_of_le (norm_nonneg x) with hx0 | hxpos
      · have hφx : ‖φ x‖ ≤ 0 := by simpa [← hx0] using φ.le_opNorm x
        have : ‖φ x‖ = 0 := le_antisymm hφx (norm_nonneg _)
        rw [this, ← hx0, mul_zero]
      · set c : 𝕜 := ((‖x‖⁻¹ : ℝ) : 𝕜)
        set y : V := c • x
        have hy_norm : ‖y‖ = 1 := by
          rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.2 hxpos),
            inv_mul_cancel₀ hxpos.ne']
        have hy_ball : y ∈ Metric.closedBall (0 : V) 1 := by
          rw [mem_closedBall_zero_iff, hy_norm]
        have hclosed : IsClosed {z : V | ‖φ z‖ ≤ ‖f‖} :=
          isClosed_le φ.continuous.norm continuous_const
        have hsub : Set.range v ⊆ {z : V | ‖φ z‖ ≤ ‖f‖} := by
          rintro _ ⟨n, rfl⟩
          exact lp.norm_apply_le_norm ENNReal.top_ne_zero f n
        have hφy : ‖φ y‖ ≤ ‖f‖ := closure_minimal hsub hclosed (hv_dense hy_ball)
        have hφy_eq : ‖φ y‖ = ‖x‖⁻¹ * ‖φ x‖ := by
          rw [show φ y = c • φ x from map_smul φ c x, norm_smul, RCLike.norm_ofReal,
            abs_of_pos (inv_pos.2 hxpos)]
        rw [hφy_eq] at hφy
        calc ‖φ x‖ = ‖x‖ * (‖x‖⁻¹ * ‖φ x‖) := by
              rw [← mul_assoc, mul_inv_cancel₀ hxpos.ne', one_mul]
          _ ≤ ‖x‖ * ‖f‖ := mul_le_mul_of_nonneg_left hφy hxpos.le
          _ = ‖f‖ * ‖x‖ := mul_comm _ _

/-- Defining formula for `NormedSpace.strongDualToLpInfty`. -/
theorem strongDualToLpInfty_def (𝕜 : Type u) [RCLike 𝕜] {V : Type*}
    [SeminormedAddCommGroup V] [NormedSpace 𝕜 V] (v : ℕ → V)
    (hv_norm : ∀ n, ‖v n‖ ≤ 1)
    (hv_dense : Metric.closedBall (0 : V) 1 ⊆ closure (Set.range v)) (φ : StrongDual 𝕜 V) :
    (strongDualToLpInfty 𝕜 v hv_norm hv_dense φ : ℕ → 𝕜) = fun n ↦ φ (v n) :=
  (rfl)

@[simp, grind =]
theorem strongDualToLpInfty_apply (𝕜 : Type u) [RCLike 𝕜] {V : Type*}
    [SeminormedAddCommGroup V] [NormedSpace 𝕜 V] (v : ℕ → V)
    (hv_norm : ∀ n, ‖v n‖ ≤ 1)
    (hv_dense : Metric.closedBall (0 : V) 1 ⊆ closure (Set.range v))
    (φ : StrongDual 𝕜 V) (n : ℕ) :
    strongDualToLpInfty 𝕜 v hv_norm hv_dense φ n = φ (v n) :=
  (rfl)

/-- **Isometric embedding of duals of separable normed spaces into `ℓ_∞(ℕ, 𝕜)`.** Over
`𝕜 ∈ {ℝ, ℂ}`, the strong dual of every separable seminormed `𝕜`-space embeds linearly and
isometrically into `lp (fun _ : ℕ ↦ 𝕜) ∞`. -/
theorem nonempty_linearIsometry_strongDual_lp_infty (𝕜 : Type u) [RCLike 𝕜] (V : Type*)
    [SeminormedAddCommGroup V] [NormedSpace 𝕜 V] [TopologicalSpace.SeparableSpace V] :
    Nonempty (StrongDual 𝕜 V →ₗᵢ[𝕜] lp (fun _ : ℕ ↦ 𝕜) ∞) := by
  have _ : SecondCountableTopology V := UniformSpace.secondCountable_of_separable V
  have _ : Nonempty (Metric.closedBall (0 : V) 1) :=
    ⟨⟨0, Metric.mem_closedBall_self zero_le_one⟩⟩
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq (Metric.closedBall (0 : V) 1)
  refine ⟨strongDualToLpInfty 𝕜 (fun n ↦ (u n : V))
    (fun n ↦ mem_closedBall_zero_iff.1 (u n).property) ?_⟩
  intro x hx
  have himg : x ∈ Subtype.val '' closure (Set.range u) := ⟨⟨x, hx⟩, hu _, rfl⟩
  have hsub : Subtype.val '' closure (Set.range u) ⊆ closure (Subtype.val '' Set.range u) :=
    image_closure_subset_closure_image continuous_subtypeVal
  rw [← Set.range_comp] at hsub
  exact hsub himg

end SeparableDualEmbedding

end NormedSpace
