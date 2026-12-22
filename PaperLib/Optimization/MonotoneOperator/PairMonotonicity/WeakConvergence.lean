module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.LocallyConvex.WeakSpace

import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Operator.Extend
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic
import TauCeti.Topology.Algebra.Module.WeakSpace.DiagonalNet
import TauCeti.Topology.Algebra.Module.WeakSpace.GammaConvergence
import TauCeti.Topology.Algebra.Module.WeakSpace.Semicontinuity

/-!
# Generalized Opial Principle and Weak Convergence Under Bounded-Below Linear Maps

This module develops two reusable tools for weak convergence of splitting methods in complete real
inner product spaces:

1. **Opial's weak convergence lemma**: for any nonempty set `S ⊆ H` and sequence `x : ℕ → H` in a
   complete real inner product space, if `‖x n - z‖` converges for every `z ∈ S` and every
   sequential weak cluster point of `x` lies in `S`, then `x` converges weakly to a unique point
   of `S` (`PaperLib.MonotoneOperator.opial_tendsto_toWeakSpace_of_tendsto_norm_sub`).
2. **Global continuous linear left inverses and weak-limit transfer**: any linear map
   `v : H →ₗ[ℝ] H` satisfying a lower bound `‖x - y‖ ≤ L_inv * ‖v x - v y‖` admits a continuous
   linear left inverse `W : H →L[ℝ] H` (`W ∘ v = id`, constructed by extending `v⁻¹` to the
   closure of `ran v` and precomposing with the orthogonal projection), without assuming continuity
   of `v` (`PaperLib.MonotoneOperator.exists_continuousLinearMap_comp_eq_id`). Consequently, weak
   convergence of `(v (x k))` implies weak convergence of `(x k)`
   (`PaperLib.MonotoneOperator.tendsto_toWeakSpace_of_linear_isBoundedBelow`).

## Main declarations

- `PaperLib.MonotoneOperator.eq_of_tendsto_norm_sub_of_tendsto_subseq_toWeakSpace`
- `PaperLib.MonotoneOperator.opial_tendsto_toWeakSpace_of_tendsto_norm_sub`
- `PaperLib.MonotoneOperator.exists_continuousLinearMap_comp_eq_id`
- `PaperLib.MonotoneOperator.tendsto_toWeakSpace_of_linear_isBoundedBelow`

## References

* Ba Khiet Le, Zakaria Mazgouri, Michel Théra, *Splitting Algorithms Using Pairs Monotonicity to
  Solve the Sum of Two Non-monotone Operators Problem*, arXiv:2609.27974 (2026) (source licensed
  under CC BY 4.0).
-/

public section

open Bornology Filter Set Topology
open scoped InnerProductSpace

namespace PaperLib.MonotoneOperator

section OpialLemma

private lemma isBounded_range_of_tendsto_norm_sub {H : Type*} [NormedAddCommGroup H]
    {x : ℕ → H} {z₀ : H} {l : ℝ}
    (hl : Tendsto (fun n ↦ ‖x n - z₀‖) atTop (𝓝 l)) :
    IsBounded (range x) := by
  have hev : ∀ᶠ n in atTop, ‖x n - z₀‖ < l + 1 := (tendsto_order.mp hl).2 (l + 1) (by linarith)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  let M : ℝ := (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
    (fun n ↦ ‖x n‖)
  refine isBounded_iff_forall_norm_le.mpr ⟨max M (l + 1 + ‖z₀‖), ?_⟩
  rintro _ ⟨n, rfl⟩
  by_cases hn : n < N
  · exact (Finset.le_sup' (fun k ↦ ‖x k‖) (Finset.mem_range.mpr (by omega))).trans
      (le_max_left _ _)
  · have hle : ‖x n - z₀‖ ≤ l + 1 := (hN n (not_lt.mp hn)).le
    have htri : ‖x n‖ ≤ ‖x n - z₀‖ + ‖z₀‖ := by
      simpa [sub_add_cancel] using norm_add_le (x n - z₀) z₀
    exact (htri.trans (add_le_add_left hle _)).trans (le_max_right _ _)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Uniqueness of sequential weak cluster points in `S` for a sequence `x : ℕ → H` whose anchor
distances `‖x n - z‖` converge for every `z ∈ S`. -/
theorem eq_of_tendsto_norm_sub_of_tendsto_subseq_toWeakSpace
    {S : Set H} {x : ℕ → H}
    (hlim : ∀ z ∈ S, ∃ l : ℝ, Tendsto (fun n ↦ ‖x n - z‖) atTop (𝓝 l))
    {φ ψ : ℕ → ℕ} (hφ : StrictMono φ) (hψ : StrictMono ψ)
    {z₁ z₂ : H} (hz₁ : z₁ ∈ S) (hz₂ : z₂ ∈ S)
    (hlim₁ : Tendsto (fun k ↦ toWeakSpace ℝ H (x (φ k))) atTop (𝓝 (toWeakSpace ℝ H z₁)))
    (hlim₂ : Tendsto (fun k ↦ toWeakSpace ℝ H (x (ψ k))) atTop (𝓝 (toWeakSpace ℝ H z₂))) :
    z₁ = z₂ := by
  obtain ⟨l₁, hl₁⟩ := hlim z₁ hz₁
  obtain ⟨l₂, hl₂⟩ := hlim z₂ hz₂
  have hdiff : Tendsto (fun n ↦ ‖x n - z₁‖ ^ 2 - ‖x n - z₂‖ ^ 2) atTop (𝓝 (l₁ ^ 2 - l₂ ^ 2)) :=
    (hl₁.pow 2).sub (hl₂.pow 2)
  have hid (w : H) :
      ‖w - z₁‖ ^ 2 - ‖w - z₂‖ ^ 2 = ‖z₁‖ ^ 2 - ‖z₂‖ ^ 2 - 2 * ⟪z₁ - z₂, w⟫_ℝ := by
    rw [norm_sub_sq_real w z₁, norm_sub_sq_real w z₂]
    have hinner : ⟪w, z₁⟫_ℝ - ⟪w, z₂⟫_ℝ = ⟪z₁ - z₂, w⟫_ℝ := by
      rw [← inner_sub_right, real_inner_comm]
    linarith
  have hφ_diff : Tendsto (fun k ↦ ‖x (φ k) - z₁‖ ^ 2 - ‖x (φ k) - z₂‖ ^ 2)
      atTop (𝓝 (l₁ ^ 2 - l₂ ^ 2)) :=
    hdiff.comp hφ.tendsto_atTop
  have hψ_diff : Tendsto (fun k ↦ ‖x (ψ k) - z₁‖ ^ 2 - ‖x (ψ k) - z₂‖ ^ 2)
      atTop (𝓝 (l₁ ^ 2 - l₂ ^ 2)) :=
    hdiff.comp hψ.tendsto_atTop
  have hφ_inner : Tendsto (fun k ↦ ⟪z₁ - z₂, x (φ k)⟫_ℝ) atTop (𝓝 ⟪z₁ - z₂, z₁⟫_ℝ) :=
    (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hlim₁) (innerSL ℝ (z₁ - z₂))
  have hψ_inner : Tendsto (fun k ↦ ⟪z₁ - z₂, x (ψ k)⟫_ℝ) atTop (𝓝 ⟪z₁ - z₂, z₂⟫_ℝ) :=
    (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hlim₂) (innerSL ℝ (z₁ - z₂))
  have hφ_rhs : Tendsto (fun k ↦ ‖x (φ k) - z₁‖ ^ 2 - ‖x (φ k) - z₂‖ ^ 2)
      atTop (𝓝 (‖z₁‖ ^ 2 - ‖z₂‖ ^ 2 - 2 * ⟪z₁ - z₂, z₁⟫_ℝ)) :=
    (tendsto_const_nhds.sub (hφ_inner.const_mul 2)).congr fun k ↦ (hid (x (φ k))).symm
  have hψ_rhs : Tendsto (fun k ↦ ‖x (ψ k) - z₁‖ ^ 2 - ‖x (ψ k) - z₂‖ ^ 2)
      atTop (𝓝 (‖z₁‖ ^ 2 - ‖z₂‖ ^ 2 - 2 * ⟪z₁ - z₂, z₂⟫_ℝ)) :=
    (tendsto_const_nhds.sub (hψ_inner.const_mul 2)).congr fun k ↦ (hid (x (ψ k))).symm
  have heq₁ : l₁ ^ 2 - l₂ ^ 2 = ‖z₁‖ ^ 2 - ‖z₂‖ ^ 2 - 2 * ⟪z₁ - z₂, z₁⟫_ℝ :=
    tendsto_nhds_unique hφ_diff hφ_rhs
  have heq₂ : l₁ ^ 2 - l₂ ^ 2 = ‖z₁‖ ^ 2 - ‖z₂‖ ^ 2 - 2 * ⟪z₁ - z₂, z₂⟫_ℝ :=
    tendsto_nhds_unique hψ_diff hψ_rhs
  have hzero : ⟪z₁ - z₂, z₁ - z₂⟫_ℝ = 0 := by
    rw [inner_sub_right]
    linarith
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hzero)

/-- **Opial's weak convergence lemma**: in a complete real inner product space `H`, if `S ⊆ H` is
nonempty, `‖x n - z‖` converges as `n → ∞` for every `z ∈ S`, and every sequential weak cluster
point of `x` belongs to `S`, then `x` converges weakly to a unique point `x_star ∈ S`. -/
theorem opial_tendsto_toWeakSpace_of_tendsto_norm_sub [CompleteSpace H]
    {S : Set H} (hS : S.Nonempty) {x : ℕ → H}
    (hlim : ∀ z ∈ S, ∃ l : ℝ, Tendsto (fun n ↦ ‖x n - z‖) atTop (𝓝 l))
    (hcluster : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ z : H,
      Tendsto (fun k ↦ toWeakSpace ℝ H (x (φ k))) atTop (𝓝 (toWeakSpace ℝ H z)) → z ∈ S) :
    ∃! x_star : H, x_star ∈ S ∧
      Tendsto (fun n ↦ toWeakSpace ℝ H (x n)) atTop (𝓝 (toWeakSpace ℝ H x_star)) := by
  obtain ⟨z₀, hz₀⟩ := hS
  obtain ⟨l₀, hl₀⟩ := hlim z₀ hz₀
  have hbdd : IsBounded (range x) := isBounded_range_of_tendsto_norm_sub hl₀
  have hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ H) :=
    TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace
  have hcomp : IsCompact (closure (toWeakSpace ℝ H '' range x)) :=
    TauCeti.isCompact_closure_toWeakSpace_of_isBounded hrefl hbdd
  obtain ⟨x_star, φ₀, hφ₀, hlim₀⟩ :=
    TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure hcomp fun n ↦ mem_range_self n
  have hx_star_mem : x_star ∈ S := hcluster φ₀ hφ₀ x_star hlim₀
  have hfull : Tendsto (fun n ↦ toWeakSpace ℝ H (x n)) atTop (𝓝 (toWeakSpace ℝ H x_star)) := by
    refine tendsto_of_subseq_tendsto fun ν hν ↦ ?_
    obtain ⟨σ, -, hνσ⟩ := strictMono_subseq_of_tendsto_atTop hν
    obtain ⟨z, τ, hτ, hlim_z⟩ :=
      TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure hcomp
        (u := fun k ↦ x (ν (σ k))) fun k ↦ mem_range_self _
    have hψ : StrictMono (fun k ↦ ν (σ (τ k))) := hνσ.comp hτ
    have hz_mem : z ∈ S := hcluster (fun k ↦ ν (σ (τ k))) hψ z hlim_z
    have hz_eq : z = x_star :=
      eq_of_tendsto_norm_sub_of_tendsto_subseq_toWeakSpace hlim hψ hφ₀ hz_mem hx_star_mem
        hlim_z hlim₀
    exact ⟨fun k ↦ σ (τ k), hz_eq ▸ hlim_z⟩
  refine ⟨x_star, ⟨hx_star_mem, hfull⟩, ?_⟩
  rintro y ⟨-, hy_lim⟩
  exact (toWeakSpace ℝ H).injective (tendsto_nhds_unique hy_lim hfull)

end OpialLemma

section LeftInverseExtension

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Any linear map `v : H →ₗ[ℝ] H` on a real Hilbert space satisfying
`∀ x y, ‖x - y‖ ≤ L_inv * ‖v x - v y‖` admits a continuous linear left inverse `W : H →L[ℝ] H`
satisfying `∀ x, W (v x) = x`, without assuming continuity of `v`. -/
theorem exists_continuousLinearMap_comp_eq_id {v : H →ₗ[ℝ] H} {L_inv : ℝ}
    (hv : ∀ x y : H, ‖x - y‖ ≤ L_inv * ‖v x - v y‖) :
    ∃ W : H →L[ℝ] H, ∀ x : H, W (v x) = x := by
  let K : Submodule ℝ H := (LinearMap.range v).topologicalClosure
  have hK_closed : IsClosed (K : Set H) := (LinearMap.range v).isClosed_topologicalClosure
  have hK_complete : CompleteSpace K := hK_closed.completeSpace_coe
  have hK_proj : K.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace K
  let e : H →ₗ[ℝ] K := v.codRestrict K fun x ↦ subset_closure (LinearMap.mem_range_self v x)
  have h_dense : DenseRange e := by
    rw [denseRange_iff_closure_range]
    ext ⟨y, hy⟩
    simp only [mem_closure_iff_nhds, mem_univ, iff_true]
    intro U hU
    rw [nhds_induced, Filter.mem_comap] at hU
    obtain ⟨V, hV_nhds, hVU⟩ := hU
    have hy_cl : y ∈ closure (Set.range (v : H → H)) := hy
    obtain ⟨z, hzV, ⟨x, rfl⟩⟩ := mem_closure_iff_nhds.mp hy_cl V hV_nhds
    exact ⟨e x, hVU hzV, mem_range_self x⟩
  have h_norm : ∃ C : ℝ, ∀ x : H, ‖(LinearMap.id (R := ℝ) (M := H)) x‖ ≤ C * ‖e x‖ := by
    refine ⟨L_inv, fun x ↦ ?_⟩
    have h0 := hv x 0
    simp only [sub_zero, map_zero] at h0
    exact h0
  let W₀ : K →L[ℝ] H := (LinearMap.id (R := ℝ) (M := H)).extendOfNorm e
  refine ⟨W₀.comp K.orthogonalProjectionOnto, fun x ↦ ?_⟩
  have hproj : K.orthogonalProjectionOnto (v x) = e x := by
    apply Subtype.ext
    rw [Submodule.coe_orthogonalProjectionOnto_apply]
    exact Submodule.starProjection_eq_self_iff.mpr (e x).property
  rw [ContinuousLinearMap.comp_apply, hproj]
  exact LinearMap.extendOfNorm_eq h_dense h_norm x

/-- If `v : H →ₗ[ℝ] H` satisfies `∀ x y, ‖x - y‖ ≤ L_inv * ‖v x - v y‖` on a real Hilbert space
`H` and `(v (x k))` converges weakly in `H`, then `(x k)` converges weakly in `H`. -/
theorem tendsto_toWeakSpace_of_linear_isBoundedBelow {v : H →ₗ[ℝ] H} {L_inv : ℝ}
    (hv : ∀ x y : H, ‖x - y‖ ≤ L_inv * ‖v x - v y‖) {x : ℕ → H} {z : H}
    (hz : Tendsto (fun k ↦ toWeakSpace ℝ H (v (x k))) atTop (𝓝 (toWeakSpace ℝ H z))) :
    ∃ x_inf : H,
      Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H x_inf)) := by
  obtain ⟨W, hW⟩ := exists_continuousLinearMap_comp_eq_id hv
  refine ⟨W z, ?_⟩
  rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
  intro f
  have hf := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hz) (f.comp W)
  simpa only [ContinuousLinearMap.comp_apply, hW] using hf

end LeftInverseExtension

section Witnesses

/- On `EuclideanSpace ℝ (Fin 2)`, the coordinate sequence `x n = (-1) ^ n • e₀` fails to
converge weakly even though `‖x n - 0‖ = 1` converges; contrast with Opial's lemma where cluster
points lie in `S = {0}`. -/
example :
    ∃ x : ℕ → EuclideanSpace ℝ (Fin 2),
      (∃ l : ℝ, Tendsto (fun n ↦ ‖x n - 0‖) atTop (𝓝 l)) ∧
      ¬ (∃ x_star : EuclideanSpace ℝ (Fin 2),
        Tendsto (fun n ↦ toWeakSpace ℝ (EuclideanSpace ℝ (Fin 2)) (x n)) atTop
          (𝓝 (toWeakSpace ℝ (EuclideanSpace ℝ (Fin 2)) x_star))) := by
  let x : ℕ → EuclideanSpace ℝ (Fin 2) := fun n ↦ WithLp.toLp 2 ![(-1 : ℝ) ^ n, 0]
  refine ⟨x, ⟨1, ?_⟩, ?_⟩
  · have hnorm : ∀ n : ℕ, ‖x n - 0‖ = 1 := fun n ↦ by
      rw [sub_zero, EuclideanSpace.norm_eq]
      have hsq : ((-1 : ℝ) ^ n) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, pow_mul]
        norm_num
      simp [x, Real.norm_eq_abs, hsq]
    exact tendsto_const_nhds.congr fun n ↦ (hnorm n).symm
  · rintro ⟨x_star, hlim⟩
    let f : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) :=
      innerSL ℝ (WithLp.toLp 2 ![1, 0])
    have hf := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hlim) f
    have heval : ∀ n : ℕ, f (x n) = (-1 : ℝ) ^ n := fun n ↦ by
      rw [innerSL_apply_apply, PiLp.inner_apply]
      simp [x, Fin.sum_univ_two]
    have heven : Tendsto (fun k : ℕ ↦ f (x (2 * k))) atTop (𝓝 (f x_star)) :=
      hf.comp (strictMono_mul_left_of_pos (by norm_num)).tendsto_atTop
    have hodd : Tendsto (fun k : ℕ ↦ f (x (2 * k + 1))) atTop (𝓝 (f x_star)) :=
      hf.comp (strictMono_nat_of_lt_succ fun _ ↦ by omega).tendsto_atTop
    have h1 : f x_star = 1 :=
      tendsto_nhds_unique heven (tendsto_const_nhds.congr fun k ↦ by
        simp [heval, pow_mul])
    have hm1 : f x_star = -1 :=
      tendsto_nhds_unique hodd (tendsto_const_nhds.congr fun k ↦ by
        simp [heval, pow_add, pow_mul])
    linarith

end Witnesses

end PaperLib.MonotoneOperator
