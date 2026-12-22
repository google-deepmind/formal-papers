/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PDE.MongeAmpere.Sb.CofactorPerturb

import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Topology.Sequences
import TauCeti.Analysis.Calculus.Morse.Linearization

/-!
# Global `C^{4,α}` Existence, Uniqueness, and Continuity for Monge–Ampère Dirichlet Problems

This module proves the global classical `C^{4,α}` solvability and continuous dependence for the
real Monge–Ampère Dirichlet problem `mongeAmpereDet u = g` on a bounded uniformly convex `C⁵`
domain `Ω ⊆ ℝ^{m+1}` (`0 < α < 1`) with `C⁵` boundary data `φ` and strictly positive `C^{2,α}`
density `g`:

1. **Metric & real analysis helpers**:
   - `tendsto_of_subseq_limit_unique`: Urysohn subsequence convergence inside a compact set.
   - `mem_Icc_one_of_clopen`: connectedness of `[0, 1]` via `sSup`.
   - `eqOn_closure_of_continuousOn_eqOn_open_euc`: continuous identity extension from `Ω` to
     `closure Ω`.
   - `det_sub_det_le_of_domainCk`, `convexOn_of_tendsto_domainCk`: pointwise limit preservation of
     convexity and Hessian determinant for sequences in `DomainCkHolderSpace k α` (`k ≥ 2`).
2. **Strictly convex `C^{4,α}` starting solution (`exists_strictlyConvex_start_c4alpha`)**:
   using the defining function `ρ` of `IsUniformlyConvexDomainOfClass 5 Ω`, constructs
   `u₀ = φ + A • ρ ∈ DomainCkHolderSpace 4 α` with `u₀ = φ` on `frontier Ω` and
   `mongeAmpereDet u₀ ≥ 1` on `Ω`.
3. **Global existence & uniqueness (`existsUnique_mongeAmpere_dirichlet_c4alpha`)**:
   method of continuity along `g_t = (1 - t) • g₀ + t • g` (`t ∈ [0, 1]`):
   - Openness via `CofactorPerturb.exists_mongeAmpere_perturb_c4alpha`.
   - Closedness via `SchurBootstrap.exists_mongeAmpere_c4alpha_of_domainCkHolder` and compact
     embedding `DomainCkHolderSpace.isCompactOperator_inclusionExponentL` (`α / 2 < α`).
   - Uniqueness via `MongeAmpereC1.mongeAmpere_dirichlet_unique`.
4. **Uniform `C^{4,α}` bound & `C^{3,θ}` continuous dependence**:
   - `mongeAmpere_dirichlet_c4alpha_bound_uniform`: uniform `DomainCkHolderSpace 4 α` norm bound
     from lower/upper bounds on `g` and `C⁵` bound on `φ`.
   - `tendsto_mongeAmpere_dirichlet_c3`: compact continuous dependence of the Monge–Ampère solution
     map `DomainCkHolderSpace 2 θ → DomainCkHolderSpace 3 θ`.
-/

public section

noncomputable section

open PaperLib.PDE (DomainCkHolderSpace IsUniformlyConvexDomainOfClass dense_open_in_closure
  det_mongeAmpereHessian dotProduct_mongeAmpereHessian_mulVec isUniformlyConvexDomainOfClass_iff
  mongeAmpereDet mongeAmpereHessian mongeAmpereHessian_apply mongeAmpereHessian_isSymm
  mongeAmpereHessian_posSemidef_of_convexOn uniformlyEllipticOn_hessian_and_cofactor_of_bounds)
open Metric Set Topology Filter
open scoped ContDiff Matrix NNReal RealInnerProductSpace Gradient

namespace TauCeti.PDE

private abbrev Euc (m : ℕ) := EuclideanSpace ℝ (Fin (m + 1))

/-! ## Section 1: Compactness, Connectedness, and Limit Helpers -/

section Helpers

private def pickSubseq (P : ℕ → ℕ → Prop) (hP : ∀ n, ∃ k ≥ n, P n k) : ℕ → ℕ
  | 0 => (hP 0).choose
  | n + 1 => (hP (pickSubseq P hP n + 1)).choose

private lemma pickSubseq_strictMono (P : ℕ → ℕ → Prop) (hP : ∀ n, ∃ k ≥ n, P n k) :
    StrictMono (pickSubseq P hP) :=
  strictMono_nat_of_lt_succ fun n ↦ by
    change pickSubseq P hP n < (hP (pickSubseq P hP n + 1)).choose
    exact Nat.lt_of_succ_le (hP (pickSubseq P hP n + 1)).choose_spec.1

private lemma pickSubseq_spec (P : ℕ → ℕ → Prop) (hP : ∀ n, ∃ k ≥ n, P n k) (n : ℕ) :
    P (match n with | 0 => 0 | k + 1 => pickSubseq P hP k + 1) (pickSubseq P hP n) := by
  cases n with
  | zero => exact (hP 0).choose_spec.2
  | succ k => exact (hP (pickSubseq P hP k + 1)).choose_spec.2

/-- **Urysohn subsequence convergence principle**: if a sequence `x` lies in a compact set `K` of a
pseudo-metric space and every convergent subsequence has limit `L`, then `x → L`. -/
theorem tendsto_of_subseq_limit_unique {X : Type*} [PseudoMetricSpace X]
    {K : Set X} (hK : IsCompact K) {x : ℕ → X} (hx : ∀ k, x k ∈ K) {L : X}
    (hlim : ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ y, Tendsto (x ∘ φ) atTop (𝓝 y) → y = L) :
    Tendsto x atTop (𝓝 L) := by
  classical
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot
  let φ : ℕ → ℕ := pickSubseq (fun _ k ↦ ε ≤ dist (x k) L) hfreq
  have hφ_mono : StrictMono φ := pickSubseq_strictMono (fun _ k ↦ ε ≤ dist (x k) L) hfreq
  have hφ_ge : ∀ n, ε ≤ dist (x (φ n)) L := fun n ↦
    pickSubseq_spec (fun _ k ↦ ε ≤ dist (x k) L) hfreq n
  obtain ⟨y, -, ψ, hψ_mono, hψ_lim⟩ := hK.tendsto_subseq (fun n ↦ hx (φ n))
  have hy : y = L := hlim (φ ∘ ψ) (hφ_mono.comp hψ_mono) y hψ_lim
  subst hy
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hψ_lim) ε hε
  have hlt : dist (x (φ (ψ N))) y < ε := hN N le_rfl
  linarith [hφ_ge (ψ N)]

/-- **Connectedness of `[0, 1]` via `sSup`**: a subset `S ⊆ [0, 1]` containing `0` that is
relatively open and sequentially closed in `[0, 1]` must contain `1`. -/
theorem mem_Icc_one_of_clopen {S : Set ℝ}
    (hsub : S ⊆ Icc (0 : ℝ) 1) (h0 : (0 : ℝ) ∈ S)
    (hopen : ∀ t ∈ S, ∃ δ > 0, ∀ s ∈ Icc (0 : ℝ) 1, |s - t| ≤ δ → s ∈ S)
    (hclosed : ∀ (t : ℕ → ℝ) (t₀ : ℝ), (∀ k, t k ∈ S) → t₀ ∈ Icc (0 : ℝ) 1 →
      Tendsto t atTop (𝓝 t₀) → t₀ ∈ S) :
    (1 : ℝ) ∈ S := by
  classical
  have hne : S.Nonempty := ⟨0, h0⟩
  have hbdd : BddAbove S := ⟨1, fun s hs ↦ (hsub hs).2⟩
  let t₀ : ℝ := sSup S
  have ht₀_ge : 0 ≤ t₀ := le_csSup hbdd h0
  have ht₀_le : t₀ ≤ 1 := csSup_le hne fun s hs ↦ (hsub hs).2
  have hex : ∀ k : ℕ, ∃ s ∈ S, t₀ - (1 / ((k : ℝ) + 1)) < s := fun k ↦ by
    have hlt : t₀ - (1 / ((k : ℝ) + 1)) < t₀ := sub_lt_self t₀ (by positivity)
    exact exists_lt_of_lt_csSup hne hlt
  let seq : ℕ → ℝ := fun k ↦ (hex k).choose
  have hseq_mem : ∀ k, seq k ∈ S := fun k ↦ (hex k).choose_spec.1
  have hseq_tend : Tendsto seq atTop (𝓝 t₀) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun k hk ↦ ?_⟩
    have hlow := (hex k).choose_spec.2
    have hhigh : seq k ≤ t₀ := le_csSup hbdd (hseq_mem k)
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.2 hhigh), neg_sub]
    have hkn : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)
    linarith
  have ht₀_mem : t₀ ∈ S := hclosed seq t₀ hseq_mem ⟨ht₀_ge, ht₀_le⟩ hseq_tend
  by_cases h1 : t₀ = 1
  · exact h1 ▸ ht₀_mem
  · have ht₀_lt : t₀ < 1 := lt_of_le_of_ne ht₀_le h1
    obtain ⟨δ, hδ, hstep⟩ := hopen t₀ ht₀_mem
    let s : ℝ := min 1 (t₀ + δ)
    have hs_mem : s ∈ Icc (0 : ℝ) 1 := ⟨le_min zero_le_one (by linarith), min_le_left _ _⟩
    have hs_dist : |s - t₀| ≤ δ := by
      have hge : t₀ ≤ s := le_min ht₀_le (by linarith)
      rw [abs_of_nonneg (sub_nonneg.2 hge)]
      exact sub_le_iff_le_add'.2 (min_le_right _ _)
    have hs_S : s ∈ S := hstep s hs_mem hs_dist
    have hle : s ≤ t₀ := le_csSup hbdd hs_S
    have hlt : t₀ < s := lt_min ht₀_lt (by linarith)
    linarith

/-- Two continuous real functions on `closure Ω` that agree on the open set `Ω` coincide on
`closure Ω`. -/
theorem eqOn_closure_of_continuousOn_eqOn_open_euc {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    {f g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hf : ContinuousOn f (closure Ω)) (hg : ContinuousOn g (closure Ω))
    (heq : EqOn f g Ω) : EqOn f g (closure Ω) := by
  intro x hx
  have hF : Continuous (fun z : closure Ω ↦ f z.val) :=
    continuousOn_iff_continuous_domRestrict.1 hf
  have hG : Continuous (fun z : closure Ω ↦ g z.val) :=
    continuousOn_iff_continuous_domRestrict.1 hg
  have hcl : IsClosed {z : closure Ω | f z.val = g z.val} := isClosed_eq hF hG
  have hsub : {z : closure Ω | z.val ∈ Ω} ⊆ {z : closure Ω | f z.val = g z.val} := fun z hz ↦ heq hz
  have hmem : (⟨x, hx⟩ : closure Ω) ∈ closure {z : closure Ω | z.val ∈ Ω} := by
    rw [(dense_open_in_closure Ω).closure_eq]
    exact mem_univ _
  exact closure_minimal hsub hcl hmem

/-- Pointwise evaluation difference in `DomainCkHolderSpace` is bounded by the norm. -/
theorem domainCk_sub_eval_abs_le {m k : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ_open : IsOpen Ω)
    (u v : DomainCkHolderSpace k α ⟨Ω, hΩ_open⟩ ℝ) (z : closure Ω) :
    |u z - v z| ≤ ‖u - v‖ := by
  have hsub : (u - v) z = u z - v z := by
    rw [sub_eq_add_neg, ← neg_one_smul ℝ v, DomainCkHolderSpace.coe_add,
      DomainCkHolderSpace.coe_smul]
    simp [sub_eq_add_neg]
  rw [← hsub, ← Real.norm_eq_abs]
  exact (u - v).norm_apply_le z

/-- Norm convergence in `DomainCkHolderSpace` implies pointwise convergence on `closure Ω`. -/
theorem tendsto_eval_of_tendsto_domainCk {m k : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ_open : IsOpen Ω)
    {u : ℕ → DomainCkHolderSpace k α ⟨Ω, hΩ_open⟩ ℝ}
    {u_lim : DomainCkHolderSpace k α ⟨Ω, hΩ_open⟩ ℝ}
    (ht : Tendsto u atTop (𝓝 u_lim)) (z : closure Ω) :
    Tendsto (fun j ↦ u j z) atTop (𝓝 (u_lim z)) := by
  rw [Metric.tendsto_atTop] at ht ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := ht ε hε
  refine ⟨N, fun j hj ↦ ?_⟩
  rw [Real.dist_eq]
  exact (domainCk_sub_eval_abs_le hΩ_open (u j) u_lim z).trans_lt
    (by simpa only [dist_eq_norm] using hN j hj)

/-- Norm convergence in `DomainCkHolderSpace` preserves convexity on `Ω`. -/
theorem convexOn_of_tendsto_domainCk {m k : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ_open : IsOpen Ω) (hΩ_conv : Convex ℝ Ω)
    {u : ℕ → DomainCkHolderSpace k α ⟨Ω, hΩ_open⟩ ℝ}
    {u_lim : DomainCkHolderSpace k α ⟨Ω, hΩ_open⟩ ℝ}
    (ht : Tendsto u atTop (𝓝 u_lim))
    (hconv : ∀ j, ConvexOn ℝ Ω (u j).toAmbientFun) :
    ConvexOn ℝ Ω u_lim.toAmbientFun := by
  refine ⟨hΩ_conv, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hxy : a • x + b • y ∈ Ω := hΩ_conv hx hy ha hb hab
  have hev_lim : ∀ (w : EuclideanSpace ℝ (Fin (m + 1))) (hw : w ∈ Ω),
      u_lim.toAmbientFun w = u_lim ⟨w, subset_closure hw⟩ := fun w hw ↦ by
    rw [u_lim.toAmbientFun_of_mem (subset_closure hw), DomainCkHolderSpace.toFun_eq_coe]
  have hev_j : ∀ j (w : EuclideanSpace ℝ (Fin (m + 1))) (hw : w ∈ Ω),
      (u j).toAmbientFun w = u j ⟨w, subset_closure hw⟩ := fun j w hw ↦ by
    rw [(u j).toAmbientFun_of_mem (subset_closure hw), DomainCkHolderSpace.toFun_eq_coe]
  rw [hev_lim _ hxy, hev_lim _ hx, hev_lim _ hy]
  have hL := tendsto_eval_of_tendsto_domainCk hΩ_open ht ⟨a • x + b • y, subset_closure hxy⟩
  have hRx := tendsto_eval_of_tendsto_domainCk hΩ_open ht ⟨x, subset_closure hx⟩
  have hRy := tendsto_eval_of_tendsto_domainCk hΩ_open ht ⟨y, subset_closure hy⟩
  have hR : Tendsto (fun j ↦ a * u j ⟨x, subset_closure hx⟩ + b * u j ⟨y, subset_closure hy⟩)
      atTop (𝓝 (a * u_lim ⟨x, subset_closure hx⟩ + b * u_lim ⟨y, subset_closure hy⟩)) :=
    (tendsto_const_nhds.mul hRx).add (tendsto_const_nhds.mul hRy)
  refine le_of_tendsto_of_tendsto' hL hR fun j ↦ ?_
  have hj := (hconv j).2 hx hy ha hb hab
  simpa only [hev_j j _ hxy, hev_j j _ hx, hev_j j _ hy, smul_eq_mul] using hj

/-- Uniform entrywise bound on `mongeAmpereHessian` for any `u ∈ DomainCkHolderSpace k α`
(`k ≥ 2`). -/
theorem hessian_entry_abs_le_of_domainCk {m k : ℕ} (hk : 2 ≤ k) {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ_open : IsOpen Ω)
    (u : DomainCkHolderSpace k α ⟨Ω, hΩ_open⟩ ℝ)
    {x : EuclideanSpace ℝ (Fin (m + 1))} (hx : x ∈ Ω) (i j : Fin (m + 1)) :
    |mongeAmpereHessian u.toAmbientFun x i j| ≤ ‖u‖ := by
  have hi : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by simp [PiLp.norm_single]
  have hj : ‖EuclideanSpace.single j (1 : ℝ)‖ = 1 := by simp [PiLp.norm_single]
  have heq : mongeAmpereHessian u.toAmbientFun x i j =
      iteratedFDeriv ℝ 2 u.toAmbientFun x
        ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] := by
    simp [mongeAmpereHessian_apply, iteratedFDeriv_two_apply]
  rw [heq, ← Real.norm_eq_abs]
  have h1 := (iteratedFDeriv ℝ 2 u.toAmbientFun x).le_opNorm
    ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]
  have h1' : ‖iteratedFDeriv ℝ 2 u.toAmbientFun x
      ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]‖ ≤
      ‖iteratedFDeriv ℝ 2 u.toAmbientFun x‖ := by
    simpa [Fin.prod_univ_two, hi, hj] using h1
  exact h1'.trans (u.norm_iteratedFDeriv_apply_le hk hx)

/-- Uniform entrywise difference bound on `mongeAmpereHessian` for `u, v ∈ DomainCkHolderSpace k α`
(`k ≥ 2`). -/
theorem hessian_entry_sub_abs_le_of_domainCk {m k : ℕ} (hk : 2 ≤ k) {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ_open : IsOpen Ω)
    (u v : DomainCkHolderSpace k α ⟨Ω, hΩ_open⟩ ℝ)
    {x : EuclideanSpace ℝ (Fin (m + 1))} (hx : x ∈ Ω) (i j : Fin (m + 1)) :
    |mongeAmpereHessian u.toAmbientFun x i j - mongeAmpereHessian v.toAmbientFun x i j| ≤
      ‖u - v‖ := by
  have hk2 : 2 < k + 1 := Nat.lt_succ_of_le hk
  have hu := u.iteratedFDeriv_toAmbientFun_eq ⟨2, hk2⟩ hx
  have hv := v.iteratedFDeriv_toAmbientFun_eq ⟨2, hk2⟩ hx
  have huv := (u - v).iteratedFDeriv_toAmbientFun_eq ⟨2, hk2⟩ hx
  have hdiff : (u - v).iteratedFDeriv ⟨2, hk2⟩ =
      u.iteratedFDeriv ⟨2, hk2⟩ - v.iteratedFDeriv ⟨2, hk2⟩ := by
    rw [sub_eq_add_neg, ← neg_one_smul ℝ v, DomainCkHolderSpace.iteratedFDeriv_add,
      DomainCkHolderSpace.iteratedFDeriv_smul, neg_one_smul, sub_eq_add_neg]
  have heq : mongeAmpereHessian u.toAmbientFun x i j - mongeAmpereHessian v.toAmbientFun x i j =
      mongeAmpereHessian (u - v).toAmbientFun x i j := by
    have h2 : ∀ w : DomainCkHolderSpace k α ⟨Ω, hΩ_open⟩ ℝ,
        mongeAmpereHessian w.toAmbientFun x i j =
          iteratedFDeriv ℝ 2 w.toAmbientFun x
            ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] := fun w ↦ by
      simp [mongeAmpereHessian_apply, iteratedFDeriv_two_apply]
    rw [h2 u, h2 v, h2 (u - v), hu, hv, huv, hdiff]
    rfl
  rw [heq]
  exact hessian_entry_abs_le_of_domainCk hk hΩ_open (u - v) hx i j

/-- Uniform pointwise Lipschitz bound for `mongeAmpereDet` in `DomainCkHolderSpace k α`
(`k ≥ 2`). -/
theorem det_sub_det_le_of_domainCk {m k : ℕ} (hk : 2 ≤ k) {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ_open : IsOpen Ω)
    (u v : DomainCkHolderSpace k α ⟨Ω, hΩ_open⟩ ℝ)
    {x : EuclideanSpace ℝ (Fin (m + 1))} (hx : x ∈ Ω) :
    |mongeAmpereDet u.toAmbientFun x - mongeAmpereDet v.toAmbientFun x| ≤
      (Nat.factorial (m + 1) : ℝ) * ((m + 1 : ℕ) : ℝ) * (max ‖u‖ ‖v‖) ^ m * ‖u - v‖ := by
  rw [← det_mongeAmpereHessian, ← det_mongeAmpereHessian]
  have h := det_sub_det_abs_le (M := max ‖u‖ ‖v‖) (δ := ‖u - v‖)
    (le_trans (norm_nonneg u) (le_max_left _ _)) (norm_nonneg _)
    (fun i j ↦ (hessian_entry_abs_le_of_domainCk hk hΩ_open u hx i j).trans (le_max_left _ _))
    (fun i j ↦ (hessian_entry_abs_le_of_domainCk hk hΩ_open v hx i j).trans (le_max_right _ _))
    (fun i j ↦ hessian_entry_sub_abs_le_of_domainCk hk hΩ_open u v hx i j)
  simpa only [Nat.add_sub_cancel] using h

/-- Norm convergence in `DomainCkHolderSpace k α` (`k ≥ 2`) implies pointwise convergence of
`mongeAmpereDet` on `Ω`. -/
theorem tendsto_det_of_tendsto_domainCk {m k : ℕ} (hk : 2 ≤ k) {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ_open : IsOpen Ω)
    {u : ℕ → DomainCkHolderSpace k α ⟨Ω, hΩ_open⟩ ℝ}
    {u_lim : DomainCkHolderSpace k α ⟨Ω, hΩ_open⟩ ℝ}
    (ht : Tendsto u atTop (𝓝 u_lim)) {x : EuclideanSpace ℝ (Fin (m + 1))} (hx : x ∈ Ω) :
    Tendsto (fun j ↦ mongeAmpereDet (u j).toAmbientFun x) atTop
      (𝓝 (mongeAmpereDet u_lim.toAmbientFun x)) := by
  rw [Metric.tendsto_atTop] at ht ⊢
  intro ε hε
  let M : ℝ := ‖u_lim‖ + 1
  let C : ℝ := (Nat.factorial (m + 1) : ℝ) * ((m + 1 : ℕ) : ℝ) * M ^ m + 1
  have hM_nn : 0 ≤ M := by positivity
  have hC_pos : 0 < C := by positivity
  let δ : ℝ := min 1 (ε / C)
  have hδ_pos : 0 < δ := lt_min one_pos (div_pos hε hC_pos)
  obtain ⟨N, hN⟩ := ht δ hδ_pos
  refine ⟨N, fun j hj ↦ ?_⟩
  have hdist : ‖u j - u_lim‖ < δ := by simpa only [dist_eq_norm] using hN j hj
  have hnorm_lt1 : ‖u j - u_lim‖ < 1 := hdist.trans_le (min_le_left _ _)
  have huj_le : ‖u j‖ ≤ M := by
    have htri := norm_add_le (u j - u_lim) u_lim
    simp only [sub_add_cancel] at htri
    linarith
  have hmax_le : max ‖u j‖ ‖u_lim‖ ≤ M := max_le huj_le (by linarith)
  rw [Real.dist_eq]
  calc |mongeAmpereDet (u j).toAmbientFun x - mongeAmpereDet u_lim.toAmbientFun x|
      ≤ (Nat.factorial (m + 1) : ℝ) * ((m + 1 : ℕ) : ℝ) *
          (max ‖u j‖ ‖u_lim‖) ^ m * ‖u j - u_lim‖ :=
        det_sub_det_le_of_domainCk hk hΩ_open (u j) u_lim hx
    _ ≤ (Nat.factorial (m + 1) : ℝ) * ((m + 1 : ℕ) : ℝ) * M ^ m * ‖u j - u_lim‖ := by
        gcongr
    _ ≤ C * ‖u j - u_lim‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        linarith
    _ < C * δ := mul_lt_mul_of_pos_left hdist hC_pos
    _ ≤ C * (ε / C) := mul_le_mul_of_nonneg_left (min_le_right _ _) hC_pos.le
    _ = ε := mul_div_cancel₀ ε hC_pos.ne'

end Helpers

/-! ## Section 2: Strictly Convex `C^{4,α}` Starting Solution -/

section StartSolution

/-- Construct a strictly convex `u₀ ∈ DomainCkHolderSpace 4 α` matching a `C⁵` boundary datum `φ`
on `frontier Ω` whose Monge–Ampère determinant `g₀ ∈ DomainCkHolderSpace 2 α` satisfies
`1 ≤ g₀` everywhere on `Ω`. -/
theorem exists_strictlyConvex_start_c4alpha {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (hΩ : IsUniformlyConvexDomainOfClass 5 Ω) {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    {φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} {Mφ : ℝ} (hMφ : 0 ≤ Mφ)
    (hφ_cont : ContinuousOn φ (closure Ω)) (hφ_cd : ContDiffOn ℝ 5 φ Ω)
    (hφ_bdd : ∀ j ≤ 5, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ j φ x‖ ≤ Mφ) :
    ∃ (u₀ : DomainCkHolderSpace 4 α ⟨Ω, hΩ.isOpen⟩ ℝ)
      (g₀ : DomainCkHolderSpace 2 α ⟨Ω, hΩ.isOpen⟩ ℝ),
      ConvexOn ℝ Ω u₀.toAmbientFun ∧
      (∀ z (hz : z ∈ frontier Ω), u₀ ⟨z, frontier_subset_closure hz⟩ = φ z) ∧
      (∀ x (hx : x ∈ Ω), (1 : ℝ) ≤ g₀ ⟨x, subset_closure hx⟩) ∧
      (∀ x (hx : x ∈ Ω), mongeAmpereDet u₀.toAmbientFun x = g₀ ⟨x, subset_closure hx⟩) := by
  classical
  obtain ⟨-, -, -, -, -, W, ρ, c, hW_open, hΩW, -, hρ_cd5, hc_pos, -, hρ_fr, hρ_conv⟩ :=
    (isUniformlyConvexDomainOfClass_iff 5 Ω).1 hΩ
  have hΩ_sub_W : Ω ⊆ W := subset_closure.trans hΩW
  have hρ_cd_Ω : ContDiffOn ℝ 5 ρ Ω := hρ_cd5.mono hΩ_sub_W
  have hρ_cont : ContinuousOn ρ (closure Ω) := hρ_cd5.continuousOn.mono hΩW
  have hρ_bdd_each : ∀ j : Fin 6, ∃ Mj : ℝ,
      ∀ x ∈ closure Ω, ‖iteratedFDeriv ℝ j.val ρ x‖ ≤ Mj := fun j ↦ by
    have hj_le : (j.val : WithTop ℕ∞) ≤ 5 := by
      have : j.val ≤ 5 := Nat.lt_succ_iff.1 j.isLt
      exact_mod_cast this
    have hcont_w := hρ_cd5.continuousOn_iteratedFDerivWithin hj_le hW_open.uniqueDiffOn
    have hcont : ContinuousOn (iteratedFDeriv ℝ j.val ρ) (closure Ω) :=
      (hcont_w.mono hΩW).congr fun x hx ↦
        (iteratedFDerivWithin_of_isOpen j.val hW_open (hΩW hx)).symm
    exact hΩ.isCompact_closure.exists_bound_of_continuousOn hcont
  let Mρ : ℝ := ∑ j : Fin 6, max ((hρ_bdd_each j).choose) 0
  have hMρ_nn : 0 ≤ Mρ := Finset.sum_nonneg fun _ _ ↦ le_max_right _ _
  have hρ_bdd : ∀ j ≤ 5, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ j ρ x‖ ≤ Mρ := fun j hj x hx ↦ by
    let jf : Fin 6 := ⟨j, Nat.lt_succ_of_le hj⟩
    have h1 := (hρ_bdd_each jf).choose_spec x (subset_closure hx)
    have h2 : max ((hρ_bdd_each jf).choose) 0 ≤ Mρ :=
      Finset.single_le_sum (fun i _ ↦ le_max_right ((hρ_bdd_each i).choose) 0) (Finset.mem_univ jf)
    exact h1.trans ((le_max_left _ 0).trans h2)
  have hφ_loc := localCkHolder_of_contDiffOn_succ_bound (k := 4) (γ := α) (B := Mφ.toNNReal)
    hΩ.isOpen hΩ.convex hΩ.isBounded hα1.le hφ_cd
    fun r hr x hx ↦ (hφ_bdd r hr x hx).trans (Real.le_coe_toNNReal _)
  obtain ⟨φ₄, hφ4_eq, -⟩ := exists_domainCkHolder_of_localCkHolder hΩ.isOpen hΩ.convex hα hφ_loc
  have hφ4_cl : ∀ x (hx : x ∈ closure Ω), φ₄ ⟨x, hx⟩ = φ x := by
    have hcl := eqOn_closure_of_continuousOn_eqOn_open_euc φ₄.continuousOn_closure hφ_cont
      fun x hx ↦ by
        rw [φ₄.toAmbientFun_of_mem (subset_closure hx), DomainCkHolderSpace.toFun_eq_coe,
          hφ4_eq x hx]
    intro x hx
    have h := hcl hx
    rwa [φ₄.toAmbientFun_of_mem hx, DomainCkHolderSpace.toFun_eq_coe] at h
  have hρ_loc := localCkHolder_of_contDiffOn_succ_bound (k := 4) (γ := α) (B := Mρ.toNNReal)
    hΩ.isOpen hΩ.convex hΩ.isBounded hα1.le hρ_cd_Ω
    fun r hr x hx ↦ (hρ_bdd r hr x hx).trans (Real.le_coe_toNNReal _)
  obtain ⟨ρ₄, hρ4_eq, -⟩ := exists_domainCkHolder_of_localCkHolder hΩ.isOpen hΩ.convex hα hρ_loc
  have hρ4_cl : ∀ x (hx : x ∈ closure Ω), ρ₄ ⟨x, hx⟩ = ρ x := by
    have hcl := eqOn_closure_of_continuousOn_eqOn_open_euc ρ₄.continuousOn_closure hρ_cont
      fun x hx ↦ by
        rw [ρ₄.toAmbientFun_of_mem (subset_closure hx), DomainCkHolderSpace.toFun_eq_coe,
          hρ4_eq x hx]
    intro x hx
    have h := hcl hx
    rwa [ρ₄.toAmbientFun_of_mem hx, DomainCkHolderSpace.toFun_eq_coe] at h
  let A : ℝ := (Mφ + 1) / c
  have hA_nn : 0 ≤ A := div_nonneg (by linarith) hc_pos.le
  let u₀ : DomainCkHolderSpace 4 α ⟨Ω, hΩ.isOpen⟩ ℝ := φ₄ + A • ρ₄
  have hu0_cl : ∀ x (hx : x ∈ closure Ω), u₀ ⟨x, hx⟩ = φ x + A * ρ x := fun x hx ↦ by
    simp only [u₀, DomainCkHolderSpace.coe_add, DomainCkHolderSpace.coe_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, hφ4_cl x hx, hρ4_cl x hx]
  have hu0_D2 : ∀ x ∈ Ω, ∀ v : Euc m,
      (1 : ℝ) * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ u₀.toAmbientFun) x v v := fun x hx v ↦ by
    have hev : u₀.toAmbientFun =ᶠ[𝓝 x] (φ + A • ρ) :=
      Filter.eventually_of_mem (hΩ.isOpen.mem_nhds hx) fun y hy ↦ by
        rw [u₀.toAmbientFun_of_mem (subset_closure hy), DomainCkHolderSpace.toFun_eq_coe,
          hu0_cl y (subset_closure hy)]
        rfl
    have hφ_cd2 : ContDiffOn ℝ 2 φ Ω := hφ_cd.of_le (by norm_num)
    have hρ_cd2 : ContDiffOn ℝ 2 ρ Ω := hρ_cd_Ω.of_le (by norm_num)
    have hf1 : fderiv ℝ (φ + A • ρ) =ᶠ[𝓝 x] fderiv ℝ φ + A • fderiv ℝ ρ := by
      filter_upwards [hΩ.isOpen.mem_nhds hx] with y hy
      have hφ_d := (hφ_cd2.contDiffAt (hΩ.isOpen.mem_nhds hy)).differentiableAt two_ne_zero
      have hρ_d := (hρ_cd2.contDiffAt (hΩ.isOpen.mem_nhds hy)).differentiableAt two_ne_zero
      rw [fderiv_add hφ_d (hρ_d.const_smul A), fderiv_const_smul_field]
      rfl
    have hφ1 := ((hφ_cd2.fderiv_of_isOpen (m := 1) hΩ.isOpen le_rfl).contDiffAt
      (hΩ.isOpen.mem_nhds hx)).differentiableAt one_ne_zero
    have hρ1 := ((hρ_cd2.fderiv_of_isOpen (m := 1) hΩ.isOpen le_rfl).contDiffAt
      (hΩ.isOpen.mem_nhds hx)).differentiableAt one_ne_zero
    have hadd : fderiv ℝ (fderiv ℝ u₀.toAmbientFun) x v v =
        fderiv ℝ (fderiv ℝ φ) x v v + A * fderiv ℝ (fderiv ℝ ρ) x v v := by
      rw [hev.fderiv.fderiv_eq, hf1.fderiv_eq, fderiv_add hφ1 (hρ1.const_smul A),
        fderiv_const_smul_field]
      simp [smul_eq_mul]
    rw [hadd]
    have hφ_abs : |fderiv ℝ (fderiv ℝ φ) x v v| ≤ Mφ * ‖v‖ ^ 2 := by
      have h2 : fderiv ℝ (fderiv ℝ φ) x v v = iteratedFDeriv ℝ 2 φ x ![v, v] := by
        simp [iteratedFDeriv_two_apply]
      rw [h2, ← Real.norm_eq_abs]
      calc ‖iteratedFDeriv ℝ 2 φ x ![v, v]‖
          ≤ ‖iteratedFDeriv ℝ 2 φ x‖ * ∏ i : Fin 2, ‖(![v, v] : Fin 2 → Euc m) i‖ :=
            (iteratedFDeriv ℝ 2 φ x).le_opNorm _
        _ = ‖iteratedFDeriv ℝ 2 φ x‖ * ‖v‖ ^ 2 := by simp [Fin.prod_univ_two, sq]
        _ ≤ Mφ * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_right (hφ_bdd 2 (by omega) x hx) (sq_nonneg _)
    have hρ_lb : c * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ ρ) x v v := by
      have h := hρ_conv x (hΩ_sub_W hx) v
      rwa [TauCeti.fderiv_gradient, TauCeti.inner_hessianOperator_left] at h
    have hφ_lb := (abs_le.1 hφ_abs).1
    have hAρ := mul_le_mul_of_nonneg_left hρ_lb hA_nn
    have hAc : A * c = Mφ + 1 := div_mul_cancel₀ _ hc_pos.ne'
    nlinarith
  have hu0_conv : ConvexOn ℝ Ω u₀.toAmbientFun :=
    convexOn_of_fderiv_fderiv_nonneg hΩ.isOpen hΩ.convex (u₀.contDiffOn.of_le (by norm_num))
      fun x hx v ↦ le_trans (by positivity) (hu0_D2 x hx v)
  have hu0_det_ge : ∀ x ∈ Ω, (1 : ℝ) ≤ mongeAmpereDet u₀.toAmbientFun x := fun x hx ↦ by
    have hsym := mongeAmpereHessian_isSymm
      ((u₀.contDiffOn.of_le (by norm_num)).contDiffAt (hΩ.isOpen.mem_nhds hx))
    have hlow : ∀ ξ : Euc m, (1 : ℝ) * ‖ξ‖ ^ 2 ≤
        (mongeAmpereHessian u₀.toAmbientFun x).toQuadraticForm' ξ := fun ξ ↦ by
      rw [Matrix.toQuadraticForm'_apply, dotProduct_mongeAmpereHessian_mulVec]
      exact hu0_D2 x hx ξ
    have hupp : ∀ ξ : Euc m,
        (mongeAmpereHessian u₀.toAmbientFun x).toQuadraticForm' ξ ≤ ‖u₀‖ * ‖ξ‖ ^ 2 := fun ξ ↦ by
      rw [Matrix.toQuadraticForm'_apply, dotProduct_mongeAmpereHessian_mulVec]
      have h2 : fderiv ℝ (fderiv ℝ u₀.toAmbientFun) x ξ ξ =
          iteratedFDeriv ℝ 2 u₀.toAmbientFun x ![ξ, ξ] := by
        simp [iteratedFDeriv_two_apply]
      rw [h2]
      calc iteratedFDeriv ℝ 2 u₀.toAmbientFun x ![ξ, ξ]
          ≤ ‖iteratedFDeriv ℝ 2 u₀.toAmbientFun x ![ξ, ξ]‖ := le_abs_self _
        _ ≤ ‖iteratedFDeriv ℝ 2 u₀.toAmbientFun x‖ *
              ∏ i : Fin 2, ‖(![ξ, ξ] : Fin 2 → Euc m) i‖ :=
            (iteratedFDeriv ℝ 2 u₀.toAmbientFun x).le_opNorm _
        _ = ‖iteratedFDeriv ℝ 2 u₀.toAmbientFun x‖ * ‖ξ‖ ^ 2 := by simp [Fin.prod_univ_two, sq]
        _ ≤ ‖u₀‖ * ‖ξ‖ ^ 2 := mul_le_mul_of_nonneg_right
            (u₀.norm_iteratedFDeriv_apply_le (i := 2) (by omega) hx) (sq_nonneg _)
    have hdet := (matrix_inv_spectral_bounds one_pos hsym hlow hupp).1
    rw [one_pow, det_mongeAmpereHessian] at hdet
    exact hdet
  have hH_loc : ∀ i j : Fin (m + 1), LocalCkHolder 2 α ‖u₀‖₊ ‖u₀‖₊
      (fun x ↦ mongeAmpereHessian u₀.toAmbientFun x i j) Ω :=
    fun i j ↦ localCkHolder_mongeAmpereHessian_entry hΩ.isOpen u₀ i j
  have hdet_loc := (LocalCkHolder.matrixDet hΩ.isOpen hΩ.convex hΩ.isBounded hα1.le hH_loc).congr
    hΩ.isOpen fun x _ ↦ (det_mongeAmpereHessian _ x).symm
  obtain ⟨g₀, hg0_eq, -⟩ :=
    exists_domainCkHolder_of_localCkHolder hΩ.isOpen hΩ.convex hα hdet_loc
  refine ⟨u₀, g₀, hu0_conv, fun z hz ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ (hg0_eq x hx).symm⟩
  · rw [hu0_cl z (frontier_subset_closure hz), (hρ_fr z hz).1, mul_zero, add_zero]
  · rw [hg0_eq x hx]; exact hu0_det_ge x hx

end StartSolution

/-! ## Section 3: Uniform A Priori Bound, Existence, and Uniqueness -/

section Existence

/-- **Uniform `DomainCkHolderSpace 4 α` norm bound** for convex Monge–Ampère Dirichlet solutions
with `c_g ≤ g` on `Ω`, `‖g‖ ≤ M_g`, and `C⁵` boundary data `φ` bounded by `Mφ`. -/
theorem mongeAmpere_dirichlet_c4alpha_bound_uniform {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (hΩ : IsUniformlyConvexDomainOfClass 5 Ω) {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    {c_g M_g Mφ : ℝ} (hc_g : 0 < c_g) (hMg : 0 ≤ M_g) (hMφ : 0 ≤ Mφ) :
    ∃ M₄ : ℝ, 0 < M₄ ∧
      ∀ (u : DomainCkHolderSpace 4 α ⟨Ω, hΩ.isOpen⟩ ℝ)
        (g : DomainCkHolderSpace 2 α ⟨Ω, hΩ.isOpen⟩ ℝ)
        {φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ},
        ConvexOn ℝ Ω u.toAmbientFun →
        ‖g‖ ≤ M_g →
        (∀ x (hx : x ∈ Ω), c_g ≤ g ⟨x, subset_closure hx⟩) →
        (∀ x (hx : x ∈ Ω), mongeAmpereDet u.toAmbientFun x = g ⟨x, subset_closure hx⟩) →
        ContinuousOn φ (closure Ω) → ContDiffOn ℝ 5 φ Ω →
        (∀ j ≤ 5, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ j φ x‖ ≤ Mφ) →
        (∀ z (hz : z ∈ frontier Ω), u ⟨z, frontier_subset_closure hz⟩ = φ z) →
        ‖u‖ ≤ M₄ := by
  let C_g : ℝ := max c_g M_g
  have hCg : c_g ≤ C_g := le_max_left _ _
  let B_g : ℝ≥0 := M_g.toNNReal
  obtain ⟨M₄, hM₄, hboot⟩ := exists_mongeAmpere_c4alpha_of_domainCkHolder
    hΩ (θ := α) hα hα1 (c_g := c_g) (C_g := C_g) (B_g := B_g) (K_g := B_g) hc_g hCg hMφ
  refine ⟨M₄, hM₄, fun u g {φ} hu_conv hg_norm hg_low hdet hφ_cont hφ_cd hφ_bdd hbdry ↦ ?_⟩
  have hg_nn : ‖g‖₊ ≤ B_g := by
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal M_g hMg]
    exact hg_norm
  have hg_loc : LocalCkHolder 2 α B_g B_g g.toAmbientFun Ω :=
    (LocalCkHolder.of_domainCkHolder g).mono Subset.rfl hg_nn hg_nn
  have hg_bnd : ∀ x ∈ Ω, c_g ≤ g.toAmbientFun x ∧ g.toAmbientFun x ≤ C_g := fun x hx ↦ by
    rw [g.toAmbientFun_of_mem (subset_closure hx), DomainCkHolderSpace.toFun_eq_coe]
    refine ⟨hg_low x hx, ?_⟩
    have hle : g ⟨x, subset_closure hx⟩ ≤ ‖g‖ := by
      have h := g.norm_apply_le ⟨x, subset_closure hx⟩
      rw [Real.norm_eq_abs] at h
      exact (le_abs_self _).trans h
    exact (hle.trans hg_norm).trans (le_max_right _ _)
  have hdet' : ∀ x ∈ Ω, mongeAmpereDet u.toAmbientFun x = g.toAmbientFun x := fun x hx ↦ by
    rw [g.toAmbientFun_of_mem (subset_closure hx), DomainCkHolderSpace.toFun_eq_coe]
    exact hdet x hx
  have hbdry' : EqOn u.toAmbientFun φ (frontier Ω) := fun z hz ↦ by
    rw [u.toAmbientFun_of_mem (frontier_subset_closure hz), DomainCkHolderSpace.toFun_eq_coe]
    exact hbdry z hz
  obtain ⟨u₄, hu4_eq, hu4_norm⟩ :=
    hboot u hu_conv hg_loc hg_bnd hdet' hφ_cont hφ_cd hφ_bdd hbdry'
  have heq : u = u₄ := DomainCkHolderSpace.ext fun z ↦ (hu4_eq z.val z.property).symm
  rwa [heq]

/-- **Global `C^{4,α}` existence and uniqueness for the Monge–Ampère Dirichlet problem**:
on a bounded uniformly convex `C⁵` domain `Ω ⊆ ℝ^{m+1}` (`0 < α < 1`), for every `C⁵` boundary
datum `φ` and strictly positive `g ∈ DomainCkHolderSpace 2 α`, there exists a unique convex
`u ∈ DomainCkHolderSpace 4 α` with `u = φ` on `frontier Ω` and `mongeAmpereDet u = g` on `Ω`. -/
theorem existsUnique_mongeAmpere_dirichlet_c4alpha {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (hΩ : IsUniformlyConvexDomainOfClass 5 Ω) {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    {φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} {Mφ : ℝ} (hMφ : 0 ≤ Mφ)
    (hφ_cont : ContinuousOn φ (closure Ω)) (hφ_cd : ContDiffOn ℝ 5 φ Ω)
    (hφ_bdd : ∀ j ≤ 5, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ j φ x‖ ≤ Mφ)
    (g : DomainCkHolderSpace 2 α ⟨Ω, hΩ.isOpen⟩ ℝ) {c_g : ℝ} (hc_g : 0 < c_g)
    (hg_pos : ∀ x (hx : x ∈ Ω), c_g ≤ g ⟨x, subset_closure hx⟩) :
    ∃! u : DomainCkHolderSpace 4 α ⟨Ω, hΩ.isOpen⟩ ℝ,
      ConvexOn ℝ Ω u.toAmbientFun ∧
      (∀ z (hz : z ∈ frontier Ω), u ⟨z, frontier_subset_closure hz⟩ = φ z) ∧
      (∀ x (hx : x ∈ Ω), mongeAmpereDet u.toAmbientFun x = g ⟨x, subset_closure hx⟩) := by
  classical
  obtain ⟨u₀, g₀, hu0_conv, hu0_bdry, hg0_ge, hu0_det⟩ :=
    exists_strictlyConvex_start_c4alpha hΩ hα hα1 hMφ hφ_cont hφ_cd hφ_bdd
  let gt : ℝ → DomainCkHolderSpace 2 α ⟨Ω, hΩ.isOpen⟩ ℝ := fun t ↦ (1 - t) • g₀ + t • g
  let c_low : ℝ := min 1 c_g
  have hc_low : 0 < c_low := lt_min one_pos hc_g
  let M_g : ℝ := ‖g₀‖ + ‖g‖
  have hMg_nn : 0 ≤ M_g := by positivity
  have hgt_norm : ∀ t ∈ Icc (0 : ℝ) 1, ‖gt t‖ ≤ M_g := fun t ht ↦ by
    calc ‖(1 - t) • g₀ + t • g‖
        ≤ ‖(1 - t) • g₀‖ + ‖t • g‖ := norm_add_le _ _
      _ = |1 - t| * ‖g₀‖ + |t| * ‖g‖ := by simp [norm_smul]
      _ = (1 - t) * ‖g₀‖ + t * ‖g‖ := by
          rw [abs_of_nonneg (sub_nonneg.2 ht.2), abs_of_nonneg ht.1]
      _ ≤ 1 * ‖g₀‖ + 1 * ‖g‖ := add_le_add
          (mul_le_mul_of_nonneg_right (by linarith [ht.1]) (norm_nonneg _))
          (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _))
      _ = M_g := by ring
  have hgt_low : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x (hx : x ∈ Ω), c_low ≤ gt t ⟨x, subset_closure hx⟩ := by
    intro t ht x hx
    simp only [gt, DomainCkHolderSpace.coe_add, DomainCkHolderSpace.coe_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    have h1 := mul_le_mul_of_nonneg_left ((min_le_left 1 c_g).trans (hg0_ge x hx))
      (sub_nonneg.2 ht.2)
    have h2 := mul_le_mul_of_nonneg_left ((min_le_right 1 c_g).trans (hg_pos x hx)) ht.1
    linarith
  let S : Set ℝ := {t ∈ Icc (0 : ℝ) 1 |
    ∃ u : DomainCkHolderSpace 4 α ⟨Ω, hΩ.isOpen⟩ ℝ,
      ConvexOn ℝ Ω u.toAmbientFun ∧
      (∀ z (hz : z ∈ frontier Ω), u ⟨z, frontier_subset_closure hz⟩ = φ z) ∧
      (∀ x (hx : x ∈ Ω), mongeAmpereDet u.toAmbientFun x = gt t ⟨x, subset_closure hx⟩)}
  have hS_sub : S ⊆ Icc (0 : ℝ) 1 := fun _ ht ↦ ht.1
  have h0_mem : (0 : ℝ) ∈ S := by
    refine ⟨⟨le_rfl, zero_le_one⟩, u₀, hu0_conv, hu0_bdry, fun x hx ↦ ?_⟩
    have hg0_eq : gt 0 = g₀ := by simp [gt]
    rw [hg0_eq]
    exact hu0_det x hx
  -- Openness of `S` in `[0, 1]` via `CofactorPerturb.exists_mongeAmpere_perturb_c4alpha`.
  have hS_open : ∀ t ∈ S, ∃ δ > 0, ∀ s ∈ Icc (0 : ℝ) 1, |s - t| ≤ δ → s ∈ S := by
    intro t ⟨ht_Icc, u_t, hut_conv, hut_bdry, hut_det⟩
    let M_spec : ℝ := max ‖u_t‖ (max c_low 1)
    have hM1 : 1 ≤ M_spec := (le_max_right c_low 1).trans (le_max_right _ _)
    have hM_pos : 0 < M_spec := zero_lt_one.trans_le hM1
    have hcl_pow : c_low ≤ M_spec ^ (m + 1) :=
      ((le_max_left c_low 1).trans (le_max_right _ _)).trans
        (le_self_pow₀ hM1 (Nat.succ_ne_zero m))
    obtain ⟨hell_H, hell_U⟩ := uniformlyEllipticOn_hessian_and_cofactor_of_bounds
      hΩ.dim_pos hc_low hM_pos hcl_pow
      (fun x hx ↦ mongeAmpereHessian_posSemidef_of_convexOn hΩ.isOpen hut_conv
        (u_t.contDiffOn.of_le (by norm_num)) hx)
      (fun x hx ↦ by rw [hut_det x hx]; exact hgt_low t ht_Icc x hx)
      (fun x hx ↦ (u_t.norm_iteratedFDeriv_apply_le (i := 2) (by omega) hx).trans
        (le_max_left _ _))
    have hlamH_pos : 0 < c_low / M_spec ^ ((m + 1) - 1) := by positivity
    have hlamU_pos : 0 < c_low / M_spec := by positivity
    obtain ⟨δ₀, hδ₀, hpert⟩ := exists_mongeAmpere_perturb_c4alpha hΩ hα hα1 u_t
      hlamH_pos hlamU_pos hell_H hell_U (gt t) hut_det
    let δ : ℝ := δ₀ / (‖g - g₀‖ + 1)
    refine ⟨δ, by positivity, fun s hs_Icc hst ↦ ?_⟩
    have hgt_diff : gt s - gt t = (s - t) • (g - g₀) := by
      dsimp only [gt]
      rw [sub_smul, sub_smul, one_smul, sub_smul, smul_sub, smul_sub]
      abel
    have hclose : ‖gt s - gt t‖ ≤ δ₀ := by
      rw [hgt_diff, norm_smul, Real.norm_eq_abs]
      calc |s - t| * ‖g - g₀‖
          ≤ δ * ‖g - g₀‖ := mul_le_mul_of_nonneg_right hst (norm_nonneg _)
        _ ≤ δ * (‖g - g₀‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = δ₀ := div_mul_cancel₀ δ₀ (by positivity)
    obtain ⟨u_s, hus_conv, hus_bdry, hus_det⟩ := hpert (gt s) hclose
    exact ⟨hs_Icc, u_s, hus_conv, fun z hz ↦ (hus_bdry z hz).trans (hut_bdry z hz), hus_det⟩
  -- Closedness of `S` in `[0, 1]` via uniform `C^{4,α}` bound + compact embedding + bootstrap.
  obtain ⟨M₄, hM₄, hbound⟩ :=
    mongeAmpere_dirichlet_c4alpha_bound_uniform hΩ hα hα1 hc_low hMg_nn hMφ
  let γ : ℝ≥0 := α / 2
  have hγ_pos : 0 < γ := half_pos hα
  have hγα : γ < α := half_lt_self hα
  let incl : DomainCkHolderSpace 4 α ⟨Ω, hΩ.isOpen⟩ ℝ →L[ℝ]
      DomainCkHolderSpace 4 γ ⟨Ω, hΩ.isOpen⟩ ℝ :=
    DomainCkHolderSpace.inclusionExponentL hΩ.isBounded hγα.le
  have hcpt_op : IsCompactOperator (incl : DomainCkHolderSpace 4 α ⟨Ω, hΩ.isOpen⟩ ℝ →ₗ[ℝ]
      DomainCkHolderSpace 4 γ ⟨Ω, hΩ.isOpen⟩ ℝ) :=
    DomainCkHolderSpace.isCompactOperator_inclusionExponentL hΩ.isBounded hΩ.convex hγα
  have hK_cpt : IsCompact (closure ((incl : DomainCkHolderSpace 4 α ⟨Ω, hΩ.isOpen⟩ ℝ →ₗ[ℝ]
      DomainCkHolderSpace 4 γ ⟨Ω, hΩ.isOpen⟩ ℝ) '' closedBall 0 M₄)) :=
    hcpt_op.isCompact_closure_image_closedBall M₄
  let C_g : ℝ := max c_low M_g
  have hCg : c_low ≤ C_g := le_max_left _ _
  let B_g : ℝ≥0 := M_g.toNNReal
  obtain ⟨_, _, hupgrade⟩ := exists_mongeAmpere_c4alpha_of_domainCkHolder
    hΩ (θ := γ) hα hα1 (c_g := c_low) (C_g := C_g) (B_g := B_g) (K_g := B_g) hc_low hCg hMφ
  have hS_closed : ∀ (t : ℕ → ℝ) (t₀ : ℝ), (∀ k, t k ∈ S) → t₀ ∈ Icc (0 : ℝ) 1 →
      Tendsto t atTop (𝓝 t₀) → t₀ ∈ S := by
    intro t t₀ ht_S ht₀_Icc ht_lim
    let u_seq : ℕ → DomainCkHolderSpace 4 α ⟨Ω, hΩ.isOpen⟩ ℝ := fun k ↦ (ht_S k).2.choose
    have hu_conv : ∀ k, ConvexOn ℝ Ω (u_seq k).toAmbientFun := fun k ↦
      (ht_S k).2.choose_spec.1
    have hu_bdry : ∀ k, ∀ z (hz : z ∈ frontier Ω),
        u_seq k ⟨z, frontier_subset_closure hz⟩ = φ z := fun k ↦ (ht_S k).2.choose_spec.2.1
    have hu_det : ∀ k, ∀ x (hx : x ∈ Ω),
        mongeAmpereDet (u_seq k).toAmbientFun x = gt (t k) ⟨x, subset_closure hx⟩ :=
      fun k ↦ (ht_S k).2.choose_spec.2.2
    have hu_ball : ∀ k, u_seq k ∈ closedBall (0 : DomainCkHolderSpace 4 α ⟨Ω, hΩ.isOpen⟩ ℝ) M₄ :=
      fun k ↦ by
        rw [mem_closedBall, dist_zero_right]
        exact hbound (u_seq k) (gt (t k)) (hu_conv k) (hgt_norm (t k) (ht_S k).1)
          (hgt_low (t k) (ht_S k).1) (hu_det k) hφ_cont hφ_cd hφ_bdd (hu_bdry k)
    obtain ⟨u_lim, -, ψ, hψ_mono, hψ_lim⟩ :=
      hK_cpt.tendsto_subseq (x := fun k ↦ incl (u_seq k)) fun k ↦
        subset_closure ⟨u_seq k, hu_ball k, rfl⟩
    have hincl_ev : ∀ k (x : Euc m), x ∈ Ω →
        (incl (u_seq k)).toAmbientFun =ᶠ[𝓝 x] (u_seq k).toAmbientFun := fun k x hx ↦
      Filter.eventually_of_mem (hΩ.isOpen.mem_nhds hx) fun y hy ↦ by
        rw [(incl (u_seq k)).toAmbientFun_of_mem (subset_closure hy),
          (u_seq k).toAmbientFun_of_mem (subset_closure hy),
          DomainCkHolderSpace.toFun_eq_coe, DomainCkHolderSpace.toFun_eq_coe]
        exact DomainCkHolderSpace.inclusionExponentL_apply hΩ.isBounded hγα.le (u_seq k)
          ⟨y, subset_closure hy⟩
    have hincl_conv : ∀ k, ConvexOn ℝ Ω (incl (u_seq k)).toAmbientFun := fun k ↦ by
      refine (hu_conv k).congr fun x hx ↦ ?_
      rw [(incl (u_seq k)).toAmbientFun_of_mem (subset_closure hx),
        (u_seq k).toAmbientFun_of_mem (subset_closure hx),
        DomainCkHolderSpace.toFun_eq_coe, DomainCkHolderSpace.toFun_eq_coe]
      exact (DomainCkHolderSpace.inclusionExponentL_apply hΩ.isBounded hγα.le (u_seq k)
        ⟨x, subset_closure hx⟩).symm
    have hlim_conv : ConvexOn ℝ Ω u_lim.toAmbientFun :=
      convexOn_of_tendsto_domainCk hΩ.isOpen hΩ.convex hψ_lim fun k ↦ hincl_conv (ψ k)
    have hlim_bdry : ∀ z (hz : z ∈ frontier Ω), u_lim ⟨z, frontier_subset_closure hz⟩ = φ z := by
      intro z hz
      have h1 := tendsto_eval_of_tendsto_domainCk hΩ.isOpen hψ_lim
        ⟨z, frontier_subset_closure hz⟩
      have hconst : (fun k ↦ incl (u_seq (ψ k)) ⟨z, frontier_subset_closure hz⟩) =
          fun _ ↦ φ z := funext fun k ↦ by
        rw [DomainCkHolderSpace.inclusionExponentL_apply hΩ.isBounded hγα.le (u_seq (ψ k))
          ⟨z, frontier_subset_closure hz⟩, hu_bdry (ψ k) z hz]
      dsimp only [Function.comp_apply] at h1
      rw [hconst] at h1
      exact tendsto_nhds_unique h1 tendsto_const_nhds
    have hgt_tend : Tendsto (fun k ↦ gt (t (ψ k))) atTop (𝓝 (gt t₀)) := by
      have htψ := ht_lim.comp hψ_mono.tendsto_atTop
      exact ((tendsto_const_nhds.sub htψ).smul_const g₀).add (htψ.smul_const g)
    have hlim_det : ∀ x (hx : x ∈ Ω),
        mongeAmpereDet u_lim.toAmbientFun x = gt t₀ ⟨x, subset_closure hx⟩ := by
      intro x hx
      have hL := tendsto_det_of_tendsto_domainCk (by omega) hΩ.isOpen hψ_lim hx
      have hR := tendsto_eval_of_tendsto_domainCk hΩ.isOpen hgt_tend ⟨x, subset_closure hx⟩
      have heq_seq : (fun k ↦ mongeAmpereDet (incl (u_seq (ψ k))).toAmbientFun x) =
          fun k ↦ gt (t (ψ k)) ⟨x, subset_closure hx⟩ := funext fun k ↦ by
        have hH : mongeAmpereHessian (incl (u_seq (ψ k))).toAmbientFun x =
            mongeAmpereHessian (u_seq (ψ k)).toAmbientFun x := by
          ext i j
          rw [mongeAmpereHessian_apply, mongeAmpereHessian_apply,
            (hincl_ev (ψ k) x hx).fderiv.fderiv_eq]
        rw [← det_mongeAmpereHessian, hH, det_mongeAmpereHessian, hu_det (ψ k) x hx]
      dsimp only [Function.comp_apply] at hL
      rw [heq_seq] at hL
      exact tendsto_nhds_unique hL hR
    -- Upgrade `u_lim ∈ DomainCkHolderSpace 4 (α/2)` to `DomainCkHolderSpace 4 α`.
    have hg0_nn : ‖gt t₀‖₊ ≤ B_g := by
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal M_g hMg_nn]
      exact hgt_norm t₀ ht₀_Icc
    have hg0_loc : LocalCkHolder 2 α B_g B_g (gt t₀).toAmbientFun Ω :=
      (LocalCkHolder.of_domainCkHolder (gt t₀)).mono Subset.rfl hg0_nn hg0_nn
    have hg0_bnd : ∀ x ∈ Ω, c_low ≤ (gt t₀).toAmbientFun x ∧ (gt t₀).toAmbientFun x ≤ C_g :=
      fun x hx ↦ by
        rw [(gt t₀).toAmbientFun_of_mem (subset_closure hx), DomainCkHolderSpace.toFun_eq_coe]
        refine ⟨hgt_low t₀ ht₀_Icc x hx, ?_⟩
        have h := (gt t₀).norm_apply_le ⟨x, subset_closure hx⟩
        rw [Real.norm_eq_abs] at h
        exact (((le_abs_self _).trans h).trans (hgt_norm t₀ ht₀_Icc)).trans (le_max_right _ _)
    obtain ⟨u₄, hu4_eq, -⟩ := hupgrade u_lim hlim_conv hg0_loc hg0_bnd
      (fun x hx ↦ by
        rw [(gt t₀).toAmbientFun_of_mem (subset_closure hx), DomainCkHolderSpace.toFun_eq_coe]
        exact hlim_det x hx)
      hφ_cont hφ_cd hφ_bdd
      (fun z hz ↦ by
        rw [u_lim.toAmbientFun_of_mem (frontier_subset_closure hz),
          DomainCkHolderSpace.toFun_eq_coe]
        exact hlim_bdry z hz)
    have hu4_ev : ∀ x ∈ Ω, u₄.toAmbientFun =ᶠ[𝓝 x] u_lim.toAmbientFun := fun x hx ↦
      Filter.eventually_of_mem (hΩ.isOpen.mem_nhds hx) fun y hy ↦ by
        rw [u₄.toAmbientFun_of_mem (subset_closure hy),
          u_lim.toAmbientFun_of_mem (subset_closure hy),
          DomainCkHolderSpace.toFun_eq_coe, DomainCkHolderSpace.toFun_eq_coe]
        exact hu4_eq y (subset_closure hy)
    refine ⟨ht₀_Icc, u₄, ?_, fun z hz ↦ ?_, fun x hx ↦ ?_⟩
    · exact hlim_conv.congr fun x hx ↦ (hu4_ev x hx).self_of_nhds.symm
    · rw [hu4_eq z (frontier_subset_closure hz), hlim_bdry z hz]
    · have hH : mongeAmpereHessian u₄.toAmbientFun x = mongeAmpereHessian u_lim.toAmbientFun x := by
        ext i j
        rw [mongeAmpereHessian_apply, mongeAmpereHessian_apply, (hu4_ev x hx).fderiv.fderiv_eq]
      rw [← det_mongeAmpereHessian, hH, det_mongeAmpereHessian, hlim_det x hx]
  have h1_mem : (1 : ℝ) ∈ S := mem_Icc_one_of_clopen hS_sub h0_mem hS_open hS_closed
  obtain ⟨-, u, hu_conv, hu_bdry, hu_det⟩ := h1_mem
  have hgt1 : gt 1 = g := by simp [gt]
  rw [hgt1] at hu_det
  refine ⟨u, ⟨hu_conv, hu_bdry, hu_det⟩, fun v ⟨hv_conv, hv_bdry, hv_det⟩ ↦ ?_⟩
  have heq_cl := mongeAmpere_dirichlet_unique (Nat.succ_pos m) hΩ.isOpen hΩ.isBounded
    v.continuousOn_closure u.continuousOn_closure
    (v.contDiffOn.of_le (by norm_num)) (u.contDiffOn.of_le (by norm_num))
    hv_conv hu_conv
    (fun z hz ↦ by
      rw [v.toAmbientFun_of_mem (frontier_subset_closure hz),
        u.toAmbientFun_of_mem (frontier_subset_closure hz),
        DomainCkHolderSpace.toFun_eq_coe, DomainCkHolderSpace.toFun_eq_coe,
        hv_bdry z hz, hu_bdry z hz])
    (fun x hx ↦ by rw [hv_det x hx, hu_det x hx])
  refine DomainCkHolderSpace.ext fun z ↦ ?_
  have h := heq_cl z.val z.property
  rwa [v.toAmbientFun_of_mem z.property, u.toAmbientFun_of_mem z.property,
    DomainCkHolderSpace.toFun_eq_coe, DomainCkHolderSpace.toFun_eq_coe] at h

end Existence

/-! ## Section 4: Continuous Dependence in `C^{3,θ}` -/

section ContinuousDependence

/-- **Compact continuous dependence in `DomainCkHolderSpace 3 θ`**: if `g_k → g` pointwise on `Ω`
with uniform bounds `0 < c_g ≤ g_k` and `‖g_k‖ ≤ M_g` in `DomainCkHolderSpace 2 θ`, then the unique
convex `C^{4,θ}` Monge–Ampère solutions `u_k` converge to `u` in `DomainCkHolderSpace 3 θ` under
the compact embedding `inclusionOrderL`. -/
theorem tendsto_mongeAmpere_dirichlet_c3 {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (hΩ : IsUniformlyConvexDomainOfClass 5 Ω) {θ : ℝ≥0} (hθ : 0 < θ) (hθ1 : θ < 1)
    {φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} {Mφ c_g M_g : ℝ}
    (hMφ : 0 ≤ Mφ) (hc_g : 0 < c_g) (hMg : 0 ≤ M_g)
    (hφ_cont : ContinuousOn φ (closure Ω)) (hφ_cd : ContDiffOn ℝ 5 φ Ω)
    (hφ_bdd : ∀ j ≤ 5, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ j φ x‖ ≤ Mφ)
    {g_seq : ℕ → DomainCkHolderSpace 2 θ ⟨Ω, hΩ.isOpen⟩ ℝ}
    {g : DomainCkHolderSpace 2 θ ⟨Ω, hΩ.isOpen⟩ ℝ}
    (hg_norm : ∀ k, ‖g_seq k‖ ≤ M_g)
    (hg_low : ∀ k, ∀ x (hx : x ∈ Ω), c_g ≤ g_seq k ⟨x, subset_closure hx⟩)
    (hg_tend : ∀ x (hx : x ∈ Ω),
      Tendsto (fun k ↦ g_seq k ⟨x, subset_closure hx⟩) atTop (𝓝 (g ⟨x, subset_closure hx⟩)))
    {u_seq : ℕ → DomainCkHolderSpace 4 θ ⟨Ω, hΩ.isOpen⟩ ℝ}
    {u : DomainCkHolderSpace 4 θ ⟨Ω, hΩ.isOpen⟩ ℝ}
    (hu_conv : ∀ k, ConvexOn ℝ Ω (u_seq k).toAmbientFun)
    (hu_bdry : ∀ k, ∀ z (hz : z ∈ frontier Ω), u_seq k ⟨z, frontier_subset_closure hz⟩ = φ z)
    (hu_det : ∀ k, ∀ x (hx : x ∈ Ω),
      mongeAmpereDet (u_seq k).toAmbientFun x = g_seq k ⟨x, subset_closure hx⟩)
    (hconv : ConvexOn ℝ Ω u.toAmbientFun)
    (hbdry : ∀ z (hz : z ∈ frontier Ω), u ⟨z, frontier_subset_closure hz⟩ = φ z)
    (hdet : ∀ x (hx : x ∈ Ω), mongeAmpereDet u.toAmbientFun x = g ⟨x, subset_closure hx⟩) :
    Tendsto (fun k ↦ DomainCkHolderSpace.inclusionOrderL (k := 3)
        hΩ.isBounded hΩ.convex hθ1.le (u_seq k))
      atTop (𝓝 (DomainCkHolderSpace.inclusionOrderL (k := 3)
        hΩ.isBounded hΩ.convex hθ1.le u)) := by
  let incl : DomainCkHolderSpace 4 θ ⟨Ω, hΩ.isOpen⟩ ℝ →L[ℝ]
      DomainCkHolderSpace 3 θ ⟨Ω, hΩ.isOpen⟩ ℝ :=
    DomainCkHolderSpace.inclusionOrderL (k := 3) hΩ.isBounded hΩ.convex hθ1.le
  obtain ⟨M₄, -, hbound⟩ :=
    mongeAmpere_dirichlet_c4alpha_bound_uniform hΩ hθ hθ1 hc_g hMg hMφ
  have hcpt_op : IsCompactOperator (incl : DomainCkHolderSpace 4 θ ⟨Ω, hΩ.isOpen⟩ ℝ →ₗ[ℝ]
      DomainCkHolderSpace 3 θ ⟨Ω, hΩ.isOpen⟩ ℝ) :=
    DomainCkHolderSpace.isCompactOperator_inclusionOrderL hΩ.isBounded hΩ.convex hθ1
  have hK_cpt : IsCompact (closure ((incl : DomainCkHolderSpace 4 θ ⟨Ω, hΩ.isOpen⟩ ℝ →ₗ[ℝ]
      DomainCkHolderSpace 3 θ ⟨Ω, hΩ.isOpen⟩ ℝ) '' closedBall 0 M₄)) :=
    hcpt_op.isCompact_closure_image_closedBall M₄
  have hx_mem : ∀ k, incl (u_seq k) ∈
      closure ((incl : DomainCkHolderSpace 4 θ ⟨Ω, hΩ.isOpen⟩ ℝ →ₗ[ℝ]
        DomainCkHolderSpace 3 θ ⟨Ω, hΩ.isOpen⟩ ℝ) '' closedBall 0 M₄) := fun k ↦ by
    refine subset_closure ⟨u_seq k, ?_, rfl⟩
    rw [mem_closedBall, dist_zero_right]
    exact hbound (u_seq k) (g_seq k) (hu_conv k) (hg_norm k) (hg_low k) (hu_det k)
      hφ_cont hφ_cd hφ_bdd (hu_bdry k)
  refine tendsto_of_subseq_limit_unique hK_cpt hx_mem fun ψ hψ_mono v hv_lim ↦ ?_
  have hincl_ev : ∀ w : DomainCkHolderSpace 4 θ ⟨Ω, hΩ.isOpen⟩ ℝ,
      ∀ x ∈ Ω, (incl w).toAmbientFun =ᶠ[𝓝 x] w.toAmbientFun := fun w x hx ↦
    Filter.eventually_of_mem (hΩ.isOpen.mem_nhds hx) fun y hy ↦ by
      rw [(incl w).toAmbientFun_of_mem (subset_closure hy),
        w.toAmbientFun_of_mem (subset_closure hy),
        DomainCkHolderSpace.toFun_eq_coe, DomainCkHolderSpace.toFun_eq_coe]
      exact DomainCkHolderSpace.inclusionOrderL_apply hΩ.isBounded hΩ.convex hθ1.le w
        ⟨y, subset_closure hy⟩
  have hincl_conv : ∀ k, ConvexOn ℝ Ω (incl (u_seq k)).toAmbientFun := fun k ↦
    (hu_conv k).congr fun x hx ↦ ((hincl_ev (u_seq k) x hx).self_of_nhds).symm
  have hv_conv : ConvexOn ℝ Ω v.toAmbientFun :=
    convexOn_of_tendsto_domainCk hΩ.isOpen hΩ.convex hv_lim fun k ↦ hincl_conv (ψ k)
  have hv_bdry : ∀ z (hz : z ∈ frontier Ω), v ⟨z, frontier_subset_closure hz⟩ = φ z := by
    intro z hz
    have h1 := tendsto_eval_of_tendsto_domainCk hΩ.isOpen hv_lim ⟨z, frontier_subset_closure hz⟩
    have hconst : (fun k ↦ incl (u_seq (ψ k)) ⟨z, frontier_subset_closure hz⟩) =
        fun _ ↦ φ z := funext fun k ↦ by
      rw [DomainCkHolderSpace.inclusionOrderL_apply hΩ.isBounded hΩ.convex hθ1.le (u_seq (ψ k))
        ⟨z, frontier_subset_closure hz⟩, hu_bdry (ψ k) z hz]
    dsimp only [Function.comp_apply] at h1
    rw [hconst] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  have hv_det : ∀ x (hx : x ∈ Ω), mongeAmpereDet v.toAmbientFun x = g ⟨x, subset_closure hx⟩ := by
    intro x hx
    have hL := tendsto_det_of_tendsto_domainCk (by omega) hΩ.isOpen hv_lim hx
    have hR := (hg_tend x hx).comp hψ_mono.tendsto_atTop
    have heq_seq : (fun k ↦ mongeAmpereDet (incl (u_seq (ψ k))).toAmbientFun x) =
        fun k ↦ g_seq (ψ k) ⟨x, subset_closure hx⟩ := funext fun k ↦ by
      have hH : mongeAmpereHessian (incl (u_seq (ψ k))).toAmbientFun x =
          mongeAmpereHessian (u_seq (ψ k)).toAmbientFun x := by
        ext i j
        rw [mongeAmpereHessian_apply, mongeAmpereHessian_apply,
          (hincl_ev (u_seq (ψ k)) x hx).fderiv.fderiv_eq]
      rw [← det_mongeAmpereHessian, hH, det_mongeAmpereHessian, hu_det (ψ k) x hx]
    dsimp only [Function.comp_apply] at hL hR
    rw [heq_seq] at hL
    exact tendsto_nhds_unique hL hR
  have heq_cl := mongeAmpere_dirichlet_unique (Nat.succ_pos m) hΩ.isOpen hΩ.isBounded
    v.continuousOn_closure u.continuousOn_closure
    (v.contDiffOn.of_le (by norm_num)) (u.contDiffOn.of_le (by norm_num))
    hv_conv hconv
    (fun z hz ↦ by
      rw [v.toAmbientFun_of_mem (frontier_subset_closure hz),
        u.toAmbientFun_of_mem (frontier_subset_closure hz),
        DomainCkHolderSpace.toFun_eq_coe, DomainCkHolderSpace.toFun_eq_coe,
        hv_bdry z hz, hbdry z hz])
    (fun x hx ↦ by rw [hv_det x hx, hdet x hx])
  refine DomainCkHolderSpace.ext fun z ↦ ?_
  rw [DomainCkHolderSpace.inclusionOrderL_apply hΩ.isBounded hΩ.convex hθ1.le u z]
  have h := heq_cl z.val z.property
  rwa [v.toAmbientFun_of_mem z.property, u.toAmbientFun_of_mem z.property,
    DomainCkHolderSpace.toFun_eq_coe, DomainCkHolderSpace.toFun_eq_coe] at h

end ContinuousDependence

end TauCeti.PDE

end
