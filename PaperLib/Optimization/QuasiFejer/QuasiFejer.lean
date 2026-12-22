module

public import PaperLib.Analysis.FormalizedPaper.FejerMonotone
public import PaperLib.Optimization.QuasiFejer.Averaged
public import PaperLib.Optimization.QuasiFejer.MetricSubregularity

import Mathlib.Analysis.InnerProductSpace.Convex
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic
import TauCeti.Topology.Algebra.Module.WeakSpace.DiagonalNet
import TauCeti.Topology.Algebra.Module.WeakSpace.GammaConvergence
import TauCeti.Topology.Algebra.Module.WeakSpace.Semicontinuity

/-!
# Quasi-Fejér Monotonicity, Weak Sequential Cluster Sets, and Opial Convergence

This module develops weak sequential cluster sets (`Optimization.weakSeqClusterSet`),
quasi-Fejér monotone sequences (`Optimization.IsQuasiFejerMonotone`), Opial weak convergence
criteria from anchor-distance convergence (`[BC2017, Lemma 2.47]` and
`[BC2017, Theorem 5.33]`), and uniform additive quasi-Fejér `Metric.infDist` convergence:

- `Optimization.weakSeqClusterSet`: the set `Ω((x_k))` of all weak sequential cluster points of a
  sequence `x : ℕ → E`, with shift invariance, boundedness-to-nonemptiness via Eberlein–Šmulian in
  real Hilbert spaces, and singleton collapse for weakly convergent sequences.
- `Optimization.IsQuasiFejerMonotone`: predicate asserting `∀ z ∈ C, ∃ ε ≥ 0, Summable ε ∧ ∀ k,
  ‖x (k + 1) - z‖ ^ 2 ≤ ‖x k - z‖ ^ 2 + ε k`, with bridges from `Metric.IsFejerMonotone`,
  anchor-distance convergence, boundedness, and Opial weak convergence (`weakSeqClusterSet x ⊆ C`).
- `Optimization.existsUnique_mem_and_tendsto_toWeakSpace_of_forall_tendsto_norm_sub`: general Opial
  criterion establishing boundedness, uniqueness of cluster points in `C`, and weak convergence
  whenever `‖x_k - z‖` converges for every `z ∈ C` and `weakSeqClusterSet x ⊆ C`.
- `Optimization.exists_tendsto_infDist_of_dist_le_add`: convergence of `Metric.infDist (x k) C`
  under `z`-uniform additive quasi-Fejér perturbations `dist (x (k + 1)) z ≤ dist (x k) z + η k`.
- Nontrivial separation witnesses separating `Optimization.IsQuasiFejerMonotone` from
  `Metric.IsFejerMonotone`.

## Main declarations

- `Optimization.weakSeqClusterSet`, `Optimization.weakSeqClusterSet_def`,
  `Optimization.mem_weakSeqClusterSet_iff`, `Optimization.weakSeqClusterSet_shift`,
  `Optimization.weakSeqClusterSet_nonempty_of_isBounded`,
  `Optimization.weakSeqClusterSet_eq_singleton_of_tendsto_toWeakSpace`.
- `Optimization.IsQuasiFejerMonotone`, `Optimization.isQuasiFejerMonotone_def`,
  `Optimization.isQuasiFejerMonotone_iff`, `Optimization.isQuasiFejerMonotone_of_isFejerMonotone`,
  `Optimization.IsQuasiFejerMonotone.mono`,
  `Optimization.IsQuasiFejerMonotone.exists_tendsto_norm_sub`,
  `Optimization.IsQuasiFejerMonotone.isBounded_range`.
- `Optimization.isBounded_of_forall_tendsto_norm_sub`,
  `Optimization.eq_of_mem_weakSeqClusterSet_of_forall_tendsto_norm_sub`,
  `Optimization.existsUnique_mem_and_tendsto_toWeakSpace_of_forall_tendsto_norm_sub`,
  `Optimization.exists_mem_and_tendsto_toWeakSpace_iff_weakSeqClusterSet_subset`,
  `Optimization.IsQuasiFejerMonotone.exists_mem_and_tendsto_toWeakSpace_iff_clusterSet_subset`,
  `Optimization.exists_tendsto_infDist_of_dist_le_add`.
- Nontrivial witnesses: `Optimization.exists_isQuasiFejerMonotone_not_isFejerMonotone`,
  `Optimization.not_isQuasiFejerMonotone_natCast_smul`.

## References

* Hui Ouyang, *On the Stability of Krasnosel'ski\v{\i}-Mann Iterations*, arXiv:2203.04527 (2022)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open Bornology Filter Set Topology
open scoped InnerProductSpace

namespace Optimization

/-! ### Weak Sequential Cluster Sets -/

section WeakSeqClusterSet

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The set `Ω((x_k))` of all weak sequential cluster points of `x : ℕ → E`: points `y : E`
such that `x (φ k) ⇀ y` along some strictly increasing `φ : ℕ → ℕ`. -/
def weakSeqClusterSet (x : ℕ → E) : Set E :=
  {y : E | ∃ φ : ℕ → ℕ, StrictMono φ ∧
    Tendsto (fun k ↦ toWeakSpace ℝ E (x (φ k))) atTop (𝓝 (toWeakSpace ℝ E y))}

/-- Definitional equality for `Optimization.weakSeqClusterSet`. -/
theorem weakSeqClusterSet_def (x : ℕ → E) :
    weakSeqClusterSet x = {y : E | ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun k ↦ toWeakSpace ℝ E (x (φ k))) atTop (𝓝 (toWeakSpace ℝ E y))} :=
  rfl

/-- Membership characterization for `Optimization.weakSeqClusterSet`. -/
@[simp, grind =]
theorem mem_weakSeqClusterSet_iff {x : ℕ → E} {y : E} :
    y ∈ weakSeqClusterSet x ↔ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun k ↦ toWeakSpace ℝ E (x (φ k))) atTop (𝓝 (toWeakSpace ℝ E y)) :=
  Iff.rfl

/-- Every weakly convergent sequence `x_k ⇀ y` in a real normed space has `weakSeqClusterSet x =
{y}`. -/
theorem weakSeqClusterSet_eq_singleton_of_tendsto_toWeakSpace {x : ℕ → E} {y : E}
    (hx : Tendsto (fun k ↦ toWeakSpace ℝ E (x k)) atTop (𝓝 (toWeakSpace ℝ E y))) :
    weakSeqClusterSet x = {y} := by
  ext z
  simp only [mem_weakSeqClusterSet_iff, mem_singleton_iff]
  refine ⟨fun ⟨φ, hφ, hlim⟩ ↦ ?_, fun h ↦ ⟨id, strictMono_id, h ▸ hx⟩⟩
  have hlim' := hx.comp hφ.tendsto_atTop
  exact (toWeakSpace ℝ E).injective (tendsto_nhds_unique hlim hlim')

/-- Tail-shift invariance of weak sequential cluster sets:
`weakSeqClusterSet (fun k ↦ x (k + i)) = weakSeqClusterSet x`. -/
theorem weakSeqClusterSet_shift (x : ℕ → E) (i : ℕ) :
    weakSeqClusterSet (fun k ↦ x (k + i)) = weakSeqClusterSet x := by
  ext y
  simp only [mem_weakSeqClusterSet_iff]
  constructor
  · rintro ⟨φ, hφ, hlim⟩
    refine ⟨fun k ↦ φ k + i, fun a b hab ↦ Nat.add_lt_add_right (hφ hab) i, hlim⟩
  · rintro ⟨φ, hφ, hlim⟩
    refine ⟨fun k ↦ φ (k + i) - i, fun a b hab ↦ ?_, ?_⟩
    · have ha : i ≤ φ (a + i) := le_trans (Nat.le_add_left i a) (hφ.id_le (a + i))
      have hab' : φ (a + i) < φ (b + i) := hφ (Nat.add_lt_add_right hab i)
      dsimp only
      omega
    · refine hlim.comp (tendsto_add_atTop_nat i) |>.congr fun k ↦ ?_
      have hk : i ≤ φ (k + i) := le_trans (Nat.le_add_left i k) (hφ.id_le (k + i))
      simp [Nat.sub_add_cancel hk]

/-- In a real Hilbert space, every bounded sequence has a nonempty weak sequential cluster set. -/
theorem weakSeqClusterSet_nonempty_of_isBounded {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {x : ℕ → H} (hbdd : Bornology.IsBounded (range x)) :
    (weakSeqClusterSet x).Nonempty := by
  have hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ H) :=
    TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace
  have hcomp : IsCompact (closure (toWeakSpace ℝ H '' range x)) :=
    TauCeti.isCompact_closure_toWeakSpace_of_isBounded hrefl hbdd
  obtain ⟨y, φ, hφ, hlim⟩ :=
    TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure hcomp fun n ↦ mem_range_self n
  exact ⟨y, φ, hφ, hlim⟩

end WeakSeqClusterSet

/-! ### Quasi-Fejér Monotonicity -/

section QuasiFejer

variable {E : Type*} [NormedAddCommGroup E]

/-- A sequence `x : ℕ → E` is *quasi-Fejér monotone with respect to `C : Set E`* if for every
`z ∈ C`, there exists a nonnegative summable sequence `ε : ℕ → ℝ` such that
`‖x (k + 1) - z‖ ^ 2 ≤ ‖x k - z‖ ^ 2 + ε k` for all `k`. -/
def IsQuasiFejerMonotone (C : Set E) (x : ℕ → E) : Prop :=
  ∀ z ∈ C, ∃ ε : ℕ → ℝ, (∀ k, 0 ≤ ε k) ∧ Summable ε ∧
    ∀ k : ℕ, ‖x (k + 1) - z‖ ^ 2 ≤ ‖x k - z‖ ^ 2 + ε k

/-- Definitional equality for `Optimization.IsQuasiFejerMonotone`. -/
theorem isQuasiFejerMonotone_def (C : Set E) (x : ℕ → E) :
    IsQuasiFejerMonotone C x =
      (∀ z ∈ C, ∃ ε : ℕ → ℝ, (∀ k, 0 ≤ ε k) ∧ Summable ε ∧
        ∀ k : ℕ, ‖x (k + 1) - z‖ ^ 2 ≤ ‖x k - z‖ ^ 2 + ε k) :=
  rfl

/-- Characterization of `Optimization.IsQuasiFejerMonotone`. -/
@[simp, grind =]
theorem isQuasiFejerMonotone_iff {C : Set E} {x : ℕ → E} :
    IsQuasiFejerMonotone C x ↔
      ∀ z ∈ C, ∃ ε : ℕ → ℝ, (∀ k, 0 ≤ ε k) ∧ Summable ε ∧
        ∀ k : ℕ, ‖x (k + 1) - z‖ ^ 2 ≤ ‖x k - z‖ ^ 2 + ε k :=
  Iff.rfl

/-- Every Fejér monotone sequence in a normed space is quasi-Fejér monotone. -/
theorem isQuasiFejerMonotone_of_isFejerMonotone {C : Set E} {x : ℕ → E}
    (hx : Metric.IsFejerMonotone C x) : IsQuasiFejerMonotone C x := by
  refine fun z hz ↦ ⟨fun _ ↦ 0, fun _ ↦ le_rfl, summable_zero, fun k ↦ ?_⟩
  rw [add_zero]
  exact pow_le_pow_left₀ (norm_nonneg _) (by simpa [dist_eq_norm] using hx z hz k) 2

/-- Antitonicity of `Optimization.IsQuasiFejerMonotone` in the target set. -/
theorem IsQuasiFejerMonotone.mono {C C' : Set E} {x : ℕ → E} (hsub : C' ⊆ C)
    (hx : IsQuasiFejerMonotone C x) : IsQuasiFejerMonotone C' x :=
  fun z hz ↦ hx z (hsub hz)

/-- For every anchor `z ∈ C` of a quasi-Fejér monotone sequence, `‖x k - z‖` converges to a
nonnegative real limit. -/
theorem IsQuasiFejerMonotone.exists_tendsto_norm_sub {C : Set E} {x : ℕ → E}
    (hx : IsQuasiFejerMonotone C x) {z : E} (hz : z ∈ C) :
    ∃ l ≥ 0, Tendsto (fun k ↦ ‖x k - z‖) atTop (𝓝 l) := by
  obtain ⟨ε, hε0, hε_sum, hrec⟩ := hx z hz
  obtain ⟨l2, hl2_nn, hl2_lim⟩ :=
    (quasi_fejer_additive (u := fun k ↦ ‖x k - z‖ ^ 2) (b := fun _ ↦ 0) (ε := ε)
      (fun _ ↦ sq_nonneg _) (fun _ ↦ le_rfl) hε0
      (fun k ↦ by simpa only [sub_zero] using hrec k) hε_sum).2.2
  refine ⟨Real.sqrt l2, Real.sqrt_nonneg _, ?_⟩
  have hsqrt := (Real.continuous_sqrt.tendsto l2).comp hl2_lim
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using hsqrt

end QuasiFejer

/-! ### Opial Weak Convergence and Additive `infDist` Convergence -/

section OpialAndCluster

/-- If `C` is nonempty and `‖x k - z‖` converges for some `z ∈ C`, then `x` is bounded. -/
theorem isBounded_of_forall_tendsto_norm_sub {E : Type*} [NormedAddCommGroup E]
    {C : Set E} (hC : C.Nonempty) {x : ℕ → E}
    (hlim : ∀ z ∈ C, ∃ l : ℝ, Tendsto (fun k ↦ ‖x k - z‖) atTop (𝓝 l)) :
    Bornology.IsBounded (range x) := by
  obtain ⟨z₀, hz₀⟩ := hC
  obtain ⟨l, hl⟩ := hlim z₀ hz₀
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hl 1 zero_lt_one
  let M₀ : ℝ := (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩
    (fun k ↦ ‖x k - z₀‖)
  let R : ℝ := max M₀ (l + 1) + ‖z₀‖
  rw [isBounded_iff_forall_norm_le]
  refine ⟨R, ?_⟩
  rintro _ ⟨k, rfl⟩
  have hkz : ‖x k - z₀‖ ≤ max M₀ (l + 1) := by
    by_cases hk : k ≤ N
    · exact (Finset.le_sup' (fun j ↦ ‖x j - z₀‖)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))).trans (le_max_left _ _)
    · have hkN : N ≤ k := Nat.le_of_not_ge hk
      have hdist := hN k hkN
      rw [Real.dist_eq, abs_lt] at hdist
      exact le_trans (by linarith) (le_max_right _ _)
  calc ‖x k‖ = ‖(x k - z₀) + z₀‖ := by abel_nf
    _ ≤ ‖x k - z₀‖ + ‖z₀‖ := norm_add_le _ _
    _ ≤ R := add_le_add_left hkz _

/-- Boundedness of any quasi-Fejér monotone sequence with respect to a nonempty set `C`. -/
theorem IsQuasiFejerMonotone.isBounded_range {E : Type*} [NormedAddCommGroup E]
    {C : Set E} {x : ℕ → E} (hx : IsQuasiFejerMonotone C x) (hC : C.Nonempty) :
    Bornology.IsBounded (range x) :=
  isBounded_of_forall_tendsto_norm_sub hC fun _ hz ↦
    let ⟨l, _, hl⟩ := hx.exists_tendsto_norm_sub hz; ⟨l, hl⟩

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Any two weak sequential cluster points lying in `C` coincide whenever `‖x k - z‖` converges
for every `z ∈ C`. -/
theorem eq_of_mem_weakSeqClusterSet_of_forall_tendsto_norm_sub {C : Set H} {x : ℕ → H}
    (hlim : ∀ z ∈ C, ∃ l : ℝ, Tendsto (fun k ↦ ‖x k - z‖) atTop (𝓝 l))
    {z₁ z₂ : H} (hz₁ : z₁ ∈ C) (hz₂ : z₂ ∈ C)
    (hcl₁ : z₁ ∈ weakSeqClusterSet x) (hcl₂ : z₂ ∈ weakSeqClusterSet x) :
    z₁ = z₂ := by
  obtain ⟨φ, hφ, hlim₁⟩ := hcl₁
  obtain ⟨ψ, hψ, hlim₂⟩ := hcl₂
  obtain ⟨l₁, hl₁⟩ := hlim z₁ hz₁
  obtain ⟨l₂, hl₂⟩ := hlim z₂ hz₂
  have hdiff : Tendsto (fun k ↦ ‖x k - z₁‖ ^ 2 - ‖x k - z₂‖ ^ 2) atTop (𝓝 (l₁ ^ 2 - l₂ ^ 2)) :=
    (hl₁.pow 2).sub (hl₂.pow 2)
  have hid (w : H) : ‖w - z₁‖ ^ 2 - ‖w - z₂‖ ^ 2 =
      ‖z₁‖ ^ 2 - ‖z₂‖ ^ 2 - 2 * ⟪z₁ - z₂, w⟫_ℝ := by
    rw [norm_sub_sq_real w z₁, norm_sub_sq_real w z₂]
    have hi : ⟪w, z₁⟫_ℝ - ⟪w, z₂⟫_ℝ = ⟪z₁ - z₂, w⟫_ℝ := by
      rw [← inner_sub_right, real_inner_comm]
    linarith
  have hφ_in : Tendsto (fun k ↦ ⟪z₁ - z₂, x (φ k)⟫_ℝ) atTop (𝓝 ⟪z₁ - z₂, z₁⟫_ℝ) :=
    (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hlim₁) (innerSL ℝ (z₁ - z₂))
  have hψ_in : Tendsto (fun k ↦ ⟪z₁ - z₂, x (ψ k)⟫_ℝ) atTop (𝓝 ⟪z₁ - z₂, z₂⟫_ℝ) :=
    (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hlim₂) (innerSL ℝ (z₁ - z₂))
  have heq₁ : l₁ ^ 2 - l₂ ^ 2 = ‖z₁‖ ^ 2 - ‖z₂‖ ^ 2 - 2 * ⟪z₁ - z₂, z₁⟫_ℝ :=
    tendsto_nhds_unique (hdiff.comp hφ.tendsto_atTop)
      ((tendsto_const_nhds.sub (hφ_in.const_mul 2)).congr fun k ↦ (hid (x (φ k))).symm)
  have heq₂ : l₁ ^ 2 - l₂ ^ 2 = ‖z₁‖ ^ 2 - ‖z₂‖ ^ 2 - 2 * ⟪z₁ - z₂, z₂⟫_ℝ :=
    tendsto_nhds_unique (hdiff.comp hψ.tendsto_atTop)
      ((tendsto_const_nhds.sub (hψ_in.const_mul 2)).congr fun k ↦ (hid (x (ψ k))).symm)
  have hzero : ⟪z₁ - z₂, z₁ - z₂⟫_ℝ = 0 := by
    rw [inner_sub_right]
    linarith
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hzero)

/-- Opial's general weak convergence criterion: in a real Hilbert space, if `C` is nonempty,
`‖x k - z‖` converges for every `z ∈ C`, and every weak sequential cluster point of `x` lies in `C`,
then `x` converges weakly to a unique point in `C`. -/
theorem existsUnique_mem_and_tendsto_toWeakSpace_of_forall_tendsto_norm_sub [CompleteSpace H]
    {C : Set H} (hC : C.Nonempty) {x : ℕ → H}
    (hlim : ∀ z ∈ C, ∃ l : ℝ, Tendsto (fun k ↦ ‖x k - z‖) atTop (𝓝 l))
    (hsub : weakSeqClusterSet x ⊆ C) :
    ∃! xStar : H, xStar ∈ C ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H xStar)) := by
  have hbdd : Bornology.IsBounded (range x) := isBounded_of_forall_tendsto_norm_sub hC hlim
  have hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ H) :=
    TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace
  have hcomp : IsCompact (closure (toWeakSpace ℝ H '' range x)) :=
    TauCeti.isCompact_closure_toWeakSpace_of_isBounded hrefl hbdd
  obtain ⟨xStar, φ₀, hφ₀, hlim₀⟩ :=
    TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure hcomp fun n ↦ mem_range_self n
  have hxStar_cl : xStar ∈ weakSeqClusterSet x := ⟨φ₀, hφ₀, hlim₀⟩
  have hxStar_mem : xStar ∈ C := hsub hxStar_cl
  have hfull : Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H xStar)) := by
    refine tendsto_of_subseq_tendsto fun ν hν ↦ ?_
    obtain ⟨σ, -, hνσ⟩ := strictMono_subseq_of_tendsto_atTop hν
    obtain ⟨z, τ, hτ, hlim_z⟩ :=
      TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure hcomp
        (u := fun k ↦ x (ν (σ k))) fun k ↦ mem_range_self _
    have hψ : StrictMono (fun k ↦ ν (σ (τ k))) := hνσ.comp hτ
    have hz_cl : z ∈ weakSeqClusterSet x := ⟨fun k ↦ ν (σ (τ k)), hψ, hlim_z⟩
    have hz_mem : z ∈ C := hsub hz_cl
    have hz_eq : z = xStar :=
      eq_of_mem_weakSeqClusterSet_of_forall_tendsto_norm_sub hlim hz_mem hxStar_mem hz_cl hxStar_cl
    exact ⟨fun k ↦ σ (τ k), hz_eq ▸ hlim_z⟩
  refine ⟨xStar, ⟨hxStar_mem, hfull⟩, ?_⟩
  rintro y ⟨-, hy⟩
  exact (toWeakSpace ℝ H).injective (tendsto_nhds_unique hy hfull)

/-- Equivalence `(∃ xStar ∈ C, x_k ⇀ xStar) ↔ weakSeqClusterSet x ⊆ C` whenever `C` is nonempty
and `‖x k - z‖` converges for every `z ∈ C`. -/
theorem exists_mem_and_tendsto_toWeakSpace_iff_weakSeqClusterSet_subset [CompleteSpace H]
    {C : Set H} (hC : C.Nonempty) {x : ℕ → H}
    (hlim : ∀ z ∈ C, ∃ l : ℝ, Tendsto (fun k ↦ ‖x k - z‖) atTop (𝓝 l)) :
    (∃ xStar ∈ C, Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H xStar))) ↔
      weakSeqClusterSet x ⊆ C := by
  refine ⟨?_, fun hsub ↦ ?_⟩
  · rintro ⟨xStar, hxStar_mem, hxStar_lim⟩ z hz
    rw [weakSeqClusterSet_eq_singleton_of_tendsto_toWeakSpace hxStar_lim, mem_singleton_iff] at hz
    exact hz ▸ hxStar_mem
  · obtain ⟨xStar, hx, -⟩ :=
      existsUnique_mem_and_tendsto_toWeakSpace_of_forall_tendsto_norm_sub hC hlim hsub
    exact ⟨xStar, hx⟩

/-- Opial characterization for quasi-Fejér monotone sequences: in a real Hilbert space, if `C` is
nonempty and `x` is quasi-Fejér monotone wrt `C`, then `x` converges weakly to a point in `C` if and
only if `weakSeqClusterSet x ⊆ C`. -/
theorem IsQuasiFejerMonotone.exists_mem_and_tendsto_toWeakSpace_iff_clusterSet_subset
    [CompleteSpace H] {C : Set H} (hC : C.Nonempty) {x : ℕ → H}
    (hx : IsQuasiFejerMonotone C x) :
    (∃ xStar ∈ C, Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H xStar))) ↔
      weakSeqClusterSet x ⊆ C :=
  Optimization.exists_mem_and_tendsto_toWeakSpace_iff_weakSeqClusterSet_subset hC fun _ hz ↦
    let ⟨l, _, hl⟩ := hx.exists_tendsto_norm_sub hz; ⟨l, hl⟩

/-- Uniform additive quasi-Fejér convergence of `Metric.infDist (x k) C`: in any pseudometric
space, if `C` is nonempty, `0 ≤ η k`, `Summable η`, and
`dist (x (k + 1)) z ≤ dist (x k) z + η k` for every `z ∈ C` and `k`, then `Metric.infDist (x k) C`
converges to a nonnegative real limit. -/
theorem exists_tendsto_infDist_of_dist_le_add {X : Type*} [PseudoMetricSpace X]
    {C : Set X} (hC : C.Nonempty) {x : ℕ → X} {η : ℕ → ℝ} (hη0 : ∀ k, 0 ≤ η k)
    (hη_sum : Summable η) (hle : ∀ z ∈ C, ∀ k : ℕ, dist (x (k + 1)) z ≤ dist (x k) z + η k) :
    ∃ l ≥ 0, Tendsto (fun k ↦ Metric.infDist (x k) C) atTop (𝓝 l) := by
  have hstep : ∀ k : ℕ, Metric.infDist (x (k + 1)) C ≤ Metric.infDist (x k) C + η k := fun k ↦ by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨z, hzC, hxz⟩ :=
      (Metric.infDist_lt_iff hC).mp (lt_add_of_pos_right (Metric.infDist (x k) C) hε)
    have h1 : Metric.infDist (x (k + 1)) C ≤ dist (x (k + 1)) z := Metric.infDist_le_dist_of_mem hzC
    have h2 : dist (x (k + 1)) z ≤ dist (x k) z + η k := hle z hzC k
    linarith
  exact (quasi_fejer_additive (u := fun k ↦ Metric.infDist (x k) C) (b := fun _ ↦ 0) (ε := η)
    (fun _ ↦ Metric.infDist_nonneg) (fun _ ↦ le_rfl) hη0
    (fun k ↦ by simpa only [sub_zero] using hstep k) hη_sum).2.2

end OpialAndCluster

/-! ### Nontrivial Separation Witnesses -/

section Witnesses

/-- On any nontrivial real normed space, the finitely perturbed sequence `x 0 = 0`, `x 1 = v`
(`v ≠ 0`), `x (k + 2) = 0` is quasi-Fejér monotone wrt `{0}` yet not Fejér monotone wrt `{0}`. -/
theorem exists_isQuasiFejerMonotone_not_isFejerMonotone (E : Type*) [NormedAddCommGroup E]
    [Nontrivial E] :
    ∃ x : ℕ → E,
      IsQuasiFejerMonotone ({0} : Set E) x ∧ ¬ Metric.IsFejerMonotone ({0} : Set E) x := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  let x : ℕ → E := fun k ↦ if k = 1 then v else 0
  refine ⟨x, ?_, ?_⟩
  · rintro z (rfl : z = 0)
    refine ⟨fun k ↦ if k = 0 then ‖v‖ ^ 2 else 0, fun k ↦ ?_,
      (summable_nat_add_iff 1).mp (by simp [summable_zero]), fun k ↦ ?_⟩
    · dsimp only; split_ifs <;> positivity
    · rcases k with _ | k'
      · simp [x]
      · simp [x]
  · intro hfejer
    have h0 : v = 0 := by simpa [x] using hfejer 0 (mem_singleton 0) 0
    exact hv h0

/-- On any nontrivial real normed space, `k ↦ (k : ℝ) • v` (`v ≠ 0`) is not quasi-Fejér monotone
with respect to `{0}`. -/
theorem not_isQuasiFejerMonotone_natCast_smul (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] :
    ∃ x : ℕ → E, ¬ IsQuasiFejerMonotone ({0} : Set E) x := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  refine ⟨fun k ↦ (k : ℝ) • v, fun hqf ↦ ?_⟩
  obtain ⟨l, _, hl⟩ := hqf.exists_tendsto_norm_sub (mem_singleton (0 : E))
  have hnorm : (fun k : ℕ ↦ ‖(k : ℝ) • v - 0‖) = fun k : ℕ ↦ (k : ℝ) * ‖v‖ := by
    ext k
    simp [norm_smul]
  rw [hnorm] at hl
  have hdiv : Tendsto (fun k : ℕ ↦ (k : ℝ)) atTop (𝓝 (l / ‖v‖)) := by
    have h0 : ‖v‖ ≠ 0 := (norm_pos_iff.mpr hv).ne'
    simpa [mul_div_cancel_right₀ _ h0] using hl.div_const ‖v‖
  exact not_tendsto_atTop_of_tendsto_nhds hdiv tendsto_natCast_atTop_atTop

end Witnesses

end Optimization
