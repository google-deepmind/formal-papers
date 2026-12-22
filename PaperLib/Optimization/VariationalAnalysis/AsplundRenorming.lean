/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Module.WeakDual

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Data.Finsupp.Encodable
import TauCeti.Analysis.LocallyConvex.WeakDual.Basic

/-!
# Asplund Spaces, Kadec–Asplund Fréchet Renorming, and the Borwein–Preiss Variational Principle

This module develops the three Banach-space geometric and variational pillars underlying
Mordukhovich's Asplund subdifferential calculus:

1. **Asplund spaces (`VariationalAnalysis.IsAsplundSpace`)**: every separable subspace has
   separable strong dual; criteria for finite-dimensional, separable-dual, and real Hilbert spaces.
2. **Weak-$*$ sequential compactness (`exists_subseq_tendsto_weakDual_of_isAsplundSpace`)**:
   norm-bounded sequences in the dual of an Asplund space have weak-$*$ convergent subsequences.
3. **Kadec–Asplund Fréchet renorming**
   (`exists_frechetSmooth_equiv_norm_of_separableSpace_strongDual`): separability of
   `StrongDual ℝ Y` implies separability of `Y` and an equivalent norm `N` that is Fréchet
   differentiable on `Y \ {0}` with `(N ·) ^ 2` Fréchet differentiable everywhere.
4. **Borwein–Preiss smooth variational principle (`exists_borwein_preiss_min`)**: smooth quadratic
   perturbations attaining global minima of lower semicontinuous bounded-below functionals.
5. **Non-vacuity witnesses**: `ℝ` (Asplund and Fréchet renormable) and `ℓ¹(ℕ)` (non-Asplund).

## Main declarations

- `VariationalAnalysis.IsAsplundSpace`, `VariationalAnalysis.isAsplundSpace_def`,
  `VariationalAnalysis.isAsplundSpace_iff`,
  `VariationalAnalysis.isAsplundSpace_of_finiteDimensional`,
  `VariationalAnalysis.isAsplundSpace_of_separableSpace_strongDual`,
  `VariationalAnalysis.isAsplundSpace_of_hilbert`.
- `VariationalAnalysis.exists_subseq_tendsto_weakDual_of_isAsplundSpace`.
- `VariationalAnalysis.separableSpace_of_separableSpace_strongDual`,
  `VariationalAnalysis.exists_frechetSmooth_equiv_norm_of_separableSpace_strongDual`.
- `VariationalAnalysis.exists_borwein_preiss_min`.
- `VariationalAnalysis.isAsplundSpace_real`, `VariationalAnalysis.not_isAsplundSpace_l1`,
  `VariationalAnalysis.exists_nontrivial_frechetSmooth_equiv_norm`.
-/

@[expose] public section

open Filter Set Topology
open scoped Pointwise

namespace VariationalAnalysis

/-! ### Shared Separability and Metric Helpers -/

section Helpers

private lemma abs_apply_le_opNorm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : StrongDual ℝ E) (x : E) : |f x| ≤ ‖f‖ * ‖x‖ :=
  (Real.norm_eq_abs (f x)).symm.le.trans (f.le_opNorm x)

private lemma apply_le_opNorm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : StrongDual ℝ E) (x : E) : f x ≤ ‖f‖ * ‖x‖ :=
  (le_abs_self _).trans (abs_apply_le_opNorm f x)

/-- Any metric space admitting a `(ℕ → Bool)`-indexed `δ`-separated family with `δ > 0` cannot be
separable (Cantor diagonal argument). -/
private lemma not_separableSpace_of_separated_family {α : Type*} [PseudoMetricSpace α]
    {F : (ℕ → Bool) → α} {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ α₁ α₂ : ℕ → Bool, α₁ ≠ α₂ → δ ≤ dist (F α₁) (F α₂)) :
    ¬ TopologicalSpace.SeparableSpace α := by
  intro hS; have : Nonempty α := ⟨F (fun _ ↦ false)⟩
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq α
  choose idx hidx using fun β : ℕ → Bool ↦
    hd.exists_mem_open Metric.isOpen_ball ⟨F β, Metric.mem_ball_self (half_pos hδ)⟩
  have hinj : Function.Injective idx := fun α₁ α₂ heq ↦ by
    by_contra hne
    have h1 : dist (F α₁) (d (idx α₁)) < δ / 2 := by rw [dist_comm]; exact hidx α₁
    have h2 : dist (d (idx α₁)) (F α₂) < δ / 2 := by rw [heq]; exact hidx α₂
    linarith [hsep α₁ α₂ hne, dist_triangle (F α₁) (d (idx α₁)) (F α₂)]
  classical
  let inv : ℕ → (ℕ → Bool) := fun n ↦ if h : ∃ β, idx β = n then h.choose else fun _ ↦ false
  let diag : ℕ → Bool := fun n ↦ Bool.not (inv n n)
  have hdiag : inv (idx diag) = diag := by
    have hex : ∃ β, idx β = idx diag := ⟨diag, rfl⟩
    simp only [inv, hex, ↓reduceDIte]; exact hinj hex.choose_spec
  have hbad : diag (idx diag) = Bool.not (diag (idx diag)) := by
    change Bool.not (inv (idx diag) (idx diag)) = Bool.not (diag (idx diag)); rw [hdiag]
  cases h : diag (idx diag) <;> simp [h] at hbad

/-- The topological closure of the `ℝ`-linear span of a countable sequence in a real normed space
is separable. -/
private lemma separableSpace_topologicalClosure_span_range {X ι : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [Countable ι] (v : ι → X) :
    TopologicalSpace.SeparableSpace ((Submodule.span ℝ (Set.range v)).topologicalClosure) := by
  classical
  let Y : Submodule ℝ X := (Submodule.span ℝ (Set.range v)).topologicalClosure
  let evalQ : (ι →₀ ℚ) → Y := fun c ↦
    ⟨c.sum fun i q ↦ (q : ℝ) • v i, Submodule.le_topologicalClosure _ <| Submodule.sum_mem _
      fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)⟩
  refine TopologicalSpace.SeparableSpace.of_denseRange evalQ (Metric.denseRange_iff.mpr ?_)
  intro ⟨x, hx⟩ ε hε
  obtain ⟨y, hy_span, hy_dist⟩ := Metric.mem_closure_iff.mp hx (ε / 2) (half_pos hε)
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hy_span
  let η : ℝ := (ε / 2) / ((c.support.card : ℝ) + 1)
  have hη : 0 < η := div_pos (half_pos hε) (by positivity)
  have happrox : ∀ i : ι, ∃ q : ℚ, |((q : ℝ) - c i)| * ‖v i‖ < η := fun i ↦ by
    by_cases hvi : ‖v i‖ = 0
    · exact ⟨0, by simp [hvi, hη]⟩
    · have hpos : 0 < ‖v i‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hvi)
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (sub_lt_self (c i) (div_pos hη hpos))
      exact ⟨q, (lt_div_iff₀ hpos).mp (abs_lt.mpr ⟨by linarith, by linarith⟩)⟩
  choose q hq using happrox
  let qf : ι →₀ ℚ := Finsupp.onFinset c.support (fun i ↦ if i ∈ c.support then q i else 0)
    fun i hi ↦ by by_contra h; simp [h] at hi
  refine ⟨qf, (dist_triangle x (c.sum fun i r ↦ r • v i) _).trans_lt ?_⟩
  have hsub : (qf.sum fun i r ↦ (r : ℝ) • v i) - (c.sum fun i r ↦ r • v i) =
      ∑ i ∈ c.support, (((q i : ℝ) - c i) • v i) := by
    rw [Finsupp.sum_of_support_subset _ Finsupp.support_onFinset_subset _ (by simp),
      Finsupp.sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i hi ↦ by
      simp only [Finsupp.onFinset_apply, hi, ↓reduceIte, sub_smul]
  have hdiff : dist (c.sum fun i r ↦ r • v i) (qf.sum fun i r ↦ (r : ℝ) • v i) < ε / 2 := by
    rw [dist_comm, dist_eq_norm, hsub]
    have hnorm : ‖∑ i ∈ c.support, ((q i : ℝ) - c i) • v i‖ ≤
        ∑ i ∈ c.support, |(q i : ℝ) - c i| * ‖v i‖ :=
      (norm_sum_le _ _).trans_eq (by simp [norm_smul, Real.norm_eq_abs])
    have hsum : ∑ i ∈ c.support, |(q i : ℝ) - c i| * ‖v i‖ ≤ (c.support.card : ℝ) * η := by
      simpa using Finset.sum_le_sum fun i (_ : i ∈ c.support) ↦ (hq i).le
    have hlt : (c.support.card : ℝ) * η < ((c.support.card : ℝ) + 1) * η := by nlinarith
    exact (hnorm.trans hsum).trans_lt (hlt.trans_eq (by dsimp [η]; field_simp))
  linarith

end Helpers

/-! ### Asplund Spaces -/

section AsplundSpace

/-- A real normed space `X` is an Asplund space if every separable linear subspace
`Y : Submodule ℝ X` has a separable strong dual `StrongDual ℝ Y`. -/
def IsAsplundSpace (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] : Prop :=
  ∀ (Y : Submodule ℝ X), TopologicalSpace.SeparableSpace Y →
    TopologicalSpace.SeparableSpace (StrongDual ℝ Y)

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Definitional equality for `IsAsplundSpace`. -/
theorem isAsplundSpace_def : IsAsplundSpace X =
    (∀ (Y : Submodule ℝ X), TopologicalSpace.SeparableSpace Y →
      TopologicalSpace.SeparableSpace (StrongDual ℝ Y)) := rfl

/-- Logical characterization of `IsAsplundSpace`. -/
@[simp, grind =]
theorem isAsplundSpace_iff : IsAsplundSpace X ↔
    ∀ (Y : Submodule ℝ X), TopologicalSpace.SeparableSpace Y →
      TopologicalSpace.SeparableSpace (StrongDual ℝ Y) := Iff.rfl

/-- Every finite-dimensional real normed space is an Asplund space. -/
theorem isAsplundSpace_of_finiteDimensional [FiniteDimensional ℝ X] : IsAsplundSpace X :=
  fun Y _ ↦ have := FiniteDimensional.proper ℝ (StrongDual ℝ Y); inferInstance

private lemma separableSpace_strongDual_of_precomp {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace.SeparableSpace (StrongDual ℝ F)] (L : E →L[ℝ] F)
    (hsurj : Function.Surjective (fun f : StrongDual ℝ F ↦ f.comp L)) :
    TopologicalSpace.SeparableSpace (StrongDual ℝ E) :=
  hsurj.denseRange.separableSpace <|
    (LipschitzWith.of_dist_le_mul (K := ⟨‖L‖, norm_nonneg L⟩) fun f g ↦ by
      change dist (f.comp L) (g.comp L) ≤ ‖L‖ * dist f g
      rw [dist_eq_norm, dist_eq_norm, ← ContinuousLinearMap.sub_comp, mul_comm]
      exact ContinuousLinearMap.opNorm_comp_le (f - g) L).continuous

/-- Every real normed space whose strong dual is separable is an Asplund space. -/
theorem isAsplundSpace_of_separableSpace_strongDual
    [TopologicalSpace.SeparableSpace (StrongDual ℝ X)] : IsAsplundSpace X := fun Y _ ↦
  separableSpace_strongDual_of_precomp Y.subtypeL fun g ↦
    let ⟨f, hf, _⟩ := exists_extension_norm_eq Y g; ⟨f, by ext y; exact hf y⟩

/-- Every real Hilbert space is an Asplund space. -/
theorem isAsplundSpace_of_hilbert {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] : IsAsplundSpace H := by
  intro Y _
  let Z : Submodule ℝ H := Y.topologicalClosure
  have : CompleteSpace Z := Y.isClosed_topologicalClosure.completeSpace_coe
  let embL : Y →L[ℝ] Z :=
    { toLinearMap :=
      ⟨⟨fun y ↦ ⟨y.val, Submodule.le_topologicalClosure Y y.property⟩, fun _ _ ↦ rfl⟩,
        fun _ _ ↦ rfl⟩
      cont := Continuous.subtype_mk continuous_subtypeVal _ }
  have hZ_sep : TopologicalSpace.SeparableSpace Z :=
    (Metric.denseRange_iff.mpr fun ⟨z, hz⟩ ε hε ↦ by
      obtain ⟨y, hyY, hy_dist⟩ := Metric.mem_closure_iff.mp hz ε hε
      exact ⟨⟨y, hyY⟩, hy_dist⟩).separableSpace embL.continuous
  let e := (InnerProductSpace.toDual ℝ Z).toHomeomorph
  have : TopologicalSpace.SeparableSpace (StrongDual ℝ Z) :=
    e.surjective.denseRange.separableSpace e.continuous
  exact separableSpace_strongDual_of_precomp embL fun g ↦
    let ⟨G, hG, _⟩ := exists_extension_norm_eq Y g; ⟨G.comp Z.subtypeL, by ext y; exact hG y⟩

end AsplundSpace

/-! ### Pillar 1: Weak-$*$ Sequential Compactness in Asplund Duals -/

section WeakStarSeqCompact

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private def takeRev (α : ℕ → Bool) : ℕ → List Bool
  | 0 => []
  | k + 1 => α k :: takeRev α k

private def HasCantorSplit (ξ : ℕ → StrongDual ℝ X) (δ : ℝ) (M₀ : Set ℕ) : Prop :=
  ∀ M ⊆ M₀, M.Infinite → ∃ y ∈ Metric.closedBall (0 : X) 1, ∃ r : ℝ,
    ∃ M₁ ⊆ M, ∃ M₂ ⊆ M, M₁.Infinite ∧ M₂.Infinite ∧
      (∀ i ∈ M₁, ξ i y ≤ r) ∧ (∀ j ∈ M₂, r + δ ≤ ξ j y)

private lemma exists_nat_osc_le_of_not_split {ξ : ℕ → StrongDual ℝ X}
    (hξ : ∀ n, ‖ξ n‖ ≤ 1) {δ : ℝ} (hδ : 0 < δ) {M : Set ℕ} (hM : M.Infinite)
    (hno : ∀ y ∈ Metric.closedBall (0 : X) 1, ∀ r : ℝ,
      ¬ ∃ M₁ ⊆ M, ∃ M₂ ⊆ M, M₁.Infinite ∧ M₂.Infinite ∧
          (∀ i ∈ M₁, ξ i y ≤ r) ∧ (∀ j ∈ M₂, r + δ ≤ ξ j y))
    {y : X} (hy : y ∈ Metric.closedBall (0 : X) 1) :
    ∃ N : ℕ, ∀ i ∈ M, ∀ j ∈ M, N ≤ i → N ≤ j → |ξ i y - ξ j y| ≤ 2 * δ := by
  have hbd : ∀ i : ℕ, -1 ≤ ξ i y ∧ ξ i y ≤ 1 := fun i ↦
    abs_le.mp <| (abs_apply_le_opNorm (ξ i) y).trans
      ((mul_le_mul (hξ i) (by simpa using hy) (norm_nonneg _) zero_le_one).trans_eq (mul_one 1))
  let S : Set ℝ := {r : ℝ | {i ∈ M | ξ i y ≤ r}.Infinite}
  have hS_ne : S.Nonempty := ⟨1, by
    simpa [S, Set.sep_eq_self_iff_mem_true.mpr fun i _ ↦ (hbd i).2] using hM⟩
  have hS_bdd : BddBelow S := ⟨-1, fun r hr ↦ by
    by_contra hlt; push Not at hlt
    have he : {i ∈ M | ξ i y ≤ r} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun i hi ↦ by linarith [(hbd i).1, hi.2]
    exact hr (he ▸ Set.finite_empty)⟩
  let c : ℝ := sInf S
  have hlow_fin : {i ∈ M | ξ i y ≤ c - δ / 2}.Finite := by
    by_contra hinf; linarith [csInf_le hS_bdd hinf]
  have hmid_inf : {i ∈ M | ξ i y ≤ c + δ / 2}.Infinite := by
    obtain ⟨r', hr'S, hr'lt⟩ := exists_lt_of_csInf_lt hS_ne (by linarith : c < c + δ / 2)
    have hr'S' : {i ∈ M | ξ i y ≤ r'}.Infinite := hr'S
    exact hr'S'.mono (show {i ∈ M | ξ i y ≤ r'} ⊆ {i ∈ M | ξ i y ≤ c + δ / 2} from
      fun i hi ↦ ⟨hi.1, hi.2.trans hr'lt.le⟩)
  have hhi_fin : {j ∈ M | c + δ / 2 + δ ≤ ξ j y}.Finite := by
    by_contra hinf; exact hno y hy (c + δ / 2)
      ⟨{i ∈ M | ξ i y ≤ c + δ / 2}, fun _ h ↦ h.1, {j ∈ M | c + δ / 2 + δ ≤ ξ j y},
        fun _ h ↦ h.1, hmid_inf, hinf, fun _ h ↦ h.2, fun _ h ↦ h.2⟩
  obtain ⟨N, hN⟩ := (hlow_fin.union hhi_fin).bddAbove
  refine ⟨N + 1, fun i hiM j hjM hiN hjN ↦ ?_⟩
  have hbounds : ∀ k ∈ M, N + 1 ≤ k → c - δ / 2 < ξ k y ∧ ξ k y < c + δ / 2 + δ := fun k hkM hkN ↦
    ⟨by by_contra hle; push Not at hle; have := hN (Or.inl ⟨hkM, hle⟩); omega,
     by by_contra hle; push Not at hle; have := hN (Or.inr ⟨hkM, hle⟩); omega⟩
  obtain ⟨hi1, hi2⟩ := hbounds i hiM hiN; obtain ⟨hj1, hj2⟩ := hbounds j hjM hjN
  rw [abs_le]; constructor <;> linarith

private lemma exists_subseq_of_not_hasCantorSplit {ξ : ℕ → StrongDual ℝ X}
    (hξ : ∀ n, ‖ξ n‖ ≤ 1)
    (hno : ∀ δ > 0, ∀ M₀ : Set ℕ, M₀.Infinite → ¬ HasCantorSplit ξ δ M₀) :
    ∃ (φ : ℕ → ℕ) (xStar : StrongDual ℝ X), StrictMono φ ∧
      Tendsto (fun n ↦ WeakDual.toStrongDual.symm (ξ (φ n))) atTop
        (𝓝 (WeakDual.toStrongDual.symm xStar)) := by
  have hstep : ∀ (k : ℕ) (M₀ : Set ℕ), M₀.Infinite →
      ∃ M ⊆ M₀, M.Infinite ∧ ∀ y ∈ Metric.closedBall (0 : X) 1, ∀ r : ℝ,
        ¬ ∃ M₁ ⊆ M, ∃ M₂ ⊆ M, M₁.Infinite ∧ M₂.Infinite ∧
            (∀ i ∈ M₁, ξ i y ≤ r) ∧ (∀ j ∈ M₂, r + (1 / ((k : ℝ) + 1)) ≤ ξ j y) := fun k M₀ hM₀ ↦ by
    have hsplit := hno (1 / ((k : ℝ) + 1)) (by positivity) M₀ hM₀
    unfold HasCantorSplit at hsplit; push Not at hsplit
    obtain ⟨M, hMM₀, hMinf, hM⟩ := hsplit
    refine ⟨M, hMM₀, hMinf, fun y hy r ⟨M₁, hM₁, M₂, hM₂, h1inf, h2inf, h1, h2⟩ ↦ ?_⟩
    obtain ⟨j, hjM₂, hjlt⟩ := hM y hy r M₁ hM₁ M₂ hM₂ h1inf h2inf h1; linarith [h2 j hjM₂]
  let Mseq : ℕ → { s : Set ℕ // s.Infinite } := Nat.rec ⟨Set.univ, Set.infinite_univ⟩
    fun k s ↦ ⟨(hstep k s.val s.property).choose, (hstep k s.val s.property).choose_spec.2.1⟩
  have hManti : ∀ {a b}, a ≤ b → (Mseq b).val ⊆ (Mseq a).val := by
    intro a b hab; induction hab with
    | refl => exact Subset.rfl
    | step _ ih => exact (hstep _ (Mseq _).val (Mseq _).property).choose_spec.1.trans ih
  let φ : ℕ → ℕ := Nat.rec (Mseq 0).property.nonempty.some fun k prev ↦
    ((Mseq (k + 1)).property.exists_gt prev).choose
  have hφ_mem : ∀ k, φ k ∈ (Mseq k).val := fun k ↦ by
    cases k with
    | zero => exact (Mseq 0).property.nonempty.some_mem
    | succ k => exact ((Mseq (k + 1)).property.exists_gt (φ k)).choose_spec.1
  have hφ_strict : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦
    ((Mseq (k + 1)).property.exists_gt (φ k)).choose_spec.2
  have hcauchy_ball : ∀ y ∈ Metric.closedBall (0 : X) 1,
      CauchySeq (fun n ↦ ξ (φ n) y) := fun y hy ↦ by
    rw [Metric.cauchySeq_iff]; intro ε hε; obtain ⟨k, hk⟩ := exists_nat_gt (2 / ε)
    have h2δ : 2 * (1 / ((k : ℝ) + 1)) < ε := by
      rw [mul_one_div, div_lt_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
      linarith [(div_lt_iff₀ hε).mp (by linarith : 2 / ε < (k : ℝ) + 1)]
    obtain ⟨N, hN⟩ := exists_nat_osc_le_of_not_split hξ (by positivity) (Mseq (k + 1)).property
      (hstep k (Mseq k).val (Mseq k).property).choose_spec.2.2 hy
    refine ⟨max (k + 1) N, fun m hm n hn ↦ lt_of_le_of_lt ?_ h2δ⟩
    simpa [Real.dist_eq] using hN (φ m) (hManti (le_of_max_le_left hm) (hφ_mem m)) (φ n)
      (hManti (le_of_max_le_left hn) (hφ_mem n))
      ((le_of_max_le_right hm).trans (hφ_strict.id_le m))
      ((le_of_max_le_right hn).trans (hφ_strict.id_le n))
  have hcauchy : ∀ y : X, CauchySeq (fun n ↦ ξ (φ n) y) := fun y ↦ by
    by_cases hy : y = 0
    · simp only [hy, map_zero]; exact cauchySeq_const 0
    · have hpos : 0 < ‖y‖ := norm_pos_iff.mpr hy
      convert (uniformContinuous_const_smul ‖y‖).comp_cauchySeq
        (hcauchy_ball (‖y‖⁻¹ • y) (by simp [norm_smul, inv_mul_cancel₀ hpos.ne'])) using 1
      ext n; simp [map_smul, smul_eq_mul, mul_inv_cancel_left₀ hpos.ne']
  choose L hL using fun y : X ↦ cauchySeq_tendsto_of_complete (hcauchy y)
  let xStar : StrongDual ℝ X := LinearMap.mkContinuous
    { toFun := L
      map_add' := fun x y ↦
        tendsto_nhds_unique (hL (x + y)) (by simpa [map_add] using (hL x).add (hL y))
      map_smul' := fun c x ↦
        tendsto_nhds_unique (hL (c • x)) (by simpa [map_smul] using (hL x).const_mul c) } 1
    fun x ↦ le_of_tendsto (hL x).norm (Eventually.of_forall fun n ↦
      (ξ (φ n)).le_opNorm x |>.trans (mul_le_mul_of_nonneg_right (hξ (φ n)) (norm_nonneg x)))
  exact ⟨φ, xStar, hφ_strict, WeakDual.tendsto_iff_forall_eval_tendsto.mpr hL⟩

/-- Weak-$*$ sequential compactness of norm-bounded sequences in the dual of an Asplund space. -/
theorem exists_subseq_tendsto_weakDual_of_isAsplundSpace
    (hX : IsAsplundSpace X) {ξ : ℕ → StrongDual ℝ X}
    (hξ : ∃ M : ℝ, ∀ n, ‖ξ n‖ ≤ M) :
    ∃ (φ : ℕ → ℕ) (xStar : StrongDual ℝ X), StrictMono φ ∧
      Tendsto (fun n ↦ WeakDual.toStrongDual.symm (ξ (φ n))) atTop
        (𝓝 (WeakDual.toStrongDual.symm xStar)) := by
  obtain ⟨M, hM⟩ := hξ
  by_cases hMpos : M ≤ 0
  · refine ⟨id, 0, strictMono_id, WeakDual.tendsto_iff_forall_eval_tendsto.mpr fun y ↦ ?_⟩
    simp [fun n ↦ norm_le_zero_iff.mp ((hM n).trans hMpos)]
  push Not at hMpos
  let η : ℕ → StrongDual ℝ X := fun n ↦ M⁻¹ • ξ n
  have hη : ∀ n, ‖η n‖ ≤ 1 := fun n ↦ by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hMpos.le)]
    exact (inv_mul_le_iff₀ hMpos).mpr (by simpa using hM n)
  suffices hunit : ∃ (φ : ℕ → ℕ) (xStar : StrongDual ℝ X), StrictMono φ ∧
      Tendsto (fun n ↦ WeakDual.toStrongDual.symm (η (φ n))) atTop
        (𝓝 (WeakDual.toStrongDual.symm xStar)) by
    obtain ⟨φ, xStar, hφ, htend⟩ := hunit
    refine ⟨φ, M • xStar, hφ, WeakDual.tendsto_iff_forall_eval_tendsto.mpr fun y ↦ ?_⟩
    have h1 := ((WeakDual.tendsto_iff_forall_eval_tendsto.mp htend) y).const_mul M
    have h2 : (fun n ↦ M * (η (φ n)) y) = fun n ↦ (ξ (φ n)) y := funext fun n ↦ by
      change M * (M⁻¹ * (ξ (φ n)) y) = _; rw [mul_inv_cancel_left₀ hMpos.ne']
    have h3 : M * xStar y = (M • xStar) y := rfl
    change Tendsto (fun n ↦ (ξ (φ n)) y) atTop (𝓝 ((M • xStar) y))
    rw [← h2, ← h3]; exact h1
  by_contra hnone
  have hex : ∃ δ > 0, ∃ M₀ : Set ℕ, M₀.Infinite ∧ HasCantorSplit η δ M₀ := by
    by_contra hno; push Not at hno; exact hnone (exists_subseq_of_not_hasCantorSplit hη hno)
  obtain ⟨δ, hδ, M₀, hM₀_inf, hsplit⟩ := hex
  let Node := { s : Set ℕ // s.Infinite ∧ s ⊆ M₀ }
  let splitData : Node →
      Σ' (y : X) (r : ℝ) (M₁ M₂ : Node),
        (∀ i ∈ M₁.val, η i y ≤ r) ∧ (∀ j ∈ M₂.val, r + δ ≤ η j y) := fun s ↦ by
    have h := hsplit s.val s.property.2 s.property.1
    let hr := h.choose_spec.2.choose_spec; let hM₁ := hr.choose_spec; let hM₂ := hM₁.2.choose_spec
    exact ⟨h.choose, h.choose_spec.2.choose,
      ⟨hr.choose, hM₂.2.1, hM₁.1.trans s.property.2⟩, ⟨hM₁.2.choose, hM₂.2.2.1,
        hM₂.1.trans s.property.2⟩,
      hM₂.2.2.2.1, hM₂.2.2.2.2⟩
  let tree : List Bool → Node := List.rec ⟨M₀, hM₀_inf, Subset.rfl⟩ fun b _ prev ↦
    match b with | false => (splitData prev).2.2.1 | true => (splitData prev).2.2.2.1
  have htree_sub : ∀ (b : Bool) (σ : List Bool), (tree (b :: σ)).val ⊆ (tree σ).val := fun b σ ↦ by
    have h := hsplit (tree σ).val (tree σ).property.2 (tree σ).property.1
    cases b <;> [exact h.choose_spec.2.choose_spec.choose_spec.1;
      exact h.choose_spec.2.choose_spec.choose_spec.2.choose_spec.1]
  let yNode : List Bool → X := fun σ ↦ (splitData (tree σ)).1
  let rNode : List Bool → ℝ := fun σ ↦ (splitData (tree σ)).2.1
  have hyNode_norm : ∀ σ : List Bool, ‖yNode σ‖ ≤ 1 := fun σ ↦ by
    simpa [yNode,
      splitData] using (hsplit (tree σ).val (tree σ).property.2 (tree σ).property.1).choose_spec.1
  let Y : Submodule ℝ X := (Submodule.span ℝ (Set.range yNode)).topologicalClosure
  have hY_dual_sep := hX Y (separableSpace_topologicalClosure_span_range yNode)
  let restrict : ℕ → WeakDual ℝ Y := fun i ↦ WeakDual.toStrongDual.symm ((η i).comp Y.subtypeL)
  have hrestrict_ball : ∀ i : ℕ, restrict i ∈ WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 1 :=
    fun i ↦ by
      simp only [Set.mem_preimage, mem_closedBall_zero_iff, restrict, LinearEquiv.apply_symm_apply]
      exact (ContinuousLinearMap.opNorm_comp_le (η i) Y.subtypeL).trans
        ((mul_le_mul (hη i) Y.norm_subtypeL_le (ContinuousLinearMap.opNorm_nonneg _)
          zero_le_one).trans_eq (mul_one 1))
  have hbranch : ∀ α : ℕ → Bool,
      ∃ f : WeakDual ℝ Y, ∀ k : ℕ, f ∈ closure (restrict '' (tree (takeRev α k)).val) := fun α ↦ by
    let K : ℕ → Set (WeakDual ℝ Y) := fun k ↦ closure (restrict '' (tree (takeRev α k)).val)
    have hK0 : IsCompact (K 0) := (WeakDual.isCompact_closedBall (𝕜 := ℝ) (E := Y) 0 1
      ).of_isClosed_subset isClosed_closure (closure_minimal
        (Set.image_subset_iff.mpr fun i _ ↦ hrestrict_ball i)
        (WeakDual.isCompact_closedBall (𝕜 := ℝ) (E := Y) 0 1).isClosed)
    obtain ⟨f, hf⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed K
      (fun k ↦ closure_mono (Set.image_mono (htree_sub (α k) (takeRev α k))))
      (fun k ↦ ((tree (takeRev α k)).property.1.nonempty.image restrict).closure) hK0
      (fun _ ↦ isClosed_closure)
    exact ⟨f, Set.mem_iInter.mp hf⟩
  choose fBranch hfBranch using hbranch
  let F : (ℕ → Bool) → StrongDual ℝ Y := fun α ↦ WeakDual.toStrongDual (fBranch α)
  refine not_separableSpace_of_separated_family hδ (F := F) (fun α β hne ↦ ?_) hY_dual_sep
  have hex_diff : ∃ k : ℕ, α k ≠ β k := by by_contra h; push Not at h; exact hne (funext h)
  classical
  let k := Nat.find hex_diff
  have hk_ne : α k ≠ β k := Nat.find_spec hex_diff
  have hprefix : takeRev α k = takeRev β k := by
    have haux : ∀ m, (∀ j < m, α j = β j) → takeRev α m = takeRev β m := fun m ↦ by
      induction m with | zero => intro _; rfl | succ m ih =>
        intro hm; simp only [takeRev]
        rw [hm m (Nat.lt_succ_self m), ih fun j hj ↦ hm j (Nat.lt_succ_of_lt hj)]
    exact haux k fun j hj ↦ by by_contra h; exact Nat.find_min hex_diff hj h
  let σ : List Bool := takeRev α k
  let y₀ : Y := ⟨yNode σ, Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨σ, rfl⟩)⟩
  have hev : Continuous (fun f : WeakDual ℝ Y ↦ f y₀) :=
    WeakDual.continuous_eval (𝕜 := ℝ) continuous_id y₀
  have hbf : ∀ γ, takeRev γ (k + 1) = false :: σ → (F γ) y₀ ≤ rNode σ := fun γ hγ ↦
    closure_minimal (by rintro _ ⟨i, hi, rfl⟩; exact (splitData (tree σ)).2.2.2.2.1 i hi)
      (isClosed_le hev continuous_const) (hγ ▸ hfBranch γ (k + 1))
  have hbt : ∀ γ, takeRev γ (k + 1) = true :: σ → rNode σ + δ ≤ (F γ) y₀ := fun γ hγ ↦
    closure_minimal (by rintro _ ⟨j, hj, rfl⟩; exact (splitData (tree σ)).2.2.2.2.2 j hj)
      (isClosed_le continuous_const hev) (hγ ▸ hfBranch γ (k + 1))
  have hgap : δ ≤ |(F α) y₀ - (F β) y₀| := by
    cases hα : α k <;> cases hβ : β k
    · exact (hk_ne (hα.trans hβ.symm)).elim
    · have := hbf α (by simp [takeRev, σ, hα]); have := hbt β (by simp [takeRev, σ, ← hprefix, hβ])
      rw [abs_sub_comm]; exact (le_abs_self _).trans' (by linarith)
    · have := hbt α (by simp [takeRev, σ, hα]); have := hbf β (by simp [takeRev, σ, ← hprefix, hβ])
      exact (le_abs_self _).trans' (by linarith)
    · exact (hk_ne (hα.trans hβ.symm)).elim
  exact hgap.trans <| (abs_apply_le_opNorm (F α - F β) y₀).trans <|
    (mul_le_mul_of_nonneg_left (hyNode_norm σ) (norm_nonneg _)).trans_eq
      (by rw [mul_one, dist_eq_norm])

end WeakStarSeqCompact

/-! ### Pillar 2: Kadec–Asplund Fréchet-Smooth Renorming -/

section KadecAsplundRenorming

/-- If the strong dual `StrongDual ℝ Y` of a real normed space `Y` is separable, then `Y` itself is
separable. -/
theorem separableSpace_of_separableSpace_strongDual
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [TopologicalSpace.SeparableSpace (StrongDual ℝ Y)] :
    TopologicalSpace.SeparableSpace Y := by
  obtain ⟨D, hD⟩ := TopologicalSpace.exists_dense_seq (StrongDual ℝ Y)
  have hpick : ∀ n : ℕ, ∃ x : Y, ‖x‖ ≤ 1 ∧ (1 / 2 : ℝ) * ‖D n‖ ≤ (D n) x := fun n ↦ by
    by_cases h0 : D n = 0
    · exact ⟨0, by simp [h0]⟩
    · have hpos : 0 < ‖D n‖ := norm_pos_iff.mpr h0
      have hnot : ¬ ∀ w : Y, ‖(D n) w‖ ≤ ((1 / 2 : ℝ) * ‖D n‖) * ‖w‖ := fun hall ↦ by
        linarith [ContinuousLinearMap.opNorm_le_bound (D n) (by positivity) hall]
      push Not at hnot; obtain ⟨w, hw⟩ := hnot
      have hw0 : ‖w‖ ≠ 0 := fun h ↦ by simp [norm_eq_zero.mp h] at hw
      have hwpos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw0)
      let s : ℝ := if 0 ≤ (D n) w then 1 else -1
      have hs_abs : |s| = 1 := by dsimp [s]; split_ifs <;> norm_num
      have hsw : s * (D n) w = |(D n) w| := by
        dsimp [s]; split_ifs with h <;> [rw [one_mul, abs_of_nonneg h];
          rw [neg_one_mul, abs_of_neg (lt_of_not_ge h)]]
      refine ⟨(s * ‖w‖⁻¹) • w, ?_, ?_⟩
      · rw [norm_smul, Real.norm_eq_abs, abs_mul, hs_abs, one_mul,
          abs_of_nonneg (inv_nonneg.mpr hwpos.le), inv_mul_cancel₀ hw0]
      · rw [map_smul, smul_eq_mul, mul_comm s, mul_assoc, hsw, ← div_eq_inv_mul, le_div_iff₀ hwpos]
        exact (le_of_lt hw).trans_eq (by rw [Real.norm_eq_abs])
  choose x hx_norm hx_eval using hpick
  let Z : Submodule ℝ Y := (Submodule.span ℝ (Set.range x)).topologicalClosure
  have : TopologicalSpace.SeparableSpace Z := separableSpace_topologicalClosure_span_range x
  have hZ_top : ∀ y : Y, y ∈ Z := fun y ↦ by
    by_contra hyZ
    obtain ⟨f, u, hfu, hfy⟩ := geometric_hahn_banach_closed_point Z.convex
      (Submodule.isClosed_topologicalClosure _) hyZ
    have hu_pos : 0 < u := by simpa using hfu 0 Z.zero_mem
    have hf_zero : ∀ z ∈ Z, f z = 0 := fun z hz ↦ by
      by_contra hfz
      have hlt := hfu ((u / f z) • z) (Z.smul_mem (u / f z) hz)
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hfz] at hlt; exact lt_irrefl u hlt
    have hf_pos : 0 < ‖f‖ := norm_pos_iff.mpr fun hf0 ↦ by simp [hf0] at hfy; linarith
    let g : StrongDual ℝ Y := ‖f‖⁻¹ • f
    have hg_norm : ‖g‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hf_pos.le), inv_mul_cancel₀ hf_pos.ne']
    obtain ⟨n, hn⟩ := hD.exists_mem_open Metric.isOpen_ball
      ⟨g, Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 4)⟩
    have hdist : ‖D n - g‖ < 1 / 4 := by simpa [Metric.mem_ball, dist_eq_norm] using hn
    have hDn_norm : 3 / 4 < ‖D n‖ := by
      have := norm_sub_le (D n) (D n - g); simp only [sub_sub_cancel] at this; linarith
    have h1 : (D n) (x n) = (D n - g) (x n) := by
      simp [g, hf_zero (x n) (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨n, rfl⟩))]
    have h2 := (apply_le_opNorm (D n - g) (x n)).trans
      (mul_le_mul_of_nonneg_left (hx_norm n) (ContinuousLinearMap.opNorm_nonneg _))
    linarith [hx_eval n]
  exact (Function.Surjective.denseRange (f := (Subtype.val : Z → Y)) fun y ↦ ⟨⟨y, hZ_top y⟩, rfl⟩
    ).separableSpace continuous_subtypeVal

section KadecHelpers

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private lemma exists_infDist_eq_dist_of_finiteDimensional (F : Submodule ℝ Y)
    [FiniteDimensional ℝ F] (f : Y) : ∃ u ∈ F, Metric.infDist f (F : Set Y) = dist f u := by
  have : ProperSpace F := FiniteDimensional.proper ℝ F
  let K : Set Y := Subtype.val '' Metric.closedBall (0 : F) (2 * ‖f‖)
  have h0K : (0 : Y) ∈ K := ⟨0, Metric.mem_closedBall_self (by positivity), rfl⟩
  obtain ⟨u, ⟨⟨uF, _, rfl⟩, hu_eq⟩⟩ := ((isCompact_closedBall (0 : F) (2 * ‖f‖)).image
    continuous_subtypeVal).exists_infDist_eq_dist ⟨0, h0K⟩ f
  refine ⟨uF.val, uF.property, le_antisymm (Metric.infDist_le_dist_of_mem uF.property) ?_⟩
  rw [← hu_eq]; refine (Metric.le_infDist ⟨0, F.zero_mem⟩).mpr fun v hv ↦ ?_
  by_cases hvn : ‖v‖ ≤ 2 * ‖f‖
  · exact Metric.infDist_le_dist_of_mem ⟨⟨v, hv⟩, by simpa using hvn, rfl⟩
  · push Not at hvn
    have h0 : Metric.infDist f K ≤ ‖f‖ := by
      simpa [dist_zero_right] using Metric.infDist_le_dist_of_mem (x := f) h0K
    rw [dist_eq_norm, norm_sub_rev]; linarith [norm_sub_norm_le v f]

private lemma infDist_submodule_add_le (F : Submodule ℝ Y) [FiniteDimensional ℝ F] (f h : Y) :
    Metric.infDist (f + h) (F : Set Y) ≤
      Metric.infDist f (F : Set Y) + Metric.infDist h (F : Set Y) := by
  obtain ⟨u, huF, hu⟩ := exists_infDist_eq_dist_of_finiteDimensional F f
  obtain ⟨v, hvF, hv⟩ := exists_infDist_eq_dist_of_finiteDimensional F h
  refine (Metric.infDist_le_dist_of_mem (F.add_mem huF hvF)).trans ?_
  rw [hu, hv, dist_eq_norm, dist_eq_norm, dist_eq_norm,
    show f + h - (u + v) = (f - u) + (h - v) by abel]; exact norm_add_le _ _

private lemma infDist_submodule_smul (F : Submodule ℝ Y) [FiniteDimensional ℝ F] (c : ℝ) (f : Y) :
    Metric.infDist (c • f) (F : Set Y) = |c| * Metric.infDist f (F : Set Y) := by
  by_cases hc : c = 0
  · simp [hc, Metric.infDist_zero_of_mem F.zero_mem]
  · refine le_antisymm ?_ ?_
    · obtain ⟨u, huF, hu⟩ := exists_infDist_eq_dist_of_finiteDimensional F f
      exact (Metric.infDist_le_dist_of_mem (F.smul_mem c huF)).trans (by
        rw [hu, dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs])
    · obtain ⟨w, hwF, hw⟩ := exists_infDist_eq_dist_of_finiteDimensional F (c • f)
      exact (mul_le_mul_of_nonneg_left (Metric.infDist_le_dist_of_mem (F.smul_mem c⁻¹ hwF))
        (abs_nonneg c)).trans (by rw [hw, dist_eq_norm, dist_eq_norm, ← Real.norm_eq_abs,
          ← norm_smul, smul_sub, smul_smul, mul_inv_cancel₀ hc, one_smul])

private lemma isClosed_weakDual_infDist_le (F : Submodule ℝ (StrongDual ℝ Y))
    [FiniteDimensional ℝ F] (r : ℝ) :
    IsClosed {f : WeakDual ℝ Y | Metric.infDist (WeakDual.toStrongDual f) (F : Set _) ≤ r} := by
  let FW : Submodule ℝ (WeakDual ℝ Y) := F.comap WeakDual.toStrongDual.toLinearMap
  have : FiniteDimensional ℝ FW := FiniteDimensional.of_injective
    (WeakDual.toStrongDual.toLinearMap.domRestrict FW |>.codRestrict F fun x ↦ x.property)
    fun _ _ h ↦ Subtype.ext (WeakDual.toStrongDual.injective (congrArg Subtype.val h))
  have heq : {f : WeakDual ℝ Y | Metric.infDist (WeakDual.toStrongDual f) (F : Set _) ≤ r} =
      (FW : Set (WeakDual ℝ Y)) +
        (WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ Y) r) := by
    ext f; simp only [Set.mem_ofPred_eq, Set.mem_add, SetLike.mem_coe, Set.mem_preimage,
      mem_closedBall_zero_iff]
    refine ⟨fun hle ↦ ?_, fun ⟨u, huF, w, hw, hEq⟩ ↦ ?_⟩
    · obtain ⟨u, huF, hu⟩ :=
        exists_infDist_eq_dist_of_finiteDimensional F (WeakDual.toStrongDual f)
      refine ⟨WeakDual.toStrongDual.symm u, by simpa [FW] using huF,
        f - WeakDual.toStrongDual.symm u, ?_, add_sub_cancel _ _⟩
      rw [map_sub, LinearEquiv.apply_symm_apply, ← dist_eq_norm, ← hu]; exact hle
    · subst hEq; rw [map_add]
      exact (Metric.infDist_le_dist_of_mem (x := WeakDual.toStrongDual u + WeakDual.toStrongDual w)
        (show WeakDual.toStrongDual u ∈ F from huF)).trans
        (by rw [dist_eq_norm, add_sub_cancel_left]; exact hw)
  rw [heq]
  exact (Submodule.isClosed_of_finiteDimensional FW).add_right_of_isCompact
    (WeakDual.isCompact_closedBall 0 r)

private lemma lowerSemicontinuous_mul_sq_of_isClosed_le {α : Type*} [TopologicalSpace α]
    {f : α → ℝ} (hf_nn : ∀ x, 0 ≤ f x) (hf_cl : ∀ r : ℝ, IsClosed {x | f x ≤ r})
    {c : ℝ} (hc : 0 < c) : LowerSemicontinuous (fun x ↦ c * (f x) ^ 2) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]; intro r
  by_cases hr : r < 0
  · convert isClosed_empty; exact Set.eq_empty_iff_forall_notMem.mpr fun x h ↦
      (hr.trans_le (mul_nonneg hc.le (sq_nonneg _))).not_ge h
  push Not at hr
  convert hf_cl (Real.sqrt (r / c)) using 1; ext x
  simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_ofPred_eq]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← Real.sqrt_sq (hf_nn x)]
    exact Real.sqrt_le_sqrt ((le_div_iff₀ hc).mpr (by linarith))
  · have hsq : (f x) ^ 2 ≤ r / c :=
      (pow_le_pow_left₀ (hf_nn x) h 2).trans (Real.sq_sqrt (div_nonneg hr hc.le)).le
    linarith [(le_div_iff₀ hc).mp hsq]

private lemma lowerSemicontinuous_sum_range {α : Type*} [TopologicalSpace α]
    {g : ℕ → α → ℝ} (hg : ∀ i, LowerSemicontinuous (g i)) (K : ℕ) :
    LowerSemicontinuous (fun x ↦ ∑ i ∈ Finset.range K, g i x) := by
  induction K with
  | zero => simpa using lowerSemicontinuous_const
  | succ k ih => simpa [Finset.sum_range_succ] using ih.add (hg k)

private noncomputable def kadecW (k : ℕ) : ℝ := (1 / 2 : ℝ) ^ (k + 1)

private lemma kadecW_pos (k : ℕ) : 0 < kadecW k := by unfold kadecW; positivity

private lemma kadecW_eq : kadecW = fun k ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k := by
  ext k; simp [kadecW, pow_succ']

private lemma summable_kadecW : Summable kadecW := kadecW_eq ▸ summable_geometric_two.mul_left _

private lemma tsum_kadecW : ∑' k, kadecW k = 1 := by
  rw [kadecW_eq, tsum_mul_left, tsum_geometric_two]; norm_num

private lemma kadec_eval_le {x : ℕ → Y} (hx : ∀ m, ‖x m‖ ≤ 1) (f : StrongDual ℝ Y) (m : ℕ) :
    kadecW m * (f (x m)) ^ 2 ≤ kadecW m * ‖f‖ ^ 2 := by
  have h1 : |f (x m)| ≤ ‖f‖ := (abs_apply_le_opNorm f (x m)).trans
    (by simpa using mul_le_mul_of_nonneg_left (hx m) (norm_nonneg f))
  rw [← sq_abs (f (x m))]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) h1 2) (kadecW_pos m).le

private lemma kadec_dist_le (F : ℕ → Submodule ℝ (StrongDual ℝ Y)) (f : StrongDual ℝ Y) (n : ℕ) :
    kadecW n * (Metric.infDist f (F n : Set _)) ^ 2 ≤ kadecW n * ‖f‖ ^ 2 :=
  mul_le_mul_of_nonneg_left (pow_le_pow_left₀ Metric.infDist_nonneg (by
    simpa [dist_zero_right] using Metric.infDist_le_dist_of_mem (x := f) (F n).zero_mem) 2)
    (kadecW_pos n).le

private lemma summable_kadec_eval {x : ℕ → Y} (hx : ∀ m, ‖x m‖ ≤ 1) (f : StrongDual ℝ Y) :
    Summable fun m ↦ kadecW m * (f (x m)) ^ 2 :=
  Summable.of_nonneg_of_le (fun m ↦ mul_nonneg (kadecW_pos m).le (sq_nonneg _))
    (kadec_eval_le hx f) (summable_kadecW.mul_right _)

private lemma summable_kadec_dist (F : ℕ → Submodule ℝ (StrongDual ℝ Y)) (f : StrongDual ℝ Y) :
    Summable fun n ↦ kadecW n * (Metric.infDist f (F n : Set _)) ^ 2 :=
  Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (kadecW_pos n).le (sq_nonneg _))
    (kadec_dist_le F f) (summable_kadecW.mul_right _)

private lemma sq_convex_comb_le {a b u v : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (a * u + b * v) ^ 2 ≤ a * u ^ 2 + b * v ^ 2 := by
  have : a * u ^ 2 + b * v ^ 2 - (a * u + b * v) ^ 2 = a * b * (u - v) ^ 2 := by
    rw [show a * u ^ 2 + b * v ^ 2 = (a + b) * (a * u ^ 2 + b * v ^ 2) by rw [hab, one_mul]]; ring
  nlinarith [mul_nonneg ha hb, sq_nonneg (u - v)]

private lemma tsum_kadecW_sq_convex {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1)
    {a b c : ℕ → ℝ} (hc : ∀ k, (c k) ^ 2 ≤ (s * a k + t * b k) ^ 2)
    (hsa : Summable fun k ↦ kadecW k * (a k) ^ 2) (hsb : Summable fun k ↦ kadecW k * (b k) ^ 2)
    (hsc : Summable fun k ↦ kadecW k * (c k) ^ 2) :
    (∑' k, kadecW k * (c k) ^ 2) ≤
      s * (∑' k, kadecW k * (a k) ^ 2) + t * (∑' k, kadecW k * (b k) ^ 2) := by
  rw [← tsum_mul_left, ← tsum_mul_left, ← (hsa.mul_left s).tsum_add (hsb.mul_left t)]
  refine hsc.tsum_le_tsum (fun k ↦ ?_) ((hsa.mul_left s).add (hsb.mul_left t))
  have h1 := (hc k).trans (sq_convex_comb_le hs ht hst); nlinarith [kadecW_pos k]

private lemma tsum_kadecW_sq_para {a b c : ℕ → ℝ}
    (hpt : ∀ i, (a i - b i) ^ 2 ≤ 2 * (a i) ^ 2 + 2 * (b i) ^ 2 - (c i) ^ 2)
    (hsa : Summable fun i ↦ kadecW i * (a i) ^ 2) (hsb : Summable fun i ↦ kadecW i * (b i) ^ 2)
    (hsc : Summable fun i ↦ kadecW i * (c i) ^ 2) (k : ℕ) :
    kadecW k * (a k - b k) ^ 2 ≤
      2 * (∑' i, kadecW i * (a i) ^ 2) + 2 * (∑' i, kadecW i * (b i) ^ 2) -
        (∑' i, kadecW i * (c i) ^ 2) := by
  have hdiff : ∀ i, kadecW i * (a i - b i) ^ 2 ≤
      2 * (kadecW i * (a i) ^ 2) + 2 * (kadecW i * (b i) ^ 2) - kadecW i * (c i) ^ 2 := fun i ↦ by
    nlinarith [hpt i, kadecW_pos i]
  have hsd := ((hsa.mul_left 2).add (hsb.mul_left 2)).sub hsc
  rw [← tsum_mul_left, ← tsum_mul_left, ← (hsa.mul_left 2).tsum_add (hsb.mul_left 2),
    ← ((hsa.mul_left 2).add (hsb.mul_left 2)).tsum_sub hsc]
  exact (hdiff k).trans (hsd.le_tsum k fun i _ ↦
    (mul_nonneg (kadecW_pos i).le (sq_nonneg _)).trans (hdiff i))

private noncomputable def kadecQ (x : ℕ → Y) (F : ℕ → Submodule ℝ (StrongDual ℝ Y))
    (f : StrongDual ℝ Y) : ℝ :=
  ‖f‖ ^ 2 + (∑' m, kadecW m * (f (x m)) ^ 2) +
    (∑' n, kadecW n * (Metric.infDist f (F n : Set _)) ^ 2)

private lemma kadecQ_bounds {x : ℕ → Y} (hx : ∀ m, ‖x m‖ ≤ 1)
    (F : ℕ → Submodule ℝ (StrongDual ℝ Y)) (f : StrongDual ℝ Y) :
    ‖f‖ ^ 2 ≤ kadecQ x F f ∧ kadecQ x F f ≤ 3 * ‖f‖ ^ 2 := by
  have h1 : 0 ≤ ∑' m, kadecW m * (f (x m)) ^ 2 :=
    tsum_nonneg fun m ↦ mul_nonneg (kadecW_pos m).le (sq_nonneg _)
  have h2 : 0 ≤ ∑' n, kadecW n * (Metric.infDist f (F n : Set _)) ^ 2 :=
    tsum_nonneg fun n ↦ mul_nonneg (kadecW_pos n).le (sq_nonneg _)
  have h1u : ∑' m, kadecW m * (f (x m)) ^ 2 ≤ ‖f‖ ^ 2 :=
    ((summable_kadec_eval hx f).tsum_le_tsum (kadec_eval_le hx f)
      (summable_kadecW.mul_right _)).trans_eq (by rw [tsum_mul_right, tsum_kadecW, one_mul])
  have h2u : ∑' n, kadecW n * (Metric.infDist f (F n : Set _)) ^ 2 ≤ ‖f‖ ^ 2 :=
    ((summable_kadec_dist F f).tsum_le_tsum (kadec_dist_le F f)
      (summable_kadecW.mul_right _)).trans_eq (by rw [tsum_mul_right, tsum_kadecW, one_mul])
  exact ⟨by dsimp [kadecQ]; linarith, by dsimp [kadecQ]; linarith⟩

private lemma kadecQ_smul (x : ℕ → Y) {F : ℕ → Submodule ℝ (StrongDual ℝ Y)}
    (hF : ∀ n, FiniteDimensional ℝ (F n)) (c : ℝ) (f : StrongDual ℝ Y) :
    kadecQ x F (c • f) = c ^ 2 * kadecQ x F f := by
  dsimp [kadecQ]
  have h1 : ‖c • f‖ ^ 2 = c ^ 2 * ‖f‖ ^ 2 := by rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have h2 : (∑' m, kadecW m * ((c • f) (x m)) ^ 2) = c ^ 2 * ∑' m, kadecW m * (f (x m)) ^ 2 := by
    rw [← tsum_mul_left]; congr 1; ext m; simp only [smul_apply, smul_eq_mul]; ring
  have h3 : (∑' n, kadecW n * (Metric.infDist (c • f) (F n : Set _)) ^ 2) =
      c ^ 2 * ∑' n, kadecW n * (Metric.infDist f (F n : Set _)) ^ 2 := by
    rw [← tsum_mul_left]; congr 1; ext n; have := hF n
    rw [infDist_submodule_smul (F n) c f, mul_pow, sq_abs]; ring
  rw [h1, h2, h3]; ring

private lemma kadecQ_convexOn {x : ℕ → Y} (hx : ∀ m, ‖x m‖ ≤ 1)
    {F : ℕ → Submodule ℝ (StrongDual ℝ Y)} (hF : ∀ n, FiniteDimensional ℝ (F n)) :
    ConvexOn ℝ Set.univ (kadecQ x F) := by
  refine ⟨convex_univ, fun f _ h _ s t hs ht hst ↦ ?_⟩
  have h1 : ‖s • f + t • h‖ ^ 2 ≤ s * ‖f‖ ^ 2 + t * ‖h‖ ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans (by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hs, Real.norm_of_nonneg ht])) 2).trans
      (sq_convex_comb_le hs ht hst)
  have h2 := tsum_kadecW_sq_convex hs ht hst
    (a := fun m ↦ f (x m)) (b := fun m ↦ h (x m)) (c := fun m ↦ (s • f + t • h) (x m))
    (fun m ↦ by simp only [add_apply, smul_apply, smul_eq_mul]; exact le_rfl)
    (summable_kadec_eval hx f) (summable_kadec_eval hx h) (summable_kadec_eval hx (s • f + t • h))
  have h3 := tsum_kadecW_sq_convex hs ht hst
    (a := fun n ↦ Metric.infDist f (F n : Set _)) (b := fun n ↦ Metric.infDist h (F n : Set _))
    (c := fun n ↦ Metric.infDist (s • f + t • h) (F n : Set _))
    (fun n ↦ by
      have := hF n
      exact pow_le_pow_left₀ Metric.infDist_nonneg ((infDist_submodule_add_le (F n) _ _).trans (by
        rw [infDist_submodule_smul, infDist_submodule_smul, abs_of_nonneg hs, abs_of_nonneg ht])) 2)
    (summable_kadec_dist F f) (summable_kadec_dist F h) (summable_kadec_dist F (s • f + t • h))
  simp only [smul_eq_mul]; dsimp only [kadecQ]; linarith

private lemma kadecQ_para {x : ℕ → Y} (hx : ∀ m, ‖x m‖ ≤ 1)
    {F : ℕ → Submodule ℝ (StrongDual ℝ Y)} (hF : ∀ n, FiniteDimensional ℝ (F n))
    (f h : StrongDual ℝ Y) :
    (∀ m, kadecW m * (f (x m) - h (x m)) ^ 2 ≤
      2 * kadecQ x F f + 2 * kadecQ x F h - kadecQ x F (f + h)) ∧
    (∀ n, kadecW n * (Metric.infDist f (F n : Set _) - Metric.infDist h (F n : Set _)) ^ 2 ≤
      2 * kadecQ x F f + 2 * kadecQ x F h - kadecQ x F (f + h)) := by
  have hnorm : 0 ≤ 2 * ‖f‖ ^ 2 + 2 * ‖h‖ ^ 2 - ‖f + h‖ ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le f h) 2; nlinarith [sq_nonneg (‖f‖ - ‖h‖)]
  have heval := tsum_kadecW_sq_para
    (a := fun i ↦ f (x i)) (b := fun i ↦ h (x i)) (c := fun i ↦ (f + h) (x i))
    (fun i ↦ by rw [add_apply]; nlinarith [sq_nonneg (f (x i) - h (x i))])
    (summable_kadec_eval hx f) (summable_kadec_eval hx h) (summable_kadec_eval hx (f + h))
  have hdist := tsum_kadecW_sq_para
    (a := fun i ↦ Metric.infDist f (F i : Set _)) (b := fun i ↦ Metric.infDist h (F i : Set _))
    (c := fun i ↦ Metric.infDist (f + h) (F i : Set _))
    (fun i ↦ by
      have := hF i
      have := pow_le_pow_left₀ Metric.infDist_nonneg (infDist_submodule_add_le (F i) f h) 2
      nlinarith)
    (summable_kadec_dist F f) (summable_kadec_dist F h) (summable_kadec_dist F (f + h))
  have heval_nn := (mul_nonneg (kadecW_pos 0).le (sq_nonneg _)).trans (heval 0)
  have hdist_nn := (mul_nonneg (kadecW_pos 0).le (sq_nonneg _)).trans (hdist 0)
  exact ⟨fun m ↦ by have := heval m; dsimp only [kadecQ]; linarith,
    fun n ↦ by have := hdist n; dsimp only [kadecQ]; linarith⟩

private lemma isClosed_kadecUnitBall_weakDual (x : ℕ → Y) (hx : ∀ m, ‖x m‖ ≤ 1)
    (F : ℕ → Submodule ℝ (StrongDual ℝ Y)) (hF : ∀ n, FiniteDimensional ℝ (F n)) :
    IsClosed (WeakDual.toStrongDual ⁻¹' {f : StrongDual ℝ Y | kadecQ x F f ≤ 1}) := by
  let Qpart : ℕ → WeakDual ℝ Y → ℝ := fun K f ↦
    ‖WeakDual.toStrongDual f‖ ^ 2 +
      (∑ m ∈ Finset.range K, kadecW m * ((WeakDual.toStrongDual f) (x m)) ^ 2) +
      (∑ n ∈ Finset.range K,
        kadecW n * (Metric.infDist (WeakDual.toStrongDual f) (F n : Set _)) ^ 2)
  have hQpart_lsc : ∀ K, LowerSemicontinuous (Qpart K) := fun K ↦ by
    have h1 : LowerSemicontinuous (fun f : WeakDual ℝ Y ↦ ‖WeakDual.toStrongDual f‖ ^ 2) := by
      simpa using lowerSemicontinuous_mul_sq_of_isClosed_le (c := 1)
        (f := fun f : WeakDual ℝ Y ↦ ‖WeakDual.toStrongDual f‖) (fun _ ↦ norm_nonneg _)
        (fun r ↦ by
          convert (WeakDual.isCompact_closedBall (𝕜 := ℝ) (E := Y) 0 r).isClosed using 1
          ext f; simp) zero_lt_one
    have h2 := lowerSemicontinuous_sum_range
      (g := fun m (f : WeakDual ℝ Y) ↦ kadecW m * ((WeakDual.toStrongDual f) (x m)) ^ 2)
      (fun m ↦ (continuous_const.mul
        ((WeakDual.continuous_eval (𝕜 := ℝ) continuous_id (x m)).pow 2)).lowerSemicontinuous) K
    have h3 := lowerSemicontinuous_sum_range (fun n ↦ by
      have := hF n
      exact lowerSemicontinuous_mul_sq_of_isClosed_le (fun _ ↦ Metric.infDist_nonneg)
        (isClosed_weakDual_infDist_le (F n)) (kadecW_pos n)) K
    exact (h1.add h2).add h3
  have heq : WeakDual.toStrongDual ⁻¹' {f : StrongDual ℝ Y | kadecQ x F f ≤ 1} =
      ⋂ K : ℕ, (Qpart K) ⁻¹' Set.Iic 1 := by
    ext f; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_Iic]
    let fS := WeakDual.toStrongDual f
    refine ⟨fun hle K ↦ ?_, fun hall ↦ le_of_tendsto
      ((tendsto_const_nhds.add (summable_kadec_eval hx fS).hasSum.tendsto_sum_nat).add
        (summable_kadec_dist F fS).hasSum.tendsto_sum_nat) (Eventually.of_forall hall)⟩
    have hs1 := (summable_kadec_eval hx fS).sum_le_tsum (Finset.range K)
      fun m _ ↦ mul_nonneg (kadecW_pos m).le (sq_nonneg _)
    have hs2 := (summable_kadec_dist F fS).sum_le_tsum (Finset.range K)
      fun n _ ↦ mul_nonneg (kadecW_pos n).le (sq_nonneg _)
    dsimp only [Qpart, kadecQ, fS] at hle hs1 hs2 ⊢; linarith
  rw [heq]; exact isClosed_iInter fun K ↦ (hQpart_lsc K).isClosed_preimage 1

private lemma tendsto_norm_of_weakStar_and_infDist {g : ℕ → StrongDual ℝ Y}
    (hg_dense : DenseRange g) {f : StrongDual ℝ Y} {fk : ℕ → StrongDual ℝ Y}
    (hfk_norm : ∀ k, ‖fk k‖ ≤ 1)
    (hwstar : ∀ z : Y, Tendsto (fun k ↦ fk k z) atTop (𝓝 (f z)))
    (hdist : ∀ n : ℕ, Tendsto
      (fun k ↦ Metric.infDist (fk k)
        (Submodule.span ℝ (g '' (Finset.range (n + 1) : Set ℕ)) : Set _))
      atTop (𝓝 (Metric.infDist f
        (Submodule.span ℝ (g '' (Finset.range (n + 1) : Set ℕ)) : Set _)))) :
    Tendsto fk atTop (𝓝 f) := by
  by_contra hnot_tend
  rw [Metric.tendsto_atTop] at hnot_tend; push Not at hnot_tend; obtain ⟨ε, hε, hfreq⟩ := hnot_tend
  let φ : ℕ → ℕ := Nat.rec (hfreq 0).choose fun _ prev ↦ (hfreq (prev + 1)).choose
  have hφ_strict : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦
    Nat.lt_of_succ_le (hfreq (φ k + 1)).choose_spec.1
  have hφ_far : ∀ j, ε ≤ ‖fk (φ j) - f‖ := fun j ↦ by
    cases j with
    | zero =>
      change ε ≤ ‖fk (hfreq 0).choose - f‖; simpa [dist_eq_norm] using (hfreq 0).choose_spec.2
    | succ j =>
      change ε ≤ ‖fk (hfreq (φ j + 1)).choose - f‖
      simpa [dist_eq_norm] using (hfreq (φ j + 1)).choose_spec.2
  obtain ⟨n, hn⟩ := hg_dense.exists_mem_open Metric.isOpen_ball
    ⟨f, Metric.mem_ball_self (by linarith : 0 < ε / 4)⟩
  let Fn : Submodule ℝ (StrongDual ℝ Y) := Submodule.span ℝ (g '' (Finset.range (n + 1) : Set ℕ))
  have : FiniteDimensional ℝ Fn :=
    FiniteDimensional.span_of_finite ℝ ((Finset.finite_toSet _).image g)
  have : ProperSpace Fn := FiniteDimensional.proper ℝ Fn
  have hgn : g n ∈ Fn := Submodule.subset_span ⟨n, Finset.mem_range.mpr (Nat.lt_succ_self n), rfl⟩
  have hfn_dist : Metric.infDist f (Fn : Set _) < ε / 4 :=
    (Metric.infDist_le_dist_of_mem hgn).trans_lt (by rw [dist_comm]; exact hn)
  have hproj : ∀ j, ∃ u : Fn, ‖u‖ ≤ 2 ∧
    ‖fk (φ j) - u.val‖ = Metric.infDist (fk (φ j)) (Fn : Set _) :=
    fun j ↦ by
      obtain ⟨u, huF, hu⟩ := exists_infDist_eq_dist_of_finiteDimensional Fn (fk (φ j))
      have hd0 : Metric.infDist (fk (φ j)) (Fn : Set _) ≤ ‖fk (φ j)‖ := by
        simpa [dist_zero_right] using Metric.infDist_le_dist_of_mem (x := fk (φ j)) Fn.zero_mem
      have hu_norm : ‖u‖ ≤ 2 := by
        have := norm_sub_le (fk (φ j)) (fk (φ j) - u); simp only [sub_sub_cancel] at this
        rw [← dist_eq_norm, ← hu] at this; linarith [hfk_norm (φ j)]
      exact ⟨⟨u, huF⟩, hu_norm, by rw [← dist_eq_norm, ← hu]⟩
  choose u hu_norm hu_eq using hproj
  obtain ⟨uLim, _, ψ, hψ_strict, hu_tend⟩ :=
    (isCompact_closedBall (0 : Fn) 2).isSeqCompact (fun j ↦ by simpa using hu_norm j)
  have hev_dist : ∀ᶠ m in atTop, ‖fk (φ (ψ m)) - (u (ψ m)).val‖ < ε / 4 := by
    filter_upwards [((hdist n).comp (hφ_strict.tendsto_atTop.comp
      hψ_strict.tendsto_atTop)).eventually (gt_mem_nhds hfn_dist)] with m hm; rwa [hu_eq (ψ m)]
  have hev_u_lt : ∀ {r : ℝ}, 0 < r → ∀ᶠ m in atTop, ‖(u (ψ m)).val - uLim.val‖ < r := fun {r} hr ↦
    Metric.tendsto_atTop.mp (continuous_subtypeVal.continuousAt.tendsto.comp hu_tend) r hr |>
      fun ⟨M, hM⟩ ↦ eventually_atTop.mpr ⟨M, fun m hm ↦ by simpa [dist_eq_norm] using hM m hm⟩
  have hf_uLim : ‖f - uLim.val‖ ≤ ε / 4 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by linarith) fun z ↦ ?_
    rw [Real.norm_eq_abs]; refine le_of_forall_pos_le_add fun η hη ↦ ?_
    by_cases hz0 : ‖z‖ = 0
    · simp [norm_eq_zero.mp hz0, hη.le]
    have hzpos : 0 < ‖z‖ := lt_of_le_of_ne (norm_nonneg z) (Ne.symm hz0)
    have htz : Tendsto (fun m ↦ |(fk (φ (ψ m)) - uLim.val) z|) atTop (𝓝 |(f - uLim.val) z|) :=
      continuous_abs.continuousAt.tendsto.comp (((hwstar z).comp
        (hφ_strict.tendsto_atTop.comp hψ_strict.tendsto_atTop)).sub_const (uLim.val z))
    refine le_of_tendsto htz ?_
    filter_upwards [hev_dist, hev_u_lt (div_pos hη hzpos)] with m hm1 hm2
    have hnorm_le : ‖fk (φ (ψ m)) - uLim.val‖ ≤ ε / 4 + η / ‖z‖ := by
      rw [show fk (φ (ψ m)) - uLim.val =
        (fk (φ (ψ m)) - (u (ψ m)).val) + ((u (ψ m)).val - uLim.val) by
        abel]
      exact (norm_add_le _ _).trans (add_le_add hm1.le hm2.le)
    exact (abs_apply_le_opNorm _ z).trans <|
      (mul_le_mul_of_nonneg_right hnorm_le hzpos.le).trans_eq (by field_simp)
  obtain ⟨m, hm1, hm2⟩ := (hev_dist.and (hev_u_lt (by linarith : 0 < ε / 4))).exists
  have h1 : ‖fk (φ (ψ m)) - f‖ ≤
      ‖fk (φ (ψ m)) - (u (ψ m)).val‖ + ‖(u (ψ m)).val - uLim.val‖ + ‖uLim.val - f‖ := by
    rw [show fk (φ (ψ m)) - f =
      (fk (φ (ψ m)) - (u (ψ m)).val) + ((u (ψ m)).val - uLim.val) + (uLim.val - f) by abel]
    exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  rw [norm_sub_rev uLim.val f] at h1; linarith [hφ_far (ψ m)]

private lemma differentiableAt_of_smulian {N : Y → ℝ} {Bstar : Set (StrongDual ℝ Y)}
    (hBstar_sub : ∀ f ∈ Bstar, ‖f‖ ≤ 1) (hN_le : ∀ z, N z ≤ ‖z‖)
    (hN_add : ∀ y₁ y₂, N (y₁ + y₂) ≤ N y₁ + N y₂) (hN_attain : ∀ z, ∃ f ∈ Bstar, f z = N z)
    (hN_dual : ∀ f ∈ Bstar, ∀ z, f z ≤ N z) {y : Y} (hNy : N y = 1) {f : StrongDual ℝ Y}
    (hf : f ∈ Bstar) (hfy : f y = 1)
    (hrotund : ∀ fk : ℕ → StrongDual ℝ Y, (∀ k, fk k ∈ Bstar) →
      Tendsto (fun k ↦ fk k y) atTop (𝓝 1) → Tendsto fk atTop (𝓝 f)) :
    DifferentiableAt ℝ N y := by
  refine ⟨f, hasFDerivAt_iff_isLittleO_nhds_zero.mpr (Asymptotics.isLittleO_iff.mpr fun ε hε ↦ ?_)⟩
  by_contra hnot
  have hbad : ∀ k : ℕ, ∃ h : Y, ‖h‖ < 1 / ((k : ℝ) + 1) ∧
      ¬ ‖N (y + h) - N y - f h‖ ≤ ε * ‖h‖ := fun k ↦ by
    by_contra hall; push Not at hall
    exact hnot (Metric.eventually_nhds_iff.mpr ⟨1 / ((k : ℝ) + 1), by positivity, fun h hh ↦
      hall h (by simpa [dist_zero_right] using hh)⟩)
  choose hk hkn hklarge using hbad
  have hk_pos : ∀ k, 0 < ‖hk k‖ := fun k ↦ by
    by_contra hle; push Not at hle; exact hklarge k (by simp [norm_le_zero_iff.mp hle])
  choose fk hfk_mem hfk_val using fun k ↦ hN_attain (y + hk k)
  have hfk_tend : Tendsto (fun k ↦ fk k y) atTop (𝓝 1) := by
    have hhk0 : Tendsto (fun k ↦ ‖hk k‖) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        tendsto_one_div_add_atTop_nhds_zero_nat (fun _ ↦ norm_nonneg _) (fun k ↦ (hkn k).le)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (by simpa using tendsto_const_nhds.sub (hhk0.const_mul 2)) tendsto_const_nhds
      (fun k ↦ ?_) (fun k ↦ by simpa [hNy] using hN_dual (fk k) (hfk_mem k) y)
    have h1 : N y ≤ N (y + hk k) + N (-hk k) := by simpa using hN_add (y + hk k) (-hk k)
    have h2 : N (-hk k) ≤ ‖hk k‖ := by simpa [norm_neg] using hN_le (-hk k)
    have h3 : fk k (hk k) ≤ ‖hk k‖ := (apply_le_opNorm (fk k) (hk k)).trans
      (by simpa using mul_le_mul_of_nonneg_right (hBstar_sub _ (hfk_mem k)) (norm_nonneg (hk k)))
    have h4 : fk k y = N (y + hk k) - fk k (hk k) := by rw [← hfk_val k, map_add]; ring
    linarith
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp (hrotund fk hfk_mem hfk_tend) ε hε
  have hK_lt : ‖fk K - f‖ < ε := by simpa [dist_eq_norm] using hK K le_rfl
  have hnn : 0 ≤ N (y + hk K) - N y - f (hk K) := by
    have := hN_dual f hf (y + hk K); rw [map_add, hfy] at this; linarith
  have hgt : ε * ‖hk K‖ < N (y + hk K) - N y - f (hk K) := by
    have := hklarge K; rw [Real.norm_of_nonneg hnn] at this; exact lt_of_not_ge this
  have h1 : fk K y ≤ 1 := by simpa [hNy] using hN_dual (fk K) (hfk_mem K) y
  have h2 : N (y + hk K) - N y - f (hk K) = (fk K y - 1) + (fk K - f) (hk K) := by
    rw [← hfk_val K, map_add, hNy]; simp only [sub_apply]; ring
  nlinarith [hk_pos K, apply_le_opNorm (fk K - f) (hk K)]

private lemma kadec_rotund {x : ℕ → Y} (hx : ∀ m, ‖x m‖ ≤ 1)
    (hx_dense : ∀ z : Y, ‖z‖ ≤ 1 → ∀ ε > 0, ∃ m, ‖z - x m‖ < ε)
    {g : ℕ → StrongDual ℝ Y} (hg_dense : DenseRange g) {N : Y → ℝ}
    (hdual_pair : ∀ (f : StrongDual ℝ Y) (y : Y), f y ≤
      Real.sqrt (kadecQ x (fun n ↦ Submodule.span ℝ (g '' (Finset.range (n + 1) : Set ℕ))) f) * N y)
    {y : Y} (hNy : N y = 1) {f : StrongDual ℝ Y}
    (hf : kadecQ x (fun n ↦ Submodule.span ℝ (g '' (Finset.range (n + 1) : Set ℕ))) f ≤ 1)
    (hfy : f y = 1) {fk : ℕ → StrongDual ℝ Y}
    (hfk : ∀ k, kadecQ x (fun n ↦ Submodule.span ℝ (g '' (Finset.range (n + 1) : Set ℕ)))
      (fk k) ≤ 1)
    (hfk_y : Tendsto (fun k ↦ fk k y) atTop (𝓝 1)) : Tendsto fk atTop (𝓝 f) := by
  let F : ℕ → Submodule ℝ (StrongDual ℝ Y) := fun n ↦
    Submodule.span ℝ (g '' (Finset.range (n + 1) : Set ℕ))
  have hF_fin : ∀ n, FiniteDimensional ℝ (F n) := fun n ↦
    FiniteDimensional.span_of_finite ℝ ((Finset.finite_toSet _).image g)
  have hQ_nn : ∀ h, 0 ≤ kadecQ x F h := fun h ↦ (sq_nonneg ‖h‖).trans (kadecQ_bounds hx F h).1
  have hnorm_le1 : ∀ h, kadecQ x F h ≤ 1 → ‖h‖ ≤ 1 := fun h hh ↦ by
    have : ‖h‖ ^ 2 ≤ 1 := (kadecQ_bounds hx F h).1.trans hh; nlinarith [norm_nonneg h]
  have hQf : kadecQ x F f = 1 := le_antisymm hf (by
    have h1 : 1 ≤ Real.sqrt (kadecQ x F f) := by
      have := hdual_pair f y; rw [hfy, hNy, mul_one] at this; exact this
    have := Real.sq_sqrt (hQ_nn f); nlinarith [Real.sqrt_nonneg (kadecQ x F f)])
  have hQfk : Tendsto (fun k ↦ kadecQ x F (fk k)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun k ↦ Real.sqrt (kadecQ x F (fk k))) atTop (𝓝 1) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le hfk_y tendsto_const_nhds
        (fun k ↦ by have := hdual_pair (fk k) y; rw [hNy, mul_one] at this; exact this)
        (fun k ↦ Real.sqrt_le_one.mpr (hfk k))
    simpa [fun k ↦ Real.sq_sqrt (hQ_nn (fk k))] using h1.pow 2
  have hQsum : Tendsto (fun k ↦ kadecQ x F (f + fk k)) atTop (𝓝 4) := by
    have h1 : Tendsto (fun k ↦ Real.sqrt (kadecQ x F (f + fk k))) atTop (𝓝 2) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le
        (by simpa [one_add_one_eq_two] using (tendsto_const_nhds (x := (1 : ℝ))).add hfk_y)
        tendsto_const_nhds
        (fun k ↦ by
          have := hdual_pair (f + fk k) y; rw [add_apply, hfy, hNy, mul_one] at this; exact this)
        (fun k ↦ by
          have hc := (kadecQ_convexOn hx hF_fin).2 (Set.mem_univ f) (Set.mem_univ (fk k))
            (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
          rw [← smul_add, kadecQ_smul x hF_fin] at hc; simp only [smul_eq_mul] at hc
          exact Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [hf, hfk k]⟩)
    have h2 := h1.pow 2; norm_num at h2; simpa [fun k ↦ Real.sq_sqrt (hQ_nn (f + fk k))] using h2
  have hexcess : Tendsto (fun k ↦ 2 * kadecQ x F f + 2 * kadecQ x F (fk k) - kadecQ x F (f + fk k))
      atTop (𝓝 0) := by
    rw [show (0 : ℝ) = 2 * kadecQ x F f + 2 * 1 - 4 by rw [hQf]; norm_num]
    exact ((tendsto_const_nhds (x := 2 * kadecQ x F f)).add (hQfk.const_mul 2)).sub hQsum
  have hsq_tend : ∀ {a : ℕ → ℝ} {b c : ℝ}, 0 < c →
      (∀ k, c * (b - a k) ^ 2 ≤ 2 * kadecQ x F f + 2 * kadecQ x F (fk k) - kadecQ x F (f + fk k)) →
      Tendsto a atTop (𝓝 b) := fun {a b c} hc hle ↦ by
    have hsq0 : Tendsto (fun k ↦ (b - a k) ^ 2) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using hexcess.div_const c) (fun _ ↦ sq_nonneg _)
        (fun k ↦ (le_div_iff₀' hc).mpr (hle k))
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hsq0) (ε ^ 2) (sq_pos_of_pos hε)
    refine ⟨K, fun k hk ↦ ?_⟩
    have h1 : (b - a k) ^ 2 < ε ^ 2 := by
      simpa [Real.dist_eq, abs_of_nonneg (sq_nonneg (b - a k))] using hK k hk
    rw [Real.dist_eq, abs_sub_comm]; nlinarith [abs_nonneg (b - a k), sq_abs (b - a k)]
  have hwstar : ∀ z : Y, Tendsto (fun k ↦ fk k z) atTop (𝓝 (f z)) := by
    have hball : ∀ z : Y, ‖z‖ ≤ 1 → Tendsto (fun k ↦ fk k z) atTop (𝓝 (f z)) := fun z hz ↦ by
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨m, hm⟩ := hx_dense z hz (ε / 4) (by linarith)
      obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp
        (hsq_tend (kadecW_pos m) fun k ↦ (kadecQ_para hx hF_fin f (fk k)).1 m) (ε / 2) (half_pos hε)
      refine ⟨K, fun k hk ↦ ?_⟩
      have h1 : |fk k (z - x m)| ≤ ‖z - x m‖ := (abs_apply_le_opNorm (fk k) _).trans
        (by simpa using mul_le_mul_of_nonneg_right (hnorm_le1 _ (hfk k)) (norm_nonneg _))
      have h2 : |f (z - x m)| ≤ ‖z - x m‖ := (abs_apply_le_opNorm f _).trans
        (by simpa using mul_le_mul_of_nonneg_right (hnorm_le1 _ hf) (norm_nonneg _))
      have h3 : |fk k (x m) - f (x m)| < ε / 2 := by simpa [Real.dist_eq] using hK k hk
      rw [Real.dist_eq, show fk k z - f z =
        fk k (z - x m) + (fk k (x m) - f (x m)) - f (z - x m) by simp only [map_sub]; ring]
      exact ((abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans_lt (by linarith)
    intro z; by_cases hz : z = 0
    · simp only [hz, map_zero]; exact tendsto_const_nhds
    · have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
      convert (hball (‖z‖⁻¹ • z) (by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
          inv_mul_cancel₀ hpos.ne'])).const_mul ‖z‖ using 1
      · ext k; simp [map_smul, smul_eq_mul, mul_inv_cancel_left₀ hpos.ne']
      · simp [map_smul, smul_eq_mul, mul_inv_cancel_left₀ hpos.ne']
  exact tendsto_norm_of_weakStar_and_infDist hg_dense (fun k ↦ hnorm_le1 _ (hfk k)) hwstar
    (fun n ↦ hsq_tend (kadecW_pos n) fun k ↦ (kadecQ_para hx hF_fin f (fk k)).2 n)

end KadecHelpers

/-- Kadec–Asplund Fréchet-smooth renorming theorem: any real normed space `Y` with separable strong
dual admits an equivalent norm `N` that is Fréchet differentiable on `Y \ {0}` and whose square
`z ↦ (N z) ^ 2` is Fréchet differentiable everywhere. -/
theorem exists_frechetSmooth_equiv_norm_of_separableSpace_strongDual
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [TopologicalSpace.SeparableSpace (StrongDual ℝ Y)] :
    ∃ (N : Y → ℝ) (c₁ c₂ : ℝ), 0 < c₁ ∧ 0 < c₂ ∧
      (∀ y : Y, c₁ * ‖y‖ ≤ N y ∧ N y ≤ c₂ * ‖y‖) ∧ N 0 = 0 ∧
      (∀ c : ℝ, ∀ y : Y, N (c • y) = |c| * N y) ∧ (∀ y₁ y₂ : Y, N (y₁ + y₂) ≤ N y₁ + N y₂) ∧
      (∀ y : Y, y ≠ 0 → DifferentiableAt ℝ N y) ∧
      (∀ y : Y, DifferentiableAt ℝ (fun z ↦ (N z) ^ 2) y) := by
  have : TopologicalSpace.SeparableSpace Y := separableSpace_of_separableSpace_strongDual
  have : SecondCountableTopology Y := UniformSpace.secondCountable_of_separable Y
  have : Nonempty (Metric.closedBall (0 : Y) 1) := ⟨⟨0, Metric.mem_closedBall_self zero_le_one⟩⟩
  obtain ⟨xSub, hxSub_dense⟩ := TopologicalSpace.exists_dense_seq (Metric.closedBall (0 : Y) 1)
  let x : ℕ → Y := fun m ↦ (xSub m).val
  have hx_norm : ∀ m, ‖x m‖ ≤ 1 := fun m ↦ mem_closedBall_zero_iff.mp (xSub m).property
  have hx_dense : ∀ z : Y, ‖z‖ ≤ 1 → ∀ ε > 0, ∃ m, ‖z - x m‖ < ε := fun z hz ε hε ↦ by
    obtain ⟨m, hm⟩ := hxSub_dense.exists_mem_open Metric.isOpen_ball
      ⟨⟨z, mem_closedBall_zero_iff.mpr hz⟩, Metric.mem_ball_self hε⟩
    exact ⟨m, by have : dist (x m) z < ε := hm; rwa [dist_comm, dist_eq_norm] at this⟩
  obtain ⟨g, hg_dense⟩ := TopologicalSpace.exists_dense_seq (StrongDual ℝ Y)
  let F : ℕ → Submodule ℝ (StrongDual ℝ Y) := fun n ↦
    Submodule.span ℝ (g '' (Finset.range (n + 1) : Set ℕ))
  have hF_fin : ∀ n, FiniteDimensional ℝ (F n) := fun n ↦
    FiniteDimensional.span_of_finite ℝ ((Finset.finite_toSet _).image g)
  have hQ_nn : ∀ f, 0 ≤ kadecQ x F f := fun f ↦ (sq_nonneg ‖f‖).trans (kadecQ_bounds hx_norm F f).1
  let Bstar : Set (StrongDual ℝ Y) := {f | kadecQ x F f ≤ 1}
  have hBstar_sub : ∀ f ∈ Bstar, ‖f‖ ≤ 1 := fun f hf ↦ by
    have : ‖f‖ ^ 2 ≤ 1 := (kadecQ_bounds hx_norm F f).1.trans hf; nlinarith [norm_nonneg f]
  have hBstar_neg : ∀ {f}, f ∈ Bstar → -f ∈ Bstar := fun {f} hf ↦ by
    change kadecQ x F (-f) ≤ 1
    rw [show -f = (-1 : ℝ) • f by simp, kadecQ_smul x hF_fin]; norm_num; exact hf
  have hBstar_zero : (0 : StrongDual ℝ Y) ∈ Bstar := by
    change kadecQ x F 0 ≤ 1; have := (kadecQ_bounds hx_norm F 0).2; norm_num at this; linarith
  have hBstar_conv : Convex ℝ Bstar := fun f hf h hh a b ha hb hab ↦ by
    have hc := (kadecQ_convexOn hx_norm hF_fin).2 (Set.mem_univ f) (Set.mem_univ h) ha hb hab
    simp only [smul_eq_mul] at hc; change kadecQ x F _ ≤ 1
    nlinarith [show kadecQ x F f ≤ 1 from hf, show kadecQ x F h ≤ 1 from hh]
  let BstarW : Set (WeakDual ℝ Y) := WeakDual.toStrongDual ⁻¹' Bstar
  have hBstarW_cl : IsClosed BstarW := isClosed_kadecUnitBall_weakDual x hx_norm F hF_fin
  have hBstarW_comp : IsCompact BstarW := (WeakDual.isCompact_closedBall (𝕜 := ℝ) (E := Y) 0 1
    ).of_isClosed_subset hBstarW_cl fun f hf ↦ mem_closedBall_zero_iff.mpr (hBstar_sub _ hf)
  let N : Y → ℝ := fun y ↦ sSup ((fun f : StrongDual ℝ Y ↦ f y) '' Bstar)
  have hN_bdd : ∀ y, BddAbove ((fun f : StrongDual ℝ Y ↦ f y) '' Bstar) := fun y ↦
    ⟨‖y‖, fun _ ⟨f, hf, hEq⟩ ↦ hEq ▸ (apply_le_opNorm f y).trans
      (by simpa using mul_le_mul_of_nonneg_right (hBstar_sub f hf) (norm_nonneg y))⟩
  have hN_ne : ∀ y, ((fun f : StrongDual ℝ Y ↦ f y) '' Bstar).Nonempty := fun _ ↦
    ⟨0, 0, hBstar_zero, by simp⟩
  have hN_attain : ∀ y, ∃ f ∈ Bstar, f y = N y := fun y ↦ by
    obtain ⟨fW, hfW, hmax⟩ := hBstarW_comp.exists_isMaxOn
      ⟨0, hBstar_zero⟩ (WeakDual.continuous_eval (𝕜 := ℝ) continuous_id y).continuousOn
    refine ⟨WeakDual.toStrongDual fW, hfW, le_antisymm (le_csSup (hN_bdd y) ⟨_, hfW, rfl⟩)
      (csSup_le (hN_ne y) fun _ ⟨h, hh, hEq⟩ ↦ hEq ▸
        hmax (by simpa [BstarW] using hh : WeakDual.toStrongDual.symm h ∈ BstarW))⟩
  have hN_equiv : ∀ y, (1 / Real.sqrt 3) * ‖y‖ ≤ N y ∧ N y ≤ 1 * ‖y‖ := fun y ↦ ⟨by
    obtain ⟨f, hf_norm, hfy⟩ := exists_dual_vector'' ℝ y
    have hmem : ((1 / Real.sqrt 3) • f) ∈ Bstar := by
      change kadecQ x F _ ≤ 1; rw [kadecQ_smul x hF_fin, div_pow, one_pow,
        Real.sq_sqrt (by norm_num)]
      have : ‖f‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg f]
      nlinarith [(kadecQ_bounds hx_norm F f).2, hQ_nn f]
    simpa [hfy] using le_csSup (hN_bdd y) ⟨(1 / Real.sqrt 3) • f, hmem, rfl⟩,
    by rw [one_mul]; exact csSup_le (hN_ne y) fun _ ⟨f, hf, hEq⟩ ↦ hEq ▸
      (apply_le_opNorm f y).trans
        (by simpa using mul_le_mul_of_nonneg_right (hBstar_sub f hf) (norm_nonneg y))⟩
  have hN_zero : N 0 = 0 := by have := hN_equiv 0; simp only [norm_zero, mul_zero] at this; linarith
  have hN_smul_nn : ∀ {c : ℝ}, 0 ≤ c → ∀ y : Y, N (c • y) = c * N y := fun {c} hc y ↦ by
    obtain ⟨f, hf, hfy⟩ := hN_attain y
    refine le_antisymm (csSup_le (hN_ne _) (by
      rintro _ ⟨h, hh, rfl⟩; dsimp only; rw [map_smul, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (le_csSup (hN_bdd y) ⟨h, hh, rfl⟩) hc)) ?_
    rw [← hfy, ← smul_eq_mul, ← map_smul]; exact le_csSup (hN_bdd _) ⟨f, hf, rfl⟩
  have hN_neg : ∀ y : Y, N (-y) = N y := fun y ↦ le_antisymm
    (csSup_le (hN_ne _) <| by rintro _ ⟨h, hh, rfl⟩; dsimp only; rw [show h (-y) = (-h) y by simp]
                              exact le_csSup (hN_bdd y) ⟨-h, hBstar_neg hh, rfl⟩)
    (csSup_le (hN_ne _) <| by rintro _ ⟨h, hh, rfl⟩; dsimp only; rw [show h y = (-h) (-y) by simp]
                              exact le_csSup (hN_bdd (-y)) ⟨-h, hBstar_neg hh, rfl⟩)
  have hN_smul : ∀ (c : ℝ) (y : Y), N (c • y) = |c| * N y := fun c y ↦ by
    by_cases hc : 0 ≤ c
    · rw [abs_of_nonneg hc, hN_smul_nn hc]
    · push Not at hc
      rw [abs_of_neg hc, show c • y = (-c) • (-y) by simp, hN_smul_nn (by linarith), hN_neg]
  have hN_add : ∀ y₁ y₂, N (y₁ + y₂) ≤ N y₁ + N y₂ := fun y₁ y₂ ↦
    csSup_le (hN_ne _) (by rintro _ ⟨f, hf, rfl⟩; dsimp only; rw [map_add]
                           exact add_le_add (le_csSup (hN_bdd y₁) ⟨f, hf, rfl⟩)
                             (le_csSup (hN_bdd y₂) ⟨f, hf, rfl⟩))
  have hN_bipolar : ∀ f : StrongDual ℝ Y, f ∈ Bstar ↔ ∀ y, f y ≤ N y := fun f ↦
    ⟨fun hf y ↦ le_csSup (hN_bdd y) ⟨f, hf, rfl⟩, fun hall ↦ by
      by_contra hf_not
      have hBstarW_conv : Convex ℝ BstarW := fun a ha b hb s t hs ht hst ↦ by
        change WeakDual.toStrongDual (s • a + t • b) ∈ Bstar
        rw [map_add, map_smul, map_smul]; exact hBstar_conv ha hb hs ht hst
      obtain ⟨L, u, hLu, hLf⟩ := geometric_hahn_banach_closed_point hBstarW_conv hBstarW_cl
        (by simpa [BstarW] using hf_not : WeakDual.toStrongDual.symm f ∉ BstarW)
      obtain ⟨y, hy⟩ := WeakDual.exists_forall_apply_eq_apply L
      have hNy : N y ≤ u := csSup_le (hN_ne y) (by
        rintro _ ⟨h, hh, rfl⟩
        have := hLu (WeakDual.toStrongDual.symm h) (by simpa [BstarW] using hh)
        rw [hy] at this; exact this.le)
      rw [hy] at hLf; change u < f y at hLf; linarith [hall y]⟩
  have hdual_pair : ∀ (f : StrongDual ℝ Y) (y : Y), f y ≤ Real.sqrt (kadecQ x F f) * N y :=
    fun f y ↦ by
      by_cases hQ0 : kadecQ x F f = 0
      · have : ‖f‖ = 0 := by
          have := (kadecQ_bounds hx_norm F f).1; rw [hQ0] at this; nlinarith [norm_nonneg f]
        rw [norm_eq_zero.mp this, zero_apply]
        exact mul_nonneg (Real.sqrt_nonneg _)
          ((mul_nonneg (by positivity) (norm_nonneg y)).trans (hN_equiv y).1)
      · have hQpos : 0 < kadecQ x F f := lt_of_le_of_ne (hQ_nn f) (Ne.symm hQ0)
        have hmem : ((Real.sqrt (kadecQ x F f))⁻¹ • f) ∈ Bstar := by
          change kadecQ x F _ ≤ 1
          rw [kadecQ_smul x hF_fin, inv_pow, Real.sq_sqrt hQpos.le, inv_mul_cancel₀ hQpos.ne']
        have h1 := (hN_bipolar _).mp hmem y
        rwa [smul_apply, smul_eq_mul, inv_mul_le_iff₀ (Real.sqrt_pos.mpr hQpos)] at h1
  have hdiff_ne : ∀ y : Y, y ≠ 0 → DifferentiableAt ℝ N y := fun y hy ↦ by
    have hNy_pos : 0 < N y :=
      lt_of_lt_of_le (mul_pos (by positivity) (norm_pos_iff.mpr hy)) (hN_equiv y).1
    have hunit : N ((N y)⁻¹ • y) = 1 := by
      rw [hN_smul, abs_of_nonneg (inv_nonneg.mpr hNy_pos.le), inv_mul_cancel₀ hNy_pos.ne']
    obtain ⟨f, hf, hfy⟩ := hN_attain ((N y)⁻¹ • y); rw [hunit] at hfy
    have hdu := differentiableAt_of_smulian hBstar_sub (fun z ↦ by simpa using (hN_equiv z).2)
      hN_add hN_attain (fun h hh z ↦ (hN_bipolar h).mp hh z) hunit hf hfy fun fk hfk hfk_y ↦
        kadec_rotund hx_norm hx_dense hg_dense hdual_pair hunit hf hfy hfk hfk_y
    refine ((hdu.comp y (differentiableAt_id.const_smul (N y)⁻¹)).const_mul
      (N y)).congr_of_eventuallyEq (Eventually.of_forall fun z ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [hN_smul, abs_of_nonneg (inv_nonneg.mpr hNy_pos.le), ← mul_assoc,
      mul_inv_cancel₀ hNy_pos.ne', one_mul]
  have hdiff_sq : ∀ y : Y, DifferentiableAt ℝ (fun z ↦ (N z) ^ 2) y := fun y ↦ by
    by_cases hy : y = 0
    · subst hy; refine ⟨0, hasFDerivAt_iff_isLittleO_nhds_zero.mpr (Asymptotics.isLittleO_iff.mpr
        fun ε hε ↦ Metric.eventually_nhds_iff.mpr ⟨ε, hε, fun h hh ↦ ?_⟩)⟩
      have hhn : ‖h‖ < ε := by simpa [dist_zero_right] using hh
      have hNnn : 0 ≤ N h := (mul_nonneg (by positivity) (norm_nonneg h)).trans (hN_equiv h).1
      simp only [zero_add, hN_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        sub_zero, zero_apply, Real.norm_of_nonneg (sq_nonneg (N h))]
      exact (pow_le_pow_left₀ hNnn (by simpa using (hN_equiv h).2) 2).trans
        (by rw [sq]; exact mul_le_mul_of_nonneg_right hhn.le (norm_nonneg h))
    · obtain ⟨L, hL⟩ := hdiff_ne y hy
      exact ⟨N y • L + N y • L, by simpa [sq] using hL.fun_mul hL⟩
  exact ⟨N, 1 / Real.sqrt 3, 1, by positivity, zero_lt_one, hN_equiv, hN_zero, hN_smul, hN_add,
    hdiff_ne, hdiff_sq⟩

end KadecAsplundRenorming

/-! ### Pillar 3: Borwein–Preiss Smooth Variational Principle -/

section BorweinPreiss

private lemma real_le_of_ereal_add_le {a : EReal} {b c : ℝ}
    (ha_bot : a ≠ ⊥) (ha_top : a ≠ ⊤) (h : a + (b : EReal) ≤ a + (c : EReal)) : b ≤ c := by
  rw [← EReal.coe_toReal ha_top ha_bot, ← EReal.coe_add, ← EReal.coe_add,
    EReal.coe_le_coe_iff] at h; linarith

private lemma exists_ereal_approx_min {Y : Type*} {F : Y → EReal} {m : ℝ}
    (hF_bdd : ∀ y, (m : EReal) ≤ F y) {x₀ : Y} (hx₀_top : F x₀ ≠ ⊤) {η : ℝ} (hη : 0 < η) :
    ∃ x : Y, F x ≤ F x₀ ∧ ∀ y : Y, F x ≤ F y + (η : EReal) := by
  let infF : EReal := ⨅ y : Y, F y
  have hbot : infF ≠ ⊥ := ne_of_gt <| (EReal.bot_lt_coe m).trans_le (le_iInf hF_bdd)
  have htop : infF ≠ ⊤ := ne_of_lt <| (iInf_le F x₀).trans_lt (lt_top_iff_ne_top.mpr hx₀_top)
  by_cases hx : F x₀ ≤ infF + (η : EReal)
  · exact ⟨x₀, le_rfl, fun y ↦ hx.trans (add_le_add (iInf_le F y) le_rfl)⟩
  · push Not at hx
    have hlt : infF < infF + (η : EReal) := by
      rw [← EReal.coe_toReal htop hbot, ← EReal.coe_add, EReal.coe_lt_coe_iff]; linarith
    obtain ⟨x, hFx⟩ : ∃ x : Y, F x < infF + (η : EReal) := by
      by_contra hall; push Not at hall; exact hlt.not_ge (le_iInf hall)
    exact ⟨x, (hFx.trans hx).le, fun y ↦ hFx.le.trans (add_le_add (iInf_le F y) le_rfl)⟩

private lemma continuous_of_subadditive_le_mul {Y : Type*} [NormedAddCommGroup Y]
    {N : Y → ℝ} {c₂ : ℝ} (hc₂ : 0 ≤ c₂) (hN_le : ∀ y, N y ≤ c₂ * ‖y‖)
    (hN_add : ∀ y₁ y₂, N (y₁ + y₂) ≤ N y₁ + N y₂) : Continuous N :=
  (LipschitzWith.of_dist_le_mul (f := N) (K := ⟨c₂, hc₂⟩) fun y₁ y₂ ↦ by
    rw [Real.dist_eq, dist_eq_norm]; change |N y₁ - N y₂| ≤ c₂ * ‖y₁ - y₂‖
    have h1 := hN_add (y₁ - y₂) y₂; rw [sub_add_cancel] at h1
    have h2 := hN_add (y₂ - y₁) y₁; rw [sub_add_cancel] at h2
    have hb2 := hN_le (y₂ - y₁); rw [norm_sub_rev] at hb2
    exact abs_le.mpr ⟨by linarith, by linarith [hN_le (y₁ - y₂)]⟩).continuous

private lemma opNorm_fderiv_sq_le {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {N : Y → ℝ} {c₂ : ℝ} (hc₂ : 0 < c₂) (hN_nn : ∀ y, 0 ≤ N y) (hN_le : ∀ y, N y ≤ c₂ * ‖y‖)
    (hN_neg : ∀ y, N (-y) = N y) (hN_add : ∀ y₁ y₂, N (y₁ + y₂) ≤ N y₁ + N y₂)
    {z : Y} (hdiff : DifferentiableAt ℝ (fun w ↦ (N w) ^ 2) z) :
    ‖fderiv ℝ (fun w ↦ (N w) ^ 2) z‖ ≤ 2 * c₂ * N z := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by nlinarith [hN_nn z]) fun h ↦ ?_
  let L := fderiv ℝ (fun w ↦ (N w) ^ 2) z
  have hlin : HasDerivAt (fun t : ℝ ↦ z + t • h) h 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const h).const_add z
  have hcurve : HasDerivAt (fun t : ℝ ↦ (N (z + t • h)) ^ 2) (L h) 0 := by
    simpa [Function.comp_def] using (by simpa [zero_smul, add_zero] using hdiff.hasFDerivAt :
      HasFDerivAt (fun w ↦ (N w) ^ 2) L (z + (0 : ℝ) • h)).comp_hasDerivAt (0 : ℝ) hlin
  have hrhs : Tendsto (fun t : ℝ ↦ c₂ * ‖h‖ * (2 * N z + c₂ * t * ‖h‖)) (𝓝[>] 0)
      (𝓝 (2 * c₂ * N z * ‖h‖)) := by
    have hc : Continuous (fun t : ℝ ↦ c₂ * ‖h‖ * (2 * N z + c₂ * t * ‖h‖)) := by fun_prop
    rw [show 2 * c₂ * N z * ‖h‖ = c₂ * ‖h‖ * (2 * N z + c₂ * 0 * ‖h‖) by ring]
    exact (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto_of_tendsto hcurve.tendsto_slope_zero_right.norm hrhs ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  simp only [zero_add, zero_smul, add_zero, smul_eq_mul, Real.norm_eq_abs, abs_mul,
    abs_inv, abs_of_pos ht]
  have hN_th : N (t • h) ≤ c₂ * t * ‖h‖ :=
    (hN_le (t • h)).trans (by rw [norm_smul, Real.norm_of_nonneg ht.le, mul_assoc])
  have hdiff_N : |N (z + t • h) - N z| ≤ c₂ * t * ‖h‖ := by
    have h1 := (hN_add z (t • h)).trans (add_le_add le_rfl hN_th)
    have h2 := hN_add (z + t • h) (-(t • h)); rw [add_neg_cancel_right, hN_neg] at h2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hsum_N : |N (z + t • h) + N z| ≤ 2 * N z + c₂ * t * ‖h‖ := by
    rw [abs_of_nonneg (add_nonneg (hN_nn _) (hN_nn _))]; linarith [(abs_le.mp hdiff_N).2]
  rw [show |N (z + t • h) ^ 2 - N z ^ 2| = |N (z + t • h) - N z| * |N (z + t • h) + N z| by
    rw [← abs_mul]; congr 1; ring, inv_mul_le_iff₀ ht]
  exact (mul_le_mul hdiff_N hsum_N (abs_nonneg _) (by positivity)).trans_eq (by ring)

private lemma ereal_lsc_add_cont_le {Y : Type*} [TopologicalSpace Y]
    {Φ : Y → EReal} (hΦ_lsc : LowerSemicontinuous Φ) {m : ℝ} (hm : ∀ y, (m : EReal) ≤ Φ y)
    {S : Y → ℝ} (hS_nn : ∀ y, 0 ≤ S y) (hS_cont : Continuous S)
    {v : ℕ → Y} {yBar : Y} (hyBar : Tendsto v atTop (𝓝 yBar))
    {k : ℕ} {C : EReal} (hC : ∀ j ≥ k, Φ (v j) + (S (v j) : EReal) ≤ C) :
    Φ yBar + (S yBar : EReal) ≤ C := by
  cases C with
  | top => exact le_top
  | bot =>
    have hle : Φ (v k) ≤ Φ (v k) + (S (v k) : EReal) := by
      simpa using add_le_add (le_refl (Φ (v k))) (EReal.coe_nonneg.mpr (hS_nn (v k)))
    exact absurd ((hm (v k)).trans (hle.trans (hC k le_rfl))) (not_le_of_gt (EReal.bot_lt_coe m))
  | coe r =>
    have hy_le : ∀ η > 0, Φ yBar ≤ ((r - S yBar + η : ℝ) : EReal) := fun η hη ↦ by
      refine (hΦ_lsc.isClosed_preimage _).mem_of_tendsto hyBar ?_
      filter_upwards [(hS_cont.continuousAt.tendsto.comp hyBar).eventually
        (lt_mem_nhds (by linarith : S yBar - η < S yBar)), eventually_ge_atTop k] with j hj1 hj2
      change Φ (v j) ≤ ((r - S yBar + η : ℝ) : EReal)
      have h2 := (add_le_add (le_refl (Φ (v j))) (EReal.coe_le_coe_iff.mpr hj1.le)).trans (hC j hj2)
      cases hΦj : Φ (v j) with
      | bot => exact bot_le
      | top =>
        rw [hΦj, EReal.top_add_coe] at h2; exact absurd h2 (not_le_of_gt (EReal.coe_lt_top r))
      | coe x =>
        rw [hΦj, ← EReal.coe_add, EReal.coe_le_coe_iff] at h2
        exact EReal.coe_le_coe_iff.mpr (by linarith)
    cases hΦb : Φ yBar with
    | bot => rw [EReal.bot_add]; exact bot_le
    | top =>
      have := hy_le 1 zero_lt_one; rw [hΦb] at this
      exact absurd this (not_le_of_gt (EReal.coe_lt_top _))
    | coe x =>
      rw [← EReal.coe_add, EReal.coe_le_coe_iff]
      refine le_of_forall_pos_le_add fun η hη ↦ ?_
      have := hy_le η hη; rw [hΦb, EReal.coe_le_coe_iff] at this; linarith

private lemma ereal_add_tendsto_le {a b : EReal} (hb : b ≠ ⊥) {s t : ℕ → ℝ} {s₀ t₀ : ℝ}
    (hs : Tendsto s atTop (𝓝 s₀)) (ht : Tendsto t atTop (𝓝 t₀))
    (hle : ∀ k, a + (s k : EReal) ≤ b + (t k : EReal)) : a + (s₀ : EReal) ≤ b + (t₀ : EReal) := by
  cases b with
  | top => rw [EReal.top_add_coe]; exact le_top
  | bot => exact (hb rfl).elim
  | coe rb =>
    cases a with
    | bot => rw [EReal.bot_add]; exact bot_le
    | top =>
      have := hle 0; rw [EReal.top_add_coe, ← EReal.coe_add] at this
      exact absurd this (not_le_of_gt (EReal.coe_lt_top _))
    | coe ra =>
      rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
      exact le_of_tendsto_of_tendsto (hs.const_add ra) (ht.const_add rb) <|
        Eventually.of_forall fun k ↦ by simpa [← EReal.coe_add, EReal.coe_le_coe_iff] using hle k

private lemma borwein_preiss_hasFDerivAt {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {N : Y → ℝ} {c₂ ε lam : ℝ} (hc₂ : 0 < c₂) (hε : 0 < ε) (hlam : 0 < lam)
    (hN_nn : ∀ y, 0 ≤ N y) (hN_le : ∀ y, N y ≤ c₂ * ‖y‖) (hN_neg : ∀ y, N (-y) = N y)
    (hN_add : ∀ y₁ y₂, N (y₁ + y₂) ≤ N y₁ + N y₂)
    (hN_diff : ∀ y, DifferentiableAt ℝ (fun z ↦ (N z) ^ 2) y)
    {v : ℕ → Y} {yBar : Y} (hN_tail : ∀ k, N (yBar - v k) ≤ lam * (1 / 2 : ℝ) ^ k)
    (hψ_sum : Summable fun k ↦ (4 * ε / lam ^ 2) * (1 / 2 : ℝ) ^ k * (N (yBar - v k)) ^ 2) :
    let δ : ℕ → ℝ := fun k ↦ (4 * ε / lam ^ 2) * (1 / 2 : ℝ) ^ k
    let g : StrongDual ℝ Y := ∑' k, δ k • fderiv ℝ (fun z ↦ (N z) ^ 2) (yBar - v k)
    HasFDerivAt (fun y ↦ ∑' k, δ k * (N (y - v k)) ^ 2) g yBar ∧
      ‖g‖ ≤ (32 * c₂ * ε) / (3 * lam) := by
  intro δ g
  have hδ_pos : ∀ k, 0 < δ k := fun k ↦ by dsimp [δ]; positivity
  let f' : ℕ → Y → StrongDual ℝ Y := fun k y ↦ δ k • fderiv ℝ (fun z ↦ (N z) ^ 2) (y - v k)
  have hf_deriv : ∀ (k : ℕ) (y : Y), HasFDerivAt (fun z ↦ δ k * (N (z - v k)) ^ 2) (f' k y) y :=
    fun k y ↦ by simpa [f'] using
      ((hN_diff (y - v k)).hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const (v k))).const_mul (δ k)
  let u : ℕ → ℝ := fun k ↦ (4 * ε / lam ^ 2) * (2 * c₂ * (c₂ + lam)) * (1 / 2 : ℝ) ^ k
  have hf'_bd : ∀ (k : ℕ) (y : Y), y ∈ Metric.ball yBar 1 → ‖f' k y‖ ≤ u k := fun k y hy ↦ by
    have hy_dist : ‖y - yBar‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hy
    have hNy : N (y - v k) ≤ c₂ + lam := by
      have h1 : N (y - v k) ≤ N (y - yBar) + N (yBar - v k) := by
        simpa [sub_add_sub_cancel] using hN_add (y - yBar) (yBar - v k)
      have h2 : N (y - yBar) ≤ c₂ := (hN_le _).trans (by nlinarith)
      have h3 : N (yBar - v k) ≤ lam :=
        (hN_tail k).trans (mul_le_of_le_one_right hlam.le (pow_le_one₀ (by norm_num) (by norm_num)))
      linarith
    have hfd := (opNorm_fderiv_sq_le hc₂ hN_nn hN_le hN_neg hN_add (hN_diff (y - v k))).trans
      (mul_le_mul_of_nonneg_left hNy (by positivity))
    rw [norm_smul, Real.norm_of_nonneg (hδ_pos k).le]
    exact (mul_le_mul_of_nonneg_left hfd (hδ_pos k).le).trans_eq (by dsimp [δ, u]; ring)
  refine ⟨hasFDerivAt_tsum_of_isPreconnected (summable_geometric_two.mul_left _) Metric.isOpen_ball
    (convex_ball yBar 1).isPreconnected (fun k y _ ↦ hf_deriv k y) hf'_bd
    (Metric.mem_ball_self zero_lt_one) hψ_sum (Metric.mem_ball_self zero_lt_one), ?_⟩
  have hterm : ∀ k, ‖f' k yBar‖ ≤ (8 * c₂ * ε / lam) * (1 / 4 : ℝ) ^ k := fun k ↦ by
    have hfd := (opNorm_fderiv_sq_le hc₂ hN_nn hN_le hN_neg hN_add (hN_diff (yBar - v k))).trans
      (mul_le_mul_of_nonneg_left (hN_tail k) (by positivity))
    rw [norm_smul, Real.norm_of_nonneg (hδ_pos k).le]
    refine (mul_le_mul_of_nonneg_left hfd (hδ_pos k).le).trans_eq ?_
    dsimp [δ]; have hpow : (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k = (1 / 4 : ℝ) ^ k := by
      rw [← mul_pow]; norm_num
    field_simp [hlam.ne']; linarith [hpow]
  have hgeo : Summable fun k : ℕ ↦ (8 * c₂ * ε / lam) * (1 / 4 : ℝ) ^ k :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hsum_norm : Summable fun k ↦ ‖f' k yBar‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm hgeo
  exact (norm_tsum_le_tsum_norm hsum_norm).trans <| (hsum_norm.tsum_le_tsum hterm hgeo).trans_eq <|
    by rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring

/-- Borwein–Preiss smooth variational principle: on any real Banach space `Y` with an equivalent
subadditive symmetric gauge `N` whose square is everywhere Fréchet differentiable, every lower
semicontinuous bounded-below functional `Φ : Y → EReal` admits a smooth quadratic perturbation
attaining its global minimum near an approximate minimizer `y₀` with quantitative derivative norm
bound. -/
theorem exists_borwein_preiss_min
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {N : Y → ℝ} {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hN_equiv : ∀ y : Y, c₁ * ‖y‖ ≤ N y ∧ N y ≤ c₂ * ‖y‖)
    (hN_zero : N 0 = 0) (hN_neg : ∀ y : Y, N (-y) = N y)
    (hN_add : ∀ y₁ y₂ : Y, N (y₁ + y₂) ≤ N y₁ + N y₂)
    (hN_diff : ∀ y : Y, DifferentiableAt ℝ (fun z ↦ (N z) ^ 2) y)
    {Φ : Y → EReal} (hΦ_lsc : LowerSemicontinuous Φ)
    (hΦ_bdd : ∃ m : ℝ, ∀ y : Y, (m : EReal) ≤ Φ y)
    {y₀ : Y} {ε lam : ℝ} (hε : 0 < ε) (hlam : 0 < lam)
    (hy₀_top : Φ y₀ ≠ ⊤) (hΦ_min : ∀ y : Y, Φ y₀ ≤ Φ y + (ε : EReal)) :
    ∃ (yBar : Y) (ψ : Y → ℝ) (g : StrongDual ℝ Y),
      N (yBar - y₀) ≤ lam ∧ 0 ≤ ψ yBar ∧ Φ yBar + (ψ yBar : EReal) ≤ Φ y₀ ∧
      (∀ y : Y, Φ yBar + (ψ yBar : EReal) ≤ Φ y + (ψ y : EReal)) ∧
      HasFDerivAt ψ g yBar ∧ ‖g‖ ≤ (32 * c₂ * ε) / (3 * lam) := by
  obtain ⟨m, hm⟩ := hΦ_bdd
  have hN_nn : ∀ y, 0 ≤ N y := fun y ↦ (mul_nonneg hc₁.le (norm_nonneg y)).trans (hN_equiv y).1
  have hN_cont := continuous_of_subadditive_le_mul hc₂.le (fun y ↦ (hN_equiv y).2) hN_add
  let δ : ℕ → ℝ := fun k ↦ (4 * ε / lam ^ 2) * (1 / 2 : ℝ) ^ k
  let β : ℕ → ℝ := fun k ↦ ε * (1 / 8 : ℝ) ^ k
  have hδ_pos : ∀ k, 0 < δ k := fun k ↦ by dsimp [δ]; positivity
  let Inv (k : ℕ) (v : Y) (S : Y → ℝ) : Prop :=
    (∀ y, 0 ≤ S y) ∧ Continuous S ∧ Φ v + (S v : EReal) ≤ Φ y₀ ∧
      ∀ y, Φ v + (S v : EReal) ≤ Φ y + (S y : EReal) + (β k : EReal)
  have hstep : ∀ (k : ℕ) (v : Y) (S : Y → ℝ), Inv k v S →
      ∃ v' : Y, let S' : Y → ℝ := fun y ↦ S y + δ k * (N (y - v)) ^ 2
        Φ v' + (S' v' : EReal) ≤ Φ v + (S v : EReal) ∧ Inv (k + 1) v' S' := fun k v S hInv ↦ by
    let S' : Y → ℝ := fun y ↦ S y + δ k * (N (y - v)) ^ 2
    have hS'_nn : ∀ y, 0 ≤ S' y := fun y ↦ add_nonneg (hInv.1 y) (by positivity)
    have hS'_cont : Continuous S' := hInv.2.1.add
      (continuous_const.mul ((hN_cont.comp (continuous_id.sub continuous_const)).pow 2))
    have hS'_v : S' v = S v := by simp [S', sub_self, hN_zero]
    have hbdd : ∀ y, (m : EReal) ≤ Φ y + (S' y : EReal) := fun y ↦
      (hm y).trans (by simpa using add_le_add (le_refl (Φ y)) (EReal.coe_nonneg.mpr (hS'_nn y)))
    have htop : Φ v + (S' v : EReal) ≠ ⊤ := by
      rw [hS'_v]; exact ne_of_lt (hInv.2.2.1.trans_lt (lt_top_iff_ne_top.mpr hy₀_top))
    obtain ⟨v', hv'_le, hv'_min⟩ :=
      exists_ereal_approx_min hbdd htop (η := β (k + 1)) (by dsimp [β]; positivity)
    rw [hS'_v] at hv'_le
    exact ⟨v', hv'_le, hS'_nn, hS'_cont, hv'_le.trans hInv.2.2.1, hv'_min⟩
  let st : (k : ℕ) → { p : Y × (Y → ℝ) // Inv k p.1 p.2 } := Nat.rec
    ⟨(y₀, fun _ ↦ 0), fun _ ↦ le_rfl, continuous_const, by simp,
      fun y ↦ by simpa [β] using hΦ_min y⟩
    fun k prev ↦ let h := hstep k prev.val.1 prev.val.2 prev.property
      ⟨(h.choose, fun y ↦ prev.val.2 y + δ k * (N (y - prev.val.1)) ^ 2), h.choose_spec.2⟩
  let v : ℕ → Y := fun k ↦ (st k).val.1; let S : ℕ → Y → ℝ := fun k ↦ (st k).val.2
  have hS_eq : ∀ k y, S k y = ∑ i ∈ Finset.range k, δ i * (N (y - v i)) ^ 2 := fun k y ↦ by
    induction k with | zero => rfl | succ k ih => rw [Finset.sum_range_succ, ← ih]
  have hv_decr : ∀ k, Φ (v (k + 1)) + (S (k + 1) (v (k + 1)) : EReal) ≤
      Φ (v k) + (S k (v k) : EReal) :=
    fun k ↦ (hstep k (st k).val.1 (st k).val.2 (st k).property).choose_spec.1
  have hv_anti : ∀ {k j}, k ≤ j → Φ (v j) + (S j (v j) : EReal) ≤
      Φ (v k) + (S k (v k) : EReal) := by
    intro k j hkj; induction hkj with
    | refl => exact le_rfl | step _ ih => exact (hv_decr _).trans ih
  have hv_step : ∀ k, N (v (k + 1) - v k) ≤ (lam / 2) * (1 / 2 : ℝ) ^ k := fun k ↦ by
    have hrew : Φ (v (k + 1)) + (S (k + 1) (v (k + 1)) : EReal) = Φ (v (k + 1)) +
        (S k (v (k + 1)) : EReal) + ((δ k * (N (v (k + 1) - v k)) ^ 2 : ℝ) : EReal) := by
      change Φ (v (k + 1)) + ((S k (v (k + 1)) + δ k * (N (v (k + 1) - v k)) ^ 2 : ℝ) : EReal) = _
      rw [EReal.coe_add, add_assoc]
    have ha_bot : Φ (v (k + 1)) + (S k (v (k + 1)) : EReal) ≠ ⊥ := ne_of_gt <|
      (EReal.bot_lt_coe m).trans_le ((hm _).trans (by
        simpa using add_le_add (le_refl (Φ (v (k +
          1)))) (EReal.coe_nonneg.mpr ((st k).property.1 _))))
    have ha_top : Φ (v (k + 1)) + (S k (v (k + 1)) : EReal) ≠ ⊤ := ne_of_lt <|
      ((le_add_of_nonneg_right (a := Φ (v (k + 1)) + (S k (v (k + 1)) : EReal))
          (EReal.coe_nonneg.mpr (mul_nonneg (hδ_pos k).le (sq_nonneg _)))).trans_eq hrew.symm
        |>.trans (st (k + 1)).property.2.2.1).trans_lt (lt_top_iff_ne_top.mpr hy₀_top)
    have hmul : δ k * (N (v (k + 1) - v k)) ^ 2 ≤ β k :=
      real_le_of_ereal_add_le ha_bot ha_top (hrew ▸ (hv_decr k).trans ((st k).property.2.2.2 (v (k +
        1))))
    have hsq : (N (v (k + 1) - v k)) ^ 2 ≤ ((lam / 2) * (1 / 2 : ℝ) ^ k) ^ 2 := by
      have hrat : β k / δ k = ((lam / 2) * (1 / 2 : ℝ) ^ k) ^ 2 := by
        dsimp [β, δ]; have hpow : (1 / 8 : ℝ) ^ k = (1 / 2 : ℝ) ^ k * ((1 / 2 : ℝ) ^ k) ^ 2 := by
          rw [← pow_mul, mul_comm k 2, pow_mul, ← mul_pow]; norm_num
        field_simp [hε.ne', hlam.ne']; rw [hpow]; ring
      rw [← hrat, le_div_iff₀' (hδ_pos k)]; exact hmul
    nlinarith [hN_nn (v (k + 1) - v k), show 0 ≤ (lam / 2) * (1 / 2 : ℝ) ^ k by positivity]
  obtain ⟨yBar, hyBar⟩ := cauchySeq_tendsto_of_complete <|
    cauchySeq_of_le_geometric (1 / 2) (lam / (2 * c₁)) (by norm_num) (f := v) fun k ↦ by
      rw [dist_comm, dist_eq_norm, div_mul_eq_mul_div, le_div_iff₀' (by positivity : 0 < 2 * c₁)]
      linarith [(hN_equiv _).1.trans (hv_step k)]
  have hN_tail : ∀ k, N (yBar - v k) ≤ lam * (1 / 2 : ℝ) ^ k := fun k ↦ by
    have hfin : ∀ j, N (v (k + j) - v k) ≤ lam * (1 / 2 : ℝ) ^ k * (1 - (1 / 2 : ℝ) ^ j) := by
      intro j; induction j with | zero => simp [hN_zero] | succ j ih =>
        have htri : N (v (k + j + 1) - v k) ≤
            N (v (k + j + 1) - v (k + j)) + N (v (k + j) - v k) := by
          simpa [sub_add_sub_cancel] using hN_add (v (k + j + 1) - v (k + j)) (v (k + j) - v k)
        have hstep' := hv_step (k + j); rw [pow_add] at hstep'; rw [← add_assoc, pow_succ]; linarith
    have hshift : Tendsto (fun j ↦ v (k + j)) atTop (𝓝 yBar) := by
      simpa [Function.comp_def, add_comm] using hyBar.comp (tendsto_add_atTop_nat k)
    exact le_of_tendsto
      ((hN_cont.comp (continuous_id.sub continuous_const)).continuousAt.tendsto.comp hshift)
      (Eventually.of_forall fun j ↦ (hfin j).trans (by
        nlinarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ j by positivity,
          show (0 : ℝ) ≤ lam * (1 / 2 : ℝ) ^ k by positivity]))
  have hψ_sum : ∀ y : Y, Summable fun k ↦ δ k * (N (y - v k)) ^ 2 := fun y ↦
    Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ by
      have hbd : N (y - v k) ≤ N (y - yBar) + lam := by
        have h1 : N (y - v k) ≤ N (y - yBar) + N (yBar - v k) := by
          simpa [sub_add_sub_cancel] using hN_add (y - yBar) (yBar - v k)
        have : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        nlinarith [hN_tail k]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hN_nn _) hbd 2) (hδ_pos k).le)
      ((summable_geometric_two.mul_left (4 * ε / lam ^ 2)).mul_right _)
  let ψ : Y → ℝ := fun y ↦ ∑' k, δ k * (N (y - v k)) ^ 2
  have hS_le_ψ : ∀ k y, S k y ≤ ψ y := fun k y ↦ by
    rw [hS_eq]; exact (hψ_sum y).sum_le_tsum (Finset.range k) fun _ _ ↦ by positivity
  have hS_tend : ∀ y, Tendsto (fun k ↦ S k y) atTop (𝓝 (ψ y)) := fun y ↦ by
    simp_rw [hS_eq]; exact (hψ_sum y).hasSum.tendsto_sum_nat
  have hbar_le : ∀ k, Φ yBar + (S k yBar : EReal) ≤ Φ (v k) + (S k (v k) : EReal) := fun k ↦
    ereal_lsc_add_cont_le hΦ_lsc hm (st k).property.1 (st k).property.2.1 hyBar fun j hj ↦ by
      have hSkj : S k (v j) ≤ S j (v j) := by
        rw [hS_eq, hS_eq]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hj) fun _ _ _ ↦ by positivity
      exact (add_le_add le_rfl (EReal.coe_le_coe_iff.mpr hSkj)).trans (hv_anti hj)
  have hΦ_ne_bot : ∀ y, Φ y ≠ ⊥ := fun y ↦ ne_of_gt <| (EReal.bot_lt_coe m).trans_le (hm y)
  have hbar_min : ∀ y : Y, Φ yBar + (ψ yBar : EReal) ≤ Φ y + (ψ y : EReal) := fun y ↦ by
    have hβ0 : Tendsto β atTop (𝓝 0) := by
      simpa [β] using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 8)
        (by norm_num)).const_mul ε
    exact ereal_add_tendsto_le (hΦ_ne_bot y) (hS_tend yBar)
      (by simpa using hβ0.const_add (ψ y)) fun k ↦ by
        rw [EReal.coe_add, ← add_assoc]
        exact (hbar_le k).trans (((st k).property.2.2.2 y).trans
          (add_le_add (add_le_add le_rfl (EReal.coe_le_coe_iff.mpr (hS_le_ψ k y))) le_rfl))
  have hbar_y₀ : Φ yBar + (ψ yBar : EReal) ≤ Φ y₀ := by
    simpa using ereal_add_tendsto_le (hΦ_ne_bot y₀) (hS_tend yBar)
      (tendsto_const_nhds (x :=
        (0 : ℝ))) fun k ↦ by simpa using (hbar_le k).trans (st k).property.2.2.1
  obtain ⟨hψ_deriv, hg_norm⟩ := borwein_preiss_hasFDerivAt hc₂ hε hlam hN_nn
    (fun z ↦ (hN_equiv z).2) hN_neg hN_add hN_diff hN_tail (hψ_sum yBar)
  exact ⟨yBar, ψ, _, by simpa [v, st] using hN_tail 0, tsum_nonneg fun k ↦ by positivity,
    hbar_y₀, hbar_min, hψ_deriv, hg_norm⟩

end BorweinPreiss

/-! ### Non-Vacuity Witnesses -/

section Witnesses

/-- Positive witness: `ℝ` is a nontrivial Asplund space. -/
theorem isAsplundSpace_real : IsAsplundSpace ℝ := isAsplundSpace_of_finiteDimensional

/-- Positive witness: `ℝ` admits an equivalent Fréchet-smooth norm via Kadec–Asplund renorming. -/
theorem exists_nontrivial_frechetSmooth_equiv_norm :
    ∃ (N : ℝ → ℝ) (c₁ c₂ : ℝ), 0 < c₁ ∧ 0 < c₂ ∧
      (∀ y : ℝ, c₁ * ‖y‖ ≤ N y ∧ N y ≤ c₂ * ‖y‖) ∧ N 0 = 0 ∧
      (∀ c : ℝ, ∀ y : ℝ, N (c • y) = |c| * N y) ∧ (∀ y₁ y₂ : ℝ, N (y₁ + y₂) ≤ N y₁ + N y₂) ∧
      (∀ y : ℝ, y ≠ 0 → DifferentiableAt ℝ N y) ∧
      (∀ y : ℝ, DifferentiableAt ℝ (fun z ↦ (N z) ^ 2) y) :=
  exists_frechetSmooth_equiv_norm_of_separableSpace_strongDual

/-- Negative witness: the Banach sequence space `ℓ¹(ℕ)` is not an Asplund space. -/
theorem not_isAsplundSpace_l1 : ¬ IsAsplundSpace (lp (fun _ : ℕ ↦ ℝ) 1) := by
  intro hAsp
  let e : ℕ → lp (fun _ : ℕ ↦ ℝ) 1 := fun n ↦ lp.single 1 n (1 : ℝ)
  let Y : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) 1) := (Submodule.span ℝ (Set.range e)).topologicalClosure
  have hY_dual_sep := hAsp Y (separableSpace_topologicalClosure_span_range e)
  have hsum_abs : ∀ y : lp (fun _ : ℕ ↦ ℝ) 1, HasSum (fun n ↦ |y n|) ‖y‖ := fun y ↦ by
    simpa [Real.norm_eq_abs] using lp.hasSum_norm (p := (1 : ENNReal)) (f := y) (by simp)
  have hmk : ∀ α : ℕ → Bool, ∃ f : StrongDual ℝ Y,
      ∀ y : Y, f y = ∑' n, (if α n then (1 : ℝ) else 0) * y.val n := fun α ↦ by
    have hpt : ∀ (y : Y) (n : ℕ), ‖(if α n then (1 : ℝ) else 0) * y.val n‖ ≤ |y.val n| :=
      fun y n ↦ by
      rw [Real.norm_eq_abs, abs_mul]; split_ifs <;> simp
    have hsum : ∀ y : Y, Summable fun n ↦ (if α n then (1 : ℝ) else 0) * y.val n := fun y ↦
      Summable.of_norm_bounded (hsum_abs y.val).summable (hpt y)
    have hbd : ∀ y : Y, ‖∑' n, (if α n then (1 : ℝ) else 0) * y.val n‖ ≤ 1 * ‖y‖ := fun y ↦ by
      rw [one_mul]; exact (norm_tsum_le_tsum_norm (hsum y).norm).trans <|
        ((hsum y).norm.tsum_le_tsum (hpt y)
          (hsum_abs y.val).summable).trans_eq (hsum_abs y.val).tsum_eq
    refine ⟨LinearMap.mkContinuous
      { toFun := fun y ↦ ∑' n, (if α n then (1 : ℝ) else 0) * y.val n
        map_add' := fun y₁ y₂ ↦ by
          rw [← (hsum y₁).tsum_add (hsum y₂)]; congr 1; ext n; simp [mul_add]
        map_smul' := fun c y ↦ by
          simp only [RingHom.id_apply, smul_eq_mul, ← tsum_mul_left]; congr 1; ext n
          simp only [Submodule.coe_smul_of_tower, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
          ring
      } 1 hbd, fun _ ↦ rfl⟩
  choose F hF using hmk
  refine not_separableSpace_of_separated_family zero_lt_one (F := F) (fun α β hne ↦ ?_) hY_dual_sep
  obtain ⟨n, hn⟩ : ∃ n, α n ≠ β n := by by_contra h; push Not at h; exact hne (funext h)
  let en : Y := ⟨e n, Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨n, rfl⟩)⟩
  have hen_norm : ‖en‖ = 1 := by
    change ‖e n‖ = 1; dsimp [e]; rw [lp.norm_single (by norm_num : (0 : ENNReal) < 1)]; norm_num
  have heval : ∀ γ : ℕ → Bool, F γ en = if γ n then 1 else 0 := fun γ ↦ by
    rw [hF γ en, tsum_eq_single n (fun k hk ↦ by
      simp [en, e, lp.single_apply, Pi.single_eq_of_ne hk])]; simp [en, e]
  have hgap : (1 : ℝ) = |(F α - F β) en| := by
    rw [sub_apply, heval α, heval β]
    cases hα : α n <;> cases hβ : β n <;> first | exact (hn (hα.trans hβ.symm)).elim | norm_num
  exact hgap.le.trans <| (abs_apply_le_opNorm (F α - F β) en).trans_eq
    (by rw [hen_norm, mul_one, dist_eq_norm])

end Witnesses

end VariationalAnalysis
