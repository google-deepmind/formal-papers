/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Normed.Field.Basic

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.NumberTheory.Padics.PadicNumbers

/-!
# Siskaki and Nestoridis–Thirios Generic Unboundedness Theorems

This module develops Siskaki's general dichotomy for pointwise norm-unboundedness loci of families
of maps `T : V → X → Y` on topological modules and topological vector spaces, together with the
`M = 1` Nestoridis–Thirios specialization, a homogeneous lower-bound criterion, and positive and
sharpness witnesses:

1. **Unconditional $G_\delta$ locus (`TopologicalSpace.isGδ_setOf_not_bddAbove_norm`)**: assuming
   only continuity of each coordinate map `f ↦ T f x`, the unboundedness locus
   `S = {f : V | ¬ BddAbove (Set.range fun x : X ↦ ‖T f x‖)}` equals
   `⋂ n : ℕ, ⋃ x : X, {f : V | (n : ℝ) < ‖T f x‖}` and is therefore a $G_\delta$ subset of `V`
   without any countability hypothesis on `X`, linearity on `T`, or Baire hypothesis on `V`.
2. **Density when nonempty (`TopologicalSpace.dense_setOf_not_bddAbove_of_nonempty`)**: on a
   topological module `V` over a topological semiring `𝕜`, under a subadditive difference bound
   `‖T (f - g) x‖ ≤ M * (‖T f x‖ + ‖T g x‖)` (`0 ≤ M`) and preservation of unboundedness under
   some null sequence `lam : ℕ → 𝕜` (`lam n → 0`), nonemptiness of `S` forces `Dense S`.
3. **Dichotomy and corollaries (`TopologicalSpace.empty_or_isGδ_and_dense_setOf_not_bddAbove`,
   `TopologicalSpace.nestoridisThirios_empty_or_isGδ_and_dense`,
   `TopologicalSpace.empty_or_isGδ_and_dense_of_smul_lower`)**: either `S = ∅` or `S` is both
   $G_\delta$ and dense in `V`; the scaling hypothesis follows whenever every nonzero scalar
   `c : 𝕜` satisfies a lower bound `δ * ‖T f x‖ ≤ ‖T (c • f) x‖` (`δ > 0`), using powers of a
   nonzero contracting scalar `0 < ‖ϖ‖ < 1`.
4. **Witnesses and sharpness**: `T f n = (n : ℝ) * f` on `ℝ` provides a positive witness;
   `T f n = (n : ℝ) * max (1 - |f|) 0` on `ℝ` shows dropping the subadditive difference bound
   invalidates density while preserving continuity, null-sequence scaling, and `S.Nonempty`; and
   `T f n = if ‖f‖ ≤ 1 then 0 else (n : ℝ)` on `ℚ_[2]` shows dropping the scalar dilation
   condition invalidates density while preserving continuity, the `M = 1` difference bound, and
   `S.Nonempty`.

## Main results

- `TopologicalSpace.isGδ_setOf_not_bddAbove_norm`: unconditional $G_\delta$ characterization of the
  pointwise norm-unboundedness locus.
- `TopologicalSpace.dense_setOf_not_bddAbove_of_nonempty`: density of a nonempty unboundedness locus
  under subadditive differences and null-sequence scaling.
- `TopologicalSpace.empty_or_isGδ_and_dense_setOf_not_bddAbove`,
  `TopologicalSpace.nestoridisThirios_empty_or_isGδ_and_dense`,
  `TopologicalSpace.empty_or_isGδ_and_dense_of_smul_lower`: Siskaki's dichotomy, the `M = 1`
  Nestoridis–Thirios specialization, and the homogeneous lower-bound criterion.
- `TopologicalSpace.isGδ_and_dense_setOf_not_bddAbove_mul_nat_real`,
  `TopologicalSpace.not_dense_setOf_not_bddAbove_sub_dropped_real`,
  `TopologicalSpace.exists_not_dense_setOf_not_bddAbove_without_subadd`,
  `TopologicalSpace.exists_not_dense_setOf_not_bddAbove_without_scale`: positive witness on `ℝ`
  and sharpness counterexamples separating the subadditive and scalar-dilation hypotheses.

## References

- W. Rudin, *Functional Analysis*, 2nd ed., McGraw-Hill, New York, 1991, ISBN 0-07-054236-8.
- N. Bourbaki, *Topological Vector Spaces. Chapters 1–5*, Springer-Verlag, Berlin, 1987,
  doi:10.1007/978-3-642-61715-7.
- Ş. Cobzaş and I. Muntean, *Condensation of singularities and divergence results in
  approximation theory*, J. Approx. Theory **31** (1981), no. 2, 138–153,
  doi:10.1016/0021-9045(81)90038-1.
* C. Pandis, *Some results of topological genericity*, arXiv:2309.15042 (2023) (source licensed
  under CC BY 4.0).
-/

public section

open Filter Set
open scoped Topology

namespace TopologicalSpace

/-! ### Unconditional $G_\delta$ locus and generic density -/

section SiskakiDichotomy

private lemma not_bddAbove_range_iff_forall_nat_lt {X : Type*} (g : X → ℝ) :
    ¬ BddAbove (Set.range g) ↔ ∀ n : ℕ, ∃ x : X, (n : ℝ) < g x := by
  rw [not_bddAbove_iff]
  refine ⟨fun h n ↦ ?_, fun h C ↦ ?_⟩
  · obtain ⟨y, ⟨x, rfl⟩, hy⟩ := h (n : ℝ)
    exact ⟨x, hy⟩
  · obtain ⟨n, hn⟩ := exists_nat_ge C
    obtain ⟨x, hx⟩ := h n
    exact ⟨g x, mem_range_self x, hn.trans_lt hx⟩

/-- For any family of maps `T : V → X → Y` into a seminormed additive commutative group such that
`f ↦ T f x` is continuous for every `x : X`, the unboundedness locus
`{f : V | ¬ BddAbove (Set.range fun x : X ↦ ‖T f x‖)}` is a $G_\delta$ subset of `V`. -/
theorem isGδ_setOf_not_bddAbove_norm {V X Y : Type*} [TopologicalSpace V]
    [SeminormedAddCommGroup Y] (T : V → X → Y)
    (hcont : ∀ x : X, Continuous fun f : V ↦ T f x) :
    IsGδ {f : V | ¬ BddAbove (Set.range fun x : X ↦ ‖T f x‖)} := by
  have heq :
      {f : V | ¬ BddAbove (Set.range fun x : X ↦ ‖T f x‖)} =
        ⋂ n : ℕ, ⋃ x : X, (fun f : V ↦ ‖T f x‖) ⁻¹' Set.Ioi (n : ℝ) := by
    ext f
    simp only [mem_ofPred_eq, mem_iInter, mem_iUnion, mem_preimage, mem_Ioi]
    exact not_bddAbove_range_iff_forall_nat_lt (fun x ↦ ‖T f x‖)
  rw [heq]
  exact IsGδ.iInter_of_isOpen fun n ↦ isOpen_iUnion fun x ↦ isOpen_Ioi.preimage (hcont x).norm

/-- Under subadditivity of differences `‖T (f - g) x‖ ≤ M * (‖T f x‖ + ‖T g x‖)` (`0 ≤ M`) and
unboundedness-preserving null-sequence scaling on a topological module `V` over a topological
semiring `𝕜`, if the unboundedness locus `{f : V | ¬ BddAbove (Set.range fun x : X ↦ ‖T f x‖)}` is
nonempty, then it is dense in `V`. -/
theorem dense_setOf_not_bddAbove_of_nonempty
    {𝕜 V X Y : Type*} [Semiring 𝕜] [TopologicalSpace 𝕜] [AddCommGroup V] [Module 𝕜 V]
    [TopologicalSpace V] [ContinuousAdd V] [ContinuousSMul 𝕜 V]
    [SeminormedAddCommGroup Y] (T : V → X → Y) (M : ℝ) (hM : 0 ≤ M)
    (hsub : ∀ f g : V, ∀ x : X, ‖T (f - g) x‖ ≤ M * (‖T f x‖ + ‖T g x‖))
    (hscale : ∀ f : V, ¬ BddAbove (Set.range fun x : X ↦ ‖T f x‖) →
      ∃ lam : ℕ → 𝕜, Filter.Tendsto lam atTop (𝓝 0) ∧
        ∀ n : ℕ, ¬ BddAbove (Set.range fun x : X ↦ ‖T (lam n • f) x‖))
    (hne : {f : V | ¬ BddAbove (Set.range fun x : X ↦ ‖T f x‖)}.Nonempty) :
    Dense {f : V | ¬ BddAbove (Set.range fun x : X ↦ ‖T f x‖)} := by
  let S : Set V := {f : V | ¬ BddAbove (Set.range fun x : X ↦ ‖T f x‖)}
  change Dense S
  -- Step 1: Pick a seed `h₀ ∈ S` and a null sequence `lam n → 0` keeping `lam n • h₀ ∈ S`.
  obtain ⟨h₀, hh₀⟩ := hne
  obtain ⟨lam, hlam_tendsto, hlam_mem⟩ := hscale h₀ hh₀
  refine dense_iff_inter_open.2 fun U hU hUne ↦ ?_
  obtain ⟨g, hgU⟩ := hUne
  by_cases hgS : g ∈ S
  · exact ⟨g, hgU, hgS⟩
  · -- Step 2: When `g ∉ S`, `g + lam n • h₀` enters `U` for large `n` and stays in `S` by `hsub`.
    obtain ⟨C, hC⟩ := not_not.1 hgS
    have htend : Filter.Tendsto (fun n : ℕ ↦ g + lam n • h₀) atTop (𝓝 g) := by
      have hsmul : Filter.Tendsto (fun n : ℕ ↦ lam n • h₀) atTop (𝓝 ((0 : 𝕜) • h₀)) :=
        hlam_tendsto.smul tendsto_const_nhds
      simpa only [zero_smul, add_zero] using tendsto_const_nhds.add hsmul
    obtain ⟨n, hnU⟩ := Filter.eventually_atTop.1 (htend (hU.mem_nhds hgU))
    refine ⟨g + lam n • h₀, hnU n le_rfl, fun hbdd ↦ hlam_mem n ?_⟩
    obtain ⟨D, hD⟩ := hbdd
    refine ⟨M * (D + C), ?_⟩
    rintro _ ⟨x, rfl⟩
    calc
      ‖T (lam n • h₀) x‖ = ‖T ((g + lam n • h₀) - g) x‖ := by
        rw [add_sub_cancel_left]
      _ ≤ M * (‖T (g + lam n • h₀) x‖ + ‖T g x‖) := hsub (g + lam n • h₀) g x
      _ ≤ M * (D + C) :=
        mul_le_mul_of_nonneg_left
          (add_le_add (hD (mem_range_self x)) (hC (mem_range_self x))) hM

/-- **Siskaki's dichotomy**: for any `T : V → X → Y` on a topological module `V` over a
topological semiring `𝕜` satisfying coordinatewise continuity, a subadditive difference bound
with constant `M ≥ 0`, and unboundedness-preserving null-sequence scaling, the unboundedness locus
`S = {f : V | ¬ BddAbove (Set.range fun x : X ↦ ‖T f x‖)}` is either empty or both $G_\delta$ and
dense in `V`. -/
theorem empty_or_isGδ_and_dense_setOf_not_bddAbove
    {𝕜 V X Y : Type*} [Semiring 𝕜] [TopologicalSpace 𝕜] [AddCommGroup V] [Module 𝕜 V]
    [TopologicalSpace V] [ContinuousAdd V] [ContinuousSMul 𝕜 V]
    [SeminormedAddCommGroup Y] (T : V → X → Y) (M : ℝ) (hM : 0 ≤ M)
    (hcont : ∀ x : X, Continuous fun f : V ↦ T f x)
    (hsub : ∀ f g : V, ∀ x : X, ‖T (f - g) x‖ ≤ M * (‖T f x‖ + ‖T g x‖))
    (hscale : ∀ f : V, ¬ BddAbove (Set.range fun x : X ↦ ‖T f x‖) →
      ∃ lam : ℕ → 𝕜, Filter.Tendsto lam atTop (𝓝 0) ∧
        ∀ n : ℕ, ¬ BddAbove (Set.range fun x : X ↦ ‖T (lam n • f) x‖)) :
    {f : V | ¬ BddAbove (Set.range fun x : X ↦ ‖T f x‖)} = ∅ ∨
      IsGδ {f : V | ¬ BddAbove (Set.range fun x : X ↦ ‖T f x‖)} ∧
        Dense {f : V | ¬ BddAbove (Set.range fun x : X ↦ ‖T f x‖)} := by
  rcases Set.eq_empty_or_nonempty {f : V | ¬ BddAbove (Set.range fun x : X ↦ ‖T f x‖)} with
    h | h
  · exact Or.inl h
  · exact Or.inr ⟨isGδ_setOf_not_bddAbove_norm T hcont,
      dense_setOf_not_bddAbove_of_nonempty T M hM hsub hscale h⟩

/-- **Nestoridis–Thirios dichotomy** ($M = 1$ specialization of
`empty_or_isGδ_and_dense_setOf_not_bddAbove`): under `‖T (f - g) x‖ ≤ ‖T f x‖ + ‖T g x‖`, the
unboundedness locus is either empty or both $G_\delta$ and dense in `V`. -/
theorem nestoridisThirios_empty_or_isGδ_and_dense
    {𝕜 V X Y : Type*} [Semiring 𝕜] [TopologicalSpace 𝕜] [AddCommGroup V] [Module 𝕜 V]
    [TopologicalSpace V] [ContinuousAdd V] [ContinuousSMul 𝕜 V]
    [SeminormedAddCommGroup Y] (T : V → X → Y)
    (hcont : ∀ x : X, Continuous fun f : V ↦ T f x)
    (hsub : ∀ f g : V, ∀ x : X, ‖T (f - g) x‖ ≤ ‖T f x‖ + ‖T g x‖)
    (hscale : ∀ f : V, ¬ BddAbove (Set.range fun x : X ↦ ‖T f x‖) →
      ∃ lam : ℕ → 𝕜, Filter.Tendsto lam atTop (𝓝 0) ∧
        ∀ n : ℕ, ¬ BddAbove (Set.range fun x : X ↦ ‖T (lam n • f) x‖)) :
    {f : V | ¬ BddAbove (Set.range fun x : X ↦ ‖T f x‖)} = ∅ ∨
      IsGδ {f : V | ¬ BddAbove (Set.range fun x : X ↦ ‖T f x‖)} ∧
        Dense {f : V | ¬ BddAbove (Set.range fun x : X ↦ ‖T f x‖)} :=
  empty_or_isGδ_and_dense_setOf_not_bddAbove T 1 zero_le_one hcont
    (fun f g x ↦ by simpa only [one_mul] using hsub f g x) hscale

/-- Homogeneous lower-bound criterion for Siskaki's dichotomy: if every nonzero scalar `c : 𝕜`
admits `δ > 0` with `δ * ‖T f x‖ ≤ ‖T (c • f) x‖` for all `f` and `x`, then powers `ϖ ^ n` of a
nonzero contracting element `0 < ‖ϖ‖ < 1` witness the scaling hypothesis, so the unboundedness
locus is either empty or both $G_\delta$ and dense in `V`. -/
theorem empty_or_isGδ_and_dense_of_smul_lower
    {𝕜 V X Y : Type*} [NontriviallyNormedField 𝕜] [AddCommGroup V] [Module 𝕜 V]
    [TopologicalSpace V] [ContinuousAdd V] [ContinuousSMul 𝕜 V]
    [SeminormedAddCommGroup Y] (T : V → X → Y) (M : ℝ) (hM : 0 ≤ M)
    (hcont : ∀ x : X, Continuous fun f : V ↦ T f x)
    (hsub : ∀ f g : V, ∀ x : X, ‖T (f - g) x‖ ≤ M * (‖T f x‖ + ‖T g x‖))
    (hlow : ∀ c : 𝕜, c ≠ 0 → ∃ δ > 0, ∀ (f : V) (x : X), δ * ‖T f x‖ ≤ ‖T (c • f) x‖) :
    {f : V | ¬ BddAbove (Set.range fun x : X ↦ ‖T f x‖)} = ∅ ∨
      IsGδ {f : V | ¬ BddAbove (Set.range fun x : X ↦ ‖T f x‖)} ∧
        Dense {f : V | ¬ BddAbove (Set.range fun x : X ↦ ‖T f x‖)} := by
  refine empty_or_isGδ_and_dense_setOf_not_bddAbove (𝕜 := 𝕜) T M hM hcont hsub fun f hf ↦ ?_
  obtain ⟨ϖ, hϖ_pos, hϖ_lt⟩ := NormedField.exists_norm_lt 𝕜 one_pos
  have hϖ_ne : ϖ ≠ 0 := norm_pos_iff.1 hϖ_pos
  refine ⟨fun n ↦ ϖ ^ n, ?_, fun n hbdd ↦ hf ?_⟩
  · rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa only [norm_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg ϖ) hϖ_lt
  · obtain ⟨δ, hδ, hδ_le⟩ := hlow (ϖ ^ n) (pow_ne_zero n hϖ_ne)
    obtain ⟨C, hC⟩ := hbdd
    refine ⟨C / δ, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact (le_div_iff₀' hδ).2 ((hδ_le f x).trans (hC (mem_range_self x)))

end SiskakiDichotomy

/-! ### Positive witness and sharpness counterexamples -/

section Witnesses

/-- Positive witness on `ℝ`: for `T f n = (n : ℝ) * f`, the unboundedness locus is nonempty,
$G_\delta$, and dense in `ℝ`. -/
theorem isGδ_and_dense_setOf_not_bddAbove_mul_nat_real :
    IsGδ {f : ℝ | ¬ BddAbove (Set.range fun n : ℕ ↦ ‖(n : ℝ) * f‖)} ∧
      Dense {f : ℝ | ¬ BddAbove (Set.range fun n : ℕ ↦ ‖(n : ℝ) * f‖)} := by
  have hdich := empty_or_isGδ_and_dense_of_smul_lower (𝕜 := ℝ)
    (fun (f : ℝ) (n : ℕ) ↦ (n : ℝ) * f) 1 zero_le_one
    (fun n ↦ continuous_const.mul continuous_id)
    (fun f g n ↦ by
      simp only [Real.norm_eq_abs, one_mul, mul_sub]
      exact abs_sub _ _)
    (fun c hc ↦ ⟨|c|, abs_pos.2 hc, fun f n ↦ by
      simp only [Real.norm_eq_abs, smul_eq_mul, ← abs_mul, mul_comm c, mul_assoc, le_refl]⟩)
  refine hdich.resolve_left fun hemp ↦ ?_
  have h1 : (1 : ℝ) ∈ {f : ℝ | ¬ BddAbove (Set.range fun n : ℕ ↦ ‖(n : ℝ) * f‖)} := by
    rintro ⟨C, hC⟩
    obtain ⟨n, hn⟩ := exists_nat_gt C
    have hle : (n : ℝ) ≤ C := by simpa [Real.norm_eq_abs] using hC (mem_range_self n)
    linarith
  rw [hemp] at h1
  exact h1

/-- Sharpness counterexample for dropping the subadditive difference bound: on `ℝ`,
`T f n = (n : ℝ) * max (1 - |f|) 0` is continuous in `f`, satisfies the null-sequence scaling
condition, and has nonempty unboundedness locus `(-1, 1)`, yet that locus is not dense in `ℝ`. -/
theorem not_dense_setOf_not_bddAbove_sub_dropped_real :
    (∀ n : ℕ, Continuous fun f : ℝ ↦ (n : ℝ) * max (1 - |f|) 0) ∧
      (∀ f : ℝ, ¬ BddAbove (Set.range fun n : ℕ ↦ ‖(n : ℝ) * max (1 - |f|) 0‖) →
        ∃ lam : ℕ → ℝ, Filter.Tendsto lam atTop (𝓝 0) ∧
          ∀ k : ℕ, ¬ BddAbove (Set.range fun n : ℕ ↦ ‖(n : ℝ) * max (1 - |lam k • f|) 0‖)) ∧
      {f : ℝ | ¬ BddAbove (Set.range fun n : ℕ ↦ ‖(n : ℝ) * max (1 - |f|) 0‖)}.Nonempty ∧
      ¬ Dense {f : ℝ | ¬ BddAbove (Set.range fun n : ℕ ↦ ‖(n : ℝ) * max (1 - |f|) 0‖)} := by
  let T : ℝ → ℕ → ℝ := fun f n ↦ (n : ℝ) * max (1 - |f|) 0
  let S : Set ℝ := {f : ℝ | ¬ BddAbove (Set.range fun n : ℕ ↦ ‖T f n‖)}
  -- Step 1: Identify the unboundedness locus as the open interval `(-1, 1)`.
  have hS_iff (f : ℝ) : f ∈ S ↔ |f| < 1 := by
    constructor
    · intro hf
      by_contra hle
      rw [not_lt] at hle
      have hmax : max (1 - |f|) 0 = 0 := max_eq_right (by linarith)
      refine hf ⟨0, ?_⟩
      rintro _ ⟨n, rfl⟩
      simp [T, hmax]
    · intro hf ⟨C, hC⟩
      have hpos : 0 < 1 - |f| := sub_pos.mpr hf
      have hmax : max (1 - |f|) 0 = 1 - |f| := max_eq_left hpos.le
      obtain ⟨n, hn⟩ := exists_nat_gt (C / (1 - |f|))
      have hle : (n : ℝ) * (1 - |f|) ≤ C := by
        have hmem := hC (mem_range_self n)
        have hnn : 0 ≤ (n : ℝ) * (1 - |f|) := mul_nonneg (Nat.cast_nonneg n) hpos.le
        simpa only [T, hmax, Real.norm_eq_abs, abs_of_nonneg hnn] using hmem
      have hlt : C < (n : ℝ) * (1 - |f|) := (div_lt_iff₀ hpos).1 hn
      linarith
  -- Step 2: Verify continuity, null-sequence invariance (`2⁻¹ ^ k`), `0 ∈ S`, and non-density.
  refine ⟨fun n ↦ continuous_const.mul ((continuous_const.sub continuous_abs).max continuous_const),
    fun f hf ↦ ?_, ⟨0, ?_⟩, fun hd ↦ ?_⟩
  · refine ⟨fun k ↦ (1 / 2 : ℝ) ^ k,
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num), fun k ↦ ?_⟩
    change f ∈ S at hf
    change ((1 / 2 : ℝ) ^ k • f) ∈ S
    have hf1 : |f| < 1 := (hS_iff f).1 hf
    refine (hS_iff ((1 / 2 : ℝ) ^ k • f)).2 ?_
    rw [smul_eq_mul, abs_mul, abs_of_nonneg (by positivity)]
    have hpow : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
    exact (mul_le_of_le_one_left (abs_nonneg f) hpow).trans_lt hf1
  · exact (hS_iff 0).2 (by simp)
  · obtain ⟨x, hx_open, hxS⟩ :=
      (dense_iff_inter_open.1 hd) (Set.Ioi (1 : ℝ)) isOpen_Ioi ⟨2, by norm_num⟩
    have hx_lt : |x| < 1 := (hS_iff x).1 hxS
    have hx_gt : 1 < x := hx_open
    linarith [le_abs_self x]

/-- Existential sharpness of the subadditive difference bound in
`TopologicalSpace.empty_or_isGδ_and_dense_setOf_not_bddAbove`. -/
theorem exists_not_dense_setOf_not_bddAbove_without_subadd :
    ∃ (𝕜 V X Y : Type) (_ : NontriviallyNormedField 𝕜) (_ : AddCommGroup V)
      (_ : Module 𝕜 V) (_ : TopologicalSpace V) (_ : ContinuousAdd V)
      (_ : ContinuousSMul 𝕜 V) (_ : SeminormedAddCommGroup Y) (T : V → X → Y),
      (∀ x : X, Continuous fun f : V ↦ T f x) ∧
      (∀ f : V, ¬ BddAbove (Set.range fun x : X ↦ ‖T f x‖) →
        ∃ lam : ℕ → 𝕜, Filter.Tendsto lam atTop (𝓝 0) ∧
          ∀ n : ℕ, ¬ BddAbove (Set.range fun x : X ↦ ‖T (lam n • f) x‖)) ∧
      {f : V | ¬ BddAbove (Set.range fun x : X ↦ ‖T f x‖)}.Nonempty ∧
      ¬ Dense {f : V | ¬ BddAbove (Set.range fun x : X ↦ ‖T f x‖)} :=
  ⟨ℝ, ℝ, ℕ, ℝ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, fun f n ↦ (n : ℝ) * max (1 - |f|) 0,
    not_dense_setOf_not_bddAbove_sub_dropped_real⟩

/-- Sharpness counterexample for dropping the scalar dilation condition: on the `2`-adic
numbers `ℚ_[2]` (a nontrivially normed topological vector space over itself),
`T f n = if ‖f‖ ≤ 1 then 0 else (n : ℝ)` satisfies coordinatewise continuity and the `M = 1`
subadditive difference bound, and has nonempty unboundedness locus `{f | 1 < ‖f‖}`, yet that
locus is disjoint from the open unit ball `closedBall 0 1` and hence not dense. -/
theorem exists_not_dense_setOf_not_bddAbove_without_scale :
    ∃ (𝕜 V X Y : Type) (_ : NontriviallyNormedField 𝕜) (_ : AddCommGroup V)
      (_ : Module 𝕜 V) (_ : TopologicalSpace V) (_ : ContinuousAdd V)
      (_ : ContinuousSMul 𝕜 V) (_ : SeminormedAddCommGroup Y) (T : V → X → Y),
      (∀ x : X, Continuous fun f : V ↦ T f x) ∧
      (∃ M : ℝ, 0 ≤ M ∧ ∀ f g : V, ∀ x : X, ‖T (f - g) x‖ ≤ M * (‖T f x‖ + ‖T g x‖)) ∧
      {f : V | ¬ BddAbove (Set.range fun x : X ↦ ‖T f x‖)}.Nonempty ∧
      ¬ Dense {f : V | ¬ BddAbove (Set.range fun x : X ↦ ‖T f x‖)} := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let T : ℚ_[2] → ℕ → ℝ := fun f n ↦ if ‖f‖ ≤ 1 then 0 else (n : ℝ)
  have hclopen : IsClopen {f : ℚ_[2] | ‖f‖ ≤ 1} := by
    simpa only [Metric.closedBall, dist_zero_right] using
      IsUltrametricDist.isClopen_closedBall (0 : ℚ_[2]) one_ne_zero
  refine ⟨ℚ_[2], ℚ_[2], ℕ, ℝ, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, T, ?_, ⟨1, zero_le_one, ?_⟩, ?_, ?_⟩
  · -- Step 1: Continuity follows because `{f | ‖f‖ ≤ 1}` is clopen, hence has empty frontier.
    intro n
    exact Continuous.if (fun f hf ↦ by simp [hclopen.frontier_eq] at hf)
      continuous_const continuous_const
  · -- Step 2: The `M = 1` subadditive bound follows from the ultrametric inequality.
    intro f g n
    rw [one_mul]
    by_cases hfg : ‖f - g‖ ≤ 1
    · have h0 : T (f - g) n = 0 := ite_eq_left hfg
      rw [h0, norm_zero]
      exact add_nonneg (norm_nonneg _) (norm_nonneg _)
    · have hlt : 1 < ‖f - g‖ := not_le.1 hfg
      have hmax : ‖f - g‖ ≤ max ‖f‖ ‖g‖ := by
        simpa only [dist_eq_norm, sub_zero, zero_sub, norm_neg] using
          IsUltrametricDist.dist_triangle_max f 0 g
      rcases lt_max_iff.1 (hlt.trans_le hmax) with hf | hg
      · have hfn : ¬ ‖f‖ ≤ 1 := not_le.2 hf
        simp only [T, ite_eq_right hfg, ite_eq_right hfn]
        exact le_add_of_nonneg_right (norm_nonneg _)
      · have hgn : ¬ ‖g‖ ≤ 1 := not_le.2 hg
        simp only [T, ite_eq_right hfg, ite_eq_right hgn]
        exact le_add_of_nonneg_left (norm_nonneg _)
  · -- Step 3: `2⁻¹ ∈ ℚ_[2]` witnesses nonemptiness of the unboundedness locus (`‖2⁻¹‖ = 2 > 1`).
    refine ⟨(2 : ℚ_[2])⁻¹, fun ⟨C, hC⟩ ↦ ?_⟩
    have h2 : ‖(2 : ℚ_[2])‖ = (2 : ℝ)⁻¹ := by simpa using Padic.norm_p (p := 2)
    have hnorm : ‖(2 : ℚ_[2])⁻¹‖ = 2 := by
      rw [norm_inv, h2]
      norm_num
    have hgt : ¬ ‖(2 : ℚ_[2])⁻¹‖ ≤ 1 := by linarith
    obtain ⟨n, hn⟩ := exists_nat_gt C
    have hmem : ‖T (2 : ℚ_[2])⁻¹ n‖ ≤ C := hC (mem_range_self n)
    simp only [T, ite_eq_right hgt, Real.norm_eq_abs, Nat.abs_cast] at hmem
    linarith
  · -- Step 4: The open unit ball `{f | ‖f‖ ≤ 1}` is nonempty (`0 ∈ ·`) and disjoint from the locus.
    intro hd
    obtain ⟨f, hf_ball, hf_unb⟩ :=
      (dense_iff_inter_open.1 hd) {f : ℚ_[2] | ‖f‖ ≤ 1} hclopen.isOpen ⟨0, by simp⟩
    refine hf_unb ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    have h0 : T f n = 0 := ite_eq_left hf_ball
    simp [h0]

end Witnesses

end TopologicalSpace
