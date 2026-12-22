module

public import PaperLib.Analysis.Calculus.FuzzyNumber.Defs

import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Goetschel–Voxman Reconstruction, Fuzzy Arithmetic, and Triangular Fuzzy Numbers

This module implements Goetschel–Voxman reconstruction (`PaperLib.FuzzyNumber.ofLevelBounds`) from
level endpoint functions `(u, v)` on `[0, 1]`, the crisp real embedding
`PaperLib.FuzzyNumber.crisp`, algebraic operations (`0`, `1`, `+`, `-`, `•`, `*`), iterated
sequence differences (`PaperLib.FuzzyNumber.seqDiff`), and triangular fuzzy numbers
(`PaperLib.FuzzyNumber.triangular`), together with exact endpoint formulas and linearity laws
proved under standard Lean axioms:

1. **Goetschel–Voxman reconstruction** (`PaperLib.FuzzyNumber.ofLevelBounds`): constructs a
   `PaperLib.FuzzyNumber` from monotone/antitone, left-continuous on `(0, 1]`, right-continuous at
   `0` endpoint functions `u ≤ v` on `[0, 1]`, recovering `levelSet`, `lower`, and `upper` on
   `[0, 1]`.
2. **Crisp embedding** (`PaperLib.FuzzyNumber.crisp`): embeds `ℝ` into `PaperLib.FuzzyNumber` as
   indicator functions, preserving `0`, `1`, `+`, unary `-`, `-`, `•`, and `*`.
3. **Fuzzy arithmetic and difference linearity**: establishes
   `AddCommMonoid PaperLib.FuzzyNumber`, `DistribMulAction ℝ PaperLib.FuzzyNumber`, multiplication
   `Mul PaperLib.FuzzyNumber`, the full-`ℝ` difference-operator identities
   `PaperLib.FuzzyNumber.smul_sub` and `PaperLib.FuzzyNumber.add_sub_add_comm`, and iterated
   sequence-difference linearity `PaperLib.FuzzyNumber.seqDiff_add` and
   `PaperLib.FuzzyNumber.seqDiff_smul`.
4. **Triangular fuzzy numbers** (`PaperLib.FuzzyNumber.triangular`): closed-form arithmetic and
   identification with `FuzzySet.triangularMembership` when `a < b < c`.

## Main definitions

- `PaperLib.FuzzyNumber.ofLevelBounds`, `PaperLib.FuzzyNumber.IsGoetschelVoxmanPair`:
  Goetschel–Voxman reconstruction from level-endpoint pairs and admissibility predicate.
- `PaperLib.FuzzyNumber.crisp`, `PaperLib.FuzzyNumber.triangular`: crisp real embedding and
  triangular fuzzy numbers.
- `PaperLib.FuzzyNumber.instZero`, `PaperLib.FuzzyNumber.instOne`,
  `PaperLib.FuzzyNumber.instAdd`, `PaperLib.FuzzyNumber.instSMul`, `PaperLib.FuzzyNumber.instNeg`,
  `PaperLib.FuzzyNumber.instSub`, `PaperLib.FuzzyNumber.instMul`, `PaperLib.FuzzyNumber.seqDiff`:
  levelwise fuzzy arithmetic operations and sequence difference operator.

## Main results

- `PaperLib.FuzzyNumber.levelSet_ofLevelBounds`, `PaperLib.FuzzyNumber.lower_ofLevelBounds`,
  `PaperLib.FuzzyNumber.upper_ofLevelBounds`, `PaperLib.FuzzyNumber.isGoetschelVoxmanPair`,
  `PaperLib.FuzzyNumber.existsUnique_of_isGoetschelVoxmanPair`.
- `PaperLib.FuzzyNumber.instAddCommMonoid`, `PaperLib.FuzzyNumber.instDistribMulAction`,
  `PaperLib.FuzzyNumber.instMulActionWithZero`, `PaperLib.FuzzyNumber.add_smul_of_nonneg`,
  `PaperLib.FuzzyNumber.instNontrivial`, `PaperLib.FuzzyNumber.exists_not_exists_add_eq_zero`.
- `PaperLib.FuzzyNumber.crisp_apply`, `PaperLib.FuzzyNumber.crisp_injective`,
  `PaperLib.FuzzyNumber.crisp_add`, `PaperLib.FuzzyNumber.crisp_neg`,
  `PaperLib.FuzzyNumber.crisp_sub`, `PaperLib.FuzzyNumber.crisp_smul`,
  `PaperLib.FuzzyNumber.crisp_mul`.
- `PaperLib.FuzzyNumber.smul_sub`, `PaperLib.FuzzyNumber.add_sub_add_comm`,
  `PaperLib.FuzzyNumber.seqDiff_add`, `PaperLib.FuzzyNumber.seqDiff_smul`.
- `PaperLib.FuzzyNumber.triangular_add`, `PaperLib.FuzzyNumber.triangular_neg`,
  `PaperLib.FuzzyNumber.triangular_sub`, `PaperLib.FuzzyNumber.triangular_smul_of_nonneg`,
  `PaperLib.FuzzyNumber.triangular_smul_of_nonpos`,
  `PaperLib.FuzzyNumber.triangular_apply_of_lt`.

## References

- R. Goetschel and W. Voxman, *Elementary fuzzy calculus*, Fuzzy Sets and Systems 18 (1986),
  31–43, doi:10.1016/0165-0114(86)90026-6.
- P. Diamond and P. Kloeden, *Metric Spaces of Fuzzy Sets: Theory and Applications*, World
  Scientific, 1994, doi:10.1142/2326.
* Hıfsı Altınok, Damla Yağdıran, *Lacunary statistical convergence of order beta in difference
  sequences of fuzzy numbers*, arXiv:1509.04529 (2015) (source licensed under CC BY 4.0).
-/

public section

open Filter
open scoped Topology

namespace PaperLib

namespace FuzzyNumber

section GoetschelVoxman

private noncomputable def gvFun (u v : ℝ → ℝ) (t : ℝ) : ℝ :=
  sSup ({(0 : ℝ)} ∪ {α : ℝ | α ∈ Set.Icc (0 : ℝ) 1 ∧ u α ≤ t ∧ t ≤ v α})

private lemma gvFun_mem_Icc (u v : ℝ → ℝ) (t : ℝ) : 0 ≤ gvFun u v t ∧ gvFun u v t ≤ 1 := by
  let S : Set ℝ := {(0 : ℝ)} ∪ {α : ℝ | α ∈ Set.Icc (0 : ℝ) 1 ∧ u α ≤ t ∧ t ≤ v α}
  have hne : S.Nonempty := ⟨0, Or.inl rfl⟩
  have hbdd : BddAbove S := ⟨1, fun α hα ↦ by
    rcases hα with rfl | ⟨hα, _⟩
    · exact zero_le_one
    · exact hα.2⟩
  refine ⟨le_csSup hbdd (Or.inl rfl), csSup_le hne fun α hα ↦ ?_⟩
  rcases hα with rfl | ⟨hα, _⟩
  · exact zero_le_one
  · exact hα.2

private lemma gvFun_le_iff {u v : ℝ → ℝ}
    (hu_mono : MonotoneOn u (Set.Icc (0 : ℝ) 1))
    (hv_anti : AntitoneOn v (Set.Icc (0 : ℝ) 1))
    (hu_left : ∀ α ∈ Set.Ioc (0 : ℝ) 1, Tendsto u (𝓝[<] α) (𝓝 (u α)))
    (hv_left : ∀ α ∈ Set.Ioc (0 : ℝ) 1, Tendsto v (𝓝[<] α) (𝓝 (v α)))
    {α t : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) :
    α ≤ gvFun u v t ↔ u α ≤ t ∧ t ≤ v α := by
  let S : Set ℝ := {(0 : ℝ)} ∪ {β : ℝ | β ∈ Set.Icc (0 : ℝ) 1 ∧ u β ≤ t ∧ t ≤ v β}
  have hbdd : BddAbove S := ⟨1, fun β hβ ↦ by
    rcases hβ with rfl | ⟨hβ, _⟩
    · exact zero_le_one
    · exact hβ.2⟩
  constructor
  · intro hle
    have hbounds : ∀ β ∈ Set.Ioo (0 : ℝ) α, u β ≤ t ∧ t ≤ v β := by
      intro β hβ
      have hne : S.Nonempty := ⟨0, Or.inl rfl⟩
      obtain ⟨γ, hγS, hβγ⟩ := exists_lt_of_lt_csSup hne (hβ.2.trans_le hle)
      rcases hγS with rfl | ⟨hγIcc, hγu, hγv⟩
      · exact (lt_asymm hβ.1 hβγ).elim
      · have hβIcc : β ∈ Set.Icc (0 : ℝ) 1 := ⟨hβ.1.le, hβ.2.le.trans hα.2⟩
        exact ⟨(hu_mono hβIcc hγIcc hβγ.le).trans hγu,
          hγv.trans (hv_anti hβIcc hγIcc hβγ.le)⟩
    have hmem_nhds : Set.Ioo (0 : ℝ) α ∈ 𝓝[<] α := Ioo_mem_nhdsLT hα.1
    refine ⟨le_of_tendsto (hu_left α hα) ?_, ge_of_tendsto (hv_left α hα) ?_⟩
    · filter_upwards [hmem_nhds] with β hβ; exact (hbounds β hβ).1
    · filter_upwards [hmem_nhds] with β hβ; exact (hbounds β hβ).2
  · intro ht
    exact le_csSup hbdd (Or.inr ⟨Set.Ioc_subset_Icc_self hα, ht⟩)

private lemma alphaCut_zero_gvFun {u v : ℝ → ℝ}
    (huv : ∀ α ∈ Set.Icc (0 : ℝ) 1, u α ≤ v α)
    (hu_mono : MonotoneOn u (Set.Icc (0 : ℝ) 1))
    (hv_anti : AntitoneOn v (Set.Icc (0 : ℝ) 1))
    (hu_left : ∀ α ∈ Set.Ioc (0 : ℝ) 1, Tendsto u (𝓝[<] α) (𝓝 (u α)))
    (hv_left : ∀ α ∈ Set.Ioc (0 : ℝ) 1, Tendsto v (𝓝[<] α) (𝓝 (v α)))
    (hu_right : Tendsto u (𝓝[>] (0 : ℝ)) (𝓝 (u 0)))
    (hv_right : Tendsto v (𝓝[>] (0 : ℝ)) (𝓝 (v 0)))
    (hconv : FuzzySet.IsConvexFuzzySet (gvFun u v) Set.univ) :
    FuzzySet.alphaCut (gvFun u v) Set.univ 0 = Set.Icc (u 0) (v 0) := by
  rw [FuzzySet.alphaCut_zero]
  refine Set.Subset.antisymm ?_ ?_
  · refine isClosed_Icc.closure_subset_iff.mpr fun t ht ↦ ?_
    rcases FuzzySet.mem_fuzzySupport.mp ht with ⟨_, hpos⟩
    have hle1 : gvFun u v t ≤ 1 := (gvFun_mem_Icc u v t).2
    have hmem : t ∈ Set.Icc (u (gvFun u v t)) (v (gvFun u v t)) :=
      (gvFun_le_iff hu_mono hv_anti hu_left hv_left ⟨hpos, hle1⟩).mp le_rfl
    have h0Icc : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have hgIcc : gvFun u v t ∈ Set.Icc (0 : ℝ) 1 := ⟨hpos.le, hle1⟩
    exact ⟨(hu_mono h0Icc hgIcc hpos.le).trans hmem.1,
      hmem.2.trans (hv_anti h0Icc hgIcc hpos.le)⟩
  · have hmem_nhds : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT zero_lt_one
    have hu0 : u 0 ∈ closure (FuzzySet.fuzzySupport (gvFun u v) Set.univ) := by
      refine isClosed_closure.mem_of_tendsto hu_right ?_
      filter_upwards [hmem_nhds] with β hβ
      refine subset_closure ⟨Set.mem_univ _, hβ.1.trans_le ?_⟩
      exact (gvFun_le_iff hu_mono hv_anti hu_left hv_left ⟨hβ.1, hβ.2.le⟩).mpr
        ⟨le_rfl, huv β ⟨hβ.1.le, hβ.2.le⟩⟩
    have hv0 : v 0 ∈ closure (FuzzySet.fuzzySupport (gvFun u v) Set.univ) := by
      refine isClosed_closure.mem_of_tendsto hv_right ?_
      filter_upwards [hmem_nhds] with β hβ
      refine subset_closure ⟨Set.mem_univ _, hβ.1.trans_le ?_⟩
      exact (gvFun_le_iff hu_mono hv_anti hu_left hv_left ⟨hβ.1, hβ.2.le⟩).mpr
        ⟨huv β ⟨hβ.1.le, hβ.2.le⟩, le_rfl⟩
    have hconv0 : Convex ℝ (closure (FuzzySet.fuzzySupport (gvFun u v) Set.univ)) := by
      rw [← FuzzySet.alphaCut_zero]
      exact FuzzySet.convex_alphaCut convex_univ hconv 0
    have hseg := hconv0.segment_subset hu0 hv0
    rwa [segment_eq_Icc (huv 0 ⟨le_rfl, zero_le_one⟩)] at hseg

/-- Goetschel–Voxman reconstruction: given lower and upper endpoint functions `u, v : ℝ → ℝ` on
`Set.Icc 0 1` satisfying `u α ≤ v α`, monotonicity of `u`, antitonicity of `v`, left-continuity
on `Set.Ioc 0 1`, and right-continuity at `0`, produces a `FuzzyNumber` whose `α`-level set is
`Set.Icc (u α) (v α)` for every `α ∈ Set.Icc 0 1`. -/
noncomputable def ofLevelBounds (u v : ℝ → ℝ)
    (huv : ∀ α ∈ Set.Icc (0 : ℝ) 1, u α ≤ v α)
    (hu_mono : MonotoneOn u (Set.Icc (0 : ℝ) 1))
    (hv_anti : AntitoneOn v (Set.Icc (0 : ℝ) 1))
    (hu_left : ∀ α ∈ Set.Ioc (0 : ℝ) 1, Tendsto u (𝓝[<] α) (𝓝 (u α)))
    (hv_left : ∀ α ∈ Set.Ioc (0 : ℝ) 1, Tendsto v (𝓝[<] α) (𝓝 (v α)))
    (hu_right : Tendsto u (𝓝[>] (0 : ℝ)) (𝓝 (u 0)))
    (hv_right : Tendsto v (𝓝[>] (0 : ℝ)) (𝓝 (v 0))) : FuzzyNumber :=
  have hsuper : ∀ c : ℝ,
      {t : ℝ | t ∈ (Set.univ : Set ℝ) ∧ c ≤ gvFun u v t} =
        if c ≤ 0 then Set.univ else if c ≤ 1 then Set.Icc (u c) (v c) else ∅ := fun c ↦ by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_univ, true_and]
    split_ifs with hc0 hc1
    · simp only [Set.mem_univ, iff_true]
      exact hc0.trans (gvFun_mem_Icc u v t).1
    · exact gvFun_le_iff hu_mono hv_anti hu_left hv_left ⟨not_le.mp hc0, hc1⟩
    · simp only [Set.mem_empty_iff_false, iff_false, not_le]
      exact (gvFun_mem_Icc u v t).2.trans_lt (not_le.mp hc1)
  have hconv : FuzzySet.IsConvexFuzzySet (gvFun u v) Set.univ := by
    rw [FuzzySet.isConvexFuzzySet_iff_forall_convex_superlevel convex_univ]
    intro c
    rw [hsuper c]
    split_ifs
    · exact convex_univ
    · exact convex_Icc _ _
    · exact convex_empty
  { toFun := gvFun u v
    unitInterval' := ⟨fun t _ ↦ gvFun_mem_Icc u v t⟩
    normal' := ⟨u 1, le_antisymm (gvFun_mem_Icc u v (u 1)).2
      ((gvFun_le_iff hu_mono hv_anti hu_left hv_left ⟨zero_lt_one, le_rfl⟩).mpr
        ⟨le_rfl, huv 1 ⟨zero_le_one, le_rfl⟩⟩)⟩
    convex' := hconv
    upperSemicontinuous' := by
      rw [upperSemicontinuous_iff_isClosed_preimage]
      intro c
      have hpre : gvFun u v ⁻¹' Set.Ici c =
          {t : ℝ | t ∈ (Set.univ : Set ℝ) ∧ c ≤ gvFun u v t} := by ext t; simp
      rw [hpre, hsuper c]
      split_ifs
      · exact isClosed_univ
      · exact isClosed_Icc
      · exact isClosed_empty
    compactZeroCut' := by
      rw [alphaCut_zero_gvFun huv hu_mono hv_anti hu_left hv_left hu_right hv_right hconv]
      exact isCompact_Icc }

private lemma ofLevelBounds_coe (u v : ℝ → ℝ)
    (huv : ∀ α ∈ Set.Icc (0 : ℝ) 1, u α ≤ v α)
    (hu_mono : MonotoneOn u (Set.Icc (0 : ℝ) 1))
    (hv_anti : AntitoneOn v (Set.Icc (0 : ℝ) 1))
    (hu_left : ∀ α ∈ Set.Ioc (0 : ℝ) 1, Tendsto u (𝓝[<] α) (𝓝 (u α)))
    (hv_left : ∀ α ∈ Set.Ioc (0 : ℝ) 1, Tendsto v (𝓝[<] α) (𝓝 (v α)))
    (hu_right : Tendsto u (𝓝[>] (0 : ℝ)) (𝓝 (u 0)))
    (hv_right : Tendsto v (𝓝[>] (0 : ℝ)) (𝓝 (v 0))) :
    ⇑(ofLevelBounds u v huv hu_mono hv_anti hu_left hv_left hu_right hv_right) = gvFun u v := rfl

/-- For every `α ∈ Set.Icc 0 1`, the `α`-level set of `ofLevelBounds u v ...` is
`Set.Icc (u α) (v α)`. -/
@[simp]
theorem levelSet_ofLevelBounds {u v : ℝ → ℝ}
    {huv : ∀ α ∈ Set.Icc (0 : ℝ) 1, u α ≤ v α}
    {hu_mono : MonotoneOn u (Set.Icc (0 : ℝ) 1)}
    {hv_anti : AntitoneOn v (Set.Icc (0 : ℝ) 1)}
    {hu_left : ∀ α ∈ Set.Ioc (0 : ℝ) 1, Tendsto u (𝓝[<] α) (𝓝 (u α))}
    {hv_left : ∀ α ∈ Set.Ioc (0 : ℝ) 1, Tendsto v (𝓝[<] α) (𝓝 (v α))}
    {hu_right : Tendsto u (𝓝[>] (0 : ℝ)) (𝓝 (u 0))}
    {hv_right : Tendsto v (𝓝[>] (0 : ℝ)) (𝓝 (v 0))}
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    (ofLevelBounds u v huv hu_mono hv_anti hu_left hv_left hu_right hv_right).levelSet α =
      Set.Icc (u α) (v α) := by
  by_cases hα0 : 0 < α
  · rw [levelSet_of_pos _ hα0, ofLevelBounds_coe]
    ext t
    exact gvFun_le_iff hu_mono hv_anti hu_left hv_left ⟨hα0, hα.2⟩
  · obtain rfl : α = 0 := le_antisymm (not_lt.mp hα0) hα.1
    rw [levelSet_zero, ← FuzzySet.alphaCut_zero, ofLevelBounds_coe]
    exact alphaCut_zero_gvFun huv hu_mono hv_anti hu_left hv_left hu_right hv_right
      (ofLevelBounds u v huv hu_mono hv_anti hu_left hv_left hu_right hv_right).isConvexFuzzySet

/-- Interval characterization of `levelSet` for `ofLevelBounds` given separate `0 ≤ α` and
`α ≤ 1` hypotheses. -/
theorem levelSet_ofLevelBounds_eq_Icc {u v : ℝ → ℝ}
    {huv : ∀ α ∈ Set.Icc (0 : ℝ) 1, u α ≤ v α}
    {hu_mono : MonotoneOn u (Set.Icc (0 : ℝ) 1)}
    {hv_anti : AntitoneOn v (Set.Icc (0 : ℝ) 1)}
    {hu_left : ∀ α ∈ Set.Ioc (0 : ℝ) 1, Tendsto u (𝓝[<] α) (𝓝 (u α))}
    {hv_left : ∀ α ∈ Set.Ioc (0 : ℝ) 1, Tendsto v (𝓝[<] α) (𝓝 (v α))}
    {hu_right : Tendsto u (𝓝[>] (0 : ℝ)) (𝓝 (u 0))}
    {hv_right : Tendsto v (𝓝[>] (0 : ℝ)) (𝓝 (v 0))}
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) :
    (ofLevelBounds u v huv hu_mono hv_anti hu_left hv_left hu_right hv_right).levelSet α =
      Set.Icc (u α) (v α) :=
  levelSet_ofLevelBounds ⟨hα₀, hα₁⟩

/-- For every `α ∈ Set.Icc 0 1`, the lower endpoint of `ofLevelBounds u v ...` is `u α`. -/
@[simp]
theorem lower_ofLevelBounds {u v : ℝ → ℝ}
    {huv : ∀ α ∈ Set.Icc (0 : ℝ) 1, u α ≤ v α}
    {hu_mono : MonotoneOn u (Set.Icc (0 : ℝ) 1)}
    {hv_anti : AntitoneOn v (Set.Icc (0 : ℝ) 1)}
    {hu_left : ∀ α ∈ Set.Ioc (0 : ℝ) 1, Tendsto u (𝓝[<] α) (𝓝 (u α))}
    {hv_left : ∀ α ∈ Set.Ioc (0 : ℝ) 1, Tendsto v (𝓝[<] α) (𝓝 (v α))}
    {hu_right : Tendsto u (𝓝[>] (0 : ℝ)) (𝓝 (u 0))}
    {hv_right : Tendsto v (𝓝[>] (0 : ℝ)) (𝓝 (v 0))}
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    (ofLevelBounds u v huv hu_mono hv_anti hu_left hv_left hu_right hv_right).lower α = u α := by
  rw [lower_def, levelSet_ofLevelBounds hα, csInf_Icc (huv α hα)]

/-- For every `α ∈ Set.Icc 0 1`, the upper endpoint of `ofLevelBounds u v ...` is `v α`. -/
@[simp]
theorem upper_ofLevelBounds {u v : ℝ → ℝ}
    {huv : ∀ α ∈ Set.Icc (0 : ℝ) 1, u α ≤ v α}
    {hu_mono : MonotoneOn u (Set.Icc (0 : ℝ) 1)}
    {hv_anti : AntitoneOn v (Set.Icc (0 : ℝ) 1)}
    {hu_left : ∀ α ∈ Set.Ioc (0 : ℝ) 1, Tendsto u (𝓝[<] α) (𝓝 (u α))}
    {hv_left : ∀ α ∈ Set.Ioc (0 : ℝ) 1, Tendsto v (𝓝[<] α) (𝓝 (v α))}
    {hu_right : Tendsto u (𝓝[>] (0 : ℝ)) (𝓝 (u 0))}
    {hv_right : Tendsto v (𝓝[>] (0 : ℝ)) (𝓝 (v 0))}
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    (ofLevelBounds u v huv hu_mono hv_anti hu_left hv_left hu_right hv_right).upper α = v α := by
  rw [upper_def, levelSet_ofLevelBounds hα, csSup_Icc (huv α hα)]

/-- The Goetschel–Voxman endpoint conditions on a pair of functions `u, v : ℝ → ℝ` over `[0, 1]`:
`u` is monotone on `[0, 1]`, `v` is antitone on `[0, 1]`, `u 1 ≤ v 1`, both `u` and `v` are
left-continuous at every `α ∈ (0, 1]`, and both are right-continuous at `0`. -/
@[expose]
def IsGoetschelVoxmanPair (u v : ℝ → ℝ) : Prop :=
  MonotoneOn u (Set.Icc (0 : ℝ) 1) ∧
    AntitoneOn v (Set.Icc (0 : ℝ) 1) ∧
    u 1 ≤ v 1 ∧
    (∀ α ∈ Set.Ioc (0 : ℝ) 1, Tendsto u (𝓝[<] α) (𝓝 (u α))) ∧
    (∀ α ∈ Set.Ioc (0 : ℝ) 1, Tendsto v (𝓝[<] α) (𝓝 (v α))) ∧
    Tendsto u (𝓝[>] (0 : ℝ)) (𝓝 (u 0)) ∧
    Tendsto v (𝓝[>] (0 : ℝ)) (𝓝 (v 0))

/-- Definitional unfolding of `FuzzyNumber.IsGoetschelVoxmanPair`. -/
lemma isGoetschelVoxmanPair_def (u v : ℝ → ℝ) :
    IsGoetschelVoxmanPair u v =
      (MonotoneOn u (Set.Icc (0 : ℝ) 1) ∧
        AntitoneOn v (Set.Icc (0 : ℝ) 1) ∧
        u 1 ≤ v 1 ∧
        (∀ α ∈ Set.Ioc (0 : ℝ) 1, Tendsto u (𝓝[<] α) (𝓝 (u α))) ∧
        (∀ α ∈ Set.Ioc (0 : ℝ) 1, Tendsto v (𝓝[<] α) (𝓝 (v α))) ∧
        Tendsto u (𝓝[>] (0 : ℝ)) (𝓝 (u 0)) ∧
        Tendsto v (𝓝[>] (0 : ℝ)) (𝓝 (v 0))) := rfl

/-- Pointwise ordering `u α ≤ v α` on `[0, 1]` from `IsGoetschelVoxmanPair u v`. -/
theorem IsGoetschelVoxmanPair.le {u v : ℝ → ℝ} (h : IsGoetschelVoxmanPair u v)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) : u α ≤ v α :=
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  (h.1 hα h1 hα.2).trans (h.2.2.1.trans (h.2.1 hα h1 hα.2))

/-- **Goetschel–Voxman theorem (forward direction)**: for every fuzzy number `X : FuzzyNumber`,
`(X.lower, X.upper)` satisfies `FuzzyNumber.IsGoetschelVoxmanPair`. -/
theorem isGoetschelVoxmanPair (X : FuzzyNumber) : IsGoetschelVoxmanPair X.lower X.upper :=
  ⟨fun _ _ _ hβ hαβ ↦ X.lower_le_lower_of_le hαβ hβ.2,
    fun _ _ _ hβ hαβ ↦ X.upper_le_upper_of_le hαβ hβ.2,
    X.lower_le_upper le_rfl,
    fun _ hα ↦ X.tendsto_lower_nhdsLT hα,
    fun _ hα ↦ X.tendsto_upper_nhdsLT hα,
    X.tendsto_lower_nhdsGT_zero,
    X.tendsto_upper_nhdsGT_zero⟩

/-- **Goetschel–Voxman characterization theorem**: for every Goetschel–Voxman endpoint pair
`(u, v)`, there exists a unique `X : FuzzyNumber` with `X.lower α = u α` and `X.upper α = v α`
for all `α ∈ Set.Icc 0 1`. -/
theorem existsUnique_of_isGoetschelVoxmanPair {u v : ℝ → ℝ} (h : IsGoetschelVoxmanPair u v) :
    ∃! X : FuzzyNumber, ∀ α ∈ Set.Icc (0 : ℝ) 1, X.lower α = u α ∧ X.upper α = v α := by
  rcases h with ⟨hu_mono, hv_anti, huv1, hu_left, hv_left, hu_right, hv_right⟩
  have huv : ∀ α ∈ Set.Icc (0 : ℝ) 1, u α ≤ v α := fun α hα ↦
    IsGoetschelVoxmanPair.le ⟨hu_mono, hv_anti, huv1, hu_left, hv_left, hu_right, hv_right⟩ hα
  refine ⟨ofLevelBounds u v huv hu_mono hv_anti hu_left hv_left hu_right hv_right,
    fun α hα ↦ ⟨lower_ofLevelBounds hα,
      upper_ofLevelBounds hα⟩,
    fun Y hY ↦ ext_bounds fun α hα ↦ ?_⟩
  rw [(hY α hα).1, (hY α hα).2, lower_ofLevelBounds hα,
    upper_ofLevelBounds hα]
  exact ⟨rfl, rfl⟩

end GoetschelVoxman

section Crisp

/-- The crisp fuzzy number `crisp r` corresponding to a real number `r : ℝ`, with constant level
bounds `u = v = fun _ ↦ r`. -/
noncomputable def crisp (r : ℝ) : FuzzyNumber :=
  ofLevelBounds (fun _ ↦ r) (fun _ ↦ r)
    (fun _ _ ↦ le_rfl)
    (by intro _ _ _ _ _; exact le_rfl)
    (by intro _ _ _ _ _; exact le_rfl)
    (fun _ _ ↦ tendsto_const_nhds)
    (fun _ _ ↦ tendsto_const_nhds)
    tendsto_const_nhds
    tendsto_const_nhds

/-- Pointwise evaluation of a crisp fuzzy number: `crisp r t = 1` if `t = r` and `0` otherwise. -/
theorem crisp_apply (r t : ℝ) : crisp r t = if t = r then 1 else 0 := by
  change gvFun (fun _ ↦ r) (fun _ ↦ r) t = if t = r then 1 else 0
  rw [gvFun]
  split_ifs with htr
  · subst htr
    have h_eq : ({(0 : ℝ)} ∪ {α : ℝ | α ∈ Set.Icc (0 : ℝ) 1 ∧ t ≤ t ∧ t ≤ t}) =
        Set.Icc (0 : ℝ) 1 := by
      ext α
      simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq, le_refl, and_self,
        and_true, or_iff_right_iff_imp]
      rintro rfl
      exact ⟨le_rfl, zero_le_one⟩
    rw [h_eq, csSup_Icc zero_le_one]
  · have h_eq : ({(0 : ℝ)} ∪ {α : ℝ | α ∈ Set.Icc (0 : ℝ) 1 ∧ r ≤ t ∧ t ≤ r}) = {(0 : ℝ)} := by
      ext α
      simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq, or_iff_left_iff_imp]
      rintro ⟨_, h1, h2⟩
      exact (htr (le_antisymm h2 h1)).elim
    rw [h_eq, csSup_singleton]

/-- For every `α ∈ Set.Icc 0 1`, the lower endpoint of `crisp r` is `r`. -/
@[simp]
lemma lower_crisp (r : ℝ) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) : (crisp r).lower α = r :=
  lower_ofLevelBounds hα

/-- For every `α ∈ Set.Icc 0 1`, the upper endpoint of `crisp r` is `r`. -/
@[simp]
lemma upper_crisp (r : ℝ) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) : (crisp r).upper α = r :=
  upper_ofLevelBounds hα

/-- For every `α ∈ Set.Icc 0 1`, the `α`-level set of `crisp r` is the singleton `{r}`. -/
@[simp]
lemma levelSet_crisp (r : ℝ) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    (crisp r).levelSet α = {r} := by
  exact (levelSet_ofLevelBounds hα).trans (Set.Icc_self r)

/-- The crisp embedding `FuzzyNumber.crisp : ℝ → FuzzyNumber` is injective. -/
theorem crisp_injective : Function.Injective crisp := fun r s h ↦ by
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hlow := congrArg (fun X : FuzzyNumber ↦ X.lower 0) h
  simpa [lower_crisp, h0] using hlow

end Crisp

section AlgebraicOperations

/-- The crisp zero fuzzy number `crisp 0`. -/
noncomputable instance instZero : Zero FuzzyNumber := ⟨crisp 0⟩

/-- The crisp unit fuzzy number `crisp 1`. -/
noncomputable instance instOne : One FuzzyNumber := ⟨crisp 1⟩

@[simp]
lemma crisp_zero : crisp 0 = 0 := rfl

@[simp]
lemma crisp_one : crisp 1 = 1 := rfl

@[simp]
lemma lower_zero {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) : (0 : FuzzyNumber).lower α = 0 :=
  lower_crisp 0 hα

@[simp]
lemma upper_zero {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) : (0 : FuzzyNumber).upper α = 0 :=
  upper_crisp 0 hα

@[simp]
lemma lower_one {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) : (1 : FuzzyNumber).lower α = 1 :=
  lower_crisp 1 hα

@[simp]
lemma upper_one {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) : (1 : FuzzyNumber).upper α = 1 :=
  upper_crisp 1 hα

/-- Levelwise Minkowski addition on `FuzzyNumber`, defined via Goetschel–Voxman reconstruction from
`(X.lower + Y.lower, X.upper + Y.upper)`. -/
noncomputable instance instAdd : Add FuzzyNumber where
  add X Y :=
    ofLevelBounds (fun α ↦ X.lower α + Y.lower α) (fun α ↦ X.upper α + Y.upper α)
      (fun _ hα ↦ add_le_add (X.lower_le_upper hα.2) (Y.lower_le_upper hα.2))
      (fun _ _ _ hγ hβγ ↦
        add_le_add (X.lower_le_lower_of_le hβγ hγ.2) (Y.lower_le_lower_of_le hβγ hγ.2))
      (fun _ _ _ hγ hβγ ↦
        add_le_add (X.upper_le_upper_of_le hβγ hγ.2) (Y.upper_le_upper_of_le hβγ hγ.2))
      (fun _ hα ↦ (X.tendsto_lower_nhdsLT hα).add (Y.tendsto_lower_nhdsLT hα))
      (fun _ hα ↦ (X.tendsto_upper_nhdsLT hα).add (Y.tendsto_upper_nhdsLT hα))
      (X.tendsto_lower_nhdsGT_zero.add Y.tendsto_lower_nhdsGT_zero)
      (X.tendsto_upper_nhdsGT_zero.add Y.tendsto_upper_nhdsGT_zero)

/-- For `α ∈ Set.Icc 0 1`, `(X + Y).lower α = X.lower α + Y.lower α`. -/
@[simp]
lemma lower_add (X Y : FuzzyNumber) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    (X + Y).lower α = X.lower α + Y.lower α :=
  lower_ofLevelBounds hα

/-- For `α ∈ Set.Icc 0 1`, `(X + Y).upper α = X.upper α + Y.upper α`. -/
@[simp]
lemma upper_add (X Y : FuzzyNumber) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    (X + Y).upper α = X.upper α + Y.upper α :=
  upper_ofLevelBounds hα

/-- For `α ∈ Set.Icc 0 1`, `(X + Y).levelSet α = Set.Icc (X.lower α + Y.lower α)
(X.upper α + Y.upper α)`. -/
lemma levelSet_add (X Y : FuzzyNumber) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    (X + Y).levelSet α = Set.Icc (X.lower α + Y.lower α) (X.upper α + Y.upper α) :=
  levelSet_ofLevelBounds hα

/-- Commutative monoid structure on `FuzzyNumber` under Minkowski addition and crisp `0`. -/
noncomputable instance instAddCommMonoid : AddCommMonoid FuzzyNumber where
  add := (· + ·)
  zero := 0
  add_assoc X Y Z := ext_bounds fun α hα ↦ by simp [hα, add_assoc]
  zero_add X := ext_bounds fun α hα ↦ by simp [hα]
  add_zero X := ext_bounds fun α hα ↦ by simp [hα]
  nsmul := nsmulRec
  add_comm X Y := ext_bounds fun α hα ↦ by simp [hα, add_comm]

/-- Real scalar multiplication `c • X` on `FuzzyNumber`, defined via Goetschel–Voxman
reconstruction from `(min (c * X.lower α) (c * X.upper α), max (c * X.lower α) (c * X.upper α))`.
-/
noncomputable instance instSMul : SMul ℝ FuzzyNumber where
  smul c X :=
    ofLevelBounds
      (fun α ↦ min (c * X.lower α) (c * X.upper α))
      (fun α ↦ max (c * X.lower α) (c * X.upper α))
      (fun _ _ ↦ (min_le_left _ _).trans (le_max_left _ _))
      (by
        intro β _ γ hγ hβγ
        dsimp only
        have hβ1 : β ≤ 1 := hβγ.trans hγ.2
        rcases le_total 0 c with hc | hc
        · rw [min_eq_left (mul_le_mul_of_nonneg_left (X.lower_le_upper hβ1) hc),
            min_eq_left (mul_le_mul_of_nonneg_left (X.lower_le_upper hγ.2) hc)]
          exact mul_le_mul_of_nonneg_left (X.lower_le_lower_of_le hβγ hγ.2) hc
        · rw [min_eq_right (mul_le_mul_of_nonpos_left (X.lower_le_upper hβ1) hc),
            min_eq_right (mul_le_mul_of_nonpos_left (X.lower_le_upper hγ.2) hc)]
          exact mul_le_mul_of_nonpos_left (X.upper_le_upper_of_le hβγ hγ.2) hc)
      (by
        intro β _ γ hγ hβγ
        dsimp only
        have hβ1 : β ≤ 1 := hβγ.trans hγ.2
        rcases le_total 0 c with hc | hc
        · rw [max_eq_right (mul_le_mul_of_nonneg_left (X.lower_le_upper hβ1) hc),
            max_eq_right (mul_le_mul_of_nonneg_left (X.lower_le_upper hγ.2) hc)]
          exact mul_le_mul_of_nonneg_left (X.upper_le_upper_of_le hβγ hγ.2) hc
        · rw [max_eq_left (mul_le_mul_of_nonpos_left (X.lower_le_upper hβ1) hc),
            max_eq_left (mul_le_mul_of_nonpos_left (X.lower_le_upper hγ.2) hc)]
          exact mul_le_mul_of_nonpos_left (X.lower_le_lower_of_le hβγ hγ.2) hc)
      (fun _ hα ↦ (tendsto_const_nhds.mul (X.tendsto_lower_nhdsLT hα)).min
        (tendsto_const_nhds.mul (X.tendsto_upper_nhdsLT hα)))
      (fun _ hα ↦ (tendsto_const_nhds.mul (X.tendsto_lower_nhdsLT hα)).max
        (tendsto_const_nhds.mul (X.tendsto_upper_nhdsLT hα)))
      ((tendsto_const_nhds.mul X.tendsto_lower_nhdsGT_zero).min
        (tendsto_const_nhds.mul X.tendsto_upper_nhdsGT_zero))
      ((tendsto_const_nhds.mul X.tendsto_lower_nhdsGT_zero).max
        (tendsto_const_nhds.mul X.tendsto_upper_nhdsGT_zero))

/-- For `α ∈ Set.Icc 0 1`, `(c • X).lower α = min (c * X.lower α) (c * X.upper α)`. -/
@[simp]
lemma lower_smul (c : ℝ) (X : FuzzyNumber) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    (c • X).lower α = min (c * X.lower α) (c * X.upper α) := by
  change (ofLevelBounds _ _ _ _ _ _ _ _ _).lower α = _
  exact lower_ofLevelBounds hα

/-- For `α ∈ Set.Icc 0 1`, `(c • X).upper α = max (c * X.lower α) (c * X.upper α)`. -/
@[simp]
lemma upper_smul (c : ℝ) (X : FuzzyNumber) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    (c • X).upper α = max (c * X.lower α) (c * X.upper α) := by
  change (ofLevelBounds _ _ _ _ _ _ _ _ _).upper α = _
  exact upper_ofLevelBounds hα

/-- For `0 ≤ c` and `α ∈ Set.Icc 0 1`, `(c • X).lower α = c * X.lower α`. -/
lemma lower_smul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (X : FuzzyNumber) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) : (c • X).lower α = c * X.lower α := by
  rw [lower_smul c X hα, min_eq_left (mul_le_mul_of_nonneg_left (X.lower_le_upper hα.2) hc)]

/-- For `0 ≤ c` and `α ∈ Set.Icc 0 1`, `(c • X).upper α = c * X.upper α`. -/
lemma upper_smul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (X : FuzzyNumber) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) : (c • X).upper α = c * X.upper α := by
  rw [upper_smul c X hα, max_eq_right (mul_le_mul_of_nonneg_left (X.lower_le_upper hα.2) hc)]

/-- For `c ≤ 0` and `α ∈ Set.Icc 0 1`, `(c • X).lower α = c * X.upper α`. -/
lemma lower_smul_of_nonpos {c : ℝ} (hc : c ≤ 0) (X : FuzzyNumber) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) : (c • X).lower α = c * X.upper α := by
  rw [lower_smul c X hα, min_eq_right (mul_le_mul_of_nonpos_left (X.lower_le_upper hα.2) hc)]

/-- For `c ≤ 0` and `α ∈ Set.Icc 0 1`, `(c • X).upper α = c * X.lower α`. -/
lemma upper_smul_of_nonpos {c : ℝ} (hc : c ≤ 0) (X : FuzzyNumber) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) : (c • X).upper α = c * X.lower α := by
  rw [upper_smul c X hα, max_eq_left (mul_le_mul_of_nonpos_left (X.lower_le_upper hα.2) hc)]

/-- Fuzzy negation `-X := (-1 : ℝ) • X`. -/
noncomputable instance instNeg : Neg FuzzyNumber where
  neg X := (-1 : ℝ) • X

/-- Definitional relation `-X = (-1 : ℝ) • X`. -/
lemma neg_eq_neg_one_smul (X : FuzzyNumber) : -X = (-1 : ℝ) • X := rfl

/-- For `α ∈ Set.Icc 0 1`, `(-X).lower α = -X.upper α`. -/
@[simp]
lemma lower_neg (X : FuzzyNumber) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    (-X).lower α = -X.upper α := by
  rw [neg_eq_neg_one_smul, lower_smul_of_nonpos (by norm_num) X hα, neg_one_mul]

/-- For `α ∈ Set.Icc 0 1`, `(-X).upper α = -X.lower α`. -/
@[simp]
lemma upper_neg (X : FuzzyNumber) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    (-X).upper α = -X.lower α := by
  rw [neg_eq_neg_one_smul, upper_smul_of_nonpos (by norm_num) X hα, neg_one_mul]

/-- For `α ∈ Set.Icc 0 1`, `(-X).levelSet α = Set.Icc (-X.upper α) (-X.lower α)`. -/
lemma levelSet_neg (X : FuzzyNumber) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    (-X).levelSet α = Set.Icc (-X.upper α) (-X.lower α) := by
  rw [levelSet_eq_Icc _ hα.2, lower_neg X hα, upper_neg X hα]

/-- Fuzzy subtraction `X - Y := X + (-Y)`. -/
noncomputable instance instSub : Sub FuzzyNumber where
  sub X Y := X + (-Y)

/-- Definitional relation `X - Y = X + (-Y)`. -/
lemma sub_eq_add_neg (X Y : FuzzyNumber) : X - Y = X + (-Y) := rfl

/-- For `α ∈ Set.Icc 0 1`, `(X - Y).lower α = X.lower α - Y.upper α`. -/
@[simp]
lemma lower_sub (X Y : FuzzyNumber) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    (X - Y).lower α = X.lower α - Y.upper α := by
  rw [sub_eq_add_neg, lower_add X (-Y) hα, lower_neg Y hα, ← _root_.sub_eq_add_neg]

/-- For `α ∈ Set.Icc 0 1`, `(X - Y).upper α = X.upper α - Y.lower α`. -/
@[simp]
lemma upper_sub (X Y : FuzzyNumber) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    (X - Y).upper α = X.upper α - Y.lower α := by
  rw [sub_eq_add_neg, upper_add X (-Y) hα, upper_neg Y hα, ← _root_.sub_eq_add_neg]

/-- For `α ∈ Set.Icc 0 1`, `(X - Y).levelSet α = Set.Icc (X.lower α - Y.upper α)
(X.upper α - Y.lower α)`. -/
lemma levelSet_sub (X Y : FuzzyNumber) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    (X - Y).levelSet α = Set.Icc (X.lower α - Y.upper α) (X.upper α - Y.lower α) := by
  rw [levelSet_eq_Icc _ hα.2, lower_sub X Y hα, upper_sub X Y hα]

/-- Distributive scalar action of `ℝ` on `FuzzyNumber` (note that `(a + b) • X = a • X + b • X`
fails in general when `a` and `b` have opposite signs, so `FuzzyNumber` is not a `Module ℝ`). -/
noncomputable instance instDistribMulAction : DistribMulAction ℝ FuzzyNumber where
  one_smul X := ext_bounds fun α hα ↦ by
    rw [lower_smul_of_nonneg zero_le_one X hα, upper_smul_of_nonneg zero_le_one X hα,
      one_mul, one_mul]
    exact ⟨rfl, rfl⟩
  mul_smul a b X := ext_bounds fun α hα ↦ by
    rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
    · rw [lower_smul_of_nonneg (mul_nonneg ha hb) X hα,
        upper_smul_of_nonneg (mul_nonneg ha hb) X hα,
        lower_smul_of_nonneg ha (b • X) hα, upper_smul_of_nonneg ha (b • X) hα,
        lower_smul_of_nonneg hb X hα, upper_smul_of_nonneg hb X hα]
      exact ⟨mul_assoc _ _ _, mul_assoc _ _ _⟩
    · rw [lower_smul_of_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hb) X hα,
        upper_smul_of_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hb) X hα,
        lower_smul_of_nonneg ha (b • X) hα, upper_smul_of_nonneg ha (b • X) hα,
        lower_smul_of_nonpos hb X hα, upper_smul_of_nonpos hb X hα]
      exact ⟨mul_assoc _ _ _, mul_assoc _ _ _⟩
    · rw [lower_smul_of_nonpos (mul_nonpos_of_nonpos_of_nonneg ha hb) X hα,
        upper_smul_of_nonpos (mul_nonpos_of_nonpos_of_nonneg ha hb) X hα,
        lower_smul_of_nonpos ha (b • X) hα, upper_smul_of_nonpos ha (b • X) hα,
        lower_smul_of_nonneg hb X hα, upper_smul_of_nonneg hb X hα]
      exact ⟨mul_assoc _ _ _, mul_assoc _ _ _⟩
    · rw [lower_smul_of_nonneg (mul_nonneg_of_nonpos_of_nonpos ha hb) X hα,
        upper_smul_of_nonneg (mul_nonneg_of_nonpos_of_nonpos ha hb) X hα,
        lower_smul_of_nonpos ha (b • X) hα, upper_smul_of_nonpos ha (b • X) hα,
        lower_smul_of_nonpos hb X hα, upper_smul_of_nonpos hb X hα]
      exact ⟨mul_assoc _ _ _, mul_assoc _ _ _⟩
  smul_zero c := ext_bounds fun α hα ↦ by simp [hα]
  smul_add c X Y := ext_bounds fun α hα ↦ by
    rcases le_total 0 c with hc | hc
    · rw [lower_smul_of_nonneg hc _ hα, upper_smul_of_nonneg hc _ hα,
        lower_add _ _ hα, upper_add _ _ hα,
        lower_add _ _ hα, upper_add _ _ hα,
        lower_smul_of_nonneg hc X hα, upper_smul_of_nonneg hc X hα,
        lower_smul_of_nonneg hc Y hα, upper_smul_of_nonneg hc Y hα]
      exact ⟨mul_add _ _ _, mul_add _ _ _⟩
    · rw [lower_smul_of_nonpos hc _ hα, upper_smul_of_nonpos hc _ hα,
        lower_add _ _ hα, upper_add _ _ hα,
        lower_add _ _ hα, upper_add _ _ hα,
        lower_smul_of_nonpos hc X hα, upper_smul_of_nonpos hc X hα,
        lower_smul_of_nonpos hc Y hα, upper_smul_of_nonpos hc Y hα]
      exact ⟨mul_add _ _ _, mul_add _ _ _⟩

/-- Real scalar multiplication on `FuzzyNumber` respects zero on both sides (`0 • X = 0` and
`c • 0 = 0`). -/
noncomputable instance instMulActionWithZero : MulActionWithZero ℝ FuzzyNumber where
  smul_zero := smul_zero
  zero_smul X := ext_bounds fun α hα ↦ by
    simp [lower_smul_of_nonneg (le_refl (0 : ℝ)) X hα,
      upper_smul_of_nonneg (le_refl (0 : ℝ)) X hα, hα]

/-- Interval multiplication on `FuzzyNumber`, defined via Goetschel–Voxman reconstruction from the
four corner products of `(X.lower, X.upper)` and `(Y.lower, Y.upper)`. -/
noncomputable instance instMul : Mul FuzzyNumber where
  mul X Y :=
    ofLevelBounds
      (fun α ↦ min (min (X.lower α * Y.lower α) (X.lower α * Y.upper α))
        (min (X.upper α * Y.lower α) (X.upper α * Y.upper α)))
      (fun α ↦ max (max (X.lower α * Y.lower α) (X.lower α * Y.upper α))
        (max (X.upper α * Y.lower α) (X.upper α * Y.upper α)))
      (fun _ _ ↦ (min_le_left _ _).trans ((min_le_left _ _).trans
        ((le_max_left _ _).trans (le_max_left _ _))))
      (by
        intro β _ γ hγ hβγ
        have hcorner : ∀ {l₁ u₁ l₂ u₂ x y : ℝ}, l₁ ≤ x → x ≤ u₁ → l₂ ≤ y → y ≤ u₂ →
            min (min (l₁ * l₂) (l₁ * u₂)) (min (u₁ * l₂) (u₁ * u₂)) ≤ x * y := by
          intro l₁ u₁ l₂ u₂ x y hx1 hx2 hy1 hy2
          have hxy : min (l₁ * y) (u₁ * y) ≤ x * y := by
            by_cases hy : 0 ≤ y
            · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_right hx1 hy)
            · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_right hx2 (le_of_not_ge hy))
          have hleft (c : ℝ) : min (c * l₂) (c * u₂) ≤ c * y := by
            by_cases hc : 0 ≤ c
            · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left hy1 hc)
            · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left hy2 (le_of_not_ge hc))
          exact (min_le_min (hleft l₁) (hleft u₁)).trans hxy
        have hx1 := X.lower_le_lower_of_le hβγ hγ.2
        have hx2 := X.upper_le_upper_of_le hβγ hγ.2
        have hy1 := Y.lower_le_lower_of_le hβγ hγ.2
        have hy2 := Y.upper_le_upper_of_le hβγ hγ.2
        have hxy := X.lower_le_upper hγ.2
        have hyy := Y.lower_le_upper hγ.2
        exact le_min
          (le_min (hcorner hx1 (hxy.trans hx2) hy1 (hyy.trans hy2))
            (hcorner hx1 (hxy.trans hx2) (hy1.trans hyy) hy2))
          (le_min (hcorner (hx1.trans hxy) hx2 hy1 (hyy.trans hy2))
            (hcorner (hx1.trans hxy) hx2 (hy1.trans hyy) hy2)))
      (by
        intro β _ γ hγ hβγ
        have hcorner : ∀ {l₁ u₁ l₂ u₂ x y : ℝ}, l₁ ≤ x → x ≤ u₁ → l₂ ≤ y → y ≤ u₂ →
            x * y ≤ max (max (l₁ * l₂) (l₁ * u₂)) (max (u₁ * l₂) (u₁ * u₂)) := by
          intro l₁ u₁ l₂ u₂ x y hx1 hx2 hy1 hy2
          have hxy : x * y ≤ max (l₁ * y) (u₁ * y) := by
            by_cases hy : 0 ≤ y
            · exact (mul_le_mul_of_nonneg_right hx2 hy).trans (le_max_right _ _)
            · exact (mul_le_mul_of_nonpos_right hx1 (le_of_not_ge hy)).trans (le_max_left _ _)
          have hleft (c : ℝ) : c * y ≤ max (c * l₂) (c * u₂) := by
            by_cases hc : 0 ≤ c
            · exact (mul_le_mul_of_nonneg_left hy2 hc).trans (le_max_right _ _)
            · exact (mul_le_mul_of_nonpos_left hy1 (le_of_not_ge hc)).trans (le_max_left _ _)
          exact hxy.trans (max_le_max (hleft l₁) (hleft u₁))
        have hx1 := X.lower_le_lower_of_le hβγ hγ.2
        have hx2 := X.upper_le_upper_of_le hβγ hγ.2
        have hy1 := Y.lower_le_lower_of_le hβγ hγ.2
        have hy2 := Y.upper_le_upper_of_le hβγ hγ.2
        have hxy := X.lower_le_upper hγ.2
        have hyy := Y.lower_le_upper hγ.2
        exact max_le
          (max_le (hcorner hx1 (hxy.trans hx2) hy1 (hyy.trans hy2))
            (hcorner hx1 (hxy.trans hx2) (hy1.trans hyy) hy2))
          (max_le (hcorner (hx1.trans hxy) hx2 hy1 (hyy.trans hy2))
            (hcorner (hx1.trans hxy) hx2 (hy1.trans hyy) hy2)))
      (fun _ hα ↦
        (((X.tendsto_lower_nhdsLT hα).mul (Y.tendsto_lower_nhdsLT hα)).min
          ((X.tendsto_lower_nhdsLT hα).mul (Y.tendsto_upper_nhdsLT hα))).min
        (((X.tendsto_upper_nhdsLT hα).mul (Y.tendsto_lower_nhdsLT hα)).min
          ((X.tendsto_upper_nhdsLT hα).mul (Y.tendsto_upper_nhdsLT hα))))
      (fun _ hα ↦
        (((X.tendsto_lower_nhdsLT hα).mul (Y.tendsto_lower_nhdsLT hα)).max
          ((X.tendsto_lower_nhdsLT hα).mul (Y.tendsto_upper_nhdsLT hα))).max
        (((X.tendsto_upper_nhdsLT hα).mul (Y.tendsto_lower_nhdsLT hα)).max
          ((X.tendsto_upper_nhdsLT hα).mul (Y.tendsto_upper_nhdsLT hα))))
      (((X.tendsto_lower_nhdsGT_zero.mul Y.tendsto_lower_nhdsGT_zero).min
          (X.tendsto_lower_nhdsGT_zero.mul Y.tendsto_upper_nhdsGT_zero)).min
        ((X.tendsto_upper_nhdsGT_zero.mul Y.tendsto_lower_nhdsGT_zero).min
          (X.tendsto_upper_nhdsGT_zero.mul Y.tendsto_upper_nhdsGT_zero)))
      (((X.tendsto_lower_nhdsGT_zero.mul Y.tendsto_lower_nhdsGT_zero).max
          (X.tendsto_lower_nhdsGT_zero.mul Y.tendsto_upper_nhdsGT_zero)).max
        ((X.tendsto_upper_nhdsGT_zero.mul Y.tendsto_lower_nhdsGT_zero).max
          (X.tendsto_upper_nhdsGT_zero.mul Y.tendsto_upper_nhdsGT_zero)))

/-- For `α ∈ Set.Icc 0 1`, `(X * Y).lower α` is the minimum of the four corner products. -/
@[simp]
lemma lower_mul (X Y : FuzzyNumber) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    (X * Y).lower α =
      min (min (X.lower α * Y.lower α) (X.lower α * Y.upper α))
        (min (X.upper α * Y.lower α) (X.upper α * Y.upper α)) := by
  change (ofLevelBounds _ _ _ _ _ _ _ _ _).lower α = _
  exact lower_ofLevelBounds hα

/-- For `α ∈ Set.Icc 0 1`, `(X * Y).upper α` is the maximum of the four corner products. -/
@[simp]
lemma upper_mul (X Y : FuzzyNumber) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    (X * Y).upper α =
      max (max (X.lower α * Y.lower α) (X.lower α * Y.upper α))
        (max (X.upper α * Y.lower α) (X.upper α * Y.upper α)) := by
  change (ofLevelBounds _ _ _ _ _ _ _ _ _).upper α = _
  exact upper_ofLevelBounds hα

/-- Crisp embedding preserves addition: `crisp (r + s) = crisp r + crisp s`. -/
theorem crisp_add (r s : ℝ) : crisp (r + s) = crisp r + crisp s :=
  ext_bounds fun _ hα ↦ by simp [hα]

/-- Crisp embedding preserves negation: `crisp (-r) = -crisp r`. -/
theorem crisp_neg (r : ℝ) : crisp (-r) = -crisp r :=
  ext_bounds fun _ hα ↦ by simp [hα]

/-- Crisp embedding preserves subtraction: `crisp (r - s) = crisp r - crisp s`. -/
theorem crisp_sub (r s : ℝ) : crisp (r - s) = crisp r - crisp s :=
  ext_bounds fun _ hα ↦ by simp [hα]

/-- Crisp embedding preserves real scalar multiplication: `crisp (c * r) = c • crisp r`. -/
theorem crisp_smul (c r : ℝ) : crisp (c * r) = c • crisp r :=
  ext_bounds fun _ hα ↦ by simp [hα]

/-- Crisp embedding preserves multiplication: `crisp (r * s) = crisp r * crisp s`. -/
theorem crisp_mul (r s : ℝ) : crisp (r * s) = crisp r * crisp s :=
  ext_bounds fun _ hα ↦ by simp [hα]

/-- Difference-operator scalar linearity across ALL `c : ℝ` (including `c < 0`):
`c • (X - Y) = c • X - c • Y`. -/
theorem smul_sub (c : ℝ) (X Y : FuzzyNumber) : c • (X - Y) = c • X - c • Y := by
  refine ext_bounds fun α hα ↦ ?_
  rcases le_total 0 c with hc | hc
  · rw [lower_smul_of_nonneg hc _ hα, upper_smul_of_nonneg hc _ hα,
      lower_sub _ _ hα, upper_sub _ _ hα,
      lower_sub _ _ hα, upper_sub _ _ hα,
      lower_smul_of_nonneg hc X hα, upper_smul_of_nonneg hc X hα,
      lower_smul_of_nonneg hc Y hα, upper_smul_of_nonneg hc Y hα]
    exact ⟨mul_sub _ _ _, mul_sub _ _ _⟩
  · rw [lower_smul_of_nonpos hc _ hα, upper_smul_of_nonpos hc _ hα,
      lower_sub _ _ hα, upper_sub _ _ hα,
      lower_sub _ _ hα, upper_sub _ _ hα,
      lower_smul_of_nonpos hc X hα, upper_smul_of_nonpos hc X hα,
      lower_smul_of_nonpos hc Y hα, upper_smul_of_nonpos hc Y hα]
    exact ⟨mul_sub _ _ _, mul_sub _ _ _⟩

/-- Difference-operator additivity across sums:
`(X₁ + X₂) - (Y₁ + Y₂) = (X₁ - Y₁) + (X₂ - Y₂)`. -/
theorem add_sub_add_comm (X₁ X₂ Y₁ Y₂ : FuzzyNumber) :
    (X₁ + X₂) - (Y₁ + Y₂) = (X₁ - Y₁) + (X₂ - Y₂) :=
  ext_bounds fun α hα ↦ by
    simp only [lower_sub, upper_sub, lower_add, upper_add, hα]
    constructor <;> ring

/-- One-step sequence difference operator `(Δ X)_k = X k - X (k + 1)` on sequences
`ℕ → FuzzyNumber`. -/
noncomputable def seqDiff (X : ℕ → FuzzyNumber) (k : ℕ) : FuzzyNumber :=
  X k - X (k + 1)

/-- Zero-order iterated sequence difference: `seqDiff^[0] X = X`. -/
lemma seqDiff_zero (X : ℕ → FuzzyNumber) : seqDiff^[0] X = X := rfl

/-- Inductive step of the `m`-th iterated sequence difference:
`(seqDiff^[m + 1] X) k = (seqDiff^[m] X) k - (seqDiff^[m] X) (k + 1)`. -/
lemma seqDiff_succ (m : ℕ) (X : ℕ → FuzzyNumber) (k : ℕ) :
    seqDiff^[m + 1] X k = seqDiff^[m] X k - seqDiff^[m] X (k + 1) := by
  rw [Function.iterate_succ_apply']
  rfl

/-- Linearity of the `m`-th order fuzzy sequence difference under pointwise addition:
`seqDiff^[m] (X + Y) = seqDiff^[m] X + seqDiff^[m] Y`. -/
theorem seqDiff_add (m : ℕ) (X Y : ℕ → FuzzyNumber) :
    seqDiff^[m] (fun k ↦ X k + Y k) = fun k ↦ seqDiff^[m] X k + seqDiff^[m] Y k := by
  induction m generalizing X Y with
  | zero => rfl
  | succ m ih =>
    funext k
    rw [seqDiff_succ, seqDiff_succ, seqDiff_succ, ih X Y]
    exact add_sub_add_comm _ _ _ _

/-- Linearity of the `m`-th order fuzzy sequence difference under arbitrary real scaling
(including `c < 0`): `seqDiff^[m] (c • X) = c • seqDiff^[m] X`. -/
theorem seqDiff_smul (m : ℕ) (c : ℝ) (X : ℕ → FuzzyNumber) :
    seqDiff^[m] (fun k ↦ c • X k) = fun k ↦ c • seqDiff^[m] X k := by
  induction m generalizing X with
  | zero => rfl
  | succ m ih =>
    funext k
    rw [seqDiff_succ, seqDiff_succ, ih X]
    exact (smul_sub c (seqDiff^[m] X k) (seqDiff^[m] X (k + 1))).symm

end AlgebraicOperations

section Triangular

/-- The triangular fuzzy number `triangular a b c hab hbc` (`a ≤ b ≤ c`) with `α`-level bounds
`a + α * (b - a)` and `c - α * (c - b)` for `α ∈ Set.Icc 0 1`. -/
noncomputable def triangular (a b c : ℝ) (hab : a ≤ b) (hbc : b ≤ c) : FuzzyNumber :=
  ofLevelBounds (fun α ↦ a + α * (b - a)) (fun α ↦ c - α * (c - b))
    (fun α hα ↦ by nlinarith [hα.1, hα.2])
    (fun _ _ _ _ hβγ ↦ by nlinarith)
    (fun _ _ _ _ hβγ ↦ by nlinarith)
    (fun _ _ ↦ (continuous_const.add
      (continuous_id.mul continuous_const)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (fun _ _ ↦ (continuous_const.sub
      (continuous_id.mul continuous_const)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    ((continuous_const.add
      (continuous_id.mul continuous_const)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    ((continuous_const.sub
      (continuous_id.mul continuous_const)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)

/-- For `α ∈ Set.Icc 0 1`, `(triangular a b c hab hbc).lower α = a + α * (b - a)`. -/
@[simp]
lemma lower_triangular (a b c : ℝ) (hab : a ≤ b) (hbc : b ≤ c) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    (triangular a b c hab hbc).lower α = a + α * (b - a) :=
  lower_ofLevelBounds hα

/-- For `α ∈ Set.Icc 0 1`, `(triangular a b c hab hbc).upper α = c - α * (c - b)`. -/
@[simp]
lemma upper_triangular (a b c : ℝ) (hab : a ≤ b) (hbc : b ≤ c) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    (triangular a b c hab hbc).upper α = c - α * (c - b) :=
  upper_ofLevelBounds hα

/-- For `α ∈ Set.Icc 0 1`, `(triangular a b c hab hbc).levelSet α =
Set.Icc (a + α * (b - a)) (c - α * (c - b))`. -/
@[simp]
lemma levelSet_triangular (a b c : ℝ) (hab : a ≤ b) (hbc : b ≤ c) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    (triangular a b c hab hbc).levelSet α = Set.Icc (a + α * (b - a)) (c - α * (c - b)) :=
  levelSet_ofLevelBounds hα

/-- Addition of two triangular fuzzy numbers is triangular with summed parameters. -/
theorem triangular_add (a₁ b₁ c₁ a₂ b₂ c₂ : ℝ) (h₁ : a₁ ≤ b₁) (h₂ : b₁ ≤ c₁)
    (h₃ : a₂ ≤ b₂) (h₄ : b₂ ≤ c₂) :
    triangular a₁ b₁ c₁ h₁ h₂ + triangular a₂ b₂ c₂ h₃ h₄ =
      triangular (a₁ + a₂) (b₁ + b₂) (c₁ + c₂) (add_le_add h₁ h₃) (add_le_add h₂ h₄) :=
  ext_bounds fun α hα ↦ by
    simp only [lower_add, upper_add, lower_triangular, upper_triangular, hα]
    constructor <;> ring

/-- Negation of a triangular fuzzy number reverses and negates its parameters. -/
theorem triangular_neg (a b c : ℝ) (hab : a ≤ b) (hbc : b ≤ c) :
    -triangular a b c hab hbc =
      triangular (-c) (-b) (-a) (neg_le_neg hbc) (neg_le_neg hab) :=
  ext_bounds fun α hα ↦ by
    simp only [lower_neg, upper_neg, lower_triangular, upper_triangular, hα]
    constructor <;> ring

/-- Subtraction of two triangular fuzzy numbers is triangular with crossed endpoints. -/
theorem triangular_sub (a₁ b₁ c₁ a₂ b₂ c₂ : ℝ) (h₁ : a₁ ≤ b₁) (h₂ : b₁ ≤ c₁)
    (h₃ : a₂ ≤ b₂) (h₄ : b₂ ≤ c₂) :
    triangular a₁ b₁ c₁ h₁ h₂ - triangular a₂ b₂ c₂ h₃ h₄ =
      triangular (a₁ - c₂) (b₁ - b₂) (c₁ - a₂) (sub_le_sub h₁ h₄) (sub_le_sub h₂ h₃) :=
  ext_bounds fun α hα ↦ by
    simp only [lower_sub, upper_sub, lower_triangular, upper_triangular, hα]
    constructor <;> ring

/-- Scaling a triangular fuzzy number by `0 ≤ k` scales all three parameters in order. -/
theorem triangular_smul_of_nonneg {k : ℝ} (hk : 0 ≤ k) (a b c : ℝ) (hab : a ≤ b) (hbc : b ≤ c) :
    k • triangular a b c hab hbc =
      triangular (k * a) (k * b) (k * c)
        (mul_le_mul_of_nonneg_left hab hk) (mul_le_mul_of_nonneg_left hbc hk) :=
  ext_bounds fun α hα ↦ by
    rw [lower_smul_of_nonneg hk _ hα, upper_smul_of_nonneg hk _ hα]
    simp only [lower_triangular, upper_triangular, hα]
    constructor <;> ring

/-- Scaling a triangular fuzzy number by `k ≤ 0` scales and reverses its outer parameters. -/
theorem triangular_smul_of_nonpos {k : ℝ} (hk : k ≤ 0) (a b c : ℝ) (hab : a ≤ b) (hbc : b ≤ c) :
    k • triangular a b c hab hbc =
      triangular (k * c) (k * b) (k * a)
        (mul_le_mul_of_nonpos_left hbc hk) (mul_le_mul_of_nonpos_left hab hk) :=
  ext_bounds fun α hα ↦ by
    rw [lower_smul_of_nonpos hk _ hα, upper_smul_of_nonpos hk _ hα]
    simp only [lower_triangular, upper_triangular, hα]
    constructor <;> ring

private lemma triangularMembership_pos_mem_Ioo {a b c t : ℝ} (hab : a < b) (hbc : b < c)
    (ht : 0 < FuzzySet.triangularMembership a b c t) : t ∈ Set.Ioo a c := by
  rw [FuzzySet.triangularMembership_apply, lt_max_iff, lt_self_iff_false, false_or, lt_min_iff,
    div_pos_iff_of_pos_right (sub_pos.mpr hab), div_pos_iff_of_pos_right (sub_pos.mpr hbc),
    sub_pos, sub_pos] at ht
  exact ht

private lemma alphaCut_univ_triangularMembership_eq {a b c α : ℝ} (hab : a < b) (hbc : b < c) :
    FuzzySet.alphaCut (FuzzySet.triangularMembership a b c) Set.univ α =
      FuzzySet.alphaCut (FuzzySet.triangularMembership a b c) (Set.Icc a c) α := by
  by_cases hα : 0 < α
  · rw [FuzzySet.alphaCut_of_pos hα, FuzzySet.alphaCut_of_pos hα]
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_univ, true_and, iff_and_self]
    intro ht
    have hIoo := triangularMembership_pos_mem_Ioo hab hbc (hα.trans_le ht)
    exact ⟨hIoo.1.le, hIoo.2.le⟩
  · rw [FuzzySet.alphaCut_of_nonpos (not_lt.mp hα), FuzzySet.alphaCut_of_nonpos (not_lt.mp hα)]
    congr 1
    ext t
    simp only [FuzzySet.mem_fuzzySupport, Set.mem_univ, true_and, iff_and_self]
    intro ht
    have hIoo := triangularMembership_pos_mem_Ioo hab hbc ht
    exact ⟨hIoo.1.le, hIoo.2.le⟩

/-- When `a < b < c`, the triangular fuzzy number `triangular a b c hab.le hbc.le` coincides
pointwise with `FuzzySet.triangularMembership a b c`. -/
theorem triangular_apply_of_lt {a b c : ℝ} (hab : a < b) (hbc : b < c) (t : ℝ) :
    triangular a b c hab.le hbc.le t = FuzzySet.triangularMembership a b c t := by
  have hadm := FuzzySet.isAdmissibleFuzzySet_triangularMembership hab hbc
  have hunit : FuzzySet.IsUnitIntervalValued (FuzzySet.triangularMembership a b c) Set.univ := by
    refine ⟨fun z _ ↦ ?_⟩
    by_cases hz : 0 < FuzzySet.triangularMembership a b c z
    · have hIoo := triangularMembership_pos_mem_Ioo hab hbc hz
      exact hadm.mem_Icc ⟨hIoo.1.le, hIoo.2.le⟩
    · rw [FuzzySet.triangularMembership_apply]
      have h0 : FuzzySet.triangularMembership a b c z = 0 :=
        le_antisymm (not_lt.mp hz) (le_max_left 0 _)
      rw [← FuzzySet.triangularMembership_apply, h0]
      exact ⟨le_rfl, zero_le_one⟩
  have hconv : FuzzySet.IsConvexFuzzySet (FuzzySet.triangularMembership a b c) Set.univ := by
    intro x _ y _ s hs0 hs1
    by_cases hpos : 0 < min (FuzzySet.triangularMembership a b c x)
        (FuzzySet.triangularMembership a b c y)
    · have hxIoo := triangularMembership_pos_mem_Ioo hab hbc (hpos.trans_le (min_le_left _ _))
      have hyIoo := triangularMembership_pos_mem_Ioo hab hbc (hpos.trans_le (min_le_right _ _))
      exact hadm.convex_fuzzy ⟨hxIoo.1.le, hxIoo.2.le⟩ ⟨hyIoo.1.le, hyIoo.2.le⟩ hs0 hs1
    · exact (not_lt.mp hpos).trans (hunit.nonneg (Set.mem_univ _))
  let T' : FuzzyNumber :=
    { toFun := FuzzySet.triangularMembership a b c
      unitInterval' := hunit
      normal' := by
        obtain ⟨z₀, _, hz₀⟩ := hadm.exists_eq_one
        exact ⟨z₀, hz₀⟩
      convex' := hconv
      upperSemicontinuous' := (FuzzySet.continuous_triangularMembership a b c).upperSemicontinuous
      compactZeroCut' := by
        rw [alphaCut_univ_triangularMembership_eq hab hbc,
          FuzzySet.alphaCut_triangularMembership_eq_Icc hab hbc le_rfl zero_le_one]
        exact isCompact_Icc }
  have heq : triangular a b c hab.le hbc.le = T' := by
    refine ext_iff_levelSet.mpr fun α hα ↦ ?_
    rw [levelSet_triangular a b c hab.le hbc.le hα, levelSet_def,
      show ⇑T' = FuzzySet.triangularMembership a b c from coe_mk _ _ _ _ _ _,
      alphaCut_univ_triangularMembership_eq hab hbc,
      FuzzySet.alphaCut_triangularMembership_eq_Icc hab hbc hα.1 hα.2]
  simpa only [T', coe_mk] using DFunLike.congr_fun heq t

end Triangular

/-- Convex-cone right distributivity: `(a + b) • X = a • X + b • X` for `0 ≤ a` and `0 ≤ b`. -/
theorem add_smul_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (X : FuzzyNumber) :
    (a + b) • X = a • X + b • X := by
  have hab : 0 ≤ a + b := add_nonneg ha hb
  refine ext_bounds fun α hα ↦ ⟨?_, ?_⟩
  · rw [lower_smul_of_nonneg hab X hα, lower_add _ _ hα, lower_smul_of_nonneg ha X hα,
      lower_smul_of_nonneg hb X hα, add_mul]
  · rw [upper_smul_of_nonneg hab X hα, upper_add _ _ hα, upper_smul_of_nonneg ha X hα,
      upper_smul_of_nonneg hb X hα, add_mul]

/-- `FuzzyNumber` is nontrivial, since `crisp 0 ≠ crisp 1`. -/
instance instNontrivial : Nontrivial FuzzyNumber :=
  ⟨⟨0, 1, fun h ↦ zero_ne_one (crisp_injective (by rwa [crisp_zero, crisp_one]))⟩⟩

/-- `(FuzzyNumber, +)` is not a group: there exists a fuzzy number with no additive inverse. -/
theorem exists_not_exists_add_eq_zero :
    ∃ X : FuzzyNumber, ¬ ∃ Y : FuzzyNumber, X + Y = 0 := by
  let X : FuzzyNumber := triangular (-1) 0 1 (by norm_num) (by norm_num)
  refine ⟨X, ?_⟩
  rintro ⟨Y, hXY⟩
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hl : (X + Y).lower 0 = 0 := by rw [hXY, lower_zero h0]
  have hu : (X + Y).upper 0 = 0 := by rw [hXY, upper_zero h0]
  simp only [lower_add X Y h0, upper_add X Y h0, X, lower_triangular, upper_triangular, h0] at hl hu
  linarith [Y.lower_le_upper zero_le_one]

end FuzzyNumber

end PaperLib
