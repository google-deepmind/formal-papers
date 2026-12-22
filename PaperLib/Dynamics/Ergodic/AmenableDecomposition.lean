module

public import PaperLib.Dynamics.OrbitEquivalence.Profinite
public import Mathlib.Dynamics.Ergodic.Action.Basic
public import Mathlib.GroupTheory.GroupAction.DomAct.Basic
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.Probability.Kernel.Composition.CompNotation
public import Mathlib.Probability.ProductMeasure
public import TauCeti.GroupTheory.Amenable.Foelner

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Kernel.Condexp
import TauCeti.GroupTheory.Amenable.DiscreteFoelner
import TauCeti.GroupTheory.Amenable.Int
import TauCeti.GroupTheory.Amenable.Sequence
import TauCeti.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.Probability.Ergodic.FixedSpace

/-!
# Discrete Two-Sided Følner Sequences, Ergodic Decomposition, and Bernoulli Shifts

This module develops discrete left, right, and two-sided Følner sequences in countable amenable
groups, the Markov-kernel ergodic decomposition theorem for probability-preserving actions of
countable amenable groups on standard Borel spaces (including fiberwise transfer of essential
freeness), and the canonical left Bernoulli shift over `unitInterval` (exhibiting ergodic
essentially free actions on infinite groups versus non-ergodicity on finite groups).

## Main declarations

- `Group.IsFoelnerSeq`, `Group.isFoelnerSeq_def`, `Group.isFoelnerSeq_iff`,
  `Group.isFoelnerSeq_iff_finset`, `Group.IsRightFoelnerSeq`, `Group.isRightFoelnerSeq_def`,
  `Group.isRightFoelnerSeq_iff`, `Group.isRightFoelnerSeq_iff_finset`, `Group.IsBiFoelnerSeq`,
  `Group.isBiFoelnerSeq_def`, `Group.isBiFoelnerSeq_iff`, `Group.IsFoelnerSeq.comp_strictMono`,
  `Group.IsRightFoelnerSeq.comp_strictMono`, `Group.IsBiFoelnerSeq.comp_strictMono`,
  `Group.IsFoelnerSeq.tendsto_finset_mul_symmDiff`, `Group.IsFoelnerSeq.of_tendsto_symmDiff`,
  `Group.IsFoelnerSeq.prod`, `Group.IsFoelnerSeq.countable`, `Group.IsFoelnerSeq.hasFoelnerSets`,
  `Group.exists_isFoelnerSeq_iff`, `Group.exists_isBiFoelnerSeq`.
- `MeasureTheory.exists_ergodicDecomposition_countable_amenable`.
- `MulAction.leftShiftMulAction`, `MulAction.leftShiftMulAction_smul_apply`,
  `MulAction.bernoulliUnitMeasure`, `MulAction.bernoulliUnitMeasure_def`,
  `MulAction.bernoulliUnitMeasure_eq_pi`, `MulAction.measurableConstSMul_leftShift`,
  `MulAction.smulInvariantMeasure_bernoulliUnitMeasure`,
  `MulAction.isEssentiallyFree_bernoulliUnitMeasure`, `MulAction.ergodicSMul_bernoulliUnitMeasure`,
  `MulAction.not_ergodicSMul_bernoulliUnitMeasure_of_finite`,
  `MulAction.exists_bernoulli_ergodicDecomposition_int`.

## References

* Georgii Veprev, *Scaling entropy growth gap*, arXiv:2311.17580 (2023) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

open Filter Function MeasureTheory ProbabilityTheory
open scoped ENNReal Finset InnerProductSpace Pointwise ProbabilityTheory symmDiff Topology
  unitInterval

/-! ### 1. Discrete Left, Right, and Two-Sided Følner Sequences -/

namespace Group

section DefinitionsAndBasicAPI

variable {G : Type*} [Group G]

/-- A sequence `F : ℕ → Finset G` is a **(left) Følner sequence** in `G` if every `F n` is nonempty
and `|(g • F n) ∆ F n| / |F n| → 0` as `n → ∞` for every `g : G`. -/
def IsFoelnerSeq (F : ℕ → Finset G) : Prop :=
  (∀ n, (F n).Nonempty) ∧
    ∀ g : G, Tendsto (fun n ↦ (((g • (F n : Set G)) ∆ (F n : Set G)).ncard : ℝ) / (F n).card)
      atTop (𝓝 0)

/-- Definitional unfolding of `Group.IsFoelnerSeq`. -/
theorem isFoelnerSeq_def (F : ℕ → Finset G) : IsFoelnerSeq F = ((∀ n, (F n).Nonempty) ∧
    ∀ g : G, Tendsto (fun n ↦ (((g • (F n : Set G)) ∆ (F n : Set G)).ncard : ℝ) / (F n).card)
      atTop (𝓝 0)) := rfl

/-- Characterization of `Group.IsFoelnerSeq`. -/
theorem isFoelnerSeq_iff {F : ℕ → Finset G} : IsFoelnerSeq F ↔ (∀ n, (F n).Nonempty) ∧
    ∀ g : G, Tendsto (fun n ↦ (((g • (F n : Set G)) ∆ (F n : Set G)).ncard : ℝ) / (F n).card)
      atTop (𝓝 0) := Iff.rfl

/-- A sequence `F : ℕ → Finset G` is a **right Følner sequence** in `G` if every `F n` is nonempty
and `|(F n * {g}) ∆ F n| / |F n| → 0` as `n → ∞` for every `g : G`. -/
def IsRightFoelnerSeq (F : ℕ → Finset G) : Prop :=
  (∀ n, (F n).Nonempty) ∧ ∀ g : G, Tendsto
    (fun n ↦ (((((F n : Set G) * ({g} : Set G))) ∆ (F n : Set G)).ncard : ℝ) / (F n).card)
    atTop (𝓝 0)

/-- Definitional unfolding of `Group.IsRightFoelnerSeq`. -/
theorem isRightFoelnerSeq_def (F : ℕ → Finset G) : IsRightFoelnerSeq F =
    ((∀ n, (F n).Nonempty) ∧ ∀ g : G, Tendsto
      (fun n ↦ (((((F n : Set G) * ({g} : Set G))) ∆ (F n : Set G)).ncard : ℝ) / (F n).card)
      atTop (𝓝 0)) := rfl

/-- Characterization of `Group.IsRightFoelnerSeq`. -/
theorem isRightFoelnerSeq_iff {F : ℕ → Finset G} : IsRightFoelnerSeq F ↔
    (∀ n, (F n).Nonempty) ∧ ∀ g : G, Tendsto
      (fun n ↦ (((((F n : Set G) * ({g} : Set G))) ∆ (F n : Set G)).ncard : ℝ) / (F n).card)
      atTop (𝓝 0) := Iff.rfl

/-- A sequence `F : ℕ → Finset G` is a **two-sided (or bi-) Følner sequence** in `G` if it is both
a left Følner sequence and a right Følner sequence in `G`. -/
def IsBiFoelnerSeq (F : ℕ → Finset G) : Prop := IsFoelnerSeq F ∧ IsRightFoelnerSeq F

/-- Definitional unfolding of `Group.IsBiFoelnerSeq`. -/
theorem isBiFoelnerSeq_def (F : ℕ → Finset G) :
    IsBiFoelnerSeq F = (IsFoelnerSeq F ∧ IsRightFoelnerSeq F) := rfl

/-- Characterization of `Group.IsBiFoelnerSeq`. -/
@[grind =]
theorem isBiFoelnerSeq_iff {F : ℕ → Finset G} :
    IsBiFoelnerSeq F ↔ IsFoelnerSeq F ∧ IsRightFoelnerSeq F := Iff.rfl

/-- Under `[DecidableEq G]`, `Group.IsFoelnerSeq` is expressed via `Finset` symmetric-difference
cardinalities `(#((g • F n) ∆ F n) : ℝ) / #(F n)`. -/
theorem isFoelnerSeq_iff_finset [DecidableEq G] {F : ℕ → Finset G} :
    IsFoelnerSeq F ↔
      (∀ n, (F n).Nonempty) ∧
        ∀ g : G, Tendsto (fun n ↦ (#((g • F n) ∆ F n) : ℝ) / #(F n)) atTop (𝓝 0) := by
  rw [isFoelnerSeq_iff]; refine and_congr_right' (forall_congr' fun g ↦ ?_); congr! 2 with n
  rw [← Finset.coe_smul_finset, ← Finset.coe_symmDiff, Set.ncard_coe_finset]

private lemma coe_op_smul_finset_eq_mul_singleton [DecidableEq G] (S : Finset G) (g : G) :
    ((MulOpposite.op g • S : Finset G) : Set G) = (S : Set G) * ({g} : Set G) := by
  ext x; simp only [Finset.mem_coe, Finset.mem_smul_finset, Set.mem_mul, Set.mem_singleton_iff]
  exact ⟨fun ⟨y, hy, heq⟩ ↦ ⟨y, hy, g, rfl, heq⟩, fun ⟨y, hy, _, rfl, heq⟩ ↦ ⟨y, hy, heq⟩⟩

/-- Under `[DecidableEq G]`, `Group.IsRightFoelnerSeq` is expressed via `Finset` cardinalities
`(#((MulOpposite.op g • F n) ∆ F n) : ℝ) / #(F n)`. -/
theorem isRightFoelnerSeq_iff_finset [DecidableEq G] {F : ℕ → Finset G} :
    IsRightFoelnerSeq F ↔ (∀ n, (F n).Nonempty) ∧
      ∀ g : G, Tendsto (fun n ↦ (#((MulOpposite.op g • F n) ∆ F n) : ℝ) / #(F n))
        atTop (𝓝 0) := by
  rw [isRightFoelnerSeq_iff]; refine and_congr_right' (forall_congr' fun g ↦ ?_); congr! 2 with n
  rw [← coe_op_smul_finset_eq_mul_singleton, ← Finset.coe_symmDiff, Set.ncard_coe_finset]

/-- Any strictly increasing subsequence of a left Følner sequence is a left Følner sequence. -/
theorem IsFoelnerSeq.comp_strictMono {F : ℕ → Finset G} (hF : IsFoelnerSeq F) {φ : ℕ → ℕ}
    (hφ : StrictMono φ) : IsFoelnerSeq (F ∘ φ) :=
  ⟨fun n ↦ hF.1 (φ n), fun g ↦ (hF.2 g).comp hφ.tendsto_atTop⟩

/-- Any strictly increasing subsequence of a right Følner sequence is a right Følner sequence. -/
theorem IsRightFoelnerSeq.comp_strictMono {F : ℕ → Finset G} (hF : IsRightFoelnerSeq F)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) : IsRightFoelnerSeq (F ∘ φ) :=
  ⟨fun n ↦ hF.1 (φ n), fun g ↦ (hF.2 g).comp hφ.tendsto_atTop⟩

/-- Any strictly increasing subsequence of a two-sided Følner sequence is a two-sided Følner
sequence. -/
theorem IsBiFoelnerSeq.comp_strictMono {F : ℕ → Finset G} (hF : IsBiFoelnerSeq F) {φ : ℕ → ℕ}
    (hφ : StrictMono φ) : IsBiFoelnerSeq (F ∘ φ) :=
  ⟨hF.1.comp_strictMono hφ, hF.2.comp_strictMono hφ⟩

/-- Finite-subset left-product stability: for a left Følner sequence `F` and any nonempty finite
subset `K : Finset G`, `|(K * F n) ∆ F n| / |F n| → 0` as `n → ∞`. -/
theorem IsFoelnerSeq.tendsto_finset_mul_symmDiff {F : ℕ → Finset G} (hF : IsFoelnerSeq F)
    {K : Finset G} (hK : K.Nonempty) :
    Tendsto (fun n ↦ (((((K : Set G) * (F n : Set G))) ∆ (F n : Set G)).ncard : ℝ) / (F n).card)
      atTop (𝓝 0) := by
  have hmul_eq (n : ℕ) : ((K : Set G) * (F n : Set G)) = ⋃ g ∈ K, g • (F n : Set G) := by
    ext x; simp [Set.mem_mul, Set.mem_smul_set]
  rw [Metric.tendsto_atTop]; intro ε hε
  have hKpos : (0 : ℝ) < (K.card : ℝ) := Nat.cast_pos.mpr hK.card_pos
  obtain ⟨N, hN⟩ := eventually_atTop.mp <| (eventually_all_finset K).mpr fun g _ ↦
    (hF.2 g).eventually (gt_mem_nhds (div_pos hε hKpos))
  refine ⟨N, fun n hn ↦ ?_⟩
  have hFn_pos : (0 : ℝ) < ((F n).card : ℝ) := Nat.cast_pos.mpr (hF.1 n).card_pos
  have hshape : MulAction.IsFoelnerShape K (ε / K.card) (F n) :=
    MulAction.isFoelnerShape_iff.mpr fun g hg ↦ (div_lt_iff₀ hFn_pos).mp (hN n hn g hg)
  have hbound := hmul_eq n ▸ MulAction.ncard_biUnion_smul_symmDiff_lt_of_isFoelnerShape hK hε hshape
  rwa [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hFn_pos.le),
    div_lt_iff₀ hFn_pos]

private lemma finset_smul_symmDiff [DecidableEq G] (g : G) (A B : Finset G) :
    g • (A ∆ B) = (g • A) ∆ (g • B) := by
  ext x; rw [Finset.mem_symmDiff]
  simp only [Finset.mem_smul_finset, Finset.mem_symmDiff, smul_eq_mul]
  constructor
  · rintro ⟨y, hy | hy, rfl⟩
    · exact Or.inl ⟨⟨y, hy.1, rfl⟩, fun ⟨z, hz, hgz⟩ ↦ hy.2 (mul_left_cancel hgz ▸ hz)⟩
    · exact Or.inr ⟨⟨y, hy.1, rfl⟩, fun ⟨z, hz, hgz⟩ ↦ hy.2 (mul_left_cancel hgz ▸ hz)⟩
  · rintro (⟨⟨y, hy, rfl⟩, hn⟩ | ⟨⟨y, hy, rfl⟩, hn⟩)
    · exact ⟨y, Or.inl ⟨hy, fun hB ↦ hn ⟨y, hB, rfl⟩⟩, rfl⟩
    · exact ⟨y, Or.inr ⟨hy, fun hA ↦ hn ⟨y, hA, rfl⟩⟩, rfl⟩

/-- Perturbation invariance of left Følner sequences: if `W` is a left Følner sequence, every
`W' n` is nonempty, and `|W' n ∆ W n| / |W n| → 0`, then `W'` is also a left Følner sequence. -/
theorem IsFoelnerSeq.of_tendsto_symmDiff {W W' : ℕ → Finset G} (hW : IsFoelnerSeq W)
    (hne : ∀ n, (W' n).Nonempty)
    (hpert : Tendsto (fun n ↦ (((W' n : Set G) ∆ (W n : Set G)).ncard : ℝ) / (W n).card)
      atTop (𝓝 0)) :
    IsFoelnerSeq W' := by
  classical
  rw [isFoelnerSeq_iff_finset] at hW ⊢
  have hpert' : Tendsto (fun n ↦ (#(W' n ∆ W n) : ℝ) / #(W n)) atTop (𝓝 0) := by
    simpa only [← Finset.coe_symmDiff, Set.ncard_coe_finset] using hpert
  have hcard_diff (n : ℕ) : |(#(W' n) : ℝ) - (#(W n) : ℝ)| ≤ (#(W' n ∆ W n) : ℝ) := by
    have hle (A B : Finset G) : #A ≤ #B + #(A ∆ B) :=
      (Finset.card_le_card fun x hx ↦ if hxB : x ∈ B then Finset.mem_union_left _ hxB else
        Finset.mem_union_right _ (Finset.mem_symmDiff.mpr (Or.inl ⟨hx, hxB⟩))).trans
        (Finset.card_union_le _ _)
    have h1 : (#(W' n) : ℝ) ≤ #(W n) + #(W' n ∆ W n) := by exact_mod_cast hle (W' n) (W n)
    have h2 : (#(W n) : ℝ) ≤ #(W' n) + #(W' n ∆ W n) := by
      simpa only [symmDiff_comm] using (by exact_mod_cast hle (W n) (W' n) :
        (#(W n) : ℝ) ≤ #(W' n) + #(W n ∆ W' n))
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hratio_one : Tendsto (fun n ↦ (#(W' n) : ℝ) / #(W n)) atTop (𝓝 1) := by
    rw [← tendsto_sub_nhds_zero_iff]
    refine squeeze_zero_norm (fun n ↦ ?_) hpert'
    have hWn_pos : (0 : ℝ) < #(W n) := Nat.cast_pos.mpr (hW.1 n).card_pos
    rw [Real.norm_eq_abs, div_sub_one hWn_pos.ne', abs_div, abs_of_pos hWn_pos]
    exact div_le_div_of_nonneg_right (hcard_diff n) hWn_pos.le
  have hratio_inv : Tendsto (fun n ↦ (#(W n) : ℝ) / #(W' n)) atTop (𝓝 1) := by
    simpa only [inv_div, inv_one] using hratio_one.inv₀ one_ne_zero
  refine ⟨hne, fun g ↦ ?_⟩
  have hupper : Tendsto
      (fun n ↦ (2 * ((#(W' n ∆ W n) : ℝ) / #(W n)) + (#((g • W n) ∆ W n) : ℝ) / #(W n)) *
        ((#(W n) : ℝ) / #(W' n))) atTop (𝓝 0) := by
    simpa using ((hpert'.const_mul 2).add (hW.2 g)).mul hratio_inv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Eventually.of_forall fun _ ↦ by positivity) (Eventually.of_forall fun n ↦ ?_)
  have hWn_pos : (0 : ℝ) < #(W n) := Nat.cast_pos.mpr (hW.1 n).card_pos
  have hW'n_pos : (0 : ℝ) < #(W' n) := Nat.cast_pos.mpr (hne n).card_pos
  have htri : #((g • W' n) ∆ W' n) ≤ 2 * #(W' n ∆ W n) + #((g • W n) ∆ W n) := by
    have hsub : (g • W' n) ∆ W' n ⊆
        ((g • W' n) ∆ (g • W n)) ∪ (((g • W n) ∆ W n) ∪ (W n ∆ W' n)) := fun x hx ↦
      (Finset.mem_union.mp (symmDiff_triangle (g • W' n) (g • W n) (W' n) hx)).elim
        (Finset.mem_union_left _)
        (fun h2 ↦ Finset.mem_union_right _ (symmDiff_triangle (g • W n) (W n) (W' n) h2))
    have hc1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hc2 := Finset.card_union_le ((g • W n) ∆ W n) (W n ∆ W' n)
    have hsm : #((g • W' n) ∆ (g • W n)) = #(W' n ∆ W n) := by
      rw [← finset_smul_symmDiff, Finset.card_smul_finset]
    have hcomm : #(W n ∆ W' n) = #(W' n ∆ W n) := by rw [symmDiff_comm]
    omega
  calc
    (#((g • W' n) ∆ W' n) : ℝ) / #(W' n)
        ≤ (2 * (#(W' n ∆ W n) : ℝ) + (#((g • W n) ∆ W n) : ℝ)) / #(W' n) :=
      div_le_div_of_nonneg_right (by exact_mod_cast htri) hW'n_pos.le
    _ = (2 * ((#(W' n ∆ W n) : ℝ) / #(W n)) + (#((g • W n) ∆ W n) : ℝ) / #(W n)) *
          ((#(W n) : ℝ) / #(W' n)) := by field_simp [hWn_pos.ne', hW'n_pos.ne']

/-- Direct product of left Følner sequences: if `W` is a left Følner sequence in `G` and `F` is a
left Følner sequence in `H`, then `n ↦ W n ×ˢ F n` is a left Følner sequence in `G × H`. -/
theorem IsFoelnerSeq.prod {H : Type*} [Group H] {W : ℕ → Finset G} {F : ℕ → Finset H}
    (hW : IsFoelnerSeq W) (hF : IsFoelnerSeq F) :
    IsFoelnerSeq (fun n ↦ W n ×ˢ F n) := by
  classical
  rw [isFoelnerSeq_iff_finset] at hW hF ⊢
  refine ⟨fun n ↦ (hW.1 n).product (hF.1 n), fun ⟨g, h⟩ ↦ ?_⟩
  have hupper : Tendsto
      (fun n ↦ (#((h • F n) ∆ F n) : ℝ) / #(F n) + (#((g • W n) ∆ W n) : ℝ) / #(W n))
      atTop (𝓝 0) := by simpa using (hF.2 h).add (hW.2 g)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Eventually.of_forall fun _ ↦ by positivity) (Eventually.of_forall fun n ↦ ?_)
  have hWn_pos : (0 : ℝ) < #(W n) := Nat.cast_pos.mpr (hW.1 n).card_pos
  have hFn_pos : (0 : ℝ) < #(F n) := Nat.cast_pos.mpr (hF.1 n).card_pos
  have hsub : ((g, h) • (W n ×ˢ F n)) ∆ (W n ×ˢ F n) ⊆
      ((g • W n) ×ˢ ((h • F n) ∆ F n)) ∪ (((g • W n) ∆ W n) ×ˢ F n) := by
    intro ⟨a, b⟩ hab
    have hmem_prod : (a, b) ∈ (g, h) • (W n ×ˢ F n) ↔ a ∈ g • W n ∧ b ∈ h • F n := by
      simp only [Finset.mem_smul_finset, Finset.mem_product, Prod.exists]
      constructor
      · rintro ⟨x, y, ⟨hx, hy⟩, heq⟩; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        exact ⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩⟩
      · rintro ⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩⟩; exact ⟨x, y, ⟨hx, hy⟩, rfl⟩
    rw [Finset.mem_symmDiff, hmem_prod, Finset.mem_product] at hab
    rw [Finset.mem_union, Finset.mem_product, Finset.mem_product, Finset.mem_symmDiff,
      Finset.mem_symmDiff]; tauto
  have hcard_le : (#(((g, h) • (W n ×ˢ F n)) ∆ (W n ×ˢ F n)) : ℝ) ≤
      (#(W n) : ℝ) * #((h • F n) ∆ F n) + (#((g • W n) ∆ W n) : ℝ) * #(F n) := by
    exact_mod_cast (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans_eq (by
      rw [Finset.card_product, Finset.card_product, Finset.card_smul_finset]))
  rw [Finset.card_product, Nat.cast_mul]
  calc (#(((g, h) • (W n ×ˢ F n)) ∆ (W n ×ˢ F n)) : ℝ) / ((#(W n) : ℝ) * #(F n))
      ≤ ((#(W n) : ℝ) * #((h • F n) ∆ F n) + (#((g • W n) ∆ W n) : ℝ) * #(F n)) /
          ((#(W n) : ℝ) * #(F n)) :=
        div_le_div_of_nonneg_right hcard_le (mul_nonneg hWn_pos.le hFn_pos.le)
    _ = (#((h • F n) ∆ F n) : ℝ) / #(F n) + (#((g • W n) ∆ W n) : ℝ) / #(W n) := by
        field_simp [hWn_pos.ne', hFn_pos.ne']

/-- Every group admitting a left Følner sequence is countable: for each `g : G`, eventually
`|(g • F n) ∆ F n| < 2 |F n|`, forcing `(g • F n) ∩ F n ≠ ∅` and hence `g ∈ F n * (F n)⁻¹`. -/
theorem IsFoelnerSeq.countable {F : ℕ → Finset G} (hF : IsFoelnerSeq F) : Countable G := by
  classical
  rw [isFoelnerSeq_iff_finset] at hF
  have huniv : (Set.univ : Set G) =
      ⋃ n : ℕ, Set.image2 (fun x y : G ↦ x * y⁻¹) (F n : Set G) (F n : Set G) := by
    ext g; simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_image2, Finset.mem_coe, true_iff]
    obtain ⟨n, hn⟩ := ((hF.2 g).eventually (gt_mem_nhds (zero_lt_two : (0 : ℝ) < 2))).exists
    have hFn_pos : (0 : ℝ) < #(F n) := Nat.cast_pos.mpr (hF.1 n).card_pos
    have hlt : #((g • F n) ∆ F n) < 2 * #(F n) := by exact_mod_cast (div_lt_iff₀ hFn_pos).mp hn
    have hnot_disj : ¬ Disjoint (g • F n) (F n) := fun hdisj ↦ by
      rw [hdisj.symmDiff_eq_sup, Finset.card_union_of_disjoint hdisj,
        Finset.card_smul_finset] at hlt; omega
    obtain ⟨x, hxg, hxF⟩ := Finset.not_disjoint_iff.mp hnot_disj
    obtain ⟨y, hyF, rfl⟩ := Finset.mem_smul_finset.mp hxg
    exact ⟨n, g • y, hxF, y, hyF, by simp⟩
  rw [← Set.countable_univ_iff, huniv]
  exact Set.countable_iUnion fun n ↦ ((F n).finite_toSet.image2 _ (F n).finite_toSet).countable

/-- Every group admitting a left Følner sequence has Følner sets (`TauCeti.HasFoelnerSets G`). -/
theorem IsFoelnerSeq.hasFoelnerSets {F : ℕ → Finset G} (hF : IsFoelnerSeq F) :
    TauCeti.HasFoelnerSets G := by
  classical
  rw [isFoelnerSeq_iff_finset] at hF
  exact TauCeti.HasFoelnerSets.of_tendsto_card_smul_symmDiff_div_card
    (Eventually.of_forall hF.1) hF.2

/-- A group `G` admits a left Følner sequence if and only if `G` is countable and has Følner sets.
-/
theorem exists_isFoelnerSeq_iff :
    (∃ F : ℕ → Finset G, IsFoelnerSeq F) ↔ Countable G ∧ TauCeti.HasFoelnerSets G := by
  refine ⟨fun ⟨F, hF⟩ ↦ ⟨hF.countable, hF.hasFoelnerSets⟩, fun ⟨_, hG⟩ ↦ ?_⟩
  classical
  obtain ⟨F, hne, hF⟩ := (TauCeti.hasFoelnerSets_iff_exists_seq (G := G)).mp hG
  exact ⟨F, isFoelnerSeq_iff_finset.mpr ⟨hne, hF⟩⟩

end DefinitionsAndBasicAPI

section TwoSidedFoelner

@[instance_reducible]
private def biRegMulAction (G : Type*) [Group G] : MulAction (G × Gᵐᵒᵖ) G where
  smul p x := p.1 * (x * p.2.unop)
  one_smul x := by change 1 * (x * (1 : Gᵐᵒᵖ).unop) = x; simp
  mul_smul p q x := by
    change (p.1 * q.1) * (x * (p.2 * q.2).unop) = p.1 * (q.1 * (x * q.2.unop) * p.2.unop)
    simp [MulOpposite.unop_mul, mul_assoc]

attribute [local instance] biRegMulAction

private lemma exists_biReiter_density {G : Type*} [Group G]
    (hG : TauCeti.HasFoelnerSets G) (K : Finset G) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : G → ℝ, 0 ≤ r ∧ r.HasFiniteSupport ∧ ∑' x, r x = 1 ∧
      (∑ g ∈ K, ∑' x, |r (g⁻¹ * x) - r x| < ε / 2) ∧
      (∑ g ∈ K, ∑' x, |r (x * g⁻¹) - r x| < ε / 2) := by
  classical
  let : TopologicalSpace G := ⊥; have : DiscreteTopology G := ⟨rfl⟩
  have : TauCeti.Amenable G := .of_hasFoelnerSets hG
  obtain ⟨p₁, hp₁_nn, hp₁_fin, hp₁_sum, hp₁_var⟩ :=
    TauCeti.Amenable.exists_sum_tsum_abs_sub_lt K (half_pos hε)
  obtain ⟨p₂, hp₂_nn, hp₂_fin, hp₂_sum, hp₂_var⟩ :=
    TauCeti.Amenable.exists_sum_tsum_abs_sub_lt (K.image Inv.inv) (half_pos hε)
  let q : G → ℝ := fun x ↦ p₂ x⁻¹
  have hq_nn : 0 ≤ q := fun x ↦ hp₂_nn x⁻¹
  have hq_fin : q.HasFiniteSupport := (hp₂_fin.image Inv.inv).subset fun x hx ↦ ⟨x⁻¹, hx, inv_inv x⟩
  have hq_sum : ∑' x, q x = 1 := ((Equiv.inv G).tsum_eq p₂).trans hp₂_sum
  have hq_var : ∑ g ∈ K, ∑' x, |q (x * g⁻¹) - q x| < ε / 2 := by
    have hterm (g : G) : ∑' x, |q (x * g⁻¹) - q x| = ∑' y, |p₂ ((g⁻¹)⁻¹ * y) - p₂ y| := by
      rw [show (fun x ↦ |q (x * g⁻¹) - q x|) = fun x ↦ |p₂ ((g⁻¹)⁻¹ * x⁻¹) - p₂ x⁻¹| by
        ext x; simp [q, mul_inv_rev]]
      exact (Equiv.inv G).tsum_eq fun y ↦ |p₂ ((g⁻¹)⁻¹ * y) - p₂ y|
    rw [Finset.sum_congr rfl fun g _ ↦ hterm g,
      ← Finset.sum_image (f := fun h ↦ ∑' y, |p₂ (h⁻¹ * y) - p₂ y|) inv_injective.injOn]
    exact hp₂_var
  let S₁ : Finset G := hp₁_fin.toFinset; let S₂ : Finset G := hq_fin.toFinset
  have hp₁_zero (y : G) (hy : y ∉ S₁) : p₁ y = 0 :=
    by_contra fun h ↦ hy (hp₁_fin.mem_toFinset.mpr h)
  have hq_zero (y : G) (hy : y ∉ S₂) : q y = 0 :=
    by_contra fun h ↦ hy (hq_fin.mem_toFinset.mpr h)
  let r : G → ℝ := fun x ↦ ∑ y ∈ S₁, p₁ y * q (y⁻¹ * x)
  have hr_nn : 0 ≤ r := fun _ ↦ Finset.sum_nonneg fun y _ ↦ mul_nonneg (hp₁_nn y) (hq_nn _)
  have hr_zero (x : G) (hx : x ∉ S₁ * S₂) : r x = 0 := Finset.sum_eq_zero fun y hyS₁ ↦ by
    have hqx : q (y⁻¹ * x) = 0 :=
      hq_zero _ fun hyS₂ ↦ hx (by simpa using Finset.mul_mem_mul hyS₁ hyS₂)
    simp [hqx]
  have hr_fin : r.HasFiniteSupport := (S₁ * S₂).finite_toSet.subset fun x hx ↦
    Finset.mem_coe.mpr (by_contra fun hxS ↦ hx (hr_zero x hxS))
  have hslice_summable (c : ℝ) (y : G) : Summable (fun x ↦ c * q (y⁻¹ * x)) :=
    summable_of_ne_finset_zero (s := y • S₂) fun x hx ↦ by
      simp [hq_zero _ fun hyS₂ ↦ hx (Finset.mem_smul_finset.mpr ⟨y⁻¹ * x, hyS₂, by simp⟩)]
  have hslice_sum (y : G) : ∑' x, q (y⁻¹ * x) = 1 := ((Equiv.mulLeft y⁻¹).tsum_eq q).trans hq_sum
  have hp₁_sum_S₁ : ∑ y ∈ S₁, p₁ y = 1 := by rw [← hp₁_sum, tsum_eq_sum hp₁_zero]
  have hr_sum : ∑' x, r x = 1 := by
    rw [Summable.tsum_finsetSum fun y _ ↦ hslice_summable (p₁ y) y,
      Finset.sum_congr rfl fun y _ ↦ tsum_mul_left]
    simpa [hslice_sum] using hp₁_sum_S₁
  have hr_left (g : G) : ∑' x, |r (g⁻¹ * x) - r x| ≤ ∑' z, |p₁ (g⁻¹ * z) - p₁ z| := by
    let T : Finset G := S₁ ∪ (g • S₁)
    have hr_T (x : G) : r x = ∑ z ∈ T, p₁ z * q (z⁻¹ * x) :=
      Finset.sum_subset Finset.subset_union_left fun z _ hz ↦ by simp [hp₁_zero z hz]
    have hrg_T (x : G) : r (g⁻¹ * x) = ∑ z ∈ T, p₁ (g⁻¹ * z) * q (z⁻¹ * x) := by
      have hbij :
          ∑ y ∈ S₁, p₁ y * q (y⁻¹ * (g⁻¹ * x)) = ∑ z ∈ g • S₁, p₁ (g⁻¹ * z) * q (z⁻¹ * x) := by
        rw [Finset.smul_finset_def, Finset.sum_image (f := fun z ↦ p₁ (g⁻¹ * z) * q (z⁻¹ * x))
          (MulAction.injective g).injOn]
        exact Finset.sum_congr rfl fun y _ ↦ by simp [smul_eq_mul, mul_assoc]
      change (∑ y ∈ S₁, p₁ y * q (y⁻¹ * (g⁻¹ * x))) = _; rw [hbij]
      refine Finset.sum_subset Finset.subset_union_right fun z _ hz ↦ ?_
      simp [hp₁_zero _ fun hm ↦ hz (Finset.mem_smul_finset.mpr ⟨g⁻¹ * z, hm, by simp⟩)]
    have hpt (x : G) : |r (g⁻¹ * x) - r x| ≤ ∑ z ∈ T, |p₁ (g⁻¹ * z) - p₁ z| * q (z⁻¹ * x) := by
      rw [hrg_T x, hr_T x, ← Finset.sum_sub_distrib]
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z _ ↦ by
        rw [← sub_mul, abs_mul, abs_of_nonneg (hq_nn _)])
    have hlhs_sum : Summable (fun x ↦ |r (g⁻¹ * x) - r x|) :=
      summable_of_ne_finset_zero (s := (g • (S₁ * S₂)) ∪ (S₁ * S₂)) fun x hx ↦ by
        have hx1 : g⁻¹ * x ∉ S₁ * S₂ := fun hm ↦
          hx (Finset.mem_union_left _ (Finset.mem_smul_finset.mpr ⟨g⁻¹ * x, hm, by simp⟩))
        simp [hr_zero _ hx1, hr_zero _ fun hm ↦ hx (Finset.mem_union_right _ hm)]
    refine (hlhs_sum.tsum_le_tsum hpt (summable_sum fun z _ ↦
      hslice_summable |p₁ (g⁻¹ * z) - p₁ z| z)).trans_eq ?_
    rw [Summable.tsum_finsetSum fun z _ ↦ hslice_summable |p₁ (g⁻¹ * z) - p₁ z| z,
      Finset.sum_congr rfl fun z _ ↦ tsum_mul_left]
    simp only [hslice_sum, mul_one]; symm; refine tsum_eq_sum fun z hz ↦ ?_
    have hz2 : g⁻¹ * z ∉ S₁ := fun hm ↦
      hz (Finset.mem_union_right _ (Finset.mem_smul_finset.mpr ⟨g⁻¹ * z, hm, by simp⟩))
    simp [hp₁_zero _ fun hm ↦ hz (Finset.mem_union_left _ hm), hp₁_zero _ hz2]
  have hr_right (g : G) : ∑' x, |r (x * g⁻¹) - r x| ≤ ∑' w, |q (w * g⁻¹) - q w| := by
    have hpt (x : G) :
        |r (x * g⁻¹) - r x| ≤ ∑ y ∈ S₁, p₁ y * |q (y⁻¹ * x * g⁻¹) - q (y⁻¹ * x)| := by
      change |∑ y ∈ S₁, p₁ y * q (y⁻¹ * (x * g⁻¹)) - ∑ y ∈ S₁, p₁ y * q (y⁻¹ * x)| ≤ _
      rw [← Finset.sum_sub_distrib]
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ ↦ by
        rw [← mul_sub, abs_mul, abs_of_nonneg (hp₁_nn y), mul_assoc])
    have hlhs_sum : Summable (fun x ↦ |r (x * g⁻¹) - r x|) :=
      summable_of_ne_finset_zero (s := (MulOpposite.op g • (S₁ * S₂)) ∪ (S₁ * S₂)) fun x hx ↦ by
        have hx1 : x * g⁻¹ ∉ S₁ * S₂ := fun hm ↦ hx (Finset.mem_union_left _
          (Finset.mem_smul_finset.mpr ⟨x * g⁻¹, hm, by simp⟩))
        simp [hr_zero _ hx1, hr_zero _ fun hm ↦ hx (Finset.mem_union_right _ hm)]
    have hq_diff_sum (y : G) : Summable (fun x ↦ p₁ y * |q (y⁻¹ * x * g⁻¹) - q (y⁻¹ * x)|) :=
      summable_of_ne_finset_zero (s := (y • (MulOpposite.op g • S₂)) ∪ (y • S₂)) fun x hx ↦ by
        have hx1 : y⁻¹ * x * g⁻¹ ∉ S₂ := fun hm ↦ hx (Finset.mem_union_left _
          (Finset.mem_smul_finset.mpr ⟨y⁻¹ * x, Finset.mem_smul_finset.mpr
            ⟨y⁻¹ * x * g⁻¹, hm, by simp⟩, by simp⟩))
        have hx2 : y⁻¹ * x ∉ S₂ := fun hm ↦
          hx (Finset.mem_union_right _ (Finset.mem_smul_finset.mpr ⟨y⁻¹ * x, hm, by simp⟩))
        simp [hq_zero _ hx1, hq_zero _ hx2]
    have hshift_eq (y : G) :
        ∑' x, |q (y⁻¹ * x * g⁻¹) - q (y⁻¹ * x)| = ∑' w, |q (w * g⁻¹) - q w| :=
      (Equiv.mulLeft y⁻¹).tsum_eq fun w ↦ |q (w * g⁻¹) - q w|
    refine (hlhs_sum.tsum_le_tsum hpt (summable_sum fun y _ ↦ hq_diff_sum y)).trans_eq ?_
    rw [Summable.tsum_finsetSum fun y _ ↦ hq_diff_sum y,
      Finset.sum_congr rfl fun y _ ↦ tsum_mul_left]
    simp only [hshift_eq, ← Finset.sum_mul, hp₁_sum_S₁, one_mul]
  exact ⟨r, hr_nn, hr_fin, hr_sum, (Finset.sum_le_sum fun g _ ↦ hr_left g).trans_lt hp₁_var,
    (Finset.sum_le_sum fun g _ ↦ hr_right g).trans_lt hq_var⟩

private lemma exists_finset_biFoelner_test {G : Type*} [Group G] [DecidableEq G]
    (hG : TauCeti.HasFoelnerSets G) (K : Finset G) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : Finset G, F.Nonempty ∧ (∀ g ∈ K, (#((g • F) ∆ F) : ℝ) < ε * #F) ∧
      (∀ g ∈ K, (#((MulOpposite.op g • F) ∆ F) : ℝ) < ε * #F) := by
  obtain ⟨r, hr_nn, hr_fin, hr_sum, hr_varL, hr_varR⟩ := exists_biReiter_density hG K hε
  let K_left : Finset (G × Gᵐᵒᵖ) := K.image fun g ↦ (g, (1 : Gᵐᵒᵖ))
  let K_right : Finset (G × Gᵐᵒᵖ) := K.image fun g ↦ ((1 : G), MulOpposite.op g)
  have hinj_left : Function.Injective (fun g : G ↦ (g, (1 : Gᵐᵒᵖ))) := fun _ _ h ↦ (Prod.mk.inj h).1
  have hinj_right : Function.Injective (fun g : G ↦ ((1 : G), MulOpposite.op g)) :=
    fun _ _ h ↦ MulOpposite.op_injective (Prod.mk.inj h).2
  have hsum_bi : ∑ p ∈ K_left ∪ K_right, ∑' x, |r (p⁻¹ • x) - r x| < ε * ∑' x, r x := by
    have hu := Finset.sum_union_inter (s₁ := K_left) (s₂ := K_right)
      (f := fun p : G × Gᵐᵒᵖ ↦ ∑' x, |r (p⁻¹ • x) - r x|)
    have hinter_nn : 0 ≤ ∑ p ∈ K_left ∩ K_right, ∑' x, |r (p⁻¹ • x) - r x| :=
      Finset.sum_nonneg fun _ _ ↦ tsum_nonneg fun _ ↦ abs_nonneg _
    have hsum_L : ∑ p ∈ K_left, ∑' x, |r (p⁻¹ • x) - r x| < ε / 2 := by
      rw [Finset.sum_image hinj_left.injOn, show
        (∑ g ∈ K, ∑' x, |r ((g, (1 : Gᵐᵒᵖ))⁻¹ • x) - r x|) =
          ∑ g ∈ K, ∑' x, |r (g⁻¹ * x) - r x| from Finset.sum_congr rfl fun g _ ↦ by
          congr with x; change |r (g⁻¹ * (x * (1 : Gᵐᵒᵖ)⁻¹.unop)) - r x| = _; simp]
      exact hr_varL
    have hsum_R : ∑ p ∈ K_right, ∑' x, |r (p⁻¹ • x) - r x| < ε / 2 := by
      rw [Finset.sum_image hinj_right.injOn, show
        (∑ g ∈ K, ∑' x, |r (((1 : G), MulOpposite.op g)⁻¹ • x) - r x|) =
          ∑ g ∈ K, ∑' x, |r (x * g⁻¹) - r x| from Finset.sum_congr rfl fun g _ ↦ by
          congr with x; change |r ((1 : G)⁻¹ * (x * (MulOpposite.op g)⁻¹.unop)) - r x| = _; simp]
      exact hr_varR
    rw [hr_sum, mul_one]; linarith
  obtain ⟨F, hF_ne, hF_bi⟩ :=
    TauCeti.exists_finset_card_smul_symmDiff_lt_of_sum_tsum_lt (G := G × Gᵐᵒᵖ) hr_nn hr_fin hsum_bi
  refine ⟨F, hF_ne, fun g hg ↦ ?_, fun g hg ↦ ?_⟩
  · have hsmul_eq : ((g, (1 : Gᵐᵒᵖ)) • F : Finset G) = g • F := by
      ext x; simp only [Finset.mem_smul_finset]
      exact exists_congr fun y ↦ and_congr_right fun _ ↦ by change g * (y * 1) = x ↔ _; simp
    simpa [hsmul_eq] using hF_bi (g, 1) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hg))
  · have hsmul_eq : (((1 : G), MulOpposite.op g) • F : Finset G) = MulOpposite.op g • F := by
      ext x; simp only [Finset.mem_smul_finset]
      exact exists_congr fun y ↦ and_congr_right fun _ ↦ by change 1 * (y * g) = x ↔ _; simp
    simpa [hsmul_eq] using
      hF_bi (1, MulOpposite.op g) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hg))

/-- **Existence of discrete two-sided Følner sequences**: every countable group `G` with Følner
sets (`TauCeti.HasFoelnerSets G`) admits a two-sided Følner sequence `F : ℕ → Finset G`. -/
theorem exists_isBiFoelnerSeq {G : Type*} [Group G] [Countable G]
    (hG : TauCeti.HasFoelnerSets G) :
    ∃ F : ℕ → Finset G, IsBiFoelnerSeq F := by
  classical
  choose F hne hleft hright using fun i : Finset G × ℕ ↦
    exists_finset_biFoelner_test hG i.1 (show (0 : ℝ) < 1 / (i.2 + 1) by positivity)
  obtain ⟨a, -, ha⟩ := exists_seq_monotone_tendsto_atTop_atTop (Finset G × ℕ)
  have hsnd : Tendsto (fun p : Finset G × ℕ ↦ p.2) atTop atTop :=
    tendsto_atTop_atTop_of_monotone (fun _ _ h ↦ (Prod.le_def.mp h).2) fun m ↦ ⟨(∅, m), le_rfl⟩
  have hbound : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((a n).2 + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp (hsnd.comp ha)
  have hsqueeze {B : G → ℕ → ℕ}
      (hB : ∀ (n : ℕ) (g : G), g ∈ (a n).1 → (B g n : ℝ) < (1 / ((a n).2 + 1)) * #(F (a n)))
      (g : G) : Tendsto (fun n ↦ (B g n : ℝ) / #(F (a n))) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound
      (Eventually.of_forall fun _ ↦ by positivity) ?_
    filter_upwards [ha.eventually (eventually_ge_atTop ({g}, 0))] with n hn
    have hpos : (0 : ℝ) < #(F (a n)) := Nat.cast_pos.mpr (hne (a n)).card_pos
    exact ((div_lt_iff₀ hpos).mpr
      (hB n g ((Prod.le_def.mp hn).1 (Finset.mem_singleton_self g)))).le
  exact ⟨F ∘ a,
    isFoelnerSeq_iff_finset.mpr ⟨fun n ↦ hne (a n), hsqueeze fun n g hg ↦ hleft (a n) g hg⟩,
    isRightFoelnerSeq_iff_finset.mpr ⟨fun n ↦ hne (a n), hsqueeze fun n g hg ↦ hright (a n) g hg⟩⟩

end TwoSidedFoelner

end Group

/-! ### 2. Ergodic Decomposition of Countable Amenable Group Actions -/

namespace MeasureTheory

section ErgodicDecompositionHelpers

private lemma abs_measureReal_sub_le_symmDiff {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsFiniteMeasure ν] (A B : Set Ω) : |ν.real A - ν.real B| ≤ ν.real (A ∆ B) := by
  have hle (S T : Set Ω) : ν.real S ≤ ν.real T + ν.real (S ∆ T) := by
    refine (measureReal_mono fun x hx ↦ ?_).trans (measureReal_union_le _ _)
    by_cases hxT : x ∈ T
    · exact Or.inl hxT
    · exact Or.inr (Or.inl ⟨hx, hxT⟩)
  have h1 := hle A B
  have h2 : ν.real B ≤ ν.real A + ν.real (A ∆ B) := by simpa only [symmDiff_comm] using hle B A
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma measureReal_le_one_of_prob {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] (s : Set Ω) : ν.real s ≤ 1 :=
  (measureReal_mono (Set.subset_univ s)).trans_eq probReal_univ

private lemma integrable_of_measurable_le_const {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsFiniteMeasure ν] {f : Ω → ℝ} (hf : Measurable f) (C : ℝ) (hb : ∀ x, |f x| ≤ C) :
    Integrable f ν :=
  Integrable.of_bound hf.aestronglyMeasurable C (Eventually.of_forall fun x ↦ by
    simpa only [Real.norm_eq_abs] using hb x)

private lemma integrable_abs_sub_of_unit {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsFiniteMeasure ν] {f g : Ω → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hfb : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (hgb : ∀ x, 0 ≤ g x ∧ g x ≤ 1) :
    Integrable (fun x ↦ |f x - g x|) ν :=
  integrable_of_measurable_le_const (continuous_abs.measurable.comp (hf.sub hg)) 2 fun x ↦ by
    rw [abs_abs]
    exact abs_le.mpr ⟨by linarith [(hfb x).1, (hgb x).2], by linarith [(hfb x).2, (hgb x).1]⟩

/-- Shared σ-algebra symmetric-difference approximation lemma: if a Boolean algebra `𝒞` of
measurable sets generates the ambient measurable space on `Ω`, then every measurable set can be
approximated arbitrarily closely in `ν.real (B ∆ C)` by elements `C ∈ 𝒞` for any finite measure
`ν`. -/
private lemma exists_symmDiff_measureReal_lt_of_generateFrom {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (ν : Measure Ω) [IsFiniteMeasure ν] {𝒞 : Set (Set Ω)}
    (hgen : mΩ = MeasurableSpace.generateFrom 𝒞) (hempty : ∅ ∈ 𝒞)
    (hmeas : ∀ C ∈ 𝒞, MeasurableSet C) (hcompl : ∀ C ∈ 𝒞, Cᶜ ∈ 𝒞)
    (hunion : ∀ C₁ ∈ 𝒞, ∀ C₂ ∈ 𝒞, C₁ ∪ C₂ ∈ 𝒞) {B : Set Ω} (hB : MeasurableSet B)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C ∈ 𝒞, ν.real (B ∆ C) < ε := by
  let m𝒜 : MeasurableSpace Ω :=
    { MeasurableSet' S := MeasurableSet S ∧ ∀ δ : ℝ, 0 < δ → ∃ C ∈ 𝒞, ν.real (S ∆ C) < δ
      measurableSet_empty := ⟨.empty, fun _ hδ ↦ ⟨∅, hempty, by simpa using hδ⟩⟩
      measurableSet_compl := fun S ⟨hSm, hS⟩ ↦ ⟨hSm.compl, fun δ hδ ↦ by
        obtain ⟨C, hC, hlt⟩ := hS δ hδ
        exact ⟨Cᶜ, hcompl C hC, by simpa only [compl_symmDiff_compl] using hlt⟩⟩
      measurableSet_iUnion := fun f hf ↦ by
        have hfm : ∀ n, MeasurableSet (f n) := fun n ↦ (hf n).1
        refine ⟨.iUnion hfm, fun δ hδ ↦ ?_⟩
        let U (N : ℕ) : Set Ω := ⋃ i ∈ Finset.range N, f i
        have hfin (N : ℕ) : ∀ η : ℝ, 0 < η → ∃ C ∈ 𝒞, ν.real (U N ∆ C) < η := by
          induction N with
          | zero => intro _ hη; exact ⟨∅, hempty, by simpa [U] using hη⟩
          | succ N ih =>
              intro η hη
              obtain ⟨C₁, hC₁, hlt₁⟩ := ih (η / 2) (half_pos hη)
              obtain ⟨C₂, hC₂, hlt₂⟩ := (hf N).2 (η / 2) (half_pos hη)
              refine ⟨C₁ ∪ C₂, hunion C₁ hC₁ C₂ hC₂, ?_⟩
              have hu : U (N + 1) = U N ∪ f N := by
                ext x; simp only [U, Set.mem_iUnion, Finset.mem_range, Set.mem_union]
                exact ⟨fun ⟨i, hi, hxi⟩ ↦ (Nat.lt_succ_iff_lt_or_eq.mp hi).elim
                  (fun h ↦ Or.inl ⟨i, h, hxi⟩) (fun h ↦ Or.inr (h ▸ hxi)),
                  fun h ↦ h.elim (fun ⟨i, hi, hxi⟩ ↦ ⟨i, Nat.lt_succ_of_lt hi, hxi⟩)
                    (fun hxf ↦ ⟨N, Nat.lt_succ_self N, hxf⟩)⟩
              have hsd : (U N ∪ f N) ∆ (C₁ ∪ C₂) ⊆ (U N ∆ C₁) ∪ (f N ∆ C₂) := fun x hx ↦ by
                simp only [Set.mem_symmDiff, Set.mem_union] at hx ⊢; tauto
              rw [hu]
              exact ((measureReal_mono hsd).trans (measureReal_union_le _ _)).trans_lt
                (by linarith)
        have hU_meas (N : ℕ) : MeasurableSet (U N) :=
          MeasurableSet.biUnion (Finset.countable_toSet (Finset.range N)) fun i _ ↦ hfm i
        have hU_mono : Monotone U := fun _ n hmn x hx ↦ by
          simp only [U, Set.mem_iUnion, Finset.mem_range] at hx ⊢
          exact let ⟨i, hi, hxi⟩ := hx; ⟨i, hi.trans_le hmn, hxi⟩
        have hU_union : (⋃ N : ℕ, U N) = ⋃ i : ℕ, f i := by
          ext x; simp only [U, Set.mem_iUnion, Finset.mem_range]
          exact ⟨fun ⟨_, i, _, hxi⟩ ↦ ⟨i, hxi⟩, fun ⟨i, hxi⟩ ↦ ⟨i + 1, i, Nat.lt_succ_self i, hxi⟩⟩
        have htend_real : Tendsto (fun N ↦ ν.real (U N)) atTop (𝓝 (ν.real (⋃ i, f i))) :=
          (ENNReal.tendsto_toReal (measure_ne_top ν _)).comp
            (hU_union ▸ tendsto_measure_iUnion_atTop hU_mono)
        have htend_diff : Tendsto (fun N ↦ ν.real (⋃ i, f i) - ν.real (U N)) atTop (𝓝 0) := by
          simpa using (tendsto_const_nhds (x := ν.real (⋃ i, f i))).sub htend_real
        obtain ⟨N, hN⟩ := (htend_diff.eventually (gt_mem_nhds (half_pos hδ))).exists
        have hsub : U N ⊆ ⋃ i, f i := fun x hx ↦ hU_union ▸ Set.mem_iUnion.mpr ⟨N, hx⟩
        have hsd_U : ((⋃ i, f i) ∆ U N) = (⋃ i, f i) \ U N := by
          ext x; simp only [Set.mem_symmDiff, Set.mem_sdiff]
          exact ⟨fun h ↦ h.elim id fun ⟨hxU, hn⟩ ↦ (hn (hsub hxU)).elim, Or.inl⟩
        have hdiff_eq : ν.real ((⋃ i, f i) ∆ U N) = ν.real (⋃ i, f i) - ν.real (U N) := by
          rw [hsd_U, measureReal_sdiff hsub (hU_meas N)]
        obtain ⟨C, hC, hltC⟩ := hfin N (δ / 2) (half_pos hδ)
        exact ⟨C, hC, ((measureReal_mono (symmDiff_triangle (⋃ i, f i) (U N) C)).trans
          (measureReal_union_le _ _)).trans_lt (by linarith)⟩ }
  have hle : mΩ ≤ m𝒜 := hgen ▸ MeasurableSpace.generateFrom_le fun C hC ↦
    ⟨hmeas C hC, fun _ hδ ↦ ⟨C, hC, by simpa using hδ⟩⟩
  exact (hle B hB).2 ε hε

/-- Sub-`MeasurableSpace X` of strictly `G`-invariant measurable subsets of `X`. -/
@[instance_reducible]
private def invMS (G X : Type*) [SMul G X] [MeasurableSpace X] : MeasurableSpace X where
  MeasurableSet' s := MeasurableSet s ∧ ∀ g : G, (g • ·) ⁻¹' s = s
  measurableSet_empty := ⟨.empty, fun _ ↦ rfl⟩
  measurableSet_compl s hs := ⟨hs.1.compl, fun g ↦ by rw [Set.preimage_compl, hs.2 g]⟩
  measurableSet_iUnion f hf :=
    ⟨.iUnion fun i ↦ (hf i).1, fun g ↦ by simp [Set.preimage_iUnion, fun i ↦ (hf i).2 g]⟩

private lemma invMS_le {G X : Type*} [SMul G X] [mX : MeasurableSpace X] :
    @invMS G X _ mX ≤ mX := fun _ hs ↦ hs.1

private lemma aestronglyMeasurable_invMS_of_forall_smul_ae_eq
    {G X : Type*} [Group G] [Countable G] [mX : MeasurableSpace X] [MulAction G X]
    [MeasurableConstSMul G X] {μ : Measure X} [SMulInvariantMeasure G X μ]
    {f : X → ℝ} (hf : AEStronglyMeasurable f μ) (hinv : ∀ g : G, f ∘ (g • ·) =ᵐ[μ] f) :
    AEStronglyMeasurable[@invMS G X _ mX] f μ := by
  let f₀ : X → ℝ := hf.mk f
  have hf₀_meas : Measurable f₀ := hf.stronglyMeasurable_mk.measurable
  have hf₀_eq : f =ᵐ[μ] f₀ := hf.ae_eq_mk
  have hf₀_inv (g : G) : f₀ ∘ (g • ·) =ᵐ[μ] f₀ :=
    ((measurePreserving_smul g μ).quasiMeasurePreserving.ae_eq_comp hf₀_eq.symm).trans
      ((hinv g).trans hf₀_eq)
  let E : Set X := {x : X | ∀ g : G, f₀ (g • x) = f₀ x}
  have hE_meas : MeasurableSet E := by
    rw [show E = ⋂ g : G, {x : X | f₀ (g • x) = f₀ x} by ext x; simp [E]]
    exact MeasurableSet.iInter fun g ↦
      measurableSet_eq_fun (hf₀_meas.comp (measurable_const_smul g)) hf₀_meas
  have hE_strict (h : G) : (h • ·) ⁻¹' E = E := by
    ext x; simp only [Set.mem_preimage, E, Set.mem_ofPred_eq]
    refine ⟨fun hx g ↦ ?_, fun hx g ↦ by rw [← mul_smul]; exact (hx (g * h)).trans (hx h).symm⟩
    have h1 := hx (g * h⁻¹); have h2 := hx h⁻¹
    rw [mul_smul, inv_smul_smul] at h1; rw [inv_smul_smul] at h2; exact h1.trans h2.symm
  let f' : X → ℝ := E.indicator f₀
  have hf'_strict (h : G) (x : X) : f' (h • x) = f' x := by
    by_cases hx : x ∈ E
    · have hhx : h • x ∈ E := by rwa [← Set.mem_preimage, hE_strict h]
      simp only [f', Set.indicator_of_mem hx, Set.indicator_of_mem hhx]; exact hx h
    · have hhx : h • x ∉ E := by rwa [← Set.mem_preimage, hE_strict h]
      simp [f', Set.indicator_of_notMem hx, Set.indicator_of_notMem hhx]
  have hf'_meas_inv : Measurable[@invMS G X _ mX] f' := fun B hB ↦
    ⟨(hf₀_meas.indicator hE_meas) hB, fun g ↦ by ext x; simp [hf'_strict g x]⟩
  have hf'_ae : f =ᵐ[μ] f' := hf₀_eq.trans (by
    filter_upwards [ae_all_iff.mpr hf₀_inv] with x hx
    exact (Set.indicator_of_mem (show x ∈ E from hx) f₀).symm)
  exact hf'_meas_inv.stronglyMeasurable.aestronglyMeasurable.congr hf'_ae.symm

/-- $L^2(\mu)$ mean ergodic convergence along a left Følner sequence `F` onto `condExpL2` for
`invMS G X`. -/
private lemma tendsto_Lp_foelnerAverage_condExpL2
    {G X : Type*} [Group G] [Countable G] [mX : MeasurableSpace X] [MulAction G X]
    [MeasurableConstSMul G X] (μ : Measure X) [SMulInvariantMeasure G X μ]
    {F : ℕ → Finset G} (hF : Group.IsFoelnerSeq F) [Fact (@invMS G X _ mX ≤ mX)]
    (v : Lp ℝ 2 μ) : Tendsto (fun n ↦ ((F n).card : ℝ)⁻¹ • ∑ g ∈ F n,
      (Lp.compMeasurePreservingₗᵢ ℝ (g • ·) (measurePreserving_smul g μ)).toContinuousLinearMap v)
      atTop (𝓝 (condExpL2 ℝ ℝ (invMS_le (G := G) (X := X)) v : Lp ℝ 2 μ)) := by
  classical
  let Uᵢ (g : G) : Lp ℝ 2 μ →ₗᵢ[ℝ] Lp ℝ 2 μ :=
    Lp.compMeasurePreservingₗᵢ ℝ (g • ·) (measurePreserving_smul g μ)
  let U (g : G) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ := (Uᵢ g).toContinuousLinearMap
  have hU_norm (g : G) (w : Lp ℝ 2 μ) : ‖U g w‖ = ‖w‖ := (Uᵢ g).norm_map w
  have hU_coe (g : G) (w : Lp ℝ 2 μ) : (U g w : X → ℝ) =ᵐ[μ] (w : X → ℝ) ∘ (g • ·) := by
    change (Uᵢ g w : X → ℝ) =ᵐ[μ] _; rw [Lp.coe_compMeasurePreservingₗᵢ]
    exact Lp.coeFn_compMeasurePreserving w (measurePreserving_smul g μ)
  have hU_comp (g h : G) (w : Lp ℝ 2 μ) : U g (U h w) = U (h * g) w := by
    apply Lp.ext
    exact (hU_coe g (U h w)).trans <|
      ((measurePreserving_smul g μ).quasiMeasurePreserving.ae_eq_comp (hU_coe h w)).trans <|
        (Filter.EventuallyEq.of_eq (funext fun x ↦ by simp [Function.comp_apply, mul_smul])).trans
          (hU_coe (h * g) w).symm
  have hmem_M_iff (w : Lp ℝ 2 μ) :
      w ∈ lpMeas ℝ ℝ (@invMS G X _ mX) 2 μ ↔ ∀ g : G, U g w = w := by
    rw [mem_lpMeas_iff_aestronglyMeasurable]
    refine ⟨fun hw g ↦ ?_, fun hw ↦ ?_⟩
    · let w₀ : X → ℝ := hw.mk w
      have hw₀_meas : Measurable[@invMS G X _ mX] w₀ := hw.stronglyMeasurable_mk.measurable
      have hw₀_strict (x : X) : w₀ (g • x) = w₀ x := by
        have hS := (hw₀_meas (measurableSet_singleton (w₀ x))).2 g
        have hx : x ∈ w₀ ⁻¹' {w₀ x} := rfl; rwa [← hS] at hx
      apply Lp.ext
      exact (hU_coe g w).trans <|
        ((measurePreserving_smul g μ).quasiMeasurePreserving.ae_eq_comp hw.ae_eq_mk).trans <|
          (Filter.EventuallyEq.of_eq (funext hw₀_strict)).trans hw.ae_eq_mk.symm
    · refine aestronglyMeasurable_invMS_of_forall_smul_ae_eq (Lp.aestronglyMeasurable w) fun g ↦ ?_
      simpa only [hw g] using (hU_coe g w).symm
  let avgLp (n : ℕ) (w : Lp ℝ 2 μ) : Lp ℝ 2 μ := ((F n).card : ℝ)⁻¹ • ∑ g ∈ F n, U g w
  have havg_add (n : ℕ) (w₁ w₂ : Lp ℝ 2 μ) : avgLp n (w₁ + w₂) = avgLp n w₁ + avgLp n w₂ := by
    simp [avgLp, map_add, Finset.sum_add_distrib, smul_add]
  have havg_smul (n : ℕ) (c : ℝ) (w : Lp ℝ 2 μ) : avgLp n (c • w) = c • avgLp n w := by
    simp only [avgLp, map_smul, ← Finset.smul_sum, smul_comm ((F n).card : ℝ)⁻¹ c]
  have havg_norm (n : ℕ) (w : Lp ℝ 2 μ) : ‖avgLp n w‖ ≤ ‖w‖ := by
    have hFn_pos : (0 : ℝ) < #(F n) := Nat.cast_pos.mpr (hF.1 n).card_pos
    simp only [avgLp, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hFn_pos]
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hFn_pos.le)).trans_eq ?_
    simp [hU_norm, Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hFn_pos.ne']
  have havg_fixed (n : ℕ) {w : Lp ℝ 2 μ}
      (hw : w ∈ lpMeas ℝ ℝ (@invMS G X _ mX) 2 μ) : avgLp n w = w := by
    have hFn_pos : (0 : ℝ) < #(F n) := Nat.cast_pos.mpr (hF.1 n).card_pos
    simp only [avgLp, (hmem_M_iff w).mp hw, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ,
      smul_smul, inv_mul_cancel₀ hFn_pos.ne', one_smul]
  have hF_fin := Group.isFoelnerSeq_iff_finset.mp hF
  have havg_cobound (h : G) (u : Lp ℝ 2 μ) : Tendsto (fun n ↦ avgLp n (u - U h u)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (by simpa using (hF_fin.2 h).mul_const ‖u‖)
    have hFn_pos : (0 : ℝ) < #(F n) := Nat.cast_pos.mpr (hF_fin.1 n).card_pos
    have hsum_eq : ∑ g ∈ F n, U g (u - U h u) =
        (∑ g ∈ F n \ (h • F n), U g u) - ∑ k ∈ (h • F n) \ F n, U k u := by
      have hbij : ∑ g ∈ F n, U g (U h u) = ∑ k ∈ h • F n, U k u := by
        rw [Finset.smul_finset_def,
          Finset.sum_image (f := fun k ↦ U k u) (MulAction.injective h).injOn]
        exact Finset.sum_congr rfl fun g _ ↦ hU_comp g h u
      simp only [map_sub, Finset.sum_sub_distrib, hbij]
      exact Finset.sum_sdiff_sub_sum_sdiff.symm
    have hcard_sd : #((h • F n) ∆ F n) = #(F n \ (h • F n)) + #((h • F n) \ F n) := by
      rw [symmDiff_comm, Finset.symmDiff_def, Finset.card_union_of_disjoint disjoint_sdiff_sdiff]
    have hnorm_diff : ‖(∑ g ∈ F n \ (h • F n), U g u) - ∑ k ∈ (h • F n) \ F n, U k u‖ ≤
        (#((h • F n) ∆ F n) : ℝ) * ‖u‖ := by
      have h1 : ‖∑ g ∈ F n \ (h • F n), U g u‖ ≤ (#(F n \ (h • F n)) : ℝ) * ‖u‖ :=
        (norm_sum_le _ _).trans (by simp [hU_norm, Finset.sum_const, nsmul_eq_mul])
      have h2 : ‖∑ k ∈ (h • F n) \ F n, U k u‖ ≤ (#((h • F n) \ F n) : ℝ) * ‖u‖ :=
        (norm_sum_le _ _).trans (by simp [hU_norm, Finset.sum_const, nsmul_eq_mul])
      refine (norm_sub_le _ _).trans ((add_le_add h1 h2).trans_eq ?_)
      rw [← add_mul, ← Nat.cast_add, hcard_sd]
    simp only [avgLp, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hFn_pos, hsum_eq]
    exact (mul_le_mul_of_nonneg_left hnorm_diff (inv_nonneg.mpr hFn_pos.le)).trans_eq (by ring)
  let W : Submodule ℝ (Lp ℝ 2 μ) :=
    Submodule.span ℝ {w : Lp ℝ 2 μ | ∃ (h : G) (u : Lp ℝ 2 μ), w = u - U h u}
  have havg_W : ∀ w ∈ W, Tendsto (fun n ↦ avgLp n w) atTop (𝓝 0) := fun w hw ↦
    Submodule.span_induction (fun _ ⟨h, u, hu⟩ ↦ hu ▸ havg_cobound h u) (by simp [avgLp])
      (fun _ _ _ _ hx hy ↦ by simpa [havg_add] using hx.add hy)
      (fun c _ _ hx ↦ by simpa [havg_smul] using hx.const_smul c) hw
  have havg_clos : ∀ w ∈ W.topologicalClosure, Tendsto (fun n ↦ avgLp n w) atTop (𝓝 0) := by
    intro w hw; rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨w₀, hw₀W, hw₀_d⟩ := Metric.mem_closure_iff.mp hw (ε / 2) (half_pos hε)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (havg_W w₀ hw₀W) (ε / 2) (half_pos hε)
    refine ⟨N, fun n hn ↦ ?_⟩; rw [dist_eq_norm] at hw₀_d
    have hN' := dist_zero_right (avgLp n w₀) ▸ hN n hn
    rw [dist_zero_right, show avgLp n w = avgLp n (w - w₀) + avgLp n w₀ by
      rw [← havg_add, sub_add_cancel]]
    exact ((norm_add_le _ _).trans (add_le_add (havg_norm n (w - w₀)) le_rfl)).trans_lt
      (by linarith)
  have hW_orth_le_M : Wᗮ ≤ lpMeas ℝ ℝ (@invMS G X _ mX) 2 μ :=
    fun z hz ↦ (hmem_M_iff z).mpr fun h ↦ by
      have hinner : ⟪z - U h z, z⟫_ℝ = 0 := hz (z - U h z) (Submodule.subset_span ⟨h, z, rfl⟩)
      have hnorm_sq : ‖z - U h z‖ ^ 2 = 0 := by
        have h1 : ‖z - U h z‖ ^ 2 = ⟪z - U h z, z - U h z⟫_ℝ := (real_inner_self_eq_norm_sq _).symm
        have h2 : ⟪U h z, U h z⟫_ℝ = ⟪z, z⟫_ℝ := by
          rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hU_norm h z]
        have hcomm : ⟪U h z, z⟫_ℝ = ⟪z, U h z⟫_ℝ := real_inner_comm _ _
        rw [inner_sub_left] at hinner
        rw [h1, inner_sub_left, inner_sub_right, inner_sub_right, h2, hcomm]
        linarith
      exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_sq))).symm
  have hM_orth_le_clos : (lpMeas ℝ ℝ (@invMS G X _ mX) 2 μ)ᗮ ≤ W.topologicalClosure :=
    (Submodule.orthogonal_le hW_orth_le_M).trans_eq W.orthogonal_orthogonal_eq_closure
  have hcoe : ((condExpL2 ℝ ℝ (invMS_le (G := G) (X := X)) v :
      lpMeas ℝ ℝ (@invMS G X _ mX) 2 μ) : Lp ℝ 2 μ) =
      (lpMeas ℝ ℝ (@invMS G X _ mX) 2 μ).starProjection v :=
    Submodule.coe_orthogonalProjectionOnto_apply _ v
  rw [hcoe]
  let P := (lpMeas ℝ ℝ (@invMS G X _ mX) 2 μ).starProjection v
  have herr := havg_clos (v - P) (hM_orth_le_clos (Submodule.sub_starProjection_mem_orthogonal v))
  have hdecomp : (fun n ↦ ((F n).card : ℝ)⁻¹ • ∑ g ∈ F n, U g v) =
      fun n ↦ P + avgLp n (v - P) := by
    funext n
    have hfix : avgLp n P = P := havg_fixed n (Submodule.starProjection_apply_mem _ v)
    have hadd : avgLp n v = avgLp n P + avgLp n (v - P) := by rw [← havg_add, add_sub_cancel]
    change avgLp n v = P + avgLp n (v - P); rw [hadd, hfix]
  rw [hdecomp]
  simpa only [add_zero] using (tendsto_const_nhds (x := P)).add herr

/-- $L^1(\mu)$ mean ergodic convergence along a left Følner sequence `F` onto conditional
expectation with respect to `invMS G X`. -/
private lemma tendsto_integral_abs_foelnerAverage_sub_condExp
    {G X : Type*} [Group G] [Countable G] [mX : MeasurableSpace X] [MulAction G X]
    [MeasurableConstSMul G X] (μ : Measure X) [IsFiniteMeasure μ]
    [SMulInvariantMeasure G X μ] {F : ℕ → Finset G} (hF : Group.IsFoelnerSeq F)
    {f : X → ℝ} (hf : MemLp f 2 μ) :
    Tendsto
      (fun n ↦ ∫ x, |((F n).card : ℝ)⁻¹ * (∑ g ∈ F n, f (g • x)) -
        μ[f | @invMS G X _ mX] x| ∂μ)
      atTop (𝓝 0) := by
  have hm : @invMS G X _ mX ≤ mX := invMS_le
  have : Fact (@invMS G X _ mX ≤ mX) := ⟨hm⟩
  let v : Lp ℝ 2 μ := hf.toLp f
  let U (g : G) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
    (Lp.compMeasurePreservingₗᵢ ℝ (g • ·) (measurePreserving_smul g μ)).toContinuousLinearMap
  have hL2 := tendsto_Lp_foelnerAverage_condExpL2 μ hF v
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'] at hL2
  have hf_int : Integrable f μ := hf.integrable one_le_two
  have hproj_ae : ((condExpL2 ℝ ℝ hm v : Lp ℝ 2 μ) : X → ℝ) =ᵐ[μ] μ[f | @invMS G X _ mX] := by
    have h1 := (Lp.memLp v).condExpL2_ae_eq_condExp' (𝕜 := ℝ) hm (hf_int.congr hf.coeFn_toLp.symm)
    rw [Lp.toLp_coeFn] at h1; exact h1.trans (condExp_congr_ae hf.coeFn_toLp)
  have havg_ae (n : ℕ) : (((((F n).card : ℝ)⁻¹ • ∑ g ∈ F n, U g v) : Lp ℝ 2 μ) : X → ℝ) =ᵐ[μ]
      fun x ↦ ((F n).card : ℝ)⁻¹ * ∑ g ∈ F n, f (g • x) := by
    have hsum_ae : ((∑ g ∈ F n, U g v : Lp ℝ 2 μ) : X → ℝ) =ᵐ[μ]
        fun x ↦ ∑ g ∈ F n, f (g • x) := by
      refine (Lp.coeFn_fun_finsetSum (F n) fun g ↦ U g v).trans ?_
      have hall : ∀ᵐ x ∂μ, ∀ g ∈ F n, (U g v : X → ℝ) x = f (g • x) :=
        (eventually_all_finset (F n)).mpr fun g _ ↦ by
          change (Lp.compMeasurePreservingₗᵢ ℝ (g • ·)
            (measurePreserving_smul g μ) v : X → ℝ) =ᵐ[μ] f ∘ (g • ·)
          rw [Lp.coe_compMeasurePreservingₗᵢ]
          exact (Lp.coeFn_compMeasurePreserving v (measurePreserving_smul g μ)).trans
            ((measurePreserving_smul g μ).quasiMeasurePreserving.ae_eq_comp hf.coeFn_toLp)
      filter_upwards [hall] with x hx using Finset.sum_congr rfl hx
    refine (Lp.coeFn_smul ((F n).card : ℝ)⁻¹ (∑ g ∈ F n, U g v)).trans ?_
    filter_upwards [hsum_ae] with x hx; rw [Pi.smul_apply, smul_eq_mul, hx]
  have heLp : Tendsto
      (fun n ↦ eLpNorm ((fun x ↦ ((F n).card : ℝ)⁻¹ * ∑ g ∈ F n, f (g • x)) -
        μ[f | @invMS G X _ mX]) 2 μ) atTop (𝓝 0) :=
    Filter.Tendsto.congr (fun n ↦ eLpNorm_congr_ae ((havg_ae n).sub hproj_ae)) hL2
  simpa only [Pi.sub_apply, Real.norm_eq_abs] using
    TauCeti.MeasureTheory.tendsto_integral_norm_of_tendsto_eLpNorm one_le_two heLp

/-- Countable Boolean algebra of measurable subsets generating a `CountablyGenerated` measurable
space `X`, built as the increasing union of finite partition-generated σ-algebras. -/
private noncomputable def genAlgebra (X : Type*) [MeasurableSpace X]
    [MeasurableSpace.CountablyGenerated X] : Set (Set X) :=
  ⋃ n : ℕ, {s : Set X |
    MeasurableSet[MeasurableSpace.generateFrom (MeasurableSpace.countablePartition X n)] s}

private lemma countable_genAlgebra (X : Type*) [MeasurableSpace X]
    [MeasurableSpace.CountablyGenerated X] : (genAlgebra X).Countable :=
  Set.countable_iUnion fun n ↦
    ((MeasurableSpace.finite_countablePartition X n).powerset.image Set.sUnion).countable.mono
      fun s hs ↦
        let ⟨_S, hS_sub, heq⟩ :=
          (MeasurableSpace.measurableSet_generateFrom_countablePartition_iff n s).mp hs
        heq ▸ Set.mem_image_of_mem Set.sUnion (Set.mem_powerset hS_sub)

private lemma empty_mem_genAlgebra (X : Type*) [MeasurableSpace X]
    [MeasurableSpace.CountablyGenerated X] : ∅ ∈ genAlgebra X :=
  Set.mem_iUnion.mpr ⟨0,
    (MeasurableSpace.generateFrom (MeasurableSpace.countablePartition X 0)).measurableSet_empty⟩

private lemma measurableSet_of_mem_genAlgebra {X : Type*} [MeasurableSpace X]
    [MeasurableSpace.CountablyGenerated X] {s : Set X} (hs : s ∈ genAlgebra X) :
    MeasurableSet s :=
  let ⟨n, hn⟩ := Set.mem_iUnion.mp hs
  MeasurableSpace.generateFrom_countablePartition_le X n s hn

private lemma compl_mem_genAlgebra {X : Type*} [MeasurableSpace X]
    [MeasurableSpace.CountablyGenerated X] {s : Set X} (hs : s ∈ genAlgebra X) :
    sᶜ ∈ genAlgebra X :=
  let ⟨n, hn⟩ := Set.mem_iUnion.mp hs
  Set.mem_iUnion.mpr ⟨n,
    (MeasurableSpace.generateFrom (MeasurableSpace.countablePartition X n)).measurableSet_compl
      s hn⟩

private lemma union_mem_genAlgebra {X : Type*} [MeasurableSpace X]
    [MeasurableSpace.CountablyGenerated X] {s t : Set X} (hs : s ∈ genAlgebra X)
    (ht : t ∈ genAlgebra X) : s ∪ t ∈ genAlgebra X := by
  obtain ⟨n₁, hn₁⟩ := Set.mem_iUnion.mp hs
  obtain ⟨n₂, hn₂⟩ := Set.mem_iUnion.mp ht
  have hmono : Monotone fun n ↦
      MeasurableSpace.generateFrom (MeasurableSpace.countablePartition X n) :=
    monotone_nat_of_le_succ (MeasurableSpace.generateFrom_countablePartition_le_succ X)
  have h₁ : MeasurableSet[MeasurableSpace.generateFrom
      (MeasurableSpace.countablePartition X (max n₁ n₂))] s := hmono (le_max_left n₁ n₂) s hn₁
  have h₂ : MeasurableSet[MeasurableSpace.generateFrom
      (MeasurableSpace.countablePartition X (max n₁ n₂))] t := hmono (le_max_right n₁ n₂) t hn₂
  exact Set.mem_iUnion.mpr ⟨max n₁ n₂, h₁.union h₂⟩

private lemma isPiSystem_genAlgebra (X : Type*) [MeasurableSpace X]
    [MeasurableSpace.CountablyGenerated X] : IsPiSystem (genAlgebra X) :=
  fun {s} hs {t} ht _ ↦ by
    rw [← compl_compl (s ∩ t), Set.compl_inter]
    exact compl_mem_genAlgebra (union_mem_genAlgebra (compl_mem_genAlgebra hs)
      (compl_mem_genAlgebra ht))

private lemma generateFrom_genAlgebra (X : Type*) [mX : MeasurableSpace X]
    [MeasurableSpace.CountablyGenerated X] :
    MeasurableSpace.generateFrom (genAlgebra X) = mX := by
  refine le_antisymm (MeasurableSpace.generateFrom_le fun _ ↦ measurableSet_of_mem_genAlgebra) ?_
  calc
    mX = MeasurableSpace.generateFrom (⋃ n, MeasurableSpace.countablePartition X n) :=
      (MeasurableSpace.generateFrom_iUnion_countablePartition X).symm
    _ ≤ MeasurableSpace.generateFrom (genAlgebra X) :=
      MeasurableSpace.generateFrom_mono fun _ hs ↦
        let ⟨n, hn⟩ := Set.mem_iUnion.mp hs
        Set.mem_iUnion.mpr ⟨n, MeasurableSpace.measurableSet_generateFrom hn⟩

private noncomputable def setFoelnerAvg {G X : Type*} [SMul G X] (F : ℕ → Finset G) (S : Set X)
    (n : ℕ) (x : X) : ℝ :=
  ((F n).card : ℝ)⁻¹ * ∑ g ∈ F n, (S.indicator (1 : X → ℝ)) (g • x)

private lemma measurable_setFoelnerAvg {G X : Type*} [SMul G X] [MeasurableSpace X]
    [MeasurableConstSMul G X] (F : ℕ → Finset G) {S : Set X} (hS : MeasurableSet S) (n : ℕ) :
    Measurable (setFoelnerAvg F S n) :=
  measurable_const.mul (Finset.measurable_sum (F n) fun g _ ↦
    (measurable_const.indicator hS).comp (measurable_const_smul g))

private lemma setFoelnerAvg_bounds {G X : Type*} [Group G] {F : ℕ → Finset G}
    (hF : Group.IsFoelnerSeq F) [SMul G X] (S : Set X) (n : ℕ) (x : X) :
    0 ≤ setFoelnerAvg F S n x ∧ setFoelnerAvg F S n x ≤ 1 := by
  have hFn_pos : (0 : ℝ) < ((F n).card : ℝ) := Nat.cast_pos.mpr (hF.1 n).card_pos
  refine ⟨mul_nonneg (inv_nonneg.mpr hFn_pos.le) (Finset.sum_nonneg fun g _ ↦ ?_), ?_⟩
  · by_cases hgx : g • x ∈ S <;> simp [hgx]
  · calc setFoelnerAvg F S n x
        ≤ ((F n).card : ℝ)⁻¹ * ∑ _g ∈ F n, (1 : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun g _ ↦ by
            by_cases hgx : g • x ∈ S <;> simp [hgx]) (inv_nonneg.mpr hFn_pos.le)
      _ = 1 := by simp [Finset.sum_const, nsmul_eq_mul, inv_mul_cancel₀ hFn_pos.ne']

/-- Criterion deducing `ErgodicSMul G X ν` on a probability space `(X, ν)` from subsequence Følner
convergence in $L^1(\nu)$ on every set in `genAlgebra X`. -/
private lemma ergodicSMul_of_subseq_foelnerAverage_genAlgebra
    {G X : Type*} [Group G] [MeasurableSpace X] [MeasurableSpace.CountablyGenerated X]
    [MulAction G X] [MeasurableConstSMul G X] {ν : Measure X} [IsProbabilityMeasure ν]
    (hν_inv : SMulInvariantMeasure G X ν) {F : ℕ → Finset G} (hF : Group.IsFoelnerSeq F)
    (hsubseq : ∀ C ∈ genAlgebra X, ∃ φ : ℕ → ℕ,
      Tendsto (fun k ↦ ∫ y, |setFoelnerAvg F C (φ k) y - ν.real C| ∂ν) atTop (𝓝 0)) :
    ErgodicSMul G X ν := by
  have : SMulInvariantMeasure G X ν := hν_inv
  refine { toSMulInvariantMeasure := hν_inv
           aeconst_of_forall_preimage_smul_ae_eq := fun {B} hB hB_inv ↦ ?_ }
  have havg_B_ae (n : ℕ) : setFoelnerAvg F B n =ᵐ[ν] B.indicator (1 : X → ℝ) := by
    have hall : ∀ᵐ y ∂ν, ∀ g ∈ F n, (B.indicator (1 : X → ℝ)) (g • y) = B.indicator 1 y :=
      (eventually_all_finset (F n)).mpr fun g _ ↦ by
        filter_upwards [hB_inv g] with y hy
        have hmem : g • y ∈ B ↔ y ∈ B := by simpa only [Set.mem_preimage, eq_iff_iff] using hy
        by_cases hyB : y ∈ B
        · rw [Set.indicator_of_mem (hmem.mpr hyB), Set.indicator_of_mem hyB]; rfl
        · rw [Set.indicator_of_notMem (mt hmem.mp hyB), Set.indicator_of_notMem hyB]
    have hFn_pos : (0 : ℝ) < ((F n).card : ℝ) := Nat.cast_pos.mpr (hF.1 n).card_pos
    filter_upwards [hall] with y hy
    dsimp [setFoelnerAvg]; rw [Finset.sum_congr rfl hy]
    simp [Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hFn_pos.ne']
  have hint_zero : ∫ y, |B.indicator (1 : X → ℝ) y - ν.real B| ∂ν = 0 := by
    refine le_antisymm ?_ (integral_nonneg fun _ ↦ abs_nonneg _)
    by_contra hpos; push Not at hpos
    set ε := ∫ y, |B.indicator (1 : X → ℝ) y - ν.real B| ∂ν
    obtain ⟨C, hC_mem, hBC_lt⟩ := exists_symmDiff_measureReal_lt_of_generateFrom ν
      (generateFrom_genAlgebra X).symm (empty_mem_genAlgebra X)
      (fun _ ↦ measurableSet_of_mem_genAlgebra) (fun _ ↦ compl_mem_genAlgebra)
      (fun _ h₁ _ h₂ ↦ union_mem_genAlgebra h₁ h₂) hB (by positivity : 0 < ε / 3)
    have hC_meas : MeasurableSet C := measurableSet_of_mem_genAlgebra hC_mem
    have havg_diff_le (n : ℕ) :
        ∫ y, |setFoelnerAvg F B n y - setFoelnerAvg F C n y| ∂ν ≤ ν.real (B ∆ C) := by
      have hFn_pos : (0 : ℝ) < ((F n).card : ℝ) := Nat.cast_pos.mpr (hF.1 n).card_pos
      have hpt (y : X) : |setFoelnerAvg F B n y - setFoelnerAvg F C n y| ≤
          ((F n).card : ℝ)⁻¹ * ∑ g ∈ F n, ((B ∆ C).indicator (1 : X → ℝ)) (g • y) := by
        dsimp [setFoelnerAvg]
        rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hFn_pos), ← Finset.sum_sub_distrib]
        refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun g _ ↦ ?_)) (inv_nonneg.mpr hFn_pos.le)
        by_cases hgB : g • y ∈ B <;> by_cases hgC : g • y ∈ C <;> simp [Set.mem_symmDiff, hgB, hgC]
      have hterm_int (g : G) : Integrable (fun y ↦ ((B ∆ C).indicator (1 : X → ℝ)) (g • y)) ν :=
        (measurePreserving_smul g ν).integrable_comp_of_integrable
          ((integrable_const (1 : ℝ)).indicator (hB.symmDiff hC_meas))
      have hint_rhs :=
        (integrable_finsetSum (F n) fun g _ ↦ hterm_int g).const_mul ((F n).card : ℝ)⁻¹
      refine (integral_mono (integrable_abs_sub_of_unit (measurable_setFoelnerAvg F hB n)
          (measurable_setFoelnerAvg F hC_meas n) (setFoelnerAvg_bounds hF B n)
          (setFoelnerAvg_bounds hF C n)) hint_rhs hpt).trans_eq ?_
      rw [integral_const_mul, integral_finsetSum (F n) fun g _ ↦ hterm_int g]
      have hterm_eq (g : G) : ∫ y, ((B ∆ C).indicator (1 : X → ℝ)) (g • y) ∂ν = ν.real (B ∆ C) := by
        rw [← integral_indicator_one (hB.symmDiff hC_meas)]
        exact (measurePreserving_smul g ν).integral_comp
          (MeasurableEquiv.smul g).measurableEmbedding ((B ∆ C).indicator (1 : X → ℝ))
      simp only [hterm_eq, Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
        inv_mul_cancel₀ hFn_pos.ne', one_mul]
    obtain ⟨φ, hφ⟩ := hsubseq C hC_mem
    obtain ⟨k, hk⟩ := (hφ.eventually (gt_mem_nhds (by positivity : 0 < ε / 3))).exists
    have heq_B : ε = ∫ y, |setFoelnerAvg F B (φ k) y - ν.real B| ∂ν :=
      integral_congr_ae (by filter_upwards [havg_B_ae (φ k)] with y hy; rw [hy])
    have hint_c {S : Set X} (hS : MeasurableSet S) :
        Integrable (fun y ↦ |setFoelnerAvg F S (φ k) y - ν.real S|) ν :=
      integrable_abs_sub_of_unit (ν := ν) (measurable_setFoelnerAvg F hS (φ k)) measurable_const
        (setFoelnerAvg_bounds hF S (φ k))
        (fun _ ↦ ⟨measureReal_nonneg (μ := ν) (s := S), measureReal_le_one_of_prob ν S⟩)
    have hint₁ := integrable_abs_sub_of_unit (ν := ν) (measurable_setFoelnerAvg F hB (φ k))
      (measurable_setFoelnerAvg F hC_meas (φ k)) (setFoelnerAvg_bounds hF B (φ k))
      (setFoelnerAvg_bounds hF C (φ k))
    have htri_int : ε ≤ ∫ y, |setFoelnerAvg F B (φ k) y - setFoelnerAvg F C (φ k) y| ∂ν +
        ∫ y, |setFoelnerAvg F C (φ k) y - ν.real C| ∂ν + |ν.real B - ν.real C| := by
      rw [heq_B]
      refine (integral_mono (hint_c hB) ((hint₁.add (hint_c hC_meas)).add
        (integrable_const |ν.real B - ν.real C|)) fun y ↦ ?_).trans_eq ?_
      · simp only [Pi.add_apply]
        linarith [abs_sub_le (setFoelnerAvg F B (φ k) y) (setFoelnerAvg F C (φ k) y) (ν.real B),
          abs_sub_le (setFoelnerAvg F C (φ k) y) (ν.real C) (ν.real B),
          abs_sub_comm (ν.real C) (ν.real B)]
      · rw [integral_add' (hint₁.add (hint_c hC_meas)) (integrable_const _),
          integral_add' hint₁ (hint_c hC_meas), integral_const, probReal_univ, one_smul]
    linarith [havg_diff_le (φ k), abs_measureReal_sub_le_symmDiff ν B C]
  have hpt_decomp (y : X) : |B.indicator (1 : X → ℝ) y - ν.real B| =
      (1 - ν.real B) * B.indicator (1 : X → ℝ) y + ν.real B * Bᶜ.indicator (1 : X → ℝ) y := by
    by_cases hy : y ∈ B
    · simp [hy, abs_of_nonneg (sub_nonneg.mpr (measureReal_le_one_of_prob ν B))]
    · simp [hy, abs_of_nonpos (neg_nonpos.mpr (measureReal_nonneg (μ := ν) (s := B)))]
  have heval : ∫ y, |B.indicator (1 : X → ℝ) y - ν.real B| ∂ν = 2 * ν.real B * (1 - ν.real B) := by
    have hi₁ : Integrable (fun y ↦ (1 - ν.real B) * B.indicator (1 : X → ℝ) y) ν :=
      ((integrable_const (1 : ℝ)).indicator hB).const_mul (1 - ν.real B)
    have hi₂ : Integrable (fun y ↦ ν.real B * Bᶜ.indicator (1 : X → ℝ) y) ν :=
      ((integrable_const (1 : ℝ)).indicator hB.compl).const_mul (ν.real B)
    simp_rw [hpt_decomp]
    rw [integral_add hi₁ hi₂, integral_const_mul, integral_const_mul, integral_indicator_one hB,
      integral_indicator_one hB.compl, probReal_compl_eq_one_sub hB]; ring
  rcases mul_eq_zero.mp (show 2 * ν.real B * (1 - ν.real B) = 0 by linarith) with h20 | h10
  · have hν0 : ν B = 0 := (measureReal_eq_zero_iff (measure_ne_top ν _)).mp (by linarith)
    exact eventuallyEmptyOrUniv_iff.mpr (Or.inr (ae_iff.mpr (by simpa using hν0)))
  · have hBc0 : ν Bᶜ = 0 := (measureReal_eq_zero_iff (measure_ne_top ν _)).mp
      (by rw [probReal_compl_eq_one_sub hB, show ν.real B = 1 by linarith, sub_self])
    exact eventuallyEmptyOrUniv_iff.mpr (Or.inl (ae_iff.mpr hBc0))

private lemma smulInvariantMeasure_condExpKernel_ae
    {G X : Type*} [Group G] [Countable G] [mX : MeasurableSpace X] [StandardBorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] [MulAction G X] [MeasurableConstSMul G X]
    [SMulInvariantMeasure G X μ] :
    ∀ᵐ z ∂μ, SMulInvariantMeasure G X
      (Kernel.comap (condExpKernel μ (@invMS G X _ mX)) id
        (measurable_id'' (invMS_le (G := G) (X := X))) z) := by
  have hm : @invMS G X _ mX ≤ mX := invMS_le
  let κ : Kernel X X := Kernel.comap (condExpKernel μ (@invMS G X _ mX)) id (measurable_id'' hm)
  have hκ_apply (z : X) : κ z = condExpKernel μ (@invMS G X _ mX) z := by
    simp [κ, Kernel.comap_apply]
  have hae_pair (g : G) {C : Set X} (hC : MeasurableSet C) :
      ∀ᵐ z ∂μ, κ z ((g • ·) ⁻¹' C) = κ z C := by
    have hpre : MeasurableSet ((g • ·) ⁻¹' C) := hC.preimage (measurable_const_smul g)
    have hce_eq : μ[((g • ·) ⁻¹' C).indicator (1 : X → ℝ) | @invMS G X _ mX] =ᵐ[μ]
        μ[C.indicator (1 : X → ℝ) | @invMS G X _ mX] := by
      have hfC : Integrable (C.indicator (1 : X → ℝ)) μ :=
        (integrable_const (1 : ℝ)).indicator hC
      have hfpre : Integrable (((g • ·) ⁻¹' C).indicator (1 : X → ℝ)) μ :=
        (integrable_const (1 : ℝ)).indicator hpre
      refine ae_eq_condExp_of_forall_setIntegral_eq hm hfC
        (g := μ[((g • ·) ⁻¹' C).indicator (1 : X → ℝ) | @invMS G X _ mX])
        (fun _ _ _ ↦ (integrable_condExp (μ := μ) (m := @invMS G X _ mX)).integrableOn)
        (fun s hs _ ↦ ?_) stronglyMeasurable_condExp.aestronglyMeasurable
      rw [setIntegral_condExp hm hfpre hs, setIntegral_indicator hpre, setIntegral_indicator hC]
      simp only [Pi.one_apply, setIntegral_one_eq_measureReal,
        show s ∩ (g • ·) ⁻¹' C = (g • ·) ⁻¹' (s ∩ C) by rw [Set.preimage_inter, hs.2 g],
        measureReal_def, measure_preimage_smul μ g (s ∩ C)]
    filter_upwards [condExpKernel_ae_eq_condExp hm hpre,
      condExpKernel_ae_eq_condExp hm hC, hce_eq] with z hz₁ hz₂ hz₃
    exact (measureReal_eq_measureReal_iff (measure_ne_top (κ z) _)
      (measure_ne_top (κ z) _)).mp (by simpa only [hκ_apply] using hz₁.trans (hz₃.trans hz₂.symm))
  have hall : ∀ᵐ z ∂μ, ∀ (g : G), ∀ C ∈ genAlgebra X, κ z ((g • ·) ⁻¹' C) = κ z C :=
    ae_all_iff.mpr fun g ↦ (ae_ball_iff (countable_genAlgebra X)).mpr fun _ hC ↦
      hae_pair g (measurableSet_of_mem_genAlgebra hC)
  filter_upwards [hall] with z hz
  refine ⟨fun g s hs ↦ ?_⟩
  have hmap_eq : (κ z).map (g • ·) = κ z :=
    ext_of_generate_finite (genAlgebra X) (generateFrom_genAlgebra X).symm
      (isPiSystem_genAlgebra X)
      (fun C hC ↦ by
        rw [Measure.map_apply (measurable_const_smul g) (measurableSet_of_mem_genAlgebra hC)]
        exact hz g C hC)
      (by rw [Measure.map_apply (measurable_const_smul g) .univ, Set.preimage_univ])
  rw [← Measure.map_apply (measurable_const_smul g) hs, hmap_eq]

private lemma essentiallyFree_condExpKernel_ae
    {G X : Type*} [Group G] [Countable G] [mX : MeasurableSpace X] [StandardBorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] [MulAction G X] [MeasurableConstSMul G X]
    (hfree : MulAction.IsEssentiallyFree G X μ) :
    ∀ᵐ z ∂μ, MulAction.IsEssentiallyFree G X
      (Kernel.comap (condExpKernel μ (@invMS G X _ mX)) id
        (measurable_id'' (invMS_le (G := G) (X := X))) z) := by
  have hm : @invMS G X _ mX ≤ mX := invMS_le
  let κ : Kernel X X := Kernel.comap (condExpKernel μ (@invMS G X _ mX)) id (measurable_id'' hm)
  have hκ_comp : κ ∘ₘ μ = μ := by
    ext s hs; rw [Measure.bind_apply hs κ.aemeasurable]
    have htrim := congrArg (fun ν : Measure X ↦ ν s) (condExpKernel_comp_trim (μ := μ) hm)
    rw [Measure.bind_apply hs (condExpKernel μ _).aemeasurable,
      lintegral_trim hm (measurable_condExpKernel hs)] at htrim
    simpa only [κ, Kernel.comap_apply, id_eq] using htrim
  let Estab : Set X := {x : X | MulAction.stabilizer G x = ⊥}ᶜ
  have hEstab_meas : MeasurableSet Estab := by
    rw [show Estab = ⋃ g ∈ {g : G | g ≠ 1}, MulAction.fixedBy X g by
      ext x; simp only [Estab, Set.mem_compl_iff, Set.mem_ofPred_eq, Subgroup.eq_bot_iff_forall,
        not_forall, MulAction.mem_stabilizer_iff, Set.mem_iUnion, MulAction.mem_fixedBy,
        exists_prop]
      exact exists_congr fun _ ↦ and_comm]
    exact MeasurableSet.biUnion (Set.to_countable _) fun g _ ↦
      measurableSet_eq_fun (measurable_const_smul g) measurable_id
  have hlint : ∫⁻ z, κ z Estab ∂μ = 0 := by
    rw [← Measure.bind_apply hEstab_meas κ.aemeasurable, hκ_comp,
      (MulAction.isEssentiallyFree_iff G X μ).mp hfree]
  filter_upwards [(lintegral_eq_zero_iff (κ.measurable_coe hEstab_meas)).mp hlint] with z hz
  exact (MulAction.isEssentiallyFree_iff G X (κ z)).mpr hz

private lemma condExpKernel_fiber_const_genAlgebra_ae
    {G X : Type*} [Group G] [mX : MeasurableSpace X] [StandardBorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] [MulAction G X] :
    ∀ᵐ z ∂μ, ∀ C ∈ genAlgebra X,
      ∀ᵐ y ∂(condExpKernel μ (@invMS G X _ mX) z),
        (condExpKernel μ (@invMS G X _ mX) y).real C =
          (condExpKernel μ (@invMS G X _ mX) z).real C := by
  have hm : @invMS G X _ mX ≤ mX := invMS_le
  let κ₀ : @Kernel X X (@invMS G X _ mX) mX := condExpKernel μ (@invMS G X _ mX)
  have hae_set {S : Set X} (hS : MeasurableSet[@invMS G X _ mX] S) :
      ∀ᵐ z ∂μ, ∀ᵐ y ∂(κ₀ z), (y ∈ S ↔ z ∈ S) := by
    have hS_amb : MeasurableSet S := hm S hS
    have hce_self : μ[S.indicator (1 : X → ℝ) | @invMS G X _ mX] = S.indicator (1 : X → ℝ) :=
      condExp_of_stronglyMeasurable hm (stronglyMeasurable_const.indicator hS)
        ((integrable_const (1 : ℝ)).indicator hS_amb)
    filter_upwards [condExpKernel_ae_eq_condExp hm hS_amb] with z hz
    have hz' : (κ₀ z).real S = S.indicator (1 : X → ℝ) z := hz.trans (congrFun hce_self z)
    by_cases hzS : z ∈ S
    · simp only [Set.indicator_of_mem hzS, Pi.one_apply] at hz'
      have hc0 : κ₀ z Sᶜ = 0 := (measureReal_eq_zero_iff (measure_ne_top (κ₀ z) _)).mp
        (by rw [probReal_compl_eq_one_sub hS_amb, hz', sub_self])
      filter_upwards [ae_iff.mpr hc0] with y hy using ⟨fun _ ↦ hzS, fun _ ↦ hy⟩
    · simp only [Set.indicator_of_notMem hzS] at hz'
      have h0 : κ₀ z S = 0 := (measureReal_eq_zero_iff (measure_ne_top (κ₀ z) _)).mp hz'
      have hae_not : ∀ᵐ y ∂(κ₀ z), y ∉ S := ae_iff.mpr (by simpa using h0)
      filter_upwards [hae_not] with y hy
      exact ⟨fun hyS ↦ (hy hyS).elim, fun hzS' ↦ (hzS hzS').elim⟩
  have hall : ∀ᵐ z ∂μ, ∀ C ∈ genAlgebra X, ∀ q : ℚ,
      ∀ᵐ y ∂(κ₀ z), ((κ₀ y).real C < (q : ℝ) ↔ (κ₀ z).real C < (q : ℝ)) :=
    (ae_ball_iff (countable_genAlgebra X)).mpr fun C hC ↦ ae_all_iff.mpr fun q ↦ by
      have hfn_meas : Measurable[@invMS G X _ mX] (fun x : X ↦ (κ₀ x).real C) := by
        simpa only [measureReal_def] using
          (measurable_condExpKernel (μ := μ) (m := @invMS G X _ mX)
            (measurableSet_of_mem_genAlgebra hC)).ennreal_toReal
      exact hae_set (hfn_meas measurableSet_Iio)
  filter_upwards [hall] with z hz C hC
  filter_upwards [ae_all_iff.mpr (hz C hC)] with y hy
  by_contra hne
  rcases lt_trichotomy ((κ₀ y).real C) ((κ₀ z).real C) with hlt | heq | hgt
  · obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn hlt; exact (not_lt_of_gt hq₂) ((hy q).mp hq₁)
  · exact hne heq
  · obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn hgt; exact (not_lt_of_gt hq₂) ((hy q).mpr hq₁)

end ErgodicDecompositionHelpers

/-- **Ergodic Decomposition Theorem for Countable Amenable Group Actions**: if a countable group
`G` with Følner sets (`TauCeti.HasFoelnerSets G`) acts measurably and measure-preservingly on a
standard Borel probability space `(X, μ)`, then there exists a Markov kernel `κ : Kernel X X`
disintegrating `μ` (`κ ∘ₘ μ = μ`) such that `μ`-almost every fiber `κ z` is `G`-invariant and
`G`-ergodic, and `G`-essentially free whenever `(X, μ)` is `G`-essentially free. -/
theorem exists_ergodicDecomposition_countable_amenable
    {G X : Type*} [Group G] [Countable G] [mX : MeasurableSpace X] [StandardBorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] [MulAction G X] [MeasurableConstSMul G X]
    [SMulInvariantMeasure G X μ] (hG : TauCeti.HasFoelnerSets G) :
    ∃ κ : ProbabilityTheory.Kernel X X,
      ProbabilityTheory.IsMarkovKernel κ ∧
      κ ∘ₘ μ = μ ∧
      (∀ᵐ z ∂μ, SMulInvariantMeasure G X (κ z) ∧ ErgodicSMul G X (κ z)) ∧
      (MulAction.IsEssentiallyFree G X μ → ∀ᵐ z ∂μ, MulAction.IsEssentiallyFree G X (κ z)) := by
  have hm : @invMS G X _ mX ≤ mX := invMS_le
  let κ₀ : @Kernel X X (@invMS G X _ mX) mX := condExpKernel μ (@invMS G X _ mX)
  let κ : Kernel X X := Kernel.comap κ₀ id (measurable_id'' hm)
  have hκ_apply (z : X) : κ z = κ₀ z := by simp [κ, Kernel.comap_apply]
  have hκ_comp : κ ∘ₘ μ = μ := by
    ext s hs; rw [Measure.bind_apply hs κ.aemeasurable]
    have htrim := congrArg (fun ν : Measure X ↦ ν s) (condExpKernel_comp_trim (μ := μ) hm)
    rw [Measure.bind_apply hs κ₀.aemeasurable,
      lintegral_trim hm (measurable_condExpKernel hs)] at htrim
    simpa only [hκ_apply] using htrim
  obtain ⟨F, hF⟩ := (Group.exists_isFoelnerSeq_iff (G := G)).mpr ⟨inferInstance, hG⟩
  have hae_subseq_𝒞 : ∀ᵐ z ∂μ, ∀ C ∈ genAlgebra X, ∃ φ : ℕ → ℕ,
      Tendsto (fun k ↦ ∫ y, |setFoelnerAvg F C (φ k) y - (κ z).real C| ∂(κ z)) atTop (𝓝 0) := by
    have hall : ∀ C ∈ genAlgebra X, ∀ᵐ z ∂μ, ∃ φ : ℕ → ℕ,
        Tendsto (fun k ↦ ∫ y, |setFoelnerAvg F C (φ k) y - (κ y).real C| ∂(κ z)) atTop (𝓝 0) := by
      intro C hC
      have hC_meas : MeasurableSet C := measurableSet_of_mem_genAlgebra hC
      have htend_ce := tendsto_integral_abs_foelnerAverage_sub_condExp μ hF
        (memLp_indicator_const 2 hC_meas.nullMeasurableSet 1 (Or.inr (measure_ne_top μ _)))
      have hce_κ :
          (fun y ↦ (κ y).real C) =ᵐ[μ] μ[C.indicator (1 : X → ℝ) | @invMS G X _ mX] := by
        have hce0 := condExpKernel_ae_eq_condExp (μ := μ) hm hC_meas
        exact (EventuallyEq.of_eq (funext fun y ↦ congrArg (fun ν : Measure X ↦ ν.real C)
          (hκ_apply y))).trans hce0
      let ψ (n : ℕ) (y : X) : ℝ := |setFoelnerAvg F C n y - (κ y).real C|
      have htend_μ : Tendsto (fun n ↦ ∫ y, ψ n y ∂μ) atTop (𝓝 0) :=
        htend_ce.congr' (Eventually.of_forall fun n ↦ integral_congr_ae <| by
          filter_upwards [hce_κ] with y hy
          exact congrArg (fun t ↦ |setFoelnerAvg F C n y - t|) hy.symm)
      have hψ_int (n : ℕ) : Integrable (ψ n) μ :=
        integrable_abs_sub_of_unit (measurable_setFoelnerAvg F hC_meas n)
          (κ.measurable_coe hC_meas).ennreal_toReal (setFoelnerAvg_bounds hF C n)
          (fun y ↦ ⟨measureReal_nonneg, measureReal_le_one_of_prob (κ y) C⟩)
      let D (n : ℕ) (z : X) : ℝ := ∫ y, ψ n y ∂(κ z)
      have hD_int (n : ℕ) : Integrable (D n) μ := by
        simpa only [D, hκ_apply] using (hψ_int n).integral_condExpKernel (m := @invMS G X _ mX)
      have hD_int_eq (n : ℕ) : ∫ z, D n z ∂μ = ∫ y, ψ n y ∂μ := by
        have hce : μ[ψ n | @invMS G X _ mX] =ᵐ[μ] D n := by
          simpa only [D, hκ_apply] using condExp_ae_eq_integral_condExpKernel hm (hψ_int n)
        rw [← integral_congr_ae hce, integral_condExp hm]
      have heLp_D : Tendsto (fun n ↦ eLpNorm (D n - 0) 1 μ) atTop (𝓝 0) := by
        have h_enn := ENNReal.tendsto_ofReal htend_μ
        simp only [ENNReal.ofReal_zero] at h_enn
        refine h_enn.congr' (Eventually.of_forall fun n ↦ ?_)
        have hnorm_eq : ∫ z, ‖D n z‖ ∂μ = ∫ z, D n z ∂μ := integral_congr_ae
          (Eventually.of_forall fun z ↦
            (Real.norm_eq_abs _).trans (abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)))
        have hlin_eq : eLpNorm (D n - 0) 1 μ = ∫⁻ z, ‖D n z‖ₑ ∂μ := by
          rw [eLpNorm_one_eq_lintegral_eNorm ((hD_int n).aestronglyMeasurable.sub
            aestronglyMeasurable_zero)]
          simp [Pi.sub_apply]
        dsimp only
        rw [← hD_int_eq n, ← hnorm_eq, ofReal_integral_norm_eq_lintegral_eNorm (hD_int n), hlin_eq]
      obtain ⟨φ, -, hφ_ae⟩ :=
        (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero heLp_D).exists_seq_tendsto_ae
      filter_upwards [hφ_ae] with z hz using ⟨φ, hz⟩
    filter_upwards [(ae_ball_iff (countable_genAlgebra X)).mpr hall,
      condExpKernel_fiber_const_genAlgebra_ae (G := G) μ] with z hz_sub hz_const C hC
    obtain ⟨φ, hφ⟩ := hz_sub C hC
    refine ⟨φ, hφ.congr' (Eventually.of_forall fun k ↦ integral_congr_ae ?_)⟩
    have hconst' : ∀ᵐ y ∂(κ z), (κ y).real C = (κ z).real C := by
      simpa only [hκ_apply] using hz_const C hC
    filter_upwards [hconst'] with y hy; rw [hy]
  refine ⟨κ, inferInstance, hκ_comp, ?_,
    fun hfree ↦ essentiallyFree_condExpKernel_ae (G := G) μ hfree⟩
  filter_upwards [smulInvariantMeasure_condExpKernel_ae (G := G) μ, hae_subseq_𝒞] with z hz_inv hz_s
  exact ⟨hz_inv, ergodicSMul_of_subseq_foelnerAverage_genAlgebra hz_inv hF hz_s⟩

end MeasureTheory

/-! ### 3. Bernoulli Shift Non-Vacuity, Freeness, and Ergodicity -/

namespace MulAction

/-- Opt-in left shift action of a group `G` on `G → α`, defined by `(g • ω) h = ω (g⁻¹ * h)`.
Enable locally via `attribute [local instance] MulAction.leftShiftMulAction`. -/
abbrev leftShiftMulAction (G α : Type*) [Group G] : MulAction G (G → α) :=
  MulAction.compHom (G → α)
    { toFun := fun g ↦ DomMulAct.mk g⁻¹
      map_one' := by simp
      map_mul' := fun x y ↦ by simp [mul_inv_rev, DomMulAct.mk_mul] }

attribute [local instance] leftShiftMulAction

/-- Evaluation formula for the opt-in left shift action `MulAction.leftShiftMulAction`. -/
@[simp, grind =]
theorem leftShiftMulAction_smul_apply {G α : Type*} [Group G] (g : G) (ω : G → α) (h : G) :
    (g • ω) h = ω (g⁻¹ * h) := rfl

/-- Canonical Kolmogorov product probability measure `Measure.infinitePi (fun _ ↦ volume)` on the
Bernoulli configuration space `G → unitInterval`. -/
noncomputable def bernoulliUnitMeasure (G : Type*) : Measure (G → unitInterval) :=
  Measure.infinitePi fun _ : G ↦ (volume : Measure unitInterval)

/-- Definitional unfolding of `MulAction.bernoulliUnitMeasure`. -/
theorem bernoulliUnitMeasure_def (G : Type*) :
    bernoulliUnitMeasure G = Measure.infinitePi fun _ : G ↦ (volume : Measure unitInterval) := rfl

/-- On a finite group `[Fintype G]`, `MulAction.bernoulliUnitMeasure G` coincides with
`Measure.pi (fun _ : G ↦ (volume : Measure unitInterval))`. -/
theorem bernoulliUnitMeasure_eq_pi (G : Type*) [Fintype G] :
    bernoulliUnitMeasure G = Measure.pi fun _ : G ↦ (volume : Measure unitInterval) :=
  Measure.infinitePi_eq_pi _

/-- `MulAction.bernoulliUnitMeasure G` is a probability measure for every index type `G`. -/
instance instIsProbabilityMeasureBernoulliUnit (G : Type*) :
    IsProbabilityMeasure (bernoulliUnitMeasure G) := by
  rw [bernoulliUnitMeasure_def]; infer_instance

/-- Left-shift translations on `G → unitInterval` are measurable for every group `G`. -/
instance instMeasurableConstSMulLeftShift {G : Type*} [Group G] :
    MeasurableConstSMul G (G → unitInterval) where
  measurable_const_smul g := Measurable.of_eval fun h ↦ measurable_pi_apply (g⁻¹ * h)

/-- Named theorem form of `MeasurableConstSMul G (G → unitInterval)` for the left Bernoulli shift.
-/
theorem measurableConstSMul_leftShift (G : Type*) [Group G] :
    MeasurableConstSMul G (G → unitInterval) := inferInstance

/-- The left shift action of `G` on `G → unitInterval` preserves `bernoulliUnitMeasure G`. -/
instance instSMulInvariantMeasureBernoulliUnit {G : Type*} [Group G] :
    SMulInvariantMeasure G (G → unitInterval) (bernoulliUnitMeasure G) where
  measure_preimage_smul g s hs := by
    rw [← Measure.map_apply (measurable_const_smul g) hs, bernoulliUnitMeasure_def]
    exact congrArg (fun ν : Measure (G → unitInterval) ↦ ν s)
      (Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : G ↦ (volume : Measure unitInterval))
        (MulAction.injective g⁻¹))

/-- Named theorem form of `SMulInvariantMeasure G (G → unitInterval) (bernoulliUnitMeasure G)`. -/
theorem smulInvariantMeasure_bernoulliUnitMeasure (G : Type*) [Group G] :
    SMulInvariantMeasure G (G → unitInterval) (bernoulliUnitMeasure G) := inferInstance

/-- For every countable group `G`, the left shift action on `(G → unitInterval,
bernoulliUnitMeasure G)` is essentially free. -/
instance instIsEssentiallyFreeBernoulliUnit {G : Type*} [Group G] [Countable G] :
    IsEssentiallyFree G (G → unitInterval) (bernoulliUnitMeasure G) := by
  rw [isEssentiallyFree_iff_forall_ne_one_measure_fixedBy_eq_zero]; intro g hg
  have hginv : (1 : G) ≠ g⁻¹ := fun h ↦ hg (inv_eq_one.mp h.symm)
  have hsub : fixedBy (G → unitInterval) g ⊆
      (fun ω : G → unitInterval ↦ (ω 1, ω g⁻¹)) ⁻¹' Set.diagonal unitInterval := fun ω hω ↦ by
    simpa [Set.mem_preimage, Set.mem_diagonal] using (congrFun (mem_fixedBy.mp hω) 1).symm
  have hdiag_zero :
      ((volume : Measure unitInterval).prod volume) (Set.diagonal unitInterval) = 0 := by
    rw [Measure.prod_apply measurableSet_diagonal]
    have hslice (x : unitInterval) :
        (volume : Measure unitInterval) (Prod.mk x ⁻¹' Set.diagonal unitInterval) = 0 := by
      rw [show Prod.mk x ⁻¹' Set.diagonal unitInterval = {x} by ext y; simp [eq_comm],
        measure_singleton]
    simp [hslice]
  refine measure_mono_null hsub ?_
  rw [← Measure.map_apply ((measurable_pi_apply 1).prodMk (measurable_pi_apply g⁻¹))
    measurableSet_diagonal, bernoulliUnitMeasure_def,
    Measure.infinitePi_map_eval_prod (P := fun _ : G ↦ (volume : Measure unitInterval)) hginv,
    hdiag_zero]

/-- Named theorem form of `IsEssentiallyFree G (G → unitInterval) (bernoulliUnitMeasure G)` for
countable groups `G`. -/
theorem isEssentiallyFree_bernoulliUnitMeasure (G : Type*) [Group G] [Countable G] :
    IsEssentiallyFree G (G → unitInterval) (bernoulliUnitMeasure G) := inferInstance

@[instance_reducible]
private def piCoordMS {G : Type*} (i : G) : MeasurableSpace (G → unitInterval) :=
  MeasurableSpace.comap (fun ω : G → unitInterval ↦ ω i) inferInstance

@[instance_reducible]
private def piFinMS {G : Type*} (S : Finset G) : MeasurableSpace (G → unitInterval) :=
  ⨆ i ∈ S, piCoordMS i

/-- For every infinite group `G`, the left shift action on `(G → unitInterval,
bernoulliUnitMeasure G)` is ergodic. -/
instance instErgodicSMulBernoulliUnit {G : Type*} [Group G] [Infinite G] :
    ErgodicSMul G (G → unitInterval) (bernoulliUnitMeasure G) where
  toSMulInvariantMeasure := inferInstance
  aeconst_of_forall_preimage_smul_ae_eq := by
    classical
    intro B hB hB_inv
    let μ : Measure (G → unitInterval) := bernoulliUnitMeasure G
    have : IsProbabilityMeasure μ := inferInstance
    have : SMulInvariantMeasure G (G → unitInterval) μ := inferInstance
    have hmFin_le (S : Finset G) : piFinMS S ≤ MeasurableSpace.pi :=
      iSup₂_le fun i _ ↦ (measurable_pi_apply i).comap_le
    let 𝒞_cyl : Set (Set (G → unitInterval)) := {C | ∃ S : Finset G, MeasurableSet[piFinMS S] C}
    have h𝒞_empty : ∅ ∈ 𝒞_cyl := ⟨∅, (piFinMS ∅).measurableSet_empty⟩
    have h𝒞_meas : ∀ C ∈ 𝒞_cyl, MeasurableSet C := fun C ⟨S, hS⟩ ↦ hmFin_le S C hS
    have h𝒞_compl : ∀ C ∈ 𝒞_cyl, Cᶜ ∈ 𝒞_cyl := fun C ⟨S, hS⟩ ↦
      ⟨S, (piFinMS S).measurableSet_compl C hS⟩
    have h𝒞_union : ∀ C₁ ∈ 𝒞_cyl, ∀ C₂ ∈ 𝒞_cyl, C₁ ∪ C₂ ∈ 𝒞_cyl := fun C₁ ⟨S₁, h₁⟩ C₂ ⟨S₂, h₂⟩ ↦
      ⟨S₁ ∪ S₂, ((iSup₂_le fun i hi ↦ le_iSup₂_of_le i (Finset.mem_union_left _ hi) le_rfl :
        piFinMS S₁ ≤ piFinMS (S₁ ∪ S₂)) C₁ h₁).union
        ((iSup₂_le fun i hi ↦ le_iSup₂_of_le i (Finset.mem_union_right _ hi) le_rfl :
          piFinMS S₂ ≤ piFinMS (S₁ ∪ S₂)) C₂ h₂)⟩
    have h𝒞_gen : (MeasurableSpace.pi : MeasurableSpace (G → unitInterval)) =
        MeasurableSpace.generateFrom 𝒞_cyl :=
      le_antisymm (iSup_le fun i s hs ↦ MeasurableSpace.measurableSet_generateFrom
        ⟨{i}, (le_iSup₂_of_le i (Finset.mem_singleton_self i) le_rfl :
          piCoordMS i ≤ piFinMS {i}) s hs⟩) (MeasurableSpace.generateFrom_le h𝒞_meas)
    have hsmul_mFin (g : G) (S : Finset G) {C : Set (G → unitInterval)}
        (hC : MeasurableSet[piFinMS S] C) : MeasurableSet[piFinMS (g⁻¹ • S)] ((g • ·) ⁻¹' C) := by
      have hmeas_shift : @Measurable (G → unitInterval) (G → unitInterval)
          (piFinMS (g⁻¹ • S)) (piFinMS S) (g • ·) := by
        rw [measurable_iff_comap_le, piFinMS, MeasurableSpace.comap_iSup]; refine iSup_le fun i ↦ ?_
        rw [MeasurableSpace.comap_iSup]; refine iSup_le fun hi ↦ ?_
        rw [show MeasurableSpace.comap (g • ·) (piCoordMS i) = piCoordMS (g⁻¹ * i) by
          rw [piCoordMS, piCoordMS, MeasurableSpace.comap_comp]; rfl]
        exact le_iSup₂_of_le (g⁻¹ * i) (Finset.mem_smul_finset.mpr ⟨i, hi, rfl⟩) le_rfl
      exact hmeas_shift hC
    have hindep_coord : ProbabilityTheory.iIndep piCoordMS μ := by
      change ProbabilityTheory.iIndep piCoordMS (bernoulliUnitMeasure G)
      rw [bernoulliUnitMeasure_def]
      exact (ProbabilityTheory.iIndepFun_infinitePi
        (P := fun _ : G ↦ (volume : Measure unitInterval))
        (X := fun _ ↦ id) (fun _ ↦ measurable_id)).iIndep
    have hbound_eps : ∀ ε : ℝ, 0 < ε → |μ.real B - μ.real B * μ.real B| ≤ 4 * ε := by
      intro ε hε
      obtain ⟨C, ⟨S, hCS⟩, hBC⟩ := MeasureTheory.exists_symmDiff_measureReal_lt_of_generateFrom
        μ h𝒞_gen h𝒞_empty h𝒞_meas h𝒞_compl h𝒞_union hB hε
      obtain ⟨g, hg_not⟩ := Infinite.exists_notMem_finset (S * S.image Inv.inv)
      have hdisj : Disjoint ((g⁻¹ • S : Finset G) : Set G) (S : Set G) :=
        Set.disjoint_left.mpr fun k hk₁ hk₂ ↦ by
          obtain ⟨s₁, hs₁, hk_eq⟩ := Finset.mem_smul_finset.mp (Finset.mem_coe.mp hk₁)
          rw [smul_eq_mul] at hk_eq; have hg_eq : g = s₁ * k⁻¹ := by subst hk_eq; simp
          exact hg_not (hg_eq ▸ Finset.mul_mem_mul hs₁
            (Finset.mem_image_of_mem Inv.inv (Finset.mem_coe.mp hk₂)))
      have hindep_ST : ProbabilityTheory.Indep (piFinMS (g⁻¹ • S)) (piFinMS S) μ :=
        ProbabilityTheory.indep_iSup_of_disjoint
          (fun i ↦ (measurable_pi_apply i).comap_le) hindep_coord hdisj
      have hprod_C : μ.real ((g • ·) ⁻¹' C ∩ C) = μ.real C * μ.real C := by
        have henn := (ProbabilityTheory.Indep_iff _ _ _).mp hindep_ST _ _ (hsmul_mFin g S hCS) hCS
        rw [measure_preimage_smul μ g C] at henn
        simp [measureReal_def, henn, ENNReal.toReal_mul]
      have hB_ae : ((g • ·) ⁻¹' B ∩ B : Set (G → unitInterval)) =ᵐ[μ] B :=
        ((hB_inv g).inter EventuallyEqSet.rfl).trans (by rw [Set.inter_self])
      have hB_inter : μ.real B = μ.real ((g • ·) ⁻¹' B ∩ B) := (measureReal_congr hB_ae).symm
      have hsd_sub : (((g • ·) ⁻¹' B ∩ B) ∆ ((g • ·) ⁻¹' C ∩ C)) ⊆
          (g • ·) ⁻¹' (B ∆ C) ∪ (B ∆ C) := fun ω hω ↦ by
        simp only [Set.mem_symmDiff, Set.mem_inter_iff, Set.mem_preimage, Set.mem_union] at hω ⊢
        tauto
      have hinter_diff :
          |μ.real ((g • ·) ⁻¹' B ∩ B) - μ.real ((g • ·) ⁻¹' C ∩ C)| ≤ 2 * μ.real (B ∆ C) :=
        (MeasureTheory.abs_measureReal_sub_le_symmDiff μ _ _).trans <|
          ((measureReal_mono hsd_sub).trans (measureReal_union_le _ _)).trans_eq <| by
            rw [measureReal_def, measure_preimage_smul μ g (B ∆ C), ← measureReal_def, two_mul]
      have hsq_diff : |μ.real C * μ.real C - μ.real B * μ.real B| ≤ 2 * μ.real (B ∆ C) := by
        have hsum_le : μ.real C + μ.real B ≤ 2 := by
          linarith [MeasureTheory.measureReal_le_one_of_prob μ C,
            MeasureTheory.measureReal_le_one_of_prob μ B]
        have hsum_nn : 0 ≤ μ.real C + μ.real B := by positivity
        rw [show μ.real C * μ.real C - μ.real B * μ.real B =
          (μ.real C - μ.real B) * (μ.real C + μ.real B) by ring,
          abs_mul, abs_of_nonneg hsum_nn, abs_sub_comm]
        exact (mul_le_mul (MeasureTheory.abs_measureReal_sub_le_symmDiff μ B C)
          hsum_le hsum_nn measureReal_nonneg).trans_eq (mul_comm _ _)
      have htri : |μ.real B - μ.real B * μ.real B| ≤
          |μ.real ((g • ·) ⁻¹' B ∩ B) - μ.real ((g • ·) ⁻¹' C ∩ C)| +
            |μ.real C * μ.real C - μ.real B * μ.real B| := by
        rw [hB_inter, ← hprod_C]; exact abs_sub_le _ _ _
      exact htri.trans (by linarith [hinter_diff, hsq_diff, hBC])
    have habs_zero : |μ.real B - μ.real B * μ.real B| = 0 := by
      refine le_antisymm ?_ (abs_nonneg _); by_contra hpos; push Not at hpos
      linarith [hbound_eps (|μ.real B - μ.real B * μ.real B| / 8) (by positivity)]
    rcases mul_eq_zero.mp (show μ.real B * (1 - μ.real B) = 0 by
      linarith [abs_eq_zero.mp habs_zero]) with h0 | h1
    · exact eventuallyEmptyOrUniv_iff.mpr (Or.inr (ae_iff.mpr (by
        simpa using (measureReal_eq_zero_iff (measure_ne_top _ _)).mp h0)))
    · have hc_real : μ.real Bᶜ = 0 := by
        rw [probReal_compl_eq_one_sub hB, show μ.real B = 1 by linarith, sub_self]
      have hBc0 : μ Bᶜ = 0 := (measureReal_eq_zero_iff (measure_ne_top μ Bᶜ)).mp hc_real
      exact eventuallyEmptyOrUniv_iff.mpr (Or.inl (ae_iff.mpr hBc0))

/-- Named theorem form of `ErgodicSMul G (G → unitInterval) (bernoulliUnitMeasure G)` for infinite
groups `G`. -/
theorem ergodicSMul_bernoulliUnitMeasure (G : Type*) [Group G] [Infinite G] :
    ErgodicSMul G (G → unitInterval) (bernoulliUnitMeasure G) := inferInstance

/-- Sharpness of `[Infinite G]` in `ergodicSMul_bernoulliUnitMeasure`: for any finite group `G`,
the left Bernoulli shift on `(G → unitInterval, bernoulliUnitMeasure G)` is not ergodic. -/
theorem not_ergodicSMul_bernoulliUnitMeasure_of_finite (G : Type*) [Group G] [Finite G] :
    ¬ ErgodicSMul G (G → unitInterval) (bernoulliUnitMeasure G) := by
  intro herg; have _ : Fintype G := Fintype.ofFinite G
  let halfPt : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
  let B : Set (G → unitInterval) := Set.univ.pi fun _ ↦ Set.Iic halfPt
  have hB_meas : MeasurableSet B := MeasurableSet.univ_pi fun _ ↦ measurableSet_Iic
  have hB_inv (g : G) : (g • ·) ⁻¹' B = B := by
    ext ω; simp only [B, Set.mem_preimage, Set.mem_univ_pi, leftShiftMulAction_smul_apply]
    exact ⟨fun h k ↦ by simpa using h (g * k), fun h k ↦ h (g⁻¹ * k)⟩
  have hμB_pos : 0 < bernoulliUnitMeasure G B := by
    rw [bernoulliUnitMeasure_eq_pi, Measure.pi_pi]
    simp only [halfPt, unitInterval.volume_Iic, Finset.prod_const, Finset.card_univ]
    exact pos_iff_ne_zero.mpr (pow_ne_zero _ (ENNReal.ofReal_pos.mpr (by norm_num)).ne')
  have hμB_lt_one : bernoulliUnitMeasure G B < 1 := by
    have hsub : B ⊆ (fun ω : G → unitInterval ↦ ω 1) ⁻¹' Set.Iic halfPt :=
      fun ω hω ↦ hω 1 (Set.mem_univ 1)
    refine (measure_mono hsub).trans_lt ?_
    rw [← Measure.map_apply (measurable_pi_apply 1) measurableSet_Iic, bernoulliUnitMeasure_def,
      Measure.infinitePi_map_eval, unitInterval.volume_Iic, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_lt_ofReal_iff zero_lt_one |>.mpr (by norm_num [halfPt])
  have h01 := ErgodicSMul.aeconst_of_forall_preimage_smul_ae_eq (G := G)
    (μ := bernoulliUnitMeasure G) hB_meas fun g ↦ by rw [hB_inv g]
  rcases eventuallyEmptyOrUniv_iff.mp h01 with huniv | hempty
  · exact hμB_lt_one.ne ((prob_compl_eq_zero_iff hB_meas).mp (ae_iff.mp huniv))
  · exact hμB_pos.ne' (by simpa using ae_iff.mp hempty)

/-- Concrete joint non-vacuity witness on `G = Multiplicative ℤ` for two-sided Følner sequences,
Bernoulli shift freeness and ergodicity, and amenable ergodic decomposition. -/
theorem exists_bernoulli_ergodicDecomposition_int :
    (∃ F : ℕ → Finset (Multiplicative ℤ), Group.IsBiFoelnerSeq F) ∧
      ErgodicSMul (Multiplicative ℤ) (Multiplicative ℤ → unitInterval)
        (bernoulliUnitMeasure (Multiplicative ℤ)) ∧
      ∃ κ : Kernel (Multiplicative ℤ → unitInterval) (Multiplicative ℤ → unitInterval),
        IsMarkovKernel κ ∧
        κ ∘ₘ bernoulliUnitMeasure (Multiplicative ℤ) = bernoulliUnitMeasure (Multiplicative ℤ) ∧
        (∀ᵐ z ∂bernoulliUnitMeasure (Multiplicative ℤ),
          SMulInvariantMeasure (Multiplicative ℤ) (Multiplicative ℤ → unitInterval) (κ z) ∧
            ErgodicSMul (Multiplicative ℤ) (Multiplicative ℤ → unitInterval) (κ z) ∧
            IsEssentiallyFree (Multiplicative ℤ) (Multiplicative ℤ → unitInterval) (κ z)) := by
  have : Countable (Multiplicative ℤ) := Multiplicative.toAdd.injective.countable
  have : Infinite (Multiplicative ℤ) :=
    Infinite.of_injective Multiplicative.ofAdd Multiplicative.ofAdd.injective
  have hFoelner := TauCeti.hasFoelnerSets_multiplicative_int
  obtain ⟨κ, hmarkov, hcomp, herg, hfree⟩ :=
    MeasureTheory.exists_ergodicDecomposition_countable_amenable
      (G := Multiplicative ℤ) (bernoulliUnitMeasure (Multiplicative ℤ)) hFoelner
  refine ⟨Group.exists_isBiFoelnerSeq hFoelner, inferInstance, κ, hmarkov, hcomp, ?_⟩
  filter_upwards [herg, hfree inferInstance] with z hz₁ hz₂ using ⟨hz₁.1, hz₁.2, hz₂⟩

end MulAction
