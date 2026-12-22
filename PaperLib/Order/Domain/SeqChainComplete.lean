/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Order.Domain.ChainComplete
public import Mathlib.Order.OmegaCompletePartialOrder
public import Mathlib.Topology.UnitInterval

/-!
# Sequentially Chain-Complete Posets and Kleene's Fixed-Point Theorem

This module develops sequential chain completeness (`Order.IsSeqChainComplete`), sequential
order continuity (`Order.IsSeqOrderContinuous`), Kleene's fixed-point theorem on sequentially
chain-complete partial orders (`Order.exists_mem_fixedPoints_of_isSeqOrderContinuous`), and
pre-fixed-point induction (`Order.le_prefixed_of_monotone_of_isLUB_iterate`). All results are
proved unconditionally under standard Lean axioms.

## Main definitions

- `Order.IsSeqChainComplete`: mixin class asserting that every monotone `ℕ`-indexed sequence
  admits a least upper bound, with chosen supremum `Order.seqChainSup`, characterizations
  `Order.isSeqChainComplete_def` and `Order.isSeqChainComplete_iff`, `Order.isLUB_seqChainSup`,
  and bridges from `Order.IsChainComplete`, `OmegaCompletePartialOrder`, and `OrderIso`.
- `Order.IsSeqOrderContinuous`: predicate asserting that a self-map preserves least upper bounds
  of monotone `ℕ`-indexed sequences, with `Order.isSeqOrderContinuous_def` and
  `Order.isSeqOrderContinuous_iff`.
- `Order.stepUnitInterval`: monotone threshold step map on `unitInterval` separating monotonicity
  from sequential order continuity.

## Main results

- `Order.IsSeqOrderContinuous.monotone`, `Order.isSeqOrderContinuous_id`,
  `Order.IsSeqOrderContinuous.comp`: monotonicity and closure properties of sequential order
  continuity.
- `Order.mem_fixedPoints_of_isSeqOrderContinuous`,
  `Order.le_prefixed_of_monotone_of_isLUB_iterate`,
  `Order.isLeast_fixedPoints_Ici_of_monotone_of_isLUB_iterate`,
  `Order.exists_mem_fixedPoints_of_isSeqOrderContinuous`: Kleene's fixed-point theorem and
  pre-fixed-point induction on sequentially chain-complete partial orders.
- `Order.isSeqChainComplete_unitInterval`, `Order.not_isSeqChainComplete_nat`,
  `Order.monotone_stepUnitInterval`, `Order.not_isSeqOrderContinuous_stepUnitInterval`: separating
  `[Nontrivial]` witnesses.

## References

* [S. C. Kleene, *Introduction to Metamathematics*][W1483568252] (1952).
* [C. A. Gunter, *Semantics of Programming Languages: Structures and Techniques*][gunter1992]
  (1992), MIT Press, ISBN 0262570955.
* [S. Abramsky, D. M. Gabbay, and T. S. E. Maibaum, *Handbook of Logic in Computer Science, Vol. 3:
  Semantic Structures*][abramsky_gabbay_maibaum_1994] (1994), Oxford: Clarendon Press, ISBN
  0-19-853762-X, Zbl 0829.68111.
* [B. A. Davey and H. A. Priestley, *Introduction to Lattices and Order*][davey_priestley]
  (2002), 2nd ed., Cambridge University Press, doi:10.1017/cbo9780511809088, ISBN 0-521-78451-4,
  MR1902334.
* Asier Estevan, Juan-José Minãna, Oscar Valero, *On fixed point theory in partially ordered
  sets and an application to asymptotic complexity of algorithms*, arXiv:2401.13400 (2024)
  (source licensed under CC BY 4.0).

## Tags

sequential chain completeness, omega-CPO, sequential order continuity, Kleene fixed-point theorem
-/

public section

namespace Order

/-! ### Sequential Chain Completeness -/

section SeqChainComplete

/-- A preorder `P` is *sequentially chain-complete* if every monotone `ℕ`-indexed sequence
`x : ℕ → P` admits a least upper bound in `P`. -/
class IsSeqChainComplete (P : Type*) [Preorder P] : Prop where
  /-- Every monotone `ℕ`-sequence admits a least upper bound. -/
  exists_isLUB : ∀ ⦃x : ℕ → P⦄, Monotone x → ∃ u : P, IsLUB (Set.range x) u

/-- Definitional characterization of `Order.IsSeqChainComplete`. -/
theorem isSeqChainComplete_def (P : Type*) [Preorder P] :
    IsSeqChainComplete P ↔ ∀ ⦃x : ℕ → P⦄, Monotone x → ∃ u : P, IsLUB (Set.range x) u :=
  ⟨fun h ↦ h.exists_isLUB, fun h ↦ ⟨h⟩⟩

/-- Equivalence characterization of `Order.IsSeqChainComplete`. -/
@[simp, grind =]
theorem isSeqChainComplete_iff {P : Type*} [Preorder P] :
    IsSeqChainComplete P ↔ ∀ ⦃x : ℕ → P⦄, Monotone x → ∃ u : P, IsLUB (Set.range x) u :=
  ⟨fun h ↦ h.exists_isLUB, fun h ↦ ⟨h⟩⟩

/-- Choose a least upper bound of a monotone sequence in a sequentially chain-complete
preorder. -/
@[expose]
noncomputable def seqChainSup {P : Type*} [Preorder P] [IsSeqChainComplete P]
    (x : ℕ → P) (hx : Monotone x) : P :=
  (IsSeqChainComplete.exists_isLUB hx).choose

/-- Definitional unfolding of `Order.seqChainSup`. -/
theorem seqChainSup_def {P : Type*} [Preorder P] [IsSeqChainComplete P]
    (x : ℕ → P) (hx : Monotone x) :
    seqChainSup x hx = (IsSeqChainComplete.exists_isLUB hx).choose :=
  rfl

/-- `Order.seqChainSup x hx` is a least upper bound of `Set.range x`. -/
theorem isLUB_seqChainSup {P : Type*} [Preorder P] [IsSeqChainComplete P]
    {x : ℕ → P} (hx : Monotone x) : IsLUB (Set.range x) (seqChainSup x hx) :=
  (IsSeqChainComplete.exists_isLUB hx).choose_spec

/-- Every chain-complete preorder is sequentially chain-complete. -/
instance instIsSeqChainCompleteOfIsChainComplete {P : Type*} [Preorder P]
    [IsChainComplete P] : IsSeqChainComplete P where
  exists_isLUB _ hx := IsChainComplete.exists_isLUB (Set.range_nonempty _) hx.isChain_range

/-- Every $\omega$-complete partial order is sequentially chain-complete. -/
instance instIsSeqChainCompleteOfOmegaCompletePartialOrder {P : Type*}
    [OmegaCompletePartialOrder P] : IsSeqChainComplete P where
  exists_isLUB x hx :=
    ⟨OmegaCompletePartialOrder.ωSup ⟨x, hx⟩,
      OmegaCompletePartialOrder.isLUB_range_ωSup ⟨x, hx⟩⟩

/-- Sequential chain completeness transfers along an order isomorphism. -/
theorem IsSeqChainComplete.of_orderIso {P Q : Type*} [Preorder P] [Preorder Q]
    [IsSeqChainComplete P] (e : P ≃o Q) : IsSeqChainComplete Q where
  exists_isLUB _ hx := by
    obtain ⟨u, hu⟩ := IsSeqChainComplete.exists_isLUB (e.symm.monotone.comp hx)
    refine ⟨e u, ?_, ?_⟩
    · rintro _ ⟨n, rfl⟩
      exact e.symm_apply_le.mp (hu.1 ⟨n, rfl⟩)
    · intro b hb
      rw [← e.apply_symm_apply b]
      refine e.monotone (hu.2 ?_)
      rintro _ ⟨n, rfl⟩
      exact e.symm.monotone (hb ⟨n, rfl⟩)

/-- Sequential chain completeness is invariant under order isomorphism. -/
theorem isSeqChainComplete_iff_of_orderIso {P Q : Type*} [Preorder P] [Preorder Q]
    (e : P ≃o Q) : IsSeqChainComplete P ↔ IsSeqChainComplete Q :=
  ⟨fun _ ↦ .of_orderIso e, fun _ ↦ .of_orderIso e.symm⟩

end SeqChainComplete

/-! ### Sequential Order Continuity -/

section SeqOrderContinuous

variable {P : Type*} [Preorder P]

/-- A self-map `f : P → P` on a preorder is *sequentially order continuous* if it preserves
least upper bounds of all monotone `ℕ`-sequences. -/
@[expose]
def IsSeqOrderContinuous (f : P → P) : Prop :=
  ∀ ⦃x : ℕ → P⦄ ⦃u : P⦄,
    Monotone x → IsLUB (Set.range x) u → IsLUB (Set.range (f ∘ x)) (f u)

/-- Definitional unfolding of `Order.IsSeqOrderContinuous`. -/
theorem isSeqOrderContinuous_def (f : P → P) :
    IsSeqOrderContinuous f =
      (∀ ⦃x : ℕ → P⦄ ⦃u : P⦄,
        Monotone x → IsLUB (Set.range x) u → IsLUB (Set.range (f ∘ x)) (f u)) :=
  rfl

/-- Logical characterization of `Order.IsSeqOrderContinuous`. -/
@[simp, grind =]
theorem isSeqOrderContinuous_iff {f : P → P} :
    IsSeqOrderContinuous f ↔
      ∀ ⦃x : ℕ → P⦄ ⦃u : P⦄,
        Monotone x → IsLUB (Set.range x) u → IsLUB (Set.range (f ∘ x)) (f u) :=
  Iff.rfl

/-- Every sequentially order continuous self-map on a preorder is monotone. -/
theorem IsSeqOrderContinuous.monotone {f : P → P} (hf : IsSeqOrderContinuous f) :
    Monotone f := by
  intro a b hab
  let x : ℕ → P := fun n ↦ if n = 0 then a else b
  have hx : Monotone x := by
    intro m n hmn
    by_cases hm : m = 0
    · by_cases hn : n = 0
      · simp [x, hm, hn]
      · simp [x, hm, hn, hab]
    · have hn : n ≠ 0 := fun h ↦ hm (Nat.le_zero.mp (h ▸ hmn))
      simp [x, hm, hn]
  have hlub : IsLUB (Set.range x) b := by
    refine ⟨?_, fun c hc ↦ ?_⟩
    · rintro _ ⟨n, rfl⟩
      by_cases hn : n = 0
      · simp [x, hn, hab]
      · simp [x, hn]
    · exact hc ⟨1, rfl⟩
  exact (hf hx hlub).1 ⟨0, rfl⟩

/-- The identity map on a preorder is sequentially order continuous. -/
theorem isSeqOrderContinuous_id : IsSeqOrderContinuous (id : P → P) :=
  fun _ _ _ hlub ↦ hlub

/-- Sequential order continuity is closed under composition. -/
theorem IsSeqOrderContinuous.comp {f g : P → P}
    (hf : IsSeqOrderContinuous f) (hg : IsSeqOrderContinuous g) :
    IsSeqOrderContinuous (f ∘ g) := by
  intro x u hx hlub
  simpa only [Function.comp_assoc, Function.comp_apply] using hf (hg.monotone.comp hx) (hg hx hlub)

end SeqOrderContinuous

/-! ### Classical Kleene Fixed-Point Theorem -/

section KleeneFixedPoint

variable {P : Type*} [PartialOrder P]

/-- If `f : P → P` is sequentially order continuous and `x₀ ≤ f x₀`, then any least upper bound
`xStar` of the orbit `{f^[n] x₀ | n : ℕ}` is a fixed point of `f`. -/
theorem mem_fixedPoints_of_isSeqOrderContinuous {f : P → P} (hf : IsSeqOrderContinuous f)
    {x₀ xStar : P} (hx₀ : x₀ ≤ f x₀) (hlub : IsLUB (Set.range fun n : ℕ ↦ f^[n] x₀) xStar) :
    xStar ∈ Function.fixedPoints f := by
  have hmono : Monotone fun n : ℕ ↦ f^[n] x₀ :=
    hf.monotone.monotone_iterate_of_le_map hx₀
  have hcomp : (f ∘ fun n : ℕ ↦ f^[n] x₀) = fun n : ℕ ↦ f^[n + 1] x₀ := by
    ext n
    exact (Function.iterate_succ_apply' f n x₀).symm
  have hlub_succ : IsLUB (Set.range fun n : ℕ ↦ f^[n + 1] x₀) (f xStar) := by
    simpa only [hcomp] using hf hmono hlub
  refine le_antisymm (hlub_succ.2 ?_) (hlub.2 ?_)
  · rintro _ ⟨n, rfl⟩
    exact hlub.1 ⟨n + 1, rfl⟩
  · rintro _ ⟨n, rfl⟩
    cases n with
    | zero => exact hx₀.trans (hlub_succ.1 ⟨0, rfl⟩)
    | succ k => exact hlub_succ.1 ⟨k, rfl⟩

/-- Pre-fixed-point induction: if `f : P → P` is monotone and `xStar` is a least upper bound of
the orbit `{f^[n] x₀ | n : ℕ}`, then `xStar ≤ y₀` for every pre-fixed point `y₀` above `x₀`. -/
theorem le_prefixed_of_monotone_of_isLUB_iterate {f : P → P} (hf : Monotone f)
    {x₀ xStar y₀ : P} (hlub : IsLUB (Set.range fun n : ℕ ↦ f^[n] x₀) xStar)
    (hxy : x₀ ≤ y₀) (hy : f y₀ ≤ y₀) : xStar ≤ y₀ := by
  refine hlub.2 ?_
  rintro _ ⟨n, rfl⟩
  induction n with
  | zero => exact hxy
  | succ k ih =>
    dsimp only
    rw [Function.iterate_succ_apply']
    exact (hf ih).trans hy

/-- If `f : P → P` is monotone and `xStar ∈ Function.fixedPoints f` is a least upper bound of
the orbit `{f^[n] x₀ | n : ℕ}`, then `xStar` is the least fixed point of `f` in `Set.Ici x₀`. -/
theorem isLeast_fixedPoints_Ici_of_monotone_of_isLUB_iterate {f : P → P} (hf : Monotone f)
    {x₀ xStar : P} (hfix : xStar ∈ Function.fixedPoints f)
    (hlub : IsLUB (Set.range fun n : ℕ ↦ f^[n] x₀) xStar) :
    IsLeast (Function.fixedPoints f ∩ Set.Ici x₀) xStar := by
  refine ⟨⟨hfix, hlub.1 ⟨0, rfl⟩⟩, fun y₀ ⟨hy₀_fix, hxy⟩ ↦ ?_⟩
  exact le_prefixed_of_monotone_of_isLUB_iterate hf hlub hxy hy₀_fix.le

/-- Kleene's fixed-point theorem for sequentially order continuous self-maps on a sequentially
chain-complete partial order: starting from any `x₀ ≤ f x₀`, the orbit supremum `xStar` is a
fixed point above `x₀`, lies below every pre-fixed point above `x₀`, and is the least fixed
point in `Set.Ici x₀`. -/
theorem exists_mem_fixedPoints_of_isSeqOrderContinuous [IsSeqChainComplete P]
    {f : P → P} (hf : IsSeqOrderContinuous f) {x₀ : P} (hx₀ : x₀ ≤ f x₀) :
    ∃ xStar ∈ Function.fixedPoints f,
      IsLUB (Set.range fun n : ℕ ↦ f^[n] x₀) xStar ∧ x₀ ≤ xStar ∧
        (∀ y₀ : P, x₀ ≤ y₀ → f y₀ ≤ y₀ → xStar ≤ y₀) ∧
        IsLeast (Function.fixedPoints f ∩ Set.Ici x₀) xStar := by
  have hmono : Monotone fun n : ℕ ↦ f^[n] x₀ :=
    hf.monotone.monotone_iterate_of_le_map hx₀
  obtain ⟨xStar, hlub⟩ := IsSeqChainComplete.exists_isLUB hmono
  have hxStar : xStar ∈ Function.fixedPoints f :=
    mem_fixedPoints_of_isSeqOrderContinuous hf hx₀ hlub
  exact ⟨xStar, hxStar, hlub, hlub.1 ⟨0, rfl⟩,
    fun y₀ hxy hy ↦ le_prefixed_of_monotone_of_isLUB_iterate hf.monotone hlub hxy hy,
    isLeast_fixedPoints_Ici_of_monotone_of_isLUB_iterate hf.monotone hxStar hlub⟩

end KleeneFixedPoint

/-! ### Separating Witnesses -/

section Witnesses

/-- Positive `[Nontrivial]` witness: `unitInterval` is sequentially chain-complete (from
`Order.IsChainComplete unitInterval`). -/
theorem isSeqChainComplete_unitInterval : IsSeqChainComplete unitInterval :=
  @instIsSeqChainCompleteOfIsChainComplete unitInterval _ inferInstance

/-- Negative `[Nontrivial]` witness: `ℕ` is not sequentially chain-complete. -/
theorem not_isSeqChainComplete_nat : ¬ IsSeqChainComplete ℕ := by
  intro h
  obtain ⟨u, hu⟩ := @IsSeqChainComplete.exists_isLUB ℕ _ h (fun n : ℕ ↦ n) monotone_id
  exact Nat.not_succ_le_self u (hu.1 ⟨u + 1, rfl⟩)

/-- Upper threshold step map on `unitInterval`, sending `[0, 1)` to `0` and `1` to `1`. -/
@[expose]
noncomputable def stepUnitInterval (t : unitInterval) : unitInterval := by
  classical
  exact if (t : ℝ) < 1 then 0 else 1

private theorem stepUnitInterval_of_lt {t : unitInterval} (ht : (t : ℝ) < 1) :
    stepUnitInterval t = 0 := by
  classical
  simp only [stepUnitInterval]
  split_ifs
  rfl

private theorem stepUnitInterval_one : stepUnitInterval (1 : unitInterval) = 1 := by
  classical
  simp only [stepUnitInterval]
  split_ifs with h
  · exact absurd h (lt_irrefl _)
  · rfl

/-- `Order.stepUnitInterval` is monotone on `unitInterval`. -/
theorem monotone_stepUnitInterval : Monotone stepUnitInterval := by
  classical
  intro a b hab
  simp only [stepUnitInterval]
  split_ifs with ha hb hb
  · exact le_rfl
  · exact zero_le_one
  · exact False.elim (not_lt.mpr ((not_lt.mp ha).trans (Subtype.coe_le_coe.mpr hab)) hb)
  · exact le_rfl

/-- `Order.stepUnitInterval` is monotone yet not sequentially order continuous, as witnessed by
`x n = 1 - 1 / (n + 1)`. -/
theorem not_isSeqOrderContinuous_stepUnitInterval :
    ¬ IsSeqOrderContinuous stepUnitInterval := by
  intro hcont
  let x : ℕ → unitInterval := fun n ↦ ⟨1 - 1 / ((n : ℝ) + 1), by
    have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hdiv_le : 1 / ((n : ℝ) + 1) ≤ 1 := by
      simpa using one_div_le_one_div_of_le zero_lt_one hn
    have hdiv_pos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    exact ⟨by linarith, by linarith⟩⟩
  have hx_lt : ∀ n : ℕ, (x n : ℝ) < 1 := fun n ↦ by
    have hdiv_pos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    change 1 - 1 / ((n : ℝ) + 1) < 1
    linarith
  have hx : Monotone x := by
    intro m n hmn
    change (x m : ℝ) ≤ (x n : ℝ)
    have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hmn_real : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hmn 1
    have hdiv : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) := one_div_le_one_div_of_le hm_pos hmn_real
    dsimp [x]
    linarith
  have hlub : IsLUB (Set.range x) 1 := by
    refine ⟨fun _ _ ↦ unitInterval.le_one _, fun b hb ↦ ?_⟩
    by_contra hlt
    rw [not_le, ← Subtype.coe_lt_coe] at hlt
    change (b : ℝ) < 1 at hlt
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
    have hmem : (x n : ℝ) ≤ (b : ℝ) := Subtype.coe_le_coe.mpr (hb ⟨n, rfl⟩)
    change 1 - 1 / ((n : ℝ) + 1) ≤ (b : ℝ) at hmem
    linarith
  have hflub := hcont hx hlub
  have hzero : stepUnitInterval (1 : unitInterval) ≤ (0 : unitInterval) := by
    refine hflub.2 ?_
    rintro _ ⟨n, rfl⟩
    simp [stepUnitInterval_of_lt (hx_lt n)]
  rw [stepUnitInterval_one] at hzero
  have h10 : (1 : ℝ) ≤ 0 := Subtype.coe_le_coe.mp hzero
  norm_num at h10

end Witnesses

end Order
