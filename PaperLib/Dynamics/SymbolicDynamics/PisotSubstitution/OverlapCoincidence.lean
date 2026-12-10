/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import PaperLib.Dynamics.SymbolicDynamics.PisotSubstitution.PureDiscreteSpectrum.NativeFast

import PaperLib.Dynamics.SymbolicDynamics.PisotSubstitution.PureDiscreteSpectrum.NativeHistoryRank
import PaperLib.Dynamics.SymbolicDynamics.PisotSubstitution.PureDiscreteSpectrum.NativeIndependent
import PaperLib.Dynamics.SymbolicDynamics.PisotSubstitution.PureDiscreteSpectrum.NativeFiniteComparison
import PaperLib.Dynamics.SymbolicDynamics.PisotSubstitution.PureDiscreteSpectrum.SpectralDiscrepancy
import Mathlib.Tactic.Linarith

/-!
# Coincidences of overlapping Pisot supertiles

A nonzero slow cycle exists even for a one-sheeted history factor. Comparing it with
the fast cycle of two disjoint descendant families forces a common positioned letter.
Stable prefix bounds then reduce overlaps of two fixed inflated words to finitely many
integer displacements. Neither input word needs to be legal.
-/

public section

noncomputable section
namespace PaperLib.Pisot.Native

open Set Function MeasureTheory
open scoped BigOperators Matrix

variable {alphabetCard : ℕ} [AlphabetSize alphabetCard]

/-- Any two overlapping tiles at an integral population displacement have a common
positioned descendant at some common inflation depth. -/
theorem exists_common_descendant_of_overlap [Nat.AtLeastTwo AlphabetSize.card]
    (σ : Substitution) (β : ℝ) (ℓ : Letter → ℝ)
    (hp : IsPrimitive σ) (hP : IsIrreduciblePisot σ β) (hl : IsPerronLength σ β ℓ)
    (i j : Letter) (z : Population) (ho : PositiveParentOverlap ℓ i j z) :
    ∃ (n : ℕ) (e : PositionedLetter), e ∈ occurrences 0 (iterWord σ n [i]) ∧
      e ∈ occurrences ((pushPopulation σ)^[n] z) (iterWord σ n [j]) := by
  obtain ⟨d⟩ := exists_native_torus_lift σ β ℓ hp hP hl
  let : MeasurableSpace d.historyGroup := borel _
  let : BorelSpace d.historyGroup := ⟨rfl⟩
  let hb := (zero_lt_one.trans hP.2.1).ne'
  obtain ⟨o⟩ := NativeHistory.nonempty hp hl hb
  let : MeasurableSpace (NativeHistory hp hl) := borel _
  let : BorelSpace (NativeHistory hp hl) := ⟨rfl⟩
  let p := d.historyFactor hb o
  let u : C(NativeHistory hp hl, Suspension σ ℓ) :=
    ⟨fun x ↦ x.val 0, NativeHistory.continuous_level 0⟩
  let φ := NativeHistory.flow hp hl hb
  let F : C(NativeHistory hp hl, NativeHistory hp hl) :=
    ⟨NativeHistory.inflation hp hl, (NativeHistory.inflation hp hl).continuous⟩
  let A : C(d.historyGroup, d.historyGroup) :=
    ⟨d.affineInflation hb o, (d.affineInflation hb o).continuous⟩
  have hfiner (x y : NativeHistory hp hl) (h : p x = p y) :
      d.phase (u x) = d.phase (u y) := (d.historyFactor_eq_iff hb o x y).mp h 0
  obtain ⟨c, hc, hcard, hgood⟩ := d.exists_dense_disjoint_history_fibres hP.2.1 o
  have hdis : RegularRowsTileDisjoint p c u := by
    intro w hw a b hab
    exact ((d.regularEnumerations_subset_disjointPacketSet p u c hfiner hgood hw).2 a b hab).2
  obtain ⟨_, C, hne, hcl, hsmall⟩ := exists_small_cycle_of_regular_packets σ β ℓ hp hP hl d u φ
    (fun t x ↦ by change translate σ ℓ (t / β ^ 0) (x.val 0) = _; simp [u])
    p d.historyRotation d.continuous_historyRotation d.denseRange_historyRotation
    (d.historyFactor_flow hb o) hfiner F A
    (NativeHistory.inflation hp hl).bijective (d.affineInflation hb o).injective
    (d.historyFactor_inflation hb o) (fun x ↦ rfl) d.historyHaar c hcard hdis hc
  refine exists_common_descendant_of_small_cycle σ β ℓ hP hl ?_ C hne hcl hsmall i j z ho
  intro U V hU hclosed hV
  have hsize : Fintype.card Letter - 1 + 1 = Fintype.card Letter := by
    have : 0 < Fintype.card Letter := Fintype.card_pos
    omega
  exact native_cycle_comparison_from_finite_independence σ β ℓ hP hl
    (Fintype.card Letter - 1) hsize U V hclosed hV
    (native_initial_iterates_fraction_independent σ β ℓ hP hl U hU)

private theorem prefix_bound (σ : Substitution) (β : ℝ)
    (hP : IsIrreduciblePisot σ β) (f q : Letter → ℝ) (hf0 : f ≠ 0)
    (hf : ((incidence σ).map (Int.castRingHom ℝ)).mulVec f = β • f)
    (hq : q ⬝ᵥ f = 0) (w : Word) :
    ∃ K : ℝ, ∀ (n : ℕ) (p : Word) (i : Letter) (r : Word), iterWord σ n w = p ++ i :: r →
      |physicalHeight q (population p)| ≤ K := by
  classical
  let D := properPrefixDigits σ ∪
    (Finset.range (w.length + 1)).image (fun i ↦ population (w.take i))
  obtain ⟨b, hb, hs, hd⟩ := stable_population_majorant σ β hP f q hf0 hf hq D
  refine ⟨∑' j, b j, ?_⟩
  have digits (n : ℕ) (p : Word) (i : Letter) (r : Word)
      (he : iterWord σ n w = p ++ i :: r) :
      ∃ v : Fin (n + 1) → Population, (∀ j, v j ∈ D) ∧
        population p = ∑ j, (pushPopulation σ)^[j.val] (v j) := by
    induction n generalizing p i r with
    | zero =>
      rw [iterWord_zero] at he
      refine ⟨fun _ ↦ population p, fun _ ↦ Finset.mem_union_right _ ?_, by simp⟩
      refine Finset.mem_image.mpr ⟨p.length, Finset.mem_range.mpr ?_, ?_⟩
      · rw [he, List.length_append]; omega
      · rw [he, List.take_left]
    | succ n ih =>
      obtain ⟨t, a, s, d, ht, hmem, heq⟩ := remove_last_prefix_digit σ (iterWord σ n w) p i r he
      obtain ⟨v, hv, hv'⟩ := ih t a s ht
      refine ⟨Fin.cons d v, fun j ↦ Fin.cases (Finset.mem_union_left _ hmem) hv j, ?_⟩
      rw [Fin.sum_univ_succ, heq, hv', map_sum]
      simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ,
        Function.iterate_zero_apply, Function.iterate_succ_apply']
      exact add_comm _ _
  intro n p i r he
  obtain ⟨v, hv, heq⟩ := digits n p i r he
  rw [heq, map_sum]
  calc
    _ ≤ ∑ j : Fin (n + 1), |physicalHeight q ((pushPopulation σ)^[j.val] (v j))| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin (n + 1), b j.val := Finset.sum_le_sum (fun j _ ↦ hd _ _ (hv j))
    _ = ∑ j ∈ Finset.range (n + 1), b j := Fin.sum_univ_eq_sum_range b _
    _ ≤ ∑' j, b j := hs.sum_le_tsum _ (fun j _ ↦ hb j)

/-- At bounded physical separation, the starting positions in the inflations of
two prescribed finite words have only finitely many population differences. -/
theorem finite_prefix_offsets (σ : Substitution) (β : ℝ) (ℓ : Letter → ℝ)
    (hp : IsPrimitive σ) (hP : IsIrreduciblePisot σ β) (hl : IsPerronLength σ β ℓ)
    (v w : Word) (R : ℝ) :
    ∃ D : Set Population, D.Finite ∧
      ∀ (n : ℕ) (p q : Word) (i j : Letter) (r s : Word),
        iterWord σ n v = p ++ i :: r → iterWord σ n w = q ++ j :: s →
        |physicalHeight ℓ (population q - population p)| ≤ R →
        population q - population p ∈ D := by
  classical
  obtain ⟨f, hf, _, he⟩ := exists_native_perron_frequency σ β hp hP
  have hf0 : f ≠ 0 := fun h ↦ (hf 0).ne' (congrFun h 0)
  have hm : 0 < ℓ ⬝ᵥ f := Finset.sum_pos (fun i _ ↦ mul_pos (hl.1 i) (hf i))
    Finset.univ_nonempty
  let c (i : Letter) := f i / (ℓ ⬝ᵥ f)
  let row (i j : Letter) := (if i = j then (1 : ℝ) else 0) - c i * ℓ j
  have evalRow (i : Letter) (x : Letter → ℝ) :
      row i ⬝ᵥ x = x i - c i * (ℓ ⬝ᵥ x) := by
    simp [dotProduct, row, sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hr (i : Letter) : row i ⬝ᵥ f = 0 := by
    rw [evalRow, show c i = f i / (ℓ ⬝ᵥ f) from rfl, div_mul_cancel₀ _ hm.ne', sub_self]
  choose A hA using fun i ↦ prefix_bound σ β hP f (row i) hf0 he (hr i) v
  choose B hB using fun i ↦ prefix_bound σ β hP f (row i) hf0 he (hr i) w
  choose N hN using fun i ↦ exists_nat_gt (B i + A i + |c i| * R)
  refine ⟨Set.univ.pi (fun i ↦ Icc (-(N i : ℤ)) (N i : ℤ)),
    Set.Finite.pi (fun i ↦ finite_Icc _ _), ?_⟩
  intro n p q i j r s hv hw hR a _
  let z := population q - population p
  have hz : (z a : ℝ) = physicalHeight (row a) z + c a * physicalHeight ℓ z := by
    rw [physicalHeight_eq_int_dot, physicalHeight_eq_int_dot, evalRow, sub_add_cancel]
  have ha : |(z a : ℝ)| ≤ N a := by
    rw [hz]
    refine (abs_add_le _ _).trans (le_trans (add_le_add ?_ ?_) (hN a).le)
    · rw [show z = population q - population p from rfl, map_sub]
      exact (abs_sub _ _).trans (add_le_add (hB a n q j s hw) (hA a n p i r hv))
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_left hR (abs_nonneg _)
  exact ⟨by exact_mod_cast (abs_le.mp ha).1, by exact_mod_cast (abs_le.mp ha).2⟩

end PaperLib.Pisot.Native
