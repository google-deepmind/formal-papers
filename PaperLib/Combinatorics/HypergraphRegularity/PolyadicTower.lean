module

public import PaperLib.Combinatorics.HypergraphRegularity.PolyadicGluing

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# AFKS Tower Lower-Level Regularization

Constructs a regular level-`(k - 1)` cell partition on top of the inductive `(k - 1)`-arity
multi-colored regularity hypothesis `PolyadicColoredRegularity (k - 1)`:

* `TauCeti.applyRecSup`: uniform supremum wrapper over seed partition sizes `t ∈ [1, T_max]`.
* `TauCeti.exists_regular_cells_from_fine`: builds `(δ_t, 1 / L, 1)`-regular level-`m` cells on a
  coarse `m`-family from a fine `m`-family with small `L²`-energy increment, using probability
  rounding, `exists_adjusted_regular_coloring`, `coarse_polyad_refinement`, and
  `isPolyadRegular_of_glue`.
* `TauCeti.regularize_lower_level`: runs a finite AFKS tower of `PolyadicColoredRegularity (k - 1)`
  refinements and extracts an energy-stable consecutive pair to obtain a `k`-arity polyadic
  partition family regular at all levels `2..k - 1`.
-/

@[expose] public section

open Finset

namespace TauCeti

/-! ### Auxiliary Packing, Sequence, and Monotonicity Lemmas -/

section TowerHelpers

/-- Multiplicity multiplier for packing coarse cell indices on levels `2..m - 1`. -/
def towerMult (m T j : ℕ) : ℕ :=
  if j ∈ Icc 2 (m - 1) then max 1 T else 1

@[simp]
lemma towerMult_one (m T : ℕ) : towerMult m T 1 = 1 := by
  simp [towerMult]

@[simp]
lemma towerMult_self (m T : ℕ) : towerMult m T m = 1 := by
  unfold towerMult
  have h : m ∉ Icc 2 (m - 1) := by simp; omega
  simp [h]

lemma towerMult_pos (m T j : ℕ) : 1 ≤ towerMult m T j := by
  unfold towerMult
  split_ifs
  · exact le_max_left 1 T
  · exact le_rfl

/-- Builds a finite sequence of length `S` from a base witness and a step relation. -/
lemma exists_seq_of_step.{w} {α : Type w} (S : ℕ) (P : ℕ → α → Prop)
    (R : ℕ → α → α → Prop)
    (h0 : ∃ x, P 0 x)
    (hstep : ∀ i < S, ∀ x, P i x → ∃ y, P (i + 1) y ∧ R i x y) :
    ∃ f : ℕ → α, (∀ i ≤ S, P i (f i)) ∧ (∀ i < S, R i (f i) (f (i + 1))) := by
  classical
  induction S with
  | zero =>
    obtain ⟨x₀, hx₀⟩ := h0
    refine ⟨fun _ ↦ x₀, fun i hi ↦ ?_, fun i hi ↦ by omega⟩
    obtain rfl : i = 0 := by omega
    exact hx₀
  | succ S ih =>
    obtain ⟨f, hfP, hfR⟩ := ih fun i hi x hx ↦ hstep i (Nat.lt_succ_of_lt hi) x hx
    obtain ⟨y, hyP, hyR⟩ := hstep S (Nat.lt_succ_self S) (f S) (hfP S le_rfl)
    refine ⟨Function.update f (S + 1) y, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · by_cases heq : i = S + 1
      · subst heq; simpa using hyP
      · rw [Function.update_of_ne heq]; exact hfP i (by omega)
    · by_cases heq : i = S
      · subst heq
        rw [Function.update_of_ne (Nat.ne_of_lt (Nat.lt_succ_self i)), Function.update_self]
        exact hyR
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        exact hfR i (by omega)

/-- Pigeonhole energy-increment bound: any sequence with `0 ≤ E 0`, `E S ≤ 1`, and `1 / γ < S`
has a step `i < S` with `E (i + 1) - E i ≤ γ`. -/
lemma exists_small_step_of_bounded {S : ℕ} {E : ℕ → ℝ} {γ : ℝ} (hγ : 0 < γ)
    (hS : 1 / γ < (S : ℝ)) (h0 : 0 ≤ E 0) (hS1 : E S ≤ 1) :
    ∃ i < S, E (i + 1) - E i ≤ γ := by
  by_contra hall
  push Not at hall
  have htele_all : ∀ n, (∑ i ∈ range n, (E (i + 1) - E i)) = E n - E 0 := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, ih]; ring
  have htele : (∑ i ∈ range S, (E (i + 1) - E i)) = E S - E 0 := htele_all S
  have hSpos : (range S).Nonempty := by
    have hpos : 0 < S := by
      by_contra h0S
      have hS0 : S = 0 := by omega
      rw [hS0, Nat.cast_zero] at hS
      linarith [div_pos zero_lt_one hγ]
    exact ⟨0, mem_range.mpr hpos⟩
  have hstrict : (S : ℝ) * γ < ∑ i ∈ range S, (E (i + 1) - E i) := by
    calc (S : ℝ) * γ = ∑ _i ∈ range S, γ := by rw [sum_const, card_range, nsmul_eq_mul]
      _ < ∑ i ∈ range S, (E (i + 1) - E i) :=
          sum_lt_sum_of_nonempty hSpos fun i hi ↦ hall i (mem_range.mp hi)
  have h1lt : 1 < (S : ℝ) * γ := by rwa [div_lt_iff₀ hγ] at hS
  linarith

variable {V : Type*} [Fintype V] [DecidableEq V]

lemma crossEdges_mono_of_le {P₁ P₁' : Finpartition (univ : Finset V)} (href : P₁' ≤ P₁) (m : ℕ) :
    crossEdges P₁ m ⊆ crossEdges P₁' m := by
  intro e he
  rcases mem_crossEdges.mp he with ⟨heP, hle⟩
  refine mem_crossEdges.mpr ⟨heP, fun A' hA' ↦ ?_⟩
  obtain ⟨A, hA, hA'A⟩ := href hA'
  exact (card_le_card (inter_subset_inter_left hA'A)).trans (hle A hA)

lemma isPolyadRegular_of_le {P₁ : Finpartition (univ : Finset V)} {j r : ℕ} {δ₁ δ₂ d : ℝ}
    {C Phat : Finset (Finset V)} (hle : δ₁ ≤ δ₂)
    (hreg : IsPolyadRegular P₁ j δ₁ d r C Phat) :
    IsPolyadRegular P₁ j δ₂ d r C Phat := by
  rw [isPolyadRegular_iff] at hreg ⊢
  intro Q hQ hpos hbig
  exact (hreg Q hQ hpos ((mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _)).trans hbig)).trans
    hle

lemma isPolyadRegular_empty {P₁ : Finpartition (univ : Finset V)} {j : ℕ} {δ d : ℝ}
    {Phat : Finset (Finset V)} (hemp : polyadSupportedCliques P₁ j Phat = ∅) :
    IsPolyadRegular P₁ j δ d 1 ∅ Phat := by
  rw [isPolyadRegular_one_iff]
  intro Q hQ hpos _
  have hsub : polyadSupportedCliques P₁ j Q ⊆ ∅ := hemp ▸ polyadSupportedCliques_mono hQ
  rw [subset_empty.mp hsub, card_empty] at hpos
  omega

lemma goodLevelEdges_subset_unpackFst {q m : ℕ} {P₁ : Finpartition (univ : Finset V)}
    {cell : ℕ → Finset (Finset V) → ℕ → Finset (Finset V)} {a : ℕ → ℕ} {j : ℕ}
    (χj : Finset V → Fin q) (aux : Finset V → Fin m)
    (πj : Finset (Finset V) → ℕ → Fin (q * m)) :
    goodLevelEdges P₁ cell a j (fun f ↦ packFin (χj f) (aux f)) πj ⊆
      goodLevelEdges P₁ cell a j χj (fun Phat c ↦ unpackFst (πj Phat c)) := by
  intro e he
  rcases mem_goodLevelEdges.mp he with ⟨Phat, hPhat, c, hc, heC, hπ⟩
  refine mem_goodLevelEdges.mpr ⟨Phat, hPhat, c, hc, heC, ?_⟩
  simpa using congrArg unpackFst hπ

end TowerHelpers

/-! ### Uniform Supremum Wrapper Over Seed Partition Sizes -/

section UniformSupWrapper

/-- Wraps `PolyadicColoredRegularity.{u} m` to yield uniform bounds `(T_out, N_out)` valid for
every seed equipartition with `1 ≤ #P_seed.parts ≤ T_max`. -/
theorem applyRecSup.{u} {m : ℕ} (H_rec : PolyadicColoredRegularity.{u} m)
    {T_max : ℕ} (_hT_max : 1 ≤ T_max)
    (q : ℕ → ℕ) (hq : ∀ j, 1 ≤ q j)
    {δm : ℝ} (hδm : 0 < δm)
    (η : ℕ → ℝ) (hη : ∀ j ∈ Icc 1 (m - 1), 0 < η j)
    (δF : ℕ → (ℕ → ℕ) → ℝ)
    (hδF : ∀ j ∈ Icc 2 (m - 1), ∀ a : ℕ → ℕ, (∀ i ∈ Icc 1 (m - 1), 1 ≤ a i) →
      0 < δF j a ∧ δF j a ≤ 1)
    (r : (ℕ → ℕ) → ℕ)
    (hr : ∀ a : ℕ → ℕ, (∀ i ∈ Icc 1 (m - 1), 1 ≤ a i) → 1 ≤ r a) :
    ∃ T_out N_out : ℕ, T_max ≤ T_out ∧ m ≤ N_out ∧
      ∀ (V : Type u) [Fintype V] [DecidableEq V]
        (P_seed : Finpartition (univ : Finset V)),
        P_seed.IsEquipartition → 1 ≤ #P_seed.parts → #P_seed.parts ≤ T_max →
        N_out ≤ Fintype.card V →
        ∀ (χ : ∀ j : ℕ, Finset V → Fin (q j)),
          ∃ (a : ℕ → ℕ) (P₁ : Finpartition (univ : Finset V))
            (cell : ℕ → Finset (Finset V) → ℕ → Finset (Finset V))
            (π₁ : Finset V → Fin (q 1))
            (π : ∀ j : ℕ, Finset (Finset V) → ℕ → Fin (q j)),
            IsPolyadicPartitionFamily m a P₁ cell ∧
            IsCanonVec m T_out a ∧
            #P_seed.parts ≤ a 1 ∧
            P₁ ≤ P_seed ∧
            (∀ j ∈ Icc 2 (m - 1), ∀ Phat ∈ polyads P₁ cell a (j - 1), ∀ c < a j,
              IsPolyadRegular P₁ j (δF j a) (1 / (a j : ℝ)) 1 (cell j Phat c) Phat) ∧
            (#(badVerts P₁ π₁ (χ 1)) : ℝ) ≤ η 1 * (Fintype.card V : ℝ) ∧
            (∀ j ∈ Icc 2 (m - 1),
              (#((univ : Finset V).powersetCard j \
                  goodLevelEdges P₁ cell a j (χ j) (π j)) : ℝ) ≤
                η j * ((Fintype.card V).choose j : ℝ)) ∧
            (#(irregularColoredCliques P₁ cell a m δm (r a) (χ m)) : ℝ) ≤
              δm * ((Fintype.card V).choose m : ℝ) := by
  classical
  have hfor : ∀ t : ℕ, 1 ≤ t →
      ∃ Tt Nt : ℕ, t ≤ Tt ∧ m ≤ Nt ∧
        ∀ (V : Type u) [Fintype V] [DecidableEq V]
          (P_seed : Finpartition (univ : Finset V)),
          P_seed.IsEquipartition → #P_seed.parts = t → Nt ≤ Fintype.card V →
          ∀ (χ : ∀ j : ℕ, Finset V → Fin (q j)),
            ∃ (a : ℕ → ℕ) (P₁ : Finpartition (univ : Finset V))
              (cell : ℕ → Finset (Finset V) → ℕ → Finset (Finset V))
              (π₁ : Finset V → Fin (q 1))
              (π : ∀ j : ℕ, Finset (Finset V) → ℕ → Fin (q j)),
              IsPolyadicPartitionFamily m a P₁ cell ∧
              IsCanonVec m Tt a ∧
              t ≤ a 1 ∧
              P₁ ≤ P_seed ∧
              (∀ j ∈ Icc 2 (m - 1), ∀ Phat ∈ polyads P₁ cell a (j - 1), ∀ c < a j,
                IsPolyadRegular P₁ j (δF j a) (1 / (a j : ℝ)) 1 (cell j Phat c) Phat) ∧
              (#(badVerts P₁ π₁ (χ 1)) : ℝ) ≤ η 1 * (Fintype.card V : ℝ) ∧
              (∀ j ∈ Icc 2 (m - 1),
                (#((univ : Finset V).powersetCard j \
                    goodLevelEdges P₁ cell a j (χ j) (π j)) : ℝ) ≤
                  η j * ((Fintype.card V).choose j : ℝ)) ∧
              (#(irregularColoredCliques P₁ cell a m δm (r a) (χ m)) : ℝ) ≤
                δm * ((Fintype.card V).choose m : ℝ) :=
    fun t ht ↦ H_rec ht q hq hδm η hη δF hδF r hr
  let T_of (t : ℕ) : ℕ := if ht : 1 ≤ t then (hfor t ht).choose else 1
  let N_of (t : ℕ) : ℕ := if ht : 1 ≤ t then (hfor t ht).choose_spec.choose else 1
  let T_out : ℕ := max T_max ((Icc 1 T_max).sup T_of)
  let N_out : ℕ := max m ((Icc 1 T_max).sup N_of)
  refine ⟨T_out, N_out, le_max_left _ _, le_max_left _ _, ?_⟩
  intro V _ _ P_seed hEq ht1 htMax hn χ
  set t := #P_seed.parts
  have ht_mem : t ∈ Icc 1 T_max := mem_Icc.mpr ⟨ht1, htMax⟩
  have hspec := (hfor t ht1).choose_spec.choose_spec
  have hT_le : (hfor t ht1).choose ≤ T_out := by
    have h1 : T_of t ≤ (Icc 1 T_max).sup T_of := le_sup (f := T_of) ht_mem
    have h2 : T_of t = (hfor t ht1).choose := by simp only [T_of, ht1, dite_true]
    rw [h2] at h1
    exact h1.trans (le_max_right _ _)
  have hN_le : (hfor t ht1).choose_spec.choose ≤ N_out := by
    have h1 : N_of t ≤ (Icc 1 T_max).sup N_of := le_sup (f := N_of) ht_mem
    have h2 : N_of t = (hfor t ht1).choose_spec.choose := by simp only [N_of, ht1, dite_true]
    rw [h2] at h1
    exact h1.trans (le_max_right _ _)
  obtain ⟨a, P₁, cell, π₁, π, hFam, ha, ha1, href, hreg, hbv, hgood, hirreg⟩ :=
    hspec.2.2 V P_seed hEq rfl (hN_le.trans hn) χ
  exact ⟨a, P₁, cell, π₁, π, hFam, ha.mono hT_le, ha1, href, hreg, hbv, hgood, hirreg⟩

end UniformSupWrapper

/-! ### Fine-to-Coarse Regular Cell Construction -/

section RegularCellsFromFine

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Given a coarse `m`-family `(a, P₁, cell)` and a fine `m`-family `(a', P₁', cell', π')` with
small `L²`-energy increment for `χ_m`, constructs an `L`-cell partition `cell_m` with cell labels
`π_m` on every coarse `(m - 1)`-polyad `Phat` that is `(δ_t, 1 / L, 1)`-regular and achieves total
level-`m` color disagreement at most `η_m * |V|.choose m`. -/
theorem exists_regular_cells_from_fine {m T T' L q_m : ℕ} {q_aux : ℕ → ℕ}
    {a a' : ℕ → ℕ} {P₁ P₁' : Finpartition (univ : Finset V)}
    {cell cell' : ℕ → Finset (Finset V) → ℕ → Finset (Finset V)}
    {δF_c δF_f : ℕ → (ℕ → ℕ) → ℝ}
    {χ_aux : ∀ j, Finset V → Fin (q_aux j)}
    {π' : ∀ j, Finset (Finset V) → ℕ → Fin (q_aux j)}
    {η_sub : ℕ → ℝ} {χ_m : Finset V → Fin q_m}
    {δ_t η_m δ_f γ ε_nc : ℝ}
    (hm2 : 2 ≤ m) (hT : 1 ≤ T) (hT' : 1 ≤ T') (hL : 1 ≤ L) (hq_m : 1 ≤ q_m)
    (hFam : IsPolyadicPartitionFamily m a P₁ cell) (ha : IsCanonVec m T a)
    (hreg_c : ∀ j ∈ Icc 2 (m - 1), ∀ Phat ∈ polyads P₁ cell a (j - 1), ∀ c < a j,
      IsPolyadRegular P₁ j (strengthenDeltaF m δF_c j a) (1 / (a j : ℝ)) 1 (cell j Phat c) Phat)
    (hFam' : IsPolyadicPartitionFamily m a' P₁' cell') (ha' : IsCanonVec m T' a')
    (href : P₁' ≤ P₁)
    (hreg_f : ∀ j ∈ Icc 2 (m - 1), ∀ Qhat ∈ polyads P₁' cell' a' (j - 1), ∀ c < a' j,
      IsPolyadRegular P₁' j (strengthenDeltaF m δF_f j a') (1 / (a' j : ℝ)) 1
        (cell' j Qhat c) Qhat)
    (hχ_cell : ∀ s ∈ Icc 2 (m - 1), ∀ f₁ f₂ : Finset V,
      χ_aux s f₁ = χ_aux s f₂ → cellIdx P₁ cell a T hT s f₁ = cellIdx P₁ cell a T hT s f₂)
    (hη_sub0 : ∀ s ∈ Icc 2 (m - 1), 0 ≤ η_sub s)
    (hgood_sub : ∀ s ∈ Icc 2 (m - 1),
      (#((univ : Finset V).powersetCard s \
          goodLevelEdges P₁' cell' a' s (χ_aux s) (π' s)) : ℝ) ≤
        η_sub s * ((Fintype.card V).choose s : ℝ))
    (hirreg' : (#(irregularColoredCliques P₁' cell' a' m δ_f 1 χ_m) : ℝ) ≤
      δ_f * ((Fintype.card V).choose m : ℝ))
    (hδt0 : 0 < δ_t) (hδt1 : δ_t ≤ 1) (hηm : 0 < η_m) (hδf0 : 0 ≤ δ_f) (_hεnc0 : 0 ≤ ε_nc)
    (hnc : (#((univ : Finset V).powersetCard m \ crossEdges P₁ m) : ℝ) ≤
      ε_nc * ((Fintype.card V).choose m : ℝ))
    (hE : colorEnergy ((univ : Finset V).powersetCard m) χ_m (polyadBlocks P₁' cell' a' m) -
        colorEnergy ((univ : Finset V).powersetCard m) χ_m (polyadBlocks P₁ cell a m) ≤ γ)
    (hL_bd : (q_m : ℝ) / (L : ℝ) ≤ η_m / 8)
    (hδf_reg : (q_m : ℝ) * δ_f ≤ δ_t ^ 2 / 6)
    (hδf_η : δ_f ≤ η_m / 8)
    (hbad_reg : ((∑ s ∈ Icc 2 (m - 1), η_sub s * (m.choose s : ℝ)) + δ_f) /
        polyadDensityLB m T ≤ δ_t ^ 2 / 3)
    (hεnc_η : ε_nc ≤ η_m / 40)
    (hEsub_η : (∑ s ∈ Icc 2 (m - 1), η_sub s * (m.choose s : ℝ)) ≤ η_m / 40)
    (hL1_sq : (q_m : ℝ) * (γ + 2 * (ε_nc + ∑ s ∈ Icc 2 (m - 1), η_sub s * (m.choose s : ℝ))) ≤
      (η_m / 4) ^ 2)
    (hn_samp : polyadSamplingN m T' L (min (δ_t ^ 2 / 6) (η_m / 16)) (δ_t ^ 2 / 3) ≤
      Fintype.card V)
    (hn_m : m ≤ Fintype.card V) (hn_2T : 2 * T ≤ Fintype.card V) :
    ∃ (cell_m : Finset (Finset V) → ℕ → Finset (Finset V))
      (π_m : Finset (Finset V) → ℕ → Fin q_m),
      (∀ Phat ∈ polyads P₁ cell a (m - 1),
        (range L).biUnion (cell_m Phat) = polyadSupportedCliques P₁ m Phat ∧
        ∀ c₁ < L, ∀ c₂ < L, c₁ ≠ c₂ → Disjoint (cell_m Phat c₁) (cell_m Phat c₂)) ∧
      (∀ Phat ∈ polyads P₁ cell a (m - 1), ∀ c < L,
        IsPolyadRegular P₁ m δ_t (1 / (L : ℝ)) 1 (cell_m Phat c) Phat) ∧
      (#((univ : Finset V).powersetCard m \
          (polyads P₁ cell a (m - 1)).biUnion fun Phat ↦
            (range L).biUnion fun c ↦ (cell_m Phat c).filter fun e ↦ π_m Phat c = χ_m e) : ℝ) ≤
        η_m * ((Fintype.card V).choose m : ℝ) := by
  classical
  set Ω : Finset (Finset V) := (univ : Finset V).powersetCard m
  set Ωg : Finset (Finset V) := goodSubsets P₁ P₁' cell' a' χ_aux π' m
  set P_blk : Finset (Finset (Finset V)) := polyadBlocks P₁ cell a m
  set P'_blk : Finset (Finset (Finset V)) := polyadBlocks P₁' cell' a' m
  set N_ch : ℝ := ((Fintype.card V).choose m : ℝ)
  set E_sub : ℝ := ∑ s ∈ Icc 2 (m - 1), η_sub s * (m.choose s : ℝ)
  set ε_h : ℝ := min (δ_t ^ 2 / 6) (η_m / 16)
  set δ_s : ℝ := δ_t ^ 2 / 3
  set ε_bad : ℝ := (E_sub + δ_f) / polyadDensityLB m T
  have hΩcard : (#Ω : ℝ) = N_ch := by simp [Ω, N_ch, card_powersetCard, card_univ]
  have hNpos : 0 < N_ch := Nat.cast_pos.mpr (Nat.choose_pos hn_m)
  have hρpos : 0 < polyadDensityLB m T := polyadDensityLB_pos hT
  have hEsub0 : 0 ≤ E_sub :=
    sum_nonneg fun s hs ↦ mul_nonneg (hη_sub0 s hs) (Nat.cast_nonneg _)
  have hdt2 : δ_t ^ 2 ≤ 1 := by
    rw [sq]
    exact (mul_le_mul_of_nonneg_left hδt1 hδt0.le).trans (by linarith only [hδt1])
  have hεh0 : 0 < ε_h := lt_min (by positivity) (by positivity)
  have hεh1 : ε_h ≤ 1 := (min_le_left _ _).trans (by linarith only [hdt2])
  have hδs0 : 0 < δ_s := by positivity
  have hδs1 : δ_s ≤ 1 := by dsimp only [δ_s]; linarith only [hdt2]
  have hεbad0 : 0 ≤ ε_bad := div_nonneg (by linarith only [hEsub0, hδf0]) hρpos.le
  have hεbad_le1 : ε_bad ≤ 1 / 3 := by
    dsimp only [δ_s] at hbad_reg; linarith only [hbad_reg, hdt2]
  have hmax_eq : max δ_s ((q_m : ℝ) * δ_f + ε_h) = δ_s := by
    have hεh_le : ε_h ≤ δ_t ^ 2 / 6 := min_le_left _ _
    exact max_eq_left (by dsimp only [δ_s]; linarith only [hδf_reg, hεh_le])
  have hglue_param : δ_s * (1 + ε_bad) + ε_bad ≤ δ_t ^ 2 := by
    have hmul : δ_s * ε_bad ≤ δ_s * (1 / 3) := mul_le_mul_of_nonneg_left hεbad_le1 hδs0.le
    have hre : δ_s * (1 + ε_bad) + ε_bad = δ_s + δ_s * ε_bad + ε_bad := by ring
    dsimp only [δ_s] at hmul hbad_reg hre ⊢
    linarith only [hre, hmul, hbad_reg, sq_nonneg δ_t]
  -- Step 1: Global structural facts on coarse/fine polyad blocks and `Ωg`.
  have hdisj_c := (isPolyadicPartitionFamily_structure hFam m hm2 le_rfl).1.1
  have hcov_c := (isPolyadicPartitionFamily_structure hFam m hm2 le_rfl).1.2
  have hdisj_f := (isPolyadicPartitionFamily_structure hFam' m hm2 le_rfl).1.1
  have hcov_f := (isPolyadicPartitionFamily_structure hFam' m hm2 le_rfl).1.2
  have hPdisj : (P_blk : Set (Finset (Finset V))).PairwiseDisjoint id :=
    polyadBlocks_pairwiseDisjoint hFam hm2 le_rfl
  have hP'disj : (P'_blk : Set (Finset (Finset V))).PairwiseDisjoint id :=
    polyadBlocks_pairwiseDisjoint hFam' hm2 le_rfl
  have hPsub : P_blk.biUnion id ⊆ Ω := polyadBlocks_biUnion_subset hFam hm2 le_rfl
  have hP'sub : P'_blk.biUnion id ⊆ Ω := polyadBlocks_biUnion_subset hFam' hm2 le_rfl
  have hcov2 : Ωg ⊆ P'_blk.biUnion id := by
    rw [polyadBlocks_biUnion hFam' hm2 le_rfl]
    exact (goodSubsets_subset_crossEdges P₁ P₁' cell' a' χ_aux π' m).trans
      (crossEdges_mono_of_le href m)
  have href_blk : ∀ C ∈ P'_blk, (C ∩ Ωg).Nonempty → ∃ B ∈ P_blk, C ∩ Ωg ⊆ B := by
    intro C hC hne
    rcases mem_polyadBlocks.mp hC with ⟨Qhat, hQhat, rfl⟩
    obtain ⟨_, Phat, hPhat, hsub⟩ :=
      coarse_polyad_refinement hFam hFam' hT ha href hm2 le_rfl le_rfl hχ_cell hQhat hne
    exact ⟨polyadSupportedCliques P₁ m Phat, mem_polyadBlocks.mpr ⟨Phat, hPhat, rfl⟩, hsub⟩
  have hbad_cross : (#(crossEdges P₁ m \ Ωg) : ℝ) ≤ E_sub * N_ch :=
    card_crossEdges_sdiff_goodSubsets_le P₁ P₁' cell' a' χ_aux π' hη_sub0 hgood_sub
  have hbad_Ω : (#(Ω \ Ωg) : ℝ) ≤ (ε_nc + E_sub) * N_ch := by
    have hsubU : Ω \ Ωg ⊆ (Ω \ crossEdges P₁ m) ∪ (crossEdges P₁ m \ Ωg) := by
      intro e he
      rcases mem_sdiff.mp he with ⟨heΩ, hnotg⟩
      by_cases heC : e ∈ crossEdges P₁ m
      · exact mem_union_right _ (mem_sdiff.mpr ⟨heC, hnotg⟩)
      · exact mem_union_left _ (mem_sdiff.mpr ⟨heΩ, heC⟩)
    have hnat : #(Ω \ Ωg) ≤ #(Ω \ crossEdges P₁ m) + #(crossEdges P₁ m \ Ωg) :=
      (card_le_card hsubU).trans (card_union_le _ _)
    have hR : (#(Ω \ Ωg) : ℝ) ≤ (#(Ω \ crossEdges P₁ m) : ℝ) + (#(crossEdges P₁ m \ Ωg) : ℝ) := by
      exact_mod_cast hnat
    linarith
  -- Step 2: Define regular fine polyad fibers `GoodQ Phat` and check pairwise disjointness,
  -- overshoot, and uncovered bounds.
  let IsRegFine (Qhat : Finset (Finset V)) : Prop :=
    ∀ b : Fin q_m, IsPolyadSelfRegular P₁' m δ_f 1
      ((polyadSupportedCliques P₁' m Qhat).filter fun e ↦ χ_m e = b) Qhat
  let GoodQ (Phat : Finset (Finset V)) : Finset (Finset (Finset V)) :=
    (polyads P₁' cell' a' (m - 1)).filter fun Qhat ↦
      IsRegFine Qhat ∧
      (polyadSupportedCliques P₁' m Qhat ∩ Ωg).Nonempty ∧
      polyadSupportedCliques P₁' m Qhat ∩ Ωg ⊆ polyadSupportedCliques P₁ m Phat
  have hGoodQ_sub : ∀ Phat, GoodQ Phat ⊆ polyads P₁' cell' a' (m - 1) :=
    fun _ ↦ filter_subset _ _
  have hGoodQ_disj_polyads :
      ((polyads P₁ cell a (m - 1)) : Set (Finset (Finset V))).PairwiseDisjoint GoodQ := by
    intro P₁h h₁ P₂h h₂ hne
    refine Finset.disjoint_left.mpr fun Qhat hQ₁ hQ₂ ↦ ?_
    obtain ⟨e, he⟩ := (mem_filter.mp hQ₁).2.2.1
    exact Finset.disjoint_left.mp (hdisj_c P₁h h₁ P₂h h₂ hne)
      ((mem_filter.mp hQ₁).2.2.2 he) ((mem_filter.mp hQ₂).2.2.2 he)
  have hGoodQ_miss_sub : ∀ Phat ∈ polyads P₁ cell a (m - 1),
      polyadSupportedCliques P₁ m Phat \
          (GoodQ Phat).biUnion (polyadSupportedCliques P₁' m) ⊆
        (crossEdges P₁ m \ Ωg) ∪ irregularColoredCliques P₁' cell' a' m δ_f 1 χ_m := by
    intro Phat hPhat e he
    rcases mem_sdiff.mp he with ⟨heP, hnotU⟩
    have heC : e ∈ crossEdges P₁ m := (mem_polyadSupportedCliques.mp heP).2
    by_cases heG : e ∈ Ωg
    · have heC' : e ∈ (polyads P₁' cell' a' (m - 1)).biUnion (polyadSupportedCliques P₁' m) := by
        rw [hcov_f]; exact crossEdges_mono_of_le href m heC
      rcases mem_biUnion.mp heC' with ⟨Qhat, hQhat, heQ⟩
      have hneQ : (polyadSupportedCliques P₁' m Qhat ∩ Ωg).Nonempty :=
        ⟨e, mem_inter.mpr ⟨heQ, heG⟩⟩
      obtain ⟨_, Phat', hPhat', hsubP'⟩ :=
        coarse_polyad_refinement hFam hFam' hT ha href hm2 le_rfl le_rfl hχ_cell hQhat hneQ
      have hPeq : Phat' = Phat := by
        by_contra hne'
        exact Finset.disjoint_left.mp (hdisj_c Phat' hPhat' Phat hPhat hne')
          (hsubP' (mem_inter.mpr ⟨heQ, heG⟩)) heP
      subst hPeq
      have hnotReg : ¬IsRegFine Qhat := fun hreg ↦
        hnotU (mem_biUnion.mpr ⟨Qhat, mem_filter.mpr ⟨hQhat, hreg, hneQ, hsubP'⟩, heQ⟩)
      exact mem_union_right _ (mem_irregularColoredCliques.mpr ⟨Qhat, hQhat, hnotReg, heQ⟩)
    · exact mem_union_left _ (mem_sdiff.mpr ⟨heC, heG⟩)
  have hGoodQ_over_sub : ∀ Phat ∈ polyads P₁ cell a (m - 1), ∀ Qhat ∈ GoodQ Phat,
      polyadSupportedCliques P₁' m Qhat \ polyadSupportedCliques P₁ m Phat ⊆
        crossEdges P₁ m \ Ωg := by
    intro Phat _ Qhat hQhat e he
    rcases mem_sdiff.mp he with ⟨heQ, hnotP⟩
    rcases mem_filter.mp hQhat with ⟨hQm, _, hneQ, hsubP⟩
    have hQcross : polyadSupportedCliques P₁' m Qhat ⊆ crossEdges P₁ m :=
      (coarse_polyad_refinement hFam hFam' hT ha href hm2 le_rfl le_rfl hχ_cell hQm hneQ).1
    exact mem_sdiff.mpr ⟨hQcross heQ, fun heG ↦ hnotP (hsubP (mem_inter.mpr ⟨heQ, heG⟩))⟩
  -- Step 3: Per-polyad construction of `(π_Phat, φ_Phat)` for each coarse `Phat`.
  have hper_polyad : ∀ Phat ∈ polyads P₁ cell a (m - 1),
      ∃ (cell_P : ℕ → Finset (Finset V)) (π_P : ℕ → Fin q_m),
        ((range L).biUnion cell_P = polyadSupportedCliques P₁ m Phat ∧
          ∀ c₁ < L, ∀ c₂ < L, c₁ ≠ c₂ → Disjoint (cell_P c₁) (cell_P c₂)) ∧
        (∀ c < L, IsPolyadRegular P₁ m δ_t (1 / (L : ℝ)) 1 (cell_P c) Phat) ∧
        (#(polyadSupportedCliques P₁ m Phat \
            (range L).biUnion fun c ↦ (cell_P c).filter fun e ↦ π_P c = χ_m e) : ℝ) ≤
          (#(polyadSupportedCliques P₁ m Phat \
              (GoodQ Phat).biUnion (polyadSupportedCliques P₁' m)) : ℝ) +
          ∑ Qhat ∈ GoodQ Phat,
            ((1 / 2 : ℝ) * (#(polyadSupportedCliques P₁' m Qhat) : ℝ) *
              (∑ b : Fin q_m,
                |colorDensity χ_m (polyadSupportedCliques P₁' m Qhat) b -
                  colorDensity χ_m (polyadSupportedCliques P₁ m Phat) b|) +
            ((q_m : ℝ) / (L : ℝ) + ε_h) * (#(polyadSupportedCliques P₁' m Qhat) : ℝ)) := by
    intro Phat hPhat
    set KP := polyadSupportedCliques P₁ m Phat
    by_cases hneP : KP.Nonempty
    · -- Nonempty coarse polyad: round `colorDensity χ_m KP`, adjust on each `Qhat ∈ GoodQ Phat`,
      -- and glue on `KP`.
      let pP : Fin q_m → ℝ := colorDensity χ_m KP
      obtain ⟨π_fin, hπ_round⟩ := exists_rounding_assignment hq_m hL pP
        (fun b ↦ colorDensity_nonneg χ_m KP b) (sum_colorDensity χ_m hneP)
      let rP : Fin q_m → ℝ := fun b ↦ (#(univ.filter fun c : Fin L ↦ π_fin c = b) : ℝ) / (L : ℝ)
      have hKP_ge : polyadDensityLB m T * N_ch ≤ (#KP : ℝ) :=
        card_polyadSupportedCliques_ge_choose hFam hT ha hreg_c hm2 le_rfl hn_2T hPhat hneP
      -- Adjusted regular coloring `φ_Q` on each `Qhat ∈ GoodQ Phat`.
      have hQ_adj : ∀ Qhat ∈ GoodQ Phat,
          ∃ φ : Finset V → Fin L,
            (∀ c : Fin L, IsPolyadRegular P₁' m δ_s (1 / (L : ℝ)) 1
              ((polyadSupportedCliques P₁' m Qhat).filter fun e ↦ φ e = c) Qhat) ∧
            (#((polyadSupportedCliques P₁' m Qhat).filter fun e ↦ π_fin (φ e) ≠ χ_m e) : ℝ) ≤
              ((1 / 2 : ℝ) * (∑ b : Fin q_m,
                |colorDensity χ_m (polyadSupportedCliques P₁' m Qhat) b - rP b|) + ε_h) *
                (#(polyadSupportedCliques P₁' m Qhat) : ℝ) := fun Qhat hQhat ↦ by
        rcases mem_filter.mp hQhat with ⟨hQm, hregQ, hneQg, _⟩
        have hneQ : (polyadSupportedCliques P₁' m Qhat).Nonempty := hneQg.mono inter_subset_left
        have hcardQ := polyad_hcard_of_large_n hFam' hT' ha' hreg_f hm2 le_rfl hεh0 hδs0
          hn_samp hQm hneQ
        obtain ⟨φ, hφ_reg, hφ_mis⟩ := exists_adjusted_regular_coloring hq_m hL χ_m π_fin
          hδf0 hεh0 hεh1 hδs0 hδs1 hregQ hcardQ
        rw [hmax_eq] at hφ_reg
        exact ⟨φ, hφ_reg, hφ_mis⟩
      let φQ (Qhat : Finset (Finset V)) : Finset V → Fin L :=
        if h : Qhat ∈ GoodQ Phat then (hQ_adj Qhat h).choose else fun _ ↦ ⟨0, hL⟩
      have hφQ_spec : ∀ Qhat (h : Qhat ∈ GoodQ Phat),
          (∀ c : Fin L, IsPolyadRegular P₁' m δ_s (1 / (L : ℝ)) 1
            ((polyadSupportedCliques P₁' m Qhat).filter fun e ↦ φQ Qhat e = c) Qhat) ∧
          (#((polyadSupportedCliques P₁' m Qhat).filter fun e ↦ π_fin (φQ Qhat e) ≠ χ_m e) : ℝ) ≤
            ((1 / 2 : ℝ) * (∑ b : Fin q_m,
              |colorDensity χ_m (polyadSupportedCliques P₁' m Qhat) b - rP b|) + ε_h) *
              (#(polyadSupportedCliques P₁' m Qhat) : ℝ) := fun Qhat h ↦ by
        simp only [φQ, h, dite_true]
        exact (hQ_adj Qhat h).choose_spec
      -- Glue `φ_P : Finset V → Fin L` across `GoodQ Phat`.
      let φ_P (e : Finset V) : Fin L :=
        if h : ∃ Qhat ∈ GoodQ Phat, e ∈ polyadSupportedCliques P₁' m Qhat
        then φQ h.choose e else ⟨0, hL⟩
      have hφ_P_agree : ∀ Qhat ∈ GoodQ Phat, ∀ e ∈ polyadSupportedCliques P₁' m Qhat,
          φ_P e = φQ Qhat e := fun Qhat hQhat e heQ ↦ by
        have hex : ∃ Q' ∈ GoodQ Phat, e ∈ polyadSupportedCliques P₁' m Q' := ⟨Qhat, hQhat, heQ⟩
        simp only [φ_P, hex, dite_true]
        have hQeq : hex.choose = Qhat := by
          by_contra hne
          exact Finset.disjoint_left.mp
            (hdisj_f hex.choose (hGoodQ_sub Phat hex.choose_spec.1) Qhat
              (hGoodQ_sub Phat hQhat) hne)
            hex.choose_spec.2 heQ
        rw [hQeq]
      let cell_P (c : ℕ) : Finset (Finset V) :=
        if h : c < L then KP.filter fun e ↦ φ_P e = ⟨c, h⟩ else ∅
      let π_P (c : ℕ) : Fin q_m :=
        if h : c < L then π_fin ⟨c, h⟩ else ⟨0, hq_m⟩
      refine ⟨cell_P, π_P, ⟨?_, ?_⟩, ?_, ?_⟩
      · ext e
        simp only [mem_biUnion, mem_range]
        constructor
        · rintro ⟨c, hc, he⟩
          simp only [cell_P, hc, dite_true, mem_filter] at he
          exact he.1
        · intro he
          refine ⟨(φ_P e).val, (φ_P e).isLt, ?_⟩
          simp only [cell_P, (φ_P e).isLt, dite_true, mem_filter]
          exact ⟨he, trivial⟩
      · intro c₁ hc₁ c₂ hc₂ hne
        refine Finset.disjoint_left.mpr fun e h₁ h₂ ↦ ?_
        simp only [cell_P, hc₁, hc₂, dite_true, mem_filter] at h₁ h₂
        exact hne (congrArg Fin.val (h₁.2.symm.trans h₂.2))
      · -- Gluing regularity for every `c < L`.
        intro c hc
        have hmiss_P : (#(KP \ (GoodQ Phat).biUnion (polyadSupportedCliques P₁' m)) : ℝ) ≤
            ε_bad * (#KP : ℝ) := by
          have h1 : (#(KP \ (GoodQ Phat).biUnion (polyadSupportedCliques P₁' m)) : ℝ) ≤
              (#(crossEdges P₁ m \ Ωg) : ℝ) +
                (#(irregularColoredCliques P₁' cell' a' m δ_f 1 χ_m) : ℝ) := by
            have hnat := (card_le_card (hGoodQ_miss_sub Phat hPhat)).trans (card_union_le _ _)
            exact_mod_cast hnat
          have h2 : (E_sub + δ_f) * N_ch = ε_bad * (polyadDensityLB m T * N_ch) := by
            dsimp only [ε_bad]; field_simp [hρpos.ne']
          have h3 : ε_bad * (polyadDensityLB m T * N_ch) ≤ ε_bad * (#KP : ℝ) :=
            mul_le_mul_of_nonneg_left hKP_ge hεbad0
          linarith only [h1, hbad_cross, hirreg', h2, h3]
        have hover_P : (∑ Qhat ∈ GoodQ Phat,
              (#(polyadSupportedCliques P₁' m Qhat \ KP) : ℝ)) ≤ ε_bad * (#KP : ℝ) := by
          have hdisj_sd : ((GoodQ Phat) : Set (Finset (Finset V))).PairwiseDisjoint
              fun Qhat ↦ polyadSupportedCliques P₁' m Qhat \ KP := fun Q₁ h₁ Q₂ h₂ hne ↦
            (hdisj_f Q₁ (hGoodQ_sub Phat h₁) Q₂ (hGoodQ_sub Phat h₂) hne).mono
              sdiff_subset sdiff_subset
          have hsum_le : (∑ Qhat ∈ GoodQ Phat,
              (#(polyadSupportedCliques P₁' m Qhat \ KP) : ℝ)) ≤
              (#(crossEdges P₁ m \ Ωg) : ℝ) := by
            rw [← Nat.cast_sum, ← card_biUnion hdisj_sd]
            exact_mod_cast card_le_card
              (biUnion_subset.mpr fun Qhat hQhat ↦ hGoodQ_over_sub Phat hPhat Qhat hQhat)
          have h2 : (E_sub + δ_f) * N_ch = ε_bad * (polyadDensityLB m T * N_ch) := by
            dsimp only [ε_bad]; field_simp [hρpos.ne']
          have h3 : ε_bad * (polyadDensityLB m T * N_ch) ≤ ε_bad * (#KP : ℝ) :=
            mul_le_mul_of_nonneg_left hKP_ge hεbad0
          have h4 : E_sub * N_ch ≤ (E_sub + δ_f) * N_ch :=
            mul_le_mul_of_nonneg_right (by linarith only [hδf0]) hNpos.le
          linarith only [hsum_le, hbad_cross, h4, h2, h3]
        exact isPolyadRegular_of_glue href hm2 hL hδs0.le hδt0 hglue_param hPhat
          (hGoodQ_sub Phat)
          (fun Q₁ h₁ Q₂ h₂ hne ↦ hdisj_f Q₁ (hGoodQ_sub Phat h₁) Q₂ (hGoodQ_sub Phat h₂) hne)
          (fun Qhat hQhat ↦
            (mem_filter.mp hQhat).2.2.1.mono
              (subset_inter inter_subset_left (mem_filter.mp hQhat).2.2.2))
          (fun Qhat ↦ (polyadSupportedCliques P₁' m Qhat).filter fun e ↦ φQ Qhat e = ⟨c, hc⟩)
          (fun Qhat hQhat ↦ (hφQ_spec Qhat hQhat).1 ⟨c, hc⟩)
          (fun Qhat hQhat e he ↦ by
            rcases mem_inter.mp he with ⟨heQ, heP⟩
            simp only [cell_P, KP, hc, dite_true, mem_filter, heP, heQ, true_and,
              hφ_P_agree Qhat hQhat e heQ])
          hmiss_P hover_P
      · -- Per-polyad mismatch count bound.
        have hsub_mis : KP \ ((range L).biUnion fun c ↦
              (cell_P c).filter fun e ↦ π_P c = χ_m e) ⊆
            (KP \ (GoodQ Phat).biUnion (polyadSupportedCliques P₁' m)) ∪
            (GoodQ Phat).biUnion fun Qhat ↦
              (polyadSupportedCliques P₁' m Qhat).filter fun e ↦
                π_fin (φQ Qhat e) ≠ χ_m e := by
          intro e he
          rcases mem_sdiff.mp he with ⟨heP, hnotG⟩
          by_cases heU : e ∈ (GoodQ Phat).biUnion (polyadSupportedCliques P₁' m)
          · rcases mem_biUnion.mp heU with ⟨Qhat, hQhat, heQ⟩
            refine mem_union_right _ (mem_biUnion.mpr ⟨Qhat, hQhat, mem_filter.mpr ⟨heQ, ?_⟩⟩)
            intro heq
            apply hnotG
            refine mem_biUnion.mpr ⟨(φ_P e).val, mem_range.mpr
                (φ_P e).isLt, mem_filter.mpr ⟨?_, ?_⟩⟩
            · simp only [cell_P, (φ_P e).isLt, dite_true, mem_filter]
              exact ⟨heP, trivial⟩
            · simp only [π_P, (φ_P e).isLt, dite_true]
              rw [hφ_P_agree Qhat hQhat e heQ]
              exact heq
          · exact mem_union_left _ (mem_sdiff.mpr ⟨heP, heU⟩)
        have hnat_mis : #(KP \ ((range L).biUnion fun c ↦
              (cell_P c).filter fun e ↦ π_P c = χ_m e)) ≤
            #(KP \ (GoodQ Phat).biUnion (polyadSupportedCliques P₁' m)) +
            ∑ Qhat ∈ GoodQ Phat,
              #((polyadSupportedCliques P₁' m Qhat).filter fun e ↦
                π_fin (φQ Qhat e) ≠ χ_m e) :=
          (card_le_card hsub_mis).trans ((card_union_le _ _).trans
            (Nat.add_le_add_left card_biUnion_le _))
        have hR_mis : (#(KP \ ((range L).biUnion fun c ↦
              (cell_P c).filter fun e ↦ π_P c = χ_m e)) : ℝ) ≤
            (#(KP \ (GoodQ Phat).biUnion (polyadSupportedCliques P₁' m)) : ℝ) +
            ∑ Qhat ∈ GoodQ Phat,
              (#((polyadSupportedCliques P₁' m Qhat).filter fun e ↦
                π_fin (φQ Qhat e) ≠ χ_m e) : ℝ) := by
          rw [← Nat.cast_sum, ← Nat.cast_add]; exact_mod_cast hnat_mis
        have hQ_term : ∀ Qhat ∈ GoodQ Phat,
            (#((polyadSupportedCliques P₁' m Qhat).filter fun e ↦
              π_fin (φQ Qhat e) ≠ χ_m e) : ℝ) ≤
              (1 / 2 : ℝ) * (#(polyadSupportedCliques P₁' m Qhat) : ℝ) *
                (∑ b : Fin q_m,
                  |colorDensity χ_m (polyadSupportedCliques P₁' m Qhat) b -
                    colorDensity χ_m KP b|) +
              ((q_m : ℝ) / (L : ℝ) + ε_h) * (#(polyadSupportedCliques P₁' m Qhat) : ℝ) := by
          intro Qhat hQhat
          have htri : (∑ b : Fin q_m,
                |colorDensity χ_m (polyadSupportedCliques P₁' m Qhat) b - rP b|) ≤
              (∑ b : Fin q_m,
                |colorDensity χ_m (polyadSupportedCliques P₁' m Qhat) b -
                  colorDensity χ_m KP b|) +
              2 * (q_m : ℝ) / (L : ℝ) := by
            have h1 : (∑ b : Fin q_m,
                  |colorDensity χ_m (polyadSupportedCliques P₁' m Qhat) b - rP b|) ≤
                (∑ b : Fin q_m,
                  |colorDensity χ_m (polyadSupportedCliques P₁' m Qhat) b -
                    colorDensity χ_m KP b|) +
                ∑ b : Fin q_m, |rP b - pP b| := by
              rw [← sum_add_distrib]
              refine sum_le_sum fun b _ ↦ ?_
              have hab := abs_sub_le (colorDensity χ_m (polyadSupportedCliques P₁' m Qhat) b)
                (colorDensity χ_m KP b) (rP b)
              rw [abs_sub_comm (rP b) (pP b)]
              exact hab
            linarith only [h1, hπ_round]
          have hspec := (hφQ_spec Qhat hQhat).2
          have h1 := mul_le_mul_of_nonneg_right
            (by linarith only [htri] :
              (1 / 2 : ℝ) * (∑ b : Fin q_m,
                |colorDensity χ_m (polyadSupportedCliques P₁' m Qhat) b - rP b|) + ε_h ≤
              (1 / 2 : ℝ) * ((∑ b : Fin q_m,
                |colorDensity χ_m (polyadSupportedCliques P₁' m Qhat) b -
                  colorDensity χ_m KP b|) + 2 * (q_m : ℝ) / (L : ℝ)) + ε_h)
            (Nat.cast_nonneg #(polyadSupportedCliques P₁' m Qhat))
          have h2 : ((1 / 2 : ℝ) * ((∑ b : Fin q_m,
                |colorDensity χ_m (polyadSupportedCliques P₁' m Qhat) b -
                  colorDensity χ_m KP b|) + 2 * (q_m : ℝ) / (L : ℝ)) + ε_h) *
              (#(polyadSupportedCliques P₁' m Qhat) : ℝ) =
              (1 / 2 : ℝ) * (#(polyadSupportedCliques P₁' m Qhat) : ℝ) *
                (∑ b : Fin q_m,
                  |colorDensity χ_m (polyadSupportedCliques P₁' m Qhat) b -
                    colorDensity χ_m KP b|) +
              ((q_m : ℝ) / (L : ℝ) + ε_h) * (#(polyadSupportedCliques P₁' m Qhat) : ℝ) := by ring
          linarith only [hspec, h1, h2]
        exact hR_mis.trans (add_le_add le_rfl (sum_le_sum hQ_term))
    · -- Empty coarse polyad: trivial cells `∅`, `GoodQ Phat = ∅`.
      have hKP_emp : KP = ∅ := not_nonempty_iff_eq_empty.mp hneP
      refine ⟨fun _ ↦ ∅, fun _ ↦ ⟨0, hq_m⟩,
        ⟨by rw [hKP_emp]; ext e; simp, fun _ _ _ _ _ ↦ disjoint_empty_left _⟩,
        fun _ _ ↦ isPolyadRegular_empty hKP_emp, ?_⟩
      simp only [hKP_emp, empty_sdiff, card_empty, Nat.cast_zero, zero_add]
      exact sum_nonneg fun Qhat _ ↦
        add_nonneg
          (mul_nonneg (by positivity) (sum_nonneg fun _ _ ↦ abs_nonneg _))
          (mul_nonneg (by positivity) (Nat.cast_nonneg _))
  -- Step 4: Assemble global `(cell_m, π_m)` and sum the mismatch bound via `weighted_l1`.
  let cell_m (Phat : Finset (Finset V)) (c : ℕ) : Finset (Finset V) :=
    if h : Phat ∈ polyads P₁ cell a (m - 1) then (hper_polyad Phat h).choose c else ∅
  let π_m (Phat : Finset (Finset V)) (c : ℕ) : Fin q_m :=
    if h : Phat ∈ polyads P₁ cell a (m - 1)
    then (hper_polyad Phat h).choose_spec.choose c else ⟨0, hq_m⟩
  have hspec_P : ∀ Phat (h : Phat ∈ polyads P₁ cell a (m - 1)),
      ((range L).biUnion (cell_m Phat) = polyadSupportedCliques P₁ m Phat ∧
        ∀ c₁ < L, ∀ c₂ < L, c₁ ≠ c₂ → Disjoint (cell_m Phat c₁) (cell_m Phat c₂)) ∧
      (∀ c < L, IsPolyadRegular P₁ m δ_t (1 / (L : ℝ)) 1 (cell_m Phat c) Phat) ∧
      (#(polyadSupportedCliques P₁ m Phat \
          (range L).biUnion fun c ↦ (cell_m Phat c).filter fun e ↦ π_m Phat c = χ_m e) : ℝ) ≤
        (#(polyadSupportedCliques P₁ m Phat \
            (GoodQ Phat).biUnion (polyadSupportedCliques P₁' m)) : ℝ) +
        ∑ Qhat ∈ GoodQ Phat,
          ((1 / 2 : ℝ) * (#(polyadSupportedCliques P₁' m Qhat) : ℝ) *
            (∑ b : Fin q_m,
              |colorDensity χ_m (polyadSupportedCliques P₁' m Qhat) b -
                colorDensity χ_m (polyadSupportedCliques P₁ m Phat) b|) +
          ((q_m : ℝ) / (L : ℝ) + ε_h) * (#(polyadSupportedCliques P₁' m Qhat) : ℝ)) :=
    fun Phat h ↦ by
      simp only [cell_m, π_m, h, dite_true]
      exact (hper_polyad Phat h).choose_spec.choose_spec
  refine ⟨cell_m, π_m, fun Phat h ↦ (hspec_P Phat h).1, fun Phat h ↦ (hspec_P Phat h).2.1, ?_⟩
  -- Global mismatch count bound.
  set GoodAll := (polyads P₁ cell a (m - 1)).biUnion fun Phat ↦
    (range L).biUnion fun c ↦ (cell_m Phat c).filter fun e ↦ π_m Phat c = χ_m e
  have hsub_all : Ω \ GoodAll ⊆
      (Ω \ crossEdges P₁ m) ∪
      (polyads P₁ cell a (m - 1)).biUnion fun Phat ↦
        polyadSupportedCliques P₁ m Phat \
          ((range L).biUnion fun c ↦ (cell_m Phat c).filter fun e ↦ π_m Phat c = χ_m e) := by
    intro e he
    rcases mem_sdiff.mp he with ⟨heΩ, hnotG⟩
    by_cases heC : e ∈ crossEdges P₁ m
    · rw [← hcov_c] at heC
      rcases mem_biUnion.mp heC with ⟨Phat, hPhat, heP⟩
      refine mem_union_right _ (mem_biUnion.mpr ⟨Phat, hPhat, mem_sdiff.mpr ⟨heP, fun h ↦ ?_⟩⟩)
      exact hnotG (mem_biUnion.mpr ⟨Phat, hPhat, h⟩)
    · exact mem_union_left _ (mem_sdiff.mpr ⟨heΩ, heC⟩)
  have hcard_all : (#(Ω \ GoodAll) : ℝ) ≤
      (#(Ω \ crossEdges P₁ m) : ℝ) +
      ∑ Phat ∈ polyads P₁ cell a (m - 1),
        (#(polyadSupportedCliques P₁ m Phat \
            ((range L).biUnion fun c ↦
              (cell_m Phat c).filter fun e ↦ π_m Phat c = χ_m e)) : ℝ) := by
    have hnat : #(Ω \ GoodAll) ≤ #(Ω \ crossEdges P₁ m) +
        ∑ Phat ∈ polyads P₁ cell a (m - 1),
          #(polyadSupportedCliques P₁ m Phat \
            ((range L).biUnion fun c ↦ (cell_m Phat c).filter fun e ↦ π_m Phat c = χ_m e)) :=
      (card_le_card hsub_all).trans ((card_union_le _ _).trans
        (Nat.add_le_add_left card_biUnion_le _))
    rw [← Nat.cast_sum, ← Nat.cast_add]; exact_mod_cast hnat
  -- Bound the sum of uncovered terms across all `Phat`.
  have hsum_miss : (∑ Phat ∈ polyads P₁ cell a (m - 1),
        (#(polyadSupportedCliques P₁ m Phat \
            (GoodQ Phat).biUnion (polyadSupportedCliques P₁' m)) : ℝ)) ≤
      (E_sub + δ_f) * N_ch := by
    have hdisj_m : ((polyads P₁ cell a (m - 1)) : Set (Finset (Finset V))).PairwiseDisjoint
        fun Phat ↦ polyadSupportedCliques P₁ m Phat \
          (GoodQ Phat).biUnion (polyadSupportedCliques P₁' m) :=
      fun P₁h h₁ P₂h h₂ hne ↦ (hdisj_c P₁h h₁ P₂h h₂ hne).mono sdiff_subset sdiff_subset
    have hle : (∑ Phat ∈ polyads P₁ cell a (m - 1),
        (#(polyadSupportedCliques P₁ m Phat \
            (GoodQ Phat).biUnion (polyadSupportedCliques P₁' m)) : ℝ)) ≤
        (#(crossEdges P₁ m \ Ωg) : ℝ) +
          (#(irregularColoredCliques P₁' cell' a' m δ_f 1 χ_m) : ℝ) := by
      rw [← Nat.cast_sum, ← card_biUnion hdisj_m]
      have hnat := (card_le_card (biUnion_subset.mpr hGoodQ_miss_sub)).trans (card_union_le _ _)
      exact_mod_cast hnat
    linarith
  -- Bound the total size of all fine polyads in `GoodQ Phat` across all `Phat`.
  have hsum_Qsize : (∑ Phat ∈ polyads P₁ cell a (m - 1),
        ∑ Qhat ∈ GoodQ Phat, (#(polyadSupportedCliques P₁' m Qhat) : ℝ)) ≤ N_ch := by
    rw [← sum_biUnion hGoodQ_disj_polyads, ← Nat.cast_sum, ← card_biUnion]
    · have hsub_Ω : ((polyads P₁ cell a (m - 1)).biUnion GoodQ).biUnion
          (polyadSupportedCliques P₁' m) ⊆ Ω := by
        refine biUnion_subset.mpr fun Qhat hQhat e he ↦ ?_
        exact (mem_crossEdges.mp (mem_polyadSupportedCliques.mp he).2).1
      rw [← hΩcard]; exact_mod_cast card_le_card hsub_Ω
    · intro Q₁ h₁ Q₂ h₂ hne
      rcases mem_biUnion.mp h₁ with ⟨P₁h, _, hQ₁⟩
      rcases mem_biUnion.mp h₂ with ⟨P₂h, _, hQ₂⟩
      exact hdisj_f Q₁ (hGoodQ_sub P₁h hQ₁) Q₂ (hGoodQ_sub P₂h hQ₂) hne
  -- Bound the weighted `L¹` term via `weighted_l1_of_partial_refines`.
  obtain ⟨W, hW0, hW2, hWL1⟩ :=
    weighted_l1_of_partial_refines χ_m hPdisj hP'disj hPsub hP'sub hcov2 href_blk
  let S (B : Finset (Finset V)) : Finset (Finset (Finset V)) :=
    P'_blk.filter fun C ↦ (C ∩ Ωg).Nonempty ∧ C ∩ Ωg ⊆ B
  have hL1_inj : (∑ Phat ∈ polyads P₁ cell a (m - 1), ∑ Qhat ∈ GoodQ Phat,
        (#(polyadSupportedCliques P₁' m Qhat) : ℝ) *
          ∑ b : Fin q_m,
            |colorDensity χ_m (polyadSupportedCliques P₁' m Qhat) b -
              colorDensity χ_m (polyadSupportedCliques P₁ m Phat) b|) ≤
      ∑ B ∈ P_blk, ∑ C ∈ S B, (#C : ℝ) *
        ∑ b : Fin q_m, |colorDensity χ_m C b - colorDensity χ_m B b| := by
    let P_ne := (polyads P₁ cell a (m - 1)).filter fun Phat ↦
      (polyadSupportedCliques P₁ m Phat).Nonempty
    have houter_eq : (∑ Phat ∈ polyads P₁ cell a (m - 1), ∑ Qhat ∈ GoodQ Phat,
          (#(polyadSupportedCliques P₁' m Qhat) : ℝ) *
            ∑ b : Fin q_m,
              |colorDensity χ_m (polyadSupportedCliques P₁' m Qhat) b -
                colorDensity χ_m (polyadSupportedCliques P₁ m Phat) b|) =
        ∑ Phat ∈ P_ne, ∑ Qhat ∈ GoodQ Phat,
          (#(polyadSupportedCliques P₁' m Qhat) : ℝ) *
            ∑ b : Fin q_m,
              |colorDensity χ_m (polyadSupportedCliques P₁' m Qhat) b -
                colorDensity χ_m (polyadSupportedCliques P₁ m Phat) b| := by
      refine (sum_subset (filter_subset _ _) fun Phat hPhat hnot ↦ ?_).symm
      have hemp : GoodQ Phat = ∅ := eq_empty_iff_forall_notMem.mpr fun Qhat hQhat ↦ by
        rcases mem_filter.mp hQhat with ⟨_, _, hneQg, hsubP⟩
        exact hnot (mem_filter.mpr ⟨hPhat, hneQg.mono hsubP⟩)
      rw [hemp, sum_empty]
    rw [houter_eq]
    have hinner : ∀ Phat ∈ P_ne,
        (∑ Qhat ∈ GoodQ Phat, (#(polyadSupportedCliques P₁' m Qhat) : ℝ) *
            ∑ b : Fin q_m,
              |colorDensity χ_m (polyadSupportedCliques P₁' m Qhat) b -
                colorDensity χ_m (polyadSupportedCliques P₁ m Phat) b|) ≤
        ∑ C ∈ S (polyadSupportedCliques P₁ m Phat), (#C : ℝ) *
          ∑ b : Fin q_m,
            |colorDensity χ_m C b -
              colorDensity χ_m (polyadSupportedCliques P₁ m Phat) b| := fun Phat _ ↦ by
      have hinjQ :
          Set.InjOn (polyadSupportedCliques P₁' m) (GoodQ Phat : Set (Finset (Finset V))) :=
        fun Q₁ h₁ Q₂ h₂ hEq ↦ by
          by_contra hne
          obtain ⟨e, he⟩ := (mem_filter.mp h₁).2.2.1.mono inter_subset_left
          exact Finset.disjoint_left.mp
            (hdisj_f Q₁ (hGoodQ_sub Phat h₁) Q₂ (hGoodQ_sub Phat h₂) hne) he (hEq ▸ he)
      have himg_sub : (GoodQ Phat).image (polyadSupportedCliques P₁' m) ⊆
          S (polyadSupportedCliques P₁ m Phat) := by
        intro C hC
        rcases mem_image.mp hC with ⟨Qhat, hQhat, rfl⟩
        rcases mem_filter.mp hQhat with ⟨hQm, _, hneQg, hsubP⟩
        exact mem_filter.mpr ⟨mem_polyadBlocks.mpr ⟨Qhat, hQm, rfl⟩, hneQg, hsubP⟩
      have hsum_eq := sum_image (s := GoodQ Phat) (g := polyadSupportedCliques P₁' m)
        (f := fun C ↦ (#C : ℝ) * ∑ b : Fin q_m,
          |colorDensity χ_m C b - colorDensity χ_m (polyadSupportedCliques P₁ m Phat) b|) hinjQ
      rw [← hsum_eq]
      exact sum_le_sum_of_subset_of_nonneg himg_sub fun _ _ _ ↦
        mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun _ _ ↦ abs_nonneg _)
    have hinjP : Set.InjOn (polyadSupportedCliques P₁ m) (P_ne : Set (Finset (Finset V))) :=
      fun P₁h h₁ P₂h h₂ hEq ↦ by
        by_contra hne
        obtain ⟨e, he⟩ := (mem_filter.mp h₁).2
        exact Finset.disjoint_left.mp
          (hdisj_c P₁h (mem_filter.mp h₁).1 P₂h (mem_filter.mp h₂).1 hne) he (hEq ▸ he)
    have hPimg_sub : P_ne.image (polyadSupportedCliques P₁ m) ⊆ P_blk := by
      intro B hB
      rcases mem_image.mp hB with ⟨Phat, hPhat, rfl⟩
      exact mem_polyadBlocks.mpr ⟨Phat, (mem_filter.mp hPhat).1, rfl⟩
    calc (∑ Phat ∈ P_ne, ∑ Qhat ∈ GoodQ Phat,
            (#(polyadSupportedCliques P₁' m Qhat) : ℝ) *
              ∑ b : Fin q_m,
                |colorDensity χ_m (polyadSupportedCliques P₁' m Qhat) b -
                  colorDensity χ_m (polyadSupportedCliques P₁ m Phat) b|)
        ≤ ∑ Phat ∈ P_ne, ∑ C ∈ S (polyadSupportedCliques P₁ m Phat), (#C : ℝ) *
            ∑ b : Fin q_m,
              |colorDensity χ_m C b -
                colorDensity χ_m (polyadSupportedCliques P₁ m Phat) b| :=
          sum_le_sum hinner
      _ = ∑ B ∈ P_ne.image (polyadSupportedCliques P₁ m), ∑ C ∈ S B, (#C : ℝ) *
            ∑ b : Fin q_m, |colorDensity χ_m C b - colorDensity χ_m B b| :=
          (sum_image (s := P_ne) (g := polyadSupportedCliques P₁ m)
            (f := fun B ↦ ∑ C ∈ S B, (#C : ℝ) *
              ∑ b : Fin q_m, |colorDensity χ_m C b - colorDensity χ_m B b|) hinjP).symm
      _ ≤ ∑ B ∈ P_blk, ∑ C ∈ S B, (#C : ℝ) *
            ∑ b : Fin q_m, |colorDensity χ_m C b - colorDensity χ_m B b| :=
          sum_le_sum_of_subset_of_nonneg hPimg_sub fun _ _ _ ↦
            sum_nonneg fun _ _ ↦
              mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun _ _ ↦ abs_nonneg _)
  -- Bound `W ≤ (η_m / 4) * N_ch`.
  have hraw_diff : rawEnergy χ_m P'_blk - rawEnergy χ_m P_blk ≤ γ * N_ch := by
    rw [colorEnergy_def, colorEnergy_def, hΩcard, ← sub_div, div_le_iff₀ hNpos] at hE
    exact hE
  have hW_le : W ≤ (η_m / 4) * N_ch := by
    have hsq_le : W ^ 2 ≤ ((η_m / 4) * N_ch) ^ 2 := by
      calc W ^ 2
          ≤ (q_m : ℝ) * (#Ω : ℝ) *
              (rawEnergy χ_m P'_blk - rawEnergy χ_m P_blk + 2 * (#(Ω \ Ωg) : ℝ)) := hW2
        _ ≤ (q_m : ℝ) * N_ch * (γ * N_ch + 2 * ((ε_nc + E_sub) * N_ch)) := by
            rw [hΩcard]
            exact mul_le_mul_of_nonneg_left (by linarith only [hraw_diff, hbad_Ω]) (by positivity)
        _ = ((q_m : ℝ) * (γ + 2 * (ε_nc + E_sub))) * N_ch ^ 2 := by ring
        _ ≤ (η_m / 4) ^ 2 * N_ch ^ 2 := mul_le_mul_of_nonneg_right hL1_sq (sq_nonneg _)
        _ = ((η_m / 4) * N_ch) ^ 2 := by ring
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq_le
  -- Combine all bounds cleanly.
  have hsum_all_P : (∑ Phat ∈ polyads P₁ cell a (m - 1),
        (#(polyadSupportedCliques P₁ m Phat \
            ((range L).biUnion fun c ↦ (cell_m Phat c).filter fun e ↦ π_m Phat c = χ_m e)) : ℝ)) ≤
      (E_sub + δ_f) * N_ch +
      (1 / 2 : ℝ) * (8 * (#(Ω \ Ωg) : ℝ) + W) +
      ((q_m : ℝ) / (L : ℝ) + ε_h) * N_ch := by
    calc (∑ Phat ∈ polyads P₁ cell a (m - 1),
            (#(polyadSupportedCliques P₁ m Phat \
                ((range L).biUnion fun c ↦
                  (cell_m Phat c).filter fun e ↦ π_m Phat c = χ_m e)) : ℝ))
        ≤ ∑ Phat ∈ polyads P₁ cell a (m - 1),
            ((#(polyadSupportedCliques P₁ m Phat \
                (GoodQ Phat).biUnion (polyadSupportedCliques P₁' m)) : ℝ) +
              ∑ Qhat ∈ GoodQ Phat,
                ((1 / 2 : ℝ) * (#(polyadSupportedCliques P₁' m Qhat) : ℝ) *
                  (∑ b : Fin q_m,
                    |colorDensity χ_m (polyadSupportedCliques P₁' m Qhat) b -
                      colorDensity χ_m (polyadSupportedCliques P₁ m Phat) b|) +
                ((q_m : ℝ) / (L : ℝ) + ε_h) * (#(polyadSupportedCliques P₁' m Qhat) : ℝ))) :=
          sum_le_sum fun Phat hPhat ↦ (hspec_P Phat hPhat).2.2
      _ = (∑ Phat ∈ polyads P₁ cell a (m - 1),
            (#(polyadSupportedCliques P₁ m Phat \
                (GoodQ Phat).biUnion (polyadSupportedCliques P₁' m)) : ℝ)) +
          (1 / 2 : ℝ) * (∑ Phat ∈ polyads P₁ cell a (m - 1), ∑ Qhat ∈ GoodQ Phat,
            (#(polyadSupportedCliques P₁' m Qhat) : ℝ) *
              ∑ b : Fin q_m,
                |colorDensity χ_m (polyadSupportedCliques P₁' m Qhat) b -
                  colorDensity χ_m (polyadSupportedCliques P₁ m Phat) b|) +
          ((q_m : ℝ) / (L : ℝ) + ε_h) * (∑ Phat ∈ polyads P₁ cell a (m - 1),
            ∑ Qhat ∈ GoodQ Phat, (#(polyadSupportedCliques P₁' m Qhat) : ℝ)) := by
          simp_rw [sum_add_distrib, mul_assoc, ← mul_sum]; ring
      _ ≤ (E_sub + δ_f) * N_ch +
          (1 / 2 : ℝ) * (8 * (#(Ω \ Ωg) : ℝ) + W) +
          ((q_m : ℝ) / (L : ℝ) + ε_h) * N_ch := by
          have h12 : (1 / 2 : ℝ) * (∑ Phat ∈ polyads P₁ cell a (m - 1), ∑ Qhat ∈ GoodQ Phat,
                (#(polyadSupportedCliques P₁' m Qhat) : ℝ) *
                  ∑ b : Fin q_m,
                    |colorDensity χ_m (polyadSupportedCliques P₁' m Qhat) b -
                      colorDensity χ_m (polyadSupportedCliques P₁ m Phat) b|) ≤
              (1 / 2 : ℝ) * (8 * (#(Ω \ Ωg) : ℝ) + W) :=
            mul_le_mul_of_nonneg_left (hL1_inj.trans hWL1) (by norm_num)
          have h13 : ((q_m : ℝ) / (L : ℝ) + ε_h) * (∑ Phat ∈ polyads P₁ cell a (m - 1),
                ∑ Qhat ∈ GoodQ Phat, (#(polyadSupportedCliques P₁' m Qhat) : ℝ)) ≤
              ((q_m : ℝ) / (L : ℝ) + ε_h) * N_ch :=
            mul_le_mul_of_nonneg_left hsum_Qsize (by positivity)
          linarith only [hsum_miss, h12, h13]
  have hεh_η : ε_h ≤ η_m / 16 := min_le_right _ _
  have htot : (ε_nc + (E_sub + δ_f) + 4 * (ε_nc + E_sub) + η_m / 8 +
      ((q_m : ℝ) / (L : ℝ) + ε_h)) * N_ch ≤ η_m * N_ch :=
    mul_le_mul_of_nonneg_right
      (by linarith only [hηm, hεnc_η, hEsub_η, hδf_η, hL_bd, hεh_η]) hNpos.le
  linarith only [hcard_all, hnc, hsum_all_P, hbad_Ω, hW_le, htot]

end RegularCellsFromFine

/-! ### AFKS Tower Lower-Level Regularization -/

section LowerLevelTower

/-- Specification of one `V`-independent step of the AFKS lower-level tower. -/
private def TowerStepProp.{u} (m L : ℕ) (q : ℕ → ℕ) (η : ℕ → ℝ)
    (δF δF_lower : ℕ → (ℕ → ℕ) → ℝ)
    (T_prev T_next N_next : ℕ) (δ_t δ_f η_sub : ℝ) : Prop :=
  T_prev ≤ T_next ∧
  m ≤ N_next ∧
  2 * T_next ≤ N_next ∧
  0 < δ_t ∧ δ_t ≤ 1 ∧ 0 < δ_f ∧ 0 < η_sub ∧
  (q m : ℝ) * δ_f ≤ δ_t ^ 2 / 6 ∧
  δ_f ≤ η m / 8 ∧
  ((∑ s ∈ Icc 2 (m - 1), η_sub * (m.choose s : ℝ)) + δ_f) /
    polyadDensityLB m T_prev ≤ δ_t ^ 2 / 3 ∧
  (∑ s ∈ Icc 2 (m - 1), η_sub * (m.choose s : ℝ)) ≤ η m / 40 ∧
  (∑ s ∈ Icc 2 (m - 1), η_sub * (m.choose s : ℝ)) ≤ (η m / 4) ^ 2 / (6 * (q m : ℝ)) ∧
  polyadSamplingN m T_next L (min (δ_t ^ 2 / 6) (η m / 16)) (δ_t ^ 2 / 3) ≤ N_next ∧
  (∀ a : ℕ → ℕ, IsCanonVec m T_prev a → δ_t ≤ δF m (Function.update a m L)) ∧
  ∀ (V : Type u) [Fintype V] [DecidableEq V]
    (P_seed : Finpartition (univ : Finset V)),
    P_seed.IsEquipartition → 1 ≤ #P_seed.parts → #P_seed.parts ≤ T_prev →
    N_next ≤ Fintype.card V →
    ∀ (χ_pack : ∀ j : ℕ, Finset V → Fin (q j * towerMult m T_prev j)),
      ∃ (a : ℕ → ℕ) (P₁ : Finpartition (univ : Finset V))
        (cell : ℕ → Finset (Finset V) → ℕ → Finset (Finset V))
        (π₁ : Finset V → Fin (q 1 * towerMult m T_prev 1))
        (π : ∀ j : ℕ, Finset (Finset V) → ℕ → Fin (q j * towerMult m T_prev j)),
        IsPolyadicPartitionFamily m a P₁ cell ∧
        IsCanonVec m T_next a ∧
        #P_seed.parts ≤ a 1 ∧
        P₁ ≤ P_seed ∧
        (∀ j ∈ Icc 2 (m - 1), ∀ Phat ∈ polyads P₁ cell a (j - 1), ∀ c < a j,
          IsPolyadRegular P₁ j (δF_lower j a) (1 / (a j : ℝ)) 1 (cell j Phat c) Phat) ∧
        (#(badVerts P₁ π₁ (χ_pack 1)) : ℝ) ≤ η 1 * (Fintype.card V : ℝ) ∧
        (∀ j ∈ Icc 2 (m - 1),
          (#((univ : Finset V).powersetCard j \
              goodLevelEdges P₁ cell a j (χ_pack j) (π j)) : ℝ) ≤
            min (η j) η_sub * ((Fintype.card V).choose j : ℝ)) ∧
        (#(irregularColoredCliques P₁ cell a m δ_f 1 (χ_pack m)) : ℝ) ≤
          δ_f * ((Fintype.card V).choose m : ℝ)

private lemma exists_towerStep.{u} {m L : ℕ} (hm2 : 2 ≤ m) (hL : 1 ≤ L)
    (H_rec : PolyadicColoredRegularity.{u} m)
    (q : ℕ → ℕ) (hq : ∀ j, 1 ≤ q j)
    (η : ℕ → ℝ) (hη : ∀ j ∈ Icc 1 m, 0 < η j)
    (δF δF_lower : ℕ → (ℕ → ℕ) → ℝ)
    (hδF_top : ∀ a : ℕ → ℕ, (∀ i ∈ Icc 1 m, 1 ≤ a i) → 0 < δF m a ∧ δF m a ≤ 1)
    (hδF_lo : ∀ j ∈ Icc 2 (m - 1), ∀ a : ℕ → ℕ, (∀ i ∈ Icc 1 (m - 1), 1 ≤ a i) →
      0 < δF_lower j a ∧ δF_lower j a ≤ 1)
    {T_prev : ℕ} (hT : 1 ≤ T_prev) :
    ∃ T_next N_next : ℕ, ∃ δ_t δ_f η_sub : ℝ,
      TowerStepProp.{u} m L q η δF δF_lower T_prev T_next N_next δ_t δ_f η_sub := by
  have hqm_pos : (0 : ℝ) < (q m : ℝ) := Nat.cast_pos.mpr (hq m)
  have hηm_pos : 0 < η m := hη m (mem_Icc.mpr ⟨by omega, le_rfl⟩)
  obtain ⟨δ_t, hδt0, hδt1, hδt_le⟩ :=
    exists_min_canonVec (k := m) hT (fun a ↦ δF m (Function.update a m L)) fun a ha ↦
      (hδF_top (Function.update a m L) fun i hi ↦ by
        by_cases him : i = m
        · subst him; rw [Function.update_self]; exact hL
        · rw [Function.update_of_ne him]
          exact ha i (mem_Icc.mpr ⟨(mem_Icc.mp hi).1, by have := (mem_Icc.mp hi).2; omega⟩)).1
  set ρ := polyadDensityLB m T_prev
  have hρ0 : 0 < ρ := polyadDensityLB_pos hT
  set δ_f : ℝ := min (min (δ_t ^ 2 / (6 * (q m : ℝ))) (η m / 8)) (δ_t ^ 2 * ρ / 6)
  set E_cap : ℝ :=
    min (min (η m / 40) ((η m / 4) ^ 2 / (6 * (q m : ℝ)))) (δ_t ^ 2 * ρ / 6)
  set η_sub : ℝ := E_cap / (2 : ℝ) ^ m
  have hδf0 : 0 < δ_f := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  have hEcap0 : 0 < E_cap := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  have hηsub0 : 0 < η_sub := div_pos hEcap0 (by positivity)
  have hsum_ch : (∑ s ∈ Icc 2 (m - 1), (m.choose s : ℝ)) ≤ (2 : ℝ) ^ m := by
    have hnat : (∑ s ∈ Icc 2 (m - 1), m.choose s) ≤ 2 ^ m := by
      rw [← Nat.sum_range_choose m]
      exact sum_le_sum_of_subset fun s hs ↦ mem_range.mpr (by have := (mem_Icc.mp hs).2; omega)
    rw [← Nat.cast_sum]; exact_mod_cast hnat
  have hEsub_le : (∑ s ∈ Icc 2 (m - 1), η_sub * (m.choose s : ℝ)) ≤ E_cap := by
    rw [← mul_sum]
    calc η_sub * (∑ s ∈ Icc 2 (m - 1), (m.choose s : ℝ))
        ≤ η_sub * (2 : ℝ) ^ m := mul_le_mul_of_nonneg_left hsum_ch hηsub0.le
      _ = E_cap := div_mul_cancel₀ E_cap (by positivity)
  have hqm_δf : (q m : ℝ) * δ_f ≤ δ_t ^ 2 / 6 := by
    have h1 : δ_f ≤ δ_t ^ 2 / (6 * (q m : ℝ)) :=
      (min_le_left _ _).trans (min_le_left _ _)
    have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < 6 * (q m : ℝ))).mp h1
    linarith
  have hδf_η : δ_f ≤ η m / 8 := (min_le_left _ _).trans (min_le_right _ _)
  have hbad_div : ((∑ s ∈ Icc 2 (m - 1), η_sub * (m.choose s : ℝ)) + δ_f) / ρ ≤ δ_t ^ 2 / 3 := by
    rw [div_le_iff₀ hρ0]
    have h1 : E_cap ≤ δ_t ^ 2 * ρ / 6 := min_le_right _ _
    have h2 : δ_f ≤ δ_t ^ 2 * ρ / 6 := min_le_right _ _
    linarith
  have hEsub_η : (∑ s ∈ Icc 2 (m - 1), η_sub * (m.choose s : ℝ)) ≤ η m / 40 :=
    hEsub_le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hEsub_sq : (∑ s ∈ Icc 2 (m - 1), η_sub * (m.choose s : ℝ)) ≤
      (η m / 4) ^ 2 / (6 * (q m : ℝ)) :=
    hEsub_le.trans ((min_le_left _ _).trans (min_le_right _ _))
  let q_pack (j : ℕ) : ℕ := q j * towerMult m T_prev j
  let η_pack (j : ℕ) : ℝ := if j = 1 then η 1 else min (η j) η_sub
  have hq_pack : ∀ j, 1 ≤ q_pack j := fun j ↦ Nat.mul_pos (hq j) (towerMult_pos m T_prev j)
  have hη_pack : ∀ j ∈ Icc 1 (m - 1), 0 < η_pack j := fun j hj ↦ by
    dsimp only [η_pack]
    have hjm : j ∈ Icc 1 m := mem_Icc.mpr ⟨(mem_Icc.mp hj).1, by have := (mem_Icc.mp hj).2; omega⟩
    split_ifs
    · exact hη 1 (mem_Icc.mpr ⟨le_rfl, by omega⟩)
    · exact lt_min (hη j hjm) hηsub0
  obtain ⟨T_next, N_rec, hT_le, hm_le, hrec⟩ :=
    applyRecSup.{u} H_rec hT q_pack hq_pack hδf0 η_pack hη_pack δF_lower hδF_lo
      (fun _ ↦ 1) (fun _ _ ↦ le_rfl)
  let N_next : ℕ := max (max N_rec (2 * T_next))
    (polyadSamplingN m T_next L (min (δ_t ^ 2 / 6) (η m / 16)) (δ_t ^ 2 / 3))
  refine ⟨T_next, N_next, δ_t, δ_f, η_sub, hT_le,
    hm_le.trans ((le_max_left _ _).trans (le_max_left _ _)),
    (le_max_right _ _).trans (le_max_left _ _),
    hδt0, hδt1, hδf0, hηsub0, hqm_δf, hδf_η, hbad_div, hEsub_η, hEsub_sq,
    le_max_right _ _, hδt_le, ?_⟩
  intro V _ _ P_seed hEq ht1 htMax hn χ_pack
  have hn_rec : N_rec ≤ Fintype.card V :=
    ((le_max_left _ _).trans (le_max_left _ _)).trans hn
  obtain ⟨a, P₁, cell, π₁, π, hFam, ha, ha1, href, hreg, hbv, hgood, hirreg⟩ :=
    hrec V P_seed hEq ht1 htMax hn_rec χ_pack
  refine ⟨a, P₁, cell, π₁, π, hFam, ha, ha1, href, hreg, ?_, ?_, hirreg⟩
  · simpa [η_pack] using hbv
  · intro j hj
    have hj1 : j ≠ 1 := by have := (mem_Icc.mp hj).1; omega
    simpa [η_pack, hj1] using hgood j hj

/-- Bundled `m`-arity polyadic partition family carried along the finite AFKS tower. -/
private structure LevelFamily (V : Type*) [Fintype V] [DecidableEq V] (q : ℕ → ℕ) where
  a : ℕ → ℕ
  P₁ : Finpartition (univ : Finset V)
  cell : ℕ → Finset (Finset V) → ℕ → Finset (Finset V)
  π₁ : Finset V → Fin (q 1)
  π : ∀ j : ℕ, Finset (Finset V) → ℕ → Fin (q j)

/-- AFKS Lower-Level Regularization Theorem: given `PolyadicColoredRegularity.{u} (k - 1)` for
`k ≥ 3`, builds a `k`-arity polyadic partition family refining `P_seed` whose cells at EVERY level
`j ∈ Icc 2 (k - 1)` are `(δF j a, 1 / a j, 1)`-regular and agree with `χ j` up to error `η j`. -/
theorem regularize_lower_level.{u} {k : ℕ} (hk : 3 ≤ k)
    (H_rec : PolyadicColoredRegularity.{u} (k - 1))
    {t_seed : ℕ} (ht_seed : 1 ≤ t_seed)
    (q : ℕ → ℕ) (hq : ∀ j, 1 ≤ q j)
    (η : ℕ → ℝ) (hη : ∀ j ∈ Icc 1 (k - 1), 0 < η j)
    (δF : ℕ → (ℕ → ℕ) → ℝ)
    (hδF : ∀ j ∈ Icc 2 (k - 1), ∀ a : ℕ → ℕ, (∀ i ∈ Icc 1 (k - 1), 1 ≤ a i) →
      0 < δF j a ∧ δF j a ≤ 1) :
    ∃ T₀ N₀ : ℕ, t_seed ≤ T₀ ∧ k ≤ N₀ ∧
      ∀ (V : Type u) [Fintype V] [DecidableEq V]
        (P_seed : Finpartition (univ : Finset V)),
        P_seed.IsEquipartition → #P_seed.parts = t_seed → N₀ ≤ Fintype.card V →
        ∀ (χ : ∀ j : ℕ, Finset V → Fin (q j)),
          ∃ (a : ℕ → ℕ) (P₁ : Finpartition (univ : Finset V))
            (cell : ℕ → Finset (Finset V) → ℕ → Finset (Finset V))
            (π₁ : Finset V → Fin (q 1))
            (π : ∀ j : ℕ, Finset (Finset V) → ℕ → Fin (q j)),
            IsPolyadicPartitionFamily k a P₁ cell ∧
            IsCanonVec k T₀ a ∧
            t_seed ≤ a 1 ∧
            P₁ ≤ P_seed ∧
            (∀ j ∈ Icc 2 (k - 1), ∀ Phat ∈ polyads P₁ cell a (j - 1), ∀ c < a j,
              IsPolyadRegular P₁ j (δF j a) (1 / (a j : ℝ)) 1 (cell j Phat c) Phat) ∧
            (#(badVerts P₁ π₁ (χ 1)) : ℝ) ≤ η 1 * (Fintype.card V : ℝ) ∧
            (∀ j ∈ Icc 2 (k - 1),
              (#((univ : Finset V).powersetCard j \
                  goodLevelEdges P₁ cell a j (χ j) (π j)) : ℝ) ≤
                η j * ((Fintype.card V).choose j : ℝ)) := by
  classical
  set m : ℕ := k - 1
  have hm2 : 2 ≤ m := by omega
  have hqm_pos : (0 : ℝ) < (q m : ℝ) := Nat.cast_pos.mpr (hq m)
  have hηm_pos : 0 < η m := hη m (mem_Icc.mpr ⟨by omega, le_rfl⟩)
  -- Fix top-level cell count `L`, energy tolerance `γ`, tower height `S_max`, and pre-refinement
  -- multiplier `M₀` before starting the tower.
  let L : ℕ := Nat.ceil (8 * (q m : ℝ) / η m) + 1
  have hL : 1 ≤ L := Nat.succ_pos _
  have hL_bd : (q m : ℝ) / (L : ℝ) ≤ η m / 8 := by
    have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
    have hLge : 8 * (q m : ℝ) / η m ≤ (L : ℝ) := by
      have h1 : 8 * (q m : ℝ) / η m ≤ (Nat.ceil (8 * (q m : ℝ) / η m) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (8 * (q m : ℝ) / η m) : ℝ) ≤ (L : ℝ) := by
        dsimp only [L]; push_cast; linarith
      linarith
    rw [div_le_iff₀ hLpos]
    have hmul := (div_le_iff₀ hηm_pos).mp hLge
    linarith
  let γ : ℝ := (η m / 4) ^ 2 / (3 * (q m : ℝ))
  have hγ : 0 < γ := by positivity
  let S_max : ℕ := Nat.floor (1 / γ) + 1
  have hS_gt : 1 / γ < (S_max : ℝ) := by
    have := Nat.lt_floor_add_one (1 / γ)
    exact_mod_cast this
  let ε_nc : ℝ := min (η m / 40) ((η m / 4) ^ 2 / (6 * (q m : ℝ)))
  have hεnc0 : 0 < ε_nc := lt_min (by positivity) (by positivity)
  let M₀ : ℕ := Nat.ceil ((2 : ℝ) ^ m * (m.factorial : ℝ) / ε_nc) + 1
  have hM₀ : 1 ≤ M₀ := Nat.succ_pos _
  let t_pre : ℕ := t_seed * M₀
  have ht_pre : 1 ≤ t_pre := Nat.mul_pos ht_seed hM₀
  have hnc_ratio : (2 : ℝ) ^ m * (m.factorial : ℝ) / (t_pre : ℝ) ≤ ε_nc := by
    have hMge : (2 : ℝ) ^ m * (m.factorial : ℝ) / ε_nc ≤ (M₀ : ℝ) := by
      have h1 := Nat.le_ceil ((2 : ℝ) ^ m * (m.factorial : ℝ) / ε_nc)
      have h2 : (Nat.ceil ((2 : ℝ) ^ m * (m.factorial : ℝ) / ε_nc) : ℝ) ≤ (M₀ : ℝ) := by
        dsimp only [M₀]; push_cast; linarith
      linarith
    have hMle_t : (M₀ : ℝ) ≤ (t_pre : ℝ) := by
      have : M₀ ≤ t_seed * M₀ := Nat.le_mul_of_pos_left M₀ ht_seed
      exact_mod_cast this
    have htpos : (0 : ℝ) < (t_pre : ℝ) := Nat.cast_pos.mpr ht_pre
    rw [div_le_iff₀ htpos]
    have h1 := (div_le_iff₀ hεnc0).mp (hMge.trans hMle_t)
    linarith
  -- Combined lower-level regularity target `δF_lower`.
  let δF_lower (j : ℕ) (a : ℕ → ℕ) : ℝ :=
    min (strengthenDeltaF m (fun _ _ ↦ 1) j a) (δF j (Function.update a m L))
  have hδF_lo : ∀ j ∈ Icc 2 (m - 1), ∀ a : ℕ → ℕ, (∀ i ∈ Icc 1 (m - 1), 1 ≤ a i) →
      0 < δF_lower j a ∧ δF_lower j a ≤ 1 := fun j hj a ha ↦ by
    have h1 := strengthenDeltaF_pos_le_one (k := m)
      (δF := fun _ _ ↦ 1) (fun _ _ _ _ ↦ ⟨zero_lt_one, le_rfl⟩) hj ha
    have h2 := hδF j (mem_Icc.mpr ⟨(mem_Icc.mp hj).1, by have := (mem_Icc.mp hj).2; omega⟩)
      (Function.update a m L) fun i hi ↦ by
        by_cases him : i = m
        · subst him; rw [Function.update_self]; exact hL
        · rw [Function.update_of_ne him]
          exact ha i (mem_Icc.mpr ⟨(mem_Icc.mp hi).1, by have := (mem_Icc.mp hi).2; omega⟩)
    exact ⟨lt_min h1.1 h2.1, (min_le_left _ _).trans h1.2⟩
  -- Step 1: Base level `i = 0` from `H_rec` on `t_pre`.
  obtain ⟨T_base, N_base, hTbase_ge, hm_Nbase, hbase⟩ :=
    H_rec ht_pre q hq zero_lt_one η
      (fun j hj ↦ hη j (mem_Icc.mpr ⟨(mem_Icc.mp hj).1, by have := (mem_Icc.mp hj).2; omega⟩))
      δF_lower hδF_lo (fun _ ↦ 1) (fun _ _ ↦ le_rfl)
  -- Step 2: Build the `V`-independent tower bounds `T_seq : ℕ → ℕ` of length `S_max`.
  have hTbase_pos : 1 ≤ T_base := ht_pre.trans hTbase_ge
  let StepRel (T₁ T₂ : ℕ) : Prop :=
    ∃ N_next : ℕ, ∃ δ_t δ_f η_sub : ℝ,
      TowerStepProp.{u} m L q η δF δF_lower T₁ T₂ N_next δ_t δ_f η_sub
  obtain ⟨T_seq, hT_pos, hT_step⟩ :=
    exists_seq_of_step S_max (fun _ T ↦ 1 ≤ T ∧ T_base ≤ T) (fun _ T₁ T₂ ↦ StepRel T₁ T₂)
      ⟨T_base, hTbase_pos, le_rfl⟩
      (fun i _ T₁ hT₁ ↦ by
        obtain ⟨T₂, N₂, δt, δf, ηs, hspec⟩ := exists_towerStep.{u} hm2 hL H_rec q hq η hη
          δF δF_lower (hδF m (mem_Icc.mpr ⟨by omega, le_rfl⟩)) hδF_lo hT₁.1
        exact ⟨T₂, ⟨hT₁.1.trans hspec.1, hT₁.2.trans hspec.1⟩, N₂, δt, δf, ηs, hspec⟩)
  -- Extract step parameters for each `i < S_max`.
  let N_step (i : ℕ) : ℕ := if h : i < S_max then (hT_step i h).choose else 0
  let δt_step (i : ℕ) : ℝ := if h : i < S_max then (hT_step i h).choose_spec.choose else 1
  let δf_step (i : ℕ) : ℝ :=
    if h : i < S_max then (hT_step i h).choose_spec.choose_spec.choose else 1
  let ηs_step (i : ℕ) : ℝ :=
    if h : i < S_max then (hT_step i h).choose_spec.choose_spec.choose_spec.choose else 1
  have hStep_spec : ∀ i (hi : i < S_max),
      TowerStepProp.{u} m L q η δF δF_lower (T_seq i) (T_seq (i + 1))
        (N_step i) (δt_step i) (δf_step i) (ηs_step i) := fun i hi ↦ by
    simp only [N_step, δt_step, δf_step, ηs_step, hi, dite_true]
    exact (hT_step i hi).choose_spec.choose_spec.choose_spec.choose_spec
  have hT_mono : ∀ {i j}, i ≤ j → j ≤ S_max → T_seq i ≤ T_seq j := by
    intro i j hij hjS
    induction j with
    | zero =>
      have hi0 : i = 0 := by omega
      subst hi0; exact le_rfl
    | succ j ih =>
      by_cases heq : i = j + 1
      · subst heq; exact le_rfl
      · exact (ih (by omega) (by omega)).trans (hStep_spec j (by omega)).1
  let T₀ : ℕ := max (T_seq S_max) L
  let N₀ : ℕ := max (max k (max (2 * m) t_pre))
    (max (max N_base (2 * T_base)) ((range S_max).sup N_step))
  have hT₀_ge : t_seed ≤ T₀ := by
    have h1 : t_seed ≤ t_pre := Nat.le_mul_of_pos_right t_seed hM₀
    have h2 : t_pre ≤ T_base := hTbase_ge
    have h3 : T_base ≤ T_seq S_max := (hT_pos S_max le_rfl).2
    exact (h1.trans (h2.trans h3)).trans (le_max_left _ _)
  refine ⟨T₀, N₀, hT₀_ge, (le_max_left _ _).trans (le_max_left _ _), ?_⟩
  -- Step 3: Given `V`, `P_seed`, `χ`, pre-refine `P_seed` once and run the `S_max`-step tower.
  intro V _ _ P_seed hP_eq hP_card hn χ
  have hn_tpre : #P_seed.parts * M₀ ≤ Fintype.card V := by
    rw [hP_card]
    exact ((le_max_right _ _).trans (le_max_right _ _)).trans ((le_max_left _ _).trans hn)
  obtain ⟨P_pre, hPpre_eq, hPpre_le, hPpre_card, _⟩ :=
    exists_equipartition_refining_atoms le_rfl hM₀ P_seed hP_eq (by omega) hn_tpre
      (fun _ ↦ (⟨0, Nat.one_pos⟩ : Fin 1))
  rw [hP_card] at hPpre_card
  -- Base family `F₀` on `P_pre`.
  have hn_base : N_base ≤ Fintype.card V :=
    ((le_max_left _ _).trans (le_max_left _ _)).trans ((le_max_right _ _).trans hn)
  obtain ⟨a₀, P₁₀, cell₀, π₁₀, π₀, hFam₀, ha₀, ha1₀, href₀, hreg₀, hbv₀, hgood₀, _⟩ :=
    hbase V P_pre hPpre_eq hPpre_card hn_base χ
  -- Inductive tower invariant on `F : LevelFamily V q` at step `i ≤ S_max`.
  let Inv (i : ℕ) (F : LevelFamily V q) : Prop :=
    IsPolyadicPartitionFamily m F.a F.P₁ F.cell ∧
    IsCanonVec m (T_seq i) F.a ∧
    t_pre ≤ F.a 1 ∧
    F.P₁ ≤ P_pre ∧
    (∀ j ∈ Icc 2 (m - 1), ∀ Phat ∈ polyads F.P₁ F.cell F.a (j - 1), ∀ c < F.a j,
      IsPolyadRegular F.P₁ j (δF_lower j F.a) (1 / (F.a j : ℝ)) 1 (F.cell j Phat c) Phat) ∧
    (#(badVerts F.P₁ F.π₁ (χ 1)) : ℝ) ≤ η 1 * (Fintype.card V : ℝ) ∧
    (∀ j ∈ Icc 2 (m - 1),
      (#((univ : Finset V).powersetCard j \
          goodLevelEdges F.P₁ F.cell F.a j (χ j) (F.π j)) : ℝ) ≤
        η j * ((Fintype.card V).choose j : ℝ))
  let Rel (i : ℕ) (F F' : LevelFamily V q) : Prop :=
    F'.P₁ ≤ F.P₁ ∧
    ∃ (χ_aux : ∀ j, Finset V → Fin (q j * towerMult m (T_seq i) j))
      (π'_pack : ∀ j, Finset (Finset V) → ℕ → Fin (q j * towerMult m (T_seq i) j)),
      (∀ hTi : 1 ≤ T_seq i, ∀ s ∈ Icc 2 (m - 1), ∀ f₁ f₂ : Finset V,
        χ_aux s f₁ = χ_aux s f₂ →
          cellIdx F.P₁ F.cell F.a (T_seq i) hTi s f₁ =
          cellIdx F.P₁ F.cell F.a (T_seq i) hTi s f₂) ∧
      (∀ s ∈ Icc 2 (m - 1),
        (#((univ : Finset V).powersetCard s \
            goodLevelEdges F'.P₁ F'.cell F'.a s (χ_aux s) (π'_pack s)) : ℝ) ≤
          ηs_step i * ((Fintype.card V).choose s : ℝ)) ∧
      (#(irregularColoredCliques F'.P₁ F'.cell F'.a m (δf_step i) 1 (χ m)) : ℝ) ≤
        δf_step i * ((Fintype.card V).choose m : ℝ)
  have hF0 : ∃ F : LevelFamily V q, Inv 0 F :=
    ⟨⟨a₀, P₁₀, cell₀, π₁₀, π₀⟩, hFam₀, ha₀.mono (hT_pos 0 (Nat.zero_le _)).2, ha1₀, href₀,
      hreg₀, hbv₀, hgood₀⟩
  obtain ⟨F, hF_inv, hF_rel⟩ :=
    exists_seq_of_step S_max Inv Rel hF0 fun i hi Fi hFi ↦ by
      have hsp := hStep_spec i hi
      have hTi_pos : 1 ≤ T_seq i := (hT_pos i (by omega)).1
      have hFi_eq : Fi.P₁.IsEquipartition := (isPolyadicPartitionFamily_iff.mp hFi.1).2.2.1
      have hFi_parts : #Fi.P₁.parts = Fi.a 1 := (isPolyadicPartitionFamily_iff.mp hFi.1).2.2.2.1
      have hFi_p1 : 1 ≤ #Fi.P₁.parts := by rw [hFi_parts]; exact ht_pre.trans hFi.2.2.1
      have hFi_pMax : #Fi.P₁.parts ≤ T_seq i := by
        rw [hFi_parts]; exact (hFi.2.1.1 1 (mem_Icc.mpr ⟨le_rfl, by omega⟩)).2
      have hn_i : N_step i ≤ Fintype.card V :=
        (le_sup (f := N_step) (mem_range.mpr hi)).trans
          ((le_max_right _ _).trans ((le_max_right _ _).trans hn))
      -- Build the packed coloring `χ_pack` encoding `(χ j, cellIdx j)` on `Icc 2 (m - 1)`.
      let aux (j : ℕ) (f : Finset V) : Fin (towerMult m (T_seq i) j) :=
        if hj : j ∈ Icc 2 (m - 1) then
          ⟨(cellIdx Fi.P₁ Fi.cell Fi.a (T_seq i) hTi_pos j f).val, by
            simp only [towerMult, hj, ite_true]
            exact (cellIdx Fi.P₁ Fi.cell Fi.a (T_seq i) hTi_pos j f).isLt.trans_le
                (le_max_right 1 _)⟩
        else ⟨0, by simp only [towerMult, hj, ite_false]; exact Nat.one_pos⟩
      let χ_pack (j : ℕ) (f : Finset V) : Fin (q j * towerMult m (T_seq i) j) :=
        packFin (χ j f) (aux j f)
      obtain ⟨a', P₁', cell', π₁', π', hFam', ha', ha1', href', hreg', hbv', hgood', hirreg'⟩ :=
        hsp.2.2.2.2.2.2.2.2.2.2.2.2.2.2 V Fi.P₁ hFi_eq hFi_p1 hFi_pMax hn_i χ_pack
      -- Unpack vertex and edge colorings back to `Fin (q j)`.
      let π₁_un (A : Finset V) : Fin (q 1) := unpackFst (π₁' A)
      let π_un (j : ℕ) (Qhat : Finset (Finset V)) (c : ℕ) : Fin (q j) := unpackFst (π' j Qhat c)
      refine ⟨⟨a', P₁', cell', π₁_un, π_un⟩, ⟨hFam', ha', ?_, href'.trans hFi.2.2.2.1, hreg',
        ?_, ?_⟩, href', χ_pack, π', ?_, ?_, ?_⟩
      · rw [hFi_parts] at ha1'; exact hFi.2.2.1.trans ha1'
      · have h1not : (1 : ℕ) ∉ Icc 2 (m - 1) := by simp
        have hbv_eq : badVerts P₁' π₁_un (χ 1) = badVerts P₁' π₁' (χ_pack 1) := by
          ext v
          simp only [mem_badVerts, π₁_un]
          refine exists_congr fun A ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
            not_congr ?_
          constructor
          · intro hEq
            have hu := congrArg Fin.val hEq
            simp only [unpackFst_val, towerMult_one, Nat.div_one] at hu
            apply Fin.ext
            simp only [χ_pack, packFin_val, aux, h1not, dite_false, towerMult_one, mul_one,
              add_zero, hu]
          · intro hEq
            have hval := congrArg Fin.val hEq
            simp only [χ_pack, packFin_val, aux, h1not, dite_false, towerMult_one, mul_one,
              add_zero] at hval
            apply Fin.ext
            simp only [unpackFst_val, towerMult_one, Nat.div_one, hval]
        rw [hbv_eq]; exact hbv'
      · intro j hj
        have hsub_g : goodLevelEdges P₁' cell' a' j (χ_pack j) (π' j) ⊆
            goodLevelEdges P₁' cell' a' j (χ j) (π_un j) :=
          goodLevelEdges_subset_unpackFst (χ j) (aux j) (π' j)
        have hle1 : (#((univ : Finset V).powersetCard j \
              goodLevelEdges P₁' cell' a' j (χ j) (π_un j)) : ℝ) ≤
            (#((univ : Finset V).powersetCard j \
              goodLevelEdges P₁' cell' a' j (χ_pack j) (π' j)) : ℝ) := by
          exact_mod_cast card_le_card (sdiff_subset_sdiff Subset.rfl hsub_g)
        exact hle1.trans ((hgood' j hj).trans
          (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _)))
      · intro _ s hs f₁ f₂ hEq
        have haux := (packFin_injective hEq).2
        have hval := congrArg Fin.val haux
        simp only [aux, hs, dite_true] at hval
        exact Fin.ext hval
      · intro s hs
        exact (hgood' s hs).trans
          (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _))
      · have hm_not : m ∉ Icc 2 (m - 1) := by simp; omega
        have hir_eq : irregularColoredCliques P₁' cell' a' m (δf_step i) 1 (χ m) =
            irregularColoredCliques P₁' cell' a' m (δf_step i) 1 (χ_pack m) := by
          ext e
          simp only [mem_irregularColoredCliques]
          refine exists_congr fun Qhat ↦ and_congr_right fun _ ↦ and_congr_left fun _ ↦
            not_congr ?_
          have hfilt : ∀ b : Fin (q m),
              (polyadSupportedCliques P₁' m Qhat).filter
                  (fun x ↦ χ_pack m x = packFin b ⟨0, by simp [towerMult_self]⟩) =
                (polyadSupportedCliques P₁' m Qhat).filter fun x ↦ χ m x = b := fun b ↦ by
            ext x
            simp only [mem_filter]
            refine and_congr_right fun _ ↦ ?_
            constructor
            · intro h
              have hval := congrArg Fin.val h
              simp only [χ_pack, packFin_val, aux, hm_not, dite_false, towerMult_self, mul_one,
                add_zero] at hval
              exact Fin.ext hval
            · intro h
              apply Fin.ext
              simp only [χ_pack, packFin_val, aux, hm_not, dite_false, towerMult_self, mul_one,
                add_zero, h]
          constructor
          · intro h b'
            have hb'_eq : b' = packFin (unpackFst b') ⟨0, by simp [towerMult_self]⟩ := by
              apply Fin.ext
              simp [packFin_val, unpackFst_val, towerMult_self]
            rw [hb'_eq, hfilt]
            exact h (unpackFst b')
          · intro h b
            rw [← hfilt b]
            exact h (packFin b ⟨0, by simp [towerMult_self]⟩)
        rw [hir_eq]; exact hirreg'
  -- Step 4: Pigeonhole on `E i := colorEnergy Ω_m (χ m) (polyadBlocks (F i))`.
  set Ω_m : Finset (Finset V) := (univ : Finset V).powersetCard m
  let E (i : ℕ) : ℝ :=
    colorEnergy Ω_m (χ m) (polyadBlocks (F i).P₁ (F i).cell (F i).a m)
  have hE0 : 0 ≤ E 0 := colorEnergy_nonneg _ _ _
  have hES1 : E S_max ≤ 1 :=
    colorEnergy_le_one (χ m)
      (polyadBlocks_pairwiseDisjoint (hF_inv S_max le_rfl).1 hm2 le_rfl)
      (polyadBlocks_biUnion_subset (hF_inv S_max le_rfl).1 hm2 le_rfl)
  obtain ⟨i, hiS, hEi⟩ := exists_small_step_of_bounded hγ hS_gt hE0 hES1
  -- Step 5: Apply `exists_regular_cells_from_fine` to `(F i, F (i + 1))`.
  have hFi := hF_inv i (by omega)
  have hFi1 := hF_inv (i + 1) (by omega)
  have hRel_i := hF_rel i hiS
  have hsp := hStep_spec i hiS
  obtain ⟨χ_aux, π'_pack, hχ_cell, hgood_sub, hirreg'⟩ := hRel_i.2
  have hTi_pos : 1 ≤ T_seq i := (hT_pos i (by omega)).1
  have hTi1_pos : 1 ≤ T_seq (i + 1) := (hT_pos (i + 1) (by omega)).1
  have hnc_i : (#(Ω_m \ crossEdges (F i).P₁ m) : ℝ) ≤ ε_nc * ((Fintype.card V).choose m : ℝ) := by
    have hEq_i : (F i).P₁.IsEquipartition := (isPolyadicPartitionFamily_iff.mp hFi.1).2.2.1
    have hparts_i : #(F i).P₁.parts = (F i).a 1 := (isPolyadicPartitionFamily_iff.mp hFi.1).2.2.2.1
    have hparts_ge : t_pre ≤ #(F i).P₁.parts := by rw [hparts_i]; exact hFi.2.2.1
    have hn2m : 2 * m ≤ Fintype.card V :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans ((le_max_left _ _).trans hn)
    have h1 := card_powersetCard_sdiff_crossEdges_le_choose hEq_i (ht_pre.trans hparts_ge)
      hm2 hn2m
    have hdiv_le : (2 : ℝ) ^ m * (m.factorial : ℝ) / (#(F i).P₁.parts : ℝ) ≤
        (2 : ℝ) ^ m * (m.factorial : ℝ) / (t_pre : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) (Nat.cast_pos.mpr ht_pre)
        (by exact_mod_cast hparts_ge)
    exact h1.trans (mul_le_mul_of_nonneg_right (hdiv_le.trans hnc_ratio) (Nat.cast_nonneg _))
  have hn_i : N_step i ≤ Fintype.card V :=
    (le_sup (f := N_step) (mem_range.mpr hiS)).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans hn))
  have hn_2Ti : 2 * T_seq i ≤ Fintype.card V := by
    have h1 : 2 * T_seq i ≤ 2 * T_seq (i + 1) := Nat.mul_le_mul_left 2 hsp.1
    exact h1.trans (hsp.2.2.1.trans hn_i)
  have hL1_sq : (q m : ℝ) * (γ + 2 * (ε_nc + ∑ s ∈ Icc 2 (m - 1),
        ηs_step i * (m.choose s : ℝ))) ≤ (η m / 4) ^ 2 := by
    have h1 : ε_nc ≤ (η m / 4) ^ 2 / (6 * (q m : ℝ)) := min_le_right _ _
    have h2 : (∑ s ∈ Icc 2 (m - 1), ηs_step i * (m.choose s : ℝ)) ≤
        (η m / 4) ^ 2 / (6 * (q m : ℝ)) := hsp.2.2.2.2.2.2.2.2.2.2.2.1
    have hsum3 : γ + 2 * (ε_nc + ∑ s ∈ Icc 2 (m - 1), ηs_step i * (m.choose s : ℝ)) ≤
        (η m / 4) ^ 2 / (q m : ℝ) := by
      have hγeq : γ = (η m / 4) ^ 2 / (3 * (q m : ℝ)) := rfl
      have h3 : (η m / 4) ^ 2 / (3 * (q m : ℝ)) +
          2 * ((η m / 4) ^ 2 / (6 * (q m : ℝ)) + (η m / 4) ^ 2 / (6 * (q m : ℝ))) =
          (η m / 4) ^ 2 / (q m : ℝ) := by field_simp [hqm_pos.ne']; ring
      linarith
    exact (mul_le_mul_of_nonneg_left hsum3 hqm_pos.le).trans
      (by rw [mul_div_cancel₀ _ hqm_pos.ne'])
  obtain ⟨cell_m, π_m, hpart_m, hreg_m, hgood_m⟩ :=
    exists_regular_cells_from_fine (δF_c := fun _ _ ↦ 1) (δF_f := fun _ _ ↦ 1)
      hm2 hTi_pos hTi1_pos hL (hq m) hFi.1 hFi.2.1
      (fun j hj Phat hPhat c hc ↦
        isPolyadRegular_of_le (min_le_left _ _) (hFi.2.2.2.2.1 j hj Phat hPhat c hc))
      hFi1.1 hFi1.2.1 hRel_i.1
      (fun j hj Qhat hQhat c hc ↦
        isPolyadRegular_of_le (min_le_left _ _) (hFi1.2.2.2.2.1 j hj Qhat hQhat c hc))
      (hχ_cell hTi_pos) (fun _ _ ↦ hsp.2.2.2.2.2.2.1.le) hgood_sub hirreg'
      hsp.2.2.2.1 hsp.2.2.2.2.1 hηm_pos hsp.2.2.2.2.2.1.le hεnc0.le hnc_i hEi hL_bd
      hsp.2.2.2.2.2.2.2.1 hsp.2.2.2.2.2.2.2.2.1 hsp.2.2.2.2.2.2.2.2.2.1
      (min_le_left _ _) hsp.2.2.2.2.2.2.2.2.2.2.1 hL1_sq
      (hsp.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hn_i)
      (by have : k ≤ Fintype.card V := ((le_max_left _ _).trans (le_max_left _ _)).trans hn; omega)
      hn_2Ti
  -- Step 6: Assemble the updated `k`-arity polyadic partition family on `(F i).P₁`.
  let a_new : ℕ → ℕ := Function.update (F i).a m L
  let cell_new : ℕ → Finset (Finset V) → ℕ → Finset (Finset V) :=
    Function.update (F i).cell m cell_m
  let π_new : ∀ j, Finset (Finset V) → ℕ → Fin (q j) :=
    Function.update (F i).π m π_m
  have hpoly_eq : ∀ j ∈ Icc 2 m,
      polyads (F i).P₁ cell_new a_new (j - 1) = polyads (F i).P₁ (F i).cell (F i).a (j - 1) :=
    fun j hj ↦ polyads_congr (j - 1)
      (fun s hs ↦ by
        have hsm : s ≠ m := by have := (mem_Icc.mp hs).2; have := (mem_Icc.mp hj).2; omega
        exact Function.update_of_ne hsm L (F i).a)
      (fun s hs P c _ ↦ by
        have hsm : s ≠ m := by have := (mem_Icc.mp hs).2; have := (mem_Icc.mp hj).2; omega
        exact congrFun (congrFun (Function.update_of_ne hsm cell_m (F i).cell) P) c)
  have hFiU := isPolyadicPartitionFamily_iff.mp hFi.1
  have hFam_new : IsPolyadicPartitionFamily k a_new (F i).P₁ cell_new := by
    rw [isPolyadicPartitionFamily_iff]
    refine ⟨by omega, fun j hj ↦ ?_, hFiU.2.2.1, ?_, fun j hj Phat hPhat ↦ ?_⟩
    · by_cases hjm : j = m
      · subst hjm; simp only [a_new, Function.update_self]; exact hL
      · simp only [a_new, Function.update_of_ne hjm]
        exact hFiU.2.1 j (mem_Icc.mpr ⟨(mem_Icc.mp hj).1, by have := (mem_Icc.mp hj).2; omega⟩)
    · have h1m : (1 : ℕ) ≠ m := by omega
      simp only [a_new, Function.update_of_ne h1m]; exact hFiU.2.2.2.1
    · rw [hpoly_eq j hj] at hPhat
      by_cases hjm : j = m
      · subst hjm
        simp only [a_new, cell_new, Function.update_self]
        exact hpart_m Phat hPhat
      · simp only [a_new, cell_new, Function.update_of_ne hjm]
        exact hFiU.2.2.2.2 j
          (mem_Icc.mpr ⟨(mem_Icc.mp hj).1, by have := (mem_Icc.mp hj).2; omega⟩) Phat hPhat
  have ha_new : IsCanonVec k T₀ a_new :=
    (isCanonVec_update_top (by omega) hL hFi.2.1).mono
      (max_le_max (hT_mono (by omega) le_rfl) le_rfl)
  have ha1_new : t_seed ≤ a_new 1 := by
    have h1m : (1 : ℕ) ≠ m := by omega
    simp only [a_new, Function.update_of_ne h1m]
    exact (Nat.le_mul_of_pos_right t_seed hM₀).trans hFi.2.2.1
  refine ⟨a_new, (F i).P₁, cell_new, (F i).π₁, π_new, hFam_new, ha_new, ha1_new,
    hFi.2.2.2.1.trans hPpre_le, ?_, hFi.2.2.2.2.2.1, ?_⟩
  · intro j hj Phat hPhat c hc
    rw [hpoly_eq j hj] at hPhat
    by_cases hjm : j = m
    · subst hjm
      simp only [a_new, cell_new, Function.update_self] at hc ⊢
      exact isPolyadRegular_of_le (hsp.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (F i).a hFi.2.1)
        (hreg_m Phat hPhat c hc)
    · simp only [a_new, cell_new, Function.update_of_ne hjm] at hc ⊢
      have hj_lo : j ∈ Icc 2 (m - 1) :=
        mem_Icc.mpr ⟨(mem_Icc.mp hj).1, by have := (mem_Icc.mp hj).2; omega⟩
      exact isPolyadRegular_of_le (min_le_right _ _)
        (hFi.2.2.2.2.1 j hj_lo Phat hPhat c hc)
  · intro j hj
    by_cases hjm : j = m
    · subst hjm
      have hge_eq : goodLevelEdges (F i).P₁ cell_new a_new m (χ m) (π_new m) =
          (polyads (F i).P₁ (F i).cell (F i).a (m - 1)).biUnion fun Phat ↦
            (range L).biUnion fun c ↦ (cell_m Phat c).filter fun e ↦ π_m Phat c = χ m e := by
        ext e
        simp only [mem_goodLevelEdges, mem_biUnion, mem_range, mem_filter,
          hpoly_eq m (mem_Icc.mpr ⟨hm2, le_rfl⟩), a_new, cell_new, π_new, Function.update_self]
      rw [hge_eq]; exact hgood_m
    · have hj_lo : j ∈ Icc 2 (m - 1) :=
        mem_Icc.mpr ⟨(mem_Icc.mp hj).1, by have := (mem_Icc.mp hj).2; omega⟩
      have hge_eq : goodLevelEdges (F i).P₁ cell_new a_new j (χ j) (π_new j) =
          goodLevelEdges (F i).P₁ (F i).cell (F i).a j (χ j) ((F i).π j) := by
        ext e
        simp only [mem_goodLevelEdges, hpoly_eq j hj, a_new, cell_new, π_new,
          Function.update_of_ne hjm]
      rw [hge_eq]; exact hFi.2.2.2.2.2.2 j hj_lo

end LowerLevelTower

end TauCeti
