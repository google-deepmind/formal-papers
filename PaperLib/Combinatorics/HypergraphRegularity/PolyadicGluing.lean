module

public import PaperLib.Combinatorics.HypergraphRegularity.PolyadicPartition
public import PaperLib.Combinatorics.HypergraphRegularity.PolyadicCounting
public import PaperLib.Combinatorics.HypergraphRegularity.PolyadicSampling
public import PaperLib.Combinatorics.HypergraphRegularity.PolyadicEnergy
public import PaperLib.Combinatorics.HypergraphRegularity.PolyadicGraphBase

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polyadic Blocks, Coarse-Fine Refinement, and Gluing Regularity

Core structural bridges between multi-level polyadic partition families for the Rödl–Skokan–Gowers
hypergraph regularity induction:

* `TauCeti.packFin`, `TauCeti.unpackFst`, `TauCeti.unpackSnd`, `TauCeti.encodeBits`: finite
  coloring encoders for packing auxiliary cell indices and witness bitvectors.
* `TauCeti.polyadBlocks`: the pairwise-disjoint collection of `polyadSupportedCliques` partitioning
  `crossEdges P₁ m`.
* `TauCeti.polyadDensityLB`, `TauCeti.card_polyadSupportedCliques_ge_pow`,
  `TauCeti.polyad_hcard_of_large_n`: uniform density lower bounds and large-`n` sampling threshold
  derived from `card_polyadSupportedCliques_ge_of_regular`.
* `TauCeti.cellIdx`, `TauCeti.goodSubsets`, `TauCeti.coarse_polyad_refinement`,
  `TauCeti.coarse_polyad_witness_split`: partial refinement of coarse polyads and witness unions by
  fine polyads on `goodSubsets`, with zero non-crossing spillover on coarse polyads.
* `TauCeti.polyadSupportedCliques_inter_of_refines`, `TauCeti.isPolyadRegular_of_glue`: unified
  intersection identity (`j = 2` and `j ≥ 3`) and gluing lemma transferring `(ε_fine, 1 / L, 1)`-
  regularity from fine polyads to coarse polyads.
-/

@[expose] public section

open Finset

namespace TauCeti

/-! ### Finite Coloring Encoders -/

section ColoringEncoders

/-- Packs a pair `(x, y) : Fin a × Fin b` into `Fin (a * b)`. -/
def packFin {a b : ℕ} (x : Fin a) (y : Fin b) : Fin (a * b) :=
  ⟨x.val * b + y.val, by
    have h1 : (x.val + 1) * b ≤ a * b := Nat.mul_le_mul_right b x.isLt
    rw [Nat.add_mul, one_mul] at h1
    omega⟩

/-- First projection out of `Fin (a * b)`. -/
def unpackFst {a b : ℕ} (z : Fin (a * b)) : Fin a :=
  ⟨z.val / b, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq z.isLt (mul_comm a b))⟩

/-- Second projection out of `Fin (a * b)` (when `0 < b`). -/
def unpackSnd {a b : ℕ} (hb : 0 < b) (z : Fin (a * b)) : Fin b :=
  ⟨z.val % b, Nat.mod_lt z.val hb⟩

@[simp]
lemma unpackFst_packFin {a b : ℕ} (x : Fin a) (y : Fin b) :
    unpackFst (packFin x y) = x := by
  have hb : 0 < b := Nat.lt_of_le_of_lt (Nat.zero_le _) y.isLt
  apply Fin.ext
  simp only [unpackFst, packFin]
  rw [mul_comm x.val b, Nat.mul_add_div hb, Nat.div_eq_of_lt y.isLt, add_zero]

@[simp]
lemma unpackSnd_packFin {a b : ℕ} (hb : 0 < b) (x : Fin a) (y : Fin b) :
    unpackSnd hb (packFin x y) = y := by
  apply Fin.ext
  simp only [unpackSnd, packFin]
  rw [mul_comm x.val b, Nat.mul_add_mod, Nat.mod_eq_of_lt y.isLt]

lemma packFin_injective {a b : ℕ} {x₁ x₂ : Fin a} {y₁ y₂ : Fin b}
    (h : packFin x₁ y₁ = packFin x₂ y₂) : x₁ = x₂ ∧ y₁ = y₂ := by
  have hb : 0 < b := Nat.lt_of_le_of_lt (Nat.zero_le _) y₁.isLt
  exact ⟨by simpa using congrArg unpackFst h, by simpa using congrArg (unpackSnd hb) h⟩

/-- Underlying natural value of `packFin x y`. -/
lemma packFin_val {a b : ℕ} (x : Fin a) (y : Fin b) :
    (packFin x y).val = x.val * b + y.val := rfl

/-- Underlying natural value of `unpackFst z`. -/
lemma unpackFst_val {a b : ℕ} (z : Fin (a * b)) :
    (unpackFst z).val = z.val / b := rfl

/-- Encodes a bitvector `f : Fin m → Bool` into `Fin (2 ^ m)`. -/
def encodeBits : ∀ {m : ℕ}, (Fin m → Bool) → Fin (2 ^ m)
  | 0, _ => ⟨0, by simp⟩
  | m + 1, f =>
    let lo := encodeBits (fun i : Fin m ↦ f i.castSucc)
    ⟨lo.val + if f (Fin.last m) then 2 ^ m else 0, by
      have hlo := lo.isLt
      rw [pow_succ]
      split_ifs <;> omega⟩

@[simp]
lemma encodeBits_zero (f : Fin 0 → Bool) : encodeBits f = ⟨0, by simp⟩ := rfl

lemma encodeBits_injective : ∀ {m : ℕ}, Function.Injective (encodeBits (m := m))
  | 0, f₁, f₂, _ => funext fun i ↦ i.elim0
  | m + 1, f₁, f₂, h => by
    have hval := congrArg Fin.val h
    simp only [encodeBits] at hval
    set lo₁ := encodeBits (fun i : Fin m ↦ f₁ i.castSucc)
    set lo₂ := encodeBits (fun i : Fin m ↦ f₂ i.castSucc)
    have hlo₁ : lo₁.val < 2 ^ m := lo₁.isLt
    have hlo₂ : lo₂.val < 2 ^ m := lo₂.isLt
    have hlast : f₁ (Fin.last m) = f₂ (Fin.last m) := by
      cases h1 : f₁ (Fin.last m) <;> cases h2 : f₂ (Fin.last m)
      · rfl
      · simp [h1, h2] at hval; omega
      · simp [h1, h2] at hval; omega
      · rfl
    have hlo_eq : lo₁ = lo₂ := by
      apply Fin.ext
      rw [hlast] at hval
      split_ifs at hval <;> omega
    have hinit : (fun i : Fin m ↦ f₁ i.castSucc) = (fun i : Fin m ↦ f₂ i.castSucc) :=
      encodeBits_injective hlo_eq
    funext i
    refine Fin.lastCases hlast (fun j ↦ congrFun hinit j) i

end ColoringEncoders

/-! ### Polyad Block Collections -/

section PolyadBlocks

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The collection of `m`-clique blocks `polyadSupportedCliques P₁ m Phat` over all `(m - 1)`-
polyads `Phat`. -/
def polyadBlocks (P₁ : Finpartition (univ : Finset V))
    (cell : ℕ → Finset (Finset V) → ℕ → Finset (Finset V))
    (a : ℕ → ℕ) (m : ℕ) : Finset (Finset (Finset V)) :=
  (polyads P₁ cell a (m - 1)).image (polyadSupportedCliques P₁ m)

@[simp]
lemma mem_polyadBlocks {P₁ : Finpartition (univ : Finset V)}
    {cell : ℕ → Finset (Finset V) → ℕ → Finset (Finset V)}
    {a : ℕ → ℕ} {m : ℕ} {B : Finset (Finset V)} :
    B ∈ polyadBlocks P₁ cell a m ↔
      ∃ Phat ∈ polyads P₁ cell a (m - 1), polyadSupportedCliques P₁ m Phat = B := by
  simp [polyadBlocks]

lemma polyadBlocks_pairwiseDisjoint {k : ℕ} {a : ℕ → ℕ}
    {P₁ : Finpartition (univ : Finset V)}
    {cell : ℕ → Finset (Finset V) → ℕ → Finset (Finset V)}
    (hFam : IsPolyadicPartitionFamily k a P₁ cell) {m : ℕ} (hm2 : 2 ≤ m) (hmk : m ≤ k) :
    (polyadBlocks P₁ cell a m : Set (Finset (Finset V))).PairwiseDisjoint id := by
  intro B₁ hB₁ B₂ hB₂ hne
  rcases mem_polyadBlocks.mp hB₁ with ⟨P₁h, hP₁h, rfl⟩
  rcases mem_polyadBlocks.mp hB₂ with ⟨P₂h, hP₂h, rfl⟩
  have hPne : P₁h ≠ P₂h := fun h ↦ hne (congrArg _ h)
  exact (isPolyadicPartitionFamily_structure hFam m hm2 hmk).1.1 P₁h hP₁h P₂h hP₂h hPne

lemma polyadBlocks_biUnion {k : ℕ} {a : ℕ → ℕ}
    {P₁ : Finpartition (univ : Finset V)}
    {cell : ℕ → Finset (Finset V) → ℕ → Finset (Finset V)}
    (hFam : IsPolyadicPartitionFamily k a P₁ cell) {m : ℕ} (hm2 : 2 ≤ m) (hmk : m ≤ k) :
    (polyadBlocks P₁ cell a m).biUnion id = crossEdges P₁ m := by
  have hbi : (polyadBlocks P₁ cell a m).biUnion id =
      (polyads P₁ cell a (m - 1)).biUnion (polyadSupportedCliques P₁ m) := by
    ext e; simp [polyadBlocks]
  rw [hbi]
  exact (isPolyadicPartitionFamily_structure hFam m hm2 hmk).1.2

lemma polyadBlocks_biUnion_subset {k : ℕ} {a : ℕ → ℕ}
    {P₁ : Finpartition (univ : Finset V)}
    {cell : ℕ → Finset (Finset V) → ℕ → Finset (Finset V)}
    (hFam : IsPolyadicPartitionFamily k a P₁ cell) {m : ℕ} (hm2 : 2 ≤ m) (hmk : m ≤ k) :
    (polyadBlocks P₁ cell a m).biUnion id ⊆ (univ : Finset V).powersetCard m := by
  rw [polyadBlocks_biUnion hFam hm2 hmk]
  exact fun _ he ↦ (mem_crossEdges.mp he).1

end PolyadBlocks

/-! ### Uniform Polyad Density Lower Bound and Large-`n` Sampling Threshold -/

section PolyadDensity

/-- Uniform density lower bound for any nonempty `m`-clique polyad family with parameters `≤ T`. -/
noncomputable def polyadDensityLB (m T : ℕ) : ℝ :=
  (1 / 2 : ℝ) * (1 / (2 * (T : ℝ))) ^ m * (1 / (T : ℝ)) ^ (2 ^ m)

@[simp]
lemma polyadDensityLB_pos {m T : ℕ} (hT : 1 ≤ T) : 0 < polyadDensityLB m T := by
  unfold polyadDensityLB
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  positivity

lemma polyadDensityLB_le_one {m T : ℕ} (hT : 1 ≤ T) : polyadDensityLB m T ≤ 1 := by
  unfold polyadDensityLB
  have hTge1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have h1 : (1 / (2 * (T : ℝ))) ^ m ≤ 1 :=
    pow_le_one₀ (by positivity) (div_le_one_of_le₀ (by linarith) (by positivity))
  have h2 : (1 / (T : ℝ)) ^ (2 ^ m) ≤ 1 :=
    pow_le_one₀ (by positivity) (div_le_one_of_le₀ hTge1 (by positivity))
  have h12 : (1 / (2 * (T : ℝ))) ^ m * (1 / (T : ℝ)) ^ (2 ^ m) ≤ 1 * 1 :=
    mul_le_mul h1 h2 (by positivity) zero_le_one
  linarith

/-- Explicit vertex-count threshold guaranteeing the Chernoff/sampling `hcard` condition of
`exists_adjusted_regular_coloring` on every nonempty `m`-clique polyad with parameters `≤ T`. -/
noncomputable def polyadSamplingN (m T L : ℕ) (ε_h δ : ℝ) : ℕ :=
  max (2 * T)
    (Nat.ceil (2 * ((L + 2 + m * 2 ^ (m - 1) : ℕ) : ℝ) /
      (ε_h ^ 2 * δ * polyadDensityLB m T)) + 1)

@[simp]
lemma two_mul_le_polyadSamplingN (m T L : ℕ) (ε_h δ : ℝ) :
    2 * T ≤ polyadSamplingN m T L ε_h δ :=
  le_max_left _ _

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Uniform lower bound `polyadDensityLB m T * |V|^m ≤ #K_m(Phat)` for every nonempty polyad
in a `strengthenDeltaF`-regular polyadic partition family with parameters `≤ T`. -/
theorem card_polyadSupportedCliques_ge_pow {k T m : ℕ} {a : ℕ → ℕ}
    {P₁ : Finpartition (univ : Finset V)}
    {cell : ℕ → Finset (Finset V) → ℕ → Finset (Finset V)}
    {δF : ℕ → (ℕ → ℕ) → ℝ}
    (hFam : IsPolyadicPartitionFamily k a P₁ cell)
    (hT : 1 ≤ T) (ha : IsCanonVec k T a)
    (hreg : ∀ j ∈ Icc 2 (k - 1), ∀ Phat ∈ polyads P₁ cell a (j - 1), ∀ c < a j,
      IsPolyadRegular P₁ j (strengthenDeltaF k δF j a) (1 / (a j : ℝ)) 1 (cell j Phat c) Phat)
    (hm2 : 2 ≤ m) (hmk : m ≤ k) (hn : 2 * T ≤ Fintype.card V)
    {Phat : Finset (Finset V)} (hPhat : Phat ∈ polyads P₁ cell a (m - 1))
    (hne : (polyadSupportedCliques P₁ m Phat).Nonempty) :
    polyadDensityLB m T * (Fintype.card V : ℝ) ^ m ≤
      (#(polyadSupportedCliques P₁ m Phat) : ℝ) := by
  obtain ⟨I, hI, _, hge⟩ :=
    card_polyadSupportedCliques_ge_of_regular hFam hreg hm2 hmk hPhat hne
  have hFamU := isPolyadicPartitionFamily_iff.mp hFam
  have hIsub : I ⊆ P₁.parts := (mem_powersetCard.mp hI).1
  have hIcard : #I = m := (mem_powersetCard.mp hI).2
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have ha1_le : #P₁.parts ≤ T := by
    rw [hFamU.2.2.2.1]
    exact (ha.1 1 (mem_Icc.mpr ⟨le_rfl, by omega⟩)).2
  have ha1_pos : 0 < #P₁.parts := by
    rw [hFamU.2.2.2.1]
    exact (ha.1 1 (mem_Icc.mpr ⟨le_rfl, by omega⟩)).1
  -- Part-size lower bound: `|V| / (2 * T) ≤ #A` for every `A ∈ I`.
  have hpart_ge : ∀ A ∈ I, (Fintype.card V : ℝ) / (2 * (T : ℝ)) ≤ (#A : ℝ) := fun A hA ↦ by
    have havg : Fintype.card V / #P₁.parts ≤ #A := by
      simpa [card_univ] using hFamU.2.2.1.average_le_card_part (hIsub hA)
    have hdivT : Fintype.card V / T ≤ Fintype.card V / #P₁.parts :=
      Nat.div_le_div_left ha1_le ha1_pos
    have hq_ge2 : 2 ≤ Fintype.card V / T := by
      rw [Nat.le_div_iff_mul_le hT]; omega
    have hnat_mul : Fintype.card V ≤ 2 * T * (Fintype.card V / T) := by
      have hrem : Fintype.card V < (Fintype.card V / T + 1) * T := by
        have hlt := Nat.mod_lt (Fintype.card V) hT
        have hdm := Nat.div_add_mod (Fintype.card V) T
        rw [mul_comm T] at hdm
        rw [Nat.add_mul, one_mul]
        omega
      have hstep : Fintype.card V / T + 1 ≤ 2 * (Fintype.card V / T) := by omega
      calc Fintype.card V ≤ (Fintype.card V / T + 1) * T := hrem.le
        _ ≤ 2 * (Fintype.card V / T) * T := Nat.mul_le_mul_right T hstep
        _ = 2 * T * (Fintype.card V / T) := by ring
    have hdiv_real : (Fintype.card V : ℝ) / (2 * (T : ℝ)) ≤ ((Fintype.card V / T : ℕ) : ℝ) := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (T : ℝ))]
      have hcast : (Fintype.card V : ℝ) ≤ (2 * (T : ℝ)) * ((Fintype.card V / T : ℕ) : ℝ) := by
        exact_mod_cast hnat_mul
      linarith
    exact hdiv_real.trans (by exact_mod_cast hdivT.trans havg)
  have hprodA : (1 / (2 * (T : ℝ))) ^ m * (Fintype.card V : ℝ) ^ m ≤ ∏ A ∈ I, (#A : ℝ) := by
    calc (1 / (2 * (T : ℝ))) ^ m * (Fintype.card V : ℝ) ^ m
        = ((Fintype.card V : ℝ) / (2 * (T : ℝ))) ^ m := by
          rw [← mul_pow]; congr 1; ring
      _ = ∏ _A ∈ I, ((Fintype.card V : ℝ) / (2 * (T : ℝ))) := by rw [prod_const, hIcard]
      _ ≤ ∏ A ∈ I, (#A : ℝ) := prod_le_prod₀ (fun _ _ ↦ by positivity) hpart_ge
  -- Density-product lower bound: `(1 / T) ^ (2 ^ m) ≤ ∏ s ∈ Icc 2 (m - 1), (1 / a s) ^ m.choose s`.
  have hprodD : (1 / (T : ℝ)) ^ (2 ^ m) ≤
      ∏ s ∈ Icc 2 (m - 1), (1 / (a s : ℝ)) ^ (m.choose s) := by
    have hsum_le : (∑ s ∈ Icc 2 (m - 1), m.choose s) ≤ 2 ^ m := by
      rw [← Nat.sum_range_choose m]
      refine sum_le_sum_of_subset fun s hs ↦ ?_
      rw [mem_range]
      have := (mem_Icc.mp hs).2; omega
    have h1T_le1 : 1 / (T : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hT) hTpos.le
    have hprod_pow : ∀ S : Finset ℕ,
        (∏ s ∈ S, (1 / (T : ℝ)) ^ (m.choose s)) = (1 / (T : ℝ)) ^ (∑ s ∈ S, m.choose s) := by
      intro S
      induction S using Finset.induction with
      | empty => simp
      | insert x S hx ih => rw [prod_insert hx, sum_insert hx, ih, ← pow_add]
    calc (1 / (T : ℝ)) ^ (2 ^ m)
        ≤ (1 / (T : ℝ)) ^ (∑ s ∈ Icc 2 (m - 1), m.choose s) :=
          pow_le_pow_of_le_one (by positivity) h1T_le1 hsum_le
      _ = ∏ s ∈ Icc 2 (m - 1), (1 / (T : ℝ)) ^ (m.choose s) := (hprod_pow _).symm
      _ ≤ ∏ s ∈ Icc 2 (m - 1), (1 / (a s : ℝ)) ^ (m.choose s) := by
          refine prod_le_prod₀ (fun _ _ ↦ by positivity) fun s hs ↦ ?_
          have hs_k : s ∈ Icc 1 (k - 1) :=
            mem_Icc.mpr ⟨by have := (mem_Icc.mp hs).1; omega,
              by have := (mem_Icc.mp hs).2; omega⟩
          have has_pos : (0 : ℝ) < (a s : ℝ) := Nat.cast_pos.mpr (ha.1 s hs_k).1
          have has_le : (a s : ℝ) ≤ (T : ℝ) := by exact_mod_cast (ha.1 s hs_k).2
          exact pow_le_pow_left₀ (by positivity) (one_div_le_one_div_of_le has_pos has_le) _
  -- Combine both lower bounds.
  have hcomb : polyadDensityLB m T * (Fintype.card V : ℝ) ^ m ≤
      (1 / 2 : ℝ) * (∏ A ∈ I, (#A : ℝ)) *
        (∏ s ∈ Icc 2 (m - 1), (1 / (a s : ℝ)) ^ (m.choose s)) := by
    unfold polyadDensityLB
    have hrew : (1 / 2 : ℝ) * (1 / (2 * (T : ℝ))) ^ m * (1 / (T : ℝ)) ^ (2 ^ m) *
          (Fintype.card V : ℝ) ^ m =
        (1 / 2 : ℝ) * ((1 / (2 * (T : ℝ))) ^ m * (Fintype.card V : ℝ) ^ m) *
          (1 / (T : ℝ)) ^ (2 ^ m) := by ring
    rw [hrew]
    refine mul_le_mul (mul_le_mul_of_nonneg_left hprodA (by positivity)) hprodD
      (by positivity) (mul_nonneg (by positivity) (prod_nonneg fun _ _ ↦ Nat.cast_nonneg _))
  exact hcomb.trans hge

/-- Uniform lower bound `polyadDensityLB m T * (|V|.choose m) ≤ #K_m(Phat)`. -/
lemma card_polyadSupportedCliques_ge_choose {k T m : ℕ} {a : ℕ → ℕ}
    {P₁ : Finpartition (univ : Finset V)}
    {cell : ℕ → Finset (Finset V) → ℕ → Finset (Finset V)}
    {δF : ℕ → (ℕ → ℕ) → ℝ}
    (hFam : IsPolyadicPartitionFamily k a P₁ cell)
    (hT : 1 ≤ T) (ha : IsCanonVec k T a)
    (hreg : ∀ j ∈ Icc 2 (k - 1), ∀ Phat ∈ polyads P₁ cell a (j - 1), ∀ c < a j,
      IsPolyadRegular P₁ j (strengthenDeltaF k δF j a) (1 / (a j : ℝ)) 1 (cell j Phat c) Phat)
    (hm2 : 2 ≤ m) (hmk : m ≤ k) (hn : 2 * T ≤ Fintype.card V)
    {Phat : Finset (Finset V)} (hPhat : Phat ∈ polyads P₁ cell a (m - 1))
    (hne : (polyadSupportedCliques P₁ m Phat).Nonempty) :
    polyadDensityLB m T * ((Fintype.card V).choose m : ℝ) ≤
      (#(polyadSupportedCliques P₁ m Phat) : ℝ) := by
  have hch : ((Fintype.card V).choose m : ℝ) ≤ (Fintype.card V : ℝ) ^ m := by
    exact_mod_cast nat_choose_le_pow (Fintype.card V) m
  exact (mul_le_mul_of_nonneg_left hch (polyadDensityLB_pos hT).le).trans
    (card_polyadSupportedCliques_ge_pow hFam hT ha hreg hm2 hmk hn hPhat hne)

/-- Large-`n` sampling condition verifying `hcard` of `exists_adjusted_regular_coloring` for every
nonempty polyad `Phat` at level `m`. -/
lemma polyad_hcard_of_large_n {k T m L : ℕ} {a : ℕ → ℕ}
    {P₁ : Finpartition (univ : Finset V)}
    {cell : ℕ → Finset (Finset V) → ℕ → Finset (Finset V)}
    {δF : ℕ → (ℕ → ℕ) → ℝ}
    (hFam : IsPolyadicPartitionFamily k a P₁ cell)
    (hT : 1 ≤ T) (ha : IsCanonVec k T a)
    (hreg : ∀ j ∈ Icc 2 (k - 1), ∀ Phat ∈ polyads P₁ cell a (j - 1), ∀ c < a j,
      IsPolyadRegular P₁ j (strengthenDeltaF k δF j a) (1 / (a j : ℝ)) 1 (cell j Phat c) Phat)
    (hm2 : 2 ≤ m) (hmk : m ≤ k) {ε_h δ : ℝ} (hε_h : 0 < ε_h) (hδ : 0 < δ)
    (hn : polyadSamplingN m T L ε_h δ ≤ Fintype.card V)
    {Phat : Finset (Finset V)} (hPhat : Phat ∈ polyads P₁ cell a (m - 1))
    (hne : (polyadSupportedCliques P₁ m Phat).Nonempty) :
    (1 : ℝ) + ((L + 1 : ℕ) : ℝ) + (#Phat : ℝ) <
      ε_h ^ 2 * δ * (#(polyadSupportedCliques P₁ m Phat) : ℝ) / 2 := by
  set n := Fintype.card V
  have hFamU := isPolyadicPartitionFamily_iff.mp hFam
  have hn2T : 2 * T ≤ n := (two_mul_le_polyadSamplingN m T L ε_h δ).trans hn
  have hn1 : 1 ≤ n := by omega
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hKge := card_polyadSupportedCliques_ge_pow hFam hT ha hreg hm2 hmk hn2T hPhat hne
  have hPhat_le : #Phat ≤ m * (2 * n) ^ (m - 1) := by
    have h1 := polyad_card_le_of_equipartition hFamU.2.2.1 hm2 hPhat
    have h2 : n / #P₁.parts + 1 ≤ 2 * n := by
      have hdiv : n / #P₁.parts ≤ n := Nat.div_le_self n _
      omega
    exact h1.trans (Nat.mul_le_mul_left m (Nat.pow_le_pow_left h2 _))
  have hPhat_R : (#Phat : ℝ) ≤ ((m * 2 ^ (m - 1) : ℕ) : ℝ) * (n : ℝ) ^ (m - 1) := by
    have hnat : #Phat ≤ m * 2 ^ (m - 1) * n ^ (m - 1) := by
      simpa [Nat.mul_pow, mul_assoc] using hPhat_le
    exact_mod_cast hnat
  have h1_le_pow : (1 : ℝ) ≤ (n : ℝ) ^ (m - 1) := one_le_pow₀ (by exact_mod_cast hn1)
  set C : ℝ := ((L + 2 + m * 2 ^ (m - 1) : ℕ) : ℝ)
  set D : ℝ := ε_h ^ 2 * δ * polyadDensityLB m T
  have hDpos : 0 < D := by
    have := polyadDensityLB_pos (m := m) hT
    positivity
  have hLHS : (1 : ℝ) + ((L + 1 : ℕ) : ℝ) + (#Phat : ℝ) ≤ C * (n : ℝ) ^ (m - 1) := by
    have hL2 : (1 : ℝ) + ((L + 1 : ℕ) : ℝ) = ((L + 2 : ℕ) : ℝ) := by push_cast; ring
    have hCeq : C = ((L + 2 : ℕ) : ℝ) + ((m * 2 ^ (m - 1) : ℕ) : ℝ) := by
      simp only [C, Nat.cast_add]
    rw [hL2, hCeq, add_mul]
    have hL2_le : ((L + 2 : ℕ) : ℝ) ≤ ((L + 2 : ℕ) : ℝ) * (n : ℝ) ^ (m - 1) := by
      calc ((L + 2 : ℕ) : ℝ) = ((L + 2 : ℕ) : ℝ) * 1 := (mul_one _).symm
        _ ≤ ((L + 2 : ℕ) : ℝ) * (n : ℝ) ^ (m - 1) :=
            mul_le_mul_of_nonneg_left h1_le_pow (Nat.cast_nonneg _)
    linarith
  have hn_gt : 2 * C / D < (n : ℝ) := by
    have hceil : Nat.ceil (2 * C / D) + 1 ≤ n :=
      (le_max_right _ _).trans hn
    have h1 : 2 * C / D ≤ (Nat.ceil (2 * C / D) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (2 * C / D) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hceil
    linarith
  have hC_lt : C < (D / 2) * (n : ℝ) := by
    have hmul := (div_lt_iff₀ hDpos).mp hn_gt
    linarith
  have hpow_eq : (n : ℝ) * (n : ℝ) ^ (m - 1) = (n : ℝ) ^ m := by
    rw [← pow_succ', show m - 1 + 1 = m by omega]
  calc (1 : ℝ) + ((L + 1 : ℕ) : ℝ) + (#Phat : ℝ)
      ≤ C * (n : ℝ) ^ (m - 1) := hLHS
    _ < ((D / 2) * (n : ℝ)) * (n : ℝ) ^ (m - 1) :=
        mul_lt_mul_of_pos_right hC_lt (by positivity)
    _ = ε_h ^ 2 * δ * (polyadDensityLB m T * (n : ℝ) ^ m) / 2 := by
        rw [mul_assoc, hpow_eq]; simp only [D]; ring
    _ ≤ ε_h ^ 2 * δ * (#(polyadSupportedCliques P₁ m Phat) : ℝ) / 2 := by
        have hcoeff : 0 ≤ ε_h ^ 2 * δ / 2 := by positivity
        have h1 := mul_le_mul_of_nonneg_left hKge hcoeff
        linarith

end PolyadDensity

/-! ### Coarse-Fine Polyad Refinement and Witness Splitting -/

section CoarseFineRefinement

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Extracts the coarse cell index `c < a s` (`< T`) containing `f` at level `s`, defaulting to
`0` if `f` lies in no level-`s` cell. -/
noncomputable def cellIdx (P₁ : Finpartition (univ : Finset V))
    (cell : ℕ → Finset (Finset V) → ℕ → Finset (Finset V))
    (a : ℕ → ℕ) (T : ℕ) (hT : 1 ≤ T) (s : ℕ) (f : Finset V) : Fin T := by
  classical
  exact if h : ∃ Phat ∈ polyads P₁ cell a (s - 1), ∃ c < a s, f ∈ cell s Phat c ∧ c < T then
    ⟨h.choose_spec.2.choose, h.choose_spec.2.choose_spec.2.2⟩
  else ⟨0, hT⟩

lemma cellIdx_eq_of_mem_cell {k T s : ℕ} {a : ℕ → ℕ}
    {P₁ : Finpartition (univ : Finset V)}
    {cell : ℕ → Finset (Finset V) → ℕ → Finset (Finset V)}
    (hFam : IsPolyadicPartitionFamily k a P₁ cell)
    (hT : 1 ≤ T) (ha : IsCanonVec k T a)
    (hs : s ∈ Icc 2 (k - 1)) {Phat : Finset (Finset V)}
    (hPhat : Phat ∈ polyads P₁ cell a (s - 1)) {c : ℕ} (hc : c < a s)
    {f : Finset V} (hf : f ∈ cell s Phat c) :
    (cellIdx P₁ cell a T hT s f).val = c := by
  classical
  have hFamU := isPolyadicPartitionFamily_iff.mp hFam
  have has_le : a s ≤ T :=
    (ha.1 s (mem_Icc.mpr ⟨by have := (mem_Icc.mp hs).1; omega, (mem_Icc.mp hs).2⟩)).2
  have hex : ∃ Phat' ∈ polyads P₁ cell a (s - 1), ∃ c' < a s, f ∈ cell s Phat' c' ∧ c' < T :=
    ⟨Phat, hPhat, c, hc, hf, hc.trans_le has_le⟩
  simp only [cellIdx, hex, dite_true]
  set Phat' := hex.choose
  have hPhat' : Phat' ∈ polyads P₁ cell a (s - 1) := hex.choose_spec.1
  set c' := hex.choose_spec.2.choose
  have hc' : c' < a s := hex.choose_spec.2.choose_spec.1
  have hf' : f ∈ cell s Phat' c' := hex.choose_spec.2.choose_spec.2.1
  have hsub : cell s Phat c ⊆ polyadSupportedCliques P₁ s Phat := by
    rw [← (hFamU.2.2.2.2 s hs Phat hPhat).1]
    exact subset_biUnion_of_mem _ (mem_range.mpr hc)
  have hsub' : cell s Phat' c' ⊆ polyadSupportedCliques P₁ s Phat' := by
    rw [← (hFamU.2.2.2.2 s hs Phat' hPhat').1]
    exact subset_biUnion_of_mem _ (mem_range.mpr hc')
  have hPeq : Phat' = Phat := by
    by_contra hne
    have hs2 : 2 ≤ s := (mem_Icc.mp hs).1
    have hsk : s ≤ k := by have := (mem_Icc.mp hs).2; omega
    exact Finset.disjoint_left.mp
      ((isPolyadicPartitionFamily_structure hFam s hs2 hsk).1.1 Phat' hPhat' Phat hPhat hne)
      (hsub' hf') (hsub hf)
  subst hPeq
  by_contra hne_c
  exact Finset.disjoint_left.mp ((hFamU.2.2.2.2 s hs Phat' hPhat').2 c' hc' c hc hne_c) hf' hf

lemma mem_cell_of_cellIdx_eq {k T s : ℕ} {a : ℕ → ℕ}
    {P₁ : Finpartition (univ : Finset V)}
    {cell : ℕ → Finset (Finset V) → ℕ → Finset (Finset V)}
    (hFam : IsPolyadicPartitionFamily k a P₁ cell)
    (hT : 1 ≤ T) (ha : IsCanonVec k T a)
    (hs : s ∈ Icc 2 (k - 1)) {Phat : Finset (Finset V)}
    (hPhat : Phat ∈ polyads P₁ cell a (s - 1)) {c : ℕ}
    {f : Finset V} (hfK : f ∈ polyadSupportedCliques P₁ s Phat)
    (hidx : (cellIdx P₁ cell a T hT s f).val = c) :
    f ∈ cell s Phat c := by
  have hFamU := isPolyadicPartitionFamily_iff.mp hFam
  rw [← (hFamU.2.2.2.2 s hs Phat hPhat).1] at hfK
  rcases mem_biUnion.mp hfK with ⟨c', hc', hfc'⟩
  have hcc : c' = c :=
    (cellIdx_eq_of_mem_cell hFam hT ha hs hPhat (mem_range.mp hc') hfc').symm.trans hidx
  rwa [← hcc]

/-- If `f` lies in both `cell' s Qhat c'` and `goodLevelEdges` of a polyadic partition family, then
its coloring value `χ s f` equals the cell label `π' s Qhat c'`. -/
lemma color_eq_label_of_mem_goodLevelEdges {k' s q : ℕ} {a' : ℕ → ℕ}
    {P₁' : Finpartition (univ : Finset V)}
    {cell' : ℕ → Finset (Finset V) → ℕ → Finset (Finset V)}
    (hFam' : IsPolyadicPartitionFamily k' a' P₁' cell')
    (hs : s ∈ Icc 2 (k' - 1)) {χs : Finset V → Fin q}
    {πs : Finset (Finset V) → ℕ → Fin q}
    {Qhat : Finset (Finset V)} (hQhat : Qhat ∈ polyads P₁' cell' a' (s - 1))
    {c : ℕ} (hc : c < a' s) {f : Finset V}
    (hfC : f ∈ cell' s Qhat c) (hfG : f ∈ goodLevelEdges P₁' cell' a' s χs πs) :
    χs f = πs Qhat c := by
  have hFam'U := isPolyadicPartitionFamily_iff.mp hFam'
  rcases mem_goodLevelEdges.mp hfG with ⟨Qhat', hQhat', c', hc', hfC', hπ⟩
  have hsub : cell' s Qhat c ⊆ polyadSupportedCliques P₁' s Qhat := by
    rw [← (hFam'U.2.2.2.2 s hs Qhat hQhat).1]
    exact subset_biUnion_of_mem _ (mem_range.mpr hc)
  have hsub' : cell' s Qhat' c' ⊆ polyadSupportedCliques P₁' s Qhat' := by
    rw [← (hFam'U.2.2.2.2 s hs Qhat' hQhat').1]
    exact subset_biUnion_of_mem _ (mem_range.mpr hc')
  have hQeq : Qhat' = Qhat := by
    by_contra hne
    have hs2 : 2 ≤ s := (mem_Icc.mp hs).1
    have hsk : s ≤ k' := by have := (mem_Icc.mp hs).2; omega
    exact Finset.disjoint_left.mp
      ((isPolyadicPartitionFamily_structure hFam' s hs2 hsk).1.1 Qhat' hQhat' Qhat hQhat hne)
      (hsub' hfC') (hsub hfC)
  subst hQeq
  have hceq : c' = c := by
    by_contra hne
    exact Finset.disjoint_left.mp
      ((hFam'U.2.2.2.2 s hs Qhat' hQhat').2 c' hc' c hc hne) hfC' hfC
  subst hceq
  exact hπ.symm

/-- Coarse crossing `m`-sets all of whose proper `s`-subsets (`2 ≤ s ≤ m - 1`) lie in
`goodLevelEdges` of the fine polyadic partition family `(P₁', cell', a')`. -/
noncomputable def goodSubsets {q : ℕ → ℕ}
    (P₁ P₁' : Finpartition (univ : Finset V))
    (cell' : ℕ → Finset (Finset V) → ℕ → Finset (Finset V))
    (a' : ℕ → ℕ) (χ : ∀ j, Finset V → Fin (q j))
    (π' : ∀ j, Finset (Finset V) → ℕ → Fin (q j)) (m : ℕ) : Finset (Finset V) := by
  classical
  exact (crossEdges P₁ m).filter fun e ↦
    ∀ s ∈ Icc 2 (m - 1), ∀ f ∈ e.powersetCard s, f ∈ goodLevelEdges P₁' cell' a' s (χ s) (π' s)

@[simp]
lemma mem_goodSubsets {q : ℕ → ℕ}
    {P₁ P₁' : Finpartition (univ : Finset V)}
    {cell' : ℕ → Finset (Finset V) → ℕ → Finset (Finset V)}
    {a' : ℕ → ℕ} {χ : ∀ j, Finset V → Fin (q j)}
    {π' : ∀ j, Finset (Finset V) → ℕ → Fin (q j)} {m : ℕ} {e : Finset V} :
    e ∈ goodSubsets P₁ P₁' cell' a' χ π' m ↔
      e ∈ crossEdges P₁ m ∧
      ∀ s ∈ Icc 2 (m - 1), ∀ f ∈ e.powersetCard s,
        f ∈ goodLevelEdges P₁' cell' a' s (χ s) (π' s) := by
  classical
  simp only [goodSubsets, mem_filter]

lemma goodSubsets_subset_crossEdges {q : ℕ → ℕ}
    (P₁ P₁' : Finpartition (univ : Finset V))
    (cell' : ℕ → Finset (Finset V) → ℕ → Finset (Finset V))
    (a' : ℕ → ℕ) (χ : ∀ j, Finset V → Fin (q j))
    (π' : ∀ j, Finset (Finset V) → ℕ → Fin (q j)) (m : ℕ) :
    goodSubsets P₁ P₁' cell' a' χ π' m ⊆ crossEdges P₁ m :=
  fun _ he ↦ (mem_goodSubsets.mp he).1

/-- Binomial extension bound on `crossEdges P₁ m \ goodSubsets` with zero non-crossing term. -/
lemma card_crossEdges_sdiff_goodSubsets_le {q : ℕ → ℕ}
    (P₁ P₁' : Finpartition (univ : Finset V))
    (cell' : ℕ → Finset (Finset V) → ℕ → Finset (Finset V))
    (a' : ℕ → ℕ) (χ : ∀ j, Finset V → Fin (q j))
    (π' : ∀ j, Finset (Finset V) → ℕ → Fin (q j)) {m : ℕ}
    {η' : ℕ → ℝ} (hη'0 : ∀ s ∈ Icc 2 (m - 1), 0 ≤ η' s)
    (hgood : ∀ s ∈ Icc 2 (m - 1),
      (#((univ : Finset V).powersetCard s \ goodLevelEdges P₁' cell' a' s (χ s) (π' s)) : ℝ) ≤
        η' s * ((Fintype.card V).choose s : ℝ)) :
    (#(crossEdges P₁ m \ goodSubsets P₁ P₁' cell' a' χ π' m) : ℝ) ≤
      (∑ s ∈ Icc 2 (m - 1), η' s * (m.choose s : ℝ)) * ((Fintype.card V).choose m : ℝ) := by
  let E_bad (s : ℕ) : Finset (Finset V) :=
    (univ : Finset V).powersetCard s \ goodLevelEdges P₁' cell' a' s (χ s) (π' s)
  have hsub : crossEdges P₁ m \ goodSubsets P₁ P₁' cell' a' χ π' m ⊆
      (Icc 2 (m - 1)).biUnion fun s ↦
        ((univ : Finset V).powersetCard m).filter fun e ↦ ∃ f ∈ E_bad s, f ⊆ e := by
    intro e he
    rcases mem_sdiff.mp he with ⟨heC, hnotG⟩
    have heP : e ∈ (univ : Finset V).powersetCard m := (mem_crossEdges.mp heC).1
    have hnot : ¬∀ s ∈ Icc 2 (m - 1), ∀ f ∈ e.powersetCard s,
        f ∈ goodLevelEdges P₁' cell' a' s (χ s) (π' s) :=
      fun h ↦ hnotG (mem_goodSubsets.mpr ⟨heC, h⟩)
    push Not at hnot
    obtain ⟨s, hs, f, hf, hfnot⟩ := hnot
    refine mem_biUnion.mpr ⟨s, hs, mem_filter.mpr ⟨heP, f, ?_, (mem_powersetCard.mp hf).1⟩⟩
    exact mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, (mem_powersetCard.mp hf).2⟩, hfnot⟩
  have hnat : #(crossEdges P₁ m \ goodSubsets P₁ P₁' cell' a' χ π' m) ≤
      ∑ s ∈ Icc 2 (m - 1),
        #(((univ : Finset V).powersetCard m).filter fun e ↦ ∃ f ∈ E_bad s, f ⊆ e) :=
    (card_le_card hsub).trans card_biUnion_le
  have hreal : (#(crossEdges P₁ m \ goodSubsets P₁ P₁' cell' a' χ π' m) : ℝ) ≤
      ∑ s ∈ Icc 2 (m - 1),
        (#(((univ : Finset V).powersetCard m).filter fun e ↦ ∃ f ∈ E_bad s, f ⊆ e) : ℝ) := by
    rw [← Nat.cast_sum]; exact_mod_cast hnat
  calc (#(crossEdges P₁ m \ goodSubsets P₁ P₁' cell' a' χ π' m) : ℝ)
      ≤ ∑ s ∈ Icc 2 (m - 1),
          (#(((univ : Finset V).powersetCard m).filter fun e ↦ ∃ f ∈ E_bad s, f ⊆ e) : ℝ) := hreal
    _ ≤ ∑ s ∈ Icc 2 (m - 1),
          η' s * (m.choose s : ℝ) * ((Fintype.card V).choose m : ℝ) :=
        sum_le_sum fun s hs ↦
          card_extensions_le_choose_mul (by have := (mem_Icc.mp hs).2; omega) sdiff_subset
            (hη'0 s hs) (hgood s hs)
    _ = (∑ s ∈ Icc 2 (m - 1), η' s * (m.choose s : ℝ)) * ((Fintype.card V).choose m : ℝ) :=
        (sum_mul _ _ _).symm

/-- Every `e ∈ polyadSupportedCliques P₁ m Phat` belongs to `partCrossEdges I m` for the part set
`I` returned by `exists_complex_of_nonempty_polyadSupportedCliques`. -/
private lemma polyadSupportedCliques_subset_partCrossEdges_of_eq {m : ℕ}
    {P₁ : Finpartition (univ : Finset V)} {cell : ℕ → Finset (Finset V) → ℕ → Finset (Finset V)}
    {a : ℕ → ℕ} (hm2 : 2 ≤ m) {Phat : Finset (Finset V)}
    (hPhat : Phat ∈ polyads P₁ cell a (m - 1))
    {I : Finset (Finset V)} (hI : I ∈ P₁.parts.powersetCard m)
    {C : Finset (Finset V) → Finset (Finset V)}
    (hC_sub : ∀ S ⊆ I, 2 ≤ #S → #S ≤ m - 1 → C S ⊆ partCrossEdges S #S)
    (hPhat_eq : Phat =
      if m = 2 then (I.biUnion id).powersetCard 1 else (I.powersetCard (m - 1)).biUnion C)
    (hne : (polyadSupportedCliques P₁ m Phat).Nonempty) :
    polyadSupportedCliques P₁ m Phat ⊆ partCrossEdges I m := by
  obtain ⟨I', hI', hsub'⟩ := polyadSupportedCliques_subset_partCrossEdges hm2 hPhat
  obtain ⟨e₀, he₀⟩ := hne
  have hIsub : I ⊆ P₁.parts := (mem_powersetCard.mp hI).1
  have hIcard : #I = m := (mem_powersetCard.mp hI).2
  have hIeq : I' = I := by
    have hpe := mem_partCrossEdges_partsOfEdge (mem_polyadSupportedCliques.mp he₀).2
    have hparts_eq : partsOfEdge P₁ e₀ = I := by
      by_cases hm_eq : m = 2
      · subst hm_eq
        simp only [hPhat_eq, ite_true, polyadSupportedCliques_two_eq_partCrossEdges hI] at he₀
        exact partsOfEdge_eq_of_mem_partCrossEdges hIsub he₀
      · simp only [hPhat_eq, hm_eq, ite_false] at he₀
        have hve : e₀ ⊆ I.biUnion id := fun v hv ↦ by
          have hcarde : #e₀ = m :=
            (mem_powersetCard.mp (mem_supportedCliques.mp
              (mem_polyadSupportedCliques.mp he₀).1).1).2
          obtain ⟨w, hw⟩ : (e₀.erase v).Nonempty := by
            rw [← card_pos, card_erase_of_mem hv, hcarde]; omega
          have hf : e₀.erase w ∈ e₀.powersetCard (m - 1) :=
            mem_powersetCard.mpr ⟨erase_subset w e₀,
              by rw [card_erase_of_mem (mem_erase.mp hw).2, hcarde]⟩
          rcases mem_biUnion.mp ((mem_supportedCliques.mp
            (mem_polyadSupportedCliques.mp he₀).1).2 hf) with ⟨T, hT, hCT⟩
          have hsubT := hC_sub T (mem_powersetCard.mp hT).1
            (by rw [(mem_powersetCard.mp hT).2]; omega)
            (le_of_eq (mem_powersetCard.mp hT).2) hCT
          have hvw : v ∈ e₀.erase w := mem_erase.mpr ⟨(mem_erase.mp hw).1.symm, hv⟩
          rcases mem_biUnion.mp ((mem_powersetCard.mp (mem_partCrossEdges.mp hsubT).1).1 hvw)
            with ⟨A, hAT, hvA⟩
          exact mem_biUnion.mpr ⟨A, (mem_powersetCard.mp hT).1 hAT, hvA⟩
        have hsub0 : partsOfEdge P₁ e₀ ⊆ I := fun A hA ↦ by
          rcases mem_partsOfEdge.mp hA with ⟨hAP, ⟨v, hv⟩⟩
          rcases mem_biUnion.mp (hve (mem_inter.mp hv).1) with ⟨B, hBI, hvB⟩
          rwa [P₁.eq_of_mem_parts hAP (hIsub hBI) (mem_inter.mp hv).2 hvB]
        exact eq_of_subset_of_card_le hsub0 (by rw [(mem_powersetCard.mp hpe.1).2, hIcard])
    exact (partsOfEdge_eq_of_mem_partCrossEdges (mem_powersetCard.mp hI').1
      (hsub' he₀)).symm.trans hparts_eq
  exact hIeq ▸ hsub'

/-- Unified coarse-fine polyad refinement theorem: if a fine `(m - 1)`-polyad `Qhat` meets
`goodSubsets` (where the fine colorings determine coarse cell indices at levels `2..m - 1`), then
1. EVERY `m`-clique in `K'_m(Qhat)` is a coarse crossing edge (`⊆ crossEdges P₁ m`), and
2. `K'_m(Qhat) ∩ goodSubsets` is completely contained in `K_m(Phat)` for some coarse `(m - 1)`-
   polyad `Phat`. -/
theorem coarse_polyad_refinement {k k' T m : ℕ} {q : ℕ → ℕ}
    {a a' : ℕ → ℕ} {P₁ P₁' : Finpartition (univ : Finset V)}
    {cell cell' : ℕ → Finset (Finset V) → ℕ → Finset (Finset V)}
    (hFam : IsPolyadicPartitionFamily k a P₁ cell)
    (hFam' : IsPolyadicPartitionFamily k' a' P₁' cell')
    (hT : 1 ≤ T) (ha : IsCanonVec k T a) (href : P₁' ≤ P₁)
    (hm2 : 2 ≤ m) (hmk : m ≤ k) (hmk' : m ≤ k')
    {χ : ∀ j, Finset V → Fin (q j)} {π' : ∀ j, Finset (Finset V) → ℕ → Fin (q j)}
    (hχ_cell : ∀ s ∈ Icc 2 (m - 1), ∀ f₁ f₂ : Finset V,
      χ s f₁ = χ s f₂ → cellIdx P₁ cell a T hT s f₁ = cellIdx P₁ cell a T hT s f₂)
    {Qhat : Finset (Finset V)} (hQhat : Qhat ∈ polyads P₁' cell' a' (m - 1))
    (hne : (polyadSupportedCliques P₁' m Qhat ∩
      goodSubsets P₁ P₁' cell' a' χ π' m).Nonempty) :
    polyadSupportedCliques P₁' m Qhat ⊆ crossEdges P₁ m ∧
    ∃ Phat ∈ polyads P₁ cell a (m - 1),
      polyadSupportedCliques P₁' m Qhat ∩ goodSubsets P₁ P₁' cell' a' χ π' m ⊆
        polyadSupportedCliques P₁ m Phat := by
  classical
  set Ωg := goodSubsets P₁ P₁' cell' a' χ π' m
  obtain ⟨e₀, he₀⟩ := hne
  have he₀Q : e₀ ∈ polyadSupportedCliques P₁' m Qhat := (mem_inter.mp he₀).1
  have he₀G : e₀ ∈ Ωg := (mem_inter.mp he₀).2
  have he₀C : e₀ ∈ crossEdges P₁ m := (mem_goodSubsets.mp he₀G).1
  -- Find the unique coarse `(m - 1)`-polyad `Phat` containing `e₀`.
  have hcov := (isPolyadicPartitionFamily_structure hFam m hm2 hmk).1.2
  rw [← hcov] at he₀C
  rcases mem_biUnion.mp he₀C with ⟨Phat, hPhat, he₀P⟩
  -- Extract fine and coarse complexes for `Qhat` and `Phat`.
  obtain ⟨I', hI', C', hC'_cell, hQhat_eq, hmem'_iff⟩ :=
    exists_complex_of_nonempty_polyadSupportedCliques hFam' hm2 hmk' hQhat ⟨e₀, he₀Q⟩
  obtain ⟨I, hI, C, hC_cell, hPhat_eq, hmem_iff⟩ :=
    exists_complex_of_nonempty_polyadSupportedCliques hFam hm2 hmk hPhat ⟨e₀, he₀P⟩
  have hI'sub : I' ⊆ P₁'.parts := (mem_powersetCard.mp hI').1
  have hI'card : #I' = m := (mem_powersetCard.mp hI').2
  have hIsub : I ⊆ P₁.parts := (mem_powersetCard.mp hI).1
  have hIcard : #I = m := (mem_powersetCard.mp hI).2
  have hQsubI' : polyadSupportedCliques P₁' m Qhat ⊆ partCrossEdges I' m :=
    polyadSupportedCliques_subset_partCrossEdges_of_eq hm2 hQhat hI'
      (fun S hS h2 hle ↦ (hC'_cell S hS h2 hle).2.2) hQhat_eq ⟨e₀, he₀Q⟩
  have hPsubI : polyadSupportedCliques P₁ m Phat ⊆ partCrossEdges I m :=
    polyadSupportedCliques_subset_partCrossEdges_of_eq hm2 hPhat hI
      (fun S hS h2 hle ↦ (hC_cell S hS h2 hle).2.2) hPhat_eq ⟨e₀, he₀P⟩
  have he₀I' : e₀ ∈ partCrossEdges I' m := hQsubI' he₀Q
  have he₀I : e₀ ∈ partCrossEdges I m := hPsubI he₀P
  -- Map each fine part `A' ∈ P₁'.parts` to its unique coarse superset `p A' ∈ P₁.parts`.
  let p (A' : Finset V) : Finset V :=
    if h : A' ∈ P₁'.parts then (href h).choose else ∅
  have hp_mem : ∀ A' ∈ P₁'.parts, p A' ∈ P₁.parts ∧ A' ⊆ p A' := fun A' hA' ↦ by
    simp only [p, hA', dite_true]
    exact (href hA').choose_spec
  -- Show `p` maps `I'` bijectively onto `I`.
  have hp_img_sub : I'.image p ⊆ I := fun A hA ↦ by
    rcases mem_image.mp hA with ⟨A', hA'I', rfl⟩
    have hA'P : A' ∈ P₁'.parts := hI'sub hA'I'
    obtain ⟨v, hv⟩ := card_pos.mp (by rw [(mem_partCrossEdges.mp he₀I').2 A' hA'I']; omega)
    have hve₀ : v ∈ e₀ := (mem_inter.mp hv).1
    have hvp : v ∈ p A' := (hp_mem A' hA'P).2 (mem_inter.mp hv).2
    have hparts : partsOfEdge P₁ e₀ = I := partsOfEdge_eq_of_mem_partCrossEdges hIsub he₀I
    rw [← hparts]
    exact mem_partsOfEdge.mpr ⟨(hp_mem A' hA'P).1, ⟨v, mem_inter.mpr ⟨hve₀, hvp⟩⟩⟩
  have hp_inj : Set.InjOn p (I' : Set (Finset V)) := fun A₁' h₁ A₂' h₂ hEq ↦ by
    by_contra hne'
    obtain ⟨v₁, hv₁⟩ := card_pos.mp (by rw [(mem_partCrossEdges.mp he₀I').2 A₁' h₁]; omega)
    obtain ⟨v₂, hv₂⟩ := card_pos.mp (by rw [(mem_partCrossEdges.mp he₀I').2 A₂' h₂]; omega)
    have hvne : v₁ ≠ v₂ := fun h ↦
      Finset.disjoint_left.mp (P₁'.disjoint (hI'sub h₁) (hI'sub h₂) hne')
        (mem_inter.mp hv₁).2 (h ▸ (mem_inter.mp hv₂).2)
    have h1p : v₁ ∈ e₀ ∩ p A₁' :=
      mem_inter.mpr ⟨(mem_inter.mp hv₁).1, (hp_mem A₁' (hI'sub h₁)).2 (mem_inter.mp hv₁).2⟩
    have h2p : v₂ ∈ e₀ ∩ p A₁' :=
      mem_inter.mpr ⟨(mem_inter.mp hv₂).1, hEq ▸ (hp_mem A₂' (hI'sub h₂)).2 (mem_inter.mp hv₂).2⟩
    have hcard1 : #(e₀ ∩ p A₁') = 1 :=
      (mem_partCrossEdges.mp he₀I).2 (p A₁') (hp_img_sub (mem_image_of_mem p h₁))
    have h2le : 2 ≤ #(e₀ ∩ p A₁') := by
      rw [← card_pair hvne]
      exact card_le_card (insert_subset h1p (singleton_subset_iff.mpr h2p))
    omega
  have hp_img_eq : I'.image p = I :=
    eq_of_subset_of_card_le hp_img_sub (by rw [card_image_of_injOn hp_inj, hI'card, hIcard])
  -- Key projection property: for every `e ∈ partCrossEdges I' m`, `e ∈ partCrossEdges I m`
  -- and `e ∩ (S'.image p).biUnion id = e ∩ S'.biUnion id` for all `S' ⊆ I'`.
  have hinter_eq : ∀ e ∈ partCrossEdges I' m, ∀ S' ⊆ I',
      e ∩ (S'.image p).biUnion id = e ∩ S'.biUnion id := fun e heI' S' hS' ↦ by
    ext v
    simp only [mem_inter, mem_biUnion, mem_image, id_eq]
    constructor
    · rintro ⟨hve, ⟨A, ⟨A', hA'S', rfl⟩, hvA⟩⟩
      rcases mem_biUnion.mp ((mem_powersetCard.mp (mem_partCrossEdges.mp heI').1).1 hve)
        with ⟨B', hB'I', hvB'⟩
      have hpEq : p B' = p A' :=
        P₁.eq_of_mem_parts (hp_mem B' (hI'sub hB'I')).1 (hp_mem A' (hI'sub (hS' hA'S'))).1
          ((hp_mem B' (hI'sub hB'I')).2 hvB') hvA
      have hBA : B' = A' := hp_inj hB'I' (hS' hA'S') hpEq
      subst hBA
      exact ⟨hve, B', hA'S', hvB'⟩
    · rintro ⟨hve, ⟨A', hA'S', hvA'⟩⟩
      exact ⟨hve, p A', ⟨A', hA'S', rfl⟩, (hp_mem A' (hI'sub (hS' hA'S'))).2 hvA'⟩
  have hpart_I : ∀ e ∈ partCrossEdges I' m, e ∈ partCrossEdges I m := fun e heI' ↦ by
    refine mem_partCrossEdges.mpr ⟨mem_powersetCard.mpr ⟨fun v hv ↦ ?_,
      (mem_powersetCard.mp (mem_partCrossEdges.mp heI').1).2⟩, fun A hAI ↦ ?_⟩
    · rcases mem_biUnion.mp ((mem_powersetCard.mp (mem_partCrossEdges.mp heI').1).1 hv)
        with ⟨A', hA'I', hvA'⟩
      exact mem_biUnion.mpr ⟨p A', hp_img_sub (mem_image_of_mem p hA'I'),
        (hp_mem A' (hI'sub hA'I')).2 hvA'⟩
    · rw [← hp_img_eq] at hAI
      rcases mem_image.mp hAI with ⟨A', hA'I', rfl⟩
      have hsing := hinter_eq e heI' {A'} (singleton_subset_iff.mpr hA'I')
      simp only [image_singleton, singleton_biUnion, id_eq] at hsing
      rw [hsing]
      exact (mem_partCrossEdges.mp heI').2 A' hA'I'
  -- Part 1: every `e ∈ K'_m(Qhat)` lies in `crossEdges P₁ m`.
  refine ⟨fun e he ↦ partCrossEdges_subset_crossEdges hIsub m (hpart_I e (hQsubI' he)),
    Phat, hPhat, fun e he ↦ ?_⟩
  -- Part 2: show `e ∈ K_m(Phat)` for every `e ∈ K'_m(Qhat) ∩ Ωg`.
  have heQ : e ∈ polyadSupportedCliques P₁' m Qhat := (mem_inter.mp he).1
  have heG : e ∈ Ωg := (mem_inter.mp he).2
  have heI' : e ∈ partCrossEdges I' m := hQsubI' heQ
  have heI : e ∈ partCrossEdges I m := hpart_I e heI'
  have he_in_C' : ∀ S' ⊆ I', 2 ≤ #S' → #S' ≤ m - 1 → e ∩ S'.biUnion id ∈ C' S' := by
    have hiff := (hmem'_iff I' Subset.rfl (by omega) (by omega) e
      (by simpa only [hI'card] using heI')).mp (by simpa only [hI'card, ← hQhat_eq] using heQ)
    intro S' hS' h2 hle
    exact hiff S' hS' h2 (by omega)
  have he₀_in_C' : ∀ S' ⊆ I', 2 ≤ #S' → #S' ≤ m - 1 → e₀ ∩ S'.biUnion id ∈ C' S' := by
    have hiff := (hmem'_iff I' Subset.rfl (by omega) (by omega) e₀
      (by simpa only [hI'card] using he₀I')).mp (by simpa only [hI'card, ← hQhat_eq] using he₀Q)
    intro S' hS' h2 hle
    exact hiff S' hS' h2 (by omega)
  have he₀_in_C : ∀ S ⊆ I, 2 ≤ #S → #S ≤ m - 1 → e₀ ∩ S.biUnion id ∈ C S := by
    have hiff := (hmem_iff I Subset.rfl (by omega) (by omega) e₀
      (by simpa only [hIcard] using he₀I)).mp (by simpa only [hIcard, ← hPhat_eq] using he₀P)
    intro S hS h2 hle
    exact hiff S hS h2 (by omega)
  -- Strong induction on `s = #S` (`2 ≤ s ≤ m - 1`) proving `e ∩ S.biUnion id ∈ C S`.
  have hInd : ∀ s, 2 ≤ s → s ≤ m - 1 → ∀ S ⊆ I, #S = s → e ∩ S.biUnion id ∈ C S := by
    intro s
    induction s using Nat.strong_induction_on with
    | ind s ih =>
      intro hs2 hsm S hSI hScard
      let S' : Finset (Finset V) := I'.filter fun A' ↦ p A' ∈ S
      have hS'sub : S' ⊆ I' := filter_subset _ _
      have hS'img : S'.image p = S := by
        ext A; simp only [mem_image, S', mem_filter]
        constructor
        · rintro ⟨A', ⟨_, hA'S⟩, rfl⟩; exact hA'S
        · intro hAS
          have hAI : A ∈ I'.image p := hp_img_eq.symm ▸ hSI hAS
          rcases mem_image.mp hAI with ⟨A', hA'I', rfl⟩
          exact ⟨A', ⟨hA'I', hAS⟩, rfl⟩
      have hS'card : #S' = s := by
        rw [← hScard, ← hS'img, card_image_of_injOn (hp_inj.mono hS'sub)]
      -- Set `f = e ∩ S.biUnion id` and `f₀ = e₀ ∩ S.biUnion id`.
      set f := e ∩ S.biUnion id
      set f₀ := e₀ ∩ S.biUnion id
      have hf_eq : f = e ∩ S'.biUnion id := by
        dsimp only [f]; rw [← hS'img]; exact hinter_eq e heI' S' hS'sub
      have hf₀_eq : f₀ = e₀ ∩ S'.biUnion id := by
        dsimp only [f₀]; rw [← hS'img]; exact hinter_eq e₀ he₀I' S' hS'sub
      -- By IH on proper subsets `T ⊂ S`, `f ∈ polyadSupportedCliques P₁ s PhatS`.
      have hf_S : f ∈ partCrossEdges S #S := inter_biUnion_mem_partCrossEdges hIsub hSI heI
      have hf_K : f ∈ polyadSupportedCliques P₁ #S
          (if #S = 2 then (S.biUnion id).powersetCard 1
            else (S.powersetCard (#S - 1)).biUnion C) := by
        refine (hmem_iff S hSI (by omega) (by omega) f hf_S).mpr fun T hTS hT2 hTle ↦ ?_
        have hTf : f ∩ T.biUnion id = e ∩ T.biUnion id := by
          rw [inter_assoc, inter_eq_right.mpr (biUnion_subset_biUnion_of_subset_left id hTS)]
        rw [hTf]
        exact ih #T (by omega) hT2 (by omega) T (hTS.trans hSI) rfl
      -- Both `f` and `f₀` lie in the SAME fine cell `C' S'` and in `goodLevelEdges` at level `s`.
      have hC'cell := hC'_cell S' hS'sub (by omega) (by omega)
      rcases hC'cell.2.1 with ⟨c', hc', hC'eq⟩
      have hf_C' : f ∈ C' S' := by rw [hf_eq]; exact he_in_C' S' hS'sub (by omega) (by omega)
      have hf₀_C' : f₀ ∈ C' S' := by rw [hf₀_eq]; exact he₀_in_C' S' hS'sub (by omega) (by omega)
      have hf_card : #f = s := by
        rw [(mem_powersetCard.mp (mem_partCrossEdges.mp hf_S).1).2, hScard]
      have hf₀_S : f₀ ∈ partCrossEdges S #S := inter_biUnion_mem_partCrossEdges hIsub hSI he₀I
      have hf₀_card : #f₀ = s := by
        rw [(mem_powersetCard.mp (mem_partCrossEdges.mp hf₀_S).1).2, hScard]
      have hsIcc : s ∈ Icc 2 (m - 1) := mem_Icc.mpr ⟨hs2, hsm⟩
      have hf_good : f ∈ goodLevelEdges P₁' cell' a' s (χ s) (π' s) :=
        (mem_goodSubsets.mp heG).2 s hsIcc f (mem_powersetCard.mpr ⟨inter_subset_left, hf_card⟩)
      have hf₀_good : f₀ ∈ goodLevelEdges P₁' cell' a' s (χ s) (π' s) :=
        (mem_goodSubsets.mp he₀G).2 s hsIcc f₀ (mem_powersetCard.mpr ⟨inter_subset_left, hf₀_card⟩)
      set QhatS' := if #S' = 2 then (S'.biUnion id).powersetCard 1
        else (S'.powersetCard (#S' - 1)).biUnion C'
      have hQhatS' : QhatS' ∈ polyads P₁' cell' a' (s - 1) := by
        simpa only [hS'card] using hC'cell.1
      have hc'_s : c' < a' s := by simpa only [hS'card] using hc'
      have hC'eq_s : C' S' = cell' s QhatS' c' := by simpa only [hS'card] using hC'eq
      have hs_k' : s ∈ Icc 2 (k' - 1) := mem_Icc.mpr ⟨hs2, by omega⟩
      have hχf := color_eq_label_of_mem_goodLevelEdges hFam' hs_k' hQhatS' hc'_s
        (hC'eq_s ▸ hf_C') hf_good
      have hχf₀ := color_eq_label_of_mem_goodLevelEdges hFam' hs_k' hQhatS' hc'_s
        (hC'eq_s ▸ hf₀_C') hf₀_good
      have hidx_eq := hχ_cell s hsIcc f f₀ (hχf.trans hχf₀.symm)
      -- Deduce `f ∈ C S` via `mem_cell_of_cellIdx_eq`.
      have hCcell := hC_cell S hSI (by omega) (by omega)
      rcases hCcell.2.1 with ⟨c₀, hc₀, hCeq⟩
      set PhatS := if #S = 2 then (S.biUnion id).powersetCard 1
        else (S.powersetCard (#S - 1)).biUnion C
      have hPhatS : PhatS ∈ polyads P₁ cell a (s - 1) := by simpa only [hScard] using hCcell.1
      have hc₀_s : c₀ < a s := by simpa only [hScard] using hc₀
      have hCeq_s : C S = cell s PhatS c₀ := by simpa only [hScard] using hCeq
      have hs_k : s ∈ Icc 2 (k - 1) := mem_Icc.mpr ⟨hs2, by omega⟩
      have hf₀_cell : f₀ ∈ cell s PhatS c₀ := hCeq_s ▸ he₀_in_C S hSI (by omega) (by omega)
      have hidx_f₀ := cellIdx_eq_of_mem_cell hFam hT ha hs_k hPhatS hc₀_s hf₀_cell
      have hidx_f : (cellIdx P₁ cell a T hT s f).val = c₀ :=
          (congrArg Fin.val hidx_eq).trans hidx_f₀
      rw [hCeq_s]
      exact mem_cell_of_cellIdx_eq hFam hT ha hs_k hPhatS (by simpa only [hScard] using hf_K) hidx_f
  -- Assemble `e ∈ K_m(Phat)` via `hmem_iff`.
  have heP' := (hmem_iff I Subset.rfl (by omega) (by omega) e
    (by simpa only [hIcard] using heI)).mpr fun T hTI hT2 hTle ↦
      hInd #T hT2 (by omega) T hTI rfl
  simpa only [hIcard, ← hPhat_eq] using heP'

/-- Witness-splitting corollary: for `3 ≤ m`, if the fine coloring `χ (m - 1)` also determines
membership in every subpolyad `Q i ⊆ Phat` (`i : Fin r`), then for every fine `(m - 1)`-polyad
`Qhat` whose `goodSubsets`-restriction lies in `K_m(Phat)`, that restriction is either completely
contained in `U = ⋃ i, K_m(Q i)` or completely disjoint from `U`. -/
theorem coarse_polyad_witness_split {k' m r : ℕ} {q : ℕ → ℕ}
    {a' : ℕ → ℕ} {P₁ P₁' : Finpartition (univ : Finset V)}
    {cell' : ℕ → Finset (Finset V) → ℕ → Finset (Finset V)}
    (hFam' : IsPolyadicPartitionFamily k' a' P₁' cell')
    (hm3 : 3 ≤ m) (hmk' : m ≤ k')
    {χ : ∀ j, Finset V → Fin (q j)} {π' : ∀ j, Finset (Finset V) → ℕ → Fin (q j)}
    {Q : Fin r → Finset (Finset V)}
    (hχ_wit : ∀ f₁ f₂ : Finset V, χ (m - 1) f₁ = χ (m - 1) f₂ →
      ∀ i : Fin r, (f₁ ∈ Q i ↔ f₂ ∈ Q i))
    {Qhat : Finset (Finset V)} (hQhat : Qhat ∈ polyads P₁' cell' a' (m - 1)) :
    let Cg := polyadSupportedCliques P₁' m Qhat ∩ goodSubsets P₁ P₁' cell' a' χ π' m
    let U := (univ : Finset (Fin r)).biUnion fun i ↦ polyadSupportedCliques P₁ m (Q i)
    Cg ⊆ U ∨ Disjoint Cg U := by
  classical
  dsimp only
  set Cg := polyadSupportedCliques P₁' m Qhat ∩ goodSubsets P₁ P₁' cell' a' χ π' m
  set U := (univ : Finset (Fin r)).biUnion fun i ↦ polyadSupportedCliques P₁ m (Q i)
  by_cases hne : Cg.Nonempty
  · obtain ⟨e₀, he₀⟩ := hne
    have he₀Q : e₀ ∈ polyadSupportedCliques P₁' m Qhat := (mem_inter.mp he₀).1
    obtain ⟨I', hI', C', hC'_cell, hQhat_eq, hmem'_iff⟩ :=
      exists_complex_of_nonempty_polyadSupportedCliques hFam' (by omega) hmk' hQhat ⟨e₀, he₀Q⟩
    have hI'sub : I' ⊆ P₁'.parts := (mem_powersetCard.mp hI').1
    have hI'card : #I' = m := (mem_powersetCard.mp hI').2
    have hQsubI' : polyadSupportedCliques P₁' m Qhat ⊆ partCrossEdges I' m :=
      polyadSupportedCliques_subset_partCrossEdges_of_eq (by omega) hQhat hI'
        (fun S hS h2 hle ↦ (hC'_cell S hS h2 hle).2.2) hQhat_eq ⟨e₀, he₀Q⟩
    -- Any two cliques `e₁, e₂ ∈ Cg` agree on membership in `K_m(Q i)` for every `i : Fin r`.
    have hequiv : ∀ e₁ ∈ Cg, ∀ e₂ ∈ Cg, ∀ i : Fin r,
        e₁ ∈ polyadSupportedCliques P₁ m (Q i) → e₂ ∈ polyadSupportedCliques P₁ m (Q i) := by
      intro e₁ he₁ e₂ he₂ i h1
      have he₁Q : e₁ ∈ polyadSupportedCliques P₁' m Qhat := (mem_inter.mp he₁).1
      have he₁G : e₁ ∈ goodSubsets P₁ P₁' cell' a' χ π' m := (mem_inter.mp he₁).2
      have he₂Q : e₂ ∈ polyadSupportedCliques P₁' m Qhat := (mem_inter.mp he₂).1
      have he₂G : e₂ ∈ goodSubsets P₁ P₁' cell' a' χ π' m := (mem_inter.mp he₂).2
      have he₁I' : e₁ ∈ partCrossEdges I' m := hQsubI' he₁Q
      have he₂I' : e₂ ∈ partCrossEdges I' m := hQsubI' he₂Q
      have he₂C : e₂ ∈ crossEdges P₁ m := (mem_goodSubsets.mp he₂G).1
      refine mem_polyadSupportedCliques.mpr ⟨mem_supportedCliques.mpr
        ⟨(mem_crossEdges.mp he₂C).1, fun f₂ hf₂ ↦ ?_⟩, he₂C⟩
      obtain ⟨J', hJ', rfl⟩ := exists_subset_parts_of_mem_powersetCard hI'sub he₂I' hf₂
      have hJ'sub : J' ⊆ I' := (mem_powersetCard.mp hJ').1
      have hJ'card : #J' = m - 1 := (mem_powersetCard.mp hJ').2
      set f₁ := e₁ ∩ J'.biUnion id
      set f₂' := e₂ ∩ J'.biUnion id
      have hf₁_part := inter_biUnion_mem_partCrossEdges hI'sub hJ'sub he₁I'
      have hf₁_e₁ : f₁ ∈ e₁.powersetCard (m - 1) :=
        mem_powersetCard.mpr ⟨inter_subset_left,
          by rw [(mem_powersetCard.mp (mem_partCrossEdges.mp hf₁_part).1).2, hJ'card]⟩
      have hf₁_Qi : f₁ ∈ Q i :=
        (mem_supportedCliques.mp (mem_polyadSupportedCliques.mp h1).1).2 hf₁_e₁
      -- Both `f₁` and `f₂'` lie in `C' J'` and in `goodLevelEdges` at level `m - 1`.
      have hC'cell := hC'_cell J' hJ'sub (by omega) (by omega)
      rcases hC'cell.2.1 with ⟨c', hc', hC'eq⟩
      have hiff1 := (hmem'_iff I' Subset.rfl (by omega) (by omega) e₁
        (by simpa only [hI'card] using he₁I')).mp (by simpa only [hI'card, ← hQhat_eq] using he₁Q)
      have hiff2 := (hmem'_iff I' Subset.rfl (by omega) (by omega) e₂
        (by simpa only [hI'card] using he₂I')).mp (by simpa only [hI'card, ← hQhat_eq] using he₂Q)
      have hf₁_C' : f₁ ∈ C' J' := hiff1 J' hJ'sub (by omega) (by omega)
      have hf₂_C' : f₂' ∈ C' J' := hiff2 J' hJ'sub (by omega) (by omega)
      have hm1_Icc : m - 1 ∈ Icc 2 (m - 1) := mem_Icc.mpr ⟨by omega, le_rfl⟩
      have hm1_k' : m - 1 ∈ Icc 2 (k' - 1) := mem_Icc.mpr ⟨by omega, by omega⟩
      have hf₁_G : f₁ ∈ goodLevelEdges P₁' cell' a' (m - 1) (χ (m - 1)) (π' (m - 1)) :=
        (mem_goodSubsets.mp he₁G).2 (m - 1) hm1_Icc f₁ hf₁_e₁
      have hf₂_G : f₂' ∈ goodLevelEdges P₁' cell' a' (m - 1) (χ (m - 1)) (π' (m - 1)) :=
        (mem_goodSubsets.mp he₂G).2 (m - 1) hm1_Icc f₂' hf₂
      set QhatJ' := if #J' = 2 then (J'.biUnion id).powersetCard 1
        else (J'.powersetCard (#J' - 1)).biUnion C'
      have hQhatJ' : QhatJ' ∈ polyads P₁' cell' a' (m - 1 - 1) := by
        simpa only [hJ'card] using hC'cell.1
      have hc'_m1 : c' < a' (m - 1) := by simpa only [hJ'card] using hc'
      have hC'eq_m1 : C' J' = cell' (m - 1) QhatJ' c' := by simpa only [hJ'card] using hC'eq
      have hχ1 := color_eq_label_of_mem_goodLevelEdges hFam' hm1_k' hQhatJ' hc'_m1
        (hC'eq_m1 ▸ hf₁_C') hf₁_G
      have hχ2 := color_eq_label_of_mem_goodLevelEdges hFam' hm1_k' hQhatJ' hc'_m1
        (hC'eq_m1 ▸ hf₂_C') hf₂_G
      exact (hχ_wit f₁ f₂' (hχ1.trans hχ2.symm) i).mp hf₁_Qi
    by_cases he₀U : e₀ ∈ U
    · left
      intro e he
      rcases mem_biUnion.mp he₀U with ⟨i, _, hi⟩
      exact mem_biUnion.mpr ⟨i, mem_univ i, hequiv e₀ he₀ e he i hi⟩
    · right
      refine Finset.disjoint_left.mpr fun e he heU ↦ he₀U ?_
      rcases mem_biUnion.mp heU with ⟨i, _, hi⟩
      exact mem_biUnion.mpr ⟨i, mem_univ i, hequiv e he e₀ he₀ i hi⟩
  · left
    rw [not_nonempty_iff_eq_empty.mp hne]
    exact empty_subset _

end CoarseFineRefinement

/-! ### Unified Gluing Intersection Identity and Gluing Regularity Lemma -/

section GluingRegularity

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Unified gluing intersection identity covering both `j = 2` and `j ≥ 3` whenever `P₁' ≤ P₁`
and `K'_j(Qhat) ∩ K_j(Phat)` is nonempty. -/
lemma polyadSupportedCliques_inter_of_refines {P₁ P₁' : Finpartition (univ : Finset V)}
    {cell cell' : ℕ → Finset (Finset V) → ℕ → Finset (Finset V)} {a a' : ℕ → ℕ}
    (href : P₁' ≤ P₁) {j : ℕ} (hj : 2 ≤ j)
    {Phat Q Qhat : Finset (Finset V)}
    (hPhat : Phat ∈ polyads P₁ cell a (j - 1))
    (hQhat : Qhat ∈ polyads P₁' cell' a' (j - 1))
    (hQ : Q ⊆ Phat)
    (hne : (polyadSupportedCliques P₁' j Qhat ∩ polyadSupportedCliques P₁ j Phat).Nonempty) :
    polyadSupportedCliques P₁ j Q ∩ polyadSupportedCliques P₁' j Qhat =
      polyadSupportedCliques P₁' j (Q ∩ Qhat) := by
  by_cases hj3 : 3 ≤ j
  · exact polyadSupportedCliques_inter_ge_three hj3 hPhat hQ
  · have hj2 : j = 2 := by omega
    subst hj2
    rw [show 2 - 1 = 1 from rfl, polyads_one] at hPhat hQhat
    rcases mem_image.mp hPhat with ⟨I, hI, rfl⟩
    rcases mem_image.mp hQhat with ⟨I', hI', rfl⟩
    obtain ⟨A, B, hAB, rfl⟩ := card_eq_two.mp (mem_powersetCard.mp hI).2
    obtain ⟨A', B', hA'B', rfl⟩ := card_eq_two.mp (mem_powersetCard.mp hI').2
    have hA : A ∈ P₁.parts := (mem_powersetCard.mp hI).1 (mem_insert_self A {B})
    have hB : B ∈ P₁.parts := (mem_powersetCard.mp hI).1 (mem_insert_of_mem (mem_singleton_self B))
    have hA' : A' ∈ P₁'.parts := (mem_powersetCard.mp hI').1 (mem_insert_self A' {B'})
    have hB' : B' ∈ P₁'.parts :=
      (mem_powersetCard.mp hI').1 (mem_insert_of_mem (mem_singleton_self B'))
    have hbiI : ({A, B} : Finset (Finset V)).biUnion id = A ∪ B := by simp
    have hbiI' : ({A', B'} : Finset (Finset V)).biUnion id = A' ∪ B' := by simp
    obtain ⟨e₀, he₀⟩ := hne
    have he₀' : e₀ ∈ partCrossEdges {A', B'} 2 := by
      rw [← polyadSupportedCliques_two_eq_partCrossEdges hI']; exact (mem_inter.mp he₀).1
    have he₀P : e₀ ∈ partCrossEdges {A, B} 2 := by
      rw [← polyadSupportedCliques_two_eq_partCrossEdges hI]; exact (mem_inter.mp he₀).2
    obtain ⟨u, hu⟩ := card_pos.mp (by rw [(mem_partCrossEdges.mp he₀').2 A' (by simp)]; omega)
    obtain ⟨v, hv⟩ := card_pos.mp (by rw [(mem_partCrossEdges.mp he₀').2 B' (by simp)]; omega)
    have huv : u ≠ v := fun h ↦
      Finset.disjoint_left.mp (P₁'.disjoint hA' hB' hA'B')
        (mem_inter.mp hu).2 (h ▸ (mem_inter.mp hv).2)
    have huAB : u ∈ A ∪ B := by
      rw [← hbiI]
      exact (mem_powersetCard.mp (mem_partCrossEdges.mp he₀P).1).1 (mem_inter.mp hu).1
    have hvAB : v ∈ A ∪ B := by
      rw [← hbiI]
      exact (mem_powersetCard.mp (mem_partCrossEdges.mp he₀P).1).1 (mem_inter.mp hv).1
    obtain ⟨CA, hCA, hA'CA⟩ := href hA'
    obtain ⟨CB, hCB, hB'CB⟩ := href hB'
    have hnot_same : ∀ C ∈ ({A, B} : Finset (Finset V)), u ∈ C → v ∈ C → False :=
      fun C hC huC hvC ↦ by
        have h1 := (mem_partCrossEdges.mp he₀P).2 C hC
        have h2 : 2 ≤ #(e₀ ∩ C) := by
          rw [← card_pair huv]
          exact card_le_card (insert_subset (mem_inter.mpr ⟨(mem_inter.mp hu).1, huC⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_inter.mp hv).1, hvC⟩)))
        omega
    rw [hbiI']
    rcases mem_union.mp huAB with huA | huB <;> rcases mem_union.mp hvAB with hvA | hvB
    · exact (hnot_same A (by simp) huA hvA).elim
    · have hA'A : A' ⊆ A := by
        rwa [P₁.eq_of_mem_parts hCA hA (hA'CA (mem_inter.mp hu).2) huA] at hA'CA
      have hB'B : B' ⊆ B := by
        rwa [P₁.eq_of_mem_parts hCB hB (hB'CB (mem_inter.mp hv).2) hvB] at hB'CB
      exact polyadSupportedCliques_inter_two hA hB hAB hA' hB' hA'A hB'B
    · have hA'B : A' ⊆ B := by
        rwa [P₁.eq_of_mem_parts hCA hB (hA'CA (mem_inter.mp hu).2) huB] at hA'CA
      have hB'A : B' ⊆ A := by
        rwa [P₁.eq_of_mem_parts hCB hA (hB'CB (mem_inter.mp hv).2) hvA] at hB'CB
      rw [union_comm A' B']
      exact polyadSupportedCliques_inter_two hA hB hAB hB' hA' hB'A hA'B
    · exact (hnot_same B (by simp) huB hvB).elim

/-- Gluing Regularity Lemma: if `C_glued ⊆ K_j(Phat)` agrees on every fine polyad `Qhat ∈ GoodQ`
with an `(ε_fine, 1 / L, 1)`-regular subset `C_piece Qhat ⊆ K'_j(Qhat)`, and the uncovered portion
of `K_j(Phat)` and the total overshoot of `GoodQ` are each at most `ε_bad * #K_j(Phat)` with
`ε_fine * (1 + ε_bad) + ε_bad ≤ δ_target ^ 2`, then `C_glued` is `(δ_target, 1 / L, 1)`-regular on
`Phat`. -/
theorem isPolyadRegular_of_glue {P₁ P₁' : Finpartition (univ : Finset V)}
    {cell cell' : ℕ → Finset (Finset V) → ℕ → Finset (Finset V)} {a a' : ℕ → ℕ}
    (href : P₁' ≤ P₁) {j L : ℕ} (hj : 2 ≤ j) (hL : 1 ≤ L)
    {ε_fine ε_bad δ_target : ℝ}
    (hεf : 0 ≤ ε_fine) (hδ0 : 0 < δ_target)
    (hparam : ε_fine * (1 + ε_bad) + ε_bad ≤ δ_target ^ 2)
    {Phat : Finset (Finset V)} (hPhat : Phat ∈ polyads P₁ cell a (j - 1))
    {GoodQ : Finset (Finset (Finset V))}
    (hGoodQ_sub : GoodQ ⊆ polyads P₁' cell' a' (j - 1))
    (hdisjQ : (GoodQ : Set (Finset (Finset V))).PairwiseDisjoint (polyadSupportedCliques P₁' j))
    (hneQ : ∀ Qhat ∈ GoodQ,
      (polyadSupportedCliques P₁' j Qhat ∩ polyadSupportedCliques P₁ j Phat).Nonempty)
    (C_piece : Finset (Finset V) → Finset (Finset V))
    (hpiece_reg : ∀ Qhat ∈ GoodQ,
      IsPolyadRegular P₁' j ε_fine (1 / (L : ℝ)) 1 (C_piece Qhat) Qhat)
    {C_glued : Finset (Finset V)}
    (hglued_agree : ∀ Qhat ∈ GoodQ,
      ∀ e ∈ polyadSupportedCliques P₁' j Qhat ∩ polyadSupportedCliques P₁ j Phat,
        e ∈ C_glued ↔ e ∈ C_piece Qhat)
    (hmiss : (#(polyadSupportedCliques P₁ j Phat \
        GoodQ.biUnion (polyadSupportedCliques P₁' j)) : ℝ) ≤
      ε_bad * (#(polyadSupportedCliques P₁ j Phat) : ℝ))
    (hover : (∑ Qhat ∈ GoodQ,
        (#(polyadSupportedCliques P₁' j Qhat \ polyadSupportedCliques P₁ j Phat) : ℝ)) ≤
      ε_bad * (#(polyadSupportedCliques P₁ j Phat) : ℝ)) :
    IsPolyadRegular P₁ j δ_target (1 / (L : ℝ)) 1 C_glued Phat := by
  rw [isPolyadRegular_one_iff]
  intro Q hQ hKQ_pos hKQ_big
  set d : ℝ := 1 / (L : ℝ)
  set KP := polyadSupportedCliques P₁ j Phat
  set KQ := polyadSupportedCliques P₁ j Q
  set U := GoodQ.biUnion (polyadSupportedCliques P₁' j)
  have hKQ_sub : KQ ⊆ KP := polyadSupportedCliques_mono hQ
  have hd0 : 0 ≤ d := by positivity
  have hd1 : d ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hL) (by positivity)
  have hKQ_posR : (0 : ℝ) < (#KQ : ℝ) := Nat.cast_pos.mpr hKQ_pos
  -- Decompose `C_glued ∩ KQ` and `KQ` across `GoodQ` plus the uncovered part `\ U`.
  have hinter_Q : ∀ Qhat ∈ GoodQ,
      KQ ∩ polyadSupportedCliques P₁' j Qhat = polyadSupportedCliques P₁' j (Q ∩ Qhat) :=
    fun Qhat hQhat ↦ polyadSupportedCliques_inter_of_refines href hj hPhat (hGoodQ_sub hQhat) hQ
      (hneQ Qhat hQhat)
  have hcard_CQ : (#(C_glued ∩ KQ) : ℝ) =
      (∑ Qhat ∈ GoodQ, (#(C_piece Qhat ∩ polyadSupportedCliques P₁' j (Q ∩ Qhat)) : ℝ)) +
        (#((C_glued ∩ KQ) \ U) : ℝ) := by
    have hsplit : #(C_glued ∩ KQ) = #((C_glued ∩ KQ) ∩ U) + #((C_glued ∩ KQ) \ U) := by
      rw [add_comm, card_sdiff_add_card_inter]
    have hbi : (C_glued ∩ KQ) ∩ U =
        GoodQ.biUnion fun Qhat ↦ C_piece Qhat ∩ polyadSupportedCliques P₁' j (Q ∩ Qhat) := by
      ext e
      simp only [mem_inter, mem_biUnion, U]
      constructor
      · rintro ⟨⟨heC, heQ⟩, ⟨Qhat, hQhat, heQh⟩⟩
        refine ⟨Qhat, hQhat, (hglued_agree Qhat hQhat e
          (mem_inter.mpr ⟨heQh, hKQ_sub heQ⟩)).mp heC, ?_⟩
        rw [← hinter_Q Qhat hQhat]
        exact mem_inter.mpr ⟨heQ, heQh⟩
      · rintro ⟨Qhat, hQhat, heP, heI⟩
        rw [← hinter_Q Qhat hQhat] at heI
        rcases mem_inter.mp heI with ⟨heQ, heQh⟩
        exact ⟨⟨(hglued_agree Qhat hQhat e (mem_inter.mpr ⟨heQh, hKQ_sub heQ⟩)).mpr heP, heQ⟩,
          ⟨Qhat, hQhat, heQh⟩⟩
    have hdisjC : (GoodQ : Set (Finset (Finset V))).PairwiseDisjoint
        fun Qhat ↦ C_piece Qhat ∩ polyadSupportedCliques P₁' j (Q ∩ Qhat) :=
      fun Q₁ h₁ Q₂ h₂ hne ↦
        (hdisjQ h₁ h₂ hne).mono
          (inter_subset_right.trans (polyadSupportedCliques_mono inter_subset_right))
          (inter_subset_right.trans (polyadSupportedCliques_mono inter_subset_right))
    rw [hsplit, hbi, card_biUnion hdisjC, Nat.cast_add, Nat.cast_sum]
  have hcard_KQ : (#KQ : ℝ) =
      (∑ Qhat ∈ GoodQ, (#(polyadSupportedCliques P₁' j (Q ∩ Qhat)) : ℝ)) + (#(KQ \ U) : ℝ) := by
    have hsplit : #KQ = #(KQ ∩ U) + #(KQ \ U) := by
      rw [add_comm, card_sdiff_add_card_inter]
    have hbi : KQ ∩ U = GoodQ.biUnion fun Qhat ↦ polyadSupportedCliques P₁' j (Q ∩ Qhat) := by
      ext e
      simp only [mem_inter, mem_biUnion, U]
      constructor
      · rintro ⟨heQ, ⟨Qhat, hQhat, heQh⟩⟩
        exact ⟨Qhat, hQhat, by rw [← hinter_Q Qhat hQhat]; exact mem_inter.mpr ⟨heQ, heQh⟩⟩
      · rintro ⟨Qhat, hQhat, heI⟩
        rw [← hinter_Q Qhat hQhat] at heI
        exact ⟨(mem_inter.mp heI).1, Qhat, hQhat, (mem_inter.mp heI).2⟩
    have hdisjK : (GoodQ : Set (Finset (Finset V))).PairwiseDisjoint
        fun Qhat ↦ polyadSupportedCliques P₁' j (Q ∩ Qhat) :=
      fun Q₁ h₁ Q₂ h₂ hne ↦
        (hdisjQ h₁ h₂ hne).mono (polyadSupportedCliques_mono inter_subset_right)
          (polyadSupportedCliques_mono inter_subset_right)
    rw [hsplit, hbi, card_biUnion hdisjK, Nat.cast_add, Nat.cast_sum]
  -- Bound the discrepancy on each fine piece `Qhat ∈ GoodQ`.
  have hpiece_err : ∀ Qhat ∈ GoodQ,
      |(#(C_piece Qhat ∩ polyadSupportedCliques P₁' j (Q ∩ Qhat)) : ℝ) -
          d * (#(polyadSupportedCliques P₁' j (Q ∩ Qhat)) : ℝ)| ≤
        ε_fine * (#(polyadSupportedCliques P₁' j Qhat) : ℝ) := fun Qhat hQhat ↦ by
    set KQQ := polyadSupportedCliques P₁' j (Q ∩ Qhat)
    set KQh := polyadSupportedCliques P₁' j Qhat
    have hKQQ_sub : KQQ ⊆ KQh := polyadSupportedCliques_mono inter_subset_right
    by_cases hbig : ε_fine * (#KQh : ℝ) ≤ (#KQQ : ℝ) ∧ 0 < #KQQ
    · have hregQ := (isPolyadRegular_one_iff.mp (hpiece_reg Qhat hQhat)) (Q ∩ Qhat)
        inter_subset_right hbig.2 hbig.1
      have hposQ : (0 : ℝ) < (#KQQ : ℝ) := Nat.cast_pos.mpr hbig.2
      have hrew : (#(C_piece Qhat ∩ KQQ) : ℝ) / (#KQQ : ℝ) - d =
          ((#(C_piece Qhat ∩ KQQ) : ℝ) - d * (#KQQ : ℝ)) / (#KQQ : ℝ) := by
        rw [sub_div, mul_div_cancel_right₀ d hposQ.ne']
      rw [hrew, abs_div, abs_of_pos hposQ, div_le_iff₀ hposQ] at hregQ
      exact hregQ.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast card_le_card hKQQ_sub) hεf)
    · have hle_num : (#(C_piece Qhat ∩ KQQ) : ℝ) ≤ (#KQQ : ℝ) := by
        exact_mod_cast card_le_card inter_subset_right
      have hd_mul : d * (#KQQ : ℝ) ≤ (#KQQ : ℝ) :=
        mul_le_of_le_one_left (Nat.cast_nonneg _) hd1
      have h0_d : 0 ≤ d * (#KQQ : ℝ) := mul_nonneg hd0 (Nat.cast_nonneg _)
      have h0_c : (0 : ℝ) ≤ (#(C_piece Qhat ∩ KQQ) : ℝ) := Nat.cast_nonneg _
      have habs_le : |(#(C_piece Qhat ∩ KQQ) : ℝ) - d * (#KQQ : ℝ)| ≤ (#KQQ : ℝ) :=
        abs_sub_le_iff.mpr ⟨by linarith only [hle_num, h0_d], by linarith only [hd_mul, h0_c]⟩
      by_cases h0 : #KQQ = 0
      · rw [h0, Nat.cast_zero] at habs_le ⊢
        exact habs_le.trans (mul_nonneg hεf (Nat.cast_nonneg _))
      · have hpos0 : 0 < #KQQ := Nat.pos_of_ne_zero h0
        have hlt : (#KQQ : ℝ) < ε_fine * (#KQh : ℝ) := by
          by_contra hge; push Not at hge; exact hbig ⟨hge, hpos0⟩
        exact habs_le.trans hlt.le
  -- Bound the total size of fine polyads in `GoodQ` via `hover`.
  have hsum_Qhat : (∑ Qhat ∈ GoodQ, (#(polyadSupportedCliques P₁' j Qhat) : ℝ)) ≤
      (1 + ε_bad) * (#KP : ℝ) := by
    have hsplitQ : ∀ Qhat ∈ GoodQ,
        (#(polyadSupportedCliques P₁' j Qhat) : ℝ) =
          (#(polyadSupportedCliques P₁' j Qhat ∩ KP) : ℝ) +
          (#(polyadSupportedCliques P₁' j Qhat \ KP) : ℝ) := fun Qhat _ ↦ by
      have hnat : #(polyadSupportedCliques P₁' j Qhat) =
          #(polyadSupportedCliques P₁' j Qhat ∩ KP) +
          #(polyadSupportedCliques P₁' j Qhat \ KP) := by
        rw [add_comm, card_sdiff_add_card_inter]
      exact_mod_cast hnat
    have hsum_in : (∑ Qhat ∈ GoodQ, (#(polyadSupportedCliques P₁' j Qhat ∩ KP) : ℝ)) ≤
        (#KP : ℝ) := by
      rw [← Nat.cast_sum, ← card_biUnion (fun Q₁ h₁ Q₂ h₂ hne ↦
        (hdisjQ h₁ h₂ hne).mono inter_subset_left inter_subset_left)]
      exact_mod_cast card_le_card (biUnion_subset.mpr fun _ _ ↦ inter_subset_right)
    rw [sum_congr rfl hsplitQ, sum_add_distrib]
    linarith only [hsum_in, hover]
  -- Bound the uncovered remainder term.
  have hrem_err : |(#((C_glued ∩ KQ) \ U) : ℝ) - d * (#(KQ \ U) : ℝ)| ≤ ε_bad * (#KP : ℝ) := by
    have h1 : (#((C_glued ∩ KQ) \ U) : ℝ) ≤ (#(KQ \ U) : ℝ) := by
      exact_mod_cast card_le_card (sdiff_subset_sdiff inter_subset_right Subset.rfl)
    have h2 : (#(KQ \ U) : ℝ) ≤ (#(KP \ U) : ℝ) := by
      exact_mod_cast card_le_card (sdiff_subset_sdiff hKQ_sub Subset.rfl)
    have hd_mul : d * (#(KQ \ U) : ℝ) ≤ (#(KQ \ U) : ℝ) :=
      mul_le_of_le_one_left (Nat.cast_nonneg _) hd1
    have h0_d : 0 ≤ d * (#(KQ \ U) : ℝ) := mul_nonneg hd0 (Nat.cast_nonneg _)
    have h0_c : (0 : ℝ) ≤ (#((C_glued ∩ KQ) \ U) : ℝ) := Nat.cast_nonneg _
    have habs : |(#((C_glued ∩ KQ) \ U) : ℝ) - d * (#(KQ \ U) : ℝ)| ≤ (#(KQ \ U) : ℝ) :=
      abs_sub_le_iff.mpr ⟨by linarith only [h1, h0_d], by linarith only [hd_mul, h0_c]⟩
    exact habs.trans (h2.trans hmiss)
  -- Combine all error terms and divide by `#KQ > 0`.
  have hnum_err : |(#(C_glued ∩ KQ) : ℝ) - d * (#KQ : ℝ)| ≤ δ_target * (#KQ : ℝ) := by
    have hdiff_eq : (#(C_glued ∩ KQ) : ℝ) - d * (#KQ : ℝ) =
        (∑ Qhat ∈ GoodQ,
          ((#(C_piece Qhat ∩ polyadSupportedCliques P₁' j (Q ∩ Qhat)) : ℝ) -
            d * (#(polyadSupportedCliques P₁' j (Q ∩ Qhat)) : ℝ))) +
        ((#((C_glued ∩ KQ) \ U) : ℝ) - d * (#(KQ \ U) : ℝ)) := by
      rw [hcard_CQ, hcard_KQ, mul_add, mul_sum, sum_sub_distrib]; ring
    rw [hdiff_eq]
    calc |(∑ Qhat ∈ GoodQ,
            ((#(C_piece Qhat ∩ polyadSupportedCliques P₁' j (Q ∩ Qhat)) : ℝ) -
              d * (#(polyadSupportedCliques P₁' j (Q ∩ Qhat)) : ℝ))) +
          ((#((C_glued ∩ KQ) \ U) : ℝ) - d * (#(KQ \ U) : ℝ))|
        ≤ |∑ Qhat ∈ GoodQ,
            ((#(C_piece Qhat ∩ polyadSupportedCliques P₁' j (Q ∩ Qhat)) : ℝ) -
              d * (#(polyadSupportedCliques P₁' j (Q ∩ Qhat)) : ℝ))| +
          |(#((C_glued ∩ KQ) \ U) : ℝ) - d * (#(KQ \ U) : ℝ)| := abs_add_le _ _
      _ ≤ (∑ Qhat ∈ GoodQ,
            |(#(C_piece Qhat ∩ polyadSupportedCliques P₁' j (Q ∩ Qhat)) : ℝ) -
              d * (#(polyadSupportedCliques P₁' j (Q ∩ Qhat)) : ℝ)|) +
          ε_bad * (#KP : ℝ) := add_le_add (abs_sum_le_sum_abs _ _) hrem_err
      _ ≤ (∑ Qhat ∈ GoodQ, ε_fine * (#(polyadSupportedCliques P₁' j Qhat) : ℝ)) +
          ε_bad * (#KP : ℝ) := add_le_add (sum_le_sum hpiece_err) le_rfl
      _ = ε_fine * (∑ Qhat ∈ GoodQ, (#(polyadSupportedCliques P₁' j Qhat) : ℝ)) +
          ε_bad * (#KP : ℝ) := by rw [← mul_sum]
      _ ≤ ε_fine * ((1 + ε_bad) * (#KP : ℝ)) + ε_bad * (#KP : ℝ) :=
          add_le_add (mul_le_mul_of_nonneg_left hsum_Qhat hεf) le_rfl
      _ = (ε_fine * (1 + ε_bad) + ε_bad) * (#KP : ℝ) := by ring
      _ ≤ δ_target ^ 2 * (#KP : ℝ) := mul_le_mul_of_nonneg_right hparam (Nat.cast_nonneg _)
      _ = δ_target * (δ_target * (#KP : ℝ)) := by ring
      _ ≤ δ_target * (#KQ : ℝ) := mul_le_mul_of_nonneg_left hKQ_big hδ0.le
  have hrew : (#(C_glued ∩ KQ) : ℝ) / (#KQ : ℝ) - d =
      ((#(C_glued ∩ KQ) : ℝ) - d * (#KQ : ℝ)) / (#KQ : ℝ) := by
    rw [sub_div, mul_div_cancel_right₀ d hKQ_posR.ne']
  rw [hrew, abs_div, abs_of_pos hKQ_posR, div_le_iff₀ hKQ_posR]
  exact hnum_err

end GluingRegularity

end TauCeti
