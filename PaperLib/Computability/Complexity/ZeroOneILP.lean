/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Computability.Complexity.KarpReduction.Basic
public import PaperLib.Computability.Complexity.NotAllEqualSAT.Defs
public import PaperLib.Computability.Complexity.Partition
public import PaperLib.Computability.Complexity.PartitionReduction
public import PaperLib.Computability.Complexity.PvsNP
public import PaperLib.Optimization.IntegerProgramming.Basic
public import PaperLib.Optimization.IntegerProgramming.BlockFixing
public import Mathlib.Algebra.Order.Round

import PaperLib.Computability.Complexity.CookLevin.Reduction
import PaperLib.Computability.Complexity.NotAllEqualSAT.PolyTime
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# 0–1 Integer Linear Programming Feasibility: $\mathrm{NP}$-Completeness and Polyhedral Isolation

Formalizes Karp's 0–1 Integer Linear Programming Feasibility Problem (R. M. Karp,
"Reducibility Among Combinatorial Problems", in *Complexity of Computer Computations*, Plenum
Press, 1972, pp. 85–103), its $\mathrm{NP}$-completeness via 3-SAT and binary `Partition`, its
$\mathrm{P} = \mathrm{NP}$ collapse characterization, unit-box augmentation, a quantitative
continuous polyhedral isolation gap for infeasible integer linear systems, and tractable base cases
with concrete separation witnesses.

## Main declarations

- **Canonical carrier, feasibility & bridges**: `Computability.ZeroOneILPInstance`,
  `Computability.IsZeroOneILPSolution`, `Computability.zeroOneILPLanguage`,
  `Computability.isBinaryVec_iff_mem_intPoints_inter_Icc`,
  `Computability.isZeroOneILPSolution_iff_real_binaryVec`,
  `Computability.isZeroOneILPFeasible_iff_exists_real_binaryVec`,
  `Computability.isZeroOneILPFeasible_iff_exists_intPoints_Icc`.
- **Canonical finite-alphabet encoding**: `Computability.ZeroOneILPInstance.rowEntries`,
  `Computability.ZeroOneILPInstance.rowSigns`, `Computability.ZeroOneILPInstance.rowMags`,
  `Computability.ZeroOneILPAlphabet`, `Computability.encodeZeroOneILP`,
  `Computability.encodeZeroOneILP_injective`, `Computability.length_encodeZeroOneILP`.
- **$\mathrm{NP}$-membership, Karp reductions & $\mathrm{P} = \mathrm{NP}$ collapse**:
  `Computability.zeroOneILPLanguage_inNP`, `Computability.infeasibleZeroOneILP`,
  `Computability.threeSATToZeroOneILP`, `Computability.threeSATToZeroOneILP_mem_iff`,
  `Computability.computableInPolyTime_threeSATToZeroOneILP`,
  `Computability.polyTimeManyOneReducible_threeSAT_zeroOneILP`,
  `Computability.partitionToZeroOneILP`, `Computability.partitionToZeroOneILP_mem_iff`,
  `Computability.polyTimeManyOneReducible_partition_zeroOneILP`,
  `Computability.isNPHard_zeroOneILPLanguage`, `Computability.isNPComplete_zeroOneILPLanguage`,
  `Computability.inP_zeroOneILPLanguage_iff_eq`,
  `Computability.pEqNP_iff_inP_zeroOneILPLanguage`,
  `Computability.not_inP_zeroOneILPLanguage_of_not_pEqNP`.
- **Unit-box augmentation & polyhedral isolation gap**: `Computability.withUnitBox`,
  `Computability.mem_halfspacePolyhedron_withUnitBox_iff`,
  `Computability.exists_int_sol_withUnitBox_iff`,
  `Computability.mem_zeroOneILPLanguage_withUnitBox_iff`,
  `Computability.computableInPolyTime_withUnitBox`,
  `Computability.exists_abs_sub_round_ge_of_infeasible`,
  `Computability.exists_abs_sub_round_ge_withUnitBox`,
  `Computability.exists_abs_sub_round_ge_of_not_mem_zeroOneILPLanguage`.
- **Tractable base cases & witnesses**: `Computability.isZeroOneILPSolution_zero_iff`,
  `Computability.mem_zeroOneILPLanguage_of_nonneg_b`,
  `Computability.mem_zeroOneILPLanguage_of_d_eq_zero_iff`,
  `Computability.feasibleBenchmarkZeroOneILP`,
  `Computability.fractionalGapBenchmarkZeroOneILP`,
  `Computability.feasibleBenchmarkZeroOneILP_mem`,
  `Computability.fractionalGapBenchmarkZeroOneILP_not_mem`,
  `Computability.fractionalGapBenchmarkZeroOneILP_lp_feasible`,
  `Computability.exists_mem_and_not_mem_zeroOneILPLanguage`.

## References

* Ilyas Fatkhullin, Niao He, Guanghui Lan, Florian Wolf, *Global Solutions to Non-Convex
  Functional Constrained Problems with Hidden Convexity*, arXiv:2511.10626 (2025) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace Computability

open PaperLib.Computability.Complexity

/-! ### Section 1: Canonical 0–1 ILP Instances, Feasibility, and Real/Lattice Bridges -/

/-- Canonical instance of Karp's 0–1 Integer Linear Programming Feasibility Problem: an `m × d`
integer constraint matrix `A` and right-hand side vector `b : Fin m → ℤ`, asking whether there
exists `y ∈ {0, 1}^d` such that `A y ≤ b`. -/
structure ZeroOneILPInstance where
  /-- Number of linear inequality constraints $m$. -/
  m : ℕ
  /-- Number of binary decision variables $d$. -/
  d : ℕ
  /-- Integer constraint matrix $A \in \mathbb{Z}^{m \times d}$. -/
  A : Matrix (Fin m) (Fin d) ℤ
  /-- Integer right-hand side vector $b \in \mathbb{Z}^m$. -/
  b : Fin m → ℤ
  deriving DecidableEq

/-- Extensionality for `Computability.ZeroOneILPInstance`. -/
@[ext] theorem ZeroOneILPInstance.ext {I₁ I₂ : ZeroOneILPInstance} (hm : I₁.m = I₂.m)
    (hd : I₁.d = I₂.d) (hA : HEq I₁.A I₂.A) (hb : HEq I₁.b I₂.b) : I₁ = I₂ := by
  cases I₁; cases I₂; simp only at hm hd hA hb; subst hm hd; cases hA; cases hb; rfl

/-- Predicate asserting that `y : Fin I.d → ℤ` is a feasible 0–1 solution to `I`: every coordinate
lies in `{0, 1}` and `∑ j, I.A i j * y j ≤ I.b i` holds for every constraint `i : Fin I.m`. -/
def IsZeroOneILPSolution (I : ZeroOneILPInstance) (y : Fin I.d → ℤ) : Prop :=
  (∀ j : Fin I.d, y j = 0 ∨ y j = 1) ∧ ∀ i : Fin I.m, (∑ j : Fin I.d, I.A i j * y j) ≤ I.b i

lemma isZeroOneILPSolution_def (I : ZeroOneILPInstance) (y : Fin I.d → ℤ) :
    IsZeroOneILPSolution I y = ((∀ j : Fin I.d, y j = 0 ∨ y j = 1) ∧
      ∀ i : Fin I.m, (∑ j : Fin I.d, I.A i j * y j) ≤ I.b i) := rfl

@[simp, grind =] lemma isZeroOneILPSolution_iff (I : ZeroOneILPInstance) (y : Fin I.d → ℤ) :
    IsZeroOneILPSolution I y ↔ (∀ j : Fin I.d, y j = 0 ∨ y j = 1) ∧
      ∀ i : Fin I.m, (∑ j : Fin I.d, I.A i j * y j) ≤ I.b i := Iff.rfl

/-- Karp's 0–1 Integer Linear Programming Feasibility language: the set of instances admitting at
least one feasible binary integer solution `y : Fin I.d → ℤ`. -/
def zeroOneILPLanguage : Set ZeroOneILPInstance :=
  {I : ZeroOneILPInstance | ∃ y : Fin I.d → ℤ, IsZeroOneILPSolution I y}

lemma zeroOneILPLanguage_def : zeroOneILPLanguage =
    {I : ZeroOneILPInstance | ∃ y : Fin I.d → ℤ, IsZeroOneILPSolution I y} := rfl

@[simp, grind =] lemma mem_zeroOneILPLanguage_iff (I : ZeroOneILPInstance) :
    I ∈ zeroOneILPLanguage ↔ ∃ y : Fin I.d → ℤ, IsZeroOneILPSolution I y := Iff.rfl

/-- A real vector `x : ι → ℝ` is binary (`Optimization.IsBinaryVec x`) if and only if it belongs
to `intPoints ι ∩ Set.Icc (0 : ι → ℝ) 1`. -/
theorem isBinaryVec_iff_mem_intPoints_inter_Icc {ι : Type*} {x : ι → ℝ} :
    Optimization.IsBinaryVec x ↔ x ∈ intPoints ι ∩ Set.Icc (0 : ι → ℝ) 1 := by
  rw [Optimization.isBinaryVec_iff, Set.mem_inter_iff, mem_intPoints_iff, Set.mem_Icc, Pi.le_def,
    Pi.le_def]
  constructor
  · intro hx; refine ⟨fun i ↦ ?_, fun i ↦ (hx i).nonneg, fun i ↦ (hx i).le_one⟩
    rcases hx i with h0 | h1 <;> [exact ⟨0, by simp [h0]⟩; exact ⟨1, by simp [h1]⟩]
  · rintro ⟨hint, hlo, hhi⟩ i; obtain ⟨z, hz⟩ := hint i
    have hz0 : (0 : ℤ) ≤ z := by exact_mod_cast (hz.symm ▸ hlo i : (0 : ℝ) ≤ (z : ℝ))
    have hz1 : z ≤ 1 := by exact_mod_cast (hz.symm ▸ hhi i : (z : ℝ) ≤ (1 : ℝ))
    rw [Optimization.isBinary_iff, ← hz]
    rcases (by omega : z = 0 ∨ z = 1) with rfl | rfl <;> simp

/-- `IsZeroOneILPSolution I y` holds iff the real cast of `y` is binary and belongs to the
half-space polyhedron of `(I.A, I.b)`. -/
theorem isZeroOneILPSolution_iff_real_binaryVec (I : ZeroOneILPInstance) (y : Fin I.d → ℤ) :
    IsZeroOneILPSolution I y ↔ Optimization.IsBinaryVec (fun j ↦ (y j : ℝ)) ∧
      (fun j ↦ (y j : ℝ)) ∈
        (I.A.map (Int.cast : ℤ → ℝ)).halfspacePolyhedron (fun i ↦ (I.b i : ℝ)) := by
  rw [isZeroOneILPSolution_iff, Optimization.isBinaryVec_iff, Matrix.mem_halfspacePolyhedron_iff,
    Pi.le_def]
  constructor
  · rintro ⟨hbin, hle⟩; refine ⟨fun j ↦ ?_, fun i ↦ ?_⟩
    · rcases hbin j with h0 | h1 <;> [exact Or.inl (by simp [h0]); exact Or.inr (by simp [h1])]
    · simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]; exact_mod_cast hle i
  · rintro ⟨hbin, hle⟩; refine ⟨fun j ↦ ?_, fun i ↦ ?_⟩
    · rcases hbin j with h0 | h1
      · exact Or.inl (by exact_mod_cast h0)
      · exact Or.inr (by exact_mod_cast h1)
    · have hi := hle i
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply] at hi; exact_mod_cast hi

/-- `I ∈ zeroOneILPLanguage` iff its half-space polyhedron contains a real binary vector. -/
theorem isZeroOneILPFeasible_iff_exists_real_binaryVec (I : ZeroOneILPInstance) :
    I ∈ zeroOneILPLanguage ↔ ∃ y : Fin I.d → ℝ, Optimization.IsBinaryVec y ∧
      y ∈ (I.A.map (Int.cast : ℤ → ℝ)).halfspacePolyhedron (fun i ↦ (I.b i : ℝ)) := by
  refine ⟨fun ⟨y, hy⟩ ↦ ⟨fun j ↦ (y j : ℝ), (isZeroOneILPSolution_iff_real_binaryVec I y).mp hy⟩,
    fun ⟨x, hxbin, hxpoly⟩ ↦ ?_⟩
  obtain ⟨z, rfl⟩ := (isBinaryVec_iff_mem_intPoints_inter_Icc.mp hxbin).1
  exact ⟨z, (isZeroOneILPSolution_iff_real_binaryVec I z).mpr ⟨hxbin, hxpoly⟩⟩

/-- `I ∈ zeroOneILPLanguage` iff its half-space polyhedron meets
`intPoints (Fin I.d) ∩ [0, 1]^d`. -/
theorem isZeroOneILPFeasible_iff_exists_intPoints_Icc (I : ZeroOneILPInstance) :
    I ∈ zeroOneILPLanguage ↔
      ∃ y : Fin I.d → ℝ, y ∈ intPoints (Fin I.d) ∩ Set.Icc (0 : Fin I.d → ℝ) 1 ∧
        y ∈ (I.A.map (Int.cast : ℤ → ℝ)).halfspacePolyhedron (fun i ↦ (I.b i : ℝ)) := by
  rw [isZeroOneILPFeasible_iff_exists_real_binaryVec]
  exact exists_congr fun y ↦ by rw [isBinaryVec_iff_mem_intPoints_inter_Icc]

/-! ### Section 2: Sign-Magnitude Prefix-Free Encoding of 0–1 ILP Instances -/

namespace ZeroOneILPInstance

/-- Row-major signed integer entries of `I`, listing for each row `i` its `I.d` matrix coefficients
`I.A i j` followed by its right-hand side `I.b i`. -/
def rowEntries (I : ZeroOneILPInstance) : List ℤ :=
  (List.finRange I.m).flatMap fun i ↦ ((List.finRange I.d).map fun j ↦ I.A i j) ++ [I.b i]

lemma rowEntries_def (I : ZeroOneILPInstance) : I.rowEntries =
    (List.finRange I.m).flatMap fun i ↦ ((List.finRange I.d).map fun j ↦ I.A i j) ++ [I.b i] := rfl

@[simp, grind =] theorem length_rowEntries (I : ZeroOneILPInstance) :
    I.rowEntries.length = I.m * (I.d + 1) := by simp [rowEntries_def]

/-- Sign bits of `I.rowEntries` (`true` iff strictly negative). -/
def rowSigns (I : ZeroOneILPInstance) : List Bool := I.rowEntries.map fun z ↦ decide (z < 0)

lemma rowSigns_def (I : ZeroOneILPInstance) :
    I.rowSigns = I.rowEntries.map fun z ↦ decide (z < 0) := rfl

@[simp, grind =] theorem length_rowSigns (I : ZeroOneILPInstance) :
    I.rowSigns.length = I.m * (I.d + 1) := by simp [rowSigns_def]

/-- Natural-number magnitudes `z.natAbs` of `I.rowEntries`. -/
def rowMags (I : ZeroOneILPInstance) : List ℕ := I.rowEntries.map Int.natAbs

lemma rowMags_def (I : ZeroOneILPInstance) : I.rowMags = I.rowEntries.map Int.natAbs := rfl

@[simp, grind =] theorem length_rowMags (I : ZeroOneILPInstance) :
    I.rowMags.length = I.m * (I.d + 1) := by simp [rowMags_def]

end ZeroOneILPInstance

/-- Finite alphabet for `Computability.encodeZeroOneILP`. -/
abbrev ZeroOneILPAlphabet : Type := ((Unit ⊕ Unit) ⊕ Bool) ⊕ Bool

/-- Canonical finite-alphabet encoding of `I : ZeroOneILPInstance`: pairs unary `(I.m, I.d)` with
the row-major sign bits `I.rowSigns` and prefix-free unary-token magnitude stream
`I.rowMags.flatMap encodeUnaryNat`. -/
def encodeZeroOneILP (I : ZeroOneILPInstance) : List ZeroOneILPAlphabet :=
  encodeProdList (encodeProdList (encodeProdList unaryUnit unaryUnit) (id : List Bool → List Bool))
    (id : List Bool → List Bool) (((I.m, I.d), I.rowSigns), I.rowMags.flatMap encodeUnaryNat)

lemma encodeZeroOneILP_def (I : ZeroOneILPInstance) :
    encodeZeroOneILP I =
      encodeProdList
        (encodeProdList (encodeProdList unaryUnit unaryUnit) (id : List Bool → List Bool))
        (id : List Bool → List Bool)
        (((I.m, I.d), I.rowSigns), I.rowMags.flatMap encodeUnaryNat) := rfl

/-- Exact length formula for `Computability.encodeZeroOneILP`. -/
@[simp, grind =] theorem length_encodeZeroOneILP (I : ZeroOneILPInstance) :
    (encodeZeroOneILP I).length =
      I.m + I.d + I.m * (I.d + 1) + (I.rowMags.flatMap encodeUnaryNat).length := by
  simp only [encodeZeroOneILP_def, length_encodeProdList, length_unaryUnit, id_eq,
    ZeroOneILPInstance.length_rowSigns]

private lemma getElem?_flatMap_const_len {α β : Type*} (xs : List α) (f : α → List β) (k : ℕ)
    (hlen : ∀ x ∈ xs, (f x).length = k) {i j : ℕ} (hi : i < xs.length) (hj : j < k) :
    (xs.flatMap f)[i * k + j]? = (f xs[i])[j]? := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    have hx : (f x).length = k := hlen x List.mem_cons_self
    cases i with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, List.flatMap_cons, List.getElem_cons_zero]
      rw [List.getElem?_append_left (hx ▸ hj)]
    | succ i' =>
      have hi' : i' < xs.length := Nat.lt_of_succ_lt_succ hi
      simp only [List.flatMap_cons, List.getElem_cons_succ]
      rw [show (i' + 1) * k + j = (f x).length + (i' * k + j) by rw [hx, Nat.succ_mul]; omega,
        List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
      exact ih (fun y hy ↦ hlen y (List.mem_cons_of_mem x hy)) hi'

private lemma rowEntries_getElem?_A (I : ZeroOneILPInstance) {i j : ℕ} (hi : i < I.m)
    (hj : j < I.d) :
    I.rowEntries[i * (I.d + 1) + j]? = some (I.A ⟨i, hi⟩ ⟨j, hj⟩) := by
  rw [ZeroOneILPInstance.rowEntries_def,
    getElem?_flatMap_const_len (List.finRange I.m) _ (I.d + 1) (by simp) (by simpa using hi)
      (by omega), List.getElem?_append_left (by simp [hj])]
  simp [hj]

private lemma rowEntries_getElem?_b (I : ZeroOneILPInstance) {i : ℕ} (hi : i < I.m) :
    I.rowEntries[i * (I.d + 1) + I.d]? = some (I.b ⟨i, hi⟩) := by
  rw [ZeroOneILPInstance.rowEntries_def,
    getElem?_flatMap_const_len (List.finRange I.m) _ (I.d + 1) (by simp) (by simpa using hi)
      (by omega), List.getElem?_append_right (by simp)]
  simp

private lemma encodeProdList_inj {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    (ha : Function.Injective ea) (hb : Function.Injective eb) :
    Function.Injective (encodeProdList ea eb) := by
  rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
  have hL : ea a₁ = ea a₂ := by
    simpa [encodeProdList_apply, List.filterMap_append, List.filterMap_map, Function.comp_def]
      using congrArg (List.filterMap Sum.getLeft?) h
  have hR : eb b₁ = eb b₂ := by
    simpa [encodeProdList_apply, List.filterMap_append, List.filterMap_map, Function.comp_def]
      using congrArg (List.filterMap Sum.getRight?) h
  exact Prod.ext (ha hL) (hb hR)

/-- The canonical encoding `Computability.encodeZeroOneILP` is injective. -/
theorem encodeZeroOneILP_injective : Function.Injective encodeZeroOneILP := by
  have hunary : Function.Injective unaryUnit := fun _ _ h ↦ by
    simpa only [length_unaryUnit] using congrArg List.length h
  intro I₁ I₂ h
  have hinj := encodeProdList_inj
    (encodeProdList_inj (encodeProdList_inj hunary hunary) Function.injective_id)
    Function.injective_id h
  rcases I₁ with ⟨m₁, d₁, A₁, b₁⟩; rcases I₂ with ⟨m₂, d₂, A₂, b₂⟩
  simp only [Prod.mk.injEq] at hinj
  rcases hinj with ⟨⟨⟨rfl, rfl⟩, hsigns⟩, hmagBits⟩
  have hrows : (ZeroOneILPInstance.mk m₁ d₁ A₁ b₁).rowEntries =
      (ZeroOneILPInstance.mk m₁ d₁ A₂ b₂).rowEntries := by
    refine List.ext_getElem (by simp) fun k hk₁ hk₂ ↦ ?_
    have hs := congrArg (fun L : List Bool ↦ L[k]?) hsigns
    have hm := congrArg (fun L : List Bool ↦ nthUnaryToken L k) hmagBits
    rw [nthUnaryToken_flatMap_encodeUnaryNat, nthUnaryToken_flatMap_encodeUnaryNat] at hm
    simp only [ZeroOneILPInstance.rowSigns_def, ZeroOneILPInstance.rowMags_def, List.getElem?_map,
      List.getElem?_eq_getElem hk₁, List.getElem?_eq_getElem hk₂, Option.map_some,
      Option.some.injEq, List.getD_eq_getElem?_getD, Option.getD_some] at hs hm
    by_cases hneg : (ZeroOneILPInstance.mk m₁ d₁ A₁ b₁).rowEntries[k] < 0
    · have hneg' : (ZeroOneILPInstance.mk m₁ d₁ A₂ b₂).rowEntries[k] < 0 := by
        simpa [hneg] using hs
      omega
    · have hneg' : ¬ (ZeroOneILPInstance.mk m₁ d₁ A₂ b₂).rowEntries[k] < 0 := by
        simpa [hneg] using hs
      omega
  congr 1
  · ext ⟨i, hi⟩ ⟨j, hj⟩
    have := congrArg (fun L : List ℤ ↦ L[i * (d₁ + 1) + j]?) hrows
    rw [rowEntries_getElem?_A ⟨m₁, d₁, A₁, b₁⟩ hi hj,
      rowEntries_getElem?_A ⟨m₁, d₁, A₂, b₂⟩ hi hj] at this
    exact Option.some.inj this
  · funext ⟨i, hi⟩
    have := congrArg (fun L : List ℤ ↦ L[i * (d₁ + 1) + d₁]?) hrows
    rw [rowEntries_getElem?_b ⟨m₁, d₁, A₁, b₁⟩ hi,
      rowEntries_getElem?_b ⟨m₁, d₁, A₂, b₂⟩ hi] at this
    exact Option.some.inj this

/-! ### Section 3: Polynomial-Time Combinators, Extractors, and `InNP` Membership -/

section PolyCombinators
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}

private lemma pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb

private lemma psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb

private lemma pconst [Finite αΓ] (b : β) : ComputableInPolyTime ea eb (fun _ ↦ b) :=
  computableInPolyTime_const ea eb b

private lemma padd {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary

private lemma pmul {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary

private lemma pdiv {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x / g x) :=
  (hf.prodMk hg).comp computableInPolyTime_div_unary

private lemma pmod {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x % g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mod_unary

private lemma ple {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary

private lemma peq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary

private lemma pgetD {f : α → List Bool} {g : α → ℕ} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD

private lemma papp {f g : α → List Bool} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea id g) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ f x ++ g x) :=
  (hf.prodMk hg).comp computableInPolyTime_list_append

end PolyCombinators

private lemma of_encode_eq_local {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {f : α → β} {g : α → List βΓ}
    (hg : ComputableInPolyTime ea (id : List βΓ → List βΓ) g)
    (heq : ∀ x, eb (f x) = g x) : ComputableInPolyTime ea eb f := by
  rcases computableInPolyTime_iff.mp hg with ⟨M⟩
  exact computableInPolyTime_iff.mpr
    ⟨{ tm := M.tm, inputAlphabet := M.inputAlphabet, outputAlphabet := M.outputAlphabet,
       time := M.time, outputsFun := fun a ↦ by simpa [heq a] using M.outputsFun a }⟩

private lemma poly_ilp_tuple :
    ComputableInPolyTime encodeZeroOneILP
      (encodeProdList
        (encodeProdList (encodeProdList unaryUnit unaryUnit) (id : List Bool → List Bool))
        (id : List Bool → List Bool))
      (fun I ↦ (((I.m, I.d), I.rowSigns), I.rowMags.flatMap encodeUnaryNat)) :=
  (computableInPolyTime_id (id : List ZeroOneILPAlphabet → List ZeroOneILPAlphabet)).reencode
    fun _ ↦ rfl

private lemma poly_ilp_m : ComputableInPolyTime encodeZeroOneILP unaryUnit ZeroOneILPInstance.m :=
  (((poly_ilp_tuple.comp pfst).comp pfst).comp pfst).of_eq fun _ ↦ rfl

private lemma poly_ilp_d : ComputableInPolyTime encodeZeroOneILP unaryUnit ZeroOneILPInstance.d :=
  (((poly_ilp_tuple.comp pfst).comp pfst).comp psnd).of_eq fun _ ↦ rfl

private lemma poly_ilp_signs :
    ComputableInPolyTime encodeZeroOneILP (id : List Bool → List Bool)
      ZeroOneILPInstance.rowSigns :=
  ((poly_ilp_tuple.comp pfst).comp psnd).of_eq fun _ ↦ rfl

private lemma poly_ilp_magBits :
    ComputableInPolyTime encodeZeroOneILP (id : List Bool → List Bool)
      (fun I ↦ I.rowMags.flatMap encodeUnaryNat) :=
  (poly_ilp_tuple.comp psnd).of_eq fun _ ↦ rfl

private lemma mkZeroOneILP_poly {X Γ : Type} {eX : X → List Γ} {f : X → ZeroOneILPInstance}
    {fm fd : X → ℕ} {fs fb : X → List Bool}
    (hm : ComputableInPolyTime eX unaryUnit fm) (hd : ComputableInPolyTime eX unaryUnit fd)
    (hs : ComputableInPolyTime eX (id : List Bool → List Bool) fs)
    (hb : ComputableInPolyTime eX (id : List Bool → List Bool) fb)
    (heq_m : ∀ x, (f x).m = fm x) (heq_d : ∀ x, (f x).d = fd x)
    (heq_s : ∀ x, (f x).rowSigns = fs x)
    (heq_b : ∀ x, (f x).rowMags.flatMap encodeUnaryNat = fb x) :
    ComputableInPolyTime eX encodeZeroOneILP f := by
  have htup := (((hm.prodMk hd).prodMk hs).prodMk hb).comp
    ((computableInPolyTime_id (id : List ZeroOneILPAlphabet → List ZeroOneILPAlphabet)).reencode
      (ea := encodeProdList
        (encodeProdList (encodeProdList unaryUnit unaryUnit) (id : List Bool → List Bool))
        (id : List Bool → List Bool))
      (eb := id) fun _ ↦ rfl)
  exact of_encode_eq_local htup fun x ↦ by
    dsimp only [Function.comp_apply, id_eq]
    rw [encodeZeroOneILP_def, heq_m x, heq_d x, heq_s x, heq_b x]

/-- Bounded unary summation `∑ j < bound x, f (x, j)` is computable in polynomial time. -/
private lemma poly_sum_lt {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} {bound : α → ℕ}
    {f : α × ℕ → ℕ} (hbound : ComputableInPolyTime ea unaryUnit bound)
    (hf : ComputableInPolyTime (encodeProdList ea unaryUnit) unaryUnit f) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ ∑ j ∈ Finset.range (bound x), f (x, j)) := by
  let idB := (id : List Bool → List Bool)
  let hrep : ComputableInPolyTime (encodeProdList ea unaryUnit) idB
      (fun q ↦ List.replicate (f q) true) :=
    (hf.prodMk (pconst true)).comp computableInPolyTime_list_replicate
  refine ((hbound.build_flatMap_bool hrep).comp (computableInPolyTime_length idB)).of_eq fun x ↦ ?_
  dsimp only [Function.comp_apply]
  have hlen (n : ℕ) :
      ((List.range n).flatMap fun j ↦ List.replicate (f (x, j)) true).length =
        ∑ j ∈ Finset.range n, f (x, j) := by
    induction n with
    | zero => simp
    | succ n ih => rw [List.range_succ, List.flatMap_append, List.length_append, ih,
        Finset.sum_range_succ]; simp
  exact hlen (bound x)

/-- Karp's 0–1 ILP feasibility language belongs unconditionally to `InNP encodeZeroOneILP`. -/
theorem zeroOneILPLanguage_inNP : InNP encodeZeroOneILP zeroOneILPLanguage := by
  let idB := (id : List Bool → List Bool); let enc := encodeProdList encodeZeroOneILP idB
  let enc1 := encodeProdList enc unaryUnit; let enc2 := encodeProdList enc1 unaryUnit
  have hI0 : ComputableInPolyTime enc encodeZeroOneILP
      (fun p : ZeroOneILPInstance × List Bool ↦ p.1) := pfst
  have hW0 : ComputableInPolyTime enc idB (fun p : ZeroOneILPInstance × List Bool ↦ p.2) := psnd
  have hm0 : ComputableInPolyTime enc unaryUnit (fun p ↦ p.1.m) := hI0.comp poly_ilp_m
  have hd0 : ComputableInPolyTime enc unaryUnit (fun p ↦ p.1.d) := hI0.comp poly_ilp_d
  have hS0 : ComputableInPolyTime enc idB (fun p ↦ p.1.rowSigns) := hI0.comp poly_ilp_signs
  have hM0 : ComputableInPolyTime enc idB (fun p ↦ p.1.rowMags.flatMap encodeUnaryNat) :=
    hI0.comp poly_ilp_magBits
  have hEnc2ToEnc : ComputableInPolyTime enc2 enc
      (fun q : ((ZeroOneILPInstance × List Bool) × ℕ) × ℕ ↦ q.1.1) := pfst.comp pfst
  have hIdx2 : ComputableInPolyTime enc2 unaryUnit
      (fun q : ((ZeroOneILPInstance × List Bool) × ℕ) × ℕ ↦ q.1.2 * (q.1.1.1.d + 1) + q.2) :=
    padd (pmul (pfst.comp psnd) (padd (hEnc2ToEnc.comp hd0) (pconst 1))) psnd
  have hSign2 := pgetD (hEnc2ToEnc.comp hS0) hIdx2
  have hMag2 := ((hEnc2ToEnc.comp hM0).prodMk hIdx2).comp computableInPolyTime_nthUnaryToken
  have hBit2 := pgetD (hEnc2ToEnc.comp hW0) psnd
  have hPosSum := poly_sum_lt (pfst.comp hd0)
    (ComputableInPolyTime.ite (hBit2.and hSign2.not) hMag2 (pconst 0))
  have hNegSum := poly_sum_lt (pfst.comp hd0)
    (ComputableInPolyTime.ite (hBit2.and hSign2) hMag2 (pconst 0))
  have hBIdx1 := padd (pmul psnd (padd (pfst.comp hd0) (pconst 1))) (pfst.comp hd0)
  have hBSign1 := pgetD (pfst.comp hS0) hBIdx1
  have hBMag1 := ((pfst.comp hM0).prodMk hBIdx1).comp computableInPolyTime_nthUnaryToken
  have hLhs1 := padd hPosSum (ComputableInPolyTime.ite hBSign1 hBMag1 (pconst 0))
  have hRhs1 := padd hNegSum (ComputableInPolyTime.ite hBSign1.not hBMag1 (pconst 0))
  have hV := hm0.forall_lt (ple hLhs1 hRhs1)
  refine inNP_iff.mpr ⟨Polynomial.X, _, hV, fun I ↦ ?_⟩
  have hrow_iff (w : List Bool) (i : Fin I.m) :
      ((∑ j ∈ Finset.range I.d,
          if w.getD j false && !(I.rowSigns.getD (i.val * (I.d + 1) + j) false) then
            nthUnaryToken (I.rowMags.flatMap encodeUnaryNat) (i.val * (I.d + 1) + j)
          else 0) +
        (if I.rowSigns.getD (i.val * (I.d + 1) + I.d) false then
            nthUnaryToken (I.rowMags.flatMap encodeUnaryNat) (i.val * (I.d + 1) + I.d)
          else 0)) ≤
      ((∑ j ∈ Finset.range I.d,
          if w.getD j false && I.rowSigns.getD (i.val * (I.d + 1) + j) false then
            nthUnaryToken (I.rowMags.flatMap encodeUnaryNat) (i.val * (I.d + 1) + j)
          else 0) +
        (if !(I.rowSigns.getD (i.val * (I.d + 1) + I.d) false) then
            nthUnaryToken (I.rowMags.flatMap encodeUnaryNat) (i.val * (I.d + 1) + I.d)
          else 0)) ↔
      (∑ j : Fin I.d, I.A i j * (if w.getD j.val false then 1 else 0)) ≤ I.b i := by
    have hidxA (j : Fin I.d) :
        I.rowSigns.getD (i.val * (I.d + 1) + j.val) false = decide (I.A i j < 0) ∧
        nthUnaryToken (I.rowMags.flatMap encodeUnaryNat) (i.val * (I.d + 1) + j.val) =
          (I.A i j).natAbs := by
      have hget := rowEntries_getElem?_A I i.isLt j.isLt
      rw [nthUnaryToken_flatMap_encodeUnaryNat, ZeroOneILPInstance.rowSigns_def,
        ZeroOneILPInstance.rowMags_def, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_map, List.getElem?_map, hget]
      exact ⟨rfl, rfl⟩
    have hidxB :
        I.rowSigns.getD (i.val * (I.d + 1) + I.d) false = decide (I.b i < 0) ∧
        nthUnaryToken (I.rowMags.flatMap encodeUnaryNat) (i.val * (I.d + 1) + I.d) =
          (I.b i).natAbs := by
      have hget := rowEntries_getElem?_b I i.isLt
      rw [nthUnaryToken_flatMap_encodeUnaryNat, ZeroOneILPInstance.rowSigns_def,
        ZeroOneILPInstance.rowMags_def, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_map, List.getElem?_map, hget]
      exact ⟨rfl, rfl⟩
    have hfin_pos :
        (∑ j ∈ Finset.range I.d,
          if w.getD j false && !(I.rowSigns.getD (i.val * (I.d + 1) + j) false) then
            nthUnaryToken (I.rowMags.flatMap encodeUnaryNat) (i.val * (I.d + 1) + j)
          else 0) =
        ∑ j : Fin I.d,
          if w.getD j.val false && !(decide (I.A i j < 0)) then (I.A i j).natAbs else 0 := by
      rw [← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [(hidxA j).1, (hidxA j).2]
    have hfin_neg :
        (∑ j ∈ Finset.range I.d,
          if w.getD j false && I.rowSigns.getD (i.val * (I.d + 1) + j) false then
            nthUnaryToken (I.rowMags.flatMap encodeUnaryNat) (i.val * (I.d + 1) + j)
          else 0) =
        ∑ j : Fin I.d,
          if w.getD j.val false && decide (I.A i j < 0) then (I.A i j).natAbs else 0 := by
      rw [← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [(hidxA j).1, (hidxA j).2]
    rw [hfin_pos, hfin_neg, hidxB.1, hidxB.2]
    have hdiff_A :
        ((∑ j : Fin I.d, if w.getD j.val false && !(decide (I.A i j < 0)) then (I.A i j).natAbs
            else 0 : ℕ) : ℤ) -
        ((∑ j : Fin I.d, if w.getD j.val false && decide (I.A i j < 0) then (I.A i j).natAbs
            else 0 : ℕ) : ℤ) =
        ∑ j : Fin I.d, I.A i j * (if w.getD j.val false then 1 else 0) := by
      rw [Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      cases w.getD j.val false
      · simp
      · by_cases hz : I.A i j < 0
        · simp [hz, Int.ofNat_natAbs_of_nonpos hz.le]
        · simp [hz, Int.natAbs_of_nonneg (not_lt.mp hz)]
    have hdiff_b :
        ((if decide (I.b i < 0) then (I.b i).natAbs else 0 : ℕ) : ℤ) -
        ((if !(decide (I.b i < 0)) then (I.b i).natAbs else 0 : ℕ) : ℤ) = -I.b i := by
      by_cases hb : I.b i < 0
      · simp [hb, Int.ofNat_natAbs_of_nonpos hb.le]
      · simp [hb, Int.natAbs_of_nonneg (not_lt.mp hb)]
    constructor <;> intro h <;> omega
  simp only [mem_zeroOneILPLanguage_iff, isZeroOneILPSolution_iff, Polynomial.eval_X,
    List.all_eq_true, List.mem_range, decide_eq_true_eq, Function.comp_apply]
  constructor
  · rintro ⟨y, hbin, hle⟩
    let w : List Bool := (List.finRange I.d).map fun j ↦ decide (y j = 1)
    have hget (j : Fin I.d) : w.getD j.val false = decide (y j = 1) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [w])]; simp [w]
    refine ⟨w, by simp [w, length_encodeZeroOneILP]; omega, fun i hi ↦ ?_⟩
    rw [hrow_iff w ⟨i, hi⟩]
    have heq : (∑ j : Fin I.d, I.A ⟨i, hi⟩ j * (if w.getD j.val false then 1 else 0)) =
        ∑ j : Fin I.d, I.A ⟨i, hi⟩ j * y j := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hget j]; rcases hbin j with hj | hj <;> simp [hj]
    rw [heq]; exact hle ⟨i, hi⟩
  · rintro ⟨w, _, hall⟩
    refine ⟨fun j ↦ if w.getD j.val false then 1 else 0,
      fun j ↦ by cases w.getD j.val false <;> simp, fun i ↦ (hrow_iff w i).mp (hall i.val i.isLt)⟩

/-! ### Section 4: Karp Reductions from 3-SAT and `Partition`, and $\mathrm{NP}$-Completeness -/

/-- Canonical infeasible 1-constraint, 1-variable 0–1 ILP instance (`0 * y_0 ≤ -1`). -/
def infeasibleZeroOneILP : ZeroOneILPInstance where
  m := 1
  d := 1
  A := Matrix.of fun _ _ ↦ 0
  b := fun _ ↦ -1

lemma infeasibleZeroOneILP_def :
    infeasibleZeroOneILP = ⟨1, 1, Matrix.of fun _ _ ↦ 0, fun _ ↦ -1⟩ := rfl

/-- `infeasibleZeroOneILP` does not belong to `zeroOneILPLanguage`. -/
theorem infeasibleZeroOneILP_not_mem : infeasibleZeroOneILP ∉ zeroOneILPLanguage := by
  rintro ⟨y, _, hle⟩
  have h0 := hle ⟨0, Nat.zero_lt_one⟩
  simp [infeasibleZeroOneILP] at h0

/-- Karp's direct polynomial-time reduction from 3-SAT to 0–1 ILP feasibility:
for each clause `(ℓ₁, ℓ₂, ℓ₃)`, emits the single inequality
`∑_{k : ℓ_k pos} (-y_{v_k}) + ∑_{k : ℓ_k neg} y_{v_k} ≤ (# negated literals) - 1`, which is
equivalently `∑_k (if ℓ_k pos then y_{v_k} else 1 - y_{v_k}) ≥ 1`. -/
def threeSATToZeroOneILP (Φ : ThreeSATInstance) : ZeroOneILPInstance where
  m := Φ.clauses.length
  d := Φ.numVars
  A := Matrix.of fun i j ↦
    let c := Φ.clauses[i]
    (if c.1.1 = j then (if c.1.2 then -1 else 1) else 0) +
    (if c.2.1.1 = j then (if c.2.1.2 then -1 else 1) else 0) +
    (if c.2.2.1 = j then (if c.2.2.2 then -1 else 1) else 0)
  b := fun i ↦
    let c := Φ.clauses[i]
    ((if c.1.2 then 0 else 1) + (if c.2.1.2 then 0 else 1) + (if c.2.2.2 then 0 else 1) : ℤ) - 1

lemma threeSATToZeroOneILP_def (Φ : ThreeSATInstance) :
    threeSATToZeroOneILP Φ =
      { m := Φ.clauses.length
        d := Φ.numVars
        A := Matrix.of fun i j ↦
          let c := Φ.clauses[i]
          (if c.1.1 = j then (if c.1.2 then -1 else 1) else 0) +
          (if c.2.1.1 = j then (if c.2.1.2 then -1 else 1) else 0) +
          (if c.2.2.1 = j then (if c.2.2.2 then -1 else 1) else 0)
        b := fun i ↦
          let c := Φ.clauses[i]
          ((if c.1.2 then 0 else 1) + (if c.2.1.2 then 0 else 1) +
            (if c.2.2.2 then 0 else 1) : ℤ) - 1 } := rfl

/-- Exact soundness and completeness of `Computability.threeSATToZeroOneILP`:
`threeSATToZeroOneILP Φ ∈ zeroOneILPLanguage ↔ Φ ∈ threeSATLanguage`. -/
theorem threeSATToZeroOneILP_mem_iff (Φ : ThreeSATInstance) :
    threeSATToZeroOneILP Φ ∈ zeroOneILPLanguage ↔ Φ ∈ threeSATLanguage := by
  have hlit_sum (lit : ThreeSATLiteral Φ.numVars) (y : Fin Φ.numVars → ℤ) :
      (∑ j : Fin Φ.numVars, (if lit.1 = j then (if lit.2 then (-1 : ℤ) else 1) else 0) * y j) =
        (if lit.2 then -y lit.1 else y lit.1) := by
    rw [Finset.sum_eq_single lit.1]
    · simp only [↓reduceIte]; cases lit.2 <;> simp
    · intro j _ hne; simp [hne.symm]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hclause_iff (c : ThreeSATClause Φ.numVars) (τ : Fin Φ.numVars → Bool) :
      let y : Fin Φ.numVars → ℤ := fun j ↦ if τ j then 1 else 0
      (∑ j : Fin Φ.numVars,
        ((if c.1.1 = j then (if c.1.2 then (-1 : ℤ) else 1) else 0) +
         (if c.2.1.1 = j then (if c.2.1.2 then (-1 : ℤ) else 1) else 0) +
         (if c.2.2.1 = j then (if c.2.2.2 then (-1 : ℤ) else 1) else 0)) * y j) ≤
        ((if c.1.2 then 0 else 1) + (if c.2.1.2 then 0 else 1) +
          (if c.2.2.2 then 0 else 1) : ℤ) - 1 ↔
      c.Satisfies τ := by
    intro y
    have hsum :
        (∑ j : Fin Φ.numVars,
          ((if c.1.1 = j then (if c.1.2 then (-1 : ℤ) else 1) else 0) +
           (if c.2.1.1 = j then (if c.2.1.2 then (-1 : ℤ) else 1) else 0) +
           (if c.2.2.1 = j then (if c.2.2.2 then (-1 : ℤ) else 1) else 0)) * y j) =
        (if c.1.2 then -y c.1.1 else y c.1.1) +
        (if c.2.1.2 then -y c.2.1.1 else y c.2.1.1) +
        (if c.2.2.2 then -y c.2.2.1 else y c.2.2.1) := by
      simp_rw [add_mul, Finset.sum_add_distrib, hlit_sum]
    rw [hsum, ThreeSATClause.satisfies_iff]
    dsimp only [y]
    cases c.1.2 <;> cases c.2.1.2 <;> cases c.2.2.2 <;>
      cases τ c.1.1 <;> cases τ c.2.1.1 <;> cases τ c.2.2.1 <;> decide
  rw [mem_zeroOneILPLanguage_iff, mem_threeSATLanguage_iff, ThreeSATInstance.isSatisfiable_iff]
  constructor
  · rintro ⟨y, hbin, hle⟩
    let τ : Fin Φ.numVars → Bool := fun j ↦ decide (y j = 1)
    have hy_eq : ∀ j : Fin Φ.numVars, y j = if τ j then 1 else 0 := fun j ↦ by
      rcases hbin j with hj | hj <;> simp [τ, hj]
    refine ⟨τ, fun c hc ↦ ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
    have hi_le := hle ⟨i, hi⟩
    simp only [threeSATToZeroOneILP, Matrix.of_apply, hy_eq] at hi_le
    exact (hclause_iff _ τ).mp hi_le
  · rintro ⟨τ, hτ⟩
    refine ⟨fun j ↦ if τ j then 1 else 0, fun j ↦ by cases τ j <;> simp, fun i ↦ ?_⟩
    have hi := (hclause_iff _ τ).mpr (hτ _ (List.getElem_mem i.isLt))
    exact hi

/-- Positive-count helper for entry `idx` of `threeSATToZeroOneILP Φ`. -/
private def threeSATPosCnt (Φ : ThreeSATInstance) (idx : ℕ) : ℕ :=
  let r := idx / (Φ.numVars + 1); let c := idx % (Φ.numVars + 1)
  if decide (c = Φ.numVars) then
    (if !(clauseLit1Pol Φ r) then 1 else 0) + (if !(clauseLit2Pol Φ r) then 1 else 0) +
      (if !(clauseLit3Pol Φ r) then 1 else 0)
  else
    (if decide (clauseLit1Var Φ r = c) && !(clauseLit1Pol Φ r) then 1 else 0) +
    (if decide (clauseLit2Var Φ r = c) && !(clauseLit2Pol Φ r) then 1 else 0) +
    (if decide (clauseLit3Var Φ r = c) && !(clauseLit3Pol Φ r) then 1 else 0)

/-- Negative-count helper for entry `idx` of `threeSATToZeroOneILP Φ`. -/
private def threeSATNegCnt (Φ : ThreeSATInstance) (idx : ℕ) : ℕ :=
  let r := idx / (Φ.numVars + 1); let c := idx % (Φ.numVars + 1)
  if decide (c = Φ.numVars) then 1
  else
    (if decide (clauseLit1Var Φ r = c) && clauseLit1Pol Φ r then 1 else 0) +
    (if decide (clauseLit2Var Φ r = c) && clauseLit2Pol Φ r then 1 else 0) +
    (if decide (clauseLit3Var Φ r = c) && clauseLit3Pol Φ r then 1 else 0)

/-- `Computability.threeSATToZeroOneILP` is computable in deterministic polynomial time from
`encodeThreeSAT` to `encodeZeroOneILP`. -/
theorem computableInPolyTime_threeSATToZeroOneILP :
    ComputableInPolyTime encodeThreeSAT encodeZeroOneILP threeSATToZeroOneILP := by
  let enc1 := encodeProdList encodeThreeSAT unaryUnit
  have hm := computableInPolyTime_numClauses_threeSAT
  have hd := computableInPolyTime_numVars_threeSAT
  have hTotal := pmul hm (padd hd (pconst 1))
  have hFst1 : ComputableInPolyTime enc1 encodeThreeSAT (fun q : ThreeSATInstance × ℕ ↦ q.1) :=
    pfst
  have hSnd1 : ComputableInPolyTime enc1 unaryUnit (fun q : ThreeSATInstance × ℕ ↦ q.2) := psnd
  have hn1 := padd (hFst1.comp hd) (pconst 1)
  have hRow := pdiv hSnd1 hn1
  have hCol := pmod hSnd1 hn1
  have hΦRow := hFst1.prodMk hRow
  have hv1 := hΦRow.comp computableInPolyTime_clauseLit1Var
  have hp1 := hΦRow.comp computableInPolyTime_clauseLit1Pol
  have hv2 := hΦRow.comp computableInPolyTime_clauseLit2Var
  have hp2 := hΦRow.comp computableInPolyTime_clauseLit2Pol
  have hv3 := hΦRow.comp computableInPolyTime_clauseLit3Var
  have hp3 := hΦRow.comp computableInPolyTime_clauseLit3Pol
  let b2n {X Γ : Type} {e : X → List Γ} [Finite Γ] {f : X → Bool}
      (hf : ComputableInPolyTime e encodeBool f) :
      ComputableInPolyTime e unaryUnit (fun x ↦ if f x then 1 else 0) :=
    ComputableInPolyTime.ite hf (pconst 1) (pconst 0)
  have hIsB := peq hCol (hFst1.comp hd)
  have hPosCnt : ComputableInPolyTime enc1 unaryUnit
      (fun q : ThreeSATInstance × ℕ ↦ threeSATPosCnt q.1 q.2) :=
    (ComputableInPolyTime.ite hIsB
      (padd (padd (b2n hp1.not) (b2n hp2.not)) (b2n hp3.not))
      (padd (padd (b2n ((peq hv1 hCol).and hp1.not)) (b2n ((peq hv2 hCol).and hp2.not)))
        (b2n ((peq hv3 hCol).and hp3.not)))).of_eq fun _ ↦ rfl
  have hNegCnt : ComputableInPolyTime enc1 unaryUnit
      (fun q : ThreeSATInstance × ℕ ↦ threeSATNegCnt q.1 q.2) :=
    (ComputableInPolyTime.ite hIsB (pconst 1)
      (padd (padd (b2n ((peq hv1 hCol).and hp1)) (b2n ((peq hv2 hCol).and hp2)))
        (b2n ((peq hv3 hCol).and hp3)))).of_eq fun _ ↦ rfl
  have hSign1 : ComputableInPolyTime enc1 encodeBool
      (fun q : ThreeSATInstance × ℕ ↦ decide (threeSATPosCnt q.1 q.2 < threeSATNegCnt q.1 q.2)) :=
    (hPosCnt.prodMk hNegCnt).comp computableInPolyTime_lt_unary
  have hMag1 : ComputableInPolyTime enc1 unaryUnit
      (fun q : ThreeSATInstance × ℕ ↦
        if decide (threeSATPosCnt q.1 q.2 < threeSATNegCnt q.1 q.2) then
          threeSATNegCnt q.1 q.2 - threeSATPosCnt q.1 q.2
        else threeSATPosCnt q.1 q.2 - threeSATNegCnt q.1 q.2) :=
    ComputableInPolyTime.ite hSign1
      ((hNegCnt.prodMk hPosCnt).comp computableInPolyTime_sub_unary)
      ((hPosCnt.prodMk hNegCnt).comp computableInPolyTime_sub_unary)
  have hEntrySpec (Φ : ThreeSATInstance) {idx : ℕ}
      (hidx : idx < Φ.clauses.length * (Φ.numVars + 1)) :
      (threeSATToZeroOneILP Φ).rowEntries[idx]'(by simpa [threeSATToZeroOneILP] using hidx) =
        (threeSATPosCnt Φ idx : ℤ) - (threeSATNegCnt Φ idx : ℤ) := by
    let r := idx / (Φ.numVars + 1); let c := idx % (Φ.numVars + 1)
    have hr : r < Φ.clauses.length := Nat.div_lt_of_lt_mul (by linarith)
    have hc_le : c < Φ.numVars + 1 := Nat.mod_lt idx (Nat.succ_pos _)
    have hrc : r * (Φ.numVars + 1) + c = idx := by
      dsimp only [r, c]; rw [mul_comm]; exact Nat.div_add_mod idx (Φ.numVars + 1)
    have hlit_diff (lit : ThreeSATLiteral Φ.numVars) (j : Fin Φ.numVars) :
        (if lit.1 = j then (if lit.2 then (-1 : ℤ) else 1) else 0) =
          ((if decide (lit.1.val = j.val) && !lit.2 then 1 else 0 : ℕ) : ℤ) -
          ((if decide (lit.1.val = j.val) && lit.2 then 1 else 0 : ℕ) : ℤ) := by
      by_cases hv : lit.1 = j
      · subst hv; cases lit.2 <;> simp
      · have hv' : lit.1.val ≠ j.val := fun h ↦ hv (Fin.ext h)
        simp [hv, hv']
    have hv1' : clauseLit1Var Φ r = (Φ.clauses[r]'hr).1.1.val := clauseLit1Var_of_lt hr
    have hp1' : clauseLit1Pol Φ r = (Φ.clauses[r]'hr).1.2 := clauseLit1Pol_of_lt hr
    have hv2' : clauseLit2Var Φ r = (Φ.clauses[r]'hr).2.1.1.val := clauseLit2Var_of_lt hr
    have hp2' : clauseLit2Pol Φ r = (Φ.clauses[r]'hr).2.1.2 := clauseLit2Pol_of_lt hr
    have hv3' : clauseLit3Var Φ r = (Φ.clauses[r]'hr).2.2.1.val := clauseLit3Var_of_lt hr
    have hp3' : clauseLit3Pol Φ r = (Φ.clauses[r]'hr).2.2.2 := clauseLit3Pol_of_lt hr
    by_cases hcn : c = Φ.numVars
    · have hget : (threeSATToZeroOneILP Φ).rowEntries[r * (Φ.numVars + 1) + Φ.numVars]? =
          some ((threeSATToZeroOneILP Φ).b ⟨r, hr⟩) :=
        rowEntries_getElem?_b (threeSATToZeroOneILP Φ) hr
      have hidx_eq : r * (Φ.numVars + 1) + Φ.numVars = idx := by
        calc r * (Φ.numVars + 1) + Φ.numVars = r * (Φ.numVars + 1) + c := by rw [hcn]
          _ = idx := hrc
      rw [hidx_eq, List.getElem?_eq_getElem (by simpa [threeSATToZeroOneILP] using hidx)] at hget
      rw [Option.some.inj hget]
      dsimp only [threeSATToZeroOneILP, threeSATPosCnt, threeSATNegCnt]
      change (((if (Φ.clauses[r]'hr).1.2 then 0 else 1) +
        (if (Φ.clauses[r]'hr).2.1.2 then 0 else 1) +
        (if (Φ.clauses[r]'hr).2.2.2 then 0 else 1) : ℤ) - 1) = _
      have hcn' : idx % (Φ.numVars + 1) = Φ.numVars := hcn
      simp only [hcn', decide_true, ↓reduceIte]
      change _ = (((if !(clauseLit1Pol Φ r) then 1 else 0) +
        (if !(clauseLit2Pol Φ r) then 1 else 0) +
        (if !(clauseLit3Pol Φ r) then 1 else 0) : ℕ) : ℤ) - (1 : ℤ)
      rw [hp1', hp2', hp3']
      cases (Φ.clauses[r]'hr).1.2 <;> cases (Φ.clauses[r]'hr).2.1.2 <;>
        cases (Φ.clauses[r]'hr).2.2.2 <;> decide
    · have hclt : c < Φ.numVars := by omega
      have hget : (threeSATToZeroOneILP Φ).rowEntries[r * (Φ.numVars + 1) + c]? =
          some ((threeSATToZeroOneILP Φ).A ⟨r, hr⟩ ⟨c, hclt⟩) :=
        rowEntries_getElem?_A (threeSATToZeroOneILP Φ) hr hclt
      rw [hrc, List.getElem?_eq_getElem (by simpa [threeSATToZeroOneILP] using hidx)] at hget
      rw [Option.some.inj hget]
      dsimp only [threeSATToZeroOneILP, threeSATPosCnt, threeSATNegCnt]
      have hcn' : idx % (Φ.numVars + 1) ≠ Φ.numVars := hcn
      simp only [hcn', decide_false, Bool.false_eq_true, ↓reduceIte, Matrix.of_apply]
      change (if (Φ.clauses[r]'hr).1.1 = ⟨c, hclt⟩ then
          (if (Φ.clauses[r]'hr).1.2 then -1 else 1) else 0) +
        (if (Φ.clauses[r]'hr).2.1.1 = ⟨c, hclt⟩ then
          (if (Φ.clauses[r]'hr).2.1.2 then -1 else 1) else 0) +
        (if (Φ.clauses[r]'hr).2.2.1 = ⟨c, hclt⟩ then
          (if (Φ.clauses[r]'hr).2.2.2 then -1 else 1) else 0) =
        (((if decide (clauseLit1Var Φ r = c) && !(clauseLit1Pol Φ r) then 1 else 0) +
          (if decide (clauseLit2Var Φ r = c) && !(clauseLit2Pol Φ r) then 1 else 0) +
          (if decide (clauseLit3Var Φ r = c) && !(clauseLit3Pol Φ r) then 1 else 0) : ℕ) : ℤ) -
        (((if decide (clauseLit1Var Φ r = c) && clauseLit1Pol Φ r then 1 else 0) +
          (if decide (clauseLit2Var Φ r = c) && clauseLit2Pol Φ r then 1 else 0) +
          (if decide (clauseLit3Var Φ r = c) && clauseLit3Pol Φ r then 1 else 0) : ℕ) : ℤ)
      rw [hv1', hp1', hv2', hp2', hv3', hp3', hlit_diff, hlit_diff, hlit_diff]
      push_cast; ring
  refine mkZeroOneILP_poly hm hd (hTotal.build_bool_list hSign1)
    (hTotal.build_flatMap_bool (hMag1.comp computableInPolyTime_encodeUnaryNat))
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun Φ ↦ ?_) (fun Φ ↦ ?_)
  · refine List.ext_getElem (by simp [threeSATToZeroOneILP]) fun idx h1 h2 ↦ ?_
    have h1' : idx < Φ.clauses.length * (Φ.numVars + 1) := by
      simpa [threeSATToZeroOneILP] using h1
    simp only [ZeroOneILPInstance.rowSigns_def, List.getElem_map, List.getElem_range]
    rw [hEntrySpec Φ h1']
    simp only [decide_eq_decide]
    omega
  · have hmag_eq : (threeSATToZeroOneILP Φ).rowMags =
        (List.range (Φ.clauses.length * (Φ.numVars + 1))).map fun idx ↦
          if decide (threeSATPosCnt Φ idx < threeSATNegCnt Φ idx) then
            threeSATNegCnt Φ idx - threeSATPosCnt Φ idx
          else threeSATPosCnt Φ idx - threeSATNegCnt Φ idx := by
      refine List.ext_getElem (by simp [threeSATToZeroOneILP]) fun idx h1 h2 ↦ ?_
      have h1' : idx < Φ.clauses.length * (Φ.numVars + 1) := by
        simpa [threeSATToZeroOneILP] using h1
      simp only [ZeroOneILPInstance.rowMags_def, List.getElem_map, List.getElem_range]
      rw [hEntrySpec Φ h1']
      by_cases hlt : threeSATPosCnt Φ idx < threeSATNegCnt Φ idx
      · rw [ite_eq_left (decide_eq_true hlt)]; omega
      · rw [ite_eq_right (by rw [decide_eq_false hlt]; decide)]; omega
    rw [hmag_eq, List.flatMap_map]; rfl

/-- Polynomial-time many-one (Karp) reduction from 3-SAT to 0–1 ILP feasibility. -/
theorem polyTimeManyOneReducible_threeSAT_zeroOneILP :
    PolyTimeManyOneReducible encodeThreeSAT encodeZeroOneILP
      threeSATLanguage zeroOneILPLanguage :=
  polyTimeManyOneReducible_iff.mpr
    ⟨threeSATToZeroOneILP, computableInPolyTime_threeSATToZeroOneILP,
     fun Φ ↦ (threeSATToZeroOneILP_mem_iff Φ).symm⟩

/-- Explicit Karp reduction from `Partition` (`List ℕ`) to 0–1 ILP feasibility:
given `xs : List ℕ` with sum `S = xs.sum`, if `S` is odd it emits `infeasibleZeroOneILP`; if `S`
is even it emits the 2-constraint system `∑ j, xs[j] * y_j ≤ S / 2` and
`∑ j, (-xs[j]) * y_j ≤ -(S / 2)`. -/
def partitionToZeroOneILP (xs : List ℕ) : ZeroOneILPInstance :=
  if xs.sum % 2 = 1 then infeasibleZeroOneILP
  else
    { m := 2
      d := xs.length
      A := Matrix.of fun i j ↦ if i.val = 0 then (xs[j] : ℤ) else -(xs[j] : ℤ)
      b := fun i ↦ if i.val = 0 then ((xs.sum / 2 : ℕ) : ℤ) else -((xs.sum / 2 : ℕ) : ℤ) }

lemma partitionToZeroOneILP_def (xs : List ℕ) :
    partitionToZeroOneILP xs =
      if xs.sum % 2 = 1 then infeasibleZeroOneILP
      else
        { m := 2
          d := xs.length
          A := Matrix.of fun i j ↦ if i.val = 0 then (xs[j] : ℤ) else -(xs[j] : ℤ)
          b := fun i ↦ if i.val = 0 then ((xs.sum / 2 : ℕ) : ℤ) else -((xs.sum / 2 : ℕ) : ℤ) } :=
  rfl

/-- Exact soundness and completeness of `Computability.partitionToZeroOneILP`:
`partitionToZeroOneILP xs ∈ zeroOneILPLanguage ↔ xs ∈ partitionLanguage`. -/
theorem partitionToZeroOneILP_mem_iff (xs : List ℕ) :
    partitionToZeroOneILP xs ∈ zeroOneILPLanguage ↔ xs ∈ partitionLanguage := by
  rw [partitionToZeroOneILP_def]
  have hmask_fin : ∀ (ys : List ℕ) (mask : List Bool), mask.length = ys.length →
      maskedSum ys mask true = ∑ j : Fin ys.length, if mask.getD j.val false then ys[j] else 0 := by
    intro ys
    induction ys with
    | nil => intro mask _; simp
    | cons x ys ih =>
      intro mask hml
      cases mask with
      | nil => simp at hml
      | cons b bs =>
        rw [maskedSum_cons]
        change (if (b == true) = true then x else 0) + maskedSum ys bs true =
          ∑ j : Fin (ys.length + 1), if (b :: bs).getD j.val false then (x :: ys)[j.val] else 0
        rw [Fin.sum_univ_succ]
        simp only [Fin.val_zero, List.getD_cons_zero, List.getElem_cons_zero, Fin.val_succ,
          List.getD_cons_succ, List.getElem_cons_succ]
        rw [ih bs (by simpa using hml)]
        rfl
  by_cases hodd : xs.sum % 2 = 1
  · rw [ite_eq_left hodd]
    refine ⟨fun h ↦ (infeasibleZeroOneILP_not_mem h).elim, fun h ↦ ?_⟩
    obtain ⟨mask, hml, hmeq⟩ := (mem_partitionLanguage_iff xs).mp h
    have hsum := maskedSum_true_add_false xs mask hml; omega
  · rw [ite_eq_right hodd, mem_zeroOneILPLanguage_iff, mem_partitionLanguage_iff]
    constructor
    · rintro ⟨y, hbin, hle⟩
      have h0 : (∑ j : Fin xs.length, (xs[j] : ℤ) * y j) ≤ ((xs.sum / 2 : ℕ) : ℤ) := by
        simpa using hle 0
      have h1 : -∑ j : Fin xs.length, (xs[j] : ℤ) * y j ≤ -((xs.sum / 2 : ℕ) : ℤ) := by
        simpa [neg_mul, Finset.sum_neg_distrib] using hle 1
      have heq_int : (∑ j : Fin xs.length, (xs[j] : ℤ) * y j) = ((xs.sum / 2 : ℕ) : ℤ) := by
        linarith
      let mask : List Bool := (List.finRange xs.length).map fun j ↦ decide (y j = 1)
      have hml : mask.length = xs.length := by simp [mask]
      have hT : maskedSum xs mask true = xs.sum / 2 := by
        rw [hmask_fin xs mask hml]
        have hcast : ((∑ j : Fin xs.length, if mask.getD j.val false then xs[j] else 0 : ℕ) : ℤ) =
            ∑ j : Fin xs.length, (xs[j] : ℤ) * y j := by
          rw [Nat.cast_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hget : mask.getD j.val false = decide (y j = 1) := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [mask])]; simp [mask]
          rw [hget]; rcases hbin j with hj | hj <;> simp [hj]
        exact_mod_cast hcast.trans heq_int
      have htot := maskedSum_true_add_false xs mask hml
      exact ⟨mask, hml, by omega⟩
    · rintro ⟨mask, hml, hmeq⟩
      have htot := maskedSum_true_add_false xs mask hml
      have hT : maskedSum xs mask true = xs.sum / 2 := by omega
      let y : Fin xs.length → ℤ := fun j ↦ if mask.getD j.val false then 1 else 0
      have hsum_y : (∑ j : Fin xs.length, (xs[j] : ℤ) * y j) = ((xs.sum / 2 : ℕ) : ℤ) := by
        have h1 := hmask_fin xs mask hml; rw [hT] at h1
        have hcast : ((∑ j : Fin xs.length, if mask.getD j.val false then xs[j] else 0 : ℕ) : ℤ) =
            ∑ j : Fin xs.length, (xs[j] : ℤ) * y j := by
          rw [Nat.cast_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          dsimp only [y]
          cases hm : mask.getD j.val false <;> simp
        exact_mod_cast hcast.symm.trans (by exact_mod_cast h1.symm)
      refine ⟨y, fun j ↦ by cases mask.getD j.val false <;> simp [y], fun i ↦ ?_⟩
      fin_cases i
      · simpa [Matrix.of_apply] using hsum_y.le
      · simpa [Matrix.of_apply, neg_mul, Finset.sum_neg_distrib] using neg_le_neg hsum_y.ge

/-- Polynomial-time many-one (Karp) reduction from binary `Partition` to 0–1 ILP feasibility
(obtained via `partitionLanguage ∈ NP`, Cook–Levin to 3-SAT, and `threeSATToZeroOneILP`). -/
theorem polyTimeManyOneReducible_partition_zeroOneILP :
    PolyTimeManyOneReducible encodeBinaryNatList encodeZeroOneILP
      partitionLanguage zeroOneILPLanguage :=
  (polyTimeManyOneReducible_of_inNP_threeSAT partitionLanguage_inNP).trans
    polyTimeManyOneReducible_threeSAT_zeroOneILP

/-- **Karp's Theorem**: `zeroOneILPLanguage` is unconditionally $\mathrm{NP}$-hard under
`encodeZeroOneILP`. -/
theorem isNPHard_zeroOneILPLanguage : IsNPHard encodeZeroOneILP zeroOneILPLanguage :=
  IsNPHard.of_threeSAT_reducible polyTimeManyOneReducible_threeSAT_zeroOneILP

/-- **Karp's Theorem**: `zeroOneILPLanguage` is unconditionally $\mathrm{NP}$-complete under
`encodeZeroOneILP`. -/
theorem isNPComplete_zeroOneILPLanguage : IsNPComplete encodeZeroOneILP zeroOneILPLanguage :=
  IsNPComplete.of_threeSAT_reducible zeroOneILPLanguage_inNP
    polyTimeManyOneReducible_threeSAT_zeroOneILP

/-- Cook–Karp collapse criterion on `ZeroOneILPInstance`: `zeroOneILPLanguage` lies in
`InP encodeZeroOneILP` if and only if `InP` and `InNP` coincide on all decision languages over
`ZeroOneILPInstance`. -/
theorem inP_zeroOneILPLanguage_iff_eq :
    InP encodeZeroOneILP zeroOneILPLanguage ↔
      {S : Set ZeroOneILPInstance | InP encodeZeroOneILP S} =
        {S : Set ZeroOneILPInstance | InNP encodeZeroOneILP S} :=
  isNPComplete_zeroOneILPLanguage.inP_iff_eq

/-- Universal $\mathrm{P} = \mathrm{NP}$ collapse characterization: `PEqNP` holds if and only if
0–1 ILP feasibility belongs to `InP encodeZeroOneILP`. -/
theorem pEqNP_iff_inP_zeroOneILPLanguage : PEqNP ↔ InP encodeZeroOneILP zeroOneILPLanguage :=
  pEqNP_iff_inP_of_inNP_of_threeSAT_reducible zeroOneILPLanguage_inNP
    polyTimeManyOneReducible_threeSAT_zeroOneILP

/-- Assuming $\mathrm{P} \neq \mathrm{NP}$ (`¬ PEqNP`), 0–1 ILP feasibility is not decidable in
deterministic polynomial time under `encodeZeroOneILP`. -/
theorem not_inP_zeroOneILPLanguage_of_not_pEqNP (h : ¬ PEqNP) :
    ¬ InP encodeZeroOneILP zeroOneILPLanguage :=
  fun hP ↦ h (pEqNP_iff_inP_zeroOneILPLanguage.mpr hP)

/-! ### Section 5: Unit-Box Augmentation and Continuous Polyhedral Isolation Gap -/

/-- Unit-box augmentation `withUnitBox I`: appends to `I : ZeroOneILPInstance` the `2 * I.d`
linear constraints `y_j ≤ 1` and `-y_j ≤ 0` (`j < I.d`), forcing every real solution of `A y ≤ b`
into the unit hypercube `[0, 1]^{I.d}`. -/
def withUnitBox (I : ZeroOneILPInstance) : ZeroOneILPInstance where
  m := I.m + 2 * I.d
  d := I.d
  A := Matrix.of fun i j ↦
    if h : i.val < I.m then I.A ⟨i.val, h⟩ j
    else if i.val < I.m + I.d then (if i.val - I.m = j.val then 1 else 0)
    else (if i.val - (I.m + I.d) = j.val then -1 else 0)
  b := fun i ↦
    if h : i.val < I.m then I.b ⟨i.val, h⟩
    else if i.val < I.m + I.d then 1
    else 0

lemma withUnitBox_def (I : ZeroOneILPInstance) :
    withUnitBox I =
      { m := I.m + 2 * I.d
        d := I.d
        A := Matrix.of fun i j ↦
          if h : i.val < I.m then I.A ⟨i.val, h⟩ j
          else if i.val < I.m + I.d then (if i.val - I.m = j.val then 1 else 0)
          else (if i.val - (I.m + I.d) = j.val then -1 else 0)
        b := fun i ↦
          if h : i.val < I.m then I.b ⟨i.val, h⟩
          else if i.val < I.m + I.d then 1
          else 0 } := rfl

/-- The half-space polyhedron of `withUnitBox I` equals the intersection of the half-space
polyhedron of `I` with `Set.Icc (0 : Fin I.d → ℝ) 1`. -/
theorem mem_halfspacePolyhedron_withUnitBox_iff (I : ZeroOneILPInstance) (y : Fin I.d → ℝ) :
    y ∈ ((withUnitBox I).A.map (Int.cast : ℤ → ℝ)).halfspacePolyhedron
        (fun i ↦ ((withUnitBox I).b i : ℝ)) ↔
      y ∈ (I.A.map (Int.cast : ℤ → ℝ)).halfspacePolyhedron (fun i ↦ (I.b i : ℝ)) ∧
        y ∈ Set.Icc (0 : Fin I.d → ℝ) 1 := by
  have hsingle (j : Fin I.d) (c : ℝ) :
      (∑ k : Fin I.d, (if j.val = k.val then c else (0 : ℝ)) * y k) = c * y j := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj; simp [show j.val ≠ k.val from fun h ↦ hkj (Fin.ext h).symm]
    · intro hj; exact (hj (Finset.mem_univ j)).elim
  have hmem_wb :
      y ∈ ((withUnitBox I).A.map (Int.cast : ℤ → ℝ)).halfspacePolyhedron
          (fun i ↦ ((withUnitBox I).b i : ℝ)) ↔
        ∀ i : Fin (I.m + 2 * I.d),
          (∑ k : Fin I.d, ((withUnitBox I).A i k : ℝ) * y k) ≤ ((withUnitBox I).b i : ℝ) := by
    change (∀ i : Fin (I.m + 2 * I.d),
      ((withUnitBox I).A.map (Int.cast : ℤ → ℝ)).mulVec y i ≤ ((withUnitBox I).b i : ℝ)) ↔ _
    rfl
  rw [hmem_wb, Matrix.mem_halfspacePolyhedron_iff, Pi.le_def, Set.mem_Icc, Pi.le_def, Pi.le_def]
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply, Pi.one_apply]
  constructor
  · intro h
    refine ⟨fun i ↦ ?_, fun j ↦ ?_, fun j ↦ ?_⟩
    · simpa [withUnitBox, i.isLt] using h ⟨i.val, by omega⟩
    · have hi := h ⟨I.m + I.d + j.val, by omega⟩
      have hcast : ∀ k : Fin I.d,
          ((if j.val = k.val then (-1 : ℤ) else 0 : ℤ) : ℝ) = if j.val =
              k.val then (-1 : ℝ) else 0 :=
        fun k ↦ by split_ifs <;> simp
      simp only [withUnitBox, show ¬ I.m + I.d + j.val < I.m by omega,
        show ¬ I.m + I.d + j.val < I.m + I.d by omega, ↓reduceDIte, ↓reduceIte,
        Nat.add_sub_cancel_left, Int.cast_zero, Matrix.of_apply, hcast] at hi
      rw [hsingle j (-1)] at hi; linarith
    · have hi := h ⟨I.m + j.val, by omega⟩
      have hcast : ∀ k : Fin I.d,
          ((if j.val = k.val then (1 : ℤ) else 0 : ℤ) : ℝ) = if j.val = k.val then (1 : ℝ) else 0 :=
        fun k ↦ by split_ifs <;> simp
      simp only [withUnitBox, show ¬ I.m + j.val < I.m by omega,
        show I.m + j.val < I.m + I.d by omega, ↓reduceDIte, ↓reduceIte,
        Nat.add_sub_cancel_left, Int.cast_one, Matrix.of_apply, hcast] at hi
      rw [hsingle j 1, one_mul] at hi; exact hi
  · rintro ⟨hA, h0, h1⟩ i
    by_cases hlt1 : i.val < I.m
    · simpa [withUnitBox, hlt1] using hA ⟨i.val, hlt1⟩
    · by_cases hlt2 : i.val < I.m + I.d
      · let j : Fin I.d := ⟨i.val - I.m, by omega⟩
        have hcast : ∀ k : Fin I.d,
            ((if j.val = k.val then (1 : ℤ) else 0 : ℤ) : ℝ) = if j.val =
                k.val then (1 : ℝ) else 0 :=
          fun k ↦ by split_ifs <;> simp
        simp only [withUnitBox, hlt1, hlt2, ↓reduceDIte, ↓reduceIte, Int.cast_one, Matrix.of_apply]
        change (∑ k : Fin I.d, ((if j.val = k.val then (1 : ℤ) else 0 : ℤ) : ℝ) * y k) ≤ 1
        simp_rw [hcast]; rw [hsingle j 1, one_mul]; exact h1 j
      · let j : Fin I.d := ⟨i.val - (I.m + I.d), by omega⟩
        have hcast : ∀ k : Fin I.d,
            ((if j.val = k.val then (-1 : ℤ) else 0 : ℤ) : ℝ) = if j.val =
                k.val then (-1 : ℝ) else 0 :=
          fun k ↦ by split_ifs <;> simp
        simp only [withUnitBox, hlt1, hlt2, ↓reduceDIte, ↓reduceIte, Int.cast_zero, Matrix.of_apply]
        change (∑ k : Fin I.d, ((if j.val = k.val then (-1 : ℤ) else 0 : ℤ) : ℝ) * y k) ≤ 0
        simp_rw [hcast]; rw [hsingle j (-1)]; linarith [h0 j]

/-- An integer vector `z : Fin I.d → ℤ` satisfies the linear system of `withUnitBox I` if and only
if `I ∈ zeroOneILPLanguage`. -/
theorem exists_int_sol_withUnitBox_iff (I : ZeroOneILPInstance) :
    (∃ z : Fin I.d → ℤ, ∀ i : Fin (withUnitBox I).m,
      (∑ j : Fin I.d, (withUnitBox I).A i j * z j) ≤ (withUnitBox I).b i) ↔
      I ∈ zeroOneILPLanguage := by
  rw [isZeroOneILPFeasible_iff_exists_intPoints_Icc]
  constructor
  · rintro ⟨z, hz⟩
    have hpoly : (fun j : Fin I.d ↦ (z j : ℝ)) ∈
        ((withUnitBox I).A.map (Int.cast : ℤ → ℝ)).halfspacePolyhedron
          (fun i ↦ ((withUnitBox I).b i : ℝ)) := by
      intro i
      change (∑ j : Fin I.d, ((withUnitBox I).A i j : ℝ) * (z j : ℝ)) ≤ ((withUnitBox I).b i : ℝ)
      exact_mod_cast hz i
    obtain ⟨hA, hbox⟩ := (mem_halfspacePolyhedron_withUnitBox_iff I _).mp hpoly
    exact ⟨fun j ↦ (z j : ℝ), ⟨intCast_mem_intPoints z, hbox⟩, hA⟩
  · rintro ⟨y, ⟨⟨z, rfl⟩, hbox⟩, hA⟩
    have hpoly := (mem_halfspacePolyhedron_withUnitBox_iff I (fun j ↦ (z j : ℝ))).mpr ⟨hA, hbox⟩
    refine ⟨z, fun i ↦ ?_⟩
    have hi : (∑ j : Fin I.d, ((withUnitBox I).A i j : ℝ) * (z j : ℝ)) ≤
        ((withUnitBox I).b i : ℝ) := hpoly i
    exact_mod_cast hi

/-- Unit-box augmentation preserves 0–1 ILP feasibility. -/
theorem mem_zeroOneILPLanguage_withUnitBox_iff (I : ZeroOneILPInstance) :
    withUnitBox I ∈ zeroOneILPLanguage ↔ I ∈ zeroOneILPLanguage := by
  rw [isZeroOneILPFeasible_iff_exists_intPoints_Icc, isZeroOneILPFeasible_iff_exists_intPoints_Icc]
  refine exists_congr fun (y : Fin I.d → ℝ) ↦ ?_
  change (y ∈ intPoints (Fin I.d) ∩ Set.Icc (0 : Fin I.d → ℝ) 1 ∧
      y ∈ ((withUnitBox I).A.map (Int.cast : ℤ → ℝ)).halfspacePolyhedron
        (fun i ↦ ((withUnitBox I).b i : ℝ))) ↔ _
  rw [mem_halfspacePolyhedron_withUnitBox_iff]
  exact ⟨fun ⟨hb, hA, _⟩ ↦ ⟨hb, hA⟩, fun ⟨hb, hA⟩ ↦ ⟨hb, hA, hb.2⟩⟩

private lemma rowEntries_getElem_eq (I : ZeroOneILPInstance) {k : ℕ}
    (hk : k < I.rowEntries.length) :
    let r := k / (I.d + 1); let c := k % (I.d + 1)
    have hr : r < I.m := Nat.div_lt_of_lt_mul (by
      rw [ZeroOneILPInstance.length_rowEntries] at hk; linarith)
    I.rowEntries[k]'hk = if hc : c < I.d then I.A ⟨r, hr⟩ ⟨c, hc⟩ else I.b ⟨r, hr⟩ := by
  intro r c hr
  have hrc : r * (I.d + 1) + c = k := by
    dsimp only [r, c]; rw [mul_comm]; exact Nat.div_add_mod k (I.d + 1)
  have hc_lt : c < I.d + 1 := Nat.mod_lt k (Nat.succ_pos I.d)
  by_cases hc : c < I.d
  · rw [dite_eq_left hc]
    have h := rowEntries_getElem?_A I hr hc
    rw [hrc, List.getElem?_eq_getElem hk] at h; exact Option.some.inj h
  · rw [dite_eq_right hc]
    have hceq : c = I.d := by omega
    have h := rowEntries_getElem?_b I hr
    have hk_eq : r * (I.d + 1) + I.d = k := by
      calc r * (I.d + 1) + I.d = r * (I.d + 1) + c := by rw [hceq]
        _ = k := hrc
    rw [hk_eq, List.getElem?_eq_getElem hk] at h; exact Option.some.inj h

/-- `Computability.withUnitBox` is computable in deterministic polynomial time under
`encodeZeroOneILP`. -/
theorem computableInPolyTime_withUnitBox :
    ComputableInPolyTime encodeZeroOneILP encodeZeroOneILP withUnitBox := by
  let enc1 := encodeProdList encodeZeroOneILP unaryUnit
  have hFst : ComputableInPolyTime enc1 encodeZeroOneILP (fun q : ZeroOneILPInstance × ℕ ↦ q.1) :=
    pfst
  have hSnd : ComputableInPolyTime enc1 unaryUnit (fun q : ZeroOneILPInstance × ℕ ↦ q.2) := psnd
  have hd1 := padd (hFst.comp poly_ilp_d) (pconst 1)
  have hq := pdiv hSnd hd1; have hr := pmod hSnd hd1
  have hlen := pmul poly_ilp_d (padd poly_ilp_d (pconst 1))
  have hSigns := papp poly_ilp_signs
    (papp (hlen.build_bool_list (pconst false)) (hlen.build_bool_list (peq hq hr)))
  have hMags := papp poly_ilp_magBits (papp
    (hlen.build_flatMap_bool
      (ComputableInPolyTime.ite ((peq hq hr).or (peq hr (hFst.comp poly_ilp_d)))
        (pconst [true, false]) (pconst [false])))
    (hlen.build_flatMap_bool
      (ComputableInPolyTime.ite (peq hq hr) (pconst [true, false]) (pconst [false]))))
  have hrow_split (I : ZeroOneILPInstance) :
      (withUnitBox I).rowEntries =
        I.rowEntries ++
        ((List.range (I.d * (I.d + 1))).map fun idx ↦
          if idx / (I.d + 1) = idx % (I.d + 1) ∨ idx % (I.d + 1) = I.d then (1 : ℤ) else 0) ++
        ((List.range (I.d * (I.d + 1))).map fun idx ↦
          if idx / (I.d + 1) = idx % (I.d + 1) then (-1 : ℤ) else 0) := by
    refine List.ext_getElem (by simp [withUnitBox]; ring) fun k hk₁ hk₂ ↦ ?_
    rw [rowEntries_getElem_eq (withUnitBox I) hk₁]
    simp only [ZeroOneILPInstance.length_rowEntries, withUnitBox, Matrix.of_apply] at hk₁ ⊢
    have hrc : k / (I.d + 1) * (I.d + 1) + k % (I.d + 1) = k := by
      rw [mul_comm]; exact Nat.div_add_mod k (I.d + 1)
    have hr_lt : k / (I.d + 1) < I.m + 2 * I.d := Nat.div_lt_of_lt_mul (by linarith)
    have hc_lt : k % (I.d + 1) < I.d + 1 := Nat.mod_lt k (Nat.succ_pos I.d)
    by_cases hrm : k / (I.d + 1) < I.m
    · have hkl : k < I.rowEntries.length := by
        rw [ZeroOneILPInstance.length_rowEntries]; nlinarith
      rw [List.getElem_append_left (by simp only [List.length_append]; omega),
        List.getElem_append_left hkl, rowEntries_getElem_eq I hkl]
      by_cases hc : k % (I.d + 1) < I.d <;> simp [hrm, hc]
    · by_cases hrmd : k / (I.d + 1) < I.m + I.d
      · have hge : I.rowEntries.length ≤ k := by
          rw [ZeroOneILPInstance.length_rowEntries]
          have : I.m * (I.d + 1) ≤ k / (I.d + 1) * (I.d + 1) := Nat.mul_le_mul_right _ (by omega)
          omega
        have hlt2 : k < I.rowEntries.length + I.d * (I.d + 1) := by
          rw [ZeroOneILPInstance.length_rowEntries]
          have : (k / (I.d + 1) + 1) * (I.d + 1) ≤ (I.m + I.d) * (I.d + 1) :=
            Nat.mul_le_mul_right _ (by omega)
          linarith
        rw [List.getElem_append_left (by simpa [List.length_append] using hlt2),
          List.getElem_append_right hge]
        simp only [List.getElem_map, List.getElem_range]
        have hsub : k - I.rowEntries.length =
            (k / (I.d + 1) - I.m) * (I.d + 1) + k % (I.d + 1) := by
          have h1 : I.m * (I.d + 1) ≤ k / (I.d + 1) * (I.d + 1) :=
            Nat.mul_le_mul_right _ (by omega)
          calc k - I.rowEntries.length
              = k / (I.d + 1) * (I.d + 1) + k % (I.d + 1) - I.m * (I.d + 1) := by
                rw [ZeroOneILPInstance.length_rowEntries, hrc]
            _ = (k / (I.d + 1) - I.m) * (I.d + 1) + k % (I.d + 1) := by
                rw [Nat.sub_mul, Nat.sub_add_comm h1]
        have hdiv : (k - I.rowEntries.length) / (I.d + 1) = k / (I.d + 1) - I.m := by
          rw [hsub, mul_comm, Nat.mul_add_div (Nat.succ_pos I.d), Nat.div_eq_of_lt hc_lt, add_zero]
        have hmod : (k - I.rowEntries.length) % (I.d + 1) = k % (I.d + 1) := by
          rw [hsub, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hc_lt]
        rw [hdiv, hmod]
        by_cases hc : k % (I.d + 1) < I.d
        · simp [hrm, hrmd, hc, show k % (I.d + 1) ≠ I.d by omega]
        · have hceq : k % (I.d + 1) = I.d := by omega
          simp [hrm, hrmd, hceq]
      · have hge : I.rowEntries.length + I.d * (I.d + 1) ≤ k := by
          rw [ZeroOneILPInstance.length_rowEntries, ← add_mul]
          have : (I.m + I.d) * (I.d + 1) ≤ k / (I.d + 1) * (I.d + 1) :=
            Nat.mul_le_mul_right _ (by omega)
          omega
        rw [List.getElem_append_right (by simpa using hge)]
        simp only [List.length_append, List.length_map, List.length_range, List.getElem_map,
          List.getElem_range]
        have hsub : k - (I.rowEntries.length + I.d * (I.d + 1)) =
            (k / (I.d + 1) - (I.m + I.d)) * (I.d + 1) + k % (I.d + 1) := by
          have h1 : (I.m + I.d) * (I.d + 1) ≤ k / (I.d + 1) * (I.d + 1) :=
            Nat.mul_le_mul_right _ (by omega)
          calc k - (I.rowEntries.length + I.d * (I.d + 1))
              = k / (I.d + 1) * (I.d + 1) + k % (I.d + 1) - (I.m + I.d) * (I.d + 1) := by
                rw [ZeroOneILPInstance.length_rowEntries, ← add_mul, hrc]
            _ = (k / (I.d + 1) - (I.m + I.d)) * (I.d + 1) + k % (I.d + 1) := by
                rw [Nat.sub_mul, Nat.sub_add_comm h1]
        have hdiv :
            (k - (I.rowEntries.length + I.d * (I.d + 1))) / (I.d + 1) =
              k / (I.d + 1) - (I.m + I.d) := by
          rw [hsub, mul_comm, Nat.mul_add_div (Nat.succ_pos I.d), Nat.div_eq_of_lt hc_lt, add_zero]
        have hmod : (k - (I.rowEntries.length + I.d * (I.d + 1))) % (I.d + 1) = k % (I.d + 1) := by
          rw [hsub, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hc_lt]
        rw [hdiv, hmod]
        by_cases hc : k % (I.d + 1) < I.d
        · simp [hrm, hrmd, hc]
        · have hceq : k % (I.d + 1) = I.d := by omega
          have hne : k / (I.d + 1) - (I.m + I.d) ≠ I.d := by omega
          simp [hrm, hrmd, hceq, hne]
  exact mkZeroOneILP_poly (padd poly_ilp_m (pmul (pconst 2) poly_ilp_d)) poly_ilp_d hSigns hMags
    (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun I ↦ by
      rw [ZeroOneILPInstance.rowSigns_def, hrow_split I, List.map_append, List.map_append,
        List.append_assoc, ZeroOneILPInstance.rowSigns_def]
      congr 1; congr 1
      · rw [List.map_map]
        refine List.map_congr_left fun _ _ ↦ by dsimp only [Function.comp_def]; split_ifs <;> decide
      · rw [List.map_map]
        refine List.map_congr_left fun idx _ ↦ by
          dsimp only [Function.comp_def]
          by_cases h : idx / (I.d + 1) = idx % (I.d + 1)
          · rw [ite_eq_left h, decide_eq_true h]; rfl
          · rw [ite_eq_right h, decide_eq_false h]; rfl)
    (fun I ↦ by
      rw [ZeroOneILPInstance.rowMags_def, hrow_split I, List.map_append, List.map_append,
        List.flatMap_append, List.flatMap_append, List.append_assoc, ZeroOneILPInstance.rowMags_def]
      congr 1; congr 1
      · rw [List.map_map, List.flatMap_map]
        refine List.flatMap_congr fun idx _ ↦ by
          dsimp only [Function.comp_def]
          by_cases h : idx / (I.d + 1) = idx % (I.d + 1) ∨ idx % (I.d + 1) = I.d
          · rw [ite_eq_left h, ite_eq_left (by simpa [Bool.or_eq_true] using h)]
            simp [encodeUnaryNat_def]
          · rw [ite_eq_right h, ite_eq_right (by simpa [Bool.or_eq_true] using h)]
            simp [encodeUnaryNat_def]
      · rw [List.map_map, List.flatMap_map]
        refine List.flatMap_congr fun idx _ ↦ by
          dsimp only [Function.comp_def]
          by_cases h : idx / (I.d + 1) = idx % (I.d + 1)
          · rw [ite_eq_left h, ite_eq_left (by simpa using h)]; simp [encodeUnaryNat_def]
          · rw [ite_eq_right h, ite_eq_right (by simpa using h)]; simp [encodeUnaryNat_def])

/-- Core rounding-feasibility lemma: if `y ∈ P(A, b)` satisfies
`|y j - round (y j)| < 1 / (2 * (∑ i, ∑ k, |A i k| + 1))` for all `j`, then `z j := round (y j)`
satisfies `A z ≤ b`. -/
private lemma round_sol_of_forall_abs_sub_round_lt {m d : Type*} [Fintype m] [Fintype d]
    (A : Matrix m d ℤ) (b : m → ℤ) (y : d → ℝ)
    (hy : y ∈ (A.map (Int.cast : ℤ → ℝ)).halfspacePolyhedron (fun i ↦ (b i : ℝ)))
    (hclose : ∀ j : d,
      |y j - (round (y j) : ℝ)| < (1 : ℝ) / (2 * ((∑ i : m, ∑ k : d, |(A i k : ℝ)|) + 1))) :
    ∀ i : m, (∑ j : d, A i j * round (y j)) ≤ b i := by
  set M : ℝ := ∑ i : m, ∑ k : d, |(A i k : ℝ)|
  have hM_nonneg : 0 ≤ M :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun k _ ↦ abs_nonneg _
  set δ : ℝ := 1 / (2 * (M + 1))
  have hden_pos : (0 : ℝ) < 2 * (M + 1) := by linarith
  intro i
  by_contra hlt
  have hi_ge : (b i : ℝ) + 1 ≤ ∑ j : d, (A i j : ℝ) * (round (y j) : ℝ) := by
    have : b i + 1 ≤ ∑ j : d, A i j * round (y j) := by omega
    exact_mod_cast this
  have hy_i : ∑ j : d, (A i j : ℝ) * y j ≤ (b i : ℝ) := by
    simpa [Matrix.mem_halfspacePolyhedron_iff, Pi.le_def, Matrix.mulVec, dotProduct] using hy i
  have hrow_le_M : ∑ j : d, |(A i j : ℝ)| ≤ M :=
    Finset.single_le_sum (f := fun r ↦ ∑ k : d, |(A r k : ℝ)|)
      (fun r _ ↦ Finset.sum_nonneg fun k _ ↦ abs_nonneg _) (Finset.mem_univ i)
  have hdiff : ∑ j : d, (A i j : ℝ) * ((round (y j) : ℝ) - y j) ≤
      (∑ j : d, |(A i j : ℝ)|) * δ := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have habs : |(A i j : ℝ) * ((round (y j) : ℝ) - y j)| ≤ |(A i j : ℝ)| * δ := by
      rw [abs_mul, abs_sub_comm]
      exact mul_le_mul_of_nonneg_left (hclose j).le (abs_nonneg _)
    exact (le_abs_self _).trans habs
  have hsum_split : (∑ j : d, (A i j : ℝ) * (round (y j) : ℝ)) -
      (∑ j : d, (A i j : ℝ) * y j) =
      ∑ j : d, (A i j : ℝ) * ((round (y j) : ℝ) - y j) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hMδ : (∑ j : d, |(A i j : ℝ)|) * δ < 1 := by
    have h1 : (∑ j : d, |(A i j : ℝ)|) * δ ≤ M * δ :=
      mul_le_mul_of_nonneg_right hrow_le_M (div_nonneg zero_le_one hden_pos.le)
    have h2 : M * δ < 1 := by dsimp only [δ]; rw [mul_one_div, div_lt_one hden_pos]; linarith
    linarith
  linarith

/-- **Continuous Polyhedral Isolation Gap for Infeasible Integer Systems.**
If an integer linear system `A z ≤ b` (`A : Matrix m d ℤ`, `b : m → ℤ`) has no integer solution
`z : d → ℤ`, then every real point `y` satisfying `A y ≤ b` has a coordinate `j : d` whose
distance `|y j - round (y j)|` to the nearest integer is at least
`1 / (2 * ((∑ i, ∑ k, |(A i k : ℝ)|) + 1))`. -/
theorem exists_abs_sub_round_ge_of_infeasible {m d : Type*} [Fintype m] [Fintype d]
    (A : Matrix m d ℤ) (b : m → ℤ)
    (hinfeas : ¬ ∃ z : d → ℤ, ∀ i : m, (∑ j : d, A i j * z j) ≤ b i)
    (y : d → ℝ) (hy : y ∈ (A.map (Int.cast : ℤ → ℝ)).halfspacePolyhedron (fun i ↦ (b i : ℝ))) :
    ∃ j : d, (1 : ℝ) / (2 * ((∑ i : m, ∑ k : d, |(A i k : ℝ)|) + 1)) ≤
      |y j - (round (y j) : ℝ)| := by
  by_contra hno
  push Not at hno
  exact hinfeas ⟨fun j ↦ round (y j), round_sol_of_forall_abs_sub_round_lt A b y hy hno⟩

/-- Polyhedral isolation gap specialized to `withUnitBox I` for any infeasible
`I ∉ zeroOneILPLanguage`. -/
theorem exists_abs_sub_round_ge_withUnitBox (I : ZeroOneILPInstance)
    (hinfeas : I ∉ zeroOneILPLanguage) (y : Fin I.d → ℝ)
    (hy : y ∈ ((withUnitBox I).A.map (Int.cast : ℤ → ℝ)).halfspacePolyhedron
      (fun i ↦ ((withUnitBox I).b i : ℝ))) :
    ∃ j : Fin I.d,
      (1 : ℝ) / (2 * ((∑ i : Fin (withUnitBox I).m, ∑ k : Fin I.d,
        |((withUnitBox I).A i k : ℝ)|) + 1)) ≤ |y j - (round (y j) : ℝ)| :=
  exists_abs_sub_round_ge_of_infeasible (withUnitBox I).A (withUnitBox I).b
    (fun h ↦ hinfeas ((exists_int_sol_withUnitBox_iff I).mp h)) y hy

/-- Direct polyhedral isolation gap on `[0, 1]^{I.d}` for an infeasible `I ∉ zeroOneILPLanguage`:
for every `y ∈ [0, 1]^{I.d}` satisfying `A y ≤ b`, there exists `j : Fin I.d` with
`|y j - round (y j)| ≥ 1 / (2 * ((∑ i, ∑ k, |(I.A i k : ℝ)|) + 1))`. -/
theorem exists_abs_sub_round_ge_of_not_mem_zeroOneILPLanguage (I : ZeroOneILPInstance)
    (hinfeas : I ∉ zeroOneILPLanguage) (y : Fin I.d → ℝ)
    (hy_poly : y ∈ (I.A.map (Int.cast : ℤ → ℝ)).halfspacePolyhedron (fun i ↦ (I.b i : ℝ)))
    (hy_box : y ∈ Set.Icc (0 : Fin I.d → ℝ) 1) :
    ∃ j : Fin I.d,
      (1 : ℝ) / (2 * ((∑ i : Fin I.m, ∑ k : Fin I.d, |(I.A i k : ℝ)|) + 1)) ≤
        |y j - (round (y j) : ℝ)| := by
  by_contra hno
  push Not at hno
  have hM_nonneg : (0 : ℝ) ≤ ∑ i : Fin I.m, ∑ k : Fin I.d, |(I.A i k : ℝ)| :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun k _ ↦ abs_nonneg _
  have hδ_le_half :
      (1 : ℝ) / (2 * ((∑ i : Fin I.m, ∑ k : Fin I.d, |(I.A i k : ℝ)|) + 1)) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hz_bin : ∀ j : Fin I.d, round (y j) = 0 ∨ round (y j) = 1 := fun j ↦ by
    have h0 : (0 : ℝ) ≤ y j := hy_box.1 j
    have h1 : y j ≤ 1 := hy_box.2 j
    have hdist : |y j - (round (y j) : ℝ)| < 1 / 2 := lt_of_lt_of_le (hno j) hδ_le_half
    have hzi0 : (-1 : ℤ) < round (y j) := by
      exact_mod_cast (by linarith [(abs_sub_lt_iff.mp hdist).1] : (-1 : ℝ) < (round (y j) : ℝ))
    have hzi1 : round (y j) < 2 := by
      exact_mod_cast (by linarith [(abs_sub_lt_iff.mp hdist).2] : (round (y j) : ℝ) < 2)
    omega
  exact hinfeas ⟨fun j ↦ round (y j), hz_bin,
    round_sol_of_forall_abs_sub_round_lt I.A I.b y hy_poly hno⟩

/-! ### Section 6: Tractable Base Cases and Concrete Benchmark Witnesses -/

/-- The zero vector `0 : Fin I.d → ℤ` is a 0–1 solution of `I` iff `∀ i, 0 ≤ I.b i`. -/
theorem isZeroOneILPSolution_zero_iff (I : ZeroOneILPInstance) :
    IsZeroOneILPSolution I 0 ↔ ∀ i : Fin I.m, 0 ≤ I.b i := by
  simp [isZeroOneILPSolution_iff]

/-- Nonnegative-RHS tractability: whenever `∀ i, 0 ≤ I.b i`, `I ∈ zeroOneILPLanguage`. -/
theorem mem_zeroOneILPLanguage_of_nonneg_b (I : ZeroOneILPInstance)
    (hb : ∀ i : Fin I.m, 0 ≤ I.b i) : I ∈ zeroOneILPLanguage :=
  ⟨0, (isZeroOneILPSolution_zero_iff I).mpr hb⟩

/-- Zero-variable tractability (`I.d = 0`): `I ∈ zeroOneILPLanguage ↔ ∀ i, 0 ≤ I.b i`. -/
theorem mem_zeroOneILPLanguage_of_d_eq_zero_iff (I : ZeroOneILPInstance) (hd : I.d = 0) :
    I ∈ zeroOneILPLanguage ↔ ∀ i : Fin I.m, 0 ≤ I.b i := by
  refine ⟨fun ⟨y, _, hle⟩ i ↦ ?_, mem_zeroOneILPLanguage_of_nonneg_b I⟩
  have h0 : (∑ j : Fin I.d, I.A i j * y j) = 0 := by
    rcases I with ⟨m, d, A, b⟩; dsimp only at hd; subst hd; simp
  simpa [h0] using hle i

/-- Concrete non-degenerate feasible 0–1 ILP benchmark: `2` variables, `2` constraints
`y₀ + y₁ ≤ 1` and `-y₀ - 2 y₁ ≤ -2`, uniquely solved by `y = (0, 1)`. -/
def feasibleBenchmarkZeroOneILP : ZeroOneILPInstance where
  m := 2
  d := 2
  A := Matrix.of fun i j ↦ match i.val, j.val with
    | 0, 0 => 1 | 0, 1 => 1 | 1, 0 => -1 | _, _ => -2
  b := fun i ↦ if i.val = 0 then 1 else -2

/-- Concrete infeasible 0–1 ILP benchmark with a nonempty continuous LP relaxation: `2` variables,
`2` constraints `2 y₀ + 2 y₁ ≤ 1` and `-2 y₀ - 2 y₁ ≤ -1` (i.e. `y₀ + y₁ = 1/2`), feasible in
`[0, 1]²` at `(1/4, 1/4)` yet infeasible over `{0, 1}²`. -/
def fractionalGapBenchmarkZeroOneILP : ZeroOneILPInstance where
  m := 2
  d := 2
  A := Matrix.of fun i _ ↦ if i.val = 0 then 2 else -2
  b := fun i ↦ if i.val = 0 then 1 else -1

/-- `feasibleBenchmarkZeroOneILP` belongs to `zeroOneILPLanguage` (witnessed by `y = (0, 1)`). -/
theorem feasibleBenchmarkZeroOneILP_mem : feasibleBenchmarkZeroOneILP ∈ zeroOneILPLanguage := by
  refine ⟨fun j ↦ if j.val = 0 then 0 else 1, fun j ↦ by fin_cases j <;> simp, fun i ↦ ?_⟩
  change (∑ j : Fin 2, feasibleBenchmarkZeroOneILP.A i j * (if j.val = 0 then (0 : ℤ) else 1)) ≤
    feasibleBenchmarkZeroOneILP.b i
  rw [Fin.sum_univ_two]
  fin_cases i <;> decide

/-- `fractionalGapBenchmarkZeroOneILP` has no binary integer solution. -/
theorem fractionalGapBenchmarkZeroOneILP_not_mem :
    fractionalGapBenchmarkZeroOneILP ∉ zeroOneILPLanguage := by
  rintro ⟨y, hbin, hle⟩
  let y' : Fin 2 → ℤ := y
  have h0 : 2 * y' 0 + 2 * y' 1 ≤ 1 := by
    have h := hle ⟨0, by decide⟩
    change (∑ j : Fin 2, (2 : ℤ) * y' j) ≤ 1 at h
    rwa [Fin.sum_univ_two] at h
  have h1 : (-2) * y' 0 + (-2) * y' 1 ≤ -1 := by
    have h := hle ⟨1, by decide⟩
    change (∑ j : Fin 2, (-2 : ℤ) * y' j) ≤ -1 at h
    rwa [Fin.sum_univ_two] at h
  omega

/-- Sharpness witness for the continuous LP relaxation: `fractionalGapBenchmarkZeroOneILP` is
feasible in `[0, 1]²` at `y = (1/4, 1/4)`, separating LP relaxation feasibility from 0–1 ILP
feasibility. -/
theorem fractionalGapBenchmarkZeroOneILP_lp_feasible :
    (fun _ : Fin fractionalGapBenchmarkZeroOneILP.d ↦ (1 / 4 : ℝ)) ∈
      (fractionalGapBenchmarkZeroOneILP.A.map (Int.cast : ℤ → ℝ)).halfspacePolyhedron
        (fun i ↦ (fractionalGapBenchmarkZeroOneILP.b i : ℝ)) ∧
    (fun _ : Fin fractionalGapBenchmarkZeroOneILP.d ↦ (1 / 4 : ℝ)) ∈
      Set.Icc (0 : Fin fractionalGapBenchmarkZeroOneILP.d → ℝ) 1 := by
  refine ⟨fun i ↦ ?_, fun j ↦ by norm_num, fun j ↦ by norm_num⟩
  change (∑ j : Fin 2, (fractionalGapBenchmarkZeroOneILP.A i j : ℝ) * (1 / 4 : ℝ)) ≤
    (fractionalGapBenchmarkZeroOneILP.b i : ℝ)
  rw [Fin.sum_univ_two]
  fin_cases i <;> simp [fractionalGapBenchmarkZeroOneILP] <;> norm_num

/-- Non-vacuity separation witness for `Computability.zeroOneILPLanguage`. -/
theorem exists_mem_and_not_mem_zeroOneILPLanguage :
    ∃ I₁ I₂ : ZeroOneILPInstance, I₁ ∈ zeroOneILPLanguage ∧ I₂ ∉ zeroOneILPLanguage :=
  ⟨feasibleBenchmarkZeroOneILP, fractionalGapBenchmarkZeroOneILP,
   feasibleBenchmarkZeroOneILP_mem, fractionalGapBenchmarkZeroOneILP_not_mem⟩

end Computability
