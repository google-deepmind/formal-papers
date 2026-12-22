/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module
public import PaperLib.Probability.Combinatorics.SetBernoulli.SecondMoment
public import PaperLib.Probability.Concentration.MultiplicativeChernoff
public import Mathlib.Probability.Distributions.Uniform

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Independence.Integration

/-!
# Many-Scales Vectors and Yehuda–Yehudayoff Anti-Concentration on the Boolean Cube

This module formalizes the notion of a real vector with $S$ geometric scales at scale ratio $\rho$
(`HasScalesPartition`, `HasManyScales`, `HasManyScalesWithSmallest`) together with second-moment
and exponential anti-concentration inequalities over the uniform Boolean cube `{0, 1}^ι`
(`Measure.pi (fun _ : ι ↦ Measure.uniformOfFinset (Finset.univ : Finset Bool))`):

1. **Scale constants and partition predicates**: `PaperLib.ProbabilityTheory.yehudaC0`,
   `PaperLib.ProbabilityTheory.yehudaC1`, `PaperLib.ProbabilityTheory.HasScalesPartition`,
   `PaperLib.ProbabilityTheory.HasManyScales`,
   `PaperLib.ProbabilityTheory.HasManyScalesWithSmallest`, along with exponential scale-decay,
   scale-ratio monotonicity (`mono`), truncation (`dropLast`), nonzero rescaling (`smul`),
   equivalence transport (`equiv`), and uniform Boolean-cube measure bridges
   (`pi_uniformOfFinset_bool_eq_bernoulliHomMeasure`, `pi_uniformOfFinset_bool_eq_uniformOfFinset`).
2. **Second-moment anti-concentration for unit vectors**: the Yehuda–Yehudayoff Paley–Zygmund
   and fourth-moment lower bound showing that for any unit vector $v \in \mathbb{R}^\iota$ and
   $C \ge C_0$, $|\langle x, v \rangle - \frac{1}{2}\sum_i v_i| \in [C^{-1}, C]$ holds with
   probability at least $C^{-1}$.
3. **Exponential anti-concentration for many-scales vectors**: for any scale ratio
   $\rho \ge C_1 = 4 C_0^2$, Rademacher symmetrization across disjoint scales, Chernoff
   concentration on the well-concentrated scale set $E$, and geometric separation on $R \subseteq E$
   yielding $\mathbb{P}(|\langle x, v \rangle - a| < b \delta) < C_2 \exp(-S / C_2 + C_2 \log b)$.
## References
* Igor Araujo, József Balogh, Letícia Mattos, *New Lower Bounds For Essential Covers
  Of The Cube*, arXiv:2209.00140 (2022) (CC BY 4.0). -/

public section

open MeasureTheory ProbabilityTheory Real
open scoped BigOperators Finset NNReal ENNReal unitInterval

namespace PaperLib.ProbabilityTheory

/-! ### 1. Constants, many-scales predicates, and uniform Boolean-cube bridges -/

section ManyScalesDefinitions

/-- The Yehuda–Yehudayoff constant $C_0 = 4.706 = 4706 / 1000$. -/
@[expose]
noncomputable def yehudaC0 : ℝ := 4706 / 1000

theorem yehudaC0_pos : 0 < yehudaC0 := by rw [yehudaC0]; norm_num
theorem one_lt_yehudaC0 : 1 < yehudaC0 := by rw [yehudaC0]; norm_num
theorem four_lt_yehudaC0 : 4 < yehudaC0 := by rw [yehudaC0]; norm_num

/-- The Yehuda–Yehudayoff scale ratio constant $C_1 = 4 C_0^2$. -/
@[expose]
noncomputable def yehudaC1 : ℝ := 4 * yehudaC0 ^ 2

theorem yehudaC1_pos : 0 < yehudaC1 := by
  rw [yehudaC1]; exact mul_pos (by norm_num) (sq_pos_of_pos yehudaC0_pos)

theorem four_lt_yehudaC1 : 4 < yehudaC1 := by rw [yehudaC1, yehudaC0]; norm_num

theorem exp_one_lt_yehudaC1 : Real.exp 1 < yehudaC1 :=
  (lt_trans Real.exp_one_lt_d9 (by norm_num : (2.7182818286 : ℝ) < 3)).trans
    (by rw [yehudaC1, yehudaC0]; norm_num)

/-- A vector $v : \iota \to \mathbb{R}$ has $S$ scales with scale ratio $\rho \in \mathbb{R}$
with respect to a partition $P : \mathrm{Fin}\;S \to \mathrm{Finset}\;\iota$ if the parts $P_r$
are pairwise disjoint, cover $\iota$, have strictly positive $\ell_2$-norms, and satisfy the
geometric $\ell_2$-norm decay $\rho \|v|_{P_{s+1}}\|_2 \le \|v|_{P_s}\|_2$ for all
$s + 1 < S$. -/
@[expose]
def HasScalesPartition {ι : Type*} (v : ι → ℝ) (ρ : ℝ) {S : ℕ}
    (P : Fin S → Finset ι) : Prop :=
  Pairwise (fun r s ↦ Disjoint (P r) (P s)) ∧
    (∀ i : ι, ∃ r : Fin S, i ∈ P r) ∧
    (∀ r : Fin S, 0 < ∑ i ∈ P r, v i ^ 2) ∧
    ∀ s : ℕ, ∀ hs : s + 1 < S,
      ρ * Real.sqrt (∑ i ∈ P ⟨s + 1, hs⟩, v i ^ 2) ≤
        Real.sqrt (∑ i ∈ P ⟨s, Nat.lt_of_succ_lt hs⟩, v i ^ 2)

namespace HasScalesPartition

variable {ι : Type*} {v : ι → ℝ} {ρ : ℝ} {S : ℕ} {P : Fin S → Finset ι}

/-- The parts of a scale partition are pairwise disjoint. -/
theorem pairwiseDisjoint (hP : HasScalesPartition v ρ P) :
    Pairwise (fun r s ↦ Disjoint (P r) (P s)) := hP.1

/-- Every coordinate $i \in \iota$ belongs to some part $P_r$. -/
theorem exists_mem (hP : HasScalesPartition v ρ P) (i : ι) : ∃ r : Fin S, i ∈ P r := hP.2.1 i

/-- Every part $P_r$ of a scale partition has strictly positive squared $\ell_2$-norm. -/
theorem sq_sum_pos (hP : HasScalesPartition v ρ P) (r : Fin S) :
    0 < ∑ i ∈ P r, v i ^ 2 := hP.2.2.1 r

/-- Every part $P_r$ of a scale partition has strictly positive $\ell_2$-norm. -/
theorem l2Norm_pos (hP : HasScalesPartition v ρ P) (r : Fin S) :
    0 < Real.sqrt (∑ i ∈ P r, v i ^ 2) :=
  Real.sqrt_pos.mpr (hP.sq_sum_pos r)

/-- Every part $P_r$ of a scale partition is nonempty. -/
theorem nonempty (hP : HasScalesPartition v ρ P) (r : Fin S) : (P r).Nonempty := by
  by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h; simpa [h] using hP.sq_sum_pos r

/-- The parts of a scale partition cover `Finset.univ`. -/
theorem biUnion_eq_univ [Fintype ι] [DecidableEq ι] (hP : HasScalesPartition v ρ P) :
    Finset.univ.biUnion P = Finset.univ := by
  ext i; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]; exact hP.exists_mem i

/-- No coordinate belongs to two distinct parts of a scale partition. -/
theorem unique_mem (hP : HasScalesPartition v ρ P) {i : ι} {r s : Fin S}
    (hr : i ∈ P r) (hs : i ∈ P s) : r = s :=
  by_contra fun hne ↦ Finset.disjoint_left.mp (hP.pairwiseDisjoint hne) hr hs

/-- Adjacent-scale decay inequality $\rho \|v|_{P_{s+1}}\|_2 \le \|v|_{P_s}\|_2$. -/
theorem scale_le (hP : HasScalesPartition v ρ P) {s : ℕ} (hs : s + 1 < S) :
    ρ * Real.sqrt (∑ i ∈ P ⟨s + 1, hs⟩, v i ^ 2) ≤
      Real.sqrt (∑ i ∈ P ⟨s, Nat.lt_of_succ_lt hs⟩, v i ^ 2) := hP.2.2.2 s hs

/-- Summing a function over `ι` decomposes as the sum over the parts `P r`. -/
theorem sum_eq_sum_parts [Fintype ι] (hP : HasScalesPartition v ρ P) {M : Type*}
    [AddCommMonoid M] (f : ι → M) :
    ∑ i : ι, f i = ∑ r : Fin S, ∑ i ∈ P r, f i := by
  classical
  rw [← hP.biUnion_eq_univ, Finset.sum_biUnion (fun r _ s _ hrs ↦ hP.pairwiseDisjoint hrs)]

/-- Lowering the scale ratio preserves a scale partition. -/
theorem mono (hP : HasScalesPartition v ρ P) {ρ' : ℝ} (hρ : ρ' ≤ ρ) :
    HasScalesPartition v ρ' P :=
  ⟨hP.pairwiseDisjoint, hP.exists_mem, hP.sq_sum_pos, fun _ hs ↦
    (mul_le_mul_of_nonneg_right hρ (Real.sqrt_nonneg _)).trans (hP.scale_le hs)⟩

/-- **Exponential scale decay**: when $\rho \ge 0$, for any $r \le s$ in $\mathrm{Fin}\;S$,
$\rho^{s - r} \|v|_{P_s}\|_2 \le \|v|_{P_r}\|_2$. -/
theorem l2Norm_ge_pow_mul (hP : HasScalesPartition v ρ P) (hρ : 0 ≤ ρ) {r s : Fin S}
    (hrs : r ≤ s) :
    ρ ^ (s.val - r.val) * Real.sqrt (∑ i ∈ P s, v i ^ 2) ≤
      Real.sqrt (∑ i ∈ P r, v i ^ 2) := by
  rcases r with ⟨r, hr⟩; rcases s with ⟨s, hs⟩; change r ≤ s at hrs
  have hmain : ∀ d : ℕ, ∀ hs' : r + d < S,
      ρ ^ d * Real.sqrt (∑ i ∈ P ⟨r + d, hs'⟩, v i ^ 2) ≤
        Real.sqrt (∑ i ∈ P ⟨r, hr⟩, v i ^ 2) := by
    intro d
    induction d with
    | zero => intro hs'; simp
    | succ d ih =>
      intro hs'
      have hs'' : r + d + 1 < S := by simpa [Nat.add_assoc] using hs'
      rw [show (⟨r + (d + 1), hs'⟩ : Fin S) = ⟨r + d + 1, hs''⟩ from
        Fin.ext (Nat.add_assoc r d 1).symm]
      calc
        ρ ^ (d + 1) * Real.sqrt (∑ i ∈ P ⟨r + d + 1, hs''⟩, v i ^ 2)
          = ρ ^ d * (ρ * Real.sqrt (∑ i ∈ P ⟨r + d + 1, hs''⟩, v i ^ 2)) := by
              rw [pow_succ, mul_assoc]
        _ ≤ ρ ^ d * Real.sqrt (∑ i ∈ P ⟨r + d, Nat.lt_of_succ_lt hs''⟩, v i ^ 2) :=
            mul_le_mul_of_nonneg_left (hP.scale_le hs'') (pow_nonneg hρ d)
        _ ≤ Real.sqrt (∑ i ∈ P ⟨r, hr⟩, v i ^ 2) := ih (Nat.lt_of_succ_lt hs'')
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hrs
  simpa [Nat.add_sub_cancel_left] using hmain d hs

/-- Rescaling a vector by a nonzero scalar $c \in \mathbb{R}$ preserves any scale partition. -/
theorem smul (hP : HasScalesPartition v ρ P) {c : ℝ} (hc : c ≠ 0) :
    HasScalesPartition (fun i ↦ c * v i) ρ P := by
  refine ⟨hP.pairwiseDisjoint, hP.exists_mem, fun r ↦ ?_, fun s hs ↦ ?_⟩
  · have hsum : ∑ i ∈ P r, (c * v i) ^ 2 = c ^ 2 * ∑ i ∈ P r, v i ^ 2 := by
      simp_rw [mul_pow, Finset.mul_sum]
    rw [hsum]
    exact mul_pos (sq_pos_of_ne_zero hc) (hP.sq_sum_pos r)
  · have hnorm : ∀ r : Fin S,
        Real.sqrt (∑ i ∈ P r, (c * v i) ^ 2) = |c| * Real.sqrt (∑ i ∈ P r, v i ^ 2) := fun r ↦ by
      have hsum : ∑ i ∈ P r, (c * v i) ^ 2 = c ^ 2 * ∑ i ∈ P r, v i ^ 2 := by
        simp_rw [mul_pow, Finset.mul_sum]
      rw [hsum, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]
    rw [hnorm ⟨s + 1, hs⟩, hnorm ⟨s, Nat.lt_of_succ_lt hs⟩,
      show ρ * (|c| * Real.sqrt (∑ i ∈ P ⟨s + 1, hs⟩, v i ^ 2)) =
        |c| * (ρ * Real.sqrt (∑ i ∈ P ⟨s + 1, hs⟩, v i ^ 2)) by ring]
    exact mul_le_mul_of_nonneg_left (hP.scale_le hs) (abs_nonneg c)

/-- Transporting a scale partition along an equivalence `e : ι ≃ ι'`. -/
theorem equiv {ι' : Type*} (hP : HasScalesPartition v ρ P) (e : ι ≃ ι') :
    HasScalesPartition (fun j ↦ v (e.symm j)) ρ (fun r ↦ (P r).map e.toEmbedding) := by
  have hsum : ∀ r : Fin S,
      ∑ j ∈ (P r).map e.toEmbedding, v (e.symm j) ^ 2 = ∑ i ∈ P r, v i ^ 2 := fun r ↦ by
    rw [Finset.sum_map]; exact Finset.sum_congr rfl fun i _ ↦ by simp
  refine ⟨?_, ?_, fun r ↦ ?_, fun s hs ↦ ?_⟩
  · intro r s hrs; rw [Finset.disjoint_left]; intro j hj1 hj2
    rcases Finset.mem_map.mp hj1 with ⟨i₁, hi₁, rfl⟩
    rcases Finset.mem_map.mp hj2 with ⟨i₂, hi₂, heq⟩
    exact Finset.disjoint_left.mp (hP.pairwiseDisjoint hrs) hi₁ ((e.injective heq) ▸ hi₂)
  · intro j; obtain ⟨r, hr⟩ := hP.exists_mem (e.symm j)
    exact ⟨r, Finset.mem_map.mpr ⟨e.symm j, hr, e.apply_symm_apply j⟩⟩
  · rw [hsum r]; exact hP.sq_sum_pos r
  · rw [hsum ⟨s + 1, hs⟩, hsum ⟨s, Nat.lt_of_succ_lt hs⟩]; exact hP.scale_le hs

/-- Dropping the smallest scale $P_{S-1}$ (when $0 < S$) yields an $(S - 1)$-scale partition on
the complementary subtype `{i : ι // i ∉ P ⟨S - 1, _⟩}`. -/
theorem dropLast [DecidableEq ι] (hP : HasScalesPartition v ρ P) (hS : 0 < S) :
    HasScalesPartition
      (fun j : {i : ι // i ∉ P ⟨S - 1, Nat.sub_lt hS zero_lt_one⟩} ↦ v j.val) ρ
      (fun r : Fin (S - 1) ↦
        (P ⟨r.val, lt_of_lt_of_le r.isLt (Nat.sub_le S 1)⟩).subtype
          (· ∉ P ⟨S - 1, Nat.sub_lt hS zero_lt_one⟩)) := by
  let last : Fin S := ⟨S - 1, Nat.sub_lt hS zero_lt_one⟩
  let Q : Fin (S - 1) → Finset {i : ι // i ∉ P last} := fun r ↦
    (P ⟨r.val, lt_of_lt_of_le r.isLt (Nat.sub_le S 1)⟩).subtype (· ∉ P last)
  have hsum : ∀ r : Fin (S - 1),
      ∑ j ∈ Q r, v j.val ^ 2 =
          ∑ i ∈ P ⟨r.val, lt_of_lt_of_le r.isLt (Nat.sub_le S 1)⟩, v i ^ 2 := by
    intro r
    have hne : (⟨r.val, lt_of_lt_of_le r.isLt (Nat.sub_le S 1)⟩ : Fin S) ≠ last := by
      intro heq; have hval := congrArg Fin.val heq; dsimp [last] at hval; omega
    refine Finset.sum_bij (fun j _ ↦ j.val) (fun _ hj ↦ Finset.mem_subtype.mp hj)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun i hi ↦ ⟨⟨i, Finset.disjoint_left.mp (hP.pairwiseDisjoint hne) hi⟩,
        Finset.mem_subtype.mpr hi, rfl⟩)
      (fun _ _ ↦ rfl)
  refine ⟨?_, ?_, fun r ↦ ?_, fun s hs ↦ ?_⟩
  · intro r s hrs; rw [Finset.disjoint_left]; intro j hjr hjs
    exact hrs (Fin.ext (Fin.mk.inj (hP.unique_mem
      (Finset.mem_subtype.mp hjr) (Finset.mem_subtype.mp hjs))))
  · intro j; obtain ⟨r, hr⟩ := hP.exists_mem j.val
    have hne : r ≠ last := fun heq ↦ j.property (by rwa [heq] at hr)
    have hrlt : r.val < S - 1 := by have : r.val ≠ S - 1 := fun hval ↦ hne (Fin.ext hval); omega
    exact ⟨⟨r.val, hrlt⟩, Finset.mem_subtype.mpr hr⟩
  · change 0 < ∑ j ∈ Q r, v j.val ^ 2
    rw [hsum r]; exact hP.sq_sum_pos _
  · change ρ * Real.sqrt (∑ j ∈ Q ⟨s + 1, hs⟩, v j.val ^ 2) ≤
      Real.sqrt (∑ j ∈ Q ⟨s, Nat.lt_of_succ_lt hs⟩, v j.val ^ 2)
    rw [hsum ⟨s + 1, hs⟩, hsum ⟨s, Nat.lt_of_succ_lt hs⟩]
    exact hP.scale_le (lt_of_lt_of_le hs (Nat.sub_le S 1))

end HasScalesPartition

/-- A vector $v : \iota \to \mathbb{R}$ has $S$ scales at scale ratio $\rho$ if there exists a
partition of $\iota$ into $S$ finite parts witnessing `HasScalesPartition v ρ P`. -/
@[expose]
def HasManyScales {ι : Type*} (v : ι → ℝ) (ρ : ℝ) (S : ℕ) : Prop :=
  ∃ P : Fin S → Finset ι, HasScalesPartition v ρ P

/-- At `S = 0`, `HasManyScales v ρ 0` holds if and only if `ι` is empty. -/
@[simp]
theorem hasManyScales_zero_iff_isEmpty {ι : Type*} (v : ι → ℝ) (ρ : ℝ) :
    HasManyScales v ρ 0 ↔ IsEmpty ι :=
  ⟨fun ⟨_, hP⟩ ↦ ⟨fun i ↦ Fin.elim0 (Classical.choose (hP.exists_mem i))⟩,
    fun h ↦ ⟨Fin.elim0, fun r ↦ Fin.elim0 r, fun i ↦ h.elim i,
      fun r ↦ Fin.elim0 r, fun _ hs ↦ by omega⟩⟩

/-- Lowering the scale ratio preserves `HasManyScales`. -/
theorem HasManyScales.mono {ι : Type*} {v : ι → ℝ} {ρ ρ' : ℝ} {S : ℕ}
    (hv : HasManyScales v ρ S) (hρ : ρ' ≤ ρ) : HasManyScales v ρ' S :=
  let ⟨P, hP⟩ := hv; ⟨P, hP.mono hρ⟩

/-- Nonzero rescaling preserves `HasManyScales`. -/
theorem HasManyScales.smul {ι : Type*} {v : ι → ℝ} {ρ : ℝ} {S : ℕ}
    (hv : HasManyScales v ρ S) {c : ℝ} (hc : c ≠ 0) : HasManyScales (fun i ↦ c * v i) ρ S :=
  let ⟨P, hP⟩ := hv; ⟨P, hP.smul hc⟩

/-- Equivalence transport preserves `HasManyScales`. -/
theorem HasManyScales.equiv {ι ι' : Type*} {v : ι → ℝ} {ρ : ℝ} {S : ℕ}
    (hv : HasManyScales v ρ S) (e : ι ≃ ι') : HasManyScales (fun j ↦ v (e.symm j)) ρ S :=
  let ⟨_, hP⟩ := hv; ⟨_, hP.equiv e⟩

/-- A vector $v : \iota \to \mathbb{R}$ has $S$ scales at scale ratio $\rho$ with smallest-scale
size $\delta$ if $\delta > 0$, $0 < S$, and there exists a partition
$P : \mathrm{Fin}\;S \to \mathrm{Finset}\;\iota$ witnessing `HasScalesPartition v ρ P` whose
final scale satisfies $\|v|_{P_{S-1}}\|_2 = \delta$. -/
@[expose]
def HasManyScalesWithSmallest {ι : Type*} (v : ι → ℝ) (ρ : ℝ) (S : ℕ) (δ : ℝ) : Prop :=
  0 < δ ∧ ∃ (hS : 0 < S) (P : Fin S → Finset ι),
    HasScalesPartition v ρ P ∧
      δ = Real.sqrt (∑ i ∈ P ⟨S - 1, Nat.sub_lt hS zero_lt_one⟩, v i ^ 2)

/-- No vector has $0$ scales with a smallest-scale size. -/
@[simp]
theorem not_hasManyScalesWithSmallest_zero {ι : Type*} (v : ι → ℝ) (ρ δ : ℝ) :
    ¬ HasManyScalesWithSmallest v ρ 0 δ := fun ⟨_, hS, _⟩ ↦ Nat.lt_irrefl 0 hS

/-- No vector has a nonpositive smallest-scale size. -/
theorem not_hasManyScalesWithSmallest_of_nonpos {ι : Type*} (v : ι → ℝ) (ρ : ℝ) (S : ℕ)
    {δ : ℝ} (hδ : δ ≤ 0) : ¬ HasManyScalesWithSmallest v ρ S δ :=
  fun ⟨hpos, _⟩ ↦ not_lt.mpr hδ hpos

namespace HasManyScalesWithSmallest

variable {ι : Type*} {v : ι → ℝ} {ρ : ℝ} {S : ℕ} {δ : ℝ}

/-- The size of the smallest scale is strictly positive. -/
theorem pos (hv : HasManyScalesWithSmallest v ρ S δ) : 0 < δ := hv.1

/-- Having $S$ scales with a smallest-scale size implies $0 < S$. -/
theorem pos_scales (hv : HasManyScalesWithSmallest v ρ S δ) : 0 < S := hv.2.1

/-- Extracting `HasManyScales` from `HasManyScalesWithSmallest`. -/
theorem hasManyScales (hv : HasManyScalesWithSmallest v ρ S δ) : HasManyScales v ρ S :=
  let ⟨_, _, P, hP, _⟩ := hv; ⟨P, hP⟩

/-- Lowering the scale ratio preserves `HasManyScalesWithSmallest`. -/
theorem mono (hv : HasManyScalesWithSmallest v ρ S δ) {ρ' : ℝ} (hρ : ρ' ≤ ρ) :
    HasManyScalesWithSmallest v ρ' S δ :=
  let ⟨hδ, hS, P, hP, hsq⟩ := hv; ⟨hδ, hS, P, hP.mono hρ, hsq⟩

/-- Rescaling $v$ by a nonzero scalar $c$ multiplies the smallest-scale size by $|c|$. -/
theorem smul (hv : HasManyScalesWithSmallest v ρ S δ) {c : ℝ} (hc : c ≠ 0) :
    HasManyScalesWithSmallest (fun i ↦ c * v i) ρ S (|c| * δ) := by
  rcases hv with ⟨hδ, hS, P, hP, rfl⟩
  refine ⟨mul_pos (abs_pos.mpr hc) hδ, hS, P, hP.smul hc, ?_⟩
  rw [show ∑ i ∈ P ⟨S - 1, Nat.sub_lt hS zero_lt_one⟩, (c * v i) ^ 2 =
      c ^ 2 * ∑ i ∈ P ⟨S - 1, Nat.sub_lt hS zero_lt_one⟩, v i ^ 2 by
        simp_rw [mul_pow, Finset.mul_sum],
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

/-- Transporting `HasManyScalesWithSmallest` along an equivalence `e : ι ≃ ι'`. -/
theorem equiv {ι' : Type*} (hv : HasManyScalesWithSmallest v ρ S δ) (e : ι ≃ ι') :
    HasManyScalesWithSmallest (fun j ↦ v (e.symm j)) ρ S δ := by
  rcases hv with ⟨hδ, hS, P, hP, rfl⟩; refine ⟨hδ, hS, _, hP.equiv e, ?_⟩
  rw [Finset.sum_map]; congr 1; exact Finset.sum_congr rfl fun i _ ↦ by simp

end HasManyScalesWithSmallest

private lemma bool_set_cases (s : Set Bool) :
    s = ∅ ∨ s = {true} ∨ s = {false} ∨ s = {true, false} := by
  by_cases ht : true ∈ s <;> by_cases hf : false ∈ s
  · right; right; right; ext b; cases b <;> simp [ht, hf]
  · right; left; ext b; cases b <;> simp [ht, hf]
  · right; right; left; ext b; cases b <;> simp [ht, hf]
  · left; ext b; cases b <;> simp [ht, hf]

private lemma coe_unitInterval_eq_inv_two {p : I} (hp : (p : ℝ) = 1 / 2) :
    ((unitInterval.toNNReal p : ℝ≥0) : ℝ≥0∞) = 2⁻¹ := by
  rw [show (2 : ℝ≥0∞) = ((2 : ℝ≥0) : ℝ≥0∞) from (ENNReal.coe_ofNat 2).symm,
    ← ENNReal.coe_inv (by norm_num : (2 : ℝ≥0) ≠ 0), ENNReal.coe_inj, ← NNReal.coe_inj]
  change (p : ℝ) = ((2 : ℝ≥0)⁻¹ : ℝ)
  rw [hp]; push_cast; norm_num

private lemma uniformOfFinset_bool_eq_bernoulliMeasure :
    Measure.uniformOfFinset (Finset.univ : Finset Bool) =
      bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩ := by
  ext s _
  rcases bool_set_cases s with rfl | rfl | rfl | rfl
  · simp
  · rw [Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ true),
      bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton true) rfl (by simp)]
    exact (coe_unitInterval_eq_inv_two rfl).symm
  · rw [Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ false),
      bernoulliMeasure_apply_of_notMem_of_mem _ (measurableSet_singleton false) (by simp) rfl]
    exact (coe_unitInterval_eq_inv_two (by rw [unitInterval.coe_symm_eq]; norm_num)).symm
  · have hu : ({true, false} : Set Bool) = Set.univ := by ext b; cases b <;> simp
    have hprob : IsProbabilityMeasure
        (bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩) := inferInstance
    rw [hu, Measure.uniformOfFinset_apply, measure_univ]
    suffices (2 : ℝ≥0∞) / 2 = 1 by
      simpa only [Bool.univ_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
        Bool.eq_false_or_eq_true_self, Finset.filter_true, Fintype.univ_bool,
        Finset.mem_singleton, Bool.true_eq_false, not_false_eq_true, Finset.card_insert_of_notMem,
        Finset.card_singleton, Nat.reduceAdd, Nat.cast_ofNat]
    exact ENNReal.div_self (by norm_num) (by norm_num)

private lemma isProbabilityMeasure_uniformOfFinset_bool :
    IsProbabilityMeasure (Measure.uniformOfFinset (Finset.univ : Finset Bool)) := by
  rw [uniformOfFinset_bool_eq_bernoulliMeasure]; infer_instance

/-- Over any finite index type $\iota$, the product of uniform Boolean measures coincides with
`bernoulliHomMeasure ι (1 / 2)`. -/
theorem pi_uniformOfFinset_bool_eq_bernoulliHomMeasure (ι : Type*) [Fintype ι] :
    Measure.pi (fun _ : ι ↦ Measure.uniformOfFinset (Finset.univ : Finset Bool)) =
      bernoulliHomMeasure ι ⟨1 / 2, by norm_num, by norm_num⟩ := by
  rw [bernoulliHomMeasure_def, bernoulliProdMeasure_eq_pi, uniformOfFinset_bool_eq_bernoulliMeasure]

/-- Over any finite index type $\iota$, the product of uniform Boolean measures coincides with the
global uniform measure on `Finset.univ : Finset (ι → Bool)`. -/
theorem pi_uniformOfFinset_bool_eq_uniformOfFinset (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Measure.pi (fun _ : ι ↦ Measure.uniformOfFinset (Finset.univ : Finset Bool)) =
      Measure.uniformOfFinset (Finset.univ : Finset (ι → Bool)) := by
  classical
  have : IsProbabilityMeasure (Measure.uniformOfFinset (Finset.univ : Finset Bool)) :=
    isProbabilityMeasure_uniformOfFinset_bool
  rw [pi_uniformOfFinset_bool_eq_bernoulliHomMeasure]
  ext s _
  have hs_fin : s = ⋃ x ∈ s.toFinset, ({x} : Set (ι → Bool)) := by ext x; simp
  have hdisj : (↑s.toFinset : Set (ι → Bool)).PairwiseDisjoint (fun x ↦ ({x} : Set (ι → Bool))) :=
    fun x _ y _ hxy ↦ Set.disjoint_singleton.mpr hxy
  rw [hs_fin, measure_biUnion_finset hdisj (fun x _ ↦ measurableSet_singleton x),
    measure_biUnion_finset hdisj (fun x _ ↦ measurableSet_singleton x)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [bernoulliHomMeasure_def, bernoulliProdMeasure_singleton,
    Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ x)]
  have hprod : (∏ _i : ι, (2⁻¹ : ℝ≥0∞)) = ((#(Finset.univ : Finset (ι → Bool)) : ℝ≥0∞)⁻¹) := by
    rw [Finset.prod_const, Finset.card_univ, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      ← ENNReal.inv_pow, Nat.cast_pow, Nat.cast_ofNat]
  rw [← hprod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  cases x i
  · exact coe_unitInterval_eq_inv_two (by rw [unitInterval.coe_symm_eq]; norm_num)
  · exact coe_unitInterval_eq_inv_two rfl

end ManyScalesDefinitions

/-! ### 2. Second-moment anti-concentration for unit vectors on the Boolean cube -/

section UnitAntiConcentration

private lemma rademacher_pow_integral {ι : Type*} [Fintype ι] (i : ι) (k : ℕ) :
    ∫ x : ι → Bool, (if x i then (1 : ℝ) else -1) ^ k ∂
        Measure.pi (fun _ : ι ↦ Measure.uniformOfFinset (Finset.univ : Finset Bool)) =
      if Even k then 1 else 0 := by
  have : IsProbabilityMeasure (Measure.uniformOfFinset (Finset.univ : Finset Bool)) :=
    isProbabilityMeasure_uniformOfFinset_bool
  have hev := measurePreserving_eval
    (fun _ : ι ↦ Measure.uniformOfFinset (Finset.univ : Finset Bool)) i
  let f : Bool → ℝ := fun b ↦ (if b then (1 : ℝ) else -1) ^ k
  have hint : ∫ x : ι → Bool, f (x i) ∂
      Measure.pi (fun _ : ι ↦ Measure.uniformOfFinset (Finset.univ : Finset Bool)) =
      ∫ b : Bool, f b ∂Measure.uniformOfFinset (Finset.univ : Finset Bool) := by
    conv_rhs => rw [← hev.map_eq]
    exact (integral_map (measurable_pi_apply i).aemeasurable
      (measurable_of_countable f).aestronglyMeasurable).symm
  change ∫ x : ι → Bool, f (x i) ∂_ = _
  rw [hint, integral_fintype Integrable.of_finite]
  simp only [f, measureReal_def, Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ _),
    ENNReal.toReal_inv, Fintype.sum_bool, smul_eq_mul]
  rcases Nat.even_or_odd k with hk | hk
  · simp [hk, hk.neg_one_pow]; norm_num
  · simp [Nat.not_even_iff_odd.mpr hk, hk.neg_one_pow]

private lemma rademacher_indepFun_block {ι : Type*} [Fintype ι] (v : ι → ℝ) {s : Finset ι}
    {a : ι} (ha : a ∉ s) :
    IndepFun (fun x : ι → Bool ↦ ∑ i ∈ s, v i * (if x i then (1 : ℝ) else -1))
      (fun x : ι → Bool ↦ if x a then (1 : ℝ) else -1)
      (Measure.pi (fun _ : ι ↦ Measure.uniformOfFinset (Finset.univ : Finset Bool))) := by
  have : IsProbabilityMeasure (Measure.uniformOfFinset (Finset.univ : Finset Bool)) :=
    isProbabilityMeasure_uniformOfFinset_bool
  let X : ι → (ι → Bool) → ℝ := fun i x ↦ if x i then 1 else -1
  have hX_meas : ∀ i, Measurable (X i) := fun i ↦
    (measurable_of_countable (fun b : Bool ↦ if b then (1 : ℝ) else -1)).comp
      (measurable_pi_apply i)
  have hX_ind : iIndepFun X
      (Measure.pi (fun _ : ι ↦ Measure.uniformOfFinset (Finset.univ : Finset Bool))) :=
    (iIndepFun_pi (μ := fun _ : ι ↦ Measure.uniformOfFinset (Finset.univ : Finset Bool))
      (fun _ ↦ aemeasurable_id)).comp (fun _ (b : Bool) ↦ if b then (1 : ℝ) else -1)
      (fun _ ↦ measurable_of_countable _)
  have hind := hX_ind.indepFun_finset s {a} (Finset.disjoint_singleton_right.mpr ha) hX_meas
  let f : (↥s → ℝ) → ℝ := fun g ↦ ∑ i : ↥s, v i.val * g i
  let g : (↥({a} : Finset ι) → ℝ) → ℝ := fun h ↦ h ⟨a, Finset.mem_singleton_self a⟩
  have hf : Measurable f := Finset.measurable_sum Finset.univ fun i _ ↦
    measurable_const.mul (measurable_pi_apply i)
  have hg : Measurable g :=
    measurable_pi_apply (⟨a, Finset.mem_singleton_self a⟩ : ↥({a} : Finset ι))
  have heq : (fun x : ι → Bool ↦ ∑ i ∈ s, v i * (if x i then (1 : ℝ) else -1)) =
      f ∘ fun x (i : ↥s) ↦ X i.val x := by
    ext x; simp only [f, X, Function.comp_apply]; rw [← Finset.sum_attach s]; rfl
  rw [heq]
  exact hind.comp hf hg

private lemma rademacher_sum_sq_integral {ι : Type*} [Fintype ι] (v : ι → ℝ) (s : Finset ι) :
    ∫ x : ι → Bool, (∑ i ∈ s, v i * (if x i then (1 : ℝ) else -1)) ^ 2 ∂
        Measure.pi (fun _ : ι ↦ Measure.uniformOfFinset (Finset.univ : Finset Bool)) =
      ∑ i ∈ s, v i ^ 2 := by
  classical
  have : IsProbabilityMeasure (Measure.uniformOfFinset (Finset.univ : Finset Bool)) :=
    isProbabilityMeasure_uniformOfFinset_bool
  let μ : Measure (ι → Bool) :=
    Measure.pi (fun _ : ι ↦ Measure.uniformOfFinset (Finset.univ : Finset Bool))
  let X : ι → (ι → Bool) → ℝ := fun i x ↦ if x i then 1 else -1
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    let S : (ι → Bool) → ℝ := fun x ↦ ∑ i ∈ s, v i * X i x
    have hind : IndepFun S (X a) μ := rademacher_indepFun_block v ha
    have h1 : ∫ x, X a x ∂μ = 0 := by
      simpa [X, μ] using (rademacher_pow_integral a 1).trans (by norm_num [Nat.even_iff])
    have hcross : ∫ x, S x * X a x ∂μ = 0 := by
      rw [IndepFun.integral_fun_mul_eq_mul_integral hind
        Integrable.of_finite.aestronglyMeasurable Integrable.of_finite.aestronglyMeasurable,
        h1, mul_zero]
    have hXa2 : ∫ x, X a x ^ 2 ∂μ = 1 := by
      simpa [X, μ] using (rademacher_pow_integral a 2).trans (by norm_num [Nat.even_iff])
    have hfun : (fun x ↦ (∑ i ∈ insert a s, v i * X i x) ^ 2) =
        fun x ↦ (S x ^ 2 + (2 * v a) * (S x * X a x)) + v a ^ 2 * X a x ^ 2 := by
      ext x; rw [Finset.sum_insert ha]; change (v a * X a x + S x) ^ 2 = _; ring
    change ∫ x, (∑ i ∈ insert a s, v i * X i x) ^ 2 ∂μ = _
    rw [hfun, integral_add .of_finite .of_finite, integral_add .of_finite .of_finite,
      integral_const_mul, integral_const_mul, hcross, hXa2, mul_zero, add_zero, mul_one,
      Finset.sum_insert ha]
    have ih' : ∫ x, S x ^ 2 ∂μ = ∑ i ∈ s, v i ^ 2 := ih
    linarith

private lemma rademacher_sum_four_integral_le {ι : Type*} [Fintype ι] (v : ι → ℝ)
    (s : Finset ι) :
    ∫ x : ι → Bool, (∑ i ∈ s, v i * (if x i then (1 : ℝ) else -1)) ^ 4 ∂
        Measure.pi (fun _ : ι ↦ Measure.uniformOfFinset (Finset.univ : Finset Bool)) ≤
      3 * (∑ i ∈ s, v i ^ 2) ^ 2 := by
  classical
  have : IsProbabilityMeasure (Measure.uniformOfFinset (Finset.univ : Finset Bool)) :=
    isProbabilityMeasure_uniformOfFinset_bool
  let μ : Measure (ι → Bool) :=
    Measure.pi (fun _ : ι ↦ Measure.uniformOfFinset (Finset.univ : Finset Bool))
  let X : ι → (ι → Bool) → ℝ := fun i x ↦ if x i then 1 else -1
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    let S : (ι → Bool) → ℝ := fun x ↦ ∑ i ∈ s, v i * X i x
    have hind : IndepFun S (X a) μ := rademacher_indepFun_block v ha
    have hpow : ∀ k, ∫ x, X a x ^ k ∂μ = if Even k then 1 else 0 := rademacher_pow_integral a
    have h1 : ∫ x, X a x ∂μ = 0 := by simpa using (hpow 1).trans (by norm_num [Nat.even_iff])
    have h2 : ∫ x, X a x ^ 2 ∂μ = 1 := (hpow 2).trans (by norm_num [Nat.even_iff])
    have h3 : ∫ x, X a x ^ 3 ∂μ = 0 := (hpow 3).trans (by norm_num [Nat.even_iff])
    have h4 : ∫ x, X a x ^ 4 ∂μ = 1 := (hpow 4).trans (by norm_num [Nat.even_iff])
    have h31 : ∫ x, S x ^ 3 * X a x ∂μ = 0 := by
      have hind' : IndepFun (fun x ↦ S x ^ 3) (X a) μ :=
        hind.comp (measurable_id.pow_const 3) measurable_id
      rw [IndepFun.integral_fun_mul_eq_mul_integral hind'
        Integrable.of_finite.aestronglyMeasurable Integrable.of_finite.aestronglyMeasurable,
        h1, mul_zero]
    have h22 : ∫ x, S x ^ 2 * X a x ^ 2 ∂μ = ∑ i ∈ s, v i ^ 2 := by
      have hind' : IndepFun (fun x ↦ S x ^ 2) (fun x ↦ X a x ^ 2) μ :=
        hind.comp (measurable_id.pow_const 2) (measurable_id.pow_const 2)
      rw [IndepFun.integral_fun_mul_eq_mul_integral hind'
        Integrable.of_finite.aestronglyMeasurable Integrable.of_finite.aestronglyMeasurable,
        show (∫ x, X a x ^ 2 ∂μ) = 1 from h2, rademacher_sum_sq_integral v s, mul_one]
    have h13 : ∫ x, S x * X a x ^ 3 ∂μ = 0 := by
      have hind' : IndepFun S (fun x ↦ X a x ^ 3) μ :=
        hind.comp measurable_id (measurable_id.pow_const 3)
      rw [IndepFun.integral_fun_mul_eq_mul_integral hind'
        Integrable.of_finite.aestronglyMeasurable Integrable.of_finite.aestronglyMeasurable,
        show (∫ x, X a x ^ 3 ∂μ) = 0 from h3, mul_zero]
    have hfun : (fun x ↦ (∑ i ∈ insert a s, v i * X i x) ^ 4) =
        fun x ↦ (((S x ^ 4 + (4 * v a) * (S x ^ 3 * X a x)) +
          (6 * v a ^ 2) * (S x ^ 2 * X a x ^ 2)) +
          (4 * v a ^ 3) * (S x * X a x ^ 3)) + v a ^ 4 * X a x ^ 4 := by
      ext x; rw [Finset.sum_insert ha]; change (v a * X a x + S x) ^ 4 = _; ring
    change ∫ x, (∑ i ∈ insert a s, v i * X i x) ^ 4 ∂μ ≤ _
    rw [hfun, integral_add .of_finite .of_finite, integral_add .of_finite .of_finite,
      integral_add .of_finite .of_finite, integral_add .of_finite .of_finite,
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      h31, h22, h13, h4, mul_zero, add_zero, mul_one, Finset.sum_insert ha]
    have ih' : ∫ x, S x ^ 4 ∂μ ≤ 3 * (∑ i ∈ s, v i ^ 2) ^ 2 := ih
    nlinarith [show 0 ≤ v a ^ 4 by positivity]

private lemma yehuda_poly_ineq {C : ℝ} (hC : yehudaC0 ≤ C) :
    C⁻¹ ≤ (1 - 4 / C ^ 2) ^ 2 / 3 - 1 / (4 * C ^ 2) := by
  have hC_pos : 0 < C := lt_of_lt_of_le yehudaC0_pos hC
  let u : ℝ := C⁻¹
  let u0 : ℝ := yehudaC0⁻¹
  have hu_pos : 0 < u := inv_pos.mpr hC_pos
  have hu_le : u ≤ u0 := inv_anti₀ yehudaC0_pos hC
  have hu0_val : u0 = 1000 / 4706 := by simp [u0, yehudaC0]
  have hpoly0 : 0 ≤ 64 * u0 ^ 4 - 35 * u0 ^ 2 - 12 * u0 + 4 := by rw [hu0_val]; norm_num
  have hdiff : (64 * u ^ 4 - 35 * u ^ 2 - 12 * u + 4) -
      (64 * u0 ^ 4 - 35 * u0 ^ 2 - 12 * u0 + 4) =
      (u0 - u) * (12 + 35 * (u + u0) - 64 * (u ^ 3 + u ^ 2 * u0 + u * u0 ^ 2 + u0 ^ 3)) := by ring
  have hcub : u ^ 3 + u ^ 2 * u0 + u * u0 ^ 2 + u0 ^ 3 ≤ 4 * u0 ^ 3 := by
    nlinarith [pow_le_pow_left₀ hu_pos.le hu_le 3]
  have h4u0 : 64 * (4 * u0 ^ 3) < 4 := by rw [hu0_val]; norm_num
  have hfac : 0 ≤ 12 + 35 * (u + u0) - 64 * (u ^ 3 + u ^ 2 * u0 + u * u0 ^ 2 + u0 ^ 3) := by
    nlinarith
  have hpoly : 0 ≤ 64 * u ^ 4 - 35 * u ^ 2 - 12 * u + 4 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hu_le) hfac]
  have hid : (1 - 4 / C ^ 2) ^ 2 / 3 - 1 / (4 * C ^ 2) - C⁻¹ =
      (64 * u ^ 4 - 35 * u ^ 2 - 12 * u + 4) / 12 := by
    dsimp [u]; field_simp [hC_pos.ne']; ring
  linarith

/-- **Yehuda–Yehudayoff unit-vector anti-concentration** (`clm:positiveProb`): if
$v : \iota \to \mathbb{R}$ has unit $\ell_2$-norm ($\sum_i v_i^2 = 1$) on a finite index type
$\iota$, then for every $C \ge C_0 = 4.706$, under the uniform Boolean-cube probability measure,
$$
  \mathbb{P}\!\left(C^{-1} \le \Bigl|\sum_i x_i v_i - \frac{1}{2}\sum_i v_i\Bigr| \le C\right)
  \ge C^{-1}.
$$ -/
theorem inv_le_measureReal_abs_sum_sub_half_sum {ι : Type*} [Fintype ι] {v : ι → ℝ}
    (hv : ∑ i, v i ^ 2 = 1) {C : ℝ} (hC : yehudaC0 ≤ C) :
    C⁻¹ ≤ (Measure.pi (fun _ : ι ↦ Measure.uniformOfFinset (Finset.univ : Finset Bool))).real
      {x : ι → Bool |
        C⁻¹ ≤ |∑ i, (if x i then v i else 0) - (∑ i, v i) / 2| ∧
          |∑ i, (if x i then v i else 0) - (∑ i, v i) / 2| ≤ C} := by
  have : IsProbabilityMeasure (Measure.uniformOfFinset (Finset.univ : Finset Bool)) :=
    isProbabilityMeasure_uniformOfFinset_bool
  let μ : Measure (ι → Bool) :=
    Measure.pi (fun _ : ι ↦ Measure.uniformOfFinset (Finset.univ : Finset Bool))
  let Z : (ι → Bool) → ℝ := fun x ↦ ∑ i, (if x i then v i else 0) - (∑ i, v i) / 2
  let W : (ι → Bool) → ℝ := fun x ↦ (∑ i, v i * (if x i then (1 : ℝ) else -1)) ^ 2
  have hW_eq : ∀ x, W x = 4 * (Z x) ^ 2 := fun x ↦ by
    have hterm : ∀ i : ι, v i * (if x i then (1 : ℝ) else -1) =
        2 * ((if x i then v i else 0) - v i / 2) := fun i ↦ by cases x i <;> simp <;> ring
    dsimp [W]
    simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_div]; ring
  have hC_pos : 0 < C := lt_of_lt_of_le yehudaC0_pos hC
  have hW_int1 : ∫ x, W x ∂μ = 1 := by
    simpa [W, μ, hv] using rademacher_sum_sq_integral v Finset.univ
  have hW_int2 : ∫ x, W x ^ 2 ∂μ ≤ 3 := by
    rw [show (fun x ↦ W x ^ 2) = fun x ↦
        (∑ i ∈ Finset.univ, v i * (if x i then (1 : ℝ) else -1)) ^ 4 by ext x; dsimp [W]; ring]
    simpa [μ, hv] using rademacher_sum_four_integral_le v Finset.univ
  have hW_Lp : MemLp W 2 μ := MemLp.of_discrete
  have hW_nn : 0 ≤ᵐ[μ] W := ae_of_all _ fun _ ↦ sq_nonneg _
  have hW_pos : 0 < ∫ x, W x ∂μ := by rw [hW_int1]; exact zero_lt_one
  have hθ1 : 4 / C ^ 2 ≤ 1 := by
    rw [div_le_one (sq_pos_of_pos hC_pos)]; nlinarith [four_lt_yehudaC0]
  have hpz := paley_zygmund_gt hW_Lp hW_nn hW_pos (by positivity) hθ1
  rw [hW_int1, one_pow, mul_one] at hpz
  have hpz' : (1 - 4 / C ^ 2) ^ 2 / 3 ≤ μ.real {x | 4 / C ^ 2 < W x} :=
    (div_le_div_of_nonneg_left (sq_nonneg _) (integral_sq_pos_of_integral_pos hW_Lp hW_pos)
      hW_int2).trans (by simpa [μ] using hpz)
  have hmarkov : μ.real {x | 4 * C ^ 2 ≤ W x} ≤ 1 / (4 * C ^ 2) := by
    have hm := mul_meas_ge_le_integral_of_nonneg hW_nn Integrable.of_finite (4 * C ^ 2)
    rw [hW_int1] at hm; rwa [le_div_iff₀' (by positivity : 0 < 4 * C ^ 2)]
  have hsub : {x | 4 / C ^ 2 < W x} ⊆
      {x | 4 / C ^ 2 < W x ∧ W x < 4 * C ^ 2} ∪ {x | 4 * C ^ 2 ≤ W x} := fun x hx ↦
    if hlt : W x < 4 * C ^ 2 then Or.inl ⟨hx, hlt⟩ else Or.inr (not_lt.mp hlt)
  have hunion : μ.real {x | 4 / C ^ 2 < W x} ≤
      μ.real {x | 4 / C ^ 2 < W x ∧ W x < 4 * C ^ 2} + μ.real {x | 4 * C ^ 2 ≤ W x} :=
    (measureReal_mono hsub (measure_ne_top μ _)).trans (measureReal_union_le _ _)
  have hgood : {x | 4 / C ^ 2 < W x ∧ W x < 4 * C ^ 2} ⊆
      {x | C⁻¹ ≤ |Z x| ∧ |Z x| ≤ C} := fun x ⟨hx1, hx2⟩ ↦ by
    rw [hW_eq x] at hx1 hx2
    have h4C : 4 * (C⁻¹) ^ 2 = 4 / C ^ 2 := by ring
    have hsq1 : (C⁻¹) ^ 2 < (|Z x|) ^ 2 := by rw [sq_abs]; linarith
    have hsq2 : (|Z x|) ^ 2 < C ^ 2 := by rw [sq_abs]; linarith
    refine ⟨(abs_lt_of_sq_lt_sq' (by nlinarith) (by positivity)).2.le, ?_⟩
    by_contra hge; nlinarith [not_le.mp hge]
  have hmeas_good := measureReal_mono hgood (measure_ne_top μ _)
  have hpoly := yehuda_poly_ineq hC
  change C⁻¹ ≤ μ.real {x | C⁻¹ ≤ |Z x| ∧ |Z x| ≤ C}
  linarith

end UnitAntiConcentration

/-! ### 3. Exponential anti-concentration for many-scales vectors -/

section ManyScalesAntiConcentration

private lemma measureReal_pi_uniformOfFinset_bool_singleton {α : Type*} [Fintype α]
    (η : α → Bool) :
    (Measure.pi (fun _ : α ↦ Measure.uniformOfFinset (Finset.univ : Finset Bool))).real {η} =
      (2 : ℝ) ^ (-(Fintype.card α : ℝ)) := by
  have : IsProbabilityMeasure (Measure.uniformOfFinset (Finset.univ : Finset Bool)) :=
    isProbabilityMeasure_uniformOfFinset_bool
  have hset : ({η} : Set (α → Bool)) = Set.univ.pi (fun a ↦ {η a}) := by ext f; simp [funext_iff]
  rw [measureReal_def, hset, Measure.pi_pi]
  simp only [Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ _),
    Fintype.card_bool, Nat.cast_ofNat, Finset.prod_const, Finset.card_univ, ENNReal.toReal_pow,
    ENNReal.toReal_inv, ENNReal.toReal_ofNat, inv_pow]
  rw [← rpow_natCast (2 : ℝ), rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]

private lemma measureReal_pi_uniformOfFinset_bool_subsingleton_le {α : Type*} [Fintype α]
    {T : Set (α → Bool)} (hT : T.Subsingleton) :
    (Measure.pi (fun _ : α ↦ Measure.uniformOfFinset (Finset.univ : Finset Bool))).real T ≤
      (2 : ℝ) ^ (-(Fintype.card α : ℝ)) := by
  rcases hT.eq_empty_or_singleton with rfl | ⟨η, rfl⟩
  · simp only [measureReal_empty]; exact Real.rpow_nonneg (by norm_num) _
  · exact (measureReal_pi_uniformOfFinset_bool_singleton η).le

private lemma map_flipSubset_pi_uniformOfFinset_bool {ι : Type*} [Fintype ι]
    (s : Set ι) [DecidablePred (· ∈ s)] :
    (Measure.pi (fun _ : ι ↦ Measure.uniformOfFinset (Finset.univ : Finset Bool))).map
        (fun x : ι → Bool ↦ fun i ↦ if i ∈ s then !x i else x i) =
      Measure.pi (fun _ : ι ↦ Measure.uniformOfFinset (Finset.univ : Finset Bool)) := by
  have : IsProbabilityMeasure (Measure.uniformOfFinset (Finset.univ : Finset Bool)) :=
    isProbabilityMeasure_uniformOfFinset_bool
  let f : ι → Bool → Bool := fun i b ↦ if i ∈ s then !b else b
  have hmp : ∀ i,
      (Measure.uniformOfFinset (Finset.univ : Finset Bool)).map (f i) =
        Measure.uniformOfFinset (Finset.univ : Finset Bool) := by
    intro i
    by_cases hi : i ∈ s
    · rw [show f i = Bool.not from funext fun b ↦ by simp [f, hi]]
      ext t _
      rw [Measure.map_apply (measurable_of_countable Bool.not) MeasurableSet.of_discrete]
      rcases bool_set_cases t with rfl | rfl | rfl | rfl
      · simp
      · rw [show Bool.not ⁻¹' ({true} : Set Bool) = {false} by ext b; cases b <;> simp,
          Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ _),
          Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ _)]
      · rw [show Bool.not ⁻¹' ({false} : Set Bool) = {true} by ext b; cases b <;> simp,
          Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ _),
          Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ _)]
      · rw [show Bool.not ⁻¹' ({true, false} : Set Bool) = {true, false} by ext b; cases b <;> simp]
    · rw [show f i = id from funext fun b ↦ by simp [f, hi], Measure.map_id]
  have hpi := Measure.pi_map_pi
    (μ := fun _ : ι ↦ Measure.uniformOfFinset (Finset.univ : Finset Bool))
    (f := f) (fun _ ↦ (measurable_of_countable _).aemeasurable)
  change (Measure.pi _).map (fun x i ↦ f i (x i)) = _
  rw [hpi]; congr 1; funext i; exact hmp i

private lemma measurePreserving_piCurry_bool {ι : Type*} {S : ℕ} (P : Fin S → Finset ι) :
    MeasurePreserving
      (MeasurableEquiv.piCurry (fun (r : Fin S) (_ : ↥(P r)) ↦ Bool))
      (Measure.pi (fun _ : Σ r : Fin S, ↥(P r) ↦
        Measure.uniformOfFinset (Finset.univ : Finset Bool)))
      (Measure.pi (fun r : Fin S ↦ Measure.pi (fun _ : ↥(P r) ↦
        Measure.uniformOfFinset (Finset.univ : Finset Bool)))) := by
  classical
  have : IsProbabilityMeasure (Measure.uniformOfFinset (Finset.univ : Finset Bool)) :=
    isProbabilityMeasure_uniformOfFinset_bool
  let ν := Measure.uniformOfFinset (Finset.univ : Finset Bool)
  let φ := MeasurableEquiv.piCurry (fun (r : Fin S) (_ : ↥(P r)) ↦ Bool)
  refine ⟨φ.measurable, Measure.ext_iff_singleton.mpr fun y ↦ ?_⟩
  rw [Measure.map_apply φ.measurable (measurableSet_singleton y)]
  have hpre : φ ⁻¹' {y} = Set.univ.pi (fun p : Σ r : Fin S, ↥(P r) ↦ {y p.1 p.2}) := by
    ext z; simp only [Set.mem_preimage, Set.mem_singleton_iff, funext_iff, Set.mem_univ_pi,
      Sigma.forall]; rfl
  have hsing : ({y} : Set (∀ r : Fin S, ↥(P r) → Bool)) =
      Set.univ.pi (fun r : Fin S ↦ Set.univ.pi (fun i : ↥(P r) ↦ {y r i})) := by
    ext z; simp [funext_iff]
  rw [hpre, hsing, Measure.pi_pi, Measure.pi_pi]
  simp_rw [Measure.pi_pi]
  exact Fintype.prod_sigma (fun p : Σ r : Fin S, ↥(P r) ↦ ν {y p.1 p.2})

private lemma measurePreserving_pi_subtype_bool {ι : Type*} [Fintype ι] (s : Finset ι) :
    MeasurePreserving (fun (x : ι → Bool) (i : ↥s) ↦ x i.val)
      (Measure.pi (fun _ : ι ↦ Measure.uniformOfFinset (Finset.univ : Finset Bool)))
      (Measure.pi (fun _ : ↥s ↦ Measure.uniformOfFinset (Finset.univ : Finset Bool))) := by
  classical
  have : IsProbabilityMeasure (Measure.uniformOfFinset (Finset.univ : Finset Bool)) :=
    isProbabilityMeasure_uniformOfFinset_bool
  let ν := Measure.uniformOfFinset (Finset.univ : Finset Bool)
  have hmeas : Measurable (fun (x : ι → Bool) (i : ↥s) ↦ x i.val) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.val
  refine ⟨hmeas, Measure.ext_iff_singleton.mpr fun y ↦ ?_⟩
  rw [Measure.map_apply hmeas (measurableSet_singleton y)]
  have hpre : (fun (x : ι → Bool) (i : ↥s) ↦ x i.val) ⁻¹' {y} =
      Set.univ.pi (fun i : ι ↦ if h : i ∈ s then {y ⟨i, h⟩} else Set.univ) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, funext_iff, Set.mem_univ_pi]
    refine ⟨fun h i ↦ ?_, fun h i ↦ by simpa [i.property] using h i.val⟩
    split_ifs with hi
    · exact h ⟨i, hi⟩
    · trivial
  have hsing : ({y} : Set (↥s → Bool)) = Set.univ.pi (fun i : ↥s ↦ {y i}) := by
    ext z; simp [funext_iff]
  rw [hpre, hsing, Measure.pi_pi, Measure.pi_pi]
  change (∏ i : ι, ν (if h : i ∈ s then {y ⟨i, h⟩} else Set.univ)) = _
  simp_rw [apply_dite ν, show ν Set.univ = 1 from measure_univ]
  rw [← Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset ι) (· ∈ s)]
  have h1 : (∏ i ∈ Finset.univ.filter (· ∈ s), if h : i ∈ s then ν {y ⟨i, h⟩} else (1 : ℝ≥0∞)) =
      ∏ i : ↥s, ν {y i} := by
    rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
    exact Finset.prod_bij (fun i hi ↦ ⟨i, hi⟩) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ congrArg Subtype.val h) (fun i _ ↦ ⟨i.val, i.property, rfl⟩)
      (fun i hi ↦ by simp [hi])
  have h2 : (∏ i ∈ Finset.univ.filter (· ∉ s), if h : i ∈ s then ν {y ⟨i, h⟩} else (1 : ℝ≥0∞)) =
      1 := Finset.prod_eq_one fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]
  rw [h1, h2, mul_one]

private lemma iIndepFun_parts_of_hasScalesPartition {ι : Type*} [Fintype ι] {v : ι → ℝ} {ρ : ℝ}
    {S : ℕ} {P : Fin S → Finset ι} (hP : HasScalesPartition v ρ P) {β : Fin S → Type*}
    [∀ r, MeasurableSpace (β r)] (g : ∀ r : Fin S, (↥(P r) → Bool) → β r)
    (hg : ∀ r, Measurable (g r)) :
    iIndepFun (fun r (x : ι → Bool) ↦ g r (fun i : ↥(P r) ↦ x i.val))
      (Measure.pi (fun _ : ι ↦ Measure.uniformOfFinset (Finset.univ : Finset Bool))) := by
  classical
  have : IsProbabilityMeasure (Measure.uniformOfFinset (Finset.univ : Finset Bool)) :=
    isProbabilityMeasure_uniformOfFinset_bool
  let μ : Measure (ι → Bool) :=
    Measure.pi (fun _ : ι ↦ Measure.uniformOfFinset (Finset.univ : Finset Bool))
  let μP : ∀ r : Fin S, Measure (↥(P r) → Bool) := fun r ↦
    Measure.pi (fun _ : ↥(P r) ↦ Measure.uniformOfFinset (Finset.univ : Finset Bool))
  have : ∀ r, IsProbabilityMeasure (μP r) := fun _ ↦ inferInstance
  let e : (Σ r : Fin S, ↥(P r)) ≃ ι :=
    { toFun := fun p ↦ p.2.val
      invFun := fun i ↦
        ⟨Classical.choose (hP.exists_mem i), ⟨i, Classical.choose_spec (hP.exists_mem i)⟩⟩
      left_inv := fun ⟨r, ⟨i, hi⟩⟩ ↦ by
        cases hP.unique_mem (Classical.choose_spec (hP.exists_mem i)) hi; rfl
      right_inv := fun _ ↦ rfl }
  let φ : (ι → Bool) ≃ᵐ (∀ r : Fin S, ↥(P r) → Bool) :=
    (MeasurableEquiv.piCongrLeft (fun _ ↦ Bool) e).symm.trans
      (MeasurableEquiv.piCurry (fun (r : Fin S) (_ : ↥(P r)) ↦ Bool))
  have hmp : MeasurePreserving φ μ (Measure.pi μP) :=
    (measurePreserving_piCurry_bool P).comp
      (measurePreserving_piCongrLeft
        (fun _ : ι ↦ Measure.uniformOfFinset (Finset.univ : Finset Bool)) e).symm
  have hmeas_fun : ∀ r : Fin S, Measurable (fun x : ι → Bool ↦ g r (fun i : ↥(P r) ↦ x i.val)) :=
    fun r ↦ (hg r).comp (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.val)
  rw [iIndepFun_iff_map_fun_eq_pi_map (fun r ↦ (hmeas_fun r).aemeasurable)]
  let G : (∀ r : Fin S, ↥(P r) → Bool) → (∀ r : Fin S, β r) := fun y r ↦ g r (y r)
  have hG_meas : Measurable G := measurable_pi_iff.mpr fun r ↦ (hg r).comp (measurable_pi_apply r)
  rw [show (fun x : ι → Bool ↦ fun r : Fin S ↦ g r (fun i : ↥(P r) ↦ x i.val)) = G ∘ φ from rfl,
    ← Measure.map_map hG_meas φ.measurable, hmp.map_eq,
    Measure.pi_map_pi (fun r ↦ (hg r).aemeasurable)]
  congr 1; funext r
  have hmp_r : MeasurePreserving (fun x : ι → Bool ↦ fun i : ↥(P r) ↦ x i.val) μ (μP r) :=
    measurePreserving_pi_subtype_bool (P r)
  rw [← hmp_r.map_eq, Measure.map_map (hg r)
    (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.val)]; rfl

private lemma yehuda_numeric_bound {S : ℕ} {b : ℝ} (hb : 2 ≤ b) :
    Real.exp (-(S : ℝ) / (8 * yehudaC0)) +
        2 * Real.exp ((-(S : ℝ) / (2 * yehudaC0) + Real.log (3 * b)) * Real.log 2) <
      100 * Real.exp (-(S : ℝ) / 100 + 100 * Real.log b) := by
  have hb_pos : 0 < b := by linarith
  have hlog2_gt : 1 / 2 < Real.log 2 := by
    have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 < (2 : ℝ) ^ 2 := by
      rw [← exp_natCast_mul]; norm_num; exact lt_trans Real.exp_one_lt_d9 (by norm_num)
    exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr (by nlinarith [Real.exp_pos (1 / 2 : ℝ)])
  have hlog2_lt : Real.log 2 < 1 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  have hterm1 : Real.exp (-(S : ℝ) / (8 * yehudaC0)) ≤ Real.exp (-(S : ℝ) / 100) := by
    refine Real.exp_le_exp.mpr ?_
    have hdiv : (S : ℝ) / 100 ≤ (S : ℝ) / (8 * yehudaC0) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg S) (mul_pos (by norm_num) yehudaC0_pos)
        (by rw [yehudaC0]; norm_num)
    rw [neg_div, neg_div]; linarith
  have hterm2_S : -(S : ℝ) / (2 * yehudaC0) * Real.log 2 ≤ -(S : ℝ) / 100 := by
    have hc : (1 : ℝ) / 100 ≤ Real.log 2 / (2 * yehudaC0) :=
      (by rw [yehudaC0]; norm_num : (1 : ℝ) / 100 ≤ (1 / 2) / (2 * yehudaC0)).trans
        (div_le_div_of_nonneg_right hlog2_gt.le (mul_pos (by norm_num) yehudaC0_pos).le)
    have hmul := mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg S)
    rw [show -(S : ℝ) / (2 * yehudaC0) * Real.log 2 = -((S : ℝ) * (Real.log 2 / (2 * yehudaC0)))
        by ring,
      show -(S : ℝ) / 100 = -((S : ℝ) * (1 / 100)) by ring]; linarith
  have hterm2_b : Real.exp (Real.log (3 * b) * Real.log 2) ≤ 3 * b := by
    have hlog3b_pos : 0 < Real.log (3 * b) := Real.log_pos (by linarith)
    exact (Real.exp_le_exp.mpr (by nlinarith)).trans (by rw [Real.exp_log (by linarith)])
  have hterm2 : 2 * Real.exp ((-(S : ℝ) / (2 * yehudaC0) + Real.log (3 * b)) * Real.log 2) ≤
      6 * b * Real.exp (-(S : ℝ) / 100) := by
    rw [add_mul, Real.exp_add]
    have hprod := mul_le_mul (Real.exp_le_exp.mpr hterm2_S) hterm2_b
      (Real.exp_pos _).le (Real.exp_pos _).le
    linarith
  have hsum : Real.exp (-(S : ℝ) / (8 * yehudaC0)) +
      2 * Real.exp ((-(S : ℝ) / (2 * yehudaC0) + Real.log (3 * b)) * Real.log 2) ≤
      7 * b * Real.exp (-(S : ℝ) / 100) := by
    have hexp_pos : 0 < Real.exp (-(S : ℝ) / 100) := Real.exp_pos _; nlinarith
  have hfinal : 7 * b * Real.exp (-(S : ℝ) / 100) <
      100 * Real.exp (-(S : ℝ) / 100 + 100 * Real.log b) := by
    rw [Real.exp_add, show (100 : ℝ) * Real.log b = ((100 : ℕ) : ℝ) * Real.log b by norm_num,
      exp_natCast_mul, Real.exp_log hb_pos]
    have hexp_pos : 0 < Real.exp (-(S : ℝ) / 100) := Real.exp_pos _
    have hb_le_pow : b ≤ b ^ 100 := by
      simpa using pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ b) (by norm_num : 1 ≤ 100)
    have hlt_b : 7 * b < 100 * b ^ 100 := by nlinarith
    calc 7 * b * Real.exp (-(S : ℝ) / 100)
        < (100 * b ^ 100) * Real.exp (-(S : ℝ) / 100) := mul_lt_mul_of_pos_right hlt_b hexp_pos
      _ = 100 * (Real.exp (-(S : ℝ) / 100) * b ^ 100) := by ring
  exact lt_of_le_of_lt hsum hfinal

private lemma scales_subsingleton_of_ratio_gt {S : ℕ} {z : Fin S → ℝ} {R : Finset (Fin S)}
    {b δ : ℝ} (hb : 0 ≤ b) (hδ : 0 < δ)
    (h_ratio : ∀ {r s : Fin S}, r ∈ R → s ∈ R → r < s → 4 ^ (s.val - r.val) * |z s| ≤ |z r|)
    (h_large : ∀ r ∈ R, 3 * b * δ < |z r|) (c : ℝ) :
    {η : ↥R → Bool |
      |∑ r : ↥R, (if η r then (-1 : ℝ) else 1) * z r.val - c| < b * δ}.Subsingleton := by
  classical
  intro η₁ hη₁ η₂ hη₂
  by_contra hne
  have hdiff_ne : (Finset.univ.filter fun r : ↥R ↦ η₁ r ≠ η₂ r).Nonempty := by
    rw [Finset.filter_nonempty_iff]
    by_contra h_all; push Not at h_all
    exact hne (funext fun r ↦ h_all r (Finset.mem_univ r))
  let r₀ : ↥R := (Finset.univ.filter fun r : ↥R ↦ η₁ r ≠ η₂ r).min' hdiff_ne
  have hr₀_ne : η₁ r₀ ≠ η₂ r₀ := (Finset.mem_filter.mp (Finset.min'_mem _ hdiff_ne)).2
  have hr₀_min : ∀ r : ↥R, η₁ r ≠ η₂ r → r₀ ≤ r := fun r hr ↦
    Finset.min'_le _ r (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩)
  let d : ↥R → ℝ := fun r ↦
    ((if η₁ r then (-1 : ℝ) else 1) - (if η₂ r then (-1 : ℝ) else 1)) * z r.val
  have htri : |∑ r : ↥R, d r| < 2 * b * δ := by
    have heq : ∑ r : ↥R, d r =
        (∑ r : ↥R, (if η₁ r then (-1 : ℝ) else 1) * z r.val - c) -
        (∑ r : ↥R, (if η₂ r then (-1 : ℝ) else 1) * z r.val - c) := by
      simp_rw [d, sub_mul, Finset.sum_sub_distrib]; ring
    rw [heq]
    calc
      |(∑ r : ↥R, (if η₁ r then (-1 : ℝ) else 1) * z r.val - c) -
          (∑ r : ↥R, (if η₂ r then (-1 : ℝ) else 1) * z r.val - c)|
        ≤ |∑ r : ↥R, (if η₁ r then (-1 : ℝ) else 1) * z r.val - c| +
            |∑ r : ↥R, (if η₂ r then (-1 : ℝ) else 1) * z r.val - c| := abs_sub _ _
      _ < b * δ + b * δ := add_lt_add hη₁ hη₂
      _ = 2 * b * δ := by ring
  have hd_lt : ∀ r : ↥R, r < r₀ → d r = 0 := fun r hr ↦ by
    have heq : η₁ r = η₂ r := by_contra fun hneq ↦ absurd (hr₀_min r hneq) (not_le.mpr hr)
    simp [d, heq]
  have hd_r₀ : |d r₀| = 2 * |z r₀.val| := by
    dsimp [d]; rw [abs_mul]
    have h2 : |(if η₁ r₀ then (-1 : ℝ) else 1) - (if η₂ r₀ then (-1 : ℝ) else 1)| = 2 := by
      cases h1 : η₁ r₀ <;> cases h2 : η₂ r₀ <;> simp_all <;> norm_num
    rw [h2]
  have hd_gt : ∀ r : ↥R, r₀ < r → |d r| ≤ 2 * |z r.val| := fun r _ ↦ by
    dsimp [d]; rw [abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    cases η₁ r <;> cases η₂ r <;> norm_num
  have hsplit_sum : ∑ r : ↥R, d r =
      d r₀ + ∑ r ∈ Finset.univ.filter (fun r : ↥R ↦ r₀ < r), d r := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r₀)]
    congr 1
    have hsub_eq : Finset.univ.erase r₀ =
        (Finset.univ.filter fun r : ↥R ↦ r < r₀) ∪
        (Finset.univ.filter fun r : ↥R ↦ r₀ < r) := by
      ext r; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
        Finset.mem_filter, true_and]; exact ne_iff_lt_or_gt
    rw [hsub_eq, Finset.sum_union (Finset.disjoint_left.mpr fun r h1 h2 ↦
      absurd (lt_trans (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2) (lt_irrefl r))]
    rw [Finset.sum_eq_zero fun r hr ↦ hd_lt r (Finset.mem_filter.mp hr).2, zero_add]
  have htail_bound : |∑ r ∈ Finset.univ.filter (fun r : ↥R ↦ r₀ < r), d r| ≤
      (2 / 3 : ℝ) * |z r₀.val| := by
    let tail := Finset.univ.filter (fun r : ↥R ↦ r₀ < r)
    have hterm : ∀ r ∈ tail, |d r| ≤ 2 * |z r₀.val| * (1 / 4 : ℝ) ^ (r.val.val - r₀.val.val) :=
        fun r hr ↦ by
      have hr_lt : r₀.val < r.val := (Finset.mem_filter.mp hr).2
      have hrat := h_ratio r₀.property r.property hr_lt
      have hinv : |z r.val| ≤ |z r₀.val| * (1 / 4 : ℝ) ^ (r.val.val - r₀.val.val) := by
        have h4pos : (0 : ℝ) < 4 ^ (r.val.val - r₀.val.val) := by positivity
        rw [one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ h4pos]; linarith
      exact (hd_gt r hr_lt).trans (by linarith)
    have hinj : Set.InjOn (fun r : ↥R ↦ r.val.val - r₀.val.val) (tail : Set ↥R) := by
      intro r hr s hs hrs
      have hr_lt : r₀.val.val < r.val.val := (Finset.mem_filter.mp hr).2
      have hs_lt : r₀.val.val < s.val.val := (Finset.mem_filter.mp hs).2
      apply Subtype.ext; ext; dsimp only at hrs; omega
    have himg : tail.image (fun r : ↥R ↦ r.val.val - r₀.val.val) ⊆ Finset.Icc 1 S := by
      intro k hk; rcases Finset.mem_image.mp hk with ⟨r, hr, rfl⟩
      have hr_lt : r₀.val < r.val := (Finset.mem_filter.mp hr).2
      exact Finset.mem_Icc.mpr ⟨Nat.sub_pos_of_lt hr_lt, by have := r.val.isLt; omega⟩
    have hgeom : ∑ k ∈ Finset.Icc 1 S, (1 / 4 : ℝ) ^ k ≤ 1 / 3 := by
      have hsum_range : ∑ k ∈ Finset.Icc 1 S, (1 / 4 : ℝ) ^ k =
          (∑ k ∈ Finset.range (S + 1), (1 / 4 : ℝ) ^ k) - 1 := by
        rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos S)]
        have : Finset.Ico 1 (S + 1) = Finset.Icc 1 S := rfl
        rw [this]; ring
      rw [hsum_range, geom_sum_eq (by norm_num : (1 / 4 : ℝ) ≠ 1)]
      have hp : 0 ≤ (1 / 4 : ℝ) ^ (S + 1) := by positivity
      have hdiv : ((1 / 4 : ℝ) ^ (S + 1) - 1) / (1 / 4 - 1) - 1 =
          1 / 3 - 4 / 3 * (1 / 4 : ℝ) ^ (S + 1) := by ring
      linarith
    calc
      |∑ r ∈ tail, d r| ≤ ∑ r ∈ tail, |d r| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ r ∈ tail, 2 * |z r₀.val| * (1 / 4 : ℝ) ^ (r.val.val - r₀.val.val) :=
          Finset.sum_le_sum hterm
      _ = (2 * |z r₀.val|) * ∑ r ∈ tail, (1 / 4 : ℝ) ^ (r.val.val - r₀.val.val) := by
          rw [← Finset.mul_sum]
      _ = (2 * |z r₀.val|) * ∑ k ∈ tail.image (fun r : ↥R ↦ r.val.val -
          r₀.val.val), (1 / 4 : ℝ) ^ k := by
            congr 1; exact (Finset.sum_image hinj).symm
      _ ≤ (2 * |z r₀.val|) * ∑ k ∈ Finset.Icc 1 S, (1 / 4 : ℝ) ^ k := by gcongr
      _ ≤ (2 * |z r₀.val|) * (1 / 3 : ℝ) := by gcongr
      _ = (2 / 3 : ℝ) * |z r₀.val| := by ring
  have hlow : (4 / 3 : ℝ) * |z r₀.val| ≤ |∑ r : ↥R, d r| := by
    rw [hsplit_sum]
    have hrev := abs_sub_abs_le_abs_add (d r₀)
      (∑ r ∈ Finset.univ.filter (fun r : ↥R ↦ r₀ < r), d r)
    rw [hd_r₀] at hrev; linarith
  have hr₀_large : 3 * b * δ < |z r₀.val| := h_large r₀.val r₀.property
  have h4b : 4 * b * δ < (4 / 3 : ℝ) * |z r₀.val| := by linarith
  have h2b4b : 2 * b * δ ≤ 4 * b * δ := by have : 0 ≤ b * δ := mul_nonneg hb hδ.le; linarith
  exact absurd htri (not_lt.mpr ((h2b4b.trans h4b.le).trans hlow))

private lemma cond_eps_bound {S : ℕ} (z : Fin S → ℝ) (R : Finset (Fin S)) (a' b δ : ℝ)
    (hb : 0 ≤ b) (hδ : 0 < δ)
    (h_ratio : ∀ {r s : Fin S}, r ∈ R → s ∈ R → r < s → 4 ^ (s.val - r.val) * |z s| ≤ |z r|)
    (h_large : ∀ r ∈ R, 3 * b * δ < |z r|) :
    (Measure.pi (fun _ : Fin S ↦ Measure.uniformOfFinset (Finset.univ : Finset Bool))).real
        {ε : Fin S → Bool | |∑ r : Fin S, (if ε r then (-1 : ℝ) else 1) * z r - a'| < b * δ} ≤
      (2 : ℝ) ^ (-(#R : ℝ)) := by
  classical
  have : IsProbabilityMeasure (Measure.uniformOfFinset (Finset.univ : Finset Bool)) :=
    isProbabilityMeasure_uniformOfFinset_bool
  let με : Measure (Fin S → Bool) :=
    Measure.pi (fun _ : Fin S ↦ Measure.uniformOfFinset (Finset.univ : Finset Bool))
  let E_eps : Set (Fin S → Bool) :=
    {ε | |∑ r : Fin S, (if ε r then (-1 : ℝ) else 1) * z r - a'| < b * δ}
  let p : Fin S → Prop := (· ∈ R)
  let eR := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin S ↦ Bool) p
  have hmpR := measurePreserving_piEquivPiSubtypeProd
    (fun _ : Fin S ↦ Measure.uniformOfFinset (Finset.univ : Finset Bool)) p
  let μ1 : Measure (↥R → Bool) :=
    Measure.pi (fun _ : ↥R ↦ Measure.uniformOfFinset (Finset.univ : Finset Bool))
  let μ2 : Measure ({r : Fin S // ¬ p r} → Bool) :=
    Measure.pi (fun _ : {r : Fin S // ¬ p r} ↦ Measure.uniformOfFinset (Finset.univ : Finset Bool))
  let B : Set ((↥R → Bool) × ({r : Fin S // ¬ p r} → Bool)) := eR.symm ⁻¹' E_eps
  have hB_meas : MeasurableSet B := (Set.toFinite E_eps).measurableSet.preimage eR.symm.measurable
  have hB_eq : με.real E_eps = (μ1.prod μ2).real B := by
    have hpre : eR ⁻¹' B = E_eps := by ext ε; simp [B]
    have hmp := hmpR.measure_preimage hB_meas.nullMeasurableSet
    rw [Subsingleton.elim (Subtype.fintype p) (Finset.Subtype.fintype R)] at hmp
    rw [← hpre, measureReal_def, measureReal_def]
    exact congrArg ENNReal.toReal hmp
  rw [hB_eq, ← integral_indicator_one hB_meas, integral_prod_symm _ Integrable.of_finite]
  have hinner : ∀ η₂ : {r : Fin S // ¬ p r} → Bool,
      ∫ η₁ : ↥R → Bool,
        B.indicator (1 : (↥R → Bool) × ({r : Fin S // ¬ p r} → Bool) → ℝ)
          (η₁, η₂) ∂μ1 ≤ (2 : ℝ) ^ (-(#R : ℝ)) := by
    intro η₂
    let S₁ : Set (↥R → Bool) := {η₁ | (η₁, η₂) ∈ B}
    have hind : (fun η₁ ↦
        B.indicator (1 : (↥R → Bool) × ({r : Fin S // ¬ p r} → Bool) → ℝ)
          (η₁, η₂)) = S₁.indicator (1 : (↥R → Bool) → ℝ) :=
      funext fun η₁ ↦ by by_cases h : (η₁, η₂) ∈ B <;> simp [S₁, h]
    rw [hind, integral_indicator_one (Set.toFinite _).measurableSet]
    let c : ℝ := a' - ∑ r : {r : Fin S // ¬ p r}, (if η₂ r then (-1 : ℝ) else 1) * z r.val
    have hS₁_eq : S₁ = {η₁ : ↥R → Bool |
        |∑ r : ↥R, (if η₁ r then (-1 : ℝ) else 1) * z r.val - c| < b * δ} := by
      ext η₁
      simp only [S₁, B, Set.mem_preimage, Set.mem_ofPred_eq, E_eps]
      have hsum_split : ∑ r : Fin S, (if eR.symm (η₁, η₂) r then (-1 : ℝ) else 1) * z r =
          (∑ r : ↥R, (if η₁ r then (-1 : ℝ) else 1) * z r.val) +
          (∑ r : {r : Fin S // ¬ p r}, (if η₂ r then (-1 : ℝ) else 1) * z r.val) := by
        have hsub_add := Fintype.sum_subtype_add_sum_subtype p
          (fun r ↦ (if eR.symm (η₁, η₂) r then (-1 : ℝ) else 1) * z r)
        rw [Subsingleton.elim (Subtype.fintype p) (Finset.Subtype.fintype R)] at hsub_add
        rw [← hsub_add]
        refine congrArg₂ (· + ·) (Fintype.sum_congr _ _ fun r ↦ ?_)
          (Fintype.sum_congr _ _ fun r ↦ ?_)
        · simp [eR, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, r.property]
        · simp [eR, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, r.property]
      rw [hsum_split, show (∑ r : ↥R, (if η₁ r then (-1 : ℝ) else 1) * z r.val) +
          (∑ r : {r : Fin S // ¬ p r}, (if η₂ r then (-1 : ℝ) else 1) * z r.val) - a' =
          ∑ r : ↥R, (if η₁ r then (-1 : ℝ) else 1) * z r.val - c by dsimp [c]; ring]
    rw [hS₁_eq]
    have hsub := measureReal_pi_uniformOfFinset_bool_subsingleton_le
      (scales_subsingleton_of_ratio_gt hb hδ h_ratio h_large c)
    simpa [μ1, Fintype.card_coe R] using hsub
  calc
    ∫ η₂, ∫ η₁, B.indicator (1 : (↥R → Bool) × ({r : Fin S // ¬ p r} → Bool) → ℝ)
          (η₁, η₂) ∂μ1 ∂μ2
      ≤ ∫ _η₂ : {r : Fin S // ¬ p r} → Bool, (2 : ℝ) ^ (-(#R : ℝ)) ∂μ2 :=
        integral_mono_of_nonneg (ae_of_all _ fun _ ↦ integral_nonneg fun _ ↦
          Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
          (integrable_const _) (ae_of_all _ hinner)
    _ = (2 : ℝ) ^ (-(#R : ℝ)) := by simp [probReal_univ]

private noncomputable def scaleNorm {ι : Type*} {S : ℕ} (v : ι → ℝ) (P : Fin S → Finset ι)
    (r : Fin S) : ℝ := Real.sqrt (∑ i ∈ P r, v i ^ 2)

private noncomputable def scaleCenter {ι : Type*} {S : ℕ} (v : ι → ℝ) (P : Fin S → Finset ι)
    (r : Fin S) (x : ι → Bool) : ℝ := ∑ i ∈ P r, (if x i then v i else 0) - (∑ i ∈ P r, v i) / 2

private noncomputable def goodScales {ι : Type*} {S : ℕ} (v : ι → ℝ) (P : Fin S → Finset ι)
    (x : ι → Bool) : Finset (Fin S) :=
  Finset.univ.filter fun r : Fin S ↦
    scaleNorm v P r / yehudaC0 ≤ |scaleCenter v P r x| ∧
      |scaleCenter v P r x| ≤ yehudaC0 * scaleNorm v P r

private noncomputable def largeGoodScales {ι : Type*} {S : ℕ} (v : ι → ℝ)
    (P : Fin S → Finset ι) (b δ : ℝ) (x : ι → Bool) : Finset (Fin S) :=
  (goodScales v P x).filter fun r : Fin S ↦ 3 * b * δ < |scaleCenter v P r x|

private lemma measurableSet_rademacher_prod {ι : Type*} {S : ℕ}
    (v : ι → ℝ) (P : Fin S → Finset ι) (a' t : ℝ) :
    MeasurableSet {p : (ι → Bool) × (Fin S → Bool) |
      |∑ r : Fin S, (if p.2 r then (-1 : ℝ) else 1) * scaleCenter v P r p.1 - a'| < t} := by
  refine measurableSet_lt (continuous_abs.measurable.comp (Measurable.sub ?_ measurable_const))
    measurable_const
  refine Finset.measurable_sum Finset.univ fun r _ ↦ Measurable.mul ?_ ?_
  · exact (measurable_of_countable (fun b : Bool ↦ if b then (-1 : ℝ) else 1)).comp
      ((measurable_pi_apply r).comp measurable_snd)
  · refine Measurable.sub ?_ measurable_const
    exact Finset.measurable_sum (P r) fun i _ ↦
      (measurable_of_countable (fun b : Bool ↦ if b then v i else 0)).comp
        ((measurable_pi_apply i).comp measurable_fst)

private lemma manyScales_chernoff_bad_le {ι : Type*} [Fintype ι] {S : ℕ}
    {v : ι → ℝ} {P : Fin S → Finset ι} (hP : HasScalesPartition v yehudaC1 P) :
    (Measure.pi (fun _ : ι ↦ Measure.uniformOfFinset (Finset.univ : Finset Bool))).real
        {x : ι → Bool | (#(goodScales v P x) : ℝ) ≤ (S : ℝ) / (2 * yehudaC0)} ≤
      Real.exp (-(S : ℝ) / (8 * yehudaC0)) := by
  have hmem : ∀ r x, r ∈ goodScales v P x ↔ scaleNorm v P r / yehudaC0 ≤ |scaleCenter v P r x| ∧
      |scaleCenter v P r x| ≤ yehudaC0 * scaleNorm v P r := fun _ _ ↦ by simp [goodScales]
  classical
  have : IsProbabilityMeasure (Measure.uniformOfFinset (Finset.univ : Finset Bool)) :=
    isProbabilityMeasure_uniformOfFinset_bool
  let μ : Measure (ι → Bool) :=
    Measure.pi (fun _ : ι ↦ Measure.uniformOfFinset (Finset.univ : Finset Bool))
  have hz_ind : iIndepFun (fun r x ↦ if r ∈ goodScales v P x then (1 : ℝ) else 0) μ := by
    let g : ∀ r : Fin S, (↥(P r) → Bool) → ℝ := fun r y ↦
      let val := ∑ i : ↥(P r), (if y i then v i.val else 0) - (∑ i : ↥(P r), v i.val) / 2
      if scaleNorm v P r / yehudaC0 ≤ |val| ∧ |val| ≤ yehudaC0 * scaleNorm v P r then 1 else 0
    have hfun : (fun r (x : ι → Bool) ↦ if r ∈ goodScales v P x then (1 : ℝ) else 0) =
        fun r x ↦ g r (fun i : ↥(P r) ↦ x i.val) := by
      ext r x
      simp only [hmem, g, scaleCenter,
        Finset.sum_coe_sort (P r) (fun i ↦ if x i then v i else 0), Finset.sum_coe_sort (P r) v]
    rw [hfun]
    exact iIndepFun_parts_of_hasScalesPartition hP g (fun r ↦ measurable_of_finite _)
  have hE_prob : ∀ r : Fin S, yehudaC0⁻¹ ≤ μ.real {x | r ∈ goodScales v P x} := by
    intro r
    let nr := scaleNorm v P r
    have hnr_pos : 0 < nr := hP.l2Norm_pos r
    let w : ↥(P r) → ℝ := fun i ↦ v i.val / nr
    have hw_norm : ∑ i : ↥(P r), w i ^ 2 = 1 := by
      have hsum : ∑ i : ↥(P r), v i.val ^ 2 = nr ^ 2 := by
        rw [Finset.sum_coe_sort (P r) (fun i ↦ v i ^ 2)]
        exact (Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).symm
      simp_rw [w, div_pow, ← Finset.sum_div, hsum, div_self (pow_ne_zero 2 hnr_pos.ne')]
    have hclm := inv_le_measureReal_abs_sum_sub_half_sum hw_norm le_rfl
    have hmp_r : MeasurePreserving (fun x : ι → Bool ↦ fun i : ↥(P r) ↦ x i.val) μ
        (Measure.pi (fun _ : ↥(P r) ↦ Measure.uniformOfFinset (Finset.univ : Finset Bool))) :=
      measurePreserving_pi_subtype_bool (P r)
    let T : Set (↥(P r) → Bool) :=
      {y | yehudaC0⁻¹ ≤ |∑ i, (if y i then w i else 0) - (∑ i, w i) / 2| ∧
        |∑ i, (if y i then w i else 0) - (∑ i, w i) / 2| ≤ yehudaC0}
    have hpre : (fun x : ι → Bool ↦ fun i : ↥(P r) ↦ x i.val) ⁻¹' T =
        {x | r ∈ goodScales v P x} := by
      ext x
      have h1 : ∑ i : ↥(P r), (if x i.val then w i else 0) =
          (∑ i ∈ P r, (if x i then v i else 0)) / nr := by
        rw [← Finset.sum_coe_sort (P r) (fun i ↦ if x i then v i else 0), Finset.sum_div]
        exact Finset.sum_congr rfl fun i _ ↦ by cases x i.val <;> simp [w]
      have h2 : ∑ i : ↥(P r), w i = (∑ i ∈ P r, v i) / nr := by
        simp_rw [w, ← Finset.sum_div, Finset.sum_coe_sort (P r) v]
      have h3 : ∑ i : ↥(P r), (if x i.val then w i else 0) - (∑ i : ↥(P r), w i) / 2 =
          scaleCenter v P r x / nr := by rw [h1, h2]; dsimp [scaleCenter]; ring
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, T, goodScales, Finset.mem_filter,
        Finset.mem_univ, true_and, h3, abs_div, abs_of_pos hnr_pos]
      rw [le_div_iff₀ hnr_pos, div_le_iff₀ hnr_pos, div_le_iff₀ yehudaC0_pos,
        inv_mul_eq_div, div_le_iff₀ yehudaC0_pos]
    have hmeas_T : MeasurableSet T := (Set.toFinite _).measurableSet
    have heq_m : μ.real {x | r ∈ goodScales v P x} = (Measure.pi (fun _ : ↥(P r) ↦
        Measure.uniformOfFinset (Finset.univ : Finset Bool))).real T := by
      rw [← hpre, measureReal_def, ← Measure.map_apply hmp_r.measurable hmeas_T, hmp_r.map_eq,
        ← measureReal_def]
    rwa [heq_m]
  let X_E : Fin S → (ι → Bool) → ℝ := fun r x ↦ if r ∈ goodScales v P x then 1 else 0
  have hm_ge : (S : ℝ) / yehudaC0 ≤ ∑ r ∈ (Finset.univ : Finset (Fin S)), μ[X_E r] := by
    have hterm : ∀ r : Fin S, yehudaC0⁻¹ ≤ μ[X_E r] := fun r ↦ by
      have hind_eq : X_E r =
          {x : ι → Bool | r ∈ goodScales v P x}.indicator (1 : (ι → Bool) → ℝ) :=
        funext fun x ↦ by by_cases hx : r ∈ goodScales v P x <;> simp [X_E, hx]
      rw [hind_eq, integral_indicator_one (Set.toFinite _).measurableSet]
      exact hE_prob r
    simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, div_eq_mul_inv] using
      Finset.sum_le_sum (s := (Finset.univ : Finset (Fin S))) fun r _ ↦ hterm r
  have hc := hz_ind.measureReal_sum_le_one_sub_mul_le_exp
    (s := (Finset.univ : Finset (Fin S))) (δ := 1 / 2)
    (fun r _ ↦ (measurable_of_finite _).aemeasurable)
    (fun r _ ↦ ae_of_all _ fun x ↦ by by_cases hx : r ∈ goodScales v P x <;> simp [hx])
    (by norm_num)
  have hsub_ev : {x : ι → Bool | (#(goodScales v P x) : ℝ) ≤ (S : ℝ) / (2 * yehudaC0)} ⊆
      {x : ι → Bool | ∑ r ∈ Finset.univ, X_E r x ≤
        (1 - 1 / 2) * ∑ r ∈ Finset.univ, μ[X_E r]} := fun x hx ↦ by
    have hsum_card : ∑ r ∈ (Finset.univ : Finset (Fin S)), X_E r x = (#(goodScales v P x) : ℝ) := by
      simp [X_E]
    have hx' : (#(goodScales v P x) : ℝ) ≤ (S : ℝ) / (2 * yehudaC0) := hx
    have hmul : (S : ℝ) / (2 * yehudaC0) = (1 - 1 / 2) * ((S : ℝ) / yehudaC0) := by ring
    have hle : (1 - 1 / 2) * ((S : ℝ) / yehudaC0) ≤ (1 - 1 / 2) * ∑ r ∈ Finset.univ, μ[X_E r] :=
      mul_le_mul_of_nonneg_left hm_ge (by norm_num)
    rw [Set.mem_ofPred_eq, hsum_card]; linarith
  have hexp_le : Real.exp (-(∑ r ∈ (Finset.univ : Finset (Fin S)), μ[X_E r]) * (1 / 2) ^ 2 / 2) ≤
      Real.exp (-(S : ℝ) / (8 * yehudaC0)) := by
    refine Real.exp_le_exp.mpr ?_
    have hneg2 : -(S : ℝ) / (8 * yehudaC0) = -((S : ℝ) / yehudaC0) * (1 / 2) ^ 2 / 2 := by ring
    linarith
  exact ((measureReal_mono hsub_ev (measure_ne_top μ _)).trans hc).trans hexp_le

private lemma manyScales_R_card_ge {ι : Type*} {S : ℕ} (hS : 0 < S)
    {v : ι → ℝ} {P : Fin S → Finset ι} (hP : HasScalesPartition v yehudaC1 P)
    {b : ℝ} (hb : 2 ≤ b) (x : ι → Bool) :
    let δ : ℝ := scaleNorm v P ⟨S - 1, Nat.sub_lt hS zero_lt_one⟩
    (#(goodScales v P x) : ℝ) - (Real.log (3 * b) + 1) ≤ (#(largeGoodScales v P b δ x) : ℝ) := by
  classical
  let δ : ℝ := scaleNorm v P ⟨S - 1, Nat.sub_lt hS zero_lt_one⟩
  have hδ : 0 < δ := hP.l2Norm_pos ⟨S - 1, Nat.sub_lt hS zero_lt_one⟩
  have hR_large : ∀ r ∈ goodScales v P x, Real.log (3 * b) < ((S - 1 - r.val : ℕ) : ℝ) →
      r ∈ largeGoodScales v P b δ x := by
    intro r hr hlog
    refine Finset.mem_filter.mpr ⟨hr, ?_⟩
    simp only [goodScales, Finset.mem_filter, Finset.mem_univ, true_and] at hr
    have hexp3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hlog_gt1 : 1 < Real.log (3 * b) := by
      rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) (by linarith)
    have hk_ge1 : 1 ≤ S - 1 - r.val := by
      by_contra hlt; have hk0 : S - 1 - r.val = 0 := by omega
      rw [hk0, Nat.cast_zero] at hlog; linarith
    have hk_exp : 3 * b < Real.exp ((S - 1 - r.val : ℕ) : ℝ) :=
      (Real.log_lt_iff_lt_exp (by linarith)).mp hlog
    have hdec := hP.l2Norm_ge_pow_mul yehudaC1_pos.le
      (Fin.mk_le_mk.mpr (Nat.le_pred_of_lt r.isLt) : r ≤ ⟨S - 1, Nat.sub_lt hS zero_lt_one⟩)
    have hc1_pow : yehudaC1 ^ (S - 1 - r.val) = yehudaC1 * yehudaC1 ^ (S - 1 - r.val - 1) := by
      conv_lhs => rw [show S - 1 - r.val = (S - 1 - r.val - 1) + 1 by omega, pow_succ']
    have hexp_pow : Real.exp ((S - 1 - r.val : ℕ) : ℝ) / Real.exp 1 ≤
        yehudaC1 ^ (S - 1 - r.val - 1) := by
      rw [show Real.exp ((S - 1 - r.val : ℕ) : ℝ) / Real.exp 1 =
          (Real.exp 1) ^ (S - 1 - r.val - 1) by
        rw [← exp_natCast_mul, mul_one, ← Real.exp_sub, Nat.cast_sub hk_ge1, Nat.cast_one]]
      exact pow_le_pow_left₀ (Real.exp_pos 1).le exp_one_lt_yehudaC1.le _
    have h4c0 : 3 < 4 * yehudaC0 / Real.exp 1 := by
      rw [lt_div_iff₀ (Real.exp_pos 1), yehudaC0]; nlinarith
    have hexp_pos : 0 < Real.exp ((S - 1 - r.val : ℕ) : ℝ) := Real.exp_pos _
    calc 3 * b * δ < Real.exp ((S - 1 - r.val : ℕ) : ℝ) * δ := mul_lt_mul_of_pos_right hk_exp hδ
      _ < (4 * yehudaC0 / Real.exp 1) * Real.exp ((S - 1 - r.val : ℕ) : ℝ) * δ := by
          have hmul := mul_lt_mul_of_pos_right h4c0 hexp_pos; nlinarith
      _ = 4 * yehudaC0 * (Real.exp ((S - 1 - r.val : ℕ) : ℝ) / Real.exp 1) * δ := by ring
      _ ≤ 4 * yehudaC0 * yehudaC1 ^ (S - 1 - r.val - 1) * δ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hexp_pow (mul_nonneg (by norm_num) yehudaC0_pos.le)) hδ.le
      _ = (yehudaC1 * yehudaC1 ^ (S - 1 - r.val - 1) * δ) / yehudaC0 := by
          rw [yehudaC1]; have hc0ne : yehudaC0 ≠ 0 := yehudaC0_pos.ne'; field_simp [hc0ne]
      _ = (yehudaC1 ^ (S - 1 - r.val) * δ) / yehudaC0 := by rw [← hc1_pow]
      _ ≤ scaleNorm v P r / yehudaC0 := div_le_div_of_nonneg_right hdec yehudaC0_pos.le
      _ ≤ |scaleCenter v P r x| := hr.1
  let bad : Finset (Fin S) :=
    Finset.univ.filter fun r : Fin S ↦ ((S - 1 - r.val : ℕ) : ℝ) ≤ Real.log (3 * b)
  have hsub_bad : goodScales v P x \ largeGoodScales v P b δ x ⊆ bad := fun r hr ↦ by
    rw [Finset.mem_sdiff] at hr
    simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and]
    by_contra hgt; exact hr.2 (hR_large r hr.1 (lt_of_not_ge hgt))
  have hbad_inj : Set.InjOn (fun r : Fin S ↦ S - 1 - r.val) (bad : Set (Fin S)) := by
    intro r _ s _ hrs; ext; have := r.isLt; have := s.isLt; dsimp only at hrs; omega
  have hbad_img : bad.image (fun r : Fin S ↦ S - 1 - r.val) ⊆
      Finset.range (Nat.floor (Real.log (3 * b)) + 1) := by
    intro k hk; rcases Finset.mem_image.mp hk with ⟨r, hr, rfl⟩
    simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and] at hr
    rw [Finset.mem_range, Nat.lt_succ_iff]; exact Nat.le_floor hr
  have hbad_card : #bad ≤ Nat.floor (Real.log (3 * b)) + 1 := by
    rw [← Finset.card_image_of_injOn hbad_inj]
    exact (Finset.card_le_card hbad_img).trans (by simp)
  have hbad_real :
      (#(goodScales v P x \ largeGoodScales v P b δ x) : ℝ) ≤ Real.log (3 * b) + 1 := by
    have h1 : (#(goodScales v P x \ largeGoodScales v P b δ x) : ℝ) ≤ (#bad : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub_bad
    have h2 : (#bad : ℝ) ≤ (Nat.floor (Real.log (3 * b)) : ℝ) + 1 := by exact_mod_cast hbad_card
    have h3 : (Nat.floor (Real.log (3 * b)) : ℝ) ≤ Real.log (3 * b) :=
      Nat.floor_le (Real.log_nonneg (by linarith))
    linarith
  have hRE : largeGoodScales v P b δ x ⊆ goodScales v P x := Finset.filter_subset _ _
  have hdiff_card : #(goodScales v P x) =
      #(largeGoodScales v P b δ x) + #(goodScales v P x \ largeGoodScales v P b δ x) := by
    have := Finset.card_sdiff_of_subset hRE; have := Finset.card_le_card hRE; omega
  have hdiff_real : (#(goodScales v P x) : ℝ) = (#(largeGoodScales v P b δ x) : ℝ) +
      (#(goodScales v P x \ largeGoodScales v P b δ x) : ℝ) := by exact_mod_cast hdiff_card
  linarith

private lemma rademacher_symm_prod_measureReal {ι : Type*} [Fintype ι] {S : ℕ}
    {v : ι → ℝ} {ρ : ℝ} {P : Fin S → Finset ι} (hP : HasScalesPartition v ρ P) (a' t : ℝ) :
    (Measure.pi (fun _ : ι ↦ Measure.uniformOfFinset (Finset.univ : Finset Bool))).real
        {x : ι → Bool | |∑ r : Fin S, scaleCenter v P r x - a'| < t} =
      ((Measure.pi (fun _ : ι ↦ Measure.uniformOfFinset (Finset.univ : Finset Bool))).prod
          (Measure.pi (fun _ : Fin S ↦ Measure.uniformOfFinset (Finset.univ : Finset Bool)))).real
        {p : (ι → Bool) × (Fin S → Bool) |
          |∑ r : Fin S, (if p.2 r then (-1 : ℝ) else 1) * scaleCenter v P r p.1 - a'| < t} := by
  classical
  have : IsProbabilityMeasure (Measure.uniformOfFinset (Finset.univ : Finset Bool)) :=
    isProbabilityMeasure_uniformOfFinset_bool
  let μ : Measure (ι → Bool) :=
    Measure.pi (fun _ : ι ↦ Measure.uniformOfFinset (Finset.univ : Finset Bool))
  let A : Set ((ι → Bool) × (Fin S → Bool)) :=
    {p | |∑ r : Fin S, (if p.2 r then (-1 : ℝ) else 1) * scaleCenter v P r p.1 - a'| < t}
  have hflip_section : ∀ ε : Fin S → Bool,
      μ.real {x : ι → Bool | (x, ε) ∈ A} =
        μ.real {x : ι → Bool | |∑ r : Fin S, scaleCenter v P r x - a'| < t} := by
    intro ε
    let s : Set ι := {i : ι | ∃ r : Fin S, i ∈ P r ∧ ε r = true}
    let flip : (ι → Bool) → (ι → Bool) := fun x i ↦ if i ∈ s then !x i else x i
    have hflip_eq : ∀ (x : ι → Bool) (r : Fin S),
        scaleCenter v P r (flip x) = (if ε r then (-1 : ℝ) else 1) * scaleCenter v P r x := by
      intro x r
      by_cases hεr : ε r = true
      · have hsum : ∑ i ∈ P r, (if flip x i then v i else 0) =
            ∑ i ∈ P r, v i - ∑ i ∈ P r, (if x i then v i else 0) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          simp only [flip, show i ∈ s from ⟨r, hi, hεr⟩, ↓reduceIte]; cases x i <;> simp
        simp only [scaleCenter, hsum, hεr, ↓reduceIte]; ring
      · have hnmem : ∀ i ∈ P r, i ∉ s := fun i hi ⟨r', hir', hεr'⟩ ↦
          hεr ((hP.unique_mem hi hir') ▸ hεr')
        have hsum : ∑ i ∈ P r, (if flip x i then v i else 0) =
            ∑ i ∈ P r, (if x i then v i else 0) :=
          Finset.sum_congr rfl fun i hi ↦ by simp [flip, hnmem i hi]
        simp only [scaleCenter, hsum, Bool.eq_false_iff.mpr hεr]; simp
    have hpre : flip ⁻¹' {x : ι → Bool | |∑ r : Fin S, scaleCenter v P r x - a'| < t} =
        {x : ι → Bool | (x, ε) ∈ A} := by
      ext x; simp only [Set.mem_preimage, Set.mem_ofPred_eq, A]; simp_rw [hflip_eq x]
    have hmp : MeasurePreserving flip μ μ :=
      ⟨measurable_of_finite _, map_flipSubset_pi_uniformOfFinset_bool s⟩
    rw [← hpre, measureReal_def, ← Measure.map_apply hmp.measurable
      (Set.toFinite _).measurableSet, hmp.map_eq, ← measureReal_def]
  symm
  rw [← integral_indicator_one (measurableSet_rademacher_prod v P a' t),
    integral_prod_symm _ Integrable.of_finite]
  have hinner : (fun ε : Fin S → Bool ↦
        ∫ x : ι → Bool, A.indicator (1 : (ι → Bool) × (Fin S → Bool) → ℝ) (x, ε) ∂μ) =
      fun _ ↦ μ.real {x : ι → Bool | |∑ r : Fin S, scaleCenter v P r x - a'| < t} := by
    ext ε
    have hind : (fun x : ι → Bool ↦
        A.indicator (1 : (ι → Bool) × (Fin S → Bool) → ℝ) (x, ε)) =
        {x : ι → Bool | (x, ε) ∈ A}.indicator (1 : (ι → Bool) → ℝ) :=
      funext fun x ↦ by by_cases hx : (x, ε) ∈ A <;> simp [hx]
    rw [hind, integral_indicator_one (Set.toFinite _).measurableSet, hflip_section ε]
  change (∫ ε : Fin S → Bool,
      ∫ x : ι → Bool, A.indicator (1 : (ι → Bool) × (Fin S → Bool) → ℝ) (x, ε) ∂μ ∂_) = _
  rw [hinner, integral_const, probReal_univ, one_smul]

/-- **Yehuda–Yehudayoff exponential anti-concentration** (explicit-partition form): if
`P : Fin S → Finset ι` witnesses `HasScalesPartition v ρ P` with $C_1 \le \rho$ and $0 < S$,
then writing $\delta = \|v|_{P_{S-1}}\|_2$, for every $a \in \mathbb{R}$ and $b \ge 2$,
$$
  \mathbb{P}\!\left(\Bigl|\sum_i x_i v_i - a\Bigr| < b \delta\right)
  < 100 \exp\!\left(-\frac{S}{100} + 100 \log b\right).
$$ -/
theorem measureReal_abs_sum_sub_lt_of_hasScalesPartition {ι : Type*} [Fintype ι] {S : ℕ}
    (hS : 0 < S) {v : ι → ℝ} {ρ : ℝ} (hρ : yehudaC1 ≤ ρ) {P : Fin S → Finset ι}
    (hP : HasScalesPartition v ρ P) (a : ℝ) {b : ℝ} (hb : 2 ≤ b) :
    (Measure.pi (fun _ : ι ↦ Measure.uniformOfFinset (Finset.univ : Finset Bool))).real
        {x : ι → Bool |
          |∑ i, (if x i then v i else 0) - a| <
            b * Real.sqrt (∑ i ∈ P ⟨S - 1, Nat.sub_lt hS zero_lt_one⟩, v i ^ 2)} <
      100 * Real.exp (-(S : ℝ) / 100 + 100 * Real.log b) := by
  classical
  have hP' : HasScalesPartition v yehudaC1 P := hP.mono hρ
  have : IsProbabilityMeasure (Measure.uniformOfFinset (Finset.univ : Finset Bool)) :=
    isProbabilityMeasure_uniformOfFinset_bool
  let μ : Measure (ι → Bool) :=
    Measure.pi (fun _ : ι ↦ Measure.uniformOfFinset (Finset.univ : Finset Bool))
  let με : Measure (Fin S → Bool) :=
    Measure.pi (fun _ : Fin S ↦ Measure.uniformOfFinset (Finset.univ : Finset Bool))
  let δ : ℝ := scaleNorm v P ⟨S - 1, Nat.sub_lt hS zero_lt_one⟩
  have hδ : 0 < δ := hP'.l2Norm_pos ⟨S - 1, Nat.sub_lt hS zero_lt_one⟩
  let a' : ℝ := a - (∑ i : ι, v i) / 2
  have hevent_eq : {x : ι → Bool | |∑ i, (if x i then v i else 0) - a| < b * δ} =
      {x : ι → Bool | |∑ r : Fin S, scaleCenter v P r x - a'| < b * δ} := by
    ext x
    have hsum : ∑ i : ι, (if x i then v i else 0) - a =
        ∑ r : Fin S, scaleCenter v P r x - a' := by
      simp only [scaleCenter, a']
      rw [hP'.sum_eq_sum_parts (fun i ↦ if x i then v i else (0 : ℝ)), hP'.sum_eq_sum_parts v,
        Finset.sum_sub_distrib, ← Finset.sum_div]; ring
    simp [hsum]
  have hchernoff := manyScales_chernoff_bad_le hP'
  have hR_ratio : ∀ (x : ι → Bool) {r s : Fin S}, r ∈ goodScales v P x → s ∈ goodScales v P x →
      r < s → 4 ^ (s.val - r.val) * |scaleCenter v P s x| ≤ |scaleCenter v P r x| := by
    intro x r s hr hs hrs
    simp only [goodScales, Finset.mem_filter, Finset.mem_univ, true_and] at hr hs
    have hd : 1 ≤ s.val - r.val := Nat.sub_pos_of_lt hrs
    have hdec := hP'.l2Norm_ge_pow_mul yehudaC1_pos.le hrs.le
    have hc1_pow : yehudaC1 ^ (s.val - r.val) = yehudaC1 * yehudaC1 ^ (s.val - r.val - 1) := by
      conv_lhs => rw [show s.val - r.val = (s.val - r.val - 1) + 1 by omega, pow_succ']
    have hc4 : (4 : ℝ) ^ (s.val - r.val - 1) ≤ yehudaC1 ^ (s.val - r.val - 1) :=
      pow_le_pow_left₀ (by norm_num) four_lt_yehudaC1.le _
    calc
      4 ^ (s.val - r.val) * |scaleCenter v P s x|
        = 4 * (4 ^ (s.val - r.val - 1) * |scaleCenter v P s x|) := by
            conv_lhs => rw [show s.val - r.val =
                (s.val - r.val - 1) + 1 by omega, pow_succ', mul_assoc]
      _ ≤ 4 * (yehudaC1 ^ (s.val - r.val - 1) * (yehudaC0 * scaleNorm v P s)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hc4 hs.2 (abs_nonneg _) (pow_nonneg yehudaC1_pos.le _)) (by norm_num)
      _ = (yehudaC1 * yehudaC1 ^ (s.val - r.val - 1) * scaleNorm v P s) / yehudaC0 := by
            rw [yehudaC1]; have hc0ne : yehudaC0 ≠ 0 := yehudaC0_pos.ne'; field_simp [hc0ne]
      _ = (yehudaC1 ^ (s.val - r.val) * scaleNorm v P s) / yehudaC0 := by rw [← hc1_pow]
      _ ≤ scaleNorm v P r / yehudaC0 := div_le_div_of_nonneg_right hdec yehudaC0_pos.le
      _ ≤ |scaleCenter v P r x| := hr.1
  let A : Set ((ι → Bool) × (Fin S → Bool)) :=
    {p | |∑ r : Fin S, (if p.2 r then (-1 : ℝ) else 1) * scaleCenter v P r p.1 - a'| < b * δ}
  let BadX : Set (ι → Bool) := {x | (#(goodScales v P x) : ℝ) ≤ (S : ℝ) / (2 * yehudaC0)}
  have hBadX_meas : MeasurableSet BadX := (Set.toFinite _).measurableSet
  have hprod_le : (μ.prod με).real A ≤
      μ.real BadX + 2 * Real.exp ((-(S : ℝ) / (2 * yehudaC0) + Real.log (3 * b)) * Real.log 2) := by
    rw [← integral_indicator_one (measurableSet_rademacher_prod v P a' (b * δ)),
      integral_prod _ Integrable.of_finite]
    have hsplit_x : ∀ x : ι → Bool,
        ∫ ε : Fin S → Bool,
          A.indicator (1 : (ι → Bool) × (Fin S → Bool) → ℝ) (x, ε) ∂με ≤
            BadX.indicator (1 : (ι → Bool) → ℝ) x +
              2 * Real.exp ((-(S : ℝ) / (2 * yehudaC0) + Real.log (3 * b)) * Real.log 2) := by
      intro x
      have hind : (fun ε : Fin S → Bool ↦
          A.indicator (1 : (ι → Bool) × (Fin S → Bool) → ℝ) (x, ε)) =
          {ε : Fin S → Bool | (x, ε) ∈ A}.indicator (1 : (Fin S → Bool) → ℝ) :=
        funext fun ε ↦ by by_cases h : (x, ε) ∈ A <;> simp [h]
      rw [hind, integral_indicator_one (Set.toFinite _).measurableSet]
      by_cases hx : x ∈ BadX
      · simp only [Set.indicator_of_mem hx, Pi.one_apply]
        have h1 : με.real {ε | (x, ε) ∈ A} ≤ 1 := measureReal_le_one
        have h2 : 0 ≤ 2 * Real.exp ((-(S : ℝ) / (2 * yehudaC0) + Real.log (3 * b)) * Real.log 2) :=
          by positivity
        linarith
      · simp only [Set.indicator_of_notMem hx, zero_add]
        have hRx : (S : ℝ) / (2 * yehudaC0) - (Real.log (3 * b) + 1) ≤
            (#(largeGoodScales v P b δ x) : ℝ) := by
          have hx_gt : (S : ℝ) / (2 * yehudaC0) < (#(goodScales v P x) : ℝ) := not_le.mp hx
          linarith [manyScales_R_card_ge hS hP' hb x]
        have hcond := cond_eps_bound (fun r ↦ scaleCenter v P r x)
          (largeGoodScales v P b δ x) a' b δ (by linarith) hδ
          (fun {r s} hr hs hrs ↦ hR_ratio x (Finset.filter_subset _ _ hr)
            (Finset.filter_subset _ _ hs) hrs)
          (fun r hr ↦ (Finset.mem_filter.mp hr).2)
        have hpow_le : (2 : ℝ) ^ (-(#(largeGoodScales v P b δ x) : ℝ)) ≤
            2 * Real.exp ((-(S : ℝ) / (2 * yehudaC0) + Real.log (3 * b)) * Real.log 2) := by
          have hexp2 : (2 : ℝ) ^ (-(#(largeGoodScales v P b δ x) : ℝ)) =
              Real.exp (-(#(largeGoodScales v P b δ x) : ℝ) * Real.log 2) := by
            rw [Real.rpow_def_of_pos (by norm_num), mul_comm]
          have hadd2 : 2 * Real.exp ((-(S : ℝ) / (2 * yehudaC0) + Real.log (3 * b)) * Real.log 2) =
              Real.exp ((-(S : ℝ) / (2 * yehudaC0) + Real.log (3 * b) + 1) * Real.log 2) := by
            have hlog2_eq : Real.exp (1 * Real.log 2) = 2 := by
              rw [one_mul, Real.exp_log (by norm_num)]
            rw [show (-(S : ℝ) / (2 * yehudaC0) + Real.log (3 * b) + 1) * Real.log 2 =
                1 * Real.log 2 +
                  (-(S : ℝ) / (2 * yehudaC0) + Real.log (3 * b)) * Real.log 2 by ring,
              Real.exp_add, hlog2_eq]
          have harg_le : -(#(largeGoodScales v P b δ x) : ℝ) ≤
              -(S : ℝ) / (2 * yehudaC0) + Real.log (3 * b) + 1 := by rw [neg_div]; linarith
          rw [hexp2, hadd2]
          exact Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_right harg_le (Real.log_nonneg (by norm_num)))
        exact hcond.trans hpow_le
    calc
      ∫ x, ∫ ε, A.indicator (1 : (ι → Bool) × (Fin S → Bool) → ℝ) (x, ε) ∂με ∂μ
        ≤ ∫ x, (BadX.indicator (1 : (ι → Bool) → ℝ) x +
            2 * Real.exp ((-(S : ℝ) / (2 * yehudaC0) + Real.log (3 * b)) * Real.log 2)) ∂μ :=
          integral_mono Integrable.of_finite Integrable.of_finite hsplit_x
      _ = μ.real BadX +
            2 * Real.exp ((-(S : ℝ) / (2 * yehudaC0) + Real.log (3 * b)) * Real.log 2) := by
          rw [integral_add Integrable.of_finite (integrable_const _),
            integral_indicator_one hBadX_meas, integral_const, probReal_univ, one_smul]
  change μ.real {x : ι → Bool | |∑ i, (if x i then v i else 0) - a| < b * δ} < _
  rw [hevent_eq, rademacher_symm_prod_measureReal hP' a' (b * δ)]
  have hchernoff' : μ.real BadX ≤ Real.exp (-(S : ℝ) / (8 * yehudaC0)) := hchernoff
  exact lt_of_le_of_lt (hprod_le.trans (add_le_add hchernoff' le_rfl)) (yehuda_numeric_bound hb)

/-- **Yehuda–Yehudayoff exponential anti-concentration** (`HasManyScalesWithSmallest` form):
if $v : \iota \to \mathbb{R}$ has $S$ scales at scale ratio $\rho \ge C_1$ with smallest-scale
size $\delta$, then for every $a \in \mathbb{R}$ and $b \ge 2$,
$$
  \mathbb{P}\!\left(\Bigl|\sum_i x_i v_i - a\Bigr| < b \delta\right)
  < 100 \exp\!\left(-\frac{S}{100} + 100 \log b\right).
$$ -/
theorem measureReal_abs_sum_sub_lt_of_hasManyScalesWithSmallest {ι : Type*} [Fintype ι]
    {S : ℕ} {v : ι → ℝ} {ρ δ : ℝ} (hρ : yehudaC1 ≤ ρ)
    (hv : HasManyScalesWithSmallest v ρ S δ) (a : ℝ) {b : ℝ} (hb : 2 ≤ b) :
    (Measure.pi (fun _ : ι ↦ Measure.uniformOfFinset (Finset.univ : Finset Bool))).real
        {x : ι → Bool | |∑ i, (if x i then v i else 0) - a| < b * δ} <
      100 * Real.exp (-(S : ℝ) / 100 + 100 * Real.log b) := by
  rcases hv with ⟨_, hS, P, hP, rfl⟩
  exact measureReal_abs_sum_sub_lt_of_hasScalesPartition hS hρ hP a hb

/-- **Yehuda–Yehudayoff exponential anti-concentration** (`lem:probBound`): there exists a
universal constant $C_2 > 1$ such that whenever $v : \iota \to \mathbb{R}$ has $S$ scales at
scale ratio $\rho \ge C_1$ with smallest-scale size $\delta$, for every $a \in \mathbb{R}$ and
$b \ge 2$,
$$
  \mathbb{P}\!\left(\Bigl|\sum_i x_i v_i - a\Bigr| < b \delta\right)
  < C_2 \exp\!\left(-\frac{S}{C_2} + C_2 \log b\right).
$$ -/
theorem exists_antiConcentration_hasManyScales :
    ∃ C₂ : ℝ, 1 < C₂ ∧
      ∀ {ι : Type*} [Fintype ι] {S : ℕ} {v : ι → ℝ} {ρ δ : ℝ},
        yehudaC1 ≤ ρ → HasManyScalesWithSmallest v ρ S δ → ∀ (a : ℝ) {b : ℝ}, 2 ≤ b →
          (Measure.pi (fun _ : ι ↦ Measure.uniformOfFinset (Finset.univ : Finset Bool))).real
              {x : ι → Bool | |∑ i, (if x i then v i else 0) - a| < b * δ} <
            C₂ * Real.exp (-(S : ℝ) / C₂ + C₂ * Real.log b) :=
  ⟨100, by norm_num, fun hρ hv a _ hb ↦
    measureReal_abs_sum_sub_lt_of_hasManyScalesWithSmallest hρ hv a hb⟩

end ManyScalesAntiConcentration

/-! ### 4. Internal non-vacuity and non-degeneracy checks -/

section NonVacuity

example :
    ∃ (v : Fin 2 → ℝ) (P : Fin 2 → Finset (Fin 2)),
      Nontrivial (Fin 2) ∧ HasScalesPartition v yehudaC1 P ∧
        HasManyScalesWithSmallest v yehudaC1 2 1 ∧
        (Measure.pi (fun _ : Fin 2 ↦ Measure.uniformOfFinset (Finset.univ : Finset Bool))).real
            {x : Fin 2 → Bool | |∑ i, (if x i then v i else 0) - 50| < 2 * 1} <
          100 * Real.exp (-(2 : ℝ) / 100 + 100 * Real.log 2) := by
  let v : Fin 2 → ℝ := ![100, 1]; let P : Fin 2 → Finset (Fin 2) := ![{0}, {1}]
  have hP : HasScalesPartition v yehudaC1 P := by
    refine ⟨fun r s hrs ↦ by fin_cases r <;> fin_cases s <;> simp_all [P],
      fun i ↦ by fin_cases i <;> [exact ⟨0, by simp [P]⟩; exact ⟨1, by simp [P]⟩],
      fun r ↦ by fin_cases r <;> simp [P, v], fun s hs ↦ ?_⟩
    obtain rfl : s = 0 := by omega
    rw [show Real.sqrt (∑ i ∈ P ⟨0, by omega⟩, v i ^ 2) = 100 by simp [P, v],
      show Real.sqrt (∑ i ∈ P ⟨1, hs⟩, v i ^ 2) = 1 by simp [P, v], mul_one, yehudaC1, yehudaC0]
    norm_num
  have hms : HasManyScalesWithSmallest v yehudaC1 2 1 :=
    ⟨one_pos, by norm_num, P, hP, by simp [P, v]⟩
  exact ⟨v, P, inferInstance, hP, hms,
    measureReal_abs_sum_sub_lt_of_hasManyScalesWithSmallest le_rfl hms 50 le_rfl⟩

example : ¬ HasManyScales (fun _ : Fin 2 ↦ (0 : ℝ)) yehudaC1 1 := by
  rintro ⟨P, hP⟩; have hpos := hP.sq_sum_pos 0; simp at hpos

example : ¬ HasManyScalesWithSmallest ![1, 1] yehudaC1 2 1 := by
  rintro ⟨_, _, P, hP, hδ⟩
  have hsum_le : ∑ i ∈ P ⟨0, by norm_num⟩, (![1, 1] : Fin 2 → ℝ) i ^ 2 ≤ 2 := by
    have hv1 : ∀ i : Fin 2, (![1, 1] : Fin 2 → ℝ) i ^ 2 = 1 := fun i ↦ by fin_cases i <;> simp
    simpa [hv1] using Finset.sum_le_univ_sum_of_nonneg (f := fun _ : Fin 2 ↦ (1 : ℝ))
      (s := P ⟨0, by norm_num⟩) (fun _ ↦ zero_le_one)
  have h0 := (Real.sqrt_le_sqrt hsum_le).trans (by norm_num : Real.sqrt 2 ≤ 2)
  have hs := hP.scale_le (s := 0) (by norm_num)
  rw [show (⟨0 + 1, by norm_num⟩ : Fin 2) = ⟨2 - 1, by norm_num⟩ from rfl, ← hδ, mul_one,
    yehudaC1, yehudaC0] at hs; linarith

end NonVacuity

end PaperLib.ProbabilityTheory
