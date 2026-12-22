/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Order.PiLex
public import Mathlib.Topology.Instances.Real.Lemmas
public import PaperLib.Optimization.Multiobjective.Basic

import Mathlib.Algebra.Order.Group.PiLex
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Lexicographic Cones, Induced Lexicographic Orders, and Cone-Ordered Biobjective Efficiency

This module develops the real lexicographic cone `K_lex^m` on `Fin m → ℝ`, its induced
lexicographic order via `Pi.Lex`, lexicographic cylinder decompositions, and cone-ordered
biobjective `(ℝ_+, K_lex^m)` Pareto efficiency with strict lexicographic `ε`-constraint
tie-breaking and iterative Pareto enumeration. The main components are:

- **Lexicographic cone and `Pi.Lex` bridges**: `Multiobjective.lexCone`, coordinate
  characterizations `Multiobjective.toLex_lt_iff` and `Multiobjective.toLex_le_iff`, and exact
  equivalences `Multiobjective.sub_mem_lexCone_iff` and
  `Multiobjective.intCast_sub_mem_lexCone_iff`.
- **Geometric and topological properties**: closure under addition and nonnegative scaling,
  convexity, pointedness, totality, failure of openness (`1 ≤ m`) and closedness (`2 ≤ m`), and
  sharpness at `m = 0, 1`.
- **Cylinder decomposition**: `Multiobjective.lexCylinderEq` and `Multiobjective.lexCylinderLt`,
  pairwise disjointness, strict and weak level-set decompositions, cross-index dominance, and
  integer box-constraint reformulation.
- **Biobjective `(ℝ_+, K_lex^m)` efficiency and strict `ε`-constraint method**:
  `Multiobjective.IsBiobjEfficient`, `Multiobjective.IsBiobjWeaklyEfficient`, cone-order
  characterizations, `Multiobjective.strictSecondConstraintSet`, tie-breaking efficiency,
  smallest-index cylinder slice tie-breaking, and iterative frontier step dominance.
- **Separation counterexamples on `Fin 2 → ℝ`**: coordinatewise-vs-lexicographic efficiency
  separation and strict `ε`-constraint tie-breaking sharpness.

## Main definitions

* `Multiobjective.lexCone`: the lexicographic cone `K_lex^m` in `Fin m → ℝ`.
* `Multiobjective.lexCylinderEq`: the equality cylinder `{x | x = μ}` in `ι → α`.
* `Multiobjective.lexCylinderLt`: the `k`-th strict lexicographic cylinder
  `{x | (∀ i < k, x i = μ i) ∧ x k < μ k}`.
* `Multiobjective.IsBiobjEfficient`: biobjective Pareto efficiency on `S` for `(g, η)`.
* `Multiobjective.IsBiobjWeaklyEfficient`: weak biobjective Pareto efficiency on `S` for `(g, η)`.
* `Multiobjective.strictSecondConstraintSet`: strict secondary-constraint feasible set
  `{u ∈ S | η u < μ}`.

## Main results

* `Multiobjective.toLex_lt_iff`, `Multiobjective.toLex_le_iff`,
  `Multiobjective.sub_mem_lexCone_iff`, `Multiobjective.intCast_sub_mem_lexCone_iff`:
  coordinatewise characterizations and cone-order equivalences on `Fin m → ℝ` and `Fin m → ℤ`.
* `Multiobjective.add_mem_lexCone`, `Multiobjective.smul_mem_lexCone`,
  `Multiobjective.convex_lexCone`, `Multiobjective.pointed_lexCone`,
  `Multiobjective.total_lexCone`: convex, pointed, and total cone properties of `lexCone m`.
* `Multiobjective.not_isOpen_lexCone`, `Multiobjective.not_isClosed_lexCone`,
  `Multiobjective.isOpen_lexCone_zero`, `Multiobjective.isClosed_lexCone_zero`,
  `Multiobjective.isClosed_lexCone_one`: exact dimension thresholds for openness and closedness.
* `Multiobjective.pairwise_disjoint_lexCylinderLt`,
  `Multiobjective.disjoint_lexCylinderEq_lexCylinderLt`,
  `Multiobjective.setOf_toLex_lt_eq_iUnion_lexCylinderLt`,
  `Multiobjective.setOf_toLex_le_eq_lexCylinderEq_union_iUnion`,
  `Multiobjective.toLex_lt_of_lexCylinderLt`, `Multiobjective.mem_lexCylinderLt_int_iff`:
  disjoint cylinder partitions of lexicographic sublevel sets and cross-cylinder dominance.
* `Multiobjective.isBiobjEfficient_toLex_real_iff_lexCone`,
  `Multiobjective.isBiobjEfficient_toLex_int_iff_lexCone`,
  `Multiobjective.isBiobjWeaklyEfficient_of_isMinOn_strictSecondConstraintSet`,
  `Multiobjective.isBiobjEfficient_of_isMinOn_strictSecondConstraintSet`,
  `Multiobjective.isBiobjEfficient_of_isMinOn_lexCylinder_slices`,
  `Multiobjective.isBiobjEfficient_of_isMinOn_and_minOn_second`,
  `Multiobjective.iterative_strictSecondConstraintSet_step`,
  `Multiobjective.isMinOn_Iic_of_isBiobjEfficient`: `(ℝ_+, K_lex^m)` cone-efficiency
  characterizations, strict `ε`-constraint tie-breaking, and iterative frontier progression.

## References

* P. L. Yu, *Cone convexity, cone extreme points, and nondominated solutions in decision problems
  with multiobjectives*, J. Optim. Theory Appl. (1974), `doi:10.1007/bf00932614`.
* H. P. Benson, *An improved definition of proper efficiency for vector maximization with respect to
  cones*, J. Math. Anal. Appl. (1979), `doi:10.1016/0022-247x(79)90226-9`.
* D. T. Luc, *Theory of Vector Optimization*, Springer, 1989,
  `doi:10.1007/978-3-642-50280-4`.
* J. Jahn, *Vector Optimization*, Springer, 2004, `doi:10.1007/978-3-540-24828-6`.
* Ellen H. Fukuda, Satoru Iwata, Itsuki Nakagawa, *Biobjective optimization with M-convex
  functions*, arXiv:2507.23423 (2025) (source licensed under CC BY 4.0).

## Tags

multiobjective optimization, lexicographic cone, lexicographic order, epsilon-constraint method,
Pareto efficiency
-/

public section

namespace Multiobjective

open Filter Topology
open scoped Pointwise

/-! ### Lexicographic cone and induced lexicographic orders -/

section LexConeDefs

/-- The lexicographic cone `K_lex^m` in `Fin m → ℝ`. -/
@[expose] def lexCone (m : ℕ) : Set (Fin m → ℝ) :=
  {0} ∪ {z | ∃ k : Fin m, 0 < z k ∧ ∀ i : Fin m, i < k → z i = 0}

/-- Definitional equality for `Multiobjective.lexCone`. -/
theorem lexCone_def (m : ℕ) :
    lexCone m = {0} ∪ {z | ∃ k : Fin m, 0 < z k ∧ ∀ i : Fin m, i < k → z i = 0} := rfl

/-- Membership characterization for `Multiobjective.lexCone`. -/
theorem mem_lexCone_iff {m : ℕ} {z : Fin m → ℝ} :
    z ∈ lexCone m ↔ z = 0 ∨ ∃ k : Fin m, 0 < z k ∧ ∀ i : Fin m, i < k → z i = 0 := by
  simp only [lexCone_def, Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq]

/-- The zero vector belongs to `lexCone m`. -/
theorem zero_mem_lexCone (m : ℕ) : (0 : Fin m → ℝ) ∈ lexCone m :=
  mem_lexCone_iff.mpr (Or.inl rfl)

/-- A vector vanishing before `k` and strictly positive at `k` belongs to `lexCone m`. -/
theorem mem_lexCone_of_pos_at {m : ℕ} {z : Fin m → ℝ} (k : Fin m) (hk : 0 < z k)
    (hzero : ∀ i : Fin m, i < k → z i = 0) : z ∈ lexCone m :=
  mem_lexCone_iff.mpr (Or.inr ⟨k, hk, hzero⟩)

/-- Whenever `0 < m`, any `z : Fin m → ℝ` with `0 < z ⟨0, hm⟩` belongs to `lexCone m`. -/
theorem mem_lexCone_of_first_pos {m : ℕ} {z : Fin m → ℝ} (hm : 0 < m) (hz : 0 < z ⟨0, hm⟩) :
    z ∈ lexCone m :=
  mem_lexCone_of_pos_at ⟨0, hm⟩ hz fun _ hi ↦ (Nat.not_lt_zero _ hi).elim

/-- In dimension `m = 0`, `lexCone 0 = {0}`. -/
theorem lexCone_zero : lexCone 0 = {0} := by
  ext z
  simp only [mem_lexCone_iff, Set.mem_singleton_iff, or_iff_left_iff_imp]
  rintro ⟨k, -⟩
  exact k.elim0

/-- In dimension `m = 1`, `lexCone 1` coincides with `{z | 0 ≤ z 0}`. -/
theorem mem_lexCone_fin_one_iff {z : Fin 1 → ℝ} : z ∈ lexCone 1 ↔ 0 ≤ z 0 := by
  rw [mem_lexCone_iff]
  refine ⟨?_, fun hz ↦ (eq_or_lt_of_le hz).elim
    (fun hz0 ↦ Or.inl (funext fun i ↦ by fin_cases i; exact hz0.symm))
    (fun hzpos ↦ Or.inr ⟨0, hzpos, fun _ hi ↦ (Nat.not_lt_zero _ hi).elim⟩)⟩
  rintro (rfl | ⟨k, hk, -⟩)
  · simp
  · fin_cases k
    exact hk.le

/-- In dimension `m = 2`, `z ∈ lexCone 2` holds iff `0 < z 0` or `z 0 = 0 ∧ 0 ≤ z 1`. -/
theorem mem_lexCone_fin_two_iff {z : Fin 2 → ℝ} :
    z ∈ lexCone 2 ↔ 0 < z 0 ∨ (z 0 = 0 ∧ 0 ≤ z 1) := by
  rw [mem_lexCone_iff]
  constructor
  · rintro (rfl | ⟨k, hk, hzero⟩)
    · right; simp
    · fin_cases k
      · exact Or.inl hk
      · exact Or.inr ⟨hzero 0 (by decide), hk.le⟩
  · rintro (h0 | ⟨h0, h1⟩)
    · exact Or.inr ⟨0, h0, fun _ hi ↦ (Nat.not_lt_zero _ hi).elim⟩
    · rcases eq_or_lt_of_le h1 with h1eq | h1pos
      · exact Or.inl (funext fun i ↦ by fin_cases i <;> [exact h0; exact h1eq.symm])
      · exact Or.inr ⟨1, h1pos, fun i hi ↦ by
          fin_cases i <;> [exact h0; exact (lt_irrefl (1 : Fin 2) hi).elim]⟩

end LexConeDefs

section PiLexOrder

/-- Coordinatewise characterization of strict lexicographic comparison `toLex x < toLex y`. -/
theorem toLex_lt_iff {ι α : Type*} [LT ι] [LT α] {x y : ι → α} :
    toLex x < toLex y ↔ ∃ k : ι, x k < y k ∧ ∀ i < k, x i = y i :=
  ⟨fun ⟨k, hzero, hlt⟩ ↦ ⟨k, hlt, hzero⟩, fun ⟨k, hlt, hzero⟩ ↦ ⟨k, hzero, hlt⟩⟩

/-- Coordinatewise characterization of non-strict lexicographic comparison `toLex x ≤ toLex y`. -/
theorem toLex_le_iff {ι α : Type*} [LinearOrder ι] [PartialOrder α] {x y : ι → α} :
    toLex x ≤ toLex y ↔ x = y ∨ ∃ k : ι, x k < y k ∧ ∀ i < k, x i = y i :=
  le_iff_eq_or_lt.trans (or_congr toLex_inj toLex_lt_iff)

/-- Equivalence between `z ∈ lexCone m` and nonnegativity `toLex 0 ≤ toLex z`. -/
theorem mem_lexCone_iff_zero_le_toLex {m : ℕ} {z : Fin m → ℝ} :
    z ∈ lexCone m ↔ toLex (0 : Fin m → ℝ) ≤ toLex z := by
  rw [mem_lexCone_iff, toLex_le_iff]
  simp only [Pi.zero_apply]
  exact or_congr eq_comm (exists_congr fun _ ↦ and_congr Iff.rfl (forall₂_congr fun _ _ ↦ eq_comm))

/-- Exact cone-order equivalence on `Fin m → ℝ`: `y - x ∈ lexCone m ↔ toLex x ≤ toLex y`. -/
theorem sub_mem_lexCone_iff {m : ℕ} {x y : Fin m → ℝ} :
    y - x ∈ lexCone m ↔ toLex x ≤ toLex y := by
  rw [mem_lexCone_iff, toLex_le_iff]
  simp only [sub_eq_zero, Pi.sub_apply, sub_pos, eq_comm (a := y)]
  exact or_congr Iff.rfl (exists_congr fun _ ↦ and_congr Iff.rfl (forall₂_congr fun _ _ ↦ eq_comm))

/-- Exact strict cone-order equivalence on `Fin m → ℝ`. -/
theorem sub_mem_lexCone_ne_iff {m : ℕ} {x y : Fin m → ℝ} :
    y - x ∈ lexCone m ∧ y ≠ x ↔ toLex x < toLex y := by
  rw [sub_mem_lexCone_iff]
  exact ⟨fun ⟨h, hne⟩ ↦ lt_of_le_of_ne h (fun heq ↦ hne (toLex_inj.mp heq).symm),
    fun h ↦ ⟨h.le, fun heq ↦ h.ne (congrArg toLex heq.symm)⟩⟩

/-- Exact cone-order equivalence for integer vectors `x, y : Fin m → ℤ`. -/
theorem intCast_sub_mem_lexCone_iff {m : ℕ} {x y : Fin m → ℤ} :
    (fun i ↦ (y i : ℝ) - (x i : ℝ)) ∈ lexCone m ↔ toLex x ≤ toLex y := by
  rw [mem_lexCone_iff, toLex_le_iff]
  simp only [funext_iff, Pi.zero_apply, sub_eq_zero, Int.cast_inj, sub_pos, Int.cast_lt]
  exact or_congr (forall_congr' fun _ ↦ eq_comm)
    (exists_congr fun _ ↦ and_congr Iff.rfl (forall₂_congr fun _ _ ↦ eq_comm))

/-- Exact strict cone-order equivalence for integer vectors `x, y : Fin m → ℤ`. -/
theorem intCast_sub_mem_lexCone_ne_iff {m : ℕ} {x y : Fin m → ℤ} :
    (fun i ↦ (y i : ℝ) - (x i : ℝ)) ∈ lexCone m ∧ y ≠ x ↔ toLex x < toLex y := by
  rw [intCast_sub_mem_lexCone_iff]
  exact ⟨fun ⟨h, hne⟩ ↦ lt_of_le_of_ne h (fun heq ↦ hne (toLex_inj.mp heq).symm),
    fun h ↦ ⟨h.le, fun heq ↦ h.ne (congrArg toLex heq.symm)⟩⟩

end PiLexOrder

/-! ### Geometric and topological properties of `lexCone` -/

section ConeProperties

/-- `lexCone m` is closed under vector addition. -/
theorem add_mem_lexCone {m : ℕ} {z₁ z₂ : Fin m → ℝ}
    (h₁ : z₁ ∈ lexCone m) (h₂ : z₂ ∈ lexCone m) : z₁ + z₂ ∈ lexCone m := by
  rw [mem_lexCone_iff_zero_le_toLex] at h₁ h₂ ⊢
  rw [toLex_add]
  exact add_nonneg h₁ h₂

/-- `lexCone m` is closed under multiplication by nonnegative real scalars. -/
theorem smul_mem_lexCone {m : ℕ} {c : ℝ} {z : Fin m → ℝ} (hc : 0 ≤ c) (hz : z ∈ lexCone m) :
    c • z ∈ lexCone m := by
  rcases eq_or_lt_of_le hc with rfl | hcpos
  · simpa only [zero_smul] using zero_mem_lexCone m
  · rcases mem_lexCone_iff.mp hz with rfl | ⟨k, hk, hzero⟩
    · simpa only [smul_zero] using zero_mem_lexCone m
    · exact mem_lexCone_of_pos_at k (mul_pos hcpos hk) fun i hi ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, hzero i hi, mul_zero]

/-- `lexCone m` is a convex subset of `Fin m → ℝ`. -/
theorem convex_lexCone (m : ℕ) : Convex ℝ (lexCone m) :=
  fun _ hz₁ _ hz₂ _ _ ha hb _ ↦ add_mem_lexCone (smul_mem_lexCone ha hz₁) (smul_mem_lexCone hb hz₂)

/-- Pointedness elementwise: `z ∈ lexCone m → -z ∈ lexCone m → z = 0`. -/
theorem eq_zero_of_mem_lexCone_of_neg_mem {m : ℕ} {z : Fin m → ℝ}
    (hz : z ∈ lexCone m) (hnz : -z ∈ lexCone m) : z = 0 := by
  rw [mem_lexCone_iff_zero_le_toLex] at hz hnz
  rw [toLex_neg] at hnz
  exact toLex_inj.mp (le_antisymm (neg_nonneg.mp hnz) hz)

/-- Pointedness (salience) of `lexCone m`: `lexCone m ∩ (-lexCone m) = {0}`. -/
theorem pointed_lexCone (m : ℕ) : lexCone m ∩ (-lexCone m) = {0} := by
  ext z
  simp only [Set.mem_inter_iff, Set.mem_neg, Set.mem_singleton_iff]
  exact ⟨fun ⟨hz, hnz⟩ ↦ eq_zero_of_mem_lexCone_of_neg_mem hz hnz,
    fun h ↦ h ▸ ⟨zero_mem_lexCone m, by simpa only [neg_zero] using zero_mem_lexCone m⟩⟩

/-- Totality of the order induced by `lexCone m`: `z ∈ lexCone m ∨ -z ∈ lexCone m`. -/
theorem total_lexCone (m : ℕ) (z : Fin m → ℝ) : z ∈ lexCone m ∨ -z ∈ lexCone m := by
  rcases le_total (toLex (0 : Fin m → ℝ)) (toLex z) with hz | hz
  · exact Or.inl (mem_lexCone_iff_zero_le_toLex.mpr hz)
  · exact Or.inr (mem_lexCone_iff_zero_le_toLex.mpr (by rw [toLex_neg]; exact neg_nonneg.mpr hz))

/-- For `1 ≤ m`, `lexCone m` is not open in `Fin m → ℝ`. -/
theorem not_isOpen_lexCone {m : ℕ} (hm : 1 ≤ m) : ¬ IsOpen (lexCone m) := by
  intro hopen
  let f : ℝ → Fin m → ℝ := fun t i ↦ if i = ⟨0, hm⟩ then t else 0
  have hcont : Continuous f := continuous_pi fun i ↦ by
    by_cases hi : i = ⟨0, hm⟩ <;> simp only [f, hi, ↓reduceIte]
    · exact continuous_id
    · exact continuous_const
  have hf0 : (0 : ℝ) ∈ f ⁻¹' lexCone m := by
    have hfz : f 0 = 0 := funext fun i ↦ by simp [f]
    simpa only [Set.mem_preimage, hfz] using zero_mem_lexCone m
  obtain ⟨ε, hεpos, hεsub⟩ := (nhds_basis_Ioo_pos (0 : ℝ)).mem_iff.mp
    ((hopen.preimage hcont).mem_nhds hf0)
  have hmem : (-ε / 2) ∈ f ⁻¹' lexCone m := hεsub ⟨by linarith, by linarith⟩
  rw [Set.mem_preimage, mem_lexCone_iff] at hmem
  rcases hmem with hzero | ⟨k, hk, hzeros⟩
  · have h0 := congrFun hzero ⟨0, hm⟩
    simp only [f, ↓reduceIte, Pi.zero_apply] at h0
    linarith
  · by_cases hk0 : k = ⟨0, hm⟩
    · subst hk0
      simp only [f, ↓reduceIte] at hk
      linarith
    · have h0 := hzeros ⟨0, hm⟩ (Fin.mk_lt_mk.mpr (Nat.pos_of_ne_zero fun h ↦ hk0 (Fin.ext h)))
      simp only [f, ↓reduceIte] at h0
      linarith

/-- For `2 ≤ m`, `lexCone m` is not closed in `Fin m → ℝ`. -/
theorem not_isClosed_lexCone {m : ℕ} (hm : 2 ≤ m) : ¬ IsClosed (lexCone m) := by
  intro hclosed
  let i₀ : Fin m := ⟨0, by omega⟩
  let i₁ : Fin m := ⟨1, hm⟩
  have hi₀i₁ : i₀ < i₁ := Fin.mk_lt_mk.mpr (by decide)
  let u : ℕ → Fin m → ℝ := fun n i ↦
    if i = i₀ then 1 / ((n : ℝ) + 1) else if i = i₁ then -1 else 0
  let v : Fin m → ℝ := fun i ↦ if i = i₁ then -1 else 0
  have hu_mem : ∀ n : ℕ, u n ∈ lexCone m := fun n ↦
    mem_lexCone_of_first_pos (Nat.lt_of_lt_of_le (by decide) hm)
      (by simp only [u, i₀, ↓reduceIte]; positivity)
  have hu_lim : Tendsto u atTop (𝓝 v) := by
    rw [tendsto_pi_nhds]
    intro i
    by_cases hi0 : i = i₀
    · subst hi0
      simpa only [u, v, ↓reduceIte, hi₀i₁.ne] using tendsto_one_div_add_atTop_nhds_zero_nat
    · simp only [u, v, hi0, ↓reduceIte]
      exact tendsto_const_nhds
  have hv_mem := hclosed.mem_of_tendsto hu_lim (Eventually.of_forall hu_mem)
  rw [mem_lexCone_iff] at hv_mem
  rcases hv_mem with hzero | ⟨k, hk, hzeros⟩
  · have h1 := congrFun hzero i₁
    simp only [v, ↓reduceIte, Pi.zero_apply] at h1
    linarith
  · rcases lt_trichotomy k i₁ with hklt | rfl | hgt
    · simp only [v, hklt.ne, ↓reduceIte] at hk
      exact lt_irrefl 0 hk
    · simp only [v, ↓reduceIte] at hk
      linarith
    · have h1 := hzeros i₁ hgt
      simp only [v, ↓reduceIte] at h1
      linarith

/-- Sharpness of `not_isOpen_lexCone` at `m = 0`: `lexCone 0` is open. -/
theorem isOpen_lexCone_zero : IsOpen (lexCone 0) := by
  have huniv : lexCone 0 = Set.univ := by
    ext z
    simp only [lexCone_zero, Set.mem_singleton_iff, Set.mem_univ, iff_true]
    exact Subsingleton.elim z 0
  exact huniv ▸ isOpen_univ

/-- Sharpness of `not_isClosed_lexCone` at `m = 0`: `lexCone 0` is closed. -/
theorem isClosed_lexCone_zero : IsClosed (lexCone 0) := lexCone_zero ▸ isClosed_singleton

/-- Sharpness of `not_isClosed_lexCone` at `m = 1`: `lexCone 1` is closed. -/
theorem isClosed_lexCone_one : IsClosed (lexCone 1) := by
  have heq : lexCone 1 = (fun z : Fin 1 → ℝ ↦ z 0) ⁻¹' Set.Ici 0 := by
    ext z
    simp only [mem_lexCone_fin_one_iff, Set.mem_preimage, Set.mem_Ici]
  exact heq ▸ isClosed_Ici.preimage (continuous_apply 0)

end ConeProperties

/-! ### Lexicographic cylinder decomposition -/

section CylinderDecomposition

/-- The equality cylinder `{x | x = μ}` (`\mathcal{L}_0`). -/
@[expose] def lexCylinderEq {ι α : Type*} (μ : ι → α) : Set (ι → α) := {x | x = μ}

/-- Definitional equality for `Multiobjective.lexCylinderEq`. -/
theorem lexCylinderEq_def {ι α : Type*} (μ : ι → α) : lexCylinderEq μ = {x | x = μ} := rfl

/-- Membership characterization for `Multiobjective.lexCylinderEq`. -/
@[simp, grind =]
theorem mem_lexCylinderEq_iff {ι α : Type*} {μ x : ι → α} : x ∈ lexCylinderEq μ ↔ x = μ := Iff.rfl

/-- The `k`-th strict lexicographic cylinder `\mathcal{L}_k`. -/
@[expose] def lexCylinderLt {ι α : Type*} [LT ι] [LT α] (μ : ι → α) (k : ι) : Set (ι → α) :=
  {x | (∀ i : ι, i < k → x i = μ i) ∧ x k < μ k}

/-- Definitional equality for `Multiobjective.lexCylinderLt`. -/
theorem lexCylinderLt_def {ι α : Type*} [LT ι] [LT α] (μ : ι → α) (k : ι) :
    lexCylinderLt μ k = {x | (∀ i : ι, i < k → x i = μ i) ∧ x k < μ k} := rfl

/-- Membership characterization for `Multiobjective.lexCylinderLt`. -/
theorem mem_lexCylinderLt_iff {ι α : Type*} [LT ι] [LT α] {μ x : ι → α} {k : ι} :
    x ∈ lexCylinderLt μ k ↔ (∀ i : ι, i < k → x i = μ i) ∧ x k < μ k := Iff.rfl

/-- Distinct cylinders `lexCylinderLt μ k₁` and `lexCylinderLt μ k₂` are disjoint. -/
theorem pairwise_disjoint_lexCylinderLt {ι α : Type*} [LinearOrder ι] [Preorder α] (μ : ι → α) :
    Pairwise (Function.onFun Disjoint (lexCylinderLt μ)) := by
  intro k₁ k₂ hne
  rw [Function.onFun, Set.disjoint_left]
  intro x hx₁ hx₂
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · exact lt_irrefl (μ k₁) ((hx₂.1 k₁ hlt) ▸ hx₁.2)
  · exact hne rfl
  · exact lt_irrefl (μ k₂) ((hx₁.1 k₂ hgt) ▸ hx₂.2)

/-- `lexCylinderEq μ` is disjoint from every `lexCylinderLt μ k`. -/
theorem disjoint_lexCylinderEq_lexCylinderLt {ι α : Type*} [LT ι] [Preorder α]
    (μ : ι → α) (k : ι) : Disjoint (lexCylinderEq μ) (lexCylinderLt μ k) := by
  rw [Set.disjoint_left]
  intro x hxeq hxlt
  rw [mem_lexCylinderEq_iff] at hxeq
  subst hxeq
  exact lt_irrefl _ hxlt.2

/-- Strict lexicographic level-set decomposition
`{x | toLex x < toLex μ} = ⋃ k, lexCylinderLt μ k`. -/
theorem setOf_toLex_lt_eq_iUnion_lexCylinderLt {ι α : Type*} [LT ι] [LT α] (μ : ι → α) :
    {x : ι → α | toLex x < toLex μ} = ⋃ k : ι, lexCylinderLt μ k := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, mem_lexCylinderLt_iff, toLex_lt_iff]
  exact ⟨fun ⟨k, hk, hzero⟩ ↦ ⟨k, hzero, hk⟩, fun ⟨k, hzero, hk⟩ ↦ ⟨k, hk, hzero⟩⟩

/-- Weak lexicographic sublevel decomposition. -/
theorem setOf_toLex_le_eq_lexCylinderEq_union_iUnion {ι α : Type*} [LinearOrder ι] [PartialOrder α]
    (μ : ι → α) :
    {x : ι → α | toLex x ≤ toLex μ} = lexCylinderEq μ ∪ ⋃ k : ι, lexCylinderLt μ k := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_union, mem_lexCylinderEq_iff, Set.mem_iUnion,
    mem_lexCylinderLt_iff, toLex_le_iff]
  exact or_congr Iff.rfl ⟨fun ⟨k, hk, hzero⟩ ↦ ⟨k, hzero, hk⟩, fun ⟨k, hzero, hk⟩ ↦ ⟨k, hk, hzero⟩⟩

/-- Cross-index strict dominance: `k₁ < k₂` with `xᵢ ∈ lexCylinderLt μ kᵢ` implies
`toLex x₁ < toLex x₂`. -/
theorem toLex_lt_of_lexCylinderLt {ι α : Type*} [Preorder ι] [LT α] {μ : ι → α}
    {k₁ k₂ : ι} (hk : k₁ < k₂) {x₁ x₂ : ι → α}
    (hx₁ : x₁ ∈ lexCylinderLt μ k₁) (hx₂ : x₂ ∈ lexCylinderLt μ k₂) :
    toLex x₁ < toLex x₂ :=
  toLex_lt_iff.mpr ⟨k₁, (hx₂.1 k₁ hk) ▸ hx₁.2,
    fun i hi ↦ (hx₁.1 i hi).trans (hx₂.1 i (hi.trans hk)).symm⟩

/-- Order monotonicity of cylinder indices: `toLex x₁ ≤ toLex x₂` implies `k₁ ≤ k₂`. -/
theorem index_le_of_lexCylinderLt_of_toLex_le {ι α : Type*} [LinearOrder ι] [PartialOrder α]
    {μ : ι → α} {k₁ k₂ : ι} {x₁ x₂ : ι → α}
    (hx₁ : x₁ ∈ lexCylinderLt μ k₁) (hx₂ : x₂ ∈ lexCylinderLt μ k₂)
    (hle : toLex x₁ ≤ toLex x₂) : k₁ ≤ k₂ := by
  by_contra hlt
  exact not_le_of_gt (toLex_lt_of_lexCylinderLt (lt_of_not_ge hlt) hx₂ hx₁) hle

/-- Integer box-constraint characterization of `lexCylinderLt μ k` on `Fin m → ℤ`. -/
theorem mem_lexCylinderLt_int_iff {m : ℕ} {μ x : Fin m → ℤ} {k : Fin m} :
    x ∈ lexCylinderLt μ k ↔ (∀ i : Fin m, i < k → x i = μ i) ∧ x k ≤ μ k - 1 := by
  simp only [mem_lexCylinderLt_iff]
  exact and_congr_right fun _ ↦ ⟨Int.le_sub_one_of_lt, Int.lt_of_le_sub_one⟩

end CylinderDecomposition

/-! ### Biobjective `(ℝ_+, K_lex^m)` efficiency and strict lexicographic `ε`-constraint method -/

section BiobjectiveEfficiency

section LE

variable {U α β : Type*} [LE α] [LE β]

/-- Biobjective efficiency of `uStar` on `S` for `(g, η)`. -/
@[expose] def IsBiobjEfficient (S : Set U) (g : U → α) (η : U → β) (uStar : U) : Prop :=
  uStar ∈ S ∧ ∀ u ∈ S, g u ≤ g uStar → η u ≤ η uStar → g u = g uStar ∧ η u = η uStar

/-- Definitional equality for `Multiobjective.IsBiobjEfficient`. -/
theorem isBiobjEfficient_def (S : Set U) (g : U → α) (η : U → β) (uStar : U) :
    IsBiobjEfficient S g η uStar =
      (uStar ∈ S ∧ ∀ u ∈ S, g u ≤ g uStar → η u ≤ η uStar → g u = g uStar ∧ η u = η uStar) := rfl

/-- Logical characterization of `Multiobjective.IsBiobjEfficient`. -/
theorem isBiobjEfficient_iff {S : Set U} {g : U → α} {η : U → β} {uStar : U} :
    IsBiobjEfficient S g η uStar ↔
      uStar ∈ S ∧ ∀ u ∈ S, g u ≤ g uStar → η u ≤ η uStar → g u = g uStar ∧ η u = η uStar :=
  Iff.rfl

/-- Feasibility projection for `IsBiobjEfficient`. -/
theorem IsBiobjEfficient.mem {S : Set U} {g : U → α} {η : U → β} {uStar : U}
    (h : IsBiobjEfficient S g η uStar) : uStar ∈ S := h.1

/-- Restriction of `IsBiobjEfficient` to a subset `S ⊆ T` containing `uStar`. -/
theorem IsBiobjEfficient.of_subset {S T : Set U} {g : U → α} {η : U → β} {uStar : U}
    (hT : IsBiobjEfficient T g η uStar) (hST : S ⊆ T) (huStar : uStar ∈ S) :
    IsBiobjEfficient S g η uStar := ⟨huStar, fun u hu ↦ hT.2 u (hST hu)⟩

/-- Every point `uStar` is biobjectively efficient on `{uStar}`. -/
theorem isBiobjEfficient_singleton (g : U → α) (η : U → β) (uStar : U) :
    IsBiobjEfficient {uStar} g η uStar :=
  ⟨rfl, fun _ hu _ _ ↦ hu ▸ ⟨rfl, rfl⟩⟩

end LE

section LT

variable {U α β : Type*} [LT α] [LT β]

/-- Weak biobjective efficiency of `uStar` on `S` for `(g, η)`. -/
@[expose] def IsBiobjWeaklyEfficient (S : Set U) (g : U → α) (η : U → β) (uStar : U) : Prop :=
  uStar ∈ S ∧ ∀ u ∈ S, ¬ (g u < g uStar ∧ η u < η uStar)

/-- Definitional equality for `Multiobjective.IsBiobjWeaklyEfficient`. -/
theorem isBiobjWeaklyEfficient_def (S : Set U) (g : U → α) (η : U → β) (uStar : U) :
    IsBiobjWeaklyEfficient S g η uStar =
      (uStar ∈ S ∧ ∀ u ∈ S, ¬ (g u < g uStar ∧ η u < η uStar)) := rfl

/-- Logical characterization of `Multiobjective.IsBiobjWeaklyEfficient`. -/
theorem isBiobjWeaklyEfficient_iff {S : Set U} {g : U → α} {η : U → β} {uStar : U} :
    IsBiobjWeaklyEfficient S g η uStar ↔
      uStar ∈ S ∧ ∀ u ∈ S, ¬ (g u < g uStar ∧ η u < η uStar) := Iff.rfl

/-- Feasibility projection for `IsBiobjWeaklyEfficient`. -/
theorem IsBiobjWeaklyEfficient.mem {S : Set U} {g : U → α} {η : U → β} {uStar : U}
    (h : IsBiobjWeaklyEfficient S g η uStar) : uStar ∈ S := h.1

/-- Restriction of `IsBiobjWeaklyEfficient` to a subset `S ⊆ T` containing `uStar`. -/
theorem IsBiobjWeaklyEfficient.of_subset {S T : Set U} {g : U → α} {η : U → β} {uStar : U}
    (hT : IsBiobjWeaklyEfficient T g η uStar) (hST : S ⊆ T) (huStar : uStar ∈ S) :
    IsBiobjWeaklyEfficient S g η uStar := ⟨huStar, fun u hu ↦ hT.2 u (hST hu)⟩

end LT

section PreorderAndPartialOrder

/-- Over `[Preorder α] [Preorder β]`, biobjective efficiency implies weak biobjective efficiency. -/
theorem IsBiobjEfficient.isBiobjWeaklyEfficient {U α β : Type*} [Preorder α] [Preorder β]
    {S : Set U} {g : U → α} {η : U → β} {uStar : U} (h : IsBiobjEfficient S g η uStar) :
    IsBiobjWeaklyEfficient S g η uStar :=
  ⟨h.mem, fun u hu ⟨hg, hη⟩ ↦ ne_of_lt hg (h.2 u hu hg.le hη.le).1⟩

/-- Over `[PartialOrder α] [PartialOrder β]`, `IsBiobjEfficient S g η uStar` is equivalent to
nonexistence of `u ∈ S` with `(g u, η u) < (g uStar, η uStar)` in `α × β`. -/
theorem isBiobjEfficient_iff_not_prod_lt {U α β : Type*} [PartialOrder α] [PartialOrder β]
    {S : Set U} {g : U → α} {η : U → β} {uStar : U} :
    IsBiobjEfficient S g η uStar ↔ uStar ∈ S ∧ ∀ u ∈ S, ¬ ((g u, η u) < (g uStar, η uStar)) := by
  rw [isBiobjEfficient_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun _ _ ↦ ?_
  simp only [lt_iff_le_and_ne, Prod.le_def, ne_eq, Prod.ext_iff, not_and]
  exact ⟨fun h ⟨hg, hη⟩ hne ↦ hne (h hg hη).1 (h hg hη).2,
    fun h hg hη ↦ Classical.byContradiction fun hne ↦ h ⟨hg, hη⟩ fun h1 h2 ↦ hne ⟨h1, h2⟩⟩

/-- Two-case strict dominance characterization of `IsBiobjEfficient`. -/
theorem isBiobjEfficient_iff_not_strict_cases {U α β : Type*} [PartialOrder α] [PartialOrder β]
    {S : Set U} {g : U → α} {η : U → β} {uStar : U} :
    IsBiobjEfficient S g η uStar ↔ uStar ∈ S ∧
      ∀ u ∈ S, ¬ (g u < g uStar ∧ η u ≤ η uStar) ∧ ¬ (g u = g uStar ∧ η u < η uStar) := by
  rw [isBiobjEfficient_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun _ _ ↦ ?_
  refine ⟨fun h ↦ ⟨fun ⟨hg, hη⟩ ↦ ne_of_lt hg (h hg.le hη).1,
    fun ⟨hg, hη⟩ ↦ ne_of_lt hη (h hg.le hη.le).2⟩, fun ⟨h1, h2⟩ hg hη ↦ ?_⟩
  rcases eq_or_lt_of_le hg with hgeq | hglt
  · rcases eq_or_lt_of_le hη with hηeq | hηlt
    · exact ⟨hgeq, hηeq⟩
    · exact (h2 ⟨hgeq, hηlt⟩).elim
  · exact (h1 ⟨hglt, hη⟩).elim

/-- Agreement of `IsBiobjEfficient` with `IsEfficient` on `Fin 2 → α`. -/
theorem isBiobjEfficient_iff_isEfficient_fin_two {U α : Type*} [PartialOrder α]
    {S : Set U} {g η : U → α} {uStar : U} :
    IsBiobjEfficient S g η uStar ↔ IsEfficient S (fun u ↦ ![g u, η u]) uStar := by
  rw [isBiobjEfficient_iff, isEfficient_iff_eq_of_le]
  refine and_congr_right fun _ ↦ forall₂_congr fun _ _ ↦ ?_
  simp only [Pi.le_def, funext_iff, Fin.forall_fin_two, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  exact ⟨fun h ⟨h0, h1⟩ ↦ h h0 h1, fun h h0 h1 ↦ h ⟨h0, h1⟩⟩

/-- Agreement of `IsBiobjWeaklyEfficient` with `IsWeaklyEfficient` on `Fin 2 → α`. -/
theorem isBiobjWeaklyEfficient_iff_isWeaklyEfficient_fin_two {U α : Type*} [LT α]
    {S : Set U} {g η : U → α} {uStar : U} :
    IsBiobjWeaklyEfficient S g η uStar ↔ IsWeaklyEfficient S (fun u ↦ ![g u, η u]) uStar := by
  rw [isBiobjWeaklyEfficient_iff, isWeaklyEfficient_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun _ _ ↦ ?_
  rw [stronglyDominates_fin_two]
  rfl

/-- Cone-order characterization of `(ℝ_+, K_lex^m)` biobjective efficiency for
`η : U → Fin m → ℝ`. -/
theorem isBiobjEfficient_toLex_real_iff_lexCone {U : Type*} {m : ℕ} {S : Set U} {g : U → ℝ}
    {η : U → Fin m → ℝ} {uStar : U} :
    IsBiobjEfficient S g (fun u ↦ toLex (η u)) uStar ↔ uStar ∈ S ∧
      ¬ ∃ u ∈ S, g u ≤ g uStar ∧ η uStar - η u ∈ lexCone m ∧
        (g u, η u) ≠ (g uStar, η uStar) := by
  rw [isBiobjEfficient_iff]
  refine and_congr_right fun _ ↦ ?_
  simp only [sub_mem_lexCone_iff, not_exists, not_and, ne_eq, Prod.ext_iff, toLex_inj]
  exact forall₂_congr fun _ _ ↦
    ⟨fun h hg hη hne ↦ by have ⟨h1, h2⟩ := h hg hη; exact hne h1 h2,
      fun h hg hη ↦ Classical.byContradiction fun hne ↦ h hg hη fun h1 h2 ↦ hne ⟨h1, h2⟩⟩

/-- Cone-order characterization of `(ℝ_+, K_lex^m)` biobjective efficiency for
`η : U → Fin m → ℤ`. -/
theorem isBiobjEfficient_toLex_int_iff_lexCone {U : Type*} {m : ℕ} {S : Set U} {g : U → ℝ}
    {η : U → Fin m → ℤ} {uStar : U} :
    IsBiobjEfficient S g (fun u ↦ toLex (η u)) uStar ↔ uStar ∈ S ∧
      ¬ ∃ u ∈ S, g u ≤ g uStar ∧ (fun i ↦ (η uStar i : ℝ) - (η u i : ℝ)) ∈ lexCone m ∧
        (g u, η u) ≠ (g uStar, η uStar) := by
  rw [isBiobjEfficient_iff]
  refine and_congr_right fun _ ↦ ?_
  simp only [intCast_sub_mem_lexCone_iff, not_exists, not_and, ne_eq, Prod.ext_iff, toLex_inj]
  exact forall₂_congr fun _ _ ↦
    ⟨fun h hg hη hne ↦ by have ⟨h1, h2⟩ := h hg hη; exact hne h1 h2,
      fun h hg hη ↦ Classical.byContradiction fun hne ↦ h hg hη fun h1 h2 ↦ hne ⟨h1, h2⟩⟩

end PreorderAndPartialOrder

section StrictEpsilonConstraint

/-- The strict secondary-constraint feasible set `{u ∈ S | η u < μ}`. -/
@[expose] def strictSecondConstraintSet {U β : Type*} [LT β] (S : Set U) (η : U → β) (μ : β) :
    Set U :=
  {u ∈ S | η u < μ}

/-- Definitional equality for `Multiobjective.strictSecondConstraintSet`. -/
theorem strictSecondConstraintSet_def {U β : Type*} [LT β] (S : Set U) (η : U → β) (μ : β) :
    strictSecondConstraintSet S η μ = {u ∈ S | η u < μ} := rfl

/-- Membership characterization for `Multiobjective.strictSecondConstraintSet`. -/
@[simp, grind =]
theorem mem_strictSecondConstraintSet_iff {U β : Type*} [LT β] {S : Set U} {η : U → β} {μ : β}
    {u : U} : u ∈ strictSecondConstraintSet S η μ ↔ u ∈ S ∧ η u < μ := Iff.rfl

/-- Inclusion `strictSecondConstraintSet S η μ ⊆ S`. -/
theorem strictSecondConstraintSet_subset {U β : Type*} [LT β] (S : Set U) (η : U → β) (μ : β) :
    strictSecondConstraintSet S η μ ⊆ S := fun _ hu ↦ hu.1

/-- Monotonicity of `strictSecondConstraintSet` in the upper threshold `μ`. -/
@[gcongr]
theorem strictSecondConstraintSet_mono {U β : Type*} [Preorder β] {S : Set U} {η : U → β}
    {μ₁ μ₂ : β} (hμ : μ₁ ≤ μ₂) :
    strictSecondConstraintSet S η μ₁ ⊆ strictSecondConstraintSet S η μ₂ :=
  fun _ ⟨huS, huμ⟩ ↦ ⟨huS, lt_of_lt_of_le huμ hμ⟩

/-- Cylinder union decomposition of `strictSecondConstraintSet S (toLex ∘ η) (toLex μ)`. -/
theorem strictSecondConstraintSet_toLex_eq_iUnion_lexCylinderLt {U ι α : Type*} [LT ι] [LT α]
    (S : Set U) (η : U → ι → α) (μ : ι → α) :
    strictSecondConstraintSet S (fun u ↦ toLex (η u)) (toLex μ) =
      ⋃ k : ι, {u ∈ S | η u ∈ lexCylinderLt μ k} := by
  ext _
  simp only [mem_strictSecondConstraintSet_iff, Set.mem_iUnion, Set.mem_ofPred_eq,
    mem_lexCylinderLt_iff, toLex_lt_iff]
  exact ⟨fun ⟨huS, k, hk, hzero⟩ ↦ ⟨k, huS, hzero, hk⟩,
    fun ⟨k, huS, hzero, hk⟩ ↦ ⟨huS, k, hk, hzero⟩⟩

/-- Any minimizer `uStar` of `g` on `strictSecondConstraintSet S η μ` satisfies
`∀ u ∈ S, ¬ (g u < g uStar ∧ η u ≤ η uStar)`. -/
theorem not_lt_and_le_of_isMinOn_strictSecondConstraintSet {U α β : Type*} [Preorder α]
    [Preorder β] {S : Set U} {g : U → α} {η : U → β} {μ : β} {uStar : U}
    (huStar : uStar ∈ strictSecondConstraintSet S η μ)
    (hmin : IsMinOn g (strictSecondConstraintSet S η μ) uStar) :
    ∀ u ∈ S, ¬ (g u < g uStar ∧ η u ≤ η uStar) :=
  fun _ hu ⟨hg, hη⟩ ↦ not_lt_of_ge (hmin ⟨hu, lt_of_le_of_lt hη huStar.2⟩) hg

/-- Any minimizer of `g` on `strictSecondConstraintSet S η μ` is weakly biobjectively efficient. -/
theorem isBiobjWeaklyEfficient_of_isMinOn_strictSecondConstraintSet {U α β : Type*} [Preorder α]
    [Preorder β] {S : Set U} {g : U → α} {η : U → β} {μ : β} {uStar : U}
    (huStar : uStar ∈ strictSecondConstraintSet S η μ)
    (hmin : IsMinOn g (strictSecondConstraintSet S η μ) uStar) :
    IsBiobjWeaklyEfficient S g η uStar :=
  ⟨huStar.1, fun u hu ⟨hg, hη⟩ ↦
    not_lt_and_le_of_isMinOn_strictSecondConstraintSet huStar hmin u hu ⟨hg, hη.le⟩⟩

private lemma isBiobjEfficient_of_isMinOn_downward {U α β : Type*} [PartialOrder α]
    [PartialOrder β] {S : Set U} (S₀ : Set U) {g : U → α} {η : U → β} {uStar : U}
    (hS₀ : S₀ ⊆ S) (hdown : ∀ u ∈ S, η u ≤ η uStar → u ∈ S₀) (huStar : uStar ∈ S₀)
    (hmin : IsMinOn g S₀ uStar) (hmin_η : IsMinOn η {u ∈ S₀ | IsMinOn g S₀ u} uStar) :
    IsBiobjEfficient S g η uStar := by
  refine ⟨hS₀ huStar, fun u hu hg hη ↦ ?_⟩
  have hu₀ := hdown u hu hη
  exact ⟨le_antisymm hg (hmin hu₀),
    le_antisymm hη (hmin_η ⟨hu₀, fun _ hv ↦ hg.trans (hmin hv)⟩)⟩

/-- Strict-threshold lexicographic tie-breaking efficiency theorem. -/
theorem isBiobjEfficient_of_isMinOn_strictSecondConstraintSet {U α β : Type*} [PartialOrder α]
    [PartialOrder β] {S : Set U} {g : U → α} {η : U → β} {μ : β} {uStar : U}
    (huStar : uStar ∈ strictSecondConstraintSet S η μ)
    (hmin : IsMinOn g (strictSecondConstraintSet S η μ) uStar)
    (hmin_η : IsMinOn η {u ∈ strictSecondConstraintSet S η μ |
      IsMinOn g (strictSecondConstraintSet S η μ) u} uStar) :
    IsBiobjEfficient S g η uStar :=
  isBiobjEfficient_of_isMinOn_downward (strictSecondConstraintSet S η μ)
    (strictSecondConstraintSet_subset S η μ)
    (fun _ hu hη ↦ ⟨hu, lt_of_le_of_lt hη huStar.2⟩) huStar hmin hmin_η

/-- Smallest-index cylinder slice tie-breaking theorem. -/
theorem isBiobjEfficient_of_isMinOn_lexCylinder_slices {U ι α β : Type*} [PartialOrder α]
    [LinearOrder ι] [PartialOrder β] {S : Set U} {g : U → α} {η : U → ι → β} {μ : ι → β}
    {ℓ : ι} {uStar : U} (huStarS : uStar ∈ S) (huStar_slice : η uStar ∈ lexCylinderLt μ ℓ)
    (hmin_all : ∀ k : ι, ∀ u ∈ S, η u ∈ lexCylinderLt μ k → g uStar ≤ g u)
    (hsmallest : ∀ k : ι, k < ℓ → ∀ u ∈ S, η u ∈ lexCylinderLt μ k → g uStar < g u)
    (hlex_slice : IsMinOn (fun u ↦ toLex (η u))
      {u ∈ S | η u ∈ lexCylinderLt μ ℓ ∧ g u ≤ g uStar} uStar) :
    IsBiobjEfficient S g (fun u ↦ toLex (η u)) uStar := by
  have huStarC : uStar ∈ strictSecondConstraintSet S (fun u ↦ toLex (η u)) (toLex μ) := by
    rw [strictSecondConstraintSet_toLex_eq_iUnion_lexCylinderLt, Set.mem_iUnion]
    exact ⟨ℓ, huStarS, huStar_slice⟩
  have hminC : IsMinOn g (strictSecondConstraintSet S (fun u ↦ toLex (η u)) (toLex μ)) uStar := by
    intro u hu
    rw [strictSecondConstraintSet_toLex_eq_iUnion_lexCylinderLt, Set.mem_iUnion] at hu
    obtain ⟨k, huS, hk⟩ := hu
    exact hmin_all k u huS hk
  refine isBiobjEfficient_of_isMinOn_strictSecondConstraintSet huStarC hminC ?_
  rintro u ⟨huC, hmin_u⟩
  obtain ⟨huS, k, hzero, hlt⟩ : u ∈ S ∧ ∃ k, (∀ i < k, η u i = μ i) ∧ η u k < μ k := huC
  have hk : η u ∈ lexCylinderLt μ k := ⟨hzero, hlt⟩
  have hgu : g u ≤ g uStar := hmin_u huStarC
  rcases lt_trichotomy k ℓ with hlt | rfl | hgt
  · exact (not_lt_of_ge hgu (hsmallest k hlt u huS hk)).elim
  · exact hlex_slice ⟨huS, hk, hgu⟩
  · exact (toLex_lt_of_lexCylinderLt hgt huStar_slice hk).le

/-- Initial-step dominance on `S`: tie-broken `g`-minimality yields biobjective efficiency and
dominates every `y ∈ S` with `η uStar < η y`. -/
theorem isBiobjEfficient_of_isMinOn_and_minOn_second {U α β : Type*} [PartialOrder α]
    [PartialOrder β] {S : Set U} {g : U → α} {η : U → β} {uStar : U}
    (huStar : uStar ∈ S) (hmin : IsMinOn g S uStar)
    (hmin_η : IsMinOn η {u ∈ S | IsMinOn g S u} uStar) :
    IsBiobjEfficient S g η uStar ∧
      ∀ y ∈ S, η uStar < η y → g uStar ≤ g y ∧ η uStar < η y ∧ ¬ IsBiobjEfficient S g η y :=
  ⟨isBiobjEfficient_of_isMinOn_downward S Set.Subset.rfl (fun _ hu _ ↦ hu) huStar hmin hmin_η,
    fun _ hy hy_gt ↦ ⟨hmin hy, hy_gt,
      fun hyeff ↦ ne_of_lt hy_gt (hyeff.2 uStar huStar (hmin hy) hy_gt.le).2⟩⟩

private lemma lt_of_isMinOn_subset_step {U α β : Type*} [Preorder α] [Preorder β]
    (S₀ : Set U) {g : U → α} {η : U → β} {uPrev uNext : U}
    (huNext₀ : uNext ∈ S₀) (hminPrev : IsMinOn g S₀ uPrev)
    (hlexPrev : IsMinOn η {u ∈ S₀ | IsMinOn g S₀ u} uPrev) (hη : η uNext < η uPrev) :
    g uPrev < g uNext :=
  lt_iff_le_not_ge.mpr ⟨hminPrev huNext₀, fun hle ↦
    not_le_of_gt hη (hlexPrev ⟨huNext₀, fun _ hv ↦ hle.trans (hminPrev hv)⟩)⟩

/-- Strict primary-objective increase between consecutive constrained steps. -/
theorem lt_of_isMinOn_strictSecondConstraintSet_step {U α β : Type*} [Preorder α] [Preorder β]
    {S : Set U} {g : U → α} {η : U → β} {μ₀ : β} {uPrev uNext : U}
    (huPrev : uPrev ∈ strictSecondConstraintSet S η μ₀)
    (hminPrev : IsMinOn g (strictSecondConstraintSet S η μ₀) uPrev)
    (hlexPrev : IsMinOn η {u ∈ strictSecondConstraintSet S η μ₀ |
      IsMinOn g (strictSecondConstraintSet S η μ₀) u} uPrev)
    (huNext : uNext ∈ strictSecondConstraintSet S η (η uPrev)) :
    g uPrev < g uNext :=
  lt_of_isMinOn_subset_step (strictSecondConstraintSet S η μ₀)
    ⟨huNext.1, huNext.2.trans huPrev.2⟩ hminPrev hlexPrev huNext.2

/-- Unconstrained-start primary-objective increase between initial minimizer and next step. -/
theorem lt_of_isMinOn_univ_step {U α β : Type*} [Preorder α] [Preorder β]
    {S : Set U} {g : U → α} {η : U → β} {uPrev uNext : U}
    (hminPrev : IsMinOn g S uPrev) (hlexPrev : IsMinOn η {u ∈ S | IsMinOn g S u} uPrev)
    (huNext : uNext ∈ strictSecondConstraintSet S η (η uPrev)) :
    g uPrev < g uNext :=
  lt_of_isMinOn_subset_step S huNext.1 hminPrev hlexPrev huNext.2

/-- No-skipped-Pareto-point dominance between `η uNext` and `η uPrev`. -/
theorem dominates_between_of_isMinOn_strictSecondConstraintSet {U α β : Type*} [Preorder α]
    [Preorder β] {S : Set U} {g : U → α} {η : U → β} {uPrev uNext : U}
    (huNext : uNext ∈ strictSecondConstraintSet S η (η uPrev))
    (hminNext : IsMinOn g (strictSecondConstraintSet S η (η uPrev)) uNext) :
    ∀ y ∈ S, η uNext < η y → η y < η uPrev →
      g uNext ≤ g y ∧ η uNext < η y ∧ ¬ IsBiobjEfficient S g η y := by
  intro y hy hgt hlt
  have hgle : g uNext ≤ g y := hminNext ⟨hy, hlt⟩
  exact ⟨hgle, hgt, fun hyeff ↦ ne_of_lt hgt (hyeff.2 uNext huNext.1 hgle hgt.le).2⟩

/-- Combined iterative strict `ε`-constraint step theorem. -/
theorem iterative_strictSecondConstraintSet_step {U α β : Type*} [PartialOrder α] [PartialOrder β]
    {S : Set U} {g : U → α} {η : U → β} {μ₀ : β} {uPrev uNext : U}
    (huPrev : uPrev ∈ strictSecondConstraintSet S η μ₀)
    (hminPrev : IsMinOn g (strictSecondConstraintSet S η μ₀) uPrev)
    (hlexPrev : IsMinOn η {u ∈ strictSecondConstraintSet S η μ₀ |
      IsMinOn g (strictSecondConstraintSet S η μ₀) u} uPrev)
    (huNext : uNext ∈ strictSecondConstraintSet S η (η uPrev))
    (hminNext : IsMinOn g (strictSecondConstraintSet S η (η uPrev)) uNext)
    (hlexNext : IsMinOn η {u ∈ strictSecondConstraintSet S η (η uPrev) |
      IsMinOn g (strictSecondConstraintSet S η (η uPrev)) u} uNext) :
    IsBiobjEfficient S g η uNext ∧ g uPrev < g uNext ∧
      ∀ y ∈ S, η uNext < η y → η y < η uPrev →
        g uNext ≤ g y ∧ η uNext < η y ∧ ¬ IsBiobjEfficient S g η y :=
  ⟨isBiobjEfficient_of_isMinOn_strictSecondConstraintSet huNext hminNext hlexNext,
    lt_of_isMinOn_strictSecondConstraintSet_step huPrev hminPrev hlexPrev huNext,
    dominates_between_of_isMinOn_strictSecondConstraintSet huNext hminNext⟩

/-- Necessary optimality on `{u ∈ S | η u ≤ η uStar}` when the primary order `α` is linear. -/
theorem isMinOn_Iic_of_isBiobjEfficient {U α β : Type*} [LinearOrder α] [PartialOrder β]
    {S : Set U} {g : U → α} {η : U → β} {uStar : U} (h : IsBiobjEfficient S g η uStar) :
    IsMinOn g {u ∈ S | η u ≤ η uStar} uStar ∧
      IsMinOn η {u ∈ {v ∈ S | η v ≤ η uStar} | IsMinOn g {v ∈ S | η v ≤ η uStar} u} uStar := by
  have hmin : IsMinOn g {u ∈ S | η u ≤ η uStar} uStar := by
    rintro u ⟨huS, hη⟩
    by_contra hlt
    exact ne_of_lt (lt_of_not_ge hlt) (h.2 u huS (le_of_not_ge hlt) hη).1
  exact ⟨hmin, fun u ⟨⟨huS, hη⟩, hmin_u⟩ ↦ (h.2 u huS (hmin_u ⟨h.mem, le_rfl⟩) hη).2.ge⟩

end StrictEpsilonConstraint

end BiobjectiveEfficiency

/-! ### Separation counterexamples -/

section Witnesses

/-- Separation between coordinatewise biobjective efficiency and `(ℝ_+, K_lex^2)` efficiency. -/
theorem isBiobjEfficient_coord_not_lexCone_witness :
    IsBiobjEfficient ({![(1 : ℝ), 5], ![2, 1]} : Set (Fin 2 → ℝ)) (fun u ↦ u 0) id ![2, 1] ∧
      ¬ IsBiobjEfficient ({![(1 : ℝ), 5], ![2, 1]} : Set (Fin 2 → ℝ))
        (fun u ↦ u 0) (fun u ↦ toLex u) ![2, 1] := by
  refine ⟨⟨by simp, fun u hu _ hη ↦ ?_⟩, fun heff ↦ ?_⟩
  · rcases hu with rfl | rfl
    · have h1 := hη 1
      norm_num at h1
    · exact ⟨rfl, rfl⟩
  · have hle : toLex (![(1 : ℝ), 5] : Fin 2 → ℝ) ≤ toLex ![2, 1] := by
      rw [← sub_mem_lexCone_iff, mem_lexCone_fin_two_iff]
      norm_num
    have heq := (heff.2 ![1, 5] (by simp) (by norm_num) hle).1
    norm_num at heq

private lemma toLex_fin_two_lt_of_fst {a b c d : ℝ} (h : a < c) :
    toLex (![a, b] : Fin 2 → ℝ) < toLex ![c, d] :=
  toLex_lt_iff.mpr ⟨0, by simpa using h, fun _ hi ↦ (Nat.not_lt_zero _ hi).elim⟩

/-- Tie-breaking sharpness witness on `{![1, 3], ![2, 3], ![4, 1]} ⊆ Fin 2 → ℝ`. -/
theorem isBiobjWeaklyEfficient_not_isBiobjEfficient_strictSecondConstraint_witness :
    let S : Set (Fin 2 → ℝ) := {![1, 3], ![2, 3], ![4, 1]}
    let g : (Fin 2 → ℝ) → ℝ := fun u ↦ u 1
    let η : (Fin 2 → ℝ) → Lex (Fin 2 → ℝ) := fun u ↦ toLex u
    let μ : Lex (Fin 2 → ℝ) := toLex ![4, 1]
    ![2, 3] ∈ strictSecondConstraintSet S η μ ∧
      IsMinOn g (strictSecondConstraintSet S η μ) ![2, 3] ∧
      IsBiobjWeaklyEfficient S g η ![2, 3] ∧ ¬ IsBiobjEfficient S g η ![2, 3] ∧
      ![1, 3] ∈ strictSecondConstraintSet S η μ ∧
      IsMinOn g (strictSecondConstraintSet S η μ) ![1, 3] ∧
      IsMinOn η {u ∈ strictSecondConstraintSet S η μ |
        IsMinOn g (strictSecondConstraintSet S η μ) u} ![1, 3] ∧
      IsBiobjEfficient S g η ![1, 3] := by
  intro S g η μ
  have h13_mem : ![1, 3] ∈ strictSecondConstraintSet S η μ :=
    ⟨by simp [S], toLex_fin_two_lt_of_fst (by norm_num)⟩
  have h23_mem : ![2, 3] ∈ strictSecondConstraintSet S η μ :=
    ⟨by simp [S], toLex_fin_two_lt_of_fst (by norm_num)⟩
  have h23_min : IsMinOn g (strictSecondConstraintSet S η μ) ![2, 3] := by
    rintro u ⟨rfl | rfl | rfl, hu_lt⟩
    · norm_num [g]
    · exact le_rfl
    · exact (lt_irrefl _ hu_lt).elim
  have h13_min : IsMinOn g (strictSecondConstraintSet S η μ) ![1, 3] :=
    fun _ hu ↦ by simpa [g] using h23_min hu
  have h13_lex : IsMinOn η {u ∈ strictSecondConstraintSet S η μ |
      IsMinOn g (strictSecondConstraintSet S η μ) u} ![1, 3] := by
    rintro u ⟨⟨rfl | rfl | rfl, hu_lt⟩, _⟩
    · exact show η ![1, 3] ≤ η ![1, 3] from le_rfl
    · exact (toLex_fin_two_lt_of_fst (by norm_num) : η ![1, 3] < η ![2, 3]).le
    · exact (lt_irrefl _ hu_lt).elim
  refine ⟨h23_mem, h23_min,
    isBiobjWeaklyEfficient_of_isMinOn_strictSecondConstraintSet h23_mem h23_min, fun heff ↦ ?_,
    h13_mem, h13_min, h13_lex,
    isBiobjEfficient_of_isMinOn_strictSecondConstraintSet h13_mem h13_min h13_lex⟩
  have h13_le_23 : η ![1, 3] ≤ η ![2, 3] :=
    (toLex_fin_two_lt_of_fst (by norm_num) : η ![1, 3] < η ![2, 3]).le
  have h0 := congrFun (toLex_inj.mp
    (heff.2 ![1, 3] (by simp [S]) (by norm_num [g]) h13_le_23).2) 0
  norm_num at h0

end Witnesses

end Multiobjective
