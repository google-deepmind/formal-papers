module

public import PaperLib.Analysis.Fourier.BlockConvolution
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Order.CompleteLattice.Finset

import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Dimension.LinearMap
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Orthant Interiors Intersected by Linear Subspaces (Cover's Theorem)

Formalizes the combinatorial geometry of open orthants intersected by linear subspaces in
$\mathbb{R}^n$, including Cover's recurrence, the closed-form binomial count $C(n, d)$, the
complementary symmetry $C(n, d) = 2^n - C(n, n - d)$, and Cover's general-position and
hyperplane characterizations:

1. **Strict orthants and sign patterns**:
   - `Geometry.StrictOrthant`: the open orthant
     $\{x \in \mathbb{R}^n \mid \forall j,\, (\sigma_j \leftrightarrow 0 < x_j) \wedge x_j \neq 0\}$
     indexed by $\sigma : \mathrm{Fin}\ n \to \mathrm{Bool}$, proved open, convex, pairwise
     disjoint, and equal to the topological interior of `Real.orthant σ`.
   - `Geometry.orthantSignPatterns` and `Geometry.orthantIntersectionCount`: the finite set and
     cardinality of strict orthants intersected by a linear subspace $S \le \mathbb{R}^n$.
2. **Cover's recurrence and binomial formula**:
   - `Geometry.coverOrthantCount`: the explicit function $C(n, d)$, equal to $2^n$ when $n \le d$,
     $0$ when $d = 0 < n$, and $2 \sum_{i=0}^{d-1} \binom{n-1}{i}$ when $1 \le d \le n$,
     satisfying Pascal's recurrence $C(n + 1, d + 1) = C(n, d) + C(n, d + 1)$
     (`Geometry.coverOrthantCount_succ_succ`).
   - `Geometry.maxOrthantIntersections`: the maximum attainable value of
     `Geometry.orthantIntersectionCount S` over all linear subspaces $S \le \mathbb{R}^n$ of
     dimension at most $d$, proved equal to `Geometry.coverOrthantCount n d`
     (`Geometry.maxOrthantIntersections_eq_coverOrthantCount`).
3. **Symmetry and general-position characterizations**:
   - `Geometry.maxOrthantIntersections_add_maxOrthantIntersections_sub`:
     $C(n, d) = 2^n - C(n, n - d)$ for $d \le n$, and
     `Geometry.maxOrthantIntersections_two_mul`: $C(2d, d) = 2^{2d - 1}$ for $1 \le d$.
   - `Geometry.SubspaceInGeneralPosition` and `Geometry.MatrixRowsInGeneralPosition`:
     general-position characterizations showing that any $d$-dimensional subspace whose nonzero
     vectors have fewer than $d$ zero coordinates (in particular, the column space of a matrix
     whose $d \times d$ submatrices are nonsingular, or a hyperplane in $\mathbb{R}^n$ not
     containing any coordinate axis $e_i$) intersects the maximum $C(n, d)$ orthant interiors.

## Main declarations

- `Geometry.StrictOrthant`, `Geometry.mem_strictOrthant_iff`, `Geometry.isOpen_strictOrthant`,
  `Geometry.convex_strictOrthant`, `Geometry.strictOrthant_eq_interior_orthant`
- `Geometry.orthantSignPatterns`, `Geometry.orthantIntersectionCount`,
  `Geometry.coverOrthantCount`, `Geometry.maxOrthantIntersections`
- `Geometry.orthantIntersectionCount_le_coverOrthantCount`,
  `Geometry.maxOrthantIntersections_eq_coverOrthantCount`,
  `Geometry.maxOrthantIntersections_eq_two_mul_sum_choose`
- `Geometry.maxOrthantIntersections_add_maxOrthantIntersections_sub`,
  `Geometry.maxOrthantIntersections_two_mul`
- `Geometry.SubspaceInGeneralPosition`, `Geometry.MatrixRowsInGeneralPosition`,
  `Geometry.orthantIntersectionCount_eq_max_of_subspaceInGeneralPosition`,
  `Geometry.orthantIntersectionCount_range_eq_max_of_matrixRowsInGeneralPosition`,
  `Geometry.orthantIntersectionCount_hyperplane_eq_max`

## References

* Ewout van den Berg, Michael P. Friedlander, *Joint-sparse recovery from multiple
  measurements*, arXiv:0904.2051 (2009) (source licensed under CC BY 3.0).
-/

public section

namespace Geometry

section StrictOrthants

/-- The open (strict) orthant in $\mathbb{R}^n$ indexed by a sign pattern
$\sigma : \mathrm{Fin}\ n \to \mathrm{Bool}$, consisting of vectors whose $j$-th coordinate is
strictly positive when $\sigma(j) = \mathrm{true}$ and strictly negative when
$\sigma(j) = \mathrm{false}$. -/
@[expose] def StrictOrthant {n : ℕ} (σ : Fin n → Bool) : Set (Fin n → ℝ) :=
  {x | ∀ j : Fin n, if σ j then 0 < x j else x j < 0}

lemma strictOrthant_def {n : ℕ} (σ : Fin n → Bool) :
    StrictOrthant σ = {x | ∀ j : Fin n, if σ j then 0 < x j else x j < 0} := rfl

@[simp, grind =]
lemma mem_strictOrthant_iff {n : ℕ} {σ : Fin n → Bool} {x : Fin n → ℝ} :
    x ∈ StrictOrthant σ ↔ ∀ j : Fin n, if σ j then 0 < x j else x j < 0 := Iff.rfl

/-- Every strict orthant in $\mathbb{R}^n$ is open. -/
theorem isOpen_strictOrthant {n : ℕ} (σ : Fin n → Bool) : IsOpen (StrictOrthant σ) := by
  have heq : StrictOrthant σ =
      ⋂ j : Fin n, (fun x : Fin n → ℝ ↦ x j) ⁻¹' (if σ j then Set.Ioi 0 else Set.Iio 0) := by
    ext x
    simp only [mem_strictOrthant_iff, Set.mem_iInter, Set.mem_preimage]
    refine forall_congr' fun j ↦ ?_
    cases σ j <;> simp
  rw [heq]
  refine isOpen_iInter_of_finite fun j ↦ ?_
  have hopen : IsOpen (if σ j then (Set.Ioi (0 : ℝ)) else Set.Iio 0) := by
    cases σ j <;> simp [isOpen_Ioi, isOpen_Iio]
  exact hopen.preimage (continuous_apply j)

/-- Every strict orthant in $\mathbb{R}^n$ is convex. -/
theorem convex_strictOrthant {n : ℕ} (σ : Fin n → Bool) : Convex ℝ (StrictOrthant σ) := by
  intro x hx y hy a b ha hb hab j
  have hxj := hx j
  have hyj := hy j
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  cases hσ : σ j
  · simp only [hσ, Bool.false_eq_true, ↓reduceIte] at hxj hyj ⊢
    rcases eq_or_lt_of_le ha with rfl | ha'
    · have hb1 : b = 1 := by linarith
      subst hb1; linarith
    · nlinarith
  · simp only [hσ, ↓reduceIte] at hxj hyj ⊢
    rcases eq_or_lt_of_le ha with rfl | ha'
    · have hb1 : b = 1 := by linarith
      subst hb1; linarith
    · nlinarith

/-- Strict orthants indexed by distinct sign patterns are disjoint. -/
lemma strictOrthant_disjoint {n : ℕ} {σ τ : Fin n → Bool} (hne : σ ≠ τ) :
    Disjoint (StrictOrthant σ) (StrictOrthant τ) := by
  rw [Set.disjoint_left]
  intro x hxσ hxτ
  apply hne
  ext j
  have h1 := hxσ j
  have h2 := hxτ j
  cases hσ : σ j <;> cases hτ : τ j <;> simp [hσ, hτ] at h1 h2 ⊢ <;> linarith

/-- The strict orthant `StrictOrthant σ` coincides with the topological interior of the closed
orthant `Real.orthant σ`. -/
theorem strictOrthant_eq_interior_orthant {n : ℕ} (σ : Fin n → Bool) :
    StrictOrthant σ = interior (Real.orthant σ) := by
  refine Set.Subset.antisymm ?_ ?_
  · refine interior_maximal (fun x hx j ↦ ?_) (isOpen_strictOrthant σ)
    have hxj := hx j
    cases hσ : σ j
    · rw [hσ] at hxj
      simp only [Bool.false_eq_true, ↓reduceIte] at hxj
      have hsign : Real.boolSign false = -1 := rfl
      rw [hsign]
      nlinarith
    · rw [hσ] at hxj
      simp only [↓reduceIte] at hxj
      have hsign : Real.boolSign true = 1 := rfl
      rw [hsign]
      nlinarith
  · intro x hx j
    have hmem : Real.orthant σ ∈ nhds x := mem_interior_iff_mem_nhds.mp hx
    rw [Metric.mem_nhds_iff] at hmem
    obtain ⟨ε, hε, hball⟩ := hmem
    let δ : ℝ := ε / 2
    have hδ : 0 < δ := half_pos hε
    have hx_orth : x ∈ Real.orthant σ := hball (Metric.mem_ball_self hε)
    have hxj_nonneg : 0 ≤ Real.boolSign (σ j) * x j := hx_orth j
    let y : Fin n → ℝ := Function.update x j (x j - Real.boolSign (σ j) * δ)
    have hy_dist : dist y x < ε := by
      rw [dist_pi_lt_iff hε]
      intro i
      by_cases hij : i = j
      · subst hij
        simp only [y, Function.update_self, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_mul]
        have habs_sign : |Real.boolSign (σ i)| = 1 := by
          cases σ i <;> norm_num
        rw [habs_sign, one_mul, abs_of_pos hδ]
        dsimp [δ]; linarith
      · simp [y, hij, hε]
    have hy_orth : y ∈ Real.orthant σ := hball hy_dist
    have hyj := hy_orth j
    simp only [y, Function.update_self] at hyj
    cases hσ : σ j
    · rw [hσ] at hyj
      have hsign : Real.boolSign false = -1 := rfl
      rw [hsign] at hyj
      norm_num at hyj
      exact lt_of_le_of_lt hyj (neg_lt_zero.mpr hδ)
    · rw [hσ] at hyj
      have hsign : Real.boolSign true = 1 := rfl
      rw [hsign] at hyj
      norm_num at hyj
      exact lt_of_lt_of_le hδ hyj

/-- Sign pattern induced by a vector $x \in \mathbb{R}^n$ with all entries nonzero. -/
noncomputable def signPatternOfVec {n : ℕ} (x : Fin n → ℝ) : Fin n → Bool :=
  fun j ↦ decide (0 < x j)

lemma mem_strictOrthant_signPatternOfVec {n : ℕ} {x : Fin n → ℝ}
    (hx : ∀ j : Fin n, x j ≠ 0) :
    x ∈ StrictOrthant (signPatternOfVec x) := by
  intro j
  simp only [signPatternOfVec, decide_eq_true_eq]
  split_ifs with h
  · exact h
  · exact lt_of_le_of_ne (not_lt.mp h) (hx j)

lemma signPatternOfVec_eq_of_mem_strictOrthant {n : ℕ} {σ : Fin n → Bool} {x : Fin n → ℝ}
    (hx : x ∈ StrictOrthant σ) :
    signPatternOfVec x = σ := by
  ext j
  have hxj := hx j
  simp only [signPatternOfVec]
  cases hσ : σ j <;> simp [hσ] at hxj ⊢ <;> linarith

end StrictOrthants

section SubspaceIntersections

/-- The finite set of sign patterns $\sigma : \mathrm{Fin}\ n \to \mathrm{Bool}$ whose strict
orthant `StrictOrthant σ` intersects the linear subspace $S \le \mathbb{R}^n$. -/
noncomputable def orthantSignPatterns {n : ℕ} (S : Submodule ℝ (Fin n → ℝ)) :
    Finset (Fin n → Bool) := by
  classical
  exact Finset.univ.filter fun σ ↦ (StrictOrthant σ ∩ (S : Set (Fin n → ℝ))).Nonempty

@[simp]
lemma mem_orthantSignPatterns_iff {n : ℕ} {S : Submodule ℝ (Fin n → ℝ)} {σ : Fin n → Bool} :
    σ ∈ orthantSignPatterns S ↔ ∃ x ∈ S, x ∈ StrictOrthant σ := by
  classical
  simp [orthantSignPatterns, Set.Nonempty, and_comm]

/-- The number of strict orthants in $\mathbb{R}^n$ intersected by a linear subspace
$S \le \mathbb{R}^n$. -/
@[expose] noncomputable def orthantIntersectionCount {n : ℕ} (S : Submodule ℝ (Fin n → ℝ)) : ℕ :=
  (orthantSignPatterns S).card

lemma orthantIntersectionCount_def {n : ℕ} (S : Submodule ℝ (Fin n → ℝ)) :
    orthantIntersectionCount S = (orthantSignPatterns S).card := rfl

lemma orthantIntersectionCount_le_two_pow {n : ℕ} (S : Submodule ℝ (Fin n → ℝ)) :
    orthantIntersectionCount S ≤ 2 ^ n := by
  calc
    orthantIntersectionCount S ≤ Fintype.card (Fin n → Bool) := Finset.card_le_univ _
    _ = 2 ^ n := by simp [Fintype.card_pi]

@[simp]
lemma orthantIntersectionCount_bot (n : ℕ) (hn : 0 < n) :
    orthantIntersectionCount (⊥ : Submodule ℝ (Fin n → ℝ)) = 0 := by
  rw [orthantIntersectionCount, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro σ hσ
  obtain ⟨x, hx0, hxσ⟩ := mem_orthantSignPatterns_iff.mp hσ
  rw [Submodule.mem_bot] at hx0
  subst hx0
  have h0 := hxσ ⟨0, hn⟩
  cases σ ⟨0, hn⟩ <;> simp at h0

@[simp]
lemma orthantIntersectionCount_top (n : ℕ) :
    orthantIntersectionCount (⊤ : Submodule ℝ (Fin n → ℝ)) = 2 ^ n := by
  have hall : orthantSignPatterns (⊤ : Submodule ℝ (Fin n → ℝ)) = Finset.univ := by
    ext σ
    simp only [mem_orthantSignPatterns_iff, Submodule.mem_top, true_and, Finset.mem_univ, iff_true]
    refine ⟨fun j ↦ if σ j then 1 else -1, fun j ↦ ?_⟩
    cases hσ : σ j <;> simp [hσ]
  rw [orthantIntersectionCount, hall]
  simp [Fintype.card_pi]

/-- Explicit closed-form Cover count $C(n, d)$: equal to $2^n$ when $n \le d$, $0$ when
$d = 0 < n$, and $2 \sum_{i=0}^{d-1} \binom{n-1}{i}$ when $1 \le d \le n$. -/
@[expose] def coverOrthantCount (n d : ℕ) : ℕ :=
  if n ≤ d then 2 ^ n
  else if d = 0 then 0
  else 2 * ∑ i ∈ Finset.range d, Nat.choose (n - 1) i

lemma coverOrthantCount_def (n d : ℕ) :
    coverOrthantCount n d =
      if n ≤ d then 2 ^ n
      else if d = 0 then 0
      else 2 * ∑ i ∈ Finset.range d, Nat.choose (n - 1) i := rfl

@[simp]
lemma coverOrthantCount_zero_right (n : ℕ) (hn : 0 < n) : coverOrthantCount n 0 = 0 := by
  simp [coverOrthantCount, Nat.not_le.mpr hn]

lemma coverOrthantCount_eq_two_pow_of_le {n d : ℕ} (hnd : n ≤ d) :
    coverOrthantCount n d = 2 ^ n := by
  simp [coverOrthantCount, hnd]

lemma coverOrthantCount_eq_two_mul_sum_choose {n d : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n) :
    coverOrthantCount n d = 2 * ∑ i ∈ Finset.range d, Nat.choose (n - 1) i := by
  have hd0 : d ≠ 0 := by omega
  by_cases hnd : n ≤ d
  · have hEq : d = n := Nat.le_antisymm hdn hnd
    subst hEq
    simp only [coverOrthantCount, le_refl, ↓reduceIte]
    have hm : ∃ m : ℕ, d = m + 1 := ⟨d - 1, by omega⟩
    obtain ⟨m, rfl⟩ := hm
    simp only [Nat.add_sub_cancel, Nat.sum_range_choose]
    ring
  · simp [coverOrthantCount, hnd, hd0]

lemma coverOrthantCount_one_right {n : ℕ} (hn : 1 ≤ n) :
    coverOrthantCount n 1 = 2 := by
  rw [coverOrthantCount_eq_two_mul_sum_choose le_rfl hn]
  norm_num

/-- Pascal recurrence for `coverOrthantCount`: $C(n + 1, d + 1) = C(n, d) + C(n, d + 1)$ for
all $n \ge 1$ and $d \ge 1$. -/
theorem coverOrthantCount_succ_succ {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) :
    coverOrthantCount (n + 1) (d + 1) = coverOrthantCount n d + coverOrthantCount n (d + 1) := by
  by_cases hnd : n ≤ d
  · rw [coverOrthantCount_eq_two_pow_of_le (by omega),
      coverOrthantCount_eq_two_pow_of_le hnd,
      coverOrthantCount_eq_two_pow_of_le (by omega)]
    ring
  · push Not at hnd
    rw [coverOrthantCount_eq_two_mul_sum_choose (by omega) (by omega),
      coverOrthantCount_eq_two_mul_sum_choose hd hnd.le,
      coverOrthantCount_eq_two_mul_sum_choose (by omega) (by omega)]
    have hm : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
    obtain ⟨m, rfl⟩ := hm
    simp only [Nat.add_sub_cancel]
    have hsplit : ∑ i ∈ Finset.range (d + 1), Nat.choose (m + 1) i =
        1 + ∑ i ∈ Finset.range d, Nat.choose (m + 1) (i + 1) := by
      rw [Finset.sum_range_succ']
      simp [add_comm]
    have hpascal : ∑ i ∈ Finset.range d, Nat.choose (m + 1) (i + 1) =
        ∑ i ∈ Finset.range d, Nat.choose m i + ∑ i ∈ Finset.range d, Nat.choose m (i + 1) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Nat.choose_succ_succ, add_comm]
    have hshift : ∑ i ∈ Finset.range (d + 1), Nat.choose m i =
        1 + ∑ i ∈ Finset.range d, Nat.choose m (i + 1) := by
      rw [Finset.sum_range_succ']
      simp [add_comm]
    rw [hsplit, hpascal, hshift]
    ring

/-- The maximum attainable number $C(n, d)$ of orthant interiors in $\mathbb{R}^n$ intersected by
a linear subspace of dimension at most $d$. -/
@[expose] noncomputable def maxOrthantIntersections (n d : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ S : Submodule ℝ (Fin n → ℝ),
    Module.finrank ℝ S ≤ d ∧ orthantIntersectionCount S = k}

lemma maxOrthantIntersections_def (n d : ℕ) :
    maxOrthantIntersections n d =
      sSup {k : ℕ | ∃ S : Submodule ℝ (Fin n → ℝ),
        Module.finrank ℝ S ≤ d ∧ orthantIntersectionCount S = k} := rfl

section InductionHelpers

private def dropLastBool {m : ℕ} (σ : Fin (m + 1) → Bool) : Fin m → Bool :=
  fun j ↦ σ j.castSucc

private def snocBool {m : ℕ} (τ : Fin m → Bool) (b : Bool) : Fin (m + 1) → Bool :=
  Fin.snoc τ b

private lemma dropLastBool_snocBool {m : ℕ} (τ : Fin m → Bool) (b : Bool) :
    dropLastBool (snocBool τ b) = τ := by
  ext j
  simp [dropLastBool, snocBool]

private lemma eq_snocBool_dropLastBool {m : ℕ} (σ : Fin (m + 1) → Bool) :
    σ = snocBool (dropLastBool σ) (σ (Fin.last m)) := by
  ext j
  refine Fin.lastCases ?_ ?_ j
  · simp [snocBool]
  · intro i
    simp [snocBool, dropLastBool]

private def dropLastLinear (m : ℕ) :
    (Fin (m + 1) → ℝ) →ₗ[ℝ] (Fin m → ℝ) where
  toFun x j := x j.castSucc
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma dropLastLinear_mem_strictOrthant {m : ℕ} {σ : Fin (m + 1) → Bool}
    {x : Fin (m + 1) → ℝ} (hx : x ∈ StrictOrthant σ) :
    dropLastLinear m x ∈ StrictOrthant (dropLastBool σ) := by
  intro j
  exact hx j.castSucc

private def zeroLastSubmodule {m : ℕ} (S : Submodule ℝ (Fin (m + 1) → ℝ)) :
    Submodule ℝ (Fin (m + 1) → ℝ) :=
  S ⊓ LinearMap.ker (LinearMap.proj (Fin.last m))

private lemma finrank_zeroLastSubmodule_eq {m : ℕ} {S : Submodule ℝ (Fin (m + 1) → ℝ)}
    (hex : ∃ v ∈ S, v (Fin.last m) ≠ 0) :
    Module.finrank ℝ (zeroLastSubmodule S) + 1 = Module.finrank ℝ S := by
  obtain ⟨v, hvS, hv0⟩ := hex
  let f : S →ₗ[ℝ] ℝ := (LinearMap.proj (Fin.last m)).comp S.subtype
  have hrange : LinearMap.range f = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro r
    refine ⟨(r / v (Fin.last m)) • ⟨v, hvS⟩, ?_⟩
    simp [f, smul_eq_mul, div_mul_cancel₀ _ hv0]
  have hrk := LinearMap.finrank_range_add_finrank_ker f
  rw [hrange, finrank_top, Module.finrank_self] at hrk
  have hker_eq : LinearMap.ker f = (zeroLastSubmodule S).comap S.subtype := by
    ext ⟨x, hx⟩
    simp [f, zeroLastSubmodule]
  have hfin_ker : Module.finrank ℝ (LinearMap.ker f) =
      Module.finrank ℝ (zeroLastSubmodule S) := by
    rw [hker_eq]
    exact LinearEquiv.finrank_eq
      (Submodule.comapSubtypeEquivOfLe (inf_le_left : zeroLastSubmodule S ≤ S))
  omega

private lemma card_orthantSignPatterns_le_add {m : ℕ} (S : Submodule ℝ (Fin (m + 1) → ℝ)) :
    orthantIntersectionCount S ≤
      orthantIntersectionCount ((zeroLastSubmodule S).map (dropLastLinear m)) +
        orthantIntersectionCount (S.map (dropLastLinear m)) := by
  classical
  let T : Submodule ℝ (Fin m → ℝ) := (zeroLastSubmodule S).map (dropLastLinear m)
  let S' : Submodule ℝ (Fin m → ℝ) := S.map (dropLastLinear m)
  have hsub_single : orthantSignPatterns S \
      ((orthantSignPatterns T).biUnion fun τ ↦ {snocBool τ true, snocBool τ false}) ⊆
      (orthantSignPatterns S' \ orthantSignPatterns T).image
        (fun τ ↦ snocBool τ true) ∪
      (orthantSignPatterns S' \ orthantSignPatterns T).image
        (fun τ ↦ snocBool τ false) := by
    intro σ hσ
    rw [Finset.mem_sdiff] at hσ
    obtain ⟨hσS, hσ_notT⟩ := hσ
    obtain ⟨x, hxS, hxσ⟩ := mem_orthantSignPatterns_iff.mp hσS
    have hτS' : dropLastBool σ ∈ orthantSignPatterns S' :=
      mem_orthantSignPatterns_iff.mpr
        ⟨dropLastLinear m x, ⟨x, hxS, rfl⟩, dropLastLinear_mem_strictOrthant hxσ⟩
    have hτ_notT : dropLastBool σ ∉ orthantSignPatterns T := by
      intro hτT
      apply hσ_notT
      rw [Finset.mem_biUnion]
      refine ⟨dropLastBool σ, hτT, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton]
      have hσ_eq := eq_snocBool_dropLastBool σ
      cases hlast : σ (Fin.last m)
      · exact Or.inr (by rw [hlast] at hσ_eq; exact hσ_eq)
      · exact Or.inl (by rw [hlast] at hσ_eq; exact hσ_eq)
    rw [Finset.mem_union]
    have hσ_eq := eq_snocBool_dropLastBool σ
    cases hlast : σ (Fin.last m)
    · right
      rw [Finset.mem_image]
      refine ⟨dropLastBool σ, Finset.mem_sdiff.mpr ⟨hτS', hτ_notT⟩, ?_⟩
      rw [hlast] at hσ_eq; exact hσ_eq.symm
    · left
      rw [Finset.mem_image]
      refine ⟨dropLastBool σ, Finset.mem_sdiff.mpr ⟨hτS', hτ_notT⟩, ?_⟩
      rw [hlast] at hσ_eq; exact hσ_eq.symm
  have hT_sub_S' : orthantSignPatterns T ⊆ orthantSignPatterns S' := by
    intro τ hτ
    obtain ⟨y, ⟨x, hx0, rfl⟩, hyτ⟩ := mem_orthantSignPatterns_iff.mp hτ
    exact mem_orthantSignPatterns_iff.mpr ⟨dropLastLinear m x, ⟨x, hx0.1, rfl⟩, hyτ⟩
  have hnot_both : ∀ τ ∈ orthantSignPatterns S' \ orthantSignPatterns T,
      ¬(snocBool τ true ∈ orthantSignPatterns S ∧ snocBool τ false ∈ orthantSignPatterns S) := by
    intro τ hτ ⟨hpos, hneg⟩
    rw [Finset.mem_sdiff] at hτ
    obtain ⟨x₁, hx₁S, hx₁⟩ := mem_orthantSignPatterns_iff.mp hpos
    obtain ⟨x₂, hx₂S, hx₂⟩ := mem_orthantSignPatterns_iff.mp hneg
    have h1_last : 0 < x₁ (Fin.last m) := by
      have := hx₁ (Fin.last m); simpa [snocBool] using this
    have h2_last : x₂ (Fin.last m) < 0 := by
      have := hx₂ (Fin.last m); simpa [snocBool] using this
    let a : ℝ := -x₂ (Fin.last m)
    let b : ℝ := x₁ (Fin.last m)
    have ha : 0 < a := neg_pos.mpr h2_last
    have hb : 0 < b := h1_last
    have hab : 0 < a + b := by linarith
    let x : Fin (m + 1) → ℝ := (a / (a + b)) • x₁ + (b / (a + b)) • x₂
    have hxS : x ∈ S := S.add_mem (S.smul_mem _ hx₁S) (S.smul_mem _ hx₂S)
    have hx_last : x (Fin.last m) = 0 := by
      simp only [x, a, b, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      field_simp [hab.ne']
      ring
    have hx_orth : dropLastLinear m x ∈ StrictOrthant τ := by
      intro j
      have h1j := hx₁ j.castSucc
      have h2j := hx₂ j.castSucc
      simp only [snocBool] at h1j h2j
      simp only [dropLastLinear, LinearMap.coe_mk, AddHom.coe_mk, x, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul]
      have ha' : 0 < a / (a + b) := div_pos ha hab
      have hb' : 0 < b / (a + b) := div_pos hb hab
      cases hτj : τ j <;> simp [hτj] at h1j h2j ⊢ <;> nlinarith
    apply hτ.2
    exact mem_orthantSignPatterns_iff.mpr
      ⟨dropLastLinear m x, ⟨x, ⟨hxS, hx_last⟩, rfl⟩, hx_orth⟩
  let A : Finset (Fin (m + 1) → Bool) :=
    orthantSignPatterns S ∩
      ((orthantSignPatterns T).biUnion fun τ ↦ {snocBool τ true, snocBool τ false})
  let B : Finset (Fin (m + 1) → Bool) :=
    orthantSignPatterns S \
      ((orthantSignPatterns T).biUnion fun τ ↦ {snocBool τ true, snocBool τ false})
  have hcard_split : (orthantSignPatterns S).card = A.card + B.card :=
    (Finset.card_inter_add_card_sdiff _ _).symm
  have hA_le : A.card ≤ 2 * (orthantSignPatterns T).card := by
    calc
      A.card ≤ ((orthantSignPatterns T).biUnion
          fun τ ↦ {snocBool τ true, snocBool τ false}).card :=
        Finset.card_le_card Finset.inter_subset_right
      _ ≤ ∑ τ ∈ orthantSignPatterns T, ({snocBool τ true, snocBool τ false} :
            Finset (Fin (m + 1) → Bool)).card := Finset.card_biUnion_le
      _ ≤ ∑ _ ∈ orthantSignPatterns T, 2 :=
        Finset.sum_le_sum fun τ _ ↦ (Finset.card_insert_le _ _).trans (by simp)
      _ = 2 * (orthantSignPatterns T).card := by simp [mul_comm]
  have hB_le : B.card ≤ (orthantSignPatterns S' \ orthantSignPatterns T).card := by
    refine Finset.card_le_card_of_injOn dropLastBool ?_ ?_
    · intro σ hσ
      have hmem := hsub_single hσ
      rw [Finset.mem_union, Finset.mem_image, Finset.mem_image] at hmem
      rcases hmem with ⟨τ, hτ, rfl⟩ | ⟨τ, hτ, rfl⟩ <;>
        simpa [dropLastBool_snocBool] using hτ
    · intro σ₁ hσ₁ σ₂ hσ₂ hdrop
      have h1 : σ₁ ∈ orthantSignPatterns S := (Finset.mem_sdiff.mp hσ₁).1
      have h2 : σ₂ ∈ orthantSignPatterns S := (Finset.mem_sdiff.mp hσ₂).1
      have hτ : dropLastBool σ₁ ∈ orthantSignPatterns S' \ orthantSignPatterns T := by
        have hmem := hsub_single hσ₁
        rw [Finset.mem_union, Finset.mem_image, Finset.mem_image] at hmem
        rcases hmem with ⟨τ, hτ, rfl⟩ | ⟨τ, hτ, rfl⟩ <;>
          simpa [dropLastBool_snocBool] using hτ
      have hnb := hnot_both (dropLastBool σ₁) hτ
      have h1' : snocBool (dropLastBool σ₁) (σ₁ (Fin.last m)) ∈ orthantSignPatterns S :=
        eq_snocBool_dropLastBool σ₁ ▸ h1
      have h2' : snocBool (dropLastBool σ₁) (σ₂ (Fin.last m)) ∈ orthantSignPatterns S := by
        rw [hdrop]
        exact eq_snocBool_dropLastBool σ₂ ▸ h2
      have hσ₁_eq := eq_snocBool_dropLastBool σ₁
      have hσ₂_eq := eq_snocBool_dropLastBool σ₂
      cases hb₁ : σ₁ (Fin.last m) <;> cases hb₂ : σ₂ (Fin.last m)
      · rw [hσ₁_eq, hσ₂_eq, hdrop, hb₁, hb₂]
      · rw [hb₁] at h1'; rw [hb₂] at h2'; exact (hnb ⟨h2', h1'⟩).elim
      · rw [hb₁] at h1'; rw [hb₂] at h2'; exact (hnb ⟨h1', h2'⟩).elim
      · rw [hσ₁_eq, hσ₂_eq, hdrop, hb₁, hb₂]
  have hsdiff_add : (orthantSignPatterns S' \ orthantSignPatterns T).card +
      (orthantSignPatterns T).card = (orthantSignPatterns S').card :=
    Finset.card_sdiff_add_card_eq_card hT_sub_S'
  change (orthantSignPatterns S).card ≤
    (orthantSignPatterns T).card + (orthantSignPatterns S').card
  omega

end InductionHelpers

/-- **Upper bound in Cover's theorem**: any linear subspace $S \le \mathbb{R}^n$ of dimension
$\dim S \le d$ intersects at most `coverOrthantCount n d` strict orthants. -/
theorem orthantIntersectionCount_le_coverOrthantCount :
    ∀ (n d : ℕ) (S : Submodule ℝ (Fin n → ℝ)),
      Module.finrank ℝ S ≤ d → orthantIntersectionCount S ≤ coverOrthantCount n d
  | 0, d, S, _ => by
      rw [coverOrthantCount_eq_two_pow_of_le (Nat.zero_le d)]
      exact orthantIntersectionCount_le_two_pow S
  | n + 1, 0, S, hS => by
      have hS0 : S = ⊥ := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hS)
      subst hS0
      simp
  | 1, d + 1, S, _ => by
      rw [coverOrthantCount_eq_two_pow_of_le (by omega)]
      exact orthantIntersectionCount_le_two_pow S
  | m + 2, d + 1, S, hS => by
      by_cases hle : S ≤ LinearMap.ker (LinearMap.proj (Fin.last (m + 1)))
      · have hzero : orthantIntersectionCount S = 0 := by
          rw [orthantIntersectionCount, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro σ hσ
          obtain ⟨x, hxS, hxσ⟩ := mem_orthantSignPatterns_iff.mp hσ
          have hx0 : x (Fin.last (m + 1)) = 0 := hle hxS
          have hlast := hxσ (Fin.last (m + 1))
          cases σ (Fin.last (m + 1)) <;> simp [hx0] at hlast
        rw [hzero]
        exact Nat.zero_le _
      · have hex : ∃ v ∈ S, v (Fin.last (m + 1)) ≠ 0 := by
          have hnot : ¬(∀ x ∈ S, x (Fin.last (m + 1)) = 0) := fun h ↦ hle fun x hx ↦ h x hx
          push Not at hnot
          exact hnot
        have hfin_zero := finrank_zeroLastSubmodule_eq hex
        rw [← hfin_zero] at hS
        have hfinT : Module.finrank ℝ
            ((zeroLastSubmodule S).map (dropLastLinear (m + 1))) ≤ d :=
          (Submodule.finrank_map_le _ _).trans (Nat.le_of_add_le_add_right hS)
        have hfinS' : Module.finrank ℝ (S.map (dropLastLinear (m + 1))) ≤ d + 1 :=
          (Submodule.finrank_map_le _ _).trans (hfin_zero ▸ hS)
        have h1 := orthantIntersectionCount_le_coverOrthantCount (m + 1) d
          ((zeroLastSubmodule S).map (dropLastLinear (m + 1))) hfinT
        have h2 := orthantIntersectionCount_le_coverOrthantCount (m + 1) (d + 1)
          (S.map (dropLastLinear (m + 1))) hfinS'
        have hsplit := card_orthantSignPatterns_le_add S
        by_cases hd0 : d = 0
        · subst hd0
          simp only [Nat.zero_add] at h2 ⊢
          rw [coverOrthantCount_one_right (by omega)]
          rw [coverOrthantCount_zero_right (m + 1) (by omega)] at h1
          rw [coverOrthantCount_one_right (by omega)] at h2
          omega
        · have hd1 : 1 ≤ d := by omega
          have hrec := coverOrthantCount_succ_succ (n := m + 1) (d := d) (by omega) hd1
          rw [show m + 1 + 1 = m + 2 by omega] at hrec
          omega

/-- A linear subspace $S \le \mathbb{R}^n$ is in **general position** with respect to the
coordinate axes if every nonzero vector $x \in S$ has strictly fewer than $\dim S$ zero
coordinates. -/
def SubspaceInGeneralPosition {n : ℕ} (S : Submodule ℝ (Fin n → ℝ)) : Prop :=
  ∀ x ∈ S, x ≠ 0 → ∀ Z : Finset (Fin n), (∀ j ∈ Z, x j = 0) → Z.card < Module.finrank ℝ S

lemma subspaceInGeneralPosition_def {n : ℕ} (S : Submodule ℝ (Fin n → ℝ)) :
    SubspaceInGeneralPosition S ↔
      ∀ x ∈ S, x ≠ 0 → ∀ Z : Finset (Fin n), (∀ j ∈ Z, x j = 0) → Z.card < Module.finrank ℝ S :=
  Iff.rfl

/-- An $n \times d$ real matrix $V$ has rows in **general position** if every $d \times d$
submatrix of $V$ is nonsingular (i.e. every $d$-element subset of rows is linearly independent). -/
def MatrixRowsInGeneralPosition {n d : ℕ} (V : Matrix (Fin n) (Fin d) ℝ) : Prop :=
  ∀ r : Fin d → Fin n, Function.Injective r → (V.submatrix r id).det ≠ 0

lemma matrixRowsInGeneralPosition_def {n d : ℕ} (V : Matrix (Fin n) (Fin d) ℝ) :
    MatrixRowsInGeneralPosition V ↔
      ∀ r : Fin d → Fin n, Function.Injective r → (V.submatrix r id).det ≠ 0 :=
  Iff.rfl

section GeneralPositionHelpers

private lemma exists_nonzero_mem_with_zeros {n : ℕ} (S : Submodule ℝ (Fin n → ℝ))
    (Z : Finset (Fin n)) (hZ : Z.card < Module.finrank ℝ S) :
    ∃ x ∈ S, x ≠ 0 ∧ ∀ j ∈ Z, x j = 0 := by
  let f : S →ₗ[ℝ] (Z → ℝ) :=
    { toFun := fun x j ↦ x.val j.val
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hker_ne : LinearMap.ker f ≠ ⊥ := by
    intro hker
    have hrk := LinearMap.finrank_range_add_finrank_ker f
    rw [hker, finrank_bot, add_zero] at hrk
    have hle : Module.finrank ℝ (LinearMap.range f) ≤ Module.finrank ℝ (Z → ℝ) :=
      Submodule.finrank_le _
    rw [Module.finrank_pi, Fintype.card_coe] at hle
    omega
  obtain ⟨⟨x, hxS⟩, hmem, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  refine ⟨x, hxS, fun h0 ↦ hne (Subtype.ext h0), fun j hj ↦ ?_⟩
  exact congr_fun hmem ⟨j, hj⟩

private lemma card_orthantSignPatterns_eq_add_of_exists_last_ne {m : ℕ}
    {S : Submodule ℝ (Fin (m + 1) → ℝ)}
    (hex : ∃ v ∈ S, v (Fin.last m) ≠ 0) :
    orthantIntersectionCount S =
      orthantIntersectionCount ((zeroLastSubmodule S).map (dropLastLinear m)) +
        orthantIntersectionCount (S.map (dropLastLinear m)) := by
  classical
  let T : Submodule ℝ (Fin m → ℝ) := (zeroLastSubmodule S).map (dropLastLinear m)
  let S' : Submodule ℝ (Fin m → ℝ) := S.map (dropLastLinear m)
  refine le_antisymm (card_orthantSignPatterns_le_add S) ?_
  obtain ⟨v, hvS, hv0⟩ := hex
  have hT_both : ∀ τ ∈ orthantSignPatterns T,
      snocBool τ true ∈ orthantSignPatterns S ∧ snocBool τ false ∈ orthantSignPatterns S := by
    intro τ hτ
    obtain ⟨y, ⟨x₀, hx₀, rfl⟩, hyτ⟩ := mem_orthantSignPatterns_iff.mp hτ
    have hx₀S : x₀ ∈ S := hx₀.1
    have hx₀_last : x₀ (Fin.last m) = 0 := hx₀.2
    let δ : ℝ := 1 / (1 + ∑ j : Fin m, (|v j.castSucc| / |x₀ j.castSucc|))
    have hδ_pos : 0 < δ := by
      have hnn : 0 ≤ ∑ j : Fin m, (|v j.castSucc| / |x₀ j.castSucc|) :=
        Finset.sum_nonneg fun _ _ ↦ by positivity
      dsimp [δ]; positivity
    have hpert : ∀ (s : ℝ) (j : Fin m), |s| ≤ δ →
        |s * v j.castSucc| < |x₀ j.castSucc| := by
      intro s j hs
      have hxj_ne : x₀ j.castSucc ≠ 0 := by
        have := hyτ j
        cases hτj : τ j <;> simp [hτj, dropLastLinear] at this <;> linarith
      have hxj_pos : 0 < |x₀ j.castSucc| := abs_pos.mpr hxj_ne
      have hsum_nn : 0 ≤ ∑ k : Fin m, (|v k.castSucc| / |x₀ k.castSucc|) :=
        Finset.sum_nonneg fun _ _ ↦ by positivity
      have hterm : |v j.castSucc| / |x₀ j.castSucc| ≤
          ∑ k : Fin m, (|v k.castSucc| / |x₀ k.castSucc|) :=
        Finset.single_le_sum
          (f := fun k : Fin m ↦ |v k.castSucc| / |x₀ k.castSucc|)
          (fun _ _ ↦ by positivity) (Finset.mem_univ j)
      have hden_gt : |v j.castSucc| / |x₀ j.castSucc| <
          1 + ∑ k : Fin m, (|v k.castSucc| / |x₀ k.castSucc|) := by linarith
      have hden_pos : 0 < 1 + ∑ k : Fin m, (|v k.castSucc| / |x₀ k.castSucc|) := by linarith
      have hδ_lt : δ * (|v j.castSucc| / |x₀ j.castSucc|) < 1 := by
        dsimp [δ]
        rw [one_div_mul_eq_div, div_lt_one hden_pos]
        exact hden_gt
      calc
        |s * v j.castSucc| = |s| * |v j.castSucc| := abs_mul _ _
        _ ≤ δ * |v j.castSucc| := mul_le_mul_of_nonneg_right hs (abs_nonneg _)
        _ = (δ * (|v j.castSucc| / |x₀ j.castSucc|)) * |x₀ j.castSucc| := by
            field_simp [hxj_pos.ne']
        _ < 1 * |x₀ j.castSucc| := mul_lt_mul_of_pos_right hδ_lt hxj_pos
        _ = |x₀ j.castSucc| := one_mul _
    have hsign_pert : ∀ (s : ℝ), |s| ≤ δ → s * v (Fin.last m) ≠ 0 →
        snocBool τ (decide (0 < s * v (Fin.last m))) ∈ orthantSignPatterns S := by
      intro s hs hslast
      rw [mem_orthantSignPatterns_iff]
      refine ⟨x₀ + s • v, S.add_mem hx₀S (S.smul_mem s hvS), fun j ↦ ?_⟩
      refine Fin.lastCases ?_ ?_ j
      · simp only [snocBool, Fin.snoc_last, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hx₀_last,
          zero_add, decide_eq_true_eq]
        split_ifs with h
        · exact h
        · exact lt_of_le_of_ne (not_lt.mp h) hslast
      · intro i
        have hi := hyτ i
        have hbi := abs_lt.mp (hpert s i hs)
        simp only [snocBool, Fin.snoc_castSucc, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        cases hτi : τ i
        · simp only [hτi, Bool.false_eq_true, ↓reduceIte, dropLastLinear, LinearMap.coe_mk,
            AddHom.coe_mk] at hi ⊢
          rw [abs_of_neg hi] at hbi
          linarith [hbi.2]
        · simp only [hτi, ↓reduceIte, dropLastLinear, LinearMap.coe_mk, AddHom.coe_mk] at hi ⊢
          rw [abs_of_pos hi] at hbi
          linarith [hbi.1]
    have hpos_v := hsign_pert (if 0 < v (Fin.last m) then δ else -δ)
      (by split_ifs <;> simp [abs_of_pos hδ_pos])
      (by split_ifs <;> simp [hv0, hδ_pos.ne'])
    have hneg_v := hsign_pert (if 0 < v (Fin.last m) then -δ else δ)
      (by split_ifs <;> simp [abs_of_pos hδ_pos])
      (by split_ifs <;> simp [hv0, hδ_pos.ne'])
    constructor
    · have htrue : decide (0 < (if 0 < v (Fin.last m) then δ else -δ) * v (Fin.last m)) = true := by
        rw [decide_eq_true_eq]
        split_ifs with hv
        · exact mul_pos hδ_pos hv
        · exact mul_pos_of_neg_of_neg (neg_lt_zero.mpr hδ_pos)
            (lt_of_le_of_ne (not_lt.mp hv) hv0)
      rwa [htrue] at hpos_v
    · have hfalse : decide (0 < (if 0 < v (Fin.last m) then -δ else δ) * v (Fin.last m)) =
          false := by
        rw [decide_eq_false_iff_not, not_lt]
        split_ifs with hv
        · exact (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hδ_pos) hv).le
        · exact (mul_neg_of_pos_of_neg hδ_pos (lt_of_le_of_ne (not_lt.mp hv) hv0)).le
      rwa [hfalse] at hneg_v
  have hS'_lift : ∀ τ ∈ orthantSignPatterns S',
      snocBool τ true ∈ orthantSignPatterns S ∨ snocBool τ false ∈ orthantSignPatterns S := by
    intro τ hτ
    obtain ⟨y, ⟨x, hxS, rfl⟩, hyτ⟩ := mem_orthantSignPatterns_iff.mp hτ
    by_cases hx_last : x (Fin.last m) = 0
    · have hτT : τ ∈ orthantSignPatterns T :=
        mem_orthantSignPatterns_iff.mpr
          ⟨dropLastLinear m x, ⟨x, ⟨hxS, hx_last⟩, rfl⟩, hyτ⟩
      exact Or.inl (hT_both τ hτT).1
    · have hx_all : ∀ j : Fin (m + 1), x j ≠ 0 := fun j ↦ by
        refine Fin.lastCases hx_last (fun i ↦ ?_) j
        have hi := hyτ i
        cases hτi : τ i <;> simp [hτi, dropLastLinear] at hi <;> linarith
      have hx_orth := mem_strictOrthant_signPatternOfVec hx_all
      have hdrop : dropLastBool (signPatternOfVec x) = τ := by
        ext i
        have hi := hyτ i
        simp only [dropLastBool, signPatternOfVec]
        cases hτi : τ i <;> simp [hτi, dropLastLinear] at hi ⊢ <;> linarith
      have hmem : signPatternOfVec x ∈ orthantSignPatterns S :=
        mem_orthantSignPatterns_iff.mpr ⟨x, hxS, hx_orth⟩
      rw [eq_snocBool_dropLastBool (signPatternOfVec x), hdrop] at hmem
      cases hlast : signPatternOfVec x (Fin.last m)
      · rw [hlast] at hmem; exact Or.inr hmem
      · rw [hlast] at hmem; exact Or.inl hmem
  let A : Finset (Fin (m + 1) → Bool) :=
    (orthantSignPatterns T).biUnion fun τ ↦ {snocBool τ true, snocBool τ false}
  let B : Finset (Fin (m + 1) → Bool) :=
    (orthantSignPatterns S' \ orthantSignPatterns T).image
      (fun τ ↦ if snocBool τ true ∈ orthantSignPatterns S then snocBool τ true
        else snocBool τ false)
  have hAB_disj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro σ hσA hσB
    rw [Finset.mem_biUnion] at hσA
    obtain ⟨τ₁, hτ₁, hσ_pair⟩ := hσA
    rw [Finset.mem_image] at hσB
    obtain ⟨τ₂, hτ₂, hσ_choice⟩ := hσB
    have hdrop1 : dropLastBool σ = τ₁ := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hσ_pair
      rcases hσ_pair with rfl | rfl <;> exact dropLastBool_snocBool _ _
    have hdrop2 : dropLastBool σ = τ₂ := by
      rw [← hσ_choice]
      split_ifs <;> exact dropLastBool_snocBool _ _
    exact (Finset.mem_sdiff.mp hτ₂).2 (hdrop2 ▸ hdrop1 ▸ hτ₁)
  have hAB_sub : A ∪ B ⊆ orthantSignPatterns S := by
    intro σ hσ
    rw [Finset.mem_union] at hσ
    rcases hσ with hσA | hσB
    · rw [Finset.mem_biUnion] at hσA
      obtain ⟨τ, hτ, hσ_pair⟩ := hσA
      simp only [Finset.mem_insert, Finset.mem_singleton] at hσ_pair
      rcases hσ_pair with rfl | rfl
      · exact (hT_both τ hτ).1
      · exact (hT_both τ hτ).2
    · rw [Finset.mem_image] at hσB
      obtain ⟨τ, hτ, rfl⟩ := hσB
      split_ifs with htrue
      · exact htrue
      · exact (hS'_lift τ (Finset.mem_sdiff.mp hτ).1).resolve_left htrue
  have hA_card : A.card = 2 * (orthantSignPatterns T).card := by
    rw [Finset.card_biUnion]
    · have hpair : ∀ τ ∈ orthantSignPatterns T,
          ({snocBool τ true, snocBool τ false} : Finset (Fin (m + 1) → Bool)).card = 2 := by
        intro τ _
        rw [Finset.card_pair]
        intro heq
        have h0 := congr_fun heq (Fin.last m)
        simp [snocBool] at h0
      rw [Finset.sum_congr rfl hpair]
      simp [mul_comm]
    · intro τ₁ _ τ₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro σ h1 h2
      have hd1 : dropLastBool σ = τ₁ := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at h1
        rcases h1 with rfl | rfl <;> exact dropLastBool_snocBool _ _
      have hd2 : dropLastBool σ = τ₂ := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at h2
        rcases h2 with rfl | rfl <;> exact dropLastBool_snocBool _ _
      exact hne (hd1.symm.trans hd2)
  have hB_card : B.card = (orthantSignPatterns S' \ orthantSignPatterns T).card := by
    refine Finset.card_image_of_injOn fun τ₁ _ τ₂ _ heq ↦ ?_
    have hdrop := congr_arg dropLastBool heq
    split_ifs at hdrop <;> simpa [dropLastBool_snocBool] using hdrop
  have hT_sub_S' : orthantSignPatterns T ⊆ orthantSignPatterns S' := by
    intro τ hτ
    obtain ⟨y, ⟨x, hx0, rfl⟩, hyτ⟩ := mem_orthantSignPatterns_iff.mp hτ
    exact mem_orthantSignPatterns_iff.mpr ⟨dropLastLinear m x, ⟨x, hx0.1, rfl⟩, hyτ⟩
  have hsdiff_add : (orthantSignPatterns S' \ orthantSignPatterns T).card +
      (orthantSignPatterns T).card = (orthantSignPatterns S').card :=
    Finset.card_sdiff_add_card_eq_card hT_sub_S'
  have hle_union := Finset.card_le_card hAB_sub
  rw [Finset.card_union_of_disjoint hAB_disj, hA_card, hB_card] at hle_union
  change (orthantSignPatterns T).card + (orthantSignPatterns S').card ≤
    (orthantSignPatterns S).card
  omega

end GeneralPositionHelpers

/-- **Equality in Cover's theorem under general position**: if $S \le \mathbb{R}^n$ has
dimension $d$ ($1 \le d \le n$) and `SubspaceInGeneralPosition S`, then $S$ intersects the
maximum `coverOrthantCount n d` orthant interiors. -/
theorem orthantIntersectionCount_eq_coverOrthantCount_of_subspaceInGeneralPosition :
    ∀ (n d : ℕ) (S : Submodule ℝ (Fin n → ℝ)),
      1 ≤ d → d ≤ n → Module.finrank ℝ S = d → SubspaceInGeneralPosition S →
      orthantIntersectionCount S = coverOrthantCount n d
  | 0, _, _, _, hdn, _, _ => by omega
  | 1, d, S, hd, hdn, hfin, _ => by
      have hd1 : d = 1 := by omega
      subst hd1
      have htop : S = ⊤ := Submodule.eq_top_of_finrank_eq (by simpa using hfin)
      subst htop
      rw [orthantIntersectionCount_top, coverOrthantCount_eq_two_pow_of_le le_rfl]
  | m + 2, 1, S, _, _, hfin, hgp => by
      rw [coverOrthantCount_one_right (by omega)]
      have hne_bot : S ≠ ⊥ := by rintro rfl; simp at hfin
      obtain ⟨v, hvS, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
      have hv_all : ∀ j : Fin (m + 2), v j ≠ 0 := by
        intro j hj0
        have hlt := hgp v hvS hv0 {j} (fun i hi ↦ by rw [Finset.mem_singleton.mp hi]; exact hj0)
        rw [hfin, Finset.card_singleton] at hlt
        omega
      let σ₁ : Fin (m + 2) → Bool := signPatternOfVec v
      let σ₂ : Fin (m + 2) → Bool := signPatternOfVec (-v)
      have hall : orthantSignPatterns S = {σ₁, σ₂} := by
        ext σ
        simp only [mem_orthantSignPatterns_iff, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨x, hxS, hxσ⟩
          have hspan : Submodule.span ℝ {v} = S :=
            Submodule.eq_of_le_of_finrank_eq
              (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvS))
              (by rw [finrank_span_singleton hv0, hfin])
          rw [← hspan, Submodule.mem_span_singleton] at hxS
          obtain ⟨c, rfl⟩ := hxS
          rcases lt_trichotomy c 0 with hc | rfl | hc
          · right
            have heq : (c • v) = (-c) • (-v) := by ext j; simp
            rw [heq] at hxσ
            have hc' : 0 < -c := neg_pos.mpr hc
            have hsame : signPatternOfVec ((-c) • (-v)) = signPatternOfVec (-v) := by
              ext j
              simp only [signPatternOfVec, Pi.smul_apply, smul_eq_mul, decide_eq_decide]
              exact mul_pos_iff_of_pos_left hc'
            exact (signPatternOfVec_eq_of_mem_strictOrthant hxσ).symm.trans hsame
          · exfalso
            have h0 := hxσ ⟨0, by omega⟩
            cases σ ⟨0, by omega⟩ <;> simp at h0
          · left
            have hsame : signPatternOfVec (c • v) = signPatternOfVec v := by
              ext j
              simp only [signPatternOfVec, Pi.smul_apply, smul_eq_mul, decide_eq_decide]
              exact mul_pos_iff_of_pos_left hc
            exact (signPatternOfVec_eq_of_mem_strictOrthant hxσ).symm.trans hsame
        · rintro (rfl | rfl)
          · exact ⟨v, hvS, mem_strictOrthant_signPatternOfVec hv_all⟩
          · exact ⟨-v, S.neg_mem hvS,
              mem_strictOrthant_signPatternOfVec fun j ↦ neg_ne_zero.mpr (hv_all j)⟩
      rw [orthantIntersectionCount, hall, Finset.card_pair]
      intro heq
      have h0 := congr_fun heq ⟨0, by omega⟩
      simp only [σ₁, σ₂, signPatternOfVec, Pi.neg_apply, decide_eq_decide] at h0
      have hv0_0 := hv_all ⟨0, by omega⟩
      rcases lt_or_gt_of_ne hv0_0 with hlt | hgt
      · have : ¬(0 < v ⟨0, by omega⟩) := not_lt.mpr hlt.le
        have : 0 < -v ⟨0, by omega⟩ := neg_pos.mpr hlt
        tauto
      · have : ¬(0 < -v ⟨0, by omega⟩) := not_lt.mpr (neg_nonpos.mpr hgt.le)
        tauto
  | m + 2, d + 2, S, _, hdn, hfin, hgp => by
      by_cases heq_top : d + 2 = m + 2
      · have htop : S = ⊤ := Submodule.eq_top_of_finrank_eq
          (by rw [hfin, heq_top, Module.finrank_pi, Fintype.card_fin])
        subst htop
        rw [orthantIntersectionCount_top, coverOrthantCount_eq_two_pow_of_le (by omega)]
      · have hlt_top : d + 2 ≤ m + 1 := by omega
        have hex_last : ∃ v ∈ S, v (Fin.last (m + 1)) ≠ 0 := by
          by_contra hno
          push Not at hno
          have hcard_le : d + 1 ≤
              ((Finset.univ : Finset (Fin (m + 2))).erase (Fin.last (m + 1))).card := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
            omega
          obtain ⟨Z, hZ_sub, hZ_card⟩ := Finset.exists_subset_card_eq hcard_le
          obtain ⟨x, hxS, hx0, hxZ⟩ := exists_nonzero_mem_with_zeros S Z (by omega)
          have hlast_not : Fin.last (m + 1) ∉ Z := fun hmem ↦
            (Finset.mem_erase.mp (hZ_sub hmem)).1 rfl
          have hlt := hgp x hxS hx0 (insert (Fin.last (m + 1)) Z) fun j hj ↦ by
            rcases Finset.mem_insert.mp hj with rfl | hjZ
            · exact hno x hxS
            · exact hxZ j hjZ
          rw [Finset.card_insert_of_notMem hlast_not, hZ_card, hfin] at hlt
          omega
        let T : Submodule ℝ (Fin (m + 1) → ℝ) :=
          (zeroLastSubmodule S).map (dropLastLinear (m + 1))
        let S' : Submodule ℝ (Fin (m + 1) → ℝ) :=
          S.map (dropLastLinear (m + 1))
        have hdrop_zero_inj : ∀ x ∈ zeroLastSubmodule S,
            dropLastLinear (m + 1) x = 0 → x = 0 := by
          intro x hx hdrop
          ext j
          refine Fin.lastCases hx.2 (fun i ↦ congr_fun hdrop i) j
        have hfinT : Module.finrank ℝ T = d + 1 := by
          have hlin := LinearEquiv.finrank_eq
            (LinearEquiv.ofInjective
              ((dropLastLinear (m + 1)).comp (zeroLastSubmodule S).subtype)
              (fun a b hab ↦ Subtype.ext (sub_eq_zero.mp
                (hdrop_zero_inj (a.val -
                    b.val) ((zeroLastSubmodule S).sub_mem a.property b.property)
                  (by rw [map_sub, sub_eq_zero]; exact hab)))))
          have hrange_eq : LinearMap.range
              ((dropLastLinear (m + 1)).comp (zeroLastSubmodule S).subtype) = T := by
            ext y
            simp [T, Submodule.mem_map]
          have hfin_zero := finrank_zeroLastSubmodule_eq hex_last
          rw [hfin] at hfin_zero
          rw [← hrange_eq, ← hlin]
          omega
        have hgpT : SubspaceInGeneralPosition T := by
          intro y hy hy0 Z hZy
          obtain ⟨x, hx0, rfl⟩ := hy
          have hx_ne : x ≠ 0 := fun h ↦ hy0 (by simp [h])
          let Z' : Finset (Fin (m + 2)) :=
            insert (Fin.last (m + 1)) (Z.image Fin.castSucc)
          have hlast_not : Fin.last (m + 1) ∉ Z.image Fin.castSucc := by
            rw [Finset.mem_image]
            rintro ⟨i, _, hi⟩
            exact Fin.castSucc_ne_last i hi
          have hZ'_card : Z'.card = Z.card + 1 := by
            rw [Finset.card_insert_of_notMem hlast_not,
              Finset.card_image_of_injective _ (Fin.castSucc_injective _)]
          have hlt := hgp x hx0.1 hx_ne Z' fun j hj ↦ by
            rcases Finset.mem_insert.mp hj with rfl | hjimg
            · exact hx0.2
            · rw [Finset.mem_image] at hjimg
              obtain ⟨i, hiZ, rfl⟩ := hjimg
              exact hZy i hiZ
          rw [hZ'_card, hfin] at hlt
          omega
        have hdrop_S_inj : ∀ x ∈ S, dropLastLinear (m + 1) x = 0 → x = 0 := by
          intro x hxS hdrop
          by_contra hx0
          let Z : Finset (Fin (m + 2)) :=
            (Finset.univ : Finset (Fin (m + 1))).image Fin.castSucc
          have hZ_card : Z.card = m + 1 := by
            rw [Finset.card_image_of_injective _ (Fin.castSucc_injective _), Finset.card_fin]
          have hlt := hgp x hxS hx0 Z fun j hj ↦ by
            rw [Finset.mem_image] at hj
            obtain ⟨i, _, rfl⟩ := hj
            exact congr_fun hdrop i
          rw [hZ_card, hfin] at hlt
          omega
        have hfinS' : Module.finrank ℝ S' = d + 2 := by
          have hlin := LinearEquiv.finrank_eq
            (LinearEquiv.ofInjective
              ((dropLastLinear (m + 1)).comp S.subtype)
              (fun a b hab ↦ Subtype.ext (sub_eq_zero.mp
                (hdrop_S_inj (a.val - b.val) (S.sub_mem a.property b.property)
                  (by rw [map_sub, sub_eq_zero]; exact hab)))))
          have hrange_eq : LinearMap.range ((dropLastLinear (m + 1)).comp S.subtype) = S' := by
            ext y
            simp [S', Submodule.mem_map]
          rw [← hrange_eq, ← hlin, hfin]
        have hgpS' : SubspaceInGeneralPosition S' := by
          intro y hy hy0 Z hZy
          obtain ⟨x, hxS, rfl⟩ := hy
          have hx_ne : x ≠ 0 := fun h ↦ hy0 (by simp [h])
          let Z' : Finset (Fin (m + 2)) := Z.image Fin.castSucc
          have hZ'_card : Z'.card = Z.card :=
            Finset.card_image_of_injective _ (Fin.castSucc_injective _)
          have hlt := hgp x hxS hx_ne Z' fun j hj ↦ by
            rw [Finset.mem_image] at hj
            obtain ⟨i, hiZ, rfl⟩ := hj
            exact hZy i hiZ
          rw [hZ'_card, hfin] at hlt
          omega
        have hrecT := orthantIntersectionCount_eq_coverOrthantCount_of_subspaceInGeneralPosition
          (m + 1) (d + 1) T (by omega) (by omega) hfinT hgpT
        have hrecS' := orthantIntersectionCount_eq_coverOrthantCount_of_subspaceInGeneralPosition
          (m + 1) (d + 2) S' (by omega) hlt_top hfinS' hgpS'
        have hrec := coverOrthantCount_succ_succ (n := m + 1) (d := d + 1) (by omega) (by omega)
        rw [show m + 1 + 1 = m + 2 by omega] at hrec
        rw [card_orthantSignPatterns_eq_add_of_exists_last_ne hex_last, hrecT, hrecS', ← hrec]

/-- If an $n \times d$ matrix $V$ ($1 \le d \le n$) has rows in general position
(`MatrixRowsInGeneralPosition V`), then its column space $\mathrm{range}(V)$ has dimension $d$
and satisfies `SubspaceInGeneralPosition`. -/
theorem subspaceInGeneralPosition_range_of_matrixRowsInGeneralPosition {n d : ℕ}
    (hdn : d ≤ n) {V : Matrix (Fin n) (Fin d) ℝ}
    (hgp : MatrixRowsInGeneralPosition V) :
    Module.finrank ℝ (LinearMap.range (Matrix.mulVecLin V)) = d ∧
      SubspaceInGeneralPosition (LinearMap.range (Matrix.mulVecLin V)) := by
  have hker : LinearMap.ker (Matrix.mulVecLin V) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro c hc
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hc
    obtain ⟨r, hr_inj⟩ : ∃ r : Fin d → Fin n, Function.Injective r := by
      refine ⟨fun i ↦ ⟨i.val, Nat.lt_of_lt_of_le i.isLt hdn⟩, fun i j hij ↦ ?_⟩
      exact Fin.ext (Fin.mk.inj hij)
    have hsub_mul : (V.submatrix r id).mulVec c = 0 := by
      ext i
      simpa [Matrix.mulVec, dotProduct, Matrix.submatrix_apply] using congr_fun hc (r i)
    exact Matrix.eq_zero_of_mulVec_eq_zero (hgp r hr_inj) hsub_mul
  have hfin : Module.finrank ℝ (LinearMap.range (Matrix.mulVecLin V)) = d := by
    have hrk := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin V)
    rw [hker, finrank_bot, add_zero, Module.finrank_pi, Fintype.card_fin] at hrk
    exact hrk
  refine ⟨hfin, ?_⟩
  intro x hx hx0 Z hZx
  rw [hfin]
  by_contra hle
  push Not at hle
  obtain ⟨Z₀, hZ₀_sub, hZ₀_card⟩ := Finset.exists_subset_card_eq hle
  let e : Fin d ≃ Z₀ := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hZ₀_card])).symm
  let r : Fin d → Fin n := fun i ↦ (e i).val
  have hr_inj : Function.Injective r := fun i j hij ↦ e.injective (Subtype.ext hij)
  obtain ⟨c, rfl⟩ := hx
  change Matrix.mulVec V c ≠ 0 at hx0
  change ∀ j ∈ Z, Matrix.mulVec V c j = 0 at hZx
  have hsub_mul : (V.submatrix r id).mulVec c = 0 := by
    ext i
    have hmem : r i ∈ Z := hZ₀_sub (e i).property
    simpa [Matrix.mulVec, dotProduct, Matrix.submatrix_apply] using hZx (r i) hmem
  have hc0 : c = 0 := Matrix.eq_zero_of_mulVec_eq_zero (hgp r hr_inj) hsub_mul
  exact hx0 (by simp [hc0])

/-- **Cover's theorem**: for all $n, d \in \mathbb{N}$, the maximum attainable number of strict
orthants in $\mathbb{R}^n$ intersected by a linear subspace of dimension at most $d$ equals
`coverOrthantCount n d`. -/
theorem maxOrthantIntersections_eq_coverOrthantCount (n d : ℕ) :
    maxOrthantIntersections n d = coverOrthantCount n d := by
  let S_set : Set ℕ := {k : ℕ | ∃ S : Submodule ℝ (Fin n → ℝ),
    Module.finrank ℝ S ≤ d ∧ orthantIntersectionCount S = k}
  have hbdd : BddAbove S_set := ⟨coverOrthantCount n d, by
    rintro k ⟨S, hfin, rfl⟩
    exact orthantIntersectionCount_le_coverOrthantCount n d S hfin⟩
  have hmem_max : coverOrthantCount n d ∈ S_set := by
    by_cases hnd : n ≤ d
    · refine ⟨⊤, ?_, ?_⟩
      · rw [finrank_top, Module.finrank_pi, Fintype.card_fin]
        exact hnd
      · rw [orthantIntersectionCount_top, coverOrthantCount_eq_two_pow_of_le hnd]
    · push Not at hnd
      by_cases hd0 : d = 0
      · subst hd0
        refine ⟨⊥, by simp, ?_⟩
        rw [orthantIntersectionCount_bot n hnd, coverOrthantCount_zero_right n hnd]
      · have hd1 : 1 ≤ d := by omega
        let V : Matrix (Fin n) (Fin d) ℝ := Matrix.of fun j i ↦ (j.val : ℝ) ^ i.val
        have hV_gp : MatrixRowsInGeneralPosition V := by
          intro r hr_inj
          have hsub_eq : V.submatrix r id =
              Matrix.vandermonde (fun i : Fin d ↦ ((r i).val : ℝ)) := by
            ext i j
            simp [V, Matrix.vandermonde_apply]
          rw [hsub_eq, Matrix.det_vandermonde_ne_zero_iff]
          intro i j hij
          exact hr_inj (Fin.ext (Nat.cast_injective hij))
        obtain ⟨hfin, hgp⟩ :=
          subspaceInGeneralPosition_range_of_matrixRowsInGeneralPosition hnd.le hV_gp
        refine ⟨LinearMap.range (Matrix.mulVecLin V), hfin.le, ?_⟩
        exact orthantIntersectionCount_eq_coverOrthantCount_of_subspaceInGeneralPosition
          n d (LinearMap.range (Matrix.mulVecLin V)) hd1 hnd.le hfin hgp
  exact le_antisymm (csSup_le ⟨coverOrthantCount n d, hmem_max⟩ fun k ⟨S, hfin, hk⟩ ↦
    hk ▸ orthantIntersectionCount_le_coverOrthantCount n d S hfin) (le_csSup hbdd hmem_max)

/-- **Closed-form binomial formula for Cover's count**: for $1 \le d \le n$,
$$C(n, d) = 2 \sum_{i=0}^{d-1} \binom{n - 1}{i}.$$ -/
theorem maxOrthantIntersections_eq_two_mul_sum_choose {n d : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n) :
    maxOrthantIntersections n d = 2 * ∑ i ∈ Finset.range d, Nat.choose (n - 1) i := by
  rw [maxOrthantIntersections_eq_coverOrthantCount, coverOrthantCount_eq_two_mul_sum_choose hd hdn]

/-- **Complementary symmetry of Cover's count**: for all $1 \le n$ and $0 \le d \le n$,
$$C(n, d) + C(n, n - d) = 2^n.$$ -/
theorem maxOrthantIntersections_add_maxOrthantIntersections_sub {n d : ℕ}
    (hn : 1 ≤ n) (hdn : d ≤ n) :
    maxOrthantIntersections n d + maxOrthantIntersections n (n - d) = 2 ^ n := by
  rw [maxOrthantIntersections_eq_coverOrthantCount, maxOrthantIntersections_eq_coverOrthantCount]
  by_cases hd0 : d = 0
  · subst hd0
    simp only [Nat.sub_zero]
    rw [coverOrthantCount_zero_right n hn, coverOrthantCount_eq_two_pow_of_le le_rfl,
      zero_add]
  · by_cases hdn_eq : d = n
    · subst hdn_eq
      simp only [Nat.sub_self]
      rw [coverOrthantCount_eq_two_pow_of_le le_rfl, coverOrthantCount_zero_right d hn,
        add_zero]
    · have hd1 : 1 ≤ d := by omega
      have hnd1 : 1 ≤ n - d := by omega
      rw [coverOrthantCount_eq_two_mul_sum_choose hd1 hdn,
        coverOrthantCount_eq_two_mul_sum_choose hnd1 (Nat.sub_le n d)]
      have hm : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
      obtain ⟨m, rfl⟩ := hm
      simp only [Nat.add_sub_cancel]
      have hsub_eq : m + 1 - d = (m - d) + 1 := by omega
      rw [hsub_eq]
      have hsymm : ∑ i ∈ Finset.range (m - d + 1), Nat.choose m i =
          ∑ i ∈ Finset.range (m - d + 1), Nat.choose m (m - i) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have him : i ≤ m := by have := Finset.mem_range.mp hi; omega
        exact (Nat.choose_symm him).symm
      rw [hsymm]
      have hbij : ∑ i ∈ Finset.range (m - d + 1), Nat.choose m (m - i) =
          ∑ j ∈ Finset.Ico d (m + 1), Nat.choose m j := by
        refine Finset.sum_bij (fun i _ ↦ m - i) ?_ ?_ ?_ ?_
        · intro i hi
          have := Finset.mem_range.mp hi
          rw [Finset.mem_Ico]; omega
        · intro i₁ hi₁ i₂ hi₂ heq
          have := Finset.mem_range.mp hi₁
          have := Finset.mem_range.mp hi₂
          omega
        · intro j hj
          rw [Finset.mem_Ico] at hj
          refine ⟨m - j, Finset.mem_range.mpr (by omega), by omega⟩
        · intro _ _; rfl
      rw [hbij]
      have hpart : ∑ i ∈ Finset.range d, Nat.choose m i +
          ∑ j ∈ Finset.Ico d (m + 1), Nat.choose m j =
          ∑ i ∈ Finset.range (m + 1), Nat.choose m i := by
        have hdisj : Disjoint (Finset.range d) (Finset.Ico d (m + 1)) := by
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          rw [Finset.mem_range] at hx1
          rw [Finset.mem_Ico] at hx2
          omega
        have hunion : Finset.range d ∪ Finset.Ico d (m + 1) = Finset.range (m + 1) := by
          ext x
          simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
          omega
        rw [← Finset.sum_union hdisj, hunion]
      have htotal := Nat.sum_range_choose m
      have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
      linarith

/-- **Half-space symmetry at $n = 2d$**: for all $d \ge 1$,
$$C(2d, d) = 2^{2d - 1}.$$ -/
theorem maxOrthantIntersections_two_mul {d : ℕ} (hd : 1 ≤ d) :
    maxOrthantIntersections (2 * d) d = 2 ^ (2 * d - 1) := by
  have hsym := maxOrthantIntersections_add_maxOrthantIntersections_sub
    (n := 2 * d) (d := d) (by omega) (by omega)
  have hsub : 2 * d - d = d := by omega
  rw [hsub] at hsym
  have hpow : 2 ^ (2 * d) = 2 * 2 ^ (2 * d - 1) := by
    have hm : ∃ m : ℕ, 2 * d = m + 1 := ⟨2 * d - 1, by omega⟩
    obtain ⟨m, hm_eq⟩ := hm
    rw [hm_eq, Nat.add_sub_cancel, pow_succ']
  omega

/-- **Attainment of Cover's bound by general-position subspaces**: if $S \le \mathbb{R}^n$ has
dimension $d$ ($1 \le d \le n$) and `SubspaceInGeneralPosition S`, then $S$ intersects the
maximum $C(n, d) = \mathrm{maxOrthantIntersections}\ n\ d$ orthant interiors. -/
theorem orthantIntersectionCount_eq_max_of_subspaceInGeneralPosition {n d : ℕ}
    (hd : 1 ≤ d) (hdn : d ≤ n) {S : Submodule ℝ (Fin n → ℝ)}
    (hfin : Module.finrank ℝ S = d) (hgp : SubspaceInGeneralPosition S) :
    orthantIntersectionCount S = maxOrthantIntersections n d := by
  rw [maxOrthantIntersections_eq_coverOrthantCount]
  exact orthantIntersectionCount_eq_coverOrthantCount_of_subspaceInGeneralPosition
    n d S hd hdn hfin hgp

/-- **Attainment of Cover's bound by general-position matrices**: if $V \in \mathbb{R}^{n \times d}$
($1 \le d \le n$) has all $d \times d$ submatrices nonsingular, then $\mathrm{range}(V)$
intersects the maximum $C(n, d)$ orthant interiors. -/
theorem orthantIntersectionCount_range_eq_max_of_matrixRowsInGeneralPosition {n d : ℕ}
    (hd : 1 ≤ d) (hdn : d ≤ n) {V : Matrix (Fin n) (Fin d) ℝ}
    (hgp : MatrixRowsInGeneralPosition V) :
    orthantIntersectionCount (LinearMap.range (Matrix.mulVecLin V)) =
      maxOrthantIntersections n d := by
  obtain ⟨hfin, hsub_gp⟩ :=
    subspaceInGeneralPosition_range_of_matrixRowsInGeneralPosition hdn hgp
  rw [maxOrthantIntersections_eq_coverOrthantCount]
  exact orthantIntersectionCount_eq_coverOrthantCount_of_subspaceInGeneralPosition
    n d (LinearMap.range (Matrix.mulVecLin V)) hd hdn hfin hsub_gp

/-- **Hyperplane characterization**: a hyperplane $H \le \mathbb{R}^n$ ($n \ge 2$,
$\dim H = n - 1$) that contains none of the standard basis vectors $e_j$ intersects the maximum
$C(n, n - 1) = 2^n - 2$ orthant interiors. -/
theorem orthantIntersectionCount_hyperplane_eq_max {n : ℕ} (hn : 2 ≤ n)
    {H : Submodule ℝ (Fin n → ℝ)} (hfin : Module.finrank ℝ H = n - 1)
    (haxis : ∀ j : Fin n, Pi.single j (1 : ℝ) ∉ H) :
    orthantIntersectionCount H = maxOrthantIntersections n (n - 1) := by
  rw [maxOrthantIntersections_eq_coverOrthantCount]
  refine orthantIntersectionCount_eq_coverOrthantCount_of_subspaceInGeneralPosition
    n (n - 1) H (by omega) (by omega) hfin ?_
  intro x hx hx0 Z hZx
  rw [hfin]
  by_contra hle
  push Not at hle
  obtain ⟨Z₀, hZ₀_sub, hZ₀_card⟩ := Finset.exists_subset_card_eq hle
  have hcompl_card : (Finset.univ \ Z₀).card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ Z₀), Finset.card_fin, hZ₀_card]
    omega
  obtain ⟨j₀, hj₀_eq⟩ := Finset.card_eq_one.mp hcompl_card
  have hsingle : x = x j₀ • Pi.single j₀ (1 : ℝ) := by
    ext j
    by_cases hjj₀ : j = j₀
    · subst hjj₀; simp
    · have hj_not_sdiff : j ∉ Finset.univ \ Z₀ := by
        rw [hj₀_eq, Finset.mem_singleton]; exact hjj₀
      have hjZ₀ : j ∈ Z₀ := by
        by_contra hnot
        exact hj_not_sdiff (Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hnot⟩)
      simp [Pi.single_eq_of_ne hjj₀, hZx j (hZ₀_sub hjZ₀)]
  have hxj₀ : x j₀ ≠ 0 := fun h0 ↦ hx0 (by rw [hsingle, h0, zero_smul])
  have he_mem : Pi.single j₀ (1 : ℝ) ∈ H := by
    have hsmul := H.smul_mem (x j₀)⁻¹ hx
    have hscale : (x j₀)⁻¹ • x = Pi.single j₀ (1 : ℝ) := by
      conv_lhs => arg 2; rw [hsingle]
      rw [smul_smul, inv_mul_cancel₀ hxj₀, one_smul]
    rwa [hscale] at hsmul
  exact haxis j₀ he_mem

end SubspaceIntersections

end Geometry
