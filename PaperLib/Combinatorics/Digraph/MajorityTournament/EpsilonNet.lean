module

public import PaperLib.Combinatorics.SetFamily.HausslerPacking
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Geometry.Convex.ConvexSpace.Defs

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Haussler–Welzl $\varepsilon$-Net Theorem for Set Families of Bounded VC-Dimension

This module formalizes **$\varepsilon$-nets** for finite set families with respect to finitely
supported probability distributions `p : Convexity.StdSimplex ℝ V` and proves the **Haussler–Welzl
$\varepsilon$-net theorem** unconditionally under standard Lean axioms using purely finite sums
(without `MeasureTheory`):

1. **$\varepsilon$-nets (`PaperLib.Finset.IsEpsilonNet`)**: `H` is an $\varepsilon$-net for `𝒜`
   under `p` if `(A ∩ H).Nonempty` for every `A ∈ 𝒜` with `ε ≤ ∑ u ∈ A, p.weights u`.
2. **Double-sampling and symmetrization (`PaperLib.Finset.exists_isEpsilonNet_card_le_of_bound`)**:
   reduces to `p.weights.support` and combines product-measure Chebyshev concentration, a
   coordinate-swap involution over `Fin m → Bool`, the localized Sauer–Shelah–Perles trace bound
   (`Finset.card_trace_le_sum_of_vcDim_le`), and Haussler's prefix bound
   (`Finset.sum_Iic_choose_le`).
3. **Haussler–Welzl $\varepsilon$-net theorem (`PaperLib.Finset.exists_isEpsilonNet_card_le`)**:
   for every `0 < ε ≤ 1` and `𝒜` with `𝒜.vcDim ≤ d`, there exists an $\varepsilon$-net `H` of
   cardinality at most `Nat.ceil (64 * (max d 1 : ℝ) / ε * (1 + Real.log (1 / ε)))`.
4. **Tight $\varepsilon = 1 / 2$ specialization
   (`PaperLib.Finset.exists_hittingSet_card_le_of_half_weight`)**: any family of VC-dimension at
   most `d` whose sets all have weight at least `1 / 2` admits a hitting set of size at most
   `64 * max d 1`.
5. **Witnesses (`PaperLib.Finset.exists_isEpsilonNet_and_not_fin_three`,
   `PaperLib.Finset.exists_not_isEpsilonNet_univ_zero`)**: positive and negative witnesses on
   `Fin 3`.

## Main declarations

- `PaperLib.Finset.IsEpsilonNet`, `PaperLib.Finset.isEpsilonNet_def`,
  `PaperLib.Finset.isEpsilonNet_iff`, `PaperLib.Finset.IsEpsilonNet.mono_right`,
  `PaperLib.Finset.IsEpsilonNet.mono_left`, `PaperLib.Finset.IsEpsilonNet.anti_eps`,
  `PaperLib.Finset.isEpsilonNet_empty`, `PaperLib.Finset.isEpsilonNet_univ`.
- `PaperLib.Finset.exists_isEpsilonNet_card_le_of_bound`,
  `PaperLib.Finset.exists_isEpsilonNet_card_le`,
  `PaperLib.Finset.exists_hittingSet_card_le_of_half_weight`.
- `PaperLib.Finset.exists_isEpsilonNet_and_not_fin_three`,
  `PaperLib.Finset.exists_not_isEpsilonNet_univ_zero`.

## References

- D. Haussler and E. Welzl, *Epsilon-nets and simplex range queries*, Discrete & Computational
  Geometry (1987), https://doi.org/10.1007/bf02187876.
- N. Sauer, *On the density of families of sets*, Journal of Combinatorial Theory, Series A (1972),
  https://doi.org/10.1016/0097-3165(72)90019-2.
- J. Matoušek, *Lectures on Discrete Geometry*, Springer (2002),
  https://doi.org/10.1007/978-1-4613-0039-7.
- N. Alon and J. H. Spencer, *The Probabilistic Method*, Wiley (2008),
  https://doi.org/10.1002/9780470277331.
* Jiangdong Ai, Xiangjie Yi, *The maximum domination number of $k$-majority tournaments*,
  arXiv:2607.23148 (2026) (source licensed under CC BY 4.0).
-/

open Finset

public section

namespace PaperLib.Finset

/-! ### 1. Epsilon-nets and basic properties -/

section Defs

variable {V : Type*} [DecidableEq V]

/-- A finite subset `H` is an `ε`-net for `𝒜` with respect to `p : Convexity.StdSimplex ℝ V` if
`H` intersects every member `A ∈ 𝒜` of total `p`-weight at least `ε`. -/
@[expose] def IsEpsilonNet (𝒜 : Finset (Finset V)) (p : Convexity.StdSimplex ℝ V) (ε : ℝ)
    (H : Finset V) : Prop :=
  ∀ A ∈ 𝒜, ε ≤ (∑ u ∈ A, p.weights u) → (A ∩ H).Nonempty

/-- Definitional unfolding of `PaperLib.Finset.IsEpsilonNet`. -/
theorem isEpsilonNet_def (𝒜 : Finset (Finset V)) (p : Convexity.StdSimplex ℝ V) (ε : ℝ)
    (H : Finset V) :
    IsEpsilonNet 𝒜 p ε H = (∀ A ∈ 𝒜, ε ≤ (∑ u ∈ A, p.weights u) → (A ∩ H).Nonempty) :=
  rfl

/-- Elementwise characterization of `PaperLib.Finset.IsEpsilonNet`. -/
@[grind =]
theorem isEpsilonNet_iff {𝒜 : Finset (Finset V)} {p : Convexity.StdSimplex ℝ V} {ε : ℝ}
    {H : Finset V} :
    IsEpsilonNet 𝒜 p ε H ↔ ∀ A ∈ 𝒜, ε ≤ (∑ u ∈ A, p.weights u) → (A ∩ H).Nonempty :=
  Iff.rfl

/-- Enlarging the net `H` preserves the `ε`-net property. -/
theorem IsEpsilonNet.mono_right {𝒜 : Finset (Finset V)} {p : Convexity.StdSimplex ℝ V} {ε : ℝ}
    {H₁ H₂ : Finset V} (hH : H₁ ⊆ H₂) (h : IsEpsilonNet 𝒜 p ε H₁) :
    IsEpsilonNet 𝒜 p ε H₂ :=
  fun A hA hμ ↦ (h A hA hμ).mono (inter_subset_inter Subset.rfl hH)

/-- Passing to a subfamily `𝒜₁ ⊆ 𝒜₂` preserves the `ε`-net property. -/
theorem IsEpsilonNet.mono_left {𝒜₁ 𝒜₂ : Finset (Finset V)} {p : Convexity.StdSimplex ℝ V}
    {ε : ℝ} {H : Finset V} (h𝒜 : 𝒜₁ ⊆ 𝒜₂) (h : IsEpsilonNet 𝒜₂ p ε H) :
    IsEpsilonNet 𝒜₁ p ε H :=
  fun A hA hμ ↦ h A (h𝒜 hA) hμ

/-- Increasing the weight threshold `ε₁ ≤ ε₂` preserves the `ε`-net property. -/
theorem IsEpsilonNet.anti_eps {𝒜 : Finset (Finset V)} {p : Convexity.StdSimplex ℝ V}
    {ε₁ ε₂ : ℝ} {H : Finset V} (hε : ε₁ ≤ ε₂) (h : IsEpsilonNet 𝒜 p ε₁ H) :
    IsEpsilonNet 𝒜 p ε₂ H :=
  fun A hA hμ ↦ h A hA (hε.trans hμ)

/-- Every finite set `H` is an `ε`-net for the empty set family. -/
theorem isEpsilonNet_empty (p : Convexity.StdSimplex ℝ V) (ε : ℝ) (H : Finset V) :
    IsEpsilonNet (∅ : Finset (Finset V)) p ε H :=
  fun _ hA ↦ absurd hA (notMem_empty _)

/-- On a finite ground type `V`, `Finset.univ` is an `ε`-net for every family whenever `0 < ε`. -/
theorem isEpsilonNet_univ [Fintype V] (𝒜 : Finset (Finset V)) (p : Convexity.StdSimplex ℝ V)
    {ε : ℝ} (hε : 0 < ε) : IsEpsilonNet 𝒜 p ε univ := by
  intro A _ hμ; rw [inter_univ]
  by_contra hA
  rw [not_nonempty_iff_eq_empty.mp hA, sum_empty] at hμ
  exact (lt_of_lt_of_le hε hμ).false

end Defs

/-! ### 2. Finite product weights and Chebyshev concentration -/

section ProductConcentration

private def tupleWeight {V : Type*} (p : Convexity.StdSimplex ℝ V) (m : ℕ)
    (x : Fin m → V) : ℝ :=
  ∏ i : Fin m, p.weights (x i)

private lemma tupleWeight_nonneg {V : Type*} (p : Convexity.StdSimplex ℝ V) (m : ℕ)
    (x : Fin m → V) : 0 ≤ tupleWeight p m x :=
  prod_nonneg fun _ _ ↦ p.weights_nonneg _

private lemma sum_tupleWeight_mul_prod {V : Type*} [Fintype V]
    (p : Convexity.StdSimplex ℝ V) (m : ℕ) (f : Fin m → V → ℝ) :
    ∑ y : Fin m → V, tupleWeight p m y * ∏ i : Fin m, f i (y i) =
      ∏ i : Fin m, ∑ v : V, p.weights v * f i v := by
  calc
    ∑ y : Fin m → V, (∏ i : Fin m, p.weights (y i)) * ∏ i : Fin m, f i (y i)
        = ∑ y : Fin m → V, ∏ i : Fin m, p.weights (y i) * f i (y i) :=
          sum_congr rfl fun y _ ↦ prod_mul_distrib.symm
    _ = ∏ i : Fin m, ∑ v : V, p.weights v * f i v :=
          (Fintype.prod_sum fun i v ↦ p.weights v * f i v).symm

private lemma sum_tupleWeight_eq_one {V : Type*} [Fintype V]
    (p : Convexity.StdSimplex ℝ V) (m : ℕ) : ∑ x : Fin m → V, tupleWeight p m x = 1 := by
  simpa [p.total_of_fintype] using sum_tupleWeight_mul_prod p m (fun _ _ ↦ 1)

private lemma sum_weights_centered {V : Type*} [Fintype V] [DecidableEq V]
    (p : Convexity.StdSimplex ℝ V) (A : Finset V) :
    ∑ v : V, p.weights v * ((if v ∈ A then (1 : ℝ) else 0) - ∑ u ∈ A, p.weights u) = 0 := by
  simp only [mul_sub, sum_sub_distrib, mul_ite, mul_one, mul_zero, ← sum_mul,
    p.total_of_fintype, one_mul, sum_ite_mem, univ_inter, sub_self]

private lemma sum_weights_centered_sq_le {V : Type*} [Fintype V] [DecidableEq V]
    (p : Convexity.StdSimplex ℝ V) (A : Finset V) :
    ∑ v : V, p.weights v * ((if v ∈ A then (1 : ℝ) else 0) - ∑ u ∈ A, p.weights u) ^ 2 ≤
      ∑ u ∈ A, p.weights u := by
  set μ : ℝ := ∑ u ∈ A, p.weights u
  have hterm : ∀ v : V, p.weights v * ((if v ∈ A then (1 : ℝ) else 0) - μ) ^ 2 =
      (if v ∈ A then p.weights v else 0) - 2 * μ * (if v ∈ A then p.weights v else 0) +
        μ ^ 2 * p.weights v := fun v ↦ by split_ifs <;> ring
  simp_rw [hterm, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_ite_mem, univ_inter,
    p.total_of_fintype, mul_one]
  linarith [sq_nonneg μ]

private lemma sum_tupleWeight_centered_sq_le {V : Type*} [Fintype V] [DecidableEq V]
    (p : Convexity.StdSimplex ℝ V) (m : ℕ) (A : Finset V) :
    ∑ y : Fin m → V, tupleWeight p m y *
        (((#(univ.filter fun i : Fin m ↦ y i ∈ A) : ℕ) : ℝ) -
          (m : ℝ) * ∑ u ∈ A, p.weights u) ^ 2 ≤
      (m : ℝ) * ∑ u ∈ A, p.weights u := by
  set μ : ℝ := ∑ u ∈ A, p.weights u
  let Z : V → ℝ := fun v ↦ (if v ∈ A then (1 : ℝ) else 0) - μ
  have hdiff : ∀ y : Fin m → V,
      (((#(univ.filter fun i : Fin m ↦ y i ∈ A) : ℕ) : ℝ) - (m : ℝ) * μ) ^ 2 =
        ∑ i : Fin m, ∑ j : Fin m, Z (y i) * Z (y j) := fun y ↦ by
    have hcard : ((#(univ.filter fun i : Fin m ↦ y i ∈ A) : ℕ) : ℝ) =
        ∑ i : Fin m, if y i ∈ A then (1 : ℝ) else 0 := by
      rw [card_filter, Nat.cast_sum]; exact sum_congr rfl fun i _ ↦ by split_ifs <;> simp
    have hlin : ((#(univ.filter fun i : Fin m ↦ y i ∈ A) : ℕ) : ℝ) - (m : ℝ) * μ =
        ∑ i : Fin m, Z (y i) := by
      rw [hcard, show (m : ℝ) * μ = ∑ _i : Fin m, μ by simp [Finset.sum_const],
        ← sum_sub_distrib]
    rw [hlin, sq, sum_mul]; exact sum_congr rfl fun i _ ↦ mul_sum _ _ _
  have hterm : ∀ i j : Fin m,
      ∑ y : Fin m → V, tupleWeight p m y * (Z (y i) * Z (y j)) ≤ if i = j then μ else 0 := by
    intro i j
    have hprod : ∀ y : Fin m → V, Z (y i) * Z (y j) = ∏ k : Fin m,
        (if k = i then Z (y k) else 1) * (if k = j then Z (y k) else 1) := fun y ↦ by
      rw [prod_mul_distrib, prod_ite_eq_of_mem' univ i _ (mem_univ i),
        prod_ite_eq_of_mem' univ j _ (mem_univ j)]
    rw [sum_congr rfl fun y _ ↦ by rw [hprod y]]
    rw [sum_tupleWeight_mul_prod p m (fun k v ↦
      (if k = i then Z v else 1) * (if k = j then Z v else 1))]
    by_cases hij : i = j
    · subst hij
      have h1 : ∀ k : Fin m, (∑ v : V, p.weights v *
          ((if k = i then Z v else 1) * (if k = i then Z v else 1))) =
          if k = i then ∑ v : V, p.weights v * Z v ^ 2 else 1 := fun k ↦ by
        by_cases hki : k = i <;> simp [hki, sq, p.total_of_fintype]
      simp_rw [h1, prod_ite_eq_of_mem' univ i _ (mem_univ i)]
      simp only [↓reduceIte]; exact sum_weights_centered_sq_le p A
    · have hzero : (∏ k : Fin m, ∑ v : V, p.weights v *
          ((if k = i then Z v else 1) * (if k = j then Z v else 1))) = 0 := by
        refine prod_eq_zero (mem_univ i) ?_
        simp only [↓reduceIte, hij, mul_one]; exact sum_weights_centered p A
      rw [hzero]; simp [hij]
  calc
    ∑ y : Fin m → V, tupleWeight p m y *
        (((#(univ.filter fun i : Fin m ↦ y i ∈ A) : ℕ) : ℝ) - (m : ℝ) * μ) ^ 2
        = ∑ y : Fin m → V, ∑ i : Fin m, ∑ j : Fin m, tupleWeight p m y * (Z (y i) * Z (y j)) :=
          sum_congr rfl fun y _ ↦ by
            rw [hdiff y, mul_sum]; exact sum_congr rfl fun i _ ↦ mul_sum _ _ _
    _ = ∑ i : Fin m, ∑ j : Fin m, ∑ y : Fin m → V, tupleWeight p m y * (Z (y i) * Z (y j)) := by
          rw [sum_comm]; exact sum_congr rfl fun i _ ↦ sum_comm
    _ ≤ ∑ i : Fin m, ∑ j : Fin m, (if i = j then μ else 0) :=
          sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ hterm i j
    _ = (m : ℝ) * μ := by simp [Finset.sum_const]

private lemma sum_tupleWeight_indicator_ge {V : Type*} [Fintype V] [DecidableEq V]
    (p : Convexity.StdSimplex ℝ V) {m : ℕ} (hm : 1 ≤ m) {ε : ℝ} (hε : 0 < ε)
    (A : Finset V) (hA : ε ≤ ∑ u ∈ A, p.weights u) :
    1 - 4 / ((m : ℝ) * ε) ≤
      ∑ y : Fin m → V, tupleWeight p m y *
        if (m : ℝ) * ε / 2 ≤ (#(univ.filter fun i : Fin m ↦ y i ∈ A) : ℝ)
        then (1 : ℝ) else 0 := by
  set μ : ℝ := ∑ u ∈ A, p.weights u
  let I : (Fin m → V) → ℝ := fun y ↦
    if (m : ℝ) * ε / 2 ≤ (#(univ.filter fun i : Fin m ↦ y i ∈ A) : ℝ) then 1 else 0
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hμ_pos : 0 < μ := lt_of_lt_of_le hε hA
  have hpoint : ∀ y : Fin m → V, ((m : ℝ) * μ / 2) ^ 2 * (1 - I y) ≤
      (((#(univ.filter fun i : Fin m ↦ y i ∈ A) : ℕ) : ℝ) - (m : ℝ) * μ) ^ 2 := fun y ↦ by
    dsimp only [I]; split_ifs with hy
    · simp only [sub_self, mul_zero]; exact sq_nonneg _
    · push Not at hy
      have hy_lt : ((#(univ.filter fun i : Fin m ↦ y i ∈ A) : ℕ) : ℝ) < (m : ℝ) * μ / 2 :=
        lt_of_lt_of_le hy (by nlinarith)
      nlinarith
  have hid : ∑ y : Fin m → V, tupleWeight p m y * (1 - I y) =
      1 - ∑ y : Fin m → V, tupleWeight p m y * I y := by
    simp_rw [mul_sub, mul_one, sum_sub_distrib, sum_tupleWeight_eq_one]
  have hcheb : ((m : ℝ) * μ / 2) ^ 2 * (1 - ∑ y : Fin m → V, tupleWeight p m y * I y) ≤
      (m : ℝ) * μ := by
    rw [← hid, mul_sum]
    calc
      ∑ y : Fin m → V, ((m : ℝ) * μ / 2) ^ 2 * (tupleWeight p m y * (1 - I y))
          = ∑ y : Fin m → V, tupleWeight p m y * (((m : ℝ) * μ / 2) ^ 2 * (1 - I y)) :=
            sum_congr rfl fun y _ ↦ by ring
      _ ≤ ∑ y : Fin m → V, tupleWeight p m y *
            (((#(univ.filter fun i : Fin m ↦ y i ∈ A) : ℕ) : ℝ) - (m : ℝ) * μ) ^ 2 :=
            sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left (hpoint y) (tupleWeight_nonneg p m y)
      _ ≤ (m : ℝ) * μ := sum_tupleWeight_centered_sq_le p m A
  have hdiv : 1 - ∑ y : Fin m → V, tupleWeight p m y * I y ≤
      ((m : ℝ) * μ) / ((m : ℝ) * μ / 2) ^ 2 := (le_div_iff₀' (by positivity)).mpr hcheb
  have hsimp : ((m : ℝ) * μ) / ((m : ℝ) * μ / 2) ^ 2 = 4 / ((m : ℝ) * μ) := by field_simp; ring
  have hle_eps : 4 / ((m : ℝ) * μ) ≤ 4 / ((m : ℝ) * ε) := by gcongr
  change 1 - 4 / ((m : ℝ) * ε) ≤ ∑ y : Fin m → V, tupleWeight p m y * I y
  linarith

end ProductConcentration

/-! ### 3. Symmetrization and trace counting -/

section Symmetrization

private def flipSample {V : Type*} {m : ℕ} (σ : Fin m → Bool)
    (q : (Fin m → V) × (Fin m → V)) : (Fin m → V) × (Fin m → V) :=
  (fun i ↦ if σ i then q.1 i else q.2 i, fun i ↦ if σ i then q.2 i else q.1 i)

private lemma flipSample_involutive {V : Type*} {m : ℕ} (σ : Fin m → Bool) :
    Function.Involutive (flipSample (V := V) (m := m) σ) := fun ⟨_, _⟩ ↦ by
  ext i <;> cases h : σ i <;> simp [flipSample, h]

private lemma tupleWeight_flipSample {V : Type*} {m : ℕ} (p : Convexity.StdSimplex ℝ V)
    (σ : Fin m → Bool) (q : (Fin m → V) × (Fin m → V)) :
    tupleWeight p m (flipSample σ q).1 * tupleWeight p m (flipSample σ q).2 =
      tupleWeight p m q.1 * tupleWeight p m q.2 := by
  simp only [tupleWeight, flipSample, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ ↦ ?_; cases σ i <;> simp [mul_comm]

private lemma card_flipSample_good_le {V : Type*} [DecidableEq V] (𝒜h : Finset (Finset V))
    {d' m : ℕ} (hd' : 1 ≤ d') (hvc : 𝒜h.vcDim ≤ d') (hdm : d' ≤ 2 * m) (ε : ℝ)
    (miss : (Fin m → V) → Finset V) (hmiss_mem : ∀ x', miss x' ∈ 𝒜h)
    (hmiss_disj : ∀ x' i, x' i ∉ miss x') (x y : Fin m → V) :
    (∑ σ : Fin m → Bool, if (m : ℝ) * ε / 2 ≤ (#(univ.filter fun i : Fin m ↦
        (flipSample σ (x, y)).2 i ∈ miss (flipSample σ (x, y)).1) : ℝ)
      then (1 : ℝ) else 0) ≤
      (2 : ℝ) ^ m *
        ((2 * Real.exp 1 * (m : ℝ) / (d' : ℝ)) ^ d' * (2 : ℝ) ^ (-((m : ℝ) * ε / 2))) := by
  classical
  let U : Finset V := (univ.image x) ∪ (univ.image y)
  have hU_card : #U ≤ 2 * m :=
    (card_union_le _ _).trans (Nat.add_le_add (card_image_le.trans (by simp))
      (card_image_le.trans (by simp)) |>.trans_eq (two_mul m).symm)
  let diffIdx : Finset V → Finset (Fin m) := fun R ↦
    univ.filter fun i ↦ decide (x i ∈ R) ≠ decide (y i ∈ R)
  let forcedSign : Finset V → Fin m → Bool := fun R i ↦ !decide (x i ∈ R)
  let compatSigns : Finset V → Finset (Fin m → Bool) := fun R ↦
    univ.filter fun σ ↦ ∀ i ∈ diffIdx R, σ i = forcedSign R i
  have hcompat_real : ∀ R : Finset V, (m : ℝ) * ε / 2 ≤ (#(diffIdx R) : ℝ) →
      (#(compatSigns R) : ℝ) ≤ (2 : ℝ) ^ m * (2 : ℝ) ^ (-((m : ℝ) * ε / 2)) := by
    intro R hR
    let restr : (Fin m → Bool) → {i : Fin m // i ∉ diffIdx R} → Bool := fun σ i ↦ σ i.val
    have hinj : Set.InjOn restr (compatSigns R) := fun σ₁ h₁ σ₂ h₂ hrest ↦ by
      rw [mem_coe, mem_filter] at h₁ h₂; ext i
      by_cases hi : i ∈ diffIdx R
      · exact (h₁.2 i hi).trans (h₂.2 i hi).symm
      · exact congr_fun hrest ⟨i, hi⟩
    have hcard_le : #(compatSigns R) ≤ 2 ^ (m - #(diffIdx R)) := by
      refine (card_le_card_of_injOn restr (fun _ _ ↦ mem_univ _) hinj).trans_eq ?_
      rw [card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_subtype_compl,
        Fintype.card_coe, Fintype.card_fin]
    have hdiff_le : #(diffIdx R) ≤ m := by simpa using card_le_univ (diffIdx R)
    have hrpow : ((2 ^ (m - #(diffIdx R)) : ℕ) : ℝ) =
        (2 : ℝ) ^ m * (2 : ℝ) ^ (-(#(diffIdx R) : ℝ)) := by
      push_cast; rw [← Real.rpow_natCast (2 : ℝ) (m - #(diffIdx R)), Nat.cast_sub hdiff_le,
        Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast, Real.rpow_neg (by norm_num),
        div_eq_mul_inv]
    have hmono : (2 : ℝ) ^ (-(#(diffIdx R) : ℝ)) ≤ (2 : ℝ) ^ (-((m : ℝ) * ε / 2)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by linarith)
    exact ((Nat.cast_le (α := ℝ)).mpr hcard_le).trans
      (hrpow ▸ mul_le_mul_of_nonneg_left hmono (by positivity))
  let 𝒯 : Finset (Finset V) :=
    (𝒜h.trace U).filter fun R ↦ (m : ℝ) * ε / 2 ≤ (#(diffIdx R) : ℝ)
  let good : Finset (Fin m → Bool) := univ.filter fun σ ↦ (m : ℝ) * ε / 2 ≤
    (#(univ.filter fun i : Fin m ↦ (flipSample σ (x, y)).2 i ∈
      miss (flipSample σ (x, y)).1) : ℝ)
  have hgood_sub : good ⊆ 𝒯.biUnion compatSigns := fun σ hσ ↦ by
    rw [mem_filter] at hσ
    let x' := (flipSample σ (x, y)).1; let y' := (flipSample σ (x, y)).2
    let A := miss x'; let R := U ∩ A
    have hx'R : ∀ i : Fin m, x' i ∉ R := fun i hi ↦ hmiss_disj x' i (mem_inter.mp hi).2
    have hsub_idx : (univ.filter fun i : Fin m ↦ y' i ∈ A) ⊆ diffIdx R := fun i hi ↦ by
      have hyU : y' i ∈ U := by dsimp only [y', flipSample, U]; cases σ i <;> simp
      have hyR : y' i ∈ R := mem_inter.mpr ⟨hyU, (mem_filter.mp hi).2⟩
      have hxR : x' i ∉ R := hx'R i
      rw [mem_filter]; refine ⟨mem_univ i, ?_⟩
      dsimp only [x', y', flipSample] at hxR hyR
      cases hσi : σ i <;> simp only [hσi, Bool.false_eq_true, ↓reduceIte] at hxR hyR <;>
        simp [hxR, hyR]
    refine mem_biUnion.mpr ⟨R, mem_filter.mpr ⟨mem_trace.mpr ⟨A, hmiss_mem x', rfl⟩,
      hσ.2.trans (Nat.cast_le.mpr (card_le_card hsub_idx))⟩, mem_filter.mpr ⟨mem_univ σ, ?_⟩⟩
    intro i hi
    have hxR : x' i ∉ R := hx'R i
    dsimp only [x', flipSample] at hxR; dsimp only [forcedSign]
    by_cases hxi : x i ∈ R
    · have hyi : y i ∉ R := fun hyi ↦ (mem_filter.mp hi).2 (by simp [hxi, hyi])
      cases hσi : σ i <;> simp [hσi, hxi] at hxR ⊢
    · have hyi : y i ∈ R := by_contra fun hyi ↦ (mem_filter.mp hi).2 (by simp [hxi, hyi])
      cases hσi : σ i <;> simp [hσi, hxi, hyi] at hxR ⊢
  have htrace_bound : (#(𝒜h.trace U) : ℝ) ≤ (2 * Real.exp 1 * (m : ℝ) / (d' : ℝ)) ^ d' := by
    have h1 : (#(𝒜h.trace U) : ℝ) ≤ ∑ i ∈ Iic d', ((2 * m).choose i : ℝ) := by
      exact_mod_cast (card_trace_le_sum_of_vcDim_le hvc U).trans
        (sum_le_sum fun i _ ↦ Nat.choose_le_choose i hU_card)
    refine h1.trans ((sum_Iic_choose_le hd' hdm).trans_eq ?_); congr 1; push_cast; ring
  calc
    (∑ σ : Fin m → Bool, if (m : ℝ) * ε / 2 ≤ (#(univ.filter fun i : Fin m ↦
        (flipSample σ (x, y)).2 i ∈ miss (flipSample σ (x, y)).1) : ℝ)
      then (1 : ℝ) else 0) = (#good : ℝ) := by rw [← sum_boole]
    _ ≤ (#(𝒯.biUnion compatSigns) : ℝ) := Nat.cast_le.mpr (card_le_card hgood_sub)
    _ ≤ ∑ R ∈ 𝒯, (#(compatSigns R) : ℝ) := by exact_mod_cast card_biUnion_le
    _ ≤ ∑ _R ∈ 𝒯, (2 : ℝ) ^ m * (2 : ℝ) ^ (-((m : ℝ) * ε / 2)) :=
        sum_le_sum fun R hR ↦ hcompat_real R (mem_filter.mp hR).2
    _ = (#𝒯 : ℝ) * ((2 : ℝ) ^ m * (2 : ℝ) ^ (-((m : ℝ) * ε / 2))) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (#(𝒜h.trace U) : ℝ) * ((2 : ℝ) ^ m * (2 : ℝ) ^ (-((m : ℝ) * ε / 2))) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card (filter_subset _ _)))
          (by positivity)
    _ ≤ (2 * Real.exp 1 * (m : ℝ) / (d' : ℝ)) ^ d' *
          ((2 : ℝ) ^ m * (2 : ℝ) ^ (-((m : ℝ) * ε / 2))) :=
        mul_le_mul_of_nonneg_right htrace_bound (by positivity)
    _ = (2 : ℝ) ^ m *
          ((2 * Real.exp 1 * (m : ℝ) / (d' : ℝ)) ^ d' * (2 : ℝ) ^ (-((m : ℝ) * ε / 2))) := by ring

end Symmetrization

/-! ### 4. Haussler–Welzl epsilon-net theorem and `1 / 2`-net specialization -/

section EpsilonNetTheorem

private lemma exists_isEpsilonNet_card_le_of_bound_finite {V : Type*} [Finite V] [DecidableEq V]
    (𝒜 : Finset (Finset V)) (p : Convexity.StdSimplex ℝ V) {d m : ℕ}
    (hvc : 𝒜.vcDim ≤ d) {ε : ℝ} (hε : 0 < ε) (hm : 1 ≤ m) (hdm : max d 1 ≤ 2 * m)
    (hbound : (4 : ℝ) / ((m : ℝ) * ε) +
      (2 * Real.exp 1 * (m : ℝ) / (max d 1 : ℝ)) ^ max d 1 *
        (2 : ℝ) ^ (-((m : ℝ) * ε / 2)) < 1) :
    ∃ H : Finset V, H.card ≤ m ∧ IsEpsilonNet 𝒜 p ε H := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let 𝒜h : Finset (Finset V) := 𝒜.filter fun A ↦ ε ≤ ∑ u ∈ A, p.weights u
  by_cases h𝒜h : 𝒜h = ∅
  · refine ⟨∅, by simp, fun A hA hμ ↦ ?_⟩
    have hmem : A ∈ 𝒜h := mem_filter.mpr ⟨hA, hμ⟩
    exact absurd (h𝒜h ▸ hmem) (notMem_empty _)
  by_contra hno; push Not at hno
  have hmiss_ex : ∀ x : Fin m → V, ∃ A ∈ 𝒜h, ∀ i : Fin m, x i ∉ A := fun x ↦ by
    have hnot := hno (univ.image x) (card_image_le.trans (by simp))
    rw [isEpsilonNet_iff] at hnot; push Not at hnot
    obtain ⟨A, hA, hμ, hdisj⟩ := hnot
    refine ⟨A, mem_filter.mpr ⟨hA, hμ⟩, fun i hi ↦ ?_⟩
    exact notMem_empty _ (hdisj ▸ mem_inter.mpr ⟨hi, mem_image_of_mem x (mem_univ i)⟩)
  let miss : (Fin m → V) → Finset V := fun x ↦ Classical.choose (hmiss_ex x)
  have hmiss_mem : ∀ x, miss x ∈ 𝒜h := fun x ↦ (Classical.choose_spec (hmiss_ex x)).1
  have hmiss_disj : ∀ x i, x i ∉ miss x := fun x ↦ (Classical.choose_spec (hmiss_ex x)).2
  let G : (Fin m → V) → (Fin m → V) → ℝ := fun x y ↦
    if (m : ℝ) * ε / 2 ≤ (#(univ.filter fun i : Fin m ↦ y i ∈ miss x) : ℝ) then 1 else 0
  let S : ℝ :=
    ∑ x : Fin m → V, ∑ y : Fin m → V, tupleWeight p m x * tupleWeight p m y * G x y
  have hS_lower : 1 - 4 / ((m : ℝ) * ε) ≤ S := by
    calc
      1 - 4 / ((m : ℝ) * ε)
          = ∑ x : Fin m → V, tupleWeight p m x * (1 - 4 / ((m : ℝ) * ε)) := by
              rw [← sum_mul, sum_tupleWeight_eq_one, one_mul]
      _ ≤ ∑ x : Fin m → V, tupleWeight p m x * (∑ y : Fin m → V, tupleWeight p m y * G x y) :=
          sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left
            (sum_tupleWeight_indicator_ge p hm hε (miss x) (mem_filter.mp (hmiss_mem x)).2)
            (tupleWeight_nonneg p m x)
      _ = S := sum_congr rfl fun x _ ↦ by rw [mul_sum]; exact sum_congr rfl fun y _ ↦ by ring
  have hS_pair : ∀ σ : Fin m → Bool, S = ∑ q : (Fin m → V) × (Fin m → V),
      tupleWeight p m q.1 * tupleWeight p m q.2 *
        G (flipSample σ q).1 (flipSample σ q).2 := fun σ ↦ by
    rw [show S = ∑ q : (Fin m → V) × (Fin m → V),
      tupleWeight p m q.1 * tupleWeight p m q.2 * G q.1 q.2 by simp only [S, Fintype.sum_prod_type]]
    refine (Fintype.sum_equiv (Equiv.ofBijective (flipSample σ)
      (flipSample_involutive σ).bijective) _ _ fun q ↦ ?_).symm
    simp only [Equiv.ofBijective_apply, tupleWeight_flipSample]
  have hvc_h : 𝒜h.vcDim ≤ max d 1 :=
    (vcDim_mono (filter_subset _ _)).trans (hvc.trans (le_max_left d 1))
  have hcard_bool : ((Fintype.card (Fin m → Bool) : ℕ) : ℝ) = (2 : ℝ) ^ m := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]; push_cast; rfl
  have hS_upper_mul : (2 : ℝ) ^ m * S ≤ (2 : ℝ) ^ m *
      ((2 * Real.exp 1 * (m : ℝ) / (max d 1 : ℝ)) ^ max d 1 *
        (2 : ℝ) ^ (-((m : ℝ) * ε / 2))) := by
    calc
      (2 : ℝ) ^ m * S = ∑ _σ : Fin m → Bool, S := by
          rw [sum_const, card_univ, nsmul_eq_mul, hcard_bool]
      _ = ∑ σ : Fin m → Bool, ∑ q : (Fin m → V) × (Fin m → V),
            tupleWeight p m q.1 * tupleWeight p m q.2 * G (flipSample σ q).1 (flipSample σ q).2 :=
          sum_congr rfl fun σ _ ↦ hS_pair σ
      _ = ∑ q : (Fin m → V) × (Fin m → V), tupleWeight p m q.1 * tupleWeight p m q.2 *
            ∑ σ : Fin m → Bool, G (flipSample σ q).1 (flipSample σ q).2 := by
          rw [sum_comm]; exact sum_congr rfl fun q _ ↦ (mul_sum _ _ _).symm
      _ ≤ ∑ q : (Fin m → V) × (Fin m → V), tupleWeight p m q.1 * tupleWeight p m q.2 *
            ((2 : ℝ) ^ m * ((2 * Real.exp 1 * (m : ℝ) / (max d 1 : ℝ)) ^ max d 1 *
              (2 : ℝ) ^ (-((m : ℝ) * ε / 2)))) := by
          refine sum_le_sum fun ⟨x, y⟩ _ ↦ mul_le_mul_of_nonneg_left ?_
            (mul_nonneg (tupleWeight_nonneg p m x) (tupleWeight_nonneg p m y))
          dsimp only [G]
          rw [← show ((max d 1 : ℕ) : ℝ) = (max d 1 : ℝ) by simp]
          exact card_flipSample_good_le 𝒜h (le_max_right d 1) hvc_h hdm ε miss
            hmiss_mem hmiss_disj x y
      _ = (2 : ℝ) ^ m * ((2 * Real.exp 1 * (m : ℝ) / (max d 1 : ℝ)) ^ max d 1 *
            (2 : ℝ) ^ (-((m : ℝ) * ε / 2))) := by
          rw [← sum_mul]
          have hW : ∑ q : (Fin m → V) × (Fin m → V),
              tupleWeight p m q.1 * tupleWeight p m q.2 = 1 := by
            simp only [Fintype.sum_prod_type, ← mul_sum, sum_tupleWeight_eq_one, mul_one]
          rw [hW, one_mul]
  have hS_upper : S ≤ (2 * Real.exp 1 * (m : ℝ) / (max d 1 : ℝ)) ^ max d 1 *
      (2 : ℝ) ^ (-((m : ℝ) * ε / 2)) :=
    le_of_mul_le_mul_left hS_upper_mul (by positivity)
  linarith

/-- General Haussler–Welzl $\varepsilon$-net existence theorem under an explicit sample-size
inequality for `m : ℕ`, over an arbitrary ground type `V`. -/
theorem exists_isEpsilonNet_card_le_of_bound {V : Type*} [DecidableEq V]
    (𝒜 : Finset (Finset V)) (p : Convexity.StdSimplex ℝ V) {d m : ℕ}
    (hvc : 𝒜.vcDim ≤ d) {ε : ℝ} (hε : 0 < ε) (hm : 1 ≤ m) (hdm : max d 1 ≤ 2 * m)
    (hbound : (4 : ℝ) / ((m : ℝ) * ε) +
      (2 * Real.exp 1 * (m : ℝ) / (max d 1 : ℝ)) ^ max d 1 *
        (2 : ℝ) ^ (-((m : ℝ) * ε / 2)) < 1) :
    ∃ H : Finset V, H.card ≤ m ∧ IsEpsilonNet 𝒜 p ε H := by
  let U₀ : Finset V := p.weights.support
  let p₀ : Convexity.StdSimplex ℝ ↥U₀ :=
    { weights := p.weights.subtypeDomain (· ∈ U₀)
      nonneg := fun u ↦ p.weights_nonneg u.val
      total := by
        rw [Finsupp.sum_fintype _ _ (by simp)]
        simp only [Finsupp.subtypeDomain_apply]
        rw [sum_coe_sort U₀ (fun u ↦ p.weights u)]; exact p.total }
  let toSub : Finset V → Finset ↥U₀ := fun A ↦ A.subtype (· ∈ U₀)
  let 𝒜₀ : Finset (Finset ↥U₀) := 𝒜.image toSub
  have hsum_sub : ∀ A : Finset V, ∑ u ∈ toSub A, p₀.weights u = ∑ u ∈ A, p.weights u := fun A ↦ by
    have h1 : ∑ u ∈ toSub A, p₀.weights u = ∑ u ∈ A.filter (· ∈ U₀), p.weights u := by
      simp [toSub, p₀, Finsupp.subtypeDomain_apply]
    exact h1.trans (sum_filter_of_ne fun u _ hne ↦ Finsupp.mem_support_iff.mpr hne)
  have hvc₀ : 𝒜₀.vcDim ≤ d := by
    by_cases hne : 𝒜₀.Nonempty
    · obtain ⟨S, hScard, hS⟩ := exists_shatters_card_eq_vcDim hne
      have hshat : 𝒜.Shatters (S.image Subtype.val) := fun T hT ↦ by
        let T₀ : Finset ↥U₀ := S.filter fun u ↦ u.val ∈ T
        have hT₀ : T₀ ⊆ S := filter_subset _ S
        obtain ⟨B, hB, hSB⟩ := hS hT₀
        obtain ⟨A, hA, rfl⟩ := mem_image.mp hB
        refine ⟨A, hA, ?_⟩
        ext v; simp only [mem_inter, mem_image, Subtype.exists, exists_and_right, exists_eq_right]
        refine ⟨fun ⟨⟨hvU, hvS⟩, hvA⟩ ↦ ?_, fun hvT ↦ ?_⟩
        · have hvSB : (⟨v, hvU⟩ : ↥U₀) ∈ S ∩ toSub A := mem_inter.mpr ⟨hvS, mem_subtype.mpr hvA⟩
          rw [hSB] at hvSB; exact (mem_filter.mp hvSB).2
        · have hvS := hT hvT
          simp only [mem_image, Subtype.exists, exists_and_right, exists_eq_right] at hvS
          obtain ⟨hvU, hvS'⟩ := hvS
          have hvT₀ : (⟨v, hvU⟩ : ↥U₀) ∈ T₀ := mem_filter.mpr ⟨hvS', hvT⟩
          rw [← hSB, mem_inter, mem_subtype] at hvT₀
          exact ⟨⟨hvU, hvS'⟩, hvT₀.2⟩
      exact hScard ▸ (card_image_of_injective S Subtype.val_injective) ▸
        hshat.card_le_vcDim.trans hvc
    · rw [not_nonempty_iff_eq_empty.mp hne, vcDim_empty]; exact Nat.zero_le d
  obtain ⟨H₀, hH₀card, hH₀net⟩ :=
    exists_isEpsilonNet_card_le_of_bound_finite 𝒜₀ p₀ hvc₀ hε hm hdm hbound
  refine ⟨H₀.image Subtype.val, card_image_le.trans hH₀card, fun A hA hμ ↦ ?_⟩
  obtain ⟨u, hu⟩ := hH₀net (toSub A) (mem_image_of_mem toSub hA) ((hsum_sub A).symm ▸ hμ)
  rw [mem_inter, mem_subtype] at hu
  exact ⟨u.val, mem_inter.mpr ⟨hu.1, mem_image_of_mem Subtype.val hu.2⟩⟩

/-- **Haussler–Welzl $\varepsilon$-net theorem**: for any finite set family `𝒜` with
`𝒜.vcDim ≤ d`, probability distribution `p : Convexity.StdSimplex ℝ V`, and `0 < ε ≤ 1`,
there exists an $\varepsilon$-net `H` for `𝒜` of cardinality at most
`Nat.ceil (64 * (max d 1 : ℝ) / ε * (1 + Real.log (1 / ε)))`. -/
theorem exists_isEpsilonNet_card_le {V : Type*} [DecidableEq V]
    (𝒜 : Finset (Finset V)) (p : Convexity.StdSimplex ℝ V) {d : ℕ}
    (hvc : 𝒜.vcDim ≤ d) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ H : Finset V,
      H.card ≤ Nat.ceil (64 * (max d 1 : ℝ) / ε * (1 + Real.log (1 / ε))) ∧
      IsEpsilonNet 𝒜 p ε H := by
  set d' : ℕ := max d 1
  set t : ℝ := 1 / ε
  set r : ℝ := 64 * (max d 1 : ℝ) / ε * (1 + Real.log (1 / ε))
  set m : ℕ := Nat.ceil r
  have hd'1 : 1 ≤ d' := le_max_right d 1
  have hd'_cast : (d' : ℝ) = (max d 1 : ℝ) := by simp [d']
  have hd'1_real : (1 : ℝ) ≤ (d' : ℝ) := by exact_mod_cast hd'1
  have hd'_pos : (0 : ℝ) < (d' : ℝ) := by linarith
  have ht1 : 1 ≤ t := (one_le_div hε0).mpr hε1
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht1
  have h1log : 1 ≤ 1 + Real.log t := by linarith [Real.log_nonneg ht1]
  have hr_eq : r = 64 * (d' : ℝ) * t * (1 + Real.log t) := by simp only [r, t, hd'_cast]; ring
  have hprod : 1 ≤ t * (1 + Real.log t) := by nlinarith
  have hr64 : 64 * (d' : ℝ) ≤ r := by rw [hr_eq]; nlinarith
  have hm_ge_r : r ≤ (m : ℝ) := Nat.le_ceil r
  have hm1 : 1 ≤ m := by exact_mod_cast (by linarith : (1 : ℝ) ≤ (m : ℝ))
  have hdm : d' ≤ 2 * m := by
    have : d' ≤ m := by exact_mod_cast (by linarith : (d' : ℝ) ≤ (m : ℝ))
    omega
  have hm_le_2r : (m : ℝ) ≤ 2 * r := by linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ r)]
  have hrε : r * ε = 64 * (d' : ℝ) * (1 + Real.log t) := by rw [hr_eq]; simp only [t]; field_simp
  have hmε : 64 ≤ (m : ℝ) * ε :=
    (by rw [hrε]; nlinarith : 64 ≤ r * ε).trans (mul_le_mul_of_nonneg_right hm_ge_r hε0.le)
  have hterm1 : (4 : ℝ) / ((m : ℝ) * ε) ≤ 1 / 16 :=
    (show (4 : ℝ) / ((m : ℝ) * ε) ≤ 4 / 64 by gcongr).trans (by norm_num)
  have h1log_le_t : 1 + Real.log t ≤ t := by linarith [Real.log_le_sub_one_of_pos ht_pos]
  have hexp1_lt : Real.exp 1 < 3 := Real.exp_one_lt_three
  have hbase_le : 2 * Real.exp 1 * (m : ℝ) / (d' : ℝ) ≤ 768 * t ^ 2 := by
    have hmr : (m : ℝ) ≤ 128 * (d' : ℝ) * t * (1 + Real.log t) := by linarith
    have h1 : 2 * Real.exp 1 * (m : ℝ) / (d' : ℝ) ≤
        2 * 3 * (128 * (d' : ℝ) * t * (1 + Real.log t)) / (d' : ℝ) := by gcongr
    have h2 : 2 * 3 * (128 * (d' : ℝ) * t * (1 + Real.log t)) / (d' : ℝ) =
        768 * (t * (1 + Real.log t)) := by field_simp; ring
    nlinarith
  have h2_4 : (2 : ℝ) ^ (-(32 * Real.log t)) ≤ (t ^ 2)⁻¹ := by
    have hlog2 : (2 : ℝ) * Real.log t ≤ 32 * Real.log 2 * Real.log t := by
      have hlog_nn : 0 ≤ Real.log t := Real.log_nonneg ht1
      nlinarith [Real.log_two_gt_d9]
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
      show Real.log 2 * -(32 * Real.log t) = -(32 * Real.log 2 * Real.log t) by ring]
    refine (Real.exp_le_exp.mpr
      (show -(32 * Real.log 2 * Real.log t) ≤ -(2 * Real.log t) by linarith)).trans_eq ?_
    rw [Real.exp_neg, show (2 : ℝ) * Real.log t = ((2 : ℕ) : ℝ) * Real.log t by norm_num,
      Real.exp_natCast_mul, Real.exp_log ht_pos]
  have hpow2_le : (2 : ℝ) ^ (-((m : ℝ) * ε / 2)) ≤ ((2 : ℝ) ^ (-32 : ℝ) * (t ^ 2)⁻¹) ^ d' := by
    have h2_1 : (2 : ℝ) ^ (-((m : ℝ) * ε / 2)) ≤ (2 : ℝ) ^ (-(32 * (d' : ℝ) * (1 + Real.log t))) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
        (by linarith [mul_le_mul_of_nonneg_right hm_ge_r hε0.le])
    have h2_2 : (2 : ℝ) ^ (-(32 * (d' : ℝ) * (1 + Real.log t))) =
        ((2 : ℝ) ^ (-32 : ℝ) * (2 : ℝ) ^ (-(32 * Real.log t))) ^ d' := by
      rw [show -(32 * (d' : ℝ) * (1 + Real.log t)) = (-(32 * (1 + Real.log t))) * (d' : ℝ) by
        ring, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast,
        show -(32 * (1 + Real.log t)) = (-32 : ℝ) + -(32 * Real.log t) by ring,
        Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    exact h2_1.trans (h2_2 ▸ pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left h2_4 (by positivity)) d')
  have h232 : (2 : ℝ) ^ (-32 : ℝ) = ((2 : ℝ) ^ (32 : ℕ))⁻¹ := by
    rw [show (-32 : ℝ) = -((32 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
  have hmul : (2 * Real.exp 1 * (m : ℝ) / (d' : ℝ)) * ((2 : ℝ) ^ (-32 : ℝ) * (t ^ 2)⁻¹) ≤
      1 / 2 := by
    have ht2 : t ^ 2 ≠ 0 := by positivity
    calc
      (2 * Real.exp 1 * (m : ℝ) / (d' : ℝ)) * ((2 : ℝ) ^ (-32 : ℝ) * (t ^ 2)⁻¹)
          ≤ (768 * t ^ 2) * ((2 : ℝ) ^ (-32 : ℝ) * (t ^ 2)⁻¹) :=
            mul_le_mul_of_nonneg_right hbase_le (by positivity)
      _ = 768 * ((2 : ℝ) ^ (32 : ℕ))⁻¹ * (t ^ 2 * (t ^ 2)⁻¹) := by rw [h232]; ring
      _ = 768 * ((2 : ℝ) ^ (32 : ℕ))⁻¹ * 1 := by rw [mul_inv_cancel₀ ht2]
      _ ≤ 1 / 2 := by norm_num
  have hterm2 : (2 * Real.exp 1 * (m : ℝ) / (d' : ℝ)) ^ d' *
      (2 : ℝ) ^ (-((m : ℝ) * ε / 2)) ≤ 1 / 2 := by
    calc
      (2 * Real.exp 1 * (m : ℝ) / (d' : ℝ)) ^ d' * (2 : ℝ) ^ (-((m : ℝ) * ε / 2))
          ≤ ((2 * Real.exp 1 * (m : ℝ) / (d' : ℝ)) * ((2 : ℝ) ^ (-32 : ℝ) * (t ^ 2)⁻¹)) ^ d' := by
            rw [mul_pow]; exact mul_le_mul_of_nonneg_left hpow2_le (by positivity)
      _ ≤ (1 / 2 : ℝ) ^ d' := pow_le_pow_left₀ (by positivity) hmul d'
      _ ≤ (1 / 2 : ℝ) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hd'1
      _ = 1 / 2 := pow_one _
  have hlt : (4 : ℝ) / ((m : ℝ) * ε) +
      (2 * Real.exp 1 * (m : ℝ) / (max d 1 : ℝ)) ^ max d 1 *
        (2 : ℝ) ^ (-((m : ℝ) * ε / 2)) < 1 := by rw [← hd'_cast]; linarith
  exact exists_isEpsilonNet_card_le_of_bound 𝒜 p hvc hε0 (m := m) hm1 hdm hlt

/-- Tight `ε = 1 / 2` specialization of the Haussler–Welzl theorem: any finite set family `𝒜` of
VC-dimension at most `d` in which every set has `p`-weight at least `1 / 2` admits a hitting set of
cardinality at most `64 * max d 1`. -/
theorem exists_hittingSet_card_le_of_half_weight {V : Type*} [DecidableEq V]
    (𝒜 : Finset (Finset V)) (p : Convexity.StdSimplex ℝ V) {d : ℕ}
    (hvc : 𝒜.vcDim ≤ d) (hheavy : ∀ A ∈ 𝒜, (1 / 2 : ℝ) ≤ ∑ u ∈ A, p.weights u) :
    ∃ H : Finset V, H.card ≤ 64 * max d 1 ∧ ∀ A ∈ 𝒜, (A ∩ H).Nonempty := by
  set d' : ℕ := max d 1
  set m : ℕ := 64 * d'
  have hd'1 : 1 ≤ d' := le_max_right d 1
  have hm1 : 1 ≤ m := by omega
  have hdm : d' ≤ 2 * m := by omega
  have hd'_pos : (0 : ℝ) < (d' : ℝ) := Nat.cast_pos.mpr hd'1
  have hterm1 : (4 : ℝ) / ((m : ℝ) * (1 / 2 : ℝ)) ≤ 1 / 8 := by
    have hm_ge : (64 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 64 ≤ m by omega)
    rw [div_le_iff₀ (by linarith)]; linarith
  have hm_eq : (m : ℝ) = 64 * (d' : ℝ) := by push_cast [m]; rfl
  have hbase : 2 * Real.exp 1 * (m : ℝ) / (d' : ℝ) ≤ 384 := by
    rw [hm_eq, show 2 * Real.exp 1 * (64 * (d' : ℝ)) / (d' : ℝ) = 128 * Real.exp 1 by
      field_simp; ring]
    linarith [Real.exp_one_lt_three]
  have hpow2 : (2 : ℝ) ^ (-((m : ℝ) * (1 / 2 : ℝ) / 2)) = (((2 : ℝ) ^ (16 : ℕ))⁻¹) ^ d' := by
    rw [hm_eq, show -(64 * (d' : ℝ) * (1 / 2 : ℝ) / 2) = (-((16 : ℕ) : ℝ)) * (d' : ℝ) by
        norm_num; ring, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast, Real.rpow_natCast]
  have hmul : (2 * Real.exp 1 * (m : ℝ) / (d' : ℝ)) * ((2 : ℝ) ^ (16 : ℕ))⁻¹ ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_right hbase (by positivity)).trans (by norm_num)
  have hterm2 : (2 * Real.exp 1 * (m : ℝ) / (d' : ℝ)) ^ d' *
      (2 : ℝ) ^ (-((m : ℝ) * (1 / 2 : ℝ) / 2)) ≤ 1 / 2 := by
    rw [hpow2, ← mul_pow]
    exact (pow_le_pow_left₀ (by positivity) hmul d').trans
      ((pow_le_pow_of_le_one (by norm_num) (by norm_num) hd'1).trans_eq (pow_one _))
  have hd'_cast : (d' : ℝ) = (max d 1 : ℝ) := by simp [d']
  have hlt : (4 : ℝ) / ((m : ℝ) * (1 / 2 : ℝ)) +
      (2 * Real.exp 1 * (m : ℝ) / (max d 1 : ℝ)) ^ max d 1 *
        (2 : ℝ) ^ (-((m : ℝ) * (1 / 2 : ℝ) / 2)) < 1 := by rw [← hd'_cast]; linarith
  obtain ⟨H, hHcard, hHnet⟩ :=
    exists_isEpsilonNet_card_le_of_bound 𝒜 p hvc (ε := 1 / 2) (by norm_num) (m := m) hm1 hdm hlt
  exact ⟨H, hHcard, fun A hA ↦ hHnet A hA (hheavy A hA)⟩

end EpsilonNetTheorem

/-! ### 5. Non-vacuity and sharpness witnesses on `Fin 3` -/

section Witnesses

/-- Concrete positive and negative $\varepsilon$-net witness on `Fin 3`: for the uniform simplex
distribution `Convexity.StdSimplex.barycenter` and the $2$-subset family
`{{0, 1}, {0, 2}, {1, 2}}` of VC-dimension `1`, `{0, 1}` is a `(1 / 2)`-net while `{0}` is not. -/
theorem exists_isEpsilonNet_and_not_fin_three :
    ∃ (𝒜 : Finset (Finset (Fin 3))) (p : Convexity.StdSimplex ℝ (Fin 3))
      (H₁ H₀ : Finset (Fin 3)),
      𝒜.vcDim = 1 ∧ IsEpsilonNet 𝒜 p (1 / 2) H₁ ∧ ¬ IsEpsilonNet 𝒜 p (1 / 2) H₀ := by
  let 𝒜 : Finset (Finset (Fin 3)) := {{0, 1}, {0, 2}, {1, 2}}
  let p : Convexity.StdSimplex ℝ (Fin 3) := Convexity.StdSimplex.barycenter
  refine ⟨𝒜, p, {0, 1}, {0}, ?_, ?_, ?_⟩
  · apply le_antisymm
    · obtain ⟨S, hScard, hS⟩ :=
        exists_shatters_card_eq_vcDim (⟨{0, 1}, by simp [𝒜]⟩ : 𝒜.Nonempty)
      have hpow : 2 ^ 𝒜.vcDim ≤ 3 := by
        have htr := shatters_iff_card_trace_eq.mp hS
        have hle := card_trace_le_card 𝒜 S; have h3 : #𝒜 = 3 := by decide
        rw [hScard] at htr; omega
      by_contra hgt; push Not at hgt
      have h4 : 2 ^ 2 ≤ 2 ^ 𝒜.vcDim := Nat.pow_le_pow_right (by norm_num) hgt; omega
    · have hshat : 𝒜.Shatters ({0} : Finset (Fin 3)) := by rw [shatters_iff]; decide
      have hcard : #({0} : Finset (Fin 3)) = 1 := by decide
      exact hcard ▸ hshat.card_le_vcDim
  · have hhit : ∀ A ∈ ({{0, 1}, {0, 2}, {1, 2}} : Finset (Finset (Fin 3))),
        (A ∩ {0, 1}).Nonempty := by decide
    exact fun A hA _ ↦ hhit A hA
  · rw [isEpsilonNet_iff]; push Not
    refine ⟨{1, 2}, by simp [𝒜], ?_, by decide⟩
    have hw : ∀ u : Fin 3, p.weights u = (3 : ℝ)⁻¹ := fun u ↦ by
      simp [p, Convexity.StdSimplex.weights_barycenter_apply]
    simp_rw [hw]; norm_num

/-- Sharpness witness showing that the strict positivity hypothesis `0 < ε` cannot be omitted in
`PaperLib.Finset.isEpsilonNet_univ`: for `𝒜 = {∅}` on `Fin 3`, `Finset.univ` is not a `0`-net. -/
theorem exists_not_isEpsilonNet_univ_zero :
    ∃ (𝒜 : Finset (Finset (Fin 3))) (p : Convexity.StdSimplex ℝ (Fin 3)),
      ¬ IsEpsilonNet 𝒜 p 0 univ := by
  refine ⟨{∅}, Convexity.StdSimplex.barycenter, fun h ↦ ?_⟩
  have hne := isEpsilonNet_iff.mp h ∅ (by simp) (by simp); simp at hne

end Witnesses

end PaperLib.Finset
