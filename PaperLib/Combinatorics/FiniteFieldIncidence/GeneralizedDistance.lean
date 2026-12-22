module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Prime.Defs

import PaperLib.Combinatorics.Additive.FiniteFieldDistance.Basic
import PaperLib.Combinatorics.PlanarDistance.Fourier
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Field.ULift
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.Roots
import PaperLib.FieldTheory.Finite.QuadraticInvolution
import Mathlib.FieldTheory.Finite.GaloisField
import TauCeti.NumberTheory.GaussSum.Basic

/-!
# Generalized Polynomial Distances, Multiplicities, and Quadratic `L²` Bounds

This module develops weighted degree-`s` generalized distances, bipartite distance sets, and
distance-pair multiplicities on `Fin d → F` over rings and finite fields `F`, together with the
Cauchy–Schwarz `L²`-to-cardinality reduction, unconditional `s = 2` Gauss-sum `L²` and
distance-set bounds, `d = 1` polynomial root bounds for arbitrary `s ≥ 1`, and prime-characteristic
sharpness counterexamples at `s = p` over `GaloisField p (2 * n)` under standard Lean axioms.

## Main declarations

- **Weighted degree-`s` distance, distance set, and multiplicity**:
  - `FiniteFieldIncidence.genDist`, `FiniteFieldIncidence.genDist_def`,
    `FiniteFieldIncidence.genDist_apply`, `FiniteFieldIncidence.genDist_self`,
    `FiniteFieldIncidence.genDist_zero_weights`, `FiniteFieldIncidence.genDist_fin_zero`,
    `FiniteFieldIncidence.genDist_add_right`, `FiniteFieldIncidence.genDist_comm_of_even`,
    `FiniteFieldIncidence.genDist_ones_two_apply`, `FiniteFieldIncidence.genDist_ones_char_apply`.
  - `FiniteFieldIncidence.genDistSet`, `FiniteFieldIncidence.genDistSet_def`,
    `FiniteFieldIncidence.mem_genDistSet_iff`, `FiniteFieldIncidence.genDistSet_mono`,
    `FiniteFieldIncidence.genDistSet_nonempty`, `FiniteFieldIncidence.genDistSet_comm_of_even`,
    `FiniteFieldIncidence.card_genDistSet_le_mul`, `FiniteFieldIncidence.card_genDistSet_le_card`.
  - `FiniteFieldIncidence.genDistMul`, `FiniteFieldIncidence.genDistMul_def`,
    `FiniteFieldIncidence.genDistMul_mono`, `FiniteFieldIncidence.genDistMul_eq_zero_of_notMem`,
    `FiniteFieldIncidence.genDistMul_pos_iff`,
    `FiniteFieldIncidence.sum_genDistMul_genDistSet_eq_card_mul_card`,
    `FiniteFieldIncidence.sum_genDistMul_eq_card_mul_card`.
- **Cauchy–Schwarz `L²`-to-cardinality reduction**:
  - `FiniteFieldIncidence.card_genDistSet_ge_of_sum_genDistMul_sq_le`.
- **Weighted quadratic (`s = 2`) `L²` energy and distance-set lower bounds**:
  - `FiniteFieldIncidence.sum_genDistMul_two_sq_le`,
    `FiniteFieldIncidence.card_genDistSet_two_ge`.
- **One-dimensional (`d = 1`, `s ≥ 1`) polynomial distance-set lower bound**:
  - `FiniteFieldIncidence.card_genDistSet_dim_one_ge`.
- **Characteristic-`p` sharpness counterexamples (`s = p`, `d ≥ 2`)**:
  - `FiniteFieldIncidence.exists_char_pow_genDistSet_symmetric_counterexample`,
    `FiniteFieldIncidence.exists_char_pow_genDistSet_counterexample`.

## References

* Clément Francois, Hossein Nassajian Mojarrad, Duc Hiep Pham, Chun-Yen Shen, *On the
  two-parameter Erdős-Falconer distance problem over finite fields*, arXiv:2101.10959 (2021)
  (source licensed under CC BY 4.0).
-/

public section

namespace FiniteFieldIncidence

/-! ### Weighted degree-`s` distance, distance set, and multiplicity -/

section BasicRing

variable {F : Type*} [Ring F] {d : ℕ}

/-- The weighted degree-`s` generalized distance `∑ i : Fin d, a i * (x i - y i) ^ s`
between `x, y : Fin d → F` with coordinate weights `a : Fin d → F`. -/
def genDist (a : Fin d → F) (s : ℕ) (x y : Fin d → F) : F :=
  ∑ i : Fin d, a i * (x i - y i) ^ s

theorem genDist_def (a : Fin d → F) (s : ℕ) :
    genDist a s = fun x y ↦ ∑ i : Fin d, a i * (x i - y i) ^ s := by rfl

@[simp, grind =]
theorem genDist_apply (a : Fin d → F) (s : ℕ) (x y : Fin d → F) :
    genDist a s x y = ∑ i : Fin d, a i * (x i - y i) ^ s := by rfl

/-- For `1 ≤ s`, the generalized distance from any vector `x` to itself vanishes. -/
theorem genDist_self (a : Fin d → F) {s : ℕ} (hs : 1 ≤ s) (x : Fin d → F) :
    genDist a s x x = 0 := by
  have hs0 : s ≠ 0 := Nat.ne_of_gt hs
  simp [hs0]

/-- With zero weights, `genDist` vanishes identically. -/
theorem genDist_zero_weights (s : ℕ) (x y : Fin d → F) :
    genDist (0 : Fin d → F) s x y = 0 := by
  simp

/-- In dimension `d = 0`, `genDist` vanishes identically. -/
theorem genDist_fin_zero (a : Fin 0 → F) (s : ℕ) (x y : Fin 0 → F) :
    genDist a s x y = 0 := by
  simp

/-- Simultaneous right translation preserves `genDist`. -/
theorem genDist_add_right (a : Fin d → F) (s : ℕ) (x y z : Fin d → F) :
    genDist a s (x + z) (y + z) = genDist a s x y := by
  simp [add_sub_add_right_eq_sub]

/-- For even degree `s`, `genDist a s` is symmetric in `x` and `y`. -/
theorem genDist_comm_of_even (a : Fin d → F) {s : ℕ} (hs : Even s) (x y : Fin d → F) :
    genDist a s x y = genDist a s y x := by
  simp only [genDist_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← neg_sub (y i) (x i), hs.neg_pow]

/-- With unit weights and exponent `2`, `genDist` is the standard sum of squared coordinate
differences `∑ i : Fin d, (x i - y i) ^ 2`. -/
theorem genDist_ones_two_apply (x y : Fin d → F) :
    genDist (fun _ ↦ (1 : F)) 2 x y = ∑ i : Fin d, (x i - y i) ^ 2 := by
  simp

/-- The finite set of generalized distances `genDist a s x y` realized by pairs `(x, y) ∈ X × Y`. -/
noncomputable def genDistSet (a : Fin d → F) (s : ℕ) (X Y : Finset (Fin d → F)) : Finset F :=
  let _ := Classical.decEq F
  (X ×ˢ Y).image fun p ↦ genDist a s p.1 p.2

theorem genDistSet_def (a : Fin d → F) (s : ℕ) (X Y : Finset (Fin d → F)) :
    genDistSet a s X Y =
      (let _ := Classical.decEq F; (X ×ˢ Y).image fun p ↦ genDist a s p.1 p.2) := by rfl

@[simp, grind =]
theorem mem_genDistSet_iff {a : Fin d → F} {s : ℕ} {X Y : Finset (Fin d → F)} {t : F} :
    t ∈ genDistSet a s X Y ↔ ∃ x ∈ X, ∃ y ∈ Y, genDist a s x y = t := by
  rw [genDistSet_def]
  dsimp only
  let _ := Classical.decEq F
  simp only [Finset.mem_image, Finset.mem_product, Prod.exists]
  exact ⟨fun ⟨x, y, ⟨hx, hy⟩, h⟩ ↦ ⟨x, hx, y, hy, h⟩,
    fun ⟨x, hx, y, hy, h⟩ ↦ ⟨x, y, ⟨hx, hy⟩, h⟩⟩

@[simp]
theorem genDistSet_empty_left (a : Fin d → F) (s : ℕ) (Y : Finset (Fin d → F)) :
    genDistSet a s ∅ Y = ∅ := by
  ext t
  simp

@[simp]
theorem genDistSet_empty_right (a : Fin d → F) (s : ℕ) (X : Finset (Fin d → F)) :
    genDistSet a s X ∅ = ∅ := by
  ext t
  simp

/-- Monotonicity of `genDistSet` in both finite point sets. -/
theorem genDistSet_mono {a : Fin d → F} {s : ℕ} {X₁ X₂ Y₁ Y₂ : Finset (Fin d → F)}
    (hX : X₁ ⊆ X₂) (hY : Y₁ ⊆ Y₂) :
    genDistSet a s X₁ Y₁ ⊆ genDistSet a s X₂ Y₂ := by
  intro t ht
  rcases mem_genDistSet_iff.mp ht with ⟨x, hx, y, hy, rfl⟩
  exact mem_genDistSet_iff.mpr ⟨x, hX hx, y, hY hy, rfl⟩

/-- If `X` and `Y` are nonempty, then `genDistSet a s X Y` is nonempty. -/
theorem genDistSet_nonempty {a : Fin d → F} {s : ℕ} {X Y : Finset (Fin d → F)}
    (hX : X.Nonempty) (hY : Y.Nonempty) :
    (genDistSet a s X Y).Nonempty := by
  rcases hX with ⟨x, hx⟩
  rcases hY with ⟨y, hy⟩
  exact ⟨genDist a s x y, mem_genDistSet_iff.mpr ⟨x, hx, y, hy, rfl⟩⟩

/-- For even degree `s`, `genDistSet a s X Y = genDistSet a s Y X`. -/
theorem genDistSet_comm_of_even (a : Fin d → F) {s : ℕ} (hs : Even s)
    (X Y : Finset (Fin d → F)) :
    genDistSet a s X Y = genDistSet a s Y X := by
  ext t
  simp only [mem_genDistSet_iff]
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩
    exact ⟨y, hy, x, hx, (genDist_comm_of_even a hs x y).symm⟩
  · rintro ⟨y, hy, x, hx, rfl⟩
    exact ⟨x, hx, y, hy, (genDist_comm_of_even a hs y x).symm⟩

/-- The cardinality of `genDistSet a s X Y` is at most `X.card * Y.card`. -/
theorem card_genDistSet_le_mul (a : Fin d → F) (s : ℕ) (X Y : Finset (Fin d → F)) :
    (genDistSet a s X Y).card ≤ X.card * Y.card := by
  rw [genDistSet_def, ← Finset.card_product]
  dsimp only
  let _ := Classical.decEq F
  exact Finset.card_image_le

/-- Over a finite ring `F`, `(genDistSet a s X Y).card ≤ Fintype.card F`. -/
theorem card_genDistSet_le_card [Fintype F] (a : Fin d → F) (s : ℕ)
    (X Y : Finset (Fin d → F)) :
    (genDistSet a s X Y).card ≤ Fintype.card F :=
  Finset.card_le_univ _

/-- The multiplicity of a distance value `t : F` among ordered pairs `(x, y) ∈ X × Y`, defined as
the number of pairs satisfying `genDist a s x y = t`. -/
noncomputable def genDistMul (a : Fin d → F) (s : ℕ) (X Y : Finset (Fin d → F)) (t : F) : ℕ :=
  let _ := Classical.decEq F
  ((X ×ˢ Y).filter fun p ↦ genDist a s p.1 p.2 = t).card

theorem genDistMul_def (a : Fin d → F) (s : ℕ) (X Y : Finset (Fin d → F)) (t : F) :
    genDistMul a s X Y t =
      (let _ := Classical.decEq F; ((X ×ˢ Y).filter fun p ↦ genDist a s p.1 p.2 = t).card) := by rfl

private lemma genDistMul_eq_card_filter [DecidableEq F] (a : Fin d → F) (s : ℕ)
    (X Y : Finset (Fin d → F)) (t : F) :
    genDistMul a s X Y t = ((X ×ˢ Y).filter fun p ↦ genDist a s p.1 p.2 = t).card := by
  rw [genDistMul_def]
  congr!

@[simp]
theorem genDistMul_empty_left (a : Fin d → F) (s : ℕ) (Y : Finset (Fin d → F)) (t : F) :
    genDistMul a s ∅ Y t = 0 := by
  classical
  rw [genDistMul_eq_card_filter]
  simp

@[simp]
theorem genDistMul_empty_right (a : Fin d → F) (s : ℕ) (X : Finset (Fin d → F)) (t : F) :
    genDistMul a s X ∅ t = 0 := by
  classical
  rw [genDistMul_eq_card_filter]
  simp

/-- Monotonicity of `genDistMul` in both finite point sets. -/
theorem genDistMul_mono {a : Fin d → F} {s : ℕ} {X₁ X₂ Y₁ Y₂ : Finset (Fin d → F)}
    (hX : X₁ ⊆ X₂) (hY : Y₁ ⊆ Y₂) (t : F) :
    genDistMul a s X₁ Y₁ t ≤ genDistMul a s X₂ Y₂ t := by
  classical
  rw [genDistMul_eq_card_filter, genDistMul_eq_card_filter]
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.product_subset_product hX hY))

/-- Any value `t ∉ genDistSet a s X Y` has multiplicity zero. -/
theorem genDistMul_eq_zero_of_notMem {a : Fin d → F} {s : ℕ} {X Y : Finset (Fin d → F)} {t : F}
    (ht : t ∉ genDistSet a s X Y) :
    genDistMul a s X Y t = 0 := by
  classical
  rw [genDistMul_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro ⟨x, y⟩ hxy rfl
  rw [Finset.mem_product] at hxy
  exact ht (mem_genDistSet_iff.mpr ⟨x, hxy.1, y, hxy.2, rfl⟩)

/-- A value `t : F` has positive multiplicity if and only if `t ∈ genDistSet a s X Y`. -/
theorem genDistMul_pos_iff {a : Fin d → F} {s : ℕ} {X Y : Finset (Fin d → F)} {t : F} :
    0 < genDistMul a s X Y t ↔ t ∈ genDistSet a s X Y := by
  classical
  rw [genDistMul_eq_card_filter, Finset.card_pos, Finset.filter_nonempty_iff, mem_genDistSet_iff]
  constructor
  · rintro ⟨⟨x, y⟩, hxy, hdist⟩
    rw [Finset.mem_product] at hxy
    exact ⟨x, hxy.1, y, hxy.2, hdist⟩
  · rintro ⟨x, hx, y, hy, hdist⟩
    exact ⟨(x, y), Finset.mem_product.mpr ⟨hx, hy⟩, hdist⟩

/-- Summing `genDistMul a s X Y t` over `t ∈ genDistSet a s X Y` recovers `X.card * Y.card`. -/
theorem sum_genDistMul_genDistSet_eq_card_mul_card (a : Fin d → F) (s : ℕ)
    (X Y : Finset (Fin d → F)) :
    ∑ t ∈ genDistSet a s X Y, genDistMul a s X Y t = X.card * Y.card := by
  classical
  simp_rw [genDistMul_eq_card_filter]
  have h := Finset.card_eq_sum_card_fiberwise
    (f := fun p : (Fin d → F) × (Fin d → F) ↦ genDist a s p.1 p.2)
    (s := X ×ˢ Y) (t := genDistSet a s X Y)
    (fun p hp ↦ by
      rw [Finset.mem_coe, Finset.mem_product] at hp
      exact Finset.mem_coe.mpr (mem_genDistSet_iff.mpr ⟨p.1, hp.1, p.2, hp.2, rfl⟩))
  rw [Finset.card_product] at h
  exact h.symm

/-- Over a finite ring `F`, summing `genDistMul a s X Y t` over all `t : F` yields
`X.card * Y.card`. -/
theorem sum_genDistMul_eq_card_mul_card [Fintype F] (a : Fin d → F) (s : ℕ)
    (X Y : Finset (Fin d → F)) :
    ∑ t : F, genDistMul a s X Y t = X.card * Y.card := by
  rw [← sum_genDistMul_genDistSet_eq_card_mul_card a s X Y]
  refine (Finset.sum_subset (Finset.subset_univ _) fun t _ ht ↦ ?_).symm
  exact genDistMul_eq_zero_of_notMem ht

end BasicRing

section CommRingCharP

/-- Over a commutative ring of prime characteristic `p`, the unweighted degree-`p` distance
collapses by Freshman's dream to the `p`-th power of the difference of coordinate sums. -/
theorem genDist_ones_char_apply {F : Type*} [CommRing F] (p : ℕ) [Fact p.Prime] [CharP F p]
    {d : ℕ} (x y : Fin d → F) :
    genDist (fun _ ↦ (1 : F)) p x y = ((∑ i : Fin d, x i) - ∑ i : Fin d, y i) ^ p := by
  have hsum := map_sum (frobenius F p) (fun i : Fin d ↦ x i - y i) Finset.univ
  simp only [frobenius_def, Finset.sum_sub_distrib] at hsum
  simpa using hsum.symm

end CommRingCharP

/-! ### Cauchy–Schwarz `L²`-to-cardinality reduction -/

/-- **Cauchy–Schwarz `L²`-to-cardinality reduction**: if the `L²` distance-multiplicity energy
satisfies `∑ t, genDistMul(t)^2 ≤ |X|^2 |Y|^2 / |F| + K |F|^d |X| |Y|` with `0 ≤ K` and
`|X| |Y| ≥ C |F|^(d + 1)` with `0 < C`, then `(C / (C + K)) |F| ≤ |genDistSet a s X Y|`. -/
theorem card_genDistSet_ge_of_sum_genDistMul_sq_le
    {F : Type*} [Field F] [Fintype F] {d s : ℕ} {a : Fin d → F}
    {X Y : Finset (Fin d → F)} {K C : ℝ} (hK : 0 ≤ K) (hC : 0 < C)
    (hL2 : (∑ t : F, (genDistMul a s X Y t : ℝ) ^ 2) ≤
      (X.card : ℝ) ^ 2 * (Y.card : ℝ) ^ 2 / (Fintype.card F : ℝ) +
        K * (Fintype.card F : ℝ) ^ d * (X.card : ℝ) * (Y.card : ℝ))
    (hXY : C * (Fintype.card F : ℝ) ^ (d + 1) ≤ (X.card : ℝ) * (Y.card : ℝ)) :
    (C / (C + K)) * (Fintype.card F : ℝ) ≤ ((genDistSet a s X Y).card : ℝ) := by
  set q : ℝ := (Fintype.card F : ℝ)
  set M : ℝ := (X.card : ℝ) * (Y.card : ℝ)
  set Δ : Finset F := genDistSet a s X Y
  have hq_pos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  have hM_pos : 0 < M := lt_of_lt_of_le (by positivity) hXY
  have hCK_pos : 0 < C + K := by linarith
  have hsum_Δ : ∑ t ∈ Δ, (genDistMul a s X Y t : ℝ) = M := by
    dsimp only [Δ, M]
    exact_mod_cast sum_genDistMul_genDistSet_eq_card_mul_card a s X Y
  have hcs : M ^ 2 ≤ (Δ.card : ℝ) * ∑ t ∈ Δ, (genDistMul a s X Y t : ℝ) ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Δ (fun _ ↦ (1 : ℝ))
      (fun t ↦ (genDistMul a s X Y t : ℝ))
    simpa [hsum_Δ] using h
  have hsub : ∑ t ∈ Δ, (genDistMul a s X Y t : ℝ) ^ 2 ≤
      ∑ t : F, (genDistMul a s X Y t : ℝ) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Δ) (fun _ _ _ ↦ sq_nonneg _)
  have hstep1 : M ^ 2 ≤ (Δ.card : ℝ) * (M ^ 2 / q + K * q ^ d * M) := by
    refine hcs.trans (mul_le_mul_of_nonneg_left (hsub.trans ?_) (Nat.cast_nonneg _))
    simpa only [M, mul_pow, mul_assoc] using hL2
  have hKM : C * q * (K * q ^ d * M) ≤ K * M ^ 2 := by
    have hmul : K * M * (C * q ^ (d + 1)) ≤ K * M * M :=
      mul_le_mul_of_nonneg_left hXY (by positivity)
    calc C * q * (K * q ^ d * M)
        = K * M * (C * (q ^ d * q)) := by ring
      _ = K * M * (C * q ^ (d + 1)) := by rw [← pow_succ]
      _ ≤ K * M * M := hmul
      _ = K * M ^ 2 := by ring
  have hstep2 : C * q * M ^ 2 ≤ (Δ.card : ℝ) * ((C + K) * M ^ 2) := by
    have hmul := mul_le_mul_of_nonneg_left hstep1 (show 0 ≤ C * q by positivity)
    have hdist : C * q * ((Δ.card : ℝ) * (M ^ 2 / q + K * q ^ d * M)) =
        (Δ.card : ℝ) * (C * M ^ 2 + C * q * (K * q ^ d * M)) := by
      have hdiv : q * (M ^ 2 / q) = M ^ 2 := mul_div_cancel₀ (M ^ 2) hq_pos.ne'
      calc C * q * ((Δ.card : ℝ) * (M ^ 2 / q + K * q ^ d * M))
          = (Δ.card : ℝ) * (C * (q * (M ^ 2 / q)) + C * q * (K * q ^ d * M)) := by ring
        _ = (Δ.card : ℝ) * (C * M ^ 2 + C * q * (K * q ^ d * M)) := by rw [hdiv]
    rw [hdist] at hmul
    refine hmul.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    linarith
  have hstep3 : C * q ≤ (Δ.card : ℝ) * (C + K) := by
    have hM2_pos : 0 < M ^ 2 := sq_pos_of_pos hM_pos
    exact le_of_mul_le_mul_right (by simpa only [mul_assoc] using hstep2) hM2_pos
  rwa [div_mul_eq_mul_div, div_le_iff₀ hCK_pos]

/-! ### Base Case 1: Weighted quadratic distance (`s = 2`, odd characteristic) -/

section QuadraticL2

private lemma addChar_sum_eq_prod {F : Type*} [AddCommMonoid F] {ι : Type*}
    (e : AddChar F ℂ) (s : Finset ι) (g : ι → F) :
    e (∑ i ∈ s, g i) = ∏ i ∈ s, e (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, e.map_add_eq_mul, ih, Finset.prod_insert ha]

private lemma sum_genDistMul_sq_eq_exp_sum {F : Type*} [Field F] [Fintype F]
    {e : AddChar F ℂ} (he : e.IsPrimitive) {d s : ℕ} (a : Fin d → F)
    (X Y : Finset (Fin d → F)) :
    (∑ t : F, (genDistMul a s X Y t : ℝ) ^ 2) =
      (Fintype.card F : ℝ)⁻¹ *
        ∑ ξ : F, ‖∑ x ∈ X, ∑ y ∈ Y, e (ξ * genDist a s x y)‖ ^ 2 := by
  classical
  set P := X ×ˢ Y
  set f : (Fin d → F) × (Fin d → F) → F := fun p ↦ genDist a s p.1 p.2
  set S : F → ℂ := fun ξ ↦ ∑ x ∈ X, ∑ y ∈ Y, e (ξ * genDist a s x y)
  have hq : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hS_prod (ξ : F) : S ξ = ∑ p ∈ P, e (ξ * f p) := by
    simp only [S, P, f, Finset.sum_product]
  have hS_star (ξ : F) : star (S ξ) = ∑ p ∈ P, e (-(ξ * f p)) := by
    rw [hS_prod, star_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [RCLike.star_def, ← AddChar.map_neg_eq_conj]
  have hcount : (∑ t : F, (genDistMul a s X Y t : ℂ) ^ 2) =
      ∑ p₁ ∈ P, ∑ p₂ ∈ P, (if f p₁ = f p₂ then (1 : ℂ) else 0) := by
    have hmul (t : F) : (genDistMul a s X Y t : ℂ) =
        ∑ p ∈ P, (if f p = t then (1 : ℂ) else 0) := by
      rw [genDistMul_eq_card_filter, Finset.card_filter, Nat.cast_sum]
      simp [P, f]
    simp_rw [hmul, sq, Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p₁ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p₂ _ ↦ ?_
    by_cases hfp : f p₁ = f p₂
    · simp [hfp]
    · have hzero (t : F) :
          (if f p₁ = t then (1 : ℂ) else 0) * (if f p₂ = t then 1 else 0) = 0 := by
        by_cases ht : f p₁ = t
        · subst ht; simp [Ne.symm hfp]
        · simp [ht]
      simp [hfp, hzero]
  have horth (p₁ p₂ : (Fin d → F) × (Fin d → F)) :
      (if f p₁ = f p₂ then (1 : ℂ) else 0) =
        (Fintype.card F : ℂ)⁻¹ * ∑ ξ : F, e (ξ * (f p₁ - f p₂)) := by
    have hshift := AddChar.sum_mulShift (f p₁ - f p₂) he
    rw [hshift]
    by_cases h : f p₁ = f p₂
    · simp [h, hq]
    · simp [h, sub_ne_zero.mpr h]
  have hcomplex :
      (∑ t : F, (genDistMul a s X Y t : ℂ) ^ 2) =
        (Fintype.card F : ℂ)⁻¹ * ∑ ξ : F, (‖S ξ‖ : ℂ) ^ 2 := by
    rw [hcount]
    simp_rw [horth, ← Finset.mul_sum]
    congr 1
    have hsplit (p₁ p₂ : (Fin d → F) × (Fin d → F)) (ξ : F) :
        e (ξ * (f p₁ - f p₂)) = e (ξ * f p₁) * e (-(ξ * f p₂)) := by
      rw [← e.map_add_eq_mul]
      congr 1
      ring
    simp_rw [hsplit]
    calc ∑ p₁ ∈ P, ∑ p₂ ∈ P, ∑ ξ : F, e (ξ * f p₁) * e (-(ξ * f p₂))
        = ∑ p₁ ∈ P, ∑ ξ : F, ∑ p₂ ∈ P, e (ξ * f p₁) * e (-(ξ * f p₂)) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ ξ : F, ∑ p₁ ∈ P, ∑ p₂ ∈ P, e (ξ * f p₁) * e (-(ξ * f p₂)) := Finset.sum_comm
      _ = ∑ ξ : F, S ξ * star (S ξ) := by
          refine Finset.sum_congr rfl fun ξ _ ↦ ?_
          rw [hS_star, hS_prod, Finset.sum_mul_sum]
      _ = ∑ ξ : F, (‖S ξ‖ : ℂ) ^ 2 := by
          refine Finset.sum_congr rfl fun ξ _ ↦ ?_
          rw [RCLike.star_def, RCLike.mul_conj]
          simp
  apply Complex.ofReal_injective
  push_cast
  exact hcomplex

private lemma norm_vecFourier_quadKernel_sq {F : Type*} [Field F] [Fintype F]
    (hchar : ringChar F ≠ 2) {e : AddChar F ℂ} (he : e.IsPrimitive) {d : ℕ}
    {a : Fin d → F} (ha : ∀ i, a i ≠ 0) {ξ : F} (hξ : ξ ≠ 0) (m : Fin d → F) :
    ‖PaperLib.FiniteFieldDistance.vecFourier e
        (fun z : Fin d → F ↦ e (ξ * ∑ i, a i * z i ^ 2)) m‖ ^ 2 =
      ((Fintype.card F : ℝ) ^ d)⁻¹ := by
  classical
  set q : ℝ := (Fintype.card F : ℝ)
  have hq_pos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  have hχ : (quadraticChar F).ringHomComp (Int.castRingHom ℂ) ≠ 1 :=
    (MulChar.ringHomComp_ne_one_iff (f := Int.castRingHom ℂ) Int.cast_injective).mpr
      (quadraticChar_ne_one hchar)
  have hG : ‖gaussSum ((quadraticChar F).ringHomComp (Int.castRingHom ℂ)) e‖ ^ 2 = q := by
    rw [TauCeti.norm_gaussSum hχ he, Real.sq_sqrt (Nat.cast_nonneg _)]
  have hfac :
      (∑ z : Fin d → F, e (ξ * ∑ i, a i * z i ^ 2) * e (-(z ⬝ᵥ m))) =
        ∏ i : Fin d, ∑ u : F, e ((ξ * a i) * u ^ 2 + (-m i) * u) := by
    have hterm (z : Fin d → F) :
        e (ξ * ∑ i, a i * z i ^ 2) * e (-(z ⬝ᵥ m)) =
          ∏ i : Fin d, e ((ξ * a i) * z i ^ 2 + (-m i) * z i) := by
      rw [← e.map_add_eq_mul, ← addChar_sum_eq_prod]
      congr 1
      simp only [dotProduct, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    simp_rw [hterm]
    exact (Fintype.prod_sum fun (i : Fin d) (u : F) ↦
      e ((ξ * a i) * u ^ 2 + (-m i) * u)).symm
  have h1d (i : Fin d) : ‖∑ u : F, e ((ξ * a i) * u ^ 2 + (-m i) * u)‖ ^ 2 = q := by
    have hξa : ξ * a i ≠ 0 := mul_ne_zero hξ (ha i)
    rw [PlanarDistance.sum_addChar_mul_sq_add_mul_eq_gaussSum hchar he hξa (-m i)]
    simp only [norm_mul, e.norm_apply, one_mul, mul_pow, hG]
    have hchi : ‖((quadraticChar F (ξ * a i) : ℤ) : ℂ)‖ ^ 2 = 1 := by
      rcases quadraticChar_dichotomy hξa with h | h <;> simp [h]
    rw [hchi, one_mul]
  rw [PaperLib.FiniteFieldDistance.vecFourier_def, hfac, norm_mul, mul_pow, norm_inv, norm_pow,
    Complex.norm_natCast, norm_prod, ← Finset.prod_pow]
  simp_rw [h1d]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  field_simp [hq_pos.ne']
  rfl

private lemma norm_expSum_genDist_two_sq_le {F : Type*} [Field F] [Fintype F]
    (hchar : ringChar F ≠ 2) {e : AddChar F ℂ} (he : e.IsPrimitive) {d : ℕ}
    {a : Fin d → F} (ha : ∀ i, a i ≠ 0) {ξ : F} (hξ : ξ ≠ 0)
    (X Y : Finset (Fin d → F)) :
    ‖∑ x ∈ X, ∑ y ∈ Y, e (ξ * genDist a 2 x y)‖ ^ 2 ≤
      (Fintype.card F : ℝ) ^ d * (X.card : ℝ) * (Y.card : ℝ) := by
  classical
  set q : ℝ := (Fintype.card F : ℝ)
  have hq_pos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  have hqC : (Fintype.card F : ℂ) ^ d ≠ 0 :=
    pow_ne_zero d (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  set K : (Fin d → F) → ℂ := fun z ↦ e (ξ * ∑ i, a i * z i ^ 2)
  set indX := PaperLib.FiniteFieldDistance.finsetIndicator X
  set indY := PaperLib.FiniteFieldDistance.finsetIndicator Y
  have hfourier :
      (∑ x ∈ X, ∑ y ∈ Y, e (ξ * genDist a 2 x y)) =
        (Fintype.card F : ℂ) ^ (2 * d) *
          ∑ m : Fin d → F, PaperLib.FiniteFieldDistance.vecFourier e indX (-m) *
            PaperLib.FiniteFieldDistance.vecFourier e indY m *
            PaperLib.FiniteFieldDistance.vecFourier e K m := by
    have hind :
        (∑ x ∈ X, ∑ y ∈ Y, e (ξ * genDist a 2 x y)) =
          ∑ x : Fin d → F, ∑ y : Fin d → F, indX x * (indY y * K (x - y)) := by
      have hy (x : Fin d → F) :
          ∑ y : Fin d → F, indY y * K (x - y) = ∑ y ∈ Y, K (x - y) := by
        simp [indY, PaperLib.FiniteFieldDistance.finsetIndicator_apply]
      have hx :
          ∑ x : Fin d → F, indX x * ∑ y ∈ Y, K (x - y) =
            ∑ x ∈ X, ∑ y ∈ Y, K (x - y) := by
        simp [indX, PaperLib.FiniteFieldDistance.finsetIndicator_apply]
      simp_rw [← Finset.mul_sum, hy, hx, K, genDist_apply, Pi.sub_apply]
    rw [hind]
    have hinv (x y : Fin d → F) :
        K (x - y) = ∑ m : Fin d → F,
          e (-(x ⬝ᵥ (-m))) * e (-(y ⬝ᵥ m)) * PaperLib.FiniteFieldDistance.vecFourier e K m := by
      rw [← PaperLib.FiniteFieldDistance.vecFourier_inversion he K (x - y)]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [← e.map_add_eq_mul]
      congr 1
      rw [dotProduct_neg, neg_neg, dotProduct_sub, dotProduct_comm m x, dotProduct_comm m y,
        sub_eq_add_neg]
    have hswap :
        (∑ x : Fin d → F, ∑ y : Fin d → F, indX x * (indY y * K (x - y))) =
          ∑ m : Fin d → F,
            (∑ x : Fin d → F, indX x * e (-(x ⬝ᵥ (-m)))) *
              (∑ y : Fin d → F, indY y * e (-(y ⬝ᵥ m))) *
              PaperLib.FiniteFieldDistance.vecFourier e K m := by
      calc (∑ x : Fin d → F, ∑ y : Fin d → F, indX x * (indY y * K (x - y)))
          = ∑ x : Fin d → F, ∑ m : Fin d → F, ∑ y : Fin d → F,
              indX x * (indY y * (e (-(x ⬝ᵥ (-m))) * e (-(y ⬝ᵥ m)) *
                PaperLib.FiniteFieldDistance.vecFourier e K m)) := by
            simp_rw [hinv, Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ m : Fin d → F, ∑ x : Fin d → F, ∑ y : Fin d → F,
              indX x * (indY y * (e (-(x ⬝ᵥ (-m))) * e (-(y ⬝ᵥ m)) *
                PaperLib.FiniteFieldDistance.vecFourier e K m)) := Finset.sum_comm
        _ = _ := by
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            rw [Finset.sum_mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun y _ ↦ by ring
    rw [hswap, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hX_sum : ∑ x : Fin d → F, indX x * e (-(x ⬝ᵥ (-m))) =
        (Fintype.card F : ℂ) ^ d * PaperLib.FiniteFieldDistance.vecFourier e indX (-m) := by
      rw [PaperLib.FiniteFieldDistance.vecFourier_def, ← mul_assoc, mul_inv_cancel₀ hqC, one_mul]
    have hY_sum : ∑ y : Fin d → F, indY y * e (-(y ⬝ᵥ m)) =
        (Fintype.card F : ℂ) ^ d * PaperLib.FiniteFieldDistance.vecFourier e indY m := by
      rw [PaperLib.FiniteFieldDistance.vecFourier_def, ← mul_assoc, mul_inv_cancel₀ hqC, one_mul]
    rw [hX_sum, hY_sum, two_mul, pow_add]
    ring
  have hnorm_le :
      ‖∑ x ∈ X, ∑ y ∈ Y, e (ξ * genDist a 2 x y)‖ ≤
        q ^ (2 * d) * ∑ m : Fin d → F,
          ‖PaperLib.FiniteFieldDistance.vecFourier e indX (-m)‖ *
            (‖PaperLib.FiniteFieldDistance.vecFourier e indY m‖ *
              ‖PaperLib.FiniteFieldDistance.vecFourier e K m‖) := by
    rw [hfourier, norm_mul, norm_pow, Complex.norm_natCast]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (by positivity)
    refine Finset.sum_le_sum fun m _ ↦ ?_
    rw [norm_mul, norm_mul, mul_assoc]
  have hsq_le :
      ‖∑ x ∈ X, ∑ y ∈ Y, e (ξ * genDist a 2 x y)‖ ^ 2 ≤
        (q ^ (2 * d)) ^ 2 *
          ((∑ m : Fin d → F, ‖PaperLib.FiniteFieldDistance.vecFourier e indX (-m)‖ ^ 2) *
            ∑ m : Fin d → F, (‖PaperLib.FiniteFieldDistance.vecFourier e indY m‖ *
              ‖PaperLib.FiniteFieldDistance.vecFourier e K m‖) ^ 2) := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
    rw [mul_pow] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun m ↦ ‖PaperLib.FiniteFieldDistance.vecFourier e indX (-m)‖)
      (fun m ↦ ‖PaperLib.FiniteFieldDistance.vecFourier e indY m‖ *
        ‖PaperLib.FiniteFieldDistance.vecFourier e K m‖)
  have hX_par :
      ∑ m : Fin d → F, ‖PaperLib.FiniteFieldDistance.vecFourier e indX (-m)‖ ^ 2 =
        (X.card : ℝ) / q ^ d := by
    have hneg :
        ∑ m : Fin d → F, ‖PaperLib.FiniteFieldDistance.vecFourier e indX (-m)‖ ^ 2 =
          ∑ m : Fin d → F, ‖PaperLib.FiniteFieldDistance.vecFourier e indX m‖ ^ 2 :=
      Fintype.sum_equiv (Equiv.neg (Fin d → F)) _ _ fun _ ↦ rfl
    rw [hneg, PaperLib.FiniteFieldDistance.sum_norm_vecFourier_finsetIndicator_sq he X]
  have hY_par :
      ∑ m : Fin d → F, (‖PaperLib.FiniteFieldDistance.vecFourier e indY m‖ *
          ‖PaperLib.FiniteFieldDistance.vecFourier e K m‖) ^ 2 =
        ((Y.card : ℝ) / q ^ d) * (q ^ d)⁻¹ := by
    have hK_norm (m : Fin d → F) :
        (‖PaperLib.FiniteFieldDistance.vecFourier e indY m‖ *
          ‖PaperLib.FiniteFieldDistance.vecFourier e K m‖) ^ 2 =
          ‖PaperLib.FiniteFieldDistance.vecFourier e indY m‖ ^ 2 * (q ^ d)⁻¹ := by
      rw [mul_pow, norm_vecFourier_quadKernel_sq hchar he ha hξ m]
    simp_rw [hK_norm, ← Finset.sum_mul]
    rw [PaperLib.FiniteFieldDistance.sum_norm_vecFourier_finsetIndicator_sq he Y]
  refine hsq_le.trans_eq ?_
  rw [hX_par, hY_par, ← pow_mul]
  have hpow : 2 * d * 2 = 3 * d + d := by omega
  rw [hpow, pow_add, show q ^ (3 * d) = q ^ d * q ^ d * q ^ d by rw [← pow_add, ← pow_add]; ring_nf]
  field_simp [hq_pos.ne']

/-- **Unconditional weighted quadratic `L²` multiplicity bound (`s = 2`)**: over a finite field `F`
with `ringChar F ≠ 2` and nonvanishing coordinate weights `∀ i, a i ≠ 0`,
`∑ t : F, genDistMul(t)^2 ≤ |X|^2 |Y|^2 / |F| + |F|^d |X| |Y|`. -/
theorem sum_genDistMul_two_sq_le
    {F : Type*} [Field F] [Fintype F] (hchar : ringChar F ≠ 2)
    {d : ℕ} {a : Fin d → F} (ha : ∀ i, a i ≠ 0) (X Y : Finset (Fin d → F)) :
    (∑ t : F, (genDistMul a 2 X Y t : ℝ) ^ 2) ≤
      (X.card : ℝ) ^ 2 * (Y.card : ℝ) ^ 2 / (Fintype.card F : ℝ) +
        (Fintype.card F : ℝ) ^ d * (X.card : ℝ) * (Y.card : ℝ) := by
  classical
  let e := AddChar.FiniteField.stdAddChar F
  have he : e.IsPrimitive := AddChar.FiniteField.isPrimitive_stdAddChar F
  set q : ℝ := (Fintype.card F : ℝ)
  have hq_pos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  rw [sum_genDistMul_sq_eq_exp_sum he a X Y,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F)), mul_add]
  have hzero : q⁻¹ * ‖∑ x ∈ X, ∑ y ∈ Y, e (0 * genDist a 2 x y)‖ ^ 2 =
      (X.card : ℝ) ^ 2 * (Y.card : ℝ) ^ 2 / q := by
    simp only [zero_mul, e.map_zero_eq_one, Finset.sum_const, nsmul_eq_mul, mul_one,
      norm_mul, Complex.norm_natCast]
    ring
  rw [hzero]
  refine add_le_add_right ?_ _
  have hsum_erase :
      ∑ ξ ∈ Finset.univ.erase (0 : F), ‖∑ x ∈ X, ∑ y ∈ Y, e (ξ * genDist a 2 x y)‖ ^ 2 ≤
        q * (q ^ d * (X.card : ℝ) * (Y.card : ℝ)) := by
    calc ∑ ξ ∈ Finset.univ.erase (0 : F), ‖∑ x ∈ X, ∑ y ∈ Y, e (ξ * genDist a 2 x y)‖ ^ 2
        ≤ ∑ _ξ ∈ Finset.univ.erase (0 : F), (q ^ d * (X.card : ℝ) * (Y.card : ℝ)) := by
          refine Finset.sum_le_sum fun ξ hξ ↦ ?_
          exact norm_expSum_genDist_two_sq_le hchar he ha (Finset.mem_erase.mp hξ).1 X Y
      _ = ((Finset.univ.erase (0 : F)).card : ℝ) * (q ^ d * (X.card : ℝ) * (Y.card : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ q * (q ^ d * (X.card : ℝ) * (Y.card : ℝ)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact Nat.cast_le.mpr (Finset.card_le_univ _)
  calc q⁻¹ * ∑ ξ ∈ Finset.univ.erase (0 : F),
          ‖∑ x ∈ X, ∑ y ∈ Y, e (ξ * genDist a 2 x y)‖ ^ 2
      ≤ q⁻¹ * (q * (q ^ d * (X.card : ℝ) * (Y.card : ℝ))) :=
        mul_le_mul_of_nonneg_left hsum_erase (by positivity)
    _ = q ^ d * (X.card : ℝ) * (Y.card : ℝ) := by
        rw [← mul_assoc, inv_mul_cancel₀ hq_pos.ne', one_mul]

/-- **Weighted quadratic distance-set lower bound (`s = 2`)**: over a finite field `F` with
`ringChar F ≠ 2` and `∀ i, a i ≠ 0`, if `|X| |Y| ≥ C |F|^(d + 1)` with `0 < C`, then
`(C / (C + 1)) |F| ≤ |genDistSet a 2 X Y|`. -/
theorem card_genDistSet_two_ge
    {F : Type*} [Field F] [Fintype F] (hchar : ringChar F ≠ 2)
    {d : ℕ} {a : Fin d → F} (ha : ∀ i, a i ≠ 0) {X Y : Finset (Fin d → F)}
    {C : ℝ} (hC : 0 < C)
    (hXY : C * (Fintype.card F : ℝ) ^ (d + 1) ≤ (X.card : ℝ) * (Y.card : ℝ)) :
    (C / (C + 1)) * (Fintype.card F : ℝ) ≤ ((genDistSet a 2 X Y).card : ℝ) := by
  refine card_genDistSet_ge_of_sum_genDistMul_sq_le zero_le_one hC ?_ hXY
  simpa using sum_genDistMul_two_sq_le hchar ha X Y

end QuadraticL2

/-! ### Base Case 2: Dimension `d = 1` for arbitrary degree `s ≥ 1` -/

/-- **One-dimensional generalized distance-set bound (`d = 1`, `s ≥ 1`)**: over any finite field
`F` (of arbitrary characteristic), for `1 ≤ s`, `a 0 ≠ 0`, and `|X| |Y| ≥ C |F|^2` with `0 < C`,
`(C / s) |F| ≤ |genDistSet a s X Y|`. -/
theorem card_genDistSet_dim_one_ge
    {F : Type*} [Field F] [Fintype F] {s : ℕ} (hs : 1 ≤ s)
    {a : Fin 1 → F} (ha : a 0 ≠ 0) {X Y : Finset (Fin 1 → F)}
    {C : ℝ} (hC : 0 < C)
    (hXY : C * (Fintype.card F : ℝ) ^ 2 ≤ (X.card : ℝ) * (Y.card : ℝ)) :
    (C / (s : ℝ)) * (Fintype.card F : ℝ) ≤ ((genDistSet a s X Y).card : ℝ) := by
  classical
  set q : ℝ := (Fintype.card F : ℝ)
  have hq_pos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
  have hcard_fin1 : Fintype.card (Fin 1 → F) = Fintype.card F := by simp
  have hY_le : Y.card ≤ Fintype.card F := (Finset.card_le_univ Y).trans_eq hcard_fin1
  have hXY_pos : 0 < (X.card : ℝ) * (Y.card : ℝ) := lt_of_lt_of_le (by positivity) hXY
  have hY_ne : Y.Nonempty := by
    by_contra hY0
    rw [Finset.not_nonempty_iff_eq_empty.mp hY0] at hXY_pos
    simp at hXY_pos
  rcases hY_ne with ⟨y₀, hy₀⟩
  have hX_ge : C * q ≤ (X.card : ℝ) := by
    have h1 : C * q * q ≤ (X.card : ℝ) * q := by
      calc C * q * q = C * q ^ 2 := by ring
        _ ≤ (X.card : ℝ) * (Y.card : ℝ) := hXY
        _ ≤ (X.card : ℝ) * q :=
          mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hY_le) (Nat.cast_nonneg _)
    exact le_of_mul_le_mul_right h1 hq_pos
  have hcard_nat : X.card ≤ s * (genDistSet a s X Y).card := by
    refine Finset.card_le_mul_card_image_of_maps_to
      (f := fun x : Fin 1 → F ↦ genDist a s x y₀)
      (fun x hx ↦ mem_genDistSet_iff.mpr ⟨x, hx, y₀, hy₀, rfl⟩) s fun t _ ↦ ?_
    let e₁ : (Fin 1 → F) → F := fun x ↦ x 0 - y₀ 0
    have he₁_inj : Function.Injective e₁ := fun x₁ x₂ h ↦
      funext fun i ↦ by fin_cases i; exact sub_left_injective h
    let Q : Polynomial F := Polynomial.X ^ s - Polynomial.C (t / a 0)
    have hQ_coeff : Q.coeff s = 1 := by
      simp [Q, Polynomial.coeff_X_pow, Polynomial.coeff_C, Nat.ne_of_gt hs]
    have hQ_ne : Q ≠ 0 := fun h ↦ by simp [h] at hQ_coeff
    have hQ_deg : Q.natDegree ≤ s := by
      refine (Polynomial.natDegree_sub_le _ _).trans ?_
      simp
    let fib := X.filter fun x : Fin 1 → F ↦ genDist a s x y₀ = t
    have hsub : fib.image e₁ ⊆ Q.roots.toFinset := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨x, hx, rfl⟩
      have hdist : a 0 * (x 0 - y₀ 0) ^ s = t := by
        simpa [genDist_apply] using (Finset.mem_filter.mp hx).2
      have hpow : (x 0 - y₀ 0) ^ s = t / a 0 :=
        (eq_div_iff ha).mpr (by rw [mul_comm]; exact hdist)
      have hroot : Q.IsRoot (x 0 - y₀ 0) := by
        simp [Q, Polynomial.IsRoot, hpow]
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hQ_ne).mpr hroot)
    calc fib.card = (fib.image e₁).card := (Finset.card_image_of_injective _ he₁_inj).symm
      _ ≤ Q.roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ Q.roots.card := Multiset.toFinset_card_le _
      _ ≤ Q.natDegree := Polynomial.card_roots' Q
      _ ≤ s := hQ_deg
  have hcard_real : (X.card : ℝ) ≤ (s : ℝ) * ((genDistSet a s X Y).card : ℝ) := by
    exact_mod_cast hcard_nat
  have hle : C * q ≤ ((genDistSet a s X Y).card : ℝ) * (s : ℝ) := by
    linarith [hX_ge, hcard_real]
  rwa [div_mul_eq_mul_div, div_le_iff₀ hs_pos]

/-! ### Hypothesis-Sharpness Counterexamples (`s = p`, `(s : F) = 0`) -/

section CharPowCounterexample

/-- **Symmetric characteristic-`p` generalized-distance counterexample**: for every prime `p`,
every dimension `d ≥ 2`, every `C : ℝ`, and every `ε > 0`, there exist a finite field `F : Type u`
of characteristic `p` and a subset `X ⊆ Fin d → F` such that `|X|^2 ≥ C |F|^(d + 1)` while the
unweighted degree-`p` distance set satisfies `|genDistSet 1 p X X| < ε |F|`. -/
theorem exists_char_pow_genDistSet_symmetric_counterexample.{u}
    (p : ℕ) [hp : Fact p.Prime] {d : ℕ} (hd : 2 ≤ d) (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (F : Type u) (_ : Field F) (_ : Fintype F) (_ : CharP F p)
      (X : Finset (Fin d → F)),
      C * (Fintype.card F : ℝ) ^ (d + 1) ≤ (X.card : ℝ) ^ 2 ∧
        ((genDistSet (fun _ ↦ (1 : F)) p X X).card : ℝ) < ε * (Fintype.card F : ℝ) := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 2 := ⟨d - 2, by omega⟩
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  obtain ⟨r, hr_lt⟩ := pow_unbounded_of_one_lt C hp1
  have hCr : C ≤ (p : ℝ) ^ (2 * r) :=
    hr_lt.le.trans (pow_le_pow_right₀ hp1.le (by omega))
  obtain ⟨k₀, hk₀⟩ := pow_unbounded_of_one_lt ε⁻¹ hp1
  set k : ℕ := k₀ + 1
  have hk_gt : ε⁻¹ < (p : ℝ) ^ k :=
    hk₀.trans_le (pow_le_pow_right₀ hp1.le (by omega))
  set n : ℕ := r + k
  have hn0 : 2 * n ≠ 0 := by omega
  let L : Type := GaloisField p (2 * n)
  let F : Type u := ULift.{u} L
  let instFin : Fintype F := Fintype.ofFinite F
  have hcharL : CharP L p := (Algebra.charP_iff (ZMod p) L p).mp inferInstance
  have hcharF : CharP F p :=
    (ULift.ringEquiv (R := L)).toRingHom.charP ULift.ringEquiv.injective p
  have hcardF : @Fintype.card F instFin = p ^ (2 * n) := by
    rw [← @Nat.card_eq_fintype_card F instFin, Nat.card_ulift]
    exact GaloisField.card p (2 * n) hn0
  have hfinrank : Module.finrank (ZMod p) L = 2 * n := GaloisField.finrank p hn0
  let φ : (Fin (2 * n) → ZMod p) ≃ₗ[ZMod p] L :=
    LinearEquiv.ofFinrankEq (Fin (2 * n) → ZMod p) L
      (by rw [Module.finrank_fin_fun, hfinrank])
  let extVec : (Fin (n + r) → ZMod p) → (Fin (2 * n) → ZMod p) :=
    fun u j ↦ if hj : j.val < n + r then u ⟨j.val, hj⟩ else 0
  have hext_inj : Function.Injective extVec := fun u₁ u₂ heq ↦
    funext fun i ↦ by
      have hi := congrFun heq ⟨i.val, by omega⟩
      simpa [extVec, i.isLt] using hi
  have hext_sub (u₁ u₂ : Fin (n + r) → ZMod p) :
      extVec (u₁ - u₂) = extVec u₁ - extVec u₂ :=
    funext fun j ↦ by
      simp only [extVec, Pi.sub_apply]
      split_ifs <;> simp
  let ι : (Fin (n + r) → ZMod p) → F := fun u ↦ ULift.up (φ (extVec u))
  have hι_inj : Function.Injective ι := ULift.up_injective.comp (φ.injective.comp hext_inj)
  have hι_sub (u₁ u₂ : Fin (n + r) → ZMod p) : ι (u₁ - u₂) = ι u₁ - ι u₂ := by
    simp only [ι, hext_sub, map_sub]
    rfl
  let Φ : (Fin (m + 1) → F) × (Fin (n + r) → ZMod p) → (Fin (m + 2) → F) :=
    fun wu ↦ Fin.cons (ι wu.2 - ∑ j : Fin (m + 1), wu.1 j) wu.1
  have hsum_Φ (wu : (Fin (m + 1) → F) × (Fin (n + r) → ZMod p)) :
      ∑ i : Fin (m + 2), Φ wu i = ι wu.2 := by
    simp [Φ, Fin.sum_univ_succ]
  have hΦ_inj : Function.Injective Φ := fun wu₁ wu₂ h ↦ by
    have hw : wu₁.1 = wu₂.1 := by simpa [Φ] using congrArg Fin.tail h
    have hu : ι wu₁.2 = ι wu₂.2 := by rw [← hsum_Φ wu₁, ← hsum_Φ wu₂, h]
    exact Prod.ext hw (hι_inj hu)
  let _ : Fintype F := instFin
  let X : Finset (Fin (m + 2) → F) := Finset.univ.image Φ
  have hX_card : X.card = Fintype.card F ^ (m + 1) * p ^ (n + r) := by
    rw [Finset.card_image_of_injective _ hΦ_inj, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fun, Fintype.card_fin, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have hΔ_le : (genDistSet (fun _ ↦ (1 : F)) p X X).card ≤ p ^ (n + r) := by
    let S : Finset F := Finset.univ.image fun u : Fin (n + r) → ZMod p ↦ (ι u) ^ p
    have hsub : genDistSet (fun _ ↦ (1 : F)) p X X ⊆ S := by
      intro t ht
      rcases mem_genDistSet_iff.mp ht with ⟨x, hx, y, hy, rfl⟩
      rcases Finset.mem_image.mp hx with ⟨wu₁, _, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨wu₂, _, rfl⟩
      have hval : genDist (fun _ ↦ (1 : F)) p (Φ wu₁) (Φ wu₂) = (ι (wu₁.2 - wu₂.2)) ^ p := by
        rw [@genDist_ones_char_apply F _ p hp hcharF, hsum_Φ, hsum_Φ, ← hι_sub]
      rw [hval]
      exact Finset.mem_image.mpr ⟨wu₁.2 - wu₂.2, Finset.mem_univ _, rfl⟩
    calc (genDistSet (fun _ ↦ (1 : F)) p X X).card
        ≤ S.card := Finset.card_le_card hsub
      _ ≤ Fintype.card (Fin (n + r) → ZMod p) := Finset.card_image_le
      _ = p ^ (n + r) := by rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  refine ⟨F, inferInstance, instFin, hcharF, X, ?_, ?_⟩
  · set q : ℝ := (Fintype.card F : ℝ)
    have hq_eq : q = (p : ℝ) ^ (2 * n) := by
      dsimp only [q]; exact_mod_cast hcardF
    have hq1 : (1 : ℝ) ≤ q := by
      rw [hq_eq]
      exact one_le_pow₀ hp1.le
    have hX_real : (X.card : ℝ) = q ^ (m + 1) * (p : ℝ) ^ (n + r) := by
      dsimp only [q]; exact_mod_cast hX_card
    have h2nr : (n + r) * 2 = 2 * r + 2 * n := by omega
    have hX_sq : (X.card : ℝ) ^ 2 = (p : ℝ) ^ (2 * r) * q ^ (2 * m + 3) := by
      rw [hX_real, mul_pow, ← pow_mul, ← pow_mul, h2nr, pow_add, ← hq_eq]
      have hexp : (m + 1) * 2 = 2 * m + 2 := by omega
      rw [hexp]
      ring
    rw [hX_sq]
    exact mul_le_mul hCr (pow_le_pow_right₀ hq1 (by omega)) (by positivity)
      (show 0 ≤ (p : ℝ) ^ (2 * r) by positivity)
  · set q : ℝ := (Fintype.card F : ℝ)
    have hq_eq : q = (p : ℝ) ^ (n + r) * (p : ℝ) ^ k := by
      have hexp : 2 * n = (n + r) + k := by omega
      have h1 : q = (p : ℝ) ^ (2 * n) := by
        dsimp only [q]; exact_mod_cast hcardF
      rw [h1, hexp, pow_add]
    have hΔ_real : ((genDistSet (fun _ ↦ (1 : F)) p X X).card : ℝ) ≤ (p : ℝ) ^ (n + r) := by
      exact_mod_cast hΔ_le
    have hpnr_pos : (0 : ℝ) < (p : ℝ) ^ (n + r) := by positivity
    have hlt : (p : ℝ) ^ (n + r) < ε * q := by
      have h1 : 1 < ε * (p : ℝ) ^ k := by
        have hm := mul_lt_mul_of_pos_left hk_gt hε
        rwa [mul_inv_cancel₀ hε.ne'] at hm
      calc (p : ℝ) ^ (n + r) = (p : ℝ) ^ (n + r) * 1 := (mul_one _).symm
        _ < (p : ℝ) ^ (n + r) * (ε * (p : ℝ) ^ k) :=
            mul_lt_mul_of_pos_left h1 hpnr_pos
        _ = ε * q := by rw [hq_eq]; ring
    exact hΔ_real.trans_lt hlt

/-- **Characteristic-`p` generalized-distance sharpness counterexample (`s = p`)**: for every
prime `p`, every dimension `d ≥ 2`, every `C : ℝ`, and every `ε > 0`, there exist a finite field
`F : Type u` of characteristic `p` and subsets `X, Y ⊆ Fin d → F` with
`|X| |Y| ≥ C |F|^(d + 1)` while `|genDistSet 1 p X Y| < ε |F|`, showing that positive-proportion
distance-set bounds fail whenever `(s : F) = 0`. -/
theorem exists_char_pow_genDistSet_counterexample.{u}
    (p : ℕ) [Fact p.Prime] {d : ℕ} (hd : 2 ≤ d) (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (F : Type u) (_ : Field F) (_ : Fintype F) (_ : CharP F p)
      (X Y : Finset (Fin d → F)),
      C * (Fintype.card F : ℝ) ^ (d + 1) ≤ (X.card : ℝ) * (Y.card : ℝ) ∧
        ((genDistSet (fun _ ↦ (1 : F)) p X Y).card : ℝ) < ε * (Fintype.card F : ℝ) := by
  obtain ⟨F, instField, instFin, instChar, X, hcard, hdist⟩ :=
    exists_char_pow_genDistSet_symmetric_counterexample.{u} p hd C hε
  refine ⟨F, instField, instFin, instChar, X, X, ?_, hdist⟩
  simpa only [sq] using hcard

end CharPowCounterexample

end FiniteFieldIncidence
