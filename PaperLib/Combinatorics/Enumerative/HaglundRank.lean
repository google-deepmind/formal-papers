module

public import PaperLib.Combinatorics.Enumerative.QRook
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finiteness

/-!
# Matrix Support Subspaces, Haglund's Rank Enumeration, and Degree Duality

This module connects the Garsia–Remmel $q$-rook polynomial `Combinatorics.qRookPoly` to
rank-stratified enumeration of Ferrers-supported matrices over finite fields and establishes
Haglund's rank theorem alongside degree–trailing-degree duality:

1. **Ferrers-supported matrices (`Combinatorics.FerrersBoard.supportedMatrices`)**: the
   $R$-submodule of $n \times m$ matrices over `R` vanishing outside `B`, linear equivalence with
   `B.cells → R`, dimension `B.cells.card`, and finite-ring cardinality.
2. **Haglund rank polynomials (`Combinatorics.haglundRankPoly`,
   `Combinatorics.haglundBallPoly`)**: shifted reflection of `qRookPoly`, divisibility by
   `(X - 1)^r`, nonvanishing characterization, and rightmost-column deletion recurrence.
3. **Haglund's matrix-rank enumeration theorem
   (`Combinatorics.eval_haglundRankPoly_eq_card_rank`,
   `Combinatorics.eval_haglundBallPoly_eq_card_rank_le`)**: evaluating `haglundRankPoly B r`
   at `Fintype.card F` counts rank-`r` matrices in `B.supportedMatrices F` over any finite
   field `F`.
4. **Degree–trailing-degree duality
   (`Combinatorics.natDegree_haglundRankPoly_add_natTrailingDegree_qRookPoly`,
   `Combinatorics.leadingCoeff_haglundRankPoly_eq`,
   `Combinatorics.leadingCoeff_haglundRankPoly_pos`)**: exact complementary degree identity,
   positivity of the leading coefficient, sharpness counterexample when `qRookPoly B r = 0`,
   and a finite-field verification over `ZMod 2`.

## Main declarations

- `Combinatorics.FerrersBoard.supportedMatrices`,
  `Combinatorics.FerrersBoard.mem_supportedMatrices`,
  `Combinatorics.FerrersBoard.supportedMatricesEquivFun`,
  `Combinatorics.FerrersBoard.finrank_supportedMatrices`,
  `Combinatorics.FerrersBoard.card_supportedMatrices`.
- `Combinatorics.haglundRankPoly`, `Combinatorics.haglundBallPoly`,
  `Combinatorics.haglundRankPoly_zero`, `Combinatorics.haglundRankPoly_eq_zero_iff`,
  `Combinatorics.dvd_haglundRankPoly`, `Combinatorics.haglundRankPoly_succ_col_of_le`,
  `Combinatorics.haglundRankPoly_succ_col_of_lt`.
- `Combinatorics.eval_haglundRankPoly_eq_card_rank`,
  `Combinatorics.eval_haglundRankPoly_eq_card_filter_rank`,
  `Combinatorics.eval_haglundBallPoly_eq_card_rank_le`,
  `Combinatorics.eval_haglundBallPoly_eq_card_filter_rank_le`.
- `Combinatorics.natDegree_haglundRankPoly_add_natTrailingDegree_qRookPoly`,
  `Combinatorics.leadingCoeff_haglundRankPoly_eq`,
  `Combinatorics.leadingCoeff_haglundRankPoly_pos`,
  `Combinatorics.natDegree_haglundRankPoly_add_natTrailingDegree_qRookPoly_sharp`.

## References

* Anina Gruica, Alberto Ravagnani, *Rook Theory of the Etzion-Silberstein Conjecture*,
  arXiv:2209.05114 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Polynomial

namespace Combinatorics

/-! ### Section 1: Matrix spaces supported on a Ferrers board -/

namespace FerrersBoard

section SupportedMatrices

variable {n m : ℕ}

/-- The `R`-submodule of `n × m` matrices over `R` whose entries vanish outside `B`. -/
def supportedMatrices (R : Type*) [Semiring R] (B : FerrersBoard n m) :
    Submodule R (Matrix (Fin n) (Fin m) R) where
  carrier := { M | ∀ i j, (i, j) ∉ B → M i j = 0 }
  zero_mem' _ _ _ := rfl
  add_mem' hM hN i j hij := by simp [hM i j hij, hN i j hij]
  smul_mem' r _ hM i j hij := by simp [hM i j hij]

/-- Definitional unfolding of `Combinatorics.FerrersBoard.supportedMatrices`. -/
theorem supportedMatrices_def (R : Type*) [Semiring R] (B : FerrersBoard n m) :
    (B.supportedMatrices R : Set (Matrix (Fin n) (Fin m) R)) =
      { M | ∀ i j, (i, j) ∉ B → M i j = 0 } := rfl

@[simp, grind =]
theorem mem_supportedMatrices {R : Type*} [Semiring R] {B : FerrersBoard n m}
    {M : Matrix (Fin n) (Fin m) R} :
    M ∈ B.supportedMatrices R ↔ ∀ i j, (i, j) ∉ B → M i j = 0 := Iff.rfl

/-- Decidable membership in `B.supportedMatrices R` when `R` has decidable equality. -/
instance instDecidableMemSupportedMatrices (R : Type*) [Semiring R] [DecidableEq R]
    (B : FerrersBoard n m) :
    DecidablePred (· ∈ B.supportedMatrices R) :=
  fun M ↦ decidable_of_iff
    (∀ p ∈ (Finset.univ : Finset (Fin n × Fin m)), p ∉ B → M p.1 p.2 = 0)
    ⟨fun h i j hij ↦ h (i, j) (Finset.mem_univ _) hij, fun h p _ hp ↦ h p.1 p.2 hp⟩

/-- Canonical `R`-linear equivalence between `B.supportedMatrices R` and `B.cells → R`. -/
def supportedMatricesEquivFun (R : Type*) [Semiring R] (B : FerrersBoard n m) :
    B.supportedMatrices R ≃ₗ[R] (B.cells → R) where
  toFun M c := M.val c.val.1 c.val.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f :=
    ⟨Matrix.of fun i j ↦ if h : (i, j) ∈ B then f ⟨(i, j), mem_cells.mpr h⟩ else 0,
      fun i j hij ↦ by
        simp only [Matrix.of_apply]
        split_ifs
        rfl⟩
  left_inv M := Subtype.ext <| Matrix.ext fun i j ↦ by
    simp only [Matrix.of_apply]
    split_ifs <;>
      first | rfl | exact ((mem_supportedMatrices.mp M.property) i j (by assumption)).symm
  right_inv f := funext fun ⟨⟨i, j⟩, hij⟩ ↦ by
    dsimp only
    simp only [Matrix.of_apply]
    split_ifs <;> first | rfl | exact absurd (mem_cells.mp hij) (by assumption)

@[simp]
theorem supportedMatricesEquivFun_apply {R : Type*} [Semiring R] {B : FerrersBoard n m}
    (M : B.supportedMatrices R) (c : B.cells) :
    B.supportedMatricesEquivFun R M c = M.val c.val.1 c.val.2 := rfl

@[simp]
theorem supportedMatricesEquivFun_symm_apply {R : Type*} [Semiring R] {B : FerrersBoard n m}
    (f : B.cells → R) (i : Fin n) (j : Fin m) :
    ((B.supportedMatricesEquivFun R).symm f).val i j =
      if h : (i, j) ∈ B then f ⟨(i, j), mem_cells.mpr h⟩ else 0 := rfl

/-- Over any division ring `K`, `B.supportedMatrices K` has `K`-dimension `B.cells.card`. -/
@[simp]
theorem finrank_supportedMatrices (K : Type*) [DivisionRing K] (B : FerrersBoard n m) :
    Module.finrank K (B.supportedMatrices K) = B.cells.card := by
  rw [(B.supportedMatricesEquivFun K).finrank_eq, Module.finrank_fintype_fun_eq_card,
    Fintype.card_coe]

/-- Over any finite semiring `R`, `B.supportedMatrices R` has cardinality `|R| ^ B.cells.card`. -/
theorem card_supportedMatrices (R : Type*) [Semiring R] [Fintype R] (B : FerrersBoard n m) :
    Nat.card (B.supportedMatrices R) = Fintype.card R ^ B.cells.card := by
  rw [Nat.card_congr (B.supportedMatricesEquivFun R).toEquiv, Nat.card_fun,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_coe]

/-- `Fintype.card` version of `card_supportedMatrices`. -/
@[simp]
theorem fintypeCard_supportedMatrices (R : Type*) [Semiring R] [Fintype R]
    (B : FerrersBoard n m) [Fintype (B.supportedMatrices R)] :
    Fintype.card (B.supportedMatrices R) = Fintype.card R ^ B.cells.card := by
  rw [← Nat.card_eq_fintype_card, card_supportedMatrices]

end SupportedMatrices

end FerrersBoard

/-! ### Section 2: Haglund rank and ball polynomials -/

section HaglundPoly

variable {n m : ℕ}

/-- The **Haglund rank-$r$ polynomial** of a Ferrers board `B`:
`haglundRankPoly B r = ∑ C ∈ nonAttackingRooks B r, (X - 1)^r * X^(|B| - r - inv(B, C))`. -/
noncomputable def haglundRankPoly (B : FerrersBoard n m) (r : ℕ) : ℤ[X] :=
  ∑ C ∈ nonAttackingRooks B r,
    (Polynomial.X - 1) ^ r * Polynomial.X ^ (B.cells.card - r - rookInv B C)

/-- Definitional unfolding of `Combinatorics.haglundRankPoly`. -/
theorem haglundRankPoly_def (B : FerrersBoard n m) (r : ℕ) :
    haglundRankPoly B r =
      ∑ C ∈ nonAttackingRooks B r,
        (Polynomial.X - 1) ^ r * Polynomial.X ^ (B.cells.card - r - rookInv B C) := rfl

/-- The **Haglund rank-at-most-$r$ polynomial** `∑ i ∈ range (r + 1), haglundRankPoly B i`. -/
noncomputable def haglundBallPoly (B : FerrersBoard n m) (r : ℕ) : ℤ[X] :=
  ∑ i ∈ Finset.range (r + 1), haglundRankPoly B i

/-- Definitional unfolding of `Combinatorics.haglundBallPoly`. -/
theorem haglundBallPoly_def (B : FerrersBoard n m) (r : ℕ) :
    haglundBallPoly B r = ∑ i ∈ Finset.range (r + 1), haglundRankPoly B i := rfl

@[simp]
theorem haglundRankPoly_zero (B : FerrersBoard n m) : haglundRankPoly B 0 = 1 := by
  simp [haglundRankPoly_def]

/-- When `nonAttackingRooks B r` is empty, `haglundRankPoly B r = 0`. -/
theorem haglundRankPoly_eq_zero_of_eq_empty {B : FerrersBoard n m} {r : ℕ}
    (h : nonAttackingRooks B r = ∅) :
    haglundRankPoly B r = 0 := by
  simp [haglundRankPoly_def, h]

@[simp]
theorem haglundRankPoly_col_zero_succ (B : FerrersBoard n 0) (r : ℕ) :
    haglundRankPoly B (r + 1) = 0 :=
  haglundRankPoly_eq_zero_of_eq_empty
    (nonAttackingRooks_eq_empty_of_lt (Or.inr (Or.inr (by omega))))

private theorem reflect_sum {R : Type*} [Semiring R] {ι : Type*} (s : Finset ι) (N : ℕ)
    (f : ι → R[X]) :
    (∑ i ∈ s, f i).reflect N = ∑ i ∈ s, (f i).reflect N := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, Polynomial.reflect_add, ih]

/-- Relation between `haglundRankPoly` and `qRookPoly` via `Polynomial.reflect`:
`haglundRankPoly B r = (X - 1)^r * reflect (|B| - r) (qRookPoly B r)`. -/
theorem haglundRankPoly_eq_mul_reflect (B : FerrersBoard n m) (r : ℕ) :
    haglundRankPoly B r =
      (Polynomial.X - 1) ^ r * Polynomial.reflect (B.cells.card - r) (qRookPoly B r) := by
  rw [haglundRankPoly_def, qRookPoly_def, reflect_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun C hC ↦ ?_
  rw [Polynomial.reflect_monomial, Polynomial.revAt_le (rookInv_le_card_sub hC)]

/-- `haglundRankPoly B r` vanishes if and only if `nonAttackingRooks B r` is empty. -/
theorem haglundRankPoly_eq_zero_iff (B : FerrersBoard n m) (r : ℕ) :
    haglundRankPoly B r = 0 ↔ nonAttackingRooks B r = ∅ := by
  constructor
  · intro heq
    by_contra hne
    obtain ⟨C₀, hC₀⟩ := Finset.ne_empty_iff_nonempty.mp hne
    have hev : (haglundRankPoly B r).eval 2 = 0 := by rw [heq, Polynomial.eval_zero]
    rw [haglundRankPoly_def, ← Polynomial.coe_evalRingHom, map_sum] at hev
    have hge : ∀ C ∈ nonAttackingRooks B r,
        (0 : ℤ) ≤ Polynomial.evalRingHom 2
          ((Polynomial.X - 1 : ℤ[X]) ^ r *
            Polynomial.X ^ (B.cells.card - r - rookInv B C)) := by
      intro C _
      simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one]
      norm_num
    have hpos : (1 : ℤ) ≤ Polynomial.evalRingHom 2
        ((Polynomial.X - 1 : ℤ[X]) ^ r *
          Polynomial.X ^ (B.cells.card - r - rookInv B C₀)) := by
      simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one]
      norm_num [one_le_pow₀]
    have hsum_ge : (1 : ℤ) ≤ ∑ C ∈ nonAttackingRooks B r, Polynomial.evalRingHom 2
        ((Polynomial.X - 1 : ℤ[X]) ^ r *
          Polynomial.X ^ (B.cells.card - r - rookInv B C)) := by
      calc (1 : ℤ) ≤ _ := hpos
        _ ≤ _ := Finset.single_le_sum hge hC₀
    omega
  · exact haglundRankPoly_eq_zero_of_eq_empty

/-- Divisibility by `(X - 1)^r`: `(X - 1)^r ∣ haglundRankPoly B r`. -/
theorem dvd_haglundRankPoly (B : FerrersBoard n m) (r : ℕ) :
    (Polynomial.X - 1) ^ r ∣ haglundRankPoly B r := by
  rw [haglundRankPoly_eq_mul_reflect]
  exact dvd_mul_right _ _

/-- When `B.colHeight (Fin.last m) < r`, `haglundRankPoly B (r + 1) = 0`. -/
theorem haglundRankPoly_succ_col_of_lt (B : FerrersBoard n (m + 1)) {r : ℕ}
    (h : B.colHeight (Fin.last m) < r) :
    haglundRankPoly B (r + 1) = 0 :=
  haglundRankPoly_eq_zero_of_eq_empty (nonAttackingRooks_eq_empty_of_last_colHeight_lt (by omega))

private theorem nonAttackingRooks_dropLastCol_eq_empty_of_lt {B : FerrersBoard n (m + 1)} {r : ℕ}
    (h : B.colHeight (Fin.last m) < r) :
    nonAttackingRooks B.dropLastCol r = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro C' hC'
  obtain ⟨hsub, hcard, hna⟩ := mem_nonAttackingRooks.mp hC'
  have himg : C'.image Prod.fst ⊆
      Finset.univ.filter fun i : Fin n ↦ i.val < B.colHeight (Fin.last m) := by
    intro i hi
    obtain ⟨⟨i', j'⟩, hpC, rfl⟩ := Finset.mem_image.mp hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact B.lt_last_colHeight_of_mem_dropLastCol (FerrersBoard.mem_cells.mp (hsub hpC))
  have hrows : (Finset.univ.filter fun i : Fin n ↦ i.val < B.colHeight (Fin.last m)).card =
      B.colHeight (Fin.last m) := by
    have hbij : (Finset.univ.filter fun i : Fin n ↦ i.val < B.colHeight (Fin.last m)) =
        Finset.univ.map (Fin.castLEEmb (B.colHeight_le (Fin.last m))) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Fin.castLEEmb_apply]
      exact ⟨fun hi ↦ ⟨⟨i.val, hi⟩, rfl⟩, fun ⟨a, ha⟩ ↦ ha ▸ a.isLt⟩
    rw [hbij, Finset.card_map, Finset.card_fin]
  have hle : r ≤ B.colHeight (Fin.last m) := by
    calc r = (C'.image Prod.fst).card := by rw [hna.card_image_fst, hcard]
      _ ≤ _ := Finset.card_le_card himg
      _ = B.colHeight (Fin.last m) := hrows
  omega

private theorem reflect_add_right {R : Type*} [Semiring R] {p : R[X]} {N K : ℕ}
    (hp : p.natDegree ≤ N) :
    p.reflect (N + K) = Polynomial.X ^ K * p.reflect N := by
  ext i
  rw [Polynomial.coeff_reflect, Polynomial.coeff_X_pow_mul']
  split_ifs with hi
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hi
    rw [add_tsub_cancel_right, Polynomial.coeff_reflect]
    by_cases hj : j ≤ N
    · have hkj : j + K ≤ N + K := by omega
      rw [Polynomial.revAt_le hkj, Polynomial.revAt_le hj]
      congr 1; omega
    · have hkj : N + K < j + K := by omega
      have hjlt : N < j := Nat.lt_of_not_ge hj
      rw [Polynomial.revAt_eq_self_of_lt hkj, Polynomial.revAt_eq_self_of_lt hjlt]
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp (by omega)),
        Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp hjlt)]
  · have hik : i ≤ N + K := by omega
    rw [Polynomial.revAt_le hik]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

private theorem x_sub_one_mul_reflect_geom (r c : ℕ) (hrc : r < c) :
    (Polynomial.X - 1 : ℤ[X]) *
        Polynomial.reflect (c - 1) (∑ k ∈ Finset.range (c - r), Polynomial.X ^ k) =
      Polynomial.X ^ c - Polynomial.X ^ r := by
  have hgeom : ∀ d : ℕ,
      (Polynomial.X - 1 : ℤ[X]) *
        ∑ k ∈ Finset.range d, Polynomial.X ^ (d - 1 - k) = Polynomial.X ^ d - 1 := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      have hsum : ∑ k ∈ Finset.range (d + 1), (Polynomial.X : ℤ[X]) ^ (d - k) =
          Polynomial.X * (∑ k ∈ Finset.range d, Polynomial.X ^ (d - 1 - k)) + 1 := by
        rw [Finset.sum_range_succ, Nat.sub_self, pow_zero]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [Finset.mem_range] at hk
        rw [← pow_succ']
        congr 1; omega
      calc (Polynomial.X - 1 : ℤ[X]) *
            ∑ k ∈ Finset.range (d + 1), Polynomial.X ^ (d + 1 - 1 - k)
          = (Polynomial.X - 1) *
              (Polynomial.X * (∑ k ∈ Finset.range d, Polynomial.X ^ (d - 1 - k)) + 1) := by
            simp only [Nat.add_sub_cancel]; rw [hsum]
        _ = Polynomial.X *
              ((Polynomial.X - 1) * ∑ k ∈ Finset.range d, Polynomial.X ^ (d - 1 - k)) +
              (Polynomial.X - 1) := by ring
        _ = Polynomial.X * (Polynomial.X ^ d - 1) + (Polynomial.X - 1) := by rw [ih]
        _ = Polynomial.X ^ (d + 1) - 1 := by ring
  rw [reflect_sum]
  have hterm : ∑ k ∈ Finset.range (c - r), (Polynomial.X ^ k : ℤ[X]).reflect (c - 1) =
      Polynomial.X ^ r * ∑ k ∈ Finset.range (c - r), Polynomial.X ^ (c - r - 1 - k) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    rw [Polynomial.reflect_monomial, Polynomial.revAt_le (by omega), ← pow_add]
    congr 1; omega
  rw [hterm]
  calc (Polynomial.X - 1 : ℤ[X]) *
        (Polynomial.X ^ r * ∑ k ∈ Finset.range (c - r), Polynomial.X ^ (c - r - 1 - k))
      = Polynomial.X ^ r *
          ((Polynomial.X - 1) * ∑ k ∈ Finset.range (c - r), Polynomial.X ^ (c - r - 1 - k)) := by
        ring
    _ = Polynomial.X ^ r * (Polynomial.X ^ (c - r) - 1) := by rw [hgeom (c - r)]
    _ = Polynomial.X ^ (r + (c - r)) - Polynomial.X ^ r := by rw [mul_sub, mul_one, pow_add]
    _ = Polynomial.X ^ c - Polynomial.X ^ r := by congr 2; omega

/-- Rightmost-column deletion recurrence for `haglundRankPoly` when
`r ≤ B.colHeight (Fin.last m)`. -/
theorem haglundRankPoly_succ_col_of_le (B : FerrersBoard n (m + 1)) {r : ℕ}
    (h : r ≤ B.colHeight (Fin.last m)) :
    haglundRankPoly B (r + 1) =
      Polynomial.X ^ (r + 1) * haglundRankPoly B.dropLastCol (r + 1) +
        (Polynomial.X ^ B.colHeight (Fin.last m) - Polynomial.X ^ r) *
          haglundRankPoly B.dropLastCol r := by
  set c := B.colHeight (Fin.last m)
  set B' := B.dropLastCol
  rcases eq_or_lt_of_le h with heq | hlt
  · have h1 : nonAttackingRooks B (r + 1) = ∅ :=
      nonAttackingRooks_eq_empty_of_last_colHeight_lt (by omega)
    have h2 : nonAttackingRooks B' (r + 1) = ∅ :=
      nonAttackingRooks_dropLastCol_eq_empty_of_lt (by omega)
    rw [haglundRankPoly_eq_zero_of_eq_empty h1, haglundRankPoly_eq_zero_of_eq_empty h2]
    dsimp only [c] at heq ⊢
    rw [heq]; simp
  by_cases hcard : B'.cells.card < r
  · have h1 : nonAttackingRooks B' r = ∅ :=
      nonAttackingRooks_eq_empty_of_lt (Or.inl hcard)
    have h2 : nonAttackingRooks B' (r + 1) = ∅ :=
      nonAttackingRooks_eq_empty_of_lt (Or.inl (by omega))
    have hq1 : qRookPoly B' r = 0 := qRookPoly_eq_zero_of_eq_empty h1
    have hq2 : qRookPoly B' (r + 1) = 0 := qRookPoly_eq_zero_of_eq_empty h2
    have hq : qRookPoly B (r + 1) = 0 := by rw [qRookPoly_succ_col, hq1, hq2]; simp
    have hna : nonAttackingRooks B (r + 1) = ∅ :=
      Finset.not_nonempty_iff_eq_empty.mp fun hne ↦
        absurd hq ((qRookPoly_ne_zero_iff B (r + 1)).mpr hne)
    simp [haglundRankPoly_eq_zero_of_eq_empty h1, haglundRankPoly_eq_zero_of_eq_empty h2,
      haglundRankPoly_eq_zero_of_eq_empty hna]
  push Not at hcard
  have hcells : B.cells.card = B'.cells.card + c := B.card_cells_dropLastCol_add.symm
  have hN : B.cells.card - (r + 1) = (c - 1) + (B'.cells.card - r) := by omega
  have hSdeg : (∑ k ∈ Finset.range (c - r), (Polynomial.X : ℤ[X]) ^ k).natDegree ≤ c - 1 := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    rw [Polynomial.natDegree_X_pow]
    omega
  have hterm1 :
      (Polynomial.X - 1 : ℤ[X]) ^ (r + 1) *
          (Polynomial.X ^ (c - (r + 1)) * qRookPoly B' (r + 1)).reflect (B.cells.card - (r + 1)) =
        Polynomial.X ^ (r + 1) * haglundRankPoly B' (r + 1) := by
    by_cases hcard1 : B'.cells.card < r + 1
    · have h2 : nonAttackingRooks B' (r + 1) = ∅ :=
        nonAttackingRooks_eq_empty_of_lt (Or.inl hcard1)
      simp [qRookPoly_eq_zero_of_eq_empty h2, haglundRankPoly_eq_zero_of_eq_empty h2]
    push Not at hcard1
    have hN1 : B.cells.card - (r + 1) = (c - (r + 1)) + B'.cells.card := by omega
    rw [hN1, Polynomial.reflect_mul _ _ (by rw [Polynomial.natDegree_X_pow])
      ((natDegree_qRookPoly_le B' (r + 1)).trans (Nat.sub_le _ _)),
      Polynomial.reflect_monomial, Polynomial.revAt_le le_rfl, Nat.sub_self, pow_zero, one_mul]
    have hB' : B'.cells.card = (B'.cells.card - (r + 1)) + (r + 1) := by omega
    rw [hB', reflect_add_right (natDegree_qRookPoly_le B' (r + 1)), haglundRankPoly_eq_mul_reflect]
    ring
  have hterm2 :
      (Polynomial.X - 1 : ℤ[X]) ^ (r + 1) *
          ((∑ k ∈ Finset.range (c - r), Polynomial.X ^ k) * qRookPoly B' r).reflect
            (B.cells.card - (r + 1)) =
        (Polynomial.X ^ c - Polynomial.X ^ r) * haglundRankPoly B' r := by
    rw [hN, Polynomial.reflect_mul _ _ hSdeg (natDegree_qRookPoly_le B' r),
      haglundRankPoly_eq_mul_reflect]
    calc (Polynomial.X - 1 : ℤ[X]) ^ (r + 1) *
          ((∑ k ∈ Finset.range (c - r), Polynomial.X ^ k).reflect (c - 1) *
            (qRookPoly B' r).reflect (B'.cells.card - r))
        = ((Polynomial.X - 1) *
            (∑ k ∈ Finset.range (c - r), Polynomial.X ^ k).reflect (c - 1)) *
            ((Polynomial.X - 1) ^ r * (qRookPoly B' r).reflect (B'.cells.card - r)) := by
          rw [pow_succ']; ring
      _ = (Polynomial.X ^ c - Polynomial.X ^ r) * _ := by
          rw [x_sub_one_mul_reflect_geom r c hlt]
  rw [haglundRankPoly_eq_mul_reflect, qRookPoly_succ_col, Polynomial.reflect_add, mul_add,
    hterm1, hterm2]

end HaglundPoly

/-! ### Section 3: Haglund's matrix-rank enumeration theorem -/

section HaglundTheorem

private def rowBoundedVec (F : Type*) [Semiring F] (n c : ℕ) : Submodule F (Fin n → F) where
  carrier := { w | ∀ i : Fin n, c ≤ i.val → w i = 0 }
  zero_mem' _ _ := rfl
  add_mem' hw₁ hw₂ i hi := by simp [hw₁ i hi, hw₂ i hi]
  smul_mem' a _ hw i hi := by simp [hw i hi]

private theorem card_rowBoundedVec (F : Type*) [Semiring F] [Fintype F] {n c : ℕ} (hc : c ≤ n) :
    Nat.card (rowBoundedVec F n c) = Fintype.card F ^ c := by
  let e : rowBoundedVec F n c ≃ (Fin c → F) :=
    { toFun w j := w.val ⟨j.val, lt_of_lt_of_le j.isLt hc⟩
      invFun v :=
        ⟨fun i ↦ if hi : i.val < c then v ⟨i.val, hi⟩ else 0,
          fun i hi ↦ by
            dsimp only
            split_ifs
            · exact absurd (by assumption) (not_lt_of_ge hi)
            · rfl⟩
      left_inv w := Subtype.ext <| funext fun i ↦ by
        dsimp only
        split_ifs
        · rfl
        · exact (w.property i (le_of_not_gt (by assumption))).symm
      right_inv v := funext fun j ↦ by
        dsimp only
        split_ifs
        · rfl
        · exact absurd j.isLt (by assumption) }
  rw [Nat.card_congr e, Nat.card_fun, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_fin]

private def splitLastColEquiv (F : Type*) [Semiring F] {n m : ℕ}
    (B : FerrersBoard n (m + 1)) :
    B.supportedMatrices F ≃
      B.dropLastCol.supportedMatrices F × rowBoundedVec F n (B.colHeight (Fin.last m)) where
  toFun M :=
    (⟨Matrix.of fun i j ↦ M.val i j.castSucc, fun i j hij ↦
        (FerrersBoard.mem_supportedMatrices.mp M.property) i j.castSucc
          (mt (FerrersBoard.mem_dropLastCol (B := B) (p := (i, j))).mpr hij)⟩,
      ⟨fun i ↦ M.val i (Fin.last m), fun i hi ↦
        (FerrersBoard.mem_supportedMatrices.mp M.property) i (Fin.last m)
          (mt FerrersBoard.mem_iff_lt_colHeight.mp (not_lt_of_ge hi))⟩)
  invFun p :=
    ⟨Matrix.of fun i j ↦ Fin.lastCases (p.2.val i) (fun j' ↦ p.1.val i j') j, by
      intro i j hij
      induction j using Fin.lastCases with
      | last =>
        simp only [Matrix.of_apply, Fin.lastCases_last]
        exact p.2.property i (le_of_not_gt (mt FerrersBoard.mem_iff_lt_colHeight.mpr hij))
      | cast j' =>
        simp only [Matrix.of_apply, Fin.lastCases_castSucc]
        exact (FerrersBoard.mem_supportedMatrices.mp p.1.property) i j'
          (mt (FerrersBoard.mem_dropLastCol (B := B) (p := (i, j'))).mp hij)⟩
  left_inv M := Subtype.ext <| Matrix.ext fun i j ↦ by
    induction j using Fin.lastCases with
    | last => simp
    | cast j' => simp
  right_inv p := Prod.ext
    (Subtype.ext <| Matrix.ext fun i j ↦ by simp)
    (Subtype.ext <| funext fun i ↦ by simp)

private def colSpan (F : Type*) [Field F] {n k : ℕ} (M : Matrix (Fin n) (Fin k) F) :
    Submodule F (Fin n → F) :=
  Submodule.span F (Set.range M.col)

private theorem colSpan_dropLastCol_le {F : Type*} [Field F] {n m : ℕ}
    {B : FerrersBoard n (m + 1)} (M' : B.dropLastCol.supportedMatrices F) :
    colSpan F M'.val ≤ rowBoundedVec F n (B.colHeight (Fin.last m)) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨j, rfl⟩ i hi
  have hij : (i, j) ∉ B.dropLastCol :=
    fun hmem ↦ absurd (B.lt_last_colHeight_of_mem_dropLastCol hmem) (not_lt_of_ge hi)
  exact (FerrersBoard.mem_supportedMatrices.mp M'.property) i j hij

private theorem colSpan_symm_eq {F : Type*} [Field F] {n m : ℕ}
    {B : FerrersBoard n (m + 1)}
    (p : B.dropLastCol.supportedMatrices F × rowBoundedVec F n (B.colHeight (Fin.last m))) :
    colSpan F ((splitLastColEquiv F B).symm p).val =
      colSpan F p.1.val ⊔ Submodule.span F {p.2.val} := by
  have hrange : Set.range ((splitLastColEquiv F B).symm p).val.col =
      insert p.2.val (Set.range p.1.val.col) := by
    ext v
    simp only [Set.mem_range, Set.mem_insert_iff]
    constructor
    · rintro ⟨j, rfl⟩
      induction j using Fin.lastCases with
      | last =>
        left; ext i
        simp [Matrix.col_apply, splitLastColEquiv]
      | cast j' =>
        right; refine ⟨j', ?_⟩; ext i
        simp [Matrix.col_apply, splitLastColEquiv]
    · rintro (rfl | ⟨j', rfl⟩)
      · refine ⟨Fin.last m, ?_⟩; ext i
        simp [Matrix.col_apply, splitLastColEquiv]
      · refine ⟨j'.castSucc, ?_⟩; ext i
        simp [Matrix.col_apply, splitLastColEquiv]
  rw [colSpan, hrange, Submodule.span_insert, sup_comm, colSpan]

private theorem rank_symm_of_mem {F : Type*} [Field F] {n m : ℕ}
    {B : FerrersBoard n (m + 1)}
    (p : B.dropLastCol.supportedMatrices F × rowBoundedVec F n (B.colHeight (Fin.last m)))
    (hv : p.2.val ∈ colSpan F p.1.val) :
    ((splitLastColEquiv F B).symm p).val.rank = p.1.val.rank := by
  rw [← Matrix.finrank_span_range_col, ← Matrix.finrank_span_range_col]
  change Module.finrank F (colSpan F ((splitLastColEquiv F B).symm p).val) =
    Module.finrank F (colSpan F p.1.val)
  rw [colSpan_symm_eq, sup_of_le_left (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv))]

private theorem rank_symm_of_notMem {F : Type*} [Field F] {n m : ℕ}
    {B : FerrersBoard n (m + 1)}
    (p : B.dropLastCol.supportedMatrices F × rowBoundedVec F n (B.colHeight (Fin.last m)))
    (hv : p.2.val ∉ colSpan F p.1.val) :
    ((splitLastColEquiv F B).symm p).val.rank = p.1.val.rank + 1 := by
  rw [← Matrix.finrank_span_range_col, ← Matrix.finrank_span_range_col]
  change Module.finrank F (colSpan F ((splitLastColEquiv F B).symm p).val) =
    Module.finrank F (colSpan F p.1.val) + 1
  rw [colSpan_symm_eq]
  exact Submodule.finrank_sup_span_singleton hv

private theorem rank_supportedMatrices_le_last_colHeight {F : Type*} [Field F] {n m : ℕ}
    {B : FerrersBoard n (m + 1)} (M : B.supportedMatrices F) :
    M.val.rank ≤ B.colHeight (Fin.last m) := by
  rw [← Matrix.finrank_span_range_col]
  have hle : Submodule.span F (Set.range M.val.col) ≤
      rowBoundedVec F n (B.colHeight (Fin.last m)) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨j, rfl⟩ i hi
    have hij : (i, j) ∉ B := fun hmem ↦ by
      have hi' : i.val < B.colHeight j := FerrersBoard.mem_iff_lt_colHeight.mp hmem
      have hj : B.colHeight j ≤ B.colHeight (Fin.last m) := B.colHeight_mono (Fin.le_last j)
      omega
    exact (FerrersBoard.mem_supportedMatrices.mp M.property) i j hij
  calc Module.finrank F (Submodule.span F (Set.range M.val.col))
      ≤ Module.finrank F (rowBoundedVec F n (B.colHeight (Fin.last m))) :=
        Submodule.finrank_mono hle
    _ = B.colHeight (Fin.last m) := by
        let e : rowBoundedVec F n (B.colHeight (Fin.last m)) ≃ₗ[F]
            (Fin (B.colHeight (Fin.last m)) → F) :=
          { toFun w j := w.val ⟨j.val, lt_of_lt_of_le j.isLt (B.colHeight_le (Fin.last m))⟩
            map_add' _ _ := rfl
            map_smul' _ _ := rfl
            invFun v :=
              ⟨fun i ↦ if hi : i.val < B.colHeight (Fin.last m) then v ⟨i.val, hi⟩ else 0,
                fun i hi ↦ by
                  dsimp only
                  split_ifs
                  · exact absurd (by assumption) (not_lt_of_ge hi)
                  · rfl⟩
            left_inv w := Subtype.ext <| funext fun i ↦ by
              dsimp only
              split_ifs
              · rfl
              · exact (w.property i (le_of_not_gt (by assumption))).symm
            right_inv v := funext fun j ↦ by
              dsimp only
              split_ifs
              · rfl
              · exact absurd j.isLt (by assumption) }
        rw [e.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

private theorem card_rank_succ_col_split (F : Type*) [Field F] [Fintype F] {n m : ℕ}
    (B : FerrersBoard n (m + 1)) (r : ℕ) :
    Nat.card { M : B.supportedMatrices F // M.val.rank = r + 1 } =
      Fintype.card F ^ (r + 1) *
          Nat.card { M' : B.dropLastCol.supportedMatrices F // M'.val.rank = r + 1 } +
        (Fintype.card F ^ B.colHeight (Fin.last m) - Fintype.card F ^ r) *
          Nat.card { M' : B.dropLastCol.supportedMatrices F // M'.val.rank = r } := by
  classical
  set c := B.colHeight (Fin.last m)
  let S := B.supportedMatrices F
  let S' := B.dropLastCol.supportedMatrices F
  let V := rowBoundedVec F n c
  have : Fintype S := Fintype.ofFinite S
  have : Fintype S' := Fintype.ofFinite S'
  have : Fintype V := Fintype.ofFinite V
  let e := splitLastColEquiv F B
  have hV_card : Fintype.card V = Fintype.card F ^ c := by
    rw [← Nat.card_eq_fintype_card, card_rowBoundedVec F (B.colHeight_le (Fin.last m))]
  have heq1 : Nat.card { M : S // M.val.rank = r + 1 } =
      Fintype.card { p : S' × V // (e.symm p).val.rank = r + 1 } := by
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_congr
      { toFun M := ⟨e M.val, by simpa using M.property⟩
        invFun p := ⟨e.symm p.val, p.property⟩
        left_inv M := Subtype.ext (e.symm_apply_apply M.val)
        right_inv p := Subtype.ext (e.apply_symm_apply p.val) }
  rw [heq1, Fintype.card_subtype]
  let A := (Finset.univ : Finset (S' × V)).filter
    fun p ↦ p.1.val.rank = r + 1 ∧ p.2.val ∈ colSpan F p.1.val
  let Bset := (Finset.univ : Finset (S' × V)).filter
    fun p ↦ p.1.val.rank = r ∧ p.2.val ∉ colSpan F p.1.val
  have hdisj : Disjoint A Bset := Finset.disjoint_filter.mpr fun p _ hA hB ↦ hB.2 hA.2
  have hunion :
      ((Finset.univ : Finset (S' × V)).filter fun p ↦ (e.symm p).val.rank = r + 1) =
        A ∪ Bset := by
    ext p
    simp only [A, Bset, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hv : p.2.val ∈ colSpan F p.1.val
    · rw [rank_symm_of_mem p hv]; simp [hv]
    · rw [rank_symm_of_notMem p hv]; simp [hv]
  rw [hunion, Finset.card_union_of_disjoint hdisj]
  have hcol_card : ∀ M' : S',
      (Finset.univ.filter fun v : V ↦ v.val ∈ colSpan F M'.val).card =
        Fintype.card F ^ M'.val.rank := fun M' ↦ by
    have : Fintype (colSpan F M'.val) := Fintype.ofFinite _
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    have hcongr : Nat.card { v : V // v.val ∈ colSpan F M'.val } = Nat.card (colSpan F M'.val) :=
      Nat.card_congr
        { toFun v := ⟨v.val.val, v.property⟩
          invFun w := ⟨⟨w.val, colSpan_dropLastCol_le M' w.property⟩, w.property⟩
          left_inv _ := rfl
          right_inv _ := rfl }
    rw [hcongr, Module.natCard_eq_pow_finrank (K := F),
      Nat.card_eq_fintype_card, ← Matrix.finrank_span_range_col, colSpan]
  have hA_card : A.card =
      Fintype.card F ^ (r + 1) * Nat.card { M' : S' // M'.val.rank = r + 1 } := by
    have hA_eq : A = (Finset.univ.filter fun M' : S' ↦ M'.val.rank = r + 1).biUnion
        fun M' ↦ (Finset.univ.filter fun v : V ↦ v.val ∈ colSpan F M'.val).map
          ⟨fun v ↦ (M', v), fun _ _ h ↦ (Prod.mk.inj h).2⟩ := by
      ext ⟨M', v⟩
      simp only [A, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_map]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨M', h1, v, h2, rfl⟩,
        fun ⟨_, h1, _, h2, h3⟩ ↦ by obtain ⟨rfl, rfl⟩ := Prod.mk.inj h3; exact ⟨h1, h2⟩⟩
    rw [hA_eq, Finset.card_biUnion]
    · have hterm : ∑ M' ∈ Finset.univ.filter fun M' : S' ↦ M'.val.rank = r + 1,
          ((Finset.univ.filter fun v : V ↦ v.val ∈ colSpan F M'.val).map
            ⟨fun v ↦ (M', v), fun _ _ h ↦ (Prod.mk.inj h).2⟩).card =
          ∑ _ ∈ Finset.univ.filter fun M' : S' ↦ M'.val.rank = r + 1,
            Fintype.card F ^ (r + 1) := by
        refine Finset.sum_congr rfl fun M' hM' ↦ ?_
        rw [Finset.card_map, hcol_card M', (Finset.mem_filter.mp hM').2]
      rw [hterm, Finset.sum_const, smul_eq_mul, mul_comm,
        ← Fintype.card_subtype, Nat.card_eq_fintype_card]
    · intro M₁ _ M₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      rintro ⟨M, v⟩ h₁ h₂
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
      obtain ⟨_, _, h₁'⟩ := h₁
      obtain ⟨_, _, h₂'⟩ := h₂
      exact hne ((Prod.mk.inj h₁').1.trans (Prod.mk.inj h₂').1.symm)
  have hB_card : Bset.card =
      (Fintype.card F ^ c - Fintype.card F ^ r) *
        Nat.card { M' : S' // M'.val.rank = r } := by
    have hB_eq : Bset = (Finset.univ.filter fun M' : S' ↦ M'.val.rank = r).biUnion
        fun M' ↦ (Finset.univ.filter fun v : V ↦ v.val ∉ colSpan F M'.val).map
          ⟨fun v ↦ (M', v), fun _ _ h ↦ (Prod.mk.inj h).2⟩ := by
      ext ⟨M', v⟩
      simp only [Bset, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_map]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨M', h1, v, h2, rfl⟩,
        fun ⟨_, h1, _, h2, h3⟩ ↦ by obtain ⟨rfl, rfl⟩ := Prod.mk.inj h3; exact ⟨h1, h2⟩⟩
    rw [hB_eq, Finset.card_biUnion]
    · have hterm : ∑ M' ∈ Finset.univ.filter fun M' : S' ↦ M'.val.rank = r,
          ((Finset.univ.filter fun v : V ↦ v.val ∉ colSpan F M'.val).map
            ⟨fun v ↦ (M', v), fun _ _ h ↦ (Prod.mk.inj h).2⟩).card =
          ∑ _ ∈ Finset.univ.filter fun M' : S' ↦ M'.val.rank = r,
            (Fintype.card F ^ c - Fintype.card F ^ r) := by
        refine Finset.sum_congr rfl fun M' hM' ↦ ?_
        rw [Finset.card_map]
        have hcomp := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V))
          (fun v ↦ v.val ∈ colSpan F M'.val)
        rw [Finset.card_univ, hV_card, hcol_card M', (Finset.mem_filter.mp hM').2] at hcomp
        omega
      rw [hterm, Finset.sum_const, smul_eq_mul, mul_comm,
        ← Fintype.card_subtype, Nat.card_eq_fintype_card]
    · intro M₁ _ M₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      rintro ⟨M, v⟩ h₁ h₂
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
      obtain ⟨_, _, h₁'⟩ := h₁
      obtain ⟨_, _, h₂'⟩ := h₂
      exact hne ((Prod.mk.inj h₁').1.trans (Prod.mk.inj h₂').1.symm)
  rw [hA_card, hB_card]

/-- **Haglund's Matrix-Rank Enumeration Theorem**: over any finite field `F`, evaluating
`haglundRankPoly B r` at `|F|` equals the number of matrices in `B.supportedMatrices F` of
rank `r`. -/
theorem eval_haglundRankPoly_eq_card_rank (F : Type*) [Field F] [Fintype F]
    {n m : ℕ} (B : FerrersBoard n m) (r : ℕ) :
    (haglundRankPoly B r).eval (Fintype.card F : ℤ) =
      (Nat.card { M : B.supportedMatrices F // M.val.rank = r } : ℤ) := by
  classical
  induction m generalizing r with
  | zero =>
    have huniq : Unique (B.supportedMatrices F) :=
      { default := 0
        uniq M := Subtype.ext <| Matrix.ext fun _ j ↦ Fin.elim0 j }
    have hrank0 : ∀ M : B.supportedMatrices F, M.val.rank = 0 := fun M ↦ by
      have hM : M.val = 0 := Matrix.ext fun _ j ↦ Fin.elim0 j
      simp [hM]
    rcases r with _ | r
    · rw [haglundRankPoly_zero, Polynomial.eval_one]
      have hcard : Nat.card { M : B.supportedMatrices F // M.val.rank = 0 } = 1 :=
        @Nat.card_unique _ ⟨⟨0, hrank0 0⟩⟩
          ⟨fun a b ↦ Subtype.ext (Subsingleton.elim a.val b.val)⟩
      rw [hcard, Nat.cast_one]
    · rw [haglundRankPoly_col_zero_succ, Polynomial.eval_zero]
      have hemp : IsEmpty { M : B.supportedMatrices F // M.val.rank = r + 1 } :=
        ⟨fun ⟨M, hM⟩ ↦ by have := hrank0 M; omega⟩
      simp
  | succ m ih =>
    rcases r with _ | r
    · rw [haglundRankPoly_zero, Polynomial.eval_one]
      have hrank0_iff : ∀ M : B.supportedMatrices F, M.val.rank = 0 ↔ M = 0 := fun M ↦ by
        rw [← Matrix.finrank_span_range_col, Submodule.finrank_eq_zero,
          Submodule.span_eq_bot, Subtype.ext_iff]
        constructor
        · intro h; ext i j; exact congrFun (h (M.val.col j) ⟨j, rfl⟩) i
        · intro h; rintro _ ⟨j, rfl⟩; ext i; simp [h]
      have hcard : Nat.card { M : B.supportedMatrices F // M.val.rank = 0 } = 1 :=
        @Nat.card_unique _ ⟨⟨0, (hrank0_iff 0).mpr rfl⟩⟩
          ⟨fun ⟨M₁, h₁⟩ ⟨M₂, h₂⟩ ↦
            Subtype.ext (((hrank0_iff M₁).mp h₁).trans ((hrank0_iff M₂).mp h₂).symm)⟩
      rw [hcard, Nat.cast_one]
    · set c := B.colHeight (Fin.last m)
      set B' := B.dropLastCol
      by_cases hcr : c < r + 1
      · have hemp : IsEmpty { M : B.supportedMatrices F // M.val.rank = r + 1 } :=
          ⟨fun ⟨M, hM⟩ ↦ by have := rank_supportedMatrices_le_last_colHeight M; omega⟩
        rw [Nat.card_of_isEmpty, Nat.cast_zero]
        rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hcr) with hrc | hlt
        · rw [haglundRankPoly_succ_col_of_le B (le_of_eq hrc.symm)]
          have h1 : haglundRankPoly B' (r + 1) = 0 := by
            rw [haglundRankPoly_eq_zero_iff]
            exact nonAttackingRooks_dropLastCol_eq_empty_of_lt (by omega)
          dsimp only [c] at hrc
          rw [h1, hrc]; simp
        · rw [haglundRankPoly_succ_col_of_lt B hlt, Polynomial.eval_zero]
      have hrc : r ≤ c := by omega
      rw [card_rank_succ_col_split F B r, haglundRankPoly_succ_col_of_le B hrc,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul,
        Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_pow, Polynomial.eval_pow,
        Polynomial.eval_X, ih B' (r + 1), ih B' r]
      have hpow_le : Fintype.card F ^ r ≤ Fintype.card F ^ c :=
        Nat.pow_le_pow_right Fintype.card_pos hrc
      dsimp only [c] at hpow_le ⊢
      push_cast [hpow_le]
      ring

/-- `Finset.filter` version of `eval_haglundRankPoly_eq_card_rank` when `F` has decidable
equality. -/
theorem eval_haglundRankPoly_eq_card_filter_rank (F : Type*) [Field F] [Fintype F]
    [DecidableEq F] {n m : ℕ} (B : FerrersBoard n m) (r : ℕ) :
    (haglundRankPoly B r).eval (Fintype.card F : ℤ) =
      ((Finset.univ.filter fun M : B.supportedMatrices F ↦ M.val.rank = r).card : ℤ) := by
  rw [eval_haglundRankPoly_eq_card_rank, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- **Haglund's Ball-Rank Enumeration Theorem**: over any finite field `F`, evaluating
`haglundBallPoly B r` at `|F|` equals the number of matrices in `B.supportedMatrices F` of rank
at most `r`. -/
theorem eval_haglundBallPoly_eq_card_rank_le (F : Type*) [Field F] [Fintype F]
    {n m : ℕ} (B : FerrersBoard n m) (r : ℕ) :
    (haglundBallPoly B r).eval (Fintype.card F : ℤ) =
      (Nat.card { M : B.supportedMatrices F // M.val.rank ≤ r } : ℤ) := by
  classical
  rw [haglundBallPoly_def, ← Polynomial.coe_evalRingHom, map_sum]
  simp only [Polynomial.coe_evalRingHom, eval_haglundRankPoly_eq_card_rank, ← Nat.cast_sum]
  congr 1
  have : Fintype (B.supportedMatrices F) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hunion :
      (Finset.univ.filter fun M : B.supportedMatrices F ↦ M.val.rank ≤ r) =
        (Finset.range (r + 1)).biUnion fun i ↦
          Finset.univ.filter fun M : B.supportedMatrices F ↦ M.val.rank = i := by
    ext M
    simp
  rw [hunion, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  · intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro M hi hj
    exact hij ((Finset.mem_filter.mp hi).2.symm.trans (Finset.mem_filter.mp hj).2)

/-- `Finset.filter` version of `eval_haglundBallPoly_eq_card_rank_le` when `F` has decidable
equality. -/
theorem eval_haglundBallPoly_eq_card_filter_rank_le (F : Type*) [Field F] [Fintype F]
    [DecidableEq F] {n m : ℕ} (B : FerrersBoard n m) (r : ℕ) :
    (haglundBallPoly B r).eval (Fintype.card F : ℤ) =
      ((Finset.univ.filter fun M : B.supportedMatrices F ↦ M.val.rank ≤ r).card : ℤ) := by
  rw [eval_haglundBallPoly_eq_card_rank_le, Nat.card_eq_fintype_card, Fintype.card_subtype]

end HaglundTheorem

/-! ### Section 4: Degree–trailing-degree duality and finite-field witness -/

section DegreeDuality

variable {n m : ℕ}

private theorem reflect_natDegree_and_leadingCoeff {R : Type*} [Semiring R] {p : R[X]} {N : ℕ}
    (hp : p ≠ 0) (hdeg : p.natDegree ≤ N) :
    (p.reflect N).natDegree = N - p.natTrailingDegree ∧
      (p.reflect N).leadingCoeff = p.coeff p.natTrailingDegree := by
  set t := p.natTrailingDegree
  have ht_ne : p.coeff t ≠ 0 := Polynomial.coeff_natTrailingDegree_ne_zero.mpr hp
  have ht_le_deg : t ≤ p.natDegree := Polynomial.le_natDegree_of_ne_zero ht_ne
  have ht_le_N : t ≤ N := ht_le_deg.trans hdeg
  have hdeg_le : (p.reflect N).natDegree ≤ N - t := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro i hi
    rw [Polynomial.coeff_reflect]
    by_cases hiN : i ≤ N
    · rw [Polynomial.revAt_le hiN]
      exact Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (by omega)
    · have hNlt : N < i := Nat.lt_of_not_ge hiN
      rw [Polynomial.revAt_eq_self_of_lt hNlt]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg hNlt)
  have hcoeff_top : (p.reflect N).coeff (N - t) = p.coeff t := by
    rw [Polynomial.coeff_reflect, Polynomial.revAt_le (Nat.sub_le N t), Nat.sub_sub_self ht_le_N]
  have hdeg_eq : (p.reflect N).natDegree = N - t :=
    le_antisymm hdeg_le (Polynomial.le_natDegree_of_ne_zero (hcoeff_top ▸ ht_ne))
  refine ⟨hdeg_eq, ?_⟩
  rw [Polynomial.leadingCoeff, hdeg_eq, hcoeff_top]

/-- **Degree–Trailing-Degree Duality**: whenever `qRookPoly B r ≠ 0`,
`(haglundRankPoly B r).natDegree + (qRookPoly B r).natTrailingDegree = B.cells.card`. -/
theorem natDegree_haglundRankPoly_add_natTrailingDegree_qRookPoly (B : FerrersBoard n m) (r : ℕ)
    (h : qRookPoly B r ≠ 0) :
    (haglundRankPoly B r).natDegree + (qRookPoly B r).natTrailingDegree = B.cells.card := by
  obtain ⟨C, hC⟩ := (qRookPoly_ne_zero_iff B r).mp h
  obtain ⟨hsub, hcard, _⟩ := mem_nonAttackingRooks.mp hC
  have hr_le : r ≤ B.cells.card := hcard ▸ Finset.card_le_card hsub
  have ht_le : (qRookPoly B r).natTrailingDegree ≤ B.cells.card - r :=
    (Polynomial.le_natDegree_of_ne_zero (Polynomial.coeff_natTrailingDegree_ne_zero.mpr h)).trans
      (natDegree_qRookPoly_le B r)
  have href := reflect_natDegree_and_leadingCoeff h (natDegree_qRookPoly_le B r)
  have hmon : ((Polynomial.X - 1 : ℤ[X]) ^ r).Monic := (Polynomial.monic_X_sub_C 1).pow r
  have hdeg1 : ((Polynomial.X - 1 : ℤ[X]) ^ r).natDegree = r := by
    rw [show (Polynomial.X - 1 : ℤ[X]) = Polynomial.X - Polynomial.C 1 from by simp,
      (Polynomial.monic_X_sub_C (1 : ℤ)).natDegree_pow r, Polynomial.natDegree_X_sub_C, mul_one]
  have href_ne : (qRookPoly B r).reflect (B.cells.card - r) ≠ 0 := by
    simpa [Polynomial.reflect_eq_zero_iff] using h
  rw [haglundRankPoly_eq_mul_reflect, hmon.natDegree_mul' href_ne, hdeg1, href.1]
  omega

/-- The leading coefficient of `haglundRankPoly B r` equals the trailing coefficient of
`qRookPoly B r`. -/
theorem leadingCoeff_haglundRankPoly_eq (B : FerrersBoard n m) (r : ℕ) :
    (haglundRankPoly B r).leadingCoeff =
      (qRookPoly B r).coeff (qRookPoly B r).natTrailingDegree := by
  by_cases h : qRookPoly B r = 0
  · have hna : nonAttackingRooks B r = ∅ :=
      Finset.not_nonempty_iff_eq_empty.mp fun hne ↦
        absurd h ((qRookPoly_ne_zero_iff B r).mpr hne)
    simp [h, haglundRankPoly_eq_zero_of_eq_empty hna]
  · have href := reflect_natDegree_and_leadingCoeff h (natDegree_qRookPoly_le B r)
    have hmon : ((Polynomial.X - 1 : ℤ[X]) ^ r).Monic := (Polynomial.monic_X_sub_C 1).pow r
    rw [haglundRankPoly_eq_mul_reflect, Polynomial.leadingCoeff_mul, hmon.leadingCoeff, one_mul,
      href.2]

/-- Whenever `qRookPoly B r ≠ 0`, `haglundRankPoly B r` has strictly positive leading
coefficient. -/
theorem leadingCoeff_haglundRankPoly_pos (B : FerrersBoard n m) (r : ℕ)
    (h : qRookPoly B r ≠ 0) :
    0 < (haglundRankPoly B r).leadingCoeff := by
  rw [leadingCoeff_haglundRankPoly_eq]
  exact coeff_natTrailingDegree_qRookPoly_pos h

/-- Sharpness witness for `natDegree_haglundRankPoly_add_natTrailingDegree_qRookPoly`:
the hypothesis `qRookPoly B r ≠ 0` is necessary, as shown on the `1 × 1` full board with
`r = 2`. -/
theorem natDegree_haglundRankPoly_add_natTrailingDegree_qRookPoly_sharp :
    qRookPoly (FerrersBoard.full 1 1) 2 = 0 ∧
      (haglundRankPoly (FerrersBoard.full 1 1) 2).natDegree +
          (qRookPoly (FerrersBoard.full 1 1) 2).natTrailingDegree ≠
        (FerrersBoard.full 1 1).cells.card := by
  have hemp : nonAttackingRooks (FerrersBoard.full 1 1) 2 = ∅ :=
    nonAttackingRooks_eq_empty_of_lt (Or.inl (by simp))
  refine ⟨qRookPoly_eq_zero_of_eq_empty hemp, ?_⟩
  simp [haglundRankPoly_eq_zero_of_eq_empty hemp, qRookPoly_eq_zero_of_eq_empty hemp]

/-- The $2 \times 2$ non-rectangular top-right-aligned Ferrers board with column heights
`[1, 2]`. -/
def witnessTwoBoard : FerrersBoard 2 2 :=
  FerrersBoard.ofColHeights ![1, 2] (by decide) (by decide)

/-- Concrete finite-field witness over `ZMod 2` for the $2 \times 2$ non-rectangular board
$B = [1, 2]$ at $r = 1$: `haglundRankPoly B 1 = 2*X^2 - X - 1`, evaluating at `2` to `5`, so
there are exactly `5` rank-`1` matrices in `B.supportedMatrices (ZMod 2)`, and degree duality gives
`2 + 1 = 3 = |B|`. -/
theorem haglund_witness_zmod2 :
    qRookPoly witnessTwoBoard 1 = 2 * Polynomial.X + Polynomial.X ^ 2 ∧
      haglundRankPoly witnessTwoBoard 1 = 2 * Polynomial.X ^ 2 - Polynomial.X - 1 ∧
      Nat.card { M : witnessTwoBoard.supportedMatrices (ZMod 2) // M.val.rank = 1 } = 5 ∧
      (haglundRankPoly witnessTwoBoard 1).natDegree +
          (qRookPoly witnessTwoBoard 1).natTrailingDegree =
        witnessTwoBoard.cells.card := by
  let B1 : FerrersBoard 2 1 := FerrersBoard.ofColHeights ![1] (by decide) (by decide)
  have hdrop : witnessTwoBoard.dropLastCol = B1 := FerrersBoard.ext_colHeight fun j ↦ by
    rw [FerrersBoard.colHeight_dropLastCol, witnessTwoBoard, FerrersBoard.colHeight_ofColHeights,
      FerrersBoard.colHeight_ofColHeights]
    fin_cases j; rfl
  have hc : witnessTwoBoard.colHeight (Fin.last 1) = 2 := by
    rw [witnessTwoBoard, FerrersBoard.colHeight_ofColHeights]; decide
  have hc1 : B1.colHeight (Fin.last 0) = 1 := by
    rw [FerrersBoard.colHeight_ofColHeights]; decide
  have hB1_cells : B1.cells.card = 1 := by
    rw [FerrersBoard.card_cells_eq_sum_colHeight]
    simp only [B1, FerrersBoard.colHeight_ofColHeights]; decide
  have hqB1_0 : qRookPoly B1 0 = Polynomial.X := by rw [qRookPoly_zero, hB1_cells, pow_one]
  have hqB1_1 : qRookPoly B1 1 = 1 := by rw [qRookPoly_succ_col, hc1, qRookPoly_zero]; simp
  have hqB : qRookPoly witnessTwoBoard 1 = 2 * Polynomial.X + Polynomial.X ^ 2 := by
    rw [qRookPoly_succ_col, hc, hdrop, hqB1_1, hqB1_0]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]; ring
  have hhB1_1 : haglundRankPoly B1 1 = Polynomial.X - 1 := by
    rw [haglundRankPoly_succ_col_of_le B1 (by rw [hc1]; omega), hc1]
    simp
  have hhB : haglundRankPoly witnessTwoBoard 1 = 2 * Polynomial.X ^ 2 - Polynomial.X - 1 := by
    rw [haglundRankPoly_succ_col_of_le witnessTwoBoard (by rw [hc]; omega), hc, hdrop, hhB1_1,
      haglundRankPoly_zero]
    ring
  have hcard :
      Nat.card { M : witnessTwoBoard.supportedMatrices (ZMod 2) // M.val.rank = 1 } = 5 := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hev := eval_haglundRankPoly_eq_card_rank (ZMod 2) witnessTwoBoard 1
    rw [hhB, ZMod.card] at hev
    simp only [Nat.cast_ofNat, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one] at hev
    norm_num at hev
    rw [Nat.card_eq_fintype_card]
    exact Int.ofNat.inj hev.symm
  have hdeg : (haglundRankPoly witnessTwoBoard 1).natDegree +
      (qRookPoly witnessTwoBoard 1).natTrailingDegree = witnessTwoBoard.cells.card :=
    natDegree_haglundRankPoly_add_natTrailingDegree_qRookPoly witnessTwoBoard 1 (by
      rw [hqB]
      intro h0
      have hc1' := congrArg (fun p : ℤ[X] ↦ p.coeff 1) h0
      simp at hc1')
  exact ⟨hqB, hhB, hcard, hdeg⟩

end DegreeDuality

end Combinatorics
