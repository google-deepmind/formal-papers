/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.BoxPartition.Basic
public import PaperLib.Meta.Megatheorem
public import PaperLib.RingTheory.HabiroRing.QAnalogue

/-!
# Totally Symmetric Plane Partitions, the $q$-TSPP Pillar, and Stembridge's Formula

Formalizes the Andrews–Robbins orbit-counting $q$-TSPP theorem proved by Koutschan, Kauers, and
Zeilberger (2011) as a canonical `PaperLib` megatheorem pillar on
`{D : BoxMultidimDiagram 3 n // D.1.IsTotallySymmetric}`, derives its ring, root-of-unity-guarded
rational, and $q = 1$ Stembridge (1995) specializations as `@[megatheorem_corollary]` theorems, and
proves unconditional base cases ($n = 0, 1, 2$) together with hypothesis-sharpness counterexamples
solely from the standard Lean axioms.

## Main declarations

- **Triple index set**: `PaperLib.MultidimYoungDiagram.tsppTriples`,
  `PaperLib.MultidimYoungDiagram.tsppTriples_def`,
  `PaperLib.MultidimYoungDiagram.mem_tsppTriples`,
  `PaperLib.MultidimYoungDiagram.tsppTriples_zero`,
  `PaperLib.MultidimYoungDiagram.tsppTriples_one`,
  `PaperLib.MultidimYoungDiagram.tsppTriples_two`,
  `PaperLib.MultidimYoungDiagram.three_le_sum_of_mem_tsppTriples`,
  `PaperLib.MultidimYoungDiagram.one_le_sum_sub_two_of_mem_tsppTriples`.
- **Under standard Lean axioms orbit evaluations & base cases ($n = 0, 1, 2$)**:
  `PaperLib.MultidimYoungDiagram.orbitCount_bot`,
  `PaperLib.MultidimYoungDiagram.orbitCount_unitBox`,
  `PaperLib.MultidimYoungDiagram.qTSPP_base_zero`,
  `PaperLib.MultidimYoungDiagram.qTSPP_base_one`,
  `PaperLib.MultidimYoungDiagram.qTSPP_base_two`,
  `PaperLib.MultidimYoungDiagram.stembridge_base_two`.
- **Hypothesis-sharpness counterexamples (under standard Lean axioms)**:
  `PaperLib.MultidimYoungDiagram.not_qTSPP_volume_two`,
  `PaperLib.MultidimYoungDiagram.not_stembridge_allBox_two`,
  `PaperLib.MultidimYoungDiagram.not_qTSPP_div_at_one_one`.
- **Canonical $q$-TSPP megatheorem & `@[megatheorem_corollary]` consequences**:
  `PaperLib.MultidimYoungDiagram.koutschanKauersZeilberger_qTSPP`,
  `PaperLib.MultidimYoungDiagram.koutschanKauersZeilberger_qTSPP_eval`,
  `PaperLib.MultidimYoungDiagram.koutschanKauersZeilberger_qTSPP_one_sub`,
  `PaperLib.MultidimYoungDiagram.koutschanKauersZeilberger_qTSPP_div`,
  `PaperLib.MultidimYoungDiagram.stembridge_tspp_nat`,
  `PaperLib.MultidimYoungDiagram.stembridge_tspp_rat`.

## References

* Seth Ireland, *A bijection between strongly stable and totally symmetric partitions*,
  arXiv:2302.02505 (2023) (source licensed under CC BY 4.0).
-/

public section

open MultidimYoungDiagram

namespace PaperLib.MultidimYoungDiagram

/-! ### 1. Weakly increasing triple index set `tsppTriples` -/

section Triples

/-- The finite index set $\Delta(n) = \{(i, j, k) \in [1, n]^3 \mid 1 \le i \le j \le k \le n\}$
governing the product formulas of Stembridge and Koutschan–Kauers–Zeilberger for totally symmetric
plane partitions in an $n \times n \times n$ box. -/
def tsppTriples (n : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  ((Finset.Icc 1 n) ×ˢ (Finset.Icc 1 n) ×ˢ (Finset.Icc 1 n)).filter fun t ↦
    t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2

/-- Definitional unfolding of `PaperLib.MultidimYoungDiagram.tsppTriples`. -/
theorem tsppTriples_def (n : ℕ) :
    tsppTriples n =
      ((Finset.Icc 1 n) ×ˢ (Finset.Icc 1 n) ×ˢ (Finset.Icc 1 n)).filter fun t ↦
        t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 := by rfl

/-- Membership characterization for `PaperLib.MultidimYoungDiagram.tsppTriples`: a triple
$(i, j, k)$ belongs to `tsppTriples n` if and only if $1 \le i \le j \le k \le n$. -/
@[simp, grind =] theorem mem_tsppTriples {n : ℕ} {t : ℕ × ℕ × ℕ} :
    t ∈ tsppTriples n ↔ 1 ≤ t.1 ∧ t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧ t.2.2 ≤ n := by
  simp only [tsppTriples, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  omega

/-- At $n = 0$, the triple index set `tsppTriples 0` is empty. -/
@[simp] theorem tsppTriples_zero : tsppTriples 0 = ∅ :=
  Finset.eq_empty_iff_forall_notMem.mpr fun _ ht ↦ by
    rw [mem_tsppTriples] at ht
    omega

/-- At $n = 1$, the unique triple in `tsppTriples 1` is $(1, 1, 1)$. -/
theorem tsppTriples_one : tsppTriples 1 = {(1, 1, 1)} := by decide

/-- At $n = 2$, `tsppTriples 2` consists of the four weakly increasing triples in $\{1, 2\}^3$. -/
theorem tsppTriples_two :
    tsppTriples 2 = {(1, 1, 1), (1, 1, 2), (1, 2, 2), (2, 2, 2)} := by decide

/-- Every triple $(i, j, k) \in \mathrm{tsppTriples}(n)$ has coordinate sum $i + j + k \ge 3$. -/
theorem three_le_sum_of_mem_tsppTriples {n : ℕ} {t : ℕ × ℕ × ℕ} (ht : t ∈ tsppTriples n) :
    3 ≤ t.1 + t.2.1 + t.2.2 := by
  rw [mem_tsppTriples] at ht
  omega

/-- Every triple $(i, j, k) \in \mathrm{tsppTriples}(n)$ satisfies $1 \le i + j + k - 2$, ensuring
that the denominator shift $i + j + k - 2$ is strictly positive and free of `ℕ`-truncation. -/
theorem one_le_sum_sub_two_of_mem_tsppTriples {n : ℕ} {t : ℕ × ℕ × ℕ} (ht : t ∈ tsppTriples n) :
    1 ≤ t.1 + t.2.1 + t.2.2 - 2 := by
  have h3 := three_le_sum_of_mem_tsppTriples ht
  omega

end Triples

/-! ### 2. Unconditional base cases ($n = 0, 1, 2$) under standard Lean axioms -/

section BaseCases

/-- The empty $d$-dimensional diagram `⊥` has zero $S_d$-orbits. -/
@[simp] theorem orbitCount_bot {d : ℕ} : (⊥ : MultidimYoungDiagram d).orbitCount = 0 := by
  rw [isTotallySymmetric_bot.orbitCount_eq_card_filter_monotone, cells_bot, Finset.filter_empty,
    Finset.card_empty]

/-- The single-cell $d$-dimensional diagram `unitBox d` has exactly one $S_d$-orbit. -/
@[simp] theorem orbitCount_unitBox (d : ℕ) : (unitBox d).orbitCount = 1 := by
  rw [isTotallySymmetric_unitBox.orbitCount_eq_card_filter_monotone, cells_unitBox,
    Finset.filter_singleton]
  simp only [show Monotone (0 : Fin d → ℕ) from fun _ _ _ ↦ le_rfl, ↓reduceIte,
    Finset.card_singleton]

/-- Unconditional $n = 0$ base case of the $q$-TSPP polynomial identity: in the $0$-box only `⊥`
occurs, so both sides equal $1 \in \mathbb{Z}[X]$. -/
theorem qTSPP_base_zero :
    (∑ D : {D : BoxMultidimDiagram 3 0 // D.val.IsTotallySymmetric},
        (Polynomial.X : Polynomial ℤ) ^ D.val.val.orbitCount) *
      (∏ t ∈ tsppTriples 0, QAnalogue.polyQInt ℤ (t.1 + t.2.1 + t.2.2 - 2)) =
    ∏ t ∈ tsppTriples 0, QAnalogue.polyQInt ℤ (t.1 + t.2.1 + t.2.2 - 1) := by
  let D₀ : {D : BoxMultidimDiagram 3 0 // D.val.IsTotallySymmetric} :=
    ⟨⟨⊥, fitsInBox_bot 0⟩, isTotallySymmetric_bot⟩
  have huniv :
      (Finset.univ : Finset {D : BoxMultidimDiagram 3 0 // D.val.IsTotallySymmetric}) = {D₀} := by
    ext D
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact Subtype.ext (Subtype.ext ((fitsInBox_zero_iff (by decide : 0 < 3)).mp D.val.property))
  rw [huniv, Finset.sum_singleton, tsppTriples_zero, Finset.prod_empty]
  simp [D₀]

private lemma fitsInBox_one_unitBox (d : ℕ) : (unitBox d).FitsInBox 1 :=
  fitsInBox_iff.mpr fun _ hα _ ↦ by rw [mem_unitBox] at hα; subst hα; simp

private lemma univ_boxTotallySymmetric_three_one :
    (Finset.univ : Finset {D : BoxMultidimDiagram 3 1 // D.val.IsTotallySymmetric}) =
      {⟨⟨⊥, fitsInBox_bot 1⟩, isTotallySymmetric_bot⟩,
       ⟨⟨unitBox 3, fitsInBox_one_unitBox 3⟩, isTotallySymmetric_unitBox⟩} := by
  ext D
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  have hfit := fitsInBox_iff.mp D.val.property
  by_cases h0 : (0 : Fin 3 → ℕ) ∈ D.val.val
  · right
    refine Subtype.ext (Subtype.ext (MultidimYoungDiagram.ext (Finset.ext fun α ↦ ?_)))
    rw [mem_cells, mem_cells, mem_unitBox]
    exact ⟨fun hα ↦ funext fun j ↦ Nat.lt_one_iff.mp (hfit α hα j), fun hα ↦ hα ▸ h0⟩
  · left
    refine Subtype.ext (Subtype.ext (MultidimYoungDiagram.ext ?_))
    rw [cells_bot, Finset.eq_empty_iff_forall_notMem]
    intro α hα
    rw [mem_cells] at hα
    exact h0 ((funext fun j ↦ Nat.lt_one_iff.mp (hfit α hα j) : α = 0) ▸ hα)

/-- Unconditional $n = 1$ base case of the $q$-TSPP polynomial identity: `⊥` has orbit count $0$,
`unitBox 3` has orbit count $1$, and `tsppTriples 1 = {(1, 1, 1)}`, yielding $(1 + X) \cdot 1 =
1 + X$ in $\mathbb{Z}[X]$. -/
theorem qTSPP_base_one :
    (∑ D : {D : BoxMultidimDiagram 3 1 // D.val.IsTotallySymmetric},
        (Polynomial.X : Polynomial ℤ) ^ D.val.val.orbitCount) *
      (∏ t ∈ tsppTriples 1, QAnalogue.polyQInt ℤ (t.1 + t.2.1 + t.2.2 - 2)) =
    ∏ t ∈ tsppTriples 1, QAnalogue.polyQInt ℤ (t.1 + t.2.1 + t.2.2 - 1) := by
  let D₀ : {D : BoxMultidimDiagram 3 1 // D.val.IsTotallySymmetric} :=
    ⟨⟨⊥, fitsInBox_bot 1⟩, isTotallySymmetric_bot⟩
  let D₁ : {D : BoxMultidimDiagram 3 1 // D.val.IsTotallySymmetric} :=
    ⟨⟨unitBox 3, fitsInBox_one_unitBox 3⟩, isTotallySymmetric_unitBox⟩
  have hne : D₀ ≠ D₁ := fun h ↦ by
    have hvol := congrArg (fun E : {D : BoxMultidimDiagram 3 1 // D.val.IsTotallySymmetric} ↦
      E.val.val.volume) h
    simp [D₀, D₁] at hvol
  rw [univ_boxTotallySymmetric_three_one, Finset.sum_pair hne, tsppTriples_one,
    Finset.prod_singleton, Finset.prod_singleton]
  simp only [D₀, D₁, orbitCount_bot, orbitCount_unitBox, pow_zero, pow_one]
  change (1 + Polynomial.X) * QAnalogue.polyQInt ℤ 1 = QAnalogue.polyQInt ℤ 2
  rw [QAnalogue.polyQInt_succ ℤ 1, QAnalogue.polyQInt_one, pow_one, mul_one]

private def cubeCellsThreeTwo : Finset (Fin 3 → ℕ) :=
  Fintype.piFinset fun _ : Fin 3 ↦ Finset.range 2

private def tsppThreeTwo (k : Fin 5) : {D : BoxMultidimDiagram 3 2 // D.val.IsTotallySymmetric} :=
  ⟨⟨⟨cubeCellsThreeTwo.filter fun α ↦ (∑ i : Fin 3, α i) < k.val,
      fun α β hβα hα ↦ by
        simp only [cubeCellsThreeTwo, Finset.mem_coe, Finset.mem_filter, Fintype.mem_piFinset,
          Finset.mem_range] at hα ⊢
        exact ⟨fun i ↦ (hβα i).trans_lt (hα.1 i),
          (Finset.sum_le_sum fun i _ ↦ hβα i).trans_lt hα.2⟩⟩,
    fitsInBox_iff.mpr fun α hα i ↦ by
      rw [← mem_cells] at hα
      simp only [cubeCellsThreeTwo, Finset.mem_filter, Fintype.mem_piFinset,
        Finset.mem_range] at hα
      exact hα.1 i⟩,
    isTotallySymmetric_iff.mpr fun σ α hα ↦ by
      rw [← mem_cells] at hα ⊢
      simp only [cubeCellsThreeTwo, Finset.mem_filter, Fintype.mem_piFinset,
        Finset.mem_range] at hα ⊢
      refine ⟨fun i ↦ hα.1 (σ⁻¹ i), ?_⟩
      change (∑ i : Fin 3, α (σ⁻¹ i)) < k.val
      rw [Equiv.sum_comp σ⁻¹ α]
      exact hα.2⟩

private lemma monotone_fin3_iff {α : Fin 3 → ℕ} :
    Monotone α ↔ α 0 ≤ α 1 ∧ α 1 ≤ α 2 := by
  refine ⟨fun h ↦ ⟨h (by decide), h (by decide)⟩, fun ⟨h01, h12⟩ i j hij ↦ ?_⟩
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.le_def,
      Fin.val_zero, Fin.val_one, Fin.val_two] at hij ⊢ <;>
    omega

private lemma orbitCount_tsppThreeTwo (k : Fin 5) :
    (tsppThreeTwo k).val.val.orbitCount = k.val := by
  rw [(tsppThreeTwo k).property.orbitCount_eq_card_filter_monotone]
  have hfilt : ((tsppThreeTwo k).val.val.cells.filter fun α : Fin 3 → ℕ ↦ Monotone α) =
      cubeCellsThreeTwo.filter fun α : Fin 3 → ℕ ↦
        (∑ i : Fin 3, α i) < k.val ∧ α 0 ≤ α 1 ∧ α 1 ≤ α 2 := by
    ext α
    simp only [tsppThreeTwo, Finset.mem_filter, monotone_fin3_iff, and_assoc]
  rw [hfilt]
  fin_cases k <;> decide

private lemma volume_tsppThreeTwo (k : Fin 5) :
    (tsppThreeTwo k).val.val.volume = ![0, 1, 4, 7, 8] k := by
  rw [volume_def]
  change (cubeCellsThreeTwo.filter fun α : Fin 3 → ℕ ↦ (∑ i : Fin 3, α i) < k.val).card =
    ![0, 1, 4, 7, 8] k
  fin_cases k <;> decide

private noncomputable def equivTSPPThreeTwo :
    Fin 5 ≃ {D : BoxMultidimDiagram 3 2 // D.val.IsTotallySymmetric} :=
  Equiv.ofBijective tsppThreeTwo <|
    (Fintype.bijective_iff_injective_and_card tsppThreeTwo).mpr
      ⟨fun k l hkl ↦ Fin.ext <| by
          have := congrArg (fun D : {D : BoxMultidimDiagram 3 2 // D.val.IsTotallySymmetric} ↦
            D.val.val.orbitCount) hkl
          simpa [orbitCount_tsppThreeTwo] using this,
        by rw [Fintype.card_fin, card_boxTotallySymmetric_three_two]⟩

private lemma prod_tsppTriples_two {M : Type*} [CommMonoid M] (f : ℕ × ℕ × ℕ → M) :
    ∏ t ∈ tsppTriples 2, f t = f (1, 1, 1) * (f (1, 1, 2) * (f (1, 2, 2) * f (2, 2, 2))) := by
  rw [tsppTriples_two, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_singleton]

/-- Unconditional $n = 2$ base case of the $q$-TSPP polynomial identity: the $5$ totally symmetric
plane partitions in the $2 \times 2 \times 2$ box correspond to the $5$ lower sets of the
$4$-element chain `MonotoneBoxTuple 3 2` with orbit counts $0, 1, 2, 3, 4$, yielding
$[5]_X \cdot ([1]_X [2]_X [3]_X [4]_X) = [2]_X [3]_X [4]_X [5]_X$ in $\mathbb{Z}[X]$. -/
theorem qTSPP_base_two :
    (∑ D : {D : BoxMultidimDiagram 3 2 // D.val.IsTotallySymmetric},
        (Polynomial.X : Polynomial ℤ) ^ D.val.val.orbitCount) *
      (∏ t ∈ tsppTriples 2, QAnalogue.polyQInt ℤ (t.1 + t.2.1 + t.2.2 - 2)) =
    ∏ t ∈ tsppTriples 2, QAnalogue.polyQInt ℤ (t.1 + t.2.1 + t.2.2 - 1) := by
  have hsum : (∑ D : {D : BoxMultidimDiagram 3 2 // D.val.IsTotallySymmetric},
        (Polynomial.X : Polynomial ℤ) ^ D.val.val.orbitCount) = QAnalogue.polyQInt ℤ 5 := by
    rw [← Equiv.sum_comp equivTSPPThreeTwo]
    simp only [equivTSPPThreeTwo, Equiv.ofBijective_apply, orbitCount_tsppThreeTwo]
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ (Polynomial.X : Polynomial ℤ) ^ i) 5]
    rfl
  rw [hsum, prod_tsppTriples_two, prod_tsppTriples_two]
  change QAnalogue.polyQInt ℤ 5 *
      (QAnalogue.polyQInt ℤ 1 *
        (QAnalogue.polyQInt ℤ 2 * (QAnalogue.polyQInt ℤ 3 * QAnalogue.polyQInt ℤ 4))) =
    QAnalogue.polyQInt ℤ 2 *
      (QAnalogue.polyQInt ℤ 3 * (QAnalogue.polyQInt ℤ 4 * QAnalogue.polyQInt ℤ 5))
  rw [QAnalogue.polyQInt_one]
  ring

/-- Unconditional $n = 2$ base case of Stembridge's TSPP enumeration formula: $5 \cdot 24 = 120$. -/
theorem stembridge_base_two :
    Fintype.card {D : BoxMultidimDiagram 3 2 // D.val.IsTotallySymmetric} *
      (∏ t ∈ tsppTriples 2, (t.1 + t.2.1 + t.2.2 - 2)) =
    ∏ t ∈ tsppTriples 2, (t.1 + t.2.1 + t.2.2 - 1) := by
  rw [card_boxTotallySymmetric_three_two, tsppTriples_two]
  decide

end BaseCases

/-! ### 3. Hypothesis-sharpness counterexamples under standard Lean axioms -/

section Sharpness

/-- **Sharpness of the orbit-count statistic**: replacing `D.val.val.orbitCount` by the total cell
volume `D.val.val.volume` falsifies the $q$-TSPP polynomial identity at $n = 2$, because the $5$
totally symmetric plane partitions in the $2 \times 2 \times 2$ box have volumes $0, 1, 4, 7, 8$
(giving $1 + X + X^4 + X^7 + X^8$ rather than $[5]_X$). -/
theorem not_qTSPP_volume_two :
    (∑ D : {D : BoxMultidimDiagram 3 2 // D.val.IsTotallySymmetric},
        (Polynomial.X : Polynomial ℤ) ^ D.val.val.volume) *
      (∏ t ∈ tsppTriples 2, QAnalogue.polyQInt ℤ (t.1 + t.2.1 + t.2.2 - 2)) ≠
    ∏ t ∈ tsppTriples 2, QAnalogue.polyQInt ℤ (t.1 + t.2.1 + t.2.2 - 1) := by
  intro h
  have hsum : (∑ D : {D : BoxMultidimDiagram 3 2 // D.val.IsTotallySymmetric},
        (Polynomial.X : Polynomial ℤ) ^ D.val.val.volume) =
      1 + Polynomial.X + Polynomial.X ^ 4 + Polynomial.X ^ 7 + Polynomial.X ^ 8 := by
    rw [← Equiv.sum_comp equivTSPPThreeTwo]
    simp only [equivTSPPThreeTwo, Equiv.ofBijective_apply, volume_tsppThreeTwo, Fin.sum_univ_five]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, pow_zero, pow_one]
  rw [hsum, prod_tsppTriples_two, prod_tsppTriples_two] at h
  have heval := congrArg (Polynomial.eval (2 : ℤ)) h
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X,
    Polynomial.eval_pow, QAnalogue.eval_polyQInt] at heval
  norm_num [QAnalogue.qInt_def, Finset.sum_range_succ] at heval

/-- **Sharpness of total symmetry**: dropping `IsTotallySymmetric` and counting all $20$ plane
partitions in `BoxMultidimDiagram 3 2` falsifies Stembridge's product formula at $n = 2$
($20 \cdot 24 = 480 \ne 120$). -/
theorem not_stembridge_allBox_two :
    Fintype.card (BoxMultidimDiagram 3 2) *
      (∏ t ∈ tsppTriples 2, (t.1 + t.2.1 + t.2.2 - 2)) ≠
    ∏ t ∈ tsppTriples 2, (t.1 + t.2.1 + t.2.2 - 1) := by
  rw [card_boxMultidimDiagram_three_two, tsppTriples_two]
  decide

/-- **Sharpness of the non-vanishing denominator guard**: in `koutschanKauersZeilberger_qTSPP_div`,
dropping the hypothesis $\forall t \in \mathrm{tsppTriples}(n),\; q^{t_1 + t_2 + t_3 - 2} \ne 1$
fails at $n = 1$ and $q = 1 \in \mathbb{Q}$, where the left-hand side evaluates to $2$ while the
unguarded quotient $(1 - 1^2) / (1 - 1^1)$ evaluates to $0 / 0 = 0$. -/
theorem not_qTSPP_div_at_one_one :
    (∑ D : {D : BoxMultidimDiagram 3 1 // D.val.IsTotallySymmetric},
        (1 : ℚ) ^ D.val.val.orbitCount) ≠
      ∏ t ∈ tsppTriples 1,
        (1 - (1 : ℚ) ^ (t.1 + t.2.1 + t.2.2 - 1)) /
          (1 - (1 : ℚ) ^ (t.1 + t.2.1 + t.2.2 - 2)) := by
  simp only [one_pow, Finset.sum_const, Finset.card_univ, card_boxTotallySymmetric_box_one 3,
    nsmul_eq_mul, Nat.cast_ofNat, mul_one, tsppTriples_one, Finset.prod_singleton, sub_self,
    div_zero]
  norm_num

end Sharpness

/-! ### 4. Canonical Koutschan–Kauers–Zeilberger $q$-TSPP megatheorem & corollaries -/

section MegatheoremAndCorollaries

/-- **Koutschan–Kauers–Zeilberger $q$-TSPP Theorem** (Andrews–Robbins conjecture; Koutschan,
Kauers, and Zeilberger, *Proc. Natl. Acad. Sci. USA* **108** (2011), 2196–2199): for every $n \in
\mathbb{N}$, the $S_3$-orbit generating polynomial of totally symmetric plane partitions inside the
$n \times n \times n$ box satisfies the denominator-cleared $q$-integer product identity
\[
  \Biggl(\sum_{D \in \mathcal{T}_3(n)} X^{\mathrm{orb}(D)}\Biggr)
  \prod_{(i, j, k) \in \Delta(n)} [i + j + k - 2]_X
  = \prod_{(i, j, k) \in \Delta(n)} [i + j + k - 1]_X
\]
in $\mathbb{Z}[X]$. -/
megatheorem koutschanKauersZeilberger_qTSPP (n : ℕ) :
    (∑ D : {D : BoxMultidimDiagram 3 n // D.val.IsTotallySymmetric},
        (Polynomial.X : Polynomial ℤ) ^ D.val.val.orbitCount) *
      (∏ t ∈ tsppTriples n, QAnalogue.polyQInt ℤ (t.1 + t.2.1 + t.2.2 - 2)) =
    ∏ t ∈ tsppTriples n, QAnalogue.polyQInt ℤ (t.1 + t.2.1 + t.2.2 - 1)

/-- Specialization of the Koutschan–Kauers–Zeilberger $q$-TSPP identity to an arbitrary element
$q \in R$ of any commutative ring $R$. -/
@[megatheorem_corollary]
theorem koutschanKauersZeilberger_qTSPP_eval {R : Type*} [CommRing R] (n : ℕ) (q : R) :
    (∑ D : {D : BoxMultidimDiagram 3 n // D.val.IsTotallySymmetric}, q ^ D.val.val.orbitCount) *
      (∏ t ∈ tsppTriples n, QAnalogue.qInt q (t.1 + t.2.1 + t.2.2 - 2)) =
    ∏ t ∈ tsppTriples n, QAnalogue.qInt q (t.1 + t.2.1 + t.2.2 - 1) := by
  have h := congrArg (Polynomial.aeval q) (koutschanKauersZeilberger_qTSPP n)
  simpa only [map_mul, map_sum, map_pow, Polynomial.aeval_X, map_prod,
    QAnalogue.aeval_polyQInt] using h

/-- Cyclotomic $(1 - q^m)$-product form of the Koutschan–Kauers–Zeilberger $q$-TSPP identity over
any commutative ring $R$, obtained by multiplying `koutschanKauersZeilberger_qTSPP_eval` by
$(1 - q)^{|\Delta(n)|}$. -/
@[megatheorem_corollary]
theorem koutschanKauersZeilberger_qTSPP_one_sub {R : Type*} [CommRing R] (n : ℕ) (q : R) :
    (∑ D : {D : BoxMultidimDiagram 3 n // D.val.IsTotallySymmetric}, q ^ D.val.val.orbitCount) *
      (∏ t ∈ tsppTriples n, (1 - q ^ (t.1 + t.2.1 + t.2.2 - 2))) =
    ∏ t ∈ tsppTriples n, (1 - q ^ (t.1 + t.2.1 + t.2.2 - 1)) := by
  calc
    (∑ D : {D : BoxMultidimDiagram 3 n // D.val.IsTotallySymmetric}, q ^ D.val.val.orbitCount) *
        (∏ t ∈ tsppTriples n, (1 - q ^ (t.1 + t.2.1 + t.2.2 - 2)))
      = (∑ D : {D : BoxMultidimDiagram 3 n // D.val.IsTotallySymmetric},
            q ^ D.val.val.orbitCount) *
          ((1 - q) ^ (tsppTriples n).card *
            ∏ t ∈ tsppTriples n, QAnalogue.qInt q (t.1 + t.2.1 + t.2.2 - 2)) := by
          simp only [← QAnalogue.one_sub_mul_qInt, Finset.prod_mul_distrib, Finset.prod_const]
    _ = (1 - q) ^ (tsppTriples n).card *
          ((∑ D : {D : BoxMultidimDiagram 3 n // D.val.IsTotallySymmetric},
              q ^ D.val.val.orbitCount) *
            ∏ t ∈ tsppTriples n, QAnalogue.qInt q (t.1 + t.2.1 + t.2.2 - 2)) := by ring
    _ = (1 - q) ^ (tsppTriples n).card *
          ∏ t ∈ tsppTriples n, QAnalogue.qInt q (t.1 + t.2.1 + t.2.2 - 1) := by
          rw [koutschanKauersZeilberger_qTSPP_eval n q]
    _ = ∏ t ∈ tsppTriples n, (1 - q ^ (t.1 + t.2.1 + t.2.2 - 1)) := by
          simp only [← QAnalogue.one_sub_mul_qInt, Finset.prod_mul_distrib, Finset.prod_const]

/-- Divided rational-function form of the Koutschan–Kauers–Zeilberger $q$-TSPP theorem over a field
$F$ whenever $q^{i + j + k - 2} \ne 1$ for every $(i, j, k) \in \mathrm{tsppTriples}(n)$. -/
@[megatheorem_corollary]
theorem koutschanKauersZeilberger_qTSPP_div {F : Type*} [Field F] {n : ℕ} {q : F}
    (hq : ∀ t ∈ tsppTriples n, q ^ (t.1 + t.2.1 + t.2.2 - 2) ≠ 1) :
    (∑ D : {D : BoxMultidimDiagram 3 n // D.val.IsTotallySymmetric}, q ^ D.val.val.orbitCount) =
      ∏ t ∈ tsppTriples n,
        (1 - q ^ (t.1 + t.2.1 + t.2.2 - 1)) / (1 - q ^ (t.1 + t.2.1 + t.2.2 - 2)) := by
  have hprod : (∏ t ∈ tsppTriples n, (1 - q ^ (t.1 + t.2.1 + t.2.2 - 2))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun t ht ↦ sub_ne_zero.mpr (hq t ht).symm
  rw [Finset.prod_div_distrib, eq_div_iff hprod]
  exact koutschanKauersZeilberger_qTSPP_one_sub n q

/-- **Stembridge's TSPP Enumeration Formula** in denominator-cleared natural-number form
(Stembridge, *Adv. Math.* **111** (1995), 227–243): for every $n \in \mathbb{N}$,
\[
  T_3(n) \prod_{(i, j, k) \in \Delta(n)} (i + j + k - 2)
  = \prod_{(i, j, k) \in \Delta(n)} (i + j + k - 1).
\] -/
@[megatheorem_corollary]
theorem stembridge_tspp_nat (n : ℕ) :
    Fintype.card {D : BoxMultidimDiagram 3 n // D.val.IsTotallySymmetric} *
      (∏ t ∈ tsppTriples n, (t.1 + t.2.1 + t.2.2 - 2)) =
    ∏ t ∈ tsppTriples n, (t.1 + t.2.1 + t.2.2 - 1) := by
  have h := koutschanKauersZeilberger_qTSPP_eval n (1 : ℤ)
  simp only [one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    QAnalogue.qInt_one_left] at h
  exact_mod_cast h

/-- **Stembridge's TSPP Enumeration Formula** as an exact rational product over $\mathbb{Q}$: for
every $n \in \mathbb{N}$,
\[
  T_3(n) = \prod_{(i, j, k) \in \Delta(n)} \frac{i + j + k - 1}{i + j + k - 2}.
\] -/
@[megatheorem_corollary]
theorem stembridge_tspp_rat (n : ℕ) :
    (Fintype.card {D : BoxMultidimDiagram 3 n // D.val.IsTotallySymmetric} : ℚ) =
      ∏ t ∈ tsppTriples n,
        ((t.1 + t.2.1 + t.2.2 - 1 : ℕ) : ℚ) / ((t.1 + t.2.1 + t.2.2 - 2 : ℕ) : ℚ) := by
  have hprod : (∏ t ∈ tsppTriples n, ((t.1 + t.2.1 + t.2.2 - 2 : ℕ) : ℚ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun t ht ↦
      Nat.cast_ne_zero.mpr (Nat.ne_zero_of_lt (one_le_sum_sub_two_of_mem_tsppTriples ht))
  rw [Finset.prod_div_distrib, eq_div_iff hprod]
  exact_mod_cast stembridge_tspp_nat n

end MegatheoremAndCorollaries

end PaperLib.MultidimYoungDiagram
