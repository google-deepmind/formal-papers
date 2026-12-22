module

public import PaperLib.Combinatorics.Young.BetaSet
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Rat.Floor

/-!
# Lusztig Symbols, Similarity Classes, and the Bipartition Bijection

This module develops Lusztig's combinatorial theory of symbols, their ranks, defects, similarity
equivalence classes, canonical reduced representatives, and the bijection $\Upsilon$ between
rank-$n$, defect-$d$ symbol classes $\Phi_{n, d}$ and bipartitions of
$n - \lfloor (d / 2)^2 \rfloor$:

1. **Padded $\beta$-set extensions (`YoungDiagram`)**: extends
   `PaperLib.Combinatorics.Young.BetaSet` unconditionally to arbitrary finite subsets
   $B \subset \mathbb{N}$ (possibly containing $0$), proving
   `(ofBetaSet B).paddedBetaSet B.card = B`, `(ofBetaSet B).card = B.invCount`,
   `YoungDiagram.paddedBetaSet_succ`, `YoungDiagram.ofBetaSet_insert_zero_image_succ`, and
   `YoungDiagram.zero_mem_paddedBetaSet_iff`.
2. **Lusztig symbols, rank, defect, and inversion decomposition (`LusztigSymbol`)**: defines
   `LusztigSymbol` with subset, difference, union, intersection, transposition, degeneracy,
   `LusztigSymbol.defect`, `LusztigSymbol.rankShift`, `LusztigSymbol.defectShift`, and
   `LusztigSymbol.rank`, proving exact rational floor identities,
   `LusztigSymbol.rankShift_add_defectShift`, and `LusztigSymbol.rank_eq_invCount_add`.
3. **Similarity classes and canonical reduced representatives (`LusztigSymbolClass`)**: defines
   `LusztigSymbol.shift`, `LusztigSymbol.IsReduced`, `LusztigSymbol.reduce`, and the similarity
   quotient `LusztigSymbolClass`, with computable `rep`, `rank`, `defect`, `transpose`, and
   `IsDegenerate` APIs.
4. **Symbol families and the $\Upsilon$ bijection**: defines `LusztigSymbol.ofDiagramPair`,
   `LusztigSymbolClass.phi` ($\Phi_{n, d}$), `LusztigSymbolClass.phiPlus` ($\Phi_n^+$),
   `LusztigSymbolClass.phiMinus` ($\Phi_n^-$), and `LusztigSymbolClass.phiEven` ($\Phi_n$),
   constructs `LusztigSymbolClass.upsilonEquiv` onto bipartitions of
   $n - \lfloor (d / 2)^2 \rfloor$, derives `Fintype` instances and cardinality/decomposition
   theorems, and verifies concrete witnesses at $n = 4$.

## Main declarations

- `YoungDiagram.paddedBetaSet_ofBetaSet`, `YoungDiagram.card_ofBetaSet_eq_invCount`,
  `YoungDiagram.paddedBetaSet_succ`, `YoungDiagram.ofBetaSet_paddedBetaSet`,
  `YoungDiagram.ofBetaSet_insert_zero_image_succ`, `YoungDiagram.zero_mem_paddedBetaSet_iff`:
  unconditional padded $\beta$-set reconstruction and shift laws.
- `LusztigSymbol`, `LusztigSymbol.transpose`, `LusztigSymbol.IsDegenerate`, `LusztigSymbol.defect`,
  `LusztigSymbol.rankShift`, `LusztigSymbol.defectShift`, `LusztigSymbol.rank`,
  `LusztigSymbol.rankShift_add_defectShift`, `LusztigSymbol.rank_eq_invCount_add`,
  `LusztigSymbol.defectShift_le_rank`: Lusztig symbols and rank--defect--inversion identities.
- `LusztigSymbol.shift`, `LusztigSymbol.IsReduced`, `LusztigSymbol.reduce`,
  `LusztigSymbol.Similar`, `LusztigSymbol.similar_iff_reduce_eq`, `LusztigSymbolClass`,
  `LusztigSymbolClass.rep`: similarity classes and canonical reduced representatives.
- `LusztigSymbol.ofDiagramPair`, `LusztigSymbolClass.phi`, `LusztigSymbolClass.phiPlus`,
  `LusztigSymbolClass.phiMinus`, `LusztigSymbolClass.phiEven`, `LusztigSymbolClass.upsilon`,
  `LusztigSymbolClass.upsilonEquiv`, `LusztigSymbolClass.card_phi_eq`:
  diagram-pair reconstruction, $\Phi_{n, d} / \Phi_n^+ / \Phi_n^- / \Phi_n$, and the $\Upsilon$
  bijection with bipartitions.

## References

* Yen-Chi Roger Lin, Shu-Yen Pan, *A Recursive Relation for Bipartition Numbers*,
  arXiv:2406.14851 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators Finset

/-! ### 1. Padded $\beta$-set extensions on `YoungDiagram` -/

namespace YoungDiagram

private lemma colLen_zero_ofBetaSet_le (B : Finset ℕ) : (ofBetaSet B).colLen 0 ≤ B.card := by
  by_contra! hlt
  have hrow : 0 < (ofBetaSet B).rowLen B.card :=
    mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr hlt)
  rw [rowLen_ofBetaSet_ge B le_rfl] at hrow
  omega

private lemma betaNumber_ofBetaSet_eq_betaDescElem (B : Finset ℕ) {r : ℕ} (hr : r < B.card) :
    (ofBetaSet B).betaNumber B.card r = betaDescElem B ⟨r, hr⟩ := by
  rw [betaNumber_def, rowLen_ofBetaSet_lt B hr]
  have hle := le_betaDescElem B ⟨r, hr⟩
  dsimp only at hle
  omega

/-- For every finite subset $B \subseteq \mathbb{N}$ (possibly containing $0$), padding
`YoungDiagram.ofBetaSet B` to cardinality `B.card` recovers $B$. -/
@[simp, grind =]
theorem paddedBetaSet_ofBetaSet (B : Finset ℕ) : (ofBetaSet B).paddedBetaSet B.card = B := by
  refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) (by rw [card_paddedBetaSet])
  rcases mem_paddedBetaSet_iff.mp hx with ⟨r, hr, rfl⟩
  rw [betaNumber_ofBetaSet_eq_betaDescElem B hr]
  exact betaDescElem_mem B ⟨r, hr⟩

/-- For every finite subset $B \subseteq \mathbb{N}$ (possibly containing $0$), the cell count of
`YoungDiagram.ofBetaSet B` equals `B.invCount`. -/
@[simp, grind =]
theorem card_ofBetaSet_eq_invCount (B : Finset ℕ) : (ofBetaSet B).card = B.invCount := by
  rw [← invCount_paddedBetaSet (colLen_zero_ofBetaSet_le B), paddedBetaSet_ofBetaSet]

/-- Incrementing the padding bound $M \ge \mu'_0$ inserts $0$ and increments every element of
`μ.paddedBetaSet M` by $1$. -/
theorem paddedBetaSet_succ {μ : YoungDiagram} {M : ℕ} (hM : μ.colLen 0 ≤ M) :
    μ.paddedBetaSet (M + 1) = insert 0 ((μ.paddedBetaSet M).image (· + 1)) := by
  ext x
  simp only [mem_paddedBetaSet_iff, Finset.mem_insert, Finset.mem_image]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hiM | rfl
    · right
      refine ⟨μ.betaNumber M i, ⟨i, hiM, rfl⟩, ?_⟩
      rw [betaNumber_def, betaNumber_def]; omega
    · left
      rw [betaNumber_def, rowLen_eq_zero_iff.mpr hM]; omega
  · rintro (rfl | ⟨y, ⟨i, hiM, rfl⟩, rfl⟩)
    · refine ⟨M, Nat.lt_succ_self M, ?_⟩
      rw [betaNumber_def, rowLen_eq_zero_iff.mpr hM]; omega
    · refine ⟨i, Nat.lt_succ_of_lt hiM, ?_⟩
      rw [betaNumber_def, betaNumber_def]; omega

private lemma betaDescElem_paddedBetaSet (μ : YoungDiagram) (M : ℕ)
    (r : Fin (μ.paddedBetaSet M).card) :
    betaDescElem (μ.paddedBetaSet M) r = μ.betaNumber M r := by
  have hfun : (fun k : Fin (μ.paddedBetaSet M).card ↦ μ.betaNumber M (Fin.rev k)) =
      ⇑((μ.paddedBetaSet M).orderEmbOfFin rfl) := by
    refine Finset.orderEmbOfFin_unique rfl (fun k ↦ ?_) (fun k₁ _ hlt ↦ ?_)
    · exact mem_paddedBetaSet_iff.mpr
        ⟨Fin.rev k, (Fin.rev k).isLt.trans_eq (card_paddedBetaSet μ M), rfl⟩
    · exact μ.betaNumber_lt_betaNumber (Fin.rev_lt_rev.mpr hlt)
        ((Fin.rev k₁).isLt.trans_eq (card_paddedBetaSet μ M))
  have hcongr := congrFun hfun (Fin.rev r)
  rw [Fin.rev_rev] at hcongr
  exact hcongr.symm

/-- Reconstructing a Young diagram from an $M$-padded $\beta$-set with $\mu'_0 \le M$ recovers
the original diagram `μ`. -/
@[simp, grind =]
theorem ofBetaSet_paddedBetaSet {μ : YoungDiagram} {M : ℕ} (hM : μ.colLen 0 ≤ M) :
    ofBetaSet (μ.paddedBetaSet M) = μ := by
  refine rowLen_injective (funext fun r ↦ ?_)
  by_cases hr : r < (μ.paddedBetaSet M).card
  · have hrM : r < M := by simpa [card_paddedBetaSet] using hr
    have hβ := betaDescElem_paddedBetaSet μ M ⟨r, hr⟩
    rw [rowLen_ofBetaSet_lt (μ.paddedBetaSet M) hr, hβ, Fin.val_mk, card_paddedBetaSet,
      betaNumber_def]
    omega
  · have hrM : M ≤ r := by
      rw [card_paddedBetaSet] at hr
      exact Nat.not_lt.mp hr
    rw [rowLen_ofBetaSet_ge (μ.paddedBetaSet M) (Nat.not_lt.mp hr),
      rowLen_eq_zero_iff.mpr (hM.trans hrM)]

/-- Shifting a finite set $B \subset \mathbb{N}$ via $b \mapsto b + 1$ and inserting $0$ leaves
`YoungDiagram.ofBetaSet` unchanged. -/
@[simp, grind =]
theorem ofBetaSet_insert_zero_image_succ (B : Finset ℕ) :
    ofBetaSet (insert 0 (B.image (· + 1))) = ofBetaSet B := by
  have hle : (ofBetaSet B).colLen 0 ≤ B.card := colLen_zero_ofBetaSet_le B
  calc
    ofBetaSet (insert 0 (B.image (· + 1)))
        = ofBetaSet (insert 0 (((ofBetaSet B).paddedBetaSet B.card).image (· + 1))) := by
          rw [paddedBetaSet_ofBetaSet]
    _ = ofBetaSet ((ofBetaSet B).paddedBetaSet (B.card + 1)) := by
          rw [paddedBetaSet_succ hle]
    _ = ofBetaSet B := ofBetaSet_paddedBetaSet (hle.trans (Nat.le_succ B.card))

/-- For $\mu'_0 \le M$, $0$ belongs to `μ.paddedBetaSet M` if and only if $\mu'_0 < M$. -/
theorem zero_mem_paddedBetaSet_iff {μ : YoungDiagram} {M : ℕ} (hM : μ.colLen 0 ≤ M) :
    0 ∈ μ.paddedBetaSet M ↔ μ.colLen 0 < M := by
  constructor
  · intro h0
    rcases mem_paddedBetaSet_iff.mp h0 with ⟨i, hiM, hi0⟩
    rw [betaNumber_def] at hi0
    have hrow : μ.rowLen i = 0 := by omega
    have hcol : μ.colLen 0 ≤ i := by
      by_contra! hlt
      have hpos : 0 < μ.rowLen i := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr hlt)
      omega
    omega
  · intro hlt
    have hMpos : 0 < M := Nat.lt_of_le_of_lt (Nat.zero_le _) hlt
    have hpred : μ.colLen 0 ≤ M - 1 := Nat.le_pred_of_lt hlt
    rw [← Nat.sub_add_cancel hMpos, paddedBetaSet_succ hpred]
    exact Finset.mem_insert_self 0 _

end YoungDiagram

/-! ### 2. Lusztig symbols, set operations, rank, and defect -/

/-- A **Lusztig symbol** $\Lambda = \binom{A}{B}$, represented by its first row `fst` and second
row `snd` as finite subsets of $\mathbb{N}$. -/
@[ext]
structure LusztigSymbol where
  /-- First (top) row of the Lusztig symbol. -/
  fst : Finset ℕ
  /-- Second (bottom) row of the Lusztig symbol. -/
  snd : Finset ℕ
  deriving DecidableEq

namespace LusztigSymbol

/-- The empty Lusztig symbol $\binom{\emptyset}{\emptyset}$. -/
instance : EmptyCollection LusztigSymbol := ⟨⟨∅, ∅⟩⟩

/-- Canonical inhabited instance given by the empty Lusztig symbol. -/
instance : Inhabited LusztigSymbol := ⟨∅⟩

/-- Subsymbol relation $\Lambda_1 \subseteq \Lambda_2$, defined componentwise on both rows. -/
instance : HasSubset LusztigSymbol := ⟨fun Λ₁ Λ₂ ↦ Λ₁.fst ⊆ Λ₂.fst ∧ Λ₁.snd ⊆ Λ₂.snd⟩

/-- Componentwise set difference $\Lambda_1 \setminus \Lambda_2$ of Lusztig symbols. -/
instance : SDiff LusztigSymbol := ⟨fun Λ₁ Λ₂ ↦ ⟨Λ₁.fst \ Λ₂.fst, Λ₁.snd \ Λ₂.snd⟩⟩

/-- Componentwise union $\Lambda_1 \cup \Lambda_2$ of Lusztig symbols. -/
instance : Union LusztigSymbol := ⟨fun Λ₁ Λ₂ ↦ ⟨Λ₁.fst ∪ Λ₂.fst, Λ₁.snd ∪ Λ₂.snd⟩⟩

/-- Componentwise intersection $\Lambda_1 \cap \Lambda_2$ of Lusztig symbols. -/
instance : Inter LusztigSymbol := ⟨fun Λ₁ Λ₂ ↦ ⟨Λ₁.fst ∩ Λ₂.fst, Λ₁.snd ∩ Λ₂.snd⟩⟩

@[simp, grind =] theorem empty_fst : (∅ : LusztigSymbol).fst = ∅ := rfl

@[simp, grind =] theorem empty_snd : (∅ : LusztigSymbol).snd = ∅ := rfl

@[simp, grind =] theorem subset_iff {Λ₁ Λ₂ : LusztigSymbol} :
    Λ₁ ⊆ Λ₂ ↔ Λ₁.fst ⊆ Λ₂.fst ∧ Λ₁.snd ⊆ Λ₂.snd := Iff.rfl

@[simp, grind =] theorem sdiff_fst (Λ₁ Λ₂ : LusztigSymbol) :
    (Λ₁ \ Λ₂).fst = Λ₁.fst \ Λ₂.fst := rfl

@[simp, grind =] theorem sdiff_snd (Λ₁ Λ₂ : LusztigSymbol) :
    (Λ₁ \ Λ₂).snd = Λ₁.snd \ Λ₂.snd := rfl

@[simp, grind =] theorem union_fst (Λ₁ Λ₂ : LusztigSymbol) :
    (Λ₁ ∪ Λ₂).fst = Λ₁.fst ∪ Λ₂.fst := rfl

@[simp, grind =] theorem union_snd (Λ₁ Λ₂ : LusztigSymbol) :
    (Λ₁ ∪ Λ₂).snd = Λ₁.snd ∪ Λ₂.snd := rfl

@[simp, grind =] theorem inter_fst (Λ₁ Λ₂ : LusztigSymbol) :
    (Λ₁ ∩ Λ₂).fst = Λ₁.fst ∩ Λ₂.fst := rfl

@[simp, grind =] theorem inter_snd (Λ₁ Λ₂ : LusztigSymbol) :
    (Λ₁ ∩ Λ₂).snd = Λ₁.snd ∩ Λ₂.snd := rfl

/-- The **transpose** $\Lambda^t = \binom{B}{A}$ of a Lusztig symbol $\Lambda = \binom{A}{B}$. -/
def transpose (Λ : LusztigSymbol) : LusztigSymbol := ⟨Λ.snd, Λ.fst⟩

theorem transpose_def (Λ : LusztigSymbol) : Λ.transpose = ⟨Λ.snd, Λ.fst⟩ := rfl

@[simp, grind =] theorem transpose_fst (Λ : LusztigSymbol) : Λ.transpose.fst = Λ.snd := rfl

@[simp, grind =] theorem transpose_snd (Λ : LusztigSymbol) : Λ.transpose.snd = Λ.fst := rfl

@[simp, grind =] theorem transpose_transpose (Λ : LusztigSymbol) :
    Λ.transpose.transpose = Λ := rfl

theorem transpose_involutive : Function.Involutive transpose := transpose_transpose

theorem transpose_injective : Function.Injective transpose := transpose_involutive.injective

theorem transpose_subset_transpose {Λ₁ Λ₂ : LusztigSymbol} :
    Λ₁.transpose ⊆ Λ₂.transpose ↔ Λ₁ ⊆ Λ₂ := by simp [and_comm]

@[simp] theorem transpose_sdiff (Λ₁ Λ₂ : LusztigSymbol) :
    (Λ₁ \ Λ₂).transpose = Λ₁.transpose \ Λ₂.transpose := rfl

@[simp] theorem transpose_union (Λ₁ Λ₂ : LusztigSymbol) :
    (Λ₁ ∪ Λ₂).transpose = Λ₁.transpose ∪ Λ₂.transpose := rfl

@[simp] theorem transpose_inter (Λ₁ Λ₂ : LusztigSymbol) :
    (Λ₁ ∩ Λ₂).transpose = Λ₁.transpose ∩ Λ₂.transpose := rfl

@[simp] theorem transpose_empty : (∅ : LusztigSymbol).transpose = ∅ := rfl

/-- A Lusztig symbol `Λ` is **degenerate** if $\Lambda^t = \Lambda$. -/
def IsDegenerate (Λ : LusztigSymbol) : Prop := Λ.transpose = Λ

theorem isDegenerate_def (Λ : LusztigSymbol) : Λ.IsDegenerate ↔ Λ.transpose = Λ := Iff.rfl

@[simp, grind =] theorem isDegenerate_iff {Λ : LusztigSymbol} :
    Λ.IsDegenerate ↔ Λ.fst = Λ.snd := by
  simp [IsDegenerate, LusztigSymbol.ext_iff, eq_comm]

/-- Decidability of degeneracy on Lusztig symbols. -/
instance instDecidablePredIsDegenerate : DecidablePred IsDegenerate :=
  fun Λ ↦ inferInstanceAs (Decidable (Λ.transpose = Λ))

/-- The **defect** $\mathrm{def}(\Lambda) = |A| - |B| \in \mathbb{Z}$ of a Lusztig symbol
$\Lambda = \binom{A}{B}$. -/
def defect (Λ : LusztigSymbol) : ℤ := (Λ.fst.card : ℤ) - (Λ.snd.card : ℤ)

theorem defect_def (Λ : LusztigSymbol) :
    Λ.defect = (Λ.fst.card : ℤ) - (Λ.snd.card : ℤ) := rfl

@[simp, grind =] theorem defect_transpose (Λ : LusztigSymbol) : Λ.transpose.defect = -Λ.defect := by
  rw [defect_def, defect_def, transpose_fst, transpose_snd]; ring

@[simp, grind =] theorem defect_empty : (∅ : LusztigSymbol).defect = 0 := rfl

/-- Every degenerate Lusztig symbol has defect $0$. -/
theorem defect_eq_zero_of_isDegenerate {Λ : LusztigSymbol} (h : Λ.IsDegenerate) :
    Λ.defect = 0 := by
  rw [isDegenerate_iff] at h
  rw [defect_def, h, sub_self]

/-- The rank shift $\lfloor (m_1 + m_2 - 1)^2 / 4 \rfloor \in \mathbb{N}$ associated with row
cardinalities $m_1, m_2 \in \mathbb{N}$. -/
def rankShift (m₁ m₂ : ℕ) : ℕ := ((((m₁ : ℤ) + m₂ - 1) ^ 2) / 4).toNat

theorem rankShift_def (m₁ m₂ : ℕ) :
    rankShift m₁ m₂ = ((((m₁ : ℤ) + m₂ - 1) ^ 2) / 4).toNat := rfl

/-- The defect shift $\lfloor d^2 / 4 \rfloor \in \mathbb{N}$ associated with defect
$d \in \mathbb{Z}$. -/
def defectShift (d : ℤ) : ℕ := (d ^ 2 / 4).toNat

theorem defectShift_def (d : ℤ) : defectShift d = (d ^ 2 / 4).toNat := rfl

@[simp, grind =] theorem defectShift_neg (d : ℤ) : defectShift (-d) = defectShift d := by
  simp [defectShift_def]

@[simp, grind =] theorem defectShift_zero : defectShift 0 = 0 := rfl

@[grind =] theorem rankShift_comm (m₁ m₂ : ℕ) : rankShift m₁ m₂ = rankShift m₂ m₁ := by
  rw [rankShift_def, rankShift_def, add_comm (m₁ : ℤ) (m₂ : ℤ)]

@[simp] theorem rankShift_zero_zero : rankShift 0 0 = 0 := rfl

private lemma int_ediv_four_toNat_eq_floor (k : ℤ) :
    ((k ^ 2 / 4).toNat : ℤ) = Int.floor (((k : ℚ) / 2) ^ 2) := by
  rw [Int.toNat_of_nonneg (Int.ediv_nonneg (sq_nonneg k) (by norm_num))]
  symm
  rw [Int.floor_eq_iff]
  have hq : ((k : ℚ) / 2) ^ 2 = ((k ^ 2 : ℤ) : ℚ) / 4 := by push_cast; ring
  rw [hq]
  have h1 : ((4 * (k ^ 2 / 4) : ℤ) : ℚ) ≤ ((k ^ 2 : ℤ) : ℚ) := by
    exact_mod_cast (by omega : 4 * (k ^ 2 / 4) ≤ k ^ 2)
  have h2 : ((k ^ 2 : ℤ) : ℚ) < ((4 * (k ^ 2 / 4 + 1) : ℤ) : ℚ) := by
    exact_mod_cast (by omega : k ^ 2 < 4 * (k ^ 2 / 4 + 1))
  push_cast at h1 h2 ⊢
  exact ⟨by linarith, by linarith⟩

/-- Exact rational floor equivalence for `LusztigSymbol.rankShift`:
`(rankShift m₁ m₂ : ℤ) = ⌊((m₁ + m₂ - 1) / 2)^2⌋`. -/
theorem rankShift_eq_floor (m₁ m₂ : ℕ) :
    (rankShift m₁ m₂ : ℤ) = Int.floor ((((m₁ : ℚ) + m₂ - 1) / 2) ^ 2) := by
  rw [rankShift_def]
  have h := int_ediv_four_toNat_eq_floor ((m₁ : ℤ) + m₂ - 1)
  push_cast at h ⊢
  exact h

/-- Exact rational floor equivalence for `LusztigSymbol.defectShift`:
`(defectShift d : ℤ) = ⌊(d / 2)^2⌋`. -/
theorem defectShift_eq_floor (d : ℤ) :
    (defectShift d : ℤ) = Int.floor (((d : ℚ) / 2) ^ 2) :=
  int_ediv_four_toNat_eq_floor d

private lemma two_mul_choose_two_int (m : ℕ) :
    2 * (m.choose 2 : ℤ) = (m : ℤ) * ((m : ℤ) - 1) := by
  have h2 : 2 * m.choose 2 = m * (m - 1) := by
    rw [Nat.choose_two_right]
    rcases Nat.even_mul_pred_self m with ⟨k, hk⟩
    omega
  rcases m with _ | m
  · simp
  · have hcast : ((m + 1 - 1 : ℕ) : ℤ) = ((m + 1 : ℕ) : ℤ) - 1 := by omega
    rw [← hcast]
    exact_mod_cast h2

/-- Decomposition of binomial shifts:
`rankShift m₁ m₂ + defectShift (m₁ - m₂) = m₁.choose 2 + m₂.choose 2`. -/
theorem rankShift_add_defectShift (m₁ m₂ : ℕ) :
    rankShift m₁ m₂ + defectShift ((m₁ : ℤ) - m₂) = m₁.choose 2 + m₂.choose 2 := by
  rw [rankShift_def, defectShift_def]
  zify
  set s : ℤ := (m₁ : ℤ) + m₂ - 1
  set d : ℤ := (m₁ : ℤ) - m₂
  rw [Int.toNat_of_nonneg (Int.ediv_nonneg (sq_nonneg s) (by norm_num)),
    Int.toNat_of_nonneg (Int.ediv_nonneg (sq_nonneg d) (by norm_num))]
  have hmul : 4 * (s ^ 2 / 4 + d ^ 2 / 4) = s ^ 2 + d ^ 2 - 1 := by
    rcases Int.even_or_odd s with ⟨q, hq⟩ | ⟨q, hq⟩
    · have hd : d = 2 * ((m₁ : ℤ) - q - 1) + 1 := by dsimp [s, d] at hq ⊢; omega
      rw [hq, hd]; ring_nf; omega
    · have hd : d = 2 * ((m₁ : ℤ) - q - 1) := by dsimp [s, d] at hq ⊢; omega
      rw [hq, hd]; ring_nf; omega
  have hpol : s ^ 2 + d ^ 2 - 1 =
      2 * ((m₁ : ℤ) * ((m₁ : ℤ) - 1)) + 2 * ((m₂ : ℤ) * ((m₂ : ℤ) - 1)) := by
    dsimp [s, d]; ring
  rw [← two_mul_choose_two_int m₁, ← two_mul_choose_two_int m₂] at hpol
  omega

/-- The rank shift of `(A.card, B.card)` is bounded above by `∑ a ∈ A, a + ∑ b ∈ B, b`. -/
theorem rankShift_le_sum (A B : Finset ℕ) :
    rankShift A.card B.card ≤ ∑ a ∈ A, a + ∑ b ∈ B, b :=
  calc
    rankShift A.card B.card
        ≤ rankShift A.card B.card + defectShift ((A.card : ℤ) - B.card) := Nat.le_add_right _ _
    _ = A.card.choose 2 + B.card.choose 2 := rankShift_add_defectShift A.card B.card
    _ ≤ ∑ a ∈ A, a + ∑ b ∈ B, b :=
        Nat.add_le_add (Finset.choose_two_card_le_sum A) (Finset.choose_two_card_le_sum B)

/-- The **rank** $\mathrm{rk}(\Lambda) = \sum_{a \in A} a + \sum_{b \in B} b -
\lfloor (|A| + |B| - 1)^2 / 4 \rfloor \in \mathbb{N}$ of a Lusztig symbol
$\Lambda = \binom{A}{B}$. -/
def rank (Λ : LusztigSymbol) : ℕ :=
  (∑ a ∈ Λ.fst, a + ∑ b ∈ Λ.snd, b) - rankShift Λ.fst.card Λ.snd.card

theorem rank_def (Λ : LusztigSymbol) :
    Λ.rank = (∑ a ∈ Λ.fst, a + ∑ b ∈ Λ.snd, b) - rankShift Λ.fst.card Λ.snd.card := rfl

/-- Inversion decomposition of the rank:
`Λ.rank = Λ.fst.invCount + Λ.snd.invCount + defectShift Λ.defect`. -/
theorem rank_eq_invCount_add (Λ : LusztigSymbol) :
    Λ.rank = Λ.fst.invCount + Λ.snd.invCount + defectShift Λ.defect := by
  rw [rank_def, ← Finset.invCount_add_choose_two Λ.fst, ← Finset.invCount_add_choose_two Λ.snd]
  have h := rankShift_add_defectShift Λ.fst.card Λ.snd.card
  rw [← defect_def] at h
  omega

/-- For every Lusztig symbol `Λ`, `defectShift Λ.defect ≤ Λ.rank`. -/
theorem defectShift_le_rank (Λ : LusztigSymbol) : defectShift Λ.defect ≤ Λ.rank := by
  rw [rank_eq_invCount_add]
  exact Nat.le_add_left _ _

@[simp, grind =]
theorem rank_transpose (Λ : LusztigSymbol) : Λ.transpose.rank = Λ.rank := by
  rw [rank_def, rank_def, transpose_fst, transpose_snd, add_comm (∑ b ∈ Λ.snd, b), rankShift_comm]

@[simp, grind =]
theorem rank_empty : (∅ : LusztigSymbol).rank = 0 := by
  simp [rank_eq_invCount_add]

/-! ### 3. Similarity, canonical reduction, and `LusztigSymbolClass` -/

/-- The elementary shift operation on a Lusztig symbol $\binom{A}{B}$, producing
$\binom{\{0\} \cup (A + 1)}{\{0\} \cup (B + 1)}$. -/
def shift (Λ : LusztigSymbol) : LusztigSymbol :=
  ⟨insert 0 (Λ.fst.image (· + 1)), insert 0 (Λ.snd.image (· + 1))⟩

theorem shift_def (Λ : LusztigSymbol) :
    Λ.shift = ⟨insert 0 (Λ.fst.image (· + 1)), insert 0 (Λ.snd.image (· + 1))⟩ := rfl

@[simp, grind =] theorem shift_fst (Λ : LusztigSymbol) :
    Λ.shift.fst = insert 0 (Λ.fst.image (· + 1)) := rfl

@[simp, grind =] theorem shift_snd (Λ : LusztigSymbol) :
    Λ.shift.snd = insert 0 (Λ.snd.image (· + 1)) := rfl

private lemma zero_notMem_image_succ (B : Finset ℕ) : 0 ∉ B.image (· + 1) := by simp

private lemma image_succ_erase_zero (B : Finset ℕ) :
    ((insert 0 (B.image (· + 1))).erase 0).image (· - 1) = B := by
  ext x
  simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_insert]
  constructor
  · rintro ⟨y, ⟨hy0, rfl | ⟨z, hz, rfl⟩⟩, rfl⟩
    · exact absurd rfl hy0
    · simpa using hz
  · intro hx
    exact ⟨x + 1, ⟨Nat.succ_ne_zero x, Or.inr ⟨x, hx, rfl⟩⟩, Nat.succ_sub_one x⟩

private lemma invCount_insert_zero_image_succ (B : Finset ℕ) :
    (insert 0 (B.image (· + 1))).invCount = B.invCount := by
  rw [← YoungDiagram.card_ofBetaSet_eq_invCount,
    YoungDiagram.ofBetaSet_insert_zero_image_succ, YoungDiagram.card_ofBetaSet_eq_invCount]

/-- `LusztigSymbol.shift` is injective. -/
theorem shift_injective : Function.Injective shift := by
  intro Λ₁ Λ₂ h
  have hfst := congrArg (fun S : LusztigSymbol ↦ (S.fst.erase 0).image (· - 1)) h
  have hsnd := congrArg (fun S : LusztigSymbol ↦ (S.snd.erase 0).image (· - 1)) h
  dsimp only [shift_fst, shift_snd] at hfst hsnd
  rw [image_succ_erase_zero, image_succ_erase_zero] at hfst hsnd
  exact LusztigSymbol.ext hfst hsnd

@[simp, grind =]
theorem defect_shift (Λ : LusztigSymbol) : Λ.shift.defect = Λ.defect := by
  rw [defect_def, defect_def, shift_fst, shift_snd,
    Finset.card_insert_of_notMem (zero_notMem_image_succ Λ.fst),
    Finset.card_insert_of_notMem (zero_notMem_image_succ Λ.snd),
    Finset.card_image_of_injective _ Nat.succ_injective,
    Finset.card_image_of_injective _ Nat.succ_injective]
  omega

@[simp, grind =]
theorem rank_shift (Λ : LusztigSymbol) : Λ.shift.rank = Λ.rank := by
  rw [rank_eq_invCount_add, rank_eq_invCount_add, shift_fst, shift_snd,
    invCount_insert_zero_image_succ, invCount_insert_zero_image_succ, defect_shift]

@[simp, grind =]
theorem shift_transpose (Λ : LusztigSymbol) : Λ.transpose.shift = Λ.shift.transpose := rfl

/-- Zero belongs to both rows of `Λ.shift`. -/
theorem zero_mem_shift (Λ : LusztigSymbol) : 0 ∈ Λ.shift.fst ∧ 0 ∈ Λ.shift.snd :=
  ⟨Finset.mem_insert_self 0 _, Finset.mem_insert_self 0 _⟩

/-- A Lusztig symbol `Λ` is **reduced** if $0$ does not simultaneously belong to both rows
`Λ.fst` and `Λ.snd`. -/
def IsReduced (Λ : LusztigSymbol) : Prop := ¬ (0 ∈ Λ.fst ∧ 0 ∈ Λ.snd)

theorem isReduced_def (Λ : LusztigSymbol) :
    Λ.IsReduced ↔ ¬ (0 ∈ Λ.fst ∧ 0 ∈ Λ.snd) := Iff.rfl

theorem isReduced_iff {Λ : LusztigSymbol} :
    Λ.IsReduced ↔ ¬ (0 ∈ Λ.fst ∧ 0 ∈ Λ.snd) := Iff.rfl

/-- Decidability of reducedness for Lusztig symbols. -/
instance instDecidablePredIsReduced : DecidablePred IsReduced :=
  fun Λ ↦ inferInstanceAs (Decidable (¬ (0 ∈ Λ.fst ∧ 0 ∈ Λ.snd)))

@[simp] theorem isReduced_empty : (∅ : LusztigSymbol).IsReduced := by simp [isReduced_iff]

@[simp] theorem isReduced_transpose {Λ : LusztigSymbol} :
    Λ.transpose.IsReduced ↔ Λ.IsReduced := by simp [isReduced_iff, and_comm]

/-- Canonical reduction map `Λ.reduce`, recursively stripping `(0, 0)` and decrementing all
remaining entries by $1$ while `0 ∈ Λ.fst ∧ 0 ∈ Λ.snd`. -/
def reduce (Λ : LusztigSymbol) : LusztigSymbol :=
  if h : 0 ∈ Λ.fst ∧ 0 ∈ Λ.snd then
    reduce ⟨(Λ.fst.erase 0).image (· - 1), (Λ.snd.erase 0).image (· - 1)⟩
  else Λ
termination_by Λ.fst.card
decreasing_by
  exact Finset.card_image_le.trans_lt (Finset.card_erase_lt_of_mem h.1)

private lemma shift_unShift_eq_self {Λ : LusztigSymbol} (h : 0 ∈ Λ.fst ∧ 0 ∈ Λ.snd) :
    (⟨(Λ.fst.erase 0).image (· - 1), (Λ.snd.erase 0).image (· - 1)⟩ : LusztigSymbol).shift = Λ := by
  have helper (B : Finset ℕ) (h0 : 0 ∈ B) :
      insert 0 (((B.erase 0).image (· - 1)).image (· + 1)) = B := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_erase]
    constructor
    · rintro (rfl | ⟨y, ⟨z, ⟨hz0, hzB⟩, rfl⟩, rfl⟩)
      · exact h0
      · have heq : z - 1 + 1 = z := Nat.sub_add_cancel (Nat.pos_of_ne_zero hz0)
        rwa [heq]
    · intro hxB
      rcases eq_or_ne x 0 with rfl | hx0
      · exact Or.inl rfl
      · right
        exact ⟨x - 1, ⟨x, ⟨hx0, hxB⟩, rfl⟩, Nat.sub_add_cancel (Nat.pos_of_ne_zero hx0)⟩
  exact LusztigSymbol.ext (helper Λ.fst h.1) (helper Λ.snd h.2)

/-- Every reduced Lusztig symbol is fixed by `LusztigSymbol.reduce`. -/
theorem reduce_eq_self_of_isReduced {Λ : LusztigSymbol} (h : Λ.IsReduced) : Λ.reduce = Λ := by
  rw [reduce]
  split_ifs with hmem
  · exact absurd hmem h
  · rfl

/-- `Λ.reduce` is always reduced. -/
@[simp]
theorem isReduced_reduce (Λ : LusztigSymbol) : Λ.reduce.IsReduced := by
  fun_induction reduce Λ with
  | case1 Λ h ih => exact ih
  | case2 Λ h => exact h

/-- `LusztigSymbol.reduce` absorbs `LusztigSymbol.shift`. -/
@[simp, grind =]
theorem reduce_shift (Λ : LusztigSymbol) : Λ.shift.reduce = Λ.reduce := by
  rw [reduce]
  split_ifs with hmem
  · congr 1
    exact LusztigSymbol.ext (image_succ_erase_zero Λ.fst) (image_succ_erase_zero Λ.snd)
  · exact absurd (zero_mem_shift Λ) hmem

/-- **Similarity relation** on Lusztig symbols: the equivalence relation generated by
`b = a.shift`. -/
def Similar (Λ₁ Λ₂ : LusztigSymbol) : Prop :=
  Relation.EqvGen (fun a b ↦ b = a.shift) Λ₁ Λ₂

theorem similar_def (Λ₁ Λ₂ : LusztigSymbol) :
    Similar Λ₁ Λ₂ ↔ Relation.EqvGen (fun a b ↦ b = a.shift) Λ₁ Λ₂ := Iff.rfl

/-- Every symbol is similar to its shift. -/
theorem similar_shift (Λ : LusztigSymbol) : Similar Λ Λ.shift :=
  Relation.EqvGen.rel _ _ rfl

/-- Every symbol `Λ` is similar to its canonical reduction `Λ.reduce`. -/
theorem similar_reduce (Λ : LusztigSymbol) : Similar Λ.reduce Λ := by
  fun_induction reduce Λ with
  | case1 Λ h ih =>
    have hshift : Similar
        ⟨(Λ.fst.erase 0).image (· - 1), (Λ.snd.erase 0).image (· - 1)⟩ Λ := by
      simpa only [shift_unShift_eq_self h] using
        similar_shift ⟨(Λ.fst.erase 0).image (· - 1), (Λ.snd.erase 0).image (· - 1)⟩
    exact Relation.EqvGen.trans _ _ _ ih hshift
  | case2 Λ h => exact Relation.EqvGen.refl Λ

/-- Two Lusztig symbols are similar if and only if they have the same canonical reduction. -/
theorem similar_iff_reduce_eq {Λ₁ Λ₂ : LusztigSymbol} :
    Similar Λ₁ Λ₂ ↔ Λ₁.reduce = Λ₂.reduce := by
  constructor
  · intro h
    induction h with
    | rel a b hab => rw [hab, reduce_shift]
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  · intro h
    exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (similar_reduce Λ₁))
      (h ▸ similar_reduce Λ₂)

/-- Similar Lusztig symbols have equal ranks. -/
theorem Similar.rank {Λ₁ Λ₂ : LusztigSymbol} (h : Similar Λ₁ Λ₂) : Λ₁.rank = Λ₂.rank := by
  induction h with
  | rel a b hab => rw [hab, rank_shift]
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Similar Lusztig symbols have equal defects. -/
theorem Similar.defect {Λ₁ Λ₂ : LusztigSymbol} (h : Similar Λ₁ Λ₂) : Λ₁.defect = Λ₂.defect := by
  induction h with
  | rel a b hab => rw [hab, defect_shift]
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Transposition preserves similarity of Lusztig symbols. -/
theorem Similar.transpose {Λ₁ Λ₂ : LusztigSymbol} (h : Similar Λ₁ Λ₂) :
    Similar Λ₁.transpose Λ₂.transpose := by
  induction h with
  | rel a b hab => rw [hab, ← shift_transpose]; exact similar_shift _
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

/-- Similarity preserves degeneracy of Lusztig symbols. -/
theorem Similar.isDegenerate_iff {Λ₁ Λ₂ : LusztigSymbol} (h : Similar Λ₁ Λ₂) :
    Λ₁.IsDegenerate ↔ Λ₂.IsDegenerate := by
  induction h with
  | rel a b hab =>
    rw [hab, isDegenerate_def, isDegenerate_def, ← shift_transpose]
    exact shift_injective.eq_iff.symm
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Similar Lusztig symbols reconstruct the same first Young diagram via
`YoungDiagram.ofBetaSet`. -/
theorem Similar.ofBetaSet_fst {Λ₁ Λ₂ : LusztigSymbol} (h : Similar Λ₁ Λ₂) :
    YoungDiagram.ofBetaSet Λ₁.fst = YoungDiagram.ofBetaSet Λ₂.fst := by
  induction h with
  | rel a b hab => rw [hab, shift_fst, YoungDiagram.ofBetaSet_insert_zero_image_succ]
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Similar Lusztig symbols reconstruct the same second Young diagram via
`YoungDiagram.ofBetaSet`. -/
theorem Similar.ofBetaSet_snd {Λ₁ Λ₂ : LusztigSymbol} (h : Similar Λ₁ Λ₂) :
    YoungDiagram.ofBetaSet Λ₁.snd = YoungDiagram.ofBetaSet Λ₂.snd := by
  induction h with
  | rel a b hab => rw [hab, shift_snd, YoungDiagram.ofBetaSet_insert_zero_image_succ]
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

@[simp, grind =] theorem rank_reduce (Λ : LusztigSymbol) : Λ.reduce.rank = Λ.rank :=
  (similar_reduce Λ).rank

@[simp, grind =] theorem defect_reduce (Λ : LusztigSymbol) : Λ.reduce.defect = Λ.defect :=
  (similar_reduce Λ).defect

@[simp, grind =]
theorem reduce_transpose (Λ : LusztigSymbol) : Λ.transpose.reduce = Λ.reduce.transpose := by
  have hsim : Similar Λ.transpose Λ.reduce.transpose :=
    Similar.transpose (Relation.EqvGen.symm _ _ (similar_reduce Λ))
  rw [similar_iff_reduce_eq.mp hsim]
  exact reduce_eq_self_of_isReduced (isReduced_transpose.mpr (isReduced_reduce Λ))

theorem isDegenerate_reduce (Λ : LusztigSymbol) : Λ.reduce.IsDegenerate ↔ Λ.IsDegenerate :=
  (similar_reduce Λ).isDegenerate_iff

/-- Decidability of the similarity relation on Lusztig symbols. -/
instance instDecidableRelSimilar : DecidableRel Similar :=
  fun Λ₁ Λ₂ ↦ decidable_of_iff (Λ₁.reduce = Λ₂.reduce) similar_iff_reduce_eq.symm

/-- Canonical `Setoid` on `LusztigSymbol` induced by `LusztigSymbol.Similar`. -/
instance instSetoid : Setoid LusztigSymbol where
  r := Similar
  iseqv := Relation.EqvGen.equivalence _

end LusztigSymbol

/-- The type of **similarity classes of Lusztig symbols**, defined as the quotient of
`LusztigSymbol` by `LusztigSymbol.instSetoid`. -/
abbrev LusztigSymbolClass : Type := Quotient LusztigSymbol.instSetoid

namespace LusztigSymbolClass

/-- Decidable equality on similarity classes of Lusztig symbols. -/
instance instDecidableEq : DecidableEq LusztigSymbolClass :=
  @Quotient.decidableEq _ LusztigSymbol.instSetoid fun a b ↦
    decidable_of_iff (a.reduce = b.reduce) LusztigSymbol.similar_iff_reduce_eq.symm

/-- Canonical reduced representative `c.rep` of a similarity class `c`. -/
def rep (c : LusztigSymbolClass) : LusztigSymbol :=
  Quotient.lift LusztigSymbol.reduce
    (fun _ _ h ↦ LusztigSymbol.similar_iff_reduce_eq.mp h) c

theorem rep_def (c : LusztigSymbolClass) :
    c.rep = Quotient.lift LusztigSymbol.reduce
      (fun _ _ h ↦ LusztigSymbol.similar_iff_reduce_eq.mp h) c := rfl

@[simp, grind =]
theorem rep_mk (Λ : LusztigSymbol) : rep (⟦Λ⟧ : LusztigSymbolClass) = Λ.reduce := rfl

@[simp, grind =]
theorem mk_rep (c : LusztigSymbolClass) : (⟦c.rep⟧ : LusztigSymbolClass) = c := by
  induction c using Quotient.ind
  exact Quotient.sound (LusztigSymbol.similar_reduce _)

@[simp]
theorem isReduced_rep (c : LusztigSymbolClass) : c.rep.IsReduced := by
  induction c using Quotient.ind
  exact LusztigSymbol.isReduced_reduce _

/-- On a reduced symbol `Λ`, `rep ⟦Λ⟧ = Λ`. -/
theorem rep_mk_of_isReduced {Λ : LusztigSymbol} (h : Λ.IsReduced) :
    rep (⟦Λ⟧ : LusztigSymbolClass) = Λ :=
  LusztigSymbol.reduce_eq_self_of_isReduced h

/-- `LusztigSymbolClass.rep` is injective. -/
theorem rep_injective : Function.Injective rep :=
  fun c₁ c₂ h ↦ by rw [← mk_rep c₁, ← mk_rep c₂, h]

/-- The **rank** of a similarity class of Lusztig symbols. -/
def rank (c : LusztigSymbolClass) : ℕ :=
  Quotient.lift LusztigSymbol.rank (fun _ _ (h : LusztigSymbol.Similar _ _) ↦ h.rank) c

theorem rank_def (c : LusztigSymbolClass) :
    c.rank = Quotient.lift LusztigSymbol.rank
      (fun _ _ (h : LusztigSymbol.Similar _ _) ↦ h.rank) c := rfl

@[simp, grind =]
theorem rank_mk (Λ : LusztigSymbol) : rank (⟦Λ⟧ : LusztigSymbolClass) = Λ.rank := rfl

/-- The rank of `c` agrees with the rank of its canonical reduced representative `c.rep`. -/
theorem rank_rep (c : LusztigSymbolClass) : c.rep.rank = c.rank := by
  induction c using Quotient.ind
  exact LusztigSymbol.rank_reduce _

/-- The **defect** of a similarity class of Lusztig symbols. -/
def defect (c : LusztigSymbolClass) : ℤ :=
  Quotient.lift LusztigSymbol.defect (fun _ _ (h : LusztigSymbol.Similar _ _) ↦ h.defect) c

theorem defect_def (c : LusztigSymbolClass) :
    c.defect = Quotient.lift LusztigSymbol.defect
      (fun _ _ (h : LusztigSymbol.Similar _ _) ↦ h.defect) c := rfl

@[simp, grind =]
theorem defect_mk (Λ : LusztigSymbol) : defect (⟦Λ⟧ : LusztigSymbolClass) = Λ.defect := rfl

/-- The defect of `c` agrees with the defect of its canonical reduced representative `c.rep`. -/
theorem defect_rep (c : LusztigSymbolClass) : c.rep.defect = c.defect := by
  induction c using Quotient.ind
  exact LusztigSymbol.defect_reduce _

/-- For every similarity class `c`, `defectShift c.defect ≤ c.rank`. -/
theorem defectShift_le_rank (c : LusztigSymbolClass) :
    LusztigSymbol.defectShift c.defect ≤ c.rank := by
  induction c using Quotient.ind
  exact LusztigSymbol.defectShift_le_rank _

/-- The **transpose** of a similarity class of Lusztig symbols. -/
def transpose (c : LusztigSymbolClass) : LusztigSymbolClass :=
  Quotient.map LusztigSymbol.transpose
    (fun _ _ (h : LusztigSymbol.Similar _ _) ↦ h.transpose) c

theorem transpose_def (c : LusztigSymbolClass) :
    c.transpose = Quotient.map LusztigSymbol.transpose
      (fun _ _ (h : LusztigSymbol.Similar _ _) ↦ h.transpose) c := rfl

@[simp, grind =]
theorem transpose_mk (Λ : LusztigSymbol) :
    transpose (⟦Λ⟧ : LusztigSymbolClass) = ⟦Λ.transpose⟧ := rfl

@[simp, grind =]
theorem transpose_transpose (c : LusztigSymbolClass) : c.transpose.transpose = c := by
  induction c using Quotient.ind
  exact Quotient.sound (by simp)

theorem transpose_involutive : Function.Involutive transpose := transpose_transpose

theorem transpose_injective : Function.Injective transpose := transpose_involutive.injective

@[simp, grind =]
theorem rank_transpose (c : LusztigSymbolClass) : c.transpose.rank = c.rank := by
  induction c using Quotient.ind
  exact LusztigSymbol.rank_transpose _

@[simp, grind =]
theorem defect_transpose (c : LusztigSymbolClass) : c.transpose.defect = -c.defect := by
  induction c using Quotient.ind
  exact LusztigSymbol.defect_transpose _

/-- The canonical reduced representative of `c.transpose` is `c.rep.transpose`. -/
theorem rep_transpose (c : LusztigSymbolClass) : c.transpose.rep = c.rep.transpose := by
  induction c using Quotient.ind
  exact LusztigSymbol.reduce_transpose _

/-- A similarity class `c` is **degenerate** if `c.transpose = c`. -/
def IsDegenerate (c : LusztigSymbolClass) : Prop := c.transpose = c

theorem isDegenerate_def (c : LusztigSymbolClass) : c.IsDegenerate ↔ c.transpose = c := Iff.rfl

@[simp, grind =]
theorem isDegenerate_mk {Λ : LusztigSymbol} :
    IsDegenerate (⟦Λ⟧ : LusztigSymbolClass) ↔ Λ.IsDegenerate := by
  rw [isDegenerate_def, transpose_mk, Quotient.eq]
  change LusztigSymbol.Similar Λ.transpose Λ ↔ Λ.IsDegenerate
  rw [LusztigSymbol.similar_iff_reduce_eq, LusztigSymbol.reduce_transpose,
    ← LusztigSymbol.isDegenerate_def, LusztigSymbol.isDegenerate_reduce]

/-- A similarity class `c` is degenerate if and only if its canonical reduced representative
`c.rep` is degenerate. -/
theorem isDegenerate_rep_iff {c : LusztigSymbolClass} : c.rep.IsDegenerate ↔ c.IsDegenerate := by
  induction c using Quotient.ind
  rw [rep_mk, LusztigSymbol.isDegenerate_reduce, isDegenerate_mk]

/-- Every degenerate similarity class has defect $0$. -/
theorem defect_eq_zero_of_isDegenerate {c : LusztigSymbolClass} (h : c.IsDegenerate) :
    c.defect = 0 := by
  rw [← defect_rep, LusztigSymbol.defect_eq_zero_of_isDegenerate (isDegenerate_rep_iff.mpr h)]

/-- Decidability of degeneracy on similarity classes. -/
instance instDecidablePredIsDegenerate : DecidablePred IsDegenerate :=
  fun c ↦ inferInstanceAs (Decidable (c.transpose = c))

end LusztigSymbolClass

/-! ### 4. Symbol families $\Phi_{n,d}, \Phi_n^+, \Phi_n^-, \Phi_n$ and the $\Upsilon$ bijection -/

namespace LusztigSymbol

/-- Canonical reduced Lusztig symbol of defect `d` constructed from a pair of Young diagrams
`(μ, ν)` by padding `μ` to `max (μ.colLen 0) (ν.colLen 0 + d)` and `ν` to
`max (ν.colLen 0) (μ.colLen 0 - d)`. -/
def ofDiagramPair (d : ℤ) (μ ν : YoungDiagram) : LusztigSymbol where
  fst := μ.paddedBetaSet (max (μ.colLen 0 : ℤ) ((ν.colLen 0 : ℤ) + d)).toNat
  snd := ν.paddedBetaSet (max (ν.colLen 0 : ℤ) ((μ.colLen 0 : ℤ) - d)).toNat

theorem ofDiagramPair_def (d : ℤ) (μ ν : YoungDiagram) :
    ofDiagramPair d μ ν =
      ⟨μ.paddedBetaSet (max (μ.colLen 0 : ℤ) ((ν.colLen 0 : ℤ) + d)).toNat,
       ν.paddedBetaSet (max (ν.colLen 0 : ℤ) ((μ.colLen 0 : ℤ) - d)).toNat⟩ := rfl

private lemma colLen_le_fst_pad (d : ℤ) (μ ν : YoungDiagram) :
    μ.colLen 0 ≤ (max (μ.colLen 0 : ℤ) ((ν.colLen 0 : ℤ) + d)).toNat := by
  have h : ((max (μ.colLen 0 : ℤ) ((ν.colLen 0 : ℤ) + d)).toNat : ℤ) =
      max (μ.colLen 0 : ℤ) ((ν.colLen 0 : ℤ) + d) :=
    Int.toNat_of_nonneg (le_max_of_le_left (Nat.cast_nonneg _))
  have hle : (μ.colLen 0 : ℤ) ≤ max (μ.colLen 0 : ℤ) ((ν.colLen 0 : ℤ) + d) := le_max_left _ _
  omega

private lemma colLen_le_snd_pad (d : ℤ) (μ ν : YoungDiagram) :
    ν.colLen 0 ≤ (max (ν.colLen 0 : ℤ) ((μ.colLen 0 : ℤ) - d)).toNat := by
  have h : ((max (ν.colLen 0 : ℤ) ((μ.colLen 0 : ℤ) - d)).toNat : ℤ) =
      max (ν.colLen 0 : ℤ) ((μ.colLen 0 : ℤ) - d) :=
    Int.toNat_of_nonneg (le_max_of_le_left (Nat.cast_nonneg _))
  have hle : (ν.colLen 0 : ℤ) ≤ max (ν.colLen 0 : ℤ) ((μ.colLen 0 : ℤ) - d) := le_max_left _ _
  omega

private lemma fst_pad_sub_snd_pad (d : ℤ) (μ ν : YoungDiagram) :
    ((max (μ.colLen 0 : ℤ) ((ν.colLen 0 : ℤ) + d)).toNat : ℤ) -
      ((max (ν.colLen 0 : ℤ) ((μ.colLen 0 : ℤ) - d)).toNat : ℤ) = d := by
  rw [Int.toNat_of_nonneg (le_max_of_le_left (Nat.cast_nonneg _)),
    Int.toNat_of_nonneg (le_max_of_le_left (Nat.cast_nonneg _))]
  omega

/-- `LusztigSymbol.ofDiagramPair d μ ν` is always reduced. -/
theorem isReduced_ofDiagramPair (d : ℤ) (μ ν : YoungDiagram) :
    (ofDiagramPair d μ ν).IsReduced := by
  rw [isReduced_iff, ofDiagramPair_def]
  dsimp only
  rw [YoungDiagram.zero_mem_paddedBetaSet_iff (colLen_le_fst_pad d μ ν),
    YoungDiagram.zero_mem_paddedBetaSet_iff (colLen_le_snd_pad d μ ν)]
  have h1 : ((max (μ.colLen 0 : ℤ) ((ν.colLen 0 : ℤ) + d)).toNat : ℤ) =
      max (μ.colLen 0 : ℤ) ((ν.colLen 0 : ℤ) + d) :=
    Int.toNat_of_nonneg (le_max_of_le_left (Nat.cast_nonneg _))
  have h2 : ((max (ν.colLen 0 : ℤ) ((μ.colLen 0 : ℤ) - d)).toNat : ℤ) =
      max (ν.colLen 0 : ℤ) ((μ.colLen 0 : ℤ) - d) :=
    Int.toNat_of_nonneg (le_max_of_le_left (Nat.cast_nonneg _))
  omega

@[simp, grind =]
theorem defect_ofDiagramPair (d : ℤ) (μ ν : YoungDiagram) :
    (ofDiagramPair d μ ν).defect = d := by
  rw [defect_def, ofDiagramPair_def]
  dsimp only
  rw [YoungDiagram.card_paddedBetaSet, YoungDiagram.card_paddedBetaSet, fst_pad_sub_snd_pad]

@[simp, grind =]
theorem rank_ofDiagramPair (d : ℤ) (μ ν : YoungDiagram) :
    (ofDiagramPair d μ ν).rank = μ.card + ν.card + defectShift d := by
  rw [rank_eq_invCount_add, defect_ofDiagramPair, ofDiagramPair_def]
  dsimp only
  rw [YoungDiagram.invCount_paddedBetaSet (colLen_le_fst_pad d μ ν),
    YoungDiagram.invCount_paddedBetaSet (colLen_le_snd_pad d μ ν)]

@[simp, grind =]
theorem ofBetaSet_fst_ofDiagramPair (d : ℤ) (μ ν : YoungDiagram) :
    YoungDiagram.ofBetaSet (ofDiagramPair d μ ν).fst = μ := by
  rw [ofDiagramPair_def]
  exact YoungDiagram.ofBetaSet_paddedBetaSet (colLen_le_fst_pad d μ ν)

@[simp, grind =]
theorem ofBetaSet_snd_ofDiagramPair (d : ℤ) (μ ν : YoungDiagram) :
    YoungDiagram.ofBetaSet (ofDiagramPair d μ ν).snd = ν := by
  rw [ofDiagramPair_def]
  exact YoungDiagram.ofBetaSet_paddedBetaSet (colLen_le_snd_pad d μ ν)

/-- Every reduced symbol `Λ` is recovered by `ofDiagramPair Λ.defect` applied to the Young
diagrams reconstructed from `Λ.fst` and `Λ.snd`. -/
theorem ofDiagramPair_ofBetaSet_of_isReduced {Λ : LusztigSymbol} (h : Λ.IsReduced) :
    ofDiagramPair Λ.defect (YoungDiagram.ofBetaSet Λ.fst) (YoungDiagram.ofBetaSet Λ.snd) =
      Λ := by
  set μ := YoungDiagram.ofBetaSet Λ.fst
  set ν := YoungDiagram.ofBetaSet Λ.snd
  have hμ : μ.colLen 0 ≤ Λ.fst.card := YoungDiagram.colLen_zero_ofBetaSet_le Λ.fst
  have hν : ν.colLen 0 ≤ Λ.snd.card := YoungDiagram.colLen_zero_ofBetaSet_le Λ.snd
  have hz₁ : 0 ∈ Λ.fst ↔ μ.colLen 0 < Λ.fst.card := by
    rw [← YoungDiagram.zero_mem_paddedBetaSet_iff hμ, YoungDiagram.paddedBetaSet_ofBetaSet]
  have hz₂ : 0 ∈ Λ.snd ↔ ν.colLen 0 < Λ.snd.card := by
    rw [← YoungDiagram.zero_mem_paddedBetaSet_iff hν, YoungDiagram.paddedBetaSet_ofBetaSet]
  have h1 : ((max (μ.colLen 0 : ℤ) ((ν.colLen 0 : ℤ) + Λ.defect)).toNat : ℤ) =
      max (μ.colLen 0 : ℤ) ((ν.colLen 0 : ℤ) + Λ.defect) :=
    Int.toNat_of_nonneg (le_max_of_le_left (Nat.cast_nonneg _))
  have h2 : ((max (ν.colLen 0 : ℤ) ((μ.colLen 0 : ℤ) - Λ.defect)).toNat : ℤ) =
      max (ν.colLen 0 : ℤ) ((μ.colLen 0 : ℤ) - Λ.defect) :=
    Int.toNat_of_nonneg (le_max_of_le_left (Nat.cast_nonneg _))
  rw [isReduced_iff] at h
  have hnot : ¬ (μ.colLen 0 < Λ.fst.card ∧ ν.colLen 0 < Λ.snd.card) := by
    rwa [← hz₁, ← hz₂]
  have hm₁ : (max (μ.colLen 0 : ℤ) ((ν.colLen 0 : ℤ) + Λ.defect)).toNat = Λ.fst.card := by
    zify; rw [h1, defect_def]; omega
  have hm₂ : (max (ν.colLen 0 : ℤ) ((μ.colLen 0 : ℤ) - Λ.defect)).toNat = Λ.snd.card := by
    zify; rw [h2, defect_def]; omega
  rw [ofDiagramPair_def, hm₁, hm₂]
  exact LusztigSymbol.ext
    (YoungDiagram.paddedBetaSet_ofBetaSet Λ.fst)
    (YoungDiagram.paddedBetaSet_ofBetaSet Λ.snd)

/-- Transposing `ofDiagramPair d μ ν` negates `d` and swaps `μ` and `ν`. -/
theorem ofDiagramPair_transpose (d : ℤ) (μ ν : YoungDiagram) :
    (ofDiagramPair d μ ν).transpose = ofDiagramPair (-d) ν μ := by
  rw [transpose_def, ofDiagramPair_def, ofDiagramPair_def]
  simp [sub_eq_add_neg]

end LusztigSymbol

namespace LusztigSymbolClass

/-- The set $\Phi_{n, d}$ of similarity classes of Lusztig symbols of rank `n` and defect `d`. -/
def phi (n : ℕ) (d : ℤ) : Set LusztigSymbolClass := {c | c.rank = n ∧ c.defect = d}

/-- The set $\Phi_n^+$ of similarity classes of rank `n` and defect congruent to $0 \pmod 4$. -/
def phiPlus (n : ℕ) : Set LusztigSymbolClass := {c | c.rank = n ∧ c.defect ≡ 0 [ZMOD 4]}

/-- The set $\Phi_n^-$ of similarity classes of rank `n` and defect congruent to $2 \pmod 4$. -/
def phiMinus (n : ℕ) : Set LusztigSymbolClass := {c | c.rank = n ∧ c.defect ≡ 2 [ZMOD 4]}

/-- The set $\Phi_n$ of similarity classes of rank `n` and even defect. -/
def phiEven (n : ℕ) : Set LusztigSymbolClass := {c | c.rank = n ∧ Even c.defect}

theorem phi_def (n : ℕ) (d : ℤ) : phi n d = {c | c.rank = n ∧ c.defect = d} := rfl

theorem phiPlus_def (n : ℕ) : phiPlus n = {c | c.rank = n ∧ c.defect ≡ 0 [ZMOD 4]} := rfl

theorem phiMinus_def (n : ℕ) : phiMinus n = {c | c.rank = n ∧ c.defect ≡ 2 [ZMOD 4]} := rfl

theorem phiEven_def (n : ℕ) : phiEven n = {c | c.rank = n ∧ Even c.defect} := rfl

@[simp, grind =] theorem mem_phi_iff {n : ℕ} {d : ℤ} {c : LusztigSymbolClass} :
    c ∈ phi n d ↔ c.rank = n ∧ c.defect = d := Iff.rfl

@[simp, grind =] theorem mem_phiPlus_iff {n : ℕ} {c : LusztigSymbolClass} :
    c ∈ phiPlus n ↔ c.rank = n ∧ c.defect ≡ 0 [ZMOD 4] := Iff.rfl

@[simp, grind =] theorem mem_phiMinus_iff {n : ℕ} {c : LusztigSymbolClass} :
    c ∈ phiMinus n ↔ c.rank = n ∧ c.defect ≡ 2 [ZMOD 4] := Iff.rfl

@[simp, grind =] theorem mem_phiEven_iff {n : ℕ} {c : LusztigSymbolClass} :
    c ∈ phiEven n ↔ c.rank = n ∧ Even c.defect := Iff.rfl

/-- When `n < LusztigSymbol.defectShift d`, `phi n d` is empty. -/
theorem isEmpty_phi_of_lt {n : ℕ} {d : ℤ} (h : n < LusztigSymbol.defectShift d) :
    IsEmpty ↥(phi n d) :=
  ⟨fun ⟨c, hrank, hdef⟩ ↦ by
    have hle := c.defectShift_le_rank
    rw [hrank, hdef] at hle
    omega⟩

/-- When `n < LusztigSymbol.defectShift d`, `phi n d = ∅`. -/
theorem phi_eq_empty_of_lt {n : ℕ} {d : ℤ} (h : n < LusztigSymbol.defectShift d) :
    phi n d = ∅ := by
  have := isEmpty_phi_of_lt h
  exact Set.eq_empty_of_isEmpty (phi n d)

/-- The $\Upsilon$ map sending a similarity class `c` to the pair of Young diagrams reconstructed
from its two rows. -/
def upsilon (c : LusztigSymbolClass) : YoungDiagram × YoungDiagram :=
  Quotient.lift (fun Λ ↦ (YoungDiagram.ofBetaSet Λ.fst, YoungDiagram.ofBetaSet Λ.snd))
    (fun _ _ (h : LusztigSymbol.Similar _ _) ↦ Prod.ext h.ofBetaSet_fst h.ofBetaSet_snd) c

theorem upsilon_def (c : LusztigSymbolClass) :
    upsilon c = Quotient.lift
      (fun Λ ↦ (YoungDiagram.ofBetaSet Λ.fst, YoungDiagram.ofBetaSet Λ.snd))
      (fun _ _ (h : LusztigSymbol.Similar _ _) ↦
        Prod.ext h.ofBetaSet_fst h.ofBetaSet_snd) c := rfl

@[simp, grind =]
theorem upsilon_mk (Λ : LusztigSymbol) :
    upsilon (⟦Λ⟧ : LusztigSymbolClass) =
      (YoungDiagram.ofBetaSet Λ.fst, YoungDiagram.ofBetaSet Λ.snd) := rfl

/-- Evaluation of `upsilon` via the canonical reduced representative `c.rep`. -/
theorem upsilon_eq_rep (c : LusztigSymbolClass) :
    upsilon c = (YoungDiagram.ofBetaSet c.rep.fst, YoungDiagram.ofBetaSet c.rep.snd) := by
  induction c using Quotient.ind with
  | _ Λ =>
    exact Prod.ext
      (LusztigSymbol.Similar.ofBetaSet_fst
        (Relation.EqvGen.symm _ _ (LusztigSymbol.similar_reduce Λ)))
      (LusztigSymbol.Similar.ofBetaSet_snd
        (Relation.EqvGen.symm _ _ (LusztigSymbol.similar_reduce Λ)))

@[simp]
theorem upsilon_transpose (c : LusztigSymbolClass) :
    upsilon c.transpose = (upsilon c).swap := by
  induction c using Quotient.ind
  rfl

/-- Total cell weight plus defect shift identity for `upsilon c`:
`(upsilon c).1.card + (upsilon c).2.card + defectShift c.defect = c.rank`. -/
theorem card_upsilon_add_defectShift (c : LusztigSymbolClass) :
    (upsilon c).1.card + (upsilon c).2.card + LusztigSymbol.defectShift c.defect = c.rank := by
  induction c using Quotient.ind with
  | _ Λ =>
    rw [upsilon_mk, defect_mk, rank_mk, LusztigSymbol.rank_eq_invCount_add,
      YoungDiagram.card_ofBetaSet_eq_invCount, YoungDiagram.card_ofBetaSet_eq_invCount]

/-- `upsilon` applied to `⟦ofDiagramPair d μ ν⟧` recovers `(μ, ν)`. -/
theorem upsilon_ofDiagramPair (d : ℤ) (μ ν : YoungDiagram) :
    upsilon (⟦LusztigSymbol.ofDiagramPair d μ ν⟧ : LusztigSymbolClass) = (μ, ν) := by
  rw [upsilon_mk, LusztigSymbol.ofBetaSet_fst_ofDiagramPair,
    LusztigSymbol.ofBetaSet_snd_ofDiagramPair]

/-- Upper bound `(upsilon c).1.card ≤ n - defectShift d` for `c ∈ phi n d`. -/
theorem card_upsilon_fst_le {n : ℕ} {d : ℤ} {c : LusztigSymbolClass} (hc : c ∈ phi n d) :
    (upsilon c).1.card ≤ n - LusztigSymbol.defectShift d := by
  have hsum := card_upsilon_add_defectShift c
  rw [hc.1, hc.2] at hsum
  omega

/-- Second diagram size `(upsilon c).2.card = (n - defectShift d) - (upsilon c).1.card` for
`c ∈ phi n d`. -/
theorem card_upsilon_snd_eq {n : ℕ} {d : ℤ} {c : LusztigSymbolClass} (hc : c ∈ phi n d) :
    (upsilon c).2.card = (n - LusztigSymbol.defectShift d) - (upsilon c).1.card := by
  have hsum := card_upsilon_add_defectShift c
  rw [hc.1, hc.2] at hsum
  omega

private lemma bipartition_ext {m : ℕ}
    {x y : Σ k : Fin (m + 1), k.val.Partition × (m - k.val).Partition}
    (hk : x.1 = y.1) (h1 : x.2.1.parts = y.2.1.parts)
    (h2 : x.2.2.parts = y.2.2.parts) : x = y := by
  rcases x with ⟨k₁, p₁, q₁⟩
  rcases y with ⟨k₂, p₂, q₂⟩
  dsimp only at hk h1 h2
  subst hk
  congr 1
  exact Prod.ext (Nat.Partition.ext h1) (Nat.Partition.ext h2)

/-- **The $\Upsilon$ bijection** between $\Phi_{n, d}$ and bipartitions of
$n - \lfloor (d / 2)^2 \rfloor$ (valid whenever `LusztigSymbol.defectShift d ≤ n`). The codomain
is definitionally `TauCeti.SymmetricFunction.Bipartition (n - LusztigSymbol.defectShift d)`. -/
def upsilonEquiv (n : ℕ) (d : ℤ) (hd : LusztigSymbol.defectShift d ≤ n) :
    ↥(phi n d) ≃
      Σ k : Fin ((n - LusztigSymbol.defectShift d) + 1),
        k.val.Partition × ((n - LusztigSymbol.defectShift d) - k.val).Partition where
  toFun x :=
    ⟨⟨(upsilon x.val).1.card, Nat.lt_succ_of_le (card_upsilon_fst_le x.property)⟩,
      ((upsilon x.val).1.toPartition rfl,
       (upsilon x.val).2.toPartition (card_upsilon_snd_eq x.property))⟩
  invFun b :=
    ⟨(⟦LusztigSymbol.ofDiagramPair d
        (YoungDiagram.ofPartition b.2.1) (YoungDiagram.ofPartition b.2.2)⟧ : LusztigSymbolClass),
      by
        have hlt : b.1.val ≤ n - LusztigSymbol.defectShift d := Nat.lt_succ_iff.mp b.1.isLt
        rw [mem_phi_iff, rank_mk, defect_mk, LusztigSymbol.rank_ofDiagramPair,
          LusztigSymbol.defect_ofDiagramPair, YoungDiagram.card_ofPartition,
          YoungDiagram.card_ofPartition]
        exact ⟨by omega, rfl⟩⟩
  left_inv x := by
    refine Subtype.ext ?_
    dsimp only
    rw [YoungDiagram.ofPartition_toPartition, YoungDiagram.ofPartition_toPartition,
      upsilon_eq_rep]
    have hdef : x.val.rep.defect = d := by rw [defect_rep]; exact x.property.2
    have hpair := LusztigSymbol.ofDiagramPair_ofBetaSet_of_isReduced (isReduced_rep x.val)
    rw [hdef] at hpair
    rw [hpair, mk_rep]
  right_inv b := by
    refine bipartition_ext ?_ ?_ ?_
    · exact Fin.ext (by simp [YoungDiagram.card_ofPartition])
    · simp [YoungDiagram.toPartition_parts, Multiset.sort_eq]
    · simp [YoungDiagram.toPartition_parts, Multiset.sort_eq]

@[simp]
theorem upsilonEquiv_apply (n : ℕ) (d : ℤ) (hd : LusztigSymbol.defectShift d ≤ n)
    (x : ↥(phi n d)) :
    upsilonEquiv n d hd x =
      ⟨⟨(upsilon x.val).1.card, Nat.lt_succ_of_le (card_upsilon_fst_le x.property)⟩,
        ((upsilon x.val).1.toPartition rfl,
         (upsilon x.val).2.toPartition (card_upsilon_snd_eq x.property))⟩ := rfl

@[simp, grind =]
theorem upsilonEquiv_symm_apply (n : ℕ) (d : ℤ) (hd : LusztigSymbol.defectShift d ≤ n)
    (b : Σ k : Fin ((n - LusztigSymbol.defectShift d) + 1),
      k.val.Partition × ((n - LusztigSymbol.defectShift d) - k.val).Partition) :
    ((upsilonEquiv n d hd).symm b : LusztigSymbolClass) =
      ⟦LusztigSymbol.ofDiagramPair d
        (YoungDiagram.ofPartition b.2.1) (YoungDiagram.ofPartition b.2.2)⟧ := rfl

/-- `Fintype` instance on `↥(phi n d)`. -/
instance instFintypePhi (n : ℕ) (d : ℤ) : Fintype ↥(phi n d) :=
  if hd : LusztigSymbol.defectShift d ≤ n then
    Fintype.ofEquiv _ (upsilonEquiv n d hd).symm
  else
    @Fintype.ofIsEmpty _ (isEmpty_phi_of_lt (Nat.lt_of_not_le hd))

/-- Exact cardinality of $\Phi_{n, d}$ when `LusztigSymbol.defectShift d ≤ n`, matching the
number of bipartitions of `n - LusztigSymbol.defectShift d`. -/
theorem card_phi_eq {n : ℕ} {d : ℤ} (hd : LusztigSymbol.defectShift d ≤ n) :
    Fintype.card ↥(phi n d) =
      Fintype.card (Σ k : Fin ((n - LusztigSymbol.defectShift d) + 1),
        k.val.Partition × ((n - LusztigSymbol.defectShift d) - k.val).Partition) :=
  Fintype.card_congr (upsilonEquiv n d hd)

/-- Sum formula for $|\Phi_{n, d}|$ when `LusztigSymbol.defectShift d ≤ n`. -/
theorem card_phi_eq_sum {n : ℕ} {d : ℤ} (hd : LusztigSymbol.defectShift d ≤ n) :
    Fintype.card ↥(phi n d) =
      ∑ k ∈ Finset.range ((n - LusztigSymbol.defectShift d) + 1),
        Fintype.card k.Partition *
          Fintype.card ((n - LusztigSymbol.defectShift d) - k).Partition := by
  rw [card_phi_eq hd, Fintype.card_sigma]
  simp_rw [Fintype.card_prod]
  exact Fin.sum_univ_eq_sum_range
    (fun k ↦ Fintype.card k.Partition *
      Fintype.card ((n - LusztigSymbol.defectShift d) - k).Partition)
    ((n - LusztigSymbol.defectShift d) + 1)

private lemma even_iff_modEq_four (d : ℤ) : Even d ↔ d ≡ 0 [ZMOD 4] ∨ d ≡ 2 [ZMOD 4] := by
  simp only [Int.even_iff, Int.ModEq]
  omega

/-- $\Phi_n^+$ is the union of $\Phi_{n, d}$ over all $d \equiv 0 \pmod 4$. -/
theorem phiPlus_eq_biUnion (n : ℕ) :
    phiPlus n = ⋃ d ∈ {d : ℤ | d ≡ 0 [ZMOD 4]}, phi n d := by
  ext c
  simp only [mem_phiPlus_iff, Set.mem_iUnion, Set.mem_ofPred_eq, mem_phi_iff, exists_prop]
  exact ⟨fun ⟨hr, hd⟩ ↦ ⟨c.defect, hd, hr, rfl⟩, fun ⟨_, hd, hr, heq⟩ ↦ ⟨hr, heq ▸ hd⟩⟩

/-- $\Phi_n^-$ is the union of $\Phi_{n, d}$ over all $d \equiv 2 \pmod 4$. -/
theorem phiMinus_eq_biUnion (n : ℕ) :
    phiMinus n = ⋃ d ∈ {d : ℤ | d ≡ 2 [ZMOD 4]}, phi n d := by
  ext c
  simp only [mem_phiMinus_iff, Set.mem_iUnion, Set.mem_ofPred_eq, mem_phi_iff, exists_prop]
  exact ⟨fun ⟨hr, hd⟩ ↦ ⟨c.defect, hd, hr, rfl⟩, fun ⟨_, hd, hr, heq⟩ ↦ ⟨hr, heq ▸ hd⟩⟩

/-- $\Phi_n$ decomposes as $\Phi_n^+ \cup \Phi_n^-$. -/
theorem phiEven_eq_phiPlus_union_phiMinus (n : ℕ) :
    phiEven n = phiPlus n ∪ phiMinus n := by
  ext c
  simp only [mem_phiEven_iff, Set.mem_union, mem_phiPlus_iff, mem_phiMinus_iff,
    even_iff_modEq_four]
  tauto

/-- $\Phi_n^+$ and $\Phi_n^-$ are disjoint. -/
theorem disjoint_phiPlus_phiMinus (n : ℕ) : Disjoint (phiPlus n) (phiMinus n) := by
  rw [Set.disjoint_left]
  rintro c ⟨_, h0⟩ ⟨_, h2⟩
  have h02 : (0 : ℤ) ≡ 2 [ZMOD 4] := h0.symm.trans h2
  simp [Int.ModEq] at h02

/-- Fibers $\Phi_{n, d}$ for distinct $d \in \mathbb{Z}$ are pairwise disjoint. -/
theorem pairwiseDisjoint_phi (n : ℕ) :
    Set.PairwiseDisjoint (Set.univ : Set ℤ) (phi n) := by
  intro d₁ _ d₂ _ hne
  rw [Function.onFun, Set.disjoint_left]
  rintro c ⟨_, rfl⟩ ⟨_, h2⟩
  exact hne h2

private lemma abs_defect_le_of_rank_eq {n : ℕ} {c : LusztigSymbolClass} (hc : c.rank = n) :
    -(2 * (n : ℤ) + 1) ≤ c.defect ∧ c.defect ≤ 2 * (n : ℤ) + 1 := by
  have hle : (LusztigSymbol.defectShift c.defect : ℤ) ≤ n := by
    exact_mod_cast (hc ▸ c.defectShift_le_rank)
  rw [LusztigSymbol.defectShift_def,
    Int.toNat_of_nonneg (Int.ediv_nonneg (sq_nonneg _) (by norm_num))] at hle
  have hsq : c.defect ^ 2 ≤ 4 * (n : ℤ) + 3 := by omega
  have hlt : c.defect ^ 2 < (2 * (n : ℤ) + 2) ^ 2 := by nlinarith
  constructor <;> nlinarith

private lemma finite_setOf_rank_eq (n : ℕ) :
    ({c : LusztigSymbolClass | c.rank = n}).Finite := by
  let s : Finset ℤ := (Finset.range (4 * n + 3)).image (fun k : ℕ ↦ (k : ℤ) - (2 * n + 1))
  let f : {c : LusztigSymbolClass // c.rank = n} → Σ d : s, ↥(phi n d.val) :=
    fun ⟨c, hc⟩ ↦
      have hbd := abs_defect_le_of_rank_eq hc
      ⟨⟨c.defect, Finset.mem_image.mpr ⟨(c.defect + (2 * (n : ℤ) + 1)).toNat,
        Finset.mem_range.mpr (by omega), by omega⟩⟩, ⟨c, hc, rfl⟩⟩
  have hf : Function.Injective f := by
    rintro ⟨c₁, _⟩ ⟨c₂, _⟩ heq
    exact Subtype.ext (congrArg (fun p : Σ d : s, ↥(phi n d.val) ↦ (p.2 : LusztigSymbolClass)) heq)
  exact Finite.of_injective f hf

/-- Finiteness of `phiEven n`. -/
theorem finite_phiEven (n : ℕ) : (phiEven n).Finite :=
  (finite_setOf_rank_eq n).subset fun _ hc ↦ hc.1

/-- Finiteness of `phiPlus n`. -/
theorem finite_phiPlus (n : ℕ) : (phiPlus n).Finite :=
  (finite_setOf_rank_eq n).subset fun _ hc ↦ hc.1

/-- Finiteness of `phiMinus n`. -/
theorem finite_phiMinus (n : ℕ) : (phiMinus n).Finite :=
  (finite_setOf_rank_eq n).subset fun _ hc ↦ hc.1

/-- `Fintype` instance on `↥(phiEven n)`. -/
noncomputable instance instFintypePhiEven (n : ℕ) : Fintype ↥(phiEven n) :=
  (finite_phiEven n).fintype

/-- `Fintype` instance on `↥(phiPlus n)`. -/
noncomputable instance instFintypePhiPlus (n : ℕ) : Fintype ↥(phiPlus n) :=
  (finite_phiPlus n).fintype

/-- `Fintype` instance on `↥(phiMinus n)`. -/
noncomputable instance instFintypePhiMinus (n : ℕ) : Fintype ↥(phiMinus n) :=
  (finite_phiMinus n).fintype

/-- Transposition sends $\Phi_{n, d}$ bijectively onto $\Phi_{n, -d}$. -/
theorem phi_neg_eq_image_transpose (n : ℕ) (d : ℤ) :
    phi n (-d) = transpose '' phi n d := by
  ext c
  simp only [mem_phi_iff, Set.mem_image]
  constructor
  · rintro ⟨hr, hd⟩
    refine ⟨c.transpose, ⟨by simpa using hr, by simpa using congrArg Neg.neg hd⟩,
      transpose_transpose c⟩
  · rintro ⟨c', ⟨hr', hd'⟩, rfl⟩
    exact ⟨by simpa using hr', by simp [hd']⟩

/-- A similarity class `c` is degenerate if and only if `c.defect = 0` and the two Young
diagrams `(upsilon c).1` and `(upsilon c).2` coincide. -/
theorem isDegenerate_iff_upsilon (c : LusztigSymbolClass) :
    c.IsDegenerate ↔ c.defect = 0 ∧ (upsilon c).1 = (upsilon c).2 := by
  constructor
  · intro h
    refine ⟨defect_eq_zero_of_isDegenerate h, ?_⟩
    have hrep := isDegenerate_rep_iff.mpr h
    rw [LusztigSymbol.isDegenerate_iff] at hrep
    rw [upsilon_eq_rep, hrep]
  · rintro ⟨hdef, hu⟩
    have hrep_def : c.rep.defect = 0 := by rw [defect_rep, hdef]
    have h1 := upsilon_eq_rep c
    have heq : YoungDiagram.ofBetaSet c.rep.fst = YoungDiagram.ofBetaSet c.rep.snd := by
      have hf := congrArg Prod.fst h1
      have hs := congrArg Prod.snd h1
      simp_all
    have hrecon := LusztigSymbol.ofDiagramPair_ofBetaSet_of_isReduced (isReduced_rep c)
    rw [hrep_def, heq] at hrecon
    rw [← isDegenerate_rep_iff, ← hrecon, LusztigSymbol.isDegenerate_def,
      LusztigSymbol.ofDiagramPair_transpose, neg_zero]

/-- On `x : ↥(phi n 0)`, degeneracy is equivalent to equality of the two partition components
under `upsilonEquiv n 0`. -/
theorem isDegenerate_phi_zero_iff_upsilonEquiv {n : ℕ} (x : ↥(phi n 0)) :
    x.val.IsDegenerate ↔
      (upsilonEquiv n 0 (by simp) x).2.1.parts = (upsilonEquiv n 0 (by simp) x).2.2.parts := by
  rw [isDegenerate_iff_upsilon, and_iff_right x.property.2]
  dsimp only [upsilonEquiv_apply]
  constructor
  · intro h
    rw [YoungDiagram.toPartition_parts, YoungDiagram.toPartition_parts, h]
  · intro h
    rw [YoungDiagram.toPartition_parts, YoungDiagram.toPartition_parts] at h
    refine YoungDiagram.rowLen_injective (funext fun i ↦ ?_)
    calc
      (upsilon x.val).1.rowLen i
          = (((upsilon x.val).1.toPartition rfl).parts.sort (· ≥ ·)).getD i 0 := by
              conv_lhs => rw [← YoungDiagram.ofPartition_toPartition (μ := (upsilon x.val).1) rfl]
              exact YoungDiagram.rowLen_ofPartition _ i
      _ = (((upsilon x.val).2.toPartition
            (card_upsilon_snd_eq x.property)).parts.sort (· ≥ ·)).getD i 0 := by
              rw [YoungDiagram.toPartition_parts, YoungDiagram.toPartition_parts, h]
      _ = (upsilon x.val).2.rowLen i := by
              conv_rhs =>
                rw [← YoungDiagram.ofPartition_toPartition
                  (μ := (upsilon x.val).2) (card_upsilon_snd_eq x.property)]
              exact (YoungDiagram.rowLen_ofPartition _ i).symm

/-- Concrete $n = 4$ non-vacuity and separation witnesses:
$\binom{4}{0} \in \Phi_{4, 0} \subseteq \Phi_4^+$ is non-degenerate,
$\binom{2}{2} \in \Phi_{4, 0} \subseteq \Phi_4^+$ is degenerate,
and $\binom{4, 0}{\emptyset} \in \Phi_{4, 2} \subseteq \Phi_4^-$. -/
theorem phi_four_witnesses :
    ((⟦⟨{4}, {0}⟩⟧ : LusztigSymbolClass) ∈ phi 4 0 ∧
        (⟦⟨{4}, {0}⟩⟧ : LusztigSymbolClass) ∈ phiPlus 4 ∧
        ¬ IsDegenerate (⟦⟨{4}, {0}⟩⟧ : LusztigSymbolClass)) ∧
      ((⟦⟨{2}, {2}⟩⟧ : LusztigSymbolClass) ∈ phi 4 0 ∧
        (⟦⟨{2}, {2}⟩⟧ : LusztigSymbolClass) ∈ phiPlus 4 ∧
        IsDegenerate (⟦⟨{2}, {2}⟩⟧ : LusztigSymbolClass)) ∧
      ((⟦⟨{4, 0}, ∅⟩⟧ : LusztigSymbolClass) ∈ phi 4 2 ∧
        (⟦⟨{4, 0}, ∅⟩⟧ : LusztigSymbolClass) ∈ phiMinus 4 ∧
        (⟦⟨{4, 0}, ∅⟩⟧ : LusztigSymbolClass) ∉ phiPlus 4) := by
  have h1 : (⟨{4}, {0}⟩ : LusztigSymbol).rank = 4 ∧
      (⟨{4}, {0}⟩ : LusztigSymbol).defect = 0 ∧
      ¬ (⟨{4}, {0}⟩ : LusztigSymbol).IsDegenerate := by decide
  have h2 : (⟨{2}, {2}⟩ : LusztigSymbol).rank = 4 ∧
      (⟨{2}, {2}⟩ : LusztigSymbol).defect = 0 ∧
      (⟨{2}, {2}⟩ : LusztigSymbol).IsDegenerate := by decide
  have h3 : (⟨{4, 0}, ∅⟩ : LusztigSymbol).rank = 4 ∧
      (⟨{4, 0}, ∅⟩ : LusztigSymbol).defect = 2 := by decide
  refine ⟨⟨⟨h1.1, h1.2.1⟩, ⟨h1.1, by rw [defect_mk, h1.2.1]⟩, ?_⟩,
    ⟨⟨h2.1, h2.2.1⟩, ⟨h2.1, by rw [defect_mk, h2.2.1]⟩, ?_⟩,
    ⟨⟨h3.1, h3.2⟩, ⟨h3.1, by rw [defect_mk, h3.2]⟩, ?_⟩⟩
  · simp
  · simp
  · intro hplus
    have h20 : (2 : ℤ) ≡ 0 [ZMOD 4] := by
      have := hplus.2
      rw [defect_mk, h3.2] at this
      exact this
    simp [Int.ModEq] at h20

end LusztigSymbolClass
