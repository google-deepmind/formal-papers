module

public import TauCeti.Combinatorics.Young.Rect.Partitions
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Basic

import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.FullColumns

/-!
# Box Complementation of Young Diagrams and Schur Contragredient Duality

Given a rectangular box $(n^m)$ of height $m$ and width $n$ (`YoungDiagram.rect m n`), the
**rectangle complement** `YoungDiagram.rectComplement μ` (from
`TauCeti.Combinatorics.Young.Rect.Partitions`) of a Young diagram $\mu \subseteq (n^m)$ is the
Young diagram $\mu^c \subseteq (n^m)$ obtained by removing the $180^\circ$-rotated copy of $\mu$
from $(n^m)$:
\[
  (i, j) \in \mu^c \iff i < m \;\land\; j < n \;\land\; (m - 1 - i, n - 1 - j) \notin \mu.
\]
This module supplements `YoungDiagram.rectComplement` with transposition and column-length
identities ($(\mu^c)' = (\mu')^c$, $(\mu^c)'_j = m - \mu'_{n - 1 - j}$) and boundary values
($\bot^c = (n^m)$, $(n^m)^c = \bot$).

At the level of bounded semistandard Young tableaux in the alphabet $\{0, \dots, m - 1\}$
(`TauCeti.BoundedSSYT m μ`), replacing each column by its sorted complement inside
$\{0, \dots, m - 1\}$ and reversing the left-to-right column order defines an explicit involutive
bijection `TauCeti.BoundedSSYT.rectComplementEquiv` from `BoundedSSYT m μ.val` to
`BoundedSSYT m (YoungDiagram.rectComplement μ).val` satisfying
$\mathrm{wt}(T^c)_a + \mathrm{wt}(T)_a = n$ for every letter $a \in \{0, \dots, m - 1\}$. Summing
monomials over this bijection yields **Schur contragredient duality**
\[
  s_{\mu^c}(x_0, \dots, x_{m-1})
  = (x_0 \cdots x_{m-1})^n \, s_\mu(x_0^{-1}, \dots, x_{m-1}^{-1})
\]
in cleared-denominator, inverse-pair, unit, semifield, polynomial-cofactor, and Kostka-coefficient
forms over every commutative semiring `R`.

## Main declarations

* `YoungDiagram.rowLen_rectComplement_of_lt`, `YoungDiagram.rowLen_rectComplement_of_le`,
  `YoungDiagram.rowLen_rectComplement_eq_ite`, `YoungDiagram.transpose_rectComplement`,
  `YoungDiagram.colLen_rectComplement`, `YoungDiagram.colLen_rectComplement_of_lt`,
  `YoungDiagram.colLen_rectComplement_of_le`, `YoungDiagram.rectComplement_bot`,
  `YoungDiagram.rectComplement_rect`.
* `TauCeti.BoundedSSYT.colEntries`, `TauCeti.BoundedSSYT.rectComplementEquiv`,
  `TauCeti.BoundedSSYT.weight_rectComplementEquiv_add`,
  `TauCeti.BoundedSSYT.content_rectComplementEquiv_add`,
  `TauCeti.BoundedSSYT.card_boundedSSYT_rectComplement`.
* `TauCeti.aeval_diagramSchurPoly`,
  `TauCeti.aeval_diagramSchurPoly_rectComplement_of_mul_eq`,
  `TauCeti.aeval_diagramSchurPoly_rectComplement_of_mul_eq_one`,
  `TauCeti.aeval_diagramSchurPoly_rectComplement_units`,
  `TauCeti.eval_diagramSchurPoly_rectComplement_of_mul_eq_one`,
  `TauCeti.eval_diagramSchurPoly_rectComplement_units`,
  `TauCeti.aeval_diagramSchurPoly_rectComplement_inv`,
  `TauCeti.prod_X_pow_mul_aeval_diagramSchurPoly`,
  `TauCeti.coeff_diagramSchurPoly_rectComplement`,
  `TauCeti.diagramSchurPoly_rectangle`,
  `TauCeti.exists_rectComplement_schur_duality_witness`.
-/

public section

namespace YoungDiagram

/-! ### Supplementary identities for `YoungDiagram.rectComplement` -/

/-- For `i < m`, row `i` of `rectComplement μ` has length `n - μ.val.rowLen (m - 1 - i)`. -/
@[simp, grind =]
theorem rowLen_rectComplement_of_lt {m n : ℕ} (μ : Set.Iic (rect m n)) {i : ℕ} (hi : i < m) :
    (rectComplement μ : YoungDiagram).rowLen i = n - μ.val.rowLen (m - 1 - i) := by
  have h := rowLen_rectComplement μ ⟨i, hi⟩
  simp only [Fin.val_rev] at h
  have hidx : m - (i + 1) = m - 1 - i := by omega
  rwa [hidx] at h

/-- Rows at index `i ≥ m` of `rectComplement μ` are empty. -/
@[simp, grind =]
theorem rowLen_rectComplement_of_le {m n : ℕ} (μ : Set.Iic (rect m n)) {i : ℕ} (hi : m ≤ i) :
    (rectComplement μ : YoungDiagram).rowLen i = 0 :=
  Nat.eq_zero_of_not_pos fun hpos ↦
    not_lt.mpr hi ((mem_rectComplement_iff μ (i, 0)).mp (mem_iff_lt_rowLen.mpr hpos)).1

/-- Row lengths of `rectComplement μ`: `n - μ.val.rowLen (m - 1 - i)` for `i < m`, and `0` for
`m ≤ i`. -/
theorem rowLen_rectComplement_eq_ite {m n : ℕ} (μ : Set.Iic (rect m n)) (i : ℕ) :
    (rectComplement μ : YoungDiagram).rowLen i =
      if i < m then n - μ.val.rowLen (m - 1 - i) else 0 := by
  split_ifs with hi
  · exact rowLen_rectComplement_of_lt μ hi
  · exact rowLen_rectComplement_of_le μ (not_lt.mp hi)

/-- Transposition intertwines `rectComplement` in `m × n` and `n × m`. -/
theorem transpose_rectComplement {m n : ℕ} (μ : Set.Iic (rect m n)) :
    (rectComplement μ : YoungDiagram).transpose =
      (rectComplement (⟨μ.val.transpose,
        Set.mem_Iic.mpr ((transpose_le_iff.mpr μ.property).trans_eq (transpose_rect m n))⟩ :
          Set.Iic (rect n m)) : YoungDiagram) := by
  ext ⟨i, j⟩
  simp only [mem_cells, mem_transpose, Prod.swap_prod_mk, mem_rectComplement_iff]
  tauto

/-- Column lengths of `rectComplement μ`: `m - μ.val.colLen (n - 1 - j)` for `j < n`, and `0` for
`n ≤ j`. -/
theorem colLen_rectComplement {m n : ℕ} (μ : Set.Iic (rect m n)) (j : ℕ) :
    (rectComplement μ : YoungDiagram).colLen j =
      if j < n then m - μ.val.colLen (n - 1 - j) else 0 := by
  rw [← rowLen_transpose, transpose_rectComplement, rowLen_rectComplement_eq_ite]
  simp only [rowLen_transpose]

/-- For `j < n`, column `j` of `rectComplement μ` has length `m - μ.val.colLen (n - 1 - j)`. -/
@[simp, grind =]
theorem colLen_rectComplement_of_lt {m n : ℕ} (μ : Set.Iic (rect m n)) {j : ℕ} (hj : j < n) :
    (rectComplement μ : YoungDiagram).colLen j = m - μ.val.colLen (n - 1 - j) := by
  rw [colLen_rectComplement, ite_eq_left hj]

/-- Columns at index `j ≥ n` of `rectComplement μ` are empty. -/
@[simp, grind =]
theorem colLen_rectComplement_of_le {m n : ℕ} (μ : Set.Iic (rect m n)) {j : ℕ} (hj : n ≤ j) :
    (rectComplement μ : YoungDiagram).colLen j = 0 := by
  rw [colLen_rectComplement, ite_eq_right (not_lt.mpr hj)]

/-- The rectangle complement of the empty diagram `⊥` in `(n^m)` is `rect m n`. -/
@[simp, grind =]
theorem rectComplement_bot (m n : ℕ) :
    rectComplement (⟨⊥, Set.mem_Iic.mpr bot_le⟩ : Set.Iic (rect m n)) =
      ⟨rect m n, Set.mem_Iic.mpr le_rfl⟩ := by
  apply Subtype.ext
  ext ⟨i, j⟩
  simp [mem_rectComplement_iff]

/-- The rectangle complement of `rect m n` in itself is `⊥`. -/
@[simp, grind =]
theorem rectComplement_rect (m n : ℕ) :
    rectComplement (⟨rect m n, Set.mem_Iic.mpr le_rfl⟩ : Set.Iic (rect m n)) =
      ⟨⊥, Set.mem_Iic.mpr bot_le⟩ := by
  apply Subtype.ext
  ext ⟨i, j⟩
  simp only [mem_cells, mem_rectComplement_iff, mem_rect, notMem_bot, iff_false]
  rintro ⟨hi, hj, hnot⟩; exact hnot ⟨by omega, by omega⟩

end YoungDiagram


namespace TauCeti

open Finset MvPolynomial

/-! ### Column-complement bijection on bounded semistandard Young tableaux -/

section GaleOrder

private theorem card_filter_le_eq_orderEmbOfFin {m k : ℕ} (s : Finset (Fin m)) (hs : s.card = k)
    (x : Fin m) :
    (s.filter (· ≤ x)).card =
      (Finset.univ.filter fun r : Fin k ↦ s.orderEmbOfFin hs r ≤ x).card :=
  Finset.card_bij (fun y _ ↦ (s.orderIsoOfFin hs).symm ⟨y, by grind⟩)
    (fun y hy ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hy' := Finset.mem_filter.mp hy
      have heq : s.orderEmbOfFin hs ((s.orderIsoOfFin hs).symm ⟨y, hy'.1⟩) = y := by
        rw [← Finset.coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]
      rw [heq]; exact hy'.2)
    (fun _ _ _ _ h ↦ by
      simpa only [OrderIso.apply_symm_apply, Subtype.mk.injEq] using
        congrArg (s.orderIsoOfFin hs) h)
    (fun r hr ↦ by
      refine ⟨s.orderEmbOfFin hs r, Finset.mem_filter.mpr ⟨Finset.orderEmbOfFin_mem s hs r,
        (Finset.mem_filter.mp hr).2⟩, ?_⟩
      apply (s.orderIsoOfFin hs).injective; ext; simp [Finset.coe_orderIsoOfFin_apply])

private theorem card_filter_le_of_orderEmbOfFin_le {m p q : ℕ} {s t : Finset (Fin m)}
    (hs : s.card = p) (ht : t.card = q) (hqp : q ≤ p)
    (hle : ∀ r : Fin q, s.orderEmbOfFin hs ⟨r.val, r.isLt.trans_le hqp⟩ ≤ t.orderEmbOfFin ht r)
    (x : Fin m) : (t.filter (· ≤ x)).card ≤ (s.filter (· ≤ x)).card := by
  rw [card_filter_le_eq_orderEmbOfFin t ht x, card_filter_le_eq_orderEmbOfFin s hs x]
  refine Finset.card_le_card_of_injOn (fun r : Fin q ↦ (⟨r.val, r.isLt.trans_le hqp⟩ : Fin p))
    (fun r hr ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
  exact (hle r).trans hr

private theorem orderEmbOfFin_le_of_card_filter_le {m p q : ℕ} {s t : Finset (Fin m)}
    (hs : s.card = p) (ht : t.card = q) (hqp : q ≤ p)
    (hcard : ∀ x : Fin m, (t.filter (· ≤ x)).card ≤ (s.filter (· ≤ x)).card) (r : Fin q) :
    s.orderEmbOfFin hs ⟨r.val, r.isLt.trans_le hqp⟩ ≤ t.orderEmbOfFin ht r := by
  set x := t.orderEmbOfFin ht r
  have h1 : r.val + 1 ≤ (t.filter (· ≤ x)).card := by
    rw [card_filter_le_eq_orderEmbOfFin t ht x, ← Finset.card_range (r.val + 1)]
    refine Finset.card_le_card_of_injOn
      (fun a ↦ if ha : a < q then ⟨a, ha⟩ else r) (fun a ha ↦ ?_) (fun a₁ ha₁ a₂ ha₂ h ↦ ?_)
    · have har : a ≤ r.val := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      simp only [har.trans_lt r.isLt, ↓reduceDIte, Finset.mem_coe, Finset.mem_filter,
          Finset.mem_univ,
        true_and]
      exact (t.orderEmbOfFin ht).monotone (Fin.mk_le_mk.mpr har)
    · have h₁ : a₁ < q := (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha₁)).trans_lt r.isLt
      have h₂ : a₂ < q := (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha₂)).trans_lt r.isLt
      simpa only [h₁, h₂, ↓reduceDIte, Fin.mk.injEq] using h
  by_contra hlt; push Not at hlt
  have h2 : (s.filter (· ≤ x)).card ≤ r.val := by
    rw [card_filter_le_eq_orderEmbOfFin s hs x, ← Finset.card_range r.val]
    refine Finset.card_le_card_of_injOn Fin.val (fun j hj ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext h)
    have hlt' : s.orderEmbOfFin hs j < s.orderEmbOfFin hs ⟨r.val, r.isLt.trans_le hqp⟩ :=
      lt_of_le_of_lt (Finset.mem_filter.mp hj).2 hlt
    exact Finset.mem_coe.mpr
      (Finset.mem_range.mpr ((s.orderEmbOfFin hs).strictMono.lt_iff_lt.mp hlt'))
  have := hcard x; omega

private theorem card_filter_le_compl_iff {m : ℕ} (s t : Finset (Fin m)) (x : Fin m) :
    (sᶜ.filter (· ≤ x)).card ≤ (tᶜ.filter (· ≤ x)).card ↔
      (t.filter (· ≤ x)).card ≤ (s.filter (· ≤ x)).card := by
  have hsum : ∀ u : Finset (Fin m),
      (uᶜ.filter (· ≤ x)).card + (u.filter (· ≤ x)).card =
        (Finset.univ.filter fun y : Fin m ↦ y ≤ x).card := fun u ↦ by
    rw [← Finset.card_union_of_disjoint
      (Finset.disjoint_left.mpr fun y hy₁ hy₂ ↦
        (Finset.mem_compl.mp (Finset.mem_filter.mp hy₁).1) (Finset.mem_filter.mp hy₂).1)]
    congr 1; ext y
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_compl, Finset.mem_univ, true_and]
    tauto
  have hs := hsum s; have ht := hsum t; omega

private theorem orderEmbOfFin_compl_le {m p q : ℕ} {s t : Finset (Fin m)}
    (hs : s.card = p) (ht : t.card = q) (hqp : q ≤ p)
    (hle : ∀ r : Fin q, s.orderEmbOfFin hs ⟨r.val, r.isLt.trans_le hqp⟩ ≤ t.orderEmbOfFin ht r)
    (hs' : sᶜ.card = m - p) (ht' : tᶜ.card = m - q) (r : Fin (m - p)) :
    tᶜ.orderEmbOfFin ht' ⟨r.val, r.isLt.trans_le (Nat.sub_le_sub_left hqp m)⟩ ≤
      sᶜ.orderEmbOfFin hs' r :=
  orderEmbOfFin_le_of_card_filter_le ht' hs' (Nat.sub_le_sub_left hqp m)
    (fun x ↦ (card_filter_le_compl_iff s t x).mpr
      (card_filter_le_of_orderEmbOfFin_le hs ht hqp hle x)) r

end GaleOrder

namespace BoundedSSYT

variable {m n : ℕ} {μ : YoungDiagram}

/-- The finite set of letters in `Fin m` occurring in column `j` of a bounded semistandard Young
tableau `T`. -/
def colEntries (T : BoundedSSYT m μ) (j : ℕ) : Finset (Fin m) :=
  Finset.univ.image fun i : Fin (μ.colLen j) ↦
    ⟨T.val i.val j, T.entry_lt (YoungDiagram.mem_iff_lt_colLen.mpr i.isLt)⟩

/-- Membership of a letter `a : Fin m` in `T.colEntries j`. -/
theorem mem_colEntries (T : BoundedSSYT m μ) (j : ℕ) (a : Fin m) :
    a ∈ T.colEntries j ↔ ∃ i < μ.colLen j, T.val i j = a.val := by
  simp only [colEntries, Finset.mem_image, Finset.mem_univ, true_and, Fin.ext_iff]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨i.val, i.isLt, hi⟩, fun ⟨i, hi, hia⟩ ↦ ⟨⟨i, hi⟩, hia⟩⟩

private theorem strictMono_colFn (T : BoundedSSYT m μ) (j : ℕ) :
    StrictMono (fun i : Fin (μ.colLen j) ↦
      (⟨T.val i.val j, T.entry_lt (YoungDiagram.mem_iff_lt_colLen.mpr i.isLt)⟩ : Fin m)) :=
  fun _ i₂ hlt ↦ T.val.col_strict hlt (YoungDiagram.mem_iff_lt_colLen.mpr i₂.isLt)

/-- Column `j` of `T` has `μ.colLen j` distinct letters in `Fin m`. -/
@[simp]
theorem card_colEntries (T : BoundedSSYT m μ) (j : ℕ) :
    (T.colEntries j).card = μ.colLen j := by
  rw [colEntries, Finset.card_image_of_injective _ (strictMono_colFn T j).injective,
    Finset.card_univ, Fintype.card_fin]

/-- Sorting `T.colEntries j` in increasing order recovers the entries down column `j` of `T`. -/
theorem orderEmbOfFin_colEntries (T : BoundedSSYT m μ) (j : ℕ) (i : Fin (μ.colLen j)) :
    (T.colEntries j).orderEmbOfFin (T.card_colEntries j) i =
      ⟨T.val i.val j, T.entry_lt (YoungDiagram.mem_iff_lt_colLen.mpr i.isLt)⟩ := by
  have heq := Finset.orderEmbOfFin_unique (T.card_colEntries j)
    (f := fun k : Fin (μ.colLen j) ↦
      (⟨T.val k.val j, T.entry_lt (YoungDiagram.mem_iff_lt_colLen.mpr k.isLt)⟩ : Fin m))
    (fun k ↦ Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)
    (strictMono_colFn T j)
  exact (congrFun heq i).symm

/-- Two bounded semistandard Young tableaux of the same shape with identical column letter-sets are
equal. -/
theorem ext_of_colEntries_eq {T₁ T₂ : BoundedSSYT m μ}
    (h : ∀ j, T₁.colEntries j = T₂.colEntries j) : T₁ = T₂ := by
  refine Subtype.ext (_root_.SemistandardYoungTableau.ext fun i j ↦ ?_)
  by_cases hij : (i, j) ∈ μ
  · have hi : i < μ.colLen j := YoungDiagram.mem_iff_lt_colLen.mp hij
    have h₁ : T₁.val i j = ((T₁.colEntries j).orderEmbOfFin (T₁.card_colEntries j) ⟨i, hi⟩).val :=
      (congrArg Fin.val (orderEmbOfFin_colEntries T₁ j ⟨i, hi⟩)).symm
    have h₂ : T₂.val i j = ((T₂.colEntries j).orderEmbOfFin (T₂.card_colEntries j) ⟨i, hi⟩).val :=
      (congrArg Fin.val (orderEmbOfFin_colEntries T₂ j ⟨i, hi⟩)).symm
    rw [h₁, h₂]; congr 1; simp only [h j]
  · rw [T₁.val.zeros hij, T₂.val.zeros hij]

private theorem card_compl_colEntries_eq (μ : Set.Iic (YoungDiagram.rect m n))
    (T : BoundedSSYT m μ.val) {j : ℕ} (hj : j < n) :
    (T.colEntries (n - 1 - j))ᶜ.card = (YoungDiagram.rectComplement μ : YoungDiagram).colLen j := by
  rw [Finset.card_compl, Fintype.card_fin, card_colEntries,
    YoungDiagram.colLen_rectComplement_of_lt μ hj]

private def rectComplementFun (μ : Set.Iic (YoungDiagram.rect m n)) (T : BoundedSSYT m μ.val) :
    BoundedSSYT m (YoungDiagram.rectComplement μ).val :=
  ⟨{ entry i j :=
      if hij : (i, j) ∈ (YoungDiagram.rectComplement μ : YoungDiagram) then
        ((T.colEntries (n - 1 - j))ᶜ.orderEmbOfFin
          (card_compl_colEntries_eq μ T ((YoungDiagram.mem_rectComplement_iff μ (i, j)).mp hij).2.1)
          ⟨i, YoungDiagram.mem_iff_lt_colLen.mp hij⟩).val
      else 0
     row_weak' := by
       intro i j₁ j₂ hj hcell
       have hcell₁ : (i, j₁) ∈ (YoungDiagram.rectComplement μ : YoungDiagram) :=
         (YoungDiagram.rectComplement μ : YoungDiagram).up_left_mem le_rfl hj.le hcell
       have hj₂n : j₂ < n := ((YoungDiagram.mem_rectComplement_iff μ (i, j₂)).mp hcell).2.1
       have hj₁n : j₁ < n := hj.trans hj₂n
       simp only [hcell₁, hcell, ↓reduceDIte]
       set k₁ := n - 1 - j₂; set k₂ := n - 1 - j₁
       have hk : k₁ < k₂ := by omega
       have hcol : μ.val.colLen k₂ ≤ μ.val.colLen k₁ := μ.val.colLen_anti k₁ k₂ hk.le
       have hle : ∀ r : Fin (μ.val.colLen k₂),
           (T.colEntries k₁).orderEmbOfFin (T.card_colEntries k₁) ⟨r.val, r.isLt.trans_le hcol⟩ ≤
             (T.colEntries k₂).orderEmbOfFin (T.card_colEntries k₂) r := fun r ↦ by
         rw [orderEmbOfFin_colEntries, orderEmbOfFin_colEntries]
         exact T.val.row_weak hk (YoungDiagram.mem_iff_lt_colLen.mpr r.isLt)
       have hi₂ : i < m - μ.val.colLen k₁ := by
         have := YoungDiagram.mem_iff_lt_colLen.mp hcell
         rwa [YoungDiagram.colLen_rectComplement_of_lt μ hj₂n] at this
       have hs' : (T.colEntries k₁)ᶜ.card = m - μ.val.colLen k₁ := by
         rw [Finset.card_compl, Fintype.card_fin, card_colEntries]
       have ht' : (T.colEntries k₂)ᶜ.card = m - μ.val.colLen k₂ := by
         rw [Finset.card_compl, Fintype.card_fin, card_colEntries]
       have hleft :
           (T.colEntries k₂)ᶜ.orderEmbOfFin (card_compl_colEntries_eq μ T hj₁n)
             ⟨i, YoungDiagram.mem_iff_lt_colLen.mp hcell₁⟩ =
           (T.colEntries k₂)ᶜ.orderEmbOfFin ht'
             ⟨i, hi₂.trans_le (Nat.sub_le_sub_left hcol m)⟩ :=
         Finset.orderEmbOfFin_eq_orderEmbOfFin_iff.mpr rfl
       have hright :
           (T.colEntries k₁)ᶜ.orderEmbOfFin (card_compl_colEntries_eq μ T hj₂n)
             ⟨i, YoungDiagram.mem_iff_lt_colLen.mp hcell⟩ =
           (T.colEntries k₁)ᶜ.orderEmbOfFin hs' ⟨i, hi₂⟩ :=
         Finset.orderEmbOfFin_eq_orderEmbOfFin_iff.mpr rfl
       rw [hleft, hright]
       exact orderEmbOfFin_compl_le (T.card_colEntries k₁) (T.card_colEntries k₂)
         hcol hle hs' ht' ⟨i, hi₂⟩
     col_strict' := by
       intro i₁ i₂ j hi hcell
       have hcell₁ : (i₁, j) ∈ (YoungDiagram.rectComplement μ : YoungDiagram) :=
         (YoungDiagram.rectComplement μ : YoungDiagram).up_left_mem hi.le le_rfl hcell
       simp only [hcell₁, hcell, ↓reduceDIte]
       exact ((T.colEntries (n - 1 - j))ᶜ.orderEmbOfFin
         (card_compl_colEntries_eq μ T
           ((YoungDiagram.mem_rectComplement_iff μ (i₂, j)).mp hcell).2.1)).strictMono
         (Fin.mk_lt_mk.mpr hi)
     zeros' := fun hnot ↦ dite_eq_right hnot },
   fun i j hij ↦ by
     change (if h : (i, j) ∈ (YoungDiagram.rectComplement μ : YoungDiagram) then _ else 0) < m
     rw [dite_eq_left hij]; exact Fin.isLt _⟩

private theorem rectComplementFun_apply (μ : Set.Iic (YoungDiagram.rect m n))
    (T : BoundedSSYT m μ.val) {i j : ℕ}
    (hij : (i, j) ∈ (YoungDiagram.rectComplement μ : YoungDiagram)) :
    (rectComplementFun μ T).val i j =
      ((T.colEntries (n - 1 - j))ᶜ.orderEmbOfFin
        (card_compl_colEntries_eq μ T ((YoungDiagram.mem_rectComplement_iff μ (i, j)).mp hij).2.1)
        ⟨i, YoungDiagram.mem_iff_lt_colLen.mp hij⟩).val := by
  change (if h : (i, j) ∈ (YoungDiagram.rectComplement μ : YoungDiagram) then _ else 0) = _
  rw [dite_eq_left hij]

private theorem colEntries_rectComplementFun (μ : Set.Iic (YoungDiagram.rect m n))
    (T : BoundedSSYT m μ.val) {j : ℕ} (hj : j < n) :
    (rectComplementFun μ T).colEntries j = (T.colEntries (n - 1 - j))ᶜ := by
  ext a
  simp only [colEntries, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hi⟩
    have hmem : (i.val, j) ∈ (YoungDiagram.rectComplement μ : YoungDiagram) :=
      YoungDiagram.mem_iff_lt_colLen.mpr i.isLt
    have hval :
        a = (T.colEntries (n - 1 - j))ᶜ.orderEmbOfFin (card_compl_colEntries_eq μ T hj) i := by
      ext
      have := congrArg Fin.val hi
      simpa only [rectComplementFun_apply μ T hmem] using this.symm
    rw [hval]; exact Finset.orderEmbOfFin_mem _ _ _
  · intro ha
    have himg : a ∈ Finset.image ((T.colEntries (n - 1 - j))ᶜ.orderEmbOfFin
        (card_compl_colEntries_eq μ T hj)) Finset.univ := by
      rwa [Finset.image_orderEmbOfFin_univ]
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp himg
    exact ⟨i, Fin.ext (rectComplementFun_apply μ T (YoungDiagram.mem_iff_lt_colLen.mpr i.isLt))⟩

private def castShape {μ ν : YoungDiagram} (h : μ = ν) (T : BoundedSSYT m μ) : BoundedSSYT m ν :=
  h ▸ T

private theorem colEntries_castShape {μ ν : YoungDiagram} (h : μ = ν) (T : BoundedSSYT m μ)
    (j : ℕ) : (castShape h T).colEntries j = T.colEntries j := by
  subst h; rfl

private theorem rectComplementFun_involutive (μ : Set.Iic (YoungDiagram.rect m n))
    (T : BoundedSSYT m μ.val) :
    castShape (congrArg Subtype.val (YoungDiagram.rectComplement_rectComplement μ))
      (rectComplementFun (YoungDiagram.rectComplement μ) (rectComplementFun μ T)) = T := by
  refine ext_of_colEntries_eq fun j ↦ ?_
  rw [colEntries_castShape]
  by_cases hj : j < n
  · rw [colEntries_rectComplementFun _ _ hj, colEntries_rectComplementFun _ _ (by omega),
      compl_compl]
    have hidx : n - 1 - (n - 1 - j) = j := by omega
    rw [hidx]
  · have hμ0 : μ.val.colLen j = 0 := by
      have hle := YoungDiagram.colLen_le_of_le μ.property j
      rw [YoungDiagram.colLen_rect, ite_eq_right hj] at hle; omega
    have hcc : (YoungDiagram.rectComplement (YoungDiagram.rectComplement μ)).val = μ.val :=
      congrArg Subtype.val (YoungDiagram.rectComplement_rectComplement μ)
    rw [Finset.card_eq_zero.mp ((card_colEntries _ j).trans (by rw [hcc, hμ0])),
      Finset.card_eq_zero.mp ((card_colEntries _ j).trans hμ0)]

/-- **Stanley's column-complement bijection** on bounded semistandard Young tableaux: for any shape
`μ ≤ rect m n`, complementing each column inside `Fin m` and reversing column order defines an
equivalence `BoundedSSYT m μ.val ≃ BoundedSSYT m (YoungDiagram.rectComplement μ).val`. -/
def rectComplementEquiv (μ : Set.Iic (YoungDiagram.rect m n)) :
    BoundedSSYT m μ.val ≃ BoundedSSYT m (YoungDiagram.rectComplement μ).val where
  toFun := rectComplementFun μ
  invFun T :=
    castShape (congrArg Subtype.val (YoungDiagram.rectComplement_rectComplement μ))
      (rectComplementFun (YoungDiagram.rectComplement μ) T)
  left_inv T := rectComplementFun_involutive μ T
  right_inv T := by
    refine ext_of_colEntries_eq fun j ↦ ?_
    by_cases hj : j < n
    · rw [colEntries_rectComplementFun _ _ hj, colEntries_castShape,
        colEntries_rectComplementFun _ _ (by omega), compl_compl]
      have hidx : n - 1 - (n - 1 - j) = j := by omega
      rw [hidx]
    · have h0 : (YoungDiagram.rectComplement μ : YoungDiagram).colLen j = 0 :=
        YoungDiagram.colLen_rectComplement_of_le μ (not_lt.mp hj)
      rw [Finset.card_eq_zero.mp ((card_colEntries _ j).trans h0),
        Finset.card_eq_zero.mp ((card_colEntries _ j).trans h0)]

/-- Column letter-sets of `rectComplementEquiv μ T` for `j < n`. -/
@[simp]
theorem colEntries_rectComplementEquiv (μ : Set.Iic (YoungDiagram.rect m n))
    (T : BoundedSSYT m μ.val) {j : ℕ} (hj : j < n) :
    (rectComplementEquiv μ T).colEntries j = (T.colEntries (n - 1 - j))ᶜ :=
  colEntries_rectComplementFun μ T hj

/-- Column letter-sets of `(rectComplementEquiv μ).symm T` for `j < n`. -/
@[simp]
theorem colEntries_rectComplementEquiv_symm (μ : Set.Iic (YoungDiagram.rect m n))
    (T : BoundedSSYT m (YoungDiagram.rectComplement μ).val) {j : ℕ} (hj : j < n) :
    ((rectComplementEquiv μ).symm T).colEntries j = (T.colEntries (n - 1 - j))ᶜ := by
  change (castShape _ (rectComplementFun (YoungDiagram.rectComplement μ) T)).colEntries j = _
  rw [colEntries_castShape, colEntries_rectComplementFun _ T hj]

/-- In a bounded tableau of shape `μ ≤ rect m n`, the multiplicity of a letter `a : Fin m` is
the number of columns `j < n` containing `a`. -/
theorem weight_eq_card_filter_colEntries (h : μ ≤ YoungDiagram.rect m n)
    (T : BoundedSSYT m μ) (a : Fin m) :
    T.weight a = ((Finset.range n).filter fun j ↦ a ∈ T.colEntries j).card := by
  rw [weight_apply, SemistandardYoungTableau.content_apply]
  refine Finset.card_bij (fun c _ ↦ c.2) ?_ ?_ ?_
  · rintro ⟨i, j⟩ hc
    rw [Finset.mem_filter] at hc
    have hmem : (i, j) ∈ μ := (YoungDiagram.mem_cells _).mp hc.1
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (YoungDiagram.mem_rect.mp (h hmem)).2,
        (mem_colEntries T j a).mpr ⟨i, YoungDiagram.mem_iff_lt_colLen.mp hmem, hc.2⟩⟩
  · rintro ⟨i₁, j₁⟩ hc₁ ⟨i₂, j₂⟩ hc₂ (rfl : j₁ = j₂)
    rw [Finset.mem_filter] at hc₁ hc₂
    have heq : T.val i₁ j₁ = T.val i₂ j₁ := hc₁.2.trans hc₂.2.symm
    rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
    · exact absurd heq (ne_of_lt (T.val.col_strict hlt ((YoungDiagram.mem_cells _).mp hc₂.1)))
    · rfl
    · exact absurd heq (ne_of_gt (T.val.col_strict hgt ((YoungDiagram.mem_cells _).mp hc₁.1)))
  · intro j hj
    obtain ⟨i, hi, hia⟩ := (mem_colEntries T j a).mp (Finset.mem_filter.mp hj).2
    exact ⟨(i, j), Finset.mem_filter.mpr
      ⟨(YoungDiagram.mem_cells _).mpr (YoungDiagram.mem_iff_lt_colLen.mpr hi), hia⟩, rfl⟩

/-- Every letter `a : Fin m` occurs at most `n` times in a bounded tableau of shape
`μ ≤ rect m n`. -/
theorem weight_le_of_le_rectangle (h : μ ≤ YoungDiagram.rect m n) (T : BoundedSSYT m μ)
    (a : Fin m) : T.weight a ≤ n := by
  rw [weight_eq_card_filter_colEntries h T a]
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range n)

/-- **Weight-complementarity identity**: for every letter `a : Fin m`, the multiplicities of `a` in
`T` and in `rectComplementEquiv μ T` sum to `n`. -/
theorem weight_rectComplementEquiv_add (μ : Set.Iic (YoungDiagram.rect m n))
    (T : BoundedSSYT m μ.val) (a : Fin m) :
    (rectComplementEquiv μ T).weight a + T.weight a = n := by
  rw [weight_eq_card_filter_colEntries (YoungDiagram.rectComplement μ).property
      (rectComplementEquiv μ T) a,
    weight_eq_card_filter_colEntries μ.property T a]
  have hrev : ((Finset.range n).filter fun j ↦ a ∈ (rectComplementEquiv μ T).colEntries j).card =
      ((Finset.range n).filter fun k ↦ a ∉ T.colEntries k).card := by
    refine Finset.card_bij (fun j _ ↦ n - 1 - j) ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_filter, Finset.mem_range] at hj
      rw [colEntries_rectComplementEquiv μ T hj.1, Finset.mem_compl] at hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hj.2⟩
    · intro j₁ hj₁ j₂ hj₂ heq
      have h₁ : j₁ < n := Finset.mem_range.mp (Finset.mem_filter.mp hj₁).1
      have h₂ : j₂ < n := Finset.mem_range.mp (Finset.mem_filter.mp hj₂).1; omega
    · intro k hk
      rw [Finset.mem_filter, Finset.mem_range] at hk
      refine ⟨n - 1 - k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, by omega⟩
      rw [colEntries_rectComplementEquiv μ T (by omega), Finset.mem_compl]
      have hidx : n - 1 - (n - 1 - k) = k := by omega
      rw [hidx]; exact hk.2
  rw [hrev, add_comm]
  exact (Finset.card_filter_add_card_filter_not _).trans (Finset.card_range n)

/-- Content form of `weight_rectComplementEquiv_add`: for every letter `a : Fin m`, the contents of
`rectComplementEquiv μ T` and `T` at `a` sum to `n`. -/
theorem content_rectComplementEquiv_add (μ : Set.Iic (YoungDiagram.rect m n))
    (T : BoundedSSYT m μ.val) (a : Fin m) :
    (rectComplementEquiv μ T).val.content a + T.val.content a = n := by
  simpa only [← weight_apply] using weight_rectComplementEquiv_add μ T a

/-- Explicit subtraction formula for the weight of `rectComplementEquiv μ T`. -/
theorem weight_rectComplementEquiv (μ : Set.Iic (YoungDiagram.rect m n))
    (T : BoundedSSYT m μ.val) (a : Fin m) :
    (rectComplementEquiv μ T).weight a = n - T.weight a := by
  have := weight_rectComplementEquiv_add μ T a; omega

/-- Rectangle complementation preserves the number of bounded semistandard Young tableaux. -/
theorem card_boundedSSYT_rectComplement (μ : Set.Iic (YoungDiagram.rect m n)) :
    Nat.card (BoundedSSYT m (YoungDiagram.rectComplement μ).val) =
      Nat.card (BoundedSSYT m μ.val) :=
  (Nat.card_congr (rectComplementEquiv μ)).symm

end BoundedSSYT

/-! ### Schur contragredient duality -/

section ContragredientDuality

variable {R S : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]

/-- Evaluating `diagramSchurPoly m R μ` via `MvPolynomial.aeval` sums the tableau monomials
`∏ i, x i ^ T.weight i` over all bounded semistandard Young tableaux `T` of shape `μ`. -/
theorem aeval_diagramSchurPoly {m : ℕ} {μ : YoungDiagram} (x : Fin m → S) :
    aeval x (diagramSchurPoly m R μ) =
      ∑ T : BoundedSSYT m μ, ∏ i : Fin m, x i ^ BoundedSSYT.weight T i := by
  rw [diagramSchurPoly_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  rw [aeval_monomial, map_one, one_mul]
  exact Finsupp.prod_fintype _ _ fun _ ↦ pow_zero _

/-- **Cleared-denominator Schur contragredient duality**: whenever `μ ≤ rect m n` and families
`x, y : Fin m → S` satisfy `x i * y i = p` for every `i`,
`(∏ i, x i) ^ n * s_μ(y) = p ^ |μ| * s_{μ^c}(x)`. -/
theorem aeval_diagramSchurPoly_rectComplement_of_mul_eq {m n : ℕ}
    (μ : Set.Iic (YoungDiagram.rect m n)) (x y : Fin m → S) (p : S)
    (hxy : ∀ i, x i * y i = p) :
    (∏ i : Fin m, x i) ^ n * aeval y (diagramSchurPoly m R μ.val) =
      p ^ μ.val.card * aeval x (diagramSchurPoly m R (YoungDiagram.rectComplement μ).val) := by
  rw [aeval_diagramSchurPoly, aeval_diagramSchurPoly, Finset.mul_sum, Finset.mul_sum]
  refine Fintype.sum_equiv (BoundedSSYT.rectComplementEquiv μ) _ _ fun T ↦ ?_
  calc (∏ i : Fin m, x i) ^ n * ∏ i : Fin m, y i ^ T.weight i
      = ∏ i : Fin m, (x i ^ n * y i ^ T.weight i) := by
          rw [← Finset.prod_pow, Finset.prod_mul_distrib]
    _ = ∏ i : Fin m, (x i ^ (BoundedSSYT.rectComplementEquiv μ T).weight i * p ^ T.weight i) := by
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        have hn := BoundedSSYT.weight_rectComplementEquiv_add μ T i
        calc x i ^ n * y i ^ T.weight i
            = x i ^ ((BoundedSSYT.rectComplementEquiv μ T).weight i + T.weight i) *
                y i ^ T.weight i := by rw [hn]
          _ = x i ^ (BoundedSSYT.rectComplementEquiv μ T).weight i *
                (x i * y i) ^ T.weight i := by rw [pow_add, mul_assoc, ← mul_pow]
          _ = x i ^ (BoundedSSYT.rectComplementEquiv μ T).weight i * p ^ T.weight i := by rw [hxy i]
    _ = p ^ μ.val.card * ∏ i : Fin m, x i ^ (BoundedSSYT.rectComplementEquiv μ T).weight i := by
        rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, BoundedSSYT.sum_weight, mul_comm]

/-- **Schur contragredient duality for inverse pairs** over any commutative semiring `S` with
`[Algebra R S]`: whenever `μ ≤ rect m n` and `x i * y i = 1` for all `i : Fin m`,
`s_{μ^c}(x) = (∏ i, x i) ^ n * s_μ(y)`. -/
theorem aeval_diagramSchurPoly_rectComplement_of_mul_eq_one {m n : ℕ}
    (μ : Set.Iic (YoungDiagram.rect m n)) (x y : Fin m → S) (hxy : ∀ i, x i * y i = 1) :
    aeval x (diagramSchurPoly m R (YoungDiagram.rectComplement μ).val) =
      (∏ i : Fin m, x i) ^ n * aeval y (diagramSchurPoly m R μ.val) := by
  simpa only [one_pow, one_mul] using
    (aeval_diagramSchurPoly_rectComplement_of_mul_eq (R := R) μ x y 1 hxy).symm

/-- **Schur contragredient duality on units**: for any family of units `u : Fin m → Sˣ` and any
`μ ≤ rect m n`, `s_{μ^c}(u) = (∏ i, u_i) ^ n * s_μ(u⁻¹)`. -/
theorem aeval_diagramSchurPoly_rectComplement_units {m n : ℕ}
    (μ : Set.Iic (YoungDiagram.rect m n)) (u : Fin m → Sˣ) :
    aeval (fun i ↦ (u i : S)) (diagramSchurPoly m R (YoungDiagram.rectComplement μ).val) =
      (∏ i : Fin m, (u i : S)) ^ n *
        aeval (fun i ↦ (((u i)⁻¹ : Sˣ) : S)) (diagramSchurPoly m R μ.val) :=
  aeval_diagramSchurPoly_rectComplement_of_mul_eq_one μ _ _ fun i ↦ Units.mul_inv (u i)

/-- **Schur contragredient duality over a semifield `K`** (in particular, any field):
for `x : Fin m → K` with all coordinates nonzero and `μ ≤ rect m n`,
`s_{μ^c}(x) = (∏ i, x_i) ^ n * s_μ(x⁻¹)`. -/
theorem aeval_diagramSchurPoly_rectComplement_inv {K : Type*} [Semifield K] [Algebra R K]
    {m n : ℕ} (μ : Set.Iic (YoungDiagram.rect m n)) (x : Fin m → K) (hx : ∀ i, x i ≠ 0) :
    aeval x (diagramSchurPoly m R (YoungDiagram.rectComplement μ).val) =
      (∏ i : Fin m, x i) ^ n * aeval (fun i ↦ (x i)⁻¹) (diagramSchurPoly m R μ.val) :=
  aeval_diagramSchurPoly_rectComplement_of_mul_eq_one μ x (fun i ↦ (x i)⁻¹) fun i ↦
    mul_inv_cancel₀ (hx i)

end ContragredientDuality

section EvalAndPolynomial

variable {R : Type*} [CommSemiring R]

/-- `MvPolynomial.eval` form of Schur contragredient duality for inverse pairs in `R`. -/
theorem eval_diagramSchurPoly_rectComplement_of_mul_eq_one {m n : ℕ}
    (μ : Set.Iic (YoungDiagram.rect m n)) (x y : Fin m → R) (hxy : ∀ i, x i * y i = 1) :
    eval x (diagramSchurPoly m R (YoungDiagram.rectComplement μ).val) =
      (∏ i : Fin m, x i) ^ n * eval y (diagramSchurPoly m R μ.val) :=
  aeval_diagramSchurPoly_rectComplement_of_mul_eq_one (R := R) (S := R) μ x y hxy

/-- `MvPolynomial.eval` form of Schur contragredient duality on units `u : Fin m → Rˣ`. -/
theorem eval_diagramSchurPoly_rectComplement_units {m n : ℕ}
    (μ : Set.Iic (YoungDiagram.rect m n)) (u : Fin m → Rˣ) :
    eval (fun i ↦ (u i : R)) (diagramSchurPoly m R (YoungDiagram.rectComplement μ).val) =
      (∏ i : Fin m, (u i : R)) ^ n *
        eval (fun i ↦ (((u i)⁻¹ : Rˣ) : R)) (diagramSchurPoly m R μ.val) :=
  eval_diagramSchurPoly_rectComplement_of_mul_eq_one μ _ _ fun i ↦ Units.mul_inv (u i)

/-- **Cleared-denominator polynomial form of Schur contragredient duality** inside
`MvPolynomial (Fin m) R`: substituting the elementary cofactors `∏ k ≠ i, X k` into `s_μ` yields
`(∏ i, X i) ^ n * s_μ(∏_{k ≠ 0} X_k, …, ∏_{k ≠ m-1} X_k) = (∏ i, X i) ^ |μ| * s_{μ^c}(X)`. -/
theorem prod_X_pow_mul_aeval_diagramSchurPoly {m n : ℕ} (μ : Set.Iic (YoungDiagram.rect m n)) :
    (∏ i : Fin m, (X i : MvPolynomial (Fin m) R)) ^ n *
        aeval (fun i : Fin m ↦ ∏ k ∈ Finset.univ.erase i, (X k : MvPolynomial (Fin m) R))
          (diagramSchurPoly m R μ.val) =
      (∏ i : Fin m, (X i : MvPolynomial (Fin m) R)) ^ μ.val.card *
        diagramSchurPoly m R (YoungDiagram.rectComplement μ).val := by
  have heq := aeval_diagramSchurPoly_rectComplement_of_mul_eq (R := R)
    (S := MvPolynomial (Fin m) R) μ (X : Fin m → MvPolynomial (Fin m) R)
    (fun i ↦ ∏ k ∈ Finset.univ.erase i, (X k : MvPolynomial (Fin m) R))
    (∏ k : Fin m, (X k : MvPolynomial (Fin m) R))
    (fun i ↦ Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i))
  rwa [MvPolynomial.aeval_X_left_apply] at heq

/-- **Kostka-coefficient complementarity**: for `μ ≤ rect m n` and complementary exponent
vectors `d' i + d i = n`, the coefficient of `x^{d'}` in `s_{μ^c}` equals the coefficient of `x^d`
in `s_μ`. -/
theorem coeff_diagramSchurPoly_rectComplement {m n : ℕ} (μ : Set.Iic (YoungDiagram.rect m n))
    {d d' : Fin m →₀ ℕ} (hd : ∀ i, d' i + d i = n) :
    (diagramSchurPoly m R (YoungDiagram.rectComplement μ).val).coeff d' =
      (diagramSchurPoly m R μ.val).coeff d := by
  classical
  rw [diagramSchurPoly_eq_sum, diagramSchurPoly_eq_sum, coeff_sum, coeff_sum]
  simp only [coeff_monomial]
  refine (Fintype.sum_equiv (BoundedSSYT.rectComplementEquiv μ) _ _ fun T ↦ ?_).symm
  congr 1; refine propext ⟨fun hT ↦ ?_, fun hT ↦ ?_⟩
  · ext i
    have h1 := BoundedSSYT.weight_rectComplementEquiv_add μ T i
    have h2 := hd i; have h3 : T.weight i = d i := (DFunLike.congr_fun hT i).symm; omega
  · ext i
    have h1 := BoundedSSYT.weight_rectComplementEquiv_add μ T i
    have h2 := hd i
    have h3 : (BoundedSSYT.rectComplementEquiv μ T).weight i = d' i :=
      (DFunLike.congr_fun hT i).symm
    omega

end EvalAndPolynomial

/-- **Schur polynomial of a rectangular diagram**: in `m` variables, the Schur polynomial of
`rect m n` is `(∏ i, X i) ^ n`. -/
theorem diagramSchurPoly_rectangle (m n : ℕ) (R : Type*) [CommSemiring R] :
    diagramSchurPoly m R (YoungDiagram.rect m n) =
      (∏ i : Fin m, (X i : MvPolynomial (Fin m) R)) ^ n := by
  have h := diagramSchurPoly_eq_prod_X_pow_mul_of_rowLen_eq_add (N := m) (c := n)
    (μ := ⊥) (ν := YoungDiagram.rect m n) R (by simp)
    (by rw [YoungDiagram.colLen_rect]; split_ifs <;> omega)
    (fun j hj ↦ by simp [hj])
  simpa [diagramSchurPoly_bot] using h

/-! ### Concrete non-vacuity witnesses -/

section Witnesses

private def diagTwoOne : YoungDiagram := YoungDiagram.ofRowLens [2, 1] (by decide)

private def diagOne : YoungDiagram := YoungDiagram.ofRowLens [1] (by decide)

private theorem colLen_diagTwoOne : diagTwoOne.colLen 0 = 2 := by
  rw [diagTwoOne, ← YoungDiagram.length_rowLens,
    YoungDiagram.rowLens_ofRowLens_eq_self (by decide)]; rfl

private theorem colLen_diagOne : diagOne.colLen 0 = 1 := by
  rw [diagOne, ← YoungDiagram.length_rowLens,
    YoungDiagram.rowLens_ofRowLens_eq_self (by decide)]; rfl

private theorem rowLen_diagTwoOne (i : ℕ) :
    diagTwoOne.rowLen i = if i = 0 then 2 else if i = 1 then 1 else 0 := by
  rcases i with _ | _ | i
  · simpa [diagTwoOne] using
      YoungDiagram.rowLen_ofRowLens (w := [2, 1]) (hw := by decide) ⟨0, by decide⟩
  · simpa [diagTwoOne] using
      YoungDiagram.rowLen_ofRowLens (w := [2, 1]) (hw := by decide) ⟨1, by decide⟩
  · simpa using YoungDiagram.rowLen_eq_zero_iff.mpr (by rw [colLen_diagTwoOne]; omega)

private theorem rowLen_diagOne (i : ℕ) : diagOne.rowLen i = if i = 0 then 1 else 0 := by
  rcases i with _ | i
  · simpa [diagOne] using YoungDiagram.rowLen_ofRowLens (w := [1]) (hw := by decide) ⟨0, by decide⟩
  · simpa using YoungDiagram.rowLen_eq_zero_iff.mpr (by rw [colLen_diagOne]; omega)

/-- Concrete `[Nontrivial R]` witness for rectangle complementation and Schur contragredient
duality: exhibits both a self-complementary diagram `(2, 1) ≤ rect 3 2` and a non-self-complementary
diagram `(1) ≤ rect 2 2` with complement `(2, 1)`, all carrying nonzero Schur polynomials and
satisfying unit contragredient duality. -/
theorem exists_rectComplement_schur_duality_witness (R : Type*) [CommSemiring R] [Nontrivial R] :
    (∃ μ : Set.Iic (YoungDiagram.rect 3 2),
      YoungDiagram.rectComplement μ = μ ∧ diagramSchurPoly 3 R μ.val ≠ 0) ∧
    (∃ μ : Set.Iic (YoungDiagram.rect 2 2),
      YoungDiagram.rectComplement μ ≠ μ ∧ diagramSchurPoly 2 R μ.val ≠ 0 ∧
      diagramSchurPoly 2 R (YoungDiagram.rectComplement μ).val ≠ 0 ∧
      ∀ u : Fin 2 → Rˣ,
        eval (fun i ↦ (u i : R)) (diagramSchurPoly 2 R (YoungDiagram.rectComplement μ).val) =
          (∏ i : Fin 2, (u i : R)) ^ 2 *
            eval (fun i ↦ (((u i)⁻¹ : Rˣ) : R)) (diagramSchurPoly 2 R μ.val)) := by
  have h21_le : diagTwoOne ≤ YoungDiagram.rect 3 2 := by
    rw [YoungDiagram.le_rect_iff, colLen_diagTwoOne, rowLen_diagTwoOne]
    simp only [↓reduceIte]; omega
  let μ21 : Set.Iic (YoungDiagram.rect 3 2) := ⟨diagTwoOne, h21_le⟩
  have h21_comp : YoungDiagram.rectComplement μ21 = μ21 := by
    apply Subtype.ext
    refine YoungDiagram.rowLen_injective (funext fun i ↦ ?_)
    rw [YoungDiagram.rowLen_rectComplement_eq_ite, rowLen_diagTwoOne, rowLen_diagTwoOne]
    split_ifs <;> omega
  have h1_le : diagOne ≤ YoungDiagram.rect 2 2 := by
    rw [YoungDiagram.le_rect_iff, colLen_diagOne, rowLen_diagOne]
    simp only [↓reduceIte]; omega
  let μ1 : Set.Iic (YoungDiagram.rect 2 2) := ⟨diagOne, h1_le⟩
  have h1_comp : (YoungDiagram.rectComplement μ1 : YoungDiagram) = diagTwoOne := by
    refine YoungDiagram.rowLen_injective (funext fun i ↦ ?_)
    rw [YoungDiagram.rowLen_rectComplement_eq_ite, rowLen_diagOne, rowLen_diagTwoOne]
    split_ifs <;> omega
  refine ⟨⟨μ21, h21_comp, diagramSchurPoly_ne_zero (by rw [colLen_diagTwoOne]; omega)⟩,
    ⟨μ1, ?_, diagramSchurPoly_ne_zero (by rw [colLen_diagOne]; omega), ?_,
      fun u ↦ eval_diagramSchurPoly_rectComplement_units μ1 u⟩⟩
  · intro heq
    have hval : (YoungDiagram.rectComplement μ1 : YoungDiagram) = diagOne :=
      congrArg Subtype.val heq
    rw [h1_comp] at hval
    have := congrArg (fun ν : YoungDiagram ↦ ν.colLen 0) hval
    rw [colLen_diagTwoOne, colLen_diagOne] at this; omega
  · rw [h1_comp]; exact diagramSchurPoly_ne_zero (by rw [colLen_diagTwoOne])

end Witnesses

end TauCeti
