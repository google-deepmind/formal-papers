module

public import PaperLib.Combinatorics.AlternatingSignMatrix.Basic
public import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Monotone Triangles and the Alternating Sign Matrix Bijection

This module formalizes **monotone triangles** (also called strict Gelfand–Tsetlin patterns), their
canonical explicit bijection with alternating sign matrices
(`AlternatingSignMatrix.equivMonotoneTriangle`), and the entry-classification statistics (special,
left-leaning, right-leaning entries and row difference weights) governing weighted
monotone-triangle enumerations and determinantal formulas.

A **monotone triangle** of order `n` (`MonotoneTriangle n`) is a triangular integer array
`M i j : ℤ` (`0 ≤ i < n`, `0 ≤ j ≤ i`) whose rows are strictly increasing (`M i j < M i (j + 1)`)
and whose northeast and southeast diagonals are weakly increasing
(`M (i + 1) j ≤ M i j ≤ M (i + 1) (j + 1)`).

## Main declarations

* `MonotoneTriangle`: structure of monotone triangles of order `n` with `@[ext]`, `CoeFun`,
  `DecidableEq`, strict row monotonicity (`strictMono_row`), and diagonal bounds.
* `MonotoneTriangle.bottomRow`, `MonotoneTriangleWithBottom`: bottom-row accessor (`StrictMono`)
  and subtype of monotone triangles with prescribed bottom row `k : Fin n → ℤ`, equipped with entry
  interval bounds (`bottomRow_zero_le`, `le_bottomRow_last`) and canonical `Fintype` instance.
* `AlternatingSignMatrix.toMonotoneTriangle`, `MonotoneTriangle.toAlternatingSignMatrix`,
  `AlternatingSignMatrix.equivMonotoneTriangle`: explicit, `Classical.choose`-free bijection
  between `AlternatingSignMatrix n` and `{M : MonotoneTriangle n // ∀ j, M.bottomRow j = j + 1}`
  induced by `{0, 1}` partial column sums.
* `MonotoneTriangle.IsSpecial`, `MonotoneTriangle.IsLeftLeaning`,
  `MonotoneTriangle.IsRightLeaning`: classification of non-bottom entries (`i + 1 < n`, `j ≤ i`),
  together with `MonotoneTriangle.isLeftLeaning_or_isSpecial_or_isRightLeaning` and pairwise
  disjointness.
* `MonotoneTriangle.specialCountRow`, `MonotoneTriangle.leftLeanCountRow`,
  `MonotoneTriangle.rightLeanCountRow`, `MonotoneTriangle.specialCount`,
  `MonotoneTriangle.leftLeanCount`, `MonotoneTriangle.rightLeanCount`, and
  `MonotoneTriangle.rowDiffWeight`: row and total classification counts (vanishing for
  `n - 1 ≤ i`, with shifted `0`-row accessors realizing the `s_0 = l_0 = r_0 = 0` convention) and
  the row difference statistic `d_{i+1}(M)`, culminating in
  `AlternatingSignMatrix.specialCount_toMonotoneTriangle` (`M.specialCount = A.negOneCount`).

## References

* Florian Aigner, Ilse Fischer, *The relation between alternating sign matrices and descending
  plane partitions: $n+3$ pairs of equivalent statistics*, arXiv:2106.11568 (2021) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

/-! ### 1. Monotone Triangles, Bottom Rows, and Finiteness -/

/-- A **monotone triangle** of order `n` is a triangular array of integers
`val : ∀ i : Fin n, Fin (i.1 + 1) → ℤ` that is strictly increasing along every row and weakly
increasing along northeast (`↙↗`) and southeast (`↖↘`) diagonals:
`val ⟨i + 1, hi⟩ j.castSucc ≤ val i j ≤ val ⟨i + 1, hi⟩ j.succ`. -/
@[ext]
structure MonotoneTriangle (n : ℕ) where
  /-- Entry `M i j` at `0`-indexed row `i : Fin n` and column `j : Fin (i.1 + 1)`. -/
  val : ∀ i : Fin n, Fin (i.val + 1) → ℤ
  /-- Strict increase along every row: `val i j.castSucc < val i j.succ`. -/
  row_strict' : ∀ (i : Fin n) (j : Fin i.val), val i j.castSucc < val i j.succ
  /-- Weak increase along northeast diagonals: `val ⟨i.1 + 1, hi⟩ j.castSucc ≤ val i j`. -/
  ne_le' : ∀ (i : Fin n) (hi : i.val + 1 < n) (j : Fin (i.val + 1)),
    val ⟨i.val + 1, hi⟩ j.castSucc ≤ val i j
  /-- Weak increase along southeast diagonals: `val i j ≤ val ⟨i.1 + 1, hi⟩ j.succ`. -/
  se_le' : ∀ (i : Fin n) (hi : i.val + 1 < n) (j : Fin (i.val + 1)),
    val i j ≤ val ⟨i.val + 1, hi⟩ j.succ

namespace MonotoneTriangle

section BasicAPI

variable {n : ℕ}

/-- Function-like entry access `M i j` for `M : MonotoneTriangle n`. -/
instance instCoeFun : CoeFun (MonotoneTriangle n) (fun _ ↦ ∀ i : Fin n, Fin (i.val + 1) → ℤ) where
  coe := val

/-- Pointwise extensionality for `MonotoneTriangle n`. -/
theorem ext_apply {M₁ M₂ : MonotoneTriangle n}
    (h : ∀ (i : Fin n) (j : Fin (i.val + 1)), M₁ i j = M₂ i j) : M₁ = M₂ :=
  MonotoneTriangle.ext (funext fun i ↦ funext (h i))

/-- Decidable equality on `MonotoneTriangle n`. -/
instance instDecidableEq : DecidableEq (MonotoneTriangle n) :=
  fun M₁ M₂ ↦ decidable_of_iff (M₁.val = M₂.val) MonotoneTriangle.ext_iff.symm

/-- Adjacent entries in row `i` satisfy `M i j.castSucc < M i j.succ`. -/
theorem row_strict (M : MonotoneTriangle n) (i : Fin n) (j : Fin i.val) :
    M i j.castSucc < M i j.succ := M.row_strict' i j

/-- Every row `M i : Fin (i.1 + 1) → ℤ` of a monotone triangle is strictly monotone. -/
theorem strictMono_row (M : MonotoneTriangle n) (i : Fin n) : StrictMono (M i) :=
  Fin.strictMono_iff_lt_succ.mpr (M.row_strict i)

/-- Northeast diagonal inequality for general `i : Fin n` with `hi : i.1 + 1 < n`. -/
theorem ne_le (M : MonotoneTriangle n) (i : Fin n) (hi : i.val + 1 < n) (j : Fin (i.val + 1)) :
    M ⟨i.val + 1, hi⟩ j.castSucc ≤ M i j := M.ne_le' i hi j

/-- Southeast diagonal inequality for general `i : Fin n` with `hi : i.1 + 1 < n`. -/
theorem se_le (M : MonotoneTriangle n) (i : Fin n) (hi : i.val + 1 < n) (j : Fin (i.val + 1)) :
    M i j ≤ M ⟨i.val + 1, hi⟩ j.succ := M.se_le' i hi j

/-- Northeast diagonal inequality on `MonotoneTriangle (m + 1)` in `Fin.succ` / `Fin.castSucc`
form: `M i.succ j.castSucc ≤ M i.castSucc j`. -/
theorem ne_le_succ {m : ℕ} (M : MonotoneTriangle (m + 1)) (i : Fin m) (j : Fin (i.val + 1)) :
    M i.succ j.castSucc ≤ M i.castSucc j :=
  M.ne_le i.castSucc (Nat.succ_lt_succ i.isLt) j

/-- Southeast diagonal inequality on `MonotoneTriangle (m + 1)` in `Fin.succ` / `Fin.castSucc`
form: `M i.castSucc j ≤ M i.succ j.succ`. -/
theorem se_le_succ {m : ℕ} (M : MonotoneTriangle (m + 1)) (i : Fin m) (j : Fin (i.val + 1)) :
    M i.castSucc j ≤ M i.succ j.succ :=
  M.se_le i.castSucc (Nat.succ_lt_succ i.isLt) j

/-- The bottom row (`(n - 1)`-st row) of a monotone triangle `M : MonotoneTriangle n`, viewed as a
function `Fin n → ℤ`. -/
def bottomRow (M : MonotoneTriangle n) (j : Fin n) : ℤ :=
  M ⟨n - 1, Nat.sub_lt (Fin.pos j) Nat.one_pos⟩
    ⟨j.val, lt_of_lt_of_eq j.isLt (Nat.sub_add_cancel (Fin.pos j)).symm⟩

theorem bottomRow_def (M : MonotoneTriangle n) (j : Fin n) :
    M.bottomRow j =
      M ⟨n - 1, Nat.sub_lt (Fin.pos j) Nat.one_pos⟩
        ⟨j.val, lt_of_lt_of_eq j.isLt (Nat.sub_add_cancel (Fin.pos j)).symm⟩ :=
  rfl

@[simp]
theorem bottomRow_succ {m : ℕ} (M : MonotoneTriangle (m + 1)) (j : Fin (m + 1)) :
    M.bottomRow j = M (Fin.last m) j := rfl

/-- The bottom row of a monotone triangle is strictly monotone. -/
theorem bottomRow_strictMono (M : MonotoneTriangle n) : StrictMono M.bottomRow := by
  intro j₁ j₂ hlt
  have hrow := M.strictMono_row ⟨n - 1, Nat.sub_lt (Fin.pos j₁) Nat.one_pos⟩
  exact @hrow ⟨j₁.val, lt_of_lt_of_eq j₁.isLt (Nat.sub_add_cancel (Fin.pos j₁)).symm⟩
    ⟨j₂.val, lt_of_lt_of_eq j₂.isLt (Nat.sub_add_cancel (Fin.pos j₁)).symm⟩ hlt

/-- Moving down-left along a northeast diagonal shows `M ⟨n - 1, _⟩ 0 ≤ M i 0 ≤ M i j`. -/
theorem bottomRow_zero_le (M : MonotoneTriangle n) (i : Fin n) (j : Fin (i.val + 1)) :
    M.bottomRow ⟨0, Fin.pos i⟩ ≤ M i j := by
  have h0 : M i ⟨0, Nat.zero_lt_succ i.val⟩ ≤ M i j :=
    (M.strictMono_row i).monotone (Fin.zero_le j)
  refine le_trans ?_ h0
  suffices ∀ d : ℕ, ∀ (r : Fin n), n - 1 - r.val = d →
      M.bottomRow ⟨0, Fin.pos r⟩ ≤ M r ⟨0, Nat.zero_lt_succ r.val⟩ from
    this (n - 1 - i.val) i rfl
  intro d
  induction d with
  | zero =>
    intro r hr
    have hr_eq : r.val = n - 1 := by have := r.isLt; omega
    have : M.bottomRow ⟨0, Fin.pos r⟩ =
        M ⟨n - 1, Nat.sub_lt (Fin.pos r) Nat.one_pos⟩ ⟨0, Nat.zero_lt_succ _⟩ := rfl
    rw [this]
    refine le_of_eq ?_
    rcases r with ⟨rv, hrv⟩
    subst hr_eq; rfl
  | succ d ih =>
    intro r hr
    have hr1 : r.val + 1 < n := by have := r.isLt; omega
    have hstep := M.ne_le r hr1 ⟨0, Nat.zero_lt_succ r.val⟩
    exact le_trans (ih ⟨r.val + 1, hr1⟩ (by simp; omega)) hstep

/-- Moving down-right along a southeast diagonal shows `M i j ≤ M i i ≤ M ⟨n - 1, _⟩ (n - 1)`. -/
theorem le_bottomRow_last (M : MonotoneTriangle n) (i : Fin n) (j : Fin (i.val + 1)) :
    M i j ≤ M.bottomRow ⟨n - 1, Nat.sub_lt (Fin.pos i) Nat.one_pos⟩ := by
  have hlast : M i j ≤ M i ⟨i.val, Nat.lt_succ_self i.val⟩ :=
    (M.strictMono_row i).monotone (Fin.le_def.mpr (Nat.le_of_lt_succ j.isLt))
  refine le_trans hlast ?_
  suffices ∀ d : ℕ, ∀ (r : Fin n), n - 1 - r.val = d →
      M r ⟨r.val, Nat.lt_succ_self r.val⟩ ≤
        M.bottomRow ⟨n - 1, Nat.sub_lt (Fin.pos r) Nat.one_pos⟩ from
    this (n - 1 - i.val) i rfl
  intro d
  induction d with
  | zero =>
    intro r hr
    have hr_eq : r.val = n - 1 := by have := r.isLt; omega
    have : M.bottomRow ⟨n - 1, Nat.sub_lt (Fin.pos r) Nat.one_pos⟩ =
        M ⟨n - 1, Nat.sub_lt (Fin.pos r) Nat.one_pos⟩
          ⟨n - 1, Nat.lt_succ_self (n - 1)⟩ := rfl
    rw [this]
    refine le_of_eq ?_
    rcases r with ⟨rv, hrv⟩
    subst hr_eq; rfl
  | succ d ih =>
    intro r hr
    have hr1 : r.val + 1 < n := by have := r.isLt; omega
    have hstep := M.se_le r hr1 ⟨r.val, Nat.lt_succ_self r.val⟩
    exact le_trans hstep (ih ⟨r.val + 1, hr1⟩ (by simp; omega))

end BasicAPI

end MonotoneTriangle

/-- Subtype of monotone triangles of order `n` having prescribed bottom row `k : Fin n → ℤ`. -/
def MonotoneTriangleWithBottom {n : ℕ} (k : Fin n → ℤ) : Type :=
  {M : MonotoneTriangle n // M.bottomRow = k}

namespace MonotoneTriangleWithBottom

variable {n : ℕ} {k : Fin n → ℤ}

/-- Decidable equality on `MonotoneTriangleWithBottom k`. -/
instance instDecidableEq : DecidableEq (MonotoneTriangleWithBottom k) :=
  inferInstanceAs (DecidableEq {M : MonotoneTriangle n // M.bottomRow = k})

/-- Unbundled predicate characterizing raw triangular arrays that form a `MonotoneTriangle n` with
prescribed bottom row `k`. -/
def IsMonotoneTriangleArray {n : ℕ} (k : Fin n → ℤ)
    (f : ∀ i : Fin n, Fin (i.val + 1) → ℤ) : Prop :=
  (∀ (i : Fin n) (j : Fin i.val), f i j.castSucc < f i j.succ) ∧
  (∀ (i : Fin n) (hi : i.val + 1 < n) (j : Fin (i.val + 1)),
    f ⟨i.val + 1, hi⟩ j.castSucc ≤ f i j) ∧
  (∀ (i : Fin n) (hi : i.val + 1 < n) (j : Fin (i.val + 1)),
    f i j ≤ f ⟨i.val + 1, hi⟩ j.succ) ∧
  (∀ j : Fin n,
    f ⟨n - 1, Nat.sub_lt (Fin.pos j) Nat.one_pos⟩
      ⟨j.val, lt_of_lt_of_eq j.isLt (Nat.sub_add_cancel (Fin.pos j)).symm⟩ = k j)

instance instDecidableIsMonotoneTriangleArray {n : ℕ} (k : Fin n → ℤ)
    (f : ∀ i : Fin n, Fin (i.val + 1) → ℤ) : Decidable (IsMonotoneTriangleArray k f) := by
  unfold IsMonotoneTriangleArray
  have : ∀ i : Fin n, Decidable (∀ (hi : i.val + 1 < n) (j : Fin (i.val + 1)),
      f ⟨i.val + 1, hi⟩ j.castSucc ≤ f i j) := fun _ ↦ inferInstance
  have : ∀ i : Fin n, Decidable (∀ (hi : i.val + 1 < n) (j : Fin (i.val + 1)),
      f i j ≤ f ⟨i.val + 1, hi⟩ j.succ) := fun _ ↦ inferInstance
  infer_instance

/-- Canonical embedding of `MonotoneTriangleWithBottom k` into bounded integer arrays with values
in `Finset.Icc (k 0) (k (n - 1))`. -/
def equivBoundedArray {n : ℕ} (k : Fin n → ℤ) :
    MonotoneTriangleWithBottom k ≃
      {g : (i : Fin n) → Fin (i.val + 1) →
          Finset.Icc (k ⟨0, Fin.pos i⟩) (k ⟨n - 1, Nat.sub_lt (Fin.pos i) Nat.one_pos⟩) //
        IsMonotoneTriangleArray k (fun i j ↦ (g i j : ℤ))} where
  toFun M :=
    ⟨fun i j ↦ ⟨M.val i j, Finset.mem_Icc.mpr
      ⟨(congrFun M.property _).symm.trans_le (M.val.bottomRow_zero_le i j),
       (M.val.le_bottomRow_last i j).trans_eq (congrFun M.property _)⟩⟩,
      ⟨M.val.row_strict, M.val.ne_le, M.val.se_le, fun j ↦ congrFun M.property j⟩⟩
  invFun g :=
    ⟨⟨fun i j ↦ (g.val i j : ℤ), g.property.1, g.property.2.1, g.property.2.2.1⟩, funext
        g.property.2.2.2⟩
  left_inv _ := Subtype.ext (MonotoneTriangle.ext_apply fun _ _ ↦ rfl)
  right_inv _ := Subtype.ext (funext fun _ ↦ funext fun _ ↦ rfl)

/-- For every prescribed bottom row `k : Fin n → ℤ`, the type `MonotoneTriangleWithBottom k` of
monotone triangles with bottom row `k` is finite (`Fintype`). -/
instance instFintype {n : ℕ} (k : Fin n → ℤ) : Fintype (MonotoneTriangleWithBottom k) :=
  Fintype.ofEquiv _ (equivBoundedArray k).symm

end MonotoneTriangleWithBottom

/-! ### 2. Explicit Bijection Between ASMs and Monotone Triangles -/

section BijectionHelpers

private theorem card_filter_le_orderEmbOfFin {n m : ℕ} (s : Finset (Fin n)) (hs : s.card = m)
    (j : Fin m) :
    (s.filter fun x ↦ x ≤ s.orderEmbOfFin hs j).card = j.val + 1 := by
  have himg : s.filter (fun x ↦ x ≤ s.orderEmbOfFin hs j) =
      (Finset.univ.filter fun k : Fin m ↦ k ≤ j).map (s.orderEmbOfFin hs).toEmbedding := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and,
      RelEmbedding.coe_toEmbedding]
    refine ⟨fun ⟨hx, hle⟩ ↦ ?_, ?_⟩
    · obtain ⟨k, rfl⟩ : x ∈ Set.range (s.orderEmbOfFin hs) := by
        rw [Finset.range_orderEmbOfFin]; exact hx
      exact ⟨k, (s.orderEmbOfFin hs).map_rel_iff.mp hle, rfl⟩
    · rintro ⟨k, hkj, rfl⟩
      exact ⟨Finset.orderEmbOfFin_mem s hs k, (s.orderEmbOfFin hs).map_rel_iff.mpr hkj⟩
  rw [himg, Finset.card_map]
  have hfin : (Finset.univ.filter fun k : Fin m ↦ k ≤ j) = Finset.Iic j := by ext; simp
  rw [hfin, Fin.card_Iic]

private theorem orderEmbOfFin_le_iff_card_le {n m : ℕ} (s : Finset (Fin n)) (hs : s.card = m)
    (j : Fin m) (c : Fin n) :
    s.orderEmbOfFin hs j ≤ c ↔ j.val + 1 ≤ (s.filter fun x ↦ x ≤ c).card := by
  refine ⟨fun hle ↦ ?_, fun hcard ↦ ?_⟩
  · rw [← card_filter_le_orderEmbOfFin s hs j]
    exact Finset.card_le_card fun x hx ↦
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1, le_trans (Finset.mem_filter.mp hx).2 hle⟩
  · by_contra hgt
    rw [not_le] at hgt
    have hsub : s.filter (fun x ↦ x ≤ c) ⊆
        (Finset.univ.filter fun k : Fin m ↦ k < j).map (s.orderEmbOfFin hs).toEmbedding := by
      intro x hx
      rw [Finset.mem_filter] at hx
      obtain ⟨k, rfl⟩ : x ∈ Set.range (s.orderEmbOfFin hs) := by
        rw [Finset.range_orderEmbOfFin]; exact hx.1
      rw [Finset.mem_map]
      refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      by_contra hge
      rw [not_lt] at hge
      exact not_lt_of_ge (le_trans ((s.orderEmbOfFin hs).map_rel_iff.mpr hge) hx.2) hgt
    have hlt : (s.filter fun x ↦ x ≤ c).card ≤ j.val := by
      refine le_trans (Finset.card_le_card hsub) ?_
      rw [Finset.card_map]
      have hfin : (Finset.univ.filter fun k : Fin m ↦ k < j) = Finset.Iio j := by ext; simp
      rw [hfin, Fin.card_Iio]
    omega

private theorem interlace_iff_card_le_diff {n m : ℕ}
    (U V : Finset (Fin n)) (hU : U.card = m) (hV : V.card = m + 1) :
    (∀ j : Fin m,
      V.orderEmbOfFin hV j.castSucc ≤ U.orderEmbOfFin hU j ∧
        U.orderEmbOfFin hU j ≤ V.orderEmbOfFin hV j.succ) ↔
      ∀ c : Fin n,
        (U.filter (· ≤ c)).card ≤ (V.filter (· ≤ c)).card ∧
          (V.filter (· ≤ c)).card ≤ (U.filter (· ≤ c)).card + 1 := by
  refine ⟨fun hint c ↦ ?_, fun hdiff j ↦ ?_⟩
  · set k := (U.filter (· ≤ c)).card with hk_def
    have hk_le : k ≤ m := by rw [← hU]; exact Finset.card_filter_le U _
    refine ⟨?_, ?_⟩
    · rcases Nat.eq_zero_or_pos k with h0 | hpos
      · omega
      · let j₀ : Fin m := ⟨k - 1, by omega⟩
        have hu : U.orderEmbOfFin hU j₀ ≤ c :=
          (orderEmbOfFin_le_iff_card_le U hU j₀ c).mpr (by simp [j₀, ← hk_def]; omega)
        have hv : V.orderEmbOfFin hV j₀.castSucc ≤ c := le_trans (hint j₀).1 hu
        have hvc := (orderEmbOfFin_le_iff_card_le V hV j₀.castSucc c).mp hv
        simp only [Fin.val_castSucc, j₀] at hvc; omega
    · by_contra hgt
      rw [not_le] at hgt
      have hvc_le : (V.filter (· ≤ c)).card ≤ m + 1 := by
        rw [← hV]; exact Finset.card_filter_le V _
      have hk_lt : k < m := by omega
      let j₁ : Fin m := ⟨k, hk_lt⟩
      have hv : V.orderEmbOfFin hV j₁.succ ≤ c :=
        (orderEmbOfFin_le_iff_card_le V hV j₁.succ c).mpr (by simp [j₁]; omega)
      have hu : U.orderEmbOfFin hU j₁ ≤ c := le_trans (hint j₁).2 hv
      have huc := (orderEmbOfFin_le_iff_card_le U hU j₁ c).mp hu
      simp only [j₁, ← hk_def] at huc; omega
  · refine ⟨?_, ?_⟩
    · rw [orderEmbOfFin_le_iff_card_le V hV j.castSucc (U.orderEmbOfFin hU j),
        Fin.val_castSucc]
      have hcu := card_filter_le_orderEmbOfFin U hU j
      have hd := (hdiff (U.orderEmbOfFin hU j)).1
      omega
    · by_contra hgt
      rw [not_le] at hgt
      have hcu : (U.filter (· ≤ V.orderEmbOfFin hV j.succ)).card ≤ j.val := by
        by_contra hge
        rw [not_le] at hge
        exact not_le_of_gt hgt
          ((orderEmbOfFin_le_iff_card_le U hU j _).mpr hge)
      have hcv := card_filter_le_orderEmbOfFin V hV j.succ
      have hd := (hdiff (V.orderEmbOfFin hV j.succ)).2
      simp only [Fin.val_succ] at hcv
      omega

end BijectionHelpers

namespace AlternatingSignMatrix

/-- Partial column sum `S_{i, j} = ∑_{i' ≤ i} A_{i', j} ∈ {0, 1}` of an alternating sign matrix. -/
def partialColSum {n : ℕ} (A : AlternatingSignMatrix n) (i j : Fin n) : ℤ :=
  ∑ i' : Fin n with i' ≤ i, A i' j

theorem partialColSum_def {n : ℕ} (A : AlternatingSignMatrix n) (i j : Fin n) :
    A.partialColSum i j = ∑ i' : Fin n with i' ≤ i, A i' j := rfl

/-- The set of columns `j : Fin n` where the `i`-th partial column sum of `A` equals `1`. -/
def colOnesFinset {n : ℕ} (A : AlternatingSignMatrix n) (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun j : Fin n ↦ A.partialColSum i j = 1

theorem colOnesFinset_def {n : ℕ} (A : AlternatingSignMatrix n) (i : Fin n) :
    A.colOnesFinset i = Finset.univ.filter fun j : Fin n ↦ A.partialColSum i j = 1 := rfl

@[simp]
theorem partialColSum_eq_indicator {n : ℕ} (A : AlternatingSignMatrix n) (i j : Fin n) :
    A.partialColSum i j = if j ∈ A.colOnesFinset i then 1 else 0 := by
  have hp : A.partialColSum i j = 0 ∨ A.partialColSum i j = 1 :=
    A.partialColSum_eq_zero_or_one i j
  split_ifs with h
  · exact (Finset.mem_filter.mp h).2
  · exact hp.resolve_right fun h1 ↦ h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)

/-- In row `i`, exactly `i + 1` columns have partial column sum equal to `1`. -/
@[simp]
theorem card_colOnesFinset {n : ℕ} (A : AlternatingSignMatrix n) (i : Fin n) :
    (A.colOnesFinset i).card = i.val + 1 := by
  have hsum : (∑ j : Fin n, A.partialColSum i j) = ((A.colOnesFinset i).card : ℤ) := by
    simp [partialColSum_eq_indicator]
  have hrow : (∑ j : Fin n, A.partialColSum i j) = (i.val : ℤ) + 1 := by
    simp only [partialColSum]
    rw [Finset.sum_comm]
    simp only [A.rowSum_eq_one, Finset.sum_const]
    have hfin : (Finset.univ.filter fun i' : Fin n ↦ i' ≤ i) = Finset.Iic i := by ext; simp
    rw [hfin, Fin.card_Iic]
    simp
  omega

private theorem partialColSum_succ_sub {n : ℕ} (A : AlternatingSignMatrix n)
    (i : Fin n) (hi : i.val + 1 < n) (j : Fin n) :
    A.partialColSum ⟨i.val + 1, hi⟩ j - A.partialColSum i j = A ⟨i.val + 1, hi⟩ j := by
  simp only [partialColSum]
  have hsplit : (Finset.univ.filter fun i' : Fin n ↦ i' ≤ ⟨i.val + 1, hi⟩) =
      insert ⟨i.val + 1, hi⟩ (Finset.univ.filter fun i' : Fin n ↦ i' ≤ i) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.le_def,
      Fin.ext_iff]
    omega
  have hnot : (⟨i.val + 1, hi⟩ : Fin n) ∉ Finset.univ.filter (fun i' : Fin n ↦ i' ≤ i) := by
    intro hm
    have hle : i.val + 1 ≤ i.val := Fin.le_def.mp (Finset.mem_filter.mp hm).2
    omega
  rw [hsplit, Finset.sum_insert hnot]
  ring

private theorem colOnesFinset_interlace_aux {n : ℕ} (A : AlternatingSignMatrix n)
    (i : Fin n) (hi : i.val + 1 < n) (c : Fin n) :
    ((A.colOnesFinset i).filter (· ≤ c)).card ≤
      ((A.colOnesFinset ⟨i.val + 1, hi⟩).filter (· ≤ c)).card ∧
    ((A.colOnesFinset ⟨i.val + 1, hi⟩).filter (· ≤ c)).card ≤
      ((A.colOnesFinset i).filter (· ≤ c)).card + 1 := by
  have hcard : ∀ S : Finset (Fin n),
      (∑ c' : Fin n with c' ≤ c, if c' ∈ S then (1 : ℤ) else 0) =
        ((S.filter (· ≤ c)).card : ℤ) := by
    intro S
    rw [Finset.sum_boole]
    congr 1
    refine congrArg Finset.card ?_
    ext x; simp [and_comm]
  have hdiff : (((A.colOnesFinset ⟨i.val + 1, hi⟩).filter (· ≤ c)).card : ℤ) -
      (((A.colOnesFinset i).filter (· ≤ c)).card : ℤ) =
      ∑ c' : Fin n with c' ≤ c, A ⟨i.val + 1, hi⟩ c' := by
    simp_rw [← partialColSum_succ_sub A i hi, Finset.sum_sub_distrib, partialColSum_eq_indicator,
      hcard]
  rcases A.partialRowSum_eq_zero_or_one ⟨i.val + 1, hi⟩ c with h0 | h1 <;> omega

/-- The monotone triangle associated to an alternating sign matrix `A : AlternatingSignMatrix n`:
row `i` lists, in strictly increasing order, the `1`-indexed column positions (`j + 1`) where the
partial column sum `∑_{i' ≤ i} A i' j` equals `1`. -/
def toMonotoneTriangle {n : ℕ} (A : AlternatingSignMatrix n) : MonotoneTriangle n where
  val i j := (((A.colOnesFinset i).orderEmbOfFin (A.card_colOnesFinset i) j : Fin n) : ℤ) + 1
  row_strict' i j := by
    have hlt : ((A.colOnesFinset i).orderEmbOfFin (A.card_colOnesFinset i) j.castSucc : ℕ) <
        ((A.colOnesFinset i).orderEmbOfFin (A.card_colOnesFinset i) j.succ : ℕ) :=
      ((A.colOnesFinset i).orderEmbOfFin (A.card_colOnesFinset i)).strictMono
        (Fin.castSucc_lt_succ)
    omega
  ne_le' i hi j := by
    have hle : ((A.colOnesFinset ⟨i.val + 1, hi⟩).orderEmbOfFin
        (A.card_colOnesFinset ⟨i.val + 1, hi⟩) j.castSucc : ℕ) ≤
        ((A.colOnesFinset i).orderEmbOfFin (A.card_colOnesFinset i) j : ℕ) :=
      ((interlace_iff_card_le_diff (A.colOnesFinset i) (A.colOnesFinset ⟨i.val + 1, hi⟩)
        (A.card_colOnesFinset i) (A.card_colOnesFinset ⟨i.val + 1, hi⟩)).mpr
        (colOnesFinset_interlace_aux A i hi) j).1
    omega
  se_le' i hi j := by
    have hle : ((A.colOnesFinset i).orderEmbOfFin (A.card_colOnesFinset i) j : ℕ) ≤
        ((A.colOnesFinset ⟨i.val + 1, hi⟩).orderEmbOfFin
          (A.card_colOnesFinset ⟨i.val + 1, hi⟩) j.succ : ℕ) :=
      ((interlace_iff_card_le_diff (A.colOnesFinset i) (A.colOnesFinset ⟨i.val + 1, hi⟩)
        (A.card_colOnesFinset i) (A.card_colOnesFinset ⟨i.val + 1, hi⟩)).mpr
        (colOnesFinset_interlace_aux A i hi) j).2
    omega

@[simp]
theorem bottomRow_toMonotoneTriangle {n : ℕ} (A : AlternatingSignMatrix n) (j : Fin n) :
    A.toMonotoneTriangle.bottomRow j = (j : ℤ) + 1 := by
  let r : Fin n := ⟨n - 1, Nat.sub_lt (Fin.pos j) Nat.one_pos⟩
  have huniv : A.colOnesFinset r = Finset.univ := by
    ext c
    simp only [colOnesFinset, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    change (∑ i' : Fin n with i' ≤ r, A i' c) = 1
    have hall : (Finset.univ.filter fun i' : Fin n ↦ i' ≤ r) = Finset.univ := by
      ext i'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, Fin.le_def, r]
      have := i'.isLt; omega
    rw [hall, A.colSum_eq_one]
  have hid : (A.colOnesFinset r).orderEmbOfFin (A.card_colOnesFinset r) =
      Fin.castOrderIso (Nat.sub_add_cancel (Fin.pos j)) := by
    apply RelEmbedding.ext; intro k
    have huniq := Finset.orderEmbOfFin_unique (A.card_colOnesFinset r)
      (f := fun x : Fin (r.val + 1) ↦
        (Fin.castOrderIso (Nat.sub_add_cancel (Fin.pos j)) x : Fin n))
      (fun _ ↦ by rw [huniv]; exact Finset.mem_univ _)
      (Fin.castOrderIso _).strictMono
    exact (congrFun huniq k).symm
  change ((((A.colOnesFinset r).orderEmbOfFin (A.card_colOnesFinset r)
    ⟨j.val, lt_of_lt_of_eq j.isLt (Nat.sub_add_cancel (Fin.pos j)).symm⟩ : Fin n) : ℕ) : ℤ) + 1 =
    (j.val : ℤ) + 1
  rw [hid]; rfl

end AlternatingSignMatrix

namespace MonotoneTriangle

section InverseBijection

/-- For a monotone triangle `M : MonotoneTriangle n` with standard bottom row `1, 2, ..., n`, every
entry satisfies `1 ≤ M i j ≤ n`. -/
theorem one_le_and_le_of_bottomRow_std {n : ℕ} (M : MonotoneTriangle n)
    (hbot : ∀ j : Fin n, M.bottomRow j = (j : ℤ) + 1) (i : Fin n) (j : Fin (i.val + 1)) :
    1 ≤ M i j ∧ M i j ≤ n := by
  have hlo := M.bottomRow_zero_le i j
  have hhi := M.le_bottomRow_last i j
  rw [hbot ⟨0, Fin.pos i⟩] at hlo
  rw [hbot ⟨n - 1, Nat.sub_lt (Fin.pos i) Nat.one_pos⟩] at hhi
  simp only [Nat.cast_zero, zero_add] at hlo
  have hn : ((n - 1 : ℕ) : ℤ) + 1 = (n : ℤ) := by have := Fin.pos i; omega
  rw [hn] at hhi
  exact ⟨hlo, hhi⟩

/-- `0`-indexed column embedding `Fin (i.1 + 1) ↪o Fin n` obtained by subtracting `1` from row `i`
of a monotone triangle with standard bottom row `1, ..., n`. -/
def rowOrderEmb {n : ℕ} (M : MonotoneTriangle n)
    (hbot : ∀ j : Fin n, M.bottomRow j = (j : ℤ) + 1) (i : Fin n) : Fin (i.val + 1) ↪o Fin n :=
  OrderEmbedding.ofStrictMono
    (fun j ↦ ⟨(M i j - 1).toNat, by
      obtain ⟨h1, h2⟩ := M.one_le_and_le_of_bottomRow_std hbot i j
      omega⟩)
    (fun j₁ j₂ hlt ↦ by
      simp only [Fin.lt_def]
      have hm := M.strictMono_row i hlt
      obtain ⟨h1, _⟩ := M.one_le_and_le_of_bottomRow_std hbot i j₁
      obtain ⟨h2, _⟩ := M.one_le_and_le_of_bottomRow_std hbot i j₂
      omega)

@[simp]
theorem val_rowOrderEmb {n : ℕ} (M : MonotoneTriangle n)
    (hbot : ∀ j : Fin n, M.bottomRow j = (j : ℤ) + 1) (i : Fin n) (j : Fin (i.val + 1)) :
    (M.rowOrderEmb hbot i j : ℕ) = (M i j - 1).toNat := rfl

/-- The `Finset (Fin n)` of `0`-indexed column positions present in row `i` of `M`. -/
def rowFinset {n : ℕ} (M : MonotoneTriangle n)
    (hbot : ∀ j : Fin n, M.bottomRow j = (j : ℤ) + 1) (i : Fin n) : Finset (Fin n) :=
  Finset.univ.map (M.rowOrderEmb hbot i).toEmbedding

@[simp]
theorem card_rowFinset {n : ℕ} (M : MonotoneTriangle n)
    (hbot : ∀ j : Fin n, M.bottomRow j = (j : ℤ) + 1) (i : Fin n) :
    (M.rowFinset hbot i).card = i.val + 1 := by
  simp [rowFinset]

@[simp]
theorem orderEmbOfFin_rowFinset {n : ℕ} (M : MonotoneTriangle n)
    (hbot : ∀ j : Fin n, M.bottomRow j = (j : ℤ) + 1) (i : Fin n) :
    (M.rowFinset hbot i).orderEmbOfFin (M.card_rowFinset hbot i) = M.rowOrderEmb hbot i :=
  (Finset.orderEmbOfFin_unique' (M.card_rowFinset hbot i) fun x ↦ by
    simp [rowFinset]).symm

/-- Reconstruct an alternating sign matrix from a monotone triangle `M : MonotoneTriangle n` with
standard bottom row `1, 2, ..., n` by taking successive row differences of row indicator vectors. -/
def toAlternatingSignMatrix {n : ℕ} (M : MonotoneTriangle n)
    (hbot : ∀ j : Fin n, M.bottomRow j = (j : ℤ) + 1) : AlternatingSignMatrix n where
  toMatrix := Matrix.of fun i j : Fin n ↦
    (if j ∈ M.rowFinset hbot i then (1 : ℤ) else 0) -
      if h0 : 0 < i.val then
        (if j ∈ M.rowFinset hbot ⟨i.val - 1, by omega⟩ then (1 : ℤ) else 0)
      else 0
  isAlternatingSign' := by
    let ind : Fin n → Fin n → ℤ := fun i j ↦ if j ∈ M.rowFinset hbot i then 1 else 0
    have htel : ∀ i j : Fin n,
        (∑ i' : Fin n with i' ≤ i,
          (ind i' j - if h0 : 0 < i'.val then ind ⟨i'.val - 1, by omega⟩ j else 0)) = ind i j := by
      intro i j
      suffices ∀ k : ℕ, ∀ hk : k < n,
          (∑ i' : Fin n with i' ≤ ⟨k, hk⟩,
            (ind i' j - if h0 : 0 < i'.val then ind ⟨i'.val - 1, by omega⟩ j else 0)) =
            ind ⟨k, hk⟩ j from this i.val i.isLt
      intro k
      induction k with
      | zero =>
        intro hk
        have hset : (Finset.univ.filter fun i' : Fin n ↦ i' ≤ ⟨0, hk⟩) = {⟨0, hk⟩} := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            Fin.le_def, Fin.ext_iff]
          omega
        rw [hset, Finset.sum_singleton]; simp
      | succ k ih =>
        intro hk
        have hset : (Finset.univ.filter fun i' : Fin n ↦ i' ≤ ⟨k + 1, hk⟩) =
            insert ⟨k + 1, hk⟩ (Finset.univ.filter fun i' : Fin n ↦ i' ≤ ⟨k, by omega⟩) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.le_def,
            Fin.ext_iff]
          omega
        have hnot : (⟨k + 1, hk⟩ : Fin n) ∉
            Finset.univ.filter (fun i' : Fin n ↦ i' ≤ ⟨k, by omega⟩) := by
          intro hm
          have hle : k + 1 ≤ k := Fin.le_def.mp (Finset.mem_filter.mp hm).2
          omega
        rw [hset, Finset.sum_insert hnot, ih (by omega)]
        simp
    have hcard_le : ∀ (r : Fin n) (c : Fin n),
        (∑ c' : Fin n with c' ≤ c, ind r c') =
          (((M.rowFinset hbot r).filter (· ≤ c)).card : ℤ) := by
      intro r c
      simp only [ind]
      rw [Finset.sum_boole]
      congr 1
      refine congrArg Finset.card ?_
      ext x; simp [and_comm]
    have hrow_tot : ∀ r : Fin n, ∑ c' : Fin n, ind r c' = (r.val : ℤ) + 1 := by
      intro r
      simp only [ind]
      rw [Finset.sum_ite_mem, Finset.univ_inter]
      simp [card_rowFinset]
    have hint : ∀ (r : Fin n) (hr : r.val + 1 < n) (c : Fin n),
        ((M.rowFinset hbot r).filter (· ≤ c)).card ≤
          ((M.rowFinset hbot ⟨r.val + 1, hr⟩).filter (· ≤ c)).card ∧
        ((M.rowFinset hbot ⟨r.val + 1, hr⟩).filter (· ≤ c)).card ≤
          ((M.rowFinset hbot r).filter (· ≤ c)).card + 1 := by
      intro r hr c
      refine (interlace_iff_card_le_diff (M.rowFinset hbot r) (M.rowFinset hbot ⟨r.val + 1, hr⟩)
        (M.card_rowFinset hbot r) (M.card_rowFinset hbot ⟨r.val + 1, hr⟩)).mp (fun j ↦ ?_) c
      rw [orderEmbOfFin_rowFinset, orderEmbOfFin_rowFinset]
      obtain ⟨h1, _⟩ := M.one_le_and_le_of_bottomRow_std hbot r j
      obtain ⟨h2, _⟩ := M.one_le_and_le_of_bottomRow_std hbot ⟨r.val + 1, hr⟩ j.castSucc
      obtain ⟨h3, _⟩ := M.one_le_and_le_of_bottomRow_std hbot ⟨r.val + 1, hr⟩ j.succ
      have hne := M.ne_le r hr j
      have hse := M.se_le r hr j
      rw [Fin.le_def, Fin.le_def, val_rowOrderEmb, val_rowOrderEmb, val_rowOrderEmb]
      exact ⟨by omega, by omega⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i j
      simp only [Matrix.of_apply]
      split_ifs <;> omega
    · intro i j
      simp only [Matrix.of_apply]
      by_cases h0 : 0 < i.val
      · simp only [h0, dite_true, Finset.sum_sub_distrib]
        change (∑ j' : Fin n with j' ≤ j, ind i j') -
            (∑ j' : Fin n with j' ≤ j, ind ⟨i.val - 1, by omega⟩ j') = 0 ∨ _
        rw [hcard_le, hcard_le]
        have hi_eq : (⟨i.val - 1 + 1, by omega⟩ : Fin n) = i := by ext; simp; omega
        have hb := hint ⟨i.val - 1, by omega⟩ (by simp; omega) j
        simp only [hi_eq] at hb
        omega
      · simp only [h0, dite_false, sub_zero]
        change (∑ j' : Fin n with j' ≤ j, ind i j') = 0 ∨ _
        rw [hcard_le]
        have hle : ((M.rowFinset hbot i).filter (· ≤ j)).card ≤ i.val + 1 := by
          rw [← M.card_rowFinset hbot i]; exact Finset.card_filter_le _ _
        have hi0 : i.val = 0 := by omega
        omega
    · intro i j
      simp only [Matrix.of_apply]
      rw [htel i j]
      simp only [ind]; split_ifs <;> omega
    · intro i
      simp only [Matrix.of_apply]
      by_cases h0 : 0 < i.val
      · simp only [h0, dite_true, Finset.sum_sub_distrib]
        change (∑ j : Fin n, ind i j) - (∑ j : Fin n, ind ⟨i.val - 1, by omega⟩ j) = 1
        rw [hrow_tot, hrow_tot]
        simp only [Nat.cast_sub h0, Nat.cast_one]
        ring
      · simp only [h0, dite_false, sub_zero]
        change (∑ j : Fin n, ind i j) = 1
        rw [hrow_tot]; have : i.val = 0 := by omega
        simp [this]
    · intro j
      simp only [Matrix.of_apply]
      let r : Fin n := ⟨n - 1, Nat.sub_lt (Fin.pos j) Nat.one_pos⟩
      have hall : (Finset.univ : Finset (Fin n)) = Finset.univ.filter (· ≤ r) := by
        ext i'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, true_iff, Fin.le_def, r]
        have := i'.isLt; omega
      rw [hall, htel r j]
      have hmem : j ∈ M.rowFinset hbot r := by
        rw [rowFinset, Finset.mem_map]
        refine ⟨⟨j.val, lt_of_lt_of_eq j.isLt (Nat.sub_add_cancel (Fin.pos j)).symm⟩,
          Finset.mem_univ _, ?_⟩
        ext
        simp only [RelEmbedding.coe_toEmbedding, val_rowOrderEmb]
        have hb : M r ⟨j.val, lt_of_lt_of_eq j.isLt (Nat.sub_add_cancel (Fin.pos j)).symm⟩ =
            (j.val : ℤ) + 1 := hbot j
        rw [hb]; omega
      simp [ind, hmem]

end InverseBijection

end MonotoneTriangle

namespace AlternatingSignMatrix

/-- **Canonical explicit bijection** between `n × n` alternating sign matrices and monotone
triangles of order `n` with standard bottom row `1, 2, ..., n`. -/
def equivMonotoneTriangle (n : ℕ) :
    AlternatingSignMatrix n ≃
      {M : MonotoneTriangle n // ∀ j : Fin n, M.bottomRow j = (j : ℤ) + 1} where
  toFun A := ⟨A.toMonotoneTriangle, A.bottomRow_toMonotoneTriangle⟩
  invFun M := M.val.toAlternatingSignMatrix M.property
  left_inv A := by
    ext i j
    have hset : ∀ r : Fin n,
        A.toMonotoneTriangle.rowFinset A.bottomRow_toMonotoneTriangle r =
          A.colOnesFinset r := by
      intro r
      ext c
      simp only [MonotoneTriangle.rowFinset, Finset.mem_map, Finset.mem_univ, true_and,
        RelEmbedding.coe_toEmbedding]
      refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun hc ↦ ?_⟩
      · subst hk
        have hval : A.toMonotoneTriangle.rowOrderEmb A.bottomRow_toMonotoneTriangle r k =
            (A.colOnesFinset r).orderEmbOfFin (A.card_colOnesFinset r) k := by
          ext
          rw [MonotoneTriangle.val_rowOrderEmb]
          change (((((A.colOnesFinset r).orderEmbOfFin (A.card_colOnesFinset r) k : Fin n) : ℕ) :
            ℤ) + 1 - 1).toNat = _
          omega
        rw [hval]
        exact Finset.orderEmbOfFin_mem _ _ k
      · obtain ⟨k, rfl⟩ : c ∈ Set.range ((A.colOnesFinset r).orderEmbOfFin
            (A.card_colOnesFinset r)) := by
          rw [Finset.range_orderEmbOfFin]; exact hc
        refine ⟨k, ?_⟩
        ext
        rw [MonotoneTriangle.val_rowOrderEmb]
        change (((((A.colOnesFinset r).orderEmbOfFin (A.card_colOnesFinset r) k : Fin n) : ℕ) :
          ℤ) + 1 - 1).toNat = _
        omega
    change (A.toMonotoneTriangle.toAlternatingSignMatrix A.bottomRow_toMonotoneTriangle) i j = A i j
    simp only [MonotoneTriangle.toAlternatingSignMatrix, Matrix.of_apply]
    by_cases h0 : 0 < i.val
    · simp only [h0, dite_true, hset]
      have hi_eq : (⟨i.val - 1 + 1, by omega⟩ : Fin n) = i := by ext; simp; omega
      have hsub := partialColSum_succ_sub A ⟨i.val - 1, by omega⟩ (by simp; omega) j
      simp only [hi_eq] at hsub
      rw [← hsub, partialColSum_eq_indicator, partialColSum_eq_indicator]
    · simp only [h0, dite_false, sub_zero, hset]
      have hi0 : i = ⟨0, Fin.pos i⟩ := by ext; simp; omega
      rw [hi0, ← partialColSum_eq_indicator]
      simp only [partialColSum]
      have hsing : (Finset.univ.filter fun i' : Fin n ↦ i' ≤ ⟨0, Fin.pos i⟩) =
          {⟨0, Fin.pos i⟩} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.le_def,
          Fin.ext_iff]
        omega
      rw [hsing, Finset.sum_singleton]
  right_inv M := by
    apply Subtype.ext; apply MonotoneTriangle.ext_apply; intro i j
    let A := M.val.toAlternatingSignMatrix M.property
    have hcol : A.colOnesFinset i = M.val.rowFinset M.property i := by
      ext c
      simp only [colOnesFinset, Finset.mem_filter, Finset.mem_univ, true_and]
      have htel : A.partialColSum i c = if c ∈ M.val.rowFinset M.property i then 1 else 0 := by
        suffices ∀ k : ℕ, ∀ hk : k < n,
            A.partialColSum ⟨k, hk⟩ c = if c ∈ M.val.rowFinset M.property ⟨k, hk⟩ then 1 else 0 from
          this i.val i.isLt
        intro k
        induction k with
        | zero =>
          intro hk
          have hsing : (Finset.univ.filter fun i' : Fin n ↦ i' ≤ ⟨0, hk⟩) = {⟨0, hk⟩} := by
            ext x
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
              Fin.le_def, Fin.ext_iff]
            omega
          rw [partialColSum, hsing, Finset.sum_singleton]
          simp [A, MonotoneTriangle.toAlternatingSignMatrix]
        | succ k ih =>
          intro hk
          rw [← sub_add_cancel (A.partialColSum ⟨k + 1, hk⟩ c) (A.partialColSum ⟨k, by omega⟩ c),
            partialColSum_succ_sub A ⟨k, by omega⟩ hk c, ih (by omega)]
          simp [A, MonotoneTriangle.toAlternatingSignMatrix]
      rw [htel]
      split_ifs with hm <;> simp [hm]
    have hemb : (A.colOnesFinset i).orderEmbOfFin (A.card_colOnesFinset i) j =
        M.val.rowOrderEmb M.property i j := by
      have huniq := Finset.orderEmbOfFin_unique (A.card_colOnesFinset i)
        (f := M.val.rowOrderEmb M.property i)
        (fun x ↦ by rw [hcol]; simp [MonotoneTriangle.rowFinset])
        (M.val.rowOrderEmb M.property i).strictMono
      exact (congrFun huniq j).symm
    change ((((A.colOnesFinset i).orderEmbOfFin (A.card_colOnesFinset i) j : Fin n) : ℕ) : ℤ) + 1 =
      M.val i j
    rw [hemb, MonotoneTriangle.val_rowOrderEmb]
    obtain ⟨h1, _⟩ := M.val.one_le_and_le_of_bottomRow_std M.property i j
    omega

@[simp]
theorem equivMonotoneTriangle_apply {n : ℕ} (A : AlternatingSignMatrix n) :
    (equivMonotoneTriangle n A).val = A.toMonotoneTriangle := rfl

@[simp]
theorem equivMonotoneTriangle_symm_apply {n : ℕ}
    (M : {M : MonotoneTriangle n // ∀ j : Fin n, M.bottomRow j = (j : ℤ) + 1}) :
    (equivMonotoneTriangle n).symm M = M.val.toAlternatingSignMatrix M.property := rfl

/-- The number of `n × n` alternating sign matrices equals the number of monotone triangles of
order `n` with bottom row `1, 2, ..., n`. -/
theorem card_eq_card_monotoneTriangleWithStdBottom (n : ℕ) :
    Fintype.card (AlternatingSignMatrix n) =
      Fintype.card (MonotoneTriangleWithBottom (fun j : Fin n ↦ (j : ℤ) + 1)) := by
  refine Fintype.card_congr ((equivMonotoneTriangle n).trans ?_)
  exact
    { toFun := fun M ↦ ⟨M.val, funext M.property⟩
      invFun := fun M ↦ ⟨M.val, congrFun M.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

end AlternatingSignMatrix

/-! ### 3. Special, Left-Leaning, and Right-Leaning Entries and Row Statistics -/

namespace MonotoneTriangle

section EntryClassification

variable {n : ℕ}

/-- A non-bottom entry `(i, j)` (`i + 1 < n`, `j ≤ i`) of a monotone triangle `M` is **special**
if it lies strictly between its two diagonal neighbors in the row below:
`M (i + 1) j < M i j ∧ M i j < M (i + 1) (j + 1)`. -/
def IsSpecial (M : MonotoneTriangle n) (i j : ℕ) : Prop :=
  ∃ (hi : i + 1 < n) (hj : j ≤ i),
    M ⟨i + 1, hi⟩ ⟨j, Nat.lt_succ_of_le (Nat.le_succ_of_le hj)⟩ <
      M ⟨i, Nat.lt_of_succ_lt hi⟩ ⟨j, Nat.lt_succ_of_le hj⟩ ∧
    M ⟨i, Nat.lt_of_succ_lt hi⟩ ⟨j, Nat.lt_succ_of_le hj⟩ <
      M ⟨i + 1, hi⟩ ⟨j + 1, Nat.succ_lt_succ (Nat.lt_succ_of_le hj)⟩

/-- A non-bottom entry `(i, j)` (`i + 1 < n`, `j ≤ i`) of `M` is **left-leaning** if it equals its
southwest neighbor in the row below: `M i j = M (i + 1) j`. -/
def IsLeftLeaning (M : MonotoneTriangle n) (i j : ℕ) : Prop :=
  ∃ (hi : i + 1 < n) (hj : j ≤ i),
    M ⟨i, Nat.lt_of_succ_lt hi⟩ ⟨j, Nat.lt_succ_of_le hj⟩ =
      M ⟨i + 1, hi⟩ ⟨j, Nat.lt_succ_of_le (Nat.le_succ_of_le hj)⟩

/-- A non-bottom entry `(i, j)` (`i + 1 < n`, `j ≤ i`) of `M` is **right-leaning** if it equals
its southeast neighbor in the row below: `M i j = M (i + 1) (j + 1)`. -/
def IsRightLeaning (M : MonotoneTriangle n) (i j : ℕ) : Prop :=
  ∃ (hi : i + 1 < n) (hj : j ≤ i),
    M ⟨i, Nat.lt_of_succ_lt hi⟩ ⟨j, Nat.lt_succ_of_le hj⟩ =
      M ⟨i + 1, hi⟩ ⟨j + 1, Nat.succ_lt_succ (Nat.lt_succ_of_le hj)⟩

theorem isSpecial_iff (M : MonotoneTriangle n) {i j : ℕ} (hi : i + 1 < n) (hj : j ≤ i) :
    M.IsSpecial i j ↔
      M ⟨i + 1, hi⟩ ⟨j, Nat.lt_succ_of_le (Nat.le_succ_of_le hj)⟩ <
        M ⟨i, Nat.lt_of_succ_lt hi⟩ ⟨j, Nat.lt_succ_of_le hj⟩ ∧
      M ⟨i, Nat.lt_of_succ_lt hi⟩ ⟨j, Nat.lt_succ_of_le hj⟩ <
        M ⟨i + 1, hi⟩ ⟨j + 1, Nat.succ_lt_succ (Nat.lt_succ_of_le hj)⟩ :=
  ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨hi, hj, h⟩⟩

theorem isLeftLeaning_iff (M : MonotoneTriangle n) {i j : ℕ} (hi : i + 1 < n) (hj : j ≤ i) :
    M.IsLeftLeaning i j ↔
      M ⟨i, Nat.lt_of_succ_lt hi⟩ ⟨j, Nat.lt_succ_of_le hj⟩ =
        M ⟨i + 1, hi⟩ ⟨j, Nat.lt_succ_of_le (Nat.le_succ_of_le hj)⟩ :=
  ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨hi, hj, h⟩⟩

theorem isRightLeaning_iff (M : MonotoneTriangle n) {i j : ℕ} (hi : i + 1 < n) (hj : j ≤ i) :
    M.IsRightLeaning i j ↔
      M ⟨i, Nat.lt_of_succ_lt hi⟩ ⟨j, Nat.lt_succ_of_le hj⟩ =
        M ⟨i + 1, hi⟩ ⟨j + 1, Nat.succ_lt_succ (Nat.lt_succ_of_le hj)⟩ :=
  ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨hi, hj, h⟩⟩

instance instDecidableIsSpecial (M : MonotoneTriangle n) (i j : ℕ) :
    Decidable (M.IsSpecial i j) := by unfold IsSpecial; infer_instance

instance instDecidableIsLeftLeaning (M : MonotoneTriangle n) (i j : ℕ) :
    Decidable (M.IsLeftLeaning i j) := by unfold IsLeftLeaning; infer_instance

instance instDecidableIsRightLeaning (M : MonotoneTriangle n) (i j : ℕ) :
    Decidable (M.IsRightLeaning i j) := by unfold IsRightLeaning; infer_instance

/-- **Trichotomy for non-bottom entries.** Every entry `(i, j)` above the bottom row (`i + 1 < n`,
`j ≤ i`) is left-leaning, special, or right-leaning. -/
theorem isLeftLeaning_or_isSpecial_or_isRightLeaning (M : MonotoneTriangle n) {i j : ℕ}
    (hi : i + 1 < n) (hj : j ≤ i) :
    M.IsLeftLeaning i j ∨ M.IsSpecial i j ∨ M.IsRightLeaning i j := by
  have hne := M.ne_le ⟨i, Nat.lt_of_succ_lt hi⟩ hi ⟨j, Nat.lt_succ_of_le hj⟩
  have hse := M.se_le ⟨i, Nat.lt_of_succ_lt hi⟩ hi ⟨j, Nat.lt_succ_of_le hj⟩
  simp only [Fin.castSucc_mk, Fin.succ_mk] at hne hse
  rcases lt_or_eq_of_le hne with hlt1 | heq1
  · rcases lt_or_eq_of_le hse with hlt2 | heq2
    · exact Or.inr (Or.inl ⟨hi, hj, hlt1, hlt2⟩)
    · exact Or.inr (Or.inr ⟨hi, hj, heq2⟩)
  · exact Or.inl ⟨hi, hj, heq1.symm⟩

/-- `IsLeftLeaning` and `IsSpecial` are mutually exclusive. -/
theorem not_isSpecial_of_isLeftLeaning {M : MonotoneTriangle n} {i j : ℕ}
    (hl : M.IsLeftLeaning i j) : ¬ M.IsSpecial i j := by
  rintro ⟨_, _, h1, _⟩; obtain ⟨_, _, hl'⟩ := hl; omega

/-- `IsRightLeaning` and `IsSpecial` are mutually exclusive. -/
theorem not_isRightLeaning_of_isSpecial {M : MonotoneTriangle n} {i j : ℕ}
    (hs : M.IsSpecial i j) : ¬ M.IsRightLeaning i j := by
  rintro ⟨_, _, hr⟩; obtain ⟨_, _, _, h2⟩ := hs; omega

/-- `IsLeftLeaning` and `IsRightLeaning` are mutually exclusive (by strict row monotonicity in row
`i + 1`). -/
theorem not_isRightLeaning_of_isLeftLeaning {M : MonotoneTriangle n} {i j : ℕ}
    (hl : M.IsLeftLeaning i j) : ¬ M.IsRightLeaning i j := by
  rintro ⟨hi, hj, hr⟩
  obtain ⟨_, _, hl'⟩ := hl
  have hrow := M.row_strict ⟨i + 1, hi⟩ ⟨j, Nat.lt_succ_of_le hj⟩
  simp only [Fin.castSucc_mk, Fin.succ_mk] at hrow
  omega

/-- Number of special entries in `0`-indexed row `i : ℕ` (returns `0` when `n - 1 ≤ i`). -/
def specialCountRow (M : MonotoneTriangle n) (i : ℕ) : ℕ :=
  ((Finset.range (i + 1)).filter (M.IsSpecial i)).card

/-- Number of left-leaning entries in `0`-indexed row `i : ℕ` (returns `0` when `n - 1 ≤ i`). -/
def leftLeanCountRow (M : MonotoneTriangle n) (i : ℕ) : ℕ :=
  ((Finset.range (i + 1)).filter (M.IsLeftLeaning i)).card

/-- Number of right-leaning entries in `0`-indexed row `i : ℕ` (returns `0` when `n - 1 ≤ i`). -/
def rightLeanCountRow (M : MonotoneTriangle n) (i : ℕ) : ℕ :=
  ((Finset.range (i + 1)).filter (M.IsRightLeaning i)).card

theorem specialCountRow_def (M : MonotoneTriangle n) (i : ℕ) :
    M.specialCountRow i = ((Finset.range (i + 1)).filter (M.IsSpecial i)).card := rfl

theorem leftLeanCountRow_def (M : MonotoneTriangle n) (i : ℕ) :
    M.leftLeanCountRow i = ((Finset.range (i + 1)).filter (M.IsLeftLeaning i)).card := rfl

theorem rightLeanCountRow_def (M : MonotoneTriangle n) (i : ℕ) :
    M.rightLeanCountRow i = ((Finset.range (i + 1)).filter (M.IsRightLeaning i)).card := rfl

@[simp]
theorem specialCountRow_eq_zero_of_le (M : MonotoneTriangle n) {i : ℕ} (hi : n - 1 ≤ i) :
    M.specialCountRow i = 0 := by
  rw [specialCountRow, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro j _ ⟨h1, _⟩; omega

@[simp]
theorem leftLeanCountRow_eq_zero_of_le (M : MonotoneTriangle n) {i : ℕ} (hi : n - 1 ≤ i) :
    M.leftLeanCountRow i = 0 := by
  rw [leftLeanCountRow, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro j _ ⟨h1, _⟩; omega

@[simp]
theorem rightLeanCountRow_eq_zero_of_le (M : MonotoneTriangle n) {i : ℕ} (hi : n - 1 ≤ i) :
    M.rightLeanCountRow i = 0 := by
  rw [rightLeanCountRow, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro j _ ⟨h1, _⟩; omega

/-- In every non-bottom row `i` (`i + 1 < n`), the counts of left-leaning, special, and
right-leaning entries sum to the row length `i + 1`. -/
theorem row_counts_sum (M : MonotoneTriangle n) {i : ℕ} (hi : i + 1 < n) :
    M.leftLeanCountRow i + M.specialCountRow i + M.rightLeanCountRow i = i + 1 := by
  let L := (Finset.range (i + 1)).filter (M.IsLeftLeaning i)
  let S := (Finset.range (i + 1)).filter (M.IsSpecial i)
  let R := (Finset.range (i + 1)).filter (M.IsRightLeaning i)
  have hLS : Disjoint L S :=
    Finset.disjoint_filter.mpr fun _ _ hl ↦ not_isSpecial_of_isLeftLeaning hl
  have hLR : Disjoint L R :=
    Finset.disjoint_filter.mpr fun _ _ hl ↦ not_isRightLeaning_of_isLeftLeaning hl
  have hSR : Disjoint S R :=
    Finset.disjoint_filter.mpr fun _ _ hs ↦ not_isRightLeaning_of_isSpecial hs
  have hunion : L ∪ S ∪ R = Finset.range (i + 1) := by
    ext j
    simp only [L, S, R, Finset.mem_union, Finset.mem_filter, Finset.mem_range]
    refine ⟨fun h ↦ ?_, fun hj ↦ ?_⟩
    · rcases h with (⟨hj, _⟩ | ⟨hj, _⟩) | ⟨hj, _⟩ <;> exact hj
    · rcases M.isLeftLeaning_or_isSpecial_or_isRightLeaning hi (Nat.lt_succ_iff.mp hj) with
        hl | hs | hr
      · exact Or.inl (Or.inl ⟨hj, hl⟩)
      · exact Or.inl (Or.inr ⟨hj, hs⟩)
      · exact Or.inr ⟨hj, hr⟩
  change L.card + S.card + R.card = i + 1
  rw [← Finset.card_union_of_disjoint hLS,
    ← Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hLR, hSR⟩),
    hunion, Finset.card_range]

/-- Total number of special entries in `M : MonotoneTriangle n`. -/
def specialCount (M : MonotoneTriangle n) : ℕ :=
  ∑ i ∈ Finset.range (n - 1), M.specialCountRow i

/-- Total number of left-leaning entries in `M : MonotoneTriangle n`. -/
def leftLeanCount (M : MonotoneTriangle n) : ℕ :=
  ∑ i ∈ Finset.range (n - 1), M.leftLeanCountRow i

/-- Total number of right-leaning entries in `M : MonotoneTriangle n`. -/
def rightLeanCount (M : MonotoneTriangle n) : ℕ :=
  ∑ i ∈ Finset.range (n - 1), M.rightLeanCountRow i

theorem specialCount_def (M : MonotoneTriangle n) :
    M.specialCount = ∑ i ∈ Finset.range (n - 1), M.specialCountRow i := rfl

theorem leftLeanCount_def (M : MonotoneTriangle n) :
    M.leftLeanCount = ∑ i ∈ Finset.range (n - 1), M.leftLeanCountRow i := rfl

theorem rightLeanCount_def (M : MonotoneTriangle n) :
    M.rightLeanCount = ∑ i ∈ Finset.range (n - 1), M.rightLeanCountRow i := rfl

/-- `1`-indexed row special-entry count `s_k(M)` with the boundary convention `s_0(M) = 0` and
`s_{k+1}(M) = M.specialCountRow k`. -/
def specialCountOneIdx (M : MonotoneTriangle n) : ℕ → ℕ
  | 0 => 0
  | k + 1 => M.specialCountRow k

/-- `1`-indexed row left-leaning count `l_k(M)` with `l_0(M) = 0` and
`l_{k+1}(M) = M.leftLeanCountRow k`. -/
def leftLeanCountOneIdx (M : MonotoneTriangle n) : ℕ → ℕ
  | 0 => 0
  | k + 1 => M.leftLeanCountRow k

/-- `1`-indexed row right-leaning count `r_k(M)` with `r_0(M) = 0` and
`r_{k+1}(M) = M.rightLeanCountRow k`. -/
def rightLeanCountOneIdx (M : MonotoneTriangle n) : ℕ → ℕ
  | 0 => 0
  | k + 1 => M.rightLeanCountRow k

@[simp]
theorem specialCountOneIdx_zero (M : MonotoneTriangle n) : M.specialCountOneIdx 0 = 0 := rfl

@[simp]
theorem leftLeanCountOneIdx_zero (M : MonotoneTriangle n) : M.leftLeanCountOneIdx 0 = 0 := rfl

@[simp]
theorem rightLeanCountOneIdx_zero (M : MonotoneTriangle n) : M.rightLeanCountOneIdx 0 = 0 := rfl

@[simp]
theorem specialCountOneIdx_succ (M : MonotoneTriangle n) (k : ℕ) :
    M.specialCountOneIdx (k + 1) = M.specialCountRow k := rfl

@[simp]
theorem leftLeanCountOneIdx_succ (M : MonotoneTriangle n) (k : ℕ) :
    M.leftLeanCountOneIdx (k + 1) = M.leftLeanCountRow k := rfl

@[simp]
theorem rightLeanCountOneIdx_succ (M : MonotoneTriangle n) (k : ℕ) :
    M.rightLeanCountOneIdx (k + 1) = M.rightLeanCountRow k := rfl

/-- Sum of entries in `0`-indexed row `i : ℕ` of `M` (`0` when `n ≤ i`). -/
def rowSum (M : MonotoneTriangle n) (i : ℕ) : ℤ :=
  if hi : i < n then ∑ j : Fin (i + 1), M ⟨i, hi⟩ j else 0

theorem rowSum_def (M : MonotoneTriangle n) (i : ℕ) :
    M.rowSum i = if hi : i < n then ∑ j : Fin (i + 1), M ⟨i, hi⟩ j else 0 := rfl

@[simp]
theorem rowSum_fin (M : MonotoneTriangle n) (i : Fin n) :
    M.rowSum i.val = ∑ j : Fin (i.val + 1), M i j := by simp [rowSum]

@[simp]
theorem rowSum_eq_zero_of_le (M : MonotoneTriangle n) {i : ℕ} (hi : n ≤ i) : M.rowSum i = 0 := by
  simp [rowSum, not_lt_of_ge hi]

/-- **Row difference statistic** `d_{i+1}(M)` at `0`-indexed row `i : ℕ` (`0` when `n ≤ i`):
for `i = 0`, `rowDiffWeight M 0 = M.rowSum 0` (reflecting `r_0(M) = l_0(M) = 0`);
for `i = k + 1 < n`,
`rowDiffWeight M (k + 1) = M.rowSum (k + 1) - M.rowSum k + r_{k+1}(M) - l_{k+1}(M)`,
matching `d_i(M) = ∑_j m_{i,j} - ∑_j m_{i-1,j} + r_{i-1}(M) - l_{i-1}(M)`
with `1`-based indexing (`i_{\text{1-idx}} = i + 1`). -/
def rowDiffWeight (M : MonotoneTriangle n) (i : ℕ) : ℤ :=
  if i < n then
    match i with
    | 0 => M.rowSum 0
    | k + 1 => M.rowSum (k + 1) - M.rowSum k + (M.rightLeanCountRow k : ℤ) -
        (M.leftLeanCountRow k : ℤ)
  else 0

theorem rowDiffWeight_def (M : MonotoneTriangle n) (i : ℕ) :
    M.rowDiffWeight i =
      if i < n then
        match i with
        | 0 => M.rowSum 0
        | k + 1 => M.rowSum (k + 1) - M.rowSum k + (M.rightLeanCountRow k : ℤ) -
            (M.leftLeanCountRow k : ℤ)
      else 0 := rfl

@[simp]
theorem rowDiffWeight_zero (M : MonotoneTriangle n) (h0 : 0 < n) :
    M.rowDiffWeight 0 = M ⟨0, h0⟩ 0 := by
  simp [rowDiffWeight, h0, rowSum]

@[simp]
theorem rowDiffWeight_succ (M : MonotoneTriangle n) {k : ℕ} (hk : k + 1 < n) :
    M.rowDiffWeight (k + 1) =
      M.rowSum (k + 1) - M.rowSum k + (M.rightLeanCountRow k : ℤ) -
        (M.leftLeanCountRow k : ℤ) := by
  simp [rowDiffWeight, hk]

@[simp]
theorem rowDiffWeight_eq_zero_of_le (M : MonotoneTriangle n) {i : ℕ} (hi : n ≤ i) :
    M.rowDiffWeight i = 0 := by
  simp [rowDiffWeight, not_lt_of_ge hi]

/-- Uniform formula for `rowDiffWeight M i` (`i < n`) in terms of the `1`-indexed shifted counts
`rightLeanCountOneIdx` and `leftLeanCountOneIdx` (`s_0 = l_0 = r_0 = 0`). -/
theorem rowDiffWeight_eq_oneIdx (M : MonotoneTriangle n) {i : ℕ} (hi : i < n) :
    M.rowDiffWeight i =
      M.rowSum i - (if i = 0 then 0 else M.rowSum (i - 1)) +
        (M.rightLeanCountOneIdx i : ℤ) - (M.leftLeanCountOneIdx i : ℤ) := by
  cases i with
  | zero => simp [rowDiffWeight, hi]
  | succ k => simp [rowDiffWeight, hi]

end EntryClassification

end MonotoneTriangle

/-! ### 4. Special Entries Equal `-1` Entries & Non-Vacuity Witnesses -/

namespace AlternatingSignMatrix

/-- **Special entries of `A.toMonotoneTriangle` correspond bijectively to `-1` entries of `A`.**
In row `i` (`i + 1 < n`), the number of special entries of `A.toMonotoneTriangle` equals the number
of `-1` entries in row `i + 1` of `A`. -/
theorem specialCountRow_toMonotoneTriangle {n : ℕ} (A : AlternatingSignMatrix n)
    {i : ℕ} (hi : i + 1 < n) :
    A.toMonotoneTriangle.specialCountRow i =
      (Finset.univ.filter fun c : Fin n ↦ A ⟨i + 1, hi⟩ c = -1).card := by
  let U := A.colOnesFinset ⟨i, Nat.lt_of_succ_lt hi⟩
  let V := A.colOnesFinset ⟨i + 1, hi⟩
  let u := U.orderEmbOfFin (A.card_colOnesFinset ⟨i, Nat.lt_of_succ_lt hi⟩)
  let v := V.orderEmbOfFin (A.card_colOnesFinset ⟨i + 1, hi⟩)
  have hneg_iff : ∀ c : Fin n, A ⟨i + 1, hi⟩ c = -1 ↔ c ∈ U \ V := by
    intro c
    rw [← partialColSum_succ_sub A ⟨i, Nat.lt_of_succ_lt hi⟩ hi c, partialColSum_eq_indicator,
      partialColSum_eq_indicator, Finset.mem_sdiff]
    change (if c ∈ V then (1 : ℤ) else 0) - (if c ∈ U then 1 else 0) = -1 ↔ c ∈ U ∧ c ∉ V
    by_cases hU : c ∈ U <;> by_cases hV : c ∈ V <;> simp [hU, hV]
  have hfilter_eq : (Finset.univ.filter fun c : Fin n ↦ A ⟨i + 1, hi⟩ c = -1) = U \ V := by
    ext c; simp [hneg_iff]
  rw [hfilter_eq]
  have hspec_iff : ∀ j : Fin (i + 1),
      A.toMonotoneTriangle.IsSpecial i j.val ↔ u j ∉ V := by
    intro j
    rw [MonotoneTriangle.isSpecial_iff _ hi (Nat.lt_succ_iff.mp j.isLt)]
    change ((v j.castSucc : ℕ) : ℤ) + 1 < ((u j : ℕ) : ℤ) + 1 ∧
        ((u j : ℕ) : ℤ) + 1 < ((v j.succ : ℕ) : ℤ) + 1 ↔ u j ∉ V
    have hne : v j.castSucc ≤ u j := by
      have h := A.toMonotoneTriangle.ne_le ⟨i, Nat.lt_of_succ_lt hi⟩ hi j
      change ((v j.castSucc : ℕ) : ℤ) + 1 ≤ ((u j : ℕ) : ℤ) + 1 at h
      exact Fin.le_def.mpr (by omega)
    have hse : u j ≤ v j.succ := by
      have h := A.toMonotoneTriangle.se_le ⟨i, Nat.lt_of_succ_lt hi⟩ hi j
      change ((u j : ℕ) : ℤ) + 1 ≤ ((v j.succ : ℕ) : ℤ) + 1 at h
      exact Fin.le_def.mpr (by omega)
    refine ⟨fun ⟨h1, h2⟩ hmem ↦ ?_, fun hnot ↦ ?_⟩
    · obtain ⟨k, hk⟩ : u j ∈ Set.range v := by
        rw [Finset.range_orderEmbOfFin]; exact hmem
      have hk1 : j.castSucc < k := v.strictMono.lt_iff_lt.mp (Fin.lt_def.mpr (by rw [hk]; omega))
      have hk2 : k < j.succ := v.strictMono.lt_iff_lt.mp (Fin.lt_def.mpr (by rw [hk]; omega))
      simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at hk1 hk2
      omega
    · have h1 : v j.castSucc ≠ u j := fun heq ↦ hnot (heq ▸ Finset.orderEmbOfFin_mem _ _ _)
      have h2 : u j ≠ v j.succ := fun heq ↦ hnot (heq.symm ▸ Finset.orderEmbOfFin_mem _ _ _)
      have hlt1 : (v j.castSucc : ℕ) < (u j : ℕ) := lt_of_le_of_ne hne (Fin.val_ne_of_ne h1)
      have hlt2 : (u j : ℕ) < (v j.succ : ℕ) := lt_of_le_of_ne hse (Fin.val_ne_of_ne h2)
      omega
  have hbij : ((Finset.range (i + 1)).filter (A.toMonotoneTriangle.IsSpecial i)).card =
      (Finset.univ.filter fun j : Fin (i + 1) ↦ u j ∉ V).card := by
    refine Finset.card_bij
      (fun k hk ↦ (⟨k, Finset.mem_range.mp (Finset.mem_filter.mp hk).1⟩ : Fin (i + 1)))
      (fun k hk ↦ ?_) (fun _ _ _ _ h ↦ Fin.mk.inj_iff.mp h)
      (fun (j : Fin (i + 1)) hj ↦ ⟨j.val, ?_, rfl⟩)
    · obtain ⟨hr, hs⟩ := Finset.mem_filter.mp hk
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hspec_iff ⟨k, Finset.mem_range.mp hr⟩).mp hs⟩
    · exact Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr j.isLt, (hspec_iff j).mpr (Finset.mem_filter.mp hj).2⟩
  rw [MonotoneTriangle.specialCountRow, hbij]
  have himg : U \ V = (Finset.univ.filter fun j : Fin (i + 1) ↦ u j ∉ V).map u.toEmbedding := by
    ext c
    simp only [Finset.mem_sdiff, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      RelEmbedding.coe_toEmbedding]
    refine ⟨fun ⟨hcU, hcV⟩ ↦ ?_, ?_⟩
    · obtain ⟨j, rfl⟩ : c ∈ Set.range u := by rw [Finset.range_orderEmbOfFin]; exact hcU
      exact ⟨j, hcV, rfl⟩
    · rintro ⟨j, hjV, rfl⟩
      exact ⟨Finset.orderEmbOfFin_mem _ _ j, hjV⟩
  rw [himg, Finset.card_map]

/-- **Total special entries equal total `-1` entries**: for every `A : AlternatingSignMatrix n`,
`A.toMonotoneTriangle.specialCount = A.negOneCount`. -/
theorem specialCount_toMonotoneTriangle {n : ℕ} (A : AlternatingSignMatrix n) :
    A.toMonotoneTriangle.specialCount = A.negOneCount := by
  rcases n with _ | m
  · simp [MonotoneTriangle.specialCount, negOneCount_def]
  · rw [MonotoneTriangle.specialCount, Nat.add_sub_cancel]
    have hrow0 : (Finset.univ.filter fun c : Fin (m + 1) ↦ A 0 c = -1).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro c _
      change A 0 c ≠ -1
      rcases first_row_eq_zero_or_one A c with h0 | h1 <;> omega
    have hdecomp : A.negOneCount =
        ∑ r : Fin (m + 1), (Finset.univ.filter fun c : Fin (m + 1) ↦ A r c = -1).card := by
      simp only [negOneCount_def, Finset.card_eq_sum_ones, Fintype.sum_prod_type, Finset.sum_filter]
    rw [hdecomp, Fin.sum_univ_succ, hrow0, zero_add, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    exact specialCountRow_toMonotoneTriangle A (Nat.succ_lt_succ r.isLt)

end AlternatingSignMatrix

namespace MonotoneTriangle

/-- The monotone triangle of order `3` corresponding to `AlternatingSignMatrix.centerASM3`:
top row `[2]`, middle row `[1, 3]`, bottom row `[1, 2, 3]`, with unique special entry `2` at
`(0, 0)`. -/
def centerTriangle3 : MonotoneTriangle 3 :=
  AlternatingSignMatrix.centerASM3.toMonotoneTriangle

theorem centerTriangle3_def :
    centerTriangle3 = AlternatingSignMatrix.centerASM3.toMonotoneTriangle := rfl

@[simp]
theorem specialCount_centerTriangle3 : centerTriangle3.specialCount = 1 := by
  rw [centerTriangle3, AlternatingSignMatrix.specialCount_toMonotoneTriangle,
    AlternatingSignMatrix.negOneCount_centerASM3]

/-- Positive witness on `ℤ` (`n = 3`): `centerTriangle3` has bottom row `1, 2, 3` and a special
entry at `(0, 0)` (`1 < 2 < 3`). -/
theorem exists_with_special_fin_three :
    ∃ M : MonotoneTriangle 3,
      (∀ j : Fin 3, M.bottomRow j = (j : ℤ) + 1) ∧ M.IsSpecial 0 0 ∧ M.specialCount = 1 := by
  refine ⟨centerTriangle3, AlternatingSignMatrix.bottomRow_toMonotoneTriangle _, ?_,
    specialCount_centerTriangle3⟩
  have h1 : centerTriangle3.specialCountRow 0 = 1 := by
    have hs := specialCount_centerTriangle3
    have hr1 : centerTriangle3.specialCountRow 1 = 0 := by
      rw [centerTriangle3, AlternatingSignMatrix.specialCountRow_toMonotoneTriangle _ (by decide),
        Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro c _
      have hl : AlternatingSignMatrix.centerASM3 2 c = 0 ∨
          AlternatingSignMatrix.centerASM3 2 c = 1 :=
        AlternatingSignMatrix.last_row_eq_zero_or_one AlternatingSignMatrix.centerASM3 c
      rcases hl with h | h <;> simp [h]
    simp only [specialCount, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, hr1,
      add_zero] at hs
    exact hs
  rw [specialCountRow, Finset.range_one, Finset.card_eq_one] at h1
  obtain ⟨x, hx⟩ := h1
  have hmem : x ∈ (({0} : Finset ℕ).filter (centerTriangle3.IsSpecial 0)) := by simp [hx]
  obtain ⟨hx0, hsp⟩ := Finset.mem_filter.mp hmem
  exact (Finset.mem_singleton.mp hx0) ▸ hsp

/-- Negative witness on `ℤ` (`n = 3`): the monotone triangle of the `3 × 3` identity matrix has
bottom row `1, 2, 3` and zero special entries (`M.specialCount = 0`). -/
theorem exists_without_special_fin_three :
    ∃ M : MonotoneTriangle 3,
      (∀ j : Fin 3, M.bottomRow j = (j : ℤ) + 1) ∧ ¬ M.IsSpecial 0 0 ∧ M.specialCount = 0 := by
  refine ⟨(AlternatingSignMatrix.ofPerm 1).toMonotoneTriangle,
    AlternatingSignMatrix.bottomRow_toMonotoneTriangle _, ?_, ?_⟩
  · intro hsp
    have hpos : 0 < (AlternatingSignMatrix.ofPerm (n := 3) 1).toMonotoneTriangle.specialCount := by
      have h0 : 0 <
          (AlternatingSignMatrix.ofPerm (n := 3) 1).toMonotoneTriangle.specialCountRow 0 := by
        rw [specialCountRow]
        exact Finset.card_pos.mpr
          ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr Nat.zero_lt_one, hsp⟩⟩
      simp only [specialCount, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton]
      omega
    rw [AlternatingSignMatrix.specialCount_toMonotoneTriangle,
      AlternatingSignMatrix.negOneCount_ofPerm] at hpos
    omega
  · rw [AlternatingSignMatrix.specialCount_toMonotoneTriangle,
      AlternatingSignMatrix.negOneCount_ofPerm]

end MonotoneTriangle
