module

public import PaperLib.Combinatorics.Ramsey.HypergraphRamsey
public import Mathlib.Data.Finset.Sort

import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Data.Nat.Choose.Sum

/-!
# Shift Graphs, Chromatic Thresholds, Tower Lower Bounds, and Ordered Path Ramsey Numbers

This module develops finite Erdős–Hajnal shift graphs on `k`-element subsets of `Fin N`,
iterated base-`2` exponential towers, arity monotonicity of two-color uniform hypergraph Ramsey
numbers, odd shift cycles and unbounded chromatic numbers, the shift-graph chromatic threshold
`Finset.shiftColorMax` together with its exact `k = 1` and `k = 2` evaluations, the
Harner–Entringer middle-binomial step-down and `4`-to-`3` color reduction yielding iterated
exponential tower lower bounds on `shiftColorMax 4 k` and `shiftColorMax 3 k`, and ordered
shift-path Ramsey numbers `Finset.shiftPathRamsey` and `Finset.shiftPathRamsey₂`.

## Main declarations

- `Finset.tower`: base-`2` iterated exponential tower `tower i x` (`tower 0 x = 1`,
  `tower 1 x = x`, `tower (i + 2) x = 2 ^ tower (i + 1) x`).
- `Finset.hypergraphRamsey₂_mono_arity`, `Finset.hypergraphRamsey₂_diag_mono`: arity and diagonal
  monotonicity of `Finset.hypergraphRamsey₂`.
- `Finset.ShiftDir`, `Finset.shiftGraph`, `Finset.consecWindow`: directed shift relation,
  undirected shift `SimpleGraph` on `{e : Finset (Fin N) // e.card = k}`, and consecutive
  `k`-element windows of an order embedding `Fin m ↪o Fin N`.
- `Finset.three_le_chromaticNumber_shiftGraph`, `Finset.not_colorable_two_shiftGraph`,
  `Finset.shiftGraph_chromaticNumber_unbounded`: odd-loop chromatic lower bound at `2 * k + 1`
  and Ramsey unboundedness of `(shiftGraph N k).chromaticNumber` for `1 ≤ k`.
- `Finset.shiftColorMax`: maximum `N` for which `(shiftGraph N k).chromaticNumber ≤ q`, with
  `Finset.le_shiftColorMax_iff`, `Finset.shiftColorMax_one`, and `Finset.shiftColorMax_two`.
- `Finset.colorable_shiftGraph_succ_of_choose`,
  `Finset.colorable_shiftGraph_add_two_three_of_four`,
  `Finset.four_mul_tower_le_shiftColorMax_four`,
  `Finset.four_mul_tower_sub_two_le_shiftColorMax_three`,
  `Finset.four_mul_tower_le_shiftColorMax_three`: Harner–Entringer binomial color reduction,
  two-step `4`-to-`3` color reduction, and tower lower bounds on shift-graph chromatic thresholds.
- `Finset.IsShiftPath`, `Finset.IsShiftPathRamsey`, `Finset.IsShiftPathRamsey₂`,
  `Finset.shiftPathRamsey`, `Finset.shiftPathRamsey₂`: ordered shift paths, multicolor and
  two-color shift-path Ramsey predicates and numbers, window order-embedding characterization
  `Finset.isShiftPath_iff_exists_orderEmb`, hypergraph upper bound
  `Finset.shiftPathRamsey₂_le_hypergraphRamsey₂`, and exact length-`2` chromatic threshold
  identity `Finset.shiftPathRamsey_const_two_eq_shiftColorMax_add_one`.

## References

* Pavel Pudlák, Vojtěch Rödl, William J. Wesley, *A lower bound on the Ramsey number
  $R_k(k+1,k+1)$*, arXiv:2412.16637 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace Finset

/-! ### 1. Base-2 Iterated Exponential Tower -/

section Tower

/-- Base-`2` iterated exponential tower: `tower 0 x = 1`, `tower 1 x = x`, and
`tower (i + 2) x = 2 ^ tower (i + 1) x`. -/
def tower : ℕ → ℕ → ℕ
  | 0, _ => 1
  | 1, x => x
  | i + 2, x => 2 ^ tower (i + 1) x

/-- Base value `tower 0 x = 1`. -/
@[simp, grind =] lemma tower_zero (x : ℕ) : tower 0 x = 1 := by rfl

/-- Height-`1` value `tower 1 x = x`. -/
@[simp, grind =] lemma tower_one (x : ℕ) : tower 1 x = x := by rfl

/-- Step equation `tower (i + 2) x = 2 ^ tower (i + 1) x`. -/
@[simp, grind =] lemma tower_succ_succ (i x : ℕ) : tower (i + 2) x = 2 ^ tower (i + 1) x := by rfl

/-- Uniform step identity at base `x = 2`: `tower (i + 1) 2 = 2 ^ tower i 2` for every `i : ℕ`. -/
@[simp, grind =]
lemma tower_succ_two (i : ℕ) : tower (i + 1) 2 = 2 ^ tower i 2 := by cases i <;> rfl

/-- Positivity of `Finset.tower` whenever the top argument `x` is positive. -/
theorem tower_pos {i x : ℕ} (hx : 0 < x) : 0 < tower i x := by
  match i with
  | 0 => exact Nat.zero_lt_one
  | 1 => exact hx
  | j + 2 => exact Nat.two_pow_pos (tower (j + 1) x)

/-- Strict monotonicity of `Finset.tower` in height `i` whenever `2 ≤ x`. -/
theorem tower_strictMono_left {x : ℕ} (hx : 2 ≤ x) : StrictMono (fun i ↦ tower i x) := by
  refine strictMono_nat_of_lt_succ fun i ↦ ?_
  induction i with
  | zero => simpa using Nat.lt_of_lt_of_le Nat.one_lt_two hx
  | succ j ih =>
    cases j with
    | zero => simpa using Nat.lt_two_pow_self
    | succ m =>
      rw [tower_succ_succ, tower_succ_succ]
      exact (Nat.pow_lt_pow_iff_right Nat.one_lt_two).mpr ih

/-- Monotonicity of `Finset.tower` in height `i` whenever `2 ≤ x`. -/
theorem tower_mono_left {i j x : ℕ} (hx : 2 ≤ x) (hij : i ≤ j) : tower i x ≤ tower j x :=
  (tower_strictMono_left hx).monotone hij

/-- Monotonicity of `Finset.tower` in its argument `x`. -/
theorem tower_mono_right {i x y : ℕ} (hxy : x ≤ y) : tower i x ≤ tower i y := by
  induction i with
  | zero => rfl
  | succ j ih =>
    cases j with
    | zero => exact hxy
    | succ m =>
      rw [tower_succ_succ, tower_succ_succ]
      exact Nat.pow_le_pow_right (by omega) ih

/-- Small evaluation `tower 2 2 = 4`. -/
theorem tower_two_two : tower 2 2 = 4 := by rfl

/-- Small evaluation `tower 3 2 = 16`. -/
theorem tower_three_two : tower 3 2 = 16 := by rfl

/-- Small evaluation `tower 4 2 = 65536`. -/
theorem tower_four_two : tower 4 2 = 65536 := by
  rw [tower_succ_succ, tower_three_two]
  norm_num

end Tower

/-! ### 2. Arity Monotonicity of Uniform Hypergraph Ramsey Numbers -/

section ArityMonotonicity

/-- Maximum-erasure arity step-down on any linearly ordered vertex type `V`: if `V` arrows
`(l + 1, m + 1)` in arity `k + 1`, then `V` arrows `(l, m)` in arity `k`. -/
theorem IsHypergraphRamsey₂.of_succ {k l m : ℕ} {V : Type*} [LinearOrder V]
    (h : IsHypergraphRamsey₂ (k + 1) V (l + 1) (m + 1)) : IsHypergraphRamsey₂ k V l m := by
  rw [isHypergraphRamsey₂_iff] at h ⊢
  intro c
  let c' : {e : Finset V // e.card = k + 1} → Fin 2 := fun e ↦
    have he : e.val.Nonempty := card_pos.mp (by omega)
    c ⟨e.val.erase (e.val.max' he), by have := card_erase_add_one (max'_mem e.val he); omega⟩
  have herase_mono : ∀ {t : ℕ} {i : Fin 2} {Y : Finset V}, Y.card = t + 1 →
      IsUniformMono (k + 1) c' i Y → ∃ S : Finset V, S.card = t ∧ IsUniformMono k c i S := by
    intro t i Y hYcard hYmono
    have hYne : Y.Nonempty := card_pos.mp (by omega)
    let ymax := Y.max' hYne
    refine ⟨Y.erase ymax, ?_, isUniformMono_iff.mpr fun e he heS ↦ ?_⟩
    · have := card_erase_add_one (max'_mem Y hYne); dsimp only [ymax]; omega
    · have hnot : ymax ∉ e := fun hm ↦ notMem_erase ymax Y (heS hm)
      let e' : Finset V := insert ymax e
      have he'card : e'.card = k + 1 := by rw [card_insert_of_notMem hnot, he]
      have he'sub : e' ⊆ Y := insert_subset_iff.mpr ⟨max'_mem Y hYne, heS.trans (erase_subset _ _)⟩
      have he'ne : e'.Nonempty := insert_nonempty ymax e
      have he'max : e'.max' he'ne = ymax := le_antisymm
        (max'_le e' he'ne ymax fun z hz ↦ le_max' Y z (he'sub hz))
        (le_max' e' ymax (mem_insert_self ymax e))
      have he'erase : e'.erase (e'.max' he'ne) = e := by rw [he'max, erase_insert hnot]
      exact (congrArg c (Subtype.ext he'erase.symm)).trans
        (isUniformMono_iff.mp hYmono e' he'card he'sub)
  rcases h c' with ⟨Y, hYcard, hYmono⟩ | ⟨Z, hZcard, hZmono⟩
  · exact Or.inl (herase_mono hYcard hYmono)
  · exact Or.inr (herase_mono hZcard hZmono)

/-- Monotonicity of `Finset.hypergraphRamsey₂` under simultaneously incrementing the arity and
both target sizes: `R^{(k)}(l, m) ≤ R^{(k+1)}(l + 1, m + 1)`. -/
theorem hypergraphRamsey₂_mono_arity {k l m : ℕ} :
    hypergraphRamsey₂ k l m ≤ hypergraphRamsey₂ (k + 1) (l + 1) (m + 1) :=
  hypergraphRamsey₂_le_iff.mpr
    (isHypergraphRamsey₂_hypergraphRamsey₂ (k + 1) (l + 1) (m + 1)).of_succ

/-- Monotonicity of the minimal nontrivial diagonal `R^{(k)}(k + 1, k + 1)` in the arity `k`. -/
theorem hypergraphRamsey₂_diag_mono {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    hypergraphRamsey₂ k₁ (k₁ + 1) (k₁ + 1) ≤ hypergraphRamsey₂ k₂ (k₂ + 1) (k₂ + 1) :=
  monotone_nat_of_le_succ (f := fun k ↦ hypergraphRamsey₂ k (k + 1) (k + 1))
    (fun _ ↦ hypergraphRamsey₂_mono_arity) h

end ArityMonotonicity

/-! ### 3. Directed and Undirected Shift Graphs and Consecutive Windows -/

section ShiftGraph

/-- Directed shift relation on `k`-element subsets of `Fin N`: `ShiftDir X Y` holds if `X ≠ Y` and
there exists a `(k + 1)`-element subset `Z ⊆ Fin N` such that `X` is obtained by erasing `Z.max'`
and `Y` is obtained by erasing `Z.min'`. -/
def ShiftDir {N k : ℕ} (X Y : {e : Finset (Fin N) // e.card = k}) : Prop :=
  X ≠ Y ∧ ∃ Z : Finset (Fin N), Z.card = k + 1 ∧ ∃ hZ : Z.Nonempty,
    X.val = Z.erase (Z.max' hZ) ∧ Y.val = Z.erase (Z.min' hZ)

/-- Definitional equality for `Finset.ShiftDir`. -/
lemma shiftDir_def {N k : ℕ} (X Y : {e : Finset (Fin N) // e.card = k}) :
    ShiftDir X Y = (X ≠ Y ∧ ∃ Z : Finset (Fin N), Z.card = k + 1 ∧ ∃ hZ : Z.Nonempty,
      X.val = Z.erase (Z.max' hZ) ∧ Y.val = Z.erase (Z.min' hZ)) := by rfl

/-- Unfolding equivalence for `Finset.ShiftDir`. -/
@[simp, grind =]
lemma shiftDir_iff {N k : ℕ} {X Y : {e : Finset (Fin N) // e.card = k}} :
    ShiftDir X Y ↔ X ≠ Y ∧ ∃ Z : Finset (Fin N), Z.card = k + 1 ∧ ∃ hZ : Z.Nonempty,
      X.val = Z.erase (Z.max' hZ) ∧ Y.val = Z.erase (Z.min' hZ) := by rfl

/-- Distinctness of endpoints of any directed shift edge. -/
theorem shiftDir_ne {N k : ℕ} {X Y : {e : Finset (Fin N) // e.card = k}} (h : ShiftDir X Y) :
    X ≠ Y := h.1

/-- At arity `k = 0`, `Finset.ShiftDir` never holds since `∅` is the unique `0`-subset. -/
lemma not_shiftDir_zero {N : ℕ} (X Y : {e : Finset (Fin N) // e.card = 0}) : ¬ ShiftDir X Y :=
  fun h ↦ h.1 (Subtype.ext ((card_eq_zero.mp X.property).trans (card_eq_zero.mp Y.property).symm))

private lemma min'_lt_max'_of_two_le_card {α : Type*} [LinearOrder α] {Z : Finset α}
    (hcard : 2 ≤ Z.card) (hZ : Z.Nonempty) : Z.min' hZ < Z.max' hZ := by
  rcases lt_or_eq_of_le (min'_le Z (Z.max' hZ) (max'_mem Z hZ)) with hlt | heq
  · exact hlt
  · have hle := card_le_card (s := Z) (t := {Z.min' hZ}) fun z hz ↦
      mem_singleton.mpr (le_antisymm ((le_max' Z z hz).trans heq.symm.le) (min'_le Z z hz))
    rw [card_singleton] at hle; omega

private lemma shiftDir_of_witness_of_one_le {N k : ℕ} (hk : 1 ≤ k)
    {X Y : {e : Finset (Fin N) // e.card = k}} {Z : Finset (Fin N)} (hZcard : Z.card = k + 1)
    (hZ : Z.Nonempty) (hX : X.val = Z.erase (Z.max' hZ)) (hY : Y.val = Z.erase (Z.min' hZ)) :
    ShiftDir X Y := by
  refine ⟨fun hXY ↦ ?_, Z, hZcard, hZ, hX, hY⟩
  have hlt : Z.min' hZ < Z.max' hZ := min'_lt_max'_of_two_le_card (by omega) hZ
  have hmemX : Z.min' hZ ∈ X.val := hX ▸ mem_erase.mpr ⟨hlt.ne, min'_mem Z hZ⟩
  exact (hY ▸ notMem_erase (Z.min' hZ) Z) (congrArg Subtype.val hXY ▸ hmemX)

private lemma orderEmbOfFin_erase_max' {N k : ℕ} {Z : Finset (Fin N)} (hZcard : Z.card = k + 1)
    (hZ : Z.Nonempty) {X : Finset (Fin N)} (hXcard : X.card = k) (hX : X = Z.erase (Z.max' hZ)) :
    (fun j : Fin k ↦ Z.orderEmbOfFin hZcard ⟨j.val, by omega⟩) = X.orderEmbOfFin hXcard := by
  subst hX
  refine orderEmbOfFin_unique hXcard (fun j ↦ ?_)
    ((Z.orderEmbOfFin hZcard).strictMono.comp fun _ _ hab ↦ Fin.mk_lt_mk.mpr hab)
  have hzk : Z.orderEmbOfFin hZcard ⟨k, by omega⟩ = Z.max' hZ := by
    simpa using orderEmbOfFin_last hZcard (by omega)
  have hne : Z.orderEmbOfFin hZcard ⟨j.val, by omega⟩ ≠ Z.max' hZ := by
    intro h
    exact Fin.ne_of_lt j.isLt ((Z.orderEmbOfFin hZcard).injective (h.trans hzk.symm))
  exact mem_erase.mpr ⟨hne, orderEmbOfFin_mem Z hZcard _⟩

private lemma orderEmbOfFin_erase_min' {N k : ℕ} {Z : Finset (Fin N)} (hZcard : Z.card = k + 1)
    (hZ : Z.Nonempty) {Y : Finset (Fin N)} (hYcard : Y.card = k) (hY : Y = Z.erase (Z.min' hZ)) :
    (fun j : Fin k ↦ Z.orderEmbOfFin hZcard ⟨j.val + 1, by omega⟩) = Y.orderEmbOfFin hYcard := by
  subst hY
  refine orderEmbOfFin_unique hYcard (fun j ↦ ?_)
    ((Z.orderEmbOfFin hZcard).strictMono.comp fun _ _ hab ↦
      Fin.mk_lt_mk.mpr (Nat.add_lt_add_right hab 1))
  have hz0 : Z.orderEmbOfFin hZcard ⟨0, by omega⟩ = Z.min' hZ :=
    orderEmbOfFin_zero hZcard (by omega)
  have hne : Z.orderEmbOfFin hZcard ⟨j.val + 1, by omega⟩ ≠ Z.min' hZ := by
    intro h
    exact Fin.ne_of_gt (Nat.succ_pos j.val) ((Z.orderEmbOfFin hZcard).injective (h.trans hz0.symm))
  exact mem_erase.mpr ⟨hne, orderEmbOfFin_mem Z hZcard _⟩

/-- Characterization of `Finset.ShiftDir` via `Finset.orderEmbOfFin` for `1 ≤ k`: `ShiftDir X Y`
holds if and only if the minimum of `X` is strictly less than the minimum of `Y` and the remaining
`k - 1` sorted elements satisfy `x_{i+1} = y_i`. -/
theorem shiftDir_iff_orderEmbOfFin {N k : ℕ} (hk : 1 ≤ k)
    {X Y : {e : Finset (Fin N) // e.card = k}} :
    ShiftDir X Y ↔
      (X.val.orderEmbOfFin X.property ⟨0, hk⟩ < Y.val.orderEmbOfFin Y.property ⟨0, hk⟩) ∧
        ∀ (i : ℕ) (hi : i + 1 < k),
          X.val.orderEmbOfFin X.property ⟨i + 1, hi⟩ =
              Y.val.orderEmbOfFin Y.property ⟨i, by omega⟩ := by
  constructor
  · rintro ⟨_, Z, hZcard, hZ, hX, hY⟩
    rw [← orderEmbOfFin_erase_max' hZcard hZ X.property hX, ← orderEmbOfFin_erase_min' hZcard hZ
        Y.property hY]
    exact ⟨(Z.orderEmbOfFin hZcard).strictMono (Fin.mk_lt_mk.mpr Nat.zero_lt_one), fun _ _ ↦ rfl⟩
  · rintro ⟨h0, hshift⟩
    let x := X.val.orderEmbOfFin X.property
    let y := Y.val.orderEmbOfFin Y.property
    let f : Fin (k + 1) → Fin N := fun j ↦
      if hj : j.val < k then x ⟨j.val, hj⟩ else y ⟨k - 1, by omega⟩
    have hf_strict : StrictMono f := by
      refine Fin.strictMono_iff_lt_succ.mpr fun j ↦ ?_
      have hj : j.val < k := j.isLt
      dsimp only [f, Fin.val_castSucc, Fin.val_succ]
      simp only [hj, ↓reduceDIte]
      by_cases hj1 : j.val + 1 < k
      · simp only [hj1, ↓reduceDIte]
        exact x.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self j.val))
      · simp only [hj1, ↓reduceDIte]
        rcases eq_or_lt_of_le hk with rfl | hk2
        · exact (Subsingleton.elim (⟨j.val, hj⟩ : Fin 1) ⟨0, hk⟩) ▸ h0
        · have hprev : x ⟨k - 1, by omega⟩ = y ⟨k - 2, by omega⟩ := by
            have hidx : (⟨k - 2 + 1, by omega⟩ : Fin k) = ⟨k - 1, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            exact hidx ▸ hshift (k - 2) (by omega)
          have hj_eq : (⟨j.val, hj⟩ : Fin k) = ⟨k - 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hj_eq, hprev]
          exact y.strictMono (Fin.mk_lt_mk.mpr (by omega))
    let fEmb : Fin (k + 1) ↪o Fin N := OrderEmbedding.ofStrictMono f hf_strict
    let Z : Finset (Fin N) := univ.map fEmb.toEmbedding
    have hZcard : Z.card = k + 1 := by simp [Z]
    have hZne : Z.Nonempty := card_pos.mp (by omega)
    have hZord : Z.orderEmbOfFin hZcard = fEmb :=
      (orderEmbOfFin_unique' hZcard fun j ↦ mem_map.mpr ⟨j, mem_univ j, rfl⟩).symm
    have hZmin : Z.min' hZne = f ⟨0, by omega⟩ := by
      rw [← orderEmbOfFin_zero hZcard (by omega), hZord]; rfl
    have hZmax : Z.max' hZne = f ⟨k, by omega⟩ := by
      have hlast := orderEmbOfFin_last hZcard (by omega)
      simp only [Nat.add_sub_cancel, hZord] at hlast
      exact hlast.symm
    have hfX : ∀ j : Fin k, f ⟨j.val, by omega⟩ = x j := fun j ↦ by
      dsimp only [f]; simp only [j.isLt, ↓reduceDIte]
    have hfY : ∀ j : Fin k, f ⟨j.val + 1, by omega⟩ = y j := fun j ↦ by
      dsimp only [f]
      by_cases hj1 : j.val + 1 < k
      · simp only [hj1, ↓reduceDIte]; exact hshift j.val hj1
      · simp only [hj1, ↓reduceDIte]; exact congrArg y (Fin.ext (by dsimp; omega))
    have hXeq : X.val = Z.erase (Z.max' hZne) := by
      rw [← map_orderEmbOfFin_univ X.val X.property]; ext a
      simp only [Z, hZmax, mem_map, mem_univ, true_and, mem_erase, RelEmbedding.coe_toEmbedding]
      refine ⟨fun ⟨j, hj⟩ ↦ ⟨hj ▸ (hfX j).symm.trans_ne
        (hf_strict (Fin.mk_lt_mk.mpr j.isLt)).ne, ⟨j.val, by omega⟩, (hfX j).trans hj⟩,
        fun ⟨hne, j, hj⟩ ↦ ?_⟩
      have hjk : j.val < k := by
        by_contra hge
        exact hne (hj ▸ congrArg f (Fin.ext (by dsimp; omega) : j = ⟨k, by omega⟩))
      exact ⟨⟨j.val, hjk⟩, (hfX ⟨j.val, hjk⟩).symm.trans hj⟩
    have hYeq : Y.val = Z.erase (Z.min' hZne) := by
      rw [← map_orderEmbOfFin_univ Y.val Y.property]; ext a
      simp only [Z, hZmin, mem_map, mem_univ, true_and, mem_erase, RelEmbedding.coe_toEmbedding]
      refine ⟨fun ⟨j, hj⟩ ↦ ⟨hj ▸ (hfY j).symm.trans_ne
        (hf_strict (Fin.mk_lt_mk.mpr (Nat.succ_pos j.val))).ne', ⟨j.val + 1, by omega⟩,
        (hfY j).trans hj⟩, fun ⟨hne, j, hj⟩ ↦ ?_⟩
      have hj0 : 0 < j.val := by
        by_contra hle
        exact hne (hj ▸ congrArg f (Fin.ext (by dsimp; omega) : j = ⟨0, by omega⟩))
      refine ⟨⟨j.val - 1, by omega⟩, (hfY ⟨j.val - 1, by omega⟩).symm.trans ?_⟩
      exact (congrArg f (Fin.ext (by dsimp; omega) : (⟨(j.val - 1) + 1, by omega⟩ : Fin _) =
          j)).trans
        hj
    exact shiftDir_of_witness_of_one_le hk hZcard hZne hXeq hYeq

/-- Asymmetry of the directed shift relation `Finset.ShiftDir`. -/
theorem shiftDir_asymm {N k : ℕ} {X Y : {e : Finset (Fin N) // e.card = k}}
    (h : ShiftDir X Y) : ¬ ShiftDir Y X := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact not_shiftDir_zero Y X
  · exact fun hYX ↦ lt_asymm ((shiftDir_iff_orderEmbOfFin hk).mp h).1
      ((shiftDir_iff_orderEmbOfFin hk).mp hYX).1

/-- The undirected Erdős–Hajnal shift graph on `k`-element subsets of `Fin N`, where `X` and `Y`
are adjacent when `ShiftDir X Y` or `ShiftDir Y X`. -/
def shiftGraph (N k : ℕ) : SimpleGraph {e : Finset (Fin N) // e.card = k} where
  Adj X Y := ShiftDir X Y ∨ ShiftDir Y X
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ h.elim (fun h' ↦ h'.1 rfl) (fun h' ↦ h'.1 rfl)⟩

/-- Adjacency in `Finset.shiftGraph` is symmetric directed shift adjacency. -/
@[simp, grind =]
lemma shiftGraph_adj {N k : ℕ} {X Y : {e : Finset (Fin N) // e.card = k}} :
    (shiftGraph N k).Adj X Y ↔ ShiftDir X Y ∨ ShiftDir Y X := by rfl

private lemma shiftDir_map_orderEmb {N₁ N₂ k : ℕ} (f : Fin N₁ ↪o Fin N₂)
    {X Y : {e : Finset (Fin N₁) // e.card = k}} (h : ShiftDir X Y) :
    ShiftDir ⟨X.val.map f.toEmbedding, (card_map _).trans X.property⟩
      ⟨Y.val.map f.toEmbedding, (card_map _).trans Y.property⟩ := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact (not_shiftDir_zero X Y h).elim
  · rw [shiftDir_iff_orderEmbOfFin hk] at h ⊢
    have hord : ∀ U : {e : Finset (Fin N₁) // e.card = k},
        (U.val.map f.toEmbedding).orderEmbOfFin ((card_map _).trans U.property) =
          (U.val.orderEmbOfFin U.property).trans f := fun U ↦
      (orderEmbOfFin_unique' ((card_map _).trans U.property) fun i ↦
        mem_map.mpr ⟨_, orderEmbOfFin_mem U.val U.property i, rfl⟩).symm
    rw [hord X, hord Y]
    exact ⟨f.strictMono h.1, fun i hi ↦ congrArg f (h.2 i hi)⟩

/-- Graph homomorphism `shiftGraph N₁ k →g shiftGraph N₂ k` induced by `Fin.castLEOrderEmb` for
`N₁ ≤ N₂`. -/
def shiftGraphHomCastLE {N₁ N₂ : ℕ} (h : N₁ ≤ N₂) (k : ℕ) :
    shiftGraph N₁ k →g shiftGraph N₂ k where
  toFun X := ⟨X.val.map (Fin.castLEEmb h), (card_map _).trans X.property⟩
  map_rel' {_ _} hadj := hadj.elim
    (fun hXY ↦ Or.inl (shiftDir_map_orderEmb (Fin.castLEOrderEmb h) hXY))
    (fun hYX ↦ Or.inr (shiftDir_map_orderEmb (Fin.castLEOrderEmb h) hYX))

/-- Downward persistence of `q`-colorability of `shiftGraph N k` for `N₁ ≤ N₂`. -/
theorem colorable_shiftGraph_of_le {N₁ N₂ k q : ℕ} (h : N₁ ≤ N₂)
    (hcol : (shiftGraph N₂ k).Colorable q) : (shiftGraph N₁ k).Colorable q :=
  hcol.of_hom (shiftGraphHomCastLE h k)

/-- Monotonicity of `(shiftGraph N k).chromaticNumber` in the ambient order size `N`. -/
theorem chromaticNumber_shiftGraph_mono {N₁ N₂ k : ℕ} (h : N₁ ≤ N₂) :
    (shiftGraph N₁ k).chromaticNumber ≤ (shiftGraph N₂ k).chromaticNumber :=
  SimpleGraph.chromaticNumber_mono_of_hom (shiftGraphHomCastLE h k)

/-- The `i`-th consecutive `k`-element window `{y(i), y(i + 1), ..., y(i + k - 1)}` of an order
embedding `y : Fin m ↪o Fin N` when `i + k ≤ m`. -/
def consecWindow {N m : ℕ} (y : Fin m ↪o Fin N) (k i : ℕ) (hi : i + k ≤ m) :
    {e : Finset (Fin N) // e.card = k} :=
  ⟨(univ.filter (fun j : Fin m ↦ i ≤ j.val ∧ j.val < i + k)).map y.toEmbedding, by
    rw [card_map]
    let g : Fin k ↪ Fin m := ⟨fun r ↦ ⟨i + r.val, by omega⟩, fun a b hab ↦
      Fin.ext (Nat.add_left_cancel (congrArg Fin.val hab))⟩
    have hfg : univ.filter (fun j : Fin m ↦ i ≤ j.val ∧ j.val < i + k) = univ.map g := by
      ext j
      simp only [mem_filter, mem_univ, true_and, mem_map]
      refine ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨j.val - i, by omega⟩, Fin.ext (show i + (j.val - i) =
          j.val by omega)⟩,
        fun ⟨r, hr⟩ ↦ ?_⟩
      have hv : i + r.val = j.val := congrArg Fin.val hr
      omega
    rw [hfg, card_map, card_fin]⟩

/-- Definitional equality for `Finset.consecWindow`. -/
lemma consecWindow_def {N m : ℕ} (y : Fin m ↪o Fin N) (k i : ℕ) (hi : i + k ≤ m) :
    (consecWindow y k i hi).val =
      (univ.filter (fun j : Fin m ↦ i ≤ j.val ∧ j.val < i + k)).map y.toEmbedding := by rfl

/-- Membership characterization for `Finset.consecWindow`. -/
@[simp, grind =]
lemma mem_consecWindow_iff {N m : ℕ} {y : Fin m ↪o Fin N} {k i : ℕ} {hi : i + k ≤ m}
    {x : Fin N} :
    x ∈ (consecWindow y k i hi).val ↔ ∃ j : Fin m, (i ≤ j.val ∧ j.val < i + k) ∧ y j = x := by
  simp [consecWindow_def]

/-- Every consecutive window of `y : Fin m ↪o Fin N` is contained in the image of `y`. -/
theorem consecWindow_subset {N m : ℕ} (y : Fin m ↪o Fin N) (k i : ℕ) (hi : i + k ≤ m) :
    (consecWindow y k i hi).val ⊆ univ.map y.toEmbedding :=
  map_subset_map.mpr (filter_subset _ _)

/-- Sorted-element formula for `Finset.consecWindow`: its `j`-th element is `y ⟨i + j, _⟩`. -/
@[simp]
theorem orderEmbOfFin_consecWindow {N m : ℕ} (y : Fin m ↪o Fin N) (k i : ℕ) (hi : i + k ≤ m)
    (j : Fin k) :
    (consecWindow y k i hi).val.orderEmbOfFin (consecWindow y k i hi).property j =
      y ⟨i + j.val, by omega⟩ := by
  have heq : (fun r : Fin k ↦ y ⟨i + r.val, by omega⟩) =
      (consecWindow y k i hi).val.orderEmbOfFin (consecWindow y k i hi).property := by
    refine orderEmbOfFin_unique (consecWindow y k i hi).property (fun r ↦ ?_)
      (y.strictMono.comp fun _ _ hab ↦ Fin.mk_lt_mk.mpr (Nat.add_lt_add_left hab i))
    exact mem_consecWindow_iff.mpr
      ⟨⟨i + r.val, by omega⟩, ⟨Nat.le_add_right i r.val, Nat.add_lt_add_left r.isLt i⟩, rfl⟩
  exact (congrFun heq j).symm

/-- Adjacent windows `i` and `i + 1` of `y : Fin m ↪o Fin N` satisfy `Finset.ShiftDir` whenever
`1 ≤ k` and `i + k < m`. -/
theorem shiftDir_consecWindow {N m : ℕ} (y : Fin m ↪o Fin N) {k i : ℕ}
    (hk : 1 ≤ k) (hi : i + k < m) :
    ShiftDir (consecWindow y k i (by omega)) (consecWindow y k (i + 1) (by omega)) := by
  rw [shiftDir_iff_orderEmbOfFin hk]
  refine ⟨?_, fun j hj ↦ ?_⟩
  · simp only [orderEmbOfFin_consecWindow]
    exact y.strictMono (Fin.mk_lt_mk.mpr (by omega))
  · simp only [orderEmbOfFin_consecWindow]
    exact congrArg y (Fin.ext (by dsimp; omega))

end ShiftGraph

/-! ### 4. Odd Shift Cycles and Unbounded Chromatic Numbers -/

section OddCycleAndUnbounded

private def consecWindowWalk {N m : ℕ} (y : Fin m ↪o Fin N) {k : ℕ} (hk : 1 ≤ k) :
    ∀ (L : ℕ) (hL : L + k ≤ m),
      (shiftGraph N k).Walk (consecWindow y k 0 (by omega)) (consecWindow y k L hL)
  | 0, _ => .nil
  | L + 1, hL =>
      (consecWindowWalk y hk L (by omega)).concat
        (shiftGraph_adj.mpr (Or.inl (shiftDir_consecWindow y hk (i := L) (by omega))))

private lemma length_consecWindowWalk {N m : ℕ} (y : Fin m ↪o Fin N) {k : ℕ} (hk : 1 ≤ k) :
    ∀ (L : ℕ) (hL : L + k ≤ m), (consecWindowWalk y hk L hL).length = L
  | 0, _ => rfl
  | L + 1, _ => by
      rw [consecWindowWalk, SimpleGraph.Walk.length_concat, length_consecWindowWalk y hk L]

/-- For `1 ≤ k` and `2 * k + 1 ≤ N`, `shiftGraph N k` contains an odd closed walk of length
`2 * k + 1` and therefore has chromatic number at least `3`. -/
theorem three_le_chromaticNumber_shiftGraph {N k : ℕ} (hk : 1 ≤ k) (hN : 2 * k + 1 ≤ N) :
    3 ≤ (shiftGraph N k).chromaticNumber := by
  suffices hbase : 3 ≤ (shiftGraph (2 * k + 1) k).chromaticNumber from
    hbase.trans (chromaticNumber_shiftGraph_mono hN)
  let y₁ : Fin (2 * k + 1) ↪o Fin (2 * k + 1) := (OrderIso.refl _).toOrderEmbedding
  let piv : Fin (2 * k + 1) := ⟨k, by omega⟩
  let y₂ : Fin (2 * k) ↪o Fin (2 * k + 1) := Fin.succAboveOrderEmb piv
  let p₁ := consecWindowWalk y₁ hk (k + 1) (by omega)
  let p₂ := consecWindowWalk y₂ hk k (by omega)
  have hstart : consecWindow y₂ k 0 (by omega) = consecWindow y₁ k 0 (by omega) := by
    let w₂ := consecWindow y₂ k 0 (by omega); let w₁ := consecWindow y₁ k 0 (by omega)
    apply Subtype.ext
    rw [← map_orderEmbOfFin_univ w₂.val w₂.property, ← map_orderEmbOfFin_univ w₁.val w₁.property]
    have hfun : w₂.val.orderEmbOfFin w₂.property = w₁.val.orderEmbOfFin w₁.property := by
      refine DFunLike.ext _ _ fun j ↦ ?_
      simp only [w₂, w₁, orderEmbOfFin_consecWindow, OrderIso.coe_toOrderEmbedding,
        OrderIso.refl_apply, zero_add, y₁, y₂, Fin.succAboveOrderEmb_apply]
      rw [Fin.succAbove_of_castSucc_lt piv _ (Fin.mk_lt_mk.mpr j.isLt)]; rfl
    rw [hfun]
  have hend : consecWindow y₂ k k (by omega) = consecWindow y₁ k (k + 1) (by omega) := by
    let w₂ := consecWindow y₂ k k (by omega); let w₁ := consecWindow y₁ k (k + 1) (by omega)
    apply Subtype.ext
    rw [← map_orderEmbOfFin_univ w₂.val w₂.property, ← map_orderEmbOfFin_univ w₁.val w₁.property]
    have hfun : w₂.val.orderEmbOfFin w₂.property = w₁.val.orderEmbOfFin w₁.property := by
      refine DFunLike.ext _ _ fun j ↦ ?_
      simp only [w₂, w₁, orderEmbOfFin_consecWindow, OrderIso.coe_toOrderEmbedding,
        OrderIso.refl_apply, y₁, y₂, Fin.succAboveOrderEmb_apply]
      rw [Fin.succAbove_of_le_castSucc piv _ (Fin.mk_le_mk.mpr (Nat.le_add_right k j.val))]
      exact Fin.ext (by dsimp; omega)
    rw [hfun]
  let loop := p₁.append (p₂.copy hstart hend).reverse
  have hlen : loop.length = 2 * k + 1 := by
    simp only [loop, p₁, p₂, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse,
      SimpleGraph.Walk.length_copy, length_consecWindowWalk]
    omega
  exact loop.three_le_chromaticNumber_of_odd_loop ⟨k, hlen⟩

/-- For `1 ≤ k` and `2 * k + 1 ≤ N`, `shiftGraph N k` is not `2`-colorable. -/
theorem not_colorable_two_shiftGraph {N k : ℕ} (hk : 1 ≤ k) (hN : 2 * k + 1 ≤ N) :
    ¬ (shiftGraph N k).Colorable 2 := fun hcol ↦
  absurd ((three_le_chromaticNumber_shiftGraph hk hN).trans hcol.chromaticNumber_le) (by norm_num)

/-- Unbounded chromatic number of `Finset.shiftGraph`: for every `1 ≤ k` and `q : ℕ`, there exists
`N : ℕ` such that `shiftGraph N k` is not `q`-colorable. -/
theorem shiftGraph_chromaticNumber_unbounded {k : ℕ} (hk : 1 ≤ k) (q : ℕ) :
    ∃ N : ℕ, ¬ (shiftGraph N k).Colorable q := by
  obtain ⟨N, hN⟩ := exists_isHypergraphRamsey k (fun _ : Fin q ↦ k + 1)
  refine ⟨N, fun ⟨C⟩ ↦ ?_⟩
  obtain ⟨c₀, Z, hZcard, hZmono⟩ := isHypergraphRamsey_iff.mp hN C
  have hZne : Z.Nonempty := card_pos.mp (by omega)
  let X : {e : Finset (Fin N) // e.card = k} :=
    ⟨Z.erase (Z.max' hZne), by have := card_erase_add_one (max'_mem Z hZne); omega⟩
  let Y : {e : Finset (Fin N) // e.card = k} :=
    ⟨Z.erase (Z.min' hZne), by have := card_erase_add_one (min'_mem Z hZne); omega⟩
  exact C.valid (Or.inl (shiftDir_of_witness_of_one_le hk hZcard hZne rfl rfl))
    ((isUniformMono_iff.mp hZmono X.val X.property (erase_subset _ _)).trans
      (isUniformMono_iff.mp hZmono Y.val Y.property (erase_subset _ _)).symm)

end OddCycleAndUnbounded

/-! ### 5. Shift Graph Chromatic Threshold `shiftColorMax` -/

section ShiftColorMax

/-- Maximum ambient order size `N : ℕ` for which `shiftGraph N k` has chromatic number at most
`q`. -/
noncomputable def shiftColorMax (q k : ℕ) : ℕ :=
  sSup {N : ℕ | (shiftGraph N k).chromaticNumber ≤ (q : ℕ∞)}

/-- Definitional equality for `Finset.shiftColorMax`. -/
lemma shiftColorMax_def (q k : ℕ) :
    shiftColorMax q k = sSup {N : ℕ | (shiftGraph N k).chromaticNumber ≤ (q : ℕ∞)} := by rfl

/-- Reformulation of `Finset.shiftColorMax` via `SimpleGraph.Colorable`. -/
lemma shiftColorMax_eq_sSup_colorable (q k : ℕ) :
    shiftColorMax q k = sSup {N : ℕ | (shiftGraph N k).Colorable q} := by
  simp_rw [shiftColorMax_def, SimpleGraph.chromaticNumber_le_iff_colorable]

private lemma colorable_shiftGraph_of_lt {N q k : ℕ} (hNk : N < k) :
    (shiftGraph N k).Colorable q := by
  have hempty : IsEmpty {e : Finset (Fin N) // e.card = k} :=
    ⟨fun X ↦ by
      have hle : X.val.card ≤ N := by simpa using card_le_univ X.val
      have hk := X.property
      omega⟩
  exact ⟨SimpleGraph.Coloring.mk isEmptyElim fun {X} _ _ ↦ isEmptyElim X⟩

/-- For `1 ≤ k`, the set of `N : ℕ` for which `shiftGraph N k` is `q`-colorable is bounded
above. -/
theorem bddAbove_colorable_shiftGraph {q k : ℕ} (hk : 1 ≤ k) :
    BddAbove {N : ℕ | (shiftGraph N k).Colorable q} := by
  obtain ⟨M, hM⟩ := shiftGraph_chromaticNumber_unbounded hk q
  refine ⟨M, fun N hN ↦ ?_⟩
  by_contra! hlt
  exact hM (colorable_shiftGraph_of_le hlt.le hN)

/-- Attainment of `Finset.shiftColorMax`: for `1 ≤ k`, `shiftGraph (shiftColorMax q k) k` is
`q`-colorable. -/
theorem colorable_shiftGraph_shiftColorMax {q k : ℕ} (hk : 1 ≤ k) :
    (shiftGraph (shiftColorMax q k) k).Colorable q := by
  rw [shiftColorMax_eq_sSup_colorable]
  exact Nat.sSup_mem ⟨0, colorable_shiftGraph_of_lt hk⟩ (bddAbove_colorable_shiftGraph hk)

/-- Threshold equivalence for `Finset.shiftColorMax` when `1 ≤ k`:
`N ≤ shiftColorMax q k ↔ (shiftGraph N k).Colorable q`. -/
@[simp, grind =]
theorem le_shiftColorMax_iff {q k N : ℕ} (hk : 1 ≤ k) :
    N ≤ shiftColorMax q k ↔ (shiftGraph N k).Colorable q := by
  refine ⟨fun h ↦ colorable_shiftGraph_of_le h (colorable_shiftGraph_shiftColorMax hk),
    fun h ↦ ?_⟩
  rw [shiftColorMax_eq_sSup_colorable]
  exact le_csSup (bddAbove_colorable_shiftGraph hk) h

/-- Exact arity-`1` formula: `shiftColorMax q 1 = q` for every `q : ℕ`. -/
@[simp]
theorem shiftColorMax_one (q : ℕ) : shiftColorMax q 1 = q := by
  have hk1 : 1 ≤ 1 := le_rfl
  apply le_antisymm
  · by_contra! hlt
    obtain ⟨C⟩ := (le_shiftColorMax_iff hk1).mp hlt
    obtain ⟨a, b, hab, hgab⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (f := fun a : Fin (q + 1) ↦ C ⟨{a}, card_singleton a⟩) (by simp)
    have hadj : ∀ {u v : Fin (q + 1)}, u < v →
        ShiftDir ⟨{u}, card_singleton u⟩ ⟨{v}, card_singleton v⟩ := fun huv ↦
      (shiftDir_iff_orderEmbOfFin hk1).mpr ⟨by simpa using huv, fun _ hi ↦ absurd hi (by omega)⟩
    rcases lt_or_gt_of_ne hab with h1 | h2
    · exact C.valid (Or.inl (hadj h1)) hgab
    · exact C.valid (Or.inr (hadj h2)) hgab
  · rw [le_shiftColorMax_iff hk1]
    refine ⟨SimpleGraph.Coloring.mk (fun X ↦ X.val.min' (card_pos.mp (by omega))) ?_⟩
    intro X Y hadj heq
    obtain ⟨x, hx⟩ := card_eq_one.mp X.property
    obtain ⟨y, hy⟩ := card_eq_one.mp Y.property
    have hxy : x = y := by simpa [hx, hy] using heq
    exact hadj.elim (fun h ↦ h.1 (Subtype.ext (by rw [hx, hy, hxy])))
      (fun h ↦ h.1 (Subtype.ext (by rw [hx, hy, hxy])))

private lemma orderEmbOfFin_pair {n : ℕ} {s t : Fin n} (hst : s < t) :
    ({s, t} : Finset (Fin n)).orderEmbOfFin (card_pair hst.ne) =
      OrderEmbedding.ofStrictMono ![s, t]
        (Fin.strictMono_iff_lt_succ.mpr fun j ↦ by fin_cases j; exact hst) :=
  (orderEmbOfFin_unique' (card_pair hst.ne) fun j ↦ by fin_cases j <;> simp).symm

private lemma shiftDir_pair_of_lt {n : ℕ} {u v w : Fin n} (huv : u < v) (hvw : v < w) :
    ShiftDir ⟨{u, v}, card_pair huv.ne⟩ ⟨{v, w}, card_pair hvw.ne⟩ := by
  rw [shiftDir_iff_orderEmbOfFin (by omega), orderEmbOfFin_pair huv, orderEmbOfFin_pair hvw]
  refine ⟨huv, fun i hi ↦ ?_⟩
  obtain rfl : i = 0 := by omega
  rfl

private lemma colorable_shiftGraph_two_pow (q : ℕ) : (shiftGraph (2 ^ q) 2).Colorable q := by
  classical
  have hbit : ∀ {a b : Fin (2 ^ q)}, a < b →
      ∃ i : Fin q, a.val.testBit i.val = false ∧ b.val.testBit i.val = true := by
    intro a b hab
    by_contra! hall
    have hle_and : b.val ≤ a.val := by
      have hand : a.val &&& b.val = b.val := by
        refine Nat.eq_of_testBit_eq fun i ↦ ?_
        rw [Nat.testBit_and]
        by_cases hi : i < q
        · cases hb : b.val.testBit i
          · simp
          · cases ha : a.val.testBit i
            · exfalso
              exact (hall ⟨i, hi⟩ ha) hb
            · simp
        · have ha0 : a.val.testBit i = false := Nat.testBit_lt_two_pow
            (a.isLt.trans_le (Nat.pow_le_pow_right (by omega) (by omega)))
          have hb0 : b.val.testBit i = false := Nat.testBit_lt_two_pow
            (b.isLt.trans_le (Nat.pow_le_pow_right (by omega) (by omega)))
          simp [ha0, hb0]
      exact hand ▸ Nat.and_le_left
    exact not_le_of_gt (Fin.lt_def.mp hab) hle_and
  have h01 : (0 : Fin 2) < 1 := by decide
  let f : {e : Finset (Fin (2 ^ q)) // e.card = 2} → Fin q := fun X ↦
    (hbit ((X.val.orderEmbOfFin X.property).strictMono h01)).choose
  have hf_spec : ∀ X : {e : Finset (Fin (2 ^ q)) // e.card = 2},
      (X.val.orderEmbOfFin X.property 0).val.testBit (f X).val = false ∧
      (X.val.orderEmbOfFin X.property 1).val.testBit (f X).val = true := fun X ↦
    (hbit ((X.val.orderEmbOfFin X.property).strictMono h01)).choose_spec
  have hvalid : ∀ {X Y : {e : Finset (Fin (2 ^ q)) // e.card = 2}}, ShiftDir X Y → f X ≠ f Y := by
    intro X Y hXY heq
    have h1 : X.val.orderEmbOfFin X.property 1 = Y.val.orderEmbOfFin Y.property 0 :=
      ((shiftDir_iff_orderEmbOfFin (by omega)).mp hXY).2 0 (by omega)
    have htrue := (hf_spec X).2
    have hfalse := (hf_spec Y).1
    rw [h1, heq] at htrue
    exact Bool.false_ne_true (hfalse.symm.trans htrue)
  exact ⟨SimpleGraph.Coloring.mk f fun hadj ↦ hadj.elim hvalid fun hYX h ↦ hvalid hYX h.symm⟩

/-- Exact arity-`2` formula: `shiftColorMax q 2 = 2 ^ q` for every `q : ℕ`. -/
@[simp]
theorem shiftColorMax_two (q : ℕ) : shiftColorMax q 2 = 2 ^ q := by
  have hk2 : 1 ≤ 2 := by omega
  apply le_antisymm
  · by_contra! hlt
    obtain ⟨C⟩ := (le_shiftColorMax_iff hk2).mp hlt
    classical
    let sig : Fin (2 ^ q + 1) → Finset (Fin q) := fun a ↦
      univ.filter fun c ↦ ∃ (b : Fin (2 ^ q + 1)) (hab : a < b),
        C ⟨{a, b}, card_pair hab.ne⟩ = c
    have hlt_ne : ∀ {a b : Fin (2 ^ q + 1)}, a < b → sig a ≠ sig b := by
      intro a b hlt_ab hsig
      let c₀ := C ⟨{a, b}, card_pair hlt_ab.ne⟩
      have hc₀ : c₀ ∈ sig b := hsig ▸ mem_filter.mpr ⟨mem_univ c₀, b, hlt_ab, rfl⟩
      obtain ⟨_, d, hbd, hcd⟩ := mem_filter.mp hc₀
      exact C.valid (Or.inl (shiftDir_pair_of_lt hlt_ab hbd)) hcd.symm
    have hinj : Function.Injective sig := fun a b hsig ↦ by
      by_contra hab
      rcases lt_or_gt_of_ne hab with h1 | h2
      · exact hlt_ne h1 hsig
      · exact hlt_ne h2 hsig.symm
    have hcard := Fintype.card_le_of_injective sig hinj
    simp only [Fintype.card_fin, Fintype.card_finset] at hcard
    omega
  · exact (le_shiftColorMax_iff hk2).mpr (colorable_shiftGraph_two_pow q)

private def dropMax {N k : ℕ} (X : {e : Finset (Fin N) // e.card = k + 1}) :
    {e : Finset (Fin N) // e.card = k} :=
  have hne : X.val.Nonempty := card_pos.mp (by omega)
  ⟨X.val.erase (X.val.max' hne), by have := card_erase_add_one (max'_mem X.val hne); omega⟩

private def dropMin {N k : ℕ} (X : {e : Finset (Fin N) // e.card = k + 1}) :
    {e : Finset (Fin N) // e.card = k} :=
  have hne : X.val.Nonempty := card_pos.mp (by omega)
  ⟨X.val.erase (X.val.min' hne), by have := card_erase_add_one (min'_mem X.val hne); omega⟩

private lemma shiftDir_dropMax_dropMin {N k : ℕ} (hk : 1 ≤ k)
    (X : {e : Finset (Fin N) // e.card = k + 1}) :
    ShiftDir (dropMax X) (dropMin X) :=
  shiftDir_of_witness_of_one_le hk X.property (card_pos.mp (by omega)) rfl rfl

private lemma dropMin_eq_dropMax_of_shiftDir {N k : ℕ}
    {X Y : {e : Finset (Fin N) // e.card = k + 1}} (h : ShiftDir X Y) :
    dropMin X = dropMax Y := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact Subtype.ext ((card_eq_zero.mp (dropMin X).property).trans (card_eq_zero.mp
      (dropMax Y).property).symm)
  · obtain ⟨_, hshift⟩ := (shiftDir_iff_orderEmbOfFin (by omega)).mp h
    have hordX := orderEmbOfFin_erase_min' X.property (card_pos.mp (by omega))
        (dropMin X).property rfl
    have hordY := orderEmbOfFin_erase_max' Y.property (card_pos.mp (by omega))
        (dropMax Y).property rfl
    have heq_ord : (dropMin X).val.orderEmbOfFin (dropMin X).property =
        (dropMax Y).val.orderEmbOfFin (dropMax Y).property := by
      apply DFunLike.coe_injective
      rw [← hordX, ← hordY]
      funext i
      exact hshift i.val (by omega)
    apply Subtype.ext
    rw [← map_orderEmbOfFin_univ (dropMin X).val (dropMin X).property,
      ← map_orderEmbOfFin_univ (dropMax Y).val (dropMax Y).property, heq_ord]

private def dropMaxHom {N k : ℕ} (hk : 1 ≤ k) :
    shiftGraph N (k + 1) →g shiftGraph N k where
  toFun := dropMax
  map_rel' {_ _} hadj := by
    have hdir : ∀ {U V : {e : Finset (Fin N) // e.card = k + 1}},
        ShiftDir U V → ShiftDir (dropMax U) (dropMax V) := fun hUV ↦ by
      rw [← dropMin_eq_dropMax_of_shiftDir hUV]
      exact shiftDir_dropMax_dropMin hk _
    exact hadj.elim (fun h ↦ Or.inl (hdir h)) (fun h ↦ Or.inr (hdir h))

/-- Monotonicity of `Finset.shiftColorMax` in the number of colors `q` for `1 ≤ k`. -/
theorem shiftColorMax_mono_left {q₁ q₂ k : ℕ} (hq : q₁ ≤ q₂) (hk : 1 ≤ k) :
    shiftColorMax q₁ k ≤ shiftColorMax q₂ k :=
  (le_shiftColorMax_iff hk).mpr ((colorable_shiftGraph_shiftColorMax hk).mono hq)

/-- Monotonicity of `Finset.shiftColorMax` in the uniformity `k` for `1 ≤ k₁ ≤ k₂`. -/
theorem shiftColorMax_mono_right {q k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk : k₁ ≤ k₂) :
    shiftColorMax q k₁ ≤ shiftColorMax q k₂ := by
  have hstep : ∀ j, 1 ≤ j → shiftColorMax q j ≤ shiftColorMax q (j + 1) := fun j hj ↦
    (le_shiftColorMax_iff (by omega)).mpr
      ((colorable_shiftGraph_shiftColorMax hj).of_hom (dropMaxHom hj))
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction d with
  | zero => simp
  | succ d ih => exact (ih (by omega)).trans (hstep (k₁ + d) (by omega))

/-- Sharpness of `1 ≤ k` in `Finset.bddAbove_colorable_shiftGraph`: at arity `k = 0`,
`shiftGraph N 0` is edgeless on a single vertex and hence `q`-colorable for every `N : ℕ` whenever
`1 ≤ q`. -/
theorem not_bddAbove_colorable_shiftGraph_zero {q : ℕ} (hq : 1 ≤ q) :
    ¬ BddAbove {N : ℕ | (shiftGraph N 0).Colorable q} := by
  rw [not_bddAbove_iff]
  intro B
  refine ⟨B + 1, ⟨SimpleGraph.Coloring.mk (fun _ ↦ ⟨0, hq⟩) ?_⟩, Nat.lt_succ_self B⟩
  intro X Y hadj
  exact (hadj.elim (not_shiftDir_zero X Y) (not_shiftDir_zero Y X)).elim

end ShiftColorMax

/-! ### 6. Harner–Entringer Binomial Step-Down, 4-to-3 Reduction, and Tower Lower Bounds -/

section TowerLowerBounds

/-- Harner–Entringer middle-binomial color step-down: for `1 ≤ k` and `C ≤ m.choose (m / 2)`, if
`shiftGraph N k` is `C`-colorable, then `shiftGraph N (k + 1)` is `m`-colorable. -/
theorem colorable_shiftGraph_succ_of_choose {N k m C : ℕ} (hk : 1 ≤ k)
    (hC : C ≤ m.choose (m / 2)) (hcol : (shiftGraph N k).Colorable C) :
    (shiftGraph N (k + 1)).Colorable m := by
  classical
  obtain ⟨f⟩ := hcol
  let Mid := {S : Finset (Fin m) // S.card = m / 2}
  have hcard_mid : Fintype.card Mid = m.choose (m / 2) := by
    let eMid : Mid ≃ ((univ : Finset (Fin m)).powersetCard (m / 2)) :=
      { toFun := fun S ↦ ⟨S.val, mem_powersetCard.mpr ⟨subset_univ S.val, S.property⟩⟩
        invFun := fun S ↦ ⟨S.val, (mem_powersetCard.mp S.property).2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Fintype.card_congr eMid, Fintype.card_coe, card_powersetCard, card_fin]
  let emb : Fin C ↪ Mid :=
    (Function.Embedding.nonempty_of_card_le (by simpa [hcard_mid] using hC)).some
  let A : {e : Finset (Fin N) // e.card = k} → Finset (Fin m) := fun U ↦ (emb (f U)).val
  have hex_diff : ∀ X : {e : Finset (Fin N) // e.card = k + 1},
      ∃ c : Fin m, c ∈ A (dropMax X) ∧ c ∉ A (dropMin X) := fun X ↦ by
    have hneA : A (dropMax X) ≠ A (dropMin X) := fun heq ↦
      f.valid (Or.inl (shiftDir_dropMax_dropMin hk X)) (emb.injective (Subtype.ext heq))
    exact not_subset.mp fun hsub ↦
      hneA (eq_of_subset_of_card_le hsub (by rw [(emb _).property, (emb _).property]))
  let g : {e : Finset (Fin N) // e.card = k + 1} → Fin m := fun X ↦ (hex_diff X).choose
  have hvalid : ∀ {X Y : {e : Finset (Fin N) // e.card = k + 1}}, ShiftDir X Y → g X ≠ g Y := by
    intro X Y hXY heq
    have h1 : g X ∉ A (dropMin X) := (hex_diff X).choose_spec.2
    have h2 : g Y ∈ A (dropMax Y) := (hex_diff Y).choose_spec.1
    rw [← dropMin_eq_dropMax_of_shiftDir hXY, ← heq] at h2
    exact h1 h2
  exact ⟨SimpleGraph.Coloring.mk g fun hadj ↦ hadj.elim hvalid fun hYX h ↦ hvalid hYX h.symm⟩

private def recolor4to3 (a b c : Fin 4) : Fin 3 :=
  if hb : b.val < 3 then ⟨b.val, hb⟩
  else if a.val ≠ 0 ∧ c.val ≠ 0 then 0
  else if a.val ≠ 1 ∧ c.val ≠ 1 then 1
  else 2

private lemma recolor4to3_ne {a b c d : Fin 4} (hab : a ≠ b) (hbc : b ≠ c) (hcd : c ≠ d) :
    recolor4to3 a b c ≠ recolor4to3 b c d := by
  have ha := a.isLt; have hb := b.isLt; have hc := c.isLt; have hd := d.isLt
  have hab' : a.val ≠ b.val := Fin.val_ne_of_ne hab
  have hbc' : b.val ≠ c.val := Fin.val_ne_of_ne hbc
  have hcd' : c.val ≠ d.val := Fin.val_ne_of_ne hcd
  dsimp only [recolor4to3]
  split_ifs <;> intro heq <;>
    (have hval := congrArg Fin.val heq; simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at hval;
      omega)

/-- Two-step `4`-to-`3` color reduction: for `1 ≤ k`, if `shiftGraph N k` is `4`-colorable, then
`shiftGraph N (k + 2)` is `3`-colorable. -/
theorem colorable_shiftGraph_add_two_three_of_four {N k : ℕ} (hk : 1 ≤ k)
    (hcol : (shiftGraph N k).Colorable 4) : (shiftGraph N (k + 2)).Colorable 3 := by
  obtain ⟨C⟩ := hcol
  let u₀ : {e : Finset (Fin N) // e.card = k + 2} → {e : Finset (Fin N) // e.card = k} :=
    fun W ↦ dropMax (dropMax W)
  let u₁ : {e : Finset (Fin N) // e.card = k + 2} → {e : Finset (Fin N) // e.card = k} :=
    fun W ↦ dropMin (dropMax W)
  let u₂ : {e : Finset (Fin N) // e.card = k + 2} → {e : Finset (Fin N) // e.card = k} :=
    fun W ↦ dropMin (dropMin W)
  let g : {e : Finset (Fin N) // e.card = k + 2} → Fin 3 :=
    fun W ↦ recolor4to3 (C (u₀ W)) (C (u₁ W)) (C (u₂ W))
  have hu₁_eq : ∀ W, u₁ W = dropMax (dropMin W) := fun W ↦
    dropMin_eq_dropMax_of_shiftDir (shiftDir_dropMax_dropMin (by omega) W)
  have hvalid : ∀ {W W' : {e : Finset (Fin N) // e.card = k + 2}},
      ShiftDir W W' → g W ≠ g W' := by
    intro W W' hWW'
    have hlink : dropMin W = dropMax W' := dropMin_eq_dropMax_of_shiftDir hWW'
    have h10 : u₁ W = u₀ W' := (hu₁_eq W).trans (congrArg dropMax hlink)
    have h21 : u₂ W = u₁ W' := congrArg dropMin hlink
    have hab : C (u₀ W) ≠ C (u₁ W) := C.valid (Or.inl (shiftDir_dropMax_dropMin hk (dropMax W)))
    have hbc : C (u₁ W) ≠ C (u₂ W) := by
      rw [hu₁_eq W]; exact C.valid (Or.inl (shiftDir_dropMax_dropMin hk (dropMin W)))
    have hcd : C (u₂ W) ≠ C (u₂ W') := by
      rw [h21, hu₁_eq W']; exact C.valid (Or.inl (shiftDir_dropMax_dropMin hk (dropMin W')))
    dsimp only [g]; rw [← h10, ← h21]
    exact recolor4to3_ne hab hbc hcd
  exact ⟨SimpleGraph.Coloring.mk g fun hadj ↦ hadj.elim hvalid fun hW'W h ↦ hvalid hW'W h.symm⟩

private def iterMiddleChoose : ℕ → ℕ
  | 0 => 4
  | r + 1 => (iterMiddleChoose r).choose (iterMiddleChoose r / 2)

private lemma colorable_four_of_iterMiddleChoose {N : ℕ} :
    ∀ (r j : ℕ), 1 ≤ j →
      (shiftGraph N j).Colorable (iterMiddleChoose r) →
        (shiftGraph N (j + r)).Colorable 4
  | 0, _, _, hcol => hcol
  | r + 1, j, hj, hcol =>
      have hadd : j + 1 + r = j + (r + 1) := by omega
      hadd ▸ colorable_four_of_iterMiddleChoose r (j + 1) (by omega)
        (colorable_shiftGraph_succ_of_choose hj le_rfl hcol)

private lemma two_pow_half_succ_le_choose_middle {m : ℕ} (hm : 10 ≤ m) :
    2 ^ (m / 2 + 1) ≤ m.choose (m / 2) := by
  let q := m / 2
  have hq : 5 ≤ q := by omega
  have hlin : 2 * q + 2 ≤ 2 ^ (q - 1) := by
    obtain ⟨d, hqd⟩ := Nat.exists_eq_add_of_le hq
    rw [hqd]; clear hq hqd q m hm
    induction d with
    | zero => norm_num
    | succ d ih =>
      have hdpos : 2 ≤ 2 ^ (4 + d) :=
        calc 2 = 2 ^ 1 := rfl
          _ ≤ 2 ^ (4 + d) := Nat.pow_le_pow_right (by omega) (by omega)
      rw [show 5 + (d + 1) - 1 = (4 + d) + 1 by omega, Nat.pow_succ]
      rw [show 5 + d - 1 = 4 + d by omega] at ih
      omega
  have hmul_pow : (m + 1) * 2 ^ (q + 1) ≤ 2 ^ m := by
    calc (m + 1) * 2 ^ (q + 1)
      _ ≤ (2 * q + 2) * 2 ^ (q + 1) := Nat.mul_le_mul_right _ (by omega)
      _ ≤ 2 ^ (q - 1) * 2 ^ (q + 1) := Nat.mul_le_mul_right _ hlin
      _ = 2 ^ ((q - 1) + (q + 1)) := (Nat.pow_add 2 (q - 1) (q + 1)).symm
      _ = 2 ^ (2 * q) := by congr 1; omega
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) (by omega)
  have hchoose_sum : 2 ^ m ≤ (m + 1) * m.choose q := by
    rw [← Nat.sum_range_choose m]
    simpa [card_range] using
      sum_le_card_nsmul (range (m + 1)) (fun i ↦ m.choose i) (m.choose q)
        fun i _ ↦ Nat.choose_le_middle i m
  exact Nat.le_of_mul_le_mul_left (hmul_pow.trans hchoose_sum) (Nat.succ_pos m)

private lemma choose_twenty_ten_ge : 2 * 65536 ≤ (20 : ℕ).choose 10 := by
  have h1 : 10 ≤ 20 := by omega
  have h20 : (20 : ℕ).choose 10 * Nat.factorial 10 * Nat.factorial 10 = Nat.factorial 20 := by
    simpa using Nat.choose_mul_factorial_mul_factorial h1
  have hmul : 2 * 65536 * Nat.factorial 10 * Nat.factorial 10 ≤ Nat.factorial 20 := by
    norm_num [Nat.factorial_succ]
  exact Nat.le_of_mul_le_mul_right
    (Nat.le_of_mul_le_mul_right (h20 ▸ hmul) (Nat.factorial_pos 10)) (Nat.factorial_pos 10)

private lemma two_add_tower_succ_le_iterMiddleChoose :
    ∀ r : ℕ, 2 + tower (r + 1) 2 ≤ iterMiddleChoose r
  | 0 => by simp [iterMiddleChoose]
  | 1 => by
      have h42 : (4 : ℕ).choose 2 = 6 := by decide
      simp [iterMiddleChoose, h42]
  | 2 => by
      have h42 : (4 : ℕ).choose 2 = 6 := by decide
      have h63 : (6 : ℕ).choose 3 = 20 := by decide
      simp [iterMiddleChoose, h42, h63]
  | r + 3 => by
      suffices hstrong : ∀ d : ℕ, 2 * tower (d + 4) 2 ≤ iterMiddleChoose (d + 3) by
        have hd := hstrong r
        have hpos : 2 ≤ tower (r + 4) 2 :=
          tower_one 2 ▸ tower_mono_left (i := 1) (j := r + 4) (x := 2) (by omega) (by omega)
        rw [show r + 3 + 1 = r + 4 by omega]
        omega
      intro d
      induction d with
      | zero =>
        have h42 : (4 : ℕ).choose 2 = 6 := by decide
        have h63 : (6 : ℕ).choose 3 = 20 := by decide
        simp only [zero_add, iterMiddleChoose, h42, h63, tower_four_two]
        simpa using choose_twenty_ten_ge
      | succ d ih =>
        have ht_big : 65536 ≤ tower (d + 4) 2 :=
          tower_four_two ▸ tower_mono_left (by omega) (by omega)
        have hstep := two_pow_half_succ_le_choose_middle (m := iterMiddleChoose (d + 3)) (by omega)
        calc 2 * tower (d + 5) 2
          _ = 2 ^ (tower (d + 4) 2 + 1) := by
              rw [show d + 5 = (d + 4) + 1 by omega, tower_succ_two (d + 4), Nat.pow_succ,
                Nat.mul_comm]
          _ ≤ 2 ^ (iterMiddleChoose (d + 3) / 2 + 1) :=
              Nat.pow_le_pow_right (by omega) (by omega)
          _ ≤ iterMiddleChoose (d + 4) := hstep

/-- Iterated exponential tower lower bound on the `4`-color shift-graph threshold:
`4 * tower k 2 ≤ shiftColorMax 4 k` for all `2 ≤ k`. -/
theorem four_mul_tower_le_shiftColorMax_four {k : ℕ} (hk : 2 ≤ k) :
    4 * tower k 2 ≤ shiftColorMax 4 k := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [le_shiftColorMax_iff (by omega)]
  have hcol_top : (shiftGraph (2 ^ iterMiddleChoose r) (2 + r)).Colorable 4 :=
    colorable_four_of_iterMiddleChoose r 2 (by omega) (colorable_shiftGraph_two_pow _)
  have hle_N : 4 * tower (2 + r) 2 ≤ 2 ^ iterMiddleChoose r := by
    have ht : 4 * tower (2 + r) 2 = 2 ^ (2 + tower (r + 1) 2) := by
      rw [show 2 + r = (r + 1) + 1 by omega, tower_succ_two, Nat.pow_add]
    rw [ht]
    exact Nat.pow_le_pow_right (by omega) (two_add_tower_succ_le_iterMiddleChoose r)
  exact colorable_shiftGraph_of_le hle_N hcol_top

/-- Sharpened iterated exponential tower lower bound on the `3`-color shift-graph threshold:
`4 * tower (k - 2) 2 ≤ shiftColorMax 3 k` for all `4 ≤ k`. -/
theorem four_mul_tower_sub_two_le_shiftColorMax_three {k : ℕ} (hk : 4 ≤ k) :
    4 * tower (k - 2) 2 ≤ shiftColorMax 3 k := by
  rw [le_shiftColorMax_iff (by omega)]
  have hcol4 : (shiftGraph (4 * tower (k - 2) 2) (k - 2)).Colorable 4 :=
    (le_shiftColorMax_iff (by omega)).mp (four_mul_tower_le_shiftColorMax_four (by omega))
  exact (show k - 2 + 2 = k by omega) ▸
    colorable_shiftGraph_add_two_three_of_four (by omega) hcol4

/-- Iterated exponential tower lower bound on the `3`-color shift-graph threshold:
`4 * tower (k - 3) 2 ≤ shiftColorMax 3 k` for all `4 ≤ k`. -/
theorem four_mul_tower_le_shiftColorMax_three {k : ℕ} (hk : 4 ≤ k) :
    4 * tower (k - 3) 2 ≤ shiftColorMax 3 k :=
  (Nat.mul_le_mul_left 4 (tower_mono_left (by omega) (by omega))).trans
    (four_mul_tower_sub_two_le_shiftColorMax_three hk)

end TowerLowerBounds

/-! ### 7. Ordered Shift-Path Ramsey Numbers -/

section ShiftPathRamsey

/-- An `m`-vertex sequence `p : Fin m → {e : Finset (Fin N) // e.card = k}` is an ordered shift
path if `ShiftDir (p i) (p (i + 1))` holds for every `i + 1 < m`. -/
def IsShiftPath {N k m : ℕ} (p : Fin m → {e : Finset (Fin N) // e.card = k}) : Prop :=
  ∀ (i : ℕ) (hi : i + 1 < m), ShiftDir (p ⟨i, by omega⟩) (p ⟨i + 1, hi⟩)

/-- Definitional equality for `Finset.IsShiftPath`. -/
lemma isShiftPath_def {N k m : ℕ} (p : Fin m → {e : Finset (Fin N) // e.card = k}) :
    IsShiftPath p =
      (∀ (i : ℕ) (hi : i + 1 < m), ShiftDir (p ⟨i, by omega⟩) (p ⟨i + 1, hi⟩)) := by rfl

/-- Unfolding equivalence for `Finset.IsShiftPath`. -/
@[simp, grind =]
lemma isShiftPath_iff {N k m : ℕ} {p : Fin m → {e : Finset (Fin N) // e.card = k}} :
    IsShiftPath p ↔
      ∀ (i : ℕ) (hi : i + 1 < m), ShiftDir (p ⟨i, by omega⟩) (p ⟨i + 1, hi⟩) := by rfl

/-- Window parametrization of ordered shift paths: for `1 ≤ k` and `1 ≤ m`, `p` is an ordered shift
path if and only if there exists an order embedding `y : Fin (k + m - 1) ↪o Fin N` whose
consecutive `k`-element windows are `p 0, ..., p (m - 1)`. -/
theorem isShiftPath_iff_exists_orderEmb {N k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m)
    {p : Fin m → {e : Finset (Fin N) // e.card = k}} :
    IsShiftPath p ↔
      ∃ y : Fin (k + m - 1) ↪o Fin N, ∀ i : Fin m, p i = consecWindow y k i.val (by omega) := by
  constructor
  · intro hp
    let x : ∀ i : Fin m, Fin k ↪o Fin N := fun i ↦ (p i).val.orderEmbOfFin (p i).property
    let yFun : Fin (k + m - 1) → Fin N := fun t ↦
      if ht : t.val < k then x ⟨0, hm⟩ ⟨t.val, ht⟩
      else x ⟨t.val - (k - 1), by omega⟩ ⟨k - 1, by omega⟩
    have hdiag : ∀ (i : ℕ) (hi : i < m) (j : ℕ) (hj : j < k),
        x ⟨i, hi⟩ ⟨j, hj⟩ = yFun ⟨i + j, by omega⟩ := by
      intro i
      induction i with
      | zero => intro _ j hj; dsimp only [yFun]; simp [hj]
      | succ i ih =>
        intro hi j hj
        obtain ⟨_, hstep⟩ := (shiftDir_iff_orderEmbOfFin hk).mp (hp i hi)
        by_cases hj1 : j + 1 < k
        · rw [← hstep j hj1, ih (by omega) (j + 1) hj1]
          exact congrArg yFun (Fin.ext (by dsimp; omega))
        · have hjk : j = k - 1 := by omega
          subst hjk
          have hnk : ¬ (i + 1) + (k - 1) < k := by omega
          dsimp only [yFun]; simp only [hnk, ↓reduceDIte]
          have hidx : (⟨(i + 1) + (k - 1) - (k - 1), by omega⟩ : Fin m) = ⟨i + 1, hi⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hidx]
    have hstep_lt : ∀ (t : ℕ) (ht : t + 1 < k + m - 1),
        yFun ⟨t, by omega⟩ < yFun ⟨t + 1, ht⟩ := by
      intro t ht
      by_cases ht1 : t + 1 < k
      · have ht0 : t < k := by omega
        dsimp only [yFun]; simp only [ht0, ht1, ↓reduceDIte]
        exact (x ⟨0, hm⟩).strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self t))
      · let i' := t - (k - 1)
        have hi_lt : i' + 1 < m := by omega
        have heq_l : yFun ⟨t, by omega⟩ = x ⟨i', by omega⟩ ⟨k - 1, by omega⟩ := by
          have h1 := hdiag i' (by omega) (k - 1) (by omega)
          have h2 : (⟨i' + (k - 1), by omega⟩ : Fin (k + m - 1)) = ⟨t, by omega⟩ :=
            Fin.ext (by dsimp [i']; omega)
          exact (h2 ▸ h1).symm
        have heq_r : yFun ⟨t + 1, ht⟩ = x ⟨i' + 1, hi_lt⟩ ⟨k - 1, by omega⟩ := by
          have h1 := hdiag (i' + 1) hi_lt (k - 1) (by omega)
          have h2 : (⟨(i' + 1) + (k - 1), by omega⟩ : Fin (k + m - 1)) = ⟨t + 1, ht⟩ :=
            Fin.ext (by dsimp [i']; omega)
          exact (h2 ▸ h1).symm
        rw [heq_l, heq_r]
        obtain ⟨h0', hstep⟩ := (shiftDir_iff_orderEmbOfFin hk).mp (hp i' hi_lt)
        rcases eq_or_lt_of_le hk with rfl | hk2
        · exact h0'
        · have hsub : (⟨(k - 2) + 1, by omega⟩ : Fin k) = ⟨k - 1, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [← hsub, hstep (k - 2) (by omega)]
          exact (x ⟨i' + 1, hi_lt⟩).strictMono (Fin.mk_lt_mk.mpr (by omega))
    have hy_strict : StrictMono yFun := fun a b hab ↦ by
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt (Fin.lt_def.mp hab)
      have hchain : ∀ (d' : ℕ) (hd_lt : a.val + d' + 1 < k + m - 1),
          yFun a < yFun ⟨a.val + d' + 1, hd_lt⟩ := by
        intro d'
        induction d' with
        | zero => intro hd_lt; simpa using hstep_lt a.val hd_lt
        | succ d' ih =>
          intro hd_lt
          exact (ih (by omega)).trans
            (by simpa [Nat.add_assoc] using hstep_lt (a.val + d' + 1) (by omega))
      exact (Fin.ext (by dsimp; omega) : (⟨a.val + d + 1, by omega⟩ : Fin _) = b) ▸
        hchain d (by omega)
    let y : Fin (k + m - 1) ↪o Fin N := OrderEmbedding.ofStrictMono yFun hy_strict
    refine ⟨y, fun i ↦ ?_⟩
    let w := consecWindow y k i.val (by omega)
    apply Subtype.ext
    rw [← map_orderEmbOfFin_univ (p i).val
        (p i).property, ← map_orderEmbOfFin_univ w.val w.property]
    have hfun : (p i).val.orderEmbOfFin (p i).property = w.val.orderEmbOfFin w.property :=
      DFunLike.ext _ _ fun j ↦ by
        rw [orderEmbOfFin_consecWindow]; exact hdiag i.val i.isLt j.val j.isLt
    rw [hfun]
  · rintro ⟨y, hy⟩ i hi
    rw [hy ⟨i, by omega⟩, hy ⟨i + 1, hi⟩]
    exact shiftDir_consecWindow y hk (by dsimp; omega)

/-- Multicolor ordered shift-path Ramsey predicate: every `κ`-coloring of the `k`-subsets of
`Fin N` admits a color `a : κ` and an `a`-monochromatic ordered shift path of `l a` vertices. -/
def IsShiftPathRamsey (k N : ℕ) {κ : Type*} (l : κ → ℕ) : Prop :=
  ∀ c : {e : Finset (Fin N) // e.card = k} → κ,
    ∃ (a : κ) (p : Fin (l a) → {e : Finset (Fin N) // e.card = k}),
      IsShiftPath p ∧ ∀ j : Fin (l a), c (p j) = a

/-- Definitional equality for `Finset.IsShiftPathRamsey`. -/
lemma isShiftPathRamsey_def (k N : ℕ) {κ : Type*} (l : κ → ℕ) :
    IsShiftPathRamsey k N l =
      (∀ c : {e : Finset (Fin N) // e.card = k} → κ,
        ∃ (a : κ) (p : Fin (l a) → {e : Finset (Fin N) // e.card = k}),
          IsShiftPath p ∧ ∀ j : Fin (l a), c (p j) = a) := by rfl

/-- Unfolding equivalence for `Finset.IsShiftPathRamsey`. -/
@[simp, grind =]
lemma isShiftPathRamsey_iff {k N : ℕ} {κ : Type*} {l : κ → ℕ} :
    IsShiftPathRamsey k N l ↔
      ∀ c : {e : Finset (Fin N) // e.card = k} → κ,
        ∃ (a : κ) (p : Fin (l a) → {e : Finset (Fin N) // e.card = k}),
          IsShiftPath p ∧ ∀ j : Fin (l a), c (p j) = a := by rfl

/-- Two-color ordered shift-path Ramsey predicate: every `Fin 2`-coloring of the `k`-subsets of
`Fin N` admits either a `0`-monochromatic ordered shift path of `m` vertices or a
`1`-monochromatic ordered shift path of `n` vertices. -/
def IsShiftPathRamsey₂ (k N m n : ℕ) : Prop :=
  ∀ c : {e : Finset (Fin N) // e.card = k} → Fin 2,
    (∃ p : Fin m → {e : Finset (Fin N) // e.card = k},
      IsShiftPath p ∧ ∀ j : Fin m, c (p j) = 0) ∨
    (∃ q : Fin n → {e : Finset (Fin N) // e.card = k},
      IsShiftPath q ∧ ∀ j : Fin n, c (q j) = 1)

/-- Definitional equality for `Finset.IsShiftPathRamsey₂`. -/
lemma isShiftPathRamsey₂_def (k N m n : ℕ) :
    IsShiftPathRamsey₂ k N m n =
      (∀ c : {e : Finset (Fin N) // e.card = k} → Fin 2,
        (∃ p : Fin m → {e : Finset (Fin N) // e.card = k},
          IsShiftPath p ∧ ∀ j : Fin m, c (p j) = 0) ∨
        (∃ q : Fin n → {e : Finset (Fin N) // e.card = k},
          IsShiftPath q ∧ ∀ j : Fin n, c (q j) = 1)) := by rfl

/-- Unfolding equivalence for `Finset.IsShiftPathRamsey₂`. -/
@[simp, grind =]
lemma isShiftPathRamsey₂_iff {k N m n : ℕ} :
    IsShiftPathRamsey₂ k N m n ↔
      ∀ c : {e : Finset (Fin N) // e.card = k} → Fin 2,
        (∃ p : Fin m → {e : Finset (Fin N) // e.card = k},
          IsShiftPath p ∧ ∀ j : Fin m, c (p j) = 0) ∨
        (∃ q : Fin n → {e : Finset (Fin N) // e.card = k},
          IsShiftPath q ∧ ∀ j : Fin n, c (q j) = 1) := by rfl

/-- Equivalence between `Finset.IsShiftPathRamsey` over `Fin 2` via `Fin.cases` and
`Finset.IsShiftPathRamsey₂`. -/
theorem isShiftPathRamsey_fin_two_iff {k N m n : ℕ} :
    IsShiftPathRamsey k N (Fin.cases m (fun _ : Fin 1 ↦ n)) ↔
      IsShiftPathRamsey₂ k N m n := by
  rw [isShiftPathRamsey_iff, isShiftPathRamsey₂_iff]
  refine forall_congr' fun c ↦ ⟨?_, ?_⟩
  · rintro ⟨a, h⟩; fin_cases a; exacts [Or.inl h, Or.inr h]
  · rintro (⟨p, hp⟩ | ⟨q, hq⟩); exacts [⟨0, p, hp⟩, ⟨1, q, hq⟩]

/-- Multicolor ordered shift-path Ramsey number `P_k((l_a)_{a ∈ κ})`, defined as the least `N : ℕ`
for which `IsShiftPathRamsey k N l` holds. -/
noncomputable def shiftPathRamsey (k : ℕ) {κ : Type*} (l : κ → ℕ) : ℕ :=
  sInf {N : ℕ | IsShiftPathRamsey k N l}

/-- Definitional equality for `Finset.shiftPathRamsey`. -/
lemma shiftPathRamsey_def (k : ℕ) {κ : Type*} (l : κ → ℕ) :
    shiftPathRamsey k l = sInf {N : ℕ | IsShiftPathRamsey k N l} := by rfl

/-- Two-color ordered shift-path Ramsey number `P_k(m, n)`, defined as the least `N : ℕ` for which
`IsShiftPathRamsey₂ k N m n` holds. -/
noncomputable def shiftPathRamsey₂ (k m n : ℕ) : ℕ :=
  sInf {N : ℕ | IsShiftPathRamsey₂ k N m n}

/-- Definitional equality for `Finset.shiftPathRamsey₂`. -/
lemma shiftPathRamsey₂_def (k m n : ℕ) :
    shiftPathRamsey₂ k m n = sInf {N : ℕ | IsShiftPathRamsey₂ k N m n} := by rfl

/-- Upward persistence of `Finset.IsShiftPathRamsey` in `N`. -/
theorem IsShiftPathRamsey.of_le {k N₁ N₂ : ℕ} {κ : Type*} {l : κ → ℕ}
    (hN : N₁ ≤ N₂) (h : IsShiftPathRamsey k N₁ l) : IsShiftPathRamsey k N₂ l := by
  rw [isShiftPathRamsey_iff] at h ⊢
  intro c
  let f := Fin.castLEOrderEmb hN
  obtain ⟨a, p, hp, hmono⟩ := h (fun e ↦ c ⟨e.val.map f.toEmbedding, (card_map _).trans e.property⟩)
  exact ⟨a, fun j ↦ ⟨(p j).val.map f.toEmbedding, (card_map _).trans (p j).property⟩,
    fun i hi ↦ shiftDir_map_orderEmb f (hp i hi), hmono⟩

/-- Upward persistence of `Finset.IsShiftPathRamsey₂` in `N`. -/
theorem IsShiftPathRamsey₂.of_le {k N₁ N₂ m n : ℕ} (hN : N₁ ≤ N₂)
    (h : IsShiftPathRamsey₂ k N₁ m n) : IsShiftPathRamsey₂ k N₂ m n := by
  rw [← isShiftPathRamsey_fin_two_iff] at h ⊢
  exact h.of_le hN

private lemma shiftPath_of_isUniformMono {N k m : ℕ} {κ : Type*}
    {c : {e : Finset (Fin N) // e.card = k} → κ} {a : κ} {S : Finset (Fin N)}
    (hk : 1 ≤ k) (hm : 1 ≤ m) (hScard : S.card = k + m - 1) (hSmono : IsUniformMono k c a S) :
    ∃ p : Fin m → {e : Finset (Fin N) // e.card = k},
      IsShiftPath p ∧ ∀ j : Fin m, c (p j) = a := by
  let y := S.orderEmbOfFin hScard
  refine ⟨fun i ↦ consecWindow y k i.val (by omega),
    (isShiftPath_iff_exists_orderEmb hk hm).mpr ⟨y, fun _ ↦ rfl⟩, fun i ↦ ?_⟩
  let w := consecWindow y k i.val (by omega)
  exact isUniformMono_iff.mp hSmono w.val w.property ((consecWindow_subset y k i.val _).trans
      (by simp [y]))

/-- Every monochromatic `(k + m - 1)`-subset or `(k + n - 1)`-subset in arity `k` (`1 ≤ k`,
`1 ≤ m`, `1 ≤ n`) yields a monochromatic ordered shift path of `m` or `n` vertices via its
consecutive windows. -/
theorem isShiftPathRamsey₂_of_isHypergraphRamsey₂ {k N m n : ℕ}
    (hk : 1 ≤ k) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (h : IsHypergraphRamsey₂ k (Fin N) (k + m - 1) (k + n - 1)) :
    IsShiftPathRamsey₂ k N m n :=
  isShiftPathRamsey₂_iff.mpr fun c ↦
    (isHypergraphRamsey₂_iff.mp h c).imp
      (fun ⟨_, hScard, hSmono⟩ ↦ shiftPath_of_isUniformMono hk hm hScard hSmono)
      (fun ⟨_, hTcard, hTmono⟩ ↦ shiftPath_of_isUniformMono hk hn hTcard hTmono)

/-- Finiteness of multicolor ordered shift-path Ramsey numbers for `1 ≤ k` and finite `κ`. -/
theorem exists_isShiftPathRamsey {k : ℕ} (hk : 1 ≤ k) {κ : Type*} [Finite κ] (l : κ → ℕ) :
    ∃ N : ℕ, IsShiftPathRamsey k N l := by
  obtain ⟨N, hN⟩ := exists_isHypergraphRamsey k (fun a : κ ↦ k + l a)
  refine ⟨N, isShiftPathRamsey_iff.mpr fun c ↦ ?_⟩
  obtain ⟨a, S, hScard, hSmono⟩ := isHypergraphRamsey_iff.mp hN c
  rcases Nat.eq_zero_or_pos (l a) with hla0 | hlapos
  · exact ⟨a, fun j ↦ (Nat.not_lt_zero j.val (hla0 ▸ j.isLt)).elim, fun i hi ↦ by omega,
      fun j ↦ (Nat.not_lt_zero j.val (hla0 ▸ j.isLt)).elim⟩
  · obtain ⟨S', hS'sub, hS'card⟩ := exists_subset_card_eq (s := S) (n := k + l a - 1) (by omega)
    exact ⟨a, shiftPath_of_isUniformMono hk hlapos hS'card (hSmono.subset hS'sub)⟩

/-- Finiteness of two-color ordered shift-path Ramsey numbers for `1 ≤ k`. -/
theorem exists_isShiftPathRamsey₂ {k : ℕ} (hk : 1 ≤ k) (m n : ℕ) :
    ∃ N : ℕ, IsShiftPathRamsey₂ k N m n := by
  obtain ⟨N, hN⟩ := exists_isShiftPathRamsey hk (Fin.cases m (fun _ : Fin 1 ↦ n))
  exact ⟨N, isShiftPathRamsey_fin_two_iff.mp hN⟩

/-- Attainment of `Finset.shiftPathRamsey` for `1 ≤ k` and finite `κ`. -/
theorem isShiftPathRamsey_shiftPathRamsey {k : ℕ} (hk : 1 ≤ k) {κ : Type*} [Finite κ]
    (l : κ → ℕ) : IsShiftPathRamsey k (shiftPathRamsey k l) l := by
  rw [shiftPathRamsey_def]
  exact Nat.sInf_mem (s := {N : ℕ | IsShiftPathRamsey k N l}) (exists_isShiftPathRamsey hk l)

/-- Attainment of `Finset.shiftPathRamsey₂` for `1 ≤ k`. -/
theorem isShiftPathRamsey₂_shiftPathRamsey₂ {k : ℕ} (hk : 1 ≤ k) (m n : ℕ) :
    IsShiftPathRamsey₂ k (shiftPathRamsey₂ k m n) m n := by
  rw [shiftPathRamsey₂_def]
  exact Nat.sInf_mem (s := {N : ℕ | IsShiftPathRamsey₂ k N m n}) (exists_isShiftPathRamsey₂ hk m n)

/-- Threshold equivalence for `Finset.shiftPathRamsey` when `1 ≤ k` and `κ` is finite. -/
@[simp, grind =]
theorem shiftPathRamsey_le_iff {k N : ℕ} (hk : 1 ≤ k) {κ : Type*} [Finite κ] {l : κ → ℕ} :
    shiftPathRamsey k l ≤ N ↔ IsShiftPathRamsey k N l := by
  refine ⟨fun hle ↦ (isShiftPathRamsey_shiftPathRamsey hk l).of_le hle, fun h ↦ ?_⟩
  rw [shiftPathRamsey_def]; exact Nat.sInf_le h

/-- Threshold equivalence for `Finset.shiftPathRamsey₂` when `1 ≤ k`. -/
@[simp, grind =]
theorem shiftPathRamsey₂_le_iff {k m n N : ℕ} (hk : 1 ≤ k) :
    shiftPathRamsey₂ k m n ≤ N ↔ IsShiftPathRamsey₂ k N m n := by
  refine ⟨fun hle ↦ (isShiftPathRamsey₂_shiftPathRamsey₂ hk m n).of_le hle, fun h ↦ ?_⟩
  rw [shiftPathRamsey₂_def]; exact Nat.sInf_le h

/-- Consistency between `Finset.shiftPathRamsey` over `Fin 2` via `Fin.cases` and
`Finset.shiftPathRamsey₂` for `1 ≤ k`. -/
theorem shiftPathRamsey_fin_two {k : ℕ} (hk : 1 ≤ k) (m n : ℕ) :
    shiftPathRamsey k (Fin.cases m (fun _ : Fin 1 ↦ n)) = shiftPathRamsey₂ k m n := by
  apply le_antisymm
  · rw [shiftPathRamsey_le_iff hk, isShiftPathRamsey_fin_two_iff]
    exact isShiftPathRamsey₂_shiftPathRamsey₂ hk m n
  · rw [shiftPathRamsey₂_le_iff hk, ← isShiftPathRamsey_fin_two_iff]
    exact isShiftPathRamsey_shiftPathRamsey hk _

/-- Upper bound comparing two-color ordered shift-path Ramsey numbers with uniform hypergraph
Ramsey numbers: `P_k(m, n) ≤ R^{(k)}(k + m - 1, k + n - 1)` for `1 ≤ k`, `1 ≤ m`, `1 ≤ n`. -/
theorem shiftPathRamsey₂_le_hypergraphRamsey₂ {k m n : ℕ}
    (hk : 1 ≤ k) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    shiftPathRamsey₂ k m n ≤ hypergraphRamsey₂ k (k + m - 1) (k + n - 1) :=
  (shiftPathRamsey₂_le_iff hk).mpr
    (isShiftPathRamsey₂_of_isHypergraphRamsey₂ hk hm hn
      (isHypergraphRamsey₂_hypergraphRamsey₂ k (k + m - 1) (k + n - 1)))

private lemma isShiftPathRamsey_const_two_iff_not_colorable {k N q : ℕ} :
    IsShiftPathRamsey k N (fun _ : Fin q ↦ 2) ↔ ¬ (shiftGraph N k).Colorable q := by
  rw [isShiftPathRamsey_iff]
  constructor
  · rintro h ⟨C⟩
    obtain ⟨_, p, hp, hmono⟩ := h C
    exact C.valid (Or.inl (hp 0 (by omega))) ((hmono 0).trans (hmono 1).symm)
  · intro hnot c
    by_contra! hno
    refine hnot ⟨SimpleGraph.Coloring.mk c ?_⟩
    intro X Y hadj heq
    have hdir : ∀ {U V : {e : Finset (Fin N) // e.card = k}},
        ShiftDir U V → c U = c V → False := by
      intro U V hUV hcUV
      have hpUV : IsShiftPath ![U, V] := fun i hi ↦ by
        obtain rfl : i = 0 := by omega
        exact hUV
      obtain ⟨j, hj⟩ := hno (c U) ![U, V] hpUV
      fin_cases j
      · exact hj rfl
      · exact hj hcUV.symm
    exact hadj.elim (fun h ↦ hdir h heq) (fun h ↦ hdir h heq.symm)

/-- Exact identity between multicolor `2`-edge (`2`-vertex) ordered shift-path Ramsey numbers and
the shift-graph chromatic threshold: for `1 ≤ k`,
`shiftPathRamsey k (fun _ : Fin q ↦ 2) = shiftColorMax q k + 1`. -/
theorem shiftPathRamsey_const_two_eq_shiftColorMax_add_one {k q : ℕ} (hk : 1 ≤ k) :
    shiftPathRamsey k (fun _ : Fin q ↦ 2) = shiftColorMax q k + 1 := by
  apply le_antisymm
  · rw [shiftPathRamsey_le_iff hk, isShiftPathRamsey_const_two_iff_not_colorable,
      ← le_shiftColorMax_iff hk]
    omega
  · have hnot : ¬ (shiftGraph (shiftPathRamsey k (fun _ : Fin q ↦ 2)) k).Colorable q :=
      isShiftPathRamsey_const_two_iff_not_colorable.mp
        (isShiftPathRamsey_shiftPathRamsey hk (fun _ : Fin q ↦ 2))
    rw [← le_shiftColorMax_iff hk] at hnot
    omega

/-- Two-color specialization `shiftPathRamsey₂ k 2 2 = shiftColorMax 2 k + 1` for `1 ≤ k`. -/
theorem shiftPathRamsey₂_two_two_eq_shiftColorMax_add_one {k : ℕ} (hk : 1 ≤ k) :
    shiftPathRamsey₂ k 2 2 = shiftColorMax 2 k + 1 := by
  rw [← shiftPathRamsey_fin_two hk 2 2]
  have hfn : (Fin.cases 2 (fun _ : Fin 1 ↦ 2) : Fin 2 → ℕ) = fun _ ↦ 2 := by
    ext i; fin_cases i <;> rfl
  rw [hfn, shiftPathRamsey_const_two_eq_shiftColorMax_add_one hk]

/-- Odd-cycle upper bound on `2`-color length-`2` ordered shift-path Ramsey numbers:
`shiftPathRamsey₂ k 2 2 ≤ 2 * k + 1` for `1 ≤ k`. -/
theorem shiftPathRamsey₂_two_two_le {k : ℕ} (hk : 1 ≤ k) :
    shiftPathRamsey₂ k 2 2 ≤ 2 * k + 1 := by
  rw [shiftPathRamsey₂_le_iff hk, ← isShiftPathRamsey_fin_two_iff]
  have hfn : (Fin.cases 2 (fun _ : Fin 1 ↦ 2) : Fin 2 → ℕ) = fun _ ↦ 2 := by
    ext i; fin_cases i <;> rfl
  rw [hfn, isShiftPathRamsey_const_two_iff_not_colorable]
  exact not_colorable_two_shiftGraph hk le_rfl

/-- Exact evaluation `P_2(2, 2) = 5`, witnessing tightness of `shiftPathRamsey₂_two_two_le` at
arity `k = 2`. -/
theorem shiftPathRamsey₂_two_two_two : shiftPathRamsey₂ 2 2 2 = 5 := by
  rw [shiftPathRamsey₂_two_two_eq_shiftColorMax_add_one (by omega), shiftColorMax_two]
  norm_num

/-- Sharpness of `1 ≤ k` in `Finset.exists_isShiftPathRamsey₂`: at arity `k = 0`, no `N : ℕ`
satisfies `IsShiftPathRamsey₂ 0 N m n` whenever `2 ≤ m` and `2 ≤ n`. -/
theorem not_exists_isShiftPathRamsey₂_zero {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    ¬ ∃ N : ℕ, IsShiftPathRamsey₂ 0 N m n := by
  rintro ⟨N, hN⟩
  rcases isShiftPathRamsey₂_iff.mp hN (fun _ ↦ 0) with ⟨p, hp, _⟩ | ⟨q, hq, _⟩
  · exact not_shiftDir_zero _ _ (hp 0 (by omega))
  · exact not_shiftDir_zero _ _ (hq 0 (by omega))

end ShiftPathRamsey

end Finset
