module

public import PaperLib.Combinatorics.Grid.GridGraph
public import PaperLib.Combinatorics.RibbonGraph.RotationMap.Faces

import PaperLib.Combinatorics.Grid.AllOddCube
import PaperLib.Combinatorics.Grid.GridRotationGluing
import PaperLib.Combinatorics.Grid.ThreeWallShell
import PaperLib.Combinatorics.SurfaceEmbedding.BridgeGluing
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# All-Even and Inductive Coordinate-Extension Genus Bounds for Grid Graphs

This module proves the rotation-system embedding and combinatorial-genus upper bound for
$3$-dimensional grid graphs whose three parameters are all positive and even, together with the
inductive coordinate-extension upper bound for arbitrary $k$-dimensional grid graphs.

## Main declarations

- `Combinatorics.Grid.exists_rotation_gridGraph_all_even`,
  `Combinatorics.Grid.graphGenus_gridGraph_le_all_even`: rotation embedding with outer face
  degree `2 * α 0 + 2 * α 1 + 2 * α 2` and genus upper bound when all three side lengths are even.
- `Combinatorics.Grid.graphGenus_gridGraph_snoc_le`: inductive genus upper bound for appending a
  coordinate axis `Fin.snoc α n`.

## References

* Christian Millichap, Fabian Salinas, *Embedding Grid Graphs on Surfaces*, arXiv:2104.12270
  (2021) (source licensed under CC BY 4.0).
-/

public section

namespace Combinatorics.Grid

open SimpleGraph Equiv Equiv.Perm

/-! ### 1. Local Arithmetic and Facial-Walk Helpers -/

section Helpers

private lemma fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by revert i; decide

private lemma fin3_eq {α : Fin 3 → ℕ} {x y : ∀ i : Fin 3, Fin (α i + 1)}
    (h0 : (x 0).val = (y 0).val) (h1 : (x 1).val = (y 1).val) (h2 : (x 2).val = (y 2).val) :
    x = y :=
  funext fun j ↦ Fin.ext <| by rcases fin3_cases j with rfl | rfl | rfl <;> assumption

private lemma perm_zpow_neg_mul_one {α : Type*} (φ : Perm α) {d : α} (h4 : (φ ^ 4) d = d)
    (k : Fin 4) :
    (φ ^ (-(k.val : ℤ))) (φ d) = (φ ^ (1 - k).val) d := by
  have h4z : (φ ^ (4 : ℤ)) d = d := by simpa [zpow_natCast] using h4
  have hshift : ∀ r : ℤ, (φ ^ r) d = (φ ^ (r + 4)) d := fun r ↦ by
    rw [zpow_add, Perm.mul_apply, h4z]
  have hstep : ∀ n : ℤ, (φ ^ n) (φ d) = (φ ^ (n + 1)) d := fun n ↦ by
    rw [zpow_add, zpow_one, Perm.mul_apply]
  fin_cases k
  · simp
  · change (φ ^ (-1 : ℤ)) (φ d) = (φ ^ 0) d
    rw [hstep (-1), show (-1 + 1 : ℤ) = 0 by decide, zpow_zero, pow_zero]
  · change (φ ^ (-2 : ℤ)) (φ d) = (φ ^ 3) d
    rw [hstep (-2), show (-2 + 1 : ℤ) = -1 by decide, hshift (-1),
      show (-1 + 4 : ℤ) = (3 : ℕ) by decide, zpow_natCast]
  · change (φ ^ (-3 : ℤ)) (φ d) = (φ ^ 2) d
    rw [hstep (-3), show (-3 + 1 : ℤ) = -2 by decide, hshift (-2),
      show (-2 + 4 : ℤ) = (2 : ℕ) by decide, zpow_natCast]

private lemma fin4_oneSub_ite0 (k : Fin 4) (a b : ℕ) :
    (if 1 - k = 0 ∨ 1 - k = 3 then a else b) = (if k = 0 ∨ k = 3 then b else a) := by
  have h : (1 - k = 0 ∨ 1 - k = 3) ↔ ¬ (k = 0 ∨ k = 3) := by revert k; decide
  by_cases h1 : 1 - k = 0 ∨ 1 - k = 3
  · simp only [h1, h.mp h1, ↓reduceIte]
  · simp only [h1, of_not_not (mt h.mpr h1), ↓reduceIte]

private lemma fin4_oneSub_ite1 (k : Fin 4) (a b : ℕ) :
    (if 1 - k = 0 ∨ 1 - k = 1 then a else b) = (if k = 0 ∨ k = 1 then a else b) := by
  have h : (1 - k = 0 ∨ 1 - k = 1) ↔ (k = 0 ∨ k = 1) := by revert k; decide
  by_cases h1 : 1 - k = 0 ∨ 1 - k = 1
  · simp only [h1, h.mp h1, ↓reduceIte]
  · simp only [h1, mt h.mpr h1, ↓reduceIte]

private lemma fin4_parities_a (a b : ℕ) :
    ∃ k : Fin 4,
      (if k = 0 ∨ k = 3 then (1 : ℕ) else 0) = a % 2 ∧
      (if k = 0 ∨ k = 1 then (0 : ℕ) else 1) = b % 2 := by
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
    rcases Nat.mod_two_eq_zero_or_one b with hb | hb
  · exact ⟨1, by simp [ha], by simp [hb]⟩
  · exact ⟨2, by simp [ha], by simp [hb]⟩
  · exact ⟨0, by simp [ha], by simp [hb]⟩
  · exact ⟨3, by simp [ha], by simp [hb]⟩

private lemma fin4_parities_b (a b : ℕ) :
    ∃ k : Fin 4,
      (if k = 0 ∨ k = 1 then (0 : ℕ) else 1) = a % 2 ∧
      (if k = 0 ∨ k = 3 then (1 : ℕ) else 0) = b % 2 :=
  let ⟨k, hk1, hk0⟩ := fin4_parities_a b a; ⟨k, hk0, hk1⟩

private lemma fin4_inj_a {p₁ p₂ q₁ q₂ : ℕ} {k₁ k₂ : Fin 4}
    (h0 : 2 * p₁ + (if k₁ = 0 ∨ k₁ = 3 then 1 else 0) =
      2 * p₂ + (if k₂ = 0 ∨ k₂ = 3 then 1 else 0))
    (h1 : 2 * q₁ + (if k₁ = 0 ∨ k₁ = 1 then 0 else 1) =
      2 * q₂ + (if k₂ = 0 ∨ k₂ = 1 then 0 else 1)) :
    p₁ = p₂ ∧ q₁ = q₂ ∧ k₁ = k₂ := by
  have hp : p₁ = p₂ := by split_ifs at h0 <;> omega
  have hq : q₁ = q₂ := by split_ifs at h1 <;> omega
  subst hp; subst hq
  refine ⟨rfl, rfl, ?_⟩
  fin_cases k₁ <;> fin_cases k₂ <;> first | rfl | simp at h0 h1

private lemma fin4_inj_b {p₁ p₂ q₁ q₂ : ℕ} {k₁ k₂ : Fin 4}
    (h0 : 2 * p₁ + (if k₁ = 0 ∨ k₁ = 1 then 0 else 1) =
      2 * p₂ + (if k₂ = 0 ∨ k₂ = 1 then 0 else 1))
    (h1 : 2 * q₁ + (if k₁ = 0 ∨ k₁ = 3 then 1 else 0) =
      2 * q₂ + (if k₂ = 0 ∨ k₂ = 3 then 1 else 0)) :
    p₁ = p₂ ∧ q₁ = q₂ ∧ k₁ = k₂ :=
  let h := fin4_inj_a h1 h0; ⟨h.2.1, h.1, h.2.2⟩

end Helpers

/-! ### 2. Case 3: All Three Parameters Even -/

section AllEven

private def allEvenToFun (α : Fin 3 → ℕ) (hpos : ∀ i : Fin 3, 1 ≤ α i) :
    (∀ i : Fin 3, Fin (![α 0 - 1, α 1 - 1, α 2 - 1] i + 1)) ⊕
        {v : ∀ i : Fin 3, Fin (![α 0, α 1, α 2] i + 1) //
          (v 0).val = α 0 ∨ (v 1).val = α 1 ∨ (v 2).val = α 2} →
      ∀ i : Fin 3, Fin (α i + 1)
  | .inl x => fun
    | 0 => ⟨(x 0).val, by
        have hlt := (x 0).isLt; have := hpos 0
        change (x 0).val < (α 0 - 1) + 1 at hlt; omega⟩
    | 1 => ⟨(x 1).val, by
        have hlt := (x 1).isLt; have := hpos 1
        change (x 1).val < (α 1 - 1) + 1 at hlt; omega⟩
    | 2 => ⟨(x 2).val, by
        have hlt := (x 2).isLt; have := hpos 2
        change (x 2).val < (α 2 - 1) + 1 at hlt; omega⟩
  | .inr y => fun | 0 => y.val 0 | 1 => y.val 1 | 2 => y.val 2

private def allEvenInvFun (α : Fin 3 → ℕ) (_hpos : ∀ i : Fin 3, 1 ≤ α i)
    (z : ∀ i : Fin 3, Fin (α i + 1)) :
    (∀ i : Fin 3, Fin (![α 0 - 1, α 1 - 1, α 2 - 1] i + 1)) ⊕
      {v : ∀ i : Fin 3, Fin (![α 0, α 1, α 2] i + 1) //
        (v 0).val = α 0 ∨ (v 1).val = α 1 ∨ (v 2).val = α 2} :=
  if hz : (z 0).val < α 0 ∧ (z 1).val < α 1 ∧ (z 2).val < α 2 then
    .inl fun
      | 0 => ⟨(z 0).val, by dsimp; omega⟩
      | 1 => ⟨(z 1).val, by dsimp; omega⟩
      | 2 => ⟨(z 2).val, by dsimp; omega⟩
  else
    .inr ⟨fun | 0 => z 0 | 1 => z 1 | 2 => z 2, by
      have := (z 0).isLt; have := (z 1).isLt; have := (z 2).isLt; dsimp; omega⟩

private structure AllEvenMaps (α : Fin 3 → ℕ) where
  uFn : (Fin (α 1 / 2) × Fin (α 2 / 2)) ⊕ (Fin (α 0 / 2) × Fin (α 2 / 2)) ⊕
      (Fin (α 0 / 2) × Fin (α 1 / 2)) →
    Fin 4 → (∀ i : Fin 3, Fin (![α 0 - 1, α 1 - 1, α 2 - 1] i + 1))
  vFn : (Fin (α 1 / 2) × Fin (α 2 / 2)) ⊕ (Fin (α 0 / 2) × Fin (α 2 / 2)) ⊕
      (Fin (α 0 / 2) × Fin (α 1 / 2)) →
    Fin 4 → {v : ∀ i : Fin 3, Fin (![α 0, α 1, α 2] i + 1) //
      (v 0).val = α 0 ∨ (v 1).val = α 1 ∨ (v 2).val = α 2}
  hu0 : ∀ q r k, (uFn (.inl (q, r)) k 0).val = α 0 - 1 ∧
    (uFn (.inl (q, r)) k 1).val = 2 * q.val + (if k = 0 ∨ k = 3 then 1 else 0) ∧
    (uFn (.inl (q, r)) k 2).val = 2 * r.val + (if k = 0 ∨ k = 1 then 0 else 1)
  hu1 : ∀ p r k, (uFn (.inr (.inl (p, r))) k 0).val =
      2 * p.val + (if k = 0 ∨ k = 1 then 0 else 1) ∧
    (uFn (.inr (.inl (p, r))) k 1).val = α 1 - 1 ∧
    (uFn (.inr (.inl (p, r))) k 2).val = 2 * r.val + (if k = 0 ∨ k = 3 then 1 else 0)
  hu2 : ∀ p q k, (uFn (.inr (.inr (p, q))) k 0).val =
      2 * p.val + (if k = 0 ∨ k = 3 then 1 else 0) ∧
    (uFn (.inr (.inr (p, q))) k 1).val = 2 * q.val + (if k = 0 ∨ k = 1 then 0 else 1) ∧
    (uFn (.inr (.inr (p, q))) k 2).val = α 2 - 1
  hv0 : ∀ q r k, ((vFn (.inl (q, r)) k).val 0).val = α 0 ∧
    ((vFn (.inl (q, r)) k).val 1).val = 2 * q.val + (if k = 0 ∨ k = 3 then 1 else 0) ∧
    ((vFn (.inl (q, r)) k).val 2).val = 2 * r.val + (if k = 0 ∨ k = 1 then 0 else 1)
  hv1 : ∀ p r k, ((vFn (.inr (.inl (p, r))) k).val 0).val =
      2 * p.val + (if k = 0 ∨ k = 1 then 0 else 1) ∧
    ((vFn (.inr (.inl (p, r))) k).val 1).val = α 1 ∧
    ((vFn (.inr (.inl (p, r))) k).val 2).val = 2 * r.val + (if k = 0 ∨ k = 3 then 1 else 0)
  hv2 : ∀ p q k, ((vFn (.inr (.inr (p, q))) k).val 0).val =
      2 * p.val + (if k = 0 ∨ k = 3 then 1 else 0) ∧
    ((vFn (.inr (.inr (p, q))) k).val 1).val = 2 * q.val + (if k = 0 ∨ k = 1 then 0 else 1) ∧
    ((vFn (.inr (.inr (p, q))) k).val 2).val = α 2

private lemma allEvenIso_inl_inr (α : Fin 3 → ℕ) (hpos : ∀ i : Fin 3, 1 ≤ α i)
    (heven : ∀ i : Fin 3, α i % 2 = 0) (M : AllEvenMaps α)
    (x : ∀ i : Fin 3, Fin (![α 0 - 1, α 1 - 1, α 2 - 1] i + 1))
    (y : {v : ∀ i : Fin 3, Fin (![α 0, α 1, α 2] i + 1) //
      (v 0).val = α 0 ∨ (v 1).val = α 1 ∨ (v 2).val = α 2}) :
    (gridGraph α).Adj (allEvenToFun α hpos (.inl x)) (allEvenToFun α hpos (.inr y)) ↔
      ∃ t k, M.uFn t k = x ∧ M.vFn t k = y := by
  rw [gridGraph_adj]; constructor
  · rintro ⟨i, hi, heq⟩
    rw [SimpleGraph.pathGraph_adj] at hi
    have hx0 := (x 0).isLt; have hx1 := (x 1).isLt; have hx2 := (x 2).isLt
    change (x 0).val < (α 0 - 1) + 1 at hx0
    change (x 1).val < (α 1 - 1) + 1 at hx1
    change (x 2).val < (α 2 - 1) + 1 at hx2
    have h0pos := hpos 0; have h1pos := hpos 1; have h2pos := hpos 2
    have h0e := heven 0; have h1e := heven 1; have h2e := heven 2
    fin_cases i
    · have h1' := congrArg Fin.val (heq 1 (by decide))
      have h2' := congrArg Fin.val (heq 2 (by decide))
      dsimp [allEvenToFun] at hi h1' h2'
      have hy0eq : (y.val 0).val = α 0 := by rcases y.prop with h | h | h <;> omega
      have hx0eq : (x 0).val = α 0 - 1 := by omega
      obtain ⟨k, _, _⟩ := fin4_parities_a (x 1).val (x 2).val
      let q : Fin (α 1 / 2) := ⟨(x 1).val / 2, by omega⟩
      let r : Fin (α 2 / 2) := ⟨(x 2).val / 2, by omega⟩
      have hqv : q.val = (x 1).val / 2 := rfl; have hrv : r.val = (x 2).val / 2 := rfl
      refine ⟨.inl (q, r), k, fin3_eq ?_ ?_ ?_, Subtype.ext (fin3_eq ?_ ?_ ?_)⟩
      · exact (M.hu0 q r k).1.trans hx0eq.symm
      · rw [(M.hu0 q r k).2.1, hqv]; omega
      · rw [(M.hu0 q r k).2.2, hrv]; omega
      · exact (M.hv0 q r k).1.trans hy0eq.symm
      · rw [(M.hv0 q r k).2.1, hqv]; omega
      · rw [(M.hv0 q r k).2.2, hrv]; omega
    · have h0' := congrArg Fin.val (heq 0 (by decide))
      have h2' := congrArg Fin.val (heq 2 (by decide))
      dsimp [allEvenToFun] at hi h0' h2'
      have hy1eq : (y.val 1).val = α 1 := by rcases y.prop with h | h | h <;> omega
      have hx1eq : (x 1).val = α 1 - 1 := by omega
      obtain ⟨k, _, _⟩ := fin4_parities_b (x 0).val (x 2).val
      let p : Fin (α 0 / 2) := ⟨(x 0).val / 2, by omega⟩
      let r : Fin (α 2 / 2) := ⟨(x 2).val / 2, by omega⟩
      have hpv : p.val = (x 0).val / 2 := rfl; have hrv : r.val = (x 2).val / 2 := rfl
      refine ⟨.inr (.inl (p, r)), k, fin3_eq ?_ ?_ ?_, Subtype.ext (fin3_eq ?_ ?_ ?_)⟩
      · rw [(M.hu1 p r k).1, hpv]; omega
      · exact (M.hu1 p r k).2.1.trans hx1eq.symm
      · rw [(M.hu1 p r k).2.2, hrv]; omega
      · rw [(M.hv1 p r k).1, hpv]; omega
      · exact (M.hv1 p r k).2.1.trans hy1eq.symm
      · rw [(M.hv1 p r k).2.2, hrv]; omega
    · have h0' := congrArg Fin.val (heq 0 (by decide))
      have h1' := congrArg Fin.val (heq 1 (by decide))
      dsimp [allEvenToFun] at hi h0' h1'
      have hy2eq : (y.val 2).val = α 2 := by rcases y.prop with h | h | h <;> omega
      have hx2eq : (x 2).val = α 2 - 1 := by omega
      obtain ⟨k, _, _⟩ := fin4_parities_a (x 0).val (x 1).val
      let p : Fin (α 0 / 2) := ⟨(x 0).val / 2, by omega⟩
      let q : Fin (α 1 / 2) := ⟨(x 1).val / 2, by omega⟩
      have hpv : p.val = (x 0).val / 2 := rfl; have hqv : q.val = (x 1).val / 2 := rfl
      refine ⟨.inr (.inr (p, q)), k, fin3_eq ?_ ?_ ?_, Subtype.ext (fin3_eq ?_ ?_ ?_)⟩
      · rw [(M.hu2 p q k).1, hpv]; omega
      · rw [(M.hu2 p q k).2.1, hqv]; omega
      · exact (M.hu2 p q k).2.2.trans hx2eq.symm
      · rw [(M.hv2 p q k).1, hpv]; omega
      · rw [(M.hv2 p q k).2.1, hqv]; omega
      · exact (M.hv2 p q k).2.2.trans hy2eq.symm
  · rintro ⟨(⟨q, r⟩ | ⟨p, r⟩ | ⟨p, q⟩), k, hxt, hyt⟩
    · refine ⟨0, ?_, fun j hj ↦ Fin.ext ?_⟩
      · rw [SimpleGraph.pathGraph_adj]
        have hx0 : (x 0).val = α 0 - 1 := by rw [← hxt]; exact (M.hu0 q r k).1
        have hy0 : (y.val 0).val = α 0 := by rw [← hyt]; exact (M.hv0 q r k).1
        dsimp [allEvenToFun]; have := hpos 0; omega
      · fin_cases j
        · exact (hj rfl).elim
        · have h1x := congrArg (fun z ↦ (z 1).val) hxt
          have h1y := congrArg (fun z ↦ (z.val 1).val) hyt
          dsimp [allEvenToFun]; rw [← h1x, ← h1y, (M.hu0 q r k).2.1, (M.hv0 q r k).2.1]
        · have h2x := congrArg (fun z ↦ (z 2).val) hxt
          have h2y := congrArg (fun z ↦ (z.val 2).val) hyt
          dsimp [allEvenToFun]; rw [← h2x, ← h2y, (M.hu0 q r k).2.2, (M.hv0 q r k).2.2]
    · refine ⟨1, ?_, fun j hj ↦ Fin.ext ?_⟩
      · rw [SimpleGraph.pathGraph_adj]
        have hx1 : (x 1).val = α 1 - 1 := by rw [← hxt]; exact (M.hu1 p r k).2.1
        have hy1 : (y.val 1).val = α 1 := by rw [← hyt]; exact (M.hv1 p r k).2.1
        dsimp [allEvenToFun]; have := hpos 1; omega
      · fin_cases j
        · have h0x := congrArg (fun z ↦ (z 0).val) hxt
          have h0y := congrArg (fun z ↦ (z.val 0).val) hyt
          dsimp [allEvenToFun]; rw [← h0x, ← h0y, (M.hu1 p r k).1, (M.hv1 p r k).1]
        · exact (hj rfl).elim
        · have h2x := congrArg (fun z ↦ (z 2).val) hxt
          have h2y := congrArg (fun z ↦ (z.val 2).val) hyt
          dsimp [allEvenToFun]; rw [← h2x, ← h2y, (M.hu1 p r k).2.2, (M.hv1 p r k).2.2]
    · refine ⟨2, ?_, fun j hj ↦ Fin.ext ?_⟩
      · rw [SimpleGraph.pathGraph_adj]
        have hx2 : (x 2).val = α 2 - 1 := by rw [← hxt]; exact (M.hu2 p q k).2.2
        have hy2 : (y.val 2).val = α 2 := by rw [← hyt]; exact (M.hv2 p q k).2.2
        dsimp [allEvenToFun]; have := hpos 2; omega
      · fin_cases j
        · have h0x := congrArg (fun z ↦ (z 0).val) hxt
          have h0y := congrArg (fun z ↦ (z.val 0).val) hyt
          dsimp [allEvenToFun]; rw [← h0x, ← h0y, (M.hu2 p q k).1, (M.hv2 p q k).1]
        · have h1x := congrArg (fun z ↦ (z 1).val) hxt
          have h1y := congrArg (fun z ↦ (z.val 1).val) hyt
          dsimp [allEvenToFun]; rw [← h1x, ← h1y, (M.hu2 p q k).2.1, (M.hv2 p q k).2.1]
        · exact (hj rfl).elim

private def allEvenIso (α : Fin 3 → ℕ) (hpos : ∀ i : Fin 3, 1 ≤ α i)
    (heven : ∀ i : Fin 3, α i % 2 = 0) (M : AllEvenMaps α) :
    faceGluedGraph (gridGraph ![α 0 - 1, α 1 - 1, α 2 - 1])
      (threeWallShellGraph (α 0) (α 1) (α 2)) M.uFn M.vFn ≃g gridGraph α where
  toFun := allEvenToFun α hpos
  invFun := allEvenInvFun α hpos
  left_inv := fun s ↦ by
    rcases s with x | y
    · have h0l : (x 0).val < α 0 := by
        have h := (x 0).isLt; have := hpos 0; change (x 0).val < (α 0 - 1) + 1 at h; omega
      have h1l : (x 1).val < α 1 := by
        have h := (x 1).isLt; have := hpos 1; change (x 1).val < (α 1 - 1) + 1 at h; omega
      have h2l : (x 2).val < α 2 := by
        have h := (x 2).isLt; have := hpos 2; change (x 2).val < (α 2 - 1) + 1 at h; omega
      dsimp only [allEvenToFun, allEvenInvFun]
      split_ifs with hbad
      · exact congrArg Sum.inl (fin3_eq rfl rfl rfl)
      · exact absurd ⟨h0l, h1l, h2l⟩ hbad
    · dsimp only [allEvenToFun, allEvenInvFun]
      split_ifs with hlt
      · rcases y.prop with h0e | h1e | h2e <;> omega
      · exact congrArg Sum.inr (Subtype.ext (fin3_eq rfl rfl rfl))
  right_inv := fun z ↦ by
    dsimp only [allEvenInvFun]
    split_ifs <;> exact fin3_eq rfl rfl rfl
  map_rel_iff' := fun {s₁ s₂} ↦ by
    rcases s₁ with x₁ | y₁ <;> rcases s₂ with x₂ | y₂
    · rw [faceGluedGraph_adj_inl_inl, gridGraph_adj, gridGraph_adj]
      constructor <;>
        · rintro ⟨i, hi, heq⟩
          refine ⟨i, ?_, fun j hj ↦ Fin.ext ?_⟩
          · fin_cases i <;>
              · rw [SimpleGraph.pathGraph_adj] at hi ⊢; simpa [allEvenToFun] using hi
          · have := congrArg Fin.val (heq j hj)
            fin_cases j <;> simpa [allEvenToFun] using this
    · rw [faceGluedGraph_adj_inl_inr]
      exact allEvenIso_inl_inr α hpos heven M x₁ y₂
    · rw [faceGluedGraph_adj_inr_inl, SimpleGraph.adj_comm (gridGraph α)]
      exact allEvenIso_inl_inr α hpos heven M x₂ y₁
    · rw [faceGluedGraph_adj_inr_inr, threeWallShellGraph_adj, gridGraph_adj, gridGraph_adj]
      constructor <;>
        · rintro ⟨i, hi, heq⟩
          refine ⟨i, ?_, fun j hj ↦ Fin.ext ?_⟩
          · fin_cases i <;>
              · rw [SimpleGraph.pathGraph_adj] at hi ⊢; simpa [allEvenToFun] using hi
          · have := congrArg Fin.val (heq j hj)
            fin_cases j <;> simpa [allEvenToFun] using this

/-- Explicit rotation system on `gridGraph α` when all three side lengths are positive and even,
with rotation genus `(gridGraph ![α 0 - 1, α 1 - 1, α 2 - 1]).graphGenus + (α 0 * α 1 + α 0 * α 2
+ α 1 * α 2) / 4 - 1`, one outer face of degree `2 * α 0 + 2 * α 1 + 2 * α 2`, and all other
faces of degree `4`. -/
theorem exists_rotation_gridGraph_all_even (α : Fin 3 → ℕ)
    (heven : ∀ i : Fin 3, α i % 2 = 0) (hpos : ∀ i : Fin 3, 1 ≤ α i) :
    ∃ ρ : Equiv.Perm (gridGraph α).Dart,
      SimpleGraph.IsGraphRotation (gridGraph α) ρ ∧
      SimpleGraph.rotationGenus (gridGraph α) ρ =
        (gridGraph ![α 0 - 1, α 1 - 1, α 2 - 1]).graphGenus +
          (α 0 * α 1 + α 0 * α 2 + α 1 * α 2) / 4 - 1 ∧
      ∃ f₀ : SimpleGraph.RotationFace (gridGraph α) ρ,
        SimpleGraph.rotationFaceDegree (gridGraph α) ρ f₀ = 2 * α 0 + 2 * α 1 + 2 * α 2 ∧
        ∀ f ≠ f₀, SimpleGraph.rotationFaceDegree (gridGraph α) ρ f = 4 := by
  have h2ge : ∀ i : Fin 3, 2 ≤ α i := fun i ↦ by have := heven i; have := hpos i; omega
  let β : Fin 3 → ℕ := ![α 0 - 1, α 1 - 1, α 2 - 1]
  have hodd : ∀ i : Fin 3, β i % 2 = 1 := fun i ↦ by
    fin_cases i <;> dsimp [β] <;> [have := heven 0; have := heven 1; have := heven 2] <;>
      [have := hpos 0; have := hpos 1; have := hpos 2] <;> omega
  let G₁ := gridGraph β; let ρ₁ := allOddCubeRotation β hodd
  let G₂ := threeWallShellGraph (α 0) (α 1) (α 2)
  let ρ₂ := threeWallShellRotation (α 0) (α 1) (α 2)
  let φ₁ := rotationFacePerm G₁ ρ₁; let φ₂ := rotationFacePerm G₂ ρ₂
  let ι := (Fin (α 1 / 2) × Fin (α 2 / 2)) ⊕ (Fin (α 0 / 2) × Fin (α 2 / 2)) ⊕
    (Fin (α 0 / 2) × Fin (α 1 / 2))
  have hneι : Nonempty ι :=
    ⟨.inl (⟨0, by have := h2ge 1; omega⟩, ⟨0, by have := h2ge 2; omega⟩)⟩
  let a : ι → G₁.Dart
    | .inl (q, r) => allOddWall0Dart β hodd
        ⟨q.val, by have := q.isLt; have := heven 1; have := hpos 1; dsimp [β]; omega⟩
        ⟨r.val, by have := r.isLt; have := heven 2; have := hpos 2; dsimp [β]; omega⟩
    | .inr (.inl (p, r)) => allOddWall1Dart β hodd
        ⟨p.val, by have := p.isLt; have := heven 0; have := hpos 0; dsimp [β]; omega⟩
        ⟨r.val, by have := r.isLt; have := heven 2; have := hpos 2; dsimp [β]; omega⟩
    | .inr (.inr (p, q)) => allOddWall2Dart β hodd
        ⟨p.val, by have := p.isLt; have := heven 0; have := hpos 0; dsimp [β]; omega⟩
        ⟨q.val, by have := q.isLt; have := heven 1; have := hpos 1; dsimp [β]; omega⟩
  let b0 (q : Fin (α 1 / 2)) (r : Fin (α 2 / 2)) : G₂.Dart :=
    threeWallShellWall0Dart (α 0) (α 1) (α 2)
      ⟨2 * q.val, by have := q.isLt; omega⟩ ⟨2 * r.val, by have := r.isLt; omega⟩
  let b1 (p : Fin (α 0 / 2)) (r : Fin (α 2 / 2)) : G₂.Dart :=
    threeWallShellWall1Dart (α 0) (α 1) (α 2)
      ⟨2 * p.val, by have := p.isLt; omega⟩ ⟨2 * r.val, by have := r.isLt; omega⟩
  let b2 (p : Fin (α 0 / 2)) (q : Fin (α 1 / 2)) : G₂.Dart :=
    threeWallShellWall2Dart (α 0) (α 1) (α 2)
      ⟨2 * p.val, by have := p.isLt; omega⟩ ⟨2 * q.val, by have := q.isLt; omega⟩
  let b : ι → G₂.Dart
    | .inl (q, r) => φ₂ (b0 q r) | .inr (.inl (p, r)) => φ₂ (b1 p r)
    | .inr (.inr (p, q)) => φ₂ (b2 p q)
  have hu0 : ∀ q r (k : Fin 4),
      (((φ₁ ^ k.val) (a (.inl (q, r)))).fst 0).val = α 0 - 1 ∧
      (((φ₁ ^ k.val) (a (.inl (q, r)))).fst 1).val =
        2 * q.val + (if k = 0 ∨ k = 3 then 1 else 0) ∧
      (((φ₁ ^ k.val) (a (.inl (q, r)))).fst 2).val =
        2 * r.val + (if k = 0 ∨ k = 1 then 0 else 1) := fun q r k ↦ by
    obtain ⟨hw0, hw1, hw2⟩ := rotationFacePerm_pow_allOddWall0Dart_fst β hodd _ _ k
    change _ = _ at hw0 hw1 hw2
    refine ⟨hw0, ?_, ?_⟩ <;> [rw [hw1]; rw [hw2]] <;> dsimp only <;> split_ifs <;> omega
  have hu1 : ∀ p r (k : Fin 4),
      (((φ₁ ^ k.val) (a (.inr (.inl (p, r))))).fst 0).val =
        2 * p.val + (if k = 0 ∨ k = 1 then 0 else 1) ∧
      (((φ₁ ^ k.val) (a (.inr (.inl (p, r))))).fst 1).val = α 1 - 1 ∧
      (((φ₁ ^ k.val) (a (.inr (.inl (p, r))))).fst 2).val =
        2 * r.val + (if k = 0 ∨ k = 3 then 1 else 0) := fun p r k ↦ by
    obtain ⟨hw0, hw1, hw2⟩ := rotationFacePerm_pow_allOddWall1Dart_fst β hodd _ _ k
    change _ = _ at hw0 hw1 hw2
    refine ⟨?_, hw1, ?_⟩ <;> [rw [hw0]; rw [hw2]] <;> dsimp only <;> split_ifs <;> omega
  have hu2 : ∀ p q (k : Fin 4),
      (((φ₁ ^ k.val) (a (.inr (.inr (p, q))))).fst 0).val =
        2 * p.val + (if k = 0 ∨ k = 3 then 1 else 0) ∧
      (((φ₁ ^ k.val) (a (.inr (.inr (p, q))))).fst 1).val =
        2 * q.val + (if k = 0 ∨ k = 1 then 0 else 1) ∧
      (((φ₁ ^ k.val) (a (.inr (.inr (p, q))))).fst 2).val = α 2 - 1 := fun p q k ↦ by
    obtain ⟨hw0, hw1, hw2⟩ := rotationFacePerm_pow_allOddWall2Dart_fst β hodd _ _ k
    change _ = _ at hw0 hw1 hw2
    refine ⟨?_, ?_, hw2⟩ <;> [rw [hw0]; rw [hw1]] <;> dsimp only <;> split_ifs <;> omega
  have hv0 : ∀ q r (k : Fin 4),
      (((φ₂ ^ (-(k.val : ℤ))) (b (.inl (q, r)))).fst.val 0).val = α 0 ∧
      (((φ₂ ^ (-(k.val : ℤ))) (b (.inl (q, r)))).fst.val 1).val =
        2 * q.val + (if k = 0 ∨ k = 3 then 1 else 0) ∧
      (((φ₂ ^ (-(k.val : ℤ))) (b (.inl (q, r)))).fst.val 2).val =
        2 * r.val + (if k = 0 ∨ k = 1 then 0 else 1) := fun q r k ↦ by
    let q' : Fin (α 1) := ⟨2 * q.val, by have := q.isLt; omega⟩
    let r' : Fin (α 2) := ⟨2 * r.val, by have := r.isLt; omega⟩
    have h4 := rotationFacePerm_four_threeWallShellWall0Dart (α 0) (α 1) (α 2) q' r'
    change (((φ₂ ^ (-(k.val : ℤ)))
      (φ₂ (threeWallShellWall0Dart (α 0) (α 1) (α 2) q' r'))).fst.val 0).val = _ ∧ _
    rw [perm_zpow_neg_mul_one φ₂ h4 k]
    obtain ⟨hp0, hp1, hp2⟩ :=
      rotationFacePerm_pow_threeWallShellWall0Dart_fst (α 0) (α 1) (α 2) q' r' (1 - k)
    change _ = _ at hp0 hp1 hp2
    rw [hp0, hp1, hp2, fin4_oneSub_ite0, fin4_oneSub_ite1]; dsimp only [q', r']
    split_ifs <;> omega
  have hv1 : ∀ p r (k : Fin 4),
      (((φ₂ ^ (-(k.val : ℤ))) (b (.inr (.inl (p, r))))).fst.val 0).val =
        2 * p.val + (if k = 0 ∨ k = 1 then 0 else 1) ∧
      (((φ₂ ^ (-(k.val : ℤ))) (b (.inr (.inl (p, r))))).fst.val 1).val = α 1 ∧
      (((φ₂ ^ (-(k.val : ℤ))) (b (.inr (.inl (p, r))))).fst.val 2).val =
        2 * r.val + (if k = 0 ∨ k = 3 then 1 else 0) := fun p r k ↦ by
    let p' : Fin (α 0) := ⟨2 * p.val, by have := p.isLt; omega⟩
    let r' : Fin (α 2) := ⟨2 * r.val, by have := r.isLt; omega⟩
    have h4 := rotationFacePerm_four_threeWallShellWall1Dart (α 0) (α 1) (α 2) p' r'
    change (((φ₂ ^ (-(k.val : ℤ)))
      (φ₂ (threeWallShellWall1Dart (α 0) (α 1) (α 2) p' r'))).fst.val 0).val = _ ∧ _
    rw [perm_zpow_neg_mul_one φ₂ h4 k]
    obtain ⟨hp0, hp1, hp2⟩ :=
      rotationFacePerm_pow_threeWallShellWall1Dart_fst (α 0) (α 1) (α 2) p' r' (1 - k)
    change _ = _ at hp0 hp1 hp2
    rw [hp0, hp1, hp2, fin4_oneSub_ite0, fin4_oneSub_ite1]; dsimp only [p', r']
    split_ifs <;> omega
  have hv2 : ∀ p q (k : Fin 4),
      (((φ₂ ^ (-(k.val : ℤ))) (b (.inr (.inr (p, q))))).fst.val 0).val =
        2 * p.val + (if k = 0 ∨ k = 3 then 1 else 0) ∧
      (((φ₂ ^ (-(k.val : ℤ))) (b (.inr (.inr (p, q))))).fst.val 1).val =
        2 * q.val + (if k = 0 ∨ k = 1 then 0 else 1) ∧
      (((φ₂ ^ (-(k.val : ℤ))) (b (.inr (.inr (p, q))))).fst.val 2).val = α 2 := fun p q k ↦ by
    let p' : Fin (α 0) := ⟨2 * p.val, by have := p.isLt; omega⟩
    let q' : Fin (α 1) := ⟨2 * q.val, by have := q.isLt; omega⟩
    have h4 := rotationFacePerm_four_threeWallShellWall2Dart (α 0) (α 1) (α 2) p' q'
    change (((φ₂ ^ (-(k.val : ℤ)))
      (φ₂ (threeWallShellWall2Dart (α 0) (α 1) (α 2) p' q'))).fst.val 0).val = _ ∧ _
    rw [perm_zpow_neg_mul_one φ₂ h4 k]
    obtain ⟨hp0, hp1, hp2⟩ :=
      rotationFacePerm_pow_threeWallShellWall2Dart_fst (α 0) (α 1) (α 2) p' q' (1 - k)
    change _ = _ at hp0 hp1 hp2
    rw [hp0, hp1, hp2, fin4_oneSub_ite0, fin4_oneSub_ite1]; dsimp only [p', q']
    split_ifs <;> omega
  have ha_inj : Function.Injective (fun t ↦ rotationFaceOf G₁ ρ₁ (a t)) := by
    rintro (⟨q₁, r₁⟩ | ⟨p₁, r₁⟩ | ⟨p₁, q₁⟩) (⟨q₂, r₂⟩ | ⟨p₂, r₂⟩ | ⟨p₂, q₂⟩) ht
    · have hp := Prod.mk.inj (rotationFaceOf_allOddWall0Dart_inj β hodd ht)
      have h1 := congrArg Fin.val hp.1
      have h2 := congrArg Fin.val hp.2
      dsimp only at h1 h2
      exact congrArg Sum.inl (Prod.ext (Fin.ext h1) (Fin.ext h2))
    · exact absurd ht (rotationFaceOf_allOddWall0Dart_ne_wall1 β hodd _ _ _ _)
    · exact absurd ht (rotationFaceOf_allOddWall0Dart_ne_wall2 β hodd _ _ _ _)
    · exact absurd ht.symm (rotationFaceOf_allOddWall0Dart_ne_wall1 β hodd _ _ _ _)
    · have hp := Prod.mk.inj (rotationFaceOf_allOddWall1Dart_inj β hodd ht)
      have h0 := congrArg Fin.val hp.1
      have h2 := congrArg Fin.val hp.2
      dsimp only at h0 h2
      exact congrArg (fun x ↦ Sum.inr (Sum.inl x)) (Prod.ext (Fin.ext h0) (Fin.ext h2))
    · exact absurd ht (rotationFaceOf_allOddWall1Dart_ne_wall2 β hodd _ _ _ _)
    · exact absurd ht.symm (rotationFaceOf_allOddWall0Dart_ne_wall2 β hodd _ _ _ _)
    · exact absurd ht.symm (rotationFaceOf_allOddWall1Dart_ne_wall2 β hodd _ _ _ _)
    · have hp := Prod.mk.inj (rotationFaceOf_allOddWall2Dart_inj β hodd ht)
      have h0 := congrArg Fin.val hp.1
      have h1 := congrArg Fin.val hp.2
      dsimp only at h0 h1
      exact congrArg (fun x ↦ Sum.inr (Sum.inr x)) (Prod.ext (Fin.ext h0) (Fin.ext h1))
  have hb_inj : Function.Injective (fun t ↦ rotationFaceOf G₂ ρ₂ (b t)) := by
    rintro (⟨q₁, r₁⟩ | ⟨p₁, r₁⟩ | ⟨p₁, q₁⟩) (⟨q₂, r₂⟩ | ⟨p₂, r₂⟩ | ⟨p₂, q₂⟩) ht <;>
      dsimp only [b, b0, b1, b2] at ht <;>
      rw [rotationFaceOf_facePerm, rotationFaceOf_facePerm] at ht
    · have hp := Prod.mk.inj (rotationFaceOf_threeWallShellWall0Dart_inj (α 0) (α 1) (α 2) ht)
      have h1 : 2 * q₁.val = 2 * q₂.val := congrArg Fin.val hp.1
      have h2 : 2 * r₁.val = 2 * r₂.val := congrArg Fin.val hp.2
      exact congrArg Sum.inl (Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega)))
    · exact absurd ht (rotationFaceOf_threeWallShellWall0Dart_ne_wall1 (α 0) (α 1) (α 2) _ _ _ _)
    · exact absurd ht (rotationFaceOf_threeWallShellWall0Dart_ne_wall2 (α 0) (α 1) (α 2) _ _ _ _)
    · exact absurd ht.symm
        (rotationFaceOf_threeWallShellWall0Dart_ne_wall1 (α 0) (α 1) (α 2) _ _ _ _)
    · have hp := Prod.mk.inj (rotationFaceOf_threeWallShellWall1Dart_inj (α 0) (α 1) (α 2) ht)
      have h0 : 2 * p₁.val = 2 * p₂.val := congrArg Fin.val hp.1
      have h2 : 2 * r₁.val = 2 * r₂.val := congrArg Fin.val hp.2
      exact congrArg (fun x ↦ Sum.inr (Sum.inl x))
        (Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega)))
    · exact absurd ht (rotationFaceOf_threeWallShellWall1Dart_ne_wall2 (α 0) (α 1) (α 2) _ _ _ _)
    · exact absurd ht.symm
        (rotationFaceOf_threeWallShellWall0Dart_ne_wall2 (α 0) (α 1) (α 2) _ _ _ _)
    · exact absurd ht.symm
        (rotationFaceOf_threeWallShellWall1Dart_ne_wall2 (α 0) (α 1) (α 2) _ _ _ _)
    · have hp := Prod.mk.inj (rotationFaceOf_threeWallShellWall2Dart_inj (α 0) (α 1) (α 2) ht)
      have h0 : 2 * p₁.val = 2 * p₂.val := congrArg Fin.val hp.1
      have h1 : 2 * q₁.val = 2 * q₂.val := congrArg Fin.val hp.2
      exact congrArg (fun x ↦ Sum.inr (Sum.inr x))
        (Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega)))
  let d₂₀ := threeWallShellOuterDart (α 0) (α 1) (α 2) (hpos 1)
  have hd₂₀_ne : ∀ t, rotationFaceOf G₂ ρ₂ d₂₀ ≠ rotationFaceOf G₂ ρ₂ (b t) := by
    rintro (⟨q, r⟩ | ⟨p, r⟩ | ⟨p, q⟩) <;> dsimp only [b, b0, b1, b2] <;>
      rw [rotationFaceOf_facePerm]
    · exact rotationFaceOf_threeWallShellOuterDart_ne_wall0 (α 0) (α 1) (α 2) (hpos 0) (hpos 1) _ _
    · exact rotationFaceOf_threeWallShellOuterDart_ne_wall1 (α 0) (α 1) (α 2) (hpos 1) _ _
    · exact rotationFaceOf_threeWallShellOuterDart_ne_wall2 (α 0) (α 1) (α 2) (hpos 1) _ _
  have hbridge_inj : Function.Injective (fun p : ι × Fin 4 ↦
      (((φ₁ ^ p.2.val) (a p.1)).fst, ((φ₂ ^ (-(p.2.val : ℤ))) (b p.1)).fst)) := by
    rintro ⟨⟨q₁, r₁⟩ | ⟨p₁, r₁⟩ | ⟨p₁, q₁⟩, k₁⟩ ⟨⟨q₂, r₂⟩ | ⟨p₂, r₂⟩ | ⟨p₂, q₂⟩, k₂⟩ heq
    · have hsnd := (Prod.mk.inj heq).2
      have h1' := congrArg (fun z ↦ (z.val 1).val) hsnd
      have h2' := congrArg (fun z ↦ (z.val 2).val) hsnd
      rw [(hv0 q₁ r₁ k₁).2.1, (hv0 q₂ r₂ k₂).2.1] at h1'
      rw [(hv0 q₁ r₁ k₁).2.2, (hv0 q₂ r₂ k₂).2.2] at h2'
      obtain ⟨hq, hr, hk⟩ := fin4_inj_a h1' h2'
      exact Prod.ext (congrArg Sum.inl (Prod.ext (Fin.ext hq) (Fin.ext hr))) hk
    · have h0' := congrArg (fun z ↦ (z.val 0).val) (Prod.mk.inj heq).2
      rw [(hv0 q₁ r₁ k₁).1, (hv1 p₂ r₂ k₂).1] at h0'
      have := p₂.isLt; have := heven 0; split_ifs at h0' <;> omega
    · have h0' := congrArg (fun z ↦ (z.val 0).val) (Prod.mk.inj heq).2
      rw [(hv0 q₁ r₁ k₁).1, (hv2 p₂ q₂ k₂).1] at h0'
      have := p₂.isLt; have := heven 0; split_ifs at h0' <;> omega
    · have h0' := congrArg (fun z ↦ (z.val 0).val) (Prod.mk.inj heq).2
      rw [(hv1 p₁ r₁ k₁).1, (hv0 q₂ r₂ k₂).1] at h0'
      have := p₁.isLt; have := heven 0; split_ifs at h0' <;> omega
    · have hsnd := (Prod.mk.inj heq).2
      have h0' := congrArg (fun z ↦ (z.val 0).val) hsnd
      have h2' := congrArg (fun z ↦ (z.val 2).val) hsnd
      rw [(hv1 p₁ r₁ k₁).1, (hv1 p₂ r₂ k₂).1] at h0'
      rw [(hv1 p₁ r₁ k₁).2.2, (hv1 p₂ r₂ k₂).2.2] at h2'
      obtain ⟨hp, hr, hk⟩ := fin4_inj_b h0' h2'
      exact Prod.ext (congrArg (fun x ↦ Sum.inr (Sum.inl x))
        (Prod.ext (Fin.ext hp) (Fin.ext hr))) hk
    · have h1' := congrArg (fun z ↦ (z.val 1).val) (Prod.mk.inj heq).2
      rw [(hv1 p₁ r₁ k₁).2.1, (hv2 p₂ q₂ k₂).2.1] at h1'
      have := q₂.isLt; have := heven 1; split_ifs at h1' <;> omega
    · have h0' := congrArg (fun z ↦ (z.val 0).val) (Prod.mk.inj heq).2
      rw [(hv2 p₁ q₁ k₁).1, (hv0 q₂ r₂ k₂).1] at h0'
      have := p₁.isLt; have := heven 0; split_ifs at h0' <;> omega
    · have h1' := congrArg (fun z ↦ (z.val 1).val) (Prod.mk.inj heq).2
      rw [(hv2 p₁ q₁ k₁).2.1, (hv1 p₂ r₂ k₂).2.1] at h1'
      have := q₁.isLt; have := heven 1; split_ifs at h1' <;> omega
    · have hsnd := (Prod.mk.inj heq).2
      have h0' := congrArg (fun z ↦ (z.val 0).val) hsnd
      have h1' := congrArg (fun z ↦ (z.val 1).val) hsnd
      rw [(hv2 p₁ q₁ k₁).1, (hv2 p₂ q₂ k₂).1] at h0'
      rw [(hv2 p₁ q₁ k₁).2.1, (hv2 p₂ q₂ k₂).2.1] at h1'
      obtain ⟨hp, hq, hk⟩ := fin4_inj_a h0' h1'
      exact Prod.ext (congrArg (fun x ↦ Sum.inr (Sum.inr x))
        (Prod.ext (Fin.ext hp) (Fin.ext hq))) hk
  let M : AllEvenMaps α :=
    { uFn := fun t k ↦ ((φ₁ ^ k.val) (a t)).fst
      vFn := fun t k ↦ ((φ₂ ^ (-(k.val : ℤ))) (b t)).fst
      hu0 := hu0, hu1 := hu1, hu2 := hu2, hv0 := hv0, hv1 := hv1, hv2 := hv2 }
  obtain ⟨ρ, hρ, hgen, f₀, hf₀, hfne⟩ := exists_rotation_faceGlued
    (connected_gridGraph β) (threeWallShellGraph_connected (α 0) (α 1) (α 2))
    (connected_gridGraph α) (isGraphRotation_allOddCubeRotation β hodd)
    (isGraphRotation_threeWallShellRotation (α 0) (α 1) (α 2))
    (rotationGenus_threeWallShellRotation (α 0) (α 1) (α 2) (hpos 0) (hpos 1))
    (rotationFaceDegree_allOddCubeRotation β hodd) d₂₀ (2 * α 0 + 2 * α 1 + 2 * α 2)
    (rotationFaceDegree_threeWallShellOuterDart (α 0) (α 1) (α 2) (hpos 0) (hpos 1))
    (fun f hf ↦ rotationFaceDegree_threeWallShellRotation_ne_outer (α 0) (α 1) (α 2)
      (hpos 0) (hpos 1) hf)
    a b ha_inj hb_inj hd₂₀_ne hbridge_inj (allEvenIso α hpos heven M)
  have hcard : Fintype.card ι = (α 0 * α 1 + α 0 * α 2 + α 1 * α 2) / 4 := by
    simp only [ι, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    set q0 := α 0 / 2; set q1 := α 1 / 2; set q2 := α 2 / 2
    have hq0 : α 0 = 2 * q0 := by have := heven 0; omega
    have hq1 : α 1 = 2 * q1 := by have := heven 1; omega
    have hq2 : α 2 = 2 * q2 := by have := heven 2; omega
    rw [hq0, hq1, hq2,
      show 2 * q0 * (2 * q1) + 2 * q0 * (2 * q2) + 2 * q1 * (2 * q2) =
        4 * (q1 * q2 + q0 * q2 + q0 * q1) by ring,
      Nat.mul_div_cancel_left _ (by decide), add_assoc]
  rw [rotationGenus_allOddCubeRotation_eq, hcard] at hgen
  exact ⟨ρ, hρ, hgen, f₀, hf₀, hfne⟩

/-- Genus upper bound for `gridGraph α` when all three side lengths are positive and even. -/
theorem graphGenus_gridGraph_le_all_even (α : Fin 3 → ℕ)
    (heven : ∀ i : Fin 3, α i % 2 = 0) (hpos : ∀ i : Fin 3, 1 ≤ α i) :
    (gridGraph α).graphGenus ≤
      (gridGraph ![α 0 - 1, α 1 - 1, α 2 - 1]).graphGenus +
        (α 0 * α 1 + α 0 * α 2 + α 1 * α 2) / 4 - 1 := by
  obtain ⟨ρ, hρ, hgen, _⟩ := exists_rotation_gridGraph_all_even α heven hpos
  exact hgen ▸ graphGenus_le_rotationGenus hρ

end AllEven

/-! ### 3. Inductive Coordinate-Extension Genus Upper Bound -/

section SnocUpperBound

private def snocBridgeVert {k : ℕ} (α : Fin k → ℕ) (n : ℕ) (_hn : 1 ≤ n)
    (y : ∀ i : Fin k, Fin (α i + 1)) :
    ∀ i : Fin (k + 1), Fin (Fin.snoc (α := fun _ ↦ ℕ) α (n - 1) i + 1) :=
  Fin.snoc (α := fun i ↦ Fin (Fin.snoc (α := fun _ ↦ ℕ) α (n - 1) i + 1))
    (fun i ↦ Fin.cast (congrArg (· + 1) (@Fin.snoc_castSucc k (fun _ ↦ ℕ) (n - 1) α i)).symm
      (y i))
    (Fin.cast (congrArg (· + 1) (@Fin.snoc_last k (fun _ ↦ ℕ) (n - 1) α)).symm ⟨n - 1, by omega⟩)

private lemma snocBridgeVert_castSucc {k : ℕ} (α : Fin k → ℕ) (n : ℕ) (hn : 1 ≤ n)
    (y : ∀ i : Fin k, Fin (α i + 1)) (i : Fin k) :
    (snocBridgeVert α n hn y i.castSucc).val = (y i).val := by simp [snocBridgeVert]

private lemma snocBridgeVert_last {k : ℕ} (α : Fin k → ℕ) (n : ℕ) (hn : 1 ≤ n)
    (y : ∀ i : Fin k, Fin (α i + 1)) :
    (snocBridgeVert α n hn y (Fin.last k)).val = n - 1 := by simp [snocBridgeVert]

private def snocSplitToFun {k : ℕ} (α : Fin k → ℕ) (n : ℕ) (_hn : 1 ≤ n) :
    (∀ i : Fin (k + 1), Fin (Fin.snoc (α := fun _ ↦ ℕ) α (n - 1) i + 1)) ⊕
        (∀ i : Fin k, Fin (α i + 1)) →
      ∀ i : Fin (k + 1), Fin (Fin.snoc (α := fun _ ↦ ℕ) α n i + 1)
  | .inl x => Fin.snoc (α := fun i ↦ Fin (Fin.snoc (α := fun _ ↦ ℕ) α n i + 1))
      (fun i ↦ Fin.cast (congrArg (· + 1) (@Fin.snoc_castSucc k (fun _ ↦ ℕ) n α i)).symm
        (Fin.cast (congrArg (· + 1) (@Fin.snoc_castSucc k (fun _ ↦ ℕ) (n - 1) α i))
          (x i.castSucc)))
      (Fin.cast (congrArg (· + 1) (@Fin.snoc_last k (fun _ ↦ ℕ) n α)).symm
        ⟨(Fin.cast (congrArg (· + 1) (@Fin.snoc_last k (fun _ ↦ ℕ) (n - 1) α))
            (x (Fin.last k))).val,
          by have := (Fin.cast (congrArg (· + 1)
            (@Fin.snoc_last k (fun _ ↦ ℕ) (n - 1) α)) (x (Fin.last k))).isLt; omega⟩)
  | .inr y => Fin.snoc (α := fun i ↦ Fin (Fin.snoc (α := fun _ ↦ ℕ) α n i + 1))
      (fun i ↦ Fin.cast (congrArg (· + 1) (@Fin.snoc_castSucc k (fun _ ↦ ℕ) n α i)).symm (y i))
      (Fin.cast (congrArg (· + 1) (@Fin.snoc_last k (fun _ ↦ ℕ) n α)).symm
        ⟨n, Nat.lt_succ_self _⟩)

private def snocSplitInvFun {k : ℕ} (α : Fin k → ℕ) (n : ℕ) (_hn : 1 ≤ n)
    (z : ∀ i : Fin (k + 1), Fin (Fin.snoc (α := fun _ ↦ ℕ) α n i + 1)) :
    (∀ i : Fin (k + 1), Fin (Fin.snoc (α := fun _ ↦ ℕ) α (n - 1) i + 1)) ⊕
      (∀ i : Fin k, Fin (α i + 1)) :=
  if hz : (z (Fin.last k)).val < n then
    .inl <| Fin.snoc (α := fun i ↦ Fin (Fin.snoc (α := fun _ ↦ ℕ) α (n - 1) i + 1))
      (fun i ↦ Fin.cast (congrArg (· + 1) (@Fin.snoc_castSucc k (fun _ ↦ ℕ) (n - 1) α i)).symm
        (Fin.cast (congrArg (· + 1) (@Fin.snoc_castSucc k (fun _ ↦ ℕ) n α i)) (z i.castSucc)))
      (Fin.cast (congrArg (· + 1) (@Fin.snoc_last k (fun _ ↦ ℕ) (n - 1) α)).symm
        ⟨(z (Fin.last k)).val, by omega⟩)
  else
    .inr fun i ↦ Fin.cast (congrArg (· + 1) (@Fin.snoc_castSucc k (fun _ ↦ ℕ) n α i))
      (z i.castSucc)

private def snocSplitIso {k : ℕ} (α : Fin k → ℕ) (n : ℕ) (hn : 1 ≤ n)
    (E : Finset (Sym2 ((∀ i : Fin (k + 1), Fin (Fin.snoc (α := fun _ ↦ ℕ) α (n - 1) i + 1)) ⊕
      (∀ i : Fin k, Fin (α i + 1)))))
    (hE_eq : E = Finset.univ.image
      (fun y ↦ s(Sum.inl (snocBridgeVert α n hn y), Sum.inr y))) :
    ((gridGraph (Fin.snoc α (n - 1)) ⊕g gridGraph α) ⊔
      SimpleGraph.fromEdgeSet (E : Set _)) ≃g gridGraph (Fin.snoc α n) := by
  let V₁ := ∀ i : Fin (k + 1), Fin (Fin.snoc (α := fun _ ↦ ℕ) α (n - 1) i + 1)
  let V₂ := ∀ i : Fin k, Fin (α i + 1)
  have hE_mem_inl_inr : ∀ (x : V₁) (y : V₂), s(Sum.inl x, Sum.inr y) ∈ (E : Set _) ↔
      snocBridgeVert α n hn y = x := fun x y ↦ by
    rw [hE_eq, Finset.mem_coe, Finset.mem_image]; constructor
    · rintro ⟨y', _, hy'⟩
      rcases Sym2.eq_iff.mp hy' with ⟨hx, hy⟩ | ⟨habs, _⟩
      · obtain rfl := Sum.inr.inj hy; exact Sum.inl.inj hx
      · exact (Sum.inl_ne_inr habs).elim
    · rintro rfl; exact ⟨y, Finset.mem_univ y, rfl⟩
  have hE_not_inl : ∀ x₁ x₂ : V₁, s((Sum.inl x₁ : V₁ ⊕ V₂), Sum.inl x₂) ∉ (E : Set _) := by
    intro x₁ x₂ h; rw [hE_eq, Finset.mem_coe, Finset.mem_image] at h
    obtain ⟨y, _, hy⟩ := h
    rcases Sym2.eq_iff.mp hy with ⟨_, habs⟩ | ⟨_, habs⟩ <;> exact Sum.inl_ne_inr habs.symm
  have hE_not_inr : ∀ y₁ y₂ : V₂, s((Sum.inr y₁ : V₁ ⊕ V₂), Sum.inr y₂) ∉ (E : Set _) := by
    intro y₁ y₂ h; rw [hE_eq, Finset.mem_coe, Finset.mem_image] at h
    obtain ⟨y, _, hy⟩ := h
    rcases Sym2.eq_iff.mp hy with ⟨habs, _⟩ | ⟨habs, _⟩ <;> exact Sum.inl_ne_inr habs
  have inl_inr : ∀ (x : V₁) (y : V₂),
      (gridGraph (Fin.snoc α n)).Adj
          (snocSplitToFun α n hn (.inl x)) (snocSplitToFun α n hn (.inr y)) ↔
        ((gridGraph (Fin.snoc α (n - 1)) ⊕g gridGraph α) ⊔
          SimpleGraph.fromEdgeSet (E : Set _)).Adj (.inl x) (.inr y) := fun x y ↦ by
    rw [SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj]
    have hsum : ¬ (gridGraph (Fin.snoc α (n - 1)) ⊕g gridGraph α).Adj (.inl x) (.inr y) :=
      SimpleGraph.not_adj_sum_inl_inr x y
    simp only [hsum, false_or, ne_eq, Sum.inl_ne_inr, not_false_eq_true, and_true,
      hE_mem_inl_inr, gridGraph_adj]
    constructor
    · rintro ⟨i, hi, heq⟩
      have hsn : Fin.snoc (α := fun _ ↦ ℕ) α (n - 1) (Fin.last k) = n - 1 :=
        @Fin.snoc_last k (fun _ ↦ ℕ) (n - 1) α
      have hlast : i = Fin.last k := by
        by_contra hne
        have hv := congrArg Fin.val (heq (Fin.last k) (Ne.symm hne))
        simp only [snocSplitToFun, Fin.snoc_last, Fin.val_cast] at hv
        have hlt := (x (Fin.last k)).isLt; omega
      subst hlast
      rw [SimpleGraph.pathGraph_adj] at hi
      simp only [snocSplitToFun, Fin.snoc_last, Fin.val_cast] at hi
      have hxlast : (x (Fin.last k)).val = n - 1 := by
        have hlt := (x (Fin.last k)).isLt; omega
      refine funext fun j ↦ j.lastCases (Fin.ext ?_) (fun j' ↦ Fin.ext ?_)
      · simpa [snocBridgeVert_last] using hxlast.symm
      · have hv := congrArg Fin.val (heq j'.castSucc (Fin.castSucc_lt_last j').ne)
        simp only [snocSplitToFun, Fin.snoc_castSucc, Fin.val_cast] at hv
        simpa [snocBridgeVert_castSucc] using hv.symm
    · rintro rfl
      refine ⟨Fin.last k, ?_, fun j hj ↦ Fin.ext ?_⟩
      · rw [SimpleGraph.pathGraph_adj]
        simp only [snocSplitToFun, Fin.snoc_last, Fin.val_cast, snocBridgeVert_last]; omega
      · refine j.lastCases (fun h ↦ (h rfl).elim) (fun j' _ ↦ ?_) hj
        simp [snocSplitToFun, snocBridgeVert_castSucc]
  exact
    { toFun := snocSplitToFun α n hn
      invFun := snocSplitInvFun α n hn
      left_inv := fun s ↦ by
        rcases s with x | y
        · have hlt : (snocSplitToFun α n hn (.inl x) (Fin.last k)).val < n := by
            have hlt' := (x (Fin.last k)).isLt
            have hsn : Fin.snoc (α := fun _ ↦ ℕ) α (n - 1) (Fin.last k) = n - 1 :=
              @Fin.snoc_last k (fun _ ↦ ℕ) (n - 1) α
            simp only [snocSplitToFun, Fin.snoc_last, Fin.val_cast]; omega
          simp only [snocSplitInvFun, hlt, ↓reduceDIte, Sum.inl.injEq]
          exact funext fun i ↦ i.lastCases (Fin.ext (by simp [snocSplitToFun]))
            (fun j ↦ Fin.ext (by simp [snocSplitToFun]))
        · have hnot : ¬ (snocSplitToFun α n hn (.inr y) (Fin.last k)).val < n := by
            simp [snocSplitToFun]
          simp only [snocSplitInvFun, hnot, ↓reduceDIte, Sum.inr.injEq]
          exact funext fun j ↦ Fin.ext (by simp [snocSplitToFun])
      right_inv := fun z ↦ by
        dsimp only [snocSplitInvFun]; split_ifs with hz
        · exact funext fun i ↦ i.lastCases (Fin.ext (by simp [snocSplitToFun]))
            (fun j ↦ Fin.ext (by simp [snocSplitToFun]))
        · have hlast : (z (Fin.last k)).val = n := by
            have := (z (Fin.last k)).isLt
            have hsn : Fin.snoc (α := fun _ ↦ ℕ) α n (Fin.last k) = n :=
              @Fin.snoc_last k (fun _ ↦ ℕ) n α
            omega
          exact funext fun i ↦ i.lastCases (Fin.ext (by simpa [snocSplitToFun] using hlast.symm))
            (fun j ↦ Fin.ext (by simp [snocSplitToFun]))
      map_rel_iff' := fun {s₁ s₂} ↦ by
        rcases s₁ with x₁ | y₁ <;> rcases s₂ with x₂ | y₂
        · rw [SimpleGraph.sup_adj, SimpleGraph.sum_adj_inl, SimpleGraph.fromEdgeSet_adj,
            gridGraph_adj, gridGraph_adj]
          constructor
          · rintro ⟨i, hi, heq⟩
            refine Or.inl ⟨i, ?_, fun j hj ↦ Fin.ext ?_⟩
            · refine i.lastCases (fun hi' ↦ ?_) (fun i' hi' ↦ ?_) hi <;>
                · rw [SimpleGraph.pathGraph_adj] at hi' ⊢; simpa [snocSplitToFun] using hi'
            · refine j.lastCases (fun hj' ↦ ?_) (fun j' hj' ↦ ?_) hj <;>
                · have := congrArg Fin.val (heq _ hj'); simpa [snocSplitToFun] using this
          · rintro (⟨i, hi, heq⟩ | ⟨hmem, _⟩)
            · refine ⟨i, ?_, fun j hj ↦ Fin.ext ?_⟩
              · refine i.lastCases (fun hi' ↦ ?_) (fun i' hi' ↦ ?_) hi <;>
                  · rw [SimpleGraph.pathGraph_adj] at hi' ⊢; simpa [snocSplitToFun] using hi'
              · refine j.lastCases (fun hj' ↦ ?_) (fun j' hj' ↦ ?_) hj <;>
                  · have := congrArg Fin.val (heq _ hj'); simpa [snocSplitToFun] using this
            · exact False.elim (hE_not_inl x₁ x₂ hmem)
        · exact inl_inr x₁ y₂
        · rw [SimpleGraph.adj_comm (gridGraph (Fin.snoc α n)),
            SimpleGraph.adj_comm _ (Sum.inr y₁)]
          exact inl_inr x₂ y₁
        · rw [SimpleGraph.sup_adj, SimpleGraph.sum_adj_inr, SimpleGraph.fromEdgeSet_adj,
            gridGraph_adj, gridGraph_adj]
          constructor
          · rintro ⟨i, hi, heq⟩
            revert hi heq
            refine Fin.lastCases (fun hi' _ ↦ ?_) (fun i' hi' heq' ↦ ?_) i
            · rw [SimpleGraph.pathGraph_adj] at hi'; simp [snocSplitToFun] at hi'
            · refine Or.inl ⟨i', ?_, fun j hj ↦ Fin.ext ?_⟩
              · rw [SimpleGraph.pathGraph_adj] at hi' ⊢; simpa [snocSplitToFun] using hi'
              · have := congrArg Fin.val (heq' j.castSucc (Fin.castSucc_inj.ne.mpr hj))
                simpa [snocSplitToFun] using this
          · rintro (⟨i, hi, heq⟩ | ⟨hmem, _⟩)
            · refine ⟨i.castSucc, ?_, fun j hj ↦ Fin.ext ?_⟩
              · rw [SimpleGraph.pathGraph_adj] at hi ⊢; simpa [snocSplitToFun] using hi
              · refine j.lastCases (fun _ ↦ by simp [snocSplitToFun]) (fun j' hj' ↦ ?_) hj
                have hne : j' ≠ i := fun h ↦ hj' (congrArg Fin.castSucc h)
                have := congrArg Fin.val (heq j' hne); simpa [snocSplitToFun] using this
            · exact False.elim (hE_not_inr y₁ y₂ hmem) }

/-- Inductive genus upper bound for extending a $k$-dimensional grid graph along a new axis of
positive length `n`: `γ(G(α; n)) ≤ γ(G(α; n - 1)) + γ(G(α)) + ∏ i, (α i + 1) - 1`. -/
theorem graphGenus_gridGraph_snoc_le {k : ℕ} (α : Fin k → ℕ) (n : ℕ) (hn : 1 ≤ n) :
    (gridGraph (Fin.snoc α n)).graphGenus ≤
      (gridGraph (Fin.snoc α (n - 1))).graphGenus + (gridGraph α).graphGenus +
        (∏ i : Fin k, (α i + 1)) - 1 := by
  classical
  let V₁ := ∀ i : Fin (k + 1), Fin (Fin.snoc (α := fun _ ↦ ℕ) α (n - 1) i + 1)
  let V₂ := ∀ i : Fin k, Fin (α i + 1)
  let G₁ := gridGraph (Fin.snoc α (n - 1))
  let G₂ := gridGraph α
  let E : Finset (Sym2 (V₁ ⊕ V₂)) :=
    Finset.univ.image (fun y : V₂ ↦ s(Sum.inl (snocBridgeVert α n hn y), Sum.inr y))
  have hE : E.Nonempty := ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (fun _ ↦ 0))⟩
  have hcross : ∀ e ∈ E, ∃ x : V₁, ∃ y : V₂, e = s(Sum.inl x, Sum.inr y) := by
    intro e he
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp he
    exact ⟨snocBridgeVert α n hn y, y, rfl⟩
  have hcardE : E.card ≤ ∏ i : Fin k, (α i + 1) := by
    calc E.card ≤ (Finset.univ : Finset V₂).card := Finset.card_image_le
      _ = ∏ i : Fin k, (α i + 1) := by rw [Finset.card_univ, card_gridGraph_vertex α]
  have hbound := graphGenus_sum_sup_bridges_le G₁ G₂ E hE hcross
  rw [(snocSplitIso α n hn E rfl).graphGenus_eq] at hbound
  dsimp only [G₁, G₂] at hbound
  omega

end SnocUpperBound

end Combinatorics.Grid
