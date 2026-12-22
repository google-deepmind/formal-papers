module

public import PaperLib.Computability.Complexity.SimpleMinBisection

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.List.GetD
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Combinators
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import PaperLib.Computability.Complexity.PolynomialTime.CslibBridge

/-!
# Cubic Torus Gadget Definitions and Poly-Time Reduction

Defines the 4-vertex-cell cubic torus gadget `torusGadgetEdges`, the reduction graph
`torusReductionGraph`, and the polynomial-time reduction `toThreeMinBisection` from
`MinBisection` to `ThreeMinBisection`, together with basic vertex-encoding lemmas,
minority-set cut bounds, and polynomial-time computability.

## Main definitions

* `PaperLib.Complexity.MinBisection.torusVid`: vertex identifier `(u, r, c, t)` in gadget `H_u`.
* `PaperLib.Complexity.MinBisection.torusGadgetEdges`: edges of gadget `H_u` with `degU` ports.
* `PaperLib.Complexity.MinBisection.torusReductionGraph`: the cubic graph built from `G`.
* `PaperLib.Complexity.MinBisection.toThreeMinBisection`: reduction `MinBisection →
  ThreeMinBisection`.

## Main results

* `PaperLib.Complexity.MinBisection.computableInPolyTime_toThreeMinBisection`: poly-time
  computability under `PaperLib.Computability.encodeMinBisection`.

## References

* T. N. Bui, S. Chaudhuri, F. T. Leighton, and M. Sipser, *Graph bisection algorithms with good
  average case behavior*, Combinatorica **7** (1987), 171–191.
* P. Berman and M. Karpinski, *Approximation hardness of bounded degree MIN-CSP and
  MIN-BISECTION*, Proc. 29th ICALP, LNCS **2380** (2002), 623–632.
-/

public section

namespace PaperLib.Complexity.MinBisection

open _root_.Computability PaperLib.Computability PaperLib.Computability.PolyCombinators

/-- Vertex ID of cell `(r, c)` and subvertex `t ∈ {0, 1, 2, 3}` in gadget `u` of side `K`. -/
@[expose]
def torusVid (K u r c t : ℕ) : ℕ := ((u * K + r) * K + c) * 4 + t

theorem torusVid_eq (K u r c t : ℕ) : torusVid K u r c t = ((u * K + r) * K + c) * 4 + t := rfl

/-- Edges of cell `(r, c)` in the 3-regular toroidal gadget `H_u` of side `K`. -/
@[expose]
def torusCellEdges (K u degU r c : ℕ) : List (ℕ × ℕ) :=
  let a := torusVid K u r c 0
  let b := torusVid K u r c 1
  let cv := torusVid K u r c 2
  let d := torusVid K u r c 3
  let aNext := torusVid K u r ((c + 1) % K) 0
  let bNext := torusVid K u ((r + 1) % K) c 1
  let base := [(a, cv), (cv, aNext), (b, d), (d, bNext), (cv, d)]
  if decide (r == c && r < degU) then base else (a, b) :: base

theorem torusCellEdges_eq (K u degU r c : ℕ) :
    torusCellEdges K u degU r c =
      let a := torusVid K u r c 0; let b := torusVid K u r c 1
      let cv := torusVid K u r c 2; let d := torusVid K u r c 3
      let base := [(a, cv), (cv, torusVid K u r ((c + 1) % K) 0), (b, d),
        (d, torusVid K u ((r + 1) % K) c 1), (cv, d)]
      if decide (r == c && r < degU) then base else (a, b) :: base := rfl

/-- Edges of the 3-regular toroidal gadget `H_u` of side `K` with `degU` diagonal ports
deleted (`(a_{i,i}, b_{i,i})` removed for `i < degU`). -/
@[expose]
def torusGadgetEdges (K u degU : ℕ) : List (ℕ × ℕ) :=
  (List.range K).flatMap fun r ↦
    (List.range K).flatMap fun c ↦
      torusCellEdges K u degU r c

theorem torusGadgetEdges_eq (K u degU : ℕ) :
    torusGadgetEdges K u degU =
      (List.range K).flatMap fun r ↦
        (List.range K).flatMap fun c ↦ torusCellEdges K u degU r c := rfl

/-- Fixed YES-instance of `ThreeMinBisection`: `K₄` with bound `4`. -/
@[expose]
def threeYesInstance : MinBisectionInstance := (⟨4, ⊤⟩, 4)

/-- Fixed NO-instance of `ThreeMinBisection`: `K₄` with bound `0`. -/
@[expose]
def threeNoInstance : MinBisectionInstance := (⟨4, ⊤⟩, 0)

theorem threeYesInstance_mem : threeYesInstance ∈ ThreeMinBisection := by
  refine ⟨fun v ↦ ?_, ?_⟩
  · dsimp only [threeYesInstance] at v ⊢
    let _ := Classical.decRel (⊤ : SimpleGraph (Fin 4)).Adj
    have hnf : (⊤ : SimpleGraph (Fin 4)).neighborFinset v = Finset.univ.erase v := by
      ext w; simp [ne_comm]
    change ((⊤ : SimpleGraph (Fin 4)).neighborFinset v).card = 3
    rw [hnf, Finset.card_erase_of_mem (Finset.mem_univ v)]; decide
  · rw [MinBisection, mem_minBisectionLanguage_iff]
    dsimp only [threeYesInstance]
    refine ⟨⟨2, by rfl⟩, {0, 1}, by decide, ?_⟩
    let _ := Classical.decRel (⊤ : SimpleGraph (Fin 4)).Adj
    rw [PaperLib.SimpleGraph.unitCutCapacity_eq_sum_ite]
    refine (Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦ ?_).trans
      (by decide : (∑ _i ∈ ({0, 1} : Finset (Fin 4)), ∑ _j ∈ ({0, 1} : Finset (Fin 4))ᶜ, 1) ≤ 4)
    split_ifs <;> omega

theorem threeNoInstance_notMem : threeNoInstance ∉ ThreeMinBisection := by
  rintro ⟨_, hmem⟩
  rw [MinBisection, mem_minBisectionLanguage_iff] at hmem
  dsimp only [threeNoInstance] at hmem
  rcases hmem with ⟨_, S, hcard, hcut⟩
  let _ := Classical.decRel (⊤ : SimpleGraph (Fin 4)).Adj
  rw [PaperLib.SimpleGraph.unitCutCapacity_eq_sum_ite] at hcut
  have hS : S.card = 2 := by omega
  have hSc : Sᶜ.card = 2 := by have := Finset.card_compl S; simp at this; omega
  obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < Sᶜ.card)
  have hne : u ≠ v := fun h ↦ (Finset.mem_compl.mp hv) (h ▸ hu)
  have hpos : 1 ≤ ∑ i ∈ S, ∑ j ∈ Sᶜ, if (⊤ : SimpleGraph (Fin 4)).Adj i j then 1 else 0 := by
    refine le_trans ?_ (Finset.single_le_sum (f := fun i ↦ ∑ j ∈ Sᶜ,
      if (⊤ : SimpleGraph (Fin 4)).Adj i j then 1 else 0) (fun _ _ ↦ Nat.zero_le _) hu)
    refine le_trans ?_ (Finset.single_le_sum (f := fun j ↦
      if (⊤ : SimpleGraph (Fin 4)).Adj u j then 1 else 0) (fun _ _ ↦ Nat.zero_le _) hv)
    simp [hne]
  omega

private lemma finRange_map_val (n : ℕ) : (List.finRange n).map Fin.val = List.range n :=
  List.ext_getElem (by simp) fun _ _ _ ↦ by simp

private lemma getElem?_flatMap_const {α β : Type*} {f : α → List β} {m : ℕ}
    (hf : ∀ a, (f a).length = m) : ∀ (L : List α) (k j : ℕ), j < m →
    (L.flatMap f)[k * m + j]? = (L[k]?).bind fun a ↦ (f a)[j]?
  | [], _, _, _ => by simp
  | a :: _, 0, j, hj => by simp only [List.flatMap_cons, zero_mul, zero_add,
      List.getElem?_cons_zero, Option.bind_some]; exact List.getElem?_append_left (hf a ▸ hj)
  | a :: as, k + 1, j, hj => by
    rw [List.flatMap_cons, List.getElem?_append_right (by rw [hf]; nlinarith),
      show (k + 1) * m + j - (f a).length = k * m + j by rw [hf, Nat.add_one_mul]; omega]
    exact getElem?_flatMap_const hf as k j hj

private lemma encodeFinGraph_getD_entry (G : _root_.SimpleGraph.FinGraph) (i j : Fin G.1) :
    (_root_.SimpleGraph.encodeFinGraph G).getD (i.val * G.1 + j.val) false =
      let _ := Classical.decRel G.2.Adj; decide (G.2.Adj i j) := by
  rw [List.getD_eq_getElem?_getD, _root_.SimpleGraph.encodeFinGraph_def,
    getElem?_flatMap_const (m := G.1) (fun _ ↦ by simp) _ i.val j.val j.isLt]
  simp [i.isLt, j.isLt]

private lemma encodeFinGraph_eq_range (G : _root_.SimpleGraph.FinGraph) (N : ℕ) (hN : G.1 = N)
    (f : ℕ → ℕ → Bool)
    (hf : ∀ u v : Fin G.1,
      f u.val v.val = let _ := Classical.decRel G.2.Adj; decide (G.2.Adj u v)) :
    (List.range N).flatMap (fun u ↦ (List.range N).map (f u)) =
      _root_.SimpleGraph.encodeFinGraph G := by
  subst hN; rw [_root_.SimpleGraph.encodeFinGraph_def, ← finRange_map_val G.1, List.flatMap_map]
  refine List.flatMap_congr fun u _ ↦ ?_
  rw [List.map_map]; exact List.map_congr_left fun v _ ↦ hf u v

/-- Directed cell-edge adjacency check matching `torusCellEdges`. -/
@[expose]
def torusCellDirAdj (K degU r1 c1 t1 r2 c2 t2 : ℕ) : Bool :=
  (decide (t1 = 0) && decide (t2 = 2) && decide (r1 = r2) && decide (c1 = c2)) ||
  (decide (t1 = 2) && decide (t2 = 0) && decide (r1 = r2) && decide (c2 = (c1 + 1) % K)) ||
  (decide (t1 = 1) && decide (t2 = 3) && decide (r1 = r2) && decide (c1 = c2)) ||
  (decide (t1 = 3) && decide (t2 = 1) && decide (c1 = c2) && decide (r2 = (r1 + 1) % K)) ||
  (decide (t1 = 2) && decide (t2 = 3) && decide (r1 = r2) && decide (c1 = c2)) ||
  (decide (t1 = 0) && decide (t2 = 1) && decide (r1 = r2) && decide (c1 = c2) &&
    !(decide (r1 = c1) && decide (r1 < degU)))

private lemma torusCellDirAdj_self (K degU r c t : ℕ) :
    torusCellDirAdj K degU r c t r c t = false := by
  dsimp only [torusCellDirAdj]
  rcases t with _ | _ | _ | _ | t <;> simp

/-- Boolean adjacency predicate of the cubic torus reduction graph on encoded `FinGraph`s. -/
@[expose]
noncomputable def torusAdjBool (G : _root_.SimpleGraph.FinGraph) (x y : ℕ) : Bool :=
  let n := G.1; let K := 4 * n * n + 8; let bits := _root_.SimpleGraph.encodeFinGraph G
  let tx := x % 4; let cx := (x / 4) % K; let rx := (x / 4 / K) % K; let ux := x / 4 / K / K
  let ty := y % 4; let cy := (y / 4) % K; let ry := (y / 4 / K) % K; let uy := y / 4 / K / K
  let degUx := ((List.range n).filter fun w ↦ bits.getD (ux * n + w) false).length
  let rankXY := ((List.range n).filter fun w ↦
    decide (w < uy) && bits.getD (ux * n + w) false).length
  let rankYX := ((List.range n).filter fun w ↦
    decide (w < ux) && bits.getD (uy * n + w) false).length
  let same := decide (ux = uy) &&
    (torusCellDirAdj K degUx rx cx tx ry cy ty || torusCellDirAdj K degUx ry cy ty rx cx tx)
  let cross := !(decide (ux = uy)) && decide (ux < n) && decide (uy < n) &&
    bits.getD (ux * n + uy) false && decide (rx = rankXY) && decide (cx = rankXY) &&
    decide (ry = rankYX) && decide (cy = rankYX) &&
    ((decide (tx = 0) && decide (ty = 0)) || (decide (tx = 1) && decide (ty = 1)))
  same || cross

private lemma torusAdjBool_symm (G : _root_.SimpleGraph.FinGraph) (x y : ℕ) :
    torusAdjBool G x y = torusAdjBool G y x := by
  dsimp only [torusAdjBool]
  congr 1
  · by_cases h : x / 4 / (4 * G.1 * G.1 + 8) / (4 * G.1 * G.1 + 8) =
        y / 4 / (4 * G.1 * G.1 + 8) / (4 * G.1 * G.1 + 8)
    · rw [h]; simp [Bool.or_comm]
    · have h' : y / 4 / (4 * G.1 * G.1 + 8) / (4 * G.1 * G.1 + 8) ≠
          x / 4 / (4 * G.1 * G.1 + 8) / (4 * G.1 * G.1 + 8) := Ne.symm h
      simp [h, h']
  · apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
      decide_eq_false_iff_not]
    have hbit : ∀ {a b : ℕ} (ha : a < G.1) (hb : b < G.1),
        (_root_.SimpleGraph.encodeFinGraph G).getD (a * G.1 + b) false =
          (_root_.SimpleGraph.encodeFinGraph G).getD (b * G.1 + a) false := fun {a b} ha hb ↦ by
      rw [encodeFinGraph_getD_entry G ⟨a, ha⟩ ⟨b, hb⟩, encodeFinGraph_getD_entry G ⟨b, hb⟩ ⟨a, ha⟩]
      let _ := Classical.decRel G.2.Adj
      exact Bool.eq_iff_iff.mpr (by simp [G.2.adj_comm])
    constructor
    · rintro ⟨⟨⟨⟨⟨⟨⟨⟨hne, hux⟩, huy⟩, hb⟩, hr1⟩, hc1⟩, hr2⟩, hc2⟩, ht⟩
      refine ⟨⟨⟨⟨⟨⟨⟨⟨Ne.symm hne, huy⟩, hux⟩, ?_⟩, hr2⟩, hc2⟩, hr1⟩, hc1⟩, ?_⟩
      · rwa [← hbit hux huy]
      · rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [exact Or.inl ⟨h2, h1⟩; exact Or.inr ⟨h2, h1⟩]
    · rintro ⟨⟨⟨⟨⟨⟨⟨⟨hne, huy⟩, hux⟩, hb⟩, hr2⟩, hc2⟩, hr1⟩, hc1⟩, ht⟩
      refine ⟨⟨⟨⟨⟨⟨⟨⟨Ne.symm hne, hux⟩, huy⟩, ?_⟩, hr1⟩, hc1⟩, hr2⟩, hc2⟩, ?_⟩
      · rwa [hbit hux huy]
      · rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [exact Or.inl ⟨h2, h1⟩; exact Or.inr ⟨h2, h1⟩]

private lemma torusAdjBool_self (G : _root_.SimpleGraph.FinGraph) (x : ℕ) :
    torusAdjBool G x x = false := by
  simp [torusAdjBool, torusCellDirAdj_self]

/-- The cubic torus-gadget graph `G'` built from `G` in the main case of `toThreeMinBisection`. -/
@[expose]
noncomputable def torusReductionGraph (G : _root_.SimpleGraph.FinGraph) :
    _root_.SimpleGraph.FinGraph :=
  let K := 4 * G.1 * G.1 + 8
  ⟨4 * K * K * G.1,
    { Adj := fun x y ↦ torusAdjBool G x.val y.val = true
      symm := ⟨fun x y h ↦ by rw [torusAdjBool_symm]; exact h⟩
      loopless := ⟨fun x h ↦ by rw [torusAdjBool_self] at h; exact Bool.false_ne_true h⟩ }⟩

/-- Reduction from `MinBisection` to `ThreeMinBisection`. -/
@[expose]
noncomputable def toThreeMinBisection (x : MinBisectionInstance) : MinBisectionInstance :=
  let n := x.1.1
  if n = 0 then threeYesInstance
  else if n % 2 ≠ 0 then threeNoInstance
  else if n * n ≤ x.2 then threeYesInstance
  else (torusReductionGraph x.1, 2 * x.2)

theorem torusVid_injective {K : ℕ} (hK : 0 < K)
    {u1 r1 c1 t1 u2 r2 c2 t2 : ℕ}
    (hr1 : r1 < K) (hc1 : c1 < K) (ht1 : t1 < 4)
    (hr2 : r2 < K) (hc2 : c2 < K) (ht2 : t2 < 4)
    (heq : torusVid K u1 r1 c1 t1 = torusVid K u2 r2 c2 t2) :
    u1 = u2 ∧ r1 = r2 ∧ c1 = c2 ∧ t1 = t2 := by
  unfold torusVid at heq
  have ht : t1 = t2 := by omega
  have h1 : (u1 * K + r1) * K + c1 = (u2 * K + r2) * K + c2 := by omega
  have hc : c1 = c2 := by
    have := congrArg (· % K) h1
    rw [Nat.mul_comm (u1 * K + r1) K, Nat.mul_comm (u2 * K + r2) K, Nat.mul_add_mod,
      Nat.mul_add_mod, Nat.mod_eq_of_lt hc1, Nat.mod_eq_of_lt hc2] at this
    exact this
  have h2 : u1 * K + r1 = u2 * K + r2 := by
    have := congrArg (· / K) h1
    rw [Nat.mul_comm (u1 * K + r1) K, Nat.mul_comm (u2 * K + r2) K, Nat.mul_add_div hK,
      Nat.mul_add_div hK, Nat.div_eq_of_lt hc1, Nat.div_eq_of_lt hc2] at this
    omega
  have hr : r1 = r2 := by
    have := congrArg (· % K) h2
    rw [Nat.mul_comm _ K, Nat.mul_comm _ K, Nat.mul_add_mod, Nat.mul_add_mod,
      Nat.mod_eq_of_lt hr1, Nat.mod_eq_of_lt hr2] at this
    exact this
  have hu : u1 = u2 := by
    have := congrArg (· / K) h2
    rw [Nat.mul_comm _ K, Nat.mul_comm _ K, Nat.mul_add_div hK, Nat.mul_add_div hK,
      Nat.div_eq_of_lt hr1, Nat.div_eq_of_lt hr2] at this
    omega
  exact ⟨hu, hr, hc, ht⟩

theorem torusVid_lt {K n u r c t : ℕ} (hu : u < n) (hr : r < K) (hc : c < K) (ht : t < 4) :
    torusVid K u r c t < 4 * K * K * n := by
  unfold torusVid
  have h1 : u * K + r < n * K := by
    have := Nat.mul_le_mul_right K (Nat.succ_le_of_lt hu); nlinarith
  have h2 : (u * K + r) * K + c < n * K * K := by
    have := Nat.mul_le_mul_right K (Nat.succ_le_of_lt h1); nlinarith
  nlinarith

/-- On any cycle of length `2 * K` (`a_0 - c_0 - a_1 - c_1 - ... - a_0`), if a subset `A`
neither contains all `2 * K` vertices nor is empty, then at least 2 cycle edges cross `A`. -/
theorem cycle_cut_ge_two {K : ℕ} (hK : 2 ≤ K) (A : ℕ → Bool)
    (h1 : ∃ i < K, A (2 * i) = true ∨ A (2 * i + 1) = true)
    (h2 : ∃ j < K, A (2 * j) = false ∨ A (2 * j + 1) = false) :
    2 ≤ ((List.range K).filter fun c => A (2 * c) != A (2 * c + 1)).length +
        ((List.range K).filter fun c => A (2 * c + 1) != A (2 * ((c + 1) % K))).length := by
  -- Model as a single cycle of length 2*K via `B (k : ℕ) := A k` for `k < 2*K`
  have hcycle : ∀ (m : ℕ) (B : ℕ → Bool), 2 ≤ m →
      (∃ i < m, B i = true) → (∃ j < m, B j = false) →
      2 ≤ ((List.range m).filter fun k => B k != B ((k + 1) % m)).length := by
    intro m B hm ⟨i, hi, hBi⟩ ⟨j, hj, hBj⟩
    -- Count transitions from true→false (at least 1) and false→true (at least 1)
    have htf : ∃ k < m, B k = true ∧ B ((k + 1) % m) = false := by
      by_contra hnone; push Not at hnone
      have hall : ∀ d, B ((i + d) % m) = true := by
        intro d; induction d with
        | zero => simpa [Nat.mod_eq_of_lt hi] using hBi
        | succ d' ih =>
          have hstep := hnone ((i + d') % m) (Nat.mod_lt _ (by omega)) ih
          have hmod : ((i + d') % m + 1) % m = (i + (d' + 1)) % m := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
          rw [hmod] at hstep
          cases hB : B ((i + (d' + 1)) % m)
          · exact absurd hB hstep
          · rfl
      have hdiff := hall (j + m - i)
      have hmod : (i + (j + m - i)) % m = j := by
        rw [show i + (j + m - i) = j + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
      rw [hmod] at hdiff; rw [hBj] at hdiff; exact Bool.false_ne_true hdiff
    have hft : ∃ k < m, B k = false ∧ B ((k + 1) % m) = true := by
      by_contra hnone; push Not at hnone
      have hall : ∀ d, B ((j + d) % m) = false := by
        intro d; induction d with
        | zero => simpa [Nat.mod_eq_of_lt hj] using hBj
        | succ d' ih =>
          have hstep := hnone ((j + d') % m) (Nat.mod_lt _ (by omega)) ih
          have hmod : ((j + d') % m + 1) % m = (j + (d' + 1)) % m := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
          rw [hmod] at hstep
          cases hB : B ((j + (d' + 1)) % m)
          · rfl
          · exact absurd hB hstep
      have hdiff := hall (i + m - j)
      have hmod : (j + (i + m - j)) % m = i := by
        rw [show j + (i + m - j) = i + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
      rw [hmod] at hdiff; rw [hBi] at hdiff; exact Bool.noConfusion hdiff
    obtain ⟨k1, hk1, h1a, h1b⟩ := htf
    obtain ⟨k2, hk2, h2a, h2b⟩ := hft
    have hne : k1 ≠ k2 := fun h => by rw [h, h2a] at h1a; exact Bool.noConfusion h1a
    have hsub : ({k1, k2} : Finset ℕ) ⊆
        ((List.range m).filter fun k => B k != B ((k + 1) % m)).toFinset := by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      simp only [List.mem_toFinset, List.mem_filter, List.mem_range]
      rcases hk with rfl | rfl
      · exact ⟨hk1, by simp [h1a, h1b]⟩
      · exact ⟨hk2, by simp [h2a, h2b]⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_pair hne, List.toFinset_card_of_nodup (List.nodup_range.filter _)] at hcard
    exact hcard
  have h1' : ∃ i < 2 * K, A i = true := by
    obtain ⟨i, hi, h | h⟩ := h1
    · exact ⟨2 * i, by omega, h⟩
    · exact ⟨2 * i + 1, by omega, h⟩
  have h2' : ∃ j < 2 * K, A j = false := by
    obtain ⟨j, hj, h | h⟩ := h2
    · exact ⟨2 * j, by omega, h⟩
    · exact ⟨2 * j + 1, by omega, h⟩
  have h2K := hcycle (2 * K) A (by omega) h1' h2'
  -- Partition `List.range (2 * K)` into even and odd indices
  have hsplit : ((List.range (2 * K)).filter fun k => A k != A ((k + 1) % (2 * K))).length =
      ((List.range K).filter fun c => A (2 * c) != A (2 * c + 1)).length +
      ((List.range K).filter fun c => A (2 * c + 1) != A (2 * ((c + 1) % K))).length := by
    set L := (List.range (2 * K)).filter fun k => A k != A ((k + 1) % (2 * K))
    set E := (List.range K).filter fun c => A (2 * c) != A (2 * c + 1)
    set O := (List.range K).filter fun c => A (2 * c + 1) != A (2 * ((c + 1) % K))
    rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _),
        ← List.toFinset_card_of_nodup (List.nodup_range.filter _),
        ← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
    have hdisj : Disjoint (E.toFinset.image (2 * ·)) (O.toFinset.image (fun c => 2 * c + 1)) := by
      rw [Finset.disjoint_left]; intro x hx hy
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨b, _, h⟩ := Finset.mem_image.mp hy
      omega
    have hunion : L.toFinset =
      E.toFinset.image (2 * ·) ∪ O.toFinset.image (fun c => 2 * c + 1) := by
      ext k
      simp only [L, E, O, Finset.mem_union, Finset.mem_image, List.mem_toFinset, List.mem_filter,
        List.mem_range]
      constructor
      · rintro ⟨hk, htr⟩
        by_cases hev : k % 2 = 0
        · left; refine ⟨k / 2, ⟨by omega, ?_⟩, by omega⟩
          have h1e : 2 * (k / 2) = k := by omega
          have h2e : (k + 1) % (2 * K) = k + 1 := Nat.mod_eq_of_lt (by omega)
          rwa [h1e, ← h2e]
        · right; refine ⟨k / 2, ⟨by omega, ?_⟩, by omega⟩
          have h1o : 2 * (k / 2) + 1 = k := by omega
          have h2o : 2 * ((k / 2 + 1) % K) = (k + 1) % (2 * K) := by
            by_cases hlast : k / 2 + 1 = K
            · rw [hlast, Nat.mod_self, show k + 1 = 2 * K by omega, Nat.mod_self]
            · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
          rwa [h1o, h2o]
      · rintro (⟨c, ⟨hc, htr⟩, rfl⟩ | ⟨c, ⟨hc, htr⟩, rfl⟩)
        · refine ⟨by omega, ?_⟩
          rwa [Nat.mod_eq_of_lt (by omega)]
        · refine ⟨by omega, ?_⟩
          have h2o : 2 * ((c + 1) % K) = (2 * c + 1 + 1) % (2 * K) := by
            by_cases hlast : c + 1 = K
            · rw [hlast, Nat.mod_self, show 2 * c + 1 + 1 = 2 * K by omega, Nat.mod_self]
            · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
          rwa [← h2o]
    rw [hunion, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (fun _ _ h => by omega),
      Finset.card_image_of_injective _ (fun _ _ h => by omega)]
  omega


/-- Helper relating `Finset.range` sums to `List.range` sums. -/
theorem sum_range_eq_list_sum {α : Type*} [AddCommMonoid α] (m : ℕ) (f : ℕ → α) :
    ∑ i ∈ Finset.range m, f i = ((List.range m).map f).sum := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, List.range_succ, List.map_append, List.sum_append, ih]; simp

private theorem computableInPolyTime_torusCellDirAdj {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fK fdeg fr1 fc1 ft1 fr2 fc2 ft2 : α → ℕ}
    (hK : ComputableInPolyTime ea unaryUnit fK) (hdeg : ComputableInPolyTime ea unaryUnit fdeg)
    (hr1 : ComputableInPolyTime ea unaryUnit fr1) (hc1 : ComputableInPolyTime ea unaryUnit fc1)
    (ht1 : ComputableInPolyTime ea unaryUnit ft1) (hr2 : ComputableInPolyTime ea unaryUnit fr2)
    (hc2 : ComputableInPolyTime ea unaryUnit fc2) (ht2 : ComputableInPolyTime ea unaryUnit ft2) :
    ComputableInPolyTime ea encodeBool (fun a ↦
      torusCellDirAdj (fK a) (fdeg a) (fr1 a) (fc1 a) (ft1 a) (fr2 a) (fc2 a) (ft2 a)) := by
  have he1 := (((peq ht1 (pconst 0)).and (peq ht2 (pconst 2))).and (peq hr1 hr2)).and (peq hc1 hc2)
  have he2 := (((peq ht1 (pconst 2)).and (peq ht2 (pconst 0))).and (peq hr1 hr2)).and
    (peq hc2 (pmod (padd hc1 (pconst 1)) hK))
  have he3 := (((peq ht1 (pconst 1)).and (peq ht2 (pconst 3))).and (peq hr1 hr2)).and (peq hc1 hc2)
  have he4 := (((peq ht1 (pconst 3)).and (peq ht2 (pconst 1))).and (peq hc1 hc2)).and
    (peq hr2 (pmod (padd hr1 (pconst 1)) hK))
  have he5 := (((peq ht1 (pconst 2)).and (peq ht2 (pconst 3))).and (peq hr1 hr2)).and (peq hc1 hc2)
  have he6 := ((((peq ht1 (pconst 0)).and (peq ht2 (pconst 1))).and (peq hr1 hr2)).and
    (peq hc1 hc2)).and (((peq hr1 hc1).and (plt hr1 hdeg)).not)
  exact ((((he1.or he2).or he3).or he4).or he5).or he6

/-- Polynomial-time computability of `toThreeMinBisection` under `encodeMinBisection`. -/
theorem computableInPolyTime_toThreeMinBisection :
    ComputableInPolyTime encodeMinBisection encodeMinBisection toThreeMinBisection := by
  let enc1 := encodeProdList encodeMinBisection unaryUnit
  let enc2 := encodeProdList enc1 unaryUnit
  have hbits : ComputableInPolyTime encodeMinBisection (id : List Bool → List Bool)
      (fun I ↦ _root_.SimpleGraph.encodeFinGraph I.1) :=
    computableInPolyTime_graph_minBisection.comp
      ((computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl)
  have hn := computableInPolyTime_numVertices_minBisection
  have hB := computableInPolyTime_target_minBisection
  have hK : ComputableInPolyTime encodeMinBisection unaryUnit (fun I ↦ 4 * I.1.1 * I.1.1 + 8) :=
    padd (pmul (pmul (pconst 4) hn) hn) (pconst 8)
  have hN : ComputableInPolyTime encodeMinBisection unaryUnit
      (fun I ↦ 4 * (4 * I.1.1 * I.1.1 + 8) * (4 * I.1.1 * I.1.1 + 8) * I.1.1) :=
    pmul (pmul (pmul (pconst 4) hK) hK) hn
  have hdeg : ComputableInPolyTime enc1 unaryUnit (fun p ↦
      ((List.range p.1.1.1).filter fun w ↦
        (_root_.SimpleGraph.encodeFinGraph p.1.1).getD (p.2 * p.1.1.1 + w) false).length) :=
    (pfst.comp hn).count_lt (pget_d ((pfst.comp pfst).comp hbits)
      (padd (pmul (pfst.comp psnd) ((pfst.comp pfst).comp hn)) psnd))
  have hrank : ComputableInPolyTime enc2 unaryUnit (fun q ↦
      ((List.range q.1.1.1.1).filter fun w ↦
        decide (w < q.2) &&
          (_root_.SimpleGraph.encodeFinGraph q.1.1.1).getD (q.1.2 * q.1.1.1.1 + w) false).length) :=
    ((pfst.comp pfst).comp hn).count_lt ((plt psnd (pfst.comp psnd)).and
      (pget_d (((pfst.comp pfst).comp pfst).comp hbits)
        (padd (pmul ((pfst.comp pfst).comp psnd) (((pfst.comp pfst).comp pfst).comp hn)) psnd)))
  have hadj : ComputableInPolyTime enc2 encodeBool (fun q ↦ torusAdjBool q.1.1.1 q.1.2 q.2) := by
    have hI2 : ComputableInPolyTime enc2 encodeMinBisection (fun q ↦ q.1.1) := pfst.comp pfst
    have hx : ComputableInPolyTime enc2 unaryUnit (fun q ↦ q.1.2) := pfst.comp psnd
    have hy : ComputableInPolyTime enc2 unaryUnit (fun q ↦ q.2) := psnd
    have hn2 := hI2.comp hn; have hK2 := hI2.comp hK; have hbits2 := hI2.comp hbits
    have htx := pmod hx (pconst 4); have hcx := pmod (pdiv hx (pconst 4)) hK2
    have hrx := pmod (pdiv (pdiv hx (pconst 4)) hK2) hK2
    have hux := pdiv (pdiv (pdiv hx (pconst 4)) hK2) hK2
    have hty := pmod hy (pconst 4); have hcy := pmod (pdiv hy (pconst 4)) hK2
    have hry := pmod (pdiv (pdiv hy (pconst 4)) hK2) hK2
    have huy := pdiv (pdiv (pdiv hy (pconst 4)) hK2) hK2
    have hdegUx := (hI2.prodMk hux).comp hdeg
    have hrankXY := ((hI2.prodMk hux).prodMk huy).comp hrank
    have hrankYX := ((hI2.prodMk huy).prodMk hux).comp hrank
    have hsame := (peq hux huy).and
      ((computableInPolyTime_torusCellDirAdj hK2 hdegUx hrx hcx htx hry hcy hty).or
        (computableInPolyTime_torusCellDirAdj hK2 hdegUx hry hcy hty hrx hcx htx))
    have hcross := ((((((((peq hux huy).not.and (plt hux hn2)).and (plt huy hn2)).and
      (pget_d hbits2 (padd (pmul hux hn2) huy))).and (peq hrx hrankXY)).and
      (peq hcx hrankXY)).and (peq hry hrankYX)).and (peq hcy hrankYX)).and
      (((peq htx (pconst 0)).and (peq hty (pconst 0))).or
        ((peq htx (pconst 1)).and (peq hty (pconst 1))))
    exact (hsame.or hcross).of_eq fun _ ↦ rfl
  have hbitsMain := hN.build_flatMap_bool ((pfst.comp hN).build_bool_list hadj)
  let yesBits := _root_.SimpleGraph.encodeFinGraph threeYesInstance.1
  let noBits := _root_.SimpleGraph.encodeFinGraph threeNoInstance.1
  have hcond1 := peq hn (pconst 0)
  have hcond2 := (peq (pmod hn (pconst 2)) (pconst 0)).not
  have hcond3 := ple (pmul hn hn) hB
  have hfBits := ComputableInPolyTime.ite hcond1 (pconst yesBits)
    (ComputableInPolyTime.ite hcond2 (pconst noBits)
      (ComputableInPolyTime.ite hcond3 (pconst yesBits) hbitsMain))
  have hfTgt := ComputableInPolyTime.ite hcond1 (pconst threeYesInstance.2)
    (ComputableInPolyTime.ite hcond2 (pconst threeNoInstance.2)
      (ComputableInPolyTime.ite hcond3 (pconst threeYesInstance.2) (pmul (pconst 2) hB)))
  exact computableInPolyTime_of_encode_eq (hfBits.prodMk hfTgt) fun I ↦ by
    rw [encodeMinBisection_def, encodeProdList_apply, encodeProdList_apply]
    dsimp only [toThreeMinBisection]
    by_cases h0 : I.1.1 = 0
    · simp [h0, yesBits]
    · by_cases hodd : I.1.1 % 2 ≠ 0
      · have hmod : I.1.1 % 2 ≠ 0 := hodd
        simp [h0, hmod, noBits]
      · have hev : I.1.1 % 2 = 0 := not_not.mp hodd
        by_cases hle : I.1.1 * I.1.1 ≤ I.2
        · simp [h0, hev, hle, yesBits]
        · simp only [h0, hev, hle, decide_false, decide_true, Bool.not_true,
            Bool.false_eq_true, ↓reduceIte]
          congr 2
          exact (encodeFinGraph_eq_range (torusReductionGraph I.1) _ rfl (torusAdjBool I.1)
            fun u v ↦ by
              let _ := Classical.decRel (torusReductionGraph I.1).2.Adj
              have hd := @decide_eq_true_eq _ (Classical.decRel (torusReductionGraph I.1).2.Adj u v)
              exact Bool.eq_iff_iff.mpr (iff_of_eq hd.symm)).symm

/-- Minority-set size and port-count bounds on a single cubic torus gadget `H_u`. -/
theorem torus_gadget_minority_bounds {K u degU : ℕ} (hK_ge : 8 ≤ K) (hdeg : degU < K)
    (A : Finset ℕ)
    (hA_sub : ∀ w ∈ A, w ∈ (Finset.range (4 * K * K)).image fun m => u * (4 * K * K) + m)
    (hA_le : A.card ≤ 2 * K * K)
    (hint_lt :
      let isInA (w : ℕ) : Bool := decide (w ∈ A)
      let rowCut (r : ℕ) : ℕ :=
        ((List.range K).filter fun c =>
          isInA (torusVid K u r c 0) != isInA (torusVid K u r c 2)).length +
        ((List.range K).filter fun c =>
          isInA (torusVid K u r c 2) != isInA (torusVid K u r ((c + 1) % K) 0)).length
      let colCut (c : ℕ) : ℕ :=
        ((List.range K).filter fun r =>
          isInA (torusVid K u r c 1) != isInA (torusVid K u r c 3)).length +
        ((List.range K).filter fun r =>
          isInA (torusVid K u r c 3) != isInA (torusVid K u ((r + 1) % K) c 1)).length
      let cdCut : ℕ :=
        ((List.range K).flatMap fun r => (List.range K).filter fun c =>
          isInA (torusVid K u r c 2) != isInA (torusVid K u r c 3)).length
      ((List.range K).map rowCut).sum + ((List.range K).map colCut).sum + cdCut < K / 2) :
    let isInA (w : ℕ) : Bool := decide (w ∈ A)
    let rowCut (r : ℕ) : ℕ :=
      ((List.range K).filter fun c =>
        isInA (torusVid K u r c 0) != isInA (torusVid K u r c 2)).length +
      ((List.range K).filter fun c =>
        isInA (torusVid K u r c 2) != isInA (torusVid K u r ((c + 1) % K) 0)).length
    let colCut (c : ℕ) : ℕ :=
      ((List.range K).filter fun r =>
        isInA (torusVid K u r c 1) != isInA (torusVid K u r c 3)).length +
      ((List.range K).filter fun r =>
        isInA (torusVid K u r c 3) != isInA (torusVid K u ((r + 1) % K) c 1)).length
    let cdCut : ℕ :=
      ((List.range K).flatMap fun r => (List.range K).filter fun c =>
        isInA (torusVid K u r c 2) != isInA (torusVid K u r c 3)).length
    let intCut := ((List.range K).map rowCut).sum + ((List.range K).map colCut).sum + cdCut
    A.card ≤ K * intCut ∧
      (((Finset.range degU).filter fun i => isInA (torusVid K u i i 0) = true).card +
       ((Finset.range degU).filter fun i => isInA (torusVid K u i i 1) = true).card ≤ intCut) := by
  classical
  dsimp only at hint_lt ⊢
  have hK_pos : 0 < K := by omega
  let Hu : Finset ℕ := (Finset.range (4 * K * K)).image fun m => u * (4 * K * K) + m
  let isInA (w : ℕ) : Bool := decide (w ∈ A)
  let rowCut (r : ℕ) : ℕ :=
    ((List.range K).filter fun c =>
      isInA (torusVid K u r c 0) != isInA (torusVid K u r c 2)).length +
    ((List.range K).filter fun c =>
      isInA (torusVid K u r c 2) != isInA (torusVid K u r ((c + 1) % K) 0)).length
  let colCut (c : ℕ) : ℕ :=
    ((List.range K).filter fun r =>
      isInA (torusVid K u r c 1) != isInA (torusVid K u r c 3)).length +
    ((List.range K).filter fun r =>
      isInA (torusVid K u r c 3) != isInA (torusVid K u ((r + 1) % K) c 1)).length
  let cdCut : ℕ :=
    ((List.range K).flatMap fun r => (List.range K).filter fun c =>
      isInA (torusVid K u r c 2) != isInA (torusVid K u r c 3)).length
  let intCut := ((List.range K).map rowCut).sum + ((List.range K).map colCut).sum + cdCut
  -- Classify rows and columns as full (in A), empty (outside A), or split
  let rowFull (r : ℕ) : Prop :=
    ∀ c < K, isInA (torusVid K u r c 0) = true ∧ isInA (torusVid K u r c 2) = true
  let rowEmpty (r : ℕ) : Prop :=
    ∀ c < K, isInA (torusVid K u r c 0) = false ∧ isInA (torusVid K u r c 2) = false
  let colFull (c : ℕ) : Prop :=
    ∀ r < K, isInA (torusVid K u r c 1) = true ∧ isInA (torusVid K u r c 3) = true
  let colEmpty (c : ℕ) : Prop :=
    ∀ r < K, isInA (torusVid K u r c 1) = false ∧ isInA (torusVid K u r c 3) = false
  let fR := ((Finset.range K).filter rowFull).card
  let eR := ((Finset.range K).filter rowEmpty).card
  let sR := ((Finset.range K).filter fun r => ¬ rowFull r ∧ ¬ rowEmpty r).card
  let fC := ((Finset.range K).filter colFull).card
  let eC := ((Finset.range K).filter colEmpty).card
  let sC := ((Finset.range K).filter fun c => ¬ colFull c ∧ ¬ colEmpty c).card
  have hpartR : fR + eR + sR = K := by
    have hdisj1 : Disjoint ((Finset.range K).filter rowFull)
      ((Finset.range K).filter rowEmpty) := by
      rw [Finset.disjoint_left]; intro r hr1 hr2
      have h0 := ((Finset.mem_filter.mp hr1).2 0 hK_pos).1
      have h1 := ((Finset.mem_filter.mp hr2).2 0 hK_pos).1
      rw [h0] at h1; exact Bool.noConfusion h1
    have hdisj2 : Disjoint (((Finset.range K).filter rowFull) ∪ ((Finset.range K).filter rowEmpty))
        ((Finset.range K).filter fun r => ¬ rowFull r ∧ ¬ rowEmpty r) := by
      rw [Finset.disjoint_left]; intro r hr1 hr2
      have hn := (Finset.mem_filter.mp hr2).2
      rcases Finset.mem_union.mp hr1 with h | h
      · exact hn.1 (Finset.mem_filter.mp h).2
      · exact hn.2 (Finset.mem_filter.mp h).2
    have hunion : ((Finset.range K).filter rowFull) ∪ ((Finset.range K).filter rowEmpty) ∪
        ((Finset.range K).filter fun r => ¬ rowFull r ∧
          ¬ rowEmpty r) = Finset.range K := by
      ext r; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
      · intro h; by_cases hf : rowFull r
        · exact Or.inl (Or.inl ⟨h, hf⟩)
        · by_cases he : rowEmpty r
          · exact Or.inl (Or.inr ⟨h, he⟩)
          · exact Or.inr ⟨h, hf, he⟩
    rw [← Finset.card_union_of_disjoint hdisj1, ← Finset.card_union_of_disjoint hdisj2,
      hunion, Finset.card_range]
  have hpartC : fC + eC + sC = K := by
    have hdisj1 : Disjoint ((Finset.range K).filter colFull)
      ((Finset.range K).filter colEmpty) := by
      rw [Finset.disjoint_left]; intro c hc1 hc2
      have h0 := ((Finset.mem_filter.mp hc1).2 0 hK_pos).1
      have h1 := ((Finset.mem_filter.mp hc2).2 0 hK_pos).1
      rw [h0] at h1; exact Bool.noConfusion h1
    have hdisj2 : Disjoint (((Finset.range K).filter colFull) ∪ ((Finset.range K).filter colEmpty))
        ((Finset.range K).filter fun c => ¬ colFull c ∧ ¬ colEmpty c) := by
      rw [Finset.disjoint_left]; intro c hc1 hc2
      have hn := (Finset.mem_filter.mp hc2).2
      rcases Finset.mem_union.mp hc1 with h | h
      · exact hn.1 (Finset.mem_filter.mp h).2
      · exact hn.2 (Finset.mem_filter.mp h).2
    have hunion : ((Finset.range K).filter colFull) ∪ ((Finset.range K).filter colEmpty) ∪
        ((Finset.range K).filter fun c => ¬ colFull c ∧
          ¬ colEmpty c) = Finset.range K := by
      ext c; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
      · intro h; by_cases hf : colFull c
        · exact Or.inl (Or.inl ⟨h, hf⟩)
        · by_cases he : colEmpty c
          · exact Or.inl (Or.inr ⟨h, he⟩)
          · exact Or.inr ⟨h, hf, he⟩
    rw [← Finset.card_union_of_disjoint hdisj1, ← Finset.card_union_of_disjoint hdisj2,
      hunion, Finset.card_range]
  have hsR_bound : 2 * sR ≤ ((List.range K).map (rowCut)).sum := by
    have hsum : ((List.range K).map (rowCut)).sum =
      ∑ r ∈ Finset.range K, rowCut r := by
      rw [sum_range_eq_list_sum]
    rw [hsum]
    have hge2 : ∀ r ∈ (Finset.range K).filter (fun r => ¬ rowFull r ∧
      ¬ rowEmpty r), 2 ≤ rowCut r := by
      intro r hr
      obtain ⟨hnotF, hnotE⟩ := (Finset.mem_filter.mp hr).2
      have h1 : ∃ c < K, isInA (torusVid K u r c 0) = false ∨
        isInA (torusVid K u r c 2) = false := by
        by_contra h; push Not at h
        exact hnotF fun c hc => ⟨Bool.eq_true_of_not_eq_false (h c hc).1,
          Bool.eq_true_of_not_eq_false (h c hc).2⟩
      have h2 : ∃ c < K, isInA (torusVid K u r c 0) = true ∨
        isInA (torusVid K u r c 2) = true := by
        by_contra h; push Not at h
        exact hnotE fun c hc => ⟨Bool.eq_false_of_not_eq_true (h c hc).1,
          Bool.eq_false_of_not_eq_true (h c hc).2⟩
      let A := fun k => if k % 2 =
        0 then isInA (torusVid K u r (k / 2) 0) else isInA (torusVid K u r (k / 2) 2)
      have hA1 : ∃ c < K, A (2 * c) = true ∨ A (2 * c + 1) = true := by
        obtain ⟨c, hc, h | h⟩ := h2
        · exact ⟨c, hc, Or.inl (by simp [A, h])⟩
        · exact ⟨c, hc, Or.inr (by simp [A, show (2 * c + 1) % 2 =
          1 by omega, show (2 * c + 1) / 2 = c by omega, h])⟩
      have hA2 : ∃ c < K, A (2 * c) = false ∨ A (2 * c + 1) = false := by
        obtain ⟨c, hc, h | h⟩ := h1
        · exact ⟨c, hc, Or.inl (by simp [A, h])⟩
        · exact ⟨c, hc, Or.inr (by simp [A, show (2 * c + 1) % 2 =
          1 by omega, show (2 * c + 1) / 2 = c by omega, h])⟩
      have hcut := cycle_cut_ge_two (by omega) A hA1 hA2
      have hEq : rowCut r =
          ((List.range K).filter fun c => A (2 * c) != A (2 * c + 1)).length +
          ((List.range K).filter fun c => A (2 * c + 1) != A (2 * ((c +
            1) % K))).length := by
        simp only [rowCut, A]; congr 2 <;> refine List.filter_congr fun c _ => ?_ <;>
          simp [show (2 * c + 1) % 2 = 1 by omega, show (2 * c + 1) / 2 = c by omega]
      omega
    calc
      2 * sR = ∑ _ ∈ (Finset.range K).filter (fun r => ¬ rowFull r ∧
        ¬ rowEmpty r), 2 := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ r ∈ (Finset.range K).filter (fun r => ¬ rowFull r ∧
        ¬ rowEmpty r), rowCut r :=
        Finset.sum_le_sum hge2
      _ ≤ ∑ r ∈ Finset.range K, rowCut r :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have hsC_bound : 2 * sC ≤ ((List.range K).map (colCut)).sum := by
    have hsum : ((List.range K).map (colCut)).sum =
      ∑ c ∈ Finset.range K, colCut c := by
      rw [sum_range_eq_list_sum]
    rw [hsum]
    have hge2 : ∀ c ∈ (Finset.range K).filter (fun c => ¬ colFull c ∧
      ¬ colEmpty c), 2 ≤ colCut c := by
      intro c hc
      obtain ⟨hnotF, hnotE⟩ := (Finset.mem_filter.mp hc).2
      have h1 : ∃ r < K, isInA (torusVid K u r c 1) = false ∨
        isInA (torusVid K u r c 3) = false := by
        by_contra h; push Not at h
        exact hnotF fun r hr => ⟨Bool.eq_true_of_not_eq_false (h r hr).1,
          Bool.eq_true_of_not_eq_false (h r hr).2⟩
      have h2 : ∃ r < K, isInA (torusVid K u r c 1) = true ∨
        isInA (torusVid K u r c 3) = true := by
        by_contra h; push Not at h
        exact hnotE fun r hr => ⟨Bool.eq_false_of_not_eq_true (h r hr).1,
          Bool.eq_false_of_not_eq_true (h r hr).2⟩
      let A := fun k => if k % 2 =
        0 then isInA (torusVid K u (k / 2) c 1) else isInA (torusVid K u (k / 2) c 3)
      have hA1 : ∃ r < K, A (2 * r) = true ∨ A (2 * r + 1) = true := by
        obtain ⟨r, hr, h | h⟩ := h2
        · exact ⟨r, hr, Or.inl (by simp [A, h])⟩
        · exact ⟨r, hr, Or.inr (by simp [A, show (2 * r + 1) % 2 =
          1 by omega, show (2 * r + 1) / 2 = r by omega, h])⟩
      have hA2 : ∃ r < K, A (2 * r) = false ∨ A (2 * r + 1) = false := by
        obtain ⟨r, hr, h | h⟩ := h1
        · exact ⟨r, hr, Or.inl (by simp [A, h])⟩
        · exact ⟨r, hr, Or.inr (by simp [A, show (2 * r + 1) % 2 =
          1 by omega, show (2 * r + 1) / 2 = r by omega, h])⟩
      have hcut := cycle_cut_ge_two (by omega) A hA1 hA2
      have hEq : colCut c =
          ((List.range K).filter fun r => A (2 * r) != A (2 * r + 1)).length +
          ((List.range K).filter fun r => A (2 * r + 1) != A (2 * ((r +
            1) % K))).length := by
        simp only [colCut, A]; congr 2 <;> refine List.filter_congr fun r _ => ?_ <;>
          simp [show (2 * r + 1) % 2 = 1 by omega, show (2 * r + 1) / 2 = r by omega]
      omega
    calc
      2 * sC = ∑ _ ∈ (Finset.range K).filter (fun c => ¬ colFull c ∧
        ¬ colEmpty c), 2 := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ c ∈ (Finset.range K).filter (fun c => ¬ colFull c ∧
        ¬ colEmpty c), colCut c :=
        Finset.sum_le_sum hge2
      _ ≤ ∑ c ∈ Finset.range K, colCut c :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have hcd_fe : fR * eC ≤ cdCut ∧ eR * fC ≤ cdCut := by
    have hprod_le : ∀ (P1 P2 : ℕ → Prop) [DecidablePred P1] [DecidablePred P2],
        (∀ r < K, ∀ c < K, P1 r → P2 c →
          (isInA (torusVid K u r c 2) != isInA (torusVid K u r c 3)) = true) →
        ((Finset.range K).filter P1).card * ((Finset.range K).filter P2).card ≤
          cdCut := by
      intro P1 P2 _ _ hP
      rw [← Finset.card_product]
      have hcd_eq : cdCut =
          ((List.range K).flatMap fun r =>
            ((List.range K).filter fun c =>
              isInA (torusVid K u r c 2) != isInA (torusVid K u r c 3)).map fun c => (r,
                c)).length := by
        unfold cdCut
        rw [List.length_flatMap, List.length_flatMap]
        congr 1; refine List.map_congr_left fun r _ => by simp
      rw [hcd_eq]
      have hnd_cd : ((List.range K).flatMap fun r =>
          ((List.range K).filter fun c =>
            isInA (torusVid K u r c 2) != isInA (torusVid K u r c 3)).map fun c => (r,
              c)).Nodup := by
        rw [List.nodup_flatMap]
        refine ⟨fun r _ => (List.nodup_range.filter _).map (fun _ _ h => (Prod.mk.inj h).2), ?_⟩
        rw [List.pairwise_iff_getElem]
        intro i j hi hj hij p hp1 hp2
        simp only [List.mem_map, List.mem_filter, List.getElem_range] at hp1 hp2
        obtain ⟨_, _, rfl⟩ := hp1; obtain ⟨_, _, h2⟩ := hp2
        have := (Prod.mk.inj h2).1; omega
      rw [← List.toFinset_card_of_nodup hnd_cd]
      refine Finset.card_le_card fun ⟨r, c⟩ hrc => ?_
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_range] at hrc
      simp only [List.mem_toFinset, List.mem_flatMap, List.mem_map, List.mem_filter,
        List.mem_range, Prod.mk.injEq]
      exact ⟨r, hrc.1.1, c, ⟨hrc.2.1, hP r hrc.1.1 c hrc.2.1 hrc.1.2 hrc.2.2⟩, rfl, rfl⟩
    refine ⟨hprod_le rowFull colEmpty fun r hr c hc h1 h2 => by simp [(h1 c hc).2,
      (h2 r hr).2],
            hprod_le rowEmpty colFull fun r hr c hc h1 h2 => by simp [(h1 c hc).2,
              (h2 r hr).2]⟩
  -- Prove `fR = 0 ∧ fC = 0`!
  have hcd_lt : cdCut < K / 2 := by
    have : (List.map rowCut (List.range K)).sum + (List.map colCut (List.range K)).sum + cdCut <
        K / 2 := hint_lt
    omega
  have hsR_lt : 2 * sR < K / 2 := by
    have : (List.map rowCut (List.range K)).sum + (List.map colCut (List.range K)).sum + cdCut <
        K / 2 := hint_lt
    omega
  have hsC_lt : 2 * sC < K / 2 := by
    have : (List.map rowCut (List.range K)).sum + (List.map colCut (List.range K)).sum + cdCut <
        K / 2 := hint_lt
    omega
  have hfR_zero : fR = 0 ∧ fC = 0 := by
    by_contra hne0
    have hboth : 0 < fR ∧ 0 < fC := by
      by_cases hfR : 0 < fR
      · have heC_lt : eC < K / 2 := by
          have : 1 * eC ≤ fR * eC := Nat.mul_le_mul_right eC hfR
          omega
        have : 0 < fC := by omega
        exact ⟨hfR, this⟩
      · have hfC : 0 < fC := by omega
        have heR_lt : eR < K / 2 := by
          have : 1 * eR ≤ eR * fC := by have := Nat.mul_le_mul_left eR hfC; linarith
          omega
        have : 0 < fR := by omega
        exact ⟨this, hfC⟩
    have heC_lt : eC < K / 2 := by
      have := Nat.mul_le_mul_right eC hboth.1; omega
    have hfC_big : K / 4 < fC := by omega
    have heR_le1 : eR ≤ 1 := by
      by_contra h2
      have : 2 * (K / 4 + 1) ≤ eR * fC := Nat.mul_le_mul (by omega) (by omega)
      omega
    have hfR_big : K / 4 < fR := by omega
    have heC_le1 : eC ≤ 1 := by
      by_contra h2
      have : (K / 4 + 1) * 2 ≤ fR * eC := Nat.mul_le_mul (by omega) (by omega)
      omega
    -- Now count vertices in A: at least `2 * K * fR + 2 * K * fC > 2 * K * K`!
    let rowVerts := ((Finset.range K).filter rowFull).biUnion fun r =>
      (Finset.range K).biUnion fun c => {torusVid K u r c 0, torusVid K u r c 2}
    let colVerts := ((Finset.range K).filter colFull).biUnion fun c =>
      (Finset.range K).biUnion fun r => {torusVid K u r c 1, torusVid K u r c 3}
    have hdisj_rc : Disjoint rowVerts colVerts := by
      rw [Finset.disjoint_left]; intro w hw1 hw2
      simp only [rowVerts, colVerts, Finset.mem_biUnion, Finset.mem_filter,
        Finset.mem_range,
        Finset.mem_insert, Finset.mem_singleton] at hw1 hw2
      obtain ⟨r1, ⟨hr1, _⟩, c1, hc1, rfl | rfl⟩ := hw1 <;>
        obtain ⟨c2, ⟨hc2, _⟩, r2, hr2, h2 | h2⟩ := hw2 <;>
        (have := (torusVid_injective hK_pos hr1 hc1 (by omega) hr2 hc2 (by omega) h2).2.2.2; omega)
    have hsub_A : rowVerts ∪ colVerts ⊆ A := by
      intro w hw
      simp only [Finset.mem_union, rowVerts, colVerts, Finset.mem_biUnion,
        Finset.mem_filter, Finset.mem_range, Finset.mem_insert,
          Finset.mem_singleton] at hw
      rcases hw with ⟨r, ⟨hr, hrf⟩, c, hc, rfl | rfl⟩ | ⟨c, ⟨hc, hcf⟩, r, hr, rfl | rfl⟩
      · exact of_decide_eq_true (hrf c hc).1
      · exact of_decide_eq_true (hrf c hc).2
      · exact of_decide_eq_true (hcf r hr).1
      · exact of_decide_eq_true (hcf r hr).2
    have hrow_card : rowVerts.card = 2 * K * fR := by
      rw [Finset.card_biUnion]
      · have hper : ∀ r ∈ (Finset.range K).filter rowFull,
            ((Finset.range K).biUnion fun c => {torusVid K u r c 0,
              torusVid K u r c 2}).card = 2 * K := by
          intro r hr
          have hr' := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
          rw [Finset.card_biUnion]
          · have h2 : ∀ c ∈ Finset.range K, ({torusVid K u r c 0,
            torusVid K u r c 2} : Finset ℕ).card = 2 := by
              intro c hc
              exact Finset.card_pair fun h => by
                have := (torusVid_injective hK_pos hr' (Finset.mem_range.mp hc) (by omega)
                  hr' (Finset.mem_range.mp hc) (by omega) h).2.2.2; omega
            rw [Finset.sum_congr rfl h2, Finset.sum_const, Finset.card_range,
              smul_eq_mul]; ring
          · intro c1 hc1 c2 hc2 hne
            change Disjoint _ _; rw [Finset.disjoint_left]; intro w hw1 hw2
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw1 hw2
            rcases hw1 with rfl | rfl <;> rcases hw2 with h | h <;>
              exact hne (torusVid_injective hK_pos hr' (Finset.mem_range.mp hc1)
                (by omega)
                hr' (Finset.mem_range.mp hc2) (by omega) h).2.2.1
        rw [Finset.sum_congr rfl hper, Finset.sum_const, smul_eq_mul, mul_comm]
      · intro r1 hr1 r2 hr2 hne
        change Disjoint _ _; rw [Finset.disjoint_left]; intro w hw1 hw2
        have hr1' := Finset.mem_range.mp (Finset.mem_filter.mp hr1).1
        have hr2' := Finset.mem_range.mp (Finset.mem_filter.mp hr2).1
        simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_insert,
          Finset.mem_singleton] at hw1 hw2
        obtain ⟨c1, hc1, rfl | rfl⟩ := hw1 <;> obtain ⟨c2, hc2, h | h⟩ := hw2 <;>
          exact hne (torusVid_injective hK_pos hr1' hc1 (by omega) hr2' hc2 (by omega) h).2.1
    have hcol_card : colVerts.card = 2 * K * fC := by
      rw [Finset.card_biUnion]
      · have hper : ∀ c ∈ (Finset.range K).filter colFull,
            ((Finset.range K).biUnion fun r => {torusVid K u r c 1,
              torusVid K u r c 3}).card = 2 * K := by
          intro c hc
          have hc' := Finset.mem_range.mp (Finset.mem_filter.mp hc).1
          rw [Finset.card_biUnion]
          · have h2 : ∀ r ∈ Finset.range K, ({torusVid K u r c 1,
            torusVid K u r c 3} : Finset ℕ).card = 2 := by
              intro r hr
              exact Finset.card_pair fun h => by
                have := (torusVid_injective hK_pos (Finset.mem_range.mp hr) hc' (by omega)
                  (Finset.mem_range.mp hr) hc' (by omega) h).2.2.2; omega
            rw [Finset.sum_congr rfl h2, Finset.sum_const, Finset.card_range,
              smul_eq_mul]; ring
          · intro r1 hr1 r2 hr2 hne
            change Disjoint _ _; rw [Finset.disjoint_left]; intro w hw1 hw2
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw1 hw2
            rcases hw1 with rfl | rfl <;> rcases hw2 with h | h <;>
              exact hne (torusVid_injective hK_pos (Finset.mem_range.mp hr1) hc' (by omega)
                (Finset.mem_range.mp hr2) hc' (by omega) h).2.1
        rw [Finset.sum_congr rfl hper, Finset.sum_const, smul_eq_mul, mul_comm]
      · intro c1 hc1 c2 hc2 hne
        change Disjoint _ _; rw [Finset.disjoint_left]; intro w hw1 hw2
        have hc1' := Finset.mem_range.mp (Finset.mem_filter.mp hc1).1
        have hc2' := Finset.mem_range.mp (Finset.mem_filter.mp hc2).1
        simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_insert,
          Finset.mem_singleton] at hw1 hw2
        obtain ⟨r1, hr1, rfl | rfl⟩ := hw1 <;> obtain ⟨r2, hr2, h | h⟩ := hw2 <;>
          exact hne (torusVid_injective hK_pos hr1 hc1' (by omega) hr2 hc2' (by omega) h).2.2.1
    have hcard_big := Finset.card_le_card hsub_A
    rw [Finset.card_union_of_disjoint hdisj_rc, hrow_card, hcol_card] at hcard_big
    have hsum_gt : K < fR + fC := by omega
    have hmul_gt : 2 * K * (K + 1) ≤ 2 * K * (fR + fC) := Nat.mul_le_mul_left (2 * K) hsum_gt
    have hlin : 2 * K * (fR + fC) = 2 * K * fR + 2 * K * fC := by ring
    have hlt_k : 2 * K * K < 2 * K * (K + 1) := by nlinarith
    omega
  -- Since fR = 0 and fC = 0, every vertex of A lies in a split row or split column!
  have hA_sub_split : A ⊆
      (((Finset.range K).filter fun r => ¬ rowFull r ∧ ¬ rowEmpty r).biUnion fun r =>
        (Finset.range K).biUnion fun c => {torusVid K u r c 0, torusVid K u r c 2}) ∪
      (((Finset.range K).filter fun c => ¬ colFull c ∧ ¬ colEmpty c).biUnion fun c =>
        (Finset.range K).biUnion fun r => {torusVid K u r c 1, torusVid K u r c 3}) := by
    intro w hw
    have hwH : w ∈ Hu := hA_sub w hw
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hwH
    rw [Finset.mem_range] at hm
    set t := m % 4; set q1 := m / 4; set c := q1 % K; set r := q1 / K
    have ht : t < 4 := Nat.mod_lt _ (by omega)
    have hc : c < K := Nat.mod_lt _ hK_pos
    have hr : r < K := by
      have hq1 : q1 < K * K := Nat.div_lt_of_lt_mul (by linarith : m < 4 * (K * K))
      exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hq1)
    have hm_eq : u * (4 * K * K) + m = torusVid K u r c t := by
      unfold torusVid
      have h1 : m = q1 * 4 + t := by omega
      have h2 : q1 = r * K + c := by
        dsimp only [r, c]
        have := Nat.div_add_mod q1 K; rw [Nat.mul_comm] at this; exact this.symm
      rw [h1, h2]; ring
    rw [hm_eq] at hw ⊢
    have hwA : isInA (torusVid K u r c t) = true := decide_eq_true hw
    have ht4 : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by omega
    rcases ht4 with h | h | h | h
    · rw [h] at hwA ⊢
      rw [Finset.mem_union]; left
      have hnotF : ¬ rowFull r := fun h => by
        have : r ∈ (Finset.range K).filter rowFull :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr, h⟩
        have := Finset.card_pos.mpr ⟨r, this⟩; omega
      have hnotE : ¬ rowEmpty r := fun h => by
        have := (h c hc).1; rw [hwA] at this; exact Bool.noConfusion this
      exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr,
        hnotF, hnotE⟩,
        Finset.mem_biUnion.mpr ⟨c, Finset.mem_range.mpr hc, by simp⟩⟩
    · rw [h] at hwA ⊢
      rw [Finset.mem_union]; right
      have hnotF : ¬ colFull c := fun h => by
        have : c ∈ (Finset.range K).filter colFull :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hc, h⟩
        have := Finset.card_pos.mpr ⟨c, this⟩; omega
      have hnotE : ¬ colEmpty c := fun h => by
        have := (h r hr).1; rw [hwA] at this; exact Bool.noConfusion this
      exact Finset.mem_biUnion.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hc,
        hnotF, hnotE⟩,
        Finset.mem_biUnion.mpr ⟨r, Finset.mem_range.mpr hr, by simp⟩⟩
    · rw [h] at hwA ⊢
      rw [Finset.mem_union]; left
      have hnotF : ¬ rowFull r := fun h => by
        have : r ∈ (Finset.range K).filter rowFull :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr, h⟩
        have := Finset.card_pos.mpr ⟨r, this⟩; omega
      have hnotE : ¬ rowEmpty r := fun h => by
        have := (h c hc).2; rw [hwA] at this; exact Bool.noConfusion this
      exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr,
        hnotF, hnotE⟩,
        Finset.mem_biUnion.mpr ⟨c, Finset.mem_range.mpr hc, by simp⟩⟩
    · rw [h] at hwA ⊢
      rw [Finset.mem_union]; right
      have hnotF : ¬ colFull c := fun h => by
        have : c ∈ (Finset.range K).filter colFull :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hc, h⟩
        have := Finset.card_pos.mpr ⟨c, this⟩; omega
      have hnotE : ¬ colEmpty c := fun h => by
        have := (h r hr).2; rw [hwA] at this; exact Bool.noConfusion this
      exact Finset.mem_biUnion.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hc,
        hnotF, hnotE⟩,
        Finset.mem_biUnion.mpr ⟨r, Finset.mem_range.mpr hr, by simp⟩⟩
  have hA_card : (A).card ≤ K * intCut := by
    have h1 := Finset.card_le_card hA_sub_split
    have h2 := Finset.card_union_le
      (((Finset.range K).filter fun r => ¬ rowFull r ∧ ¬ rowEmpty r).biUnion fun r =>
        (Finset.range K).biUnion fun c => {torusVid K u r c 0, torusVid K u r c 2})
      (((Finset.range K).filter fun c => ¬ colFull c ∧ ¬ colEmpty c).biUnion fun c =>
        (Finset.range K).biUnion fun r => {torusVid K u r c 1, torusVid K u r c 3})
    have h3 : (((Finset.range K).filter fun r => ¬ rowFull r ∧
      ¬ rowEmpty r).biUnion fun r =>
        (Finset.range K).biUnion fun c => {torusVid K u r c 0, torusVid K u r c 2}).card ≤
          2 * K * sR := by
      refine (Finset.card_biUnion_le).trans ?_
      have : ∀ r ∈ (Finset.range K).filter (fun r => ¬ rowFull r ∧ ¬ rowEmpty r),
          ((Finset.range K).biUnion fun c => ({torusVid K u r c 0,
            torusVid K u r c 2} : Finset ℕ)).card ≤ 2 * K := fun r _ => by
        refine (Finset.card_biUnion_le).trans ?_
        calc
          ∑ c ∈ Finset.range K, ({torusVid K u r c 0, torusVid K u r c 2} : Finset ℕ).card
              ≤ ∑ _ ∈ Finset.range K, 2 := Finset.sum_le_sum fun _ _ => Finset.card_le_two
          _ = 2 * K := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]; ring
      calc
        ∑ r ∈ (Finset.range K).filter (fun r => ¬ rowFull r ∧ ¬ rowEmpty r),
            ((Finset.range K).biUnion fun c => ({torusVid K u r c 0,
              torusVid K u r c 2} : Finset ℕ)).card
            ≤ ∑ _ ∈ (Finset.range K).filter (fun r => ¬ rowFull r ∧
              ¬ rowEmpty r), 2 * K :=
          Finset.sum_le_sum this
        _ = 2 * K * sR := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have h4 : (((Finset.range K).filter fun c => ¬ colFull c ∧
      ¬ colEmpty c).biUnion fun c =>
        (Finset.range K).biUnion fun r => {torusVid K u r c 1, torusVid K u r c 3}).card ≤
          2 * K * sC := by
      refine (Finset.card_biUnion_le).trans ?_
      have : ∀ c ∈ (Finset.range K).filter (fun c => ¬ colFull c ∧ ¬ colEmpty c),
          ((Finset.range K).biUnion fun r => ({torusVid K u r c 1,
            torusVid K u r c 3} : Finset ℕ)).card ≤ 2 * K := fun c _ => by
        refine (Finset.card_biUnion_le).trans ?_
        calc
          ∑ r ∈ Finset.range K, ({torusVid K u r c 1, torusVid K u r c 3} : Finset ℕ).card
              ≤ ∑ _ ∈ Finset.range K, 2 := Finset.sum_le_sum fun _ _ => Finset.card_le_two
          _ = 2 * K := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]; ring
      calc
        ∑ c ∈ (Finset.range K).filter (fun c => ¬ colFull c ∧ ¬ colEmpty c),
            ((Finset.range K).biUnion fun r => ({torusVid K u r c 1,
              torusVid K u r c 3} : Finset ℕ)).card
            ≤ ∑ _ ∈ (Finset.range K).filter (fun c => ¬ colFull c ∧
              ¬ colEmpty c), 2 * K :=
          Finset.sum_le_sum this
        _ = 2 * K * sC := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have h5 : 2 * sR + 2 * sC ≤ intCut := by omega
    nlinarith
  have hports_le :
      ((Finset.range degU).filter fun i => isInA (torusVid K u i i 0) =
        true).card +
      ((Finset.range degU).filter fun i => isInA (torusVid K u i i 1) =
        true).card ≤ intCut := by
    have hpa : ((Finset.range degU).filter fun i => isInA (torusVid K u i i 0) =
      true).card ≤ sR := by
      refine Finset.card_le_card fun i hi => ?_
      simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
      have hiK : i < K := hi.1.trans (hdeg)
      refine ⟨hiK, fun hF => ?_, fun hE => ?_⟩
      · have := Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hiK,
        hF⟩⟩; omega
      · have := (hE i hiK).1; rw [hi.2] at this; exact Bool.noConfusion this
    have hpb : ((Finset.range degU).filter fun i => isInA (torusVid K u i i 1) =
      true).card ≤ sC := by
      refine Finset.card_le_card fun i hi => ?_
      simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
      have hiK : i < K := hi.1.trans (hdeg)
      refine ⟨hiK, fun hF => ?_, fun hE => ?_⟩
      · have := Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hiK,
        hF⟩⟩; omega
      · have := (hE i hiK).1; rw [hi.2] at this; exact Bool.noConfusion this
    omega
  exact ⟨hA_card, hports_le⟩

end PaperLib.Complexity.MinBisection
