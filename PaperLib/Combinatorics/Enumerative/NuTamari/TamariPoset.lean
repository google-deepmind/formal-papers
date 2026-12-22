module

public import PaperLib.Combinatorics.Enumerative.NuTamari.Path

import Mathlib.Algebra.BigOperators.Fin

/-!
# Classical $\nu$-Rotations and the $\nu$-Tamari Poset

Following Préville-Ratelle and Viennot (*Transactions of the American Mathematical Society* 369
(2017), 5219–5239), given a base lattice path $\nu = (\nu_0, \dots, \nu_n)$ from $(0, 0)$ to
$(m, n)$ with $m = \sum_{i=0}^n \nu_i$, the *$\nu$-Tamari poset* $\mathrm{Tam}_\nu$ orders
$\nu$-paths by the reflexive transitive closure of classical $\nu$-rotations. At any valley at
height $r < n$ (where $\mu_r \ge 1$), rotating $\mu$ exchanges the final East step in row $r$ with
the shortest nonempty subpath immediately following it of total $\nu$-elevation $0$, equivalently
transferring one East step from row $r$ to the first higher row $s > r$ whose row-end
$\nu$-altitude returns at or below that of row $r$.

This module develops the path-combinatorial theory of $\mathrm{Tam}_\nu$:

- **$\nu$-altitudes and step $\nu$-elevations (`PaperLib.Combinatorics.nuAltitude`,
  `PaperLib.Combinatorics.nuElevation`,
  `PaperLib.Combinatorics.nuAltitude_vertex_toLatticePath`,
  `PaperLib.Combinatorics.nuAltitude_vertex_sub_toLatticePath`)**: defines the horizontal distance
  $\mathrm{alt}_\nu(x, y) = S_{y+1}(\nu) - x$ to $\nu$ and the step-level $\nu$-elevation of
  East--North words, proving that subpath $\nu$-elevations along `μ.toLatticePath` compute
  endpoint differences of `nuAltitude`.
- **Excursion returns, East-step transfers, and $\nu$-rotations (`PaperLib.Combinatorics.nuEndAlt`,
  `PaperLib.Combinatorics.nuExcursionEndRow`,
  `PaperLib.Combinatorics.nuExcursionReturnEastOffset`,
  `PaperLib.Combinatorics.NuPath.transferStep`, `PaperLib.Combinatorics.NuPath.nuRotate`,
  `PaperLib.Combinatorics.NuPath.toLatticePath_steps_nuRotate`)**: defines row-end $\nu$-altitudes
  and minimal return coordinates, constructs general East-step transfers with unique-index recovery
  `NuPath.transferStep_inj_indices`, defines classical $\nu$-rotation `NuPath.nuRotate`, proves
  strict `NuDyck` increase, and establishes the step-word decomposition `A E B C ↦ A B E C`.
- **The $\nu$-Tamari poset, bounded order, and covering relations
  (`PaperLib.Combinatorics.NuPath.NuRotationStep`, `PaperLib.Combinatorics.NuPath.NuTamariLE`,
  `PaperLib.Combinatorics.NuTamari`, `PaperLib.Combinatorics.NuTamari.instBoundedOrder`,
  `PaperLib.Combinatorics.NuTamari.covBy_iff`)**: constructs the finite bounded poset `NuTamari ν`
  with $\bot = \nu$ and $\top = 1^\nu$, and proves via prefix-sum telescoping that covering
  relations `x ⋖ y` in `NuTamari ν` are precisely single $\nu$-rotations.

## Main declarations

- `PaperLib.Combinatorics.nuAltitude`, `PaperLib.Combinatorics.nuElevation`,
  `PaperLib.Combinatorics.nuAltitude_vertex_toLatticePath`,
  `PaperLib.Combinatorics.nuAltitude_vertex_sub_toLatticePath`: horizontal $\nu$-altitude and
  step-word $\nu$-elevation along `NuPath.toLatticePath`.
- `PaperLib.Combinatorics.nuEndAlt`, `PaperLib.Combinatorics.nuExcursionEndRow`,
  `PaperLib.Combinatorics.nuExcursionReturnEastOffset`: row-end $\nu$-altitudes and minimal
  excursion return row and horizontal offset.
- `PaperLib.Combinatorics.NuPath.transferStep`,
  `PaperLib.Combinatorics.NuPath.transferStep_inj_indices`,
  `PaperLib.Combinatorics.NuPath.nuRotate`, `PaperLib.Combinatorics.NuPath.nuDyck_lt_nuRotate`,
  `PaperLib.Combinatorics.NuPath.toLatticePath_steps_nuRotate`: East-step transfer, classical
  $\nu$-rotation, and excursion swap characterization.
- `PaperLib.Combinatorics.NuPath.NuRotationStep`, `PaperLib.Combinatorics.NuPath.NuTamariLE`,
  `PaperLib.Combinatorics.NuTamari`, `PaperLib.Combinatorics.NuTamari.instPartialOrder`,
  `PaperLib.Combinatorics.NuTamari.instBoundedOrder`,
  `PaperLib.Combinatorics.NuTamari.toNuDyckOrderHom`,
  `PaperLib.Combinatorics.NuTamari.covBy_iff`: the $\nu$-Tamari bounded poset and its covering
  relations.

## References

- L.-F. Préville-Ratelle and X. Viennot, *The enumeration of generalized Tamari intervals*,
  Trans. Amer. Math. Soc. **369** (2017), no. 7, 5219–5239, doi:10.1090/tran/7004.
- W. Geyer, *On Tamari lattices*, Discrete Math. **133** (1994), no. 1–3, 99–122,
  doi:10.1016/0012-365x(94)90019-1.
- T. McConville, *Lattice structure of Grid–Tamari orders*, J. Combin. Theory Ser. A **148**
  (2017), 27–56, doi:10.1016/j.jcta.2016.12.001.
* Cesar Ceballos, Clément Chenevière, *On linear intervals in the alt $ν$-Tamari lattices*,
  arXiv:2305.02250 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Combinatorics

open Finset

/-! ### Private Helpers -/

section Helpers

private lemma prefixSum_succ_fin {n : ℕ} (v : Fin (n + 1) → ℕ) (k : Fin n) :
    TauCeti.prefixSum (k.val + 2) v = TauCeti.prefixSum (k.val + 1) v + v k.succ := by
  rw [TauCeti.prefixSum_succ (show k.val + 1 < n + 1 by omega)]; rfl

private lemma val_le_prefixSum {n : ℕ} (v : Fin (n + 1) → ℕ) (i : Fin (n + 1)) :
    v i ≤ TauCeti.prefixSum (i.val + 1) v := by
  rw [TauCeti.prefixSum_succ i.isLt]; exact Nat.le_add_left _ _

private lemma list_getElem_congr_idx {α : Type*} {l : List α} {i j : ℕ} (hij : i = j)
    (hi : i < l.length) : l[i]'hi = l[j]'(hij ▸ hi) := by subst hij; rfl

private lemma prefixSum_sub_eq_filter_Ico {n : ℕ} (v : Fin (n + 1) → ℕ) {r s : Fin (n + 1)}
    (hrs : r ≤ s) :
    TauCeti.prefixSum (s.val + 1) v =
      TauCeti.prefixSum (r.val + 1) v + ∑ k : Fin n with r.val ≤ k.val ∧
          k.val < s.val, v k.succ := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Fin.le_def.mp hrs)
  induction d generalizing s with
  | zero =>
    have hsr : s = r := Fin.ext (by omega)
    have hempty : (Finset.univ.filter fun k : Fin n ↦ r.val ≤ k.val ∧ k.val < s.val) = ∅ := by
      ext k; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
      intro _; have : s.val = r.val := congrArg Fin.val hsr; omega
    rw [hempty, Finset.sum_empty, add_zero, hsr]
  | succ d ih =>
    let s₀ : Fin (n + 1) := ⟨r.val + d, by have := s.isLt; omega⟩
    let k₀ : Fin n := ⟨r.val + d, by have := s.isLt; omega⟩
    have hih := ih (s := s₀) (Fin.le_def.mpr (by simp [s₀])) rfl
    have hfilt : (Finset.univ.filter fun k : Fin n ↦ r.val ≤ k.val ∧ k.val < s.val) =
        insert k₀ (Finset.univ.filter fun k : Fin n ↦ r.val ≤ k.val ∧ k.val < s₀.val) := by
      ext k; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff, s₀, k₀]; omega
    rw [hfilt, Finset.sum_insert (by simp [s₀, k₀]),
      show s.val + 1 = k₀.val + 2 by simp [k₀]; omega, prefixSum_succ_fin,
      show k₀.val + 1 = s₀.val + 1 by simp [s₀, k₀], hih]
    omega

private lemma stepsOfRowList_append (l₁ l₂ : List ℕ) (hl₁ : l₁ ≠ []) (hl₂ : l₂ ≠ []) :
    stepsOfRowList (l₁ ++ l₂) = stepsOfRowList l₁ ++ true :: stepsOfRowList l₂ := by
  match l₁, l₂ with
  | [], _ => exact (hl₁ rfl).elim
  | _, [] => exact (hl₂ rfl).elim
  | [a], b :: t => rw [List.singleton_append, stepsOfRowList_cons_cons, stepsOfRowList_singleton]
  | a :: b :: t, c :: u =>
    have hih := stepsOfRowList_append (b :: t) (c :: u) (List.cons_ne_nil _ _) hl₂
    calc stepsOfRowList ((a :: b :: t) ++ c :: u)
      _ = List.replicate a false ++ true :: stepsOfRowList ((b :: t) ++ c :: u) :=
          stepsOfRowList_cons_cons a b (t ++ c :: u)
      _ = List.replicate a false ++ true ::
            (stepsOfRowList (b :: t) ++ true :: stepsOfRowList (c :: u)) := by rw [hih]
      _ = stepsOfRowList (a :: b :: t) ++ true :: stepsOfRowList (c :: u) := by
          rw [stepsOfRowList_cons_cons]; simp only [List.append_assoc, List.cons_append]

private lemma stepsOfRowList_cons_add (a b : ℕ) (t : List ℕ) :
    stepsOfRowList ((a + b) :: t) = List.replicate a false ++ stepsOfRowList (b :: t) := by
  cases t with
  | nil => rw [stepsOfRowList_singleton, stepsOfRowList_singleton, List.replicate_add]
  | cons c u =>
    rw [stepsOfRowList_cons_cons, stepsOfRowList_cons_cons, List.replicate_add, List.append_assoc]

private lemma stepsOfRowList_append_singleton_add (l : List ℕ) (a b : ℕ) :
    stepsOfRowList (l ++ [a + b]) = stepsOfRowList (l ++ [a]) ++ List.replicate b false := by
  cases l with
  | nil =>
    rw [List.nil_append, List.nil_append, stepsOfRowList_singleton, stepsOfRowList_singleton,
      List.replicate_add]
  | cons x xs =>
    have hne1 : xs ++ [a + b] ≠ [] := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
    have hne2 : xs ++ [a] ≠ [] := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
    calc stepsOfRowList ((x :: xs) ++ [a + b])
      _ = stepsOfRowList [x] ++ true :: stepsOfRowList (xs ++ [a + b]) :=
          stepsOfRowList_append [x] (xs ++ [a + b]) (List.cons_ne_nil _ _) hne1
      _ = stepsOfRowList [x] ++ true ::
            (stepsOfRowList (xs ++ [a]) ++ List.replicate b false) := by
          rw [stepsOfRowList_append_singleton_add xs a b]
      _ = (stepsOfRowList [x] ++ true :: stepsOfRowList (xs ++ [a])) ++
            List.replicate b false := by simp only [List.append_assoc, List.cons_append]
      _ = stepsOfRowList ((x :: xs) ++ [a]) ++ List.replicate b false := by
          rw [← stepsOfRowList_append [x] (xs ++ [a]) (List.cons_ne_nil _ _) hne2]; rfl

private lemma stepsOfRowList_split_mid (l₁ : List ℕ) (d e : ℕ) (l₂ : List ℕ) :
    stepsOfRowList (l₁ ++ [d]) ++ stepsOfRowList (e :: l₂) =
      stepsOfRowList (l₁ ++ (d + e) :: l₂) := by
  cases l₂ with
  | nil => rw [stepsOfRowList_singleton, ← stepsOfRowList_append_singleton_add]
  | cons x xs =>
    have hne : l₁ ++ [d + e] ≠ [] := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
    rw [stepsOfRowList_cons_cons, ← List.append_assoc, ← stepsOfRowList_append_singleton_add,
      ← stepsOfRowList_append (l₁ ++ [d + e]) (x :: xs) hne (List.cons_ne_nil _ _),
      List.append_assoc, List.singleton_append]

private lemma sum_ofFn_prefix {n m : ℕ} (hm : m ≤ n + 1) (f : Fin (n + 1) → ℕ) :
    (List.ofFn (fun i : Fin m ↦ f ⟨i.val, lt_of_lt_of_le i.isLt hm⟩)).sum =
      TauCeti.prefixSum m f := by rw [List.sum_ofFn, TauCeti.prefixSum_eq_sum_castLE hm]; rfl

private lemma vertex_fst_le_prefixSum {n : ℕ} {ν : Fin (n + 1) → ℕ} (μ : NuPath ν)
    {j : Fin (n + 1)} {x : ℤ} (hx : (x, (j.val : ℤ)) ∈ μ.toLatticePath.vertices) :
    x ≤ ((TauCeti.prefixSum (j.val + 1) μ.rowSteps : ℕ) : ℤ) := by
  have hle := vertex_fst_le_card_filter μ.toLatticePath hx
  have hcard : (Finset.univ.filter fun t : Fin (NuPath.eastCount ν) ↦
      μ.toLatticePath.eastHeight t ≤ (j.val : ℤ)).card =
      TauCeti.prefixSum (j.val + 1) μ.rowSteps := by
    rw [← card_filter_eastHeight_le]
    congr 2; funext i; rw [card_filter_eastHeight_eq, μ.count_eastHeights_toLatticePath i]
  omega

end Helpers

/-! ### $\nu$-Altitudes and Step $\nu$-Elevations -/

section Altitudes

/-- Classical $\nu$-altitude (horizontal distance) of a lattice point `(x, y)` relative to `ν`:
the signed horizontal offset `TauCeti.prefixSum (y + 1) ν - x` to the rightmost point of `ν` at
height `y`. -/
@[expose]
def nuAltitude {n : ℕ} (ν : Fin (n + 1) → ℕ) (x : ℤ) (y : ℕ) : ℤ :=
  ((TauCeti.prefixSum (y + 1) ν : ℕ) : ℤ) - x

/-- Definitional expansion of `nuAltitude`. -/
theorem nuAltitude_def {n : ℕ} (ν : Fin (n + 1) → ℕ) (x : ℤ) (y : ℕ) :
    nuAltitude ν x y = ((TauCeti.prefixSum (y + 1) ν : ℕ) : ℤ) - x := rfl

/-- At the origin `(0, 0)`, `nuAltitude ν 0 0` equals `ν 0`. -/
@[simp, grind =] theorem nuAltitude_zero {n : ℕ} (ν : Fin (n + 1) → ℕ) :
    nuAltitude ν 0 0 = (ν 0 : ℤ) := by
  rw [nuAltitude_def, sub_zero, TauCeti.prefixSum_succ (Nat.zero_lt_succ _),
    TauCeti.prefixSum_zero, zero_add]
  rfl

/-- Any point `(x, y)` lying weakly left of `ν` has nonnegative `nuAltitude`. -/
theorem nuAltitude_nonneg_of_le {n : ℕ} (ν : Fin (n + 1) → ℕ) {x : ℤ} {y : ℕ}
    (hx : x ≤ ((TauCeti.prefixSum (y + 1) ν : ℕ) : ℤ)) : 0 ≤ nuAltitude ν x y := by
  rw [nuAltitude_def]; omega

/-- Advancing `x` by one East step decreases `nuAltitude` by `1`. -/
theorem nuAltitude_add_one_left {n : ℕ} (ν : Fin (n + 1) → ℕ) (x : ℤ) (y : ℕ) :
    nuAltitude ν (x + 1) y = nuAltitude ν x y - 1 := by
  rw [nuAltitude_def, nuAltitude_def]; omega

/-- Advancing `y` by one North step adds `ν ⟨y, hy⟩.succ` (if `y < n`) to `nuAltitude`. -/
theorem nuAltitude_succ {n : ℕ} (ν : Fin (n + 1) → ℕ) (x : ℤ) (y : ℕ) :
    nuAltitude ν x (y + 1) =
      nuAltitude ν x y + if h : y < n then (ν (⟨y, h⟩ : Fin n).succ : ℤ) else 0 := by
  rw [nuAltitude_def, nuAltitude_def]
  by_cases hy : y < n
  · rw [dite_eq_left hy]
    have hps := prefixSum_succ_fin ν ⟨y, hy⟩
    dsimp only at hps
    rw [hps]; push_cast; omega
  · rw [dite_eq_right hy, TauCeti.prefixSum_of_le (by omega), TauCeti.prefixSum_of_le (by omega),
      add_zero]

/-- Step-level $\nu$-elevation of an East--North word `s : List Bool` starting at height `r`:
each East step (`false`) contributes `-1`, and a North step (`true`) at height `r < n` contributes
`ν ⟨r, hr⟩.succ`. -/
@[expose]
def nuElevation {n : ℕ} (ν : Fin (n + 1) → ℕ) : ℕ → List Bool → ℤ
  | _, [] => 0
  | r, false :: s => -1 + nuElevation ν r s
  | r, true :: s =>
    (if h : r < n then (ν (⟨r, h⟩ : Fin n).succ : ℤ) else 0) + nuElevation ν (r + 1) s

/-- Definitional expansion of `nuElevation`. -/
theorem nuElevation_def {n : ℕ} (ν : Fin (n + 1) → ℕ) (r : ℕ) (s : List Bool) :
    nuElevation ν r s = match s with
      | [] => 0
      | false :: t => -1 + nuElevation ν r t
      | true :: t =>
        (if h : r < n then (ν (⟨r, h⟩ : Fin n).succ : ℤ) else 0) + nuElevation ν (r + 1) t := by
  cases s with | nil => rfl | cons b _ => cases b <;> rfl

@[simp, grind =] theorem nuElevation_nil {n : ℕ} (ν : Fin (n + 1) → ℕ) (r : ℕ) :
    nuElevation ν r [] = 0 := rfl

@[simp, grind =] theorem nuElevation_cons_false {n : ℕ} (ν : Fin (n + 1) → ℕ) (r : ℕ)
    (s : List Bool) :
    nuElevation ν r (false :: s) = -1 + nuElevation ν r s := rfl

@[simp, grind =] theorem nuElevation_cons_true {n : ℕ} (ν : Fin (n + 1) → ℕ) (r : ℕ)
    (s : List Bool) :
    nuElevation ν r (true :: s) =
      (if h : r < n then (ν (⟨r, h⟩ : Fin n).succ : ℤ) else 0) + nuElevation ν (r + 1) s := rfl

@[simp, grind =] theorem nuElevation_append {n : ℕ} (ν : Fin (n + 1) → ℕ) (r : ℕ)
    (s₁ s₂ : List Bool) :
    nuElevation ν r (s₁ ++ s₂) =
      nuElevation ν r s₁ + nuElevation ν (r + s₁.count true) s₂ := by
  induction s₁ generalizing r with
  | nil => simp
  | cons b s₁ ih =>
    cases b
    · simp only [List.cons_append, nuElevation_cons_false,
        List.count_cons_of_ne (by decide : false ≠ true), ih]; omega
    · simp only [List.cons_append, nuElevation_cons_true, List.count_cons_self, ih,
        show r + (s₁.count true + 1) = (r + 1) + s₁.count true by omega]; omega

/-- Following step sequence `s` from `(x, r)` shifts `nuAltitude ν` by `nuElevation ν r s`. -/
theorem nuAltitude_add_endPoint {n : ℕ} (ν : Fin (n + 1) → ℕ) (x : ℤ) (r : ℕ) (s : List Bool) :
    nuAltitude ν (x + (s.count false : ℤ)) (r + s.count true) =
      nuAltitude ν x r + nuElevation ν r s := by
  induction s generalizing x r with
  | nil => simp
  | cons b s ih =>
    cases b
    · simp only [List.count_cons_self, List.count_cons_of_ne (by decide : false ≠ true),
        nuElevation_cons_false]
      rw [show x + ((s.count false + 1 : ℕ) : ℤ) = (x + 1) + (s.count false : ℤ) by
          push_cast; omega,
        ih (x + 1) r, nuAltitude_add_one_left]; omega
    · simp only [List.count_cons_of_ne (by decide : true ≠ false), List.count_cons_self,
        nuElevation_cons_true]
      rw [show r + (s.count true + 1) = (r + 1) + s.count true by omega,
        ih x (r + 1), nuAltitude_succ]; omega

/-- Along the vertices of `μ.toLatticePath`, `nuAltitude ν` equals `ν 0` plus the `nuElevation ν 0`
of the corresponding prefix of `μ.toLatticePath.steps`. -/
theorem nuAltitude_vertex_toLatticePath {n : ℕ} {ν : Fin (n + 1) → ℕ} (μ : NuPath ν) (k : ℕ) :
    nuAltitude ν (μ.toLatticePath.vertex k).1 (μ.toLatticePath.vertex k).2.toNat =
      (ν 0 : ℤ) + nuElevation ν 0 (μ.toLatticePath.steps.take k) := by
  have h1 : (μ.toLatticePath.vertex k).1 =
      0 + ((μ.toLatticePath.steps.take k).count false : ℤ) := by
    rw [μ.toLatticePath.vertex_def, PaperLib.CylindricPartition.endPoint_def]
  have h2 : (μ.toLatticePath.vertex k).2.toNat =
      0 + (μ.toLatticePath.steps.take k).count true := by
    rw [μ.toLatticePath.vertex_def, PaperLib.CylindricPartition.endPoint_def]; dsimp only; omega
  rw [h1, h2, nuAltitude_add_endPoint, nuAltitude_zero]

/-- The $\nu$-elevation of any subpath between vertices `k₁ ≤ k₂` of `μ.toLatticePath` equals the
difference of `nuAltitude ν` at its endpoints. -/
theorem nuAltitude_vertex_sub_toLatticePath {n : ℕ} {ν : Fin (n + 1) → ℕ} (μ : NuPath ν)
    {k₁ k₂ : ℕ} (h12 : k₁ ≤ k₂) :
    nuAltitude ν (μ.toLatticePath.vertex k₂).1 (μ.toLatticePath.vertex k₂).2.toNat -
      nuAltitude ν (μ.toLatticePath.vertex k₁).1 (μ.toLatticePath.vertex k₁).2.toNat =
      nuElevation ν (μ.toLatticePath.vertex k₁).2.toNat
        ((μ.toLatticePath.steps.take k₂).drop k₁) := by
  rw [nuAltitude_vertex_toLatticePath, nuAltitude_vertex_toLatticePath]
  have htake : μ.toLatticePath.steps.take k₂ =
      μ.toLatticePath.steps.take k₁ ++ (μ.toLatticePath.steps.take k₂).drop k₁ := by
    conv_lhs => rw [← List.take_append_drop k₁ (μ.toLatticePath.steps.take k₂)]
    rw [List.take_take, Nat.min_eq_left h12]
  have hr : (μ.toLatticePath.vertex k₁).2.toNat = (μ.toLatticePath.steps.take k₁).count true := by
    rw [μ.toLatticePath.vertex_def, PaperLib.CylindricPartition.endPoint_def]; dsimp only; omega
  conv_lhs => rw [htake, nuElevation_append]
  rw [zero_add, hr]; omega

end Altitudes

/-! ### Excursion Return, East-Step Transfer, and Classical $\nu$-Rotation -/

section ExcursionRotation

/-- Row-end $\nu$-altitude of `μ : NuPath ν` at the right endpoint of row `s : Fin (n + 1)`
(immediately before the `(s + 1)`-th North step, or at `(eastCount ν, n)` when `s = Fin.last n`).
-/
@[expose]
def nuEndAlt {n : ℕ} {ν : Fin (n + 1) → ℕ} (μ : NuPath ν) (s : Fin (n + 1)) : ℤ :=
  nuAltitude ν ((TauCeti.prefixSum (s.val + 1) μ.rowSteps : ℕ) : ℤ) s.val

/-- Definitional expansion of `nuEndAlt`. -/
theorem nuEndAlt_def {n : ℕ} {ν : Fin (n + 1) → ℕ} (μ : NuPath ν) (s : Fin (n + 1)) :
    nuEndAlt μ s = nuAltitude ν ((TauCeti.prefixSum (s.val + 1) μ.rowSteps : ℕ) : ℤ) s.val := rfl

/-- Every row-end $\nu$-altitude of a `NuPath ν` is nonnegative. -/
theorem nuEndAlt_nonneg {n : ℕ} {ν : Fin (n + 1) → ℕ} (μ : NuPath ν) (s : Fin (n + 1)) :
    0 ≤ nuEndAlt μ s :=
  nuAltitude_nonneg_of_le ν (Int.ofNat_le.mpr (μ.prefixSum_le s))

/-- At the top row `Fin.last n`, `nuEndAlt μ (Fin.last n)` vanishes because `μ` and `ν` share the
endpoint `(eastCount ν, n)`. -/
@[simp, grind =] theorem nuEndAlt_last {n : ℕ} {ν : Fin (n + 1) → ℕ} (μ : NuPath ν) :
    nuEndAlt μ (Fin.last n) = 0 := by
  rw [nuEndAlt_def, nuAltitude_def, Fin.val_last, TauCeti.prefixSum_of_le le_rfl,
    TauCeti.prefixSum_of_le le_rfl, μ.sum_eq, sub_self]

/-- Difference of `nuEndAlt` between rows `r ≤ s` decomposes into step-by-step differences
`ν k.succ - μ.rowSteps k.succ`. -/
theorem nuEndAlt_sub_eq {n : ℕ} {ν : Fin (n + 1) → ℕ} (μ : NuPath ν) {r s : Fin (n + 1)}
    (hrs : r ≤ s) :
    nuEndAlt μ s - nuEndAlt μ r =
      ∑ k : Fin n with r.val ≤ k.val ∧
          k.val < s.val, ((ν k.succ : ℤ) - (μ.rowSteps k.succ : ℤ)) := by
  rw [nuEndAlt_def, nuEndAlt_def, nuAltitude_def, nuAltitude_def,
    prefixSum_sub_eq_filter_Ico ν hrs, prefixSum_sub_eq_filter_Ico μ.rowSteps hrs,
    Nat.cast_add, Nat.cast_add, Nat.cast_sum, Nat.cast_sum, Finset.sum_sub_distrib]
  omega

/-- For every `r : Fin n`, `nuEndAlt μ (Fin.last n) ≤ nuEndAlt μ r.castSucc`. -/
theorem nuEndAlt_last_le {n : ℕ} {ν : Fin (n + 1) → ℕ} (μ : NuPath ν) (r : Fin n) :
    nuEndAlt μ (Fin.last n) ≤ nuEndAlt μ r.castSucc := by
  rw [nuEndAlt_last]; exact nuEndAlt_nonneg μ r.castSucc

/-- The excursion return row of `μ` from row `r : Fin n`: the smallest row `s > r` at which
`nuEndAlt μ s ≤ nuEndAlt μ r.castSucc`. -/
@[expose]
def nuExcursionEndRow {n : ℕ} {ν : Fin (n + 1) → ℕ} (μ : NuPath ν) (r : Fin n) : Fin (n + 1) :=
  (Finset.univ.filter fun s : Fin (n + 1) ↦
    r.val < s.val ∧ nuEndAlt μ s ≤ nuEndAlt μ r.castSucc).min'
    ⟨Fin.last n, by
      simp only [mem_filter, mem_univ, true_and, Fin.val_last]
      exact ⟨r.isLt, nuEndAlt_last_le μ r⟩⟩

private lemma nuExcursionEndRow_mem_filter {n : ℕ} {ν : Fin (n + 1) → ℕ} (μ : NuPath ν)
    (r : Fin n) :
    nuExcursionEndRow μ r ∈ Finset.univ.filter fun s : Fin (n + 1) ↦
      r.val < s.val ∧ nuEndAlt μ s ≤ nuEndAlt μ r.castSucc :=
  Finset.min'_mem _ _

/-- `nuExcursionEndRow μ r` lies strictly above `r`. -/
theorem lt_nuExcursionEndRow {n : ℕ} {ν : Fin (n + 1) → ℕ} (μ : NuPath ν) (r : Fin n) :
    r.val < (nuExcursionEndRow μ r).val :=
  (mem_filter.mp (nuExcursionEndRow_mem_filter μ r)).2.1

/-- At `nuExcursionEndRow μ r`, `nuEndAlt` drops to or below its value at `r.castSucc`. -/
theorem nuEndAlt_nuExcursionEndRow_le {n : ℕ} {ν : Fin (n + 1) → ℕ} (μ : NuPath ν) (r : Fin n) :
    nuEndAlt μ (nuExcursionEndRow μ r) ≤ nuEndAlt μ r.castSucc :=
  (mem_filter.mp (nuExcursionEndRow_mem_filter μ r)).2.2

/-- Any row `s > r` with `nuEndAlt μ s ≤ nuEndAlt μ r.castSucc` is at least
`nuExcursionEndRow μ r`. -/
theorem nuExcursionEndRow_le {n : ℕ} {ν : Fin (n + 1) → ℕ} (μ : NuPath ν) (r : Fin n)
    {s : Fin (n + 1)} (hrs : r.val < s.val) (hs : nuEndAlt μ s ≤ nuEndAlt μ r.castSucc) :
    nuExcursionEndRow μ r ≤ s :=
  Finset.min'_le _ s (mem_filter.mpr ⟨mem_univ _, hrs, hs⟩)

/-- Every intermediate row `s` with `r.1 < s.1` and `s < nuExcursionEndRow μ r` has strictly
larger `nuEndAlt` than `r.castSucc`. -/
theorem lt_nuEndAlt_of_lt_nuExcursionEndRow {n : ℕ} {ν : Fin (n + 1) → ℕ} (μ : NuPath ν)
    (r : Fin n) {s : Fin (n + 1)} (hrs : r.val < s.val) (hs : s < nuExcursionEndRow μ r) :
    nuEndAlt μ r.castSucc < nuEndAlt μ s := by
  by_contra hle; push Not at hle
  exact absurd (nuExcursionEndRow_le μ r hrs hle) (not_le_of_gt hs)

/-- Characterization of `nuExcursionEndRow μ r = s`. -/
theorem nuExcursionEndRow_eq_iff {n : ℕ} {ν : Fin (n + 1) → ℕ} (μ : NuPath ν) (r : Fin n)
    {s : Fin (n + 1)} :
    nuExcursionEndRow μ r = s ↔
      r.val < s.val ∧ nuEndAlt μ s ≤ nuEndAlt μ r.castSucc ∧
        ∀ t : Fin (n + 1), r.val < t.val → t < s → nuEndAlt μ r.castSucc < nuEndAlt μ t := by
  constructor
  · rintro rfl
    exact ⟨lt_nuExcursionEndRow μ r, nuEndAlt_nuExcursionEndRow_le μ r,
      fun _ hrt hts ↦ lt_nuEndAlt_of_lt_nuExcursionEndRow μ r hrt hts⟩
  · rintro ⟨hrs, hs, hmin⟩
    refine le_antisymm (nuExcursionEndRow_le μ r hrs hs) ?_
    by_contra hlt; push Not at hlt
    exact absurd (nuEndAlt_nuExcursionEndRow_le μ r)
      (not_le_of_gt (hmin _ (lt_nuExcursionEndRow μ r) hlt))

/-- Number of East steps taken inside row `nuExcursionEndRow μ r` before `nuAltitude ν` returns to
`nuEndAlt μ r.castSucc`. -/
@[expose]
def nuExcursionReturnEastOffset {n : ℕ} {ν : Fin (n + 1) → ℕ} (μ : NuPath ν) (r : Fin n) : ℕ :=
  (nuAltitude ν ((TauCeti.prefixSum (nuExcursionEndRow μ r).val μ.rowSteps : ℕ) : ℤ)
      (nuExcursionEndRow μ r).val - nuEndAlt μ r.castSucc).toNat

private lemma nuExcursionReturnEastOffset_bounds_int {n : ℕ} {ν : Fin (n + 1) → ℕ} (μ : NuPath ν)
    (r : Fin n) :
    let s := nuExcursionEndRow μ r
    let a := nuAltitude ν ((TauCeti.prefixSum s.val μ.rowSteps : ℕ) : ℤ) s.val -
      nuEndAlt μ r.castSucc
    0 ≤ a ∧ a ≤ (μ.rowSteps s : ℤ) := by
  intro s a
  have hrs := lt_nuExcursionEndRow μ r
  let p : Fin n := ⟨s.val - 1, by have := s.isLt; omega⟩
  have hp_eq : p.val + 1 = s.val := by dsimp [p]; omega
  have ha_eq : nuAltitude ν ((TauCeti.prefixSum s.val μ.rowSteps : ℕ) : ℤ) s.val =
      nuEndAlt μ p.castSucc + (ν p.succ : ℤ) := by
    rw [← hp_eq, nuAltitude_succ, dite_eq_left p.isLt, nuEndAlt_def, Fin.val_castSucc]
  have hge : nuEndAlt μ r.castSucc ≤ nuEndAlt μ p.castSucc := by
    by_cases hpr : r.val = p.val
    · rw [show p.castSucc = r.castSucc from Fin.ext (by simp [hpr])]
    · exact le_of_lt (lt_nuEndAlt_of_lt_nuExcursionEndRow μ r
        (by rw [Fin.val_castSucc]; omega) (Fin.lt_def.mpr (by rw [Fin.val_castSucc]; omega)))
  have hend : nuEndAlt μ s =
      nuAltitude ν ((TauCeti.prefixSum s.val μ.rowSteps : ℕ) : ℤ) s.val - (μ.rowSteps s : ℤ) := by
    rw [nuEndAlt_def, nuAltitude_def, nuAltitude_def, TauCeti.prefixSum_succ s.isLt μ.rowSteps]
    simp only [Fin.eta]; push_cast; omega
  have hle_end : nuEndAlt μ s ≤ nuEndAlt μ r.castSucc := nuEndAlt_nuExcursionEndRow_le μ r
  dsimp only [a]; omega

/-- `nuExcursionReturnEastOffset μ r` does not exceed the number of East steps in row
`nuExcursionEndRow μ r`. -/
theorem nuExcursionReturnEastOffset_le {n : ℕ} {ν : Fin (n + 1) → ℕ} (μ : NuPath ν) (r : Fin n) :
    nuExcursionReturnEastOffset μ r ≤ μ.rowSteps (nuExcursionEndRow μ r) := by
  have hb := nuExcursionReturnEastOffset_bounds_int μ r
  rw [nuExcursionReturnEastOffset]; omega

/-- At offset `nuExcursionReturnEastOffset μ r` inside row `nuExcursionEndRow μ r`, `nuAltitude ν`
equals `nuEndAlt μ r.castSucc`. -/
theorem nuAltitude_nuExcursionReturn_eq {n : ℕ} {ν : Fin (n + 1) → ℕ} (μ : NuPath ν) (r : Fin n) :
    nuAltitude ν
        ((TauCeti.prefixSum (nuExcursionEndRow μ r).val μ.rowSteps : ℕ) +
          (nuExcursionReturnEastOffset μ r : ℤ))
        (nuExcursionEndRow μ r).val =
      nuEndAlt μ r.castSucc := by
  have hb := nuExcursionReturnEastOffset_bounds_int μ r
  dsimp only [nuExcursionReturnEastOffset] at hb ⊢
  simp only [nuAltitude_def] at hb ⊢
  omega

private lemma prefixSum_transferStepFn {n : ℕ} (v : Fin (n + 1) → ℕ) (r : Fin n)
    (s : Fin (n + 1)) (hrs : r.val < s.val) (hk : 1 ≤ v r.castSucc) (t : ℕ) :
    TauCeti.prefixSum t (fun i ↦ if i = r.castSucc then v r.castSucc - 1
        else if i = s then v s + 1 else v i) =
      if r.val + 1 ≤ t ∧ t ≤ s.val then TauCeti.prefixSum t v - 1 else TauCeti.prefixSum t v := by
  have hr_ne_s : r.castSucc ≠ s := Fin.ne_of_val_ne (by rw [Fin.val_castSucc]; omega)
  have hfn : ∀ i : Fin (n + 1),
      ((if i = r.castSucc then v r.castSucc - 1 else if i = s then v s + 1 else v i : ℕ) : ℤ) =
        (v i : ℤ) + (if i = s then (1 : ℤ) else 0) -
          (if i = r.castSucc then (1 : ℤ) else 0) := by
    intro i
    by_cases h1 : i = r.castSucc
    · subst h1; simp only [↓reduceIte, hr_ne_s]; omega
    · by_cases h2 : i = s
      · subst h2; simp only [h1, ↓reduceIte]; omega
      · simp only [h1, h2, ite_false]; omega
  set filt : Finset (Fin (n + 1)) := Finset.univ.filter fun i : Fin (n + 1) ↦ i.val < t
  have hz : ((TauCeti.prefixSum t (fun i ↦ if i = r.castSucc then v r.castSucc - 1
        else if i = s then v s + 1 else v i) : ℕ) : ℤ) =
      ((TauCeti.prefixSum t v : ℕ) : ℤ) + (if s ∈ filt then (1 : ℤ) else 0) -
        (if r.castSucc ∈ filt then (1 : ℤ) else 0) := by
    rw [TauCeti.prefixSum_def, TauCeti.prefixSum_def, Nat.cast_sum, Nat.cast_sum]
    simp only [hfn, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq']
    rfl
  have hs_mem : s ∈ filt ↔ s.val < t := by simp [filt]
  have hr_mem : r.castSucc ∈ filt ↔ r.val < t := by simp [filt]
  by_cases hmid : r.val + 1 ≤ t ∧ t ≤ s.val
  · rw [ite_eq_right (fun h ↦ by have := hs_mem.mp h; omega),
      ite_eq_left (hr_mem.mpr (by omega))] at hz
    rw [ite_eq_left hmid]; omega
  · rw [ite_eq_right hmid]
    by_cases hlt : t ≤ r.val
    · rw [ite_eq_right (fun h ↦ by have := hs_mem.mp h; omega),
        ite_eq_right (fun h ↦ by have := hr_mem.mp h; omega)] at hz; omega
    · rw [ite_eq_left (hs_mem.mpr (by omega)), ite_eq_left (hr_mem.mpr (by omega))] at hz; omega

namespace NuPath

/-- Transfer a single East step from row `r.castSucc` (`hk : 1 ≤ μ.rowSteps r.castSucc`) to a
strictly higher row `s` (`hrs : r.1 < s.1`), producing a new `NuPath ν`. -/
@[expose]
def transferStep {n : ℕ} {ν : Fin (n + 1) → ℕ} (μ : NuPath ν) (r : Fin n) (s : Fin (n + 1))
    (hrs : r.val < s.val) (hk : 1 ≤ μ.rowSteps r.castSucc) : NuPath ν where
  rowSteps i :=
    if i = r.castSucc then μ.rowSteps r.castSucc - 1
    else if i = s then μ.rowSteps s + 1
    else μ.rowSteps i
  prefixSum_le j := by
    rw [prefixSum_transferStepFn μ.rowSteps r s hrs hk (j.val + 1)]
    split_ifs <;> [exact (Nat.sub_le _ _).trans (μ.prefixSum_le j); exact μ.prefixSum_le j]
  sum_eq := by
    have h1 := prefixSum_transferStepFn μ.rowSteps r s hrs hk (n + 1)
    have hnot : ¬ (r.val + 1 ≤ n + 1 ∧ n + 1 ≤ s.val) := by have := s.isLt; omega
    rw [ite_eq_right hnot, TauCeti.prefixSum_of_le le_rfl, TauCeti.prefixSum_of_le le_rfl] at h1
    rw [h1, μ.sum_eq]

@[simp, grind =] theorem rowSteps_transferStep {n : ℕ} {ν : Fin (n + 1) → ℕ} (μ : NuPath ν)
    (r : Fin n) (s : Fin (n + 1)) (hrs : r.val < s.val) (hk : 1 ≤ μ.rowSteps r.castSucc)
    (i : Fin (n + 1)) :
    (μ.transferStep r s hrs hk).rowSteps i =
      if i = r.castSucc then μ.rowSteps r.castSucc - 1
      else if i = s then μ.rowSteps s + 1
      else μ.rowSteps i := rfl

/-- Prefix sums of `μ.transferStep r s hrs hk` drop by `1` for `r.1 + 1 ≤ t ≤ s.1` and agree with
`μ` elsewhere. -/
theorem prefixSum_transferStep {n : ℕ} {ν : Fin (n + 1) → ℕ} (μ : NuPath ν) (r : Fin n)
    (s : Fin (n + 1)) (hrs : r.val < s.val) (hk : 1 ≤ μ.rowSteps r.castSucc) (t : ℕ) :
    TauCeti.prefixSum t (μ.transferStep r s hrs hk).rowSteps =
      if r.val + 1 ≤ t ∧ t ≤ s.val then TauCeti.prefixSum t μ.rowSteps - 1
      else TauCeti.prefixSum t μ.rowSteps :=
  prefixSum_transferStepFn μ.rowSteps r s hrs hk t

/-- Every East-step transfer strictly increases the path in the $\nu$-Dyck lattice `NuDyck ν`. -/
theorem nuDyck_lt_transferStep {n : ℕ} {ν : Fin (n + 1) → ℕ} (μ : NuPath ν) (r : Fin n)
    (s : Fin (n + 1)) (hrs : r.val < s.val) (hk : 1 ≤ μ.rowSteps r.castSucc) :
    (⟨μ⟩ : NuDyck ν) < ⟨μ.transferStep r s hrs hk⟩ := by
  refine lt_of_le_of_ne (NuDyck.le_iff.mpr fun j ↦ ?_) (fun heq ↦ ?_)
  · rw [prefixSum_transferStep]; split_ifs <;> [exact Nat.sub_le _ _; exact le_rfl]
  · have hps := congrArg
      (fun x : NuDyck ν ↦ TauCeti.prefixSum (r.val + 1) x.path.rowSteps) heq
    dsimp only at hps
    rw [prefixSum_transferStep, ite_eq_left ⟨le_rfl, hrs⟩] at hps
    have hpos : 1 ≤ TauCeti.prefixSum (r.val + 1) μ.rowSteps :=
      hk.trans (val_le_prefixSum μ.rowSteps r.castSucc)
    omega

/-- Unique valley and return-row recovery: `μ.transferStep r s` uniquely determines both `r` and
`s` from `μ` and the resulting path. -/
theorem transferStep_inj_indices {n : ℕ} {ν : Fin (n + 1) → ℕ} {μ : NuPath ν}
    {r₁ r₂ : Fin n} {s₁ s₂ : Fin (n + 1)} {hrs₁ : r₁.val < s₁.val} {hrs₂ : r₂.val < s₂.val}
    {hk₁ : 1 ≤ μ.rowSteps r₁.castSucc} {hk₂ : 1 ≤ μ.rowSteps r₂.castSucc}
    (heq : μ.transferStep r₁ s₁ hrs₁ hk₁ = μ.transferStep r₂ s₂ hrs₂ hk₂) :
    r₁ = r₂ ∧ s₁ = s₂ := by
  have h1 := congrArg (fun p : NuPath ν ↦ p.rowSteps r₁.castSucc) heq
  rw [rowSteps_transferStep, ite_eq_left rfl, rowSteps_transferStep] at h1
  have hr_eq : r₁ = r₂ := by
    by_contra hne
    have hne_cast : r₁.castSucc ≠ r₂.castSucc := fun h ↦ hne (Fin.ext (by
      have := congrArg Fin.val h; simpa using this))
    rw [ite_eq_right hne_cast] at h1
    split_ifs at h1 with h
    · rw [← h] at h1; omega
    · omega
  subst hr_eq
  have h2 := congrArg (fun p : NuPath ν ↦ p.rowSteps s₁) heq
  have hs1_ne : s₁ ≠ r₁.castSucc := Fin.ne_of_val_ne (by rw [Fin.val_castSucc]; omega)
  rw [rowSteps_transferStep, ite_eq_right hs1_ne, ite_eq_left rfl,
    rowSteps_transferStep, ite_eq_right hs1_ne] at h2
  refine ⟨rfl, ?_⟩
  by_contra hne; rw [ite_eq_right hne] at h2; omega

/-- Step-list decomposition for `μ.transferStep r s hrs hk` splitting row `s` at any offset
`d ≤ μ.rowSteps s`: `μ.toLatticePath.steps = A ++ [false] ++ B ++ C` and
`(μ.transferStep r s hrs hk).toLatticePath.steps = A ++ B ++ [false] ++ C`. -/
theorem toLatticePath_steps_transferStep {n : ℕ} {ν : Fin (n + 1) → ℕ} (μ : NuPath ν)
    (r : Fin n) (s : Fin (n + 1)) (hrs : r.val < s.val) (hk : 1 ≤ μ.rowSteps r.castSucc)
    {d : ℕ} (hd_le : d ≤ μ.rowSteps s) :
    ∃ (A B C : List Bool),
      μ.toLatticePath.steps = A ++ [false] ++ B ++ C ∧
      (μ.transferStep r s hrs hk).toLatticePath.steps = A ++ B ++ [false] ++ C ∧
      (A ++ [false]).count false = TauCeti.prefixSum (r.val + 1) μ.rowSteps ∧
      (A ++ [false]).count true = r.val ∧
      (A ++ [false] ++ B).count false = TauCeti.prefixSum s.val μ.rowSteps + d ∧
      (A ++ [false] ++ B).count true = s.val ∧
      B.head? = some true := by
  let lA0 : List ℕ := List.ofFn (fun i : Fin r.val ↦ μ.rowSteps ⟨i.val, by omega⟩)
  let lA : List ℕ := lA0 ++ [μ.rowSteps r.castSucc - 1]
  let lB0 : List ℕ :=
    List.ofFn (fun i : Fin (s.val - r.val - 1) ↦ μ.rowSteps ⟨i.val + r.val + 1, by omega⟩)
  let lB : List ℕ := lB0 ++ [d]
  let lC1 : List ℕ := List.ofFn (fun i : Fin (n - s.val) ↦ μ.rowSteps ⟨s.val + 1 + i.val, by omega⟩)
  let lC : List ℕ := (μ.rowSteps s - d) :: lC1
  let A : List Bool := stepsOfRowList lA
  let B : List Bool := true :: stepsOfRowList lB
  let C : List Bool := stepsOfRowList lC
  have hlA_eq_pref : lA0 ++ [μ.rowSteps r.castSucc] =
      List.ofFn (fun i : Fin (r.val + 1) ↦ μ.rowSteps ⟨i.val, by omega⟩) := by
    refine List.ext_getElem (by simp [lA0]) fun i hi _ ↦ ?_
    have hi_lt : i < r.val + 1 := by
      simp only [lA0, List.length_append, List.length_ofFn, List.length_singleton] at hi; exact hi
    dsimp only [lA0]; rw [List.getElem_ofFn]
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi_lt) with hir | hir
    · rw [List.getElem_append_left (by simp only [List.length_ofFn]; exact hir), List.getElem_ofFn]
    · subst hir
      rw [List.getElem_append_right (by simp only [List.length_ofFn]; exact le_rfl),
        List.getElem_singleton]; congr 1
  have hlBC_eq : lB0 ++ μ.rowSteps s :: lC1 =
      List.ofFn (fun i : Fin (n - r.val) ↦ μ.rowSteps ⟨r.val + 1 + i.val, by omega⟩) := by
    refine List.ext_getElem (by simp [lB0, lC1]; omega) fun i hi _ ↦ ?_
    simp only [lB0, lC1, List.getElem_append, List.length_ofFn, List.getElem_cons]
    split_ifs <;> simp only [List.getElem_ofFn] <;> congr 1 <;> exact Fin.ext (by dsimp; omega)
  have hofFn_mu : List.ofFn μ.rowSteps = (lA0 ++ [μ.rowSteps r.castSucc]) ++
      (lB0 ++ μ.rowSteps s :: lC1) := by
    rw [hlA_eq_pref, hlBC_eq]
    refine List.ext_getElem (by simp only [List.length_append, List.length_ofFn]; omega)
      fun i hi _ ↦ ?_
    simp only [List.getElem_append, List.length_ofFn, List.getElem_ofFn]
    split_ifs <;> [rfl; (congr 1; exact Fin.ext (by dsimp; omega))]
  have hofFn_rot : List.ofFn (μ.transferStep r s hrs hk).rowSteps =
      lA ++ (lB0 ++ (μ.rowSteps s + 1) :: lC1) := by
    have hlA_len : lA.length = r.val + 1 := by simp [lA, lA0]
    have hlB0_len : lB0.length = s.val - r.val - 1 := by simp [lB0]
    have hlen : (lA ++ (lB0 ++ (μ.rowSteps s + 1) :: lC1)).length = n + 1 := by
      simp [hlA_len, hlB0_len, lC1]; omega
    refine List.ext_getElem (by simpa using hlen.symm) fun i hi _ ↦ ?_
    rw [List.getElem_ofFn, rowSteps_transferStep]
    rcases lt_trichotomy i r.val with hir | hir | hir
    · rw [List.getElem_append_left (by rw [hlA_len]; omega)]
      dsimp only [lA]
      rw [List.getElem_append_left (by simp only [lA0, List.length_ofFn]; exact hir),
        List.getElem_ofFn,
        ite_eq_right (Fin.ne_of_val_ne (by rw [Fin.val_castSucc]; exact hir.ne)),
        ite_eq_right (Fin.ne_of_val_ne (by dsimp; omega))]
    · rw [List.getElem_append_left (by rw [hlA_len]; omega)]
      dsimp only [lA]
      rw [List.getElem_append_right (by simp only [lA0, List.length_ofFn]; exact hir.symm.le),
        List.getElem_singleton, ite_eq_left (Fin.ext (by rw [Fin.val_castSucc]; exact hir))]
    · rw [List.getElem_append_right (by rw [hlA_len]; omega)]
      rcases lt_trichotomy i s.val with his | his | his
      · rw [list_getElem_congr_idx (show i - lA.length = i - (r.val + 1) by rw [hlA_len]),
          List.getElem_append_left (by rw [hlB0_len]; omega)]
        dsimp only [lB0]
        rw [List.getElem_ofFn,
          ite_eq_right (Fin.ne_of_val_ne (by dsimp only; rw [Fin.val_castSucc]; omega)),
          ite_eq_right (Fin.ne_of_val_ne (by dsimp only; omega))]
        congr 1; exact Fin.ext (by dsimp; omega)
      · rw [list_getElem_congr_idx (show i - lA.length = i - (r.val + 1) by rw [hlA_len]),
          List.getElem_append_right (by rw [hlB0_len]; omega),
          list_getElem_congr_idx (show i - (r.val + 1) - lB0.length = 0 by rw [hlB0_len]; omega),
          List.getElem_cons_zero,
          ite_eq_right (Fin.ne_of_val_ne (by dsimp only; rw [Fin.val_castSucc]; omega)),
          ite_eq_left (Fin.ext his)]
      · rw [list_getElem_congr_idx (show i - lA.length = i - (r.val + 1) by rw [hlA_len]),
          List.getElem_append_right (by rw [hlB0_len]; omega),
          list_getElem_congr_idx
            (show i - (r.val + 1) - lB0.length = (i - s.val - 1) + 1 by rw [hlB0_len]; omega),
          List.getElem_cons_succ]
        dsimp only [lC1]
        rw [List.getElem_ofFn,
          ite_eq_right (Fin.ne_of_val_ne (by dsimp only; rw [Fin.val_castSucc]; omega)),
          ite_eq_right (Fin.ne_of_val_ne (by dsimp only; omega))]
        congr 1; exact Fin.ext (by dsimp; omega)
  have hA_false : A ++ [false] = stepsOfRowList (lA0 ++ [μ.rowSteps r.castSucc]) := by
    rw [show [false] = List.replicate 1 false from rfl]
    dsimp only [A, lA]
    rw [← stepsOfRowList_append_singleton_add lA0 (μ.rowSteps r.castSucc - 1) 1,
      show μ.rowSteps r.castSucc - 1 + 1 = μ.rowSteps r.castSucc by omega]
  have hBC_mu : stepsOfRowList lB ++ C = stepsOfRowList (lB0 ++ μ.rowSteps s :: lC1) := by
    dsimp only [C, lB, lC]
    rw [stepsOfRowList_split_mid, show d + (μ.rowSteps s - d) = μ.rowSteps s by omega]
  have hBC_rot : stepsOfRowList lB ++ ([false] ++ C) =
      stepsOfRowList (lB0 ++ (μ.rowSteps s + 1) :: lC1) := by
    have h1 : [false] ++ C = stepsOfRowList ((1 + (μ.rowSteps s - d)) :: lC1) := by
      change List.replicate 1 false ++ stepsOfRowList ((μ.rowSteps s - d) :: lC1) = _
      rw [← stepsOfRowList_cons_add 1 (μ.rowSteps s - d) lC1]
    rw [h1]; dsimp only [lB]
    rw [stepsOfRowList_split_mid, show d + (1 + (μ.rowSteps s - d)) = μ.rowSteps s + 1 by omega]
  have hsteps_mu : μ.toLatticePath.steps = A ++ [false] ++ B ++ C := by
    rw [NuPath.toLatticePath_steps, hofFn_mu, stepsOfRowList_append _ _
        (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _))
        (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)), ← hA_false, ← hBC_mu]
    simp only [B, List.append_assoc, List.cons_append]
  have hsteps_rot : (μ.transferStep r s hrs hk).toLatticePath.steps = A ++ B ++ [false] ++ C := by
    rw [NuPath.toLatticePath_steps, hofFn_rot, stepsOfRowList_append _ _
        (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _))
        (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)), ← hBC_rot]
    dsimp only [A, B, lA]; simp only [List.append_assoc, List.cons_append]
  have hA_cf : (A ++ [false]).count false = TauCeti.prefixSum (r.val + 1) μ.rowSteps := by
    rw [hA_false, count_false_stepsOfRowList, hlA_eq_pref, sum_ofFn_prefix (by omega)]
  have hA_ct : (A ++ [false]).count true = r.val := by
    rw [hA_false, count_true_stepsOfRowList _
        (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)),
      hlA_eq_pref, List.length_ofFn, Nat.add_sub_cancel]
  have hB_cf : (A ++ [false] ++ B).count false = TauCeti.prefixSum s.val μ.rowSteps + d := by
    rw [List.count_append, hA_cf]
    have hBf : B.count false = lB.sum := by
      dsimp only [B]; rw [List.count_cons_of_ne (by decide), count_false_stepsOfRowList]
    have hlB0_sum : lB0.sum =
        TauCeti.prefixSum s.val μ.rowSteps - TauCeti.prefixSum (r.val + 1) μ.rowSteps := by
      have hps_eq : TauCeti.prefixSum s.val μ.rowSteps =
          TauCeti.prefixSum (r.val + 1) μ.rowSteps + lB0.sum := by
        rw [← sum_ofFn_prefix (by omega : s.val ≤ n + 1)]
        have hsplit : List.ofFn (fun i : Fin s.val ↦ μ.rowSteps ⟨i.val, by omega⟩) =
            List.ofFn (fun i : Fin (r.val + 1) ↦ μ.rowSteps ⟨i.val, by omega⟩) ++ lB0 := by
          refine List.ext_getElem (by simp [lB0]; omega) fun i hi _ ↦ ?_
          simp only [lB0, List.getElem_append, List.length_ofFn, List.getElem_ofFn]
          split_ifs <;> [rfl; (congr 1; exact Fin.ext (by dsimp; omega))]
        rw [hsplit, List.sum_append, sum_ofFn_prefix (by omega)]
      omega
    have hps_mono : TauCeti.prefixSum (r.val + 1) μ.rowSteps ≤ TauCeti.prefixSum s.val μ.rowSteps :=
      TauCeti.monotone_prefixSum (fun _ ↦ Nat.zero_le _) hrs
    rw [hBf]; dsimp only [lB]; rw [List.sum_append, List.sum_singleton, hlB0_sum]; omega
  have hB_ct : (A ++ [false] ++ B).count true = s.val := by
    rw [List.count_append, hA_ct]
    have hBt : B.count true = s.val - r.val := by
      dsimp only [B]
      rw [List.count_cons_self, count_true_stepsOfRowList lB
          (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _))]
      simp only [lB, lB0, List.length_append, List.length_ofFn, List.length_singleton]; omega
    omega
  exact ⟨A, B, C, hsteps_mu, hsteps_rot, hA_cf, hA_ct, hB_cf, hB_ct, rfl⟩

/-- Classical $\nu$-rotation of `μ` at the valley `r` (`hk : 1 ≤ μ.rowSteps r.castSucc`),
transferring one East step from row `r.castSucc` to `nuExcursionEndRow μ r`. -/
@[expose]
def nuRotate {n : ℕ} {ν : Fin (n + 1) → ℕ} (μ : NuPath ν) (r : Fin n)
    (hk : 1 ≤ μ.rowSteps r.castSucc) : NuPath ν :=
  μ.transferStep r (nuExcursionEndRow μ r) (lt_nuExcursionEndRow μ r) hk

/-- Definitional expansion of `NuPath.nuRotate`. -/
theorem nuRotate_def {n : ℕ} {ν : Fin (n + 1) → ℕ} (μ : NuPath ν) (r : Fin n)
    (hk : 1 ≤ μ.rowSteps r.castSucc) :
    μ.nuRotate r hk = μ.transferStep r (nuExcursionEndRow μ r) (lt_nuExcursionEndRow μ r) hk := rfl

@[simp, grind =] theorem rowSteps_nuRotate {n : ℕ} {ν : Fin (n + 1) → ℕ} (μ : NuPath ν)
    (r : Fin n) (hk : 1 ≤ μ.rowSteps r.castSucc) (i : Fin (n + 1)) :
    (μ.nuRotate r hk).rowSteps i =
      if i = r.castSucc then μ.rowSteps r.castSucc - 1
      else if i = nuExcursionEndRow μ r then μ.rowSteps (nuExcursionEndRow μ r) + 1
      else μ.rowSteps i := rfl

/-- Prefix sums of `μ.nuRotate r hk`. -/
theorem prefixSum_nuRotate {n : ℕ} {ν : Fin (n + 1) → ℕ} (μ : NuPath ν) (r : Fin n)
    (hk : 1 ≤ μ.rowSteps r.castSucc) (t : ℕ) :
    TauCeti.prefixSum t (μ.nuRotate r hk).rowSteps =
      if r.val + 1 ≤ t ∧ t ≤ (nuExcursionEndRow μ r).val then TauCeti.prefixSum t μ.rowSteps - 1
      else TauCeti.prefixSum t μ.rowSteps :=
  μ.prefixSum_transferStep r (nuExcursionEndRow μ r) (lt_nuExcursionEndRow μ r) hk t

/-- Every classical $\nu$-rotation strictly increases the path in `NuDyck ν`. -/
theorem nuDyck_lt_nuRotate {n : ℕ} {ν : Fin (n + 1) → ℕ} (μ : NuPath ν) (r : Fin n)
    (hk : 1 ≤ μ.rowSteps r.castSucc) :
    (⟨μ⟩ : NuDyck ν) < ⟨μ.nuRotate r hk⟩ :=
  μ.nuDyck_lt_transferStep r (nuExcursionEndRow μ r) (lt_nuExcursionEndRow μ r) hk

/-- Rotating `μ` at distinct valleys `r₁ ≠ r₂` yields distinct $\nu$-paths. -/
theorem nuRotate_inj_row {n : ℕ} {ν : Fin (n + 1) → ℕ} {μ : NuPath ν} {r₁ r₂ : Fin n}
    {hk₁ : 1 ≤ μ.rowSteps r₁.castSucc} {hk₂ : 1 ≤ μ.rowSteps r₂.castSucc}
    (heq : μ.nuRotate r₁ hk₁ = μ.nuRotate r₂ hk₂) : r₁ = r₂ :=
  (transferStep_inj_indices heq).1

/-- Step-word characterization of classical $\nu$-rotation: `μ.toLatticePath.steps` decomposes as
`A ++ [false] ++ B ++ C` and `(μ.nuRotate r hk).toLatticePath.steps` as `A ++ B ++ [false] ++ C`,
exchanging the valley East step `false` at height `r.1` with the shortest nonempty $\nu$-excursion
`B` starting with a North step `true` of total $\nu$-elevation `0`. -/
theorem toLatticePath_steps_nuRotate {n : ℕ} {ν : Fin (n + 1) → ℕ} (μ : NuPath ν) (r : Fin n)
    (hk : 1 ≤ μ.rowSteps r.castSucc) :
    let s := nuExcursionEndRow μ r
    let d := nuExcursionReturnEastOffset μ r
    ∃ (A B C : List Bool),
      μ.toLatticePath.steps = A ++ [false] ++ B ++ C ∧
      (μ.nuRotate r hk).toLatticePath.steps = A ++ B ++ [false] ++ C ∧
      (A ++ [false]).count false = TauCeti.prefixSum (r.val + 1) μ.rowSteps ∧
      (A ++ [false]).count true = r.val ∧
      (A ++ [false] ++ B).count false = TauCeti.prefixSum s.val μ.rowSteps + d ∧
      (A ++ [false] ++ B).count true = s.val ∧
      B.head? = some true ∧
      nuElevation ν r.val B = 0 ∧
      (∀ m : ℕ, 0 < m → m < B.length → 0 < nuElevation ν r.val (B.take m)) := by
  intro s d
  obtain ⟨A, B, C, hsteps_mu, hsteps_rot, hA_cf, hA_ct, hB_cf, hB_ct, hB_head⟩ :=
    μ.toLatticePath_steps_transferStep r s (lt_nuExcursionEndRow μ r) hk
      (nuExcursionReturnEastOffset_le μ r)
  let kp := (A ++ [false]).length
  let kq := (A ++ [false] ++ B).length
  have htake_kp : μ.toLatticePath.steps.take kp = A ++ [false] := by
    rw [hsteps_mu, List.append_assoc (A ++ [false]) B C]; exact List.take_left
  have htake_kq : μ.toLatticePath.steps.take kq = A ++ [false] ++ B := by
    rw [hsteps_mu]; exact List.take_left
  have hkp_vert : μ.toLatticePath.vertex kp =
      (((TauCeti.prefixSum (r.val + 1) μ.rowSteps : ℕ) : ℤ), (r.val : ℤ)) := by
    rw [μ.toLatticePath.vertex_def, htake_kp, PaperLib.CylindricPartition.endPoint_def, hA_cf,
      hA_ct]
    ext <;> dsimp only <;> omega
  have hkq_vert : μ.toLatticePath.vertex kq =
      (((TauCeti.prefixSum s.val μ.rowSteps + d : ℕ) : ℤ), (s.val : ℤ)) := by
    rw [μ.toLatticePath.vertex_def, htake_kq, PaperLib.CylindricPartition.endPoint_def, hB_cf,
      hB_ct]
    ext <;> dsimp only <;> omega
  have helev_B : nuElevation ν r.val B = 0 := by
    have hsub := nuAltitude_vertex_sub_toLatticePath μ (show kp ≤ kq by simp [kp, kq])
    rw [show (μ.toLatticePath.steps.take kq).drop kp = B from htake_kq ▸ List.drop_left,
      hkp_vert, hkq_vert] at hsub
    dsimp only at hsub
    rw [show ((r.val : ℤ)).toNat = r.val by omega, show ((s.val : ℤ)).toNat =
        s.val by omega] at hsub
    have hret := nuAltitude_nuExcursionReturn_eq μ r
    change nuAltitude ν ((TauCeti.prefixSum s.val μ.rowSteps : ℕ) + (d : ℤ)) s.val =
      nuEndAlt μ r.castSucc at hret
    rw [nuEndAlt_def, Fin.val_castSucc] at hret
    push_cast at hsub hret; omega
  refine ⟨A, B, C, hsteps_mu, hsteps_rot, hA_cf, hA_ct, hB_cf, hB_ct, hB_head, helev_B, ?_⟩
  intro m hm0 hmB
  have hlen : kp + m < kq ∧ kq ≤ μ.toLatticePath.steps.length := by
    rw [hsteps_mu]; simp only [kp, kq, List.length_append, List.length_singleton]; omega
  have htake_m : (μ.toLatticePath.steps.take (kp + m)).drop kp = B.take m := by
    have h1 : μ.toLatticePath.steps.take (kp + m) = (A ++ [false]) ++ B.take m := by
      rw [hsteps_mu, List.append_assoc (A ++ [false]) B C, List.take_append,
        List.take_of_length_le (Nat.le_add_right _ _)]
      congr 1
      rw [show kp + m - (A ++ [false]).length = m by dsimp [kp]; omega,
        List.take_append_of_le_length hmB.le]
    rw [h1]; exact List.drop_left
  have hsub := nuAltitude_vertex_sub_toLatticePath μ (show kp ≤ kp + m by omega)
  rw [htake_m, hkp_vert] at hsub
  dsimp only at hsub
  rw [show ((r.val : ℤ)).toNat = r.val by omega] at hsub
  have hk_mem : μ.toLatticePath.vertex (kp + m) ∈ μ.toLatticePath.vertices :=
    μ.toLatticePath.mem_vertices.mpr ⟨kp + m, by omega, rfl⟩
  have hk_snd_ge : (r.val : ℤ) + 1 ≤ (μ.toLatticePath.vertex (kp + m)).2 := by
    have hsucc := μ.toLatticePath.vertex_succ (k := kp) (by omega)
    obtain ⟨bs, hB_eq⟩ : ∃ bs, B = true :: bs := by
      cases B with
      | nil => simp at hB_head
      | cons b bs =>
        simp only [List.head?_cons, Option.some.injEq] at hB_head
        exact ⟨bs, by rw [hB_head]⟩
    have hstep_kp : μ.toLatticePath.steps[kp]'(by omega) = true := by
      have h1 : μ.toLatticePath.steps = (A ++ [false]) ++ true :: (bs ++ C) := by
        rw [hsteps_mu, hB_eq, List.append_assoc (A ++ [false]), List.cons_append]
      simp only [h1, kp, List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero]
    rw [hstep_kp, PaperLib.CylindricPartition.stepDelta_true, hkp_vert] at hsucc
    have hmono := μ.toLatticePath.vertex_mono_snd (show kp + 1 ≤ kp + m by omega)
    rwa [hsucc] at hmono
  have hk_snd_le : (μ.toLatticePath.vertex (kp + m)).2 ≤ (s.val : ℤ) := by
    have hmono := μ.toLatticePath.vertex_mono_snd (show kp + m ≤ kq by omega)
    rwa [hkq_vert] at hmono
  set v := μ.toLatticePath.vertex (kp + m)
  set y := v.2.toNat
  have hy_eq : (y : ℤ) = v.2 := by dsimp only [y]; omega
  by_cases hys : y < s.val
  · let yFin : Fin (n + 1) := ⟨y, by have := s.isLt; omega⟩
    have hy_mem : (v.1, (yFin.val : ℤ)) ∈ μ.toLatticePath.vertices := by
      convert hk_mem using 1; ext <;> [rfl; exact hy_eq.symm]
    have hx_le := vertex_fst_le_prefixSum μ hy_mem
    have hlt_alt : nuEndAlt μ r.castSucc < nuEndAlt μ yFin :=
      lt_nuEndAlt_of_lt_nuExcursionEndRow μ r (by dsimp [yFin]; omega) (Fin.lt_def.mpr hys)
    simp only [nuEndAlt_def, nuAltitude_def, yFin, Fin.val_castSucc] at hx_le hlt_alt hsub
    omega
  · have hy_s : y = s.val := by omega
    have hsum1 := μ.toLatticePath.vertex_fst_add_snd (by omega : kp + m ≤ _)
    change v.1 + v.2 = 0 + 0 + ((kp + m : ℕ) : ℤ) at hsum1
    have hsum2 := μ.toLatticePath.vertex_fst_add_snd hlen.2
    rw [hkq_vert] at hsum2
    have hlt_idx : kp + m < kq := hlen.1
    have hv1_lt : v.1 < ((TauCeti.prefixSum s.val μ.rowSteps + d : ℕ) : ℤ) := by omega
    have hret := nuAltitude_nuExcursionReturn_eq μ r
    change nuAltitude ν ((TauCeti.prefixSum s.val μ.rowSteps : ℕ) + (d : ℤ)) s.val =
      nuEndAlt μ r.castSucc at hret
    rw [hy_s] at hsub
    simp only [nuEndAlt_def, Fin.val_castSucc, nuAltitude_def] at hsub hret
    omega

end NuPath

end ExcursionRotation

/-! ### The $\nu$-Tamari Poset and Bounded Order Structure -/

section NuTamariSec

namespace NuPath

/-- A single classical $\nu$-rotation step `μ → μ'` on `NuPath ν`. -/
@[expose]
def NuRotationStep {n : ℕ} {ν : Fin (n + 1) → ℕ} (μ μ' : NuPath ν) : Prop :=
  ∃ (r : Fin n) (hk : 1 ≤ μ.rowSteps r.castSucc), μ' = μ.nuRotate r hk

/-- Definitional expansion of `NuPath.NuRotationStep`. -/
theorem nuRotationStep_def {n : ℕ} {ν : Fin (n + 1) → ℕ} (μ μ' : NuPath ν) :
    NuRotationStep μ μ' =
      ∃ (r : Fin n) (hk : 1 ≤ μ.rowSteps r.castSucc), μ' = μ.nuRotate r hk := rfl

/-- Characterization of `NuPath.NuRotationStep`. -/
theorem nuRotationStep_iff {n : ℕ} {ν : Fin (n + 1) → ℕ} {μ μ' : NuPath ν} :
    NuRotationStep μ μ' ↔
      ∃ (r : Fin n) (hk : 1 ≤ μ.rowSteps r.castSucc), μ' = μ.nuRotate r hk := Iff.rfl

/-- Every `NuRotationStep` strictly increases the path in `NuDyck ν`. -/
theorem NuRotationStep.nuDyck_lt {n : ℕ} {ν : Fin (n + 1) → ℕ} {μ μ' : NuPath ν}
    (h : NuRotationStep μ μ') : (⟨μ⟩ : NuDyck ν) < ⟨μ'⟩ := by
  rcases h with ⟨r, hk, rfl⟩; exact μ.nuDyck_lt_nuRotate r hk

/-- The $\nu$-Tamari order relation on `NuPath ν`, defined as the reflexive transitive closure of
`NuPath.NuRotationStep`. -/
@[expose]
def NuTamariLE {n : ℕ} {ν : Fin (n + 1) → ℕ} : NuPath ν → NuPath ν → Prop :=
  Relation.ReflTransGen NuRotationStep

/-- Definitional expansion of `NuPath.NuTamariLE`. -/
theorem nuTamariLE_def {n : ℕ} {ν : Fin (n + 1) → ℕ} (μ μ' : NuPath ν) :
    NuTamariLE μ μ' = Relation.ReflTransGen NuRotationStep μ μ' := rfl

namespace NuTamariLE

@[refl] theorem refl {n : ℕ} {ν : Fin (n + 1) → ℕ} (μ : NuPath ν) : NuTamariLE μ μ :=
  Relation.ReflTransGen.refl

@[trans] theorem trans {n : ℕ} {ν : Fin (n + 1) → ℕ} {μ₁ μ₂ μ₃ : NuPath ν}
    (h₁₂ : NuTamariLE μ₁ μ₂) (h₂₃ : NuTamariLE μ₂ μ₃) : NuTamariLE μ₁ μ₃ :=
  Relation.ReflTransGen.trans h₁₂ h₂₃

/-- A single $\nu$-rotation step implies `NuTamariLE`. -/
theorem single {n : ℕ} {ν : Fin (n + 1) → ℕ} {μ μ' : NuPath ν} (h : NuRotationStep μ μ') :
    NuTamariLE μ μ' := Relation.ReflTransGen.single h

/-- Every $\nu$-Tamari inequality holds in the $\nu$-Dyck lattice `NuDyck ν`. -/
theorem nuDyck_le {n : ℕ} {ν : Fin (n + 1) → ℕ} {μ μ' : NuPath ν} (h : NuTamariLE μ μ') :
    (⟨μ⟩ : NuDyck ν) ≤ ⟨μ'⟩ := by
  induction h with
  | refl => exact le_rfl
  | tail _ hstep ih => exact ih.trans (le_of_lt hstep.nuDyck_lt)

/-- Antisymmetry of `NuTamariLE`, inherited from `NuDyck ν`. -/
theorem antisymm {n : ℕ} {ν : Fin (n + 1) → ℕ} {μ₁ μ₂ : NuPath ν}
    (h₁₂ : NuTamariLE μ₁ μ₂) (h₂₁ : NuTamariLE μ₂ μ₁) : μ₁ = μ₂ :=
  congrArg NuDyck.path (le_antisymm h₁₂.nuDyck_le h₂₁.nuDyck_le)

end NuTamariLE

end NuPath

private def prefixBot {n : ℕ} {ν : Fin (n + 1) → ℕ} (μ : NuPath ν) (k : ℕ) (hk : k ≤ n) :
    NuPath ν :=
  NuPath.ofPrefixSum ν
    (fun t ↦ if t ≤ k then TauCeti.prefixSum t μ.rowSteps else TauCeti.prefixSum t ν)
    (by simp)
    (fun j _ ↦ by
      split_ifs with h1 h2
      · exact TauCeti.monotone_prefixSum (fun _ ↦ Nat.zero_le _) (Nat.le_succ j)
      · exact (μ.prefixSum_le_nat j).trans
          (TauCeti.monotone_prefixSum (fun _ ↦ Nat.zero_le _) (Nat.le_succ j))
      · omega
      · exact TauCeti.monotone_prefixSum (fun _ ↦ Nat.zero_le _) (Nat.le_succ j))
    (fun j ↦ by split_ifs <;> [exact μ.prefixSum_le j; exact le_rfl])
    (by rw [ite_eq_right (by omega), TauCeti.prefixSum_of_le le_rfl])

private lemma prefixBot_zero {n : ℕ} {ν : Fin (n + 1) → ℕ} (μ : NuPath ν) :
    prefixBot μ 0 (Nat.zero_le _) = NuPath.bottom ν := by
  refine NuPath.ext_of_prefixSum fun j ↦ ?_
  dsimp only [prefixBot]
  rw [NuPath.prefixSum_ofPrefixSum _ _ _ _ _ _ j.isLt, ite_eq_right (by omega),
    NuPath.prefixSum_bottom]

private lemma prefixBot_last {n : ℕ} {ν : Fin (n + 1) → ℕ} (μ : NuPath ν) :
    prefixBot μ n le_rfl = μ := by
  refine NuPath.ext_of_prefixSum fun j ↦ ?_
  dsimp only [prefixBot]
  rw [NuPath.prefixSum_ofPrefixSum _ _ _ _ _ _ j.isLt]
  split_ifs with h
  · rfl
  · have hj_last : j.val + 1 = n + 1 := by have := j.isLt; omega
    simp only [Nat.succ_eq_add_one] at *
    rw [hj_last, TauCeti.prefixSum_of_le le_rfl, TauCeti.prefixSum_of_le le_rfl, μ.sum_eq]

private lemma prefixBot_step {n : ℕ} {ν : Fin (n + 1) → ℕ} (μ : NuPath ν) (r : Fin n) :
    ∀ (d : ℕ) (cur : NuPath ν),
      TauCeti.prefixSum (r.val + 1) cur.rowSteps -
          TauCeti.prefixSum (r.val + 1) (prefixBot μ (r.val + 1) r.isLt).rowSteps = d →
      TauCeti.prefixSum (r.val + 1) (prefixBot μ (r.val + 1) r.isLt).rowSteps ≤
          TauCeti.prefixSum (r.val + 1) cur.rowSteps →
      (∀ t : ℕ, t ≤ n + 1 → t ≠ r.val + 1 →
        TauCeti.prefixSum t cur.rowSteps =
          TauCeti.prefixSum t (prefixBot μ (r.val + 1) r.isLt).rowSteps) →
      NuPath.NuTamariLE cur (prefixBot μ (r.val + 1) r.isLt) := by
  intro d; induction d with
  | zero =>
    intro cur hd hle hother
    rw [NuPath.ext_of_prefixSum fun j ↦
      if hj : j.val + 1 = r.val + 1 then by rw [hj]; omega else hother (j.val + 1) j.isLt hj]
  | succ d ih =>
    intro cur hd hle hother
    let tgt := prefixBot μ (r.val + 1) r.isLt
    have hps_tgt_r := hother r.val (by have := r.isLt; omega) (by omega)
    have htgt_r : TauCeti.prefixSum r.val tgt.rowSteps = TauCeti.prefixSum r.val μ.rowSteps := by
      dsimp only [tgt, prefixBot]
      rw [NuPath.prefixSum_ofPrefixSum _ _ _ _ _ _ (by have := r.isLt; omega),
        ite_eq_left (by omega)]
    have htgt_r1 : TauCeti.prefixSum (r.val + 1) tgt.rowSteps =
        TauCeti.prefixSum (r.val + 1) μ.rowSteps := by
      dsimp only [tgt, prefixBot]
      rw [NuPath.prefixSum_ofPrefixSum _ _ _ _ _ _ (by have := r.isLt; omega), ite_eq_left le_rfl]
    have hle' : TauCeti.prefixSum (r.val + 1) μ.rowSteps ≤
        TauCeti.prefixSum (r.val + 1) cur.rowSteps :=
      htgt_r1 ▸ hle
    have hd' : TauCeti.prefixSum (r.val + 1) cur.rowSteps -
        TauCeti.prefixSum (r.val + 1) μ.rowSteps = d + 1 := htgt_r1 ▸ hd
    have hk : 1 ≤ cur.rowSteps r.castSucc := by
      have hcur_r : TauCeti.prefixSum r.val cur.rowSteps = TauCeti.prefixSum r.val μ.rowSteps :=
        hps_tgt_r.trans htgt_r
      have hsucc := TauCeti.prefixSum_succ (show r.val < n + 1 by omega) cur.rowSteps
      change TauCeti.prefixSum (r.val + 1) cur.rowSteps =
        TauCeti.prefixSum r.val cur.rowSteps + cur.rowSteps r.castSucc at hsucc
      have hmono : TauCeti.prefixSum r.val μ.rowSteps ≤ TauCeti.prefixSum (r.val + 1) μ.rowSteps :=
        TauCeti.monotone_prefixSum (fun _ ↦ Nat.zero_le _) (Nat.le_succ r.val)
      omega
    have hps_cur_r2 : TauCeti.prefixSum (r.val + 2) cur.rowSteps =
        TauCeti.prefixSum (r.val + 2) ν := by
      have h1 := hother (r.val + 2) (by have := r.isLt; omega) (by omega)
      dsimp only [tgt, prefixBot] at h1
      rwa [NuPath.prefixSum_ofPrefixSum _ _ _ _ _ _ (by have := r.isLt; omega),
        ite_eq_right (by omega)] at h1
    have hend_le : nuEndAlt cur r.succ ≤ nuEndAlt cur r.castSucc := by
      rw [nuEndAlt_def, nuEndAlt_def, nuAltitude_def, nuAltitude_def, Fin.val_succ,
        Fin.val_castSucc, show r.val + 1 + 1 = r.val + 2 from rfl, hps_cur_r2, sub_self]
      exact Int.sub_nonneg_of_le (Int.ofNat_le.mpr (cur.prefixSum_le r.castSucc))
    have hexc : nuExcursionEndRow cur r = r.succ :=
      (nuExcursionEndRow_eq_iff cur r).mpr
        ⟨by simp, hend_le, fun _ _ hts ↦ by rw [Fin.lt_def, Fin.val_succ] at hts; omega⟩
    let cur' := cur.nuRotate r hk
    have hcur'_sub : TauCeti.prefixSum (r.val + 1) cur'.rowSteps =
        TauCeti.prefixSum (r.val + 1) cur.rowSteps - 1 := by
      dsimp only [cur']; rw [NuPath.prefixSum_nuRotate, hexc, ite_eq_left ⟨le_rfl, by simp⟩]
    exact NuPath.NuTamariLE.trans (NuPath.NuTamariLE.single ⟨r, hk, rfl⟩)
      (ih cur' (by rw [htgt_r1]; omega) (by rw [htgt_r1]; omega) fun t ht hne ↦ by
        dsimp only [cur']
        rw [NuPath.prefixSum_nuRotate, hexc, ite_eq_right (by rw [Fin.val_succ]; omega)]
        exact hother t ht hne)

/-- Every `μ : NuPath ν` lies above `NuPath.bottom ν` in `NuPath.NuTamariLE`. -/
theorem NuPath.NuTamariLE.bottom_le {n : ℕ} (ν : Fin (n + 1) → ℕ) (μ : NuPath ν) :
    NuPath.NuTamariLE (NuPath.bottom ν) μ := by
  have hchain : ∀ k (hk : k ≤ n), NuPath.NuTamariLE (NuPath.bottom ν) (prefixBot μ k hk) := by
    intro k; induction k with
    | zero => intro hk; rw [prefixBot_zero]
    | succ k ih =>
      intro hk; let r : Fin n := ⟨k, hk⟩
      refine (ih (Nat.le_of_lt hk)).trans (prefixBot_step μ r _ _ rfl ?_ ?_)
      · dsimp only [prefixBot, r]
        rw [NuPath.prefixSum_ofPrefixSum _ _ _ _ _ _ (by omega),
          NuPath.prefixSum_ofPrefixSum _ _ _ _ _ _ (by omega),
          ite_eq_left le_rfl, ite_eq_right (by omega)]
        exact μ.prefixSum_le_nat (k + 1)
      · intro t ht hne; dsimp only [prefixBot, r] at hne ⊢
        rw [NuPath.prefixSum_ofPrefixSum _ _ _ _ _ _ ht,
          NuPath.prefixSum_ofPrefixSum _ _ _ _ _ _ ht]
        split_ifs with h1 h2 <;> [rfl; omega; exact (hne (by omega)).elim; rfl]
  simpa [prefixBot_last] using hchain n le_rfl

private def areaSum {n : ℕ} {ν : Fin (n + 1) → ℕ} (μ : NuPath ν) : ℕ :=
  ∑ j : Fin (n + 1), TauCeti.prefixSum (j.val + 1) μ.rowSteps

private lemma exists_row_pos_of_ne_top {n : ℕ} {ν : Fin (n + 1) → ℕ} {μ : NuPath ν}
    (hne : μ ≠ NuPath.top ν) : ∃ r : Fin n, 1 ≤ μ.rowSteps r.castSucc := by
  by_contra hnone; push Not at hnone; apply hne; ext i
  rw [NuPath.rowSteps_top]
  by_cases hi : i = Fin.last n
  · subst hi; rw [ite_eq_left rfl]
    have hsum := μ.sum_rowSteps; rw [Fin.sum_univ_castSucc] at hsum
    have h0 : ∑ r : Fin n, μ.rowSteps r.castSucc = 0 :=
      Finset.sum_eq_zero fun r _ ↦ by have := hnone r; omega
    omega
  · rw [ite_eq_right hi]
    have hi_lt : i.val < n := by
      have := i.isLt
      have : i.val ≠ n := fun h ↦ hi (Fin.ext (by rw [Fin.val_last]; exact h))
      omega
    have hle0 := hnone ⟨i.val, hi_lt⟩
    rw [show (⟨i.val, hi_lt⟩ : Fin n).castSucc = i from Fin.ext rfl] at hle0; omega

private lemma areaSum_lt_of_nuDyck_lt {n : ℕ} {ν : Fin (n + 1) → ℕ} {μ₁ μ₂ : NuPath ν}
    (hlt : (⟨μ₁⟩ : NuDyck ν) < ⟨μ₂⟩) : areaSum μ₂ < areaSum μ₁ := by
  refine Finset.sum_lt_sum (fun j _ ↦ hlt.le j) ?_
  by_contra hnone; push Not at hnone
  exact hlt.ne (NuDyck.ext (NuPath.ext_of_prefixSum fun j ↦
    le_antisymm (hnone j (mem_univ _)) (hlt.le j)))

/-- Every `μ : NuPath ν` lies below `NuPath.top ν` in `NuPath.NuTamariLE`. -/
theorem NuPath.NuTamariLE.le_top {n : ℕ} (ν : Fin (n + 1) → ℕ) (μ : NuPath ν) :
    NuPath.NuTamariLE μ (NuPath.top ν) := by
  have haux : ∀ m (μ : NuPath ν), areaSum μ = m → NuPath.NuTamariLE μ (NuPath.top ν) := by
    intro m; induction m using Nat.strongRecOn with
    | ind m ih =>
      intro μ hm
      by_cases htop : μ = NuPath.top ν
      · rw [htop]
      · obtain ⟨r, hk⟩ := exists_row_pos_of_ne_top htop
        let μ' := μ.nuRotate r hk
        have hlt : areaSum μ' < m := hm ▸ areaSum_lt_of_nuDyck_lt (μ.nuDyck_lt_nuRotate r hk)
        exact NuPath.NuTamariLE.trans (NuPath.NuTamariLE.single ⟨r, hk, rfl⟩)
          (ih (areaSum μ') hlt μ' rfl)
  exact haux (areaSum μ) μ rfl

/-- Order wrapper equipping `NuPath ν` with the classical $\nu$-Tamari poset structure
`NuPath.NuTamariLE`. -/
@[ext]
structure NuTamari {n : ℕ} (ν : Fin (n + 1) → ℕ) where
  /-- Underlying $\nu$-path. -/
  path : NuPath ν
  deriving DecidableEq

namespace NuTamari

/-- Computable `Fintype` instance on `NuTamari ν`. -/
instance instFintype {n : ℕ} (ν : Fin (n + 1) → ℕ) : Fintype (NuTamari ν) :=
  Fintype.ofEquiv (NuPath ν) ⟨NuTamari.mk, NuTamari.path, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- `NuTamari ν` is canonically inhabited by `NuPath.bottom ν`. -/
instance instInhabited {n : ℕ} (ν : Fin (n + 1) → ℕ) : Inhabited (NuTamari ν) :=
  ⟨⟨NuPath.bottom ν⟩⟩

/-- Order relation on `NuTamari ν` given by `NuPath.NuTamariLE`. -/
instance instLE {n : ℕ} (ν : Fin (n + 1) → ℕ) : LE (NuTamari ν) where
  le x y := NuPath.NuTamariLE x.path y.path

/-- Characterization of `≤` on `NuTamari ν`. -/
theorem le_iff {n : ℕ} {ν : Fin (n + 1) → ℕ} {x y : NuTamari ν} :
    x ≤ y ↔ NuPath.NuTamariLE x.path y.path := Iff.rfl

/-- Partial order structure on `NuTamari ν`. -/
instance instPartialOrder {n : ℕ} (ν : Fin (n + 1) → ℕ) : PartialOrder (NuTamari ν) where
  le := (· ≤ ·)
  le_refl x := NuPath.NuTamariLE.refl x.path
  le_trans _ _ _ h₁₂ h₂₃ := NuPath.NuTamariLE.trans h₁₂ h₂₃
  le_antisymm _ _ h₁₂ h₂₁ := NuTamari.ext (NuPath.NuTamariLE.antisymm h₁₂ h₂₁)

/-- Any inequality in `NuTamari ν` holds in `NuDyck ν`. -/
theorem nuDyck_le {n : ℕ} {ν : Fin (n + 1) → ℕ} {x y : NuTamari ν} (h : x ≤ y) :
    (⟨x.path⟩ : NuDyck ν) ≤ ⟨y.path⟩ := NuPath.NuTamariLE.nuDyck_le h

/-- Any strict inequality in `NuTamari ν` is strict in `NuDyck ν`. -/
theorem nuDyck_lt {n : ℕ} {ν : Fin (n + 1) → ℕ} {x y : NuTamari ν} (h : x < y) :
    (⟨x.path⟩ : NuDyck ν) < ⟨y.path⟩ :=
  lt_of_le_of_ne h.le.nuDyck_le fun heq ↦ h.ne (NuTamari.ext (congrArg NuDyck.path heq))

/-- Canonical monotone identity map `NuTamari ν →o NuDyck ν`. -/
@[expose]
def toNuDyckOrderHom {n : ℕ} (ν : Fin (n + 1) → ℕ) : NuTamari ν →o NuDyck ν where
  toFun x := ⟨x.path⟩
  monotone' _ _ h := h.nuDyck_le

@[simp, grind =] theorem toNuDyckOrderHom_apply {n : ℕ} (ν : Fin (n + 1) → ℕ) (x : NuTamari ν) :
    toNuDyckOrderHom ν x = ⟨x.path⟩ := rfl

/-- Bounded order structure on `NuTamari ν` with bottom `NuPath.bottom ν` and top `NuPath.top ν`.
-/
instance instBoundedOrder {n : ℕ} (ν : Fin (n + 1) → ℕ) : BoundedOrder (NuTamari ν) where
  bot := ⟨NuPath.bottom ν⟩
  bot_le x := NuPath.NuTamariLE.bottom_le ν x.path
  top := ⟨NuPath.top ν⟩
  le_top x := NuPath.NuTamariLE.le_top ν x.path

@[simp, grind =] theorem path_bot {n : ℕ} (ν : Fin (n + 1) → ℕ) :
    (⊥ : NuTamari ν).path = NuPath.bottom ν := rfl

@[simp, grind =] theorem path_top {n : ℕ} (ν : Fin (n + 1) → ℕ) :
    (⊤ : NuTamari ν).path = NuPath.top ν := rfl

end NuTamari

end NuTamariSec

/-! ### Covering Characterization of `NuTamari` -/

section Covers

private lemma nuEndAlt_le_of_nuDyck_le {n : ℕ} {ν : Fin (n + 1) → ℕ} {μ η : NuPath ν}
    (h : (⟨μ⟩ : NuDyck ν) ≤ ⟨η⟩) (t : Fin (n + 1)) :
    nuEndAlt μ t ≤ nuEndAlt η t := by
  rw [nuEndAlt_def, nuEndAlt_def, nuAltitude_def, nuAltitude_def]
  have hle : ((TauCeti.prefixSum (t.val + 1) η.rowSteps : ℕ) : ℤ) ≤
      ((TauCeti.prefixSum (t.val + 1) μ.rowSteps : ℕ) : ℤ) :=
    Int.ofNat_le.mpr (NuDyck.le_iff.mp h t)
  omega

private lemma prefixSum_eq_of_between_nuRotate {n : ℕ} {ν : Fin (n + 1) → ℕ} {μ η : NuPath ν}
    (r : Fin n) (hk : 1 ≤ μ.rowSteps r.castSucc)
    (h_bot : (⟨μ⟩ : NuDyck ν) ≤ ⟨η⟩) (h_top : (⟨η⟩ : NuDyck ν) ≤ ⟨μ.nuRotate r hk⟩)
    {t : ℕ} (hnot : ¬ (r.val + 1 ≤ t ∧ t ≤ (nuExcursionEndRow μ r).val)) :
    TauCeti.prefixSum t η.rowSteps = TauCeti.prefixSum t μ.rowSteps := by
  have h1 := NuDyck.le_iff_nat.mp h_bot t
  have h2 := NuDyck.le_iff_nat.mp h_top t
  rw [NuPath.prefixSum_nuRotate, ite_eq_right hnot] at h2
  exact le_antisymm h1 h2

private lemma step_bounds_between_nuRotate {n : ℕ} {ν : Fin (n + 1) → ℕ} {μ η η₁ : NuPath ν}
    (r r₁ : Fin n) (hk : 1 ≤ μ.rowSteps r.castSucc) (hk₁ : 1 ≤ η.rowSteps r₁.castSucc)
    (h_mu_η : (⟨μ⟩ : NuDyck ν) ≤ ⟨η⟩) (h_η₁_rot : (⟨η₁⟩ : NuDyck ν) ≤ ⟨μ.nuRotate r hk⟩)
    (hstep_eq : η₁ = η.nuRotate r₁ hk₁) :
    r.val ≤ r₁.val ∧ (nuExcursionEndRow η r₁).val ≤ (nuExcursionEndRow μ r).val := by
  let s := nuExcursionEndRow μ r
  let s₁ := nuExcursionEndRow η r₁
  constructor
  · by_contra hlt; push Not at hlt
    have hnot : ¬ (r.val + 1 ≤ r₁.val + 1 ∧ r₁.val + 1 ≤ s.val) := by omega
    have hps_mu : TauCeti.prefixSum (r₁.val + 1) (μ.nuRotate r hk).rowSteps =
        TauCeti.prefixSum (r₁.val + 1) μ.rowSteps := by
      rw [NuPath.prefixSum_nuRotate, ite_eq_right hnot]
    have hps_η : TauCeti.prefixSum (r₁.val + 1) η.rowSteps ≤
        TauCeti.prefixSum (r₁.val + 1) μ.rowSteps := NuDyck.le_iff_nat.mp h_mu_η (r₁.val + 1)
    have hps_η₁ : TauCeti.prefixSum (r₁.val + 1) (μ.nuRotate r hk).rowSteps ≤
        TauCeti.prefixSum (r₁.val + 1) η₁.rowSteps := NuDyck.le_iff_nat.mp h_η₁_rot (r₁.val + 1)
    have hrot_drop : TauCeti.prefixSum (r₁.val + 1) η₁.rowSteps =
        TauCeti.prefixSum (r₁.val + 1) η.rowSteps - 1 := by
      rw [hstep_eq, NuPath.prefixSum_nuRotate, ite_eq_left ⟨le_rfl, lt_nuExcursionEndRow η r₁⟩]
    have hpos : 1 ≤ TauCeti.prefixSum (r₁.val + 1) η.rowSteps :=
      hk₁.trans (val_le_prefixSum η.rowSteps r₁.castSucc)
    omega
  · by_contra hgt; push Not at hgt
    have hnot : ¬ (r.val + 1 ≤ s₁.val ∧ s₁.val ≤ s.val) := by omega
    have hps_mu : TauCeti.prefixSum s₁.val (μ.nuRotate r hk).rowSteps =
        TauCeti.prefixSum s₁.val μ.rowSteps := by
      rw [NuPath.prefixSum_nuRotate, ite_eq_right hnot]
    have hps_η : TauCeti.prefixSum s₁.val η.rowSteps ≤
        TauCeti.prefixSum s₁.val μ.rowSteps := NuDyck.le_iff_nat.mp h_mu_η s₁.val
    have hps_η₁ : TauCeti.prefixSum s₁.val (μ.nuRotate r hk).rowSteps ≤
        TauCeti.prefixSum s₁.val η₁.rowSteps := NuDyck.le_iff_nat.mp h_η₁_rot s₁.val
    have hrs₁ : r₁.val + 1 ≤ s₁.val := lt_nuExcursionEndRow η r₁
    have hrot_drop : TauCeti.prefixSum s₁.val η₁.rowSteps =
        TauCeti.prefixSum s₁.val η.rowSteps - 1 := by
      rw [hstep_eq, NuPath.prefixSum_nuRotate, ite_eq_left ⟨hrs₁, le_rfl⟩]
    have hpos : 1 ≤ TauCeti.prefixSum s₁.val η.rowSteps :=
      (hk₁.trans (val_le_prefixSum η.rowSteps r₁.castSucc)).trans
        (TauCeti.monotone_prefixSum (fun _ ↦ Nat.zero_le _) hrs₁)
    omega

private lemma nuExcursionEndRow_eq_of_between {n : ℕ} {ν : Fin (n + 1) → ℕ} {μ η : NuPath ν}
    (r : Fin n) (hk : 1 ≤ μ.rowSteps r.castSucc)
    (h_bot : (⟨μ⟩ : NuDyck ν) ≤ ⟨η⟩) (h_top : (⟨η⟩ : NuDyck ν) ≤ ⟨μ.nuRotate r hk⟩)
    (h_eq_r : TauCeti.prefixSum (r.val + 1) η.rowSteps = TauCeti.prefixSum (r.val + 1) μ.rowSteps) :
    nuExcursionEndRow η r = nuExcursionEndRow μ r := by
  let s := nuExcursionEndRow μ r
  have h_eq_s : TauCeti.prefixSum (s.val + 1) η.rowSteps =
      TauCeti.prefixSum (s.val + 1) μ.rowSteps :=
    prefixSum_eq_of_between_nuRotate r hk h_bot h_top (by omega)
  have halt_r : nuEndAlt η r.castSucc = nuEndAlt μ r.castSucc := by
    rw [nuEndAlt_def, nuEndAlt_def, Fin.val_castSucc, h_eq_r]
  have halt_s : nuEndAlt η s = nuEndAlt μ s := by rw [nuEndAlt_def, nuEndAlt_def, h_eq_s]
  refine (nuExcursionEndRow_eq_iff η r).mpr ⟨lt_nuExcursionEndRow μ r, ?_, ?_⟩
  · rw [halt_s, halt_r]; exact nuEndAlt_nuExcursionEndRow_le μ r
  · intro t hrt hts
    rw [halt_r]
    exact (lt_nuEndAlt_of_lt_nuExcursionEndRow μ r hrt hts).trans_le
      (nuEndAlt_le_of_nuDyck_le h_bot t)

private lemma eq_left_of_nuTamariLE_nuRotate {n : ℕ} {ν : Fin (n + 1) → ℕ} (μ : NuPath ν)
    (r : Fin n) (hk : 1 ≤ μ.rowSteps r.castSucc) {η : NuPath ν}
    (h_le : NuPath.NuTamariLE η (μ.nuRotate r hk)) (h_dyck : (⟨μ⟩ : NuDyck ν) ≤ ⟨η⟩)
    (h_eq_r : TauCeti.prefixSum (r.val + 1) η.rowSteps = TauCeti.prefixSum (r.val + 1) μ.rowSteps) :
    η = μ := by
  rw [NuPath.nuTamariLE_def] at h_le
  induction h_le using Relation.ReflTransGen.head_induction_on with
  | refl =>
    have hps : TauCeti.prefixSum (r.val + 1) (μ.nuRotate r hk).rowSteps =
        TauCeti.prefixSum (r.val + 1) μ.rowSteps - 1 := by
      rw [NuPath.prefixSum_nuRotate, ite_eq_left ⟨le_rfl, lt_nuExcursionEndRow μ r⟩]
    have hpos : 1 ≤ TauCeti.prefixSum (r.val + 1) μ.rowSteps :=
      hk.trans (val_le_prefixSum μ.rowSteps r.castSucc)
    omega
  | @head η η₁ hstep h_rest ih =>
    rcases NuPath.nuRotationStep_iff.mp hstep with ⟨r₁, hk₁, rfl⟩
    have h_η₁_rot : (⟨η.nuRotate r₁ hk₁⟩ : NuDyck ν) ≤ ⟨μ.nuRotate r hk⟩ :=
      NuPath.NuTamariLE.nuDyck_le h_rest
    have h_η_η₁ : (⟨η⟩ : NuDyck ν) < ⟨η.nuRotate r₁ hk₁⟩ := η.nuDyck_lt_nuRotate r₁ hk₁
    have h_η_rot : (⟨η⟩ : NuDyck ν) ≤ ⟨μ.nuRotate r hk⟩ := h_η_η₁.le.trans h_η₁_rot
    have hb := step_bounds_between_nuRotate r r₁ hk hk₁ h_dyck h_η₁_rot rfl
    by_cases hr₁ : r₁ = r
    · subst r₁
      have hexc_eq := nuExcursionEndRow_eq_of_between r hk h_dyck h_η_rot h_eq_r
      refine NuPath.ext_of_prefixSum fun j ↦ ?_
      by_cases hmid : r.val + 1 ≤ j.val + 1 ∧ j.val + 1 ≤ (nuExcursionEndRow μ r).val
      · have hps_η := η.prefixSum_nuRotate r hk₁ (j.val + 1)
        rw [hexc_eq, ite_eq_left hmid] at hps_η
        have hps_μ := μ.prefixSum_nuRotate r hk (j.val + 1)
        rw [ite_eq_left hmid] at hps_μ
        have hle_bot := NuDyck.le_iff.mp h_dyck j
        have hle_top := NuDyck.le_iff.mp h_η₁_rot j
        dsimp only at hle_bot hle_top
        have hpos_η : 1 ≤ TauCeti.prefixSum (j.val + 1) η.rowSteps :=
          (hk₁.trans (val_le_prefixSum η.rowSteps r.castSucc)).trans
            (TauCeti.monotone_prefixSum (fun _ ↦ Nat.zero_le _) hmid.1)
        have hpos_μ : 1 ≤ TauCeti.prefixSum (j.val + 1) μ.rowSteps :=
          (hk.trans (val_le_prefixSum μ.rowSteps r.castSucc)).trans
            (TauCeti.monotone_prefixSum (fun _ ↦ Nat.zero_le _) hmid.1)
        omega
      · exact prefixSum_eq_of_between_nuRotate r hk h_dyck h_η_rot hmid
    · have hnot : ¬ (r₁.val + 1 ≤ r.val + 1 ∧ r.val + 1 ≤ (nuExcursionEndRow η r₁).val) := by
        have hne_val : r₁.val ≠ r.val := fun h ↦ hr₁ (Fin.ext h)
        omega
      have h_eq_r₁ : TauCeti.prefixSum (r.val + 1) (η.nuRotate r₁ hk₁).rowSteps =
          TauCeti.prefixSum (r.val + 1) μ.rowSteps := by
        rw [NuPath.prefixSum_nuRotate, ite_eq_right hnot, h_eq_r]
      have heq_μ : η.nuRotate r₁ hk₁ = μ := ih (h_dyck.trans h_η_η₁.le) h_eq_r₁
      have hlt : (⟨μ⟩ : NuDyck ν) < ⟨μ⟩ :=
        (h_dyck.trans_lt h_η_η₁).trans_eq (congrArg NuDyck.mk heq_μ)
      exact (lt_irrefl _ hlt).elim

namespace NuTamari

/-- Every single classical $\nu$-rotation is a covering relation in `NuTamari ν`. -/
theorem covBy_of_nuRotationStep {n : ℕ} {ν : Fin (n + 1) → ℕ} {x y : NuTamari ν}
    (hstep : NuPath.NuRotationStep x.path y.path) : x ⋖ y := by
  rcases NuPath.nuRotationStep_iff.mp hstep with ⟨r, hk, hy⟩
  have hlt : x < y := lt_of_le_of_ne (NuPath.NuTamariLE.single hstep) fun heq ↦
    (ne_of_lt hstep.nuDyck_lt) (congrArg (fun u : NuTamari ν ↦ (⟨u.path⟩ : NuDyck ν)) heq)
  refine ⟨hlt, fun z hxz hzy ↦ ?_⟩
  have hx_le_z : NuPath.NuTamariLE x.path z.path := NuTamari.le_iff.mp hxz.le
  rw [NuPath.nuTamariLE_def] at hx_le_z
  rcases Relation.ReflTransGen.cases_head hx_le_z with heq | ⟨η₁, hstep₁, h₁_le_z⟩
  · exact hxz.ne (NuTamari.ext heq)
  · rcases NuPath.nuRotationStep_iff.mp hstep₁ with ⟨r₁, hk₁, rfl⟩
    have h₁_le_rot : NuPath.NuTamariLE (x.path.nuRotate r₁ hk₁) (x.path.nuRotate r hk) :=
      NuPath.NuTamariLE.trans h₁_le_z (hy ▸ NuTamari.le_iff.mp hzy.le)
    by_cases hr₁ : r₁ = r
    · subst r₁
      have hy_le_z : y ≤ z := NuTamari.le_iff.mpr (hy.symm ▸ h₁_le_z)
      exact not_le_of_gt hzy hy_le_z
    · have hb := step_bounds_between_nuRotate r r₁ hk hk₁ le_rfl h₁_le_rot.nuDyck_le rfl
      have hnot : ¬ (r₁.val + 1 ≤ r.val + 1 ∧ r.val + 1 ≤ (nuExcursionEndRow x.path r₁).val) := by
        have hne_val : r₁.val ≠ r.val := fun h ↦ hr₁ (Fin.ext h)
        omega
      have h_eq_r : TauCeti.prefixSum (r.val + 1) (x.path.nuRotate r₁ hk₁).rowSteps =
          TauCeti.prefixSum (r.val + 1) x.path.rowSteps := by
        rw [NuPath.prefixSum_nuRotate, ite_eq_right hnot]
      have heq_x : x.path.nuRotate r₁ hk₁ = x.path :=
        eq_left_of_nuTamariLE_nuRotate x.path r hk h₁_le_rot
          (x.path.nuDyck_lt_nuRotate r₁ hk₁).le h_eq_r
      exact (ne_of_gt (x.path.nuDyck_lt_nuRotate r₁ hk₁)) (congrArg NuDyck.mk heq_x)

/-- Covering relations `x ⋖ y` in `NuTamari ν` are precisely single classical $\nu$-rotations
`NuPath.NuRotationStep x.path y.path`. -/
theorem covBy_iff {n : ℕ} {ν : Fin (n + 1) → ℕ} {x y : NuTamari ν} :
    x ⋖ y ↔ NuPath.NuRotationStep x.path y.path := by
  constructor
  · intro ⟨hlt, hcov⟩
    have hle : NuPath.NuTamariLE x.path y.path := NuTamari.le_iff.mp hlt.le
    rw [NuPath.nuTamariLE_def] at hle
    rcases Relation.ReflTransGen.cases_head hle with heq | ⟨z, hstep, hrest⟩
    · exact (hlt.ne (NuTamari.ext heq)).elim
    · let z' : NuTamari ν := ⟨z⟩
      have hxz : x < z' := lt_of_le_of_ne (NuPath.NuTamariLE.single hstep) fun h ↦
        (ne_of_lt hstep.nuDyck_lt) (congrArg (fun u : NuTamari ν ↦ (⟨u.path⟩ : NuDyck ν)) h)
      have hzy : z' ≤ y := hrest
      rcases eq_or_lt_of_le hzy with hzy_eq | hzy_lt
      · rwa [← show z = y.path from congrArg NuTamari.path hzy_eq]
      · exact (hcov hxz hzy_lt).elim
  · exact covBy_of_nuRotationStep

end NuTamari

end Covers

/-! ### Benchmark Witnesses on $\nu = ENEEN = (1, 2, 0)$ -/

section Benchmarks

/-- Non-degenerate covering and multi-row $\nu$-excursion witness on `ν = ![1, 2, 0]` (`ENEEN`):
rotating `μ₁ = (1, 1, 1)` at row `0` jumps over row `1` (`nuExcursionEndRow μ₁ 0 = 2`) to give the
cover `⟨μ₁⟩ ⋖ ⟨μ₅⟩` with `μ₅ = (0, 1, 2)`, whereas `⊥ < ⟨μ₅⟩` is not a cover (`¬ (⊥ ⋖ ⟨μ₅⟩)`). -/
private theorem nuTamari_eneen_cover_witness :
    ∃ (μ₁ μ₅ : NuPath ![1, 2, 0]),
      μ₁.rowSteps = ![1, 1, 1] ∧ μ₅.rowSteps = ![0, 1, 2] ∧
      nuExcursionEndRow μ₁ 0 = 2 ∧
      (⟨μ₁⟩ : NuTamari ![1, 2, 0]) ⋖ ⟨μ₅⟩ ∧
      (⊥ : NuTamari ![1, 2, 0]) < ⟨μ₅⟩ ∧
      ¬ ((⊥ : NuTamari ![1, 2, 0]) ⋖ ⟨μ₅⟩) := by
  let μ₁ : NuPath ![1, 2, 0] := ⟨![1, 1, 1],
    fun j ↦ by fin_cases j <;> (rw [TauCeti.prefixSum_def, TauCeti.prefixSum_def]; decide),
    by decide⟩
  let μ₅ : NuPath ![1, 2, 0] := ⟨![0, 1, 2],
    fun j ↦ by fin_cases j <;> (rw [TauCeti.prefixSum_def, TauCeti.prefixSum_def]; decide),
    by decide⟩
  have h1 : μ₁.rowSteps = ![1, 1, 1] := rfl
  have h5 : μ₅.rowSteps = ![0, 1, 2] := rfl
  have hexc : nuExcursionEndRow μ₁ 0 = 2 := by
    refine (nuExcursionEndRow_eq_iff μ₁ 0).mpr ⟨by decide, ?_, ?_⟩
    · simp only [nuEndAlt_def, nuAltitude_def, TauCeti.prefixSum_def, h1]; decide
    · intro t ht1 ht2; fin_cases t
      · exact absurd ht1 (by decide)
      · simp only [nuEndAlt_def, nuAltitude_def, TauCeti.prefixSum_def, h1]; decide
      · exact absurd ht2 (by decide)
  have hstep : NuPath.NuRotationStep μ₁ μ₅ := ⟨0, by rw [h1]; decide, by
    ext i; rw [NuPath.rowSteps_nuRotate, hexc, h1, h5]; fin_cases i <;> decide⟩
  have hcov : (⟨μ₁⟩ : NuTamari ![1, 2, 0]) ⋖ ⟨μ₅⟩ := NuTamari.covBy_iff.mpr hstep
  have hbot_lt : (⊥ : NuTamari ![1, 2, 0]) < ⟨μ₅⟩ := lt_of_le_of_ne bot_le fun h ↦ by
    have hr := congrArg (fun x : NuTamari ![1, 2, 0] ↦ x.path.rowSteps 0) h
    rw [NuTamari.path_bot, NuPath.rowSteps_bottom, h5] at hr; revert hr; decide
  have hnot_cov : ¬ ((⊥ : NuTamari ![1, 2, 0]) ⋖ ⟨μ₅⟩) := by
    intro hc
    have hc' : NuPath.NuRotationStep (NuPath.bottom ![1, 2, 0]) μ₅ := NuTamari.covBy_iff.mp hc
    rcases hc' with ⟨r, hk, hrot⟩
    rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨r', rfl⟩
    · have hex0 : nuExcursionEndRow (NuPath.bottom ![1, 2, 0]) 0 = 1 := by
        refine (nuExcursionEndRow_eq_iff _ 0).mpr ⟨by decide, ?_, ?_⟩
        · simp only [nuEndAlt_def, nuAltitude_def, TauCeti.prefixSum_def,
            NuPath.rowSteps_bottom]; decide
        · intro t ht1 ht2; have ht1' : 0 < t.val := ht1; have ht2' : t.val < 1 := ht2; omega
      have heq := congrArg (fun p : NuPath ![1, 2, 0] ↦ p.rowSteps 1) hrot
      rw [NuPath.rowSteps_nuRotate, hex0, NuPath.rowSteps_bottom, h5] at heq
      revert heq; decide
    · have hr'0 : r' = 0 := Subsingleton.elim r' 0; subst hr'0
      have heq := congrArg (fun p : NuPath ![1, 2, 0] ↦ p.rowSteps 0) hrot
      rw [NuPath.rowSteps_nuRotate, NuPath.rowSteps_bottom, h5] at heq
      have hne0 : (0 : Fin 3) ≠ (0 : Fin 1).succ.castSucc := by decide
      have hne_exc : (0 : Fin 3) ≠
          nuExcursionEndRow (NuPath.bottom ![1, 2, 0]) (0 : Fin 1).succ := by
        have hlt := lt_nuExcursionEndRow (NuPath.bottom ![1, 2, 0]) (0 : Fin 1).succ
        intro h; rw [← h] at hlt; revert hlt; decide
      rw [ite_eq_right hne0, ite_eq_right hne_exc] at heq; revert heq; decide
  exact ⟨μ₁, μ₅, h1, h5, hexc, hcov, hbot_lt, hnot_cov⟩

end Benchmarks

end PaperLib.Combinatorics
