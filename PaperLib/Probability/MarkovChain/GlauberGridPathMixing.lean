/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.MarkovChain.GlauberGridPath
import PaperLib.Probability.MarkovChain.GlauberGridComparison

/-!
# Glauber dynamics on $3$-colorings of a path

Each move of the suffix-shift chain of `PaperLib.Probability.MarkovChain.GlauberGridPath` is a
run of at most $4 n + 4$ single-cell flips. A move comes from at most $3$ seeds, and the runs of
all moves pass through a given flip at most $8 (n + 2)$ times. A path-comparison argument then
transfers the spectral gap of the suffix-shift chain to Glauber dynamics. For $n \ge 2$ the
relaxation time of Glauber dynamics on the $1 \times n$ grid is at most $360 n^3$, so it mixes
within $1440 n^4$ steps.

## Main definitions

- `ProbabilityTheory.pathCmp`: the comparison path of a move.

## Main results

- `ProbabilityTheory.pathLoad_pathCmp_le_sharp`: the load of the comparison paths.
- `ProbabilityTheory.relaxationTime_glauberGridColoringMatrix_one_le`: for $n \ge 2$ the
  relaxation time of Glauber dynamics on the $1 \times n$ grid is at most $360 n^3$.
- `ProbabilityTheory.mixingTime_glauberGridColoringMatrix_one_le_pow_four`: Glauber dynamics on
  the $1 \times n$ grid mixes within $1440 n^4$ steps.

## References

- [GMP2004] L. A. Goldberg, R. Martin, M. Paterson, *Random sampling of 3-colourings in
  $\mathbb{Z}^2$*, Random Structures Algorithms **24** (2004), no. 3, 279–302,
  DOI `10.1002/rsa.20002`.
-/

public section

open scoped BigOperators Matrix
open Finset Matrix Combinatorics.Grid

namespace ProbabilityTheory

variable {n : ℕ}

/-! ### The load of the routes -/

section Load

open PaperLib.MarkovChain

open Classical in
/-- The label of the route used for a pair: the label of a seed that moves `x` to `y`, if any. -/
noncomputable def cmpLabel (x y : (rectGridGraph 1 n).Coloring (Fin 3)) : ℕ :=
  if h : ∃ θ, pathStep x θ = y then pathLabel x h.choose else 0

open Classical in
/-- The comparison path of a pair: the colorings along the route of flips for a move of the
suffix-shift chain, and the two-point list otherwise. -/
noncomputable def pathCmp (x y : (rectGridGraph 1 n).Coloring (Fin 3)) :
    List ((rectGridGraph 1 n).Coloring (Fin 3)) :=
  if ∃ θ, pathStep x θ = y then List.scanl pathFlip x (pathRoute n (cmpLabel x y)) else [x, y]

private lemma cmpLabel_le (x y : (rectGridGraph 1 n).Coloring (Fin 3)) : cmpLabel x y ≤ n + 1 := by
  unfold cmpLabel
  split_ifs
  · exact pathLabel_le _ _
  · omega

private lemma foldl_pathRoute_cmpLabel (hn : 2 ≤ n) {x y : (rectGridGraph 1 n).Coloring (Fin 3)}
    (h : ∃ θ, pathStep x θ = y) : (pathRoute n (cmpLabel x y)).foldl pathFlip x = y := by
  rw [cmpLabel, dite_eq_left h, foldl_pathRoute_pathLabel hn, h.choose_spec]

private lemma pathCmp_head? (x y : (rectGridGraph 1 n).Coloring (Fin 3)) :
    (pathCmp x y).head? = some x := by
  unfold pathCmp
  split_ifs
  · exact List.head?_scanl
  · rfl

private lemma pathCmp_getLast? (hn : 2 ≤ n) (x y : (rectGridGraph 1 n).Coloring (Fin 3)) :
    (pathCmp x y).getLast? = some y := by
  unfold pathCmp
  split_ifs with h
  · rw [List.getLast?_scanl, foldl_pathRoute_cmpLabel hn h]
  · rfl

/-- A flip that changes a coloring is an edge of the recoloring graph. -/
private lemma glauberGraph_adj_pathFlip {z : (rectGridGraph 1 n).Coloring (Fin 3)} {c : ℕ}
    (h : z ≠ pathFlip z c) : (glauberGraph 1 n).Adj z (pathFlip z c) := by
  have hc : c < n := by
    by_contra hc
    exact h (pathFlip_of_not z (fun h' ↦ hc h'.left)).symm
  refine ⟨pcell ⟨c, hc⟩, fun hv ↦ h (DFunLike.ext _ _ fun u ↦ ?_), fun u hu ↦ ?_⟩
  · by_cases hu : u.snd.val = c
    · rw [eq_pcell u, show u.snd = ⟨c, hc⟩ from Fin.ext hu, hv]
    · exact (pathFlip_apply_of_ne z hu).symm
  · refine (pathFlip_apply_of_ne z fun h' ↦ hu ?_).symm
    rw [eq_pcell u]
    exact congrArg pcell (Fin.ext h')

/-- The pairs whose route visits `z` after `s` flips. -/
noncomputable def cmpVisits (z : (rectGridGraph 1 n).Coloring (Fin 3)) (s : ℕ) :
    Finset ((rectGridGraph 1 n).Coloring (Fin 3) × (rectGridGraph 1 n).Coloring (Fin 3)) :=
  univ.filter fun xy ↦ (∃ θ, pathStep xy.fst θ = xy.snd) ∧
    s < (pathRoute n (cmpLabel xy.fst xy.snd)).length ∧
    ((pathRoute n (cmpLabel xy.fst xy.snd)).take s).foldl pathFlip xy.fst = z

open Classical in
/-- The comparison path of a move is its run of flips. -/
lemma pathCmp_of_exists {x y : (rectGridGraph 1 n).Coloring (Fin 3)} (h : ∃ θ, pathStep x θ = y) :
    pathCmp x y = List.scanl pathFlip x (pathRoute n (cmpLabel x y)) := by
  rw [pathCmp, ite_eq_left h]

end Load

/-! ### A sharper load for the routes -/

section LoadSharp

open PaperLib.MarkovChain

/-- An edge occurs in a run of moves at most as often as the run visits its start and then makes
a move that reaches its end. -/
private lemma count_pathEdges_scanl_le_getElem? {S α : Type*} [DecidableEq S] (f : S → α → S)
    (x z w : S) (l : List α) :
    (pathEdges (List.scanl f x l)).count (z, w) ≤
      ∑ s ∈ range l.length,
        if (l.take s).foldl f x = z ∧ ∃ c, l[s]? = some c ∧ f z c = w then 1 else 0 := by
  induction l generalizing x with
  | nil => simp
  | cons c l ih =>
    rw [List.scanl_cons, pathEdges_cons_scanl, List.count_cons, List.length_cons,
      sum_range_succ']
    simp only [List.take_succ_cons, List.foldl_cons, List.take_zero, List.foldl_nil,
      List.getElem?_cons_succ, List.getElem?_cons_zero]
    have h1 : (if ((x, f x c) == (z, w)) = true then 1 else 0) ≤
        (if x = z ∧ ∃ c', some c = some c' ∧ f z c' = w then 1 else 0) := by
      by_cases h : (x, f x c) = (z, w)
      · simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have hc : x = x ∧ ∃ c', some c = some c' ∧ f x c' = f x c := ⟨rfl, c, rfl, rfl⟩
        rw [ite_eq_left hc]
        split_ifs <;> omega
      · rw [ite_eq_right (by simpa using h)]
        exact Nat.zero_le _
    exact Nat.add_le_add (ih (f x c)) h1

/-- The number of positions of a list that hold `a` is the count of `a`. -/
private lemma sum_range_length_getElem?_eq_count {α : Type*} [DecidableEq α] (l : List α) (a : α) :
    ∑ s ∈ range l.length, (if l[s]? = some a then 1 else 0) = l.count a := by
  induction l with
  | nil => simp
  | cons b l ih =>
    rw [List.length_cons, sum_range_succ', List.count_cons]
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, ih, Option.some.injEq,
      beq_iff_eq]

/-- Positions past the end of a list hold nothing. -/
private lemma sum_range_getElem?_eq_count {α : Type*} [DecidableEq α] (l : List α) (a : α) {L : ℕ}
    (hL : l.length ≤ L) : ∑ s ∈ range L, (if l[s]? = some a then 1 else 0) = l.count a := by
  rw [← sum_subset (range_subset_range.mpr hL) fun s _ hs ↦ ?_]
  · exact sum_range_length_getElem?_eq_count l a
  · rw [mem_range, not_lt] at hs
    rw [List.getElem?_eq_none hs]
    simp

private lemma count_range'_le (j l a : ℕ) : (List.range' j l).count a ≤ 1 :=
  List.nodup_iff_count_le_one.mp (List.nodup_range' 1) a

private lemma count_negRoute_le (n j a : ℕ) : (negRoute n j).count a ≤ 3 := by
  rw [negRoute, List.count_append, List.count_append, List.count_reverse]
  have h1 := count_range'_le j (n - 1 - j) a
  have h2 : [n - 1].count a ≤ 1 := List.count_le_length.trans (by simp)
  omega

/-- A route flips each cell at most eight times. -/
private lemma count_pathRoute_le (n k a : ℕ) : (pathRoute n k).count a ≤ 8 := by
  have hs : (shiftRoute n).count a ≤ 4 := by
    rw [shiftRoute, List.count_cons]
    have := count_negRoute_le n 1 a
    split_ifs <;> omega
  unfold pathRoute
  split_ifs
  · simp
  · exact (count_negRoute_le n k a).trans (by norm_num)
  · exact hs.trans (by norm_num)
  · rw [List.count_append]
    omega

/-- Two flips of the same coloring that give the same new coloring are at the same cell. -/
private lemma eq_of_pathFlip_eq {z w : (rectGridGraph 1 n).Coloring (Fin 3)} {c c' : ℕ}
    (hzw : z ≠ w)
    (h : pathFlip z c = w) (h' : pathFlip z c' = w) : c = c' := by
  obtain ⟨u, hu⟩ : ∃ u, z u ≠ w u := by
    by_contra hall
    push Not at hall
    exact hzw (DFunLike.ext _ _ hall)
  have h1 : u.snd.val = c := by
    by_contra hc
    exact hu (by rw [← h, pathFlip_apply_of_ne z hc])
  have h2 : u.snd.val = c' := by
    by_contra hc
    exact hu (by rw [← h', pathFlip_apply_of_ne z hc])
  omega

/-- A move between distinct colorings of the path comes from at most three seeds. -/
private theorem card_filter_pathStep_eq_le {x y : (rectGridGraph 1 n).Coloring (Fin 3)}
    (hne : x ≠ y) :
    (univ.filter fun θ : PathSeed n ↦ pathStep x θ = y).card ≤ 3 := by
  have key : ∀ θ θ' : PathSeed n, pathStep x θ = y → pathStep x θ' = y →
      θ.fst = θ'.fst ∧ seedVal θ = seedVal θ' := by
    intro θ θ' h h'
    have hc : ∀ k, pathCoord y k = if k = θ.fst then seedVal θ else pathCoord x k :=
      fun k ↦ by rw [← h, pathCoord_pathStep]
    have hc' : ∀ k, pathCoord y k = if k = θ'.fst then seedVal θ' else pathCoord x k :=
      fun k ↦ by rw [← h', pathCoord_pathStep]
    have hfst : θ.fst = θ'.fst := by
      by_contra hf
      refine hne (eq_of_pathCoord_eq fun k ↦ ?_)
      by_cases hk : k = θ.fst
      · have h2 : ¬ k = θ'.fst := fun e ↦ hf (hk.symm.trans e)
        rw [hc' k, ite_eq_right h2]
      · rw [hc k, ite_eq_right hk]
    refine ⟨hfst, ?_⟩
    have e1 := hc θ.fst
    have e2 := hc' θ.fst
    rw [ite_eq_left rfl] at e1
    rw [ite_eq_left hfst] at e2
    rw [← e1, e2]
  have hf := card_le_card_of_injOn (s := univ.filter fun θ : PathSeed n ↦ pathStep x θ = y)
    (t := (univ : Finset (Fin 3)))
    (fun θ ↦ if θ.fst.val = 0 then Fin.castSucc θ.snd.snd else θ.snd.fst)
    (fun _ _ ↦ mem_univ _) ?_
  · simpa using hf
  rintro ⟨j, c, b⟩ h1 ⟨j', c', b'⟩ h2 he
  simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at h1 h2
  obtain ⟨hj, hsv⟩ := key _ _ h1 h2
  dsimp only at hj he
  subst hj
  unfold seedVal at hsv
  dsimp only at hsv
  by_cases h0 : j.val = 0
  · rw [ite_eq_left h0, ite_eq_left h0] at hsv he
    rw [hsv, Fin.castSucc_inj.mp he]
  · rw [ite_eq_right h0, ite_eq_right h0] at hsv he
    have hb : b = b' := Fin.ext (by have := congrArg Fin.val hsv; dsimp only at this; omega)
    rw [he, hb]

/-- A move that keeps the coloring has the empty route. -/
private lemma cmpLabel_self {x : (rectGridGraph 1 n).Coloring (Fin 3)} (h : ∃ θ, pathStep x θ = x) :
    cmpLabel x x = 0 := by
  rw [cmpLabel, dite_eq_left h]
  have hθ := h.choose_spec
  have hv : seedVal h.choose = pathVec x h.choose.fst.val := by
    have e := pathCoord_pathStep x h.choose h.choose.fst
    rw [hθ, ite_eq_left rfl] at e
    rw [pathVec_val, e]
  unfold pathLabel
  by_cases h0 : h.choose.fst.val = 0
  · rw [ite_eq_left h0, ite_eq_left (by rw [hv, h0])]
  · rw [ite_eq_right h0, ite_eq_left hv]

private lemma pathEdges_pathCmp_self {x : (rectGridGraph 1 n).Coloring (Fin 3)}
    (h : ∃ θ, pathStep x θ = x) : pathEdges (pathCmp x x) = [] := by
  rw [pathCmp_of_exists h, cmpLabel_self h]
  refine List.eq_nil_of_length_eq_zero ?_
  rw [length_pathEdges_scanl]
  simp [pathRoute]

open Classical in
/-- **Total visits, sharp form**: the comparison paths of all moves together use a step
$(z, w)$ of Glauber dynamics at most $8 (n + 2)$ times, and never use a pair that is not
a step. -/
private theorem sum_count_pathCmp_le_sharp (hn : 2 ≤ n) {z w : (rectGridGraph 1 n).Coloring (Fin 3)}
    (hzw : z ≠ w) :
    ∑ x, ∑ y, (if ∃ θ, pathStep x θ = y then (pathEdges (pathCmp x y)).count (z, w) else 0) ≤
      if (glauberGraph 1 n).Adj z w then 8 * (n + 2) else 0 := by
  split_ifs with hadj
  swap
  · refine le_of_eq (sum_eq_zero fun x _ ↦ sum_eq_zero fun y _ ↦ ?_)
    split_ifs with h
    · rw [List.count_eq_zero]
      intro hmem
      rw [pathCmp_of_exists h] at hmem
      obtain ⟨c, rfl⟩ := exists_eq_of_mem_pathEdges_scanl _ _ _ hmem
      exact hadj (glauberGraph_adj_pathFlip hzw)
    · rfl
  by_cases hc : ∃ c₀, pathFlip z c₀ = w
  swap
  · refine le_of_eq_of_le (sum_eq_zero fun x _ ↦ sum_eq_zero fun y _ ↦ ?_) (Nat.zero_le _)
    split_ifs with h
    · rw [List.count_eq_zero]
      intro hmem
      rw [pathCmp_of_exists h] at hmem
      obtain ⟨c, hcw⟩ := exists_eq_of_mem_pathEdges_scanl _ _ _ hmem
      exact hc ⟨c, hcw.symm⟩
    · rfl
  obtain ⟨c₀, hc₀⟩ := hc
  have hxy : ∀ x y, (if ∃ θ, pathStep x θ = y then (pathEdges (pathCmp x y)).count (z, w)
      else 0) ≤ ∑ s ∈ range (4 * n + 4), if (x, y) ∈ cmpVisits z s ∧
        (pathRoute n (cmpLabel x y))[s]? = some c₀ then 1 else 0 := by
    intro x y
    split_ifs with h
    · rw [pathCmp_of_exists h]
      refine (count_pathEdges_scanl_le_getElem? _ _ _ _ _).trans ?_
      refine (sum_le_sum fun s hs ↦ ?_).trans
        (sum_le_sum_of_subset (range_subset_range.mpr (length_pathRoute_le n _)))
      rw [mem_range] at hs
      by_cases h1 : ((pathRoute n (cmpLabel x y)).take s).foldl pathFlip x = z ∧
          ∃ c, (pathRoute n (cmpLabel x y))[s]? = some c ∧ pathFlip z c = w
      · obtain ⟨hv, c, hcs, hcw⟩ := h1
        obtain rfl : c = c₀ := eq_of_pathFlip_eq hzw hcw hc₀
        have hmem : (x, y) ∈ cmpVisits z s := by
          simp only [cmpVisits, mem_filter, mem_univ, true_and]
          exact ⟨h, hs, hv⟩
        rw [ite_eq_left ⟨hv, c, hcs, hcw⟩, ite_eq_left ⟨hmem, hcs⟩]
      · rw [ite_eq_right h1]
        exact Nat.zero_le _
    · exact Nat.zero_le _
  have hcard : ∀ s, (univ.filter fun xy : (rectGridGraph 1 n).Coloring (Fin 3) ×
      (rectGridGraph 1 n).Coloring (Fin 3) ↦ xy ∈ cmpVisits z s ∧
        (pathRoute n (cmpLabel xy.fst xy.snd))[s]? = some c₀).card ≤
      ((range (n + 2)).filter fun k ↦ (pathRoute n k)[s]? = some c₀).card := by
    intro s
    refine card_le_card_of_injOn (fun xy ↦ cmpLabel xy.fst xy.snd) (fun xy hxy ↦ ?_) ?_
    · simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hxy
      simp only [coe_filter, mem_range, Set.mem_ofPred_eq]
      exact ⟨Nat.lt_succ_of_le (cmpLabel_le _ _), hxy.right⟩
    rintro ⟨x, y⟩ hxy ⟨x', y'⟩ hxy' hl
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hxy hxy'
    simp only at hl
    have hv := hxy.left
    have hv' := hxy'.left
    simp only [cmpVisits, mem_filter, mem_univ, true_and] at hv hv'
    have hx : x = x' := foldl_injective pathFlip pathFlip_injective _
      (show ((pathRoute n (cmpLabel x y)).take s).foldl pathFlip x =
        ((pathRoute n (cmpLabel x y)).take s).foldl pathFlip x' by
        rw [hv.right.right, hl, hv'.right.right])
    subst hx
    have hy := foldl_pathRoute_cmpLabel hn hv.left
    rw [hl, foldl_pathRoute_cmpLabel hn hv'.left] at hy
    rw [hy]
  calc _ ≤ ∑ x, ∑ y, ∑ s ∈ range (4 * n + 4), (if (x, y) ∈ cmpVisits z s ∧
          (pathRoute n (cmpLabel x y))[s]? = some c₀ then 1 else 0) :=
        sum_le_sum fun x _ ↦ sum_le_sum fun y _ ↦ hxy x y
    _ = ∑ s ∈ range (4 * n + 4), (univ.filter fun xy : (rectGridGraph 1 n).Coloring (Fin 3) ×
          (rectGridGraph 1 n).Coloring (Fin 3) ↦ xy ∈ cmpVisits z s ∧
            (pathRoute n (cmpLabel xy.fst xy.snd))[s]? = some c₀).card := by
        rw [← Fintype.sum_prod_type', sum_comm]
        refine sum_congr rfl fun s _ ↦ ?_
        rw [sum_boole]
        simp
    _ ≤ ∑ s ∈ range (4 * n + 4), ((range (n + 2)).filter fun k ↦
          (pathRoute n k)[s]? = some c₀).card := sum_le_sum fun s _ ↦ hcard s
    _ = ∑ k ∈ range (n + 2), ∑ s ∈ range (4 * n + 4),
          (if (pathRoute n k)[s]? = some c₀ then 1 else 0) := by
        simp only [card_filter]
        rw [sum_comm]
    _ = ∑ k ∈ range (n + 2), (pathRoute n k).count c₀ :=
        sum_congr rfl fun k _ ↦ sum_range_getElem?_eq_count _ _ (length_pathRoute_le n k)
    _ ≤ ∑ _k ∈ range (n + 2), 8 := sum_le_sum fun k _ ↦ count_pathRoute_le n k c₀
    _ = 8 * (n + 2) := by
        rw [sum_const, card_range, smul_eq_mul]
        ring

open Classical in
/-- **The load bound, sharp form**: the load of the suffix-shift chain through a step of Glauber
dynamics is at most $12 (4 n + 4)(n + 2)$ times the Glauber flow through it. -/
theorem pathLoad_pathCmp_le_sharp (hn : 2 ≤ n) {z w : (rectGridGraph 1 n).Coloring (Fin 3)}
    (hzw : z ≠ w) :
    pathLoad (uniformDist ((rectGridGraph 1 n).Coloring (Fin 3))) (pathMatrix n) pathCmp z w ≤
      (12 * (4 * n + 4) * (n + 2) : ℝ) *
        (uniformDist ((rectGridGraph 1 n).Coloring (Fin 3)) z *
          glauberGridColoringMatrix 1 n 3 z w) := by
  set S := ∑ x, ∑ y, (univ.filter fun θ : PathSeed n ↦ pathStep x θ = y).card *
    ((pathEdges (pathCmp x y)).length * (pathEdges (pathCmp x y)).count (z, w)) with hSdef
  have hload : pathLoad (uniformDist ((rectGridGraph 1 n).Coloring (Fin 3))) (pathMatrix n)
      pathCmp z w = (Fintype.card ((rectGridGraph 1 n).Coloring (Fin 3)) : ℝ)⁻¹ /
        Fintype.card (PathSeed n) * (S : ℝ) := by
    simp only [hSdef, pathLoad_def, uniformDist_apply, pathMatrix_def, seedMatrix_apply]
    push_cast
    rw [mul_sum]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [mul_sum]
    refine sum_congr rfl fun y _ ↦ ?_
    ring
  have hterm : ∀ x y, (univ.filter fun θ : PathSeed n ↦ pathStep x θ = y).card *
      ((pathEdges (pathCmp x y)).length * (pathEdges (pathCmp x y)).count (z, w)) ≤
      3 * ((4 * n + 4) *
        (if ∃ θ, pathStep x θ = y then (pathEdges (pathCmp x y)).count (z, w) else 0)) := by
    intro x y
    by_cases h : ∃ θ, pathStep x θ = y
    · rw [ite_eq_left h]
      rcases eq_or_ne x y with rfl | hne
      · rw [pathEdges_pathCmp_self h]
        simp
      refine Nat.mul_le_mul (card_filter_pathStep_eq_le hne) (Nat.mul_le_mul_right _ ?_)
      rw [pathCmp_of_exists h, length_pathEdges_scanl]
      exact length_pathRoute_le n _
    · have h0 : (univ.filter fun θ : PathSeed n ↦ pathStep x θ = y).card = 0 :=
        card_eq_zero.mpr (filter_eq_empty_iff.mpr fun θ _ hθ ↦ h ⟨θ, hθ⟩)
      rw [h0, zero_mul]
      exact Nat.zero_le _
  have hS : S ≤ 3 * ((4 * n + 4) *
      (if (glauberGraph 1 n).Adj z w then 8 * (n + 2) else 0)) := by
    calc S ≤ ∑ x, ∑ y, 3 * ((4 * n + 4) *
          (if ∃ θ, pathStep x θ = y then (pathEdges (pathCmp x y)).count (z, w) else 0)) :=
          sum_le_sum fun x _ ↦ sum_le_sum fun y _ ↦ hterm x y
      _ = 3 * ((4 * n + 4) * ∑ x, ∑ y,
          (if ∃ θ, pathStep x θ = y then (pathEdges (pathCmp x y)).count (z, w) else 0)) := by
          simp only [mul_sum]
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (sum_count_pathCmp_le_sharp hn hzw))
  have hΘ : (Fintype.card (PathSeed n) : ℝ) = n * 6 := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    push_cast
    ring
  have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  rw [hload, uniformDist_apply]
  by_cases hadj : (glauberGraph 1 n).Adj z w
  · have hP := le_glauberGridColoringMatrix_of_adj hadj
    rw [ite_eq_left hadj] at hS
    have hS' : (S : ℝ) ≤ 3 * ((4 * n + 4) * (8 * (n + 2))) := by exact_mod_cast hS
    calc _ ≤ (Fintype.card ((rectGridGraph 1 n).Coloring (Fin 3)) : ℝ)⁻¹ /
          Fintype.card (PathSeed n) * (3 * ((4 * n + 4) * (8 * (n + 2)))) :=
          mul_le_mul_of_nonneg_left hS' (by positivity)
      _ = (12 * (4 * n + 4) * (n + 2) : ℝ) *
          ((Fintype.card ((rectGridGraph 1 n).Coloring (Fin 3)) : ℝ)⁻¹ *
            (1 / ((1 * n * 3 : ℕ) : ℝ))) := by
          rw [hΘ]
          push_cast
          field_simp
          ring
      _ ≤ _ := by gcongr
  · rw [ite_eq_right hadj, mul_zero, mul_zero] at hS
    have hS0 : S = 0 := by omega
    rw [hS0, Nat.cast_zero, mul_zero]
    have hP : 0 ≤ glauberGridColoringMatrix 1 n 3 z w := by
      rw [glauberGridColoringMatrix_apply]
      positivity
    positivity

end LoadSharp

/-! ### Quartic mixing of Glauber dynamics on a path -/

section GlauberPathQuartic

open PaperLib.MarkovChain

/-- **Comparison of spectral gaps, sharp form**: the absolute spectral gap of Glauber dynamics on
the $1 \times n$ grid is at least $\min(\gamma / A, 2/3)$, where $\gamma$ is the spectral gap of
the suffix-shift chain and $A = 12 (4 n + 4)(n + 2)$. -/
private theorem min_spectralGap_pathMatrix_div_le_absSpectralGap_sharp (hn : 2 ≤ n) :
    min ((pathMatrix n).spectralGap / (12 * (4 * n + 4) * (n + 2) : ℝ)) (2 * (1 / 3)) ≤
      (glauberGridColoringMatrix 1 n 3).absSpectralGap := by
  have := nontrivial_coloring (m := 1) (n := n) le_rfl (by omega)
  refine min_spectralGap_div_le_absSpectralGap_of_pathLoad_le (by positivity)
    (isStochasticMatrix_glauberGridColoringMatrix le_rfl (by omega) (by norm_num))
    (isReversibleMeasure_glauberGridColoringMatrix_uniformDist 1 n 3)
    (isStochasticMatrix_pathMatrix (by omega)) (isReversibleMeasure_pathMatrix_uniformDist n)
    (isProbDist_uniformDist _) (fun x ↦ ?_) pathCmp pathCmp_head? (pathCmp_getLast? hn)
    (fun z w hzw ↦ pathLoad_pathCmp_le_sharp hn hzw)
    (third_le_glauberGridColoringMatrix_self le_rfl (by omega))
  rw [uniformDist_apply]
  exact inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)

/-- **Relaxation time of Glauber dynamics on a path**: for $n \ge 2$ it is at most $360 n^3$. -/
theorem relaxationTime_glauberGridColoringMatrix_one_le (hn : 2 ≤ n) :
    (glauberGridColoringMatrix 1 n 3).relaxationTime ≤ 360 * (n : ℝ) ^ 3 := by
  have := nontrivial_coloring (m := 1) (n := n) le_rfl (by omega)
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  set A : ℝ := 12 * (4 * n + 4) * (n + 2) with hA
  set T : ℝ := 2 * n + 1 with hT
  have hA0 : 0 < A := by positivity
  have hT0 : 0 < T := by positivity
  have hspec : T⁻¹ ≤ (pathMatrix n).spectralGap :=
    (inv_two_mul_add_one_le_absSpectralGap_pathMatrix hn).trans (absSpectralGap_le_spectralGap _)
  have hg : min (T⁻¹ / A) (2 * (1 / 3)) ≤ (glauberGridColoringMatrix 1 n 3).absSpectralGap :=
    (min_le_min_right _ (div_le_div_of_nonneg_right hspec hA0.le)).trans
      (min_spectralGap_pathMatrix_div_le_absSpectralGap_sharp hn)
  have hg0 : 0 < min (T⁻¹ / A) (2 * (1 / 3)) := lt_min (by positivity) (by norm_num)
  have hAT : A * T ≤ 360 * (n : ℝ) ^ 3 := by
    calc A * T ≤ 12 * (6 * n) * (2 * n) * (5 / 2 * n) := by
          simp only [hA, hT]
          gcongr <;> linarith
      _ = 360 * (n : ℝ) ^ 3 := by ring
  have hn3 : (3 / 2 : ℝ) ≤ 360 * (n : ℝ) ^ 3 := by
    have : (8 : ℝ) ≤ (n : ℝ) ^ 3 := by
      have := pow_le_pow_left₀ (by norm_num) hn' 3
      norm_num at this
      linarith
    linarith
  rw [relaxationTime_def]
  refine (one_div_le_one_div_of_le hg0 hg).trans ?_
  rcases min_cases (T⁻¹ / A) (2 * (1 / 3)) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
  · rw [one_div_div, div_inv_eq_mul]
    exact hAT
  · norm_num
    linarith

/-- **Quartic mixing of Glauber dynamics on a path**: for $n \ge 1$, Glauber dynamics on proper
$3$-colorings of the $1 \times n$ grid mixes to total-variation distance $1/4$ within $1440 n^4$
steps. -/
theorem mixingTime_glauberGridColoringMatrix_one_le_pow_four (hn : 1 ≤ n) :
    ((glauberGridColoringMatrix 1 n 3).mixingTime
        (uniformDist ((rectGridGraph 1 n).Coloring (Fin 3))) (1 / 4) : ℝ) ≤
      1440 * (n : ℝ) ^ 4 := by
  rcases Nat.lt_or_ge n 2 with h | hn2
  · obtain rfl : n = 1 := by omega
    rw [mixingTime_glauberGridColoringMatrix_one_one_three.left]
    norm_num
  have := nontrivial_coloring (m := 1) (n := n) le_rfl (by omega)
  have hP := isStochasticMatrix_glauberGridColoringMatrix (m := 1) (n := n) (q := 3)
    le_rfl (by omega) (by norm_num)
  have hPrim := isPrimitive_glauberGridColoringMatrix (m := 1) (n := n) le_rfl (by omega)
  have hrev := isReversibleMeasure_glauberGridColoringMatrix_uniformDist 1 n 3
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hinf : univ.inf' univ_nonempty (uniformDist ((rectGridGraph 1 n).Coloring (Fin 3))) =
      (Fintype.card ((rectGridGraph 1 n).Coloring (Fin 3)) : ℝ)⁻¹ := by
    rw [uniformDist_def, inf'_const]
  have hN1 : (1 : ℝ) ≤ Fintype.card ((rectGridGraph 1 n).Coloring (Fin 3)) :=
    Nat.one_le_cast.mpr Fintype.card_pos
  have hεπ : (1 / 4 : ℝ) * univ.inf' univ_nonempty
      (uniformDist ((rectGridGraph 1 n).Coloring (Fin 3))) ≤ 1 := by
    rw [hinf]
    have : (Fintype.card ((rectGridGraph 1 n).Coloring (Fin 3)) : ℝ)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ hN1
    linarith
  have hup := mixingTime_le_relaxationTime_mul_log_inv_mul hP hPrim hrev
    (isProbDist_uniformDist _) (ε := 1 / 4) (by norm_num) hεπ
  rw [hinf] at hup
  have hlogN : (1 / 4 * (Fintype.card ((rectGridGraph 1 n).Coloring (Fin 3)) : ℝ)⁻¹)⁻¹ =
      4 * Fintype.card ((rectGridGraph 1 n).Coloring (Fin 3)) := by
    field_simp
  rw [hlogN] at hup
  have hN : (Fintype.card ((rectGridGraph 1 n).Coloring (Fin 3)) : ℝ) ≤ 3 ^ (1 * n) := by
    exact_mod_cast card_coloring_le 1 n
  have hlog : Real.log (4 * Fintype.card ((rectGridGraph 1 n).Coloring (Fin 3))) ≤ 4 * n := by
    have h1 : Real.log (4 * Fintype.card ((rectGridGraph 1 n).Coloring (Fin 3))) ≤
        Real.log (4 * 3 ^ (1 * n)) :=
      Real.log_le_log (by positivity) (by linarith)
    have h2 : Real.log (4 * (3 : ℝ) ^ (1 * n)) = Real.log 4 + (1 * n : ℕ) * Real.log 3 := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    have h3 : Real.log 4 ≤ 3 := by
      linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)]
    have h4 : Real.log 3 ≤ 2 := by
      linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)]
    have h5 : ((1 * n : ℕ) : ℝ) = n := by
      push_cast
      ring
    rw [h2, h5] at h1
    nlinarith
  have hlog0 : 0 ≤ Real.log (4 * Fintype.card ((rectGridGraph 1 n).Coloring (Fin 3))) :=
    Real.log_nonneg (by linarith)
  calc _ ≤ _ := hup
    _ ≤ 360 * (n : ℝ) ^ 3 * (4 * n) :=
        mul_le_mul (relaxationTime_glauberGridColoringMatrix_one_le hn2) hlog hlog0
          (by positivity)
    _ = 1440 * (n : ℝ) ^ 4 := by ring

end GlauberPathQuartic

end ProbabilityTheory
