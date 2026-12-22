module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Maps

import Mathlib.Order.Preorder.Finite
import Mathlib.Tactic.FinCases

/-!
# Andrásfai Graphs and Graph Blow-Ups

This module introduces the family of Andrásfai graphs `Γ_d`
(`PaperLib.SimpleGraph.andrasfaiGraph d`) on `Fin (3 * d - 1)` together with the general notion
of graph blow-ups (`PaperLib.SimpleGraph.IsBlowupOf`, `PaperLib.SimpleGraph.IsBlowup`), proved
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

For `d ≥ 1`, two vertices `u, v : Fin (3 * d - 1)` are adjacent in `andrasfaiGraph d` iff their
circular distance modulo `3 * d - 1` lies in `[d, 2 * d - 1]`, equivalently iff
`d ≤ max u.val v.val - min u.val v.val ≤ 2 * d - 1`. In particular, `Γ_1 ≃g K_2`,
`Γ_2 ≃g C_5`, and every `Γ_d` (`d ≥ 1`) is `d`-regular, triangle-free, `3`-colorable, with
independence number `d` and maximal independent sets given precisely by cyclic intervals of
length `d`.

## Main definitions

- `PaperLib.SimpleGraph.andrasfaiGraph`: the Andrásfai graph `Γ_d` on `Fin (3 * d - 1)`.
- `PaperLib.SimpleGraph.andrasfaiGraphShiftIso`: cyclic shift automorphism of `Γ_d`.
- `PaperLib.SimpleGraph.andrasfaiGraphOneIsoTop`,
  `PaperLib.SimpleGraph.andrasfaiGraphTwoIsoCycleGraphFive`: explicit isomorphisms `Γ_1 ≃g K_2`
  and `Γ_2 ≃g C_5`.
- `PaperLib.SimpleGraph.andrasfaiGraphColoringThree`: canonical proper `3`-coloring of `Γ_d`.
- `PaperLib.SimpleGraph.andrasfaiInterval`: cyclic interval of length `d` in `Fin (3 * d - 1)`.
- `PaperLib.SimpleGraph.andrasfaiGraphSuccHom`: canonical homomorphism `Γ_d →g Γ_{d + 1}` for
  `d ≥ 1`.
- `PaperLib.SimpleGraph.IsBlowupOf`, `PaperLib.SimpleGraph.IsBlowup`,
  `PaperLib.SimpleGraph.IsBlowupOf.toHom`: graph blow-ups along a map and their underlying
  homomorphisms.

## Main results

- `PaperLib.SimpleGraph.isRegularOfDegree_andrasfaiGraph`,
  `PaperLib.SimpleGraph.minDegree_andrasfaiGraph`,
  `PaperLib.SimpleGraph.maxDegree_andrasfaiGraph`: `d`-regularity of `Γ_d` for `d ≥ 1`.
- `PaperLib.SimpleGraph.cliqueFree_three_andrasfaiGraph`: triangle-freeness of `Γ_d`.
- `PaperLib.SimpleGraph.colorable_three_andrasfaiGraph`,
  `PaperLib.SimpleGraph.chromaticNumber_andrasfaiGraph`: `3`-colorability and chromatic number `3`
  (for `d ≥ 2`).
- `PaperLib.SimpleGraph.exists_subset_andrasfaiInterval_of_isIndepSet`,
  `PaperLib.SimpleGraph.indepNum_andrasfaiGraph`,
  `PaperLib.SimpleGraph.maximal_isIndepSet_andrasfaiGraph_iff`: independence number `d` and
  cyclic-interval characterization of maximal independent sets.
- `PaperLib.SimpleGraph.isBlowupOf_iff_eq_comap`,
  `PaperLib.SimpleGraph.isBlowupOf_of_maximal_hom`,
  `PaperLib.SimpleGraph.isBlowup_of_maximal_hom`,
  `PaperLib.SimpleGraph.exists_le_maximal_hom_of_hom`: pullback equivalence, independent-set
  transfer, and maximal homomorphism characterizations of blow-ups.

## References

* B. Bollobás, *Modern Graph Theory*, Graduate Texts in Mathematics **184**, Springer, New York,
  1998, `doi:10.1007/978-1-4612-0619-4`.
* S. Jukna, *Extremal Combinatorics*, Springer, Berlin, 2011, `doi:10.1007/978-3-642-17364-6`.
* B. Andrásfai, P. Erdős, and V. T. Sós, *On the connection between chromatic number, maximal
  clique and minimal degree of a graph*, Discrete Math. **8** (1974), 205–218,
  `doi:10.1016/0012-365x(74)90133-2`.
* G. Jin, *Triangle-free four-chromatic graphs*, Discrete Math. **145** (1995), 151–170,
  `doi:10.1016/0012-365x(94)00063-o`.
* S. Brandt, *On the Structure of Dense Triangle-Free Graphs*, Combin. Probab. Comput. **8**
  (1999), 237–245, `doi:10.1017/s0963548399003831`.
* Fábio Botler, Cristina G. Fernandes, Carla N. Lintzmayer, Rui A. Lopes, Suchismita Mishra, et
  al., *Immersions of large cliques in graphs with independence number 2 and bounded maximum
  degree*, arXiv:2506.09768 (2025) (source licensed under CC BY 4.0).

## Tags

Andrásfai graph, graph blow-up, triangle-free graph, extremal graph theory, independence number
-/

public section

open SimpleGraph

namespace PaperLib.SimpleGraph

/-! ### 1. Definition and Basic Adjacency of Andrásfai Graphs -/

/-- The `d`-th Andrásfai graph `Γ_d` on `Fin (3 * d - 1)`. Two vertices `u` and `v` are adjacent
iff `d ≤ max u.val v.val - min u.val v.val ≤ 2 * d - 1`, equivalently iff their circular difference
modulo `3 * d - 1` lies in `[d, 2 * d - 1]`. For `d = 0`, this is the empty graph on `Fin 0`. -/
@[expose] def andrasfaiGraph (d : ℕ) : SimpleGraph (Fin (3 * d - 1)) where
  Adj u v :=
    d ≤ max u.val v.val - min u.val v.val ∧ max u.val v.val - min u.val v.val ≤ 2 * d - 1
  symm := ⟨fun _ _ h ↦ by simpa only [max_comm, min_comm] using h⟩
  loopless := ⟨fun u h ↦ by
    have hpos : 0 < 3 * d - 1 := Nat.zero_lt_of_lt u.isLt
    omega⟩

/-- Definitional unfolding of `andrasfaiGraph`. -/
theorem andrasfaiGraph_def (d : ℕ) :
    andrasfaiGraph d =
      { Adj := fun u v ↦
          d ≤ max u.val v.val - min u.val v.val ∧
            max u.val v.val - min u.val v.val ≤ 2 * d - 1
        symm := ⟨fun _ _ h ↦ by simpa only [max_comm, min_comm] using h⟩
        loopless := ⟨fun u h ↦ by
          have hpos : 0 < 3 * d - 1 := Nat.zero_lt_of_lt u.isLt
          omega⟩ } :=
  rfl

/-- Adjacency in `andrasfaiGraph d` is decidable. -/
instance instDecidableRelAndrasfaiGraphAdj (d : ℕ) :
    DecidableRel (andrasfaiGraph d).Adj :=
  fun u v ↦ inferInstanceAs
    (Decidable (d ≤ max u.val v.val - min u.val v.val ∧
      max u.val v.val - min u.val v.val ≤ 2 * d - 1))

@[simp]
theorem andrasfaiGraph_adj {d : ℕ} {u v : Fin (3 * d - 1)} :
    (andrasfaiGraph d).Adj u v ↔
      d ≤ max u.val v.val - min u.val v.val ∧
        max u.val v.val - min u.val v.val ≤ 2 * d - 1 :=
  Iff.rfl

/-- Circular-difference characterization of adjacency in `andrasfaiGraph d`:
two vertices `u` and `v` are adjacent iff `(v - u) mod (3 * d - 1)` lies in `[d, 2 * d - 1]`. -/
theorem andrasfaiGraph_adj_iff_mod {d : ℕ} {u v : Fin (3 * d - 1)} :
    (andrasfaiGraph d).Adj u v ↔
      d ≤ (v.val + (3 * d - 1) - u.val) % (3 * d - 1) ∧
        (v.val + (3 * d - 1) - u.val) % (3 * d - 1) ≤ 2 * d - 1 := by
  have hu := u.isLt
  have hv := v.isLt
  have hmod :
      (v.val + (3 * d - 1) - u.val) % (3 * d - 1) =
        if u.val ≤ v.val then v.val - u.val else 3 * d - 1 - (u.val - v.val) := by
    split_ifs with h
    · have h1 : v.val + (3 * d - 1) - u.val = (v.val - u.val) + (3 * d - 1) := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · have h1 : v.val + (3 * d - 1) - u.val = 3 * d - 1 - (u.val - v.val) := by omega
      rw [h1, Nat.mod_eq_of_lt (by omega)]
  rw [andrasfaiGraph_adj, hmod]
  split_ifs with h <;> omega

theorem andrasfaiGraph_zero_eq_bot : andrasfaiGraph 0 = ⊥ := by
  ext u v
  exact u.elim0

theorem andrasfaiGraph_one_eq_top : andrasfaiGraph 1 = ⊤ := by
  ext u v
  simp only [andrasfaiGraph_adj, top_adj, ne_eq, Fin.ext_iff]
  omega

/-! ### 2. Cyclic Shift Automorphisms and Small Isomorphisms -/

private lemma mod_add_cancel {n x y r : ℕ} (hx : x < n) (hy : y < n) (hr : r < n)
    (h : (x + r) % n = (y + r) % n) : x = y := by
  have hmod : ∀ z : ℕ, z < n → (z + r) % n = if z + r < n then z + r else z + r - n := by
    intro z hz
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · have hsub : z + r = (z + r - n) + n := by omega
      conv_lhs => rw [hsub]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  rw [hmod x hx, hmod y hy] at h
  split_ifs at h <;> omega

private lemma mod_sub_add_mod {n k a b : ℕ} (ha : a < n) :
    ((b + k) % n + n - (a + k) % n) % n = (b + n - a) % n := by
  have hn : 0 < n := Nat.zero_lt_of_lt ha
  have hr : (a + k) % n < n := Nat.mod_lt _ hn
  refine mod_add_cancel (Nat.mod_lt _ hn) (Nat.mod_lt _ hn) hr ?_
  have h1 : (((b + k) % n + n - (a + k) % n) % n + (a + k) % n) % n = (b + k) % n := by
    rw [Nat.mod_add_mod, Nat.sub_add_cancel (by omega), Nat.add_mod_right, Nat.mod_mod]
  have h2 : ((b + n - a) % n + (a + k) % n) % n = (b + k) % n := by
    rw [Nat.mod_add_mod, Nat.add_mod_mod]
    have heq : b + n - a + (a + k) = b + k + n := by omega
    rw [heq, Nat.add_mod_right]
  rw [h1, h2]

/-- Cyclic shift by `k` as a graph automorphism of `andrasfaiGraph d`. -/
def andrasfaiGraphShiftIso (d k : ℕ) : andrasfaiGraph d ≃g andrasfaiGraph d where
  toFun v := ⟨(v.val + k) % (3 * d - 1), Nat.mod_lt _ (Nat.zero_lt_of_lt v.isLt)⟩
  invFun v :=
    ⟨(v.val + (3 * d - 1 - k % (3 * d - 1))) % (3 * d - 1),
      Nat.mod_lt _ (Nat.zero_lt_of_lt v.isLt)⟩
  left_inv v := by
    ext
    have hv := v.isLt
    have hn : 0 < 3 * d - 1 := Nat.zero_lt_of_lt hv
    have hk : k % (3 * d - 1) < 3 * d - 1 := Nat.mod_lt k hn
    dsimp only
    rw [Nat.mod_add_mod, Nat.add_assoc, ← Nat.add_mod_mod, ← Nat.mod_add_mod k,
      Nat.add_sub_of_le hk.le, Nat.mod_self, Nat.add_zero, Nat.mod_eq_of_lt hv]
  right_inv v := by
    ext
    have hv := v.isLt
    have hn : 0 < 3 * d - 1 := Nat.zero_lt_of_lt hv
    have hk : k % (3 * d - 1) < 3 * d - 1 := Nat.mod_lt k hn
    dsimp only
    rw [Nat.mod_add_mod, Nat.add_assoc, ← Nat.add_mod_mod, ← Nat.add_mod_mod (_ - _),
      Nat.sub_add_cancel hk.le, Nat.mod_self, Nat.add_zero, Nat.mod_eq_of_lt hv]
  map_rel_iff' {u v} := by
    simp only [Equiv.coe_fn_mk, andrasfaiGraph_adj_iff_mod]
    rw [mod_sub_add_mod u.isLt]

@[simp]
theorem andrasfaiGraphShiftIso_apply (d k : ℕ) (v : Fin (3 * d - 1)) :
    (andrasfaiGraphShiftIso d k v).val = (v.val + k) % (3 * d - 1) := by
  rfl

@[simp]
theorem andrasfaiGraphShiftIso_symm_apply (d k : ℕ) (v : Fin (3 * d - 1)) :
    ((andrasfaiGraphShiftIso d k).symm v).val =
      (v.val + (3 * d - 1 - k % (3 * d - 1))) % (3 * d - 1) := by
  rfl

@[simp]
theorem andrasfaiGraphShiftIso_zero (d : ℕ) :
    andrasfaiGraphShiftIso d 0 = Iso.refl := by
  ext v
  simp [Nat.mod_eq_of_lt v.isLt]

theorem andrasfaiGraphShiftIso_comp (d k₁ k₂ : ℕ) :
    (andrasfaiGraphShiftIso d k₂).comp (andrasfaiGraphShiftIso d k₁) =
      andrasfaiGraphShiftIso d (k₁ + k₂) := by
  ext v
  change ((v.val + k₁) % (3 * d - 1) + k₂) % (3 * d - 1) = (v.val + (k₁ + k₂)) % (3 * d - 1)
  rw [Nat.mod_add_mod, Nat.add_assoc]

/-- Explicit graph isomorphism `andrasfaiGraph 1 ≃g (⊤ : SimpleGraph (Fin 2))`. -/
def andrasfaiGraphOneIsoTop : andrasfaiGraph 1 ≃g (⊤ : SimpleGraph (Fin 2)) where
  toEquiv := Equiv.refl (Fin 2)
  map_rel_iff' {u v} := by
    simp [andrasfaiGraph_one_eq_top]

@[simp]
theorem andrasfaiGraphOneIsoTop_apply (v : Fin 2) :
    andrasfaiGraphOneIsoTop v = v := by
  rfl

@[simp]
theorem andrasfaiGraphOneIsoTop_symm_apply (v : Fin 2) :
    andrasfaiGraphOneIsoTop.symm v = v := by
  rfl

/-- Explicit graph isomorphism `andrasfaiGraph 2 ≃g cycleGraph 5`, sending `v ↦ 3 * v mod 5`
with inverse `w ↦ 2 * w mod 5`. -/
def andrasfaiGraphTwoIsoCycleGraphFive : andrasfaiGraph 2 ≃g cycleGraph 5 where
  toFun v := ⟨(3 * v.val) % 5, Nat.mod_lt _ (by decide)⟩
  invFun w := ⟨(2 * w.val) % 5, Nat.mod_lt _ (by decide)⟩
  left_inv v := by
    fin_cases v <;> decide
  right_inv w := by
    fin_cases w <;> decide
  map_rel_iff' {u v} := by
    fin_cases u <;> fin_cases v <;> decide

@[simp]
theorem andrasfaiGraphTwoIsoCycleGraphFive_apply (v : Fin 5) :
    (andrasfaiGraphTwoIsoCycleGraphFive v).val = (3 * v.val) % 5 := by
  rfl

@[simp]
theorem andrasfaiGraphTwoIsoCycleGraphFive_symm_apply (w : Fin 5) :
    (andrasfaiGraphTwoIsoCycleGraphFive.symm w).val = (2 * w.val) % 5 := by
  rfl

/-! ### 3. Regularity, Degree, Triangle-Freeness, and 3-Colorability -/

private lemma degree_andrasfaiGraph_zero {d : ℕ} (hd : 1 ≤ d) :
    (andrasfaiGraph d).degree ⟨0, by omega⟩ = d := by
  rw [SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter]
  have hcard :
      (Finset.univ.filter (fun w : Fin (3 * d - 1) ↦
          (andrasfaiGraph d).Adj ⟨0, by omega⟩ w)).card =
        (Finset.Ico d (2 * d)).card := by
    refine Finset.card_bij (fun w _ ↦ w.val) ?_ ?_ ?_
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, andrasfaiGraph_adj,
        Finset.mem_Ico] at hw ⊢
      omega
    · intro w₁ _ w₂ _ h
      exact Fin.ext h
    · intro k hk
      simp only [Finset.mem_Ico] at hk
      refine ⟨⟨k, by omega⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, andrasfaiGraph_adj]
      omega
  rw [hcard, Nat.card_Ico]
  omega

/-- For `d ≥ 1`, every vertex of `andrasfaiGraph d` has degree `d`. -/
theorem degree_andrasfaiGraph {d : ℕ} (hd : 1 ≤ d) (v : Fin (3 * d - 1)) :
    (andrasfaiGraph d).degree v = d := by
  have h0 : andrasfaiGraphShiftIso d v.val ⟨0, by omega⟩ = v := by
    ext
    simp [Nat.mod_eq_of_lt v.isLt]
  rw [← h0, (andrasfaiGraphShiftIso d v.val).degree_eq, degree_andrasfaiGraph_zero hd]

/-- For `d ≥ 1`, `andrasfaiGraph d` is `d`-regular. -/
theorem isRegularOfDegree_andrasfaiGraph {d : ℕ} (hd : 1 ≤ d) :
    (andrasfaiGraph d).IsRegularOfDegree d :=
  degree_andrasfaiGraph hd

/-- For `d ≥ 1`, the minimum degree of `andrasfaiGraph d` is `d`. -/
theorem minDegree_andrasfaiGraph {d : ℕ} (hd : 1 ≤ d) :
    (andrasfaiGraph d).minDegree = d := by
  have : Nonempty (Fin (3 * d - 1)) := ⟨⟨0, by omega⟩⟩
  obtain ⟨v, hv⟩ := (andrasfaiGraph d).exists_minimal_degree_vertex
  rw [hv, degree_andrasfaiGraph hd v]

/-- For `d ≥ 1`, the maximum degree of `andrasfaiGraph d` is `d`. -/
theorem maxDegree_andrasfaiGraph {d : ℕ} (hd : 1 ≤ d) :
    (andrasfaiGraph d).maxDegree = d := by
  have : Nonempty (Fin (3 * d - 1)) := ⟨⟨0, by omega⟩⟩
  obtain ⟨v, hv⟩ := (andrasfaiGraph d).exists_maximal_degree_vertex
  rw [hv, degree_andrasfaiGraph hd v]

/-- Every Andrásfai graph `andrasfaiGraph d` is triangle-free. -/
theorem cliqueFree_three_andrasfaiGraph (d : ℕ) :
    (andrasfaiGraph d).CliqueFree 3 := by
  intro s hs
  rw [isNClique_iff, Finset.card_eq_three] at hs
  obtain ⟨hcl, a, b, c, hab, hac, hbc, rfl⟩ := hs
  have h1 : (andrasfaiGraph d).Adj a b := hcl (by simp) (by simp) hab
  have h2 : (andrasfaiGraph d).Adj a c := hcl (by simp) (by simp) hac
  have h3 : (andrasfaiGraph d).Adj b c := hcl (by simp) (by simp) hbc
  rw [andrasfaiGraph_adj] at h1 h2 h3
  omega

/-- Canonical proper `3`-coloring of `andrasfaiGraph d` partitioning `Fin (3 * d - 1)` into
`[0, d)`, `[d, 2 * d)`, and `[2 * d, 3 * d - 1)`. -/
def andrasfaiGraphColoringThree (d : ℕ) : (andrasfaiGraph d).Coloring (Fin 3) :=
  Coloring.mk
    (fun v ↦ if v.val < d then 0 else if v.val < 2 * d then 1 else 2)
    (fun {u v} huv hcol ↦ by
      rw [andrasfaiGraph_adj] at huv
      have hu := u.isLt
      have hv := v.isLt
      split_ifs at hcol <;> omega)

@[simp]
theorem andrasfaiGraphColoringThree_apply (d : ℕ) (v : Fin (3 * d - 1)) :
    andrasfaiGraphColoringThree d v =
      if v.val < d then 0 else if v.val < 2 * d then 1 else 2 := by
  rfl

/-- Every Andrásfai graph `andrasfaiGraph d` is `3`-colorable. -/
theorem colorable_three_andrasfaiGraph (d : ℕ) :
    (andrasfaiGraph d).Colorable 3 :=
  ⟨andrasfaiGraphColoringThree d⟩

/-- Every Andrásfai graph `andrasfaiGraph d` has chromatic number at most `3`. -/
theorem chromaticNumber_andrasfaiGraph_le_three (d : ℕ) :
    (andrasfaiGraph d).chromaticNumber ≤ 3 :=
  (colorable_three_andrasfaiGraph d).chromaticNumber_le

/-! ### 4. Cyclic Intervals, Independence Number, and Maximal Independent Sets -/

/-- The cyclic interval of length `d` in `Fin (3 * d - 1)` starting at `a`. -/
def andrasfaiInterval (d : ℕ) (a : Fin (3 * d - 1)) : Set (Fin (3 * d - 1)) :=
  {x | (x.val + (3 * d - 1) - a.val) % (3 * d - 1) < d}

/-- Definitional unfolding of `andrasfaiInterval`. -/
theorem andrasfaiInterval_def (d : ℕ) (a : Fin (3 * d - 1)) :
    andrasfaiInterval d a = {x | (x.val + (3 * d - 1) - a.val) % (3 * d - 1) < d} := by
  rfl

/-- Membership in `andrasfaiInterval d a` is decidable. -/
instance instDecidableMemAndrasfaiInterval (d : ℕ) (a : Fin (3 * d - 1)) :
    DecidablePred (· ∈ andrasfaiInterval d a) :=
  fun x ↦ inferInstanceAs (Decidable ((x.val + (3 * d - 1) - a.val) % (3 * d - 1) < d))

@[simp]
theorem mem_andrasfaiInterval_iff {d : ℕ} {a x : Fin (3 * d - 1)} :
    x ∈ andrasfaiInterval d a ↔ (x.val + (3 * d - 1) - a.val) % (3 * d - 1) < d :=
  Iff.rfl

private lemma mod_sub_shift_self {n a k : ℕ} (ha : a < n) (hk : k < n) :
    ((k + a) % n + n - a) % n = k := by
  have hn : 0 < n := Nat.zero_lt_of_lt ha
  have h1 := mod_sub_add_mod (n := n) (k := a) (a := 0) (b := k) hn
  rw [Nat.zero_add, Nat.mod_eq_of_lt ha, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt hk] at h1
  exact h1

/-- Every cyclic interval `andrasfaiInterval d a` is the image of `{x | x.val < d}` under the
cyclic shift automorphism `andrasfaiGraphShiftIso d a.val`. -/
theorem andrasfaiInterval_eq_image_shiftIso (d : ℕ) (a : Fin (3 * d - 1)) :
    andrasfaiInterval d a =
      (andrasfaiGraphShiftIso d a.val) '' {x : Fin (3 * d - 1) | x.val < d} := by
  ext y
  have ha := a.isLt
  have hy := y.isLt
  have hn : 0 < 3 * d - 1 := Nat.zero_lt_of_lt ha
  simp only [mem_andrasfaiInterval_iff, Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · intro hlt
    refine ⟨⟨(y.val + (3 * d - 1) - a.val) % (3 * d - 1), Nat.mod_lt _ hn⟩, hlt, ?_⟩
    ext
    simp only [andrasfaiGraphShiftIso_apply]
    rw [Nat.mod_add_mod, Nat.sub_add_cancel (by omega), Nat.add_mod_right, Nat.mod_eq_of_lt hy]
  · rintro ⟨x, hx, rfl⟩
    simp only [andrasfaiGraphShiftIso_apply]
    rw [mod_sub_shift_self ha x.isLt]
    exact hx

/-- Every cyclic interval of length `d` is an independent set of `andrasfaiGraph d`. -/
theorem isIndepSet_andrasfaiInterval (d : ℕ) (a : Fin (3 * d - 1)) :
    (andrasfaiGraph d).IsIndepSet (andrasfaiInterval d a) := by
  rw [andrasfaiInterval_eq_image_shiftIso]
  intro x hx y hy _ hadj
  rcases hx with ⟨x', hx', rfl⟩
  rcases hy with ⟨y', hy', rfl⟩
  rw [(andrasfaiGraphShiftIso d a.val).map_rel_iff, andrasfaiGraph_adj] at hadj
  simp only [Set.mem_ofPred_eq] at hx' hy'
  omega

/-- For `d ≥ 1`, every cyclic interval `andrasfaiInterval d a` has cardinality `d`. -/
theorem card_toFinset_andrasfaiInterval {d : ℕ} (hd : 1 ≤ d) (a : Fin (3 * d - 1)) :
    (andrasfaiInterval d a).toFinset.card = d := by
  have hbij :
      (andrasfaiInterval d a).toFinset.card = (Finset.range d).card := by
    refine Finset.card_bij
      (fun x _ ↦ (x.val + (3 * d - 1) - a.val) % (3 * d - 1)) ?_ ?_ ?_
    · intro x hx
      simp only [Set.mem_toFinset, mem_andrasfaiInterval_iff] at hx
      exact Finset.mem_range.mpr hx
    · intro x₁ hx₁ x₂ hx₂ heq
      have h1 : x₁ ∈ (andrasfaiGraphShiftIso d a.val) '' {x : Fin (3 * d - 1) | x.val < d} := by
        rw [← andrasfaiInterval_eq_image_shiftIso]
        exact Set.mem_toFinset.mp hx₁
      have h2 : x₂ ∈ (andrasfaiGraphShiftIso d a.val) '' {x : Fin (3 * d - 1) | x.val < d} := by
        rw [← andrasfaiInterval_eq_image_shiftIso]
        exact Set.mem_toFinset.mp hx₂
      rcases h1 with ⟨y₁, _, rfl⟩
      rcases h2 with ⟨y₂, _, rfl⟩
      simp only [andrasfaiGraphShiftIso_apply] at heq
      rw [mod_sub_shift_self a.isLt y₁.isLt, mod_sub_shift_self a.isLt y₂.isLt] at heq
      exact congrArg (andrasfaiGraphShiftIso d a.val) (Fin.ext heq)
    · intro k hk
      rw [Finset.mem_range] at hk
      refine ⟨andrasfaiGraphShiftIso d a.val ⟨k, by omega⟩, ?_, ?_⟩
      · rw [Set.mem_toFinset, andrasfaiInterval_eq_image_shiftIso]
        exact ⟨⟨k, by omega⟩, hk, rfl⟩
      · simp only [andrasfaiGraphShiftIso_apply]
        exact mod_sub_shift_self a.isLt (by omega)
  rw [hbij, Finset.card_range]

private lemma mod_diff_of_offset {n b a x : ℕ} (ha : a < n) (hb : b < n) (hx : x < n)
    (hle : (a + n - b) % n ≤ (x + n - b) % n) :
    (x + n - a) % n = (x + n - b) % n - (a + n - b) % n := by
  have hn : 0 < n := Nat.zero_lt_of_lt ha
  set sa := (a + n - b) % n
  set sx := (x + n - b) % n
  have hsa : sa < n := Nat.mod_lt _ hn
  have hsx : sx < n := Nat.mod_lt _ hn
  have h1 : (sa + b) % n = a := by
    rw [Nat.mod_add_mod, Nat.sub_add_cancel (by omega), Nat.add_mod_right, Nat.mod_eq_of_lt ha]
  have h2 : (sx + b) % n = x := by
    rw [Nat.mod_add_mod, Nat.sub_add_cancel (by omega), Nat.add_mod_right, Nat.mod_eq_of_lt hx]
  have h3 := mod_sub_add_mod (n := n) (k := b) (a := sa) (b := sx) hsa
  rw [h1, h2] at h3
  rw [h3]
  have h4 : sx + n - sa = (sx - sa) + n := by omega
  rw [h4, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

/-- For `d ≥ 1`, every independent set of `andrasfaiGraph d` is contained in a cyclic interval
`andrasfaiInterval d a` of length `d`. -/
theorem exists_subset_andrasfaiInterval_of_isIndepSet {d : ℕ} (hd : 1 ≤ d)
    {S : Set (Fin (3 * d - 1))} (hS : (andrasfaiGraph d).IsIndepSet S) :
    ∃ a : Fin (3 * d - 1), S ⊆ andrasfaiInterval d a := by
  classical
  by_cases hne : S.Nonempty
  · obtain ⟨u, hu⟩ := hne
    have hn : 0 < 3 * d - 1 := by omega
    let b : ℕ := (u.val + 2 * d) % (3 * d - 1)
    have hb : b < 3 * d - 1 := Nat.mod_lt _ hn
    let s : Fin (3 * d - 1) → ℕ := fun x ↦ (x.val + (3 * d - 1) - b) % (3 * d - 1)
    have hs_le : ∀ x ∈ S, s x ≤ 2 * d - 2 := by
      intro x hx
      have hnot : ¬ (andrasfaiGraph d).Adj u x := by
        by_cases hux : u = x
        · subst hux; exact (andrasfaiGraph d).loopless.irrefl u
        · exact hS hu hx hux
      rw [andrasfaiGraph_adj_iff_mod] at hnot
      set r := (x.val + (3 * d - 1) - u.val) % (3 * d - 1)
      have hr : r < 3 * d - 1 := Nat.mod_lt _ hn
      have hr_cases : r < d ∨ 2 * d ≤ r := by omega
      have hsb : s x = (r + (d - 1)) % (3 * d - 1) := by
        refine mod_add_cancel (Nat.mod_lt _ hn) (Nat.mod_lt _ hn) hb ?_
        have hstep : (s x + b) % (3 * d - 1) = x.val := by
          change ((x.val + (3 * d - 1) - b) % (3 * d - 1) + b) % (3 * d - 1) = x.val
          rw [Nat.mod_add_mod, Nat.sub_add_cancel (by omega), Nat.add_mod_right,
            Nat.mod_eq_of_lt x.isLt]
        have hstep2 : ((r + (d - 1)) % (3 * d - 1) + b) % (3 * d - 1) = x.val := by
          rw [Nat.mod_add_mod]
          change ((x.val + (3 * d - 1) - u.val) % (3 * d - 1) + (d - 1) +
            (u.val + 2 * d) % (3 * d - 1)) % (3 * d - 1) = x.val
          rw [Nat.add_mod_mod, Nat.add_assoc, Nat.mod_add_mod]
          have heq : x.val + (3 * d - 1) - u.val + (d - 1 + (u.val + 2 * d)) =
              x.val + (3 * d - 1) + (3 * d - 1) := by omega
          rw [heq, Nat.add_mod_right, Nat.add_mod_right, Nat.mod_eq_of_lt x.isLt]
        rw [hstep, hstep2]
      rw [hsb]
      rcases hr_cases with hlt | hge
      · rw [Nat.mod_eq_of_lt (by omega)]
        omega
      · have hwrap : r + (d - 1) = (r - 2 * d) + (3 * d - 1) := by omega
        rw [hwrap, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        omega
    have hfin_ne : S.toFinset.Nonempty := ⟨u, Set.mem_toFinset.mpr hu⟩
    obtain ⟨a, ha_fin, ha_min⟩ := Finset.exists_min_image S.toFinset s hfin_ne
    have ha : a ∈ S := Set.mem_toFinset.mp ha_fin
    refine ⟨a, fun x hx ↦ ?_⟩
    rw [mem_andrasfaiInterval_iff]
    have hle : s a ≤ s x := ha_min x (Set.mem_toFinset.mpr hx)
    have hmod := mod_diff_of_offset a.isLt hb x.isLt hle
    rw [hmod]
    by_contra hge
    have hnot : ¬ (andrasfaiGraph d).Adj a x := by
      by_cases hax : a = x
      · subst hax; exact (andrasfaiGraph d).loopless.irrefl a
      · exact hS ha hx hax
    rw [andrasfaiGraph_adj_iff_mod, hmod] at hnot
    have hsx : (x.val + (3 * d - 1) - b) % (3 * d - 1) ≤ 2 * d - 2 := hs_le x hx
    omega
  · refine ⟨⟨0, by omega⟩, ?_⟩
    rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hne]
    exact Set.empty_subset _

/-- For `d ≥ 1`, every independent set in `andrasfaiGraph d` has at most `d` vertices. -/
theorem card_le_of_isIndepSet_andrasfaiGraph {d : ℕ} (hd : 1 ≤ d)
    {s : Finset (Fin (3 * d - 1))} (hs : (andrasfaiGraph d).IsIndepSet (s : Set _)) :
    s.card ≤ d := by
  obtain ⟨a, ha⟩ := exists_subset_andrasfaiInterval_of_isIndepSet hd hs
  have hsub : s ⊆ (andrasfaiInterval d a).toFinset := by
    intro x hx
    exact Set.mem_toFinset.mpr (ha hx)
  exact (Finset.card_le_card hsub).trans (card_toFinset_andrasfaiInterval hd a).le

/-- For `d ≥ 1`, the independence number of `andrasfaiGraph d` equals `d`. -/
theorem indepNum_andrasfaiGraph {d : ℕ} (hd : 1 ≤ d) :
    (andrasfaiGraph d).indepNum = d := by
  apply le_antisymm
  · obtain ⟨s, hs⟩ := (andrasfaiGraph d).exists_isNIndepSet_indepNum
    rw [← hs.card_eq]
    exact card_le_of_isIndepSet_andrasfaiGraph hd hs.isIndepSet
  · let a : Fin (3 * d - 1) := ⟨0, by omega⟩
    have hind : (andrasfaiGraph d).IsIndepSet ((andrasfaiInterval d a).toFinset : Set _) := by
      simpa only [Set.coe_toFinset] using isIndepSet_andrasfaiInterval d a
    simpa only [card_toFinset_andrasfaiInterval hd a] using hind.card_le_indepNum

/-- For `d ≥ 1`, a subset `S` of `Fin (3 * d - 1)` is a maximal independent set of
`andrasfaiGraph d` iff `S = andrasfaiInterval d a` for some `a : Fin (3 * d - 1)`. -/
theorem maximal_isIndepSet_andrasfaiGraph_iff {d : ℕ} (hd : 1 ≤ d)
    {S : Set (Fin (3 * d - 1))} :
    Maximal (andrasfaiGraph d).IsIndepSet S ↔ ∃ a : Fin (3 * d - 1), S = andrasfaiInterval d a := by
  classical
  constructor
  · intro hmax
    obtain ⟨a, ha⟩ := exists_subset_andrasfaiInterval_of_isIndepSet hd hmax.prop
    exact ⟨a, Set.Subset.antisymm ha (hmax.le_of_ge (isIndepSet_andrasfaiInterval d a) ha)⟩
  · rintro ⟨a, rfl⟩
    refine ⟨isIndepSet_andrasfaiInterval d a, fun T hT hsub ↦ ?_⟩
    have hsub_fin : (andrasfaiInterval d a).toFinset ⊆ T.toFinset := by
      intro x hx
      exact Set.mem_toFinset.mpr (hsub (Set.mem_toFinset.mp hx))
    have hcard_le : T.toFinset.card ≤ (andrasfaiInterval d a).toFinset.card := by
      rw [card_toFinset_andrasfaiInterval hd a]
      exact card_le_of_isIndepSet_andrasfaiGraph hd (by simpa only [Set.coe_toFinset] using hT)
    have heq : (andrasfaiInterval d a).toFinset = T.toFinset :=
      Finset.eq_of_subset_of_card_le hsub_fin hcard_le
    intro x hx
    exact Set.mem_toFinset.mp (heq ▸ Set.mem_toFinset.mpr hx)

/-- Up to cyclic shift automorphism, every maximal independent set of `andrasfaiGraph d`
(`d ≥ 1`) is the initial interval `{x : Fin (3 * d - 1) | x.val < d}`. -/
theorem exists_shiftIso_image_init_of_maximal_isIndepSet {d : ℕ} (hd : 1 ≤ d)
    {S : Set (Fin (3 * d - 1))} (hS : Maximal (andrasfaiGraph d).IsIndepSet S) :
    ∃ k : ℕ, S = (andrasfaiGraphShiftIso d k) '' {x : Fin (3 * d - 1) | x.val < d} := by
  obtain ⟨a, rfl⟩ := (maximal_isIndepSet_andrasfaiGraph_iff hd).mp hS
  exact ⟨a.val, andrasfaiInterval_eq_image_shiftIso d a⟩

/-- For `d ≥ 2`, `andrasfaiGraph d` is not `2`-colorable. -/
theorem not_colorable_two_andrasfaiGraph {d : ℕ} (hd : 2 ≤ d) :
    ¬ (andrasfaiGraph d).Colorable 2 := by
  rintro ⟨c⟩
  let s0 : Finset (Fin (3 * d - 1)) := Finset.univ.filter (fun v ↦ c v = 0)
  let s1 : Finset (Fin (3 * d - 1)) := Finset.univ.filter (fun v ↦ c v = 1)
  have h0 : (andrasfaiGraph d).IsIndepSet (s0 : Set _) := by
    intro u hu v hv _ hadj
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, s0] at hu hv
    exact c.valid hadj (hu.trans hv.symm)
  have h1 : (andrasfaiGraph d).IsIndepSet (s1 : Set _) := by
    intro u hu v hv _ hadj
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, s1] at hu hv
    exact c.valid hadj (hu.trans hv.symm)
  have hc0 : s0.card ≤ d := card_le_of_isIndepSet_andrasfaiGraph (by omega) h0
  have hc1 : s1.card ≤ d := card_le_of_isIndepSet_andrasfaiGraph (by omega) h1
  have hunion : s0 ∪ s1 = Finset.univ := by
    ext v
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, s0, s1]
    have hv := (c v).isLt
    have hcases : (c v).val = 0 ∨ (c v).val = 1 := by omega
    rcases hcases with h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Fin.ext h)
  have hcard : 3 * d - 1 ≤ s0.card + s1.card := by
    calc
      3 * d - 1 = (Finset.univ : Finset (Fin (3 * d - 1))).card := by simp
      _ = (s0 ∪ s1).card := by rw [hunion]
      _ ≤ s0.card + s1.card := Finset.card_union_le s0 s1
  omega

/-- For `d ≥ 2`, the chromatic number of `andrasfaiGraph d` is `3`. -/
theorem chromaticNumber_andrasfaiGraph {d : ℕ} (hd : 2 ≤ d) :
    (andrasfaiGraph d).chromaticNumber = 3 := by
  apply le_antisymm (chromaticNumber_andrasfaiGraph_le_three d)
  rw [show (3 : ℕ∞) = ((3 : ℕ) : ℕ∞) from rfl, le_chromaticNumber_iff_colorable]
  intro m hm
  by_contra hlt
  have hle : m ≤ 2 := by omega
  exact not_colorable_two_andrasfaiGraph hd (hm.mono hle)

/-- Canonical graph homomorphism `andrasfaiGraph d →g andrasfaiGraph (d + 1)` for `d ≥ 1`,
sending `v ↦ v + v / d`. -/
def andrasfaiGraphSuccHom {d : ℕ} (hd : 1 ≤ d) :
    andrasfaiGraph d →g andrasfaiGraph (d + 1) where
  toFun v := ⟨v.val + v.val / d, by
    have hv := v.isLt
    have hq : v.val / d ≤ 2 :=
      Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by omega))
    omega⟩
  map_rel' {u v} huv := by
    rw [andrasfaiGraph_adj] at huv ⊢
    have hu := u.isLt
    have hv := v.isLt
    set qu := u.val / d
    set qv := v.val / d
    have hqu : qu ≤ 2 :=
      Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by omega))
    have hqv : qv ≤ 2 :=
      Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by omega))
    change d + 1 ≤ max (u.val + qu) (v.val + qv) - min (u.val + qu) (v.val + qv) ∧
      max (u.val + qu) (v.val + qv) - min (u.val + qu) (v.val + qv) ≤ 2 * (d + 1) - 1
    by_cases hle : u.val ≤ v.val
    · have hqlt : qu + 1 ≤ qv := by
        have h2 : u.val + d ≤ v.val := by omega
        calc
          qu + 1 = (u.val + d) / d := (Nat.add_div_right u.val (by omega)).symm
          _ ≤ qv := Nat.div_le_div_right h2
      rw [max_eq_right (by omega), min_eq_left (by omega)]
      clear_value qu qv
      omega
    · have hqlt : qv + 1 ≤ qu := by
        have h2 : v.val + d ≤ u.val := by omega
        calc
          qv + 1 = (v.val + d) / d := (Nat.add_div_right v.val (by omega)).symm
          _ ≤ qu := Nat.div_le_div_right h2
      rw [max_eq_left (by omega), min_eq_right (by omega)]
      clear_value qu qv
      omega

@[simp]
theorem andrasfaiGraphSuccHom_apply {d : ℕ} (hd : 1 ≤ d) (v : Fin (3 * d - 1)) :
    (andrasfaiGraphSuccHom hd v).val = v.val + v.val / d := by
  rfl

/-! ### 5. Graph Blow-Ups -/

section Blowup

variable {U V W : Type*}

/-- A graph `G` on `V` is a blow-up of `H` on `W` along `f : V → W` if two vertices `u, v : V`
are adjacent in `G` iff `f u` and `f v` are adjacent in `H` (equivalently `G = H.comap f`).
Each fiber `f ⁻¹' {w}` is an independent set (possibly empty), and two fibers are joined by a
complete bipartite graph iff their images are adjacent in `H`. -/
def IsBlowupOf (G : SimpleGraph V) (H : SimpleGraph W) (f : V → W) : Prop :=
  ∀ u v : V, G.Adj u v ↔ H.Adj (f u) (f v)

/-- Definitional unfolding of `IsBlowupOf`. -/
theorem isBlowupOf_def (G : SimpleGraph V) (H : SimpleGraph W) (f : V → W) :
    IsBlowupOf G H f ↔ ∀ u v : V, G.Adj u v ↔ H.Adj (f u) (f v) :=
  Iff.rfl

theorem isBlowupOf_iff {G : SimpleGraph V} {H : SimpleGraph W} {f : V → W} :
    IsBlowupOf G H f ↔ ∀ u v : V, G.Adj u v ↔ H.Adj (f u) (f v) :=
  Iff.rfl

theorem isBlowupOf_iff_eq_comap {G : SimpleGraph V} {H : SimpleGraph W} {f : V → W} :
    IsBlowupOf G H f ↔ G = H.comap f := by
  simp only [isBlowupOf_iff, _root_.SimpleGraph.ext_iff, funext_iff, eq_iff_iff, comap_adj]

theorem isBlowupOf_comap (H : SimpleGraph W) (f : V → W) :
    IsBlowupOf (H.comap f) H f :=
  fun _ _ ↦ Iff.rfl

theorem IsBlowupOf.adj_iff {G : SimpleGraph V} {H : SimpleGraph W} {f : V → W}
    (h : IsBlowupOf G H f) (u v : V) :
    G.Adj u v ↔ H.Adj (f u) (f v) :=
  h u v

theorem IsBlowupOf.eq_comap {G : SimpleGraph V} {H : SimpleGraph W} {f : V → W}
    (h : IsBlowupOf G H f) : G = H.comap f :=
  isBlowupOf_iff_eq_comap.mp h

/-- The underlying map `f : V → W` of a blow-up `IsBlowupOf G H f` is a graph homomorphism. -/
def IsBlowupOf.toHom {G : SimpleGraph V} {H : SimpleGraph W} {f : V → W}
    (h : IsBlowupOf G H f) : G →g H where
  toFun := f
  map_rel' := (h _ _).mp

@[simp]
theorem IsBlowupOf.toHom_apply {G : SimpleGraph V} {H : SimpleGraph W} {f : V → W}
    (h : IsBlowupOf G H f) (v : V) : h.toHom v = f v := by
  rfl

theorem IsBlowupOf.comp {G : SimpleGraph U} {H : SimpleGraph V} {K : SimpleGraph W}
    {f : U → V} {g : V → W} (hf : IsBlowupOf G H f) (hg : IsBlowupOf H K g) :
    IsBlowupOf G K (g ∘ f) :=
  fun u v ↦ (hf u v).trans (hg (f u) (f v))

/-- Every fiber `f ⁻¹' {w}` of a blow-up is an independent set. -/
theorem IsBlowupOf.isIndepSet_fiber {G : SimpleGraph V} {H : SimpleGraph W} {f : V → W}
    (h : IsBlowupOf G H f) (w : W) : G.IsIndepSet (f ⁻¹' {w}) := by
  intro u hu v hv _ hadj
  rw [Set.mem_preimage, Set.mem_singleton_iff] at hu hv
  have h' : H.Adj w w := by simpa [hu, hv] using (h u v).mp hadj
  exact H.loopless.irrefl w h'

/-- The image of an independent set under a blow-up map is an independent set. -/
theorem IsBlowupOf.isIndepSet_image {G : SimpleGraph V} {H : SimpleGraph W} {f : V → W}
    (h : IsBlowupOf G H f) {S : Set V} (hS : G.IsIndepSet S) :
    H.IsIndepSet (f '' S) := by
  rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ hne hadj
  exact hS hu hv (fun huv ↦ hne (congrArg f huv)) ((h u v).mpr hadj)

/-- The preimage of an independent set under a blow-up map is an independent set. -/
theorem IsBlowupOf.isIndepSet_preimage {G : SimpleGraph V} {H : SimpleGraph W} {f : V → W}
    (h : IsBlowupOf G H f) {T : Set W} (hT : H.IsIndepSet T) :
    G.IsIndepSet (f ⁻¹' T) := by
  intro u hu v hv _ hadj
  have h' : H.Adj (f u) (f v) := (h u v).mp hadj
  exact hT hu hv h'.ne h'

/-- If `I` is a maximal independent set of a blow-up `G` of `H` along `f` and `D` is any
independent set of `H` containing `f '' I`, then `f ⁻¹' D = I`. -/
theorem IsBlowupOf.preimage_eq_of_maximal_isIndepSet {G : SimpleGraph V} {H : SimpleGraph W}
    {f : V → W} (h : IsBlowupOf G H f) {I : Set V} (hI : Maximal G.IsIndepSet I)
    {D : Set W} (hD : H.IsIndepSet D) (hsub : f '' I ⊆ D) :
    f ⁻¹' D = I := by
  have hIsub : I ⊆ f ⁻¹' D := fun x hx ↦ hsub ⟨x, hx, rfl⟩
  exact Set.Subset.antisymm (hI.le_of_ge (h.isIndepSet_preimage hD) hIsub) hIsub

/-- A graph `G` on `V` is a blow-up of `H` on `W` if there exists `f : V → W` such that
`IsBlowupOf G H f`. -/
def IsBlowup (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  ∃ f : V → W, IsBlowupOf G H f

/-- Definitional unfolding of `IsBlowup`. -/
theorem isBlowup_def (G : SimpleGraph V) (H : SimpleGraph W) :
    IsBlowup G H ↔ ∃ f : V → W, IsBlowupOf G H f :=
  Iff.rfl

theorem isBlowup_iff {G : SimpleGraph V} {H : SimpleGraph W} :
    IsBlowup G H ↔ ∃ f : V → W, IsBlowupOf G H f :=
  Iff.rfl

theorem isBlowup_iff_exists_eq_comap {G : SimpleGraph V} {H : SimpleGraph W} :
    IsBlowup G H ↔ ∃ f : V → W, G = H.comap f := by
  simp only [isBlowup_iff, isBlowupOf_iff_eq_comap]

theorem isBlowup_comap (H : SimpleGraph W) (f : V → W) :
    IsBlowup (H.comap f) H :=
  ⟨f, isBlowupOf_comap H f⟩

theorem isBlowup_refl (G : SimpleGraph V) : IsBlowup G G :=
  ⟨id, fun _ _ ↦ Iff.rfl⟩

theorem IsBlowup.trans {G : SimpleGraph U} {H : SimpleGraph V} {K : SimpleGraph W}
    (hGH : IsBlowup G H) (hHK : IsBlowup H K) : IsBlowup G K := by
  rcases hGH with ⟨f, hf⟩
  rcases hHK with ⟨g, hg⟩
  exact ⟨g ∘ f, hf.comp hg⟩

theorem IsBlowup.congr {G₁ : SimpleGraph U} {G₂ : SimpleGraph V} {H₁ : SimpleGraph W}
    {H₂ : Type*} {K₂ : SimpleGraph H₂} (eG : G₁ ≃g G₂) (eH : H₁ ≃g K₂) :
    IsBlowup G₁ H₁ ↔ IsBlowup G₂ K₂ := by
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨eH ∘ f ∘ eG.symm, fun u v ↦ ?_⟩
    simp only [Function.comp_apply, eH.map_rel_iff]
    rw [← hf, eG.symm.map_rel_iff]
  · rintro ⟨f, hf⟩
    refine ⟨eH.symm ∘ f ∘ eG, fun u v ↦ ?_⟩
    simp only [Function.comp_apply, eH.symm.map_rel_iff]
    rw [← hf, eG.map_rel_iff]

theorem IsBlowup.nonempty_hom {G : SimpleGraph V} {H : SimpleGraph W}
    (h : IsBlowup G H) : Nonempty (G →g H) := by
  rcases h with ⟨f, hf⟩
  exact ⟨hf.toHom⟩

/-- Any graph homomorphism `φ : G →g H` witnesses `G ≤ H.comap φ`. -/
theorem le_comap_of_hom {G : SimpleGraph V} {H : SimpleGraph W} (φ : G →g H) :
    G ≤ H.comap φ :=
  fun _ _ huv ↦ φ.map_rel huv

/-- Every edge-maximal graph on `V` homomorphic to `H` is a blow-up of `H` along any
homomorphism `φ : G →g H`. -/
theorem isBlowupOf_of_maximal_hom {G : SimpleGraph V} {H : SimpleGraph W}
    (hmax : Maximal (fun K : SimpleGraph V ↦ Nonempty (K →g H)) G) (φ : G →g H) :
    IsBlowupOf G H φ := by
  rw [isBlowupOf_iff_eq_comap]
  exact le_antisymm (le_comap_of_hom φ)
    (hmax.le_of_ge ⟨Hom.comap φ H⟩ (le_comap_of_hom φ))

/-- Every edge-maximal graph on `V` homomorphic to `H` is a blow-up of `H`. -/
theorem isBlowup_of_maximal_hom {G : SimpleGraph V} {H : SimpleGraph W}
    (hmax : Maximal (fun K : SimpleGraph V ↦ Nonempty (K →g H)) G) :
    IsBlowup G H := by
  obtain ⟨φ⟩ := hmax.prop
  exact ⟨φ, isBlowupOf_of_maximal_hom hmax φ⟩

/-- Every graph `G` with a homomorphism `φ : G →g H` is a spanning subgraph of the blow-up
`H.comap φ`. -/
theorem exists_le_isBlowupOf_of_hom {G : SimpleGraph V} {H : SimpleGraph W} (φ : G →g H) :
    ∃ G' : SimpleGraph V, G ≤ G' ∧ IsBlowupOf G' H φ :=
  ⟨H.comap φ, le_comap_of_hom φ, isBlowupOf_comap H φ⟩

/-- Every finite graph `G` homomorphic to `H` is a spanning subgraph of an edge-maximal graph
`G'` on `V` homomorphic to `H` (which is therefore a blow-up of `H`). -/
theorem exists_le_maximal_hom_of_hom [Finite V] {G : SimpleGraph V} {H : SimpleGraph W}
    (h : Nonempty (G →g H)) :
    ∃ G' : SimpleGraph V, G ≤ G' ∧ Maximal (fun K : SimpleGraph V ↦ Nonempty (K →g H)) G' :=
  Finite.exists_le_maximal h

end Blowup

/-! ### 6. Non-Vacuity and Separation Witnesses -/

private theorem andrasfaiGraph_two_adj_witness :
    (andrasfaiGraph 2).Adj ⟨0, by decide⟩ ⟨2, by decide⟩ := by
  decide

private theorem andrasfaiGraph_two_not_adj_witness :
    (⟨0, by decide⟩ : Fin 5) ≠ ⟨1, by decide⟩ ∧
      ¬ (andrasfaiGraph 2).Adj ⟨0, by decide⟩ ⟨1, by decide⟩ := by
  decide

/-- Positive witness for `IsBlowupOf`: `K_2` is a blow-up of `andrasfaiGraph 1` along `id`. -/
theorem isBlowupOf_top_andrasfaiGraph_one :
    IsBlowupOf (⊤ : SimpleGraph (Fin 2)) (andrasfaiGraph 1) id := by
  intro u v
  simp [andrasfaiGraph_one_eq_top]

/-- Negative witness for `IsBlowupOf`: the empty graph on `Fin 2` is not a blow-up of `K_2`
along `id`. -/
theorem not_isBlowupOf_bot_top_fin_two :
    ¬ IsBlowupOf (⊥ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 2)) id := by
  intro h
  have hadj : (⊥ : SimpleGraph (Fin 2)).Adj 0 1 := (h 0 1).mpr (by decide)
  exact hadj

/-- Positive witness for `IsBlowup`: `K_2` is a blow-up of `andrasfaiGraph 1`. -/
theorem isBlowup_top_andrasfaiGraph_one :
    IsBlowup (⊤ : SimpleGraph (Fin 2)) (andrasfaiGraph 1) :=
  ⟨id, isBlowupOf_top_andrasfaiGraph_one⟩

/-- Negative witness for `IsBlowup`: `K_3` is not a blow-up of `andrasfaiGraph 1` (`K_2`),
since `K_3` admits no homomorphism to `K_2`. -/
theorem not_isBlowup_top_fin_three_andrasfaiGraph_one :
    ¬ IsBlowup (⊤ : SimpleGraph (Fin 3)) (andrasfaiGraph 1) := by
  rintro ⟨f, hf⟩
  have h01 : (f 0).val ≠ (f 1).val := by
    have hadj : (andrasfaiGraph 1).Adj (f 0) (f 1) := (hf 0 1).mp (by decide)
    exact fun h ↦ hadj.ne (Fin.ext h)
  have h02 : (f 0).val ≠ (f 2).val := by
    have hadj : (andrasfaiGraph 1).Adj (f 0) (f 2) := (hf 0 2).mp (by decide)
    exact fun h ↦ hadj.ne (Fin.ext h)
  have h12 : (f 1).val ≠ (f 2).val := by
    have hadj : (andrasfaiGraph 1).Adj (f 1) (f 2) := (hf 1 2).mp (by decide)
    exact fun h ↦ hadj.ne (Fin.ext h)
  have hlt0 := (f 0).isLt
  have hlt1 := (f 1).isLt
  have hlt2 := (f 2).isLt
  omega

end PaperLib.SimpleGraph
