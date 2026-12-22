module

public import PaperLib.Combinatorics.Words.DeBruijn
public import PaperLib.Combinatorics.Digraph.LineDigraph

import Mathlib.Data.Fintype.Pi

/-!
# Universal Cycles, De Bruijn Sequences, and Line Digraph Isomorphism

This module formalizes cyclic sliding factors, universal words, universal cycles, and de Bruijn
sequences over finite alphabets, establishes the line digraph isomorphism
`(deBruijnDigraph α k).lineDigraph.Iso (deBruijnDigraph α (k + 1))` (`k ≥ 1`), proves degree
balance, strong connectivity, Eulerianness, and Hamiltonicity of `deBruijnDigraph α n`, and
deduces the universal existence of de Bruijn sequences of every order `n : ℕ`.

## Main declarations

- `List.cyclicFactor`, `List.length_cyclicFactor`, `List.getElem_cyclicFactor`,
  `List.cyclicFactor_eq_take_drop`:
  length-`n` cyclic wrap-around sliding factors of a finite word and their agreement with
  `(u.drop i).take n` on non-wrapping windows.
- `List.IsUniversalWordFor`, `List.IsUniversalCycleFor`,
  `List.IsUniversalCycleFor.isUniversalWordFor_cyclicFactor`:
  universal words and universal cycles for a nonempty finite set `S` of equal-length words,
  together with cyclic unwrapping via `u.cyclicFactor 0 (S.card + n - 1)`.
- `List.IsDeBruijnSequence`, `List.isDeBruijnSequence_iff_isUniversalCycleFor`:
  de Bruijn sequences of order `n` over a finite alphabet `α` and their equivalence with universal
  cycles for the full set of `n`-tuples over `α`.
- `Digraph.deBruijnDigraphSuccIsoLineDigraph`:
  canonical digraph isomorphism `(deBruijnDigraph α k).lineDigraph.Iso (deBruijnDigraph α (k + 1))`
  for `1 ≤ k`.
- `Digraph.outDegree_deBruijnDigraph`, `Digraph.inDegree_deBruijnDigraph`,
  `Digraph.isBalanced_deBruijnDigraph`, `Digraph.isStronglyConnected_deBruijnDigraph`,
  `Digraph.exists_closed_isEulerianTrail_deBruijnDigraph`,
  `Digraph.hasDirectedHamiltonCycle_deBruijnDigraph`, `List.exists_isDeBruijnSequence`:
  regularity, degree balance, strong connectivity, closed Eulerian trails, directed Hamilton
  cycles, and existence of de Bruijn sequences of every order.
- `List.isDeBruijnSequence_zero_zero_one_one`, `List.isDeBruijnSequence_martin_fin3`,
  `List.not_isDeBruijnSequence_constant`, `List.isUniversalCycleFor_zero_zero_one_one`,
  `List.isUniversalWordFor_zero_zero_one_one_zero`:
  concrete positive and negative witnesses on `Fin 2` and `Fin 3`.

## References

* Sergey Kitaev, Dun Qiu, *On a family of universal cycles for multi-dimensional permutations*,
  arXiv:2408.05984 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace List

section CyclicFactorsAndUniversalCycles

variable {α : Type*}

/-- The length-`n` cyclic sliding factor of `u` starting at index `i` (wrapping modulo `u.length`,
and returning `[]` when `u = []`). -/
def cyclicFactor (u : List α) (i n : ℕ) : List α :=
  if hu : u.length = 0 then []
  else (List.range n).map fun j ↦ u[(i + j) % u.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hu))

/-- Definitional unfolding of `List.cyclicFactor`. -/
lemma cyclicFactor_def (u : List α) (i n : ℕ) :
    u.cyclicFactor i n =
      if hu : u.length = 0 then []
      else (List.range n).map fun j ↦
        u[(i + j) % u.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hu)) :=
  rfl

/-- Every cyclic factor of a nonempty word `u` has exact length `n`. -/
@[simp, grind =]
lemma length_cyclicFactor (u : List α) (hu : 0 < u.length) (i n : ℕ) :
    (u.cyclicFactor i n).length = n := by
  have hne : u.length ≠ 0 := Nat.ne_of_gt hu
  simp [cyclicFactor, hne]

/-- Entrywise evaluation of `u.cyclicFactor i n` for a nonempty word `u`. -/
theorem getElem_cyclicFactor (u : List α) (hu : 0 < u.length) (i n j : ℕ) (hj : j < n) :
    (u.cyclicFactor i n)[j]'(by simp [hu, hj]) =
      u[(i + j) % u.length]'(Nat.mod_lt _ hu) := by
  have hne : u.length ≠ 0 := Nat.ne_of_gt hu
  simp [cyclicFactor, hne]

/-- On any non-wrapping window `i + n ≤ u.length`, `u.cyclicFactor i n` agrees with the linear
sliding factor `(u.drop i).take n`. -/
theorem cyclicFactor_eq_take_drop (u : List α) {i n : ℕ} (hin : i + n ≤ u.length) :
    u.cyclicFactor i n = (u.drop i).take n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · by_cases hu : u.length = 0 <;> simp [cyclicFactor, hu]
  · have hu : 0 < u.length := by omega
    apply List.ext_getElem
    · rw [length_cyclicFactor u hu, List.length_take_of_le (by simp; omega)]
    · intro j hj₁ hj₂
      rw [length_cyclicFactor u hu] at hj₁
      rw [getElem_cyclicFactor u hu i n j hj₁, List.getElem_take, List.getElem_drop]
      congr 1
      exact Nat.mod_eq_of_lt (by omega)

/-- A word `u` is a **universal word** for a nonempty finite set `S` of length-`n` words if `u`
has length `S.card + n - 1` and its `S.card` consecutive linear length-`n` windows biject onto
`S`. -/
def IsUniversalWordFor (S : Finset (List α)) (n : ℕ) (u : List α) : Prop :=
  (∀ w ∈ S, w.length = n) ∧ u.length = S.card + n - 1 ∧ 0 < S.card ∧
    ∃ h : ∀ i : Fin S.card, (u.drop i.val).take n ∈ S,
      Function.Bijective (fun i : Fin S.card ↦ (⟨(u.drop i.val).take n, h i⟩ : S))

/-- Definitional unfolding of `List.IsUniversalWordFor`. -/
lemma isUniversalWordFor_def (S : Finset (List α)) (n : ℕ) (u : List α) :
    u.IsUniversalWordFor S n =
      ((∀ w ∈ S, w.length = n) ∧ u.length = S.card + n - 1 ∧ 0 < S.card ∧
        ∃ h : ∀ i : Fin S.card, (u.drop i.val).take n ∈ S,
          Function.Bijective (fun i : Fin S.card ↦ (⟨(u.drop i.val).take n, h i⟩ : S))) :=
  rfl

/-- Characterization of `List.IsUniversalWordFor`. -/
@[grind =]
theorem isUniversalWordFor_iff {S : Finset (List α)} {n : ℕ} {u : List α} :
    u.IsUniversalWordFor S n ↔
      (∀ w ∈ S, w.length = n) ∧ u.length = S.card + n - 1 ∧ 0 < S.card ∧
        ∃ h : ∀ i : Fin S.card, (u.drop i.val).take n ∈ S,
          Function.Bijective (fun i : Fin S.card ↦ (⟨(u.drop i.val).take n, h i⟩ : S)) :=
  Iff.rfl

/-- A word `u` is a **universal cycle** for a nonempty finite set `S` of length-`n` words if
`u.length = S.card` and its `u.length` cyclic length-`n` sliding factors biject onto `S`. -/
def IsUniversalCycleFor (S : Finset (List α)) (n : ℕ) (u : List α) : Prop :=
  (∀ w ∈ S, w.length = n) ∧ u.length = S.card ∧ 0 < S.card ∧
    ∃ h : ∀ i : Fin u.length, u.cyclicFactor i.val n ∈ S,
      Function.Bijective (fun i : Fin u.length ↦ (⟨u.cyclicFactor i.val n, h i⟩ : S))

/-- Definitional unfolding of `List.IsUniversalCycleFor`. -/
lemma isUniversalCycleFor_def (S : Finset (List α)) (n : ℕ) (u : List α) :
    u.IsUniversalCycleFor S n =
      ((∀ w ∈ S, w.length = n) ∧ u.length = S.card ∧ 0 < S.card ∧
        ∃ h : ∀ i : Fin u.length, u.cyclicFactor i.val n ∈ S,
          Function.Bijective (fun i : Fin u.length ↦ (⟨u.cyclicFactor i.val n, h i⟩ : S))) :=
  rfl

/-- Characterization of `List.IsUniversalCycleFor`. -/
@[grind =]
theorem isUniversalCycleFor_iff {S : Finset (List α)} {n : ℕ} {u : List α} :
    u.IsUniversalCycleFor S n ↔
      (∀ w ∈ S, w.length = n) ∧ u.length = S.card ∧ 0 < S.card ∧
        ∃ h : ∀ i : Fin u.length, u.cyclicFactor i.val n ∈ S,
          Function.Bijective (fun i : Fin u.length ↦ (⟨u.cyclicFactor i.val n, h i⟩ : S)) :=
  Iff.rfl

/-- Unwrapping a universal cycle `u` for a set `S` of words of length `n ≥ 1` into the cyclic
prefix `u.cyclicFactor 0 (S.card + n - 1)` yields a universal word for `S`. -/
theorem IsUniversalCycleFor.isUniversalWordFor_cyclicFactor {S : Finset (List α)} {n : ℕ}
    (hn : 1 ≤ n) {u : List α} (hu : u.IsUniversalCycleFor S n) :
    (u.cyclicFactor 0 (S.card + n - 1)).IsUniversalWordFor S n := by
  obtain ⟨hw, hulen, hScard, hmem, hbij⟩ := hu
  have hupos : 0 < u.length := by rw [hulen]; exact hScard
  let w_lin : List α := u.cyclicFactor 0 (S.card + n - 1)
  have hw_lin_len : w_lin.length = S.card + n - 1 := length_cyclicFactor u hupos 0 _
  have hwin : ∀ i : ℕ, i < S.card → (w_lin.drop i).take n = u.cyclicFactor i n := by
    intro i hi
    apply List.ext_getElem
    · rw [List.length_take_of_le (by simp [hw_lin_len]; omega), length_cyclicFactor u hupos]
    · intro j hj₁ hj₂
      rw [length_cyclicFactor u hupos] at hj₂
      rw [List.getElem_take, List.getElem_drop,
        getElem_cyclicFactor u hupos 0 (S.card + n - 1) (i + j) (by omega),
        getElem_cyclicFactor u hupos i n j hj₂]
      congr 1
      simp
  refine ⟨hw, hw_lin_len, hScard, fun i ↦ ?_, ?_⟩
  · rw [hwin i.val i.isLt]
    exact hmem ⟨i.val, by omega⟩
  · have hcomp :
        (fun i : Fin S.card ↦
          (⟨(w_lin.drop i.val).take n,
            by rw [hwin i.val i.isLt]; exact hmem ⟨i.val, by omega⟩⟩ : S)) =
        (fun i : Fin u.length ↦ (⟨u.cyclicFactor i.val n, hmem i⟩ : S)) ∘
          (finCongr hulen.symm) := by
      funext i
      apply Subtype.ext
      exact hwin i.val i.isLt
    rw [hcomp]
    exact hbij.comp (finCongr hulen.symm).bijective

/-- A word `u : List α` over a finite alphabet `α` is a **de Bruijn sequence** of order `n` if
`u` has length `Fintype.card α ^ n > 0` and its `u.length` cyclic length-`n` sliding windows
biject onto all `n`-tuples `Fin n → α`. -/
def IsDeBruijnSequence (α : Type*) [Fintype α] (n : ℕ) (u : List α) : Prop :=
  u.length = Fintype.card α ^ n ∧ ∃ hu : 0 < u.length,
    Function.Bijective
      (fun i : Fin u.length ↦ (fun j : Fin n ↦ u[(i.val + j.val) % u.length]'(Nat.mod_lt _ hu)))

/-- Definitional unfolding of `List.IsDeBruijnSequence`. -/
lemma isDeBruijnSequence_def (α : Type*) [Fintype α] (n : ℕ) (u : List α) :
    u.IsDeBruijnSequence α n =
      (u.length = Fintype.card α ^ n ∧ ∃ hu : 0 < u.length,
        Function.Bijective
          (fun i : Fin u.length ↦
            (fun j : Fin n ↦ u[(i.val + j.val) % u.length]'(Nat.mod_lt _ hu)))) :=
  rfl

/-- Characterization of `List.IsDeBruijnSequence`. -/
@[grind =]
theorem isDeBruijnSequence_iff {α : Type*} [Fintype α] {n : ℕ} {u : List α} :
    u.IsDeBruijnSequence α n ↔
      u.length = Fintype.card α ^ n ∧ ∃ hu : 0 < u.length,
        Function.Bijective
          (fun i : Fin u.length ↦
            (fun j : Fin n ↦ u[(i.val + j.val) % u.length]'(Nat.mod_lt _ hu))) :=
  Iff.rfl

/-- A word `u` is a de Bruijn sequence of order `n` over `α` if and only if it is a universal
cycle for the full finset `Finset.univ.image (fun f : Fin n → α ↦ List.ofFn f)` of length-`n`
words over `α`. -/
theorem isDeBruijnSequence_iff_isUniversalCycleFor (α : Type*) [Fintype α] [DecidableEq α]
    (n : ℕ) (u : List α) :
    u.IsDeBruijnSequence α n ↔
      u.IsUniversalCycleFor (Finset.univ.image fun f : Fin n → α ↦ List.ofFn f) n := by
  let S : Finset (List α) := Finset.univ.image fun f : Fin n → α ↦ List.ofFn f
  have hScard : S.card = Fintype.card α ^ n := by
    rw [Finset.card_image_of_injective _ List.ofFn_injective, Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin]
  have hw_len : ∀ w ∈ S, w.length = n := by
    intro w hw
    obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp hw
    exact List.length_ofFn
  let e : (Fin n → α) ≃ S :=
    { toFun := fun f ↦ ⟨List.ofFn f, Finset.mem_image_of_mem _ (Finset.mem_univ f)⟩
      invFun := fun s ↦ fun j ↦ s.val[j.val]'(by rw [hw_len s.val s.property]; exact j.isLt)
      left_inv := fun f ↦ funext fun j ↦ by simp
      right_inv := fun s ↦ Subtype.ext (List.ext_getElem
        (by simp [hw_len s.val s.property]) fun j hj₁ hj₂ ↦ by simp) }
  have hfactor_eq : ∀ (hu : 0 < u.length) (i : Fin u.length),
      u.cyclicFactor i.val n =
        List.ofFn (fun j : Fin n ↦ u[(i.val + j.val) % u.length]'(Nat.mod_lt _ hu)) := by
    intro hu i
    apply List.ext_getElem
    · simp [hu]
    · intro j hj₁ hj₂
      rw [length_cyclicFactor u hu] at hj₁
      rw [getElem_cyclicFactor u hu i.val n j hj₁, List.getElem_ofFn]
  constructor
  · rintro ⟨hulen, hu, hbij⟩
    have hmem : ∀ i : Fin u.length, u.cyclicFactor i.val n ∈ S := by
      intro i
      rw [hfactor_eq hu i]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    refine ⟨hw_len, hulen.trans hScard.symm, by rw [hScard, ← hulen]; exact hu, hmem, ?_⟩
    have hcomp :
        (fun i : Fin u.length ↦ (⟨u.cyclicFactor i.val n, hmem i⟩ : S)) =
        e ∘ (fun i : Fin u.length ↦
          (fun j : Fin n ↦ u[(i.val + j.val) % u.length]'(Nat.mod_lt _ hu))) := by
      funext i
      apply Subtype.ext
      exact hfactor_eq hu i
    rw [hcomp]
    exact e.bijective.comp hbij
  · rintro ⟨_, hulen, hScard_pos, hmem, hbij⟩
    have hu : 0 < u.length := by rw [hulen]; exact hScard_pos
    refine ⟨hulen.trans hScard, hu, ?_⟩
    have hcomp :
        e ∘ (fun i : Fin u.length ↦
          (fun j : Fin n ↦ u[(i.val + j.val) % u.length]'(Nat.mod_lt _ hu))) =
        (fun i : Fin u.length ↦ (⟨u.cyclicFactor i.val n, hmem i⟩ : S)) := by
      funext i
      apply Subtype.ext
      exact (hfactor_eq hu i).symm
    exact (Function.Bijective.of_comp_iff' e.bijective _).mp (hcomp ▸ hbij)

end CyclicFactorsAndUniversalCycles

end List

namespace Digraph

section DeBruijnLineDigraphAndHamiltonicity

variable {α : Type*}

private lemma deBruijn_edge_tail_drop_append {k : ℕ} (hk : 1 ≤ k)
    (e : Digraph.LineVertex (deBruijnDigraph α k)) :
    (e.tail.val ++ e.head.val.drop (k - 1)).drop 1 = e.head.val := by
  have hlen : 1 ≤ e.tail.val.length := by rw [e.tail.length_val]; exact hk
  rw [List.drop_append_of_le_length hlen,
    (deBruijnAdj_iff_drop_eq_take hk).mp e.adj, List.take_append_drop]

private lemma deBruijn_edge_take_append {k : ℕ}
    (e : Digraph.LineVertex (deBruijnDigraph α k)) :
    (e.tail.val ++ e.head.val.drop (k - 1)).take k = e.tail.val :=
  List.take_left' e.tail.length_val

/-- **Line digraph isomorphism for de Bruijn digraphs**: for every alphabet `α` and `k ≥ 1`, the
line digraph of the `k`-dimensional de Bruijn digraph `B(α, k)` is isomorphic to the
`(k + 1)`-dimensional de Bruijn digraph `B(α, k + 1)` via
`e ↦ e.tail.val ++ e.head.val.drop (k - 1)` with inverse `w ↦ (w.take k, w.drop 1)`. -/
def deBruijnDigraphSuccIsoLineDigraph (α : Type*) {k : ℕ} (hk : 1 ≤ k) :
    (deBruijnDigraph α k).lineDigraph.Iso (deBruijnDigraph α (k + 1)) where
  toFun e := DeBruijnVertex.mk (e.tail.val ++ e.head.val.drop (k - 1)) (by
    simp only [List.length_append, List.length_drop, DeBruijnVertex.length_val]; omega)
  invFun w :=
    ⟨(DeBruijnVertex.mk (w.val.take k) (List.length_take_of_le (by rw [w.length_val]; omega)),
      DeBruijnVertex.mk (w.val.drop 1) (by simp [w.length_val])), by
      rw [deBruijnDigraph_adj, deBruijnAdj_iff_drop_eq_take hk,
        DeBruijnVertex.val_mk, DeBruijnVertex.val_mk, List.drop_take]⟩
  left_inv e := by
    apply Digraph.LineVertex.ext
    · exact DeBruijnVertex.ext (deBruijn_edge_take_append e)
    · exact DeBruijnVertex.ext (deBruijn_edge_tail_drop_append hk e)
  right_inv w := by
    apply DeBruijnVertex.ext
    simp only [Digraph.LineVertex.tail_mk, Digraph.LineVertex.head_mk,
      DeBruijnVertex.val_mk, List.drop_drop]
    have hadd : 1 + (k - 1) = k := by omega
    rw [hadd, List.take_append_drop]
  map_rel_iff' {e₁ e₂} := by
    rw [deBruijnDigraph_adj, deBruijnAdj_iff_drop_eq_take (by omega : 1 ≤ k + 1),
      Digraph.lineDigraph_adj]
    change (e₁.tail.val ++ e₁.head.val.drop (k - 1)).drop 1 =
        (e₂.tail.val ++ e₂.head.val.drop (k - 1)).take (k + 1 - 1) ↔
      e₁.head = e₂.tail
    rw [deBruijn_edge_tail_drop_append hk e₁, Nat.add_sub_cancel,
      deBruijn_edge_take_append e₂, DeBruijnVertex.ext_iff]

/-- Evaluation of `deBruijnDigraphSuccIsoLineDigraph` on a line-digraph vertex `e`. -/
@[simp]
lemma deBruijnDigraphSuccIsoLineDigraph_apply {k : ℕ} (hk : 1 ≤ k)
    (e : Digraph.LineVertex (deBruijnDigraph α k)) :
    (deBruijnDigraphSuccIsoLineDigraph α hk e).val =
      e.tail.val ++ e.head.val.drop (k - 1) :=
  rfl

/-- Evaluation of `(deBruijnDigraphSuccIsoLineDigraph α hk).symm` on a vertex `w`. -/
@[simp]
lemma deBruijnDigraphSuccIsoLineDigraph_symm_apply {k : ℕ} (hk : 1 ≤ k)
    (w : DeBruijnVertex α (k + 1)) :
    ((deBruijnDigraphSuccIsoLineDigraph α hk).symm w).val =
      (DeBruijnVertex.mk (w.val.take k) (List.length_take_of_le (by rw [w.length_val]; omega)),
       DeBruijnVertex.mk (w.val.drop 1) (by simp [w.length_val])) :=
  rfl

/-- Every vertex of `deBruijnDigraph α k` (`k ≥ 1`) over a finite alphabet `α` has outdegree
`Fintype.card α`. -/
@[simp]
theorem outDegree_deBruijnDigraph (α : Type*) [Fintype α] {k : ℕ} (hk : 1 ≤ k)
    (u : DeBruijnVertex α k) :
    (deBruijnDigraph α k).outDegree u = Fintype.card α := by
  classical
  rw [Digraph.outDegree_eq_card_filter, ← Finset.card_univ]
  refine Finset.card_bij
    (fun v _ ↦ v.val[k - 1]'(by rw [v.length_val]; omega))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun v₁ hv₁ v₂ hv₂ hlast ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, deBruijnDigraph_adj,
        deBruijnAdj_iff_drop_eq_take hk] at hv₁ hv₂
      have hv_eq : ∀ v : DeBruijnVertex α k,
          u.val.drop 1 = v.val.take (k - 1) →
            v.val = u.val.drop 1 ++ [v.val[k - 1]'(by rw [v.length_val]; omega)] := by
        intro v hv
        have hdrop_len : (v.val.drop (k - 1)).length = 1 := by
          simp only [List.length_drop, v.length_val]; omega
        obtain ⟨b, hb⟩ := List.length_eq_one_iff.mp hdrop_len
        have hb' : v.val[k - 1]'(by rw [v.length_val]; omega) = b := by
          have hget : (v.val.drop (k - 1))[0]'(by rw [hb]; simp) = b := by simp [hb]
          simp only [List.getElem_drop, Nat.add_zero] at hget
          exact hget
        rw [hv, hb', ← hb, List.take_append_drop]
      exact DeBruijnVertex.ext ((hv_eq v₁ hv₁).trans (by rw [hlast]; exact (hv_eq v₂ hv₂).symm)))
    (fun b _ ↦ by
      refine ⟨DeBruijnVertex.mk (u.val.drop 1 ++ [b])
        (by simp only [List.length_append, List.length_drop, List.length_singleton,
          u.length_val]; omega), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, deBruijnDigraph_adj,
          deBruijnAdj_iff_drop_eq_take hk, DeBruijnVertex.val_mk]
        exact (List.take_left' (by simp only [List.length_drop, u.length_val])).symm
      · simp [u.length_val])

/-- Every vertex of `deBruijnDigraph α k` (`k ≥ 1`) over a finite alphabet `α` has indegree
`Fintype.card α`. -/
@[simp]
theorem inDegree_deBruijnDigraph (α : Type*) [Fintype α] {k : ℕ} (hk : 1 ≤ k)
    (v : DeBruijnVertex α k) :
    (deBruijnDigraph α k).inDegree v = Fintype.card α := by
  classical
  rw [Digraph.inDegree_eq_card_filter, ← Finset.card_univ]
  refine Finset.card_bij
    (fun u _ ↦ u.val[0]'(by rw [u.length_val]; omega))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun u₁ hu₁ u₂ hu₂ hfirst ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, deBruijnDigraph_adj,
        deBruijnAdj_iff_drop_eq_take hk] at hu₁ hu₂
      have hu_eq : ∀ u : DeBruijnVertex α k,
          u.val.drop 1 = v.val.take (k - 1) →
            u.val = u.val[0]'(by rw [u.length_val]; omega) :: v.val.take (k - 1) := by
        intro u hu
        have hv_le : k - 1 ≤ v.val.length := by rw [v.length_val]; omega
        apply List.ext_getElem
        · simp only [List.length_cons, List.length_take_of_le hv_le, u.length_val]; omega
        · intro j hj₁ _
          rw [u.length_val] at hj₁
          rcases j with _ | j
          · rfl
          · have hdrop : (u.val.drop 1)[j]'(by simp [u.length_val]; omega) =
                (v.val.take (k - 1))[j]'(by simp [v.length_val]; omega) := by simp only [hu]
            rw [List.getElem_drop] at hdrop
            simp only [List.getElem_cons_succ]
            have hidx : u.val[j + 1]'(by rw [u.length_val]; omega) =
                u.val[1 + j]'(by rw [u.length_val]; omega) := by
              congr 1; omega
            exact hidx.trans hdrop
      exact DeBruijnVertex.ext ((hu_eq u₁ hu₁).trans (by rw [hfirst]; exact (hu_eq u₂ hu₂).symm)))
    (fun a _ ↦ by
      have hlen : (a :: v.val.take (k - 1)).length = k := by
        rw [List.length_cons, List.length_take_of_le (by rw [v.length_val]; omega)]
        omega
      refine ⟨DeBruijnVertex.mk (a :: v.val.take (k - 1)) hlen, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, deBruijnDigraph_adj,
        deBruijnAdj_iff_drop_eq_take hk, DeBruijnVertex.val_mk, List.drop_succ_cons,
        List.drop_zero])

/-- For every finite alphabet `α` and `k ≥ 1`, the `k`-dimensional de Bruijn digraph
`deBruijnDigraph α k` is balanced (`inDegree u = outDegree u` at every vertex). -/
theorem isBalanced_deBruijnDigraph (α : Type*) [Fintype α] {k : ℕ} (hk : 1 ≤ k) :
    (deBruijnDigraph α k).IsBalanced :=
  fun u ↦ (inDegree_deBruijnDigraph α hk u).trans (outDegree_deBruijnDigraph α hk u).symm

private lemma reflTransGen_of_isChain {V : Type*} {R : V → V → Prop} :
    ∀ (W : List V), W.IsChain R → ∀ (i : ℕ) (hi : i < W.length),
      Relation.ReflTransGen R (W[0]'(by omega)) (W[i]'hi)
  | [], _, _, hi => by simp at hi
  | _ :: _, _, 0, _ => Relation.ReflTransGen.refl
  | u :: v :: rest, hchain, i + 1, hi => by
    obtain ⟨huv, hrest⟩ := List.isChain_cons_cons.mp hchain
    exact (Relation.ReflTransGen.single huv).trans
      (reflTransGen_of_isChain (v :: rest) hrest i (Nat.lt_of_succ_lt_succ hi))

/-- For every alphabet `α` and dimension `k : ℕ`, `deBruijnDigraph α k` is strongly connected. -/
theorem isStronglyConnected_deBruijnDigraph (α : Type*) (k : ℕ) :
    @Quiver.IsStronglyConnected (DeBruijnVertex α k) ⟨(deBruijnDigraph α k).AdjHom⟩ := by
  rw [Digraph.isStronglyConnected_iff]
  intro u v
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have huv : u = v := DeBruijnVertex.ext
      ((List.length_eq_zero_iff.mp u.length_val).trans
        (List.length_eq_zero_iff.mp v.length_val).symm)
    subst huv
    exact Relation.ReflTransGen.refl
  · have hw : (u.val ++ v.val).length = k + k := by
      simp only [List.length_append, u.length_val, v.length_val]
    let W := List.wordToDeBruijnVertices (u.val ++ v.val) hw
    have hwalk := List.isDeBruijnWalk_wordToDeBruijnVertices hk (u.val ++ v.val) hw
    have hWlen : W.length = k + 1 := hwalk.1
    have h0 : W[0]'(by omega) = u := by
      apply DeBruijnVertex.ext
      rw [List.getElem_wordToDeBruijnVertices]
      simp [List.take_left' u.length_val]
    have hk_eq : W[k]'(by omega) = v := by
      apply DeBruijnVertex.ext
      rw [List.getElem_wordToDeBruijnVertices]
      have hdrop : (u.val ++ v.val).drop k = v.val := by
        convert List.drop_left (l₁ := u.val) (l₂ := v.val)
        exact u.length_val.symm
      rw [hdrop, List.take_of_length_le (le_of_eq v.length_val)]
    have hreach := reflTransGen_of_isChain W hwalk.2 k (by omega)
    rwa [h0, hk_eq] at hreach

/-- Every `k`-dimensional de Bruijn digraph (`k ≥ 1`) over a finite alphabet `α` admits a closed
directed Eulerian trail based at any chosen vertex `v`. -/
theorem exists_closed_isEulerianTrail_deBruijnDigraph (α : Type*) [Finite α]
    {k : ℕ} (hk : 1 ≤ k) (v : DeBruijnVertex α k) :
    ∃ p : TauCeti.ArrowWalk (deBruijnDigraph α k).AdjHom v v,
      (deBruijnDigraph α k).IsEulerianTrail p := by
  have := Fintype.ofFinite α
  rw [Digraph.exists_closed_isEulerianTrail_iff]
  refine ⟨isBalanced_deBruijnDigraph α hk, fun u _ ↦ ?_⟩
  have hsc := Digraph.isStronglyConnected_iff.mp (isStronglyConnected_deBruijnDigraph α k) v u
  exact Digraph.reflTransGen_imp_reachable hsc

/-- **Hamiltonicity of de Bruijn digraphs**: for every nonempty finite alphabet `α` and `n ≥ 1`,
`deBruijnDigraph α n` contains a directed Hamilton cycle. -/
theorem hasDirectedHamiltonCycle_deBruijnDigraph (α : Type*) [Fintype α]
    [Nonempty α] {n : ℕ} (hn : 1 ≤ n) :
    (deBruijnDigraph α n).HasDirectedHamiltonCycle := by
  classical
  rcases n with _ | k
  · omega
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [Digraph.hasDirectedHamiltonCycle_iff]
      have hcard : Fintype.card (DeBruijnVertex α 1) = Fintype.card α := by
        rw [DeBruijnVertex.card, pow_one]
      have hpos : 0 < Fintype.card (DeBruijnVertex α 1) := by
        rw [hcard]; exact Fintype.card_pos
      have : NeZero (Fintype.card (DeBruijnVertex α 1)) := ⟨Nat.ne_of_gt hpos⟩
      refine ⟨(ZMod.finEquiv (Fintype.card (DeBruijnVertex α 1))).symm.toEquiv.trans
        (Fintype.equivFin (DeBruijnVertex α 1)).symm, fun t ↦ ?_⟩
      rw [deBruijnDigraph_adj, deBruijnAdj_iff_drop_eq_take (le_refl 1)]
      simp only [List.drop_one]
      exact List.length_eq_zero_iff.mp (by simp)
    · refine ((deBruijnDigraphSuccIsoLineDigraph α hk).hasDirectedHamiltonCycle_iff).mp ?_
      let v : DeBruijnVertex α k :=
        DeBruijnVertex.mk (List.replicate k (Classical.arbitrary α)) List.length_replicate
      have harc : 1 ≤ (deBruijnDigraph α k).arcCount := by
        rw [← Digraph.sum_outDegree_eq_arcCount]
        calc 1 ≤ Fintype.card α := Fintype.card_pos
          _ = (deBruijnDigraph α k).outDegree v := (outDegree_deBruijnDigraph α hk v).symm
          _ ≤ ∑ u : DeBruijnVertex α k, (deBruijnDigraph α k).outDegree u :=
            Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ v)
      refine Digraph.hasDirectedHamiltonCycle_lineDigraph_of_isBalanced
        (deBruijnDigraph α k) (isBalanced_deBruijnDigraph α hk) harc v fun u _ ↦ ?_
      exact Digraph.reflTransGen_imp_reachable
        (Digraph.isStronglyConnected_iff.mp (isStronglyConnected_deBruijnDigraph α k) v u)

end DeBruijnLineDigraphAndHamiltonicity

end Digraph

namespace List

section DeBruijnExistenceAndWitnesses

private lemma val_zmod_finEquiv {m : ℕ} [NeZero m] (x : Fin m) :
    (ZMod.finEquiv m x).val = x.val := by
  cases m with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ _ => rfl

/-- **Existence of de Bruijn sequences**: for every nonempty finite alphabet `α` and every order
`n : ℕ`, there exists a de Bruijn sequence `u : List α` of order `n`. -/
theorem exists_isDeBruijnSequence (α : Type*) [Fintype α] [Nonempty α] (n : ℕ) :
    ∃ u : List α, u.IsDeBruijnSequence α n := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨[Classical.arbitrary α], by simp, by simp, ?_⟩
    refine ⟨fun i₁ i₂ _ ↦ ?_, fun f ↦ ⟨0, funext fun j ↦ Fin.elim0 j⟩⟩
    exact Fin.ext (by have := i₁.isLt; have := i₂.isLt; simp at *)
  · obtain ⟨ψ, hψ⟩ := Digraph.hasDirectedHamiltonCycle_iff.mp
      (Digraph.hasDirectedHamiltonCycle_deBruijnDigraph α hn)
    let N : ℕ := Fintype.card (DeBruijnVertex α n)
    have hN : N = Fintype.card α ^ n := DeBruijnVertex.card n
    have hN_pos : 0 < N := by
      rw [hN]; exact Nat.pow_pos Fintype.card_pos
    have : NeZero N := ⟨Nat.ne_of_gt hN_pos⟩
    let u : List α := List.map (fun i : ℕ ↦
      (ψ (i : ZMod N)).val[0]'(by rw [(ψ _).length_val]; exact hn)) (List.range N)
    have hulen : u.length = N := by simp [u]
    have hu_pos : 0 < u.length := by omega
    have hu_mod : ∀ r : ℕ,
        u[r % u.length]'(Nat.mod_lt _ hu_pos) =
          (ψ (r : ZMod N)).val[0]'(by rw [(ψ _).length_val]; exact hn) := by
      intro r
      dsimp only [u]
      rw [List.getElem_map, List.getElem_range]
      congr 2
      rw [hulen, ZMod.natCast_mod]
    have hshift : ∀ (j : ℕ) (hj : j < n) (t : ZMod N),
        (ψ t).val[j]'(by rw [(ψ t).length_val]; exact hj) =
          (ψ (t + (j : ZMod N))).val[0]'(by rw [(ψ _).length_val]; exact hn) := by
      intro j
      induction j with
      | zero =>
        intro _ t
        simp
      | succ j ih =>
        intro hj t
        have hadj : (ψ t).val.drop 1 = (ψ (t + 1)).val.take (n - 1) :=
          (deBruijnAdj_iff_drop_eq_take hn).mp (hψ t)
        have hj' : j < n - 1 := by omega
        have hstep : (ψ t).val[j + 1]'(by rw [(ψ t).length_val]; exact hj) =
            (ψ (t + 1)).val[j]'(by rw [(ψ (t + 1)).length_val]; omega) := by
          have h1 : ((ψ t).val.drop 1)[j]'(by simp [(ψ t).length_val]; omega) =
              ((ψ (t + 1)).val.take (n - 1))[j]'(by simp [(ψ (t + 1)).length_val]; omega) := by
            simp only [hadj]
          rw [List.getElem_drop, List.getElem_take] at h1
          have hidx : (ψ t).val[j + 1]'(by rw [(ψ t).length_val]; exact hj) =
              (ψ t).val[1 + j]'(by rw [(ψ t).length_val]; omega) := by
            congr 1; omega
          exact hidx.trans h1
        rw [hstep, ih (by omega) (t + 1), Nat.cast_succ, add_right_comm, add_assoc]
    refine ⟨u, hulen.trans hN, hu_pos, ?_⟩
    have hmap :
        (fun i : Fin u.length ↦
          (fun j : Fin n ↦ u[(i.val + j.val) % u.length]'(Nat.mod_lt _ hu_pos))) =
        (DeBruijnVertex.equivTuple α n) ∘ ψ ∘ (ZMod.finEquiv N) ∘ (finCongr hulen) := by
      funext i j
      simp only [Function.comp_apply, DeBruijnVertex.equivTuple_apply, hu_mod]
      have hcast : ZMod.finEquiv N (finCongr hulen i) = (i.val : ZMod N) := by
        apply ZMod.val_injective N
        rw [val_zmod_finEquiv, ZMod.val_natCast_of_lt (by omega)]
        rfl
      rw [hcast, Nat.cast_add]
      exact (hshift j.val j.isLt (i.val : ZMod N)).symm
    rw [hmap]
    exact (DeBruijnVertex.equivTuple α n).bijective.comp
      (ψ.bijective.comp ((ZMod.finEquiv N).bijective.comp (finCongr hulen).bijective))

end DeBruijnExistenceAndWitnesses

section DeBruijnWitnesses

/-- Positive binary witness: `[0, 0, 1, 1]` is a de Bruijn sequence of order `2` over `Fin 2`. -/
theorem isDeBruijnSequence_zero_zero_one_one :
    ([0, 0, 1, 1] : List (Fin 2)).IsDeBruijnSequence (Fin 2) 2 := by
  refine ⟨rfl, by decide, (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun i₁ i₂ h ↦ ?_, rfl⟩⟩
  fin_cases i₁ <;> fin_cases i₂ <;> first | rfl | exact absurd (congrFun h 0) (by decide) |
    exact absurd (congrFun h 1) (by decide)

/-- Positive ternary witness: Martin's sequence `[2, 0, 0, 1, 0, 2, 1, 1, 2]` is a de Bruijn
sequence of order `2` over `Fin 3`. -/
theorem isDeBruijnSequence_martin_fin3 :
    ([2, 0, 0, 1, 0, 2, 1, 1, 2] : List (Fin 3)).IsDeBruijnSequence (Fin 3) 2 := by
  refine ⟨rfl, by decide, (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun i₁ i₂ h ↦ ?_, rfl⟩⟩
  fin_cases i₁ <;> fin_cases i₂ <;> first | rfl | exact absurd (congrFun h 0) (by decide) |
    exact absurd (congrFun h 1) (by decide)

/-- Negative witness: the constant word `[0, 0, 0, 0]` is not a de Bruijn sequence of order `2`
over `Fin 2`. -/
theorem not_isDeBruijnSequence_constant :
    ¬ ([0, 0, 0, 0] : List (Fin 2)).IsDeBruijnSequence (Fin 2) 2 := by
  rintro ⟨_, _, hinj, _⟩
  have heq : (0 : Fin 4) = 1 := hinj (funext fun j ↦ by fin_cases j <;> rfl)
  exact absurd heq (by decide)

/-- Universal-cycle witness: `[0, 0, 1, 1]` is a universal cycle for all binary words of length
`2`. -/
theorem isUniversalCycleFor_zero_zero_one_one :
    ([0, 0, 1, 1] : List (Fin 2)).IsUniversalCycleFor
      (Finset.univ.image fun f : Fin 2 → Fin 2 ↦ List.ofFn f) 2 :=
  (List.isDeBruijnSequence_iff_isUniversalCycleFor (Fin 2) 2 [0, 0, 1, 1]).mp
    isDeBruijnSequence_zero_zero_one_one

/-- Universal-word witness: unwrapping `[0, 0, 1, 1]` to its cyclic prefix of length `5` yields
`[0, 0, 1, 1, 0]`, which is a universal word for all binary words of length `2`. -/
theorem isUniversalWordFor_zero_zero_one_one_zero :
    ([0, 0, 1, 1, 0] : List (Fin 2)).IsUniversalWordFor
      (Finset.univ.image fun f : Fin 2 → Fin 2 ↦ List.ofFn f) 2 :=
  isUniversalCycleFor_zero_zero_one_one.isUniversalWordFor_cyclicFactor (by decide)

end DeBruijnWitnesses

end List
