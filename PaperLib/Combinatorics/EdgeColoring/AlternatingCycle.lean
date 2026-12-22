module

public import PaperLib.Combinatorics.EdgeColoring.AlternatingWalk
public import Mathlib.Data.Int.ModEq

import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Data.Set.Finite.Range

/-!
# Cyclic Indexing, Subscript Partitions, and Rotation of Alternating Cycles

This module develops integer-indexed cyclic traversal (`Graph.Walk.cycVert`, `Graph.Walk.cycEdge`),
odd and even subscript vertex partitions (`Graph.Walk.oddSubscriptSet`,
`Graph.Walk.evenSubscriptSet`), finite-index alternating cycle construction
(`Graph.exists_isAlternatingCycle_of_fin`), and cycle rotation
(`Graph.Walk.IsAlternatingCycle.exists_rotate`) for closed walks and alternating cycles in
`Graph α β`.

## Main declarations

- `Graph.Walk.cycVert`, `Graph.Walk.cycEdge`, `Graph.Walk.color_cycEdge`,
  `Graph.Walk.cycVert_reverse`, `Graph.Walk.cycEdge_reverse`: modulo-`length` vertex and edge
  indexing along closed walks and alternating cycles.
- `Graph.Walk.oddSubscriptSet`, `Graph.Walk.evenSubscriptSet`,
  `Graph.Walk.oddSubscriptSet_union_evenSubscriptSet`,
  `Graph.Walk.disjoint_oddSubscriptSet_evenSubscriptSet`, `Graph.Walk.ncard_oddSubscriptSet`,
  `Graph.Walk.ncard_evenSubscriptSet`: partition of the vertex set of an alternating cycle into
  odd- and even-subscript halves (using 1-based subscript parity, corresponding to `Even` and
  `Odd` 0-based indices along `p.support.dropLast`).
- `Graph.exists_isAlternatingCycle_of_fin`, `Graph.Walk.IsAlternatingCycle.exists_rotate`:
  construction of alternating cycles from `Fin k`-indexed vertex/edge data and basepoint rotation.

## References

* Alejandro Contreras-Balbuena, Hortensia Galeana-Sánchez, Ilan A. Goldfeder, *Alternating
  Hamiltonian cycles in $2$-edge-colored multigraphs*, arXiv:1810.04372 (2018) (source licensed
  under CC BY 4.0).
-/

public section

open Set

universe u v

namespace Graph

namespace Walk

variable {α : Type u} {β : Type v} {G : Graph α β}

/-! ### Cyclic indexing along closed walks -/

section CyclicIndexing

/-- The `i`-th vertex along a closed walk `p`, indexed modulo `p.length` (defaulting to `x` if `p`
is empty). -/
def cycVert {x : α} (p : G.Walk x x) (i : ℤ) : α :=
  if h : 0 < p.length then
    p.support.dropLast[(i % (p.length : ℤ)).toNat]'(by
      have := Int.emod_nonneg i (show (p.length : ℤ) ≠ 0 by omega)
      have := Int.emod_lt_of_pos i (show (0 : ℤ) < p.length by omega)
      rw [List.length_dropLast, length_support]; omega)
  else x

/-- Definitional unfolding of `Graph.Walk.cycVert`. -/
theorem cycVert_def {x : α} (p : G.Walk x x) (i : ℤ) :
    p.cycVert i =
      if h : 0 < p.length then
        p.support.dropLast[(i % (p.length : ℤ)).toNat]'(by
          have := Int.emod_nonneg i (show (p.length : ℤ) ≠ 0 by omega)
          have := Int.emod_lt_of_pos i (show (0 : ℤ) < p.length by omega)
          rw [List.length_dropLast, length_support]; omega)
      else x := by rfl

/-- The `i`-th edge along a nonempty closed walk `p`, indexed modulo `p.length`. -/
def cycEdge {x : α} (p : G.Walk x x) (hp : ¬ p.Nil) (i : ℤ) : β :=
  p.edges[(i % (p.length : ℤ)).toNat]'(by
    have hpos : 0 < p.length := Nat.pos_of_ne_zero fun h ↦ hp (length_eq_zero_iff.mp h)
    have := Int.emod_nonneg i (show (p.length : ℤ) ≠ 0 by omega)
    have := Int.emod_lt_of_pos i (show (0 : ℤ) < p.length by omega)
    rw [length_edges]; omega)

/-- Definitional unfolding of `Graph.Walk.cycEdge`. -/
theorem cycEdge_def {x : α} (p : G.Walk x x) (hp : ¬ p.Nil) (i : ℤ) :
    p.cycEdge hp i =
      p.edges[(i % (p.length : ℤ)).toNat]'(by
        have hpos : 0 < p.length := Nat.pos_of_ne_zero fun h ↦ hp (length_eq_zero_iff.mp h)
        have := Int.emod_nonneg i (show (p.length : ℤ) ≠ 0 by omega)
        have := Int.emod_lt_of_pos i (show (0 : ℤ) < p.length by omega)
        rw [length_edges]; omega) := by rfl

private lemma walk_isLink_getElem_support {u v : α} (p : G.Walk u v) (k : ℕ) (hk : k < p.length) :
    G.IsLink (p.edges[k]'(by rw [length_edges]; exact hk))
      (p.support[k]'(by rw [length_support]; omega))
      (p.support[k + 1]'(by rw [length_support]; omega)) := by
  induction p generalizing k with
  | nil => simp at hk
  | cons e h p ih =>
      cases k with
      | zero => cases p <;> simpa using h
      | succ k' => simpa using ih k' (by simp only [length_cons] at hk; omega)

/-- Cyclic vertex indexing depends only on the residue of the index modulo `p.length`. -/
theorem cycVert_emod {x : α} (p : G.Walk x x) (i : ℤ) :
    p.cycVert (i % (p.length : ℤ)) = p.cycVert i := by
  unfold cycVert; split_ifs <;> simp [Int.emod_emod_of_dvd _ (dvd_refl _)]

/-- Cyclic vertex indexing is periodic with period `p.length`. -/
theorem cycVert_periodic {x : α} (p : G.Walk x x) (i : ℤ) :
    p.cycVert (i + p.length) = p.cycVert i := by
  rw [← cycVert_emod, Int.add_emod_right, cycVert_emod]

@[simp]
theorem cycVert_zero {x : α} (p : G.Walk x x) : p.cycVert 0 = x := by
  unfold cycVert; split_ifs with h
  · simp only [Int.zero_emod, Int.toNat_zero]; rw [List.getElem_dropLast]; cases p <;> simp
  · rfl

/-- Cyclic edge indexing depends only on the residue of the index modulo `p.length`. -/
theorem cycEdge_emod {x : α} (p : G.Walk x x) (hp : ¬ p.Nil) (i : ℤ) :
    p.cycEdge hp (i % (p.length : ℤ)) = p.cycEdge hp i := by
  simp [cycEdge, Int.emod_emod_of_dvd _ (dvd_refl _)]

/-- Cyclic edge indexing is periodic with period `p.length`. -/
theorem cycEdge_periodic {x : α} (p : G.Walk x x) (hp : ¬ p.Nil) (i : ℤ) :
    p.cycEdge hp (i + p.length) = p.cycEdge hp i := by
  rw [← cycEdge_emod, Int.add_emod_right, cycEdge_emod]

/-- For `k < p.length`, `p.cycVert k` equals the `k`-th entry of `p.support`. -/
theorem cycVert_natCast {x : α} (p : G.Walk x x) {k : ℕ} (hk : k < p.length) :
    p.cycVert (k : ℤ) = p.support[k]'(by rw [length_support]; omega) := by
  have hpos : 0 < p.length := by omega
  have hmod : (k : ℤ) % (p.length : ℤ) = k := Int.emod_eq_of_lt (by omega) (by omega)
  simp only [cycVert, hpos, ↓reduceDIte, hmod]
  exact List.getElem_dropLast (xs := p.support) (i := k) _

/-- For `k < p.length`, `p.cycEdge hp k` equals the `k`-th edge in `p.edges`. -/
theorem cycEdge_natCast {x : α} (p : G.Walk x x) (hp : ¬ p.Nil) {k : ℕ} (hk : k < p.length) :
    p.cycEdge hp (k : ℤ) = p.edges[k]'(by rw [length_edges]; exact hk) := by
  have hmod : (k : ℤ) % (p.length : ℤ) = k := Int.emod_eq_of_lt (by omega) (by omega)
  simp only [cycEdge, hmod]; rfl

/-- Every cyclic vertex `p.cycVert i` belongs to `p.vertexSet`. -/
theorem mem_vertexSet_cycVert {x : α} (p : G.Walk x x) (i : ℤ) :
    p.cycVert i ∈ p.vertexSet := by
  rw [mem_vertexSet_iff]
  unfold cycVert; split_ifs
  · exact List.dropLast_subset _ (List.getElem_mem _)
  · exact p.start_mem_support

@[simp]
theorem mem_support_cycVert {x : α} (p : G.Walk x x) (i : ℤ) :
    p.cycVert i ∈ p.support :=
  (p.mem_vertexSet_iff _).mp (p.mem_vertexSet_cycVert i)

@[simp]
theorem range_cycVert_eq_vertexSet {x : α} (p : G.Walk x x) :
    Set.range p.cycVert = p.vertexSet := by
  ext z; simp only [mem_range, mem_vertexSet_iff]
  refine ⟨fun ⟨i, hi⟩ ↦ hi ▸ p.mem_support_cycVert i, fun hz ↦ ?_⟩
  have hdrop : p.support.dropLast ++ [x] = p.support := by
    simpa using List.dropLast_append_getLast p.support_ne_nil
  have hz' : z ∈ p.support.dropLast ++ [x] := by rwa [hdrop]
  rcases List.mem_append.mp hz' with hz' | hz'
  · obtain ⟨k, hk, hzk⟩ := List.getElem_of_mem hz'
    have hklen : k < p.length := by rw [List.length_dropLast, length_support] at hk; omega
    exact ⟨k, by rw [p.cycVert_natCast hklen, ← hzk, List.getElem_dropLast]⟩
  · rw [List.mem_singleton] at hz'; subst z; exact ⟨0, p.cycVert_zero⟩

/-- Each cyclic edge `p.cycEdge hp i` links `p.cycVert i` and `p.cycVert (i + 1)`. -/
theorem isLink_cycEdge {x : α} (p : G.Walk x x) (hp : ¬ p.Nil) (i : ℤ) :
    G.IsLink (p.cycEdge hp i) (p.cycVert i) (p.cycVert (i + 1)) := by
  have hpos : 0 < p.length := Nat.pos_of_ne_zero fun h ↦ hp (length_eq_zero_iff.mp h)
  let r : ℕ := (i % (p.length : ℤ)).toNat
  have hr_nn : 0 ≤ i % (p.length : ℤ) := Int.emod_nonneg _ (by omega)
  have hr_lt : r < p.length := by
    have := Int.emod_lt_of_pos i (show (0 : ℤ) < p.length by omega); omega
  have hi_mod : (r : ℤ) = i % (p.length : ℤ) := Int.toNat_of_nonneg hr_nn
  have hvert0 : p.cycVert i = p.cycVert r := by rw [← cycVert_emod, hi_mod]
  have hedge : p.cycEdge hp i = p.cycEdge hp r := by rw [← cycEdge_emod, hi_mod]
  have hvert1 : p.cycVert (i + 1) = p.cycVert ((r + 1 : ℕ) : ℤ) := by
    have heq : (i + 1) % (p.length : ℤ) = ((r : ℤ) + 1) % (p.length : ℤ) := by
      rw [Int.add_emod i 1, ← hi_mod, Int.add_emod (r : ℤ) 1]; simp
    rw [← cycVert_emod, heq, cycVert_emod]; simp
  rw [hvert0, hedge, hvert1, p.cycVert_natCast hr_lt, p.cycEdge_natCast hp hr_lt]
  have hlink := p.walk_isLink_getElem_support r hr_lt
  by_cases hlast : r + 1 = p.length
  · have hsucc : p.cycVert ((r + 1 : ℕ) : ℤ) = x := by
      have : ((r + 1 : ℕ) : ℤ) = (p.length : ℤ) := by exact_mod_cast hlast
      rw [this, ← zero_add (p.length : ℤ), p.cycVert_periodic, p.cycVert_zero]
    have hsup_last : p.support[r + 1]'(by rw [length_support]; omega) = x := by
      have hget : p.support[p.length]'(by rw [length_support]; omega) =
          p.support.getLast p.support_ne_nil := by
        rw [List.getLast_eq_getElem]; simp [length_support]
      simpa [hlast] using hget
    rw [hsucc]; simpa [hsup_last] using hlink
  · rw [p.cycVert_natCast (by omega)]; exact hlink

/-- On a cycle `p`, two cyclic vertices agree iff their indices are congruent modulo `p.length`. -/
theorem cycVert_eq_iff_emod_eq {x : α} {p : G.Walk x x} (hp : p.IsCycle) (i j : ℤ) :
    p.cycVert i = p.cycVert j ↔ i % (p.length : ℤ) = j % (p.length : ℤ) := by
  have hpos : 0 < p.length := Nat.pos_of_ne_zero fun h ↦ hp.not_nil (length_eq_zero_iff.mp h)
  have hnodup : p.support.dropLast.Nodup :=
    (p.tail_support_perm_dropLast_support.nodup_iff).mp hp.support_tail_nodup
  have hlen : p.support.dropLast.length = p.length := by
    rw [List.length_dropLast, length_support]; omega
  constructor
  · intro heq
    simp only [cycVert, hpos, ↓reduceDIte] at heq
    have := Int.emod_nonneg i (show (p.length : ℤ) ≠ 0 by omega)
    have := Int.emod_nonneg j (show (p.length : ℤ) ≠ 0 by omega)
    have hidx := (List.Nodup.getElem_inj_iff hnodup).mp heq
    have := Int.emod_lt_of_pos i (show (0 : ℤ) < p.length by omega)
    have := Int.emod_lt_of_pos j (show (0 : ℤ) < p.length by omega)
    omega
  · intro hmod; rw [← p.cycVert_emod i, ← p.cycVert_emod j, hmod]

/-- Shifting by `0 ≤ a, b < p.length` from any base integer index `s` is injective on `cycVert`
for cycles. -/
theorem cycVert_add_nat_inj {x : α} {p : G.Walk x x} (hp : p.IsCycle) (s : ℤ) {a b : ℕ}
    (ha : a < p.length) (hb : b < p.length)
    (hab : p.cycVert (s + (a : ℤ)) = p.cycVert (s + (b : ℤ))) : a = b := by
  have hmod := (p.cycVert_eq_iff_emod_eq hp (s + a) (s + b)).mp hab
  have hdiff := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hmod
  have hsub : (s + (a : ℤ)) - (s + (b : ℤ)) = (a : ℤ) - (b : ℤ) := by omega
  rw [hsub] at hdiff
  obtain ⟨q, hq⟩ := Int.dvd_of_emod_eq_zero hdiff
  have hq0 : q = 0 := by
    have hlt : -(p.length : ℤ) < (a : ℤ) - (b : ℤ) ∧ (a : ℤ) - (b : ℤ) < p.length := by omega
    rw [hq] at hlt
    by_contra hne
    rcases Int.lt_trichotomy q 0 with hneg | rfl | hpos
    · have := Int.mul_le_mul_of_nonneg_left (show q ≤ -1 by omega)
        (show (0 : ℤ) ≤ p.length by omega)
      omega
    · exact hne rfl
    · have := Int.mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ q by omega)
        (show (0 : ℤ) ≤ p.length by omega)
      omega
  rw [hq0, mul_zero] at hq
  omega

private lemma even_emod_iff_even_of_even {n m : ℕ} (hm : n = m + m) (i : ℤ) :
    Even (i % (n : ℤ)) ↔ Even i := by
  have hdiv : i - i % (n : ℤ) = (n : ℤ) * (i / (n : ℤ)) := by
    have := Int.mul_ediv_add_emod i (n : ℤ); omega
  have hsub_even : Even (i - i % (n : ℤ)) := by
    rw [hdiv]
    exact ⟨m * (i / (n : ℤ)), by
      have hm' : (n : ℤ) = m + m := by exact_mod_cast hm
      rw [hm', add_mul]⟩
  simpa [Int.even_sub, iff_comm] using hsub_even

/-- The color of `p.cycEdge` at integer index `i` alternates according to the parity of `i`. -/
theorem color_cycEdge {x : α} {p : G.Walk x x} {c : G.TwoEdgeColoring}
    (hp : p.IsAlternatingCycle c) (i : ℤ) :
    c ⟨p.cycEdge hp.isCycle.not_nil i, (p.isLink_cycEdge hp.isCycle.not_nil i).edge_mem⟩ =
      if Even i then p.firstColor c hp.isCycle.not_nil
      else (p.firstColor c hp.isCycle.not_nil).flip := by
  have hpos : 0 < p.length :=
    Nat.pos_of_ne_zero fun h ↦ hp.isCycle.not_nil (length_eq_zero_iff.mp h)
  have hlen_col : (p.colors c).length = p.length := p.length_colors c
  have hchain : ∀ k : ℕ, (hk : k < p.length) →
      c ⟨p.edges[k]'(by rw [length_edges]; exact hk),
          p.edges_subset_edgeSet (List.getElem_mem _)⟩ =
        if Even k then p.firstColor c hp.isCycle.not_nil
        else (p.firstColor c hp.isCycle.not_nil).flip := by
    intro k hk
    induction k with
    | zero =>
        simp only [Even.zero, ↓reduceIte]
        rw [firstColor_eq_head, List.head_eq_getElem, colors_getElem p c 0 hk]
    | succ k' ih =>
        have hk' : k' < p.length := by omega
        have hrel : (p.colors c)[k']'(by rw [hlen_col]; exact hk') ≠
            (p.colors c)[k' + 1]'(by rw [hlen_col]; exact hk) :=
          List.isChain_iff_getElem.mp ((Walk.isAlternating_def p c).mp hp.isAlternating) k'
            (by rw [hlen_col]; exact hk)
        rw [colors_getElem p c k' hk', colors_getElem p c (k' + 1) hk, ih hk'] at hrel
        by_cases hev : Even k'
        · have hodd : ¬ Even (k' + 1) := by rwa [Nat.even_add_one, not_not]
          simp only [hev, ↓reduceIte, EdgeColor.ne_iff_eq_flip, EdgeColor.eq_flip_iff] at hrel
          simp only [hodd, ↓reduceIte]; exact hrel
        · have hev' : Even (k' + 1) := by rwa [Nat.even_add_one]
          simp only [hev, ↓reduceIte, EdgeColor.ne_iff_eq_flip] at hrel
          simp only [hev', ↓reduceIte]; exact (EdgeColor.flip_injective hrel).symm
  let r : ℕ := (i % (p.length : ℤ)).toNat
  have hr_nn : 0 ≤ i % (p.length : ℤ) := Int.emod_nonneg _ (by omega)
  have hr_lt : r < p.length := by
    have := Int.emod_lt_of_pos i (show (0 : ℤ) < p.length by omega); omega
  have hi_mod : (r : ℤ) = i % (p.length : ℤ) := Int.toNat_of_nonneg hr_nn
  have hcol_eq :
      c ⟨p.cycEdge hp.isCycle.not_nil i, (p.isLink_cycEdge hp.isCycle.not_nil i).edge_mem⟩ =
        c ⟨p.edges[r]'(by rw [length_edges]; exact hr_lt),
            p.edges_subset_edgeSet (List.getElem_mem _)⟩ :=
    congrArg c (Subtype.ext (by simp [cycEdge, r]))
  rw [hcol_eq, hchain r hr_lt]
  obtain ⟨m, hm⟩ := hp.even_length
  have hev_iff : Even r ↔ Even i := by
    rw [← Int.even_natCast (n := r), hi_mod, even_emod_iff_even_of_even hm i]
  simp only [hev_iff]

/-- Cyclic vertex indexing on `p.reverse` negates the index. -/
theorem cycVert_reverse {x : α} (p : G.Walk x x) (i : ℤ) :
    p.reverse.cycVert i = p.cycVert (-i) := by
  by_cases hp : 0 < p.length
  · have hlen_r : p.reverse.support.dropLast.length = p.length := by
      rw [List.length_dropLast, length_support, length_reverse]; omega
    have hlen_p : p.support.dropLast.length = p.length := by
      rw [List.length_dropLast, length_support]; omega
    have hi_lt : (i % (p.length : ℤ)).toNat < p.length := by
      have := Int.emod_lt_of_pos i (show (0 : ℤ) < p.length by omega)
      have := Int.emod_nonneg i (show (p.length : ℤ) ≠ 0 by omega); omega
    have hrev_eq : ∀ k : ℕ, (hk : k < p.length) →
        p.reverse.support.dropLast[k]'(by rw [hlen_r]; exact hk) =
          if hk0 : k = 0 then x
          else p.support.dropLast[p.length - k]'(by rw [hlen_p]; omega) := by
      intro k hk
      rw [List.getElem_dropLast]
      have hlen_sup : p.support.length = p.length + 1 := p.length_support
      have hsup_rev : p.reverse.support = p.support.reverse := support_reverse p
      cases k with
      | zero =>
          simp only [↓reduceDIte]
          have helem : p.reverse.support[0]'(by simp [length_support]) =
              p.support.reverse[0]'(by simp [hlen_sup]) := by congr 1
          rw [helem, List.getElem_reverse]
          have hlast : p.support[p.support.length - 1]'(by omega) =
              p.support.getLast p.support_ne_nil := by rw [List.getLast_eq_getElem]
          simpa [getLast_support, hlen_sup] using hlast
      | succ k' =>
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte]
          have helem : p.reverse.support[k' + 1]'(by simp [length_support]; omega) =
              p.support.reverse[k' + 1]'(by simp [hlen_sup]; omega) := by congr 1
          rw [helem, List.getElem_reverse]
          rw [List.getElem_dropLast (i := p.length - (k' + 1)) (by omega)]
          congr 1; omega
    simp only [cycVert, hp, ↓reduceDIte, length_reverse]
    rw [hrev_eq _ hi_lt]
    by_cases h0 : (i % (p.length : ℤ)).toNat = 0
    · have hmod0 : i % (p.length : ℤ) = 0 := by
        have := Int.emod_nonneg i (show (p.length : ℤ) ≠ 0 by omega); omega
      have hneg0 : (-i) % (p.length : ℤ) = 0 :=
        Int.emod_eq_zero_of_dvd (Int.dvd_neg.mpr (Int.dvd_of_emod_eq_zero hmod0))
      simp only [h0, ↓reduceDIte, hneg0, Int.toNat_zero]
      rw [List.getElem_dropLast]; cases p with | nil => simp at hp | cons _ _ _ => simp
    · have hmod_pos : 0 < i % (p.length : ℤ) := by
        have := Int.emod_nonneg i (show (p.length : ℤ) ≠ 0 by omega); omega
      have hndvd : ¬ (p.length : ℤ) ∣ i := fun h ↦ by
        rw [Int.emod_eq_zero_of_dvd h] at hmod_pos; omega
      have hneg_mod : (-i) % (p.length : ℤ) = (p.length : ℤ) - i % (p.length : ℤ) := by
        rw [Int.neg_emod]; simp [hndvd]
      have htoNat : ((-i) % (p.length : ℤ)).toNat = p.length - (i % (p.length : ℤ)).toNat := by
        have := Int.emod_lt_of_pos i (show (0 : ℤ) < p.length by omega)
        have := Int.emod_nonneg i (show (p.length : ℤ) ≠ 0 by omega)
        rw [hneg_mod]; omega
      simp only [h0, ↓reduceDIte]; congr 1; exact htoNat.symm
  · simp [cycVert, hp]

/-- Cyclic edge indexing on `p.reverse` maps index `i` to `-(i + 1)` on `p`. -/
theorem cycEdge_reverse {x : α} (p : G.Walk x x) (hp : ¬ p.Nil) (hpr : ¬ p.reverse.Nil)
    (i : ℤ) :
    p.reverse.cycEdge hpr i = p.cycEdge hp (-(i + 1)) := by
  have hpos : 0 < p.length := Nat.pos_of_ne_zero fun h ↦ hp (length_eq_zero_iff.mp h)
  have hi1 := Int.emod_nonneg i (show (p.length : ℤ) ≠ 0 by omega)
  have hi2 := Int.emod_lt_of_pos i (show (0 : ℤ) < p.length by omega)
  have hneg_mod : (-(i + 1)) % (p.length : ℤ) = (p.length : ℤ) - 1 - i % (p.length : ℤ) := by
    have hdiv : -(i + 1) - ((p.length : ℤ) - 1 - i % (p.length : ℤ)) =
        (p.length : ℤ) * (-(i / (p.length : ℤ)) - 1) := by
      have hmul := Int.mul_ediv_add_emod i (p.length : ℤ)
      rw [mul_sub, mul_one, mul_neg]; omega
    have hmod_eq : (-(i + 1)) % (p.length : ℤ) =
        ((p.length : ℤ) - 1 - i % (p.length : ℤ)) % (p.length : ℤ) := by
      rw [Int.emod_eq_emod_iff_emod_sub_eq_zero, hdiv]; exact Int.mul_emod_right _ _
    rw [hmod_eq, Int.emod_eq_of_lt (by omega) (by omega)]
  have htoNat : ((-(i + 1)) % (p.length : ℤ)).toNat =
      p.length - 1 - (i % (p.length : ℤ)).toNat := by rw [hneg_mod]; omega
  simp only [cycEdge, length_reverse, edges_reverse]
  rw [List.getElem_reverse]
  congr 1; rw [length_edges]; omega

/-! ### Odd and even subscript vertex partitions -/

/-- The set of vertices of a closed walk with odd 1-based subscript (`Even` 0-based index). -/
def oddSubscriptSet {x : α} (p : G.Walk x x) : Set α :=
  {z | ∃ i : Fin p.support.dropLast.length, Even i.val ∧ p.support.dropLast[i] = z}

/-- The set of vertices of a closed walk with even 1-based subscript (`Odd` 0-based index). -/
def evenSubscriptSet {x : α} (p : G.Walk x x) : Set α :=
  {z | ∃ i : Fin p.support.dropLast.length, Odd i.val ∧ p.support.dropLast[i] = z}

/-- Definitional unfolding of `Graph.Walk.oddSubscriptSet`. -/
theorem oddSubscriptSet_def {x : α} (p : G.Walk x x) :
    p.oddSubscriptSet =
      {z | ∃ i : Fin p.support.dropLast.length, Even i.val ∧ p.support.dropLast[i] = z} := by rfl

/-- Definitional unfolding of `Graph.Walk.evenSubscriptSet`. -/
theorem evenSubscriptSet_def {x : α} (p : G.Walk x x) :
    p.evenSubscriptSet =
      {z | ∃ i : Fin p.support.dropLast.length, Odd i.val ∧ p.support.dropLast[i] = z} := by rfl

/-- Membership characterization for `oddSubscriptSet`. -/
theorem mem_oddSubscriptSet_iff {x : α} (p : G.Walk x x) (z : α) :
    z ∈ p.oddSubscriptSet ↔
      ∃ i : Fin p.support.dropLast.length, Even i.val ∧ p.support.dropLast[i] = z := by rfl

/-- Membership characterization for `evenSubscriptSet`. -/
theorem mem_evenSubscriptSet_iff {x : α} (p : G.Walk x x) (z : α) :
    z ∈ p.evenSubscriptSet ↔
      ∃ i : Fin p.support.dropLast.length, Odd i.val ∧ p.support.dropLast[i] = z := by rfl

/-- On an alternating cycle, `oddSubscriptSet` consists of `p.cycVert i` for even `i : ℤ`. -/
theorem mem_oddSubscriptSet_iff_cycVert {x : α} {p : G.Walk x x} {c : G.TwoEdgeColoring}
    (hp : p.IsAlternatingCycle c) (z : α) :
    z ∈ p.oddSubscriptSet ↔ ∃ i : ℤ, Even i ∧ p.cycVert i = z := by
  have hpos : 0 < p.length :=
    Nat.pos_of_ne_zero fun h ↦ hp.isCycle.not_nil (length_eq_zero_iff.mp h)
  have hlen : p.support.dropLast.length = p.length := by
    rw [List.length_dropLast, length_support]; omega
  constructor
  · rintro ⟨⟨k, hk⟩, hev, hzk⟩
    refine ⟨(k : ℤ), by simpa using hev, ?_⟩
    rw [p.cycVert_natCast (hlen ▸ hk), ← hzk]
    exact (List.getElem_dropLast (xs := p.support) (i := k) hk).symm
  · rintro ⟨i, hev, hzi⟩
    let r : ℕ := (i % (p.length : ℤ)).toNat
    have hr_nn : 0 ≤ i % (p.length : ℤ) := Int.emod_nonneg _ (by omega)
    have hr_lt : r < p.length := by
      have := Int.emod_lt_of_pos i (show (0 : ℤ) < p.length by omega); omega
    have hr_mod : (r : ℤ) = i % (p.length : ℤ) := Int.toNat_of_nonneg hr_nn
    obtain ⟨m, hm⟩ := hp.even_length
    have hmev : Even (i % (p.length : ℤ)) := (even_emod_iff_even_of_even hm i).mpr hev
    rw [← hr_mod, Int.even_natCast] at hmev
    refine ⟨⟨r, hlen.symm ▸ hr_lt⟩, hmev, ?_⟩
    change p.support.dropLast[r]'(hlen.symm ▸ hr_lt) = z
    rw [List.getElem_dropLast, ← p.cycVert_natCast hr_lt, hr_mod, p.cycVert_emod, hzi]

/-- On an alternating cycle, `evenSubscriptSet` consists of `p.cycVert i` for odd `i : ℤ`. -/
theorem mem_evenSubscriptSet_iff_cycVert {x : α} {p : G.Walk x x} {c : G.TwoEdgeColoring}
    (hp : p.IsAlternatingCycle c) (z : α) :
    z ∈ p.evenSubscriptSet ↔ ∃ i : ℤ, Odd i ∧ p.cycVert i = z := by
  have hpos : 0 < p.length :=
    Nat.pos_of_ne_zero fun h ↦ hp.isCycle.not_nil (length_eq_zero_iff.mp h)
  have hlen : p.support.dropLast.length = p.length := by
    rw [List.length_dropLast, length_support]; omega
  constructor
  · rintro ⟨⟨k, hk⟩, hod, hzk⟩
    refine ⟨(k : ℤ), by simpa using hod, ?_⟩
    rw [p.cycVert_natCast (hlen ▸ hk), ← hzk]
    exact (List.getElem_dropLast (xs := p.support) (i := k) hk).symm
  · rintro ⟨i, hod, hzi⟩
    let r : ℕ := (i % (p.length : ℤ)).toNat
    have hr_nn : 0 ≤ i % (p.length : ℤ) := Int.emod_nonneg _ (by omega)
    have hr_lt : r < p.length := by
      have := Int.emod_lt_of_pos i (show (0 : ℤ) < p.length by omega); omega
    have hr_mod : (r : ℤ) = i % (p.length : ℤ) := Int.toNat_of_nonneg hr_nn
    obtain ⟨m, hm⟩ := hp.even_length
    have hmod_odd : Odd (i % (p.length : ℤ)) := by
      rw [← Int.not_even_iff_odd]
      exact fun hev ↦ Int.not_even_iff_odd.mpr hod ((even_emod_iff_even_of_even hm i).mp hev)
    rw [← hr_mod, Int.odd_natCast] at hmod_odd
    refine ⟨⟨r, hlen.symm ▸ hr_lt⟩, hmod_odd, ?_⟩
    change p.support.dropLast[r]'(hlen.symm ▸ hr_lt) = z
    rw [List.getElem_dropLast, ← p.cycVert_natCast hr_lt, hr_mod, p.cycVert_emod, hzi]

/-- The odd and even subscript sets of an alternating cycle cover `p.vertexSet`. -/
theorem oddSubscriptSet_union_evenSubscriptSet {x : α} {p : G.Walk x x} {c : G.TwoEdgeColoring}
    (hp : p.IsAlternatingCycle c) :
    p.oddSubscriptSet ∪ p.evenSubscriptSet = p.vertexSet := by
  ext z
  simp only [mem_union, mem_oddSubscriptSet_iff_cycVert hp, mem_evenSubscriptSet_iff_cycVert hp,
    ← p.range_cycVert_eq_vertexSet, mem_range]
  refine ⟨fun h ↦ h.elim (fun ⟨i, _, hi⟩ ↦ ⟨i, hi⟩) (fun ⟨i, _, hi⟩ ↦ ⟨i, hi⟩), fun ⟨i, hi⟩ ↦ ?_⟩
  exact (Int.even_or_odd i).elim (fun h ↦ Or.inl ⟨i, h, hi⟩) (fun h ↦ Or.inr ⟨i, h, hi⟩)

/-- The odd and even subscript sets of an alternating cycle are disjoint. -/
theorem disjoint_oddSubscriptSet_evenSubscriptSet {x : α} {p : G.Walk x x}
    {c : G.TwoEdgeColoring} (hp : p.IsAlternatingCycle c) :
    Disjoint p.oddSubscriptSet p.evenSubscriptSet := by
  rw [Set.disjoint_left]
  intro z hz_odd hz_even
  obtain ⟨i, hi, rfl⟩ := (mem_oddSubscriptSet_iff_cycVert hp z).mp hz_odd
  obtain ⟨j, hj, hji⟩ := (mem_evenSubscriptSet_iff_cycVert hp (p.cycVert i)).mp hz_even
  have hmod := (cycVert_eq_iff_emod_eq hp.isCycle j i).mp hji
  obtain ⟨m, hm⟩ := hp.even_length
  have hev_j : Even (j % (p.length : ℤ)) :=
    hmod ▸ (even_emod_iff_even_of_even hm i).mpr hi
  exact Int.not_even_iff_odd.mpr hj ((even_emod_iff_even_of_even hm j).mp hev_j)

/-- The odd subscript set of any closed walk is finite. -/
theorem oddSubscriptSet_finite {x : α} (p : G.Walk x x) : p.oddSubscriptSet.Finite :=
  (Set.finite_range fun i : Fin p.support.dropLast.length ↦ p.support.dropLast[i]).subset
    fun _ ⟨i, _, hi⟩ ↦ ⟨i, hi⟩

/-- The even subscript set of any closed walk is finite. -/
theorem evenSubscriptSet_finite {x : α} (p : G.Walk x x) : p.evenSubscriptSet.Finite :=
  (Set.finite_range fun i : Fin p.support.dropLast.length ↦ p.support.dropLast[i]).subset
    fun _ ⟨i, _, hi⟩ ↦ ⟨i, hi⟩

/-- The odd subscript set of an alternating cycle has cardinality `p.length / 2`. -/
theorem ncard_oddSubscriptSet {x : α} {p : G.Walk x x} {c : G.TwoEdgeColoring}
    (hp : p.IsAlternatingCycle c) : p.oddSubscriptSet.ncard = p.length / 2 := by
  obtain ⟨m, hm⟩ := hp.even_length
  have hlen : p.support.dropLast.length = p.length := by
    rw [List.length_dropLast, length_support]; omega
  have hnodup : p.support.dropLast.Nodup :=
    (p.tail_support_perm_dropLast_support.nodup_iff).mp hp.isCycle.support_tail_nodup
  let f : Fin m → α := fun j ↦ p.support.dropLast[2 * j.val]'(by omega)
  have hf_inj : Function.Injective f := fun a b hab ↦ by
    have hidx := (List.Nodup.getElem_inj_iff hnodup).mp hab; ext; omega
  have himg : p.oddSubscriptSet = Set.range f := by
    ext z; simp only [mem_oddSubscriptSet_iff, mem_range]
    refine ⟨fun ⟨⟨k, hk⟩, ⟨j, hj⟩, hzk⟩ ↦ ?_, fun ⟨⟨j, hj⟩, hz⟩ ↦ ?_⟩
    · have hkj : k = j + j := by simpa using hj
      exact ⟨⟨j, by omega⟩, by simpa [f, hkj, Nat.two_mul] using hzk⟩
    · exact ⟨⟨2 * j, by omega⟩, ⟨j, Nat.two_mul j⟩, hz⟩
  rw [himg, Set.ncard_range_of_injective hf_inj, Nat.card_fin]; omega

/-- The even subscript set of an alternating cycle has cardinality `p.length / 2`. -/
theorem ncard_evenSubscriptSet {x : α} {p : G.Walk x x} {c : G.TwoEdgeColoring}
    (hp : p.IsAlternatingCycle c) : p.evenSubscriptSet.ncard = p.length / 2 := by
  obtain ⟨m, hm⟩ := hp.even_length
  have hlen : p.support.dropLast.length = p.length := by
    rw [List.length_dropLast, length_support]; omega
  have hnodup : p.support.dropLast.Nodup :=
    (p.tail_support_perm_dropLast_support.nodup_iff).mp hp.isCycle.support_tail_nodup
  let f : Fin m → α := fun j ↦ p.support.dropLast[2 * j.val + 1]'(by omega)
  have hf_inj : Function.Injective f := fun a b hab ↦ by
    have hidx := (List.Nodup.getElem_inj_iff hnodup).mp hab; ext; omega
  have himg : p.evenSubscriptSet = Set.range f := by
    ext z; simp only [mem_evenSubscriptSet_iff, mem_range]
    refine ⟨fun ⟨⟨k, hk⟩, ⟨j, hj⟩, hzk⟩ ↦ ?_, fun ⟨⟨j, hj⟩, hz⟩ ↦ ?_⟩
    · have hkj : k = 2 * j + 1 := by simpa using hj
      exact ⟨⟨j, by omega⟩, by simpa [f, hkj] using hzk⟩
    · exact ⟨⟨2 * j + 1, by omega⟩, ⟨j, rfl⟩, hz⟩
  rw [himg, Set.ncard_range_of_injective hf_inj, Nat.card_fin]; omega

/-- Reversing an alternating cycle preserves its odd subscript set. -/
theorem oddSubscriptSet_reverse {x : α} {p : G.Walk x x} {c : G.TwoEdgeColoring}
    (hp : p.IsAlternatingCycle c) : p.reverse.oddSubscriptSet = p.oddSubscriptSet := by
  have hpr : p.reverse.IsAlternatingCycle c := (isAlternatingCycle_reverse p c).mpr hp
  ext z
  simp only [mem_oddSubscriptSet_iff_cycVert hpr, mem_oddSubscriptSet_iff_cycVert hp,
    cycVert_reverse]
  exact ⟨fun ⟨i, hi, h⟩ ↦ ⟨-i, by simpa using hi, h⟩,
    fun ⟨i, hi, h⟩ ↦ ⟨-i, by simpa using hi, by simpa using h⟩⟩

/-- Reversing an alternating cycle preserves its even subscript set. -/
theorem evenSubscriptSet_reverse {x : α} {p : G.Walk x x} {c : G.TwoEdgeColoring}
    (hp : p.IsAlternatingCycle c) : p.reverse.evenSubscriptSet = p.evenSubscriptSet := by
  have hpr : p.reverse.IsAlternatingCycle c := (isAlternatingCycle_reverse p c).mpr hp
  ext z
  simp only [mem_evenSubscriptSet_iff_cycVert hpr, mem_evenSubscriptSet_iff_cycVert hp,
    cycVert_reverse]
  exact ⟨fun ⟨i, hi, h⟩ ↦ ⟨-i, odd_neg.mpr hi, h⟩,
    fun ⟨i, hi, h⟩ ↦ ⟨-i, odd_neg.mpr hi, by simpa using h⟩⟩

end CyclicIndexing

end Walk

/-! ### Cycle construction from `Fin k` data and rotation -/

section CycleConstructor

private def walkOfFin {α : Type u} {β : Type v} {G : Graph α β} {k : ℕ} (hk : 0 < k)
    (v : Fin k → α) (e : Fin k → β)
    (hlink : ∀ i : Fin k, G.IsLink (e i) (v i) (v ⟨(i.val + 1) % k, Nat.mod_lt _ hk⟩)) :
    ∀ (m : ℕ), m ≤ k → G.Walk (v ⟨(k - m) % k, Nat.mod_lt _ hk⟩) (v ⟨0, hk⟩)
  | 0, _ =>
      let h0 : (⟨(k - 0) % k, Nat.mod_lt _ hk⟩ : Fin k) = ⟨0, hk⟩ := Fin.ext (by simp)
      Walk.nil.copy (congrArg v h0.symm) rfl
  | m + 1, hm =>
      let i : Fin k := ⟨(k - (m + 1)) % k, Nat.mod_lt _ hk⟩
      have hi_val : i.val = k - (m + 1) := by
        simp [i, Nat.mod_eq_of_lt (by omega : k - (m + 1) < k)]
      have hnext : (⟨(i.val + 1) % k, Nat.mod_lt _ hk⟩ : Fin k) =
          ⟨(k - m) % k, Nat.mod_lt _ hk⟩ := Fin.ext (by simp [hi_val]; congr 1; omega)
      Walk.cons (e i) (hnext ▸ hlink i) (walkOfFin hk v e hlink m (by omega))

private lemma length_walkOfFin {α : Type u} {β : Type v} {G : Graph α β} {k : ℕ} (hk : 0 < k)
    (v : Fin k → α) (e : Fin k → β)
    (hlink : ∀ i : Fin k, G.IsLink (e i) (v i) (v ⟨(i.val + 1) % k, Nat.mod_lt _ hk⟩))
    (m : ℕ) (hm : m ≤ k) : (walkOfFin hk v e hlink m hm).length = m := by
  induction m with
  | zero => simp [walkOfFin]
  | succ m ih => simp [walkOfFin, ih]

private lemma support_walkOfFin {α : Type u} {β : Type v} {G : Graph α β} {k : ℕ} (hk : 0 < k)
    (v : Fin k → α) (e : Fin k → β)
    (hlink : ∀ i : Fin k, G.IsLink (e i) (v i) (v ⟨(i.val + 1) % k, Nat.mod_lt _ hk⟩))
    (m : ℕ) (hm : m ≤ k) :
    (walkOfFin hk v e hlink m hm).support =
      (List.range m).map (fun j ↦ v ⟨(k - m + j) % k, Nat.mod_lt _ hk⟩) ++ [v ⟨0, hk⟩] := by
  induction m with
  | zero => simp [walkOfFin]
  | succ m ih =>
      simp only [walkOfFin, Walk.support_cons, ih]
      rw [List.range_succ_eq_map, List.map_cons, List.cons_append, List.map_map]
      have hmap : List.map (fun x ↦ v ⟨(k - m + x) % k, Nat.mod_lt _ hk⟩) (List.range m) =
          List.map ((fun j ↦ v ⟨(k - (m + 1) + j) % k, Nat.mod_lt _ hk⟩) ∘ Nat.succ)
            (List.range m) := by
        apply List.map_congr_left
        intro j _
        simp only [Function.comp_apply, Nat.succ_eq_add_one]
        congr 1; ext; dsimp; congr 1; omega
      rw [hmap]; congr 1

private lemma edges_walkOfFin {α : Type u} {β : Type v} {G : Graph α β} {k : ℕ} (hk : 0 < k)
    (v : Fin k → α) (e : Fin k → β)
    (hlink : ∀ i : Fin k, G.IsLink (e i) (v i) (v ⟨(i.val + 1) % k, Nat.mod_lt _ hk⟩))
    (m : ℕ) (hm : m ≤ k) :
    (walkOfFin hk v e hlink m hm).edges =
      (List.range m).map (fun j ↦ e ⟨(k - m + j) % k, Nat.mod_lt _ hk⟩) := by
  induction m with
  | zero => simp [walkOfFin]
  | succ m ih =>
      simp only [walkOfFin, Walk.edges_cons, ih]
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      have hmap : List.map (fun x ↦ e ⟨(k - m + x) % k, Nat.mod_lt _ hk⟩) (List.range m) =
          List.map ((fun j ↦ e ⟨(k - (m + 1) + j) % k, Nat.mod_lt _ hk⟩) ∘ Nat.succ)
            (List.range m) := by
        apply List.map_congr_left
        intro j _
        simp only [Function.comp_apply, Nat.succ_eq_add_one]
        congr 1; ext; dsimp; congr 1; omega
      rw [hmap]; congr 1

/-- Constructs an alternating cycle from a `Fin k`-indexed vertex sequence, edge sequence,
link certificates, and alternating two-color assignment. -/
theorem exists_isAlternatingCycle_of_fin {α : Type u} {β : Type v} {G : Graph α β}
    {c : G.TwoEdgeColoring} {k : ℕ} (hk_even : Even k) (hk_ge : 2 ≤ k) (γ : EdgeColor)
    (v : Fin k → α) (hv : Function.Injective v) (e : Fin k → β)
    (hlink : ∀ i : Fin k, G.IsLink (e i) (v i) (v ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩))
    (hcol : ∀ i : Fin k, c ⟨e i, (hlink i).edge_mem⟩ = if Even i.val then γ else γ.flip) :
    ∃ C : G.Walk (v ⟨0, by omega⟩) (v ⟨0, by omega⟩),
      ∃ hC : C.IsAlternatingCycle c, C.length = k ∧ C.vertexSet = Set.range v ∧
        (∀ i : Fin k, C.cycVert i.val = v i) ∧
        (∀ i : Fin k, C.cycEdge hC.isCycle.not_nil i.val = e i) := by
  have hk : 0 < k := by omega
  let C₀ := walkOfFin hk v e hlink k le_rfl
  have hstart : (⟨(k - k) % k, Nat.mod_lt _ hk⟩ : Fin k) = ⟨0, hk⟩ := Fin.ext (by simp)
  let C : G.Walk (v ⟨0, hk⟩) (v ⟨0, hk⟩) := C₀.copy (congrArg v hstart) rfl
  have hlen : C.length = k := by simpa [C, C₀] using length_walkOfFin hk v e hlink k le_rfl
  have hsup : C.support = (List.range k).map (fun j ↦ v ⟨j % k, Nat.mod_lt _ hk⟩) ++
      [v ⟨0, hk⟩] := by simpa [C, C₀, Nat.sub_self] using support_walkOfFin hk v e hlink k le_rfl
  have hedges : C.edges = (List.range k).map (fun j ↦ e ⟨j % k, Nat.mod_lt _ hk⟩) := by
    simpa [C, C₀, Nat.sub_self] using edges_walkOfFin hk v e hlink k le_rfl
  have hC_ne_nil : C ≠ .nil := fun h ↦ by
    have := congrArg Walk.length h; rw [hlen, Walk.length_nil] at this; omega
  have he_inj : Function.Injective e := by
    intro i j hij
    by_cases hk2 : k = 2
    · subst k
      have hc_eq : c ⟨e i, (hlink i).edge_mem⟩ = c ⟨e j, (hlink j).edge_mem⟩ :=
        congrArg c (Subtype.ext hij)
      rw [hcol i, hcol j] at hc_eq
      rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with hi | hi <;>
        rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with hj | hj
      all_goals subst hi; subst hj; simp_all
    · have hli := hlink i
      have hlj : G.IsLink (e i) (v j) (v ⟨(j.val + 1) % k, Nat.mod_lt _ hk⟩) := hij ▸ hlink j
      rcases hli.eq_and_eq_or_eq_and_eq hlj with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact hv h1
      · have h1' := congrArg Fin.val (hv h1); have h2' := congrArg Fin.val (hv h2)
        change i.val = (j.val + 1) % k at h1'
        change (i.val + 1) % k = j.val at h2'
        have hlt1 : i.val < k := i.isLt; have hlt2 : j.val < k := j.isLt
        rcases Nat.lt_or_ge (i.val + 1) k with hi1 | hi1 <;>
          rcases Nat.lt_or_ge (j.val + 1) k with hj1 | hj1
        · rw [Nat.mod_eq_of_lt hi1] at h2'; rw [Nat.mod_eq_of_lt hj1] at h1'; omega
        · have hj0 : j.val + 1 = k := by omega
          rw [hj0, Nat.mod_self] at h1'; rw [Nat.mod_eq_of_lt hi1] at h2'; omega
        · have hi0 : i.val + 1 = k := by omega
          rw [hi0, Nat.mod_self] at h2'; rw [Nat.mod_eq_of_lt hj1] at h1'; omega
        · omega
  have hedges_nodup : C.edges.Nodup := by
    rw [hedges]; refine List.Nodup.map_on ?_ List.nodup_range
    intro a ha b hb hab; simp only [List.mem_range] at ha hb
    have hidx := congrArg Fin.val (he_inj hab)
    simpa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using hidx
  have hsup_tail : C.support.tail =
      (List.range (k - 1)).map (fun j ↦ v ⟨(j + 1) % k, Nat.mod_lt _ hk⟩) ++ [v ⟨0, hk⟩] := by
    have hrk : List.range k = 0 :: (List.range (k - 1)).map Nat.succ := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, List.range_succ_eq_map]
    rw [hsup, hrk, List.map_cons, List.cons_append, List.tail_cons, List.map_map]; rfl
  have htail_nodup : C.support.tail.Nodup := by
    rw [hsup_tail, List.nodup_append]; refine ⟨?_, by simp, ?_⟩
    · refine List.Nodup.map_on ?_ List.nodup_range
      intro a ha b hb hab; simp only [List.mem_range] at ha hb
      have hidx := congrArg Fin.val (hv hab)
      simp only [Nat.mod_eq_of_lt (by omega : a + 1 < k),
        Nat.mod_eq_of_lt (by omega : b + 1 < k)] at hidx; omega
    · intro a ha b hb heq
      simp only [List.mem_map, List.mem_range] at ha; simp only [List.mem_singleton] at hb
      obtain ⟨j, hj, rfl⟩ := ha; subst b
      have hidx := congrArg Fin.val (hv heq)
      simp only [Nat.mod_eq_of_lt (by omega : j + 1 < k)] at hidx; omega
  have hcycle : C.IsCycle := (Walk.isCycle_def C).mpr ⟨hC_ne_nil, hedges_nodup, htail_nodup⟩
  have hcolors : C.colors c = (List.range k).map (fun j ↦ if Even j then γ else γ.flip) := by
    apply List.ext_getElem
    · simp [hlen]
    · intro j hj₁ hj₂
      simp only [Walk.length_colors, hlen] at hj₁
      rw [Walk.colors_getElem C c j (by rw [hlen]; exact hj₁)]
      have hed : C.edges[j]'(by rw [Walk.length_edges, hlen]; exact hj₁) = e ⟨j, hj₁⟩ := by
        simp [hedges, Nat.mod_eq_of_lt hj₁]
      have hsub :
          (⟨C.edges[j]'(by rw [Walk.length_edges, hlen]; exact hj₁),
            C.edges_subset_edgeSet (List.getElem_mem _)⟩ : E(G)) =
            ⟨e ⟨j, hj₁⟩, (hlink ⟨j, hj₁⟩).edge_mem⟩ := Subtype.ext hed
      rw [hsub, hcol ⟨j, hj₁⟩]; simp
  have halt : C.IsAlternating c := by
    rw [Walk.isAlternating_def, hcolors, List.isChain_iff_getElem]
    intro j hj; simp only [List.length_map, List.length_range] at hj
    simp only [List.getElem_map, List.getElem_range, Nat.even_add_one]
    by_cases hev : Even j <;> simp [hev]
  have hwrap : ∀ hp : ¬ C.Nil, C.firstColor c hp ≠ C.lastColor c hp := by
    intro hp; have hne := C.colors_ne_nil_of_not_nil hp c
    have hhead : C.firstColor c hp = γ := by
      rw [Walk.firstColor_eq_head, List.head_eq_getElem hne]
      simp [hcolors]
    have hlast : C.lastColor c hp = γ.flip := by
      have hodd : ¬ Even (k - 1) := by
        obtain ⟨m, hm⟩ := hk_even; intro ⟨r, hr⟩; omega
      rw [Walk.lastColor_eq_getLast, List.getLast_eq_getElem hne]
      simp [hcolors, hodd]
    rw [hhead, hlast]; exact EdgeColor.self_ne_flip γ
  have hC : C.IsAlternatingCycle c := (Walk.isAlternatingCycle_def C c).mpr ⟨hcycle, halt, hwrap⟩
  have hcycV : ∀ i : Fin k, C.cycVert i.val = v i := fun i ↦ by
    rw [C.cycVert_natCast (by rw [hlen]; exact i.isLt)]
    have hi_sup : C.support[i.val]'(by rw [Walk.length_support, hlen]; omega) =
        ((List.range k).map (fun j ↦ v ⟨j % k, Nat.mod_lt _ hk⟩) ++
          [v ⟨0, hk⟩])[i.val]'(by simp) := by
      congr 1
    rw [hi_sup, List.getElem_append_left (by simp)]
    simp only [List.getElem_map, List.getElem_range]
    congr 1; exact Fin.ext (Nat.mod_eq_of_lt i.isLt)
  have hcycE : ∀ i : Fin k, C.cycEdge hC.isCycle.not_nil i.val = e i := fun i ↦ by
    rw [C.cycEdge_natCast hC.isCycle.not_nil (by rw [hlen]; exact i.isLt)]
    simp only [hedges, List.getElem_map, List.getElem_range]
    congr 1; exact Fin.ext (Nat.mod_eq_of_lt i.isLt)
  have hvset : C.vertexSet = Set.range v := by
    rw [← C.range_cycVert_eq_vertexSet]
    ext z; simp only [Set.mem_range]
    refine ⟨fun ⟨j, hj⟩ ↦ ?_, fun ⟨i, hi⟩ ↦ ⟨i.val, (hcycV i).trans hi⟩⟩
    let r : ℕ := (j % (C.length : ℤ)).toNat
    have hr_lt : r < k := by
      have := Int.emod_lt_of_pos j (show (0 : ℤ) < C.length by omega)
      have := Int.emod_nonneg j (show (C.length : ℤ) ≠ 0 by omega); omega
    have hr_eq : (r : ℤ) = j % (C.length : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
    exact ⟨⟨r, hr_lt⟩, by rw [← hcycV ⟨r, hr_lt⟩, hr_eq, C.cycVert_emod, hj]⟩
  exact ⟨C, hC, hlen, hvset, hcycV, hcycE⟩

namespace Walk

/-- Rotates an alternating cycle `p` to start at `p.cycVert s`. -/
theorem IsAlternatingCycle.exists_rotate {α : Type u} {β : Type v} {G : Graph α β}
    {c : G.TwoEdgeColoring} {x : α} {p : G.Walk x x} (hp : p.IsAlternatingCycle c) (s : ℤ) :
    ∃ q : G.Walk (p.cycVert s) (p.cycVert s),
      ∃ hq : q.IsAlternatingCycle c, q.length = p.length ∧ q.vertexSet = p.vertexSet ∧
        (∀ i : ℤ, q.cycVert i = p.cycVert (s + i)) ∧
        (∀ i : ℤ, q.cycEdge hq.isCycle.not_nil i = p.cycEdge hp.isCycle.not_nil (s + i)) := by
  let k := p.length
  have hk_even : Even k := hp.even_length
  have hk_ge : 2 ≤ k := hp.two_le_length
  have hk : 0 < k := by omega
  let γ : EdgeColor := c ⟨p.cycEdge hp.isCycle.not_nil s,
    (p.isLink_cycEdge hp.isCycle.not_nil s).edge_mem⟩
  let v : Fin k → α := fun i ↦ p.cycVert (s + i.val)
  let e : Fin k → β := fun i ↦ p.cycEdge hp.isCycle.not_nil (s + i.val)
  have hv_inj : Function.Injective v := fun i j hij ↦
    Fin.ext (p.cycVert_add_nat_inj hp.isCycle s i.isLt j.isLt hij)
  have hlink : ∀ i : Fin k, G.IsLink (e i) (v i) (v ⟨(i.val + 1) % k, Nat.mod_lt _ hk⟩) := by
    intro i
    have hi := p.isLink_cycEdge hp.isCycle.not_nil (s + i.val)
    have hvert : p.cycVert (s + i.val + 1) = v ⟨(i.val + 1) % k, Nat.mod_lt _ hk⟩ := by
      simp only [v]
      have hmod : (s + ((i.val + 1) % k : ℕ)) % (p.length : ℤ) =
          (s + i.val + 1) % (p.length : ℤ) := by
        rw [Int.natCast_emod, Int.add_emod, Int.emod_emod_of_dvd _ (dvd_refl _), ← Int.add_emod]
        simp [add_assoc]
      rw [← p.cycVert_emod (s + i.val + 1), ← p.cycVert_emod (s + ((i.val + 1) % k : ℕ)), hmod]
    have hi' : G.IsLink (e i) (v i) (p.cycVert (s + i.val + 1)) := by
      simpa [e, v, add_assoc] using hi
    rwa [hvert] at hi'
  have hcol : ∀ i : Fin k, c ⟨e i, (hlink i).edge_mem⟩ = if Even i.val then γ else γ.flip := by
    intro i
    have hce := p.color_cycEdge hp (s + i.val)
    have hce0 := p.color_cycEdge hp s
    simp only [γ, e] at hce hce0 ⊢
    rw [hce, hce0]
    rcases Int.even_or_odd s with hs | hs
    · have hs' : Even (s + (i.val : ℤ)) ↔ Even i.val := by simp [Int.even_add, hs]
      simp [hs, hs']
    · have hs_ne : ¬ Even s := Int.not_even_iff_odd.mpr hs
      have hs' : Even (s + (i.val : ℤ)) ↔ ¬ Even i.val := by rw [Int.even_add]; simp [hs_ne]
      by_cases hi : Even i.val <;> simp [hs_ne, hs', hi]
  obtain ⟨q₀, hq₀, hlen, hvset, hcycV₀, hcycE₀⟩ :=
    exists_isAlternatingCycle_of_fin hk_even hk_ge γ v hv_inj e hlink hcol
  have hstart : v ⟨0, hk⟩ = p.cycVert s := by simp [v]
  let q : G.Walk (p.cycVert s) (p.cycVert s) := q₀.copy hstart hstart
  have hq : q.IsAlternatingCycle c := (isAlternatingCycle_copy q₀ hstart c).mpr hq₀
  have hq_len : q.length = p.length := by simpa [q] using hlen
  have hq_vset : q.vertexSet = p.vertexSet := by
    rw [show q.vertexSet = q₀.vertexSet by simp [q], hvset, ← p.range_cycVert_eq_vertexSet]
    ext z; simp only [Set.mem_range]
    refine ⟨fun ⟨i, hi⟩ ↦ ⟨s + i.val, hi⟩, fun ⟨j, hj⟩ ↦ ?_⟩
    let r : ℕ := ((j - s) % (p.length : ℤ)).toNat
    have hr_lt : r < k := by
      have := Int.emod_lt_of_pos (j - s) (show (0 : ℤ) < p.length by omega)
      have := Int.emod_nonneg (j - s) (show (p.length : ℤ) ≠ 0 by omega); omega
    have hr_eq : (r : ℤ) = (j - s) % (p.length : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
    refine ⟨⟨r, hr_lt⟩, ?_⟩
    have hmod : (s + (r : ℤ)) % (p.length : ℤ) = j % (p.length : ℤ) := by
      rw [hr_eq, Int.add_emod, Int.emod_emod_of_dvd _ (dvd_refl _), ← Int.add_emod]
      congr 1; omega
    simpa [v] using (by rw [← p.cycVert_emod, hmod, p.cycVert_emod, hj] : p.cycVert (s + r) = z)
  have hq_cycV : ∀ i : ℤ, q.cycVert i = p.cycVert (s + i) := by
    intro i
    let r : ℕ := (i % (k : ℤ)).toNat
    have hr_lt : r < k := by
      have := Int.emod_lt_of_pos i (show (0 : ℤ) < k by omega)
      have := Int.emod_nonneg i (show (k : ℤ) ≠ 0 by omega); omega
    have hr_eq : (r : ℤ) = i % (k : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
    have hq₀_eq : q.cycVert i = q₀.cycVert r := by
      rw [← q.cycVert_emod i, hq_len, ← hr_eq, q.cycVert_natCast (by rw [hq_len]; exact hr_lt),
        q₀.cycVert_natCast (by rw [hlen]; exact hr_lt)]
      simp [q]
    rw [hq₀_eq, hcycV₀ ⟨r, hr_lt⟩]
    have hmod : (s + (r : ℤ)) % (p.length : ℤ) = (s + i) % (p.length : ℤ) := by
      rw [hr_eq, Int.add_emod, Int.emod_emod_of_dvd _ (dvd_refl _), ← Int.add_emod]
    simpa [v] using (by rw [← p.cycVert_emod, hmod, p.cycVert_emod])
  have hq_cycE :
      ∀ i : ℤ, q.cycEdge hq.isCycle.not_nil i = p.cycEdge hp.isCycle.not_nil (s + i) := by
    intro i
    let r : ℕ := (i % (k : ℤ)).toNat
    have hr_lt : r < k := by
      have := Int.emod_lt_of_pos i (show (0 : ℤ) < k by omega)
      have := Int.emod_nonneg i (show (k : ℤ) ≠ 0 by omega); omega
    have hr_eq : (r : ℤ) = i % (k : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
    have hq₀_eq : q.cycEdge hq.isCycle.not_nil i = q₀.cycEdge hq₀.isCycle.not_nil r := by
      rw [← q.cycEdge_emod hq.isCycle.not_nil i, hq_len, ← hr_eq,
        q.cycEdge_natCast hq.isCycle.not_nil (by rw [hq_len]; exact hr_lt),
        q₀.cycEdge_natCast hq₀.isCycle.not_nil (by rw [hlen]; exact hr_lt)]
      simp [q]
    rw [hq₀_eq, hcycE₀ ⟨r, hr_lt⟩]
    have hmod : (s + (r : ℤ)) % (p.length : ℤ) = (s + i) % (p.length : ℤ) := by
      rw [hr_eq, Int.add_emod, Int.emod_emod_of_dvd _ (dvd_refl _), ← Int.add_emod]
    simpa [e] using (by rw [← p.cycEdge_emod, hmod, p.cycEdge_emod])
  exact ⟨q, hq, hq_len, hq_vset, hq_cycV, hq_cycE⟩

end Walk

end CycleConstructor

end Graph
