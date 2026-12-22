module

public import PaperLib.NumberTheory.PseudoCographsPolar.ZeroDivisorGraph
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Combinatorics.SimpleGraph.Diam

/-!
# Cycle Structure, Connectivity, and Distances in Zero-Divisor Graphs

General graph cycle predicates (`SimpleGraph.IsTriangulated`, `SimpleGraph.IsHypertriangulated`,
`SimpleGraph.cycleLengthsThrough`) and structural connectivity, diameter, distance, and cycle
theorems for the Anderson–Livingston zero-divisor graph `SimpleGraph.zeroDivisorGraph R` on
`Ring.nonZeroZeroDivisors R`:

1. **General cycle predicates**: vertex triangulation, edge hypertriangulation, and cycle lengths
   through a vertex pair, with adjacency criteria, isomorphism invariance, the lower bound
   `2 * G.edist u v ≤ w.length`, and nontrivial witnesses on `Fin 3` and `Fin 2`.
2. **Anderson–Livingston connectivity & diameter**: `edist ≤ 3`, connectedness, `ediam ≤ 3`,
   and `diam ≤ 3` for any `[CommMonoidWithZero R]`, plus exact distance `1`/`2`/`3` criteria when
   `[IsReduced R]`.
3. **Four-cycles & Azarpanah–Motamedi shortest cycles**: for any reduced $2$-torsion-free
   commutative ring `R`, every edge and vertex lies on a $4$-cycle, and the shortest cycle through
   any two distinct vertices has length in `{3, 4, 6}`.
4. **Explicit $5$-cycle witness**: `SimpleGraph.zeroDivisorGraph (Fin 3 → R)` contains a $5$-cycle
   whenever `(2 : R) ≠ 0` (in particular for `R = ℂ`).

## Main declarations

* `SimpleGraph.IsTriangulated`, `SimpleGraph.isTriangulated_iff_exists_adj_adj`,
  `SimpleGraph.Iso.isTriangulated_iff`, `SimpleGraph.IsHypertriangulated`,
  `SimpleGraph.isHypertriangulated_iff_forall_adj_exists_common_neighbor`,
  `SimpleGraph.Iso.isHypertriangulated_iff`, `SimpleGraph.IsHypertriangulated.isTriangulated`,
  `SimpleGraph.cycleLengthsThrough`, `SimpleGraph.Iso.cycleLengthsThrough_eq`,
  `SimpleGraph.two_mul_edist_le_length_of_mem_support`,
  `SimpleGraph.two_mul_edist_le_of_mem_cycleLengthsThrough`.
* `SimpleGraph.zeroDivisorGraph_edist_le_three`, `SimpleGraph.zeroDivisorGraph_preconnected`,
  `SimpleGraph.zeroDivisorGraph_connected`, `SimpleGraph.zeroDivisorGraph_ediam_le_three`,
  `SimpleGraph.zeroDivisorGraph_diam_le_three`, `SimpleGraph.natCast_dist_zeroDivisorGraph`,
  `SimpleGraph.natCast_diam_zeroDivisorGraph`, `SimpleGraph.zeroDivisorGraph_adj_iff_mul_eq_zero`,
  `SimpleGraph.zeroDivisorGraph_edist_eq_one_iff`, `SimpleGraph.zeroDivisorGraph_dist_eq_one_iff`,
  `SimpleGraph.zeroDivisorGraph_edist_eq_two_iff`, `SimpleGraph.zeroDivisorGraph_dist_eq_two_iff`,
  `SimpleGraph.zeroDivisorGraph_edist_eq_three_iff`,
  `SimpleGraph.zeroDivisorGraph_dist_eq_three_iff`.
* `SimpleGraph.exists_isCycle_length_four_mem_edges_zeroDivisorGraph`,
  `SimpleGraph.exists_isCycle_length_four_zeroDivisorGraph`,
  `SimpleGraph.nonempty_cycleLengthsThrough_zeroDivisorGraph`,
  `SimpleGraph.sInf_cycleLengthsThrough_zeroDivisorGraph_mem`,
  `SimpleGraph.exists_isCycle_length_five_zeroDivisorGraph_pi_fin_three_of_two_ne_zero`,
  `SimpleGraph.exists_isCycle_length_five_zeroDivisorGraph_pi_fin_three`.
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. General Graph Cycle Predicates -/

section CyclePredicates

variable {V W : Type*}

/-- A simple graph `G` is *triangulated* if every vertex lies on a $3$-cycle. -/
def IsTriangulated (G : SimpleGraph V) : Prop :=
  ∀ v : V, ∃ w : G.Walk v v, w.IsCycle ∧ w.length = 3

/-- Definitional expansion of `SimpleGraph.IsTriangulated`. -/
theorem isTriangulated_def (G : SimpleGraph V) :
    G.IsTriangulated = ∀ v : V, ∃ w : G.Walk v v, w.IsCycle ∧ w.length = 3 :=
  rfl

/-- Logical characterization of `SimpleGraph.IsTriangulated`. -/
@[grind =]
theorem isTriangulated_iff (G : SimpleGraph V) :
    G.IsTriangulated ↔ ∀ v : V, ∃ w : G.Walk v v, w.IsCycle ∧ w.length = 3 :=
  Iff.rfl

private lemma triangle_walk_isCycle {G : SimpleGraph V} {u v z : V}
    (huv : G.Adj u v) (hvz : G.Adj v z) (hzu : G.Adj z u) :
    (Walk.cons huv (Walk.cons hvz (Walk.cons hzu .nil))).IsCycle := by
  rw [Walk.isCycle_iff_isPath_tail_and_le_length]
  refine ⟨?_, by simp⟩
  rw [Walk.isPath_def]
  simp [hvz.ne, hzu.ne, huv.ne.symm]

/-- A simple graph `G` is triangulated if and only if every vertex `u` belongs to a triangle
`u - v - w - u`. -/
theorem isTriangulated_iff_exists_adj_adj (G : SimpleGraph V) :
    G.IsTriangulated ↔ ∀ u : V, ∃ v w : V, G.Adj u v ∧ G.Adj v w ∧ G.Adj w u := by
  refine ⟨fun h u ↦ ?_, fun h u ↦ ?_⟩
  · obtain ⟨p, -, hlen⟩ := h u
    cases p with
    | nil => simp at hlen
    | cons h₁ p₁ =>
      cases p₁ with
      | nil => simp at hlen
      | cons h₂ p₂ =>
        cases p₂ with
        | nil => simp at hlen
        | cons h₃ p₃ =>
          cases p₃ with
          | nil => exact ⟨_, _, h₁, h₂, h₃⟩
          | cons _ _ => simp at hlen
  · obtain ⟨v, w, huv, hvw, hwu⟩ := h u
    exact ⟨.cons huv (.cons hvw (.cons hwu .nil)), triangle_walk_isCycle huv hvw hwu, rfl⟩

/-- Graph isomorphisms preserve and reflect `SimpleGraph.IsTriangulated`. -/
theorem Iso.isTriangulated_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.IsTriangulated ↔ H.IsTriangulated := by
  rw [SimpleGraph.isTriangulated_iff_exists_adj_adj, SimpleGraph.isTriangulated_iff_exists_adj_adj]
  refine ⟨fun h u ↦ ?_, fun h u ↦ ?_⟩
  · obtain ⟨v, w, h₁, h₂, h₃⟩ := h (e.symm u)
    refine ⟨e v, e w, ?_, e.map_adj_iff.mpr h₂, ?_⟩
    · simpa using e.map_adj_iff.mpr h₁
    · simpa using e.map_adj_iff.mpr h₃
  · obtain ⟨v, w, h₁, h₂, h₃⟩ := h (e u)
    refine ⟨e.symm v, e.symm w, ?_, e.symm.map_adj_iff.mpr h₂, ?_⟩
    · simpa using e.symm.map_adj_iff.mpr h₁
    · simpa using e.symm.map_adj_iff.mpr h₃

/-- A simple graph `G` is *hypertriangulated* if every edge `s(u, v)` belongs to a $3$-cycle. -/
def IsHypertriangulated (G : SimpleGraph V) : Prop :=
  ∀ ⦃u v : V⦄, G.Adj u v →
    ∃ w : G.Walk u u, w.IsCycle ∧ w.length = 3 ∧ s(u, v) ∈ w.edges

/-- Definitional expansion of `SimpleGraph.IsHypertriangulated`. -/
theorem isHypertriangulated_def (G : SimpleGraph V) :
    G.IsHypertriangulated =
      ∀ ⦃u v : V⦄, G.Adj u v →
        ∃ w : G.Walk u u, w.IsCycle ∧ w.length = 3 ∧ s(u, v) ∈ w.edges :=
  rfl

/-- Logical characterization of `SimpleGraph.IsHypertriangulated`. -/
@[grind =]
theorem isHypertriangulated_iff (G : SimpleGraph V) :
    G.IsHypertriangulated ↔
      ∀ ⦃u v : V⦄, G.Adj u v →
        ∃ w : G.Walk u u, w.IsCycle ∧ w.length = 3 ∧ s(u, v) ∈ w.edges :=
  Iff.rfl

/-- A simple graph `G` is hypertriangulated if and only if every pair of adjacent vertices shares a
common neighbor. -/
theorem isHypertriangulated_iff_forall_adj_exists_common_neighbor (G : SimpleGraph V) :
    G.IsHypertriangulated ↔
      ∀ ⦃u v : V⦄, G.Adj u v → ∃ z : V, G.Adj u z ∧ G.Adj v z := by
  refine ⟨fun h u v huv ↦ ?_, fun h u v huv ↦ ?_⟩
  · obtain ⟨p, -, hlen, hedge⟩ := h huv
    cases p with
    | nil => simp at hlen
    | cons h₁ p₁ =>
      cases p₁ with
      | nil => simp at hlen
      | cons h₂ p₂ =>
        cases p₂ with
        | nil => simp at hlen
        | cons h₃ p₃ =>
          cases p₃ with
          | nil =>
            rename_i a b
            simp only [Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil,
              or_false] at hedge
            rcases hedge with h_eq | h_eq | h_eq
            · rw [Sym2.eq_iff] at h_eq
              rcases h_eq with ⟨_, rfl⟩ | ⟨rfl, _⟩
              · exact ⟨b, h₃.symm, h₂⟩
              · exact absurd rfl h₁.ne
            · have hu_mem : u ∈ s(a, b) := h_eq ▸ Sym2.mem_mk_left u v
              simp only [Sym2.mem_iff] at hu_mem
              rcases hu_mem with rfl | rfl
              · exact absurd rfl h₁.ne
              · exact absurd rfl h₃.ne
            · rw [Sym2.eq_iff] at h_eq
              rcases h_eq with ⟨rfl, _⟩ | ⟨_, rfl⟩
              · exact absurd rfl h₃.ne
              · exact ⟨a, h₁, h₂.symm⟩
          | cons _ _ => simp at hlen
  · obtain ⟨z, huz, hvz⟩ := h huv
    exact ⟨.cons huv (.cons hvz (.cons huz.symm .nil)),
      triangle_walk_isCycle huv hvz huz.symm, rfl, by simp⟩

/-- Graph isomorphisms preserve and reflect `SimpleGraph.IsHypertriangulated`. -/
theorem Iso.isHypertriangulated_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.IsHypertriangulated ↔ H.IsHypertriangulated := by
  rw [SimpleGraph.isHypertriangulated_iff_forall_adj_exists_common_neighbor,
    SimpleGraph.isHypertriangulated_iff_forall_adj_exists_common_neighbor]
  refine ⟨fun h u v huv ↦ ?_, fun h u v huv ↦ ?_⟩
  · obtain ⟨z, huz, hvz⟩ := h (e.symm.map_adj_iff.mpr huv)
    exact ⟨e z, by simpa using e.map_adj_iff.mpr huz, by simpa using e.map_adj_iff.mpr hvz⟩
  · obtain ⟨z, huz, hvz⟩ := h (e.map_adj_iff.mpr huv)
    exact ⟨e.symm z, by simpa using e.symm.map_adj_iff.mpr huz,
      by simpa using e.symm.map_adj_iff.mpr hvz⟩

/-- Every hypertriangulated graph without isolated vertices is triangulated. -/
theorem IsHypertriangulated.isTriangulated {G : SimpleGraph V} (hG : G.IsHypertriangulated)
    (hdeg : ∀ u : V, ∃ v : V, G.Adj u v) : G.IsTriangulated := by
  rw [isTriangulated_iff_exists_adj_adj]
  intro u
  obtain ⟨v, huv⟩ := hdeg u
  obtain ⟨z, huz, hvz⟩ :=
    (isHypertriangulated_iff_forall_adj_exists_common_neighbor G).mp hG huv
  exact ⟨v, z, huv, hvz, huz.symm⟩

/-- The set of lengths of cycles in `G` based at `u` whose support contains `v`. -/
def cycleLengthsThrough (G : SimpleGraph V) (u v : V) : Set ℕ :=
  {n : ℕ | ∃ w : G.Walk u u, w.IsCycle ∧ v ∈ w.support ∧ w.length = n}

/-- Definitional expansion of `SimpleGraph.cycleLengthsThrough`. -/
theorem cycleLengthsThrough_def (G : SimpleGraph V) (u v : V) :
    G.cycleLengthsThrough u v =
      {n : ℕ | ∃ w : G.Walk u u, w.IsCycle ∧ v ∈ w.support ∧ w.length = n} :=
  rfl

/-- Membership characterization for `SimpleGraph.cycleLengthsThrough`. -/
@[simp, grind =]
theorem mem_cycleLengthsThrough_iff {G : SimpleGraph V} {u v : V} {n : ℕ} :
    n ∈ G.cycleLengthsThrough u v ↔
      ∃ w : G.Walk u u, w.IsCycle ∧ v ∈ w.support ∧ w.length = n :=
  Iff.rfl

/-- Graph isomorphisms preserve `SimpleGraph.cycleLengthsThrough`. -/
theorem Iso.cycleLengthsThrough_eq {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (u v : V) :
    H.cycleLengthsThrough (e u) (e v) = G.cycleLengthsThrough u v := by
  ext n
  simp only [mem_cycleLengthsThrough_iff]
  refine ⟨fun ⟨w, hw, hv, hlen⟩ ↦ ?_, fun ⟨w, hw, hv, hlen⟩ ↦ ?_⟩
  · refine ⟨(w.map e.symm.toHom).copy (e.symm_apply_apply u) (e.symm_apply_apply u),
      ?_, ?_, ?_⟩
    · simpa using hw.map e.symm.injective
    · rw [Walk.support_copy, Walk.support_map, List.mem_map]
      exact ⟨e v, hv, e.symm_apply_apply v⟩
    · simp [hlen]
  · refine ⟨w.map e.toHom, hw.map e.injective, ?_, by simp [hlen]⟩
    rw [Walk.support_map, List.mem_map]
    exact ⟨v, hv, rfl⟩

/-- Every element of `G.cycleLengthsThrough u v` is at least `3`. -/
theorem three_le_of_mem_cycleLengthsThrough {G : SimpleGraph V} {u v : V} {n : ℕ}
    (hn : n ∈ G.cycleLengthsThrough u v) : 3 ≤ n := by
  obtain ⟨w, hw, -, rfl⟩ := hn
  exact hw.three_le_length

/-- Any closed walk based at `u` visiting `v` has length at least `2 * G.edist u v`. -/
theorem two_mul_edist_le_length_of_mem_support {G : SimpleGraph V} {u v : V} {w : G.Walk u u}
    (hv : v ∈ w.support) : 2 * G.edist u v ≤ w.length := by
  classical
  have h1 : G.edist u v ≤ (w.takeUntil v hv).length := (w.takeUntil v hv).edist_le
  have h2 : G.edist u v ≤ (w.dropUntil v hv).length :=
    G.edist_comm ▸ (w.dropUntil v hv).edist_le
  have hsum : (w.takeUntil v hv).length + (w.dropUntil v hv).length = w.length := by
    rw [← Walk.length_append, Walk.take_spec]
  calc
    2 * G.edist u v = G.edist u v + G.edist u v := two_mul _
    _ ≤ (w.takeUntil v hv).length + (w.dropUntil v hv).length := add_le_add h1 h2
    _ = w.length := by exact_mod_cast hsum

/-- Every length `n ∈ G.cycleLengthsThrough u v` satisfies `2 * G.edist u v ≤ n`. -/
theorem two_mul_edist_le_of_mem_cycleLengthsThrough {G : SimpleGraph V} {u v : V} {n : ℕ}
    (hn : n ∈ G.cycleLengthsThrough u v) : 2 * G.edist u v ≤ n := by
  obtain ⟨w, -, hv, rfl⟩ := hn
  exact two_mul_edist_le_length_of_mem_support hv

/-- Non-vacuity witness: the complete graph `K₃` on `Fin 3` is triangulated. -/
theorem isTriangulated_top_fin_three : (⊤ : SimpleGraph (Fin 3)).IsTriangulated := by
  rw [isTriangulated_iff_exists_adj_adj]
  intro u
  fin_cases u
  · exact ⟨1, 2, by decide, by decide, by decide⟩
  · exact ⟨2, 0, by decide, by decide, by decide⟩
  · exact ⟨0, 1, by decide, by decide, by decide⟩

/-- Non-vacuity witness: the complete graph `K₃` on `Fin 3` is hypertriangulated. -/
theorem isHypertriangulated_top_fin_three : (⊤ : SimpleGraph (Fin 3)).IsHypertriangulated := by
  rw [isHypertriangulated_iff_forall_adj_exists_common_neighbor]
  intro u v huv
  fin_cases u <;> fin_cases v
  · exact absurd rfl huv
  · exact ⟨2, by decide, by decide⟩
  · exact ⟨1, by decide, by decide⟩
  · exact ⟨2, by decide, by decide⟩
  · exact absurd rfl huv
  · exact ⟨0, by decide, by decide⟩
  · exact ⟨1, by decide, by decide⟩
  · exact ⟨0, by decide, by decide⟩
  · exact absurd rfl huv

/-- Non-tautology witness: the complete graph `K₂` on `Fin 2` is not triangulated. -/
theorem not_isTriangulated_top_fin_two : ¬ (⊤ : SimpleGraph (Fin 2)).IsTriangulated := by
  rw [isTriangulated_iff_exists_adj_adj]
  intro h
  obtain ⟨v, w, h₁, h₂, h₃⟩ := h 0
  fin_cases v <;> fin_cases w <;> simp at h₁ h₂ h₃

/-- Non-tautology witness: the complete graph `K₂` on `Fin 2` is not hypertriangulated. -/
theorem not_isHypertriangulated_top_fin_two :
    ¬ (⊤ : SimpleGraph (Fin 2)).IsHypertriangulated := by
  rw [isHypertriangulated_iff_forall_adj_exists_common_neighbor]
  intro h
  obtain ⟨z, h₁, h₂⟩ := h (u := (0 : Fin 2)) (v := 1) (by decide)
  fin_cases z <;> simp at h₁ h₂

/-- Non-vacuity witness: `3 ∈ (⊤ : SimpleGraph (Fin 3)).cycleLengthsThrough 0 1`. -/
theorem three_mem_cycleLengthsThrough_top_fin_three :
    3 ∈ (⊤ : SimpleGraph (Fin 3)).cycleLengthsThrough 0 1 := by
  refine ⟨.cons (v := 1) (by decide) (.cons (v := 2) (by decide) (.cons (by decide) .nil)),
    triangle_walk_isCycle (by decide) (by decide) (by decide), by simp, rfl⟩

/-- Non-tautology witness: `(⊤ : SimpleGraph (Fin 2)).cycleLengthsThrough 0 1 = ∅`. -/
theorem cycleLengthsThrough_top_fin_two_eq_empty :
    (⊤ : SimpleGraph (Fin 2)).cycleLengthsThrough 0 1 = ∅ := by
  ext n
  simp only [mem_cycleLengthsThrough_iff, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
  intro w hw _ _
  have hlen : 3 ≤ w.length := hw.three_le_length
  have hnodup : w.support.tail.Nodup := hw.support_nodup
  have hcard : w.support.tail.length ≤ Fintype.card (Fin 2) := hnodup.length_le_card
  have htail : w.support.tail.length = w.length := by
    rw [List.length_tail, Walk.length_support, Nat.add_sub_cancel]
  simp only [Fintype.card_fin] at hcard
  omega

end CyclePredicates

/-! ### 2. Connectedness, Diameter Bound, and Distances in Zero-Divisor Graphs -/

section ZeroDivisorGraphConnectivity

private lemma mem_nonZeroZeroDivisors_of_mul_eq_zero {R : Type*} [CommMonoidWithZero R]
    {a b : R} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a * b = 0) :
    a ∈ Ring.nonZeroZeroDivisors R :=
  ⟨ha, b, hb, hab⟩

private lemma edist_le_three_of_adj_adj {V : Type*} {G : SimpleGraph V} {u x v : V}
    (h1 : G.Adj u x) (h2 : G.Adj x v) : G.edist u v ≤ 3 := by
  have hw : (Walk.cons h1 (Walk.cons h2 .nil)).length = 2 := rfl
  exact ((Walk.cons h1 (Walk.cons h2 .nil)).edist_le.trans_eq (by rw [hw])).trans (by norm_num)

/-- **Anderson–Livingston distance bound**: in the zero-divisor graph of any commutative monoid
with zero `R`, any two vertices lie at extended distance at most `3`. -/
theorem zeroDivisorGraph_edist_le_three (R : Type*) [CommMonoidWithZero R]
    (u v : Ring.nonZeroZeroDivisors R) :
    (zeroDivisorGraph R).edist u v ≤ 3 := by
  by_cases huv : u = v
  · subst huv; simp
  by_cases hmul : u.val * v.val = 0
  · have hadj : (zeroDivisorGraph R).Adj u v := ⟨huv, hmul⟩
    exact (edist_eq_one_iff_adj.mpr hadj).le.trans (by norm_num)
  obtain ⟨a, ha0, hua⟩ := u.property.2
  obtain ⟨b, hb0, hvb⟩ := v.property.2
  let a' : Ring.nonZeroZeroDivisors R :=
    ⟨a, mem_nonZeroZeroDivisors_of_mul_eq_zero ha0 u.property.1 (mul_comm a u.val ▸ hua)⟩
  let b' : Ring.nonZeroZeroDivisors R :=
    ⟨b, mem_nonZeroZeroDivisors_of_mul_eq_zero hb0 v.property.1 (mul_comm b v.val ▸ hvb)⟩
  by_cases hab : a * b = 0
  · by_cases hua_eq : u = a'
    · have hub : u.val * b'.val = 0 := by
        have : u.val = a := congrArg Subtype.val hua_eq
        simpa [b', this] using hab
      have hub_ne : u ≠ b' := fun h ↦ hmul (by
        have hb_eq : b = u.val := (congrArg Subtype.val h).symm
        simpa [hb_eq, mul_comm] using hvb)
      have hbv_ne : b' ≠ v := fun h ↦ hmul (by
        have hb_eq : b = v.val := congrArg Subtype.val h
        simpa [b', hb_eq] using hub)
      exact edist_le_three_of_adj_adj ⟨hub_ne, hub⟩ ⟨hbv_ne, mul_comm b v.val ▸ hvb⟩
    · by_cases hvb_eq : v = b'
      · have hva : a'.val * v.val = 0 := by
          have : v.val = b := congrArg Subtype.val hvb_eq
          simpa [a', this] using hab
        have hav_ne : a' ≠ v := fun h ↦ hmul (by
          have ha_eq : a = v.val := congrArg Subtype.val h
          simpa [ha_eq] using hua)
        exact edist_le_three_of_adj_adj ⟨hua_eq, hua⟩ ⟨hav_ne, hva⟩
      · by_cases hab_eq : a' = b'
        · have hav_ne : a' ≠ v := fun h ↦ hmul (by
            have ha_eq : a = v.val := congrArg Subtype.val h
            simpa [ha_eq] using hua)
          exact edist_le_three_of_adj_adj ⟨hua_eq, hua⟩
            ⟨hav_ne, by rw [hab_eq]; exact mul_comm b v.val ▸ hvb⟩
        · let hw : (zeroDivisorGraph R).Walk u v :=
            .cons ⟨hua_eq, hua⟩ (.cons ⟨hab_eq, hab⟩ (.cons ⟨Ne.symm hvb_eq,
              mul_comm b v.val ▸ hvb⟩ .nil))
          exact hw.edist_le.trans (by dsimp [hw]; norm_cast)
  · have huab : u.val * (a * b) = 0 := by rw [← mul_assoc, hua, zero_mul]
    have hvab : v.val * (a * b) = 0 := by
      calc v.val * (a * b) = (v.val * b) * a := by ac_rfl
        _ = 0 := by rw [hvb, zero_mul]
    let c : Ring.nonZeroZeroDivisors R :=
      ⟨a * b, mem_nonZeroZeroDivisors_of_mul_eq_zero hab u.property.1 (mul_comm
          (a * b) u.val ▸ huab)⟩
    have huc_ne : u ≠ c := fun h ↦ hmul (by
      have hc : a * b = u.val := (congrArg Subtype.val h).symm
      simpa [hc, mul_comm] using hvab)
    have hcv_ne : c ≠ v := fun h ↦ hmul (by
      have hc : a * b = v.val := congrArg Subtype.val h
      simpa [hc] using huab)
    exact edist_le_three_of_adj_adj ⟨huc_ne, huab⟩ ⟨hcv_ne, mul_comm (a * b) v.val ▸ hvab⟩

/-- The zero-divisor graph of any commutative monoid with zero `R` is preconnected. -/
theorem zeroDivisorGraph_preconnected (R : Type*) [CommMonoidWithZero R] :
    (zeroDivisorGraph R).Preconnected := fun u v ↦
  reachable_of_edist_ne_top <|
    ne_top_of_le_ne_top (by simp) (zeroDivisorGraph_edist_le_three R u v)

/-- **Anderson–Livingston connectedness theorem**: for any commutative monoid with zero `R`
having at least one nonzero zero divisor, `SimpleGraph.zeroDivisorGraph R` is connected. -/
theorem zeroDivisorGraph_connected (R : Type*) [CommMonoidWithZero R]
    [Nonempty (Ring.nonZeroZeroDivisors R)] :
    (zeroDivisorGraph R).Connected :=
  ⟨zeroDivisorGraph_preconnected R⟩

/-- **Anderson–Livingston extended diameter bound**:
`(SimpleGraph.zeroDivisorGraph R).ediam ≤ 3` for every commutative monoid with zero `R`. -/
theorem zeroDivisorGraph_ediam_le_three (R : Type*) [CommMonoidWithZero R] :
    (zeroDivisorGraph R).ediam ≤ 3 :=
  ediam_le_of_edist_le (zeroDivisorGraph_edist_le_three R)

/-- **Anderson–Livingston diameter bound**: `(SimpleGraph.zeroDivisorGraph R).diam ≤ 3`
for every commutative monoid with zero `R`. -/
theorem zeroDivisorGraph_diam_le_three (R : Type*) [CommMonoidWithZero R] :
    (zeroDivisorGraph R).diam ≤ 3 :=
  ENat.toNat_le_of_le_natCast (zeroDivisorGraph_ediam_le_three R)

/-- In `SimpleGraph.zeroDivisorGraph R`, the integer distance casts to the extended distance. -/
theorem natCast_dist_zeroDivisorGraph (R : Type*) [CommMonoidWithZero R]
    (u v : Ring.nonZeroZeroDivisors R) :
    ((zeroDivisorGraph R).dist u v : ℕ∞) = (zeroDivisorGraph R).edist u v :=
  (zeroDivisorGraph_preconnected R u v).coe_dist_eq_edist

/-- In `SimpleGraph.zeroDivisorGraph R`, the integer diameter casts to the extended diameter. -/
theorem natCast_diam_zeroDivisorGraph (R : Type*) [CommMonoidWithZero R] :
    ((zeroDivisorGraph R).diam : ℕ∞) = (zeroDivisorGraph R).ediam :=
  natCast_diam_eq_ediam_iff.mpr <|
    ne_top_of_le_ne_top (by simp) (zeroDivisorGraph_ediam_le_three R)

end ZeroDivisorGraphConnectivity

section ReducedDistances

variable {R : Type*} [CommMonoidWithZero R] [IsReduced R]

/-- In a reduced commutative monoid with zero `R`, two vertices of `zeroDivisorGraph R` are
adjacent if and only if their product is zero (distinctness is automatic from reducedness). -/
theorem zeroDivisorGraph_adj_iff_mul_eq_zero {u v : Ring.nonZeroZeroDivisors R} :
    (zeroDivisorGraph R).Adj u v ↔ u.val * v.val = 0 :=
  ⟨fun h ↦ h.2, fun h ↦
    ⟨fun heq ↦ u.property.1 (eq_zero_of_pow_eq_zero (n := 2) (by subst heq; rw [sq, h])), h⟩⟩

/-- In a reduced commutative monoid with zero `R`, `edist u v = 1` iff `u * v = 0`. -/
theorem zeroDivisorGraph_edist_eq_one_iff {u v : Ring.nonZeroZeroDivisors R} :
    (zeroDivisorGraph R).edist u v = 1 ↔ u.val * v.val = 0 := by
  rw [edist_eq_one_iff_adj, zeroDivisorGraph_adj_iff_mul_eq_zero]

/-- In a reduced commutative monoid with zero `R`, `dist u v = 1` iff `u * v = 0`. -/
theorem zeroDivisorGraph_dist_eq_one_iff {u v : Ring.nonZeroZeroDivisors R} :
    (zeroDivisorGraph R).dist u v = 1 ↔ u.val * v.val = 0 := by
  rw [← ENat.natCast_inj, natCast_dist_zeroDivisorGraph, Nat.cast_one,
    zeroDivisorGraph_edist_eq_one_iff]

/-- In a reduced commutative monoid with zero `R`, `edist u v = 2` iff `u ≠ v`, `u * v ≠ 0`, and
`u` and `v` share a nonzero common annihilator. -/
theorem zeroDivisorGraph_edist_eq_two_iff {u v : Ring.nonZeroZeroDivisors R} :
    (zeroDivisorGraph R).edist u v = 2 ↔
      u ≠ v ∧ u.val * v.val ≠ 0 ∧
        ∃ w : Ring.nonZeroZeroDivisors R, u.val * w.val = 0 ∧ v.val * w.val = 0 := by
  rw [edist_eq_two_iff, zeroDivisorGraph_adj_iff_mul_eq_zero]
  simp only [Set.Nonempty, mem_commonNeighbors, zeroDivisorGraph_adj_iff_mul_eq_zero]

/-- In a reduced commutative monoid with zero `R`, `dist u v = 2` iff `u ≠ v`, `u * v ≠ 0`, and
`u` and `v` share a nonzero common annihilator. -/
theorem zeroDivisorGraph_dist_eq_two_iff {u v : Ring.nonZeroZeroDivisors R} :
    (zeroDivisorGraph R).dist u v = 2 ↔
      u ≠ v ∧ u.val * v.val ≠ 0 ∧
        ∃ w : Ring.nonZeroZeroDivisors R, u.val * w.val = 0 ∧ v.val * w.val = 0 := by
  rw [← ENat.natCast_inj, natCast_dist_zeroDivisorGraph, Nat.cast_ofNat,
    zeroDivisorGraph_edist_eq_two_iff]

/-- In a reduced commutative monoid with zero `R`, `edist u v = 3` iff `u * v ≠ 0` and `u`, `v`
have no common nonzero annihilator. -/
theorem zeroDivisorGraph_edist_eq_three_iff {u v : Ring.nonZeroZeroDivisors R} :
    (zeroDivisorGraph R).edist u v = 3 ↔
      u.val * v.val ≠ 0 ∧
        ∀ w : Ring.nonZeroZeroDivisors R, ¬ (u.val * w.val = 0 ∧ v.val * w.val = 0) := by
  have hle : (zeroDivisorGraph R).edist u v ≤ 3 := zeroDivisorGraph_edist_le_three R u v
  have h3_iff : (zeroDivisorGraph R).edist u v = 3 ↔ 2 < (zeroDivisorGraph R).edist u v := by
    refine ⟨fun h ↦ by rw [h]; decide, fun h ↦ le_antisymm hle ?_⟩
    rw [← natCast_dist_zeroDivisorGraph] at h ⊢
    exact_mod_cast (by exact_mod_cast h : 2 < (zeroDivisorGraph R).dist u v)
  rw [h3_iff, two_lt_edist_iff, zeroDivisorGraph_adj_iff_mul_eq_zero,
    Set.eq_empty_iff_forall_notMem]
  simp only [mem_commonNeighbors, zeroDivisorGraph_adj_iff_mul_eq_zero]
  refine ⟨fun ⟨_, hmul, hall⟩ ↦ ⟨hmul, hall⟩,
    fun ⟨hmul, hall⟩ ↦ ⟨?_, hmul, hall⟩⟩
  rintro rfl
  obtain ⟨s, hs0, hus⟩ := u.property.2
  exact hall ⟨s, mem_nonZeroZeroDivisors_of_mul_eq_zero hs0 u.property.1 (mul_comm s u.val ▸ hus)⟩
    ⟨hus, hus⟩

/-- In a reduced commutative monoid with zero `R`, `dist u v = 3` iff `u * v ≠ 0` and `u`, `v`
have no common nonzero annihilator. -/
theorem zeroDivisorGraph_dist_eq_three_iff {u v : Ring.nonZeroZeroDivisors R} :
    (zeroDivisorGraph R).dist u v = 3 ↔
      u.val * v.val ≠ 0 ∧
        ∀ w : Ring.nonZeroZeroDivisors R, ¬ (u.val * w.val = 0 ∧ v.val * w.val = 0) := by
  rw [← ENat.natCast_inj, natCast_dist_zeroDivisorGraph, Nat.cast_ofNat,
    zeroDivisorGraph_edist_eq_three_iff]

end ReducedDistances

/-! ### 3. Four-Cycles and Azarpanah–Motamedi Shortest Cycles -/

section ReducedTwoTorsionFreeCycles

private lemma edist_zeroDivisorGraph_eq_one_or_two_or_three
    {R : Type*} [CommMonoidWithZero R] {u v : Ring.nonZeroZeroDivisors R} (huv : u ≠ v) :
    (zeroDivisorGraph R).edist u v = 1 ∨
      (zeroDivisorGraph R).edist u v = 2 ∨
      (zeroDivisorGraph R).edist u v = 3 := by
  have hle : (zeroDivisorGraph R).dist u v ≤ 3 := by
    have h := zeroDivisorGraph_edist_le_three R u v
    rw [← natCast_dist_zeroDivisorGraph] at h
    exact_mod_cast h
  have hpos : 0 < (zeroDivisorGraph R).dist u v :=
    (zeroDivisorGraph_preconnected R u v).pos_dist_of_ne huv
  have hcases :
      (zeroDivisorGraph R).dist u v = 1 ∨
      (zeroDivisorGraph R).dist u v = 2 ∨
      (zeroDivisorGraph R).dist u v = 3 := by omega
  rcases hcases with h | h | h
  · exact Or.inl (by rw [← natCast_dist_zeroDivisorGraph, h]; rfl)
  · exact Or.inr (Or.inl (by rw [← natCast_dist_zeroDivisorGraph, h]; rfl))
  · exact Or.inr (Or.inr (by rw [← natCast_dist_zeroDivisorGraph, h]; rfl))

private def twoMulVertex {R : Type*} [CommRing R]
    (h2 : ∀ x : R, 2 * x = 0 → x = 0) (u : Ring.nonZeroZeroDivisors R) :
    Ring.nonZeroZeroDivisors R :=
  ⟨2 * u.val, fun h0 ↦ u.property.1 (h2 u.val h0),
    let ⟨s, hs0, hus⟩ := u.property.2
    ⟨s, hs0, by rw [mul_assoc, hus, mul_zero]⟩⟩

private lemma twoMulVertex_ne_self {R : Type*} [CommRing R]
    (h2 : ∀ x : R, 2 * x = 0 → x = 0) (u : Ring.nonZeroZeroDivisors R) :
    twoMulVertex h2 u ≠ u := by
  intro heq
  have hv : (2 : R) * u.val = u.val := congrArg Subtype.val heq
  have hu0 : u.val = 0 := by
    calc u.val = 2 * u.val - u.val := by ring
      _ = 0 := sub_eq_zero.mpr hv
  exact u.property.1 hu0

variable {R : Type*} [CommRing R] [IsReduced R]

private lemma twoMulVertex_adj_right (h2 : ∀ x : R, 2 * x = 0 → x = 0)
    {u v : Ring.nonZeroZeroDivisors R} (hadj : (zeroDivisorGraph R).Adj u v) :
    (zeroDivisorGraph R).Adj u (twoMulVertex h2 v) := by
  rw [zeroDivisorGraph_adj_iff_mul_eq_zero] at hadj ⊢
  change u.val * (2 * v.val) = 0
  rw [mul_left_comm, hadj, mul_zero]

private lemma twoMulVertex_adj_both (h2 : ∀ x : R, 2 * x = 0 → x = 0)
    {u v : Ring.nonZeroZeroDivisors R} (hadj : (zeroDivisorGraph R).Adj u v) :
    (zeroDivisorGraph R).Adj (twoMulVertex h2 u) (twoMulVertex h2 v) := by
  rw [zeroDivisorGraph_adj_iff_mul_eq_zero] at hadj ⊢
  change (2 * u.val) * (2 * v.val) = 0
  calc (2 * u.val) * (2 * v.val) = 4 * (u.val * v.val) := by ring
    _ = 0 := by rw [hadj, mul_zero]

/-- **Every edge lies on a $4$-cycle**: in a reduced $2$-torsion-free commutative ring `R`, every
edge `s(u, v)` of `SimpleGraph.zeroDivisorGraph R` belongs to a $4$-cycle
`u - v - 2u - 2v - u`. -/
theorem exists_isCycle_length_four_mem_edges_zeroDivisorGraph
    (h2 : ∀ x : R, 2 * x = 0 → x = 0) {u v : Ring.nonZeroZeroDivisors R}
    (hadj : (zeroDivisorGraph R).Adj u v) :
    ∃ w : (zeroDivisorGraph R).Walk u u, w.IsCycle ∧ w.length = 4 ∧ s(u, v) ∈ w.edges := by
  have h₁ : (zeroDivisorGraph R).Adj u v := hadj
  have h₂ : (zeroDivisorGraph R).Adj v (twoMulVertex h2 u) :=
    twoMulVertex_adj_right h2 hadj.symm
  have h₃ : (zeroDivisorGraph R).Adj (twoMulVertex h2 u) (twoMulVertex h2 v) :=
    twoMulVertex_adj_both h2 hadj
  have h₄ : (zeroDivisorGraph R).Adj (twoMulVertex h2 v) u :=
    (twoMulVertex_adj_right h2 hadj).symm
  let w : (zeroDivisorGraph R).Walk u u := .cons h₁ (.cons h₂ (.cons h₃ (.cons h₄ .nil)))
  refine ⟨w, ?_, rfl, by simp [w]⟩
  rw [Walk.isCycle_iff_isPath_tail_and_le_length]
  refine ⟨?_, by simp [w]⟩
  rw [Walk.isPath_def]
  simp [w, h₁.ne.symm, h₂.ne, h₃.ne, h₄.ne, (twoMulVertex_ne_self h2 u),
    (twoMulVertex_ne_self h2 v).symm]

/-- **Every vertex lies on a $4$-cycle**: in a reduced $2$-torsion-free commutative ring `R`, every
vertex of `SimpleGraph.zeroDivisorGraph R` lies on a $4$-cycle. -/
theorem exists_isCycle_length_four_zeroDivisorGraph
    (h2 : ∀ x : R, 2 * x = 0 → x = 0) (u : Ring.nonZeroZeroDivisors R) :
    ∃ w : (zeroDivisorGraph R).Walk u u, w.IsCycle ∧ w.length = 4 := by
  obtain ⟨s, hs0, hus⟩ := u.property.2
  let v : Ring.nonZeroZeroDivisors R :=
    ⟨s, mem_nonZeroZeroDivisors_of_mul_eq_zero hs0 u.property.1 (mul_comm s u.val ▸ hus)⟩
  have hadj : (zeroDivisorGraph R).Adj u v := zeroDivisorGraph_adj_iff_mul_eq_zero.mpr hus
  obtain ⟨w, hw, hlen, -⟩ := exists_isCycle_length_four_mem_edges_zeroDivisorGraph h2 hadj
  exact ⟨w, hw, hlen⟩

private lemma four_mem_cycleLengthsThrough_of_edist_eq_two
    (h2 : ∀ x : R, 2 * x = 0 → x = 0) {u v : Ring.nonZeroZeroDivisors R}
    (hdist : (zeroDivisorGraph R).edist u v = 2) :
    4 ∈ (zeroDivisorGraph R).cycleLengthsThrough u v := by
  obtain ⟨huv, -, a, hua, hva⟩ := zeroDivisorGraph_edist_eq_two_iff.mp hdist
  have h₁ : (zeroDivisorGraph R).Adj u a := zeroDivisorGraph_adj_iff_mul_eq_zero.mpr hua
  have h₂ : (zeroDivisorGraph R).Adj a v :=
    zeroDivisorGraph_adj_iff_mul_eq_zero.mpr (mul_comm a.val v.val ▸ hva)
  have h₃ : (zeroDivisorGraph R).Adj v (twoMulVertex h2 a) := twoMulVertex_adj_right h2 h₂.symm
  have h₄ : (zeroDivisorGraph R).Adj (twoMulVertex h2 a) u :=
    (twoMulVertex_adj_right h2 h₁).symm
  let w : (zeroDivisorGraph R).Walk u u := .cons h₁ (.cons h₂ (.cons h₃ (.cons h₄ .nil)))
  refine ⟨w, ?_, by simp [w], rfl⟩
  rw [Walk.isCycle_iff_isPath_tail_and_le_length]
  refine ⟨?_, by simp [w]⟩
  rw [Walk.isPath_def]
  simp [w, huv.symm, h₁.ne.symm, h₂.ne, h₃.ne, h₄.ne, (twoMulVertex_ne_self h2 a).symm]

private lemma six_mem_cycleLengthsThrough_of_edist_eq_three
    (h2 : ∀ x : R, 2 * x = 0 → x = 0) {u v : Ring.nonZeroZeroDivisors R}
    (hdist : (zeroDivisorGraph R).edist u v = 3) :
    6 ∈ (zeroDivisorGraph R).cycleLengthsThrough u v := by
  have huv : u ≠ v := fun h ↦ by subst h; simp at hdist
  have hnot_adj : ¬ (zeroDivisorGraph R).Adj u v := fun h ↦ by
    rw [edist_eq_one_iff_adj.mpr h] at hdist
    norm_num at hdist
  obtain ⟨p, hp⟩ := exists_walk_of_edist_eq_coe hdist
  cases p with
  | nil => simp at hp
  | cons h₁ p₁ =>
    cases p₁ with
    | nil => simp at hp
    | cons h₂ p₂ =>
      cases p₂ with
      | nil => simp at hp
      | cons h₃ p₃ =>
        cases p₃ with
        | cons _ _ => simp at hp
        | nil =>
          rename_i a b
          have h₄ : (zeroDivisorGraph R).Adj v (twoMulVertex h2 b) :=
            twoMulVertex_adj_right h2 h₃.symm
          have h₅ : (zeroDivisorGraph R).Adj (twoMulVertex h2 b) (twoMulVertex h2 a) :=
            twoMulVertex_adj_both h2 h₂.symm
          have h₆ : (zeroDivisorGraph R).Adj (twoMulVertex h2 a) u :=
            (twoMulVertex_adj_right h2 h₁).symm
          have hbu : b ≠ u := fun h ↦ hnot_adj (h ▸ h₃)
          have hav : a ≠ v := fun h ↦ hnot_adj (h ▸ h₁)
          have h2bu : twoMulVertex h2 b ≠ u := fun h ↦ hnot_adj (h ▸ h₄.symm)
          have h2av : twoMulVertex h2 a ≠ v := fun h ↦ hnot_adj (h ▸ h₆.symm)
          have ha2b : a ≠ twoMulVertex h2 b := (twoMulVertex_adj_right h2 h₂).ne
          have hb2a : b ≠ twoMulVertex h2 a := (twoMulVertex_adj_right h2 h₂.symm).ne
          let w : (zeroDivisorGraph R).Walk u u :=
            .cons h₁ (.cons h₂ (.cons h₃ (.cons h₄ (.cons h₅ (.cons h₆ .nil)))))
          refine ⟨w, ?_, by simp [w], rfl⟩
          rw [Walk.isCycle_iff_isPath_tail_and_le_length]
          refine ⟨?_, by simp [w]⟩
          rw [Walk.isPath_def]
          simp [w, huv.symm, h₁.ne.symm, h₂.ne, h₃.ne, h₄.ne, h₅.ne, h₆.ne,
            hbu, hav, h2bu, h2av.symm, ha2b, hb2a,
            (twoMulVertex_ne_self h2 a).symm, (twoMulVertex_ne_self h2 b).symm]

/-- For any two distinct vertices `u ≠ v` in `SimpleGraph.zeroDivisorGraph R` over a reduced
$2$-torsion-free commutative ring `R`, there exists a cycle passing through both `u` and `v`. -/
theorem nonempty_cycleLengthsThrough_zeroDivisorGraph
    (h2 : ∀ x : R, 2 * x = 0 → x = 0) {u v : Ring.nonZeroZeroDivisors R} (huv : u ≠ v) :
    ((zeroDivisorGraph R).cycleLengthsThrough u v).Nonempty := by
  rcases edist_zeroDivisorGraph_eq_one_or_two_or_three huv with h1 | h2d | h3
  · obtain ⟨w, hw, hlen, hedge⟩ :=
      exists_isCycle_length_four_mem_edges_zeroDivisorGraph h2 (edist_eq_one_iff_adj.mp h1)
    exact ⟨4, w, hw, Walk.snd_mem_support_of_mem_edges w hedge, hlen⟩
  · exact ⟨4, four_mem_cycleLengthsThrough_of_edist_eq_two h2 h2d⟩
  · exact ⟨6, six_mem_cycleLengthsThrough_of_edist_eq_three h2 h3⟩

/-- **Azarpanah–Motamedi shortest-cycle theorem**: for any two distinct vertices `u ≠ v` in
`SimpleGraph.zeroDivisorGraph R` over a reduced $2$-torsion-free commutative ring `R`, the
shortest cycle passing through both `u` and `v` has length in `{3, 4, 6}`. -/
theorem sInf_cycleLengthsThrough_zeroDivisorGraph_mem
    (h2 : ∀ x : R, 2 * x = 0 → x = 0) {u v : Ring.nonZeroZeroDivisors R} (huv : u ≠ v) :
    sInf ((zeroDivisorGraph R).cycleLengthsThrough u v) ∈ ({3, 4, 6} : Set ℕ) := by
  have hne := nonempty_cycleLengthsThrough_zeroDivisorGraph h2 huv
  have hmem : sInf ((zeroDivisorGraph R).cycleLengthsThrough u v) ∈
      (zeroDivisorGraph R).cycleLengthsThrough u v := Nat.sInf_mem hne
  have h3 : 3 ≤ sInf ((zeroDivisorGraph R).cycleLengthsThrough u v) :=
    three_le_of_mem_cycleLengthsThrough hmem
  rcases edist_zeroDivisorGraph_eq_one_or_two_or_three huv with h1 | h2d | h3d
  · obtain ⟨w, hw, hlen, hedge⟩ :=
      exists_isCycle_length_four_mem_edges_zeroDivisorGraph h2 (edist_eq_one_iff_adj.mp h1)
    have h4 : sInf ((zeroDivisorGraph R).cycleLengthsThrough u v) ≤ 4 :=
      Nat.sInf_le ⟨w, hw, Walk.snd_mem_support_of_mem_edges w hedge, hlen⟩
    have : sInf ((zeroDivisorGraph R).cycleLengthsThrough u v) = 3 ∨
        sInf ((zeroDivisorGraph R).cycleLengthsThrough u v) = 4 := by omega
    rcases this with h | h <;> simp [h]
  · have h4 : sInf ((zeroDivisorGraph R).cycleLengthsThrough u v) ≤ 4 :=
      Nat.sInf_le (four_mem_cycleLengthsThrough_of_edist_eq_two h2 h2d)
    have : sInf ((zeroDivisorGraph R).cycleLengthsThrough u v) = 3 ∨
        sInf ((zeroDivisorGraph R).cycleLengthsThrough u v) = 4 := by omega
    rcases this with h | h <;> simp [h]
  · have hle6 : sInf ((zeroDivisorGraph R).cycleLengthsThrough u v) ≤ 6 :=
      Nat.sInf_le (six_mem_cycleLengthsThrough_of_edist_eq_three h2 h3d)
    have hge6 : 6 ≤ sInf ((zeroDivisorGraph R).cycleLengthsThrough u v) := by
      have h := two_mul_edist_le_of_mem_cycleLengthsThrough hmem
      rw [h3d] at h
      exact_mod_cast h
    have heq : sInf ((zeroDivisorGraph R).cycleLengthsThrough u v) = 6 := le_antisymm hle6 hge6
    simp [heq]

end ReducedTwoTorsionFreeCycles

/-! ### 4. Concrete Five-Cycle Witness on `Fin 3 → R` and `Fin 3 → ℂ` -/

section FiveCycleWitness

private lemma pi_fin_three_ne_of_apply_ne {R : Type*} {f g : Fin 3 → R} (i : Fin 3)
    (h : f i ≠ g i) : f ≠ g := fun heq ↦ h (congrFun heq i)

private lemma subtype_pi_fin_three_ne_of_apply_ne {R : Type*} {p : (Fin 3 → R) → Prop}
    {u v : Subtype p} (i : Fin 3) (h : u.val i ≠ v.val i) : u ≠ v :=
  fun heq ↦ h (congrFun (congrArg Subtype.val heq) i)

/-- **Explicit $5$-cycle in `SimpleGraph.zeroDivisorGraph (Fin 3 → R)`**: for any nontrivial
commutative ring `R` with `(2 : R) ≠ 0`, the vertices
`(1, 0, 0) - (0, 1, 0) - (0, 0, 1) - (2, 0, 0) - (0, 2, 1) - (1, 0, 0)` form a $5$-cycle in
`SimpleGraph.zeroDivisorGraph (Fin 3 → R)`. -/
theorem exists_isCycle_length_five_zeroDivisorGraph_pi_fin_three_of_two_ne_zero
    {R : Type*} [CommRing R] [Nontrivial R] (h2 : (2 : R) ≠ 0) :
    ∃ (u : Ring.nonZeroZeroDivisors (Fin 3 → R))
      (w : (zeroDivisorGraph (Fin 3 → R)).Walk u u),
      w.IsCycle ∧ w.length = 5 := by
  have h12 : (1 : R) ≠ 2 := fun h ↦ one_ne_zero (by
    calc (1 : R) = 2 - 1 := by ring
      _ = 0 := sub_eq_zero.mpr h.symm)
  let f₀ : Fin 3 → R := ![1, 0, 0]
  let f₁ : Fin 3 → R := ![0, 1, 0]
  let f₂ : Fin 3 → R := ![0, 0, 1]
  let f₃ : Fin 3 → R := ![2, 0, 0]
  let f₄ : Fin 3 → R := ![0, 2, 1]
  have hf₀ : f₀ ≠ 0 := pi_fin_three_ne_of_apply_ne 0 one_ne_zero
  have hf₁ : f₁ ≠ 0 := pi_fin_three_ne_of_apply_ne 1 one_ne_zero
  have hf₂ : f₂ ≠ 0 := pi_fin_three_ne_of_apply_ne 2 one_ne_zero
  have hf₃ : f₃ ≠ 0 := pi_fin_three_ne_of_apply_ne 0 h2
  have hf₄ : f₄ ≠ 0 := pi_fin_three_ne_of_apply_ne 2 one_ne_zero
  have hm₀₁ : f₀ * f₁ = 0 := by ext i; fin_cases i <;> simp [f₀, f₁]
  have hm₁₂ : f₁ * f₂ = 0 := by ext i; fin_cases i <;> simp [f₁, f₂]
  have hm₂₃ : f₂ * f₃ = 0 := by ext i; fin_cases i <;> simp [f₂, f₃]
  have hm₃₄ : f₃ * f₄ = 0 := by ext i; fin_cases i <;> simp [f₃, f₄]
  have hm₄₀ : f₄ * f₀ = 0 := by ext i; fin_cases i <;> simp [f₄, f₀]
  let v₀ : Ring.nonZeroZeroDivisors (Fin 3 → R) := ⟨f₀, hf₀, f₁, hf₁, hm₀₁⟩
  let v₁ : Ring.nonZeroZeroDivisors (Fin 3 → R) := ⟨f₁, hf₁, f₂, hf₂, hm₁₂⟩
  let v₂ : Ring.nonZeroZeroDivisors (Fin 3 → R) := ⟨f₂, hf₂, f₃, hf₃, hm₂₃⟩
  let v₃ : Ring.nonZeroZeroDivisors (Fin 3 → R) := ⟨f₃, hf₃, f₄, hf₄, hm₃₄⟩
  let v₄ : Ring.nonZeroZeroDivisors (Fin 3 → R) := ⟨f₄, hf₄, f₀, hf₀, hm₄₀⟩
  have hne01 : v₀ ≠ v₁ := subtype_pi_fin_three_ne_of_apply_ne 0 one_ne_zero
  have hne02 : v₀ ≠ v₂ := subtype_pi_fin_three_ne_of_apply_ne 0 one_ne_zero
  have hne03 : v₀ ≠ v₃ := subtype_pi_fin_three_ne_of_apply_ne 0 h12
  have hne04 : v₀ ≠ v₄ := subtype_pi_fin_three_ne_of_apply_ne 0 one_ne_zero
  have hne12 : v₁ ≠ v₂ := subtype_pi_fin_three_ne_of_apply_ne 1 one_ne_zero
  have hne13 : v₁ ≠ v₃ := subtype_pi_fin_three_ne_of_apply_ne 1 one_ne_zero
  have hne14 : v₁ ≠ v₄ := subtype_pi_fin_three_ne_of_apply_ne 2 zero_ne_one
  have hne23 : v₂ ≠ v₃ := subtype_pi_fin_three_ne_of_apply_ne 2 one_ne_zero
  have hne24 : v₂ ≠ v₄ := subtype_pi_fin_three_ne_of_apply_ne 1 h2.symm
  have hne34 : v₃ ≠ v₄ := subtype_pi_fin_three_ne_of_apply_ne 0 h2
  have h01 : (zeroDivisorGraph (Fin 3 → R)).Adj v₀ v₁ := ⟨hne01, hm₀₁⟩
  have h12' : (zeroDivisorGraph (Fin 3 → R)).Adj v₁ v₂ := ⟨hne12, hm₁₂⟩
  have h23 : (zeroDivisorGraph (Fin 3 → R)).Adj v₂ v₃ := ⟨hne23, hm₂₃⟩
  have h34 : (zeroDivisorGraph (Fin 3 → R)).Adj v₃ v₄ := ⟨hne34, hm₃₄⟩
  have h40 : (zeroDivisorGraph (Fin 3 → R)).Adj v₄ v₀ := ⟨hne04.symm, hm₄₀⟩
  let w : (zeroDivisorGraph (Fin 3 → R)).Walk v₀ v₀ :=
    .cons h01 (.cons h12' (.cons h23 (.cons h34 (.cons h40 .nil))))
  refine ⟨v₀, w, ?_, rfl⟩
  rw [Walk.isCycle_iff_isPath_tail_and_le_length]
  refine ⟨?_, by simp [w]⟩
  rw [Walk.isPath_def]
  simp [w, hne01.symm, hne02.symm, hne03.symm, hne04.symm,
    hne12, hne13, hne14, hne23, hne24, hne34]

/-- **Explicit $5$-cycle in `SimpleGraph.zeroDivisorGraph (Fin 3 → ℂ)`**: the zero-divisor graph
of `Fin 3 → ℂ` contains a cycle of length `5`. -/
theorem exists_isCycle_length_five_zeroDivisorGraph_pi_fin_three :
    ∃ (u : Ring.nonZeroZeroDivisors (Fin 3 → ℂ))
      (w : (zeroDivisorGraph (Fin 3 → ℂ)).Walk u u),
      w.IsCycle ∧ w.length = 5 :=
  exists_isCycle_length_five_zeroDivisorGraph_pi_fin_three_of_two_ne_zero (R := ℂ) two_ne_zero

end FiveCycleWitness

end SimpleGraph
