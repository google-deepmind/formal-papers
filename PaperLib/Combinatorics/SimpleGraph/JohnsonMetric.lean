module

public import PaperLib.Combinatorics.SimpleGraph.Antipodal
public import PaperLib.Combinatorics.SimpleGraph.Kneser

/-!
# Metric Geometry, Distance-Transitivity, and Antipodality of Johnson Graphs

This module develops the metric and symmetry theory of Johnson graphs `SimpleGraph.johnsonGraph V r`
on `{s : Finset V // s.card = r}`:

1. **Walk length bounds, explicit geodesic swaps, and connectedness**: lower bound
   `r - (s.1 ∩ t.1).card ≤ w.length` for arbitrary walks, inductive single-element swap paths
   achieving equality, `[Fintype V]`-free preconnectedness (`preconnected_johnsonGraph`), and
   `connected_johnsonGraph_iff : (johnsonGraph V r).Connected ↔ r ≤ Fintype.card V`.
2. **Exact shortest-path metric and diameter**: unconditional `@[simp, grind =]` formulas
   `edist_johnsonGraph` and `dist_johnsonGraph`, geodesic simple paths
   `exists_path_johnsonGraph_length_eq`, and exact diameter formulas `ediam_johnsonGraph` and
   `diam_johnsonGraph` (`min r (Fintype.card V - r)`).
3. **Complement isomorphism, distance-transitivity, and distance-regularity**: complement duality
   `johnsonGraphComplIso`, full-symmetry `isDistanceTransitive_johnsonGraph`, and
   distance-regularity `exists_isDistanceRegular_johnsonGraph`.
4. **Antipodality classification**: antipodality of $J(2k, k)$ (`k ≥ 2`) with explicit complement
   characterization `antipodalRel_johnsonGraph_of_card_eq_two_mul`, failure of antipodality for
   $n > 2k$ (`not_isAntipodal_johnsonGraph_of_two_mul_lt`), and the complete characterization
   `isAntipodal_johnsonGraph_iff`.
5. **Concrete `[Nontrivial]` witnesses**: positive witnesses on `johnsonGraph (Fin 4) 2` and
   `johnsonGraph (Fin 6) 3`, and negative witnesses on `johnsonGraph (Fin 3) 4` and
   `johnsonGraph (Fin 5) 2`.

## Main declarations

- `SimpleGraph.card_sdiff_le_length_walk_johnsonGraph`,
  `SimpleGraph.exists_walk_johnsonGraph_length_eq`,
  `SimpleGraph.preconnected_johnsonGraph`, `SimpleGraph.connected_johnsonGraph`,
  `SimpleGraph.connected_johnsonGraph_iff`
- `SimpleGraph.edist_johnsonGraph`, `SimpleGraph.dist_johnsonGraph`,
  `SimpleGraph.exists_path_johnsonGraph_length_eq`,
  `SimpleGraph.ediam_johnsonGraph`, `SimpleGraph.diam_johnsonGraph`
- `SimpleGraph.johnsonGraphComplIso`, `SimpleGraph.isDistanceTransitive_johnsonGraph`,
  `SimpleGraph.exists_isDistanceRegular_johnsonGraph`
- `SimpleGraph.antipodalRel_johnsonGraph_of_card_eq_two_mul`,
  `SimpleGraph.isAntipodal_johnsonGraph_of_card_eq_two_mul`,
  `SimpleGraph.not_isAntipodal_johnsonGraph_of_two_mul_lt`,
  `SimpleGraph.isAntipodal_johnsonGraph_iff`
- `SimpleGraph.diam_johnsonGraph_fin_four_two`,
  `SimpleGraph.isDistanceTransitive_johnsonGraph_fin_four_two`,
  `SimpleGraph.isAntipodal_johnsonGraph_fin_four_two`,
  `SimpleGraph.diam_johnsonGraph_fin_six_three`,
  `SimpleGraph.isAntipodal_johnsonGraph_fin_six_three`,
  `SimpleGraph.not_connected_johnsonGraph_fin_three_four`,
  `SimpleGraph.not_isAntipodal_johnsonGraph_fin_five_two`

## References

* Anqi Li, Tiande Guo, Congying Han, Bonan Li, Haoran Li, *On the optimal pivot path of simplex
  method for linear programming based on reinforcement learning*, arXiv:2210.02945 (2022)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset

namespace SimpleGraph

/-! ### 1. Walk Length Bounds, Geodesic Swaps, and Connectedness -/

section WalkAndConnectedness

variable {V : Type*} [DecidableEq V]

private lemma card_sdiff_eq_sub_inter {a b : Finset V} :
    (a \ b).card = a.card - (a ∩ b).card := by
  have h := Finset.card_sdiff_add_card_inter a b
  omega

private lemma card_inter_le_card_inter_add_one_of_adj {r : ℕ}
    {a b c : {s : Finset V // s.card = r}} (hadj : (johnsonGraph V r).Adj a b) :
    (b.val ∩ c.val).card ≤ (a.val ∩ c.val).card + 1 := by
  have hsub : b.val ∩ c.val ⊆ (a.val ∩ c.val) ∪ (b.val \ a.val) := by
    intro x hx
    rw [Finset.mem_inter] at hx
    rw [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    by_cases hxa : x ∈ a.val
    · exact Or.inl ⟨hxa, hx.2⟩
    · exact Or.inr ⟨hx.1, hxa⟩
  have hcard_sdiff : (b.val \ a.val).card = 1 := by
    have h1 : (a.val ∩ b.val).card + 1 = r := (johnsonGraph_adj r a b).mp hadj
    rw [card_sdiff_eq_sub_inter, b.property, Finset.inter_comm b.val a.val]
    omega
  calc
    (b.val ∩ c.val).card ≤ ((a.val ∩ c.val) ∪ (b.val \ a.val)).card := Finset.card_le_card hsub
    _ ≤ (a.val ∩ c.val).card + (b.val \ a.val).card := Finset.card_union_le _ _
    _ = (a.val ∩ c.val).card + 1 := by rw [hcard_sdiff]

/-- Any walk in `johnsonGraph V r` between `s` and `t` has length at least `r - (s.1 ∩ t.1).card`.
-/
theorem card_sdiff_le_length_walk_johnsonGraph {r : ℕ} {s t : {s : Finset V // s.card = r}}
    (w : (johnsonGraph V r).Walk s t) : r - (s.val ∩ t.val).card ≤ w.length := by
  induction w with
  | @nil u =>
    rw [Finset.inter_self, u.property, Nat.sub_self]
    exact Nat.zero_le _
  | @cons a b c hadj _ ih =>
    have hstep := card_inter_le_card_inter_add_one_of_adj (c := c) hadj
    simp only [Walk.length_cons]
    omega

private lemma exists_walk_johnsonGraph_of_sub_eq {r : ℕ} :
    ∀ (k : ℕ) (s t : {s : Finset V // s.card = r}),
      r - (s.val ∩ t.val).card = k → ∃ w : (johnsonGraph V r).Walk s t, w.length = k
  | 0, s, t, hk => by
    have hle : (s.val ∩ t.val).card ≤ r :=
        (Finset.card_le_card Finset.inter_subset_left).trans_eq s.property
    have hcard : (s.val ∩ t.val).card = r := by omega
    have hs_eq : s.val ∩ t.val = s.val :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [hcard, s.property])
    have ht_eq : s.val ∩ t.val = t.val :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [hcard, t.property])
    obtain rfl : s = t := Subtype.ext (hs_eq.symm.trans ht_eq)
    exact ⟨.nil, rfl⟩
  | k + 1, s, t, hk => by
    have hlt : (s.val ∩ t.val).card < r := by omega
    have hnot_st : ¬ s.val ⊆ t.val := by
      intro hsub
      have heq : s.val ∩ t.val = s.val := Finset.inter_eq_left.mpr hsub
      rw [heq, s.property] at hlt
      exact Nat.lt_irrefl r hlt
    have hnot_ts : ¬ t.val ⊆ s.val := by
      intro hsub
      have heq : s.val ∩ t.val = t.val := Finset.inter_eq_right.mpr hsub
      rw [heq, t.property] at hlt
      exact Nat.lt_irrefl r hlt
    obtain ⟨a, has, hat⟩ := Finset.not_subset.mp hnot_st
    obtain ⟨b, hbt, hbs⟩ := Finset.not_subset.mp hnot_ts
    have hab : a ≠ b := fun h ↦ hbs (h ▸ has)
    let u : Finset V := insert b (s.val.erase a)
    have hbu : b ∉ s.val.erase a := fun h ↦ hbs (Finset.mem_of_mem_erase h)
    have herase_card : (s.val.erase a).card + 1 = r := by
      rw [Finset.card_erase_add_one has, s.property]
    have hu_card : u.card = r := by
      dsimp only [u]
      rw [Finset.card_insert_of_notMem hbu, herase_card]
    let s' : {s : Finset V // s.card = r} := ⟨u, hu_card⟩
    have hinter_s : s.val ∩ s'.val = s.val.erase a := by
      ext x
      simp only [s', u, Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro ⟨hxs, rfl | ⟨hne, _⟩⟩
        · exact (hbs hxs).elim
        · exact ⟨hne, hxs⟩
      · rintro ⟨hne, hxs⟩
        exact ⟨hxs, Or.inr ⟨hne, hxs⟩⟩
    have hadj : (johnsonGraph V r).Adj s s' := by
      rw [johnsonGraph_adj, hinter_s, herase_card]
    have hinter_t : s'.val ∩ t.val = insert b (s.val ∩ t.val) := by
      ext x
      simp only [s', u, Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro ⟨rfl | ⟨_, hxs⟩, hxt⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hxs, hxt⟩
      · rintro (rfl | ⟨hxs, hxt⟩)
        · exact ⟨Or.inl rfl, hbt⟩
        · exact ⟨Or.inr ⟨fun h ↦ hat (h ▸ hxt), hxs⟩, hxt⟩
    have hb_not : b ∉ s.val ∩ t.val := fun h ↦ hbs (Finset.mem_inter.mp h).1
    have hcard_t : (s'.val ∩ t.val).card = (s.val ∩ t.val).card + 1 := by
      rw [hinter_t, Finset.card_insert_of_notMem hb_not]
    have hk' : r - (s'.val ∩ t.val).card = k := by rw [hcard_t]; omega
    obtain ⟨w, hw⟩ := exists_walk_johnsonGraph_of_sub_eq k s' t hk'
    exact ⟨.cons hadj w, by simp [hw]⟩

/-- Between any two `r`-subsets `s` and `t`, there is a swap walk in `johnsonGraph V r` of exact
length `r - (s.1 ∩ t.1).card`. -/
theorem exists_walk_johnsonGraph_length_eq {r : ℕ} (s t : {s : Finset V // s.card = r}) :
    ∃ w : (johnsonGraph V r).Walk s t, w.length = r - (s.val ∩ t.val).card :=
  exists_walk_johnsonGraph_of_sub_eq (r - (s.val ∩ t.val).card) s t rfl

end WalkAndConnectedness

/-- The Johnson graph `johnsonGraph V r` is preconnected for every type `V` (without finiteness).
-/
theorem preconnected_johnsonGraph (V : Type*) [DecidableEq V] (r : ℕ) :
    (johnsonGraph V r).Preconnected := fun s t ↦ by
  obtain ⟨w, -⟩ := exists_walk_johnsonGraph_length_eq s t
  exact ⟨w⟩

/-- When `r ≤ Fintype.card V`, the Johnson graph `johnsonGraph V r` is connected. -/
theorem connected_johnsonGraph {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
    (hr : r ≤ Fintype.card V) : (johnsonGraph V r).Connected := by
  obtain ⟨s, -, hs⟩ := (Finset.univ : Finset V).exists_subset_card_eq (by simpa using hr)
  have : Nonempty {s : Finset V // s.card = r} := ⟨⟨s, hs⟩⟩
  exact ⟨preconnected_johnsonGraph V r⟩

/-- On a finite vertex type `V`, `johnsonGraph V r` is connected if and only if
`r ≤ Fintype.card V`. -/
theorem connected_johnsonGraph_iff (V : Type*) [Fintype V] [DecidableEq V] (r : ℕ) :
    (johnsonGraph V r).Connected ↔ r ≤ Fintype.card V := by
  refine ⟨fun h ↦ ?_, connected_johnsonGraph⟩
  obtain ⟨s⟩ := h.nonempty
  exact s.property ▸ s.val.card_le_univ

/-! ### 2. Exact Shortest-Path Metric and Diameter -/

section MetricAndDiameter

variable {V : Type*} [DecidableEq V]

/-- The extended shortest-path distance in `johnsonGraph V r` equals `r - (s.1 ∩ t.1).card`. -/
@[simp, grind =]
theorem edist_johnsonGraph {r : ℕ} (s t : {s : Finset V // s.card = r}) :
    (johnsonGraph V r).edist s t = (r - (s.val ∩ t.val).card : ℕ) := by
  refine le_antisymm ?_ (le_iInf fun w ↦ Nat.cast_le.mpr (card_sdiff_le_length_walk_johnsonGraph w))
  obtain ⟨w, hw⟩ := exists_walk_johnsonGraph_length_eq s t
  exact (edist_le w).trans_eq (by simp [hw])

/-- The shortest-path distance in `johnsonGraph V r` equals `r - (s.1 ∩ t.1).card`. -/
@[simp, grind =]
theorem dist_johnsonGraph {r : ℕ} (s t : {s : Finset V // s.card = r}) :
    (johnsonGraph V r).dist s t = r - (s.val ∩ t.val).card := by
  rw [SimpleGraph.dist, edist_johnsonGraph, ENat.toNat_natCast]

/-- Between any two `r`-subsets `s` and `t`, there is a simple path in `johnsonGraph V r` of exact
length `r - (s.1 ∩ t.1).card`. -/
theorem exists_path_johnsonGraph_length_eq {r : ℕ} (s t : {s : Finset V // s.card = r}) :
    ∃ p : (johnsonGraph V r).Walk s t, p.IsPath ∧ p.length = r - (s.val ∩ t.val).card := by
  obtain ⟨p, hp⟩ := exists_walk_johnsonGraph_length_eq s t
  exact ⟨p, p.isPath_of_length_eq_dist (hp.trans (dist_johnsonGraph s t).symm), hp⟩

/-- When `r ≤ Fintype.card V`, the extended diameter of `johnsonGraph V r` equals
`min r (Fintype.card V - r)`. -/
theorem ediam_johnsonGraph [Fintype V] {r : ℕ} (hr : r ≤ Fintype.card V) :
    (johnsonGraph V r).ediam = (min r (Fintype.card V - r) : ℕ) := by
  refine le_antisymm (ediam_le_of_edist_le fun s t ↦ ?_) ?_
  · rw [edist_johnsonGraph, Nat.cast_le, le_min_iff]
    refine ⟨Nat.sub_le _ _, ?_⟩
    have hcard := Finset.card_union_add_card_inter s.val t.val
    rw [s.property, t.property] at hcard
    have huniv : (s.val ∪ t.val).card ≤ Fintype.card V := Finset.card_le_univ _
    omega
  · set m := min r (Fintype.card V - r)
    have hrm : r + m ≤ Fintype.card V := by omega
    obtain ⟨A, -, hA⟩ := (Finset.univ : Finset V).exists_subset_card_eq (by simpa using hrm)
    obtain ⟨s₀, hs₀_sub, hs₀_card⟩ := A.exists_subset_card_eq (n := r) (by rw [hA]; omega)
    obtain ⟨C, hC_sub, hC_card⟩ := s₀.exists_subset_card_eq (n := r - m) (by rw [hs₀_card]; omega)
    let B : Finset V := A \ s₀
    have hdisj : Disjoint C B := Finset.disjoint_left.mpr fun x hxC hxB ↦
      (Finset.mem_sdiff.mp hxB).2 (hC_sub hxC)
    have hB_card : B.card = m := by
      dsimp only [B]
      rw [Finset.card_sdiff_of_subset hs₀_sub, hA, hs₀_card]
      omega
    let t₀ : Finset V := C ∪ B
    have ht₀_card : t₀.card = r := by
      dsimp only [t₀]
      rw [Finset.card_union_of_disjoint hdisj, hC_card, hB_card]
      omega
    have hinter : s₀ ∩ t₀ = C := by
      ext x
      simp only [t₀, B, Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
      exact ⟨by rintro ⟨hxs, hxC | ⟨_, hnx⟩⟩; exacts [hxC, (hnx hxs).elim],
        fun hxC ↦ ⟨hC_sub hxC, Or.inl hxC⟩⟩
    let s : {s : Finset V // s.card = r} := ⟨s₀, hs₀_card⟩
    let t : {s : Finset V // s.card = r} := ⟨t₀, ht₀_card⟩
    have hed : (johnsonGraph V r).edist s t = (m : ℕ) := by
      rw [edist_johnsonGraph, show (s.val ∩ t.val).card = r - m by rw [show s.val = s₀ from rfl,
        show t.val = t₀ from rfl, hinter, hC_card]]
      congr 1
      omega
    exact hed ▸ edist_le_ediam

/-- When `r ≤ Fintype.card V`, the diameter of `johnsonGraph V r` equals
`min r (Fintype.card V - r)`. -/
theorem diam_johnsonGraph [Fintype V] {r : ℕ} (hr : r ≤ Fintype.card V) :
    (johnsonGraph V r).diam = min r (Fintype.card V - r) := by
  rw [diam, ediam_johnsonGraph hr, ENat.toNat_natCast]

end MetricAndDiameter

/-! ### 3. Complement Duality, Distance-Transitivity, and Distance-Regularity -/

section SymmetryAndDistanceRegular

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Canonical complement isomorphism `johnsonGraph V r ≃g johnsonGraph V (Fintype.card V - r)` for
`r ≤ Fintype.card V`. -/
def johnsonGraphComplIso {r : ℕ} (hr : r ≤ Fintype.card V) :
    johnsonGraph V r ≃g johnsonGraph V (Fintype.card V - r) where
  toFun s := ⟨s.valᶜ, by rw [Finset.card_compl, s.property]⟩
  invFun t := ⟨t.valᶜ, by rw [Finset.card_compl, t.property]; omega⟩
  left_inv s := Subtype.ext (compl_compl s.val)
  right_inv t := Subtype.ext (compl_compl t.val)
  map_rel_iff' {s t} := by
    change (s.valᶜ ∩ t.valᶜ).card + 1 = Fintype.card V - r ↔ (s.val ∩ t.val).card + 1 = r
    have hcomp : s.valᶜ ∩ t.valᶜ = (s.val ∪ t.val)ᶜ := (Finset.compl_union s.val t.val).symm
    have hcard_c : (s.valᶜ ∩ t.valᶜ).card = Fintype.card V - (s.val ∪ t.val).card := by
      rw [hcomp, Finset.card_compl]
    have hcard_ui := Finset.card_union_add_card_inter s.val t.val
    rw [s.property, t.property] at hcard_ui
    have huniv : (s.val ∪ t.val).card ≤ Fintype.card V := Finset.card_le_univ _
    omega

@[simp, grind =]
theorem johnsonGraphComplIso_apply_val {r : ℕ} (hr : r ≤ Fintype.card V)
    (s : {s : Finset V // s.card = r}) : (johnsonGraphComplIso hr s).val = s.valᶜ := rfl

@[simp, grind =]
theorem johnsonGraphComplIso_symm_apply_val {r : ℕ} (hr : r ≤ Fintype.card V)
    (t : {t : Finset V // t.card = Fintype.card V - r}) :
    ((johnsonGraphComplIso hr).symm t).val = t.valᶜ := rfl

private def equivOfFourPart {A₁ A₂ A₃ A₄ : Finset V}
    (h12 : Disjoint A₁ A₂) (h13 : Disjoint A₁ A₃) (h14 : Disjoint A₁ A₄)
    (h23 : Disjoint A₂ A₃) (h24 : Disjoint A₂ A₄) (h34 : Disjoint A₃ A₄)
    (hU : A₁ ∪ A₂ ∪ A₃ ∪ A₄ = Finset.univ) :
    V ≃ ({x // x ∈ A₁} ⊕ {x // x ∈ A₂}) ⊕ ({x // x ∈ A₃} ⊕ {x // x ∈ A₄}) where
  toFun x :=
    if h1 : x ∈ A₁ then .inl (.inl ⟨x, h1⟩)
    else if h2 : x ∈ A₂ then .inl (.inr ⟨x, h2⟩)
    else if h3 : x ∈ A₃ then .inr (.inl ⟨x, h3⟩)
    else .inr (.inr ⟨x, by
      have hx := hU ▸ Finset.mem_univ x
      simp only [Finset.mem_union] at hx
      rcases hx with ((h | h) | h) | h
      · exact (h1 h).elim
      · exact (h2 h).elim
      · exact (h3 h).elim
      · exact h⟩)
  invFun := Sum.elim (Sum.elim Subtype.val Subtype.val) (Sum.elim Subtype.val Subtype.val)
  left_inv x := by
    by_cases h1 : x ∈ A₁
    · simp [h1]
    · by_cases h2 : x ∈ A₂
      · simp [h1, h2]
      · by_cases h3 : x ∈ A₃ <;> simp [h1, h2, h3]
  right_inv := by
    rintro ((⟨x, hx⟩ | ⟨x, hx⟩) | (⟨x, hx⟩ | ⟨x, hx⟩))
    · simp [hx]
    · simp [hx, Finset.disjoint_left.mp h12.symm hx]
    · simp [hx, Finset.disjoint_left.mp h13.symm hx, Finset.disjoint_left.mp h23.symm hx]
    · simp [Finset.disjoint_left.mp h14.symm hx, Finset.disjoint_left.mp h24.symm hx,
        Finset.disjoint_left.mp h34.symm hx]

omit [Fintype V] in
private lemma exists_perm_map_pair_finset [Finite V] {s t s' t' : Finset V}
    (hs : s.card = s'.card) (ht : t.card = t'.card) (hst : (s ∩ t).card = (s' ∩ t').card) :
    ∃ π : Equiv.Perm V, s.map π.toEmbedding = s' ∧ t.map π.toEmbedding = t' := by
  let _ := Fintype.ofFinite V
  let A₁ := s ∩ t
  let A₂ := s \ t
  let A₃ := t \ s
  let A₄ := (s ∪ t)ᶜ
  let B₁ := s' ∩ t'
  let B₂ := s' \ t'
  let B₃ := t' \ s'
  let B₄ := (s' ∪ t')ᶜ
  have hdisjA : Disjoint A₁ A₂ ∧ Disjoint A₁ A₃ ∧ Disjoint A₁ A₄ ∧
      Disjoint A₂ A₃ ∧ Disjoint A₂ A₄ ∧ Disjoint A₃ A₄ := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [Finset.disjoint_left] <;> intro x hx hy <;>
      simp only [A₁, A₂, A₃, A₄, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_compl,
        Finset.mem_union] at hx hy <;> tauto
  have hdisjB : Disjoint B₁ B₂ ∧ Disjoint B₁ B₃ ∧ Disjoint B₁ B₄ ∧
      Disjoint B₂ B₃ ∧ Disjoint B₂ B₄ ∧ Disjoint B₃ B₄ := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [Finset.disjoint_left] <;> intro x hx hy <;>
      simp only [B₁, B₂, B₃, B₄, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_compl,
        Finset.mem_union] at hx hy <;> tauto
  have hUA : A₁ ∪ A₂ ∪ A₃ ∪ A₄ = Finset.univ := by
    ext x
    simp only [A₁, A₂, A₃, A₄, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff,
      Finset.mem_compl, Finset.mem_univ, iff_true]
    tauto
  have hUB : B₁ ∪ B₂ ∪ B₃ ∪ B₄ = Finset.univ := by
    ext x
    simp only [B₁, B₂, B₃, B₄, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff,
      Finset.mem_compl, Finset.mem_univ, iff_true]
    tauto
  have hcard1 : Fintype.card {x // x ∈ A₁} = Fintype.card {x // x ∈ B₁} := by
    simpa [Fintype.card_coe] using hst
  have hcard2 : Fintype.card {x // x ∈ A₂} = Fintype.card {x // x ∈ B₂} := by
    simp only [Fintype.card_coe, A₂, B₂, card_sdiff_eq_sub_inter]
    rw [hs, hst]
  have hcard3 : Fintype.card {x // x ∈ A₃} = Fintype.card {x // x ∈ B₃} := by
    simp only [Fintype.card_coe, A₃, B₃, card_sdiff_eq_sub_inter, Finset.inter_comm t s,
      Finset.inter_comm t' s']
    rw [ht, hst]
  have hcard4 : Fintype.card {x // x ∈ A₄} = Fintype.card {x // x ∈ B₄} := by
    simp only [Fintype.card_coe, A₄, B₄, Finset.card_compl]
    have hA := Finset.card_union_add_card_inter s t
    have hB := Finset.card_union_add_card_inter s' t'
    omega
  let eA := equivOfFourPart hdisjA.1 hdisjA.2.1 hdisjA.2.2.1 hdisjA.2.2.2.1
    hdisjA.2.2.2.2.1 hdisjA.2.2.2.2.2 hUA
  let eB := equivOfFourPart hdisjB.1 hdisjB.2.1 hdisjB.2.2.1 hdisjB.2.2.2.1
    hdisjB.2.2.2.2.1 hdisjB.2.2.2.2.2 hUB
  let e1 := Fintype.equivOfCardEq hcard1
  let e2 := Fintype.equivOfCardEq hcard2
  let e3 := Fintype.equivOfCardEq hcard3
  let e4 := Fintype.equivOfCardEq hcard4
  let e1234 := (e1.sumCongr e2).sumCongr (e3.sumCongr e4)
  let π : Equiv.Perm V := eA.trans (e1234.trans eB.symm)
  have hπ₁ (x : V) (h1 : x ∈ A₁) : π x ∈ B₁ := by
    have he : eA x = .inl (.inl ⟨x, h1⟩) := by simp [eA, equivOfFourPart, h1]
    have hval : π x = (e1 ⟨x, h1⟩).val := by
      simp [π, he, e1234, eB, equivOfFourPart]
    exact hval ▸ (e1 ⟨x, h1⟩).property
  have hπ₂ (x : V) (h1 : x ∉ A₁) (h2 : x ∈ A₂) : π x ∈ B₂ := by
    have he : eA x = .inl (.inr ⟨x, h2⟩) := by simp [eA, equivOfFourPart, h1, h2]
    have hval : π x = (e2 ⟨x, h2⟩).val := by
      simp [π, he, e1234, eB, equivOfFourPart]
    exact hval ▸ (e2 ⟨x, h2⟩).property
  have hπ₃ (x : V) (h1 : x ∉ A₁) (h2 : x ∉ A₂) (h3 : x ∈ A₃) : π x ∈ B₃ := by
    have he : eA x = .inr (.inl ⟨x, h3⟩) := by simp [eA, equivOfFourPart, h1, h2, h3]
    have hval : π x = (e3 ⟨x, h3⟩).val := by
      simp [π, he, e1234, eB, equivOfFourPart]
    exact hval ▸ (e3 ⟨x, h3⟩).property
  have hπ₄ (x : V) (h1 : x ∉ A₁) (h2 : x ∉ A₂) (h3 : x ∉ A₃) : π x ∈ B₄ := by
    have h4 : x ∈ A₄ := by
      have hx := hUA ▸ Finset.mem_univ x
      simp only [Finset.mem_union] at hx
      tauto
    have he : eA x = .inr (.inr ⟨x, h4⟩) := by simp [eA, equivOfFourPart, h1, h2, h3]
    have hval : π x = (e4 ⟨x, h4⟩).val := by
      simp [π, he, e1234, eB, equivOfFourPart]
    exact hval ▸ (e4 ⟨x, h4⟩).property
  have hmem_s (x : V) : π x ∈ s' ↔ x ∈ s := by
    by_cases h1 : x ∈ A₁
    · exact ⟨fun _ ↦ (Finset.mem_inter.mp h1).1, fun _ ↦ (Finset.mem_inter.mp (hπ₁ x h1)).1⟩
    · by_cases h2 : x ∈ A₂
      · exact ⟨fun _ ↦ (Finset.mem_sdiff.mp h2).1,
          fun _ ↦ (Finset.mem_sdiff.mp (hπ₂ x h1 h2)).1⟩
      · have hnxs : x ∉ s := fun hxs ↦ by
          by_cases hxt : x ∈ t
          · exact h1 (Finset.mem_inter.mpr ⟨hxs, hxt⟩)
          · exact h2 (Finset.mem_sdiff.mpr ⟨hxs, hxt⟩)
        have hns : π x ∉ s' := fun hxs' ↦ by
          by_cases h3 : x ∈ A₃
          · exact (Finset.mem_sdiff.mp (hπ₃ x h1 h2 h3)).2 hxs'
          · exact (Finset.mem_compl.mp (hπ₄ x h1 h2 h3)) (Finset.mem_union.mpr (Or.inl hxs'))
        exact ⟨fun h ↦ (hns h).elim, fun h ↦ (hnxs h).elim⟩
  have hmem_t (x : V) : π x ∈ t' ↔ x ∈ t := by
    by_cases h1 : x ∈ A₁
    · exact ⟨fun _ ↦ (Finset.mem_inter.mp h1).2, fun _ ↦ (Finset.mem_inter.mp (hπ₁ x h1)).2⟩
    · by_cases h3 : x ∈ A₃
      · by_cases h2 : x ∈ A₂
        · exact (Finset.disjoint_left.mp hdisjA.2.2.2.1 h2 h3).elim
        · exact ⟨fun _ ↦ (Finset.mem_sdiff.mp h3).1,
            fun _ ↦ (Finset.mem_sdiff.mp (hπ₃ x h1 h2 h3)).1⟩
      · have hnxt : x ∉ t := fun hxt ↦ by
          by_cases hxs : x ∈ s
          · exact h1 (Finset.mem_inter.mpr ⟨hxs, hxt⟩)
          · exact h3 (Finset.mem_sdiff.mpr ⟨hxt, hxs⟩)
        have hnt : π x ∉ t' := fun hxt' ↦ by
          by_cases h2 : x ∈ A₂
          · exact (Finset.mem_sdiff.mp (hπ₂ x h1 h2)).2 hxt'
          · exact (Finset.mem_compl.mp (hπ₄ x h1 h2 h3)) (Finset.mem_union.mpr (Or.inr hxt'))
        exact ⟨fun h ↦ (hnt h).elim, fun h ↦ (hnxt h).elim⟩
  refine ⟨π, ?_, ?_⟩
  · ext y
    simp only [Finset.mem_map, Equiv.coe_toEmbedding]
    exact ⟨fun ⟨x, hx, hy⟩ ↦ hy ▸ (hmem_s x).mpr hx,
      fun hy ↦ ⟨π.symm y, (hmem_s (π.symm y)).mp (by simpa using hy), by simp⟩⟩
  · ext y
    simp only [Finset.mem_map, Equiv.coe_toEmbedding]
    exact ⟨fun ⟨x, hx, hy⟩ ↦ hy ▸ (hmem_t x).mpr hx,
      fun hy ↦ ⟨π.symm y, (hmem_t (π.symm y)).mp (by simpa using hy), by simp⟩⟩

/-- Every finite Johnson graph `johnsonGraph V r` with `r ≤ Fintype.card V` is
distance-transitive. -/
theorem isDistanceTransitive_johnsonGraph {r : ℕ} (hr : r ≤ Fintype.card V) :
    (johnsonGraph V r).IsDistanceTransitive := by
  refine ⟨connected_johnsonGraph hr, fun s t s' t' hedist ↦ ?_⟩
  rw [edist_johnsonGraph, edist_johnsonGraph, Nat.cast_inj] at hedist
  have hst_le : (s.val ∩ t.val).card ≤ r :=
    (Finset.card_le_card Finset.inter_subset_left).trans_eq s.property
  have hst'_le : (s'.val ∩ t'.val).card ≤ r :=
    (Finset.card_le_card Finset.inter_subset_left).trans_eq s'.property
  have hcard_inter : (s.val ∩ t.val).card = (s'.val ∩ t'.val).card := by omega
  obtain ⟨π, hπs, hπt⟩ := exists_perm_map_pair_finset (s.property.trans s'.property.symm)
    (t.property.trans t'.property.symm) hcard_inter
  refine ⟨johnsonGraphIso π r, Subtype.ext ?_, Subtype.ext ?_⟩
  · simpa using hπs
  · simpa using hπt

/-- Every finite Johnson graph `johnsonGraph V r` with `r ≤ Fintype.card V` is
distance-regular of diameter `(johnsonGraph V r).diam`. -/
theorem exists_isDistanceRegular_johnsonGraph {r : ℕ} (hr : r ≤ Fintype.card V) :
    ∃ k arr, (johnsonGraph V r).IsDistanceRegular k (johnsonGraph V r).diam arr :=
  (isDistanceTransitive_johnsonGraph hr).exists_isDistanceRegular

end SymmetryAndDistanceRegular

/-! ### 4. Antipodality of $J(2k, k)$ and Non-Antipodality Classification -/

section Antipodality

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma dist_johnsonGraph_eq_self_iff_eq_compl {k : ℕ}
    (hcard : Fintype.card V = 2 * k) (hk : 1 ≤ k) (s t : {s : Finset V // s.card = k}) :
    (johnsonGraph V k).dist s t = k ↔ t.val = s.valᶜ := by
  rw [dist_johnsonGraph]
  constructor
  · intro hdist
    have hzero : (s.val ∩ t.val).card = 0 := by omega
    have hdisj : Disjoint s.val t.val := Finset.disjoint_iff_inter_eq_empty.mpr
      (Finset.card_eq_zero.mp hzero)
    have hsub : t.val ⊆ s.valᶜ := Finset.subset_compl_iff_disjoint_left.mpr hdisj
    have hcc : (s.valᶜ).card ≤ t.val.card := by
      rw [Finset.card_compl, hcard, s.property, t.property]; omega
    exact Finset.eq_of_subset_of_card_le hsub hcc
  · intro ht
    have hzero : (s.val ∩ t.val).card = 0 := by
      rw [ht, Finset.disjoint_iff_inter_eq_empty.mp disjoint_compl_right, Finset.card_empty]
    rw [hzero, Nat.sub_zero]

/-- In `johnsonGraph V k` with `Fintype.card V = 2 * k`, two `k`-subsets are antipodally related
if and only if they are equal or complementary. -/
theorem antipodalRel_johnsonGraph_of_card_eq_two_mul {k : ℕ} (hcard : Fintype.card V = 2 * k)
    (s t : {s : Finset V // s.card = k}) :
    (johnsonGraph V k).antipodalRel s t ↔ s = t ∨ t.val = s.valᶜ := by
  have hr : k ≤ Fintype.card V := by omega
  rw [(connected_johnsonGraph hr).antipodalRel_iff, diam_johnsonGraph hr]
  have hmin : min k (Fintype.card V - k) = k := by omega
  rw [hmin]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hs : s.val = ∅ := Finset.card_eq_zero.mp s.property
    have ht : t.val = ∅ := Finset.card_eq_zero.mp t.property
    have hst : s = t := Subtype.ext (hs.trans ht.symm)
    simp [hst]
  · rw [dist_johnsonGraph_eq_self_iff_eq_compl hcard hk s t]

/-- When `Fintype.card V = 2 * k` and `2 ≤ k`, `johnsonGraph V k` is antipodal. -/
theorem isAntipodal_johnsonGraph_of_card_eq_two_mul {k : ℕ} (hcard : Fintype.card V = 2 * k)
    (hk : 2 ≤ k) : (johnsonGraph V k).IsAntipodal := by
  have hr : k ≤ Fintype.card V := by omega
  have hdiam : (johnsonGraph V k).diam = k := by
    rw [diam_johnsonGraph hr]; omega
  refine isAntipodal_of_existsUnique_dist_eq_diam (connected_johnsonGraph hr)
    (by rw [hdiam]; exact hk) fun s ↦ ?_
  have hcompl_card : (s.valᶜ).card = k := by rw [Finset.card_compl, hcard, s.property]; omega
  refine ⟨⟨s.valᶜ, hcompl_card⟩, ?_, fun t ht ↦ ?_⟩
  · dsimp only
    rw [hdiam, dist_johnsonGraph_eq_self_iff_eq_compl hcard (by omega) s ⟨s.valᶜ, hcompl_card⟩]
  · rw [hdiam, dist_johnsonGraph_eq_self_iff_eq_compl hcard (by omega) s t] at ht
    exact Subtype.ext ht

/-- When `2 ≤ r` and `2 * r < Fintype.card V`, `johnsonGraph V r` is not antipodal. -/
theorem not_isAntipodal_johnsonGraph_of_two_mul_lt {r : ℕ} (hr : 2 ≤ r)
    (hcard : 2 * r < Fintype.card V) : ¬ (johnsonGraph V r).IsAntipodal := by
  intro hant
  have hle : r ≤ Fintype.card V := by omega
  have hdiam : (johnsonGraph V r).diam = r := by
    rw [diam_johnsonGraph hle]; omega
  obtain ⟨s₀, -, hs₀⟩ := (Finset.univ : Finset V).exists_subset_card_eq (by simpa using hle)
  let s : {u : Finset V // u.card = r} := ⟨s₀, hs₀⟩
  have hc_card : r + 1 ≤ (s.valᶜ).card := by rw [Finset.card_compl, s.property]; omega
  obtain ⟨U, hUs, hU⟩ := (s.valᶜ).exists_subset_card_eq hc_card
  obtain ⟨x, hxU⟩ := Finset.card_pos.mp (by omega : 0 < U.card)
  obtain ⟨y, hyU⟩ := Finset.card_pos.mp (by
    rw [Finset.card_erase_of_mem hxU, hU]; omega : 0 < (U.erase x).card)
  have hxy : y ≠ x := (Finset.mem_erase.mp hyU).1
  have hyU' : y ∈ U := (Finset.mem_erase.mp hyU).2
  let t₁ : {u : Finset V // u.card = r} :=
    ⟨U.erase x, by rw [Finset.card_erase_of_mem hxU, hU]; omega⟩
  let t₂ : {u : Finset V // u.card = r} :=
    ⟨U.erase y, by rw [Finset.card_erase_of_mem hyU', hU]; omega⟩
  have hdisj₁ : (s.val ∩ t₁.val).card = 0 := by
    rw [Finset.card_eq_zero, ← Finset.disjoint_iff_inter_eq_empty, Finset.disjoint_left]
    intro z hzs hzt
    exact (Finset.mem_compl.mp (hUs (Finset.mem_of_mem_erase hzt))) hzs
  have hdisj₂ : (s.val ∩ t₂.val).card = 0 := by
    rw [Finset.card_eq_zero, ← Finset.disjoint_iff_inter_eq_empty, Finset.disjoint_left]
    intro z hzs hzt
    exact (Finset.mem_compl.mp (hUs (Finset.mem_of_mem_erase hzt))) hzs
  have hant₁ : (johnsonGraph V r).antipodalRel s t₁ := by
    rw [hant.connected.antipodalRel_iff, hdiam, dist_johnsonGraph, hdisj₁, Nat.sub_zero]
    exact Or.inr rfl
  have hant₂ : (johnsonGraph V r).antipodalRel s t₂ := by
    rw [hant.connected.antipodalRel_iff, hdiam, dist_johnsonGraph, hdisj₂, Nat.sub_zero]
    exact Or.inr rfl
  have hant₁₂ : (johnsonGraph V r).antipodalRel t₁ t₂ :=
    hant.equivalence.trans (antipodalRel_symm hant₁) hant₂
  rw [hant.connected.antipodalRel_iff, hdiam, dist_johnsonGraph] at hant₁₂
  have hinter : t₁.val ∩ t₂.val = (U.erase x).erase y := by
    ext z
    simp only [t₁, t₂, Finset.mem_inter, Finset.mem_erase]
    tauto
  have hcard_inter : (t₁.val ∩ t₂.val).card = r - 1 := by
    rw [hinter, Finset.card_erase_of_mem hyU, Finset.card_erase_of_mem hxU, hU]
    omega
  rcases hant₁₂ with heq | hdist
  · have hx_t₂ : x ∈ t₂.val := Finset.mem_erase.mpr ⟨hxy.symm, hxU⟩
    have hx_t₁ : x ∈ t₁.val := by rw [heq]; exact hx_t₂
    exact (Finset.mem_erase.mp hx_t₁).1 rfl
  · rw [hcard_inter] at hdist
    omega

/-- Complete antipodality characterization of finite Johnson graphs: `johnsonGraph V r` is
antipodal if and only if `2 ≤ r` and `Fintype.card V = 2 * r`. -/
theorem isAntipodal_johnsonGraph_iff {r : ℕ} :
    (johnsonGraph V r).IsAntipodal ↔ 2 ≤ r ∧ Fintype.card V = 2 * r := by
  refine ⟨fun hant ↦ ?_, fun ⟨hr, hcard⟩ ↦ isAntipodal_johnsonGraph_of_card_eq_two_mul hcard hr⟩
  have hle : r ≤ Fintype.card V := (connected_johnsonGraph_iff V r).mp hant.connected
  have hdiam : (johnsonGraph V r).diam = min r (Fintype.card V - r) := diam_johnsonGraph hle
  have h2 : 2 ≤ (johnsonGraph V r).diam := hant.two_le_diam
  have hr2 : 2 ≤ r := by omega
  have hcomp2 : 2 ≤ Fintype.card V - r := by omega
  refine ⟨hr2, ?_⟩
  rcases lt_trichotomy (Fintype.card V) (2 * r) with hlt | heq | hgt
  · have hlt' : 2 * (Fintype.card V - r) < Fintype.card V := by omega
    have hant' : (johnsonGraph V (Fintype.card V - r)).IsAntipodal :=
      (johnsonGraphComplIso hle).isAntipodal_iff.mp hant
    exact (not_isAntipodal_johnsonGraph_of_two_mul_lt hcomp2 hlt' hant').elim
  · exact heq
  · exact (not_isAntipodal_johnsonGraph_of_two_mul_lt hr2 hgt hant).elim

end Antipodality

/-! ### 5. Concrete `[Nontrivial]` Witnesses -/

section Witnesses

/-- Positive `[Nontrivial]` witness: `johnsonGraph (Fin 4) 2` has diameter `2`. -/
theorem diam_johnsonGraph_fin_four_two : (johnsonGraph (Fin 4) 2).diam = 2 := by
  rw [diam_johnsonGraph (by decide)]; decide

/-- Positive `[Nontrivial]` witness: `johnsonGraph (Fin 4) 2` is distance-transitive. -/
theorem isDistanceTransitive_johnsonGraph_fin_four_two :
    (johnsonGraph (Fin 4) 2).IsDistanceTransitive :=
  isDistanceTransitive_johnsonGraph (by decide)

/-- Positive `[Nontrivial]` witness: `johnsonGraph (Fin 4) 2` is antipodal. -/
theorem isAntipodal_johnsonGraph_fin_four_two : (johnsonGraph (Fin 4) 2).IsAntipodal :=
  isAntipodal_johnsonGraph_of_card_eq_two_mul (by decide) (by decide)

/-- Positive `[Nontrivial]` witness: `johnsonGraph (Fin 6) 3` has diameter `3`. -/
theorem diam_johnsonGraph_fin_six_three : (johnsonGraph (Fin 6) 3).diam = 3 := by
  rw [diam_johnsonGraph (by decide)]; decide

/-- Positive `[Nontrivial]` witness: `johnsonGraph (Fin 6) 3` is antipodal. -/
theorem isAntipodal_johnsonGraph_fin_six_three : (johnsonGraph (Fin 6) 3).IsAntipodal :=
  isAntipodal_johnsonGraph_of_card_eq_two_mul (by decide) (by decide)

/-- Negative `[Nontrivial]` witness: `johnsonGraph (Fin 3) 4` is not connected since
`4 > Fintype.card (Fin 3)`. -/
theorem not_connected_johnsonGraph_fin_three_four : ¬ (johnsonGraph (Fin 3) 4).Connected := by
  rw [connected_johnsonGraph_iff]; decide

/-- Negative `[Nontrivial]` witness: `johnsonGraph (Fin 5) 2` is not antipodal since
`2 * 2 < Fintype.card (Fin 5)`. -/
theorem not_isAntipodal_johnsonGraph_fin_five_two : ¬ (johnsonGraph (Fin 5) 2).IsAntipodal :=
  not_isAntipodal_johnsonGraph_of_two_mul_lt (by decide) (by decide)

end Witnesses

end SimpleGraph
