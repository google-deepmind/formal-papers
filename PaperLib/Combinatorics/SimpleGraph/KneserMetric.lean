module

public import PaperLib.Combinatorics.SimpleGraph.Kneser
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.Diam

import Mathlib.Tactic.Ring

/-!
# Shortest-Path Metric and Diameter of Kneser Graphs

This module establishes the exact shortest-path distance and diameter formulas of Valencia-Pabon
and Vera (2005) for Kneser graphs `SimpleGraph.kneserGraph V r` on `{s : Finset V // s.card = r}`
whenever `1 ≤ r` and `2 * r < Fintype.card V`:

1. **Two-step intersection drift and parity walk bounds**: along any even-length walk of length
   `2 * m`, intersection cardinalities with any fixed vertex drift by at most
   `m * (Fintype.card V - 2 * r)`, yielding sharp lower bounds for both even and odd walk lengths.
2. **Explicit geodesic walk constructions and connectedness**: inductive constructions of walks of
   exact length `2 * m` whenever `r - (s.1 ∩ t.1).card ≤ m * (Fintype.card V - 2 * r)` and of
   exact length `2 * m + 1` whenever `(s.1 ∩ t.1).card ≤ m * (Fintype.card V - 2 * r)`, proving
   connectedness of `kneserGraph V r` for `1 ≤ r` and `2 * r < Fintype.card V`.
3. **Closed-form shortest-path metric and diameter**: exact combinatorial and real-ceiling formulas
   for `edist`, `dist`, `ediam`, and `diam` of `kneserGraph V r`, together with concrete finite
   benchmarks on `Fin 5` and `Fin 7`.

## Main declarations

- `SimpleGraph.kneserDistFormula`, `SimpleGraph.kneserDistFormula_def`,
  `SimpleGraph.kneserDistFormula_eq_natCeil`
- `SimpleGraph.kneserDiamFormula`, `SimpleGraph.kneserDiamFormula_def`,
  `SimpleGraph.kneserDiamFormula_eq_natCeil`
- `SimpleGraph.even_walk_kneserGraph_bound`, `SimpleGraph.odd_walk_kneserGraph_bound`,
  `SimpleGraph.exists_even_walk_kneserGraph`, `SimpleGraph.exists_odd_walk_kneserGraph`,
  `SimpleGraph.connected_kneserGraph`
- `SimpleGraph.edist_kneserGraph`, `SimpleGraph.dist_kneserGraph`,
  `SimpleGraph.dist_kneserGraph_eq_natCeil`,
  `SimpleGraph.ediam_kneserGraph`, `SimpleGraph.diam_kneserGraph`,
  `SimpleGraph.diam_kneserGraph_eq_natCeil`
- `SimpleGraph.diam_kneserGraph_fin_five_two`, `SimpleGraph.diam_kneserGraph_fin_seven_three`

## References

* Finn A. Steinke, Luis M. B. Varona, *Efficient spectral bounds on the chromatic number of
  Hamming, Johnson, and Kneser graph powers*, arXiv:2601.01962 (2026) (source licensed under CC
  BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### 1. Arithmetic Ceiling Formulas for Kneser Distance and Diameter -/

private lemma ceil_div_eq_natCeil (a b : ℕ) (hb : 0 < b) :
    (a + b - 1) / b = ⌈(a : ℝ) / (b : ℝ)⌉₊ := by
  have hbR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  refine le_antisymm ?_ ?_
  · by_contra! hlt
    have hle1 : (⌈(a : ℝ) / (b : ℝ)⌉₊ + 1) * b ≤ a + b - 1 := by
      have h1 : ⌈(a : ℝ) / (b : ℝ)⌉₊ + 1 ≤ (a + b - 1) / b := hlt
      exact (Nat.mul_le_mul_right b h1).trans (Nat.div_mul_le_self (a + b - 1) b)
    have hge : (a : ℝ) ≤ (⌈(a : ℝ) / (b : ℝ)⌉₊ : ℝ) * (b : ℝ) :=
      (div_le_iff₀ hbR).mp (Nat.le_ceil _)
    have hge_nat : a ≤ ⌈(a : ℝ) / (b : ℝ)⌉₊ * b := by exact_mod_cast hge
    rw [Nat.add_mul, Nat.one_mul] at hle1
    omega
  · rw [Nat.ceil_le, div_le_iff₀ hbR]
    have hmul : a ≤ ((a + b - 1) / b) * b := by
      have hdiv := Nat.div_add_mod (a + b - 1) b
      have hmod := Nat.mod_lt (a + b - 1) hb
      rw [Nat.mul_comm]
      omega
    exact_mod_cast hmul

private lemma le_ceil_div_mul (a b : ℕ) (hb : 0 < b) :
    a ≤ ((a + b - 1) / b) * b := by
  have hdiv := Nat.div_add_mod (a + b - 1) b
  have hmod := Nat.mod_lt (a + b - 1) hb
  rw [Nat.mul_comm]
  omega

private lemma ceil_div_le_of_le_mul {a b m : ℕ} (hb : 0 < b) (h : a ≤ m * b) :
    (a + b - 1) / b ≤ m := by
  rw [Nat.div_le_iff_le_mul_add_pred hb, Nat.mul_comm b m]
  omega

/-- Combinatorial shortest-path distance expression
$\min\{2\lceil(r - x)/(n - 2r)\rceil, 2\lceil x/(n - 2r)\rceil + 1\}$ for vertices of the Kneser
graph $K(n, r)$ whose underlying $r$-subsets intersect in $x$ elements. -/
def kneserDistFormula (n r x : ℕ) : ℕ :=
  let s := n - 2 * r
  min (2 * ((r - x + s - 1) / s)) (2 * ((x + s - 1) / s) + 1)

/-- Definitional unfolding of `SimpleGraph.kneserDistFormula`. -/
theorem kneserDistFormula_def (n r x : ℕ) :
    kneserDistFormula n r x =
      min (2 * ((r - x + (n - 2 * r) - 1) / (n - 2 * r)))
        (2 * ((x + (n - 2 * r) - 1) / (n - 2 * r)) + 1) := by
  rfl

/-- Real-ceiling representation of `SimpleGraph.kneserDistFormula` when `2 * r < n` and `x ≤ r`. -/
theorem kneserDistFormula_eq_natCeil {n r x : ℕ} (hn : 2 * r < n) (hx : x ≤ r) :
    kneserDistFormula n r x =
      min (2 * ⌈((r - x : ℝ) / (n - 2 * r : ℝ))⌉₊)
        (2 * ⌈((x : ℝ) / (n - 2 * r : ℝ))⌉₊ + 1) := by
  have hs : 0 < n - 2 * r := by omega
  have hsub1 : ((r - x : ℕ) : ℝ) = (r : ℝ) - (x : ℝ) := Nat.cast_sub hx
  have hsub2 : ((n - 2 * r : ℕ) : ℝ) = (n : ℝ) - 2 * (r : ℝ) := by
    rw [Nat.cast_sub hn.le, Nat.cast_mul, Nat.cast_two]
  rw [kneserDistFormula_def, ceil_div_eq_natCeil (r - x) (n - 2 * r) hs,
    ceil_div_eq_natCeil x (n - 2 * r) hs, hsub1, hsub2]

/-- Combinatorial diameter expression $\lceil(r - 1)/(n - 2r)\rceil + 1$ for the Kneser graph
$K(n, r)$ when $n > 2r \ge 2$. -/
def kneserDiamFormula (n r : ℕ) : ℕ :=
  (r - 1 + (n - 2 * r) - 1) / (n - 2 * r) + 1

/-- Definitional unfolding of `SimpleGraph.kneserDiamFormula`. -/
theorem kneserDiamFormula_def (n r : ℕ) :
    kneserDiamFormula n r = (r - 1 + (n - 2 * r) - 1) / (n - 2 * r) + 1 := by
  rfl

/-- Real-ceiling representation of `SimpleGraph.kneserDiamFormula` when `1 ≤ r` and `2 * r < n`. -/
theorem kneserDiamFormula_eq_natCeil {n r : ℕ} (hr : 1 ≤ r) (hn : 2 * r < n) :
    kneserDiamFormula n r = ⌈((r - 1 : ℝ) / (n - 2 * r : ℝ))⌉₊ + 1 := by
  have hs : 0 < n - 2 * r := by omega
  have hsub1 : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by simp [Nat.cast_sub hr]
  have hsub2 : ((n - 2 * r : ℕ) : ℝ) = (n : ℝ) - 2 * (r : ℝ) := by
    rw [Nat.cast_sub hn.le, Nat.cast_mul, Nat.cast_two]
  rw [kneserDiamFormula_def, ceil_div_eq_natCeil (r - 1) (n - 2 * r) hs, hsub1, hsub2]

/-! ### 2. Two-Step Intersection Drift, Walk Lower Bounds, and Geodesic Constructions -/

section WalkBoundsAndGeodesics

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma two_step_inter_drift {r : ℕ} (hn : 2 * r ≤ Fintype.card V)
    {u v w : {s : Finset V // s.card = r}}
    (huv : (kneserGraph V r).Adj u v) (hvw : (kneserGraph V r).Adj v w)
    (a : {s : Finset V // s.card = r}) :
    (w.val ∩ a.val).card ≤ (u.val ∩ a.val).card + (Fintype.card V - 2 * r) ∧
      (u.val ∩ a.val).card ≤ (w.val ∩ a.val).card + (Fintype.card V - 2 * r) := by
  have hdisj_uv : Disjoint (u.val ∩ a.val) (v.val ∩ a.val) :=
    huv.2.mono Finset.inter_subset_left Finset.inter_subset_left
  have hdisj_vw : Disjoint (v.val ∩ a.val) (w.val ∩ a.val) :=
    hvw.2.mono Finset.inter_subset_left Finset.inter_subset_left
  have hsum_uv : (u.val ∩ a.val).card + (v.val ∩ a.val).card ≤ r := by
    rw [← Finset.card_union_of_disjoint hdisj_uv]
    exact (Finset.card_le_card
      (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right)).trans_eq a.property
  have hsum_vw : (v.val ∩ a.val).card + (w.val ∩ a.val).card ≤ r := by
    rw [← Finset.card_union_of_disjoint hdisj_vw]
    exact (Finset.card_le_card
      (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right)).trans_eq a.property
  have hlow_uv : 3 * r ≤ Fintype.card V + (u.val ∩ a.val).card + (v.val ∩ a.val).card := by
    have hu_card : (u.val ∪ v.val).card = 2 * r := by
      rw [Finset.card_union_of_disjoint huv.2, u.property, v.property, two_mul]
    have hie := Finset.card_union_add_card_inter (u.val ∪ v.val) a.val
    have hinter_eq : (u.val ∪ v.val) ∩ a.val = (u.val ∩ a.val) ∪ (v.val ∩ a.val) :=
      Finset.union_inter_distrib_right u.val v.val a.val
    rw [hu_card, a.property, hinter_eq, Finset.card_union_of_disjoint hdisj_uv] at hie
    have huniv : ((u.val ∪ v.val) ∪ a.val).card ≤ Fintype.card V := Finset.card_le_univ _
    omega
  have hlow_vw : 3 * r ≤ Fintype.card V + (v.val ∩ a.val).card + (w.val ∩ a.val).card := by
    have hv_card : (v.val ∪ w.val).card = 2 * r := by
      rw [Finset.card_union_of_disjoint hvw.2, v.property, w.property, two_mul]
    have hie := Finset.card_union_add_card_inter (v.val ∪ w.val) a.val
    have hinter_eq : (v.val ∪ w.val) ∩ a.val = (v.val ∩ a.val) ∪ (w.val ∩ a.val) :=
      Finset.union_inter_distrib_right v.val w.val a.val
    rw [hv_card, a.property, hinter_eq, Finset.card_union_of_disjoint hdisj_vw] at hie
    have huniv : ((v.val ∪ w.val) ∪ a.val).card ≤ Fintype.card V := Finset.card_le_univ _
    omega
  omega

private lemma even_walk_inter_drift {r : ℕ} (hn : 2 * r ≤ Fintype.card V) :
    ∀ (m : ℕ) {s t : {s : Finset V // s.card = r}} (p : (kneserGraph V r).Walk s t),
      p.length = 2 * m → ∀ (a : {s : Finset V // s.card = r}),
        (t.val ∩ a.val).card ≤ (s.val ∩ a.val).card + m * (Fintype.card V - 2 * r) ∧
          (s.val ∩ a.val).card ≤ (t.val ∩ a.val).card + m * (Fintype.card V - 2 * r)
  | 0, _, _, p, hp, _ => by
    cases p with
    | nil => simp
    | cons _ _ => simp at hp
  | m + 1, _, _, p, hp, a => by
    cases p with
    | nil => simp at hp
    | cons h1 q1 =>
      cases q1 with
      | nil => simp at hp; omega
      | cons h2 q2 =>
        simp only [Walk.length_cons] at hp
        have hq2 : q2.length = 2 * m := by omega
        have hdr := two_step_inter_drift hn h1 h2 a
        have hih := even_walk_inter_drift hn m q2 hq2 a
        rw [Nat.add_mul, Nat.one_mul]
        omega

/-- Every walk of even length `2 * m` in `kneserGraph V r` (`2 * r ≤ Fintype.card V`) from `s` to
`t` satisfies `r - (s.1 ∩ t.1).card ≤ m * (Fintype.card V - 2 * r)`. -/
theorem even_walk_kneserGraph_bound {r : ℕ} (hn : 2 * r ≤ Fintype.card V)
    {s t : {s : Finset V // s.card = r}} {m : ℕ}
    (p : (kneserGraph V r).Walk s t) (hp : p.length = 2 * m) :
    r - (s.val ∩ t.val).card ≤ m * (Fintype.card V - 2 * r) := by
  have h := (even_walk_inter_drift hn m p hp s).2
  rw [Finset.inter_self, s.property, Finset.inter_comm] at h
  omega

/-- Every walk of odd length `2 * m + 1` in `kneserGraph V r` (`2 * r ≤ Fintype.card V`) from `s`
to `t` satisfies `(s.1 ∩ t.1).card ≤ m * (Fintype.card V - 2 * r)`. -/
theorem odd_walk_kneserGraph_bound {r : ℕ} (hn : 2 * r ≤ Fintype.card V)
    {s t : {s : Finset V // s.card = r}} {m : ℕ}
    (p : (kneserGraph V r).Walk s t) (hp : p.length = 2 * m + 1) :
    (s.val ∩ t.val).card ≤ m * (Fintype.card V - 2 * r) := by
  cases p with
  | nil => simp at hp
  | cons h1 q =>
    simp only [Walk.length_cons] at hp
    have hq : q.length = 2 * m := by omega
    have h := (even_walk_inter_drift hn m q hq s).1
    have h0 : (_ ∩ s.val).card = 0 :=
      Finset.card_eq_zero.mpr (Finset.disjoint_iff_inter_eq_empty.mp h1.2.symm)
    rw [h0, zero_add, Finset.inter_comm] at h
    exact h

private lemma exists_two_step_kneserGraph {r : ℕ} (hr : 1 ≤ r) (hn : 2 * r < Fintype.card V)
    (s t : {s : Finset V // s.card = r}) {d : ℕ}
    (hd_le : d ≤ r - (s.val ∩ t.val).card) (hd_gap : d ≤ Fintype.card V - 2 * r) :
    ∃ (s' : {s : Finset V // s.card = r}) (w : (kneserGraph V r).Walk s s'),
      w.length = 2 ∧ (s'.val ∩ t.val).card = (s.val ∩ t.val).card + d := by
  have hinter_le : (s.val ∩ t.val).card ≤ r :=
    (Finset.card_le_card Finset.inter_subset_left).trans_eq s.property
  have hts_card : (t.val \ s.val).card = r - (s.val ∩ t.val).card := by
    have h := Finset.card_sdiff_add_card_inter t.val s.val
    rw [t.property, Finset.inter_comm] at h
    omega
  have hst_card : (s.val \ t.val).card = r - (s.val ∩ t.val).card := by
    have h := Finset.card_sdiff_add_card_inter s.val t.val
    rw [s.property] at h
    omega
  obtain ⟨db, hdb_sub, hdb_card⟩ := (t.val \ s.val).exists_subset_card_eq (n := d)
    (by rw [hts_card]; exact hd_le)
  obtain ⟨da, hda_sub, hda_card⟩ := (s.val \ t.val).exists_subset_card_eq
    (n := r - (s.val ∩ t.val).card - d) (by rw [hst_card]; omega)
  have hdisj_int_db : Disjoint (s.val ∩ t.val) db :=
    Finset.disjoint_left.mpr fun x hx hxb ↦ (Finset.mem_sdiff.mp (hdb_sub hxb)).2
      (Finset.mem_inter.mp hx).1
  have hdisj_int_da : Disjoint (s.val ∩ t.val) da :=
    Finset.disjoint_left.mpr fun x hx hxa ↦ (Finset.mem_sdiff.mp (hda_sub hxa)).2
      (Finset.mem_inter.mp hx).2
  have hdisj_db_da : Disjoint db da :=
    Finset.disjoint_left.mpr fun x hxb hxa ↦ (Finset.mem_sdiff.mp (hdb_sub hxb)).2
      (Finset.mem_sdiff.mp (hda_sub hxa)).1
  let s'_set : Finset V := ((s.val ∩ t.val) ∪ db) ∪ da
  have hs'_card : s'_set.card = r := by
    dsimp only [s'_set]
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj_int_da, hdisj_db_da⟩),
      Finset.card_union_of_disjoint hdisj_int_db, hdb_card, hda_card]
    omega
  have hs'_inter : s'_set ∩ t.val = (s.val ∩ t.val) ∪ db := by
    ext x
    simp only [s'_set, Finset.mem_inter, Finset.mem_union]
    refine ⟨?_, ?_⟩
    · rintro ⟨(hx_st | hx_db) | hx_da, hx_t⟩
      · exact Or.inl hx_st
      · exact Or.inr hx_db
      · exact absurd hx_t (Finset.mem_sdiff.mp (hda_sub hx_da)).2
    · rintro (hx_st | hx_db)
      · exact ⟨Or.inl (Or.inl hx_st), hx_st.2⟩
      · exact ⟨Or.inl (Or.inr hx_db), (Finset.mem_sdiff.mp (hdb_sub hx_db)).1⟩
  have hunion_eq : s.val ∪ s'_set = s.val ∪ db := by
    ext x
    simp only [s'_set, Finset.mem_union, Finset.mem_inter]
    refine ⟨?_, ?_⟩
    · rintro (hx_s | (⟨hx_s, _⟩ | hx_db) | hx_da)
      · exact Or.inl hx_s
      · exact Or.inl hx_s
      · exact Or.inr hx_db
      · exact Or.inl (Finset.mem_sdiff.mp (hda_sub hx_da)).1
    · rintro (hx_s | hx_db)
      · exact Or.inl hx_s
      · exact Or.inr (Or.inl (Or.inr hx_db))
  have hdisj_s_db : Disjoint s.val db :=
    Finset.disjoint_left.mpr fun x hx_s hx_db ↦ (Finset.mem_sdiff.mp (hdb_sub hx_db)).2 hx_s
  have hcompl_card : r ≤ (Finset.univ \ (s.val ∪ s'_set)).card := by
    rw [hunion_eq, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Finset.card_union_of_disjoint hdisj_s_db, s.property, hdb_card]
    omega
  obtain ⟨u_set, hu_sub, hu_card⟩ :=
    (Finset.univ \ (s.val ∪ s'_set)).exists_subset_card_eq hcompl_card
  let u : {s : Finset V // s.card = r} := ⟨u_set, hu_card⟩
  let s' : {s : Finset V // s.card = r} := ⟨s'_set, hs'_card⟩
  have hadj1 : (kneserGraph V r).Adj s u := by
    rw [kneserGraph_adj_iff_disjoint hr]
    exact Finset.disjoint_left.mpr fun x hx_s hx_u ↦
      (Finset.mem_sdiff.mp (hu_sub hx_u)).2 (Finset.mem_union_left _ hx_s)
  have hadj2 : (kneserGraph V r).Adj u s' := by
    rw [kneserGraph_adj_iff_disjoint hr]
    exact Finset.disjoint_left.mpr fun x hx_u hx_s' ↦
      (Finset.mem_sdiff.mp (hu_sub hx_u)).2 (Finset.mem_union_right _ hx_s')
  refine ⟨s', Walk.cons hadj1 (Walk.cons hadj2 Walk.nil), rfl, ?_⟩
  change (s'_set ∩ t.val).card = (s.val ∩ t.val).card + d
  rw [hs'_inter, Finset.card_union_of_disjoint hdisj_int_db, hdb_card]

/-- Whenever `1 ≤ r`, `2 * r < Fintype.card V`, and
`r - (s.1 ∩ t.1).card ≤ m * (Fintype.card V - 2 * r)`, there exists a walk of exact length `2 * m`
from `s` to `t` in `kneserGraph V r`. -/
theorem exists_even_walk_kneserGraph {r : ℕ} (hr : 1 ≤ r) (hn : 2 * r < Fintype.card V) :
    ∀ (m : ℕ) (s t : {s : Finset V // s.card = r}),
      r - (s.val ∩ t.val).card ≤ m * (Fintype.card V - 2 * r) →
        ∃ w : (kneserGraph V r).Walk s t, w.length = 2 * m
  | 0, s, t, hm => by
    simp only [Nat.zero_mul, nonpos_iff_eq_zero, Nat.sub_eq_zero_iff_le] at hm
    have hsub : s.val ∩ t.val ⊆ s.val := Finset.inter_subset_left
    have heq_s : s.val ∩ t.val = s.val :=
        Finset.eq_of_subset_of_card_le hsub (by rw [s.property]; exact hm)
    have hsub_t : s.val ⊆ t.val := heq_s ▸ Finset.inter_subset_right
    have heq_st : s = t :=
        Subtype.ext (Finset.eq_of_subset_of_card_le hsub_t (by rw [s.property, t.property]))
    subst heq_st
    exact ⟨Walk.nil, rfl⟩
  | m + 1, s, t, hm => by
    obtain ⟨s', w1, hw1_len, hs'_inter⟩ := exists_two_step_kneserGraph hr hn s t
      (min_le_left (r - (s.val ∩ t.val).card) (Fintype.card V - 2 * r))
      (min_le_right (r - (s.val ∩ t.val).card) (Fintype.card V - 2 * r))
    have hm' : r - (s'.val ∩ t.val).card ≤ m * (Fintype.card V - 2 * r) := by
      rw [hs'_inter]
      rw [Nat.add_mul, Nat.one_mul] at hm
      omega
    obtain ⟨w2, hw2_len⟩ := exists_even_walk_kneserGraph hr hn m s' t hm'
    refine ⟨w1.append w2, ?_⟩
    rw [Walk.length_append, hw1_len, hw2_len]
    omega

/-- Whenever `1 ≤ r`, `2 * r < Fintype.card V`, and
`(s.1 ∩ t.1).card ≤ m * (Fintype.card V - 2 * r)`, there exists a walk of exact length `2 * m + 1`
from `s` to `t` in `kneserGraph V r`. -/
theorem exists_odd_walk_kneserGraph {r : ℕ} (hr : 1 ≤ r) (hn : 2 * r < Fintype.card V)
    (m : ℕ) (s t : {s : Finset V // s.card = r})
    (hm : (s.val ∩ t.val).card ≤ m * (Fintype.card V - 2 * r)) :
    ∃ w : (kneserGraph V r).Walk s t, w.length = 2 * m + 1 := by
  have hinter_le : (s.val ∩ t.val).card ≤ r :=
    (Finset.card_le_card Finset.inter_subset_left).trans_eq s.property
  have hts_card : (t.val \ s.val).card = r - (s.val ∩ t.val).card := by
    have h := Finset.card_sdiff_add_card_inter t.val s.val
    rw [t.property, Finset.inter_comm] at h
    omega
  have hcompl_card : (s.val ∩ t.val).card ≤ (Finset.univ \ (s.val ∪ t.val)).card := by
    have hie := Finset.card_union_add_card_inter s.val t.val
    rw [s.property, t.property] at hie
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
    omega
  obtain ⟨rext, hrext_sub, hrext_card⟩ :=
    (Finset.univ \ (s.val ∪ t.val)).exists_subset_card_eq (n := (s.val ∩ t.val).card) hcompl_card
  have hdisj_ts_rext : Disjoint (t.val \ s.val) rext :=
    Finset.disjoint_left.mpr fun x hxt hxr ↦
      (Finset.mem_sdiff.mp (hrext_sub hxr)).2 (Finset.mem_union_right _ (Finset.mem_sdiff.mp hxt).1)
  let u_set : Finset V := (t.val \ s.val) ∪ rext
  have hu_card : u_set.card = r := by
    dsimp only [u_set]
    rw [Finset.card_union_of_disjoint hdisj_ts_rext, hts_card, hrext_card]
    omega
  have hu_inter : u_set ∩ t.val = t.val \ s.val := by
    ext x
    simp only [u_set, Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
    refine ⟨?_, fun hx ↦ ⟨Or.inl hx, hx.1⟩⟩
    rintro ⟨hx | hxr, hxt⟩
    · exact hx
    · exact absurd (Finset.mem_union_right s.val hxt) (Finset.mem_sdiff.mp (hrext_sub hxr)).2
  let u : {s : Finset V // s.card = r} := ⟨u_set, hu_card⟩
  have hadj : (kneserGraph V r).Adj s u := by
    rw [kneserGraph_adj_iff_disjoint hr]
    refine Finset.disjoint_left.mpr fun x hxs hxu ↦ ?_
    rcases Finset.mem_union.mp hxu with hxt | hxr
    · exact (Finset.mem_sdiff.mp hxt).2 hxs
    · exact (Finset.mem_sdiff.mp (hrext_sub hxr)).2 (Finset.mem_union_left _ hxs)
  have hm_u : r - (u.val ∩ t.val).card ≤ m * (Fintype.card V - 2 * r) := by
    change r - (u_set ∩ t.val).card ≤ _
    rw [hu_inter, hts_card]
    omega
  obtain ⟨w, hw⟩ := exists_even_walk_kneserGraph hr hn m u t hm_u
  refine ⟨Walk.cons hadj w, ?_⟩
  rw [Walk.length_cons, hw]

end WalkBoundsAndGeodesics

/-! ### 3. Connectedness, Shortest-Path Metric, and Diameter of Kneser Graphs -/

section MetricAndDiameter

variable {V : Type*} [Fintype V]

/-- For `1 ≤ r` and `2 * r < Fintype.card V`, `kneserGraph V r` is connected. -/
theorem connected_kneserGraph {r : ℕ} (hr : 1 ≤ r) (hn : 2 * r < Fintype.card V) :
    (kneserGraph V r).Connected := by
  classical
  obtain ⟨s₀, -, hs₀⟩ := (Finset.univ : Finset V).exists_subset_card_eq (n := r)
    (by simp; omega)
  have : Nonempty {s : Finset V // s.card = r} := ⟨⟨s₀, hs₀⟩⟩
  refine ⟨fun s t ↦ ?_⟩
  have hm : r - (s.val ∩ t.val).card ≤ r * (Fintype.card V - 2 * r) := by
    have hgap : 1 ≤ Fintype.card V - 2 * r := by omega
    calc r - (s.val ∩ t.val).card ≤ r := Nat.sub_le _ _
      _ = r * 1 := (Nat.mul_one r).symm
      _ ≤ r * (Fintype.card V - 2 * r) := Nat.mul_le_mul_left r hgap
  obtain ⟨w, _⟩ := exists_even_walk_kneserGraph hr hn r s t hm
  exact w.reachable

/-- **Valencia-Pabon and Vera Kneser Distance Formula (`edist`)**: for `1 ≤ r` and
`2 * r < Fintype.card V`, the extended shortest-path distance in `kneserGraph V r` equals
`kneserDistFormula (Fintype.card V) r (s.1 ∩ t.1).card`. -/
theorem edist_kneserGraph [DecidableEq V] {r : ℕ} (hr : 1 ≤ r) (hn : 2 * r < Fintype.card V)
    (s t : {s : Finset V // s.card = r}) :
    (kneserGraph V r).edist s t =
        (kneserDistFormula (Fintype.card V) r (s.val ∩ t.val).card : ℕ∞) := by
  have hs_pos : 0 < Fintype.card V - 2 * r := by omega
  refine le_antisymm ?_ (le_iInf fun w ↦ Nat.cast_le.mpr ?_)
  · rw [kneserDistFormula_def]
    rcases le_total
      (2 * ((r - (s.val ∩ t.val).card + (Fintype.card V - 2 * r) - 1) / (Fintype.card V - 2 * r)))
      (2 * (((s.val ∩ t.val).card + (Fintype.card V - 2 * r) - 1) / (Fintype.card V - 2 * r)) + 1)
      with hle | hle
    · rw [min_eq_left hle]
      obtain ⟨we, hwe⟩ := exists_even_walk_kneserGraph hr hn
        ((r - (s.val ∩ t.val).card + (Fintype.card V - 2 * r) - 1) / (Fintype.card V - 2 * r)) s t
        (le_ceil_div_mul _ _ hs_pos)
      exact (edist_le we).trans_eq (by exact_mod_cast hwe)
    · rw [min_eq_right hle]
      obtain ⟨wo, hwo⟩ := exists_odd_walk_kneserGraph hr hn
        (((s.val ∩ t.val).card + (Fintype.card V - 2 * r) - 1) / (Fintype.card V - 2 * r)) s t
        (le_ceil_div_mul _ _ hs_pos)
      exact (edist_le wo).trans_eq (by exact_mod_cast hwo)
  · rcases Nat.even_or_odd' w.length with ⟨m, hm | hm⟩
    · have hb := ceil_div_le_of_le_mul hs_pos (even_walk_kneserGraph_bound hn.le w hm)
      rw [kneserDistFormula_def]
      exact (min_le_left _ _).trans (by omega)
    · have hb := ceil_div_le_of_le_mul hs_pos (odd_walk_kneserGraph_bound hn.le w hm)
      rw [kneserDistFormula_def]
      exact (min_le_right _ _).trans (by omega)

/-- **Valencia-Pabon and Vera Kneser Distance Formula (`dist`)**: for `1 ≤ r` and
`2 * r < Fintype.card V`, the shortest-path distance in `kneserGraph V r` equals
`kneserDistFormula (Fintype.card V) r (s.1 ∩ t.1).card`. -/
theorem dist_kneserGraph [DecidableEq V] {r : ℕ} (hr : 1 ≤ r) (hn : 2 * r < Fintype.card V)
    (s t : {s : Finset V // s.card = r}) :
    (kneserGraph V r).dist s t = kneserDistFormula (Fintype.card V) r (s.val ∩ t.val).card := by
  rw [dist, edist_kneserGraph hr hn, ENat.toNat_natCast]

/-- Real-ceiling formulation of `SimpleGraph.dist_kneserGraph`:
$d_{K(V, r)}(s, t) = \min\{2\lceil(r - |s \cap t|)/(|V| - 2r)\rceil,
2\lceil|s \cap t|/(|V| - 2r)\rceil + 1\}$. -/
theorem dist_kneserGraph_eq_natCeil [DecidableEq V] {r : ℕ} (hr : 1 ≤ r)
    (hn : 2 * r < Fintype.card V) (s t : {s : Finset V // s.card = r}) :
    (kneserGraph V r).dist s t =
      min (2 * ⌈((r - (s.val ∩ t.val).card : ℝ) / (Fintype.card V - 2 * r : ℝ))⌉₊)
        (2 * ⌈(((s.val ∩ t.val).card : ℝ) / (Fintype.card V - 2 * r : ℝ))⌉₊ + 1) := by
  have hx : (s.val ∩ t.val).card ≤ r :=
    (Finset.card_le_card Finset.inter_subset_left).trans_eq s.property
  rw [dist_kneserGraph hr hn, kneserDistFormula_eq_natCeil hn hx]

private lemma kneserDistFormula_le_kneserDiamFormula {n r x : ℕ} (hr : 1 ≤ r) (hn : 2 * r < n)
    (hx : x ≤ r) :
    kneserDistFormula n r x ≤ kneserDiamFormula n r := by
  let s := n - 2 * r
  have hs : 0 < s := by dsimp [s]; omega
  by_cases hxr : x = r
  · subst hxr
    have h0 : (x - x + s - 1) / s = 0 := by
      simp only [Nat.sub_self, zero_add]
      exact Nat.div_eq_of_lt (Nat.sub_lt hs Nat.one_pos)
    rw [kneserDistFormula_def]
    change min (2 * ((x - x + s - 1) / s)) _ ≤ _
    rw [h0, Nat.mul_zero]
    exact Nat.zero_le _
  · have hlt : x < r := Nat.lt_of_le_of_ne hx hxr
    let q := (r - 1 + s - 1) / s
    have hrm1 : r - 1 ≤ q * s := le_ceil_div_mul (r - 1) s hs
    change min (2 * ((r - x + s - 1) / s)) (2 * ((x + s - 1) / s) + 1) ≤ q + 1
    rcases Nat.even_or_odd' q with ⟨m, hq | hq⟩
    · by_cases hcase : x ≤ m * s
      · have hb : (x + s - 1) / s ≤ m := ceil_div_le_of_le_mul hs hcase
        exact (min_le_right _ _).trans (by omega)
      · have hqs : q * s = m * s + m * s := by rw [hq, two_mul, Nat.add_mul]
        have hrx : r - x ≤ m * s := by omega
        have hb : (r - x + s - 1) / s ≤ m := ceil_div_le_of_le_mul hs hrx
        exact (min_le_left _ _).trans (by omega)
    · by_cases hcase : r - x ≤ (m + 1) * s
      · have hb : (r - x + s - 1) / s ≤ m + 1 := ceil_div_le_of_le_mul hs hcase
        exact (min_le_left _ _).trans (by omega)
      · have hqs : q * s = m * s + (m + 1) * s := by rw [hq]; ring
        have hx_le : x ≤ m * s := by omega
        have hb : (x + s - 1) / s ≤ m := ceil_div_le_of_le_mul hs hx_le
        exact (min_le_right _ _).trans (by omega)

private lemma exists_subset_pair_inter_eq [DecidableEq V] {r x : ℕ} (hx : x ≤ r)
    (hcard : 2 * r - x ≤ Fintype.card V) :
    ∃ s t : {s : Finset V // s.card = r}, (s.val ∩ t.val).card = x := by
  obtain ⟨A, -, hA⟩ := (Finset.univ : Finset V).exists_subset_card_eq (n := 2 * r - x)
    (by simpa using hcard)
  obtain ⟨s₀, hs₀_sub, hs₀_card⟩ := A.exists_subset_card_eq (n := r) (by rw [hA]; omega)
  obtain ⟨c₀, hc₀_sub, hc₀_card⟩ := s₀.exists_subset_card_eq (n := x) (by rw [hs₀_card]; exact hx)
  let b₀ : Finset V := A \ s₀
  have hdisj : Disjoint c₀ b₀ :=
    Finset.disjoint_left.mpr fun z hzc hzb ↦ (Finset.mem_sdiff.mp hzb).2 (hc₀_sub hzc)
  have hb₀_card : b₀.card = r - x := by
    dsimp only [b₀]
    rw [Finset.card_sdiff_of_subset hs₀_sub, hA, hs₀_card]
    omega
  let t₀ : Finset V := c₀ ∪ b₀
  have ht₀_card : t₀.card = r := by
    dsimp only [t₀]
    rw [Finset.card_union_of_disjoint hdisj, hc₀_card, hb₀_card]
    omega
  have hinter : s₀ ∩ t₀ = c₀ := by
    ext z
    simp only [t₀, b₀, Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
    exact ⟨by rintro ⟨hzs, hzc | ⟨_, hnz⟩⟩; exacts [hzc, absurd hzs hnz],
      fun hzc ↦ ⟨hc₀_sub hzc, Or.inl hzc⟩⟩
  exact ⟨⟨s₀, hs₀_card⟩, ⟨t₀, ht₀_card⟩, by change (s₀ ∩ t₀).card = x; rw [hinter, hc₀_card]⟩

/-- **Valencia-Pabon and Vera Kneser Extended Diameter Theorem**: for `1 ≤ r` and
`2 * r < Fintype.card V`, `(kneserGraph V r).ediam = kneserDiamFormula (Fintype.card V) r`. -/
theorem ediam_kneserGraph {r : ℕ} (hr : 1 ≤ r) (hn : 2 * r < Fintype.card V) :
    (kneserGraph V r).ediam = (kneserDiamFormula (Fintype.card V) r : ℕ∞) := by
  classical
  refine le_antisymm (ediam_le_of_edist_le fun s t ↦ ?_) ?_
  · rw [edist_kneserGraph hr hn, Nat.cast_le]
    have hx : (s.val ∩ t.val).card ≤ r :=
      (Finset.card_le_card Finset.inter_subset_left).trans_eq s.property
    exact kneserDistFormula_le_kneserDiamFormula hr hn hx
  · let n := Fintype.card V
    let s := n - 2 * r
    have hs : 0 < s := by dsimp [s, n]; omega
    by_cases hr1 : r = 1
    · subst hr1
      obtain ⟨u, t, hut⟩ := exists_subset_pair_inter_eq (V := V) (r := 1) (x := 0) (Nat.zero_le 1)
        (by omega)
      have hdiam1 : kneserDiamFormula n 1 = 1 := by
        rw [kneserDiamFormula_def]
        change (0 + s - 1) / s + 1 = 1
        simp [Nat.div_eq_of_lt (Nat.sub_lt hs Nat.one_pos)]
      have hdist1 : kneserDistFormula n 1 0 = 1 := by
        rw [kneserDistFormula_def]
        change min (2 * ((1 + s - 1) / s)) (2 * ((0 + s - 1) / s) + 1) = 1
        have h1 : (1 + s - 1) / s = 1 := by
          have : 1 + s - 1 = s := by omega
          rw [this, Nat.div_self hs]
        have h0 : (0 + s - 1) / s = 0 := by
          simp only [zero_add]
          exact Nat.div_eq_of_lt (Nat.sub_lt hs Nat.one_pos)
        rw [h1, h0]
        decide
      have hed : (kneserGraph V 1).edist u t = (kneserDiamFormula n 1 : ℕ∞) := by
        rw [edist_kneserGraph le_rfl hn, hut, hdist1, hdiam1]
      exact hed ▸ edist_le_ediam
    · have hr2 : 2 ≤ r := by omega
      let q := (r - 1 + s - 1) / s
      have hq_pos : 1 ≤ q := Nat.div_pos (by omega) hs
      have hrm1_gt : (q - 1) * s < r - 1 := by
        by_contra! hle
        have hqb : q ≤ q - 1 := ceil_div_le_of_le_mul hs hle
        omega
      let m := (q - 1) / 2
      let x₀ := m * s + 1
      have h2m_le : 2 * m ≤ q - 1 := Nat.mul_div_le (q - 1) 2
      have hx₀_lt_r : x₀ < r := by
        have hms : m * s ≤ (q - 1) * s := Nat.mul_le_mul_right s (by omega)
        dsimp only [x₀]
        omega
      obtain ⟨u, t, hut⟩ := exists_subset_pair_inter_eq (V := V) hx₀_lt_r.le (by omega)
      have hge : kneserDiamFormula n r ≤ kneserDistFormula n r x₀ := by
        change q + 1 ≤ min (2 * ((r - x₀ + s - 1) / s)) (2 * ((x₀ + s - 1) / s) + 1)
        have hx_div : m + 1 ≤ (x₀ + s - 1) / s := by
          have : x₀ + s - 1 = (m + 1) * s := by
            dsimp only [x₀]
            rw [Nat.succ_mul]
            omega
          rw [this, Nat.mul_div_cancel _ hs]
        rcases Nat.even_or_odd' (q - 1) with ⟨k, hk | hk⟩
        · have hm_eq : m = k := by dsimp [m]; omega
          have hqs : (q - 1) * s = k * s + k * s := by rw [hk, two_mul, Nat.add_mul]
          have hrx_gt : k * s < r - x₀ := by
            dsimp only [x₀]
            rw [hm_eq]
            omega
          have hrx_div : k + 1 ≤ (r - x₀ + s - 1) / s := by
            rw [Nat.le_div_iff_mul_le hs, Nat.succ_mul]
            omega
          exact le_min (by omega) (by omega)
        · have hm_eq : m = k := by dsimp [m]; omega
          have hqs : (q - 1) * s = k * s + (k + 1) * s := by rw [hk]; ring
          have hrx_gt : (k + 1) * s < r - x₀ := by
            dsimp only [x₀]
            rw [hm_eq]
            omega
          have hrx_div : k + 2 ≤ (r - x₀ + s - 1) / s := by
            rw [Nat.le_div_iff_mul_le hs]
            have : (k + 2) * s = (k + 1) * s + s := Nat.succ_mul (k + 1) s
            omega
          exact le_min (by omega) (by omega)
      have hed : (kneserDiamFormula n r : ℕ∞) ≤ (kneserGraph V r).edist u t := by
        rw [edist_kneserGraph hr hn, hut]
        exact_mod_cast hge
      exact hed.trans edist_le_ediam

/-- **Valencia-Pabon and Vera Kneser Diameter Theorem**: for `1 ≤ r` and `2 * r < Fintype.card V`,
`(kneserGraph V r).diam = kneserDiamFormula (Fintype.card V) r`. -/
theorem diam_kneserGraph {r : ℕ} (hr : 1 ≤ r) (hn : 2 * r < Fintype.card V) :
    (kneserGraph V r).diam = kneserDiamFormula (Fintype.card V) r := by
  rw [diam, ediam_kneserGraph hr hn, ENat.toNat_natCast]

/-- Real-ceiling formulation of `SimpleGraph.diam_kneserGraph`:
$\mathrm{diam}(K(V, r)) = \lceil(r - 1)/(|V| - 2r)\rceil + 1$. -/
theorem diam_kneserGraph_eq_natCeil {r : ℕ} (hr : 1 ≤ r) (hn : 2 * r < Fintype.card V) :
    (kneserGraph V r).diam = ⌈((r - 1 : ℝ) / (Fintype.card V - 2 * r : ℝ))⌉₊ + 1 := by
  rw [diam_kneserGraph hr hn, kneserDiamFormula_eq_natCeil hr hn]

/-- The Petersen graph `kneserGraph (Fin 5) 2` has diameter `2`. -/
theorem diam_kneserGraph_fin_five_two : (kneserGraph (Fin 5) 2).diam = 2 := by
  rw [diam_kneserGraph (by decide) (by decide)]
  decide

/-- The Kneser graph `kneserGraph (Fin 7) 3` has diameter `3`. -/
theorem diam_kneserGraph_fin_seven_three : (kneserGraph (Fin 7) 3).diam = 3 := by
  rw [diam_kneserGraph (by decide) (by decide)]
  decide

end MetricAndDiameter

end SimpleGraph

end
