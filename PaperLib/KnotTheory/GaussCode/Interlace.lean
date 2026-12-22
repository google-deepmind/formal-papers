module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import TauCeti.Combinatorics.ChordDiagram
public import TauCeti.KnotTheory.GaussCode.Kink
public import TauCeti.KnotTheory.GaussCode.Unbased

/-!
# Chord Interlacing, Even and Alternating Gauss Codes, and Dowker–Thistlethwaite Theory

This module develops the chord-interlacing circle graph, combinatorial degree–parity theory,
alternating traversal laws, and Dowker–Thistlethwaite enumeration for abstract Gauss codes across
`BasedOrientedGaussCode`, `OrientedGaussCode`, and `BasedUnorientedGaussCode`.

## Main declarations

* `TauCeti.BasedOrientedGaussCode.Interlaces`, `interlaces_irrefl`, `interlaceGraph`,
  `relabelInterlaceIso`, `interlaces_iff_card_filter_Ioo_eq_one`,
  `interlaceGraph_eq_bot_iff_isNoncrossingMatching`, `TauCeti.OrientedGaussCode.interlaceGraph`,
  `TauCeti.BasedUnorientedGaussCode.interlaceGraph`.
* `TauCeti.BasedOrientedGaussCode.IsEven`, `odd_val_add_partner_iff_even_degree`,
  `isEven_iff_forall_even_degree`, `IsAlternating`, `over_eq_of_isAlternating`,
  `IsAlternating.isEven`, `TauCeti.OrientedGaussCode.IsEven`,
  `TauCeti.OrientedGaussCode.IsAlternating`,
  `TauCeti.BasedUnorientedGaussCode.IsEven`, `TauCeti.BasedUnorientedGaussCode.IsAlternating`.
* `TauCeti.BasedOrientedGaussCode.IsEven.dowkerPerm`, `IsEven.evenVisitPerm`, `evenOver`,
  `ofDowkerData`, `evenGaussCodeEquiv`, `natCard_isEven`, `exists_two_crossing_separation`.
-/

public section

namespace TauCeti

private lemma degree_of_graph_eq {n : ℕ} {G₁ G₂ : SimpleGraph (Fin n)} [DecidableRel G₁.Adj]
    [DecidableRel G₂.Adj] (h : G₁ = G₂) (c : Fin n) : G₁.degree c = G₂.degree c := by
  subst h; congr!

namespace BasedOrientedGaussCode

variable {n : ℕ}

/-- Two crossings `c, d : Fin n` interlace in a based oriented Gauss code `D` if there exist four
strictly increasing visit indices `i₁ < j₁ < i₂ < j₂` in `Fin (2 * n)` whose crossing labels
alternate `(c, d, c, d)` or `(d, c, d, c)`. -/
def Interlaces (D : BasedOrientedGaussCode n) (c d : Fin n) : Prop :=
  ∃ i₁ j₁ i₂ j₂ : Fin (2 * n), i₁ < j₁ ∧ j₁ < i₂ ∧ i₂ < j₂ ∧
    ((D.visit i₁ = c ∧ D.visit i₂ = c ∧ D.visit j₁ = d ∧ D.visit j₂ = d) ∨
      (D.visit i₁ = d ∧ D.visit i₂ = d ∧ D.visit j₁ = c ∧ D.visit j₂ = c))

/-- Definitional characterization of `BasedOrientedGaussCode.Interlaces`. -/
theorem interlaces_def (D : BasedOrientedGaussCode n) (c d : Fin n) : D.Interlaces c d ↔
    ∃ i₁ j₁ i₂ j₂ : Fin (2 * n), i₁ < j₁ ∧ j₁ < i₂ ∧ i₂ < j₂ ∧
      ((D.visit i₁ = c ∧ D.visit i₂ = c ∧ D.visit j₁ = d ∧ D.visit j₂ = d) ∨
        (D.visit i₁ = d ∧ D.visit i₂ = d ∧ D.visit j₁ = c ∧ D.visit j₂ = c)) := by rfl

/-- Crossing interlacing on a based oriented Gauss code is decidable. -/
instance instDecidableRelInterlaces (D : BasedOrientedGaussCode n) : DecidableRel D.Interlaces :=
  fun c d ↦ decidable_of_iff _ (D.interlaces_def c d).symm

/-- Crossing interlacing is symmetric: if `c` interlaces `d`, then `d` interlaces `c`. -/
theorem Interlaces.symm {D : BasedOrientedGaussCode n} {c d : Fin n} (h : D.Interlaces c d) :
    D.Interlaces d c :=
  let ⟨i₁, j₁, i₂, j₂, h₁, h₂, h₃, hcd⟩ := h; ⟨i₁, j₁, i₂, j₂, h₁, h₂, h₃, hcd.symm⟩

/-- Symmetry of the crossing-interlacing relation on `Fin n`. -/
theorem interlaces_symm (D : BasedOrientedGaussCode n) {c d : Fin n} (h : D.Interlaces c d) :
    D.Interlaces d c := h.symm

/-- Symmetry typeclass instance for `BasedOrientedGaussCode.Interlaces`. -/
instance instSymmInterlaces (D : BasedOrientedGaussCode n) : Std.Symm D.Interlaces :=
  ⟨fun _ _ h ↦ h.symm⟩

/-- Commutativity of crossing interlacing on `Fin n`. -/
theorem interlaces_comm {D : BasedOrientedGaussCode n} {c d : Fin n} :
    D.Interlaces c d ↔ D.Interlaces d c := ⟨Interlaces.symm, Interlaces.symm⟩

private lemma not_same_visit_three {D : BasedOrientedGaussCode n} {i₁ j₁ i₂ : Fin (2 * n)}
    {c : Fin n} (h₁ : i₁ < j₁) (h₂ : j₁ < i₂) (hc₁ : D.visit i₁ = c) (hc₂ : D.visit i₂ = c)
    (hc₃ : D.visit j₁ = c) : False := by
  have hj := ((D.visit_eq_iff i₁ j₁).mp (hc₁.trans hc₃.symm)).resolve_left h₁.ne'
  have hi := ((D.visit_eq_iff i₁ i₂).mp (hc₁.trans hc₂.symm)).resolve_left (h₁.trans h₂).ne'
  exact h₂.ne (hj.trans hi.symm)

/-- Irreflexivity of crossing interlacing: no crossing interlaces itself. -/
@[simp, grind .] theorem interlaces_irrefl (D : BasedOrientedGaussCode n) (c : Fin n) :
    ¬ D.Interlaces c c := by
  rintro ⟨i₁, j₁, i₂, _, h₁, h₂, -, ⟨hc₁, hc₂, hc₃, -⟩ | ⟨hc₁, hc₂, hc₃, -⟩⟩ <;>
    exact not_same_visit_three h₁ h₂ hc₁ hc₂ hc₃

/-- Irreflexivity typeclass instance for `BasedOrientedGaussCode.Interlaces`. -/
instance instIrreflInterlaces (D : BasedOrientedGaussCode n) : Std.Irrefl D.Interlaces :=
  ⟨D.interlaces_irrefl⟩

/-- The chord interlacing graph (or circle graph) of a based oriented Gauss code `D`, with vertex
set `Fin n` and an edge between `c` and `d` precisely when `D.Interlaces c d`. -/
def interlaceGraph (D : BasedOrientedGaussCode n) : SimpleGraph (Fin n) where
  Adj := D.Interlaces; symm := D.instSymmInterlaces; loopless := D.instIrreflInterlaces

/-- Definitional characterization of `BasedOrientedGaussCode.interlaceGraph`. -/
theorem interlaceGraph_def (D : BasedOrientedGaussCode n) : D.interlaceGraph =
    { Adj := D.Interlaces, symm := D.instSymmInterlaces, loopless := D.instIrreflInterlaces } := by
  rfl

/-- Two crossings are adjacent in `D.interlaceGraph` iff they interlace in `D`. -/
@[simp, grind =] theorem interlaceGraph_adj (D : BasedOrientedGaussCode n) (c d : Fin n) :
    D.interlaceGraph.Adj c d ↔ D.Interlaces c d := by rfl

/-- Adjacency in `BasedOrientedGaussCode.interlaceGraph` is decidable. -/
instance instDecidableRelInterlaceGraphAdj (D : BasedOrientedGaussCode n) :
    DecidableRel D.interlaceGraph.Adj :=
  fun c d ↦ decidable_of_iff (D.Interlaces c d) (D.interlaceGraph_adj c d).symm

private lemma min_partner_lt_max_partner (D : BasedOrientedGaussCode n) (i : Fin (2 * n)) :
    min i (D.partner.val i) < max i (D.partner.val i) := by
  rcases lt_or_gt_of_ne (D.partner.apply_ne i).symm with h | h
  · simpa [min_eq_left h.le, max_eq_right h.le] using h
  · simpa [min_eq_right h.le, max_eq_left h.le] using h

private lemma visit_eq_visit_iff_eq_min_or_max (D : BasedOrientedGaussCode n) (i x : Fin (2 * n)) :
    D.visit x = D.visit i ↔ x = min i (D.partner.val i) ∨ x = max i (D.partner.val i) := by
  rw [eq_comm, D.visit_eq_iff]; rcases le_total i (D.partner.val i) with h | h
  · simp [min_eq_left h, max_eq_right h]
  · simp [min_eq_right h, max_eq_left h, or_comm]

private lemma visit_min_partner (D : BasedOrientedGaussCode n) (i : Fin (2 * n)) :
    D.visit (min i (D.partner.val i)) = D.visit i :=
  (D.visit_eq_visit_iff_eq_min_or_max i _).mpr (Or.inl rfl)

private lemma visit_max_partner (D : BasedOrientedGaussCode n) (i : Fin (2 * n)) :
    D.visit (max i (D.partner.val i)) = D.visit i :=
  (D.visit_eq_visit_iff_eq_min_or_max i _).mpr (Or.inr rfl)

private lemma eq_min_and_eq_max_of_lt {D : BasedOrientedGaussCode n} {i x₁ x₂ : Fin (2 * n)}
    (hlt : x₁ < x₂) (hx₁ : D.visit x₁ = D.visit i) (hx₂ : D.visit x₂ = D.visit i) :
    x₁ = min i (D.partner.val i) ∧ x₂ = max i (D.partner.val i) := by
  have hab := D.min_partner_lt_max_partner i
  rcases (D.visit_eq_visit_iff_eq_min_or_max i x₁).mp hx₁ with h₁ | h₁ <;>
    rcases (D.visit_eq_visit_iff_eq_min_or_max i x₂).mp hx₂ with h₂ | h₂
  exacts [absurd (h₁.trans h₂.symm) hlt.ne, ⟨h₁, h₂⟩,
    absurd (h₂ ▸ h₁ ▸ hlt) (lt_asymm hab), absurd (h₁.trans h₂.symm) hlt.ne]

private lemma interlaces_visit_visit_iff (D : BasedOrientedGaussCode n) (i j : Fin (2 * n)) :
    D.Interlaces (D.visit i) (D.visit j) ↔
      (min i (D.partner.val i) < min j (D.partner.val j) ∧
        min j (D.partner.val j) < max i (D.partner.val i) ∧
        max i (D.partner.val i) < max j (D.partner.val j)) ∨
      (min j (D.partner.val j) < min i (D.partner.val i) ∧
        min i (D.partner.val i) < max j (D.partner.val j) ∧
        max j (D.partner.val j) < max i (D.partner.val i)) := by
  refine ⟨?_, fun h ↦ h.elim
    (fun ⟨h₁, h₂, h₃⟩ ↦ ⟨_, _, _, _, h₁, h₂, h₃, Or.inl ⟨D.visit_min_partner i,
      D.visit_max_partner i, D.visit_min_partner j, D.visit_max_partner j⟩⟩)
    (fun ⟨h₁, h₂, h₃⟩ ↦ ⟨_, _, _, _, h₁, h₂, h₃, Or.inr ⟨D.visit_min_partner j,
      D.visit_max_partner j, D.visit_min_partner i, D.visit_max_partner i⟩⟩)⟩
  rintro ⟨i₁, j₁, i₂, j₂, h₁, h₂, h₃, ⟨hc₁, hc₂, hd₁, hd₂⟩ | ⟨hd₁, hd₂, hc₁, hc₂⟩⟩
  · obtain ⟨rfl, rfl⟩ := D.eq_min_and_eq_max_of_lt (h₁.trans h₂) hc₁ hc₂
    obtain ⟨rfl, rfl⟩ := D.eq_min_and_eq_max_of_lt (h₂.trans h₃) hd₁ hd₂; exact Or.inl ⟨h₁, h₂, h₃⟩
  · obtain ⟨rfl, rfl⟩ := D.eq_min_and_eq_max_of_lt (h₁.trans h₂) hd₁ hd₂
    obtain ⟨rfl, rfl⟩ := D.eq_min_and_eq_max_of_lt (h₂.trans h₃) hc₁ hc₂; exact Or.inr ⟨h₁, h₂, h₃⟩

private lemma filter_Ioo_visit_eq_pair_filter (D : BasedOrientedGaussCode n) (i j : Fin (2 * n)) :
    ({x : Fin (2 * n) | min i (D.partner.val i) < x ∧
      x < max i (D.partner.val i) ∧ D.visit x = D.visit j} : Finset (Fin (2 * n))) =
      ({min j (D.partner.val j), max j (D.partner.val j)} : Finset (Fin (2 * n))).filter
        (fun x ↦ min i (D.partner.val i) < x ∧ x < max i (D.partner.val i)) := by
  ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton, D.visit_eq_visit_iff_eq_min_or_max j x]; tauto

/-- No visit of crossing `D.visit i` lies strictly between its two partnered endpoints. -/
theorem card_filter_Ioo_visit_self (D : BasedOrientedGaussCode n) (i : Fin (2 * n)) :
    ({x : Fin (2 * n) | min i (D.partner.val i) < x ∧
      x < max i (D.partner.val i) ∧ D.visit x = D.visit i} : Finset (Fin (2 * n))).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro x hx
  simp only [Finset.mem_filter, Finset.mem_univ, true_and,
    D.visit_eq_visit_iff_eq_min_or_max i x] at hx
  rcases hx with ⟨h₁, h₂, rfl | rfl⟩; exacts [lt_irrefl _ h₁, lt_irrefl _ h₂]

private lemma card_pair_filter {α : Type*} [DecidableEq α] {u v : α} (huv : u ≠ v)
    (p : α → Prop) [DecidablePred p] :
    (({u, v} : Finset α).filter p).card = (if p u then 1 else 0) + (if p v then 1 else 0) := by
  rw [Finset.filter_insert, Finset.filter_singleton]; split_ifs with hu hv hv
  · rw [Finset.card_insert_of_notMem (by simp [huv]), Finset.card_singleton]
  all_goals simp

private lemma alt_orders_iff_card_one {a b u v : ℕ} (hab : a < b) (huv : u < v)
    (hua : u ≠ a) (hub : u ≠ b) (hva : v ≠ a) (hvb : v ≠ b) :
    ((a < u ∧ u < b ∧ b < v) ∨ (u < a ∧ a < v ∧ v < b)) ↔
      ((if a < u ∧ u < b then 1 else 0) + (if a < v ∧ v < b then 1 else 0) = 1) := by
  by_cases h1 : a < u <;> by_cases h2 : u < b <;> by_cases h3 : a < v <;> by_cases h4 : v < b <;>
    simp [h1, h2, h3, h4] <;> omega

/-- **Interval Cardinality Criterion**: for any visit `i : Fin (2 * n)` and crossing `d : Fin n`,
`D.visit i` and `d` interlace iff exactly one visit of `d` lies strictly between `min i
(D.partner.val i)` and `max i (D.partner.val i)`. -/
theorem interlaces_iff_card_filter_Ioo_eq_one (D : BasedOrientedGaussCode n) (i : Fin (2 * n))
    (d : Fin n) : D.Interlaces (D.visit i) d ↔
      ({x : Fin (2 * n) | min i (D.partner.val i) < x ∧
        x < max i (D.partner.val i) ∧ D.visit x = d} : Finset (Fin (2 * n))).card = 1 := by
  obtain ⟨j, rfl⟩ := D.visit_surjective d
  by_cases hij : D.visit i = D.visit j
  · rw [← hij, card_filter_Ioo_visit_self]; simp
  · rw [D.filter_Ioo_visit_eq_pair_filter i j, D.interlaces_visit_visit_iff i j,
      card_pair_filter (D.min_partner_lt_max_partner j).ne]
    have hne (x y : Fin (2 * n)) (hx : D.visit x = D.visit j) (hy : D.visit y = D.visit i) :
        x.val ≠ y.val := fun h ↦ hij (hy ▸ hx ▸ congrArg D.visit (Fin.ext h).symm)
    simpa only [Fin.lt_def] using alt_orders_iff_card_one
      (Fin.lt_def.mp (D.min_partner_lt_max_partner i))
      (Fin.lt_def.mp (D.min_partner_lt_max_partner j))
      (hne _ _ (D.visit_min_partner j) (D.visit_min_partner i))
      (hne _ _ (D.visit_min_partner j) (D.visit_max_partner i))
      (hne _ _ (D.visit_max_partner j) (D.visit_min_partner i))
      (hne _ _ (D.visit_max_partner j) (D.visit_max_partner i))

/-- When `D.visit i` and `d` do not interlace, the number of visits of `d` strictly between `min i
(D.partner.val i)` and `max i (D.partner.val i)` is `0` or `2`. -/
theorem card_filter_Ioo_eq_zero_or_two_of_not_interlaces {D : BasedOrientedGaussCode n}
    {i : Fin (2 * n)} {d : Fin n} (h : ¬ D.Interlaces (D.visit i) d) :
    ({x : Fin (2 * n) | min i (D.partner.val i) < x ∧
      x < max i (D.partner.val i) ∧ D.visit x = d} : Finset (Fin (2 * n))).card = 0 ∨
    ({x : Fin (2 * n) | min i (D.partner.val i) < x ∧
      x < max i (D.partner.val i) ∧ D.visit x = d} : Finset (Fin (2 * n))).card = 2 := by
  rw [D.interlaces_iff_card_filter_Ioo_eq_one i d] at h; obtain ⟨j, rfl⟩ := D.visit_surjective d
  rw [D.filter_Ioo_visit_eq_pair_filter i j,
    card_pair_filter (D.min_partner_lt_max_partner j).ne] at h ⊢; split_ifs at h ⊢ <;> omega

/-- The open-interval visit count of `d` between `min i (D.partner.val i)` and `max i
(D.partner.val i)` is even iff `D.visit i` and `d` do not interlace. -/
theorem even_card_filter_Ioo_iff_not_interlaces (D : BasedOrientedGaussCode n) (i : Fin (2 * n))
    (d : Fin n) : Even ({x : Fin (2 * n) | min i (D.partner.val i) < x ∧
      x < max i (D.partner.val i) ∧ D.visit x = d} : Finset (Fin (2 * n))).card ↔
      ¬ D.Interlaces (D.visit i) d := by
  by_cases h : D.Interlaces (D.visit i) d
  · rw [(D.interlaces_iff_card_filter_Ioo_eq_one i d).mp h]; simp [h]
  · rcases D.card_filter_Ioo_eq_zero_or_two_of_not_interlaces h with hc | hc <;>
      rw [hc] <;> simp [h]

private lemma crossing_pair_of_alt_visits {D : BasedOrientedGaussCode n}
    {i₁ j₁ i₂ j₂ : Fin (2 * n)} (h₁ : i₁ < j₁) (h₂ : j₁ < i₂) (h₃ : i₂ < j₂)
    (hi : D.visit i₁ = D.visit i₂) (hj : D.visit j₁ = D.visit j₂) :
    ∃ a b : Fin (2 * n), a < b ∧ b < D.partner.val a ∧ D.partner.val a < D.partner.val b := by
  have hi' := ((D.visit_eq_iff i₁ i₂).mp hi).resolve_left (h₁.trans h₂).ne'
  have hj' := ((D.visit_eq_iff j₁ j₂).mp hj).resolve_left (h₂.trans h₃).ne'
  exact ⟨i₁, j₁, h₁, hi' ▸ h₂, hi' ▸ hj' ▸ h₃⟩

/-- The chord interlacing graph `D.interlaceGraph` has no edges iff `D.partner.val` is a noncrossing
matching on `Fin (2 * n)`. -/
theorem interlaceGraph_eq_bot_iff_isNoncrossingMatching (D : BasedOrientedGaussCode n) :
    D.interlaceGraph = ⊥ ↔ D.partner.val.IsNoncrossingMatching := by
  rw [SimpleGraph.eq_bot_iff_forall_not_adj, ← not_iff_not]; push Not
  rw [Equiv.Perm.not_isNoncrossingMatching_iff]
  refine ⟨?_, fun ⟨a, b, hab, hba, hlt⟩ ↦ ⟨D.visit a, D.visit b, a, b, D.partner.val a,
    D.partner.val b, hab, hba, hlt, Or.inl ⟨rfl, D.visit_partner a, rfl, D.visit_partner b⟩⟩⟩
  rintro ⟨_, _, i₁, j₁, i₂, j₂, h₁, h₂, h₃, ⟨hc₁, hc₂, hd₁, hd₂⟩ | ⟨hd₁, hd₂, hc₁, hc₂⟩⟩
  · exact crossing_pair_of_alt_visits h₁ h₂ h₃ (hc₁.trans hc₂.symm) (hd₁.trans hd₂.symm)
  · exact crossing_pair_of_alt_visits h₁ h₂ h₃ (hd₁.trans hd₂.symm) (hc₁.trans hc₂.symm)

/-- Mirroring preserves the crossing-interlacing relation. -/
@[simp, grind =] theorem interlaces_mirror_iff (D : BasedOrientedGaussCode n) (c d : Fin n) :
    D.mirror.Interlaces c d ↔ D.Interlaces c d := by simp only [interlaces_def, visit_mirror]

/-- Mirroring a based oriented Gauss code leaves its chord interlacing graph unchanged. -/
@[simp, grind =] theorem interlaceGraph_mirror (D : BasedOrientedGaussCode n) :
    D.mirror.interlaceGraph = D.interlaceGraph := by ext c d; exact D.interlaces_mirror_iff c d

private lemma interlaces_of_reverse {D : BasedOrientedGaussCode n} {c d : Fin n}
    (h : D.reverse.Interlaces c d) : D.Interlaces c d := by
  rcases h with ⟨i₁, j₁, i₂, j₂, h₁, h₂, h₃, hvis⟩; simp only [visit_reverse] at hvis
  exact ⟨j₂.rev, i₂.rev, j₁.rev, i₁.rev, Fin.rev_lt_rev.mpr h₃, Fin.rev_lt_rev.mpr h₂,
    Fin.rev_lt_rev.mpr h₁, hvis.elim (fun ⟨a, b, c, d⟩ ↦ Or.inr ⟨d, c, b, a⟩)
      (fun ⟨a, b, c, d⟩ ↦ Or.inl ⟨d, c, b, a⟩)⟩

/-- Orientation reversal preserves the crossing-interlacing relation. -/
@[simp, grind =] theorem interlaces_reverse_iff (D : BasedOrientedGaussCode n) (c d : Fin n) :
    D.reverse.Interlaces c d ↔ D.Interlaces c d :=
  ⟨interlaces_of_reverse, fun h ↦ interlaces_of_reverse (D.reverse_reverse.symm ▸ h)⟩

/-- Reversing the orientation of a based oriented Gauss code leaves its chord interlacing graph
unchanged. -/
@[simp, grind =] theorem interlaceGraph_reverse (D : BasedOrientedGaussCode n) :
    D.reverse.interlaceGraph = D.interlaceGraph := by ext c d; exact D.interlaces_reverse_iff c d

private lemma interlaces_of_rotateBasepoint {D : BasedOrientedGaussCode n} {c d : Fin n}
    (h : (rotateBasepoint n D).Interlaces c d) : D.Interlaces c d := by
  rcases h with ⟨i₁, j₁, i₂, j₂, h₁, h₂, h₃, hvis⟩; simp only [visit_rotateBasepoint] at hvis
  have hj₂ := j₂.isLt; rw [Fin.lt_def] at h₁ h₂ h₃
  have hi₁ := Fin.coe_finRotate_of_add_one_lt (i := i₁) (by omega)
  have hj₁ := Fin.coe_finRotate_of_add_one_lt (i := j₁) (by omega)
  have hi₂ := Fin.coe_finRotate_of_add_one_lt (i := i₂) (by omega)
  by_cases hwrap : j₂.val + 1 = 2 * n
  · have hj₂_rot : (finRotate (2 * n) j₂ : ℕ) = 0 := by rw [Fin.coe_finRotate_eq_ite]; simp [hwrap]
    exact ⟨finRotate (2 * n) j₂, finRotate (2 * n) i₁, finRotate (2 * n) j₁, finRotate (2 * n) i₂,
      Fin.lt_def.mpr (by omega), Fin.lt_def.mpr (by omega), Fin.lt_def.mpr (by omega),
      hvis.elim (fun ⟨a, b, c, d⟩ ↦ Or.inr ⟨d, c, a, b⟩) (fun ⟨a, b, c, d⟩ ↦ Or.inl ⟨d, c, a, b⟩)⟩
  · have hj₂_rot := Fin.coe_finRotate_of_add_one_lt (i := j₂) (by omega)
    exact ⟨finRotate (2 * n) i₁, finRotate (2 * n) j₁, finRotate (2 * n) i₂, finRotate (2 * n) j₂,
      Fin.lt_def.mpr (by omega), Fin.lt_def.mpr (by omega), Fin.lt_def.mpr (by omega), hvis⟩

/-- Moving the basepoint forward by one visit preserves the crossing-interlacing relation. -/
@[simp, grind =] theorem interlaces_rotateBasepoint_iff (D : BasedOrientedGaussCode n)
    (c d : Fin n) : (rotateBasepoint n D).Interlaces c d ↔ D.Interlaces c d := by
  refine ⟨interlaces_of_rotateBasepoint, fun h ↦ ?_⟩
  have hrev : (rotateBasepoint n (rotateBasepoint n D).reverse).reverse = D := by
    rw [reverse_rotateBasepoint, reverse_reverse, Equiv.symm_apply_apply]
  rw [← hrev, interlaces_reverse_iff] at h
  exact (interlaces_reverse_iff _ c d).mp (interlaces_of_rotateBasepoint h)

/-- Moving the basepoint forward by one visit leaves the chord interlacing graph unchanged. -/
@[simp, grind =] theorem interlaceGraph_rotateBasepoint (D : BasedOrientedGaussCode n) :
    (rotateBasepoint n D).interlaceGraph = D.interlaceGraph := by
  ext c d; exact D.interlaces_rotateBasepoint_iff c d

/-- Crossing relabeling by `e` pulls back interlacing along `e.symm`. -/
@[simp, grind =] theorem interlaces_relabel_iff (D : BasedOrientedGaussCode n)
    (e : Equiv.Perm (Fin n)) (c d : Fin n) :
    (D.relabel e).Interlaces c d ↔ D.Interlaces (e.symm c) (e.symm d) := by
  simp only [interlaces_def, visit_relabel, ← e.eq_symm_apply]

/-- Crossing relabeling by a permutation `e : Equiv.Perm (Fin n)` induces a graph isomorphism
between `D.interlaceGraph` and `(D.relabel e).interlaceGraph`. -/
def relabelInterlaceIso (D : BasedOrientedGaussCode n) (e : Equiv.Perm (Fin n)) :
    D.interlaceGraph ≃g (D.relabel e).interlaceGraph where
  toEquiv := e; map_rel_iff' := by intro c d; simp

/-- Forward evaluation of `D.relabelInterlaceIso e` applies `e`. -/
@[simp, grind =] theorem relabelInterlaceIso_apply (D : BasedOrientedGaussCode n)
    (e : Equiv.Perm (Fin n)) (c : Fin n) : D.relabelInterlaceIso e c = e c := by rfl

/-- Inverse evaluation of `D.relabelInterlaceIso e` applies `e.symm`. -/
@[simp, grind =] theorem relabelInterlaceIso_symm_apply (D : BasedOrientedGaussCode n)
    (e : Equiv.Perm (Fin n)) (c : Fin n) : (D.relabelInterlaceIso e).symm c = e.symm c := by rfl

/-- Vertex degree in the interlacing graph transforms by `e.symm` under crossing relabeling. -/
@[simp] theorem degree_relabel (D : BasedOrientedGaussCode n) (e : Equiv.Perm (Fin n))
    (c : Fin n) : (D.relabel e).interlaceGraph.degree c = D.interlaceGraph.degree (e.symm c) := by
  have h := (D.relabelInterlaceIso e).degree_eq (e.symm c)
  rwa [relabelInterlaceIso_apply, e.apply_symm_apply] at h

/-- Inserting a kink at position `k` adjoins `Fin.last n` as a crossing that interlaces with no
crossing. -/
@[simp] theorem not_interlaces_insertKink_last (D : BasedOrientedGaussCode n)
    (k : Fin (2 * n + 1)) (o : Bool) (s : ℤˣ) (c : Fin (n + 1)) :
    ¬ (D.insertKink k o s).Interlaces c (Fin.last n) := by
  rw [interlaces_comm, ← visit_insertKink_inr D k o s 0, interlaces_iff_card_filter_Ioo_eq_one]
  have hp : (D.insertKink k o s).partner.val (kinkVisitEquiv n k (.inr 0)) =
      kinkVisitEquiv n k (.inr 1) := by simp
  have hv₀ : (kinkVisitEquiv n k (.inr 0)).val = k.val := by simp
  have hv₁ : (kinkVisitEquiv n k (.inr 1)).val = k.val + 1 := by simp
  have hle : kinkVisitEquiv n k (.inr 0) ≤ kinkVisitEquiv n k (.inr 1) := Fin.le_def.mpr (by omega)
  rw [hp, min_eq_left hle, max_eq_right hle]
  have hempty : ({x : Fin (2 * (n + 1)) | kinkVisitEquiv n k (.inr 0) < x ∧
      x < kinkVisitEquiv n k (.inr 1) ∧ (D.insertKink k o s).visit x = c} :
      Finset (Fin (2 * (n + 1)))) = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, hv₀, hv₁] at hx; omega
  rw [hempty]; simp

/-- The newly inserted kink crossing `Fin.last n` is an isolated vertex of degree `0` in the chord
interlacing graph. -/
@[simp, grind =] theorem degree_insertKink_last (D : BasedOrientedGaussCode n)
    (k : Fin (2 * n + 1)) (o : Bool) (s : ℤˣ) :
    (D.insertKink k o s).interlaceGraph.degree (Fin.last n) = 0 := by
  rw [SimpleGraph.degree_eq_zero]; intro c
  exact interlaces_comm.not.mpr (D.not_interlaces_insertKink_last k o s c)

private lemma strictMono_kinkVisitEquiv_inl (k : Fin (2 * n + 1)) :
    StrictMono (fun j : Fin (2 * n) ↦ kinkVisitEquiv n k (.inl j)) := by
  intro i j hij; rw [Fin.lt_def] at hij ⊢; simp only [kinkVisitEquiv_apply_inl_val]
  split_ifs <;> omega

private lemma exists_inl_of_visit_insertKink {D : BasedOrientedGaussCode n}
    {k : Fin (2 * n + 1)} {o : Bool} {s : ℤˣ} {x : Fin (2 * (n + 1))} {c : Fin n}
    (hx : (D.insertKink k o s).visit x = c.castSucc) :
    ∃ j : Fin (2 * n), kinkVisitEquiv n k (.inl j) = x ∧ D.visit j = c := by
  obtain ⟨j | t, rfl⟩ := (kinkVisitEquiv n k).surjective x
  · rw [visit_insertKink_inl, Fin.castSucc_inj] at hx; exact ⟨j, rfl, hx⟩
  · rw [visit_insertKink_inr] at hx; exact absurd hx (Fin.castSucc_ne_last c).symm

private lemma interlaces_of_insertKink_branch {D : BasedOrientedGaussCode n}
    {k : Fin (2 * n + 1)} {o : Bool} {s : ℤˣ} {i₁ j₁ i₂ j₂ : Fin (2 * (n + 1))} {u v : Fin n}
    (h₁ : i₁ < j₁) (h₂ : j₁ < i₂) (h₃ : i₂ < j₂) (hu₁ : (D.insertKink k o s).visit i₁ = u.castSucc)
    (hu₂ : (D.insertKink k o s).visit i₂ = u.castSucc)
    (hv₁ : (D.insertKink k o s).visit j₁ = v.castSucc)
    (hv₂ : (D.insertKink k o s).visit j₂ = v.castSucc) : D.Interlaces u v := by
  have hmono := strictMono_kinkVisitEquiv_inl k
  obtain ⟨i₁', rfl, hu₁'⟩ := exists_inl_of_visit_insertKink hu₁
  obtain ⟨i₂', rfl, hu₂'⟩ := exists_inl_of_visit_insertKink hu₂
  obtain ⟨j₁', rfl, hv₁'⟩ := exists_inl_of_visit_insertKink hv₁
  obtain ⟨j₂', rfl, hv₂'⟩ := exists_inl_of_visit_insertKink hv₂
  exact ⟨i₁', j₁', i₂', j₂', hmono.lt_iff_lt.mp h₁, hmono.lt_iff_lt.mp h₂,
    hmono.lt_iff_lt.mp h₃, Or.inl ⟨hu₁', hu₂', hv₁', hv₂'⟩⟩

/-- Kink insertion preserves interlacing among original crossings embedded via `Fin.castSucc`. -/
@[simp, grind =] theorem interlaces_insertKink_castSucc_iff (D : BasedOrientedGaussCode n)
    (k : Fin (2 * n + 1)) (o : Bool) (s : ℤˣ) (c d : Fin n) :
    (D.insertKink k o s).Interlaces c.castSucc d.castSucc ↔ D.Interlaces c d := by
  have hmono := strictMono_kinkVisitEquiv_inl k
  refine ⟨?_, fun ⟨i₁, j₁, i₂, j₂, h₁, h₂, h₃, hvis⟩ ↦ ⟨_, _, _, _, hmono h₁, hmono h₂, hmono h₃,
    by simpa only [visit_insertKink_inl, Fin.castSucc_inj] using hvis⟩⟩
  rintro ⟨i₁, j₁, i₂, j₂, h₁, h₂, h₃, ⟨hc₁, hc₂, hd₁, hd₂⟩ | ⟨hd₁, hd₂, hc₁, hc₂⟩⟩
  · exact interlaces_of_insertKink_branch h₁ h₂ h₃ hc₁ hc₂ hd₁ hd₂
  · exact (interlaces_of_insertKink_branch h₁ h₂ h₃ hd₁ hd₂ hc₁ hc₂).symm

/-- Kink insertion preserves the interlacing-graph degree of every original crossing
`c.castSucc`. -/
@[simp, grind =] theorem degree_insertKink_castSucc (D : BasedOrientedGaussCode n)
    (k : Fin (2 * n + 1)) (o : Bool) (s : ℤˣ) (c : Fin n) :
    (D.insertKink k o s).interlaceGraph.degree c.castSucc = D.interlaceGraph.degree c := by
  simp only [← SimpleGraph.card_neighborFinset_eq_degree]
  have hmap : (D.insertKink k o s).interlaceGraph.neighborFinset c.castSucc =
      (D.interlaceGraph.neighborFinset c).map Fin.castSuccEmb := by
    ext x; refine Fin.lastCases (by simp) (fun d ↦ by simp) x
  rw [hmap, Finset.card_map]

/-- A based oriented Gauss code `D` is even if every visit `i : Fin (2 * n)` and its partner
`D.partner.val i` have odd index sum `i.val + (D.partner.val i).val`. -/
def IsEven (D : BasedOrientedGaussCode n) : Prop :=
  ∀ i : Fin (2 * n), Odd (i.val + (D.partner.val i).val)

/-- Definitional characterization of `BasedOrientedGaussCode.IsEven`. -/
theorem isEven_def (D : BasedOrientedGaussCode n) :
    D.IsEven ↔ ∀ i : Fin (2 * n), Odd (i.val + (D.partner.val i).val) := by rfl

/-- A based oriented Gauss code is even iff partnered visits have opposite parities modulo `2`. -/
theorem isEven_iff_mod_two_ne (D : BasedOrientedGaussCode n) :
    D.IsEven ↔ ∀ i : Fin (2 * n), i.val % 2 ≠ (D.partner.val i).val % 2 := by
  rw [isEven_def]; exact forall_congr' fun i ↦ by rw [Nat.odd_iff]; omega

/-- Evenness of a based oriented Gauss code is decidable. -/
instance instDecidablePredIsEven : DecidablePred (@IsEven n) :=
  fun D ↦ decidable_of_iff _ D.isEven_def.symm

/-- **Local Degree–Parity Theorem**: for every visit `i : Fin (2 * n)` of a based oriented Gauss
code `D`, `i.val + (D.partner.val i).val` is odd iff `D.visit i` has even degree in
`D.interlaceGraph`. -/
theorem odd_val_add_partner_iff_even_degree (D : BasedOrientedGaussCode n) (i : Fin (2 * n)) :
    Odd (i.val + (D.partner.val i).val) ↔ Even (D.interlaceGraph.degree (D.visit i)) := by
  set a := min i (D.partner.val i); set b := max i (D.partner.val i)
  have hab : a.val < b.val := Fin.lt_def.mp (D.min_partner_lt_max_partner i)
  have hsum : i.val + (D.partner.val i).val = a.val + b.val := by
    rcases le_total i (D.partner.val i) with h | h <;>
      simp [a, b, h, Nat.add_comm]
  let fib (d : Fin n) := ({x : Fin (2 * n) | a < x ∧ x < b ∧ D.visit x = d} : Finset _).card
  have hIcard : (Finset.Ioo a b).card = b.val - a.val - 1 := Fin.card_Ioo a b
  have hdecomp : (Finset.Ioo a b).card = ∑ d : Fin n, fib d := by
    rw [Finset.card_eq_sum_card_fiberwise (f := D.visit) (t := .univ) (fun _ _ ↦ Finset.mem_univ _)]
    exact Finset.sum_congr rfl fun d _ ↦ congrArg Finset.card (by ext x; simp [and_assoc])
  have hmod_fib (d : Fin n) :
      fib d % 2 = if d ∈ D.interlaceGraph.neighborFinset (D.visit i) then 1 else 0 := by
    split_ifs with hmem
    · rw [show fib d = 1 from
        (D.interlaces_iff_card_filter_Ioo_eq_one i d).mp (by simpa using hmem)]
    · rcases D.card_filter_Ioo_eq_zero_or_two_of_not_interlaces (d := d)
          (by simpa using hmem) with hc | hc <;> exact congrArg (· % 2) hc
  have hmod : (Finset.Ioo a b).card % 2 = D.interlaceGraph.degree (D.visit i) % 2 := by
    rw [hdecomp, Finset.sum_nat_mod, Finset.sum_congr rfl fun d _ ↦ hmod_fib d,
      Finset.sum_boole, Nat.cast_id]
    simp only [Finset.filter_mem_eq_inter, Finset.univ_inter,
      SimpleGraph.card_neighborFinset_eq_degree]
  rw [hsum, Nat.odd_iff, Nat.even_iff]; omega

/-- **Global Degree–Parity Theorem**: `D` is even iff every vertex of `D.interlaceGraph` has even
degree. -/
theorem isEven_iff_forall_even_degree (D : BasedOrientedGaussCode n) :
    D.IsEven ↔ ∀ c : Fin n, Even (D.interlaceGraph.degree c) := by
  rw [isEven_def]
  refine ⟨fun h c ↦ ?_, fun h i ↦ (D.odd_val_add_partner_iff_even_degree i).mpr (h (D.visit i))⟩
  obtain ⟨i, rfl⟩ := D.visit_surjective c; exact (D.odd_val_add_partner_iff_even_degree i).mp (h i)

/-- The crossing-free based oriented Gauss code is even. -/
@[simp] theorem isEven_empty : (empty : BasedOrientedGaussCode 0).IsEven := fun i ↦ Fin.elim0 i

/-- Every based oriented Gauss code whose partner matching is noncrossing is even. -/
theorem isEven_of_isNoncrossingMatching {D : BasedOrientedGaussCode n}
    (h : D.partner.val.IsNoncrossingMatching) : D.IsEven := by
  rw [isEven_iff_forall_even_degree]
  intro c; rw [degree_of_graph_eq (D.interlaceGraph_eq_bot_iff_isNoncrossingMatching.mpr h) c]; simp

/-- Mirroring preserves evenness of a based oriented Gauss code. -/
@[simp, grind =] theorem isEven_mirror_iff (D : BasedOrientedGaussCode n) :
    D.mirror.IsEven ↔ D.IsEven := by
  simp only [isEven_iff_forall_even_degree, degree_of_graph_eq D.interlaceGraph_mirror]

/-- Orientation reversal preserves evenness of a based oriented Gauss code. -/
@[simp, grind =] theorem isEven_reverse_iff (D : BasedOrientedGaussCode n) :
    D.reverse.IsEven ↔ D.IsEven := by
  simp only [isEven_iff_forall_even_degree, degree_of_graph_eq D.interlaceGraph_reverse]

/-- Crossing relabeling preserves evenness of a based oriented Gauss code. -/
@[simp, grind =] theorem isEven_relabel_iff (D : BasedOrientedGaussCode n)
    (e : Equiv.Perm (Fin n)) : (D.relabel e).IsEven ↔ D.IsEven := by
  simp only [isEven_iff_forall_even_degree, degree_relabel]
  exact ⟨fun h c ↦ by have h' := h (e c); rwa [e.symm_apply_apply] at h', fun h c ↦ h (e.symm c)⟩

/-- Moving the basepoint forward preserves evenness of a based oriented Gauss code. -/
@[simp, grind =] theorem isEven_rotateBasepoint_iff (D : BasedOrientedGaussCode n) :
    (rotateBasepoint n D).IsEven ↔ D.IsEven := by
  simp only [isEven_iff_forall_even_degree, degree_of_graph_eq D.interlaceGraph_rotateBasepoint]

/-- Inserting a kink into a based oriented Gauss code preserves evenness in both directions. -/
@[simp, grind =] theorem isEven_insertKink_iff (D : BasedOrientedGaussCode n)
    (k : Fin (2 * n + 1)) (o : Bool) (s : ℤˣ) : (D.insertKink k o s).IsEven ↔ D.IsEven := by
  simp only [isEven_iff_forall_even_degree, Fin.forall_fin_succ', degree_insertKink_castSucc,
    degree_insertKink_last, Even.zero, and_true]

/-- A based oriented Gauss code `D` is alternating if consecutive visits along the cyclic traversal
have opposite over/under status: `D.over (finRotate (2 * n) i) = !D.over i`. -/
def IsAlternating (D : BasedOrientedGaussCode n) : Prop :=
  ∀ i : Fin (2 * n), D.over (finRotate (2 * n) i) = !D.over i

/-- Definitional characterization of `BasedOrientedGaussCode.IsAlternating`. -/
theorem isAlternating_def (D : BasedOrientedGaussCode n) :
    D.IsAlternating ↔ ∀ i : Fin (2 * n), D.over (finRotate (2 * n) i) = !D.over i := by rfl

/-- The alternating property of a based oriented Gauss code is decidable. -/
instance instDecidablePredIsAlternating : DecidablePred (@IsAlternating n) :=
  fun D ↦ decidable_of_iff _ D.isAlternating_def.symm

/-- The crossing-free based oriented Gauss code is alternating. -/
@[simp] theorem isAlternating_empty : (empty : BasedOrientedGaussCode 0).IsAlternating :=
  fun i ↦ Fin.elim0 i

/-- Explicit parity formula for `D.over` on an alternating Gauss code with `0 < n` crossings. -/
theorem over_eq_of_isAlternating {D : BasedOrientedGaussCode n} (hD : D.IsAlternating)
    (hn : 0 < n) (i : Fin (2 * n)) :
    D.over i = if Even i.val then D.over ⟨0, Nat.mul_pos zero_lt_two hn⟩
      else !D.over ⟨0, Nat.mul_pos zero_lt_two hn⟩ := by
  rcases i with ⟨m, hm⟩; induction m with
  | zero => simp
  | succ m ih =>
    have hm' : m < 2 * n := by omega
    have hrot : finRotate (2 * n) ⟨m, hm'⟩ = ⟨m + 1, hm⟩ :=
      Fin.ext (Fin.coe_finRotate_of_add_one_lt hm)
    have hstep := hD ⟨m, hm'⟩; rw [hrot, ih hm'] at hstep; rw [hstep]
    by_cases hem : Even m <;> simp [hem, Nat.even_add_one]

private lemma isAlternating_of_over_eq_ite_even {D : BasedOrientedGaussCode n} {b : Bool}
    (h : ∀ i : Fin (2 * n), D.over i = if Even i.val then b else !b) : D.IsAlternating := by
  intro i; rw [h (finRotate (2 * n) i), h i]
  by_cases hwrap : i.val + 1 = 2 * n
  · have hrot : (finRotate (2 * n) i).val = 0 := by rw [Fin.coe_finRotate_eq_ite]; simp [hwrap]
    have hnot_even : ¬ Even i.val := by rw [Nat.even_iff]; omega
    rw [hrot]; simp [hnot_even]
  · have hi := i.isLt; rw [Fin.coe_finRotate_of_add_one_lt (by omega)]
    by_cases hem : Even i.val <;> simp [hem, Nat.even_add_one]

/-- Mirroring preserves the alternating property of a based oriented Gauss code. -/
@[simp, grind =] theorem isAlternating_mirror_iff (D : BasedOrientedGaussCode n) :
    D.mirror.IsAlternating ↔ D.IsAlternating := by simp only [isAlternating_def, over_mirror]

private lemma isAlternating_of_reverse {D : BasedOrientedGaussCode n}
    (h : D.IsAlternating) : D.reverse.IsAlternating := fun i ↦ by
  simp only [over_reverse]; have hstep := h (finRotate (2 * n) i).rev
  have hrev : finRotate (2 * n) (finRotate (2 * n) i).rev = i.rev := by
    simpa only [Fin.rev_rev] using Fin.finRotate_rev_finRotate_rev i.rev
  rw [hrev] at hstep; simpa using (congrArg Bool.not hstep).symm

/-- Orientation reversal preserves the alternating property of a based oriented Gauss code. -/
@[simp, grind =] theorem isAlternating_reverse_iff (D : BasedOrientedGaussCode n) :
    D.reverse.IsAlternating ↔ D.IsAlternating :=
  ⟨fun h ↦ D.reverse_reverse ▸ isAlternating_of_reverse h, isAlternating_of_reverse⟩

/-- Crossing relabeling preserves the alternating property of a based oriented Gauss code. -/
@[simp, grind =] theorem isAlternating_relabel_iff (D : BasedOrientedGaussCode n)
    (e : Equiv.Perm (Fin n)) : (D.relabel e).IsAlternating ↔ D.IsAlternating := by
  simp only [isAlternating_def, over_relabel]

/-- Moving the basepoint forward preserves the alternating property of a based oriented Gauss
code. -/
@[simp, grind =] theorem isAlternating_rotateBasepoint_iff (D : BasedOrientedGaussCode n) :
    (rotateBasepoint n D).IsAlternating ↔ D.IsAlternating := by
  simp only [isAlternating_def, over_rotateBasepoint]
  refine ⟨fun h i ↦ ?_, fun h i ↦ h (finRotate (2 * n) i)⟩
  have h' := h ((finRotate (2 * n)).symm i); rwa [Equiv.apply_symm_apply] at h'

/-- **Automatic Evenness of Alternating Codes**: every alternating based oriented Gauss code is
even. -/
theorem IsAlternating.isEven {D : BasedOrientedGaussCode n} (hD : D.IsAlternating) : D.IsEven := by
  intro i; have hn : 0 < n := by have := i.isLt; omega
  have hne := D.over_partner_ne i
  rw [over_eq_of_isAlternating hD hn (D.partner.val i), over_eq_of_isAlternating hD hn i] at hne
  have hpar : ¬ (Even (D.partner.val i).val ↔ Even i.val) := fun heq ↦ by
    simp only [heq] at hne; exact hne rfl
  rw [Nat.even_iff, Nat.even_iff] at hpar; rw [Nat.odd_iff]; omega

/-- Every vertex of the chord interlacing graph of an alternating Gauss code has even degree. -/
theorem IsAlternating.even_degree {D : BasedOrientedGaussCode n} (hD : D.IsAlternating)
    (c : Fin n) : Even (D.interlaceGraph.degree c) :=
  (D.isEven_iff_forall_even_degree).mp hD.isEven c

private def halfVisit (i : Fin (2 * n)) : Fin n := ⟨i.val / 2, by omega⟩

private lemma val_halfVisit (i : Fin (2 * n)) : (halfVisit i).val = i.val / 2 := rfl

private lemma halfVisit_two_mul (k : Fin n) : halfVisit ⟨2 * k.val, by omega⟩ = k := by
  ext; simp [halfVisit]

private lemma halfVisit_two_mul_add_one (m : Fin n) :
    halfVisit ⟨2 * m.val + 1, by omega⟩ = m := by ext; simp only [val_halfVisit]; omega

private lemma eq_two_mul_halfVisit {i : Fin (2 * n)} (hi : i.val % 2 = 0) :
    i = ⟨2 * (halfVisit i).val, by omega⟩ := by ext; simp only [val_halfVisit]; omega

private lemma eq_two_mul_add_one_halfVisit {i : Fin (2 * n)} (hi : ¬ i.val % 2 = 0) :
    i = ⟨2 * (halfVisit i).val + 1, by omega⟩ := by ext; simp only [val_halfVisit]; omega

/-- The **Dowker–Thistlethwaite partner permutation** of an even based oriented Gauss code `D`: even
visit `2 * k` is paired with odd visit `2 * hD.dowkerPerm k + 1`. -/
def IsEven.dowkerPerm {D : BasedOrientedGaussCode n} (hD : D.IsEven) : Equiv.Perm (Fin n) where
  toFun k := halfVisit (D.partner.val ⟨2 * k.val, by omega⟩)
  invFun m := halfVisit (D.partner.val ⟨2 * m.val + 1, by omega⟩)
  left_inv k := by
    have hod : ¬ (D.partner.val ⟨2 * k.val, by omega⟩).val % 2 = 0 := by
      have h := Nat.odd_iff.mp (hD ⟨2 * k.val, by omega⟩)
      change (2 * k.val + (D.partner.val ⟨2 * k.val, by omega⟩).val) % 2 = 1 at h; omega
    change halfVisit (D.partner.val ⟨2 * (halfVisit _).val + 1, _⟩) = k
    rw [← eq_two_mul_add_one_halfVisit hod, D.partner.apply_apply, halfVisit_two_mul]
  right_inv m := by
    have hev : (D.partner.val ⟨2 * m.val + 1, by omega⟩).val % 2 = 0 := by
      have h := Nat.odd_iff.mp (hD ⟨2 * m.val + 1, by omega⟩)
      change (2 * m.val + 1 + (D.partner.val ⟨2 * m.val + 1, by omega⟩).val) % 2 = 1 at h; omega
    change halfVisit (D.partner.val ⟨2 * (halfVisit _).val, _⟩) = m
    rw [← eq_two_mul_halfVisit hev, D.partner.apply_apply, halfVisit_two_mul_add_one]

/-- In an even Gauss code, the partner of even visit `2 * k` has value
`2 * (hD.dowkerPerm k).val + 1`. -/
theorem IsEven.val_partner_two_mul {D : BasedOrientedGaussCode n} (hD : D.IsEven) (k : Fin n) :
    (D.partner.val ⟨2 * k.val, by omega⟩).val = 2 * (hD.dowkerPerm k).val + 1 := by
  have h := Nat.odd_iff.mp (hD ⟨2 * k.val, by omega⟩)
  change (2 * k.val + (D.partner.val ⟨2 * k.val, by omega⟩).val) % 2 = 1 at h
  change _ = 2 * ((D.partner.val ⟨2 * k.val, by omega⟩).val / 2) + 1; omega

/-- In an even Gauss code, the partner of odd visit `2 * m + 1` has value
`2 * (hD.dowkerPerm.symm m).val`. -/
theorem IsEven.val_partner_two_mul_add_one {D : BasedOrientedGaussCode n} (hD : D.IsEven)
    (m : Fin n) :
    (D.partner.val ⟨2 * m.val + 1, by omega⟩).val = 2 * (hD.dowkerPerm.symm m).val := by
  have h := Nat.odd_iff.mp (hD ⟨2 * m.val + 1, by omega⟩)
  change (2 * m.val + 1 + (D.partner.val ⟨2 * m.val + 1, by omega⟩).val) % 2 = 1 at h
  change _ = 2 * ((D.partner.val ⟨2 * m.val + 1, by omega⟩).val / 2); omega

private lemma partner_two_mul {D : BasedOrientedGaussCode n} (hD : D.IsEven) (k : Fin n) :
    D.partner.val ⟨2 * k.val, by omega⟩ = ⟨2 * (hD.dowkerPerm k).val + 1, by omega⟩ :=
  Fin.ext (hD.val_partner_two_mul k)

/-- The **even-visit crossing permutation** `k ↦ D.visit (2 * k)` of an even Gauss code `D`. -/
noncomputable def IsEven.evenVisitPerm {D : BasedOrientedGaussCode n} (hD : D.IsEven) :
    Equiv.Perm (Fin n) :=
  Equiv.ofBijective (fun k : Fin n ↦ D.visit ⟨2 * k.val, by omega⟩) <| by
    apply Function.Injective.bijective_of_finite; intro k₁ k₂ hk
    rcases (D.visit_eq_iff ⟨2 * k₁.val, by omega⟩ ⟨2 * k₂.val, by omega⟩).mp hk with heq | hp
    · ext; have h := congrArg Fin.val heq; change 2 * k₂.val = 2 * k₁.val at h; omega
    · have hp_val := hD.val_partner_two_mul k₁; have h := congrArg Fin.val hp
      change 2 * k₂.val = (D.partner.val ⟨2 * k₁.val, by omega⟩).val at h; omega

/-- Evaluation of the even-visit crossing permutation `hD.evenVisitPerm` at `k`. -/
@[simp, grind =] theorem IsEven.evenVisitPerm_apply {D : BasedOrientedGaussCode n} (hD : D.IsEven)
    (k : Fin n) : hD.evenVisitPerm k = D.visit ⟨2 * k.val, by omega⟩ := by
  simp [IsEven.evenVisitPerm]

/-- Odd visit `2 * m + 1` of an even code visits `hD.evenVisitPerm (hD.dowkerPerm.symm m)`. -/
theorem IsEven.visit_two_mul_add_one {D : BasedOrientedGaussCode n} (hD : D.IsEven) (m : Fin n) :
    D.visit ⟨2 * m.val + 1, by omega⟩ = hD.evenVisitPerm (hD.dowkerPerm.symm m) := by
  have hp := partner_two_mul hD (hD.dowkerPerm.symm m); simp only [Equiv.apply_symm_apply] at hp
  rw [← hp, D.visit_partner, hD.evenVisitPerm_apply]

/-- The over/under indicator at the even-indexed visits `2 * k` of a based oriented Gauss code. -/
def evenOver (D : BasedOrientedGaussCode n) (k : Fin n) : Bool := D.over ⟨2 * k.val, by omega⟩

/-- Definitional characterization of `BasedOrientedGaussCode.evenOver`. -/
theorem evenOver_def (D : BasedOrientedGaussCode n) :
    D.evenOver = fun k : Fin n ↦ D.over ⟨2 * k.val, by omega⟩ := by rfl

/-- Evaluation of `D.evenOver` at `k` equals `D.over (2 * k)`. -/
@[simp, grind =] theorem evenOver_apply (D : BasedOrientedGaussCode n) (k : Fin n) :
    D.evenOver k = D.over ⟨2 * k.val, by omega⟩ := by rfl

/-- Odd visit `2 * m + 1` of an even code has over-status `!D.evenOver (hD.dowkerPerm.symm m)`. -/
theorem IsEven.over_two_mul_add_one {D : BasedOrientedGaussCode n} (hD : D.IsEven) (m : Fin n) :
    D.over ⟨2 * m.val + 1, by omega⟩ = !D.evenOver (hD.dowkerPerm.symm m) := by
  have hp := partner_two_mul hD (hD.dowkerPerm.symm m); simp only [Equiv.apply_symm_apply] at hp
  rw [← hp, D.over_partner, evenOver_apply]

private def dowkerPartnerFun (σ : Equiv.Perm (Fin n)) (i : Fin (2 * n)) : Fin (2 * n) :=
  if i.val % 2 = 0 then ⟨2 * (σ (halfVisit i)).val + 1, by omega⟩
  else ⟨2 * (σ.symm (halfVisit i)).val, by omega⟩

private lemma dowkerPartnerFun_two_mul (σ : Equiv.Perm (Fin n)) (k : Fin n) :
    dowkerPartnerFun σ ⟨2 * k.val, by omega⟩ = ⟨2 * (σ k).val + 1, by omega⟩ := by
  simp only [dowkerPartnerFun, Nat.mul_mod_right, ↓reduceIte, halfVisit_two_mul]

private lemma dowkerPartnerFun_two_mul_add_one (σ : Equiv.Perm (Fin n)) (m : Fin n) :
    dowkerPartnerFun σ ⟨2 * m.val + 1, by omega⟩ = ⟨2 * (σ.symm m).val, by omega⟩ := by
  simp only [dowkerPartnerFun, Nat.mul_add_mod_self_left, Nat.one_mod, one_ne_zero, ↓reduceIte,
    halfVisit_two_mul_add_one]

private lemma dowkerPartnerFun_involutive (σ : Equiv.Perm (Fin n)) :
    Function.Involutive (dowkerPartnerFun σ) := fun i ↦ by
  by_cases hi : i.val % 2 = 0
  · rw [eq_two_mul_halfVisit hi]
    simp only [dowkerPartnerFun_two_mul, dowkerPartnerFun_two_mul_add_one, Equiv.symm_apply_apply]
  · rw [eq_two_mul_add_one_halfVisit hi]
    simp only [dowkerPartnerFun_two_mul_add_one, dowkerPartnerFun_two_mul, Equiv.apply_symm_apply]

private lemma odd_val_add_dowkerPartnerFun (σ : Equiv.Perm (Fin n)) (i : Fin (2 * n)) :
    Odd (i.val + (dowkerPartnerFun σ i).val) := by
  rw [Nat.odd_iff]
  by_cases hi : i.val % 2 = 0 <;> simp only [dowkerPartnerFun, hi, ↓reduceIte] <;> omega

private lemma dowkerPartnerFun_ne_self (σ : Equiv.Perm (Fin n)) (i : Fin (2 * n)) :
    dowkerPartnerFun σ i ≠ i := fun h ↦ by
  have hodd := Nat.odd_iff.mp (odd_val_add_dowkerPartnerFun σ i); rw [h] at hodd; omega

/-- Reconstruct an even based oriented Gauss code with `n` crossings from its Dowker–Thistlethwaite
partner permutation `σ`, even-visit crossing permutation `lam`, even-visit over/under indicator `η`,
and crossing-sign map `ε`. -/
def ofDowkerData (σ lam : Equiv.Perm (Fin n)) (η : Fin n → Bool) (ε : Fin n → ℤˣ) :
    BasedOrientedGaussCode n where
  visit i := lam (if i.val % 2 = 0 then halfVisit i else σ.symm (halfVisit i))
  over i := if i.val % 2 = 0 then η (halfVisit i) else !η (σ.symm (halfVisit i))
  sign := ε
  partner := PerfectMatching.ofInvolutive (dowkerPartnerFun_involutive σ)
    (dowkerPartnerFun_ne_self σ)
  visit_eq_iff i j := by
    rw [lam.injective.eq_iff, PerfectMatching.ofInvolutive_apply]
    by_cases hi : i.val % 2 = 0 <;> by_cases hj : j.val % 2 = 0
    · rw [eq_two_mul_halfVisit hi, eq_two_mul_halfVisit hj]
      simp only [Nat.mul_mod_right, ↓reduceIte, halfVisit_two_mul, dowkerPartnerFun_two_mul,
        Fin.ext_iff]
      omega
    · rw [eq_two_mul_halfVisit hi, eq_two_mul_add_one_halfVisit hj]
      simp only [Nat.mul_mod_right, Nat.mul_add_mod_self_left, Nat.one_mod, one_ne_zero, ↓reduceIte,
        halfVisit_two_mul, halfVisit_two_mul_add_one, dowkerPartnerFun_two_mul, σ.eq_symm_apply,
        Fin.ext_iff]
      omega
    · rw [eq_two_mul_add_one_halfVisit hi, eq_two_mul_halfVisit hj]
      simp only [Nat.mul_mod_right, Nat.mul_add_mod_self_left, Nat.one_mod, one_ne_zero, ↓reduceIte,
        halfVisit_two_mul, halfVisit_two_mul_add_one, dowkerPartnerFun_two_mul_add_one, Fin.ext_iff]
      omega
    · rw [eq_two_mul_add_one_halfVisit hi, eq_two_mul_add_one_halfVisit hj]
      simp only [Nat.mul_add_mod_self_left, Nat.one_mod, one_ne_zero, ↓reduceIte,
        halfVisit_two_mul_add_one, dowkerPartnerFun_two_mul_add_one, EmbeddingLike.apply_eq_iff_eq,
        Fin.ext_iff]
      omega
  over_partner i := by
    rw [PerfectMatching.ofInvolutive_apply]; by_cases hi : i.val % 2 = 0
    · rw [eq_two_mul_halfVisit hi, dowkerPartnerFun_two_mul]
      simp only [Nat.mul_mod_right, Nat.mul_add_mod_self_left, Nat.one_mod, one_ne_zero, ↓reduceIte,
        halfVisit_two_mul, halfVisit_two_mul_add_one, Equiv.symm_apply_apply]
    · rw [eq_two_mul_add_one_halfVisit hi, dowkerPartnerFun_two_mul_add_one]
      simp only [Nat.mul_mod_right, Nat.mul_add_mod_self_left, Nat.one_mod, one_ne_zero, ↓reduceIte,
        halfVisit_two_mul, halfVisit_two_mul_add_one, Bool.not_not]
section OfDowkerData
variable (σ lam : Equiv.Perm (Fin n)) (η : Fin n → Bool) (ε : Fin n → ℤˣ)
/-- Crossing label of `ofDowkerData σ lam η ε` at even visit `2 * k`. -/
@[simp, grind =] theorem visit_ofDowkerData_two_mul (k : Fin n) :
    (ofDowkerData σ lam η ε).visit ⟨2 * k.val, by omega⟩ = lam k := by
  simp only [ofDowkerData, Nat.mul_mod_right, ↓reduceIte, halfVisit_two_mul]

/-- Crossing label of `ofDowkerData σ lam η ε` at odd visit `2 * m + 1`. -/
@[simp, grind =] theorem visit_ofDowkerData_two_mul_add_one (m : Fin n) :
    (ofDowkerData σ lam η ε).visit ⟨2 * m.val + 1, by omega⟩ = lam (σ.symm m) := by
  simp only [ofDowkerData, Nat.mul_add_mod_self_left, Nat.one_mod, one_ne_zero, ↓reduceIte,
    halfVisit_two_mul_add_one]

/-- Over/under indicator of `ofDowkerData σ lam η ε` at even visit `2 * k`. -/
@[simp, grind =] theorem over_ofDowkerData_two_mul (k : Fin n) :
    (ofDowkerData σ lam η ε).over ⟨2 * k.val, by omega⟩ = η k := by
  simp only [ofDowkerData, Nat.mul_mod_right, ↓reduceIte, halfVisit_two_mul]

/-- Over/under indicator of `ofDowkerData σ lam η ε` at odd visit `2 * m + 1`. -/
@[simp, grind =] theorem over_ofDowkerData_two_mul_add_one (m : Fin n) :
    (ofDowkerData σ lam η ε).over ⟨2 * m.val + 1, by omega⟩ = !η (σ.symm m) := by
  simp only [ofDowkerData, Nat.mul_add_mod_self_left, Nat.one_mod, one_ne_zero, ↓reduceIte,
    halfVisit_two_mul_add_one]

/-- Crossing-sign map of `ofDowkerData σ lam η ε`. -/
@[simp, grind =] theorem sign_ofDowkerData : (ofDowkerData σ lam η ε).sign = ε := by rfl

/-- Partner of even visit `2 * k` in `ofDowkerData σ lam η ε`. -/
@[simp, grind =] theorem partner_ofDowkerData_two_mul (k : Fin n) :
    (ofDowkerData σ lam η ε).partner.val ⟨2 * k.val, by omega⟩ = ⟨2 * (σ k).val + 1, by omega⟩ := by
  simp only [ofDowkerData, PerfectMatching.ofInvolutive_apply, dowkerPartnerFun_two_mul]

/-- Partner of odd visit `2 * m + 1` in `ofDowkerData σ lam η ε`. -/
@[simp, grind =] theorem partner_ofDowkerData_two_mul_add_one (m : Fin n) :
    (ofDowkerData σ lam η ε).partner.val ⟨2 * m.val + 1, by omega⟩ =
      ⟨2 * (σ.symm m).val, by omega⟩ := by
  simp only [ofDowkerData, PerfectMatching.ofInvolutive_apply, dowkerPartnerFun_two_mul_add_one]

/-- Every Gauss code constructed by `ofDowkerData` is even. -/
@[simp] theorem isEven_ofDowkerData : (ofDowkerData σ lam η ε).IsEven := fun i ↦ by
  simpa [ofDowkerData] using odd_val_add_dowkerPartnerFun σ i

/-- Dowker–Thistlethwaite partner permutation of `ofDowkerData σ lam η ε` is `σ`. -/
@[simp, grind =] theorem dowkerPerm_ofDowkerData :
    (isEven_ofDowkerData σ lam η ε).dowkerPerm = σ := by
  ext k; change (halfVisit ((ofDowkerData σ lam η ε).partner.val ⟨2 * k.val, _⟩)).val = (σ k).val
  rw [partner_ofDowkerData_two_mul, halfVisit_two_mul_add_one]

/-- Even-visit crossing permutation of `ofDowkerData σ lam η ε` is `lam`. -/
@[simp, grind =] theorem evenVisitPerm_ofDowkerData :
    (isEven_ofDowkerData σ lam η ε).evenVisitPerm = lam := by ext k; simp

/-- Even-visit over/under indicator of `ofDowkerData σ lam η ε` is `η`. -/
@[simp, grind =] theorem evenOver_ofDowkerData :
    (ofDowkerData σ lam η ε).evenOver = η := by funext k; simp
end OfDowkerData
/-- Reconstructing from the Dowker–Thistlethwaite invariants of an even Gauss code recovers the
original code. -/
@[simp, grind =] theorem ofDowkerData_dowkerPerm {D : BasedOrientedGaussCode n} (hD : D.IsEven) :
    ofDowkerData hD.dowkerPerm hD.evenVisitPerm D.evenOver D.sign = D := by
  refine BasedOrientedGaussCode.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_) rfl
  · by_cases hi : i.val % 2 = 0
    · rw [eq_two_mul_halfVisit hi, visit_ofDowkerData_two_mul, hD.evenVisitPerm_apply]
    · rw [eq_two_mul_add_one_halfVisit hi, visit_ofDowkerData_two_mul_add_one,
        hD.visit_two_mul_add_one]
  · by_cases hi : i.val % 2 = 0
    · rw [eq_two_mul_halfVisit hi, over_ofDowkerData_two_mul, evenOver_apply]
    · rw [eq_two_mul_add_one_halfVisit hi, over_ofDowkerData_two_mul_add_one,
        hD.over_two_mul_add_one]

/-- **Dowker–Thistlethwaite Bijection**: even based oriented Gauss codes with `n` crossings are in
explicit bijection with quadruples `(σ, lam, η, ε)` consisting of the partner permutation,
even-visit crossing permutation, even-visit over/under indicator, and crossing-sign map. -/
noncomputable def evenGaussCodeEquiv (n : ℕ) : {D : BasedOrientedGaussCode n // D.IsEven} ≃
      Equiv.Perm (Fin n) × Equiv.Perm (Fin n) × (Fin n → Bool) × (Fin n → ℤˣ) where
  toFun D := (D.property.dowkerPerm, D.property.evenVisitPerm, D.val.evenOver, D.val.sign)
  invFun x := ⟨ofDowkerData x.1 x.2.1 x.2.2.1 x.2.2.2,
    isEven_ofDowkerData x.1 x.2.1 x.2.2.1 x.2.2.2⟩
  left_inv D := Subtype.ext (ofDowkerData_dowkerPerm D.property)
  right_inv x := by rcases x with ⟨σ, lam, η, ε⟩; simp

/-- Forward evaluation of `evenGaussCodeEquiv n` extracts the Dowker–Thistlethwaite tuple. -/
@[simp, grind =] theorem evenGaussCodeEquiv_apply (D : {D : BasedOrientedGaussCode n // D.IsEven}) :
    evenGaussCodeEquiv n D =
      (D.property.dowkerPerm, D.property.evenVisitPerm, D.val.evenOver, D.val.sign) := by rfl

/-- Inverse evaluation of `evenGaussCodeEquiv n` recovers `ofDowkerData`. -/
@[simp, grind =] theorem evenGaussCodeEquiv_symm_apply_coe
    (x : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) × (Fin n → Bool) × (Fin n → ℤˣ)) :
    ((evenGaussCodeEquiv n).symm x : BasedOrientedGaussCode n) =
      ofDowkerData x.1 x.2.1 x.2.2.1 x.2.2.2 := by rfl

/-- **Enumeration of Even Gauss Codes**: the number of even based oriented Gauss codes with `n`
crossings is `(n.factorial) ^ 2 * 4 ^ n`. -/
theorem natCard_isEven (n : ℕ) :
    Nat.card {D : BasedOrientedGaussCode n // D.IsEven} = (n.factorial) ^ 2 * 4 ^ n := by
  have hcard_units : Fintype.card ℤˣ = 2 := by decide
  rw [Nat.card_congr (evenGaussCodeEquiv n), Nat.card_eq_fintype_card]
  simp only [Fintype.card_prod, Fintype.card_perm, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_bool, hcard_units, ← mul_pow, sq]; ring

/-- A canonical alternating (hence even) `2`-crossing Gauss code with matching `(0 1)(2 3)`. -/
def alternatingTwoCrossing : BasedOrientedGaussCode 2 :=
  ofDowkerData (Equiv.refl (Fin 2)) (Equiv.refl (Fin 2)) (fun _ ↦ true) (fun _ ↦ 1)

/-- The `2`-crossing witness `alternatingTwoCrossing` is alternating. -/
theorem isAlternating_alternatingTwoCrossing : alternatingTwoCrossing.IsAlternating := by
  refine isAlternating_of_over_eq_ite_even (b := true) fun i ↦ ?_
  by_cases hi : i.val % 2 = 0
  · rw [eq_two_mul_halfVisit hi]; simp [alternatingTwoCrossing]
  · rw [eq_two_mul_add_one_halfVisit hi]; simp [alternatingTwoCrossing, parity_simps]

/-- The `2`-crossing witness `alternatingTwoCrossing` has no interlacing crossings. -/
theorem not_interlaces_alternatingTwoCrossing (c d : Fin 2) :
    ¬ alternatingTwoCrossing.Interlaces c d := by
  have hdeg := isAlternating_alternatingTwoCrossing.even_degree c
  have hlt : alternatingTwoCrossing.interlaceGraph.degree c < 2 := by
    simpa using alternatingTwoCrossing.interlaceGraph.degree_lt_card_verts c
  have hzero : alternatingTwoCrossing.interlaceGraph.degree c = 0 := by
    rw [Nat.even_iff] at hdeg; omega
  exact (alternatingTwoCrossing.interlaceGraph.degree_eq_zero c).mp hzero d

/-- An even `2`-crossing Gauss code that is not alternating (`over` word `(T, F, F, T)`). -/
def evenNonAlternatingTwoCrossing : BasedOrientedGaussCode 2 :=
  ofDowkerData (Equiv.refl (Fin 2)) (Equiv.refl (Fin 2)) (fun k ↦ decide (k = 0)) (fun _ ↦ 1)

/-- The `2`-crossing witness `evenNonAlternatingTwoCrossing` is even. -/
theorem isEven_evenNonAlternatingTwoCrossing : evenNonAlternatingTwoCrossing.IsEven :=
  isEven_ofDowkerData _ _ _ _

/-- The `2`-crossing witness `evenNonAlternatingTwoCrossing` is not alternating. -/
theorem not_isAlternating_evenNonAlternatingTwoCrossing :
    ¬ evenNonAlternatingTwoCrossing.IsAlternating := fun h ↦ by
  have hstep := h ⟨1, by decide⟩
  have h1 : evenNonAlternatingTwoCrossing.over ⟨1, by decide⟩ = false :=
    over_ofDowkerData_two_mul_add_one _ _ _ _ ⟨0, by decide⟩
  have h2 : evenNonAlternatingTwoCrossing.over ⟨2, by decide⟩ = false :=
    over_ofDowkerData_two_mul _ _ _ _ ⟨1, by decide⟩
  rw [show finRotate 4 ⟨1, by decide⟩ = ⟨2, by decide⟩ by decide, h2, h1] at hstep
  exact absurd hstep (by decide)

private def shiftTwoFun (i : Fin (2 * 2)) : Fin (2 * 2) := ⟨(i.val + 2) % 4, by omega⟩

private lemma shiftTwoFun_involutive : Function.Involutive shiftTwoFun := fun i ↦ by
  ext; change ((i.val + 2) % 4 + 2) % 4 = i.val; have := i.isLt; omega

private lemma shiftTwoFun_ne_self (i : Fin (2 * 2)) : shiftTwoFun i ≠ i := fun h ↦ by
  have hv : (i.val + 2) % 4 = i.val := congrArg Fin.val h; have := i.isLt; omega

/-- A `2`-crossing Gauss code `(O₀, O₁, U₀, U₁)` that is neither even nor alternating. -/
def nonEvenTwoCrossing : BasedOrientedGaussCode 2 where
  visit i := ⟨i.val % 2, by omega⟩; over i := decide (i.val < 2); sign _ := 1
  partner := PerfectMatching.ofInvolutive shiftTwoFun_involutive shiftTwoFun_ne_self
  visit_eq_iff i j := by
    rw [PerfectMatching.ofInvolutive_apply]; simp only [Fin.ext_iff, shiftTwoFun]
    have := i.isLt; have := j.isLt; omega
  over_partner i := by
    rw [PerfectMatching.ofInvolutive_apply]; have hs : (shiftTwoFun i).val = (i.val + 2) % 4 := rfl
    have hi4 : i.val < 4 := i.isLt; rw [Bool.eq_iff_iff]
    simp only [hs, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]; omega

/-- Crossings `0` and `1` interlace in `nonEvenTwoCrossing`. -/
theorem interlaces_nonEvenTwoCrossing_zero_one : nonEvenTwoCrossing.Interlaces 0 1 :=
  ⟨0, 1, 2, 3, by decide, by decide, by decide, Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩

/-- The `2`-crossing witness `nonEvenTwoCrossing` is not even. -/
theorem not_isEven_nonEvenTwoCrossing : ¬ nonEvenTwoCrossing.IsEven := fun h ↦ by
  have h0 := Nat.odd_iff.mp (h ⟨0, by decide⟩)
  have hp : nonEvenTwoCrossing.partner.val ⟨0, by decide⟩ = ⟨2, by decide⟩ := by
    simp [nonEvenTwoCrossing, shiftTwoFun]
  rw [hp] at h0; exact absurd h0 (by decide)

/-- Nontrivial `2`-crossing separation summary: there exist `2`-crossing based oriented Gauss codes
that are (1) alternating and even with non-interlacing crossings, (2) even without being
alternating, and (3) non-even with interlacing crossings. -/
theorem exists_two_crossing_separation :
    (∃ D : BasedOrientedGaussCode 2, D.IsAlternating ∧ D.IsEven ∧ ¬ D.Interlaces 0 1) ∧
    (∃ D : BasedOrientedGaussCode 2, D.IsEven ∧ ¬ D.IsAlternating) ∧
    (∃ D : BasedOrientedGaussCode 2, ¬ D.IsEven ∧ D.Interlaces 0 1) :=
  ⟨⟨alternatingTwoCrossing, isAlternating_alternatingTwoCrossing,
      isAlternating_alternatingTwoCrossing.isEven, not_interlaces_alternatingTwoCrossing 0 1⟩,
    ⟨evenNonAlternatingTwoCrossing, isEven_evenNonAlternatingTwoCrossing,
      not_isAlternating_evenNonAlternatingTwoCrossing⟩,
    ⟨nonEvenTwoCrossing, not_isEven_nonEvenTwoCrossing, interlaces_nonEvenTwoCrossing_zero_one⟩⟩

end BasedOrientedGaussCode

namespace OrientedGaussCode

variable {n : ℕ}

/-- The chord interlacing graph of an unbased oriented Gauss code. -/
def interlaceGraph (D : OrientedGaussCode n) : SimpleGraph (Fin n) :=
  D.lift BasedOrientedGaussCode.interlaceGraph BasedOrientedGaussCode.interlaceGraph_rotateBasepoint

/-- Definitional characterization of `OrientedGaussCode.interlaceGraph`. -/
theorem interlaceGraph_def (D : OrientedGaussCode n) : D.interlaceGraph = D.lift
    BasedOrientedGaussCode.interlaceGraph BasedOrientedGaussCode.interlaceGraph_rotateBasepoint :=
  by rfl

/-- The interlacing graph of `D.forgetBasepoint` equals `D.interlaceGraph`. -/
@[simp, grind =] theorem interlaceGraph_forgetBasepoint (D : BasedOrientedGaussCode n) :
    D.forgetBasepoint.interlaceGraph = D.interlaceGraph :=
  OrientedGaussCode.lift_forgetBasepoint _ _ D

/-- Adjacency in `OrientedGaussCode.interlaceGraph` is decidable. -/
instance instDecidableRelInterlaceGraphAdj (D : OrientedGaussCode n) :
    DecidableRel D.interlaceGraph.Adj := fun c d ↦ decidable_of_iff
  (OrientedGaussCode.lift (fun E ↦ decide (E.Interlaces c d)) (fun E ↦ by simp) D = true)
  (D.inductionOn fun E ↦ by simp)

/-- Mirroring an unbased oriented Gauss code preserves its interlacing graph. -/
@[simp, grind =] theorem interlaceGraph_mirror (D : OrientedGaussCode n) :
    D.mirror.interlaceGraph = D.interlaceGraph := D.inductionOn fun E ↦ by simp

/-- Reversing the orientation of an unbased oriented Gauss code preserves its interlacing graph. -/
@[simp, grind =] theorem interlaceGraph_reverse (D : OrientedGaussCode n) :
    D.reverse.interlaceGraph = D.interlaceGraph := D.inductionOn fun E ↦ by simp

/-- An unbased oriented Gauss code is even if its based representatives are even. -/
def IsEven (D : OrientedGaussCode n) : Prop :=
  D.lift BasedOrientedGaussCode.IsEven (fun E ↦ propext E.isEven_rotateBasepoint_iff)

/-- Definitional characterization of `OrientedGaussCode.IsEven`. -/
theorem isEven_def (D : OrientedGaussCode n) : D.IsEven ↔
    D.lift BasedOrientedGaussCode.IsEven (fun E ↦ propext E.isEven_rotateBasepoint_iff) := by rfl

/-- Forgetting the basepoint preserves and reflects evenness. -/
@[simp, grind =] theorem isEven_forgetBasepoint_iff (D : BasedOrientedGaussCode n) :
    D.forgetBasepoint.IsEven ↔ D.IsEven := (OrientedGaussCode.lift_forgetBasepoint _ _ D).to_iff

/-- Evenness of an unbased oriented Gauss code is decidable. -/
instance instDecidablePredIsEven : DecidablePred (@IsEven n) := fun D ↦ decidable_of_iff
  (OrientedGaussCode.lift (fun E ↦ decide E.IsEven) (fun E ↦ by simp) D = true)
  (D.inductionOn fun E ↦ by simp)

/-- An unbased Gauss code is even iff every vertex of `D.interlaceGraph` has even degree. -/
theorem isEven_iff_forall_even_degree (D : OrientedGaussCode n) :
    D.IsEven ↔ ∀ c : Fin n, Even (D.interlaceGraph.degree c) :=
  D.inductionOn fun E ↦ by simp only [isEven_forgetBasepoint_iff, E.isEven_iff_forall_even_degree,
    degree_of_graph_eq (interlaceGraph_forgetBasepoint E)]

/-- Mirroring preserves evenness of an unbased oriented Gauss code. -/
@[simp, grind =] theorem isEven_mirror_iff (D : OrientedGaussCode n) : D.mirror.IsEven ↔ D.IsEven :=
  D.inductionOn fun E ↦ by simp

/-- Orientation reversal preserves evenness of an unbased oriented Gauss code. -/
@[simp, grind =] theorem isEven_reverse_iff (D : OrientedGaussCode n) :
    D.reverse.IsEven ↔ D.IsEven := D.inductionOn fun E ↦ by simp

/-- Crossing relabeling preserves evenness of an unbased oriented Gauss code. -/
@[simp, grind =] theorem isEven_relabel_iff (D : OrientedGaussCode n) (e : Equiv.Perm (Fin n)) :
    (D.relabel e).IsEven ↔ D.IsEven := D.inductionOn fun E ↦ by simp

/-- An unbased oriented Gauss code is alternating if its based representatives are alternating. -/
def IsAlternating (D : OrientedGaussCode n) : Prop :=
  D.lift BasedOrientedGaussCode.IsAlternating (fun E ↦ propext E.isAlternating_rotateBasepoint_iff)

/-- Definitional characterization of `OrientedGaussCode.IsAlternating`. -/
theorem isAlternating_def (D : OrientedGaussCode n) : D.IsAlternating ↔ D.lift
    BasedOrientedGaussCode.IsAlternating (fun E ↦ propext E.isAlternating_rotateBasepoint_iff) :=
  by rfl

/-- Forgetting the basepoint preserves and reflects the alternating property. -/
@[simp, grind =] theorem isAlternating_forgetBasepoint_iff (D : BasedOrientedGaussCode n) :
    D.forgetBasepoint.IsAlternating ↔ D.IsAlternating :=
  (OrientedGaussCode.lift_forgetBasepoint _ _ D).to_iff

/-- The alternating property of an unbased oriented Gauss code is decidable. -/
instance instDecidablePredIsAlternating : DecidablePred (@IsAlternating n) := fun D ↦
  decidable_of_iff (D.lift (fun E ↦ decide E.IsAlternating) (fun E ↦ by simp) = true)
    (D.inductionOn fun E ↦ by simp)

/-- Mirroring preserves the alternating property of an unbased oriented Gauss code. -/
@[simp, grind =] theorem isAlternating_mirror_iff (D : OrientedGaussCode n) :
    D.mirror.IsAlternating ↔ D.IsAlternating := D.inductionOn fun E ↦ by simp

/-- Orientation reversal preserves the alternating property of an unbased oriented Gauss code. -/
@[simp, grind =] theorem isAlternating_reverse_iff (D : OrientedGaussCode n) :
    D.reverse.IsAlternating ↔ D.IsAlternating := D.inductionOn fun E ↦ by simp

/-- Crossing relabeling preserves the alternating property of an unbased oriented Gauss code. -/
@[simp, grind =] theorem isAlternating_relabel_iff (D : OrientedGaussCode n)
    (e : Equiv.Perm (Fin n)) : (D.relabel e).IsAlternating ↔ D.IsAlternating :=
  D.inductionOn fun E ↦ by simp

/-- Every alternating unbased oriented Gauss code is even. -/
theorem IsAlternating.isEven {D : OrientedGaussCode n} (hD : D.IsAlternating) : D.IsEven :=
  D.inductionOn (fun E hE ↦
    (isEven_forgetBasepoint_iff E).mpr ((isAlternating_forgetBasepoint_iff E).mp hE).isEven) hD

/-- Every vertex of the chord interlacing graph of an alternating unbased Gauss code has even
degree. -/
theorem IsAlternating.even_degree {D : OrientedGaussCode n} (hD : D.IsAlternating) (c : Fin n) :
    Even (D.interlaceGraph.degree c) := (D.isEven_iff_forall_even_degree).mp hD.isEven c

end OrientedGaussCode

namespace BasedUnorientedGaussCode

variable {n : ℕ}

/-- The chord interlacing graph of a based unoriented Gauss code. -/
def interlaceGraph (D : BasedUnorientedGaussCode n) : SimpleGraph (Fin n) :=
  D.lift BasedOrientedGaussCode.interlaceGraph BasedOrientedGaussCode.interlaceGraph_reverse

/-- Definitional characterization of `BasedUnorientedGaussCode.interlaceGraph`. -/
theorem interlaceGraph_def (D : BasedUnorientedGaussCode n) : D.interlaceGraph =
    D.lift BasedOrientedGaussCode.interlaceGraph BasedOrientedGaussCode.interlaceGraph_reverse :=
  by rfl

/-- The interlacing graph of `D.forgetOrientation` equals `D.interlaceGraph`. -/
@[simp, grind =] theorem interlaceGraph_forgetOrientation (D : BasedOrientedGaussCode n) :
    D.forgetOrientation.interlaceGraph = D.interlaceGraph :=
  BasedUnorientedGaussCode.lift_forgetOrientation _ _ D

/-- Adjacency in `BasedUnorientedGaussCode.interlaceGraph` is decidable. -/
instance instDecidableRelInterlaceGraphAdj (D : BasedUnorientedGaussCode n) :
    DecidableRel D.interlaceGraph.Adj := fun c d ↦ decidable_of_iff
  (BasedUnorientedGaussCode.lift (fun E ↦ decide (E.Interlaces c d)) (fun E ↦ by simp) D = true)
  (D.inductionOn fun E ↦ by simp)

/-- Mirroring a based unoriented Gauss code preserves its interlacing graph. -/
@[simp, grind =] theorem interlaceGraph_mirror (D : BasedUnorientedGaussCode n) :
    D.mirror.interlaceGraph = D.interlaceGraph := D.inductionOn fun E ↦ by simp

/-- A based unoriented Gauss code is even if its oriented representatives are even. -/
def IsEven (D : BasedUnorientedGaussCode n) : Prop :=
  D.lift BasedOrientedGaussCode.IsEven (fun E ↦ propext E.isEven_reverse_iff)

/-- Definitional characterization of `BasedUnorientedGaussCode.IsEven`. -/
theorem isEven_def (D : BasedUnorientedGaussCode n) : D.IsEven ↔
    D.lift BasedOrientedGaussCode.IsEven (fun E ↦ propext E.isEven_reverse_iff) := by rfl

/-- Forgetting orientation preserves and reflects evenness. -/
@[simp, grind =] theorem isEven_forgetOrientation_iff (D : BasedOrientedGaussCode n) :
    D.forgetOrientation.IsEven ↔ D.IsEven :=
  (BasedUnorientedGaussCode.lift_forgetOrientation _ _ D).to_iff

/-- Evenness of a based unoriented Gauss code is decidable. -/
instance instDecidablePredIsEven : DecidablePred (@IsEven n) := fun D ↦ decidable_of_iff
  (BasedUnorientedGaussCode.lift (fun E ↦ decide E.IsEven) (fun E ↦ by simp) D = true)
  (D.inductionOn fun E ↦ by simp)

/-- A based unoriented Gauss code is even iff every vertex of `D.interlaceGraph` has even degree. -/
theorem isEven_iff_forall_even_degree (D : BasedUnorientedGaussCode n) :
    D.IsEven ↔ ∀ c : Fin n, Even (D.interlaceGraph.degree c) :=
  D.inductionOn fun E ↦ by simp only [isEven_forgetOrientation_iff, E.isEven_iff_forall_even_degree,
    degree_of_graph_eq (interlaceGraph_forgetOrientation E)]

/-- Mirroring preserves evenness of a based unoriented Gauss code. -/
@[simp, grind =] theorem isEven_mirror_iff (D : BasedUnorientedGaussCode n) :
    D.mirror.IsEven ↔ D.IsEven := D.inductionOn fun E ↦ by simp

/-- Crossing relabeling preserves evenness of a based unoriented Gauss code. -/
@[simp, grind =] theorem isEven_relabel_iff (D : BasedUnorientedGaussCode n)
    (e : Equiv.Perm (Fin n)) : (D.relabel e).IsEven ↔ D.IsEven := D.inductionOn fun E ↦ by simp

/-- A based unoriented Gauss code is alternating if its oriented representatives are alternating. -/
def IsAlternating (D : BasedUnorientedGaussCode n) : Prop :=
  D.lift BasedOrientedGaussCode.IsAlternating (fun E ↦ propext E.isAlternating_reverse_iff)

/-- Definitional characterization of `BasedUnorientedGaussCode.IsAlternating`. -/
theorem isAlternating_def (D : BasedUnorientedGaussCode n) : D.IsAlternating ↔
    D.lift BasedOrientedGaussCode.IsAlternating (fun E ↦ propext E.isAlternating_reverse_iff) :=
  by rfl

/-- Forgetting orientation preserves and reflects the alternating property. -/
@[simp, grind =] theorem isAlternating_forgetOrientation_iff (D : BasedOrientedGaussCode n) :
    D.forgetOrientation.IsAlternating ↔ D.IsAlternating :=
  (BasedUnorientedGaussCode.lift_forgetOrientation _ _ D).to_iff

/-- The alternating property of a based unoriented Gauss code is decidable. -/
instance instDecidablePredIsAlternating : DecidablePred (@IsAlternating n) := fun D ↦
  decidable_of_iff (D.lift (fun E ↦ decide E.IsAlternating) (fun E ↦ by simp) = true)
    (D.inductionOn fun E ↦ by simp)

/-- Mirroring preserves the alternating property of a based unoriented Gauss code. -/
@[simp, grind =] theorem isAlternating_mirror_iff (D : BasedUnorientedGaussCode n) :
    D.mirror.IsAlternating ↔ D.IsAlternating := D.inductionOn fun E ↦ by simp

/-- Crossing relabeling preserves the alternating property of a based unoriented Gauss code. -/
@[simp, grind =] theorem isAlternating_relabel_iff (D : BasedUnorientedGaussCode n)
    (e : Equiv.Perm (Fin n)) : (D.relabel e).IsAlternating ↔ D.IsAlternating :=
  D.inductionOn fun E ↦ by simp

/-- Every alternating based unoriented Gauss code is even. -/
theorem IsAlternating.isEven {D : BasedUnorientedGaussCode n} (hD : D.IsAlternating) : D.IsEven :=
  D.inductionOn (fun E hE ↦
    (isEven_forgetOrientation_iff E).mpr ((isAlternating_forgetOrientation_iff E).mp hE).isEven) hD

/-- Every vertex of the chord interlacing graph of an alternating unoriented Gauss code has even
degree. -/
theorem IsAlternating.even_degree {D : BasedUnorientedGaussCode n} (hD : D.IsAlternating)
    (c : Fin n) : Even (D.interlaceGraph.degree c) :=
  (D.isEven_iff_forall_even_degree).mp hD.isEven c

end BasedUnorientedGaussCode

end TauCeti
