module

public import PaperLib.Combinatorics.SimpleGraph.BiconvexBipartite.Basic
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Straight Orderings of Connected Biconvex Bipartite Graphs

Reusable simple-graph theory under standard Lean axioms proving the Abbas–Stewart (2000)
straight-ordering theorem: every finite connected biconvex bipartite graph admits a biconvex
`S`-ordering (`SimpleGraph.IsBiconvexSOrdering`), and moreover any biconvex ordering `(A, B)` of
a finite connected simple graph admits a reordered linear order on `A` (keeping the linear order
on `B` fixed) forming a biconvex `S`-ordering.

## Main declarations

* `SimpleGraph.IsBiconvexOrdering.exists_left_linearOrder_isBiconvexSOrdering_of_connected`:
  given a connected biconvex ordering `(A, B, <_A, <_B)` on a finite vertex type, there exists
  a linear order on `A` making `(A, B)` a biconvex `S`-ordering with `<_B` unchanged.
* `SimpleGraph.IsBiconvexOrdering.exists_right_linearOrder_isBiconvexSOrdering_of_connected`:
  symmetric form re-ordering `B` while keeping `<_A` fixed.
* `SimpleGraph.IsBiconvexOrdering.exists_isBiconvexSOrdering_of_connected`:
  existence of linear orders on `A` and `B` yielding `G.IsBiconvexSOrdering A B`.
* `SimpleGraph.IsBiconvexBipartite.exists_isBiconvexSOrdering_of_connected`,
  `SimpleGraph.Connected.exists_isBiconvexSOrdering`, and
  `SimpleGraph.isBiconvexBipartite_iff_exists_isBiconvexSOrdering_of_connected`:
  characterization of connected finite biconvex bipartite graphs by existence of a biconvex
  `S`-ordering.

## References

* Dhanyamol Antony, Anita Das, Shirish Gosavi, Dalu Jacob, Shashanka Kulamarva, *Spanning
  caterpillar in biconvex bipartite graphs*, arXiv:2312.10956 (2023) (source licensed under CC
  BY 4.0).
-/

public section

namespace SimpleGraph

section StraightOrderingProof

/-! ### 1. Neighborhood Endpoints, Interval Dominance, and Straightness -/

private noncomputable def nbrFinsetR {V : Type*} (G : SimpleGraph V) (A B : Set V)
    [Fintype B] (a : A) : Finset B :=
  let _ := Classical.propDecidable
  Finset.univ.filter fun b : B ↦ G.Adj a.val b.val

private lemma nbrFinsetR_nonempty {V : Type*} {G : SimpleGraph V} {A B : Set V}
    [Fintype B] (h : ∀ a : A, ∃ b : B, G.Adj a.val b.val) (a : A) :
    (nbrFinsetR G A B a).Nonempty := by
  classical
  let ⟨b, hb⟩ := h a
  exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb⟩⟩

private noncomputable def minNbr {V : Type*} (G : SimpleGraph V) (A B : Set V)
    [Fintype B] [LinearOrder B] (h : ∀ a : A, ∃ b : B, G.Adj a.val b.val) (a : A) : B :=
  (nbrFinsetR G A B a).min' (nbrFinsetR_nonempty h a)

private noncomputable def maxNbr {V : Type*} (G : SimpleGraph V) (A B : Set V)
    [Fintype B] [LinearOrder B] (h : ∀ a : A, ∃ b : B, G.Adj a.val b.val) (a : A) : B :=
  (nbrFinsetR G A B a).max' (nbrFinsetR_nonempty h a)

private lemma adj_minNbr {V : Type*} {G : SimpleGraph V} {A B : Set V}
    [Fintype B] [LinearOrder B] (h : ∀ a : A, ∃ b : B, G.Adj a.val b.val) (a : A) :
    G.Adj a.val (minNbr G A B h a).val := by
  classical
  exact (Finset.mem_filter.mp (Finset.min'_mem _ (nbrFinsetR_nonempty h a))).2

private lemma adj_maxNbr {V : Type*} {G : SimpleGraph V} {A B : Set V}
    [Fintype B] [LinearOrder B] (h : ∀ a : A, ∃ b : B, G.Adj a.val b.val) (a : A) :
    G.Adj a.val (maxNbr G A B h a).val := by
  classical
  exact (Finset.mem_filter.mp (Finset.max'_mem _ (nbrFinsetR_nonempty h a))).2

private lemma minNbr_le_of_adj {V : Type*} {G : SimpleGraph V} {A B : Set V}
    [Fintype B] [LinearOrder B] (h : ∀ a : A, ∃ b : B, G.Adj a.val b.val)
    {a : A} {b : B} (hadj : G.Adj a.val b.val) : minNbr G A B h a ≤ b := by
  classical
  exact Finset.min'_le _ b (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hadj⟩)

private lemma le_maxNbr_of_adj {V : Type*} {G : SimpleGraph V} {A B : Set V}
    [Fintype B] [LinearOrder B] (h : ∀ a : A, ∃ b : B, G.Adj a.val b.val)
    {a : A} {b : B} (hadj : G.Adj a.val b.val) : b ≤ maxNbr G A B h a := by
  classical
  exact Finset.le_max' _ b (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hadj⟩)

private lemma minNbr_le_maxNbr {V : Type*} {G : SimpleGraph V} {A B : Set V}
    [Fintype B] [LinearOrder B] (h : ∀ a : A, ∃ b : B, G.Adj a.val b.val) (a : A) :
    minNbr G A B h a ≤ maxNbr G A B h a :=
  minNbr_le_of_adj h (adj_maxNbr h a)

private lemma adj_of_minNbr_le_le_maxNbr {V : Type*} {G : SimpleGraph V} {A B : Set V}
    [Fintype B] [LinearOrder A] [LinearOrder B] (hG : G.IsBiconvexOrdering A B)
    (h : ∀ a : A, ∃ b : B, G.Adj a.val b.val) {a : A} {b : B}
    (h1 : minNbr G A B h a ≤ b) (h2 : b ≤ maxNbr G A B h a) : G.Adj a.val b.val :=
  hG.adj_of_le_of_le_right h1 h2 (adj_minNbr h a) (adj_maxNbr h a)

private def IntervalLt {V : Type*} (G : SimpleGraph V) (A B : Set V)
    [Fintype B] [LinearOrder B] (h : ∀ a : A, ∃ b : B, G.Adj a.val b.val) (a₁ a₂ : A) : Prop :=
  minNbr G A B h a₁ < minNbr G A B h a₂ ∧ maxNbr G A B h a₁ < maxNbr G A B h a₂

private lemma isBiconvexSOrdering_iff_forall_intervalLt {V : Type*} {G : SimpleGraph V}
    {A B : Set V} [Fintype B] [LinearOrder B] (h : ∀ a : A, ∃ b : B, G.Adj a.val b.val)
    (ordA : LinearOrder A) (hG : @IsBiconvexOrdering V G A B ordA ‹LinearOrder B›) :
    @IsBiconvexSOrdering V G A B ordA ‹LinearOrder B› ↔
      ∀ ⦃a₁ a₂ : A⦄, IntervalLt G A B h a₁ a₂ → ordA.lt a₁ a₂ := by
  let _ := ordA
  rw [isBiconvexSOrdering_iff]
  refine ⟨fun ⟨_, hcross⟩ a₁ a₂ hlt ↦ ?_, fun hlt ↦ ⟨hG, ?_⟩⟩
  · have hne : a₁ ≠ a₂ := fun heq ↦ ne_of_lt hlt.1 (congrArg _ heq)
    rcases lt_or_gt_of_ne hne with h12 | h21
    · exact h12
    · have h12B : minNbr G A B h a₁ < maxNbr G A B h a₂ :=
        lt_of_lt_of_le hlt.1 (minNbr_le_maxNbr h a₂)
      rcases hcross h21 h12B (adj_maxNbr h a₂) (adj_minNbr h a₁) with hbad | hbad
      · exact False.elim (lt_irrefl _ (lt_of_lt_of_le hlt.1 (minNbr_le_of_adj h hbad)))
      · exact False.elim (lt_irrefl _ (lt_of_le_of_lt (le_maxNbr_of_adj h hbad) hlt.2))
  · intro a₁ a₂ b₁ b₂ ha hb h12 h21
    by_contra hnone
    push Not at hnone
    have hb1 : b₁ < minNbr G A B h a₁ := by
      rcases lt_trichotomy b₁ (minNbr G A B h a₁) with hlt' | heq | hgt
      · exact hlt'
      · exact False.elim (hnone.1 (heq ▸ adj_minNbr h a₁))
      · exact False.elim (hnone.1 (adj_of_minNbr_le_le_maxNbr hG h hgt.le
          (le_trans hb.le (le_maxNbr_of_adj h h12))))
    have hb2 : maxNbr G A B h a₂ < b₂ := by
      rcases lt_trichotomy (maxNbr G A B h a₂) b₂ with hlt' | heq | hgt
      · exact hlt'
      · exact False.elim (hnone.2 (heq ▸ adj_maxNbr h a₂))
      · exact False.elim (hnone.2 (adj_of_minNbr_le_le_maxNbr hG h
          (le_trans (minNbr_le_of_adj h h21) hb.le) hgt.le))
    have h21_iv : IntervalLt G A B h a₂ a₁ :=
      ⟨lt_of_le_of_lt (minNbr_le_of_adj h h21) hb1, lt_of_lt_of_le hb2 (le_maxNbr_of_adj h h12)⟩
    exact lt_asymm ha (hlt h21_iv)

/-! ### 2. Unsplit Intervals, Minimal-Unsplit Expansion, and the Prime Case -/

private def IsUnsplit {V : Type*} (G : SimpleGraph V) (A B : Set V) [LinearOrder A]
    (L R : A) : Prop :=
  ∀ b : B,
    (∀ a : A, L ≤ a → a ≤ R → ¬ G.Adj a.val b.val) ∨
    (∀ a : A, L ≤ a → a ≤ R → G.Adj a.val b.val) ∨
    (∀ a : A, a < L ∨ R < a → ¬ G.Adj a.val b.val)

private lemma exists_isUnsplit_of_intervalLt_rev {V : Type*} {G : SimpleGraph V}
    {A B : Set V} [Finite A] [Fintype B] [LinearOrder A] [LinearOrder B]
    (hG : G.IsBiconvexOrdering A B) (h : ∀ a : A, ∃ b : B, G.Adj a.val b.val)
    {u v : A} (huv : u < v) (hvu : IntervalLt G A B h v u) :
    ∃ L R : A, L ≤ u ∧ v ≤ R ∧ IsUnsplit G A B L R ∧ IntervalLt G A B h R L := by
  classical
  let _ : Fintype A := Fintype.ofFinite A
  let S : Finset (A × A) := Finset.univ.filter fun p : A × A ↦
    p.1 ≤ u ∧ v ≤ p.2 ∧ IntervalLt G A B h p.2 p.1
  have hS : S.Nonempty := ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, le_rfl, hvu⟩⟩
  let w : A × A → ℕ := fun p ↦ (Finset.univ.filter fun a : A ↦ p.1 ≤ a ∧ a ≤ p.2).card
  obtain ⟨p, hp_mem, hp_max⟩ := Finset.exists_max_image S w hS
  rcases p with ⟨L, R⟩
  obtain ⟨hLu, hvR, hRL_iv⟩ := (Finset.mem_filter.mp hp_mem).2
  have hLR : L < R := lt_of_le_of_lt hLu (lt_of_lt_of_le huv hvR)
  refine ⟨L, R, hLu, hvR, ?_, hRL_iv⟩
  by_contra hsplit
  simp only [IsUnsplit, not_forall, not_or, not_not] at hsplit
  obtain ⟨b, ⟨a₁, ha₁L, ha₁R, ha₁⟩, ⟨a₂, ha₂L, ha₂R, ha₂⟩, ⟨a₃, ha₃_out, ha₃⟩⟩ := hsplit
  have hnot_both : ¬ (G.Adj L.val b.val ∧ G.Adj R.val b.val) := fun ⟨hLb, hRb⟩ ↦
    ha₂ (hG.adj_of_le_of_le_left ha₂L ha₂R hLb hRb)
  rcases ha₃_out with ha₃L | hRa₃
  · have hLb : G.Adj L.val b.val := hG.adj_of_le_of_le_left ha₃L.le ha₁L ha₃ ha₁
    have hRb : ¬ G.Adj R.val b.val := fun hR ↦ hnot_both ⟨hLb, hR⟩
    have hlRb : minNbr G A B h R < b := lt_of_lt_of_le hRL_iv.1 (minNbr_le_of_adj h hLb)
    have hrRb : maxNbr G A B h R < b := by
      rcases lt_trichotomy (maxNbr G A B h R) b with hlt | heq | hgt
      · exact hlt
      · exact False.elim (hRb (heq ▸ adj_maxNbr h R))
      · exact False.elim (hRb (adj_of_minNbr_le_le_maxNbr hG h hlRb.le hgt.le))
    have hlRa₃ : minNbr G A B h R < minNbr G A B h a₃ := by
      by_contra hle
      push Not at hle
      have ha₃_lR : G.Adj a₃.val (minNbr G A B h R).val :=
        adj_of_minNbr_le_le_maxNbr hG h hle
          (le_trans (minNbr_le_maxNbr h R) (le_trans hrRb.le (le_maxNbr_of_adj h ha₃)))
      have hL_lR : G.Adj L.val (minNbr G A B h R).val :=
        hG.adj_of_lt_of_lt_left ha₃L hLR ha₃_lR (adj_minNbr h R)
      exact lt_irrefl _ (lt_of_lt_of_le hRL_iv.1 (minNbr_le_of_adj h hL_lR))
    have hmem : (a₃, R) ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, le_trans ha₃L.le hLu, hvR,
        ⟨hlRa₃, lt_of_lt_of_le hrRb (le_maxNbr_of_adj h ha₃)⟩⟩
    have hlt_w : w (L, R) < w (a₃, R) := by
      refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.mpr
        ⟨a₃, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, le_trans ha₃L.le hLR.le⟩,
          fun hm ↦ lt_irrefl a₃ (lt_of_lt_of_le ha₃L (Finset.mem_filter.mp hm).2.1)⟩)
      intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      exact ⟨le_trans ha₃L.le ha.1, ha.2⟩
    exact lt_irrefl _ (lt_of_lt_of_le hlt_w (hp_max (a₃, R) hmem))
  · have hRb : G.Adj R.val b.val := hG.adj_of_le_of_le_left ha₁R hRa₃.le ha₁ ha₃
    have hLb : ¬ G.Adj L.val b.val := fun hL ↦ hnot_both ⟨hL, hRb⟩
    have hbrL : b < maxNbr G A B h L := lt_of_le_of_lt (le_maxNbr_of_adj h hRb) hRL_iv.2
    have hblL : b < minNbr G A B h L := by
      rcases lt_trichotomy b (minNbr G A B h L) with hlt | heq | hgt
      · exact hlt
      · exact False.elim (hLb (heq ▸ adj_minNbr h L))
      · exact False.elim (hLb (adj_of_minNbr_le_le_maxNbr hG h hgt.le hbrL.le))
    have hr_lt : maxNbr G A B h a₃ < maxNbr G A B h L := by
      by_contra hle
      push Not at hle
      have ha₃_rL : G.Adj a₃.val (maxNbr G A B h L).val :=
        adj_of_minNbr_le_le_maxNbr hG h
          (le_trans (minNbr_le_of_adj h ha₃) (le_trans hblL.le (minNbr_le_maxNbr h L))) hle
      have hR_rL : G.Adj R.val (maxNbr G A B h L).val :=
        hG.adj_of_lt_of_lt_left hLR hRa₃ (adj_maxNbr h L) ha₃_rL
      exact lt_irrefl _ (lt_of_le_of_lt (le_maxNbr_of_adj h hR_rL) hRL_iv.2)
    have hmem : (L, a₃) ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hLu, le_trans hvR hRa₃.le,
        ⟨lt_of_le_of_lt (minNbr_le_of_adj h ha₃) hblL, hr_lt⟩⟩
    have hlt_w : w (L, R) < w (L, a₃) := by
      refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.mpr
        ⟨a₃, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_trans hLR.le hRa₃.le, le_rfl⟩,
          fun hm ↦ lt_irrefl a₃ (lt_of_le_of_lt (Finset.mem_filter.mp hm).2.2 hRa₃)⟩)
      intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      exact ⟨ha.1, le_trans ha.2 hRa₃.le⟩
    exact lt_irrefl _ (lt_of_lt_of_le hlt_w (hp_max (L, a₃) hmem))

private lemma exists_isUnsplit_of_intervalLt_fwd {V : Type*} {G : SimpleGraph V}
    {A B : Set V} [Finite A] [Fintype B] [LinearOrder A] [LinearOrder B]
    (hG : G.IsBiconvexOrdering A B) (h : ∀ a : A, ∃ b : B, G.Adj a.val b.val)
    {u v : A} (huv : u < v) (huv_iv : IntervalLt G A B h u v) :
    ∃ L R : A, L ≤ u ∧ v ≤ R ∧ IsUnsplit G A B L R ∧ IntervalLt G A B h L R := by
  obtain ⟨R, L, hvR, hLu, hUnsplit_dual, hLR_iv⟩ :=
    @exists_isUnsplit_of_intervalLt_rev V G A B _ _ (dualLinearOrder A) _
      hG.dual_left h v u (dualLinearOrder_lt_iff.mpr huv) huv_iv
  refine ⟨L, R, dualLinearOrder_le_iff.mp hLu, dualLinearOrder_le_iff.mp hvR, ?_, hLR_iv⟩
  intro b
  rcases hUnsplit_dual b with h1 | h2 | h3
  · exact Or.inl fun a haL haR ↦
      h1 a (dualLinearOrder_le_iff.mpr haR) (dualLinearOrder_le_iff.mpr haL)
  · exact Or.inr (Or.inl fun a haL haR ↦
      h2 a (dualLinearOrder_le_iff.mpr haR) (dualLinearOrder_le_iff.mpr haL))
  · exact Or.inr (Or.inr fun a ha_out ↦
      h3 a (ha_out.elim (fun hL ↦ Or.inr (dualLinearOrder_lt_iff.mpr hL))
        (fun hR ↦ Or.inl (dualLinearOrder_lt_iff.mpr hR))))

private lemma exists_left_linearOrder_prime {V : Type*} {G : SimpleGraph V} {A B : Set V}
    [Finite A] [Finite B] [LinearOrder A] [LinearOrder B] (hG : G.IsBiconvexOrdering A B)
    (h : ∀ a : A, ∃ b : B, G.Adj a.val b.val)
    (hNoProper : ¬ ∃ L R : A, L < R ∧ IsUnsplit G A B L R ∧
      ¬ (IsLeast (Set.univ : Set A) L ∧ IsGreatest (Set.univ : Set A) R)) :
    ∃ (_ : LinearOrder A), G.IsBiconvexSOrdering A B := by
  classical
  let _ : Fintype A := Fintype.ofFinite A
  let _ : Fintype B := Fintype.ofFinite B
  by_cases hinv : ∃ u v : A, u < v ∧ IntervalLt G A B h v u
  · obtain ⟨u, v, huv, hvu⟩ := hinv
    obtain ⟨L, R, hLu, hvR, hUnsplit, hRL_iv⟩ :=
      exists_isUnsplit_of_intervalLt_rev hG h huv hvu
    have hLR : L < R := lt_of_le_of_lt hLu (lt_of_lt_of_le huv hvR)
    have hExt : IsLeast (Set.univ : Set A) L ∧ IsGreatest (Set.univ : Set A) R := by
      by_contra hnot; exact hNoProper ⟨L, R, hLR, hUnsplit, hnot⟩
    refine ⟨dualLinearOrder A, (isBiconvexSOrdering_iff_forall_intervalLt h (dualLinearOrder A)
      hG.dual_left).mpr fun a₁ a₂ h12 ↦ ?_⟩
    rw [dualLinearOrder_lt_iff]
    have hne : a₁ ≠ a₂ := fun heq ↦ ne_of_lt h12.1 (congrArg _ heq)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨L', R', hLa₁, ha₂R, hUnsplit', hLR'_iv⟩ :=
        exists_isUnsplit_of_intervalLt_fwd hG h hlt h12
      have hLR' : L' < R' := lt_of_le_of_lt hLa₁ (lt_of_lt_of_le hlt ha₂R)
      have hExt' : IsLeast (Set.univ : Set A) L' ∧ IsGreatest (Set.univ : Set A) R' := by
        by_contra hnot; exact hNoProper ⟨L', R', hLR', hUnsplit', hnot⟩
      have hLL' : L' = L := le_antisymm (hExt'.1.2 (Set.mem_univ L)) (hExt.1.2 (Set.mem_univ L'))
      have hRR' : R' = R := le_antisymm (hExt.2.2 (Set.mem_univ R')) (hExt'.2.2 (Set.mem_univ R))
      rw [hLL', hRR'] at hLR'_iv
      exact False.elim (lt_asymm hRL_iv.1 hLR'_iv.1)
    · exact hgt
  · push Not at hinv
    refine ⟨‹LinearOrder A›, (isBiconvexSOrdering_iff_forall_intervalLt h ‹LinearOrder A›
      hG).mpr fun a₁ a₂ h12 ↦ ?_⟩
    have hne : a₁ ≠ a₂ := fun heq ↦ ne_of_lt h12.1 (congrArg _ heq)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hlt
    · exact False.elim (hinv a₂ a₁ hgt h12)

/-! ### 3. Quotient Contraction by a Proper Unsplit Interval -/

private lemma exists_common_adj_of_isUnsplit {V : Type*} {G : SimpleGraph V} {A B : Set V}
    [LinearOrder A] [LinearOrder B] (hG : G.IsBiconvexOrdering A B) (hconn : G.Connected)
    {L R : A} (hLR : L < R) (hUnsplit : IsUnsplit G A B L R)
    (hNotAll : ¬ (IsLeast (Set.univ : Set A) L ∧ IsGreatest (Set.univ : Set A) R)) :
    ∃ b : B, ∀ a ∈ Set.Icc L R, G.Adj a.val b.val := by
  classical
  let I : Set A := Set.Icc L R
  have hL : L ∈ I := ⟨le_rfl, hLR.le⟩
  have ha₀ : ∃ a₀ : A, a₀ ∉ I := by
    by_contra hnone
    push Not at hnone
    exact hNotAll ⟨⟨Set.mem_univ L, fun a _ ↦ (hnone a).1⟩,
      ⟨Set.mem_univ R, fun a _ ↦ (hnone a).2⟩⟩
  obtain ⟨a₀, ha₀_out⟩ := ha₀
  by_contra hnoBI
  push Not at hnoBI
  let T : Set V := {v : V | (∃ a ∈ I, a.val = v) ∨ ∃ b : B, b.val = v ∧ ∃ a ∈ I, G.Adj a.val b.val}
  have hT_closed : ∀ {u v : V}, u ∈ T → G.Adj u v → v ∈ T := by
    intro u v hu huv
    rcases hu with ⟨a, haI, rfl⟩ | ⟨b, rfl, a, haI, hab⟩
    · have hvB : v ∈ B := hG.1.mem_of_mem_adj a.property huv
      exact Or.inr ⟨⟨v, hvB⟩, rfl, a, haI, huv⟩
    · have hvA : v ∈ A := hG.1.mem_of_mem_adj' b.property huv.symm
      let a' : A := ⟨v, hvA⟩
      by_cases ha'I : a' ∈ I
      · exact Or.inl ⟨a', ha'I, rfl⟩
      · rcases hUnsplit b with hdisj | hfull | hout
        · exact False.elim (hdisj a haI.1 haI.2 hab)
        · obtain ⟨a₂, ha₂I, ha₂_not⟩ := hnoBI b
          exact False.elim (ha₂_not (hfull a₂ ha₂I.1 ha₂I.2))
        · have ha'_out : a' < L ∨ R < a' := by
            rcases lt_or_ge a' L with h1 | h1
            · exact Or.inl h1
            · exact Or.inr (lt_of_not_ge fun h2 ↦ ha'I ⟨h1, h2⟩)
          exact False.elim (hout a' ha'_out huv.symm)
  have walk_closed : ∀ {x y : V} (_ : G.Walk x y), x ∈ T → y ∈ T := by
    intro x y p
    induction p with
    | nil => exact id
    | @cons _ _ _ hxy _ ih => exact fun hx ↦ ih (hT_closed hx hxy)
  obtain ⟨p⟩ := hconn.preconnected L.val a₀.val
  have ha₀T : a₀.val ∈ T := walk_closed p (Or.inl ⟨L, hL, rfl⟩)
  rcases ha₀T with ⟨a, haI, haeq⟩ | ⟨b, hbeq, _⟩
  · exact ha₀_out (Subtype.ext haeq ▸ haI)
  · exact Set.disjoint_left.mp hG.disjoint a₀.property (hbeq ▸ b.property)

private def outSet {V : Type*} (A B : Set V) (I : Set A) (L : A) : Set V :=
  B ∪ {v : V | ∃ a : A, a.val = v ∧ (a ∉ I ∨ a = L)}

private noncomputable def outProj {V : Type*} {G : SimpleGraph V} {A B : Set V}
    [LinearOrder A] [LinearOrder B] (hG : G.IsBiconvexOrdering A B) (I : Set A) (L : A)
    (v : V) : outSet A B I L :=
  let _ := Classical.propDecidable
  if hvB : v ∈ B then ⟨v, Or.inl hvB⟩
  else
    let hvA : v ∈ A := (Set.eq_univ_iff_forall.mp hG.union_eq_univ v).resolve_right hvB
    if hI : (⟨v, hvA⟩ : A) ∈ I then ⟨L.val, Or.inr ⟨L, rfl, Or.inr rfl⟩⟩
    else ⟨v, Or.inr ⟨⟨v, hvA⟩, rfl, Or.inl hI⟩⟩

private lemma outProj_self {V : Type*} {G : SimpleGraph V} {A B : Set V}
    [LinearOrder A] [LinearOrder B] (hG : G.IsBiconvexOrdering A B) (I : Set A) (L : A)
    (hL : L ∈ I) (x : outSet A B I L) : outProj hG I L x.val = x := by
  classical
  rcases x with ⟨v, hv⟩
  rcases hv with hvB | ⟨a, rfl, ha⟩
  · simp [outProj, hvB]
  · have haB : a.val ∉ B := fun hB ↦ Set.disjoint_left.mp hG.disjoint a.property hB
    simp only [outProj, haB, ↓reduceDIte]
    rcases ha with ha_out | rfl
    · simp only [Subtype.coe_eta, ha_out, ↓reduceDIte]
    · simp only [Subtype.coe_eta, hL, ↓reduceDIte]

private lemma outProj_mem_B {V : Type*} {G : SimpleGraph V} {A B : Set V}
    [LinearOrder A] [LinearOrder B] (hG : G.IsBiconvexOrdering A B) (I : Set A) (L : A)
    (b : B) : outProj hG I L b.val = ⟨b.val, Or.inl b.property⟩ := by
  classical
  simp [outProj, b.property]

private lemma outProj_mem_I {V : Type*} {G : SimpleGraph V} {A B : Set V}
    [LinearOrder A] [LinearOrder B] (hG : G.IsBiconvexOrdering A B) (I : Set A) (L : A)
    {a : A} (ha : a ∈ I) :
    outProj hG I L a.val = ⟨L.val, Or.inr ⟨L, rfl, Or.inr rfl⟩⟩ := by
  classical
  have haB : a.val ∉ B := fun hB ↦ Set.disjoint_left.mp hG.disjoint a.property hB
  simp [outProj, haB, ha]

private lemma outProj_not_mem_I {V : Type*} {G : SimpleGraph V} {A B : Set V}
    [LinearOrder A] [LinearOrder B] (hG : G.IsBiconvexOrdering A B) (I : Set A) (L : A)
    {a : A} (ha : a ∉ I) :
    outProj hG I L a.val = ⟨a.val, Or.inr ⟨a, rfl, Or.inl ha⟩⟩ := by
  classical
  have haB : a.val ∉ B := fun hB ↦ Set.disjoint_left.mp hG.disjoint a.property hB
  simp [outProj, haB, ha]

private lemma outProj_mem_A_iff {V : Type*} {G : SimpleGraph V} {A B : Set V}
    [LinearOrder A] [LinearOrder B] (hG : G.IsBiconvexOrdering A B) (I : Set A) (L : A)
    (z : V) : (outProj hG I L z).val ∈ A ↔ z ∈ A := by
  classical
  by_cases hzB : z ∈ B
  · simp only [outProj, hzB, ↓reduceDIte]
  · have hzA := (Set.eq_univ_iff_forall.mp hG.union_eq_univ z).resolve_right hzB
    simp only [outProj, hzB, ↓reduceDIte]
    split_ifs <;> simp only [hzA, L.property]

private lemma outProj_mem_B_iff {V : Type*} {G : SimpleGraph V} {A B : Set V}
    [LinearOrder A] [LinearOrder B] (hG : G.IsBiconvexOrdering A B) (I : Set A) (L : A)
    (z : V) : (outProj hG I L z).val ∈ B ↔ z ∈ B := by
  classical
  by_cases hzB : z ∈ B
  · simp only [outProj, hzB, ↓reduceDIte]
  · simp only [outProj, hzB, ↓reduceDIte]
    have hLB : L.val ∉ B := Set.disjoint_left.mp hG.disjoint L.property
    split_ifs <;> simp only [hLB, hzB]

private def outGraph {V : Type*} {G : SimpleGraph V} {A B : Set V}
    [LinearOrder A] [LinearOrder B] (hG : G.IsBiconvexOrdering A B) (I : Set A) (L : A) :
    SimpleGraph (outSet A B I L) where
  Adj x y := x ≠ y ∧ ∃ u v : V, outProj hG I L u = x ∧ outProj hG I L v = y ∧ G.Adj u v
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, let ⟨u, v, hu, hv, huv⟩ := h.2; ⟨v, u, hv, hu, huv.symm⟩⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private lemma outProj_hom_adj {V : Type*} {G : SimpleGraph V} {A B : Set V}
    [LinearOrder A] [LinearOrder B] (hG : G.IsBiconvexOrdering A B) (I : Set A) (L : A)
    {u v : V} (huv : G.Adj u v) :
    (outGraph hG I L).Adj (outProj hG I L u) (outProj hG I L v) := by
  refine ⟨?_, u, v, rfl, rfl, huv⟩
  intro heq
  have hmem : u ∈ A ↔ v ∈ A := by
    rw [← outProj_mem_A_iff hG I L u, ← outProj_mem_A_iff hG I L v, heq]
  rcases hG.1.mem_of_adj huv with ⟨huA, hvB⟩ | ⟨huB, hvA⟩
  · exact Set.disjoint_left.mp hG.disjoint (hmem.mp huA) hvB
  · exact Set.disjoint_left.mp hG.disjoint (hmem.mpr hvA) huB

private lemma outGraph_connected {V : Type*} {G : SimpleGraph V} {A B : Set V}
    [LinearOrder A] [LinearOrder B] (hG : G.IsBiconvexOrdering A B) (hconn : G.Connected)
    (I : Set A) (L : A) (hL : L ∈ I) : (outGraph hG I L).Connected := by
  let f : G →g outGraph hG I L := ⟨outProj hG I L, fun hadj ↦ outProj_hom_adj hG I L hadj⟩
  have : Nonempty (outSet A B I L) := ⟨outProj hG I L L.val⟩
  refine ⟨fun x y ↦ ?_⟩
  obtain ⟨p⟩ := hconn.preconnected x.val y.val
  exact ⟨(p.map f).copy (outProj_self hG I L hL x) (outProj_self hG I L hL y)⟩

private lemma outGraph_adj_iff {V : Type*} {G : SimpleGraph V} {A B : Set V}
    [LinearOrder A] [LinearOrder B] (hG : G.IsBiconvexOrdering A B) (I : Set A) (L : A)
    (hL : L ∈ I) (x : {x : outSet A B I L | x.val ∈ A}) (y : {y : outSet A B I L | y.val ∈ B}) :
    (outGraph hG I L).Adj x.val y.val ↔
      @ite Prop (x.val.val = L.val) (Classical.propDecidable _)
        (∃ a ∈ I, G.Adj a.val y.val.val) (G.Adj x.val.val y.val.val) := by
  classical
  have hx_cases : ∃ ax : A, ax.val = x.val.val ∧ (ax ∉ I ∨ ax = L) := by
    rcases x.val.property with hxB | hA
    · exact False.elim (Set.disjoint_left.mp hG.disjoint x.property hxB)
    · exact hA
  rcases hx_cases with ⟨ax, hax_eq, hax_out⟩
  constructor
  · rintro ⟨_, u, v, hu, hv, huv⟩
    have hv_eq : v = y.val.val := by
      by_cases hvB : v ∈ B
      · exact (congrArg (fun z : outSet A B I L ↦ z.val)
          (hv.symm.trans (outProj_mem_B hG I L ⟨v, hvB⟩))).symm
      · have hv_inA : (outProj hG I L v).val ∈ A :=
          (outProj_mem_A_iff hG I L v).mpr
            ((Set.eq_univ_iff_forall.mp hG.union_eq_univ v).resolve_right hvB)
        exact False.elim (Set.disjoint_left.mp hG.disjoint (hv ▸ hv_inA) y.property)
    subst hv_eq
    have huA : u ∈ A := hG.1.mem_of_mem_adj' y.property huv
    let au : A := ⟨u, huA⟩
    by_cases hauI : au ∈ I
    · have hxuL : x.val.val = L.val :=
        congrArg (fun z : outSet A B I L ↦ z.val) (hu.symm.trans (outProj_mem_I hG I L hauI))
      simp only [hxuL, ↓reduceIte]
      exact ⟨au, hauI, huv⟩
    · have hxu : x.val.val = u :=
        congrArg (fun z : outSet A B I L ↦ z.val) (hu.symm.trans (outProj_not_mem_I hG I L hauI))
      split_ifs with hL_eq
      · have haxL : ax = L := Subtype.ext (hax_eq.trans hL_eq)
        have hau_eq : au = L := haxL ▸ Subtype.ext (hxu.symm.trans hax_eq.symm)
        exact False.elim (hauI (hau_eq ▸ hL))
      · exact hxu ▸ huv
  · intro hcond
    split_ifs at hcond with hL_eq
    · obtain ⟨a, haI, ha_adj⟩ := hcond
      have hproj_a : outProj hG I L a.val = x.val := by
        rw [outProj_mem_I hG I L haI]
        exact Subtype.ext hL_eq.symm
      refine ⟨fun heq ↦ Set.disjoint_left.mp hG.disjoint x.property (heq ▸ y.property),
        a.val, y.val.val, hproj_a, outProj_mem_B hG I L ⟨y.val.val, y.property⟩, ha_adj⟩
    · have hax_notI : ax ∉ I := hax_out.resolve_right fun heq ↦
        hL_eq (hax_eq.symm.trans (congrArg Subtype.val heq))
      have hproj_ax : outProj hG I L ax.val = x.val := by
        rw [outProj_not_mem_I hG I L hax_notI]
        exact Subtype.ext hax_eq
      refine ⟨fun heq ↦ Set.disjoint_left.mp hG.disjoint x.property (heq ▸ y.property),
        ax.val, y.val.val, hproj_ax, outProj_mem_B hG I L ⟨y.val.val, y.property⟩, hax_eq.symm ▸
            hcond⟩

private noncomputable abbrev outOrderA {V : Type*} (A B : Set V) [LinearOrder A]
    (I : Set A) (L : A) : LinearOrder {x : outSet A B I L | x.val ∈ A} :=
  LinearOrder.lift' (fun x : {x : outSet A B I L | x.val ∈ A} ↦ (⟨x.val.val, x.property⟩ : A))
    (fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (fun a : A ↦ a.val) h)))

private noncomputable abbrev outOrderB {V : Type*} (A B : Set V) [LinearOrder B]
    (I : Set A) (L : A) : LinearOrder {y : outSet A B I L | y.val ∈ B} :=
  LinearOrder.lift' (fun y : {y : outSet A B I L | y.val ∈ B} ↦ (⟨y.val.val, y.property⟩ : B))
    (fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (fun b : B ↦ b.val) h)))

private lemma outGraph_isBiconvexOrdering {V : Type*} {G : SimpleGraph V} {A B : Set V}
    [LinearOrder A] [LinearOrder B] (hG : G.IsBiconvexOrdering A B) {L R : A}
    (hLR : L < R) (hBI : ∃ b : B, ∀ a ∈ Set.Icc L R, G.Adj a.val b.val) :
    @IsBiconvexOrdering (outSet A B (Set.Icc L R) L)
      (outGraph hG (Set.Icc L R) L)
      {x | x.val ∈ A} {y | y.val ∈ B}
      (outOrderA A B (Set.Icc L R) L) (outOrderB A B (Set.Icc L R) L) := by
  classical
  let I : Set A := Set.Icc L R
  have hL : L ∈ I := ⟨le_rfl, hLR.le⟩
  let _ := outOrderA A B I L
  let _ := outOrderB A B I L
  refine ⟨⟨Set.disjoint_left.mpr fun x hxA hxB ↦ Set.disjoint_left.mp hG.disjoint hxA hxB,
    ?_⟩, ?_, ?_, ?_⟩
  · rintro x y ⟨_, u, v, hu, hv, huv⟩
    rcases hG.1.mem_of_adj huv with ⟨huA, hvB⟩ | ⟨huB, hvA⟩
    · exact Or.inl ⟨hu ▸ (outProj_mem_A_iff hG I L u).mpr huA,
        hv ▸ (outProj_mem_B_iff hG I L v).mpr hvB⟩
    · exact Or.inr ⟨hu ▸ (outProj_mem_B_iff hG I L u).mpr huB,
        hv ▸ (outProj_mem_A_iff hG I L v).mpr hvA⟩
  · exact Set.eq_univ_iff_forall.mpr fun x ↦ Set.eq_univ_iff_forall.mp hG.union_eq_univ x.val
  · intro b hbB
    refine ⟨fun a₁ ha₁ a₃ ha₃ a₂ ⟨h12, h23⟩ ↦ ?_⟩
    let b' : {y : outSet A B I L | y.val ∈ B} := ⟨b, hbB⟩
    change (outGraph hG I L).Adj a₁.val b'.val at ha₁
    change (outGraph hG I L).Adj a₃.val b'.val at ha₃
    change (outGraph hG I L).Adj a₂.val b'.val
    rw [outGraph_adj_iff hG I L hL] at ha₁ ha₃ ⊢
    let x₁ : A := ⟨a₁.val.val, a₁.property⟩
    let x₂ : A := ⟨a₂.val.val, a₂.property⟩
    let x₃ : A := ⟨a₃.val.val, a₃.property⟩
    have hx12 : x₁ ≤ x₂ := h12
    have hx23 : x₂ ≤ x₃ := h23
    have hx_notI (a : {x : outSet A B I L | x.val ∈ A}) (hne : a.val.val ≠ L.val) :
        (⟨a.val.val, a.property⟩ : A) ∉ I := by
      rcases a.val.property with hB | ⟨ax, hax_eq, hax_out⟩
      · exact False.elim (Set.disjoint_left.mp hG.disjoint a.property hB)
      · have hax_eq' : ax = ⟨a.val.val, a.property⟩ := Subtype.ext hax_eq
        rw [← hax_eq']
        exact hax_out.resolve_right fun heq ↦ hne (hax_eq.symm.trans (congrArg Subtype.val heq))
    by_cases h2L : a₂.val.val = L.val
    · simp only [h2L, ↓reduceIte]
      by_cases h1L : a₁.val.val = L.val
      · simp only [h1L, ↓reduceIte] at ha₁; exact ha₁
      · by_cases h3L : a₃.val.val = L.val
        · simp only [h3L, ↓reduceIte] at ha₃; exact ha₃
        · simp only [h1L, h3L, ↓reduceIte] at ha₁ ha₃
          have hx2_eq : x₂ = L := Subtype.ext h2L
          rw [hx2_eq] at hx12 hx23
          exact ⟨L, hL, hG.adj_of_le_of_le_left hx12 hx23 ha₁ ha₃⟩
    · simp only [h2L, ↓reduceIte]
      have hx2_out : x₂ ∉ I := hx_notI a₂ h2L
      have ha₁' : ∃ u₁ : A, u₁ ≤ x₂ ∧ G.Adj u₁.val b'.val.val := by
        by_cases h1L : a₁.val.val = L.val
        · simp only [h1L, ↓reduceIte] at ha₁
          obtain ⟨u₁, hu₁I, hu₁_adj⟩ := ha₁
          have hx1_eq : x₁ = L := Subtype.ext h1L
          have hx1L : L < x₂ := lt_of_le_of_ne (hx1_eq ▸ hx12)
            fun heq ↦ h2L (congrArg Subtype.val heq).symm
          have hRx2 : R < x₂ := lt_of_not_ge fun hle ↦ hx2_out ⟨hx1L.le, hle⟩
          exact ⟨u₁, le_trans hu₁I.2 hRx2.le, hu₁_adj⟩
        · simp only [h1L, ↓reduceIte] at ha₁; exact ⟨x₁, hx12, ha₁⟩
      have ha₃' : ∃ u₃ : A, x₂ ≤ u₃ ∧ G.Adj u₃.val b'.val.val := by
        by_cases h3L : a₃.val.val = L.val
        · simp only [h3L, ↓reduceIte] at ha₃
          obtain ⟨u₃, hu₃I, hu₃_adj⟩ := ha₃
          have hx3_eq : x₃ = L := Subtype.ext h3L
          have hx2L : x₂ < L := lt_of_le_of_ne (hx3_eq ▸ hx23)
            fun heq ↦ h2L (congrArg Subtype.val heq)
          exact ⟨u₃, le_trans hx2L.le hu₃I.1, hu₃_adj⟩
        · simp only [h3L, ↓reduceIte] at ha₃; exact ⟨x₃, hx23, ha₃⟩
      obtain ⟨u₁, hu₁x, hu₁_adj⟩ := ha₁'
      obtain ⟨u₃, hxu₃, hu₃_adj⟩ := ha₃'
      exact hG.adj_of_le_of_le_left hu₁x hxu₃ hu₁_adj hu₃_adj
  · intro a haA
    refine ⟨fun b₁ hb₁ b₃ hb₃ b₂ ⟨h12, h23⟩ ↦ ?_⟩
    let a' : {x : outSet A B I L | x.val ∈ A} := ⟨a, haA⟩
    change (outGraph hG I L).Adj a'.val b₁.val at hb₁
    change (outGraph hG I L).Adj a'.val b₃.val at hb₃
    change (outGraph hG I L).Adj a'.val b₂.val
    rw [outGraph_adj_iff hG I L hL] at hb₁ hb₃ ⊢
    by_cases haL : a'.val.val = L.val
    · simp only [haL, ↓reduceIte] at hb₁ hb₃ ⊢
      obtain ⟨u₁, hu₁I, hu₁_adj⟩ := hb₁
      obtain ⟨u₃, hu₃I, hu₃_adj⟩ := hb₃
      obtain ⟨bStar, hbStar⟩ := hBI
      let bStar' : {y : outSet A B I L | y.val ∈ B} :=
          ⟨⟨bStar.val, Or.inl bStar.property⟩, bStar.property⟩
      rcases le_total b₂ bStar' with hle | hge
      · exact ⟨u₁, hu₁I, hG.adj_of_le_of_le_right h12 hle hu₁_adj (hbStar u₁ hu₁I)⟩
      · exact ⟨u₃, hu₃I, hG.adj_of_le_of_le_right hge h23 (hbStar u₃ hu₃I) hu₃_adj⟩
    · simp only [haL, ↓reduceIte] at hb₁ hb₃ ⊢
      exact hG.adj_of_le_of_le_right h12 h23 hb₁ hb₃

/-! ### 4. Inner Interval Decomposition and Order Gluing -/

private structure InnerVert {A : Type*} (I : Set A) where
  val : A
  mem : val ∈ I

private lemma InnerVert.ext {A : Type*} {I : Set A} {x y : InnerVert I} (h : x.val = y.val) :
    x = y := by
  cases x; cases y; cases h; rfl

private lemma not_mem_Icc_iff_lt_or_gt {A : Type*} [LinearOrder A] {L R a : A} :
    a ∉ Set.Icc L R ↔ a < L ∨ R < a := by
  simp only [Set.mem_Icc, not_and_or, not_le]

private lemma card_outA_lt {V : Type*} [Finite V] {G : SimpleGraph V} {A B : Set V}
    [LinearOrder A] [LinearOrder B] (hG : G.IsBiconvexOrdering A B) {L R : A} (hLR : L < R) :
    Nat.card {x : outSet A B (Set.Icc L R) L | x.val ∈ A} < Nat.card A := by
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype A := Fintype.ofFinite A
  let _ : Fintype {x : outSet A B (Set.Icc L R) L | x.val ∈ A} := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  let f : {x : outSet A B (Set.Icc L R) L | x.val ∈ A} → A := fun x ↦ ⟨x.val.val, x.property⟩
  refine Fintype.card_lt_of_injective_of_notMem f
    (fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (fun a : A ↦ a.val) h))) (b := R) ?_
  rintro ⟨⟨⟨v, hv⟩, _⟩, hveq⟩
  have hv_eq : v = R.val := congrArg (fun a : A ↦ a.val) hveq
  rcases hv with hB | ⟨a, ha_eq, ha_out | haL⟩
  · exact Set.disjoint_left.mp hG.disjoint R.property (hv_eq ▸ hB)
  · have haR : a = R := Subtype.ext (ha_eq.trans hv_eq)
    rw [haR] at ha_out
    exact ha_out ⟨hLR.le, le_rfl⟩
  · subst haL
    exact ne_of_lt hLR (Subtype.ext (ha_eq.trans hv_eq))

private lemma glue_biconvexSOrdering {V : Type*} [Finite V] {G : SimpleGraph V} {A B : Set V}
    [Fintype B] [LinearOrder A] [LinearOrder B] (hG : G.IsBiconvexOrdering A B)
    (hAdjA : ∀ a : A, ∃ b : B, G.Adj a.val b.val) {L R : A} (hLR : L < R)
    (hUnsplit : IsUnsplit G A B L R) {bStar : B}
    (hbStar : ∀ a ∈ Set.Icc L R, G.Adj a.val bStar.val)
    (ordAout' : LinearOrder {x : outSet A B (Set.Icc L R) L | x.val ∈ A})
    (hGout_S : @IsBiconvexSOrdering (outSet A B (Set.Icc L R) L)
      (outGraph hG (Set.Icc L R) L) {x | x.val ∈ A} {y | y.val ∈ B}
      ordAout' (outOrderB A B (Set.Icc L R) L))
    (hGout_conn : (outGraph hG (Set.Icc L R) L).Connected)
    (ordI : LinearOrder (InnerVert (Set.Icc L R)))
    (hordI_conv : ∀ b : B, (∃ a ∈ Set.Icc L R, G.Adj a.val b.val) →
      (∃ a ∈ Set.Icc L R, ¬ G.Adj a.val b.val) →
      ∀ a₁ a₂ a₃ : InnerVert (Set.Icc L R), ordI.le a₁ a₂ → ordI.le a₂ a₃ →
        G.Adj a₁.val.val b.val → G.Adj a₃.val.val b.val → G.Adj a₂.val.val b.val)
    (hordI_lt : ∀ a₁ a₂ : InnerVert (Set.Icc L R),
      IntervalLt G A B hAdjA a₁.val a₂.val → ordI.lt a₁ a₂) :
    ∃ (_ : LinearOrder A), G.IsBiconvexSOrdering A B := by
  classical
  let I : Set A := Set.Icc L R
  have hL : L ∈ I := ⟨le_rfl, hLR.le⟩
  let Gout := outGraph hG I L
  let Aout : Set (outSet A B I L) := {x | x.val ∈ A}
  let Bout : Set (outSet A B I L) := {y | y.val ∈ B}
  let _ : Fintype Bout := Fintype.ofFinite Bout
  let instBout : LinearOrder Bout := outOrderB A B I L
  let instAout : LinearOrder Aout := ordAout'
  let instInner : LinearOrder (InnerVert I) := ordI
  let L_out : Aout := ⟨⟨L.val, Or.inr ⟨L, rfl, Or.inr rfl⟩⟩, L.property⟩
  let L_I : InnerVert I := ⟨L, hL⟩
  let glue : A → Aout ×ₗ InnerVert I := fun a ↦
    toLex (⟨outProj hG I L a.val, by
      by_cases haI : a ∈ I
      · rw [outProj_mem_I hG I L haI]; exact L.property
      · rw [outProj_not_mem_I hG I L haI]; exact a.property⟩,
      if haI : a ∈ I then ⟨a, haI⟩ else L_I)
  have hfst_of_mem {a : A} (ha : a ∈ I) : (ofLex (glue a)).1 = L_out :=
    Subtype.ext (outProj_mem_I hG I L ha)
  have hfst_val_notMem {a : A} (ha : a ∉ I) : (ofLex (glue a)).1.val.val = a.val :=
    congrArg (fun z : outSet A B I L ↦ z.val) (outProj_not_mem_I hG I L ha)
  have hfst_ne_notMem {a : A} (ha : a ∉ I) : (ofLex (glue a)).1.val.val ≠ L.val := fun heq ↦
    ha (Subtype.ext ((hfst_val_notMem ha).symm.trans heq) ▸ hL)
  have hglue_inj : Function.Injective glue := by
    intro a₁ a₂ heq
    have hfst := congrArg (fun p : Aout ×ₗ InnerVert I ↦ (ofLex p).1) heq
    have hsnd := congrArg (fun p : Aout ×ₗ InnerVert I ↦ (ofLex p).2) heq
    by_cases h1 : a₁ ∈ I <;> by_cases h2 : a₂ ∈ I
    · simp only [glue, h1, h2, ↓reduceDIte] at hsnd
      exact congrArg InnerVert.val hsnd
    · have h12 := (congrArg (fun x : Aout ↦ x.val.val) (hfst_of_mem h1).symm).trans
        ((congrArg (fun x : Aout ↦ x.val.val) hfst).trans (hfst_val_notMem h2))
      exact False.elim (h2 (Subtype.ext h12.symm ▸ hL))
    · have h12 := (hfst_val_notMem h1).symm.trans
        ((congrArg (fun x : Aout ↦ x.val.val) hfst).trans
          (congrArg (fun x : Aout ↦ x.val.val) (hfst_of_mem h2)))
      exact False.elim (h1 (Subtype.ext h12 ▸ hL))
    · exact Subtype.ext ((hfst_val_notMem h1).symm.trans
        ((congrArg (fun x : Aout ↦ x.val.val) hfst).trans (hfst_val_notMem h2)))
  have hadj_out_of_mem {a : A} (ha : a ∈ I) (y : Bout) :
      Gout.Adj (ofLex (glue a)).1.val y.val ↔ ∃ a' ∈ I, G.Adj a'.val y.val.val := by
    rw [outGraph_adj_iff hG I L hL (ofLex (glue a)).1 y]
    have hL_eq : (ofLex (glue a)).1.val.val = L.val :=
      congrArg (fun x : Aout ↦ x.val.val) (hfst_of_mem ha)
    simp only [hL_eq, ↓reduceIte]
  have hadj_out_of_notMem {a : A} (ha : a ∉ I) (y : Bout) :
      Gout.Adj (ofLex (glue a)).1.val y.val ↔ G.Adj a.val y.val.val := by
    have hne : a.val ≠ L.val := fun heq ↦ ha (Subtype.ext heq ▸ hL)
    rw [outGraph_adj_iff hG I L hL (ofLex (glue a)).1 y, hfst_val_notMem ha]
    simp only [hne, ↓reduceIte]
  have hadj_out_L (y : Bout) : Gout.Adj L_out.val y.val ↔ ∃ a' ∈ I, G.Adj a'.val y.val.val := by
    rw [outGraph_adj_iff hG I L hL L_out y]
    simp only [L_out, ↓reduceIte]
  have h_conv : ∀ b₀ : B, ∀ a₁ a₃ : A, G.Adj a₁.val b₀.val → G.Adj a₃.val b₀.val →
      ∀ a₂ : A, glue a₁ ≤ glue a₂ → glue a₂ ≤ glue a₃ → G.Adj a₂.val b₀.val := by
    intro b₀ a₁ a₃ ha₁ ha₃ a₂ h12 h23
    let b_out : Bout := ⟨⟨b₀.val, Or.inl b₀.property⟩, b₀.property⟩
    by_cases h_strict : (∃ a ∈ I, G.Adj a.val b₀.val) ∧ (∃ a ∈ I, ¬ G.Adj a.val b₀.val)
    · have hnot_out : ∀ a ∉ I, ¬ G.Adj a.val b₀.val := fun a ha_out hab ↦ by
        rcases hUnsplit b₀ with hdisj | hfull | hout
        · obtain ⟨x, hxI, hx⟩ := h_strict.1; exact hdisj x hxI.1 hxI.2 hx
        · obtain ⟨x, hxI, hx⟩ := h_strict.2; exact hx (hfull x hxI.1 hxI.2)
        · exact hout a (not_mem_Icc_iff_lt_or_gt.mp ha_out) hab
      have ha₁I : a₁ ∈ I := by by_contra hnot; exact hnot_out a₁ hnot ha₁
      have ha₃I : a₃ ∈ I := by by_contra hnot; exact hnot_out a₃ hnot ha₃
      have ha₂I : a₂ ∈ I := by
        by_contra hnot
        rcases Prod.Lex.le_iff.mp h12 with hlt1 | ⟨heq1, _⟩
        · rcases Prod.Lex.le_iff.mp h23 with hlt2 | ⟨heq2, _⟩
          · rw [hfst_of_mem ha₁I] at hlt1; rw [hfst_of_mem ha₃I] at hlt2
            exact lt_irrefl _ (lt_trans hlt1 hlt2)
          · have h2_val := (hfst_val_notMem hnot).symm.trans
              (congrArg (fun x : Aout ↦ x.val.val) (heq2.trans (hfst_of_mem ha₃I)))
            exact hnot (Subtype.ext h2_val ▸ hL)
        · have h2_val := (hfst_val_notMem hnot).symm.trans
            (congrArg (fun x : Aout ↦ x.val.val) (heq1.symm.trans (hfst_of_mem ha₁I)))
          exact hnot (Subtype.ext h2_val ▸ hL)
      have ha_le_I {x y : A} (hx : x ∈ I) (hy : y ∈ I) (hxy : glue x ≤ glue y) :
          ordI.le ⟨x, hx⟩ ⟨y, hy⟩ := by
        rcases Prod.Lex.le_iff.mp hxy with hlt' | ⟨_, hle⟩
        · rw [hfst_of_mem hx, hfst_of_mem hy] at hlt'; exact False.elim (lt_irrefl _ hlt')
        · simp only [glue, hx, hy, ↓reduceDIte] at hle; exact hle
      exact hordI_conv b₀ h_strict.1 h_strict.2 ⟨a₁, ha₁I⟩ ⟨a₂, ha₂I⟩ ⟨a₃, ha₃I⟩
        (ha_le_I ha₁I ha₂I h12) (ha_le_I ha₂I ha₃I h23) ha₁ ha₃
    · by_cases ha₂I : a₂ ∈ I
      · by_cases h_full : ∀ a ∈ I, G.Adj a.val b₀.val
        · exact h_full a₂ ha₂I
        · have hnone_I : ∀ a ∈ I, ¬ G.Adj a.val b₀.val := fun a haI hab ↦
            h_strict ⟨⟨a, haI, hab⟩, by push Not at h_full; exact h_full⟩
          have ha₁_notI : a₁ ∉ I := fun h1 ↦ hnone_I a₁ h1 ha₁
          have ha₃_notI : a₃ ∉ I := fun h3 ↦ hnone_I a₃ h3 ha₃
          have h1_adj := (hadj_out_of_notMem ha₁_notI b_out).mpr ha₁
          have h3_adj := (hadj_out_of_notMem ha₃_notI b_out).mpr ha₃
          have h2_adj : Gout.Adj L_out.val b_out.val := by
            rw [← hfst_of_mem ha₂I]
            exact hGout_S.isBiconvexOrdering.adj_of_le_of_le_left
              (Prod.Lex.le_iff.mp h12 |>.elim le_of_lt fun h ↦ h.1.le)
              (Prod.Lex.le_iff.mp h23 |>.elim le_of_lt fun h ↦ h.1.le) h1_adj h3_adj
          obtain ⟨a, haI, ha_adj⟩ := (hadj_out_L b_out).mp h2_adj
          exact False.elim (hnone_I a haI ha_adj)
      · have h_adj_out (a : A) (ha : G.Adj a.val b₀.val) : Gout.Adj (ofLex
          (glue a)).1.val b_out.val := by
          by_cases haI : a ∈ I
          · exact (hadj_out_of_mem haI b_out).mpr ⟨a, haI, ha⟩
          · exact (hadj_out_of_notMem haI b_out).mpr ha
        have h2_adj : Gout.Adj (ofLex (glue a₂)).1.val b_out.val :=
          hGout_S.isBiconvexOrdering.adj_of_le_of_le_left
            (Prod.Lex.le_iff.mp h12 |>.elim le_of_lt fun h ↦ h.1.le)
            (Prod.Lex.le_iff.mp h23 |>.elim le_of_lt fun h ↦ h.1.le)
            (h_adj_out a₁ ha₁) (h_adj_out a₃ ha₃)
        exact (hadj_out_of_notMem ha₂I b_out).mp h2_adj
  have hAdj_out : ∀ a : Aout, ∃ b : Bout, Gout.Adj a.val b.val := fun a ↦
    let ⟨b, hbB, hadj⟩ := hGout_S.isBiconvexOrdering.1.exists_adj_mem_right_of_connected hGout_conn
      ⟨⟨bStar.val, Or.inl bStar.property⟩, bStar.property⟩ a.property
    ⟨⟨b, hbB⟩, hadj⟩
  have hlt_out := (isBiconvexSOrdering_iff_forall_intervalLt hAdj_out instAout
    hGout_S.isBiconvexOrdering).mp hGout_S
  let toB (y : Bout) : B := ⟨y.val.val, y.property⟩
  have h_lt : ∀ a₁ a₂ : A, IntervalLt G A B hAdjA a₁ a₂ → glue a₁ < glue a₂ := by
    intro a₁ a₂ h12
    by_cases h1 : a₁ ∈ I <;> by_cases h2 : a₂ ∈ I
    · refine Prod.Lex.lt_iff.mpr (Or.inr ⟨(hfst_of_mem h1).trans (hfst_of_mem h2).symm, ?_⟩)
      simp only [glue, h1, h2, ↓reduceDIte]
      exact hordI_lt ⟨a₁, h1⟩ ⟨a₂, h2⟩ h12
    · refine Prod.Lex.lt_iff.mpr (Or.inl (hlt_out ⟨?_, ?_⟩))
      · have hb₁_out := (hadj_out_of_mem h1 ⟨⟨(minNbr G A B hAdjA a₁).val,
          Or.inl (minNbr G A B hAdjA a₁).property⟩, (minNbr G A B hAdjA a₁).property⟩).mpr
          ⟨a₁, h1, adj_minNbr hAdjA a₁⟩
        have hmin₂_G : G.Adj a₂.val (toB (minNbr Gout Aout Bout hAdj_out (ofLex
            (glue a₂)).1)).val :=
          (hadj_out_of_notMem h2 _).mp (adj_minNbr hAdj_out (ofLex (glue a₂)).1)
        have h1_le : toB (minNbr Gout Aout Bout hAdj_out (ofLex (glue a₁)).1) ≤
            minNbr G A B hAdjA a₁ :=
          minNbr_le_of_adj hAdj_out hb₁_out
        change toB (minNbr Gout Aout Bout hAdj_out (ofLex (glue a₁)).1) <
          toB (minNbr Gout Aout Bout hAdj_out (ofLex (glue a₂)).1)
        exact lt_of_le_of_lt h1_le (lt_of_lt_of_le h12.1 (minNbr_le_of_adj hAdjA hmin₂_G))
      · obtain ⟨aStar, haStar_I, haStar_adj⟩ :=
          (hadj_out_of_mem h1 _).mp (adj_maxNbr hAdj_out (ofLex (glue a₁)).1)
        let bStar_max : B := toB (maxNbr Gout Aout Bout hAdj_out (ofLex (glue a₁)).1)
        have hmax_le_r2 : bStar_max < maxNbr G A B hAdjA a₂ := by
          by_contra hge; push Not at hge
          let r₂ : B := maxNbr G A B hAdjA a₂
          have hr₂_aStar : G.Adj aStar.val r₂.val := adj_of_minNbr_le_le_maxNbr hG hAdjA
            (le_trans (minNbr_le_of_adj hAdjA (hbStar aStar haStar_I))
              (le_trans (le_maxNbr_of_adj hAdjA (hbStar a₁ h1)) h12.2.le))
            (le_trans hge (le_maxNbr_of_adj hAdjA haStar_adj))
          have hr₂_not_a₁ : ¬ G.Adj a₁.val r₂.val := fun hadj ↦
            lt_irrefl r₂ (lt_of_le_of_lt (le_maxNbr_of_adj hAdjA hadj) h12.2)
          rcases hUnsplit r₂ with hdisj | hfull | hout
          · exact hdisj aStar haStar_I.1 haStar_I.2 hr₂_aStar
          · exact hr₂_not_a₁ (hfull a₁ h1.1 h1.2)
          · exact hout a₂ (not_mem_Icc_iff_lt_or_gt.mp h2) (adj_maxNbr hAdjA a₂)
        have hr₂_out := (hadj_out_of_notMem h2 ⟨⟨(maxNbr G A B hAdjA a₂).val,
          Or.inl (maxNbr G A B hAdjA a₂).property⟩, (maxNbr G A B hAdjA a₂).property⟩).mpr
              (adj_maxNbr hAdjA a₂)
        exact lt_of_lt_of_le hmax_le_r2 (le_maxNbr_of_adj hAdj_out hr₂_out)
    · refine Prod.Lex.lt_iff.mpr (Or.inl (hlt_out ⟨?_, ?_⟩))
      · obtain ⟨aStar, haStar_I, haStar_adj⟩ :=
          (hadj_out_of_mem h2 _).mp (adj_minNbr hAdj_out (ofLex (glue a₂)).1)
        let bStar_min : B := toB (minNbr Gout Aout Bout hAdj_out (ofLex (glue a₂)).1)
        have hl1_lt_min : minNbr G A B hAdjA a₁ < bStar_min := by
          by_contra hge; push Not at hge
          let l₁ : B := minNbr G A B hAdjA a₁
          have hl₁_aStar : G.Adj aStar.val l₁.val := adj_of_minNbr_le_le_maxNbr hG hAdjA
            (le_trans (minNbr_le_of_adj hAdjA haStar_adj) hge)
            (le_trans h12.1.le (le_trans (minNbr_le_of_adj hAdjA (hbStar a₂ h2))
              (le_maxNbr_of_adj hAdjA (hbStar aStar haStar_I))))
          have hl₁_not_a₂ : ¬ G.Adj a₂.val l₁.val := fun hadj ↦
            lt_irrefl l₁ (lt_of_lt_of_le h12.1 (minNbr_le_of_adj hAdjA hadj))
          rcases hUnsplit l₁ with hdisj | hfull | hout
          · exact hdisj aStar haStar_I.1 haStar_I.2 hl₁_aStar
          · exact hl₁_not_a₂ (hfull a₂ h2.1 h2.2)
          · exact hout a₁ (not_mem_Icc_iff_lt_or_gt.mp h1) (adj_minNbr hAdjA a₁)
        have hl₁_out := (hadj_out_of_notMem h1 ⟨⟨(minNbr G A B hAdjA a₁).val,
          Or.inl (minNbr G A B hAdjA a₁).property⟩, (minNbr G A B hAdjA a₁).property⟩).mpr
              (adj_minNbr hAdjA a₁)
        exact lt_of_le_of_lt (minNbr_le_of_adj hAdj_out hl₁_out) hl1_lt_min
      · have hb₂_out := (hadj_out_of_mem h2 ⟨⟨(maxNbr G A B hAdjA a₂).val,
          Or.inl (maxNbr G A B hAdjA a₂).property⟩, (maxNbr G A B hAdjA a₂).property⟩).mpr
          ⟨a₂, h2, adj_maxNbr hAdjA a₂⟩
        have hmax₁_G : G.Adj a₁.val (toB (maxNbr Gout Aout Bout hAdj_out (ofLex
            (glue a₁)).1)).val :=
          (hadj_out_of_notMem h1 _).mp (adj_maxNbr hAdj_out (ofLex (glue a₁)).1)
        have h2_ge : maxNbr G A B hAdjA a₂ ≤
            toB (maxNbr Gout Aout Bout hAdj_out (ofLex (glue a₂)).1) :=
          le_maxNbr_of_adj hAdj_out hb₂_out
        change toB (maxNbr Gout Aout Bout hAdj_out (ofLex (glue a₁)).1) <
          toB (maxNbr Gout Aout Bout hAdj_out (ofLex (glue a₂)).1)
        exact lt_of_lt_of_le (lt_of_le_of_lt (le_maxNbr_of_adj hAdjA hmax₁_G) h12.2) h2_ge
    · refine Prod.Lex.lt_iff.mpr (Or.inl (hlt_out ⟨?_, ?_⟩))
      · have hb₁_out := (hadj_out_of_notMem h1 ⟨⟨(minNbr G A B hAdjA a₁).val,
          Or.inl (minNbr G A B hAdjA a₁).property⟩, (minNbr G A B hAdjA a₁).property⟩).mpr
              (adj_minNbr hAdjA a₁)
        have hmin₂_G : G.Adj a₂.val (toB (minNbr Gout Aout Bout hAdj_out (ofLex
            (glue a₂)).1)).val :=
          (hadj_out_of_notMem h2 _).mp (adj_minNbr hAdj_out (ofLex (glue a₂)).1)
        have h1_le : toB (minNbr Gout Aout Bout hAdj_out (ofLex (glue a₁)).1) ≤
            minNbr G A B hAdjA a₁ :=
          minNbr_le_of_adj hAdj_out hb₁_out
        change toB (minNbr Gout Aout Bout hAdj_out (ofLex (glue a₁)).1) <
          toB (minNbr Gout Aout Bout hAdj_out (ofLex (glue a₂)).1)
        exact lt_of_le_of_lt h1_le (lt_of_lt_of_le h12.1 (minNbr_le_of_adj hAdjA hmin₂_G))
      · have hb₂_out := (hadj_out_of_notMem h2 ⟨⟨(maxNbr G A B hAdjA a₂).val,
          Or.inl (maxNbr G A B hAdjA a₂).property⟩, (maxNbr G A B hAdjA a₂).property⟩).mpr
              (adj_maxNbr hAdjA a₂)
        have hmax₁_G : G.Adj a₁.val (toB (maxNbr Gout Aout Bout hAdj_out (ofLex
            (glue a₁)).1)).val :=
          (hadj_out_of_notMem h1 _).mp (adj_maxNbr hAdj_out (ofLex (glue a₁)).1)
        have h2_ge : maxNbr G A B hAdjA a₂ ≤
            toB (maxNbr Gout Aout Bout hAdj_out (ofLex (glue a₂)).1) :=
          le_maxNbr_of_adj hAdj_out hb₂_out
        change toB (maxNbr Gout Aout Bout hAdj_out (ofLex (glue a₁)).1) <
          toB (maxNbr Gout Aout Bout hAdj_out (ofLex (glue a₂)).1)
        exact lt_of_lt_of_le (lt_of_le_of_lt (le_maxNbr_of_adj hAdjA hmax₁_G) h12.2) h2_ge
  let ordA' : LinearOrder A := LinearOrder.lift' glue hglue_inj
  have hG'_bic : @IsBiconvexOrdering V G A B ordA' ‹LinearOrder B› :=
    ⟨hG.1, hG.2.1, fun b hbB ↦ @Set.OrdConnected.mk _ ordA'.toPreorder _
      fun a₁ ha₁ a₃ ha₃ a₂ ⟨h12, h23⟩ ↦ h_conv ⟨b, hbB⟩ a₁ a₃ ha₁ ha₃ a₂ h12 h23,
      hG.2.2.2⟩
  exact ⟨ordA', (isBiconvexSOrdering_iff_forall_intervalLt hAdjA ordA' hG'_bic).mpr h_lt⟩

private lemma exists_left_linearOrder_isBiconvexSOrdering_aux.{u} :
    ∀ n : ℕ, ∀ {V : Type u} [Finite V] {G : SimpleGraph V} {A B : Set V}
      [LinearOrder A] [LinearOrder B],
      Nat.card A = n → G.IsBiconvexOrdering A B → G.Connected →
        ∃ (_ : LinearOrder A), G.IsBiconvexSOrdering A B := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ G A B _ _ hn hG hconn
    classical
    by_cases hEmptyB : IsEmpty B
    · refine ⟨‹LinearOrder A›, (isBiconvexSOrdering_iff).mpr ⟨hG, fun _ _ b₁ _ _ _ _ _ ↦
        IsEmpty.elim hEmptyB b₁⟩⟩
    by_cases hSubA : Subsingleton A
    · refine ⟨‹LinearOrder A›, (isBiconvexSOrdering_iff).mpr ⟨hG, fun a₁ a₂ _ _ ha _ _ _ ↦
        False.elim (ne_of_lt ha (Subsingleton.elim a₁ a₂))⟩⟩
    have hNonemptyB : B.Nonempty := Set.ne_empty_iff_nonempty.mp fun hB ↦
      hEmptyB ⟨fun b ↦ Set.mem_empty_iff_false b.val |>.mp (hB ▸ b.property)⟩
    have hAdjA : ∀ a : A, ∃ b : B, G.Adj a.val b.val := fun a ↦
      let ⟨b, hbB, hadj⟩ := hG.1.exists_adj_mem_right_of_connected hconn hNonemptyB a.property
      ⟨⟨b, hbB⟩, hadj⟩
    let _ : Fintype V := Fintype.ofFinite V
    let _ : Fintype A := Fintype.ofFinite A
    let _ : Fintype B := Fintype.ofFinite B
    by_cases hProper : ∃ L R : A, L < R ∧ IsUnsplit G A B L R ∧
        ¬ (IsLeast (Set.univ : Set A) L ∧ IsGreatest (Set.univ : Set A) R)
    · obtain ⟨L, R, hLR, hUnsplit, hNotAll⟩ := hProper
      let I : Set A := Set.Icc L R
      have hL : L ∈ I := ⟨le_rfl, hLR.le⟩
      have ha₀_ex : ∃ a₀ : A, a₀ ∉ I := by
        by_contra hnone; push Not at hnone
        exact hNotAll ⟨⟨Set.mem_univ L, fun a _ ↦ (hnone a).1⟩,
          ⟨Set.mem_univ R, fun a _ ↦ (hnone a).2⟩⟩
      obtain ⟨a₀, ha₀_out⟩ := ha₀_ex
      have hBI_ex : ∃ b : B, ∀ a ∈ I, G.Adj a.val b.val :=
        exists_common_adj_of_isUnsplit hG hconn hLR hUnsplit hNotAll
      -- Step A: Apply IH to the outer contracted graph `outGraph`
      let Gout := outGraph hG I L
      let Aout : Set (outSet A B I L) := {x | x.val ∈ A}
      let Bout : Set (outSet A B I L) := {y | y.val ∈ B}
      let ordAout := outOrderA A B I L
      let ordBout := outOrderB A B I L
      have hGout_bic := outGraph_isBiconvexOrdering hG hLR hBI_ex
      have hGout_conn := outGraph_connected hG hconn I L hL
      have hcard_out : Nat.card Aout < n := hn ▸ card_outA_lt hG hLR
      obtain ⟨ordAout', hGout_S⟩ :=
        @ih (Nat.card Aout) hcard_out (outSet A B I L) (Fintype.finite inferInstance) Gout
          Aout Bout ordAout ordBout rfl hGout_bic hGout_conn
      -- Step B: Analyze B_I, B_strict, B_L, B_R, I_L, I_R, I_mid
      let BI : Set B := {b : B | ∀ a ∈ I, G.Adj a.val b.val}
      let BIfin : Finset B := Finset.univ.filter fun b : B ↦ b ∈ BI
      have hBIfin : BIfin.Nonempty :=
        let ⟨b, hb⟩ := hBI_ex
        ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb⟩⟩
      let lStar : B := BIfin.min' hBIfin
      let rStar : B := BIfin.max' hBIfin
      have hlStar_mem : lStar ∈ BI := (Finset.mem_filter.mp (Finset.min'_mem BIfin hBIfin)).2
      have hrStar_mem : rStar ∈ BI := (Finset.mem_filter.mp (Finset.max'_mem BIfin hBIfin)).2
      have hlStar_le : ∀ b ∈ BI, lStar ≤ b := fun b hb ↦
        Finset.min'_le BIfin b (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb⟩)
      have hle_rStar : ∀ b ∈ BI, b ≤ rStar := fun b hb ↦
        Finset.le_max' BIfin b (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb⟩)
      let Bstrict : Set B := {b : B | (∃ a ∈ I, G.Adj a.val b.val) ∧ b ∉ BI}
      have hBstrict_split : ∀ b ∈ Bstrict, b < lStar ∨ rStar < b := by
        intro b ⟨_, hb_not⟩
        rcases lt_or_ge b lStar with h1 | h1
        · exact Or.inl h1
        · rcases lt_or_ge rStar b with h2 | h2
          · exact Or.inr h2
          · exact False.elim (hb_not fun a ha ↦
              hG.adj_of_le_of_le_right h1 h2 (hlStar_mem a ha) (hrStar_mem a ha))
      let BL : Set B := {b : B | b ∈ Bstrict ∧ b < lStar}
      let BR : Set B := {b : B | b ∈ Bstrict ∧ rStar < b}
      let IL : Set A := {a : A | a ∈ I ∧ ∃ b ∈ BL, G.Adj a.val b.val}
      let IR : Set A := {a : A | a ∈ I ∧ ∃ b ∈ BR, G.Adj a.val b.val}
      let Imid : Set A := {a : A | a ∈ I ∧ a ∉ IL ∧ a ∉ IR}
      have hImid_adj : ∀ a ∈ Imid, ∀ b : B, G.Adj a.val b.val ↔ b ∈ BI := by
        intro a ⟨haI, haL, haR⟩ b
        refine ⟨fun hab ↦ ?_, fun hb ↦ hb a haI⟩
        by_contra hb_not
        have hbS : b ∈ Bstrict := ⟨⟨a, haI, hab⟩, hb_not⟩
        rcases hBstrict_split b hbS with hlt | hgt
        · exact haL ⟨haI, b, ⟨hbS, hlt⟩, hab⟩
        · exact haR ⟨haI, b, ⟨hbS, hgt⟩, hab⟩
      -- Step C: Construct `ordI : LinearOrder (InnerVert I)`
      have h_ordI_ex : ∃ ordI : LinearOrder (InnerVert I),
          (∀ b : B, (∃ a ∈ I, G.Adj a.val b.val) → (∃ a ∈ I, ¬ G.Adj a.val b.val) →
            ∀ a₁ a₂ a₃ : InnerVert I, ordI.le a₁ a₂ → ordI.le a₂ a₃ →
              G.Adj a₁.val.val b.val → G.Adj a₃.val.val b.val → G.Adj a₂.val.val b.val) ∧
          (∀ a₁ a₂ : InnerVert I, IntervalLt G A B hAdjA a₁.val a₂.val → ordI.lt a₁ a₂) := by
        by_cases hInt : (IL ∩ IR).Nonempty
        · obtain ⟨aMid, haMidL, haMidR⟩ := hInt
          let I₀ : Set A := IL ∪ IR
          let S₀ : Set V := (Subtype.val '' I₀) ∪ (Subtype.val '' Bstrict)
          let G₀ := G.induce S₀
          let A₀ : Set S₀ := Subtype.val ⁻¹' A
          let B₀ : Set S₀ := Subtype.val ⁻¹' B
          have hG₀_bic : @IsBiconvexOrdering S₀ G₀ A₀ B₀
              restrictSetLinearOrder restrictSetLinearOrder := hG.induce S₀
          have hS₀_A_iff (x : S₀) : x ∈ A₀ ↔ ∃ a ∈ I₀, a.val = x.val := by
            refine ⟨fun hxA ↦ ?_, fun ⟨a, _, haeq⟩ ↦ ?_⟩
            · rcases x.property with ⟨a, haI₀, haeq⟩ | ⟨b, _, hbeq⟩
              · exact ⟨a, haI₀, haeq⟩
              · exact False.elim (Set.disjoint_left.mp hG.disjoint hxA (hbeq ▸ b.property))
            · change x.val ∈ A; rw [← haeq]; exact a.property
          have hS₀_B_iff (y : S₀) : y ∈ B₀ ↔ ∃ b ∈ Bstrict, b.val = y.val := by
            refine ⟨fun hxB ↦ ?_, fun ⟨b, _, hbeq⟩ ↦ ?_⟩
            · rcases y.property with ⟨a, _, haeq⟩ | ⟨b, hbS, hbeq⟩
              · exact False.elim (Set.disjoint_left.mp hG.disjoint (haeq ▸ a.property) hxB)
              · exact ⟨b, hbS, hbeq⟩
            · change y.val ∈ B; rw [← hbeq]; exact b.property
          have hG₀_conn : G₀.Connected := by
            have haMid_I₀ : aMid ∈ I₀ := Or.inl haMidL
            let v₀ : S₀ := ⟨aMid.val, Or.inl ⟨aMid, haMid_I₀, rfl⟩⟩
            have : Nonempty S₀ := ⟨v₀⟩
            obtain ⟨b₀L, hb₀L, hadj₀L⟩ := haMidL.2
            obtain ⟨b₀R, hb₀R, hadj₀R⟩ := haMidR.2
            let w₀L : S₀ := ⟨b₀L.val, Or.inr ⟨b₀L, hb₀L.1, rfl⟩⟩
            let w₀R : S₀ := ⟨b₀R.val, Or.inr ⟨b₀R, hb₀R.1, rfl⟩⟩
            have hBL_reach : ∀ b ∈ BL, ∀ hbS : b ∈ Bstrict,
                G₀.Reachable ⟨b.val, Or.inr ⟨b, hbS, rfl⟩⟩ v₀ := by
              intro b hbL hbS
              let vb : S₀ := ⟨b.val, Or.inr ⟨b, hbS, rfl⟩⟩
              rcases le_total b b₀L with hle | hge
              · obtain ⟨a₁, ha₁I, ha₁b⟩ := hbS.1
                have ha₁_I₀ : a₁ ∈ I₀ := Or.inl ⟨ha₁I, b, hbL, ha₁b⟩
                let va₁ : S₀ := ⟨a₁.val, Or.inl ⟨a₁, ha₁_I₀, rfl⟩⟩
                have ha₁_b₀L : G.Adj a₁.val b₀L.val := hG.adj_of_le_of_le_right hle hb₀L.2.le
                  ha₁b (hlStar_mem a₁ ha₁I)
                have h1 : G₀.Adj vb va₁ := ha₁b.symm
                have h2 : G₀.Adj va₁ w₀L := ha₁_b₀L
                have h3 : G₀.Adj w₀L v₀ := hadj₀L.symm
                exact h1.reachable.trans (h2.reachable.trans h3.reachable)
              · have haMid_b : G.Adj aMid.val b.val := hG.adj_of_le_of_le_right hge hbL.2.le
                  hadj₀L (hlStar_mem aMid haMidL.1)
                have hadj : G₀.Adj vb v₀ := haMid_b.symm
                exact hadj.reachable
            have hBR_reach : ∀ b ∈ BR, ∀ hbS : b ∈ Bstrict,
                G₀.Reachable ⟨b.val, Or.inr ⟨b, hbS, rfl⟩⟩ v₀ := by
              intro b hbR hbS
              let vb : S₀ := ⟨b.val, Or.inr ⟨b, hbS, rfl⟩⟩
              rcases le_total b₀R b with hle | hge
              · obtain ⟨a₁, ha₁I, ha₁b⟩ := hbS.1
                have ha₁_I₀ : a₁ ∈ I₀ := Or.inr ⟨ha₁I, b, hbR, ha₁b⟩
                let va₁ : S₀ := ⟨a₁.val, Or.inl ⟨a₁, ha₁_I₀, rfl⟩⟩
                have ha₁_b₀R : G.Adj a₁.val b₀R.val := hG.adj_of_le_of_le_right hb₀R.2.le hle
                  (hrStar_mem a₁ ha₁I) ha₁b
                have h1 : G₀.Adj vb va₁ := ha₁b.symm
                have h2 : G₀.Adj va₁ w₀R := ha₁_b₀R
                have h3 : G₀.Adj w₀R v₀ := hadj₀R.symm
                exact h1.reachable.trans (h2.reachable.trans h3.reachable)
              · have haMid_b : G.Adj aMid.val b.val := hG.adj_of_le_of_le_right hbR.2.le hge
                  (hrStar_mem aMid haMidR.1) hadj₀R
                have hadj : G₀.Adj vb v₀ := haMid_b.symm
                exact hadj.reachable
            have hAll_reach : ∀ x : S₀, G₀.Reachable x v₀ := by
              intro x
              rcases x.property with ⟨a, haI₀, haeq⟩ | ⟨b, hbS, hbeq⟩
              · have hx_eq : x = ⟨a.val, Or.inl ⟨a, haI₀, rfl⟩⟩ := Subtype.ext haeq.symm
                rw [hx_eq]
                rcases haI₀ with ⟨haI, b, hbL, hab⟩ | ⟨haI, b, hbR, hab⟩
                · have h1 : G₀.Adj ⟨a.val, Or.inl ⟨a, Or.inl ⟨haI, b, hbL, hab⟩, rfl⟩⟩
                      ⟨b.val, Or.inr ⟨b, hbL.1, rfl⟩⟩ := hab
                  exact h1.reachable.trans (hBL_reach b hbL hbL.1)
                · have h1 : G₀.Adj ⟨a.val, Or.inl ⟨a, Or.inr ⟨haI, b, hbR, hab⟩, rfl⟩⟩
                      ⟨b.val, Or.inr ⟨b, hbR.1, rfl⟩⟩ := hab
                  exact h1.reachable.trans (hBR_reach b hbR hbR.1)
              · have hx_eq : x = ⟨b.val, Or.inr ⟨b, hbS, rfl⟩⟩ := Subtype.ext hbeq.symm
                rw [hx_eq]
                rcases hBstrict_split b hbS with hlt | hgt
                · exact hBL_reach b ⟨hbS, hlt⟩ hbS
                · exact hBR_reach b ⟨hbS, hgt⟩ hbS
            exact ⟨fun x y ↦ (hAll_reach x).trans (hAll_reach y).symm⟩
          have hcard_A₀ : Nat.card A₀ < n := by
            rw [← hn]
            let _ : Fintype A₀ := Fintype.ofFinite A₀
            rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
            refine Fintype.card_lt_of_injective_of_notMem (fun x : A₀ ↦
                (⟨x.val.val, x.property⟩ : A))
              (fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (fun a : A ↦ a.val) h))) (b := a₀) ?_
            rintro ⟨⟨x, hxA⟩, hxeq⟩
            obtain ⟨a, haI₀, haeq⟩ := (hS₀_A_iff x).mp hxA
            have ha_eq : a = a₀ := Subtype.ext (haeq.trans (congrArg (fun a : A ↦ a.val) hxeq))
            rcases haI₀ with ⟨haI, _⟩ | ⟨haI, _⟩ <;> exact ha₀_out (ha_eq ▸ haI)
          obtain ⟨ordA₀', hG₀_S⟩ :=
            @ih (Nat.card A₀) hcard_A₀ S₀ (Fintype.finite inferInstance) G₀ A₀ B₀
              restrictSetLinearOrder restrictSetLinearOrder rfl hG₀_bic hG₀_conn
          let _ := ordA₀'
          let instB₀ : LinearOrder B₀ := restrictSetLinearOrder
          let toA₀ (a : A) (ha : a ∈ I₀) : A₀ := ⟨⟨a.val, Or.inl ⟨a, ha, rfl⟩⟩, a.property⟩
          let a₀_A₀ : A₀ := toA₀ aMid (Or.inl haMidL)
          let embI : InnerVert I → Bool ×ₗ (A₀ ×ₗ A) := fun a ↦
            toLex (decide (a.val ∈ I₀),
              toLex (if ha : a.val ∈ I₀ then toA₀ a.val ha else a₀_A₀, a.val))
          have hembI_inj : Function.Injective embI := fun _ _ hxy ↦
            InnerVert.ext (congrArg (fun p : Bool ×ₗ (A₀ ×ₗ A) ↦ (ofLex (ofLex p).2).2) hxy)
          let ordI : LinearOrder (InnerVert I) := LinearOrder.lift' embI hembI_inj
          refine ⟨ordI, ?_, ?_⟩
          · rintro b ⟨a_yes, ha_yes, hab_yes⟩ ⟨a_no, ha_no, hab_no⟩ a₁ a₂ a₃ h12 h23 ha₁ ha₃
            have hbS : b ∈ Bstrict := ⟨⟨a_yes, ha_yes, hab_yes⟩,
              fun hBI ↦ hab_no (hBI a_no ha_no)⟩
            have ha_in_I₀ {a : InnerVert I} (ha : G.Adj a.val.val b.val) : a.val ∈ I₀ := by
              rcases hBstrict_split b hbS with hlt | hgt
              · exact Or.inl ⟨a.mem, b, ⟨hbS, hlt⟩, ha⟩
              · exact Or.inr ⟨a.mem, b, ⟨hbS, hgt⟩, ha⟩
            have ha₁_I₀ : a₁.val ∈ I₀ := ha_in_I₀ ha₁
            have ha₃_I₀ : a₃.val ∈ I₀ := ha_in_I₀ ha₃
            have ha₂_I₀ : a₂.val ∈ I₀ := by
              by_contra ha₂_not
              have h1 : decide (a₁.val ∈ I₀) = true := decide_eq_true ha₁_I₀
              have h2 : decide (a₂.val ∈ I₀) = false := decide_eq_false ha₂_not
              rcases Prod.Lex.le_iff.mp (h12 : embI a₁ ≤ embI a₂) with hlt_fst | ⟨heq_fst, _⟩
              · change decide (a₁.val ∈ I₀) < decide (a₂.val ∈ I₀) at hlt_fst
                rw [h1, h2] at hlt_fst; revert hlt_fst; decide
              · change decide (a₁.val ∈ I₀) = decide (a₂.val ∈ I₀) at heq_fst
                rw [h1, h2] at heq_fst; revert heq_fst; decide
            have h_toA₀_le {x y : InnerVert I} (hx : x.val ∈ I₀) (hy : y.val ∈ I₀)
                (hxy : ordI.le x y) : ordA₀'.le (toA₀ x.val hx) (toA₀ y.val hy) := by
              rcases Prod.Lex.le_iff.mp (hxy : embI x ≤ embI y) with hlt_fst | ⟨_, hsnd⟩
              · change decide (x.val ∈ I₀) < decide (y.val ∈ I₀) at hlt_fst
                simp only [decide_eq_true hx, decide_eq_true hy] at hlt_fst
                exact False.elim (lt_irrefl true hlt_fst)
              · rcases Prod.Lex.le_iff.mp hsnd with hlt_mid | ⟨heq_mid, _⟩
                · simp only [embI, hx, hy, ↓reduceDIte] at hlt_mid; exact hlt_mid.le
                · simp only [embI, hx, hy, ↓reduceDIte] at heq_mid; exact le_of_eq heq_mid
            let b₀ : S₀ := ⟨b.val, Or.inr ⟨b, hbS, rfl⟩⟩
            exact hG₀_S.isBiconvexOrdering.adj_of_le_of_le_left
              (a₁ := toA₀ a₁.val ha₁_I₀) (a₂ := toA₀ a₂.val ha₂_I₀)
              (a₃ := toA₀ a₃.val ha₃_I₀) (b := b₀)
              (h_toA₀_le ha₁_I₀ ha₂_I₀ h12) (h_toA₀_le ha₂_I₀ ha₃_I₀ h23) ha₁ ha₃
          · intro a₁ a₂ h12
            have ha₁_not_mid : a₁.val ∉ Imid := by
              rintro hm
              have hl : minNbr G A B hAdjA a₁.val = lStar := le_antisymm
                (minNbr_le_of_adj hAdjA (hlStar_mem a₁.val a₁.mem))
                (hlStar_le _ ((hImid_adj a₁.val hm _).mp (adj_minNbr hAdjA a₁.val)))
              have hl₂ : minNbr G A B hAdjA a₂.val ≤ lStar :=
                minNbr_le_of_adj hAdjA (hlStar_mem a₂.val a₂.mem)
              exact lt_irrefl lStar (lt_of_lt_of_le (hl ▸ h12.1) hl₂)
            have ha₂_not_mid : a₂.val ∉ Imid := by
              rintro hm
              have hr : maxNbr G A B hAdjA a₂.val = rStar := le_antisymm
                (hle_rStar _ ((hImid_adj a₂.val hm _).mp (adj_maxNbr hAdjA a₂.val)))
                (le_maxNbr_of_adj hAdjA (hrStar_mem a₂.val a₂.mem))
              have hr₁ : rStar ≤ maxNbr G A B hAdjA a₁.val :=
                le_maxNbr_of_adj hAdjA (hrStar_mem a₁.val a₁.mem)
              exact lt_irrefl rStar (lt_of_le_of_lt hr₁ (hr ▸ h12.2))
            have ha₁_I₀ : a₁.val ∈ I₀ := by
              by_contra hnot
              exact ha₁_not_mid ⟨a₁.mem, fun hL' ↦ hnot (Or.inl hL'), fun hR' ↦ hnot (Or.inr hR')⟩
            have ha₂_I₀ : a₂.val ∈ I₀ := by
              by_contra hnot
              exact ha₂_not_mid ⟨a₂.mem, fun hL' ↦ hnot (Or.inl hL'), fun hR' ↦ hnot (Or.inr hR')⟩
            have hAdj₀ : ∀ a : A₀, ∃ b : B₀, G₀.Adj a.val b.val := fun a ↦
              let ⟨b₀L, hb₀L, _⟩ := haMidL.2
              let ⟨b, hbB, hadj⟩ := hG₀_bic.1.exists_adj_mem_right_of_connected hG₀_conn
                ⟨⟨b₀L.val, Or.inr ⟨b₀L, hb₀L.1, rfl⟩⟩, b₀L.property⟩ a.property
              ⟨⟨b, hbB⟩, hadj⟩
            have hmin_lt : minNbr G₀ A₀ B₀ hAdj₀ (toA₀ a₁.val ha₁_I₀) <
                minNbr G₀ A₀ B₀ hAdj₀ (toA₀ a₂.val ha₂_I₀) := by
              have hmin₁_adj :
                  G.Adj a₁.val.val (minNbr G₀ A₀ B₀ hAdj₀ (toA₀ a₁.val ha₁_I₀)).val.val :=
                adj_minNbr hAdj₀ (toA₀ a₁.val ha₁_I₀)
              have hmin₂_adj :
                  G.Adj a₂.val.val (minNbr G₀ A₀ B₀ hAdj₀ (toA₀ a₂.val ha₂_I₀)).val.val :=
                adj_minNbr hAdj₀ (toA₀ a₂.val ha₂_I₀)
              let b₁_B : B := ⟨(minNbr G₀ A₀ B₀ hAdj₀ (toA₀ a₁.val ha₁_I₀)).val.val,
                (minNbr G₀ A₀ B₀ hAdj₀ (toA₀ a₁.val ha₁_I₀)).property⟩
              let b₂_B : B := ⟨(minNbr G₀ A₀ B₀ hAdj₀ (toA₀ a₂.val ha₂_I₀)).val.val,
                (minNbr G₀ A₀ B₀ hAdj₀ (toA₀ a₂.val ha₂_I₀)).property⟩
              obtain ⟨b₂S, hb₂S, hb₂eq⟩ := hS₀_B_iff _ |>.mp
                (minNbr G₀ A₀ B₀ hAdj₀ (toA₀ a₂.val ha₂_I₀)).property
              have hb₂_eq : b₂S = b₂_B := Subtype.ext hb₂eq
              rcases hBstrict_split b₂S hb₂S with hb₂_L | hb₂_R
              · have hb₂_lt : b₂_B < lStar := hb₂_eq ▸ hb₂_L
                have hmin₂_eq : minNbr G A B hAdjA a₂.val = b₂_B := by
                  refine le_antisymm (minNbr_le_of_adj hAdjA hmin₂_adj) ?_
                  have hlt_l : minNbr G A B hAdjA a₂.val < lStar :=
                    lt_of_le_of_lt (minNbr_le_of_adj hAdjA hmin₂_adj) hb₂_lt
                  have hmin_mem_S : minNbr G A B hAdjA a₂.val ∈ Bstrict :=
                    ⟨⟨a₂.val, a₂.mem, adj_minNbr hAdjA a₂.val⟩, fun hBI ↦
                      lt_irrefl _ (lt_of_lt_of_le hlt_l (hlStar_le _ hBI))⟩
                  exact minNbr_le_of_adj hAdj₀ (a := toA₀ a₂.val ha₂_I₀)
                    (b := ⟨⟨(minNbr G A B hAdjA a₂.val).val, Or.inr ⟨_, hmin_mem_S, rfl⟩⟩,
                      (minNbr G A B hAdjA a₂.val).property⟩) (adj_minNbr hAdjA a₂.val)
                have hmin₁_eq : minNbr G A B hAdjA a₁.val = b₁_B := by
                  have hb₁_lt : minNbr G A B hAdjA a₁.val < lStar :=
                    lt_of_lt_of_le h12.1 (hmin₂_eq ▸ hb₂_lt).le
                  have hmin₁_S : minNbr G A B hAdjA a₁.val ∈ Bstrict :=
                    ⟨⟨a₁.val, a₁.mem, adj_minNbr hAdjA a₁.val⟩, fun hBI ↦
                      lt_irrefl _ (lt_of_lt_of_le hb₁_lt (hlStar_le _ hBI))⟩
                  exact le_antisymm (minNbr_le_of_adj hAdjA hmin₁_adj)
                    (minNbr_le_of_adj hAdj₀ (a := toA₀ a₁.val ha₁_I₀)
                      (b := ⟨⟨(minNbr G A B hAdjA a₁.val).val, Or.inr ⟨_, hmin₁_S, rfl⟩⟩,
                        (minNbr G A B hAdjA a₁.val).property⟩) (adj_minNbr hAdjA a₁.val))
                change b₁_B < b₂_B
                rw [← hmin₁_eq, ← hmin₂_eq]
                exact h12.1
              · have hb₂_gt : rStar < b₂_B := hb₂_eq ▸ hb₂_R
                have hl₁_lt : minNbr G A B hAdjA a₁.val < lStar :=
                  lt_of_lt_of_le h12.1 (minNbr_le_of_adj hAdjA (hlStar_mem a₂.val a₂.mem))
                have hmin₁_S : minNbr G A B hAdjA a₁.val ∈ Bstrict :=
                  ⟨⟨a₁.val, a₁.mem, adj_minNbr hAdjA a₁.val⟩, fun hBI ↦
                    lt_irrefl _ (lt_of_lt_of_le hl₁_lt (hlStar_le _ hBI))⟩
                have hb₁_le : b₁_B ≤ minNbr G A B hAdjA a₁.val :=
                  minNbr_le_of_adj hAdj₀ (a := toA₀ a₁.val ha₁_I₀)
                    (b := ⟨⟨(minNbr G A B hAdjA a₁.val).val, Or.inr ⟨_, hmin₁_S, rfl⟩⟩,
                      (minNbr G A B hAdjA a₁.val).property⟩) (adj_minNbr hAdjA a₁.val)
                change b₁_B < b₂_B
                exact lt_trans (lt_of_le_of_lt hb₁_le hl₁_lt)
                  (lt_of_le_of_lt (hlStar_le rStar hrStar_mem) hb₂_gt)
            have hmax_lt : maxNbr G₀ A₀ B₀ hAdj₀ (toA₀ a₁.val ha₁_I₀) <
                maxNbr G₀ A₀ B₀ hAdj₀ (toA₀ a₂.val ha₂_I₀) := by
              have hmax₁_adj :
                  G.Adj a₁.val.val (maxNbr G₀ A₀ B₀ hAdj₀ (toA₀ a₁.val ha₁_I₀)).val.val :=
                adj_maxNbr hAdj₀ (toA₀ a₁.val ha₁_I₀)
              have hmax₂_adj :
                  G.Adj a₂.val.val (maxNbr G₀ A₀ B₀ hAdj₀ (toA₀ a₂.val ha₂_I₀)).val.val :=
                adj_maxNbr hAdj₀ (toA₀ a₂.val ha₂_I₀)
              let b₁_B : B := ⟨(maxNbr G₀ A₀ B₀ hAdj₀ (toA₀ a₁.val ha₁_I₀)).val.val,
                (maxNbr G₀ A₀ B₀ hAdj₀ (toA₀ a₁.val ha₁_I₀)).property⟩
              let b₂_B : B := ⟨(maxNbr G₀ A₀ B₀ hAdj₀ (toA₀ a₂.val ha₂_I₀)).val.val,
                (maxNbr G₀ A₀ B₀ hAdj₀ (toA₀ a₂.val ha₂_I₀)).property⟩
              obtain ⟨b₁S, hb₁S, hb₁eq⟩ := hS₀_B_iff _ |>.mp
                (maxNbr G₀ A₀ B₀ hAdj₀ (toA₀ a₁.val ha₁_I₀)).property
              have hb₁_eq : b₁S = b₁_B := Subtype.ext hb₁eq
              rcases hBstrict_split b₁S hb₁S with hb₁_L | hb₁_R
              · have hb₁_lt : b₁_B < lStar := hb₁_eq ▸ hb₁_L
                have hr₂_gt : rStar < maxNbr G A B hAdjA a₂.val :=
                  lt_of_le_of_lt (le_maxNbr_of_adj hAdjA (hrStar_mem a₁.val a₁.mem)) h12.2
                have hmax₂_S : maxNbr G A B hAdjA a₂.val ∈ Bstrict :=
                  ⟨⟨a₂.val, a₂.mem, adj_maxNbr hAdjA a₂.val⟩, fun hBI ↦
                    lt_irrefl _ (lt_of_le_of_lt (hle_rStar _ hBI) hr₂_gt)⟩
                have hb₂_ge : maxNbr G A B hAdjA a₂.val ≤ b₂_B :=
                  le_maxNbr_of_adj hAdj₀ (a := toA₀ a₂.val ha₂_I₀)
                    (b := ⟨⟨(maxNbr G A B hAdjA a₂.val).val, Or.inr ⟨_, hmax₂_S, rfl⟩⟩,
                      (maxNbr G A B hAdjA a₂.val).property⟩) (adj_maxNbr hAdjA a₂.val)
                change b₁_B < b₂_B
                exact lt_trans hb₁_lt (lt_of_le_of_lt (hlStar_le rStar hrStar_mem)
                  (lt_of_lt_of_le hr₂_gt hb₂_ge))
              · have hb₁_gt : rStar < b₁_B := hb₁_eq ▸ hb₁_R
                have hr₁_gt : rStar < maxNbr G A B hAdjA a₁.val :=
                  lt_of_lt_of_le hb₁_gt (le_maxNbr_of_adj hAdjA hmax₁_adj)
                have hr₂_gt : rStar < maxNbr G A B hAdjA a₂.val := lt_trans hr₁_gt h12.2
                have hmax₁_S : maxNbr G A B hAdjA a₁.val ∈ Bstrict :=
                  ⟨⟨a₁.val, a₁.mem, adj_maxNbr hAdjA a₁.val⟩, fun hBI ↦
                    lt_irrefl _ (lt_of_le_of_lt (hle_rStar _ hBI) hr₁_gt)⟩
                have hmax₂_S : maxNbr G A B hAdjA a₂.val ∈ Bstrict :=
                  ⟨⟨a₂.val, a₂.mem, adj_maxNbr hAdjA a₂.val⟩, fun hBI ↦
                    lt_irrefl _ (lt_of_le_of_lt (hle_rStar _ hBI) hr₂_gt)⟩
                have hmax₁_eq : maxNbr G A B hAdjA a₁.val = b₁_B := le_antisymm
                  (le_maxNbr_of_adj hAdj₀ (a := toA₀ a₁.val ha₁_I₀)
                    (b := ⟨⟨(maxNbr G A B hAdjA a₁.val).val, Or.inr ⟨_, hmax₁_S, rfl⟩⟩,
                      (maxNbr G A B hAdjA a₁.val).property⟩) (adj_maxNbr hAdjA a₁.val))
                  (le_maxNbr_of_adj hAdjA hmax₁_adj)
                have hmax₂_eq : maxNbr G A B hAdjA a₂.val = b₂_B := le_antisymm
                  (le_maxNbr_of_adj hAdj₀ (a := toA₀ a₂.val ha₂_I₀)
                    (b := ⟨⟨(maxNbr G A B hAdjA a₂.val).val, Or.inr ⟨_, hmax₂_S, rfl⟩⟩,
                      (maxNbr G A B hAdjA a₂.val).property⟩) (adj_maxNbr hAdjA a₂.val))
                  (le_maxNbr_of_adj hAdjA hmax₂_adj)
                change b₁_B < b₂_B
                rw [← hmax₁_eq, ← hmax₂_eq]
                exact h12.2
            have hA₀_lt := (isBiconvexSOrdering_iff_forall_intervalLt hAdj₀ ordA₀'
              hG₀_S.isBiconvexOrdering).mp hG₀_S ⟨hmin_lt, hmax_lt⟩
            change embI a₁ < embI a₂
            refine Prod.Lex.lt_iff.mpr (Or.inr ⟨?_, Prod.Lex.lt_iff.mpr (Or.inl ?_)⟩)
            · exact (decide_eq_true ha₁_I₀).trans (decide_eq_true ha₂_I₀).symm
            · simp only [embI, ha₁_I₀, ha₂_I₀, ↓reduceDIte]
              exact hA₀_lt
        · rw [Set.not_nonempty_iff_eq_empty] at hInt
          have hDisj : Disjoint IL IR := Set.disjoint_iff_inter_eq_empty.mpr hInt
          let tag : InnerVert I → ℤ := fun a ↦
            if a.val ∈ IL then (-1 : ℤ) else if a.val ∈ IR then (1 : ℤ) else (0 : ℤ)
          let embI : InnerVert I → ℤ ×ₗ A := fun a ↦ toLex (tag a, a.val)
          have hembI_inj : Function.Injective embI := fun _ _ hxy ↦
            InnerVert.ext (congrArg (fun p : ℤ ×ₗ A ↦ (ofLex p).2) hxy)
          let ordI : LinearOrder (InnerVert I) := LinearOrder.lift' embI hembI_inj
          refine ⟨ordI, ?_, ?_⟩
          · rintro b ⟨a_yes, ha_yes, hab_yes⟩ ⟨a_no, ha_no, hab_no⟩ a₁ a₂ a₃ h12 h23 ha₁ ha₃
            have hbS : b ∈ Bstrict := ⟨⟨a_yes, ha_yes, hab_yes⟩,
              fun hBI ↦ hab_no (hBI a_no ha_no)⟩
            have h_tag_le {x₁ x₂ x₃ : InnerVert I} {t : ℤ} (ht1 : tag x₁ = t) (ht3 : tag x₃ = t)
                (hx12 : ordI.le x₁ x₂) (hx23 : ordI.le x₂ x₃) :
                x₁.val ≤ x₂.val ∧ x₂.val ≤ x₃.val := by
              have ht2 : tag x₂ = t := by
                rcases Prod.Lex.le_iff.mp (hx12 : embI x₁ ≤ embI x₂) with hlt1 | ⟨heq1, _⟩
                · rcases Prod.Lex.le_iff.mp (hx23 : embI x₂ ≤ embI x₃) with hlt2 | ⟨heq2, _⟩
                  · change tag x₁ < tag x₂ at hlt1
                    change tag x₂ < tag x₃ at hlt2
                    rw [ht1] at hlt1; rw [ht3] at hlt2
                    exact False.elim (lt_irrefl t (lt_trans hlt1 hlt2))
                  · exact heq2.trans ht3
                · exact heq1.symm.trans ht1
              refine ⟨?_, ?_⟩
              · rcases Prod.Lex.le_iff.mp (hx12 : embI x₁ ≤ embI x₂) with hlt' | ⟨_, hle⟩
                · change tag x₁ < tag x₂ at hlt'
                  rw [ht1, ht2] at hlt'; exact False.elim (lt_irrefl _ hlt')
                · exact hle
              · rcases Prod.Lex.le_iff.mp (hx23 : embI x₂ ≤ embI x₃) with hlt' | ⟨_, hle⟩
                · change tag x₂ < tag x₃ at hlt'
                  rw [ht2, ht3] at hlt'; exact False.elim (lt_irrefl _ hlt')
                · exact hle
            rcases hBstrict_split b hbS with hlt | hgt
            · have ht1 : tag a₁ = -1 := by
                have h1 : a₁.val ∈ IL := ⟨a₁.mem, b, ⟨hbS, hlt⟩, ha₁⟩
                simp only [tag, h1, ↓reduceIte]
              have ht3 : tag a₃ = -1 := by
                have h3 : a₃.val ∈ IL := ⟨a₃.mem, b, ⟨hbS, hlt⟩, ha₃⟩
                simp only [tag, h3, ↓reduceIte]
              obtain ⟨ha12, ha23⟩ := h_tag_le ht1 ht3 h12 h23
              exact hG.adj_of_le_of_le_left ha12 ha23 ha₁ ha₃
            · have ha₁_R : a₁.val ∈ IR := ⟨a₁.mem, b, ⟨hbS, hgt⟩, ha₁⟩
              have ha₃_R : a₃.val ∈ IR := ⟨a₃.mem, b, ⟨hbS, hgt⟩, ha₃⟩
              have ha₁_nL : a₁.val ∉ IL := fun hL' ↦ Set.disjoint_left.mp hDisj hL' ha₁_R
              have ha₃_nL : a₃.val ∉ IL := fun hL' ↦ Set.disjoint_left.mp hDisj hL' ha₃_R
              have ht1 : tag a₁ = 1 := by simp only [tag, ha₁_nL, ha₁_R, ↓reduceIte]
              have ht3 : tag a₃ = 1 := by simp only [tag, ha₃_nL, ha₃_R, ↓reduceIte]
              obtain ⟨ha12, ha23⟩ := h_tag_le ht1 ht3 h12 h23
              exact hG.adj_of_le_of_le_left ha12 ha23 ha₁ ha₃
          · intro a₁ a₂ h12
            have ha₁_L : a₁.val ∈ IL := by
              have hl_lt : minNbr G A B hAdjA a₁.val < lStar :=
                lt_of_lt_of_le h12.1 (minNbr_le_of_adj hAdjA (hlStar_mem a₂.val a₂.mem))
              refine ⟨a₁.mem, minNbr G A B hAdjA a₁.val,
                ⟨⟨⟨a₁.val, a₁.mem, adj_minNbr hAdjA a₁.val⟩, fun hBI ↦
                  lt_irrefl _ (lt_of_lt_of_le hl_lt (hlStar_le _ hBI))⟩, hl_lt⟩,
                adj_minNbr hAdjA a₁.val⟩
            have ha₂_R : a₂.val ∈ IR := by
              have hr_gt : rStar < maxNbr G A B hAdjA a₂.val :=
                lt_of_le_of_lt (le_maxNbr_of_adj hAdjA (hrStar_mem a₁.val a₁.mem)) h12.2
              refine ⟨a₂.mem, maxNbr G A B hAdjA a₂.val,
                ⟨⟨⟨a₂.val, a₂.mem, adj_maxNbr hAdjA a₂.val⟩, fun hBI ↦
                  lt_irrefl _ (lt_of_le_of_lt (hle_rStar _ hBI) hr_gt)⟩, hr_gt⟩,
                adj_maxNbr hAdjA a₂.val⟩
            have ha₂_notL : a₂.val ∉ IL := fun hL' ↦ Set.disjoint_left.mp hDisj hL' ha₂_R
            change embI a₁ < embI a₂
            refine Prod.Lex.lt_iff.mpr (Or.inl ?_)
            change tag a₁ < tag a₂
            simp only [tag, ha₁_L, ha₂_notL, ha₂_R, ↓reduceIte]
            decide
      obtain ⟨ordI, hordI_conv, hordI_lt⟩ := h_ordI_ex
      exact glue_biconvexSOrdering hG hAdjA hLR hUnsplit hlStar_mem ordAout' hGout_S hGout_conn
        ordI hordI_conv hordI_lt
    · exact exists_left_linearOrder_prime hG hAdjA hProper

end StraightOrderingProof

/-! ### 5. Main Theorems (Abbas–Stewart Straight Ordering Theorem) -/

/-- **Abbas–Stewart Straight Ordering Theorem (one-sided form)**: every biconvex ordering
`(A, B, <_A, <_B)` of a finite connected simple graph `G` admits a linear order on `A` that,
paired with the original linear order `<_B` on `B`, forms a biconvex `S`-ordering of `G`. -/
theorem IsBiconvexOrdering.exists_left_linearOrder_isBiconvexSOrdering_of_connected
    {V : Type*} [Finite V] {G : SimpleGraph V} {A B : Set V} [LinearOrder A] [LinearOrder B]
    (hG : G.IsBiconvexOrdering A B) (hconn : G.Connected) :
    ∃ (_ : LinearOrder A), G.IsBiconvexSOrdering A B :=
  exists_left_linearOrder_isBiconvexSOrdering_aux (Nat.card A) rfl hG hconn

/-- **Abbas–Stewart Straight Ordering Theorem (right-sided form)**: every biconvex ordering
`(A, B, <_A, <_B)` of a finite connected simple graph `G` admits a linear order on `B` that,
paired with the original linear order `<_A` on `A`, forms a biconvex `S`-ordering of `G`. -/
theorem IsBiconvexOrdering.exists_right_linearOrder_isBiconvexSOrdering_of_connected
    {V : Type*} [Finite V] {G : SimpleGraph V} {A B : Set V} [LinearOrder A] [LinearOrder B]
    (hG : G.IsBiconvexOrdering A B) (hconn : G.Connected) :
    ∃ (_ : LinearOrder B), G.IsBiconvexSOrdering A B :=
  let ⟨ordB, hS⟩ := hG.symm.exists_left_linearOrder_isBiconvexSOrdering_of_connected hconn
  ⟨ordB, @IsBiconvexSOrdering.symm V G B A ordB ‹LinearOrder A› hS⟩

/-- **Abbas–Stewart Straight Ordering Theorem (ordered-bipartition form)**: every biconvex
ordering `(A, B)` of a finite connected simple graph `G` admits linear orders on `A` and `B`
forming a biconvex `S`-ordering of `G`. -/
theorem IsBiconvexOrdering.exists_isBiconvexSOrdering_of_connected
    {V : Type*} [Finite V] {G : SimpleGraph V} {A B : Set V} [LinearOrder A] [LinearOrder B]
    (hG : G.IsBiconvexOrdering A B) (hconn : G.Connected) :
    ∃ (_ : LinearOrder A) (_ : LinearOrder B), G.IsBiconvexSOrdering A B :=
  let ⟨ordA, hS⟩ := hG.exists_left_linearOrder_isBiconvexSOrdering_of_connected hconn
  ⟨ordA, ‹LinearOrder B›, hS⟩

/-- **Abbas–Stewart Straight Ordering Theorem**: every finite connected biconvex bipartite
graph admits a biconvex `S`-ordering. -/
theorem IsBiconvexBipartite.exists_isBiconvexSOrdering_of_connected
    {V : Type*} [Finite V] {G : SimpleGraph V} (hG : G.IsBiconvexBipartite)
    (hconn : G.Connected) :
    ∃ (A B : Set V) (_ : LinearOrder A) (_ : LinearOrder B), G.IsBiconvexSOrdering A B :=
  let ⟨A, B, _, _, hord⟩ := hG
  let ⟨ordA, ordB, hS⟩ := hord.exists_isBiconvexSOrdering_of_connected hconn
  ⟨A, B, ordA, ordB, hS⟩

/-- Connected form of the Abbas–Stewart straight-ordering theorem. -/
theorem Connected.exists_isBiconvexSOrdering
    {V : Type*} [Finite V] {G : SimpleGraph V} (hconn : G.Connected)
    (hG : G.IsBiconvexBipartite) :
    ∃ (A B : Set V) (_ : LinearOrder A) (_ : LinearOrder B), G.IsBiconvexSOrdering A B :=
  hG.exists_isBiconvexSOrdering_of_connected hconn

/-- A finite connected simple graph is biconvex bipartite if and only if it admits a biconvex
`S`-ordering. -/
theorem isBiconvexBipartite_iff_exists_isBiconvexSOrdering_of_connected
    {V : Type*} [Finite V] {G : SimpleGraph V} (hconn : G.Connected) :
    G.IsBiconvexBipartite ↔
      ∃ (A B : Set V) (_ : LinearOrder A) (_ : LinearOrder B), G.IsBiconvexSOrdering A B :=
  ⟨fun hG ↦ hG.exists_isBiconvexSOrdering_of_connected hconn,
    fun ⟨_, _, _, _, hS⟩ ↦ hS.isBiconvexBipartite⟩

end SimpleGraph
