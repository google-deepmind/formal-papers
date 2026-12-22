module

public import PaperLib.Probability.GraphicalModel.BayesianNetwork

/-!
# Completeness of d-Separation for Discrete Bayesian Networks

Constructive existence of a conditional probability table family witnessing any failure of
d-separation (`Digraph.DSeparated {a} {b} C`) in a finite acyclic digraph `D`, proved under
standard Lean axioms via an edge-minimal spanning subdigraph `D' ≤ D` (Geiger–Pearl 1990;
Koller–Friedman 2009).

## Main declarations

- `ProbabilityTheory.exists_isCondProbTableFamily_not_configCondIndep_of_not_dSeparated`

## References

* Yifei Wang, Kaiwen Hu, Sharut Gupta, Ziyu Ye, Yisen Wang, et al., *Understanding the Role of
  Equivariance in Self-supervised Learning*, arXiv:2411.06508 (2024) (source licensed under CC
  BY 4.0).
-/

public section

open Function Relation

namespace ProbabilityTheory

private def deleteArc {V : Type*} (D : Digraph V) (u v : V) : Digraph V where
  Adj x y := D.Adj x y ∧ ¬ (x = u ∧ y = v)

private lemma deleteArc_le {V : Type*} (D : Digraph V) (u v : V) : deleteArc D u v ≤ D :=
  fun _ _ h ↦ h.1

private lemma arcCount_deleteArc_lt {V : Type*} [Fintype V] {D : Digraph V} {u v : V}
    (huv : D.Adj u v) : (deleteArc D u v).arcCount < D.arcCount := by
  rw [Digraph.arcCount_def, Digraph.arcCount_def]
  refine Set.ncard_lt_ncard ⟨fun p hp ↦ hp.1, fun hsub ↦ ?_⟩ (Set.toFinite _)
  exact (hsub (a := (u, v)) (Digraph.mem_arcSet_iff.mpr huv)).2 ⟨rfl, rfl⟩

private lemma toSimpleGraphInclusive_adj_iff' {V : Type*} {D : Digraph V} {u v : V} :
    D.toSimpleGraphInclusive.Adj u v ↔ u ≠ v ∧ (D.Adj u v ∨ D.Adj v u) := by
  simp [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj]

private lemma exists_edgeMinimal_not_dSeparated {V : Type*} [Finite V] {D : Digraph V}
    {A B C : Set V} (h : ¬ D.DSeparated A B C) :
    ∃ D' : Digraph V, D' ≤ D ∧ ¬ D'.DSeparated A B C ∧
      ∀ u v : V, D'.Adj u v → (deleteArc D' u v).DSeparated A B C := by
  let _ : Fintype V := Fintype.ofFinite V
  suffices ∀ n : ℕ, ∀ E : Digraph V, E.arcCount = n → E ≤ D → ¬ E.DSeparated A B C →
      ∃ D' : Digraph V, D' ≤ E ∧ ¬ D'.DSeparated A B C ∧
        ∀ u v : V, D'.Adj u v → (deleteArc D' u v).DSeparated A B C from
    this D.arcCount D rfl le_rfl h
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro E hcnt hED hE
    by_cases hmin : ∀ u v : V, E.Adj u v → (deleteArc E u v).DSeparated A B C
    · exact ⟨E, le_rfl, hE, hmin⟩
    · push Not at hmin; obtain ⟨u, v, huv, hdel⟩ := hmin
      obtain ⟨D', hD'le, hD'sep, hD'min⟩ := ih _ (hcnt ▸ arcCount_deleteArc_lt huv)
        (deleteArc E u v) rfl ((deleteArc_le E u v).trans hED) hdel
      exact ⟨D', hD'le.trans (deleteArc_le E u v), hD'sep, hD'min⟩

private def IsFwdWalk {V : Type*} (D : Digraph V) {u v : V}
    (q : D.toSimpleGraphInclusive.Walk u v) : Prop :=
  ∀ k < q.length, D.Adj (q.getVert k) (q.getVert (k + 1))

private lemma isFwdWalk_nil {V : Type*} (D : Digraph V) (u : V) :
    IsFwdWalk D (.nil : D.toSimpleGraphInclusive.Walk u u) := fun _ hk ↦ (Nat.not_lt_zero _ hk).elim

private lemma isFwdWalk_cons {V : Type*} {D : Digraph V} (hD : D.IsAcyclic) {u v w : V}
    (huv : D.Adj u v) {q : D.toSimpleGraphInclusive.Walk v w} (hq : IsFwdWalk D q) :
    IsFwdWalk D (.cons (toSimpleGraphInclusive_adj_iff'.mpr
      ⟨hD.isLoopless.ne_of_adj huv, .inl huv⟩) q) := by
  rintro (_ | k') hk; · simp [huv]
  · rw [SimpleGraph.Walk.length_cons] at hk; simpa using hq k' (Nat.lt_of_succ_lt_succ hk)

private lemma isFwdWalk_take {V : Type*} {D : Digraph V} {u v : V}
    {q : D.toSimpleGraphInclusive.Walk u v} (hq : IsFwdWalk D q) (t : ℕ) :
    IsFwdWalk D (q.take t) := by
  intro k hk; rw [SimpleGraph.Walk.take_length] at hk
  rw [SimpleGraph.Walk.take_getVert, SimpleGraph.Walk.take_getVert,
    Nat.min_eq_right (by omega : k ≤ t), Nat.min_eq_right (by omega : k + 1 ≤ t)]
  exact hq k (lt_of_lt_of_le hk (Nat.min_le_right _ _))

private lemma isFwdWalk_drop {V : Type*} {D : Digraph V} {u v : V}
    {q : D.toSimpleGraphInclusive.Walk u v} (hq : IsFwdWalk D q) (t : ℕ) :
    IsFwdWalk D (q.drop t) := by
  intro k hk; rw [SimpleGraph.Walk.drop_length] at hk
  simp only [SimpleGraph.Walk.drop_getVert, show t + (k + 1) = t + k + 1 by omega]
  exact hq (t + k) (by omega)

private lemma isFwdWalk_transGen_getVert {V : Type*} {D : Digraph V} {u v : V}
    {q : D.toSimpleGraphInclusive.Walk u v} (hq : IsFwdWalk D q) :
    ∀ {i j : ℕ}, i < j → j ≤ q.length → TransGen D.Adj (q.getVert i) (q.getVert j) := by
  intro i j hij hj; induction j with
  | zero => omega
  | succ j' ih =>
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hij) with rfl | hlt
    · exact .single (hq i hj)
    · exact (ih hlt (Nat.le_of_lt hj)).tail (hq j' hj)

private lemma isFwdWalk_isPath {V : Type*} {D : Digraph V} (hD : D.IsAcyclic) {u v : V}
    {q : D.toSimpleGraphInclusive.Walk u v} (hq : IsFwdWalk D q) : q.IsPath := by
  rw [SimpleGraph.Walk.isPath_def]
  refine List.nodup_iff_injective_get.mpr fun ⟨i, hi⟩ ⟨j, hj⟩ heq ↦ ?_
  simp only [List.get_eq_getElem, SimpleGraph.Walk.support_getElem_eq_getVert] at heq
  have := q.length_support
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact (hD.not_transGen_self _ (heq ▸ isFwdWalk_transGen_getVert hq hlt (by omega))).elim
  · rfl
  · exact (hD.not_transGen_self _ (heq.symm ▸ isFwdWalk_transGen_getVert hq hgt (by omega))).elim

private lemma exists_isFwdWalk_of_reflTransGen {V : Type*} {D : Digraph V} (hD : D.IsAcyclic)
    {u v : V} (huv : ReflTransGen D.Adj u v) :
    ∃ q : D.toSimpleGraphInclusive.Walk u v, IsFwdWalk D q := by
  induction huv using ReflTransGen.head_induction_on with
  | refl => exact ⟨.nil, isFwdWalk_nil D v⟩
  | @head x y hxy _ ih =>
    obtain ⟨q, hq⟩ := ih
    exact ⟨.cons ⟨hD.isLoopless.ne_of_adj hxy, .inl hxy⟩ q, isFwdWalk_cons hD hxy hq⟩

private lemma exists_shortest_isFwdWalk_to {V : Type*} {D : Digraph V} (hD : D.IsAcyclic)
    {C : Set V} {u : V} (hu : u ∈ D.ancestralClosure C) :
    ∃ c ∈ C, ∃ q : D.toSimpleGraphInclusive.Walk u c,
      IsFwdWalk D q ∧ q.IsPath ∧ ∀ i < q.length, q.getVert i ∉ C := by
  classical
  have hex : ∃ n : ℕ, ∃ c ∈ C, ∃ q : D.toSimpleGraphInclusive.Walk u c,
      IsFwdWalk D q ∧ q.length = n := by
    obtain ⟨c, hc, huc⟩ := hu; obtain ⟨q, hq⟩ := exists_isFwdWalk_of_reflTransGen hD huc
    exact ⟨q.length, c, hc, q, hq, rfl⟩
  set n₀ := Nat.find hex; obtain ⟨c, hc, q, hq, _⟩ := Nat.find_spec hex
  refine ⟨c, hc, q, hq, isFwdWalk_isPath hD hq, fun i hi hiC ↦ ?_⟩
  exact Nat.find_min hex (by rw [SimpleGraph.Walk.take_length, Nat.min_eq_left hi.le]; omega)
    ⟨q.getVert i, hiC, q.take i, isFwdWalk_take hq i, rfl⟩

private def IsColliderIdx {V : Type*} (D : Digraph V) {a b : V}
    (p : D.toSimpleGraphInclusive.Walk a b) (k : ℕ) : Prop :=
  k + 1 < p.length ∧
    D.Adj (p.getVert k) (p.getVert (k + 1)) ∧ D.Adj (p.getVert (k + 2)) (p.getVert (k + 1))

private def IsColliderVert {V : Type*} (D : Digraph V) {a b : V}
    (p : D.toSimpleGraphInclusive.Walk a b) (v : V) : Prop :=
  ∃ k : ℕ, IsColliderIdx D p k ∧ p.getVert (k + 1) = v

private lemma mem_edges_iff_exists_getVert {V : Type*} {G : SimpleGraph V} :
    ∀ {u v : V} (p : G.Walk u v) {e : Sym2 V},
      e ∈ p.edges ↔ ∃ i < p.length, e = s(p.getVert i, p.getVert (i + 1))
  | _, _, .nil, _ => by simp
  | _, _, .cons _ rest, e => by
    rw [SimpleGraph.Walk.edges_cons, List.mem_cons, mem_edges_iff_exists_getVert rest]
    refine ⟨?_, ?_⟩
    · rintro (rfl | ⟨i, hi, rfl⟩)
      exacts [⟨0, by simp, by simp⟩, ⟨i + 1, by simp [hi], by simp⟩]
    · rintro ⟨_ | i', hi, rfl⟩; · exact .inl (by simp)
      rw [SimpleGraph.Walk.length_cons] at hi; exact .inr ⟨i', Nat.lt_of_succ_lt_succ hi, by simp⟩

private lemma getVert_transfer {V : Type*} {G H : SimpleGraph V} :
    ∀ {u v : V} (p : G.Walk u v) (hp : ∀ e ∈ p.edges, e ∈ H.edgeSet) (i : ℕ),
      (p.transfer H hp).getVert i = p.getVert i := by
  intro u v p hp i
  rcases le_or_gt i p.length with hi | hi
  · have hsup := SimpleGraph.Walk.support_transfer p hp
    have h1 : i < (p.transfer H hp).support.length := by
      rw [SimpleGraph.Walk.length_support, SimpleGraph.Walk.length_transfer]; omega
    have h2 : i < p.support.length := by rw [SimpleGraph.Walk.length_support]; omega
    rw [← SimpleGraph.Walk.support_getElem_eq_getVert (p.transfer H hp) h1,
      ← SimpleGraph.Walk.support_getElem_eq_getVert p h2]; simp_rw [hsup]
  · have h1 : (p.transfer H hp).length ≤ i := by rw [SimpleGraph.Walk.length_transfer]; omega
    rw [SimpleGraph.Walk.getVert_of_length_le _ h1, SimpleGraph.Walk.getVert_of_length_le _ hi.le]

private lemma mem_edgeSet_deleteArc_of_ne {V : Type*} {D : Digraph V} {u₀ v₀ x y : V}
    (hxy : D.toSimpleGraphInclusive.Adj x y) (hne : s(x, y) ≠ s(u₀, v₀)) :
    s(x, y) ∈ (deleteArc D u₀ v₀).toSimpleGraphInclusive.edgeSet := by
  rw [SimpleGraph.mem_edgeSet, toSimpleGraphInclusive_adj_iff']
  obtain ⟨hneq, hor⟩ := toSimpleGraphInclusive_adj_iff'.mp hxy
  refine ⟨hneq, hor.elim (fun h1 ↦ .inl ⟨h1, fun ⟨hx, hy⟩ ↦ hne (by subst hx hy; rfl)⟩)
    fun h2 ↦ .inr ⟨h2, fun ⟨hy, hx⟩ ↦ hne (by subst hx hy; exact Sym2.eq_swap)⟩⟩

private def IsInteriorActiveIn {V : Type*} (D₀ D : Digraph V) (C : Set V) {a b : V}
    (p : D.toSimpleGraphInclusive.Walk a b) : Prop :=
  ∀ k : ℕ, k + 1 < p.length →
    (D.Adj (p.getVert k) (p.getVert (k + 1)) ∧ D.Adj (p.getVert (k + 2)) (p.getVert (k + 1)) →
        p.getVert (k + 1) ∈ D₀.ancestralClosure C) ∧
      (¬ (D.Adj (p.getVert k) (p.getVert (k + 1)) ∧
          D.Adj (p.getVert (k + 2)) (p.getVert (k + 1))) → p.getVert (k + 1) ∉ C)

private lemma isInteriorActiveIn_copy {V : Type*} {D₀ D : Digraph V} {C : Set V}
    {a b a' b' : V} {p : D.toSimpleGraphInclusive.Walk a b} (hp : IsInteriorActiveIn D₀ D C p)
    (ha : a = a') (hb : b = b') : IsInteriorActiveIn D₀ D C (p.copy ha hb) := by
  subst ha hb; exact hp

private lemma isInteriorActiveIn_take {V : Type*} {D₀ D : Digraph V} {C : Set V} {a b : V}
    {p : D.toSimpleGraphInclusive.Walk a b} (hp : IsInteriorActiveIn D₀ D C p) (i : ℕ) :
    IsInteriorActiveIn D₀ D C (p.take i) := by
  intro k hk; rw [SimpleGraph.Walk.take_length] at hk
  simp only [SimpleGraph.Walk.take_getVert, Nat.min_eq_right (by omega : k ≤ i),
    Nat.min_eq_right (by omega : k + 1 ≤ i), Nat.min_eq_right (by omega : k + 2 ≤ i)]
  exact hp k (lt_of_lt_of_le hk (Nat.min_le_right _ _))

private lemma isInteriorActiveIn_drop {V : Type*} {D₀ D : Digraph V} {C : Set V} {a b : V}
    {p : D.toSimpleGraphInclusive.Walk a b} (hp : IsInteriorActiveIn D₀ D C p) (j : ℕ) :
    IsInteriorActiveIn D₀ D C (p.drop j) := by
  intro k hk; rw [SimpleGraph.Walk.drop_length] at hk
  simp only [SimpleGraph.Walk.drop_getVert, show j + (k + 1) = j + k + 1 by omega,
    show j + (k + 2) = j + k + 2 by omega]
  exact hp (j + k) (by omega)

private lemma isInteriorActiveIn_reverse {V : Type*} {D₀ D : Digraph V} {C : Set V} {a b : V}
    {p : D.toSimpleGraphInclusive.Walk a b} (hp : IsInteriorActiveIn D₀ D C p) :
    IsInteriorActiveIn D₀ D C p.reverse := by
  intro k hk; rw [SimpleGraph.Walk.length_reverse] at hk
  have h0 : p.reverse.getVert k = p.getVert (p.length - (k + 2) + 2) := by
    rw [SimpleGraph.Walk.getVert_reverse]; congr 1; omega
  have h1 : p.reverse.getVert (k + 1) = p.getVert (p.length - (k + 2) + 1) := by
    rw [SimpleGraph.Walk.getVert_reverse]; congr 1; omega
  rw [h0, h1, SimpleGraph.Walk.getVert_reverse p (k + 2)]
  obtain ⟨hcol, hnon⟩ := hp (p.length - (k + 2)) (by omega)
  exact ⟨fun h ↦ hcol ⟨h.2, h.1⟩, fun h ↦ hnon fun hc ↦ h ⟨hc.2, hc.1⟩⟩

private lemma getVert_append_left' {V : Type*} {G : SimpleGraph V} {a x b : V}
    (p : G.Walk a x) (q : G.Walk x b) {i : ℕ} (hi : i ≤ p.length) :
    (p.append q).getVert i = p.getVert i := by
  simp only [SimpleGraph.Walk.getVert_append', hi, ↓reduceIte]

private lemma getVert_append_right' {V : Type*} {G : SimpleGraph V} {a x b : V}
    (p : G.Walk a x) (q : G.Walk x b) {i : ℕ} (hi : p.length ≤ i) :
    (p.append q).getVert i = q.getVert (i - p.length) := by
  simp only [SimpleGraph.Walk.getVert_append, not_lt_of_ge hi, ↓reduceIte]

private lemma isInteriorActiveIn_append {V : Type*} {D₀ D : Digraph V} {C : Set V} {a x b : V}
    {p : D.toSimpleGraphInclusive.Walk a x} {q : D.toSimpleGraphInclusive.Walk x b}
    (hp : IsInteriorActiveIn D₀ D C p) (hq : IsInteriorActiveIn D₀ D C q)
    (hmid : 0 < p.length → 0 < q.length →
      (D.Adj (p.getVert (p.length - 1)) x ∧ D.Adj (q.getVert 1) x →
          x ∈ D₀.ancestralClosure C) ∧
        (¬ (D.Adj (p.getVert (p.length - 1)) x ∧ D.Adj (q.getVert 1) x) → x ∉ C)) :
    IsInteriorActiveIn D₀ D C (p.append q) := by
  intro k hk; rw [SimpleGraph.Walk.length_append] at hk
  rcases lt_trichotomy (k + 1) p.length with hlt | heq | hgt
  · rw [getVert_append_left' p q (by omega), getVert_append_left' p q (by omega),
      getVert_append_left' p q (by omega)]; exact hp k hlt
  · rw [show k = p.length - 1 by omega, getVert_append_left' p q (by omega),
      show p.length - 1 + 1 = p.length by omega, getVert_append_left' p q le_rfl,
      SimpleGraph.Walk.getVert_length, show p.length - 1 + 2 = p.length + 1 by omega,
      getVert_append_right' p q (by omega), Nat.add_sub_cancel_left]
    exact hmid (by omega) (by omega)
  · let j := k - p.length
    have h1 : (p.append q).getVert (k + 1) = q.getVert (j + 1) := by
      rw [getVert_append_right' p q (by omega)]; congr 1; omega
    have h2 : (p.append q).getVert (k + 2) = q.getVert (j + 2) := by
      rw [getVert_append_right' p q (by omega)]; congr 1; omega
    rw [getVert_append_right' p q (by omega), h1, h2]; exact hq j (by omega)

private lemma isInteriorActiveIn_of_isFwdWalk {V : Type*} {D₀ D : Digraph V} (hD : D.IsAcyclic)
    {C : Set V} {u v : V} {q : D.toSimpleGraphInclusive.Walk u v} (hq : IsFwdWalk D q)
    (hnoC : ∀ i < q.length, q.getVert i ∉ C) : IsInteriorActiveIn D₀ D C q :=
  fun k hk ↦ ⟨fun hc ↦ (hD.isOriented.not_adj_symm (hq (k + 1) hk) hc.2).elim,
    fun _ ↦ hnoC (k + 1) (by omega)⟩

private lemma isInteriorActiveIn_upgrade {V : Type*} {D₀ D : Digraph V} {C : Set V} {a b : V}
    {p : D.toSimpleGraphInclusive.Walk a b} (hp : IsInteriorActiveIn D D C p)
    (hcol : ∀ k : ℕ, k + 1 < p.length →
      D.Adj (p.getVert k) (p.getVert (k + 1)) → D.Adj (p.getVert (k + 2)) (p.getVert (k + 1)) →
      p.getVert (k + 1) ∈ D₀.ancestralClosure C) :
    IsInteriorActiveIn D₀ D C p :=
  fun k hk ↦ ⟨fun hc ↦ hcol k hk hc.1 hc.2, (hp k hk).2⟩

private lemma not_dSeparated_of_isInteriorActiveIn {V : Type*} {D' : Digraph V}
    (hD' : D'.IsAcyclic) {C : Set V} {a b u₀ v₀ : V} (w : D'.toSimpleGraphInclusive.Walk a b)
    (hstart : a ∉ C) (hend : b ∉ C) (havoid : s(u₀, v₀) ∉ w.edges)
    (hint : IsInteriorActiveIn (deleteArc D' u₀ v₀) D' C w) :
    ¬ (deleteArc D' u₀ v₀).DSeparated {a} {b} C := by
  let D'' := deleteArc D' u₀ v₀
  have hD'' : D''.IsAcyclic := hD'.anti (deleteArc_le D' u₀ v₀)
  have hedge : ∀ e ∈ w.edges, e ∈ D''.toSimpleGraphInclusive.edgeSet := by
    intro e he
    obtain ⟨i, hi, rfl⟩ := (mem_edges_iff_exists_getVert w).mp he
    refine mem_edgeSet_deleteArc_of_ne (w.adj_getVert_succ hi) fun heq ↦ havoid ?_
    exact heq ▸ (mem_edges_iff_exists_getVert w).mpr ⟨i, hi, rfl⟩
  let w'' : D''.toSimpleGraphInclusive.Walk a b := w.transfer _ hedge
  have hlen : w''.length = w.length := SimpleGraph.Walk.length_transfer w hedge
  have hvis : ∀ i, w''.getVert i = w.getVert i := getVert_transfer w hedge
  have hact : D''.IsActiveWalk C w'' := by
    refine ⟨hstart, hend, fun k hk ↦ ?_⟩
    rw [hlen] at hk
    simp only [hvis]
    refine ⟨fun ⟨h1, h2⟩ ↦ (hint k hk).1 ⟨h1.1, h2.1⟩, fun hnc ↦ ?_⟩
    refine (hint k hk).2 fun ⟨h1', h2'⟩ ↦ hnc ⟨?_, ?_⟩
    · refine ⟨h1', fun ⟨hx, hy⟩ ↦ havoid ?_⟩
      exact (mem_edges_iff_exists_getVert w).mpr ⟨k, by omega, by rw [hx, hy]⟩
    · refine ⟨h2', fun ⟨hx, hy⟩ ↦ havoid ?_⟩
      exact (mem_edges_iff_exists_getVert w).mpr ⟨k + 1, hk, by rw [hx, hy, Sym2.eq_swap]⟩
  exact mt hD''.dSeparated_iff_forall_not_isActiveWalk.mp fun hsep ↦ hsep rfl rfl w'' hact

private lemma collider_reflTransGen_deleteArc {V : Type*} {D' : Digraph V} {v : V} (u₀ v₀ : V) :
    ∀ {u : V} (q : D'.toSimpleGraphInclusive.Walk u v),
      IsFwdWalk D' q → (∀ i ≤ q.length, q.getVert i ≠ v₀) →
      ReflTransGen (deleteArc D' u₀ v₀).Adj u v
  | _, .nil, _, _ => .refl
  | u, .cons (v := y) _ rest, hq, havoid => by
    have hxy : D'.Adj u y := by simpa using hq 0 (Nat.succ_pos _)
    have hy : y ≠ v₀ := by simpa using havoid 1 (by simp)
    refine .head ⟨hxy, fun ⟨_, heq⟩ ↦ hy heq⟩
      (collider_reflTransGen_deleteArc u₀ v₀ rest
        (fun i hi ↦ by simpa using hq (i + 1) (Nat.succ_lt_succ hi))
        (fun i hi ↦ by simpa using havoid (i + 1) (by simp; omega)))

private lemma collider_not_mem_deleteArc_ancestralClosure {V : Type*} {D' : Digraph V}
    {C : Set V} {u v : V} (u₀ : V) {v₀ : V} {q : D'.toSimpleGraphInclusive.Walk u v}
    (hq : IsFwdWalk D' q) (hvC : v ∈ C) (havoid : ∀ i ≤ q.length, q.getVert i ≠ v₀) :
    u ∈ (deleteArc D' u₀ v₀).ancestralClosure C :=
  ⟨v, hvC, collider_reflTransGen_deleteArc u₀ v₀ q hq havoid⟩

private lemma fwdWalk_reflTransGen_deleteArc_of_edge_notMem {V : Type*} {D' : Digraph V}
    {v u₀ v₀ : V} : ∀ {u : V} (q : D'.toSimpleGraphInclusive.Walk u v),
      IsFwdWalk D' q → s(u₀, v₀) ∉ q.edges → ReflTransGen (deleteArc D' u₀ v₀).Adj u v
  | _, .nil, _, _ => .refl
  | u, .cons (v := y) _ rest, hq, havoid => by
    have hxy : D'.Adj u y := by simpa using hq 0 (Nat.succ_pos _)
    have hne : s(u, y) ≠ s(u₀, v₀) := fun h ↦ havoid (h ▸ List.mem_cons_self)
    exact .head ⟨hxy, fun ⟨h1, h2⟩ ↦ hne (by rw [h1, h2])⟩
      (fwdWalk_reflTransGen_deleteArc_of_edge_notMem rest
        (fun i hi ↦ by simpa using hq (i + 1) (Nat.succ_lt_succ hi))
        (fun hmem ↦ havoid (List.mem_cons_of_mem _ hmem)))

private lemma notMem_edges_take_of_le {V : Type*} {G : SimpleGraph V} {a b : V}
    {p : G.Walk a b} (hp : p.IsPath) {j k : ℕ} (hjk : j ≤ k) (hk : k < p.length) :
    s(p.getVert k, p.getVert (k + 1)) ∉ (p.take j).edges := by
  intro hmem
  obtain ⟨i, hi, heq⟩ := (mem_edges_iff_exists_getVert (p.take j)).mp hmem
  rw [SimpleGraph.Walk.take_length, Nat.min_eq_left (by omega)] at hi
  simp only [SimpleGraph.Walk.take_getVert, Nat.min_eq_right (by omega : i ≤ j),
    Nat.min_eq_right (by omega : i + 1 ≤ j)] at heq
  rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨_, h2⟩
  · have : i + 1 = k + 1 := hp.getVert_injOn (by simp; omega) (by simp; omega) h2.symm
    omega
  · have : i = k + 1 := hp.getVert_injOn (by simp; omega) (by simp; omega) h2.symm
    omega

private lemma notMem_edges_drop_of_lt {V : Type*} {G : SimpleGraph V} {a b : V}
    {p : G.Walk a b} (hp : p.IsPath) {k m : ℕ} (hkm : k < m) (hm : m ≤ p.length)
    (x : V) : s(x, p.getVert k) ∉ (p.drop m).edges := by
  intro hmem
  obtain ⟨i, hi, heq⟩ := (mem_edges_iff_exists_getVert (p.drop m)).mp hmem
  rw [SimpleGraph.Walk.drop_length] at hi
  simp only [SimpleGraph.Walk.drop_getVert] at heq
  rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨_, h2⟩
  · have : m + (i + 1) = k := hp.getVert_injOn (by simp; omega) (by simp; omega) h2.symm
    omega
  · have : m + i = k := hp.getVert_injOn (by simp; omega) (by simp; omega) h2.symm
    omega

private lemma notMem_edges_fwdWalk_take {V : Type*} {D' : Digraph V} (hD' : D'.IsAcyclic)
    {u₀ v₀ c : V} (hadj : D'.Adj u₀ v₀) {q : D'.toSimpleGraphInclusive.Walk v₀ c}
    (hqf : IsFwdWalk D' q) (hqp : q.IsPath) {t : ℕ} (ht : t ≤ q.length) :
    s(u₀, v₀) ∉ (q.take t).edges := by
  intro hmem
  obtain ⟨i, hi, heq⟩ := (mem_edges_iff_exists_getVert (q.take t)).mp hmem
  rw [SimpleGraph.Walk.take_length, Nat.min_eq_left ht] at hi
  simp only [SimpleGraph.Walk.take_getVert, Nat.min_eq_right (by omega : i ≤ t),
    Nat.min_eq_right (by omega : i + 1 ≤ t)] at heq
  rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, h2⟩
  · have : i + 1 = 0 := hqp.getVert_injOn (by simp; omega) (by simp)
      (h2.symm.trans (SimpleGraph.Walk.getVert_zero q).symm)
    omega
  · have hi0 : i = 0 := hqp.getVert_injOn (by simp; omega) (by simp)
      (h2.symm.trans (SimpleGraph.Walk.getVert_zero q).symm)
    have h0 := hqf 0 (by omega)
    rw [SimpleGraph.Walk.getVert_zero] at h0
    rw [hi0, zero_add] at h1
    exact hD'.isOriented.not_adj_symm hadj (h1.symm ▸ h0)

private lemma isColliderIdx_reverse {V : Type*} {D : Digraph V} {a b : V}
    {p : D.toSimpleGraphInclusive.Walk a b} {k : ℕ} (hk : k + 1 < p.length) :
    IsColliderIdx D p.reverse k ↔ IsColliderIdx D p (p.length - (k + 2)) := by
  have hrev_len : p.reverse.length = p.length := SimpleGraph.Walk.length_reverse p
  have hk' : p.length - (k + 2) + 1 < p.length := by omega
  have h0 : p.reverse.getVert k = p.getVert (p.length - (k + 2) + 2) := by
    rw [SimpleGraph.Walk.getVert_reverse]; congr 1; omega
  have h1 : p.reverse.getVert (k + 1) = p.getVert (p.length - (k + 2) + 1) := by
    rw [SimpleGraph.Walk.getVert_reverse]; congr 1; omega
  have h2 : p.reverse.getVert (k + 2) = p.getVert (p.length - (k + 2)) := by
    rw [SimpleGraph.Walk.getVert_reverse]
  simp only [IsColliderIdx, hrev_len, hk, hk', h0, h1, h2, true_and, and_comm]

private lemma not_isColliderVert_of_adj {V : Type*} {D : Digraph V} {a b : V}
    {p : D.toSimpleGraphInclusive.Walk a b} (hp : p.IsPath) {i : ℕ} (hi : i ≤ p.length) :
    ¬ IsColliderVert D p (p.getVert i) ↔
      ∀ k : ℕ, IsColliderIdx D p k → k + 1 ≠ i := by
  refine ⟨fun hnot k hk heq ↦ hnot ⟨k, hk, congrArg p.getVert heq⟩, fun h ⟨k, hk, heq⟩ ↦ ?_⟩
  exact h k hk (hp.getVert_injOn (by rw [Set.mem_ofPred_eq]; exact hk.1.le)
    (by rw [Set.mem_ofPred_eq]; exact hi) heq)

private lemma topologicalOrdering_lt_of_transGen {V : Type*} [Fintype V] {D : Digraph V}
    (hD : D.IsAcyclic) {σ : Fin (Fintype.card V) ≃ V} (hσ : D.IsTopologicalOrdering σ)
    {u v : V} (h : TransGen D.Adj u v) : σ.symm u < σ.symm v := by
  have hlt := hD.isTopologicalOrdering_iff_adj_imp_lt.mp hσ
  induction h with
  | single hadj => exact hlt hadj
  | tail _ hadj ih => exact ih.trans (hlt hadj)

private lemma isInteriorActiveIn_take_deleteArc {V : Type*} {D' : Digraph V} {C : Set V}
    {a b u₀ v₀ : V} {p : D'.toSimpleGraphInclusive.Walk a b} (hp : D'.IsActiveTrail C p)
    {k j : ℕ} (hjk : j ≤ k + 1)
    (hcol : ∀ i, i + 1 < p.length → i + 1 ≠ k + 1 →
      D'.Adj (p.getVert i) (p.getVert (i + 1)) →
      D'.Adj (p.getVert (i + 2)) (p.getVert (i + 1)) →
      p.getVert (i + 1) ∈ (deleteArc D' u₀ v₀).ancestralClosure C) :
    IsInteriorActiveIn (deleteArc D' u₀ v₀) D' C (p.take j) := by
  refine isInteriorActiveIn_upgrade (isInteriorActiveIn_take hp.1.2.2 j) fun i hi h1 h2 ↦ ?_
  rw [SimpleGraph.Walk.take_length] at hi
  have hip : i + 1 < p.length := lt_of_lt_of_le hi (Nat.min_le_right _ _)
  simp only [SimpleGraph.Walk.take_getVert, Nat.min_eq_right (by omega : i ≤ j),
    Nat.min_eq_right (by omega : i + 1 ≤ j), Nat.min_eq_right (by omega : i + 2 ≤ j)]
    at h1 h2 ⊢
  exact hcol i hip (by omega) h1 h2

private lemma isInteriorActiveIn_drop_deleteArc {V : Type*} {D' : Digraph V} {C : Set V}
    {a b u₀ v₀ : V} {p : D'.toSimpleGraphInclusive.Walk a b} (hp : D'.IsActiveTrail C p)
    {k m : ℕ} (hkm : k + 1 ≤ m)
    (hcol : ∀ i, i + 1 < p.length → i + 1 ≠ k + 1 →
      D'.Adj (p.getVert i) (p.getVert (i + 1)) →
      D'.Adj (p.getVert (i + 2)) (p.getVert (i + 1)) →
      p.getVert (i + 1) ∈ (deleteArc D' u₀ v₀).ancestralClosure C) :
    IsInteriorActiveIn (deleteArc D' u₀ v₀) D' C (p.drop m) := by
  refine isInteriorActiveIn_upgrade (isInteriorActiveIn_drop hp.1.2.2 m) fun i hi h1 h2 ↦ ?_
  rw [SimpleGraph.Walk.drop_length] at hi
  simp only [SimpleGraph.Walk.drop_getVert, show m + (i + 1) = m + i + 1 by omega,
    show m + (i + 2) = m + i + 2 by omega] at h1 h2 ⊢
  exact hcol (m + i) (by omega) (by omega) h1 h2

private lemma isInteriorActiveIn_fwdTake_rev {V : Type*} {D₀ D' : Digraph V} (hD' : D'.IsAcyclic)
    {C : Set V} {u v x : V} {q : D'.toSimpleGraphInclusive.Walk u v} (hqf : IsFwdWalk D' q)
    (hnoC : ∀ i < q.length, q.getVert i ∉ C) {t : ℕ} (ht : t ≤ q.length)
    (heq : q.getVert t = x) :
    IsInteriorActiveIn D₀ D' C ((q.take t).reverse.copy heq rfl) :=
  isInteriorActiveIn_copy (isInteriorActiveIn_reverse
    (isInteriorActiveIn_of_isFwdWalk hD' (isFwdWalk_take hqf t) fun i hi ↦ by
      rw [SimpleGraph.Walk.take_length, Nat.min_eq_left ht] at hi
      rw [SimpleGraph.Walk.take_getVert, Nat.min_eq_right hi.le]
      exact hnoC i (by omega))) _ _

private lemma q_disjoint_trail_of_edgeMinimal {V : Type*} [Finite V] {D' : Digraph V}
    (hD' : D'.IsAcyclic) {C : Set V} {a b : V} (hab : a ≠ b)
    (hmin : ∀ u v : V, D'.Adj u v → (deleteArc D' u v).DSeparated {a} {b} C)
    (q_fn : ∀ u ∈ D'.ancestralClosure C,
      Σ c : V, {q : D'.toSimpleGraphInclusive.Walk u c //
        c ∈ C ∧ IsFwdWalk D' q ∧ q.IsPath ∧ ∀ i < q.length, q.getVert i ∉ C}) :
    ∀ {x y : V} {p : D'.toSimpleGraphInclusive.Walk x y}, D'.IsActiveTrail C p →
      ({x, y} : Set V) = {a, b} →
      ∀ (k : ℕ) (_ : IsColliderIdx D' p k)
        (hmem : p.getVert (k + 1) ∈ D'.ancestralClosure C),
        ∀ t : ℕ, 0 < t → t ≤ (q_fn _ hmem).2.val.length →
          (q_fn _ hmem).2.val.getVert t ∉ p.support := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨σ, hσ⟩ := hD'.exists_isTopologicalOrdering
  by_contra hbad
  push Not at hbad
  have hex : ∃ n : ℕ, ∃ (x y : V) (p : D'.toSimpleGraphInclusive.Walk x y),
      D'.IsActiveTrail C p ∧ ({x, y} : Set V) = {a, b} ∧
      ∃ (k : ℕ) (_ : IsColliderIdx D' p k) (hmem : p.getVert (k + 1) ∈ D'.ancestralClosure C),
        (σ.symm (p.getVert (k + 1))).val = n ∧
        ∃ t : ℕ, 0 < t ∧ t ≤ (q_fn _ hmem).2.val.length ∧
          (q_fn _ hmem).2.val.getVert t ∈ p.support := by
    obtain ⟨x, y, p, hp, hxy, k, hk, hmem, t, ht0, htle, hsup⟩ := hbad
    exact ⟨(σ.symm (p.getVert (k + 1))).val, x, y, p, hp, hxy, k, hk, hmem, rfl, t, ht0, htle, hsup⟩
  set n₀ := Nat.find hex
  obtain ⟨x, y, p, hp, hxy, k, hk, hmem, hord, t, ht0, htle, hsup⟩ := Nat.find_spec hex
  obtain ⟨j, hj_eq, hjle⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hsup
  have hjne : j ≠ k + 1 := by
    rintro rfl
    have : 0 = t := (q_fn _ hmem).2.property.2.2.1.getVert_injOn (by simp) (by simp [htle])
      ((SimpleGraph.Walk.getVert_zero _).trans hj_eq)
    omega
  have hwlog : ∀ {x' y' : V} (p' : D'.toSimpleGraphInclusive.Walk x' y'),
      D'.IsActiveTrail C p' → ({x', y'} : Set V) = {a, b} →
      ∀ (k' : ℕ) (hk' : IsColliderIdx D' p' k')
        (hmem' : p'.getVert (k' + 1) ∈ D'.ancestralClosure C),
        (σ.symm (p'.getVert (k' + 1))).val = n₀ →
        ∀ (t' : ℕ), 0 < t' → t' ≤ (q_fn _ hmem').2.val.length →
          ∀ j' < k' + 1, (q_fn _ hmem').2.val.getVert t' = p'.getVert j' → False := by
    intro x' y' p' hp' hxy' k' hk' hmem' hord' t' ht'0 ht'le j' hj'lt hj'eq
    have hklen : k' + 1 < p'.length := hk'.1
    let qk := (q_fn _ hmem').2.val
    have hqk_c : (q_fn _ hmem').1 ∈ C := (q_fn _ hmem').2.property.1
    have hqk_fwd : IsFwdWalk D' qk := (q_fn _ hmem').2.property.2.1
    have hqk_path : qk.IsPath := (q_fn _ hmem').2.property.2.2.1
    have hqk_noC : ∀ i < qk.length, qk.getVert i ∉ C := (q_fn _ hmem').2.property.2.2.2
    have hjk' : j' ≠ k' := by
      rintro rfl
      have htr := isFwdWalk_transGen_getVert hqk_fwd ht'0 ht'le
      rw [hj'eq, SimpleGraph.Walk.getVert_zero] at htr
      exact hD'.not_transGen_self _ (htr.tail hk'.2.1)
    have hj'lt_k : j' < k' := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hj'lt) hjk'
    let u₀ := p'.getVert k'
    let v₀ := p'.getVert (k' + 1)
    let D'' := deleteArc D' u₀ v₀
    let q_seg : D'.toSimpleGraphInclusive.Walk (p'.getVert j') v₀ :=
      (qk.take t').reverse.copy hj'eq rfl
    have hq_len : q_seg.length = t' := by
      rw [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_reverse,
        SimpleGraph.Walk.take_length, Nat.min_eq_left ht'le]
    have hq_get : ∀ s ≤ t', q_seg.getVert s = qk.getVert (t' - s) := fun s hs ↦ by
      rw [SimpleGraph.Walk.getVert_copy, SimpleGraph.Walk.getVert_reverse,
        SimpleGraph.Walk.take_length, Nat.min_eq_left ht'le,
        SimpleGraph.Walk.take_getVert, Nat.min_eq_right (by omega : t' - s ≤ t')]
    let w : D'.toSimpleGraphInclusive.Walk x' y' :=
      ((p'.take j').append q_seg).append (p'.drop (k' + 1))
    have hw_avoid : s(u₀, v₀) ∉ w.edges := by
      simp only [w, q_seg, SimpleGraph.Walk.edges_append, SimpleGraph.Walk.edges_copy,
        SimpleGraph.Walk.edges_reverse, List.mem_append, List.mem_reverse, not_or]
      exact ⟨⟨notMem_edges_take_of_le hp'.2 hj'lt_k.le (by omega),
        notMem_edges_fwdWalk_take hD' hk'.2.1 hqk_fwd hqk_path ht'le⟩,
        by simpa only [Sym2.eq_swap] using
          notMem_edges_drop_of_lt hp'.2 (by omega : k' < k' + 1) hklen.le v₀⟩
    have hq_int : IsInteriorActiveIn D'' D' C q_seg :=
      isInteriorActiveIn_fwdTake_rev hD' hqk_fwd hqk_noC ht'le hj'eq
    have hcol_p : ∀ i, i + 1 < p'.length → i + 1 ≠ k' + 1 →
        D'.Adj (p'.getVert i) (p'.getVert (i + 1)) →
        D'.Adj (p'.getVert (i + 2)) (p'.getVert (i + 1)) →
        p'.getVert (i + 1) ∈ D''.ancestralClosure C := by
      intro i hi hne h1 h2
      have hmem_m := (hp'.1.2.2 i hi).1 ⟨h1, h2⟩
      refine collider_not_mem_deleteArc_ancestralClosure u₀ (q_fn _ hmem_m).2.property.2.1
        (q_fn _ hmem_m).2.property.1 fun s hs heqs ↦ ?_
      rcases eq_or_lt_of_le (Nat.zero_le s) with rfl | hs0
      · rw [SimpleGraph.Walk.getVert_zero] at heqs
        exact hne (hp'.2.getVert_injOn (by simp; omega) (by simp; omega) heqs)
      · have hlt_n0 : (σ.symm (p'.getVert (i + 1))).val < n₀ := by
          rw [← hord']
          have htr := isFwdWalk_transGen_getVert (q_fn _ hmem_m).2.property.2.1 hs0 hs
          rw [SimpleGraph.Walk.getVert_zero, heqs] at htr
          exact topologicalOrdering_lt_of_transGen hD' hσ htr
        exact Nat.find_min hex hlt_n0 ⟨x', y', p', hp', hxy', i, ⟨hi, h1, h2⟩, hmem_m, rfl,
          s, hs0, hs, heqs ▸ SimpleGraph.Walk.getVert_mem_support p' (k' + 1)⟩
    have hmid1 : IsInteriorActiveIn D'' D' C ((p'.take j').append q_seg) := by
      refine isInteriorActiveIn_append
        (isInteriorActiveIn_take_deleteArc hp' (by omega) hcol_p) hq_int fun hpos1 _ ↦ ?_
      rw [SimpleGraph.Walk.take_length, Nat.min_eq_left (by omega)] at hpos1
      have hno_v0 : ∀ s ≤ (qk.drop t').length, (qk.drop t').getVert s ≠ v₀ := by
        intro s hs heqs
        rw [SimpleGraph.Walk.drop_getVert] at heqs
        have hs' : t' + s ≤ qk.length := by
          have hs_le : s ≤ qk.length - t' := by simpa [SimpleGraph.Walk.drop_length] using hs
          have hqt : t' ≤ qk.length := ht'le
          omega
        have : t' + s = 0 := hqk_path.getVert_injOn (by simp [hs']) (by simp)
          (heqs.trans (SimpleGraph.Walk.getVert_zero qk).symm)
        omega
      refine ⟨fun _ ↦ hj'eq ▸
        collider_not_mem_deleteArc_ancestralClosure u₀ (isFwdWalk_drop hqk_fwd t') hqk_c hno_v0,
        fun hnc ↦ ?_⟩
      have hq1 : D'.Adj (q_seg.getVert 1) (p'.getVert j') := by
        have hadj : D'.Adj (qk.getVert (t' - 1)) (qk.getVert t') := by
          simpa [show t' - 1 + 1 = t' by omega] using
            hqk_fwd (t' - 1) (lt_of_lt_of_le (by omega) ht'le)
        rwa [hq_get 1 ht'0, ← hj'eq]
      have hnot_fwd : ¬ D'.Adj (p'.getVert (j' - 1)) (p'.getVert j') := by
        intro hf; apply hnc; refine ⟨?_, hq1⟩
        rw [SimpleGraph.Walk.take_length, Nat.min_eq_left (by omega),
          SimpleGraph.Walk.take_getVert, Nat.min_eq_right (by omega : j' - 1 ≤ j')]
        exact hf
      have hj1 : j' - 1 + 1 = j' := by omega
      exact hj1 ▸ (hp'.1.2.2 (j' - 1) (by omega)).2 fun hc ↦ hnot_fwd (hj1 ▸ hc.1)
    have hw_int : IsInteriorActiveIn D'' D' C w := by
      refine isInteriorActiveIn_append hmid1
        (isInteriorActiveIn_drop_deleteArc hp' le_rfl hcol_p) fun _ _ ↦ ?_
      have hget_l : ((p'.take j').append q_seg).getVert
          (((p'.take j').append q_seg).length - 1) = qk.getVert 1 := by
        rw [SimpleGraph.Walk.length_append, hq_len, getVert_append_right' _ _ (by omega),
          show (p'.take j').length + t' - 1 - (p'.take j').length = t' - 1 by omega,
          hq_get (t' - 1) (by omega), show t' - (t' - 1) = 1 by omega]
      have hno_col : ¬ D'.Adj (qk.getVert 1) v₀ :=
        hD'.isOriented.not_adj_symm
          (by simpa [v₀, qk] using hqk_fwd 0 (lt_of_lt_of_le ht'0 ht'le))
      exact ⟨fun hc ↦ (hno_col (hget_l ▸ hc.1)).elim,
        fun _ ↦ by simpa [v₀, qk] using hqk_noC 0 (lt_of_lt_of_le ht'0 ht'le)⟩
    have hnot_sep : ¬ D''.DSeparated {x'} {y'} C :=
      not_dSeparated_of_isInteriorActiveIn hD' w hp'.1.1 hp'.1.2.1 hw_avoid hw_int
    have hsep_xy : D''.DSeparated {x'} {y'} C := by
      have ha_mem : a ∈ ({x', y'} : Set V) := by rw [hxy']; simp
      have hb_mem : b ∈ ({x', y'} : Set V) := by rw [hxy']; simp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha_mem hb_mem
      rcases ha_mem with rfl | rfl <;> rcases hb_mem with rfl | rfl
      · exact (hab rfl).elim
      · exact hmin u₀ v₀ hk'.2.1
      · exact (hmin u₀ v₀ hk'.2.1).symm
      · exact (hab rfl).elim
    exact hnot_sep hsep_xy
  rcases lt_or_gt_of_ne hjne with hjlt | hjgt
  · exact hwlog p hp hxy k hk hmem hord t ht0 htle j hjlt hj_eq.symm
  · have hrev_len : p.reverse.length = p.length := SimpleGraph.Walk.length_reverse p
    let k' := p.length - (k + 2)
    have hk' : IsColliderIdx D' p.reverse k' := by
      rw [isColliderIdx_reverse (by omega : k' + 1 < p.length)]
      simpa [k', show p.length - (p.length - (k + 2) + 2) = k by omega] using hk
    have hvert_eq : p.reverse.getVert (k' + 1) = p.getVert (k + 1) := by
      rw [SimpleGraph.Walk.getVert_reverse]; congr 1; omega
    have hmem' : p.reverse.getVert (k' + 1) ∈ D'.ancestralClosure C := hvert_eq ▸ hmem
    have hj'_eq : p.reverse.getVert (p.length - j) = p.getVert j := by
      rw [SimpleGraph.Walk.getVert_reverse, Nat.sub_sub_self hjle]
    have haux : ∀ (v' : V), v' = p.getVert (k + 1) →
        ∀ (hmem'' : v' ∈ D'.ancestralClosure C),
          (t ≤ (q_fn v' hmem'').2.val.length →
            (q_fn v' hmem'').2.val.getVert t = p.getVert j → False) → False := by
      rintro v' rfl hmem'' hfn; exact hfn htle hj_eq.symm
    exact haux _ hvert_eq hmem' fun htle' hjeq' ↦
      hwlog p.reverse hp.reverse (by rw [Set.pair_comm, hxy]) k' hk' hmem'
        (by rw [hvert_eq]; exact hord) t ht0 htle' (p.length - j) (by omega)
        (by rw [hj'_eq]; exact hjeq')

private lemma q_pairwise_disjoint_of_edgeMinimal {V : Type*} [Finite V] {D' : Digraph V}
    (hD' : D'.IsAcyclic) {C : Set V} {a b : V} (hab : a ≠ b)
    (hmin : ∀ u v : V, D'.Adj u v → (deleteArc D' u v).DSeparated {a} {b} C)
    (q_fn : ∀ u ∈ D'.ancestralClosure C,
      Σ c : V, {q : D'.toSimpleGraphInclusive.Walk u c //
        c ∈ C ∧ IsFwdWalk D' q ∧ q.IsPath ∧ ∀ i < q.length, q.getVert i ∉ C})
    {p : D'.toSimpleGraphInclusive.Walk a b} (hp : D'.IsActiveTrail C p)
    {k₁ k₂ : ℕ} (hk₁ : IsColliderIdx D' p k₁) (hk₂ : IsColliderIdx D' p k₂)
    (hmem₁ : p.getVert (k₁ + 1) ∈ D'.ancestralClosure C)
    (hmem₂ : p.getVert (k₂ + 1) ∈ D'.ancestralClosure C)
    (hne : k₁ ≠ k₂) {t₁ t₂ : ℕ}
    (ht₁0 : 0 < t₁) (ht₁le : t₁ ≤ (q_fn _ hmem₁).2.val.length)
    (ht₂0 : 0 < t₂) (ht₂le : t₂ ≤ (q_fn _ hmem₂).2.val.length) :
    (q_fn _ hmem₁).2.val.getVert t₁ ≠ (q_fn _ hmem₂).2.val.getVert t₂ := by
  have hq_disj := q_disjoint_trail_of_edgeMinimal hD' hab hmin q_fn hp (by simp)
  have hwlog : ∀ {j₁ j₂ : ℕ} (hj₁ : IsColliderIdx D' p j₁) (hj₂ : IsColliderIdx D' p j₂)
      (hm₁ : p.getVert (j₁ + 1) ∈ D'.ancestralClosure C)
      (hm₂ : p.getVert (j₂ + 1) ∈ D'.ancestralClosure C)
      {s₁ s₂ : ℕ}, j₁ < j₂ → 0 < s₁ → s₁ ≤ (q_fn _ hm₁).2.val.length →
      0 < s₂ → s₂ ≤ (q_fn _ hm₂).2.val.length →
      (q_fn _ hm₁).2.val.getVert s₁ = (q_fn _ hm₂).2.val.getVert s₂ → False := by
    intro j₁ j₂ hj₁ hj₂ hm₁ hm₂ s₁ s₂ hjlt hs₁0 hs₁le hs₂0 hs₂le h_eq
    have hj₁len : j₁ + 1 < p.length := hj₁.1
    have hj₂len : j₂ + 1 < p.length := hj₂.1
    have hgap : j₁ + 2 < j₂ + 1 := by
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hjlt) with rfl | hgt
      · exact (hD'.isOriented.not_adj_symm hj₁.2.2 hj₂.2.1).elim
      · omega
    let q₁ := (q_fn _ hm₁).2.val
    let q₂ := (q_fn _ hm₂).2.val
    have hq₁_c : (q_fn _ hm₁).1 ∈ C := (q_fn _ hm₁).2.property.1
    have hq₁_fwd : IsFwdWalk D' q₁ := (q_fn _ hm₁).2.property.2.1
    have hq₁_path : q₁.IsPath := (q_fn _ hm₁).2.property.2.2.1
    have hq₁_noC : ∀ i < q₁.length, q₁.getVert i ∉ C := (q_fn _ hm₁).2.property.2.2.2
    have hq₂_fwd : IsFwdWalk D' q₂ := (q_fn _ hm₂).2.property.2.1
    have hq₂_noC : ∀ i < q₂.length, q₂.getVert i ∉ C := (q_fn _ hm₂).2.property.2.2.2
    let u₀ := p.getVert (j₁ + 2)
    let v₀ := p.getVert (j₁ + 1)
    let D'' := deleteArc D' u₀ v₀
    let q₁_seg : D'.toSimpleGraphInclusive.Walk v₀ (q₁.getVert s₁) := q₁.take s₁
    let q₂_seg : D'.toSimpleGraphInclusive.Walk (q₁.getVert s₁) (p.getVert (j₂ + 1)) :=
      (q₂.take s₂).reverse.copy h_eq.symm rfl
    have hq₁seg_len : q₁_seg.length = s₁ := by
      rw [SimpleGraph.Walk.take_length, Nat.min_eq_left hs₁le]
    have hq₂seg_len : q₂_seg.length = s₂ := by
      rw [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_reverse,
        SimpleGraph.Walk.take_length, Nat.min_eq_left hs₂le]
    have hq₂seg_get : ∀ s ≤ s₂, q₂_seg.getVert s = q₂.getVert (s₂ - s) := fun s hs ↦ by
      rw [SimpleGraph.Walk.getVert_copy, SimpleGraph.Walk.getVert_reverse,
        SimpleGraph.Walk.take_length, Nat.min_eq_left hs₂le,
        SimpleGraph.Walk.take_getVert, Nat.min_eq_right (by omega : s₂ - s ≤ s₂)]
    let q_mid := q₁_seg.append q₂_seg
    let w : D'.toSimpleGraphInclusive.Walk a b :=
      ((p.take (j₁ + 1)).append q_mid).append (p.drop (j₂ + 1))
    have hw_avoid : s(u₀, v₀) ∉ w.edges := by
      simp only [w, q_mid, q₁_seg, q₂_seg, SimpleGraph.Walk.edges_append,
        SimpleGraph.Walk.edges_copy, SimpleGraph.Walk.edges_reverse, List.mem_append,
        List.mem_reverse, not_or]
      refine ⟨⟨by simpa only [Sym2.eq_swap] using
        notMem_edges_take_of_le hp.2 le_rfl (by omega : j₁ + 1 < p.length),
        ⟨notMem_edges_fwdWalk_take hD' hj₁.2.2 hq₁_fwd hq₁_path hs₁le, fun h3 ↦ ?_⟩⟩,
        notMem_edges_drop_of_lt hp.2 (by omega : j₁ + 1 < j₂ + 1) hj₂len.le u₀⟩
      obtain ⟨i, hi, heq⟩ := (mem_edges_iff_exists_getVert (q₂.take s₂)).mp h3
      rw [SimpleGraph.Walk.take_length, Nat.min_eq_left hs₂le] at hi
      simp only [SimpleGraph.Walk.take_getVert, Nat.min_eq_right (by omega : i ≤ s₂),
        Nat.min_eq_right (by omega : i + 1 ≤ s₂)] at heq
      have hnot_sup := hq_disj j₂ hj₂ hm₂ (i + 1) (Nat.succ_pos _) (by omega)
      rcases Sym2.eq_iff.mp heq with ⟨_, hv⟩ | ⟨hu, _⟩
      · exact hnot_sup (hv ▸ SimpleGraph.Walk.getVert_mem_support p (j₁ + 1))
      · exact hnot_sup (hu ▸ SimpleGraph.Walk.getVert_mem_support p (j₁ + 2))
    have hq₁_int : IsInteriorActiveIn D'' D' C q₁_seg :=
      isInteriorActiveIn_of_isFwdWalk hD' (isFwdWalk_take hq₁_fwd s₁) fun i hi ↦ by
        have hi' : i < s₁ := by rwa [hq₁seg_len] at hi
        rw [SimpleGraph.Walk.take_getVert, Nat.min_eq_right hi'.le]
        exact hq₁_noC i (lt_of_lt_of_le hi' hs₁le)
    have hq₂_int : IsInteriorActiveIn D'' D' C q₂_seg :=
      isInteriorActiveIn_fwdTake_rev hD' hq₂_fwd hq₂_noC hs₂le h_eq.symm
    have hmid_q : IsInteriorActiveIn D'' D' C q_mid := by
      refine isInteriorActiveIn_append hq₁_int hq₂_int fun _ _ ↦ ?_
      have hno_v0 : ∀ s ≤ (q₁.drop s₁).length, (q₁.drop s₁).getVert s ≠ v₀ := by
        intro s hs heqs
        rw [SimpleGraph.Walk.drop_getVert] at heqs
        have hs' : s₁ + s ≤ (q_fn _ hm₁).2.val.length := by
          have hs_le : s ≤ q₁.length - s₁ := by simpa [SimpleGraph.Walk.drop_length] using hs
          dsimp only [q₁] at hs_le; omega
        exact hq_disj j₁ hj₁ hm₁ (s₁ + s) (by omega) hs'
          (heqs ▸ SimpleGraph.Walk.getVert_mem_support p (j₁ + 1))
      have hreach := collider_not_mem_deleteArc_ancestralClosure u₀
        (isFwdWalk_drop hq₁_fwd s₁) hq₁_c hno_v0
      refine ⟨fun _ ↦ by simpa [q₁] using hreach, fun hnc ↦ (hnc ⟨?_, ?_⟩).elim⟩
      · rw [hq₁seg_len, SimpleGraph.Walk.take_getVert, Nat.min_eq_right (by omega : s₁ - 1 ≤ s₁)]
        simpa [show s₁ - 1 + 1 = s₁ by omega] using
          hq₁_fwd (s₁ - 1) (lt_of_lt_of_le (Nat.sub_lt hs₁0 Nat.one_pos) hs₁le)
      · rw [hq₂seg_get 1 hs₂0, h_eq]
        simpa [show s₂ - 1 + 1 = s₂ by omega] using
          hq₂_fwd (s₂ - 1) (lt_of_lt_of_le (Nat.sub_lt hs₂0 Nat.one_pos) hs₂le)
    have hcol_p : ∀ i, i + 1 < p.length → i + 1 ≠ j₁ + 1 →
        D'.Adj (p.getVert i) (p.getVert (i + 1)) →
        D'.Adj (p.getVert (i + 2)) (p.getVert (i + 1)) →
        p.getVert (i + 1) ∈ D''.ancestralClosure C := by
      intro i hi hne h1 h2
      have hmem_i := (hp.1.2.2 i hi).1 ⟨h1, h2⟩
      refine collider_not_mem_deleteArc_ancestralClosure u₀ (q_fn _ hmem_i).2.property.2.1
        (q_fn _ hmem_i).2.property.1 fun s hs heqs ↦ ?_
      rcases eq_or_lt_of_le (Nat.zero_le s) with rfl | hs0
      · exact hne (hp.2.getVert_injOn (by simp; omega) (by simp; omega)
          ((SimpleGraph.Walk.getVert_zero _).symm.trans heqs))
      · exact hq_disj i ⟨hi, h1, h2⟩ hmem_i s hs0 hs
          (heqs ▸ SimpleGraph.Walk.getVert_mem_support p (j₁ + 1))
    have hmid_1 : IsInteriorActiveIn D'' D' C ((p.take (j₁ + 1)).append q_mid) := by
      refine isInteriorActiveIn_append
        (isInteriorActiveIn_take_deleteArc hp le_rfl hcol_p) hmid_q fun _ _ ↦ ?_
      have hq1 : q_mid.getVert 1 = q₁.getVert 1 := by
        rw [getVert_append_left' _ _ (by rw [hq₁seg_len]; omega),
          SimpleGraph.Walk.take_getVert, Nat.min_eq_right (by omega)]
      have hno : ¬ D'.Adj (q₁.getVert 1) v₀ :=
        hD'.isOriented.not_adj_symm
          (by simpa [v₀, q₁] using hq₁_fwd 0 (lt_of_lt_of_le hs₁0 hs₁le))
      exact ⟨fun hc ↦ (hno (hq1 ▸ hc.2)).elim,
        fun _ ↦ by simpa [v₀, q₁] using hq₁_noC 0 (lt_of_lt_of_le hs₁0 hs₁le)⟩
    have hw_int : IsInteriorActiveIn D'' D' C w := by
      refine isInteriorActiveIn_append hmid_1
        (isInteriorActiveIn_drop_deleteArc hp (by omega : j₁ + 1 ≤ j₂ + 1) hcol_p) fun _ _ ↦ ?_
      have hlen_take1 : (p.take (j₁ + 1)).length = j₁ + 1 := by
        rw [SimpleGraph.Walk.take_length, Nat.min_eq_left (by omega)]
      have hlen_mid : q_mid.length = s₁ + s₂ := by
        rw [SimpleGraph.Walk.length_append, hq₁seg_len, hq₂seg_len]
      have hget_r : (((p.take (j₁ + 1)).append q_mid).getVert
          (((p.take (j₁ + 1)).append q_mid).length - 1)) = q₂.getVert 1 := by
        rw [SimpleGraph.Walk.length_append, hlen_take1, hlen_mid,
          getVert_append_right' _ _ (by rw [hlen_take1]; omega), hlen_take1,
          show j₁ + 1 + (s₁ + s₂) - 1 - (j₁ + 1) = s₁ + (s₂ - 1) by omega,
          getVert_append_right' _ _ (by rw [hq₁seg_len]; omega), hq₁seg_len,
          Nat.add_sub_cancel_left, hq₂seg_get (s₂ - 1) (by omega),
          show s₂ - (s₂ - 1) = 1 by omega]
      have hno : ¬ D'.Adj (q₂.getVert 1) (p.getVert (j₂ + 1)) :=
        hD'.isOriented.not_adj_symm
          (by simpa [q₂] using hq₂_fwd 0 (lt_of_lt_of_le hs₂0 hs₂le))
      exact ⟨fun hc ↦ (hno (hget_r ▸ hc.1)).elim,
        fun _ ↦ by simpa [q₂] using hq₂_noC 0 (lt_of_lt_of_le hs₂0 hs₂le)⟩
    exact not_dSeparated_of_isInteriorActiveIn hD' w hp.1.1 hp.1.2.1 hw_avoid hw_int
      (hmin u₀ v₀ hj₁.2.2)
  intro heq
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hwlog hk₁ hk₂ hmem₁ hmem₂ hlt ht₁0 ht₁le ht₂0 ht₂le heq
  · exact hwlog hk₂ hk₁ hmem₂ hmem₁ hgt ht₂0 ht₂le ht₁0 ht₁le heq.symm

private lemma edge_mem_trail_or_q_of_edgeMinimal {V : Type*} {D' : Digraph V}
    (hD' : D'.IsAcyclic) {C : Set V} {a b : V}
    (hmin : ∀ u v : V, D'.Adj u v → (deleteArc D' u v).DSeparated {a} {b} C)
    (q_fn : ∀ u ∈ D'.ancestralClosure C,
      Σ c : V, {q : D'.toSimpleGraphInclusive.Walk u c //
        c ∈ C ∧ IsFwdWalk D' q ∧ q.IsPath ∧ ∀ i < q.length, q.getVert i ∉ C})
    {p : D'.toSimpleGraphInclusive.Walk a b} (hp : D'.IsActiveTrail C p)
    {u v : V} (huv : D'.Adj u v) :
    s(u, v) ∈ p.edges ∨
      ∃ (k : ℕ) (_ : IsColliderIdx D' p k) (hmem : p.getVert (k + 1) ∈ D'.ancestralClosure C),
        s(u, v) ∈ (q_fn _ hmem).2.val.edges := by
  by_contra hbad
  push Not at hbad
  refine not_dSeparated_of_isInteriorActiveIn hD' p hp.1.1 hp.1.2.1 hbad.1
    (isInteriorActiveIn_upgrade hp.1.2.2 fun k hk h1 h2 ↦ ?_) (hmin u v huv)
  have hmem := (hp.1.2.2 k hk).1 ⟨h1, h2⟩
  exact ⟨(q_fn _ hmem).1, (q_fn _ hmem).2.property.1,
    fwdWalk_reflTransGen_deleteArc_of_edge_notMem _ (q_fn _ hmem).2.property.2.1
      (hbad.2 k ⟨hk, h1, h2⟩ hmem)⟩

private lemma adj_of_mem_edges_fwdWalk {V : Type*} {D' : Digraph V} (hD' : D'.IsAcyclic)
    {x y u v : V} {q : D'.toSimpleGraphInclusive.Walk x y} (hq : IsFwdWalk D' q)
    (huv : D'.Adj u v) (he : s(u, v) ∈ q.edges) :
    ∃ i < q.length, u = q.getVert i ∧ v = q.getVert (i + 1) := by
  obtain ⟨i, hi, heq⟩ := (mem_edges_iff_exists_getVert q).mp he
  rcases Sym2.eq_iff.mp heq with ⟨hu, hv⟩ | ⟨hv, hu⟩
  · exact ⟨i, hi, hu, hv⟩
  · exact (hD'.isOriented.not_adj_symm huv (hu ▸ hv ▸ hq i hi)).elim

private lemma inNeighborSet_q_eq_singleton {V : Type*} [Finite V] {D' : Digraph V}
    (hD' : D'.IsAcyclic) {C : Set V} {a b : V} (hab : a ≠ b)
    (hmin : ∀ u v : V, D'.Adj u v → (deleteArc D' u v).DSeparated {a} {b} C)
    (q_fn : ∀ u ∈ D'.ancestralClosure C,
      Σ c : V, {q : D'.toSimpleGraphInclusive.Walk u c //
        c ∈ C ∧ IsFwdWalk D' q ∧ q.IsPath ∧ ∀ i < q.length, q.getVert i ∉ C})
    {p : D'.toSimpleGraphInclusive.Walk a b} (hp : D'.IsActiveTrail C p)
    {k : ℕ} (hk : IsColliderIdx D' p k) (hmem : p.getVert (k + 1) ∈ D'.ancestralClosure C)
    {t : ℕ} (ht0 : 0 < t) (htle : t ≤ (q_fn _ hmem).2.val.length) :
    D'.inNeighborSet ((q_fn _ hmem).2.val.getVert t) = {(q_fn _ hmem).2.val.getVert (t - 1)} := by
  ext u
  rw [Digraph.mem_inNeighborSet_iff, Set.mem_singleton_iff]
  refine ⟨fun huv ↦ ?_, fun hu ↦ ?_⟩
  · have hq_disj := q_disjoint_trail_of_edgeMinimal hD' hab hmin q_fn hp (by simp)
    rcases edge_mem_trail_or_q_of_edgeMinimal hD' hmin q_fn hp huv with
      hep | ⟨k', hk', hmem', heq⟩
    · obtain ⟨i, _, he⟩ := (mem_edges_iff_exists_getVert p).mp hep
      exfalso
      rcases Sym2.eq_iff.mp he with ⟨_, hv⟩ | ⟨_, hv⟩
      · exact hq_disj k hk hmem t ht0 htle (hv ▸ SimpleGraph.Walk.getVert_mem_support p (i + 1))
      · exact hq_disj k hk hmem t ht0 htle (hv ▸ SimpleGraph.Walk.getVert_mem_support p i)
    · obtain ⟨i, hi, hu_eq, hv_eq⟩ :=
        adj_of_mem_edges_fwdWalk hD' (q_fn _ hmem').2.property.2.1 huv heq
      have hkk' : k = k' := by
        by_contra hne
        exact q_pairwise_disjoint_of_edgeMinimal hD' hab hmin q_fn hp hk hk' hmem hmem' hne
          ht0 htle (Nat.succ_pos i) hi hv_eq
      subst hkk'
      have hi_eq : t = i + 1 := (q_fn _ hmem).2.property.2.2.1.getVert_injOn (by simp [htle])
        (by simp [hi]) hv_eq
      rw [hu_eq, hi_eq, Nat.add_sub_cancel]
  · rw [hu]
    simpa [show t - 1 + 1 = t by omega] using (q_fn _ hmem).2.property.2.1 (t - 1) (by omega)

private lemma inNeighborSet_trail_subset {V : Type*} [Finite V] {D' : Digraph V}
    (hD' : D'.IsAcyclic) {C : Set V} {a b : V} (hab : a ≠ b)
    (hmin : ∀ u v : V, D'.Adj u v → (deleteArc D' u v).DSeparated {a} {b} C)
    (q_fn : ∀ u ∈ D'.ancestralClosure C,
      Σ c : V, {q : D'.toSimpleGraphInclusive.Walk u c //
        c ∈ C ∧ IsFwdWalk D' q ∧ q.IsPath ∧ ∀ i < q.length, q.getVert i ∉ C})
    {p : D'.toSimpleGraphInclusive.Walk a b} (hp : D'.IsActiveTrail C p)
    {m : ℕ} (hm : m ≤ p.length) {u : V} (huv : D'.Adj u (p.getVert m)) :
    (0 < m ∧ u = p.getVert (m - 1)) ∨ (m < p.length ∧ u = p.getVert (m + 1)) := by
  have hq_disj := q_disjoint_trail_of_edgeMinimal hD' hab hmin q_fn hp (by simp)
  rcases edge_mem_trail_or_q_of_edgeMinimal hD' hmin q_fn hp huv with hep | ⟨k, hk, hmem, heq⟩
  · obtain ⟨i, hi, he⟩ := (mem_edges_iff_exists_getVert p).mp hep
    rcases Sym2.eq_iff.mp he with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · have him : i + 1 = m := hp.2.getVert_injOn (by simp; omega) (by simp; omega) hv.symm
      exact .inl ⟨by omega, by rw [hu, ← him, Nat.add_sub_cancel]⟩
    · have him : i = m := hp.2.getVert_injOn (by simp; omega) (by simp; omega) hv.symm
      exact .inr ⟨by omega, by rw [hu, him]⟩
  · obtain ⟨i, hi, _, hv_eq⟩ := adj_of_mem_edges_fwdWalk hD' (q_fn _ hmem).2.property.2.1 huv heq
    exact (hq_disj k hk hmem (i + 1) (Nat.succ_pos _) hi
      (hv_eq ▸ SimpleGraph.Walk.getVert_mem_support p m)).elim

private lemma inNeighborSet_collider_eq {V : Type*} [Finite V] {D' : Digraph V}
    (hD' : D'.IsAcyclic) {C : Set V} {a b : V} (hab : a ≠ b)
    (hmin : ∀ u v : V, D'.Adj u v → (deleteArc D' u v).DSeparated {a} {b} C)
    (q_fn : ∀ u ∈ D'.ancestralClosure C,
      Σ c : V, {q : D'.toSimpleGraphInclusive.Walk u c //
        c ∈ C ∧ IsFwdWalk D' q ∧ q.IsPath ∧ ∀ i < q.length, q.getVert i ∉ C})
    {p : D'.toSimpleGraphInclusive.Walk a b} (hp : D'.IsActiveTrail C p)
    {k : ℕ} (hk : IsColliderIdx D' p k) :
    D'.inNeighborSet (p.getVert (k + 1)) = {p.getVert k, p.getVert (k + 2)} := by
  ext u
  rw [Digraph.mem_inNeighborSet_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun huv ↦ ?_, fun hu ↦ hu.elim (fun h ↦ h ▸ hk.2.1) (fun h ↦ h ▸ hk.2.2)⟩
  rcases inNeighborSet_trail_subset hD' hab hmin q_fn hp (by have := hk.1; omega) huv with
    ⟨_, rfl⟩ | ⟨_, rfl⟩
  · exact .inl rfl
  · exact .inr (by ring_nf)

private lemma inNeighborSet_subsingleton_of_not_isColliderVert {V : Type*} [Finite V]
    {D' : Digraph V} (hD' : D'.IsAcyclic) {C : Set V} {a b : V} (hab : a ≠ b)
    (hmin : ∀ u v : V, D'.Adj u v → (deleteArc D' u v).DSeparated {a} {b} C)
    (q_fn : ∀ u ∈ D'.ancestralClosure C,
      Σ c : V, {q : D'.toSimpleGraphInclusive.Walk u c //
        c ∈ C ∧ IsFwdWalk D' q ∧ q.IsPath ∧ ∀ i < q.length, q.getVert i ∉ C})
    {p : D'.toSimpleGraphInclusive.Walk a b} (hp : D'.IsActiveTrail C p)
    {v : V} (hv : ¬ IsColliderVert D' p v) :
    (D'.inNeighborSet v).Subsingleton := by
  intro u₁ hu₁ u₂ hu₂
  by_cases hq_hit : ∃ (k : ℕ) (hk : IsColliderIdx D' p k)
      (hmem : p.getVert (k + 1) ∈ D'.ancestralClosure C) (t : ℕ),
      0 < t ∧ t ≤ (q_fn _ hmem).2.val.length ∧ (q_fn _ hmem).2.val.getVert t = v
  · obtain ⟨k, hk, hmem, t, ht0, htle, rfl⟩ := hq_hit
    have hsing := inNeighborSet_q_eq_singleton hD' hab hmin q_fn hp hk hmem ht0 htle
    have h1 : u₁ = (q_fn _ hmem).2.val.getVert (t - 1) := by simpa [hsing] using hu₁
    have h2 : u₂ = (q_fn _ hmem).2.val.getVert (t - 1) := by simpa [hsing] using hu₂
    exact h1.trans h2.symm
  · push Not at hq_hit
    have hv_p : v ∈ p.support := by
      rcases edge_mem_trail_or_q_of_edgeMinimal hD' hmin q_fn hp hu₁ with hep | ⟨k, hk, hmem, he⟩
      · obtain ⟨i, _, heq⟩ := (mem_edges_iff_exists_getVert p).mp hep
        rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨_, rfl⟩
        · exact SimpleGraph.Walk.getVert_mem_support p (i + 1)
        · exact SimpleGraph.Walk.getVert_mem_support p i
      · obtain ⟨i, hi, _, hv_eq⟩ := adj_of_mem_edges_fwdWalk hD' (q_fn _ hmem).2.property.2.1 hu₁ he
        exact (hq_hit k hk hmem (i + 1) (Nat.succ_pos _) hi hv_eq.symm).elim
    obtain ⟨m, hm_eq, hm_le⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hv_p
    subst hm_eq
    rcases inNeighborSet_trail_subset hD' hab hmin q_fn hp hm_le hu₁ with
      ⟨hm1, rfl⟩ | ⟨hm1, rfl⟩ <;>
    rcases inNeighborSet_trail_subset hD' hab hmin q_fn hp hm_le hu₂ with
      ⟨hm2, rfl⟩ | ⟨hm2, rfl⟩
    · rfl
    · exfalso
      have hcol : IsColliderIdx D' p (m - 1) := ⟨by omega, by
        simpa [show m - 1 + 1 = m by omega] using hu₁, by
        simpa [show m - 1 + 1 = m by omega, show m - 1 + 2 = m + 1 by omega] using hu₂⟩
      exact hv ⟨m - 1, hcol, by simp [show m - 1 + 1 = m by omega]⟩
    · exfalso
      have hcol : IsColliderIdx D' p (m - 1) := ⟨by omega, by
        simpa [show m - 1 + 1 = m by omega] using hu₂, by
        simpa [show m - 1 + 1 = m by omega, show m - 1 + 2 = m + 1 by omega] using hu₁⟩
      exact hv ⟨m - 1, hcol, by simp [show m - 1 + 1 = m by omega]⟩
    · rfl

private lemma notMem_C_of_adj_out {V : Type*} {D' : Digraph V} (hD' : D'.IsAcyclic)
    {C : Set V} {a b : V} (hmin : ∀ u v : V, D'.Adj u v → (deleteArc D' u v).DSeparated {a} {b} C)
    (q_fn : ∀ u ∈ D'.ancestralClosure C,
      Σ c : V, {q : D'.toSimpleGraphInclusive.Walk u c //
        c ∈ C ∧ IsFwdWalk D' q ∧ q.IsPath ∧ ∀ i < q.length, q.getVert i ∉ C})
    {p : D'.toSimpleGraphInclusive.Walk a b} (hp : D'.IsActiveTrail C p)
    {u v : V} (huv : D'.Adj u v) : u ∉ C := by
  intro huC
  rcases edge_mem_trail_or_q_of_edgeMinimal hD' hmin q_fn hp huv with hep | ⟨k, _, hmem, heq⟩
  · obtain ⟨i, hi, he⟩ := (mem_edges_iff_exists_getVert p).mp hep
    have hnot_end : ∀ j : ℕ, (j = 0 ∨ j = p.length) → p.getVert j ∉ C := by
      rintro j (rfl | rfl)
      · simpa using hp.1.1
      · simpa using hp.1.2.1
    rcases Sym2.eq_iff.mp he with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · have hipos : 0 < i := by
        rcases Nat.eq_zero_or_pos i with rfl | hpos
        · exact (hnot_end 0 (.inl rfl) (hu ▸ huC)).elim
        · exact hpos
      have h1 : i - 1 + 1 = i := by omega
      have h2 : i - 1 + 2 = i + 1 := by omega
      have hcol : D'.Adj (p.getVert (i - 1)) (p.getVert i) ∧
          D'.Adj (p.getVert (i + 1)) (p.getVert i) := by
        by_contra hnc
        exact (hp.1.2.2 (i - 1) (by omega)).2 (by simpa [h1, h2] using hnc) (by rwa [h1, ← hu])
      exact hD'.isOriented.not_adj_symm huv (hu ▸ hv ▸ hcol.2)
    · have hilt : i + 1 < p.length := by
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt hi) with heq' | hlt
        · exact (hnot_end (i + 1) (.inr heq') (hu ▸ huC)).elim
        · exact hlt
      have hcol : D'.Adj (p.getVert i) (p.getVert (i + 1)) ∧
          D'.Adj (p.getVert (i + 2)) (p.getVert (i + 1)) := by
        by_contra hnc
        exact (hp.1.2.2 i hilt).2 hnc (hu ▸ huC)
      exact hD'.isOriented.not_adj_symm huv (hu ▸ hv ▸ hcol.1)
  · obtain ⟨i, hi, hu_eq, _⟩ := adj_of_mem_edges_fwdWalk hD' (q_fn _ hmem).2.property.2.1 huv heq
    exact (q_fn _ hmem).2.property.2.2.2 i hi (hu_eq ▸ huC)

private lemma not_isColliderVert_of_adj_in {V : Type*} {D' : Digraph V} (hD' : D'.IsAcyclic)
    {C : Set V} {a b : V} {p : D'.toSimpleGraphInclusive.Walk a b} (hp : D'.IsActiveTrail C p)
    {k : ℕ} (hk : IsColliderIdx D' p k) :
    ¬ IsColliderVert D' p (p.getVert k) ∧ ¬ IsColliderVert D' p (p.getVert (k + 2)) := by
  have hklen := hk.1
  rw [not_isColliderVert_of_adj hp.2 (by omega), not_isColliderVert_of_adj hp.2 (by omega)]
  refine ⟨fun m hm heq ↦ ?_, fun m hm heq ↦ ?_⟩
  · have hvu := hm.2.2
    rw [heq] at hvu
    have hvu' : D'.Adj (p.getVert (k + 1)) (p.getVert k) := by
      simpa [show m + 2 = k + 1 by omega] using hvu
    exact hD'.isOriented.not_adj_symm hk.2.1 hvu'
  · have hvu := hm.2.1
    rw [heq] at hvu
    have hvu' : D'.Adj (p.getVert (k + 1)) (p.getVert (k + 2)) := by
      simpa [show m = k + 1 by omega] using hvu
    exact hD'.isOriented.not_adj_symm hk.2.2 hvu'

private lemma card_filter_eq_of_inNeighborSet_singleton {V : Type*} {α : V → Type*}
    [∀ v, DecidableEq (α v)] (s₁ : ∀ v, α v) {D' : Digraph V} {v u₀ : V}
    (hsing : D'.inNeighborSet v = {u₀}) (x : ∀ v, α v) :
    Set.ncard {w : D'.inNeighborSet v | x w.val = s₁ w.val} = if x u₀ = s₁ u₀ then 1 else 0 := by
  have hu₀ : u₀ ∈ D'.inNeighborSet v := by rw [hsing]; exact Set.mem_singleton u₀
  split_ifs with hx
  · have hset : {w : D'.inNeighborSet v | x w.val = s₁ w.val} = {⟨u₀, hu₀⟩} := by
      ext ⟨w, hw⟩; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Subtype.mk.injEq]
      rw [hsing, Set.mem_singleton_iff] at hw; exact ⟨fun _ ↦ hw, fun h ↦ h ▸ hx⟩
    rw [hset, Set.ncard_singleton]
  · have hset : {w : D'.inNeighborSet v | x w.val = s₁ w.val} = ∅ := by
      ext ⟨w, hw⟩; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rw [hsing, Set.mem_singleton_iff] at hw; exact hw ▸ hx
    rw [hset, Set.ncard_empty]

private lemma card_filter_eq_of_inNeighborSet_pair {V : Type*} {α : V → Type*}
    [∀ v, DecidableEq (α v)] (s₁ : ∀ v, α v) {D' : Digraph V} {v u₁ u₂ : V} (hne : u₁ ≠ u₂)
    (hpair : D'.inNeighborSet v = {u₁, u₂}) (x : ∀ v, α v) :
    Set.ncard {w : D'.inNeighborSet v | x w.val = s₁ w.val} =
      (if x u₁ = s₁ u₁ then 1 else 0) + (if x u₂ = s₁ u₂ then 1 else 0) := by
  have hu₁ : u₁ ∈ D'.inNeighborSet v := by rw [hpair]; simp
  have hu₂ : u₂ ∈ D'.inNeighborSet v := by rw [hpair]; simp
  have hne' : (⟨u₁, hu₁⟩ : D'.inNeighborSet v) ≠ ⟨u₂, hu₂⟩ := fun h ↦ hne (congrArg Subtype.val h)
  by_cases h1 : x u₁ = s₁ u₁ <;> by_cases h2 : x u₂ = s₁ u₂
  · have hset : {w : D'.inNeighborSet v | x w.val = s₁ w.val} = {⟨u₁, hu₁⟩, ⟨u₂, hu₂⟩} := by
      ext ⟨w, hw⟩; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
        Subtype.mk.injEq]
      rw [hpair, Set.mem_insert_iff, Set.mem_singleton_iff] at hw
      exact ⟨fun _ ↦ hw, fun h ↦ h.elim (fun ha ↦ ha ▸ h1) (fun hb ↦ hb ▸ h2)⟩
    simp [h1, h2, hset, Set.ncard_pair hne']
  · have hset : {w : D'.inNeighborSet v | x w.val = s₁ w.val} = {⟨u₁, hu₁⟩} := by
      ext ⟨w, hw⟩; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Subtype.mk.injEq]
      rw [hpair, Set.mem_insert_iff, Set.mem_singleton_iff] at hw
      exact ⟨fun hx ↦ hw.elim id fun hb ↦ (h2 (hb ▸ hx)).elim, fun ha ↦ ha ▸ h1⟩
    simp [h1, h2, hset, Set.ncard_singleton]
  · have hset : {w : D'.inNeighborSet v | x w.val = s₁ w.val} = {⟨u₂, hu₂⟩} := by
      ext ⟨w, hw⟩; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Subtype.mk.injEq]
      rw [hpair, Set.mem_insert_iff, Set.mem_singleton_iff] at hw
      exact ⟨fun hx ↦ hw.elim (fun ha ↦ (h1 (ha ▸ hx)).elim) id, fun hb ↦ hb ▸ h2⟩
    simp [h1, h2, hset, Set.ncard_singleton]
  · have hset : {w : D'.inNeighborSet v | x w.val = s₁ w.val} = ∅ := by
      ext ⟨w, hw⟩; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rw [hpair, Set.mem_insert_iff, Set.mem_singleton_iff] at hw
      exact hw.elim (fun ha ↦ ha ▸ h1) (fun hb ↦ hb ▸ h2)
    simp [h1, h2, hset, Set.ncard_empty]

private noncomputable def xorCpt {V : Type*} [Fintype V] {α : V → Type*}
    (D' : Digraph V) (s₀ s₁ : ∀ v, α v)
    (v : V) (u : ∀ w : D'.inNeighborSet v, α w.val) (z : α v) : ℝ := by
  classical
  exact if D'.inDegree v = 0 then
    if z = s₀ v then 1 / 2 else if z = s₁ v then 1 / 2 else 0
  else
    if z = (if Odd (Set.ncard {w : D'.inNeighborSet v | u w = s₁ w.val}) then s₁ v else s₀ v)
    then 1 else 0

private lemma isCondProbTableFamily_xorCpt {V : Type*} [Fintype V] {α : V → Type*}
    [∀ v, Fintype (α v)] {D' : Digraph V} {s₀ s₁ : ∀ v, α v} (hs_ne : ∀ v, s₀ v ≠ s₁ v) :
    IsCondProbTableFamily D' (xorCpt D' s₀ s₁) := by
  classical
  intro v u
  rw [isProbDist_iff]
  dsimp only [xorCpt]
  by_cases hdeg : D'.inDegree v = 0
  · simp only [hdeg, ↓reduceIte]
    refine ⟨fun z ↦ by split_ifs <;> norm_num, ?_⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (s₀ v))]
    simp only [↓reduceIte]
    have hsum1 : (∑ x ∈ Finset.univ.erase (s₀ v),
        if x = s₀ v then (1 / 2 : ℝ) else if x = s₁ v then 1 / 2 else 0) =
        ∑ x ∈ Finset.univ.erase (s₀ v), if x = s₁ v then (1 / 2 : ℝ) else 0 :=
      Finset.sum_congr rfl fun x hx ↦
        ite_eq_right_iff.mpr fun h ↦ ((Finset.mem_erase.mp hx).1 h).elim
    have hmem_s₁ : s₁ v ∈ Finset.univ.erase (s₀ v) :=
      Finset.mem_erase.mpr ⟨(hs_ne v).symm, Finset.mem_univ _⟩
    rw [hsum1, Finset.sum_ite_eq', ite_eq_left_iff.mpr fun h ↦ (h hmem_s₁).elim]
    norm_num
  · simp only [hdeg, ↓reduceIte]
    refine ⟨fun z ↦ by split_ifs <;> norm_num, ?_⟩
    simp [Finset.sum_ite_eq']

private noncomputable def bitVal {V : Type*} {α : V → Type*} (s₁ : ∀ v, α v)
    (x : ∀ v, α v) (v : V) : ℕ := by
  classical
  exact if x v = s₁ v then 1 else 0

private lemma bitVal_of_eq {V : Type*} {α : V → Type*} {s₁ : ∀ v, α v} {x : ∀ v, α v} {v : V}
    (h : x v = s₁ v) : bitVal s₁ x v = 1 := by simp only [bitVal, h, ↓reduceIte]

private lemma bitVal_of_ne {V : Type*} {α : V → Type*} {s₁ : ∀ v, α v} {x : ∀ v, α v} {v : V}
    (h : x v ≠ s₁ v) : bitVal s₁ x v = 0 := by simp only [bitVal, h, ↓reduceIte]

private lemma bitVal_le_one {V : Type*} {α : V → Type*} (s₁ : ∀ v, α v)
    (x : ∀ v, α v) (v : V) : bitVal s₁ x v ≤ 1 := by
  dsimp only [bitVal]; split_ifs <;> omega

private noncomputable def trailColSum {V : Type*} {α : V → Type*} (D' : Digraph V)
    {a b : V} (p : D'.toSimpleGraphInclusive.Walk a b) (s₁ : ∀ v, α v)
    (x : ∀ v, α v) (m : ℕ) : ℕ := by
  classical
  exact ∑ k ∈ Finset.range m,
    if IsColliderIdx D' p k ∧ k + 1 < m then bitVal s₁ x (p.getVert (k + 1)) else 0

private lemma trailColSum_zero {V : Type*} {α : V → Type*} (D' : Digraph V) {a b : V}
    (p : D'.toSimpleGraphInclusive.Walk a b) (s₁ : ∀ v, α v) (x : ∀ v, α v) :
    trailColSum D' p s₁ x 0 = 0 := by simp [trailColSum]

private lemma trailColSum_prefix {V : Type*} {α : V → Type*} {D' : Digraph V} {a b : V}
    {p : D'.toSimpleGraphInclusive.Walk a b} [DecidablePred (IsColliderIdx D' p)]
    (s₁ : ∀ v, α v) (x : ∀ v, α v) {n m : ℕ}
    (hnm : n ≤ m) (hnc : ¬ IsColliderVert D' p (p.getVert n)) :
    (∑ i ∈ Finset.range n,
      if IsColliderIdx D' p i ∧ i + 1 < m then bitVal s₁ x (p.getVert (i + 1)) else 0) =
    ∑ i ∈ Finset.range n,
      if IsColliderIdx D' p i ∧ i + 1 < n then bitVal s₁ x (p.getVert (i + 1)) else 0 := by
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  by_cases hc : IsColliderIdx D' p i
  · have hi1 : i + 1 < n := lt_of_le_of_ne (Nat.succ_le_of_lt hi) fun heq ↦
      hnc ⟨i, hc, congrArg p.getVert heq⟩
    simp [hc, hi1, lt_of_lt_of_le hi1 hnm]
  · simp [hc]

private lemma trailColSum_succ_noncollider {V : Type*} {α : V → Type*} {D' : Digraph V}
    {a b : V} {p : D'.toSimpleGraphInclusive.Walk a b} (s₁ : ∀ v, α v) (x : ∀ v, α v)
    {m : ℕ} (hm : 0 < m) (hnc : ¬ IsColliderVert D' p (p.getVert (m - 1))) :
    trailColSum D' p s₁ x m = trailColSum D' p s₁ x (m - 1) := by
  classical
  have heqm : m = (m - 1) + 1 := by omega
  dsimp only [trailColSum]
  conv_lhs => rw [heqm, Finset.sum_range_succ]
  rw [ite_eq_right_iff.mpr (by omega), add_zero]
  exact trailColSum_prefix s₁ x (by omega : m - 1 ≤ m - 1 + 1) hnc

private lemma trailColSum_succ_collider {V : Type*} {α : V → Type*} {D' : Digraph V}
    {a b : V} {p : D'.toSimpleGraphInclusive.Walk a b} (s₁ : ∀ v, α v) (x : ∀ v, α v)
    {m : ℕ} (hm : 2 ≤ m) (hc : IsColliderIdx D' p (m - 2))
    (hnc2 : ¬ IsColliderVert D' p (p.getVert (m - 2))) :
    trailColSum D' p s₁ x m =
      trailColSum D' p s₁ x (m - 2) + bitVal s₁ x (p.getVert (m - 1)) := by
  classical
  have heqm : m = (m - 2) + 1 + 1 := by omega
  dsimp only [trailColSum]
  conv_lhs => rw [heqm, Finset.sum_range_succ, Finset.sum_range_succ]
  have hterm1 : (if IsColliderIdx D' p (m - 2 + 1) ∧ m - 2 + 1 + 1 < m - 2 + 1 + 1 then
      bitVal s₁ x (p.getVert (m - 2 + 1 + 1)) else 0) = 0 :=
    ite_eq_right_iff.mpr fun h ↦ by omega
  have hterm2 : (if IsColliderIdx D' p (m - 2) ∧ m - 2 + 1 < m - 2 + 1 + 1 then
      bitVal s₁ x (p.getVert (m - 2 + 1)) else 0) = bitVal s₁ x (p.getVert (m - 2 + 1)) :=
    ite_eq_left_iff.mpr fun hnc ↦ (hnc ⟨hc, by omega⟩).elim
  rw [hterm1, hterm2, add_zero, show m - 2 + 1 = m - 1 by omega]
  congr 1
  exact trailColSum_prefix s₁ x (by omega : m - 2 ≤ m - 1 + 1) hnc2

private lemma trailColSum_eq_zero_of_forall {V : Type*} {α : V → Type*} {D' : Digraph V}
    {a b : V} {p : D'.toSimpleGraphInclusive.Walk a b} (s₁ : ∀ v, α v) (x : ∀ v, α v) (m : ℕ)
    (h : ∀ k : ℕ, k + 1 < m → IsColliderIdx D' p k → bitVal s₁ x (p.getVert (k + 1)) = 0) :
    trailColSum D' p s₁ x m = 0 := by
  classical
  dsimp only [trailColSum]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  split_ifs with hc
  · exact h k hc.2 hc.1
  · rfl

/-- **Completeness of d-separation**: for any finite acyclic digraph `D`, coordinate spaces of
cardinality at least `2`, and triple `({a}, {b}, C)` with `a ≠ b`, `a ∉ C`, `b ∉ C` that is not
d-separated in `D`, there exists a CPT family `K` on `D` whose joint distribution violates
conditional independence `configCondIndep _ {a} {b} C`. -/
theorem exists_isCondProbTableFamily_not_configCondIndep_of_not_dSeparated
    {V : Type*} [Fintype V] {α : V → Type*} [∀ v, Fintype (α v)] [Fintype (∀ v, α v)]
    (hcard : ∀ v, 2 ≤ Fintype.card (α v)) {D : Digraph V} (hD : D.IsAcyclic)
    {a b : V} {C : Set V} (hab : a ≠ b) (haC : a ∉ C) (hbC : b ∉ C)
    (hnot : ¬ D.DSeparated {a} {b} C) :
    ∃ (K : ∀ v : V, (∀ w : D.inNeighborSet v, α w.val) → α v → ℝ)
      (hK : IsCondProbTableFamily D K),
      ¬ configCondIndep
        (@isProbDist_bayesianJointDist _ _ _ _
          (fun v ↦ Fintype.card_pos_iff.mp (lt_of_lt_of_le Nat.zero_lt_two (hcard v)))
          _ _ _ hD hK)
        {a} {b} C := by
  classical
  let _ : ∀ v, Nonempty (α v) :=
    fun v ↦ Fintype.card_pos_iff.mp (lt_of_lt_of_le Nat.zero_lt_two (hcard v))
  obtain ⟨D', hD'le, hD'sep, hmin⟩ := exists_edgeMinimal_not_dSeparated hnot
  have hD' : D'.IsAcyclic := hD.anti hD'le
  have htrail_ex : ∃ p : D'.toSimpleGraphInclusive.Walk a b, D'.IsActiveTrail C p := by
    by_contra! hno
    exact hD'sep fun _ ha _ hb p hp ↦ by
      rw [Set.mem_singleton_iff] at ha hb; subst ha hb; exact hno p hp
  obtain ⟨p, hp⟩ := htrail_ex
  have hq_ex : ∀ u : {u // u ∈ D'.ancestralClosure C},
      Σ c : V, {q : D'.toSimpleGraphInclusive.Walk u.val c //
        c ∈ C ∧ IsFwdWalk D' q ∧ q.IsPath ∧ ∀ i < q.length, q.getVert i ∉ C} := fun u ↦ by
    have hex := exists_shortest_isFwdWalk_to hD' u.property
    let c := Classical.choose hex
    have hc_spec := Classical.choose_spec hex
    let q := Classical.choose hc_spec.2
    exact ⟨c, ⟨q, hc_spec.1, Classical.choose_spec hc_spec.2⟩⟩
  let q_fn : ∀ u ∈ D'.ancestralClosure C,
      Σ c : V, {q : D'.toSimpleGraphInclusive.Walk u c //
        c ∈ C ∧ IsFwdWalk D' q ∧ q.IsPath ∧ ∀ i < q.length, q.getVert i ∉ C} :=
    fun u hu ↦ hq_ex ⟨u, hu⟩
  have hstates : ∀ v, ∃ s₀ s₁ : α v, s₀ ≠ s₁ := fun v ↦
    Fintype.one_lt_card_iff.mp (lt_of_lt_of_le (by omega) (hcard v))
  let s₀ : ∀ v, α v := fun v ↦ Classical.choose (hstates v)
  let s₁ : ∀ v, α v := fun v ↦ Classical.choose (Classical.choose_spec (hstates v))
  have hs_ne : ∀ v, s₀ v ≠ s₁ v :=
    fun v ↦ Classical.choose_spec (Classical.choose_spec (hstates v))
  let K' := xorCpt D' s₀ s₁
  have hK' : IsCondProbTableFamily D' K' := isCondProbTableFamily_xorCpt hs_ne
  let K : ∀ v : V, (∀ w : D.inNeighborSet v, α w.val) → α v → ℝ := fun v u z ↦
    K' v (fun w ↦ u ⟨w.val, hD'le w.property⟩) z
  have hK : IsCondProbTableFamily D K := fun v u ↦ hK' v fun w ↦ u ⟨w.val, hD'le w.property⟩
  refine ⟨K, hK, ?_⟩
  have hjoint_eq : ∀ x : ∀ v, α v, bayesianJointDist D K x = bayesianJointDist D' K' x :=
    fun _ ↦ rfl
  have hbit_pos : ∀ {x : ∀ v, α v}, 0 < bayesianJointDist D' K' x →
      ∀ v : V, 0 < D'.inDegree v →
        (x v = s₀ v ∨ x v = s₁ v) ∧
        bitVal s₁ x v % 2 = Set.ncard {w : D'.inNeighborSet v | x w.val = s₁ w.val} % 2 := by
    intro x hpos v hvdeg
    have hKv : 0 < K' v (fun w ↦ x w.val) (x v) := by
      by_contra! hle
      have heq0 : K' v (fun w ↦ x w.val) (x v) = 0 := le_antisymm hle ((hK' v _).nonneg (x v))
      have hprod0 : bayesianJointDist D' K' x = 0 :=
        Finset.prod_eq_zero (f := fun w ↦ K' w (fun z ↦ x z.val) (x w)) (Finset.mem_univ v) heq0
      linarith
    dsimp only [K', xorCpt] at hKv
    rw [ite_eq_right_iff.mpr fun h ↦ (hvdeg.ne' h).elim] at hKv
    by_cases hodd : Odd (Set.ncard {w : D'.inNeighborSet v | x w.val = s₁ w.val})
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hodd).elim] at hKv
      by_cases hxv : x v = s₁ v
      · obtain ⟨m, hm⟩ := hodd; refine ⟨.inr hxv, ?_⟩; rw [bitVal_of_eq hxv, hm]; omega
      · rw [ite_eq_right_iff.mpr fun h ↦ (hxv h).elim] at hKv; linarith
    · rw [ite_eq_right_iff.mpr fun h ↦ (hodd h).elim] at hKv
      by_cases hxv : x v = s₀ v
      · rw [Nat.not_odd_iff_even] at hodd
        obtain ⟨m, hm⟩ := hodd; refine ⟨.inl hxv, ?_⟩
        rw [bitVal_of_ne (hxv ▸ hs_ne v), hm]; omega
      · rw [ite_eq_right_iff.mpr fun h ↦ (hxv h).elim] at hKv; linarith
  have hbit_sing : ∀ {x : ∀ v, α v}, 0 < bayesianJointDist D' K' x →
      ∀ {v u₀ : V}, D'.inNeighborSet v = {u₀} → bitVal s₁ x v = bitVal s₁ x u₀ := by
    intro x hpos v u₀ hsing
    have hvdeg : 0 < D'.inDegree v :=
      Digraph.inDegree_pos_iff.mpr ⟨u₀, by rw [← Digraph.mem_inNeighborSet_iff, hsing]; simp⟩
    obtain ⟨_, hmod⟩ := hbit_pos hpos v hvdeg
    rw [card_filter_eq_of_inNeighborSet_singleton s₁ hsing] at hmod
    have h1 := bitVal_le_one s₁ x v
    have h2 := bitVal_le_one s₁ x u₀
    by_cases hu : x u₀ = s₁ u₀
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hu).elim] at hmod; rw [bitVal_of_eq hu]; omega
    · rw [ite_eq_right_iff.mpr fun h ↦ (hu h).elim] at hmod; rw [bitVal_of_ne hu]; omega
  have hbit_pair : ∀ {x : ∀ v, α v}, 0 < bayesianJointDist D' K' x →
      ∀ {v u₁ u₂ : V}, u₁ ≠ u₂ → D'.inNeighborSet v = {u₁, u₂} →
        bitVal s₁ x v % 2 = (bitVal s₁ x u₁ + bitVal s₁ x u₂) % 2 := by
    intro x hpos v u₁ u₂ hne hpair
    have hvdeg : 0 < D'.inDegree v :=
      Digraph.inDegree_pos_iff.mpr ⟨u₁, by rw [← Digraph.mem_inNeighborSet_iff, hpair]; simp⟩
    obtain ⟨_, hmod⟩ := hbit_pos hpos v hvdeg
    rw [card_filter_eq_of_inNeighborSet_pair s₁ hne hpair] at hmod
    by_cases h1 : x u₁ = s₁ u₁ <;> by_cases h2 : x u₂ = s₁ u₂
    · simp only [h1, h2, ↓reduceIte] at hmod; rwa [bitVal_of_eq h1, bitVal_of_eq h2]
    · simp only [h1, h2, ↓reduceIte] at hmod; rwa [bitVal_of_eq h1, bitVal_of_ne h2]
    · simp only [h1, h2, ↓reduceIte] at hmod; rwa [bitVal_of_ne h1, bitVal_of_eq h2]
    · simp only [h1, h2, ↓reduceIte] at hmod; rwa [bitVal_of_ne h1, bitVal_of_ne h2]
  have htrail_parity : ∀ {x : ∀ v, α v}, 0 < bayesianJointDist D' K' x →
      ∀ m : ℕ, m ≤ p.length → ¬ IsColliderVert D' p (p.getVert m) →
        (bitVal s₁ x (p.getVert 0) + bitVal s₁ x (p.getVert m)) % 2 =
          trailColSum D' p s₁ x m % 2 := by
    intro x hpos m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm_le hnot_col
      rcases Nat.eq_zero_or_pos m with rfl | hm_pos
      · rw [SimpleGraph.Walk.getVert_zero, trailColSum_zero]; omega
      · by_cases hprev_col : IsColliderVert D' p (p.getVert (m - 1))
        · obtain ⟨k, hk, hkv⟩ := hprev_col
          have hk1_eq : k + 1 = m - 1 :=
            hp.2.getVert_injOn (by simp [hk.1.le]) (by simp; omega) hkv
          have hm2 : 2 ≤ m := by omega
          have hk_eq : k = m - 2 := by omega
          subst hk_eq
          have hnot_m2 : ¬ IsColliderVert D' p (p.getVert (m - 2)) :=
            (not_isColliderVert_of_adj_in hD' hp hk).1
          have hih := ih (m - 2) (by omega) (by omega) hnot_m2
          have hne_end : p.getVert (m - 2) ≠ p.getVert m := fun heq ↦ by
            have := hp.2.getVert_injOn (by simp; omega) (by simp; omega) heq; omega
          have hcol_par := hbit_pair hpos hne_end (by
            simpa [show m - 2 + 1 = m - 1 by omega, show m - 2 + 2 = m by omega] using
              inNeighborSet_collider_eq hD' hab hmin q_fn hp hk)
          rw [trailColSum_succ_collider s₁ x hm2 hk hnot_m2]; omega
        · have hih := ih (m - 1) (by omega) (by omega) hprev_col
          have hadj_edge : D'.Adj (p.getVert (m - 1)) (p.getVert m) ∨
              D'.Adj (p.getVert m) (p.getVert (m - 1)) := by
            have := (toSimpleGraphInclusive_adj_iff'.mp
              (p.adj_getVert_succ (by omega : m - 1 < p.length))).2
            simpa [show m - 1 + 1 = m by omega] using this
          have hbit_eq : bitVal s₁ x (p.getVert (m - 1)) = bitVal s₁ x (p.getVert m) := by
            rcases hadj_edge with h1 | h2
            · have hsub := inNeighborSet_subsingleton_of_not_isColliderVert hD' hab hmin q_fn hp
                hnot_col
              exact (hbit_sing hpos (by
                ext w; simp only [Digraph.mem_inNeighborSet_iff, Set.mem_singleton_iff]
                exact ⟨fun hw ↦ hsub hw h1, fun hw ↦ hw ▸ h1⟩)).symm
            · have hsub := inNeighborSet_subsingleton_of_not_isColliderVert hD' hab hmin q_fn hp
                hprev_col
              exact hbit_sing hpos (by
                ext w; simp only [Digraph.mem_inNeighborSet_iff, Set.mem_singleton_iff]
                exact ⟨fun hw ↦ hsub hw h2, fun hw ↦ hw ▸ h2⟩)
          rw [trailColSum_succ_noncollider s₁ x hm_pos hprev_col, ← hbit_eq]; exact hih
  have hq_const : ∀ {x : ∀ v, α v}, 0 < bayesianJointDist D' K' x →
      ∀ (k : ℕ) (hk : IsColliderIdx D' p k) (hmem : p.getVert (k + 1) ∈ D'.ancestralClosure C)
        (t : ℕ), t ≤ (q_fn _ hmem).2.val.length →
        bitVal s₁ x ((q_fn _ hmem).2.val.getVert t) = bitVal s₁ x (p.getVert (k + 1)) := by
    intro x hpos k hk hmem t ht
    induction t with
    | zero => simp
    | succ t' ih =>
      have hsing := inNeighborSet_q_eq_singleton hD' hab hmin q_fn hp hk hmem (Nat.succ_pos t') ht
      have hstep := hbit_sing hpos hsing
      simpa using hstep.trans (ih (Nat.le_of_lt ht))
  have himposs : ∀ y : ∀ v, α v, y a = s₀ a → y b = s₁ b → (∀ v ∈ C, y v = s₀ v) →
      bayesianJointDist D' K' y = 0 := by
    intro y hya hyb hyC
    by_contra hne0
    have hpos : 0 < bayesianJointDist D' K' y :=
      lt_of_le_of_ne (bayesianJointDist_nonneg hK' y) (Ne.symm hne0)
    have hnot_b : ¬ IsColliderVert D' p (p.getVert p.length) := by
      rw [not_isColliderVert_of_adj hp.2 le_rfl]
      intro k hk heq; have := hk.1; omega
    have hpar := htrail_parity hpos p.length le_rfl hnot_b
    have hcol0 : trailColSum D' p s₁ y p.length = 0 := by
      refine trailColSum_eq_zero_of_forall s₁ y p.length fun k _ hc ↦ ?_
      have hmem := (hp.1.2.2 k hc.1).1 ⟨hc.2.1, hc.2.2⟩
      have hq_end := hq_const hpos k hc hmem _ le_rfl
      rw [SimpleGraph.Walk.getVert_length] at hq_end
      rw [← hq_end, bitVal_of_ne ((hyC _ (q_fn _ hmem).2.property.1).symm ▸ hs_ne _)]
    rw [SimpleGraph.Walk.getVert_zero, SimpleGraph.Walk.getVert_length, hcol0] at hpar
    rw [bitVal_of_ne (hya.symm ▸ hs_ne a), bitVal_of_eq hyb] at hpar
    omega
  let x₀ : ∀ v, α v := fun v ↦ s₀ v
  have hx₀_pos : 0 < bayesianJointDist D' K' x₀ := by
    refine Finset.prod_pos fun v _ ↦ ?_
    dsimp only [K', xorCpt, x₀]
    by_cases hdeg : D'.inDegree v = 0
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hdeg).elim]; simp only [↓reduceIte]; norm_num
    · rw [ite_eq_right_iff.mpr fun h ↦ (hdeg h).elim]
      have hempty : {w : D'.inNeighborSet v | s₀ w.val = s₁ w.val} = ∅ := by
        ext w; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]; exact hs_ne w.val
      rw [hempty, Set.ncard_empty]; simp [Nat.not_odd_zero]
  let isZeroBit : V → Prop := fun v ↦
    v ∈ C ∨ IsColliderVert D' p v ∨
      ∃ (k : ℕ) (_ : IsColliderIdx D' p k) (hmem : p.getVert (k + 1) ∈ D'.ancestralClosure C)
        (t : ℕ), 0 < t ∧ t ≤ (q_fn _ hmem).2.val.length ∧ (q_fn _ hmem).2.val.getVert t = v
  let x₁ : ∀ v, α v := fun v ↦ if isZeroBit v then s₀ v else s₁ v
  have hq_disj := q_disjoint_trail_of_edgeMinimal hD' hab hmin q_fn hp (by simp)
  have hx₁_a : ¬ isZeroBit a := by
    rintro (ha | ⟨k, hk, heq⟩ | ⟨k, hk, hmem, t, ht0, htle, heq⟩)
    · exact haC ha
    · have : 0 = k + 1 := hp.2.getVert_injOn (by simp) (by simp [hk.1.le])
        ((SimpleGraph.Walk.getVert_zero p).trans heq.symm)
      omega
    · exact hq_disj k hk hmem t ht0 htle (by rw [heq]; exact p.start_mem_support)
  have hx₁_b : ¬ isZeroBit b := by
    rintro (hb | ⟨k, hk, heq⟩ | ⟨k, hk, hmem, t, ht0, htle, heq⟩)
    · exact hbC hb
    · have : p.length = k + 1 := hp.2.getVert_injOn (by simp) (by simp [hk.1.le])
        ((SimpleGraph.Walk.getVert_length p).trans heq.symm)
      have := hk.1; omega
    · exact hq_disj k hk hmem t ht0 htle (by rw [heq]; exact p.end_mem_support)
  have hx₁_par_not : ∀ {u v : V}, D'.Adj u v → ¬ isZeroBit v → ¬ isZeroBit u := by
    intro u v huv hnv hu
    rcases hu with huC | ⟨k, hk, rfl⟩ | ⟨k, hk, hmem, t, ht0, htle, rfl⟩
    · exact notMem_C_of_adj_out hD' hmin q_fn hp huv huC
    · rcases edge_mem_trail_or_q_of_edgeMinimal hD' hmin q_fn hp huv with
        hep | ⟨k', hk', hmem', he⟩
      · obtain ⟨i, _, heq⟩ := (mem_edges_iff_exists_getVert p).mp hep
        rcases Sym2.eq_iff.mp heq with ⟨hu, hv⟩ | ⟨hu, hv⟩
        · have hi : i = k + 1 := hp.2.getVert_injOn (by simp; omega) (by simp [hk.1.le]) hu.symm
          exact hD'.isOriented.not_adj_symm hk.2.2
            (by have := huv; rw [hu, hv, hi] at this; exact this)
        · have hi : i + 1 = k + 1 :=
            hp.2.getVert_injOn (by simp; omega) (by simp [hk.1.le]) hu.symm
          exact hD'.isOriented.not_adj_symm hk.2.1
            (by have := huv; rw [hu, hv, hi, show i = k by omega] at this; exact this)
      · obtain ⟨i, hi, hu_eq, hv_eq⟩ :=
          adj_of_mem_edges_fwdWalk hD' (q_fn _ hmem').2.property.2.1 huv he
        rcases Nat.eq_zero_or_pos i with rfl | hipos
        · exact hnv (.inr (.inr ⟨k', hk', hmem', 1, Nat.one_pos, hi, hv_eq.symm⟩))
        · exact hq_disj k' hk' hmem' i hipos hi.le
            (by rw [← hu_eq]; exact SimpleGraph.Walk.getVert_mem_support p (k + 1))
    · rcases edge_mem_trail_or_q_of_edgeMinimal hD' hmin q_fn hp huv with
        hep | ⟨k', hk', hmem', he⟩
      · obtain ⟨i, _, heq⟩ := (mem_edges_iff_exists_getVert p).mp hep
        rcases Sym2.eq_iff.mp heq with ⟨hu, _⟩ | ⟨hu, _⟩
        · exact hq_disj k hk hmem t ht0 htle (hu ▸ SimpleGraph.Walk.getVert_mem_support p i)
        · exact hq_disj k hk hmem t ht0 htle (hu ▸ SimpleGraph.Walk.getVert_mem_support p (i + 1))
      · obtain ⟨i, hi, hu_eq, hv_eq⟩ :=
          adj_of_mem_edges_fwdWalk hD' (q_fn _ hmem').2.property.2.1 huv he
        rcases Nat.eq_zero_or_pos i with rfl | hipos
        · exact hq_disj k hk hmem t ht0 htle (by
            rw [hu_eq, SimpleGraph.Walk.getVert_zero]
            exact SimpleGraph.Walk.getVert_mem_support p (k' + 1))
        · have hkk' : k = k' := by
            by_contra hne
            exact q_pairwise_disjoint_of_edgeMinimal hD' hab hmin q_fn hp hk hk' hmem hmem' hne
              ht0 htle hipos hi.le hu_eq
          subst hkk'
          exact hnv (.inr (.inr ⟨k, hk, hmem, i + 1, Nat.succ_pos _, hi, hv_eq.symm⟩))
  have hx₁_pos : 0 < bayesianJointDist D' K' x₁ := by
    refine Finset.prod_pos fun v _ ↦ ?_
    dsimp only [K', xorCpt]
    by_cases hdeg : D'.inDegree v = 0
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hdeg).elim]
      dsimp only [x₁]; by_cases hvz : isZeroBit v <;> simp [hvz]
    · rw [ite_eq_right_iff.mpr fun h ↦ (hdeg h).elim]
      have hvpos : 0 < D'.inDegree v := Nat.pos_of_ne_zero hdeg
      by_cases hvz : isZeroBit v
      · have hx1v : x₁ v = s₀ v := by simp [x₁, hvz]
        rw [hx1v]
        suffices hnot_odd :
            ¬ Odd (Set.ncard {w : D'.inNeighborSet v | x₁ w.val = s₁ w.val}) by
          simp [hnot_odd]
        have hv_red : IsColliderVert D' p v ∨
            ∃ (k : ℕ) (_ : IsColliderIdx D' p k)
              (hmem : p.getVert (k + 1) ∈ D'.ancestralClosure C) (t : ℕ),
              0 < t ∧ t ≤ (q_fn _ hmem).2.val.length ∧ (q_fn _ hmem).2.val.getVert t = v := by
          rcases hvz with hvC | hcol | hq
          · obtain ⟨u, huv⟩ := Digraph.inDegree_pos_iff.mp hvpos
            rcases edge_mem_trail_or_q_of_edgeMinimal hD' hmin q_fn hp huv with
              hep | ⟨k', hk', hmem', he⟩
            · left
              obtain ⟨i, _, he⟩ := (mem_edges_iff_exists_getVert p).mp hep
              have hv_sup : v ∈ p.support := by
                rcases Sym2.eq_iff.mp he with ⟨_, rfl⟩ | ⟨_, rfl⟩
                · exact SimpleGraph.Walk.getVert_mem_support p (i + 1)
                · exact SimpleGraph.Walk.getVert_mem_support p i
              obtain ⟨m, rfl, hmle⟩ :=
                SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hv_sup
              have hm0 : 0 < m := Nat.pos_of_ne_zero fun h ↦ hp.1.1 (by simpa [h] using hvC)
              have hmlt : m < p.length :=
                lt_of_le_of_ne hmle fun h ↦ hp.1.2.1 (by simpa [h] using hvC)
              have hcol : D'.Adj (p.getVert (m - 1)) (p.getVert (m - 1 + 1)) ∧
                  D'.Adj (p.getVert (m - 1 + 2)) (p.getVert (m - 1 + 1)) := by
                by_contra hnc
                exact (hp.1.2.2 (m - 1) (by omega)).2 hnc (by simpa [show m - 1 + 1 = m by omega])
              exact ⟨m - 1, ⟨by omega, hcol.1, hcol.2⟩, by simp [show m - 1 + 1 = m by omega]⟩
            · right
              obtain ⟨i, hi, _, hv_eq⟩ :=
                adj_of_mem_edges_fwdWalk hD' (q_fn _ hmem').2.property.2.1 huv he
              exact ⟨k', hk', hmem', i + 1, Nat.succ_pos _, hi, hv_eq.symm⟩
          · exact .inl hcol
          · exact .inr hq
        rcases hv_red with ⟨k, hk, rfl⟩ | ⟨k, hk, hmem, t, ht0, htle, rfl⟩
        · have hpair := inNeighborSet_collider_eq hD' hab hmin q_fn hp hk
          have hklen := hk.1
          have hne_p : p.getVert k ≠ p.getVert (k + 2) := fun heq ↦ by
            have := hp.2.getVert_injOn (by simp; omega) (by simp; omega) heq; omega
          rw [card_filter_eq_of_inNeighborSet_pair s₁ hne_p hpair]
          have hnz1 : ¬ isZeroBit (p.getVert k) := by
            rintro (hc | hcol | ⟨k', hk', hmem', t', ht'0, ht'le, heq⟩)
            · exact notMem_C_of_adj_out hD' hmin q_fn hp hk.2.1 hc
            · exact (not_isColliderVert_of_adj_in hD' hp hk).1 hcol
            · exact hq_disj k' hk' hmem' t' ht'0 ht'le
                (heq ▸ SimpleGraph.Walk.getVert_mem_support p k)
          have hnz2 : ¬ isZeroBit (p.getVert (k + 2)) := by
            rintro (hc | hcol | ⟨k', hk', hmem', t', ht'0, ht'le, heq⟩)
            · exact notMem_C_of_adj_out hD' hmin q_fn hp hk.2.2 hc
            · exact (not_isColliderVert_of_adj_in hD' hp hk).2 hcol
            · exact hq_disj k' hk' hmem' t' ht'0 ht'le
                (heq ▸ SimpleGraph.Walk.getVert_mem_support p (k + 2))
          simp [x₁, hnz1, hnz2]
        · have hsing := inNeighborSet_q_eq_singleton hD' hab hmin q_fn hp hk hmem ht0 htle
          rw [card_filter_eq_of_inNeighborSet_singleton s₁ hsing]
          have hz_prev : isZeroBit ((q_fn _ hmem).2.val.getVert (t - 1)) := by
            rcases Nat.eq_or_lt_of_le ht0 with rfl | ht1
            · simp only [Nat.sub_self, SimpleGraph.Walk.getVert_zero]
              exact .inr (.inl ⟨k, hk, rfl⟩)
            · exact .inr (.inr ⟨k, hk, hmem, t - 1, by omega, by omega, rfl⟩)
          simp [x₁, hz_prev, hs_ne]
      · have hx1v : x₁ v = s₁ v := by simp [x₁, hvz]
        rw [hx1v]
        suffices hodd : Odd (Set.ncard {w : D'.inNeighborSet v | x₁ w.val = s₁ w.val}) by
          simp [hodd]
        obtain ⟨u, huv⟩ := Digraph.inDegree_pos_iff.mp hvpos
        have hsub := inNeighborSet_subsingleton_of_not_isColliderVert hD' hab hmin q_fn hp
          fun h ↦ hvz (.inr (.inl h))
        have hsing : D'.inNeighborSet v = {u} := by
          ext w; simp only [Digraph.mem_inNeighborSet_iff, Set.mem_singleton_iff]
          exact ⟨fun hw ↦ hsub hw huv, fun hw ↦ hw ▸ huv⟩
        rw [card_filter_eq_of_inNeighborSet_singleton s₁ hsing]; simp [x₁, hx₁_par_not huv hvz]
  intro hci
  rw [configCondIndep_iff_cylinderMarginal_of_disjoint _ (by simp [hab])] at hci
  let x_bad : ∀ v, α v := fun v ↦ if h : v = b then h ▸ s₁ b else s₀ v
  have hbad_a : x_bad a = s₀ a := dite_eq_right_iff.mpr fun h ↦ (hab h).elim
  have hbad_b : x_bad b = s₁ b := dite_eq_left_iff.mpr fun h ↦ (h rfl).elim
  have hbad_C : ∀ v ∈ C, x_bad v = s₀ v :=
    fun v hv ↦ dite_eq_right_iff.mpr fun h : v = b ↦ (hbC (h ▸ hv)).elim
  have hL : cylinderMarginal (bayesianJointDist D K) ({a} ∪ {b} ∪ C) x_bad = 0 := by
    rw [cylinderMarginal_eq_sum]; refine Finset.sum_eq_zero fun y _ ↦ ?_
    split_ifs with hy
    · rw [hjoint_eq]; exact himposs y ((hy a (by simp)).trans hbad_a)
        ((hy b (by simp)).trans hbad_b) fun v hv ↦ (hy v (by simp [hv])).trans (hbad_C v hv)
    · rfl
  have hge_of_mem : ∀ (S : Set V) (z : ∀ v, α v), (∀ v ∈ S, z v = x_bad v) →
      bayesianJointDist D' K' z ≤ cylinderMarginal (bayesianJointDist D K) S x_bad := by
    intro S z hz; rw [cylinderMarginal_eq_sum, ← hjoint_eq z]
    have hle := Finset.single_le_sum (f := fun y ↦ if ∀ v ∈ S, y v = x_bad v then
        bayesianJointDist D K y else 0) (fun y _ ↦ by
      split_ifs; exacts [bayesianJointDist_nonneg hK y, le_rfl]) (Finset.mem_univ z)
    rw [ite_eq_left_iff.mpr fun h ↦ (h hz).elim] at hle
    exact hle.trans_eq (congrArg (fun i : Fintype (∀ v, α v) ↦
      @Finset.sum _ ℝ _ (@Finset.univ _ i) _) (Subsingleton.elim _ _))
  have hR1 : 0 < cylinderMarginal (bayesianJointDist D K) ({a} ∪ C) x_bad :=
    hx₀_pos.trans_le (hge_of_mem _ x₀ fun v hv ↦
      hv.elim (fun h ↦ h ▸ hbad_a.symm) fun hvC ↦ (hbad_C v hvC).symm)
  have hR2 : 0 < cylinderMarginal (bayesianJointDist D K) ({b} ∪ C) x_bad :=
    hx₁_pos.trans_le (hge_of_mem _ x₁ fun v hv ↦ by
      rcases hv with rfl | hvC
      · simp [x₁, hx₁_b, hbad_b]
      · simp [x₁, show isZeroBit v from .inl hvC, hbad_C v hvC])
  have hspec := hci x_bad; rw [hL, zero_mul] at hspec; nlinarith

end ProbabilityTheory
