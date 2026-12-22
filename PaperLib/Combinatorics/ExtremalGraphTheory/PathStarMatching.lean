module

public import PaperLib.Combinatorics.Domination.Product
public import PaperLib.Combinatorics.ExtremalGraphTheory.BondySimonovits
public import PaperLib.Combinatorics.ExtremalGraphTheory.CliqueJoin
public import PaperLib.Combinatorics.ExtremalGraphTheory.TriangleLinkGraph
public import PaperLib.Combinatorics.SimpleGraph.GallaiEdmonds
public import Mathlib.Combinatorics.SimpleGraph.Star

/-!
# Extremal Bounds for Paths, Stars, Matchings, and Nearly Regular Graphs

Classical extremal graph theory bounds on paths, stars, matchings, and nearly regular / Harary
graphs:

1. **Nearly `d`-regular graphs** (`SimpleGraph.IsNearlyRegular`): edge-count characterization,
   isomorphism invariance, and closure under disjoint sums with `d`-regular graphs.
2. **Chvátal–Hanson bound**: `2 * G.maxMatchingSize = G.maxMatchedOn Finset.univ` and
   `|E(G)| ≤ ν(G) * Δ + ν(G)` via the Gallai–Edmonds decomposition.
3. **Faudree–Schelp / Kopylov exact Turán theorem for `P₅`**: `SimpleGraph.p5ExtremalGraph n`,
   connected `P₅`-free unicyclic bound on `≥ 5` vertices, exact `extremalNumber n (pathGraph 5)`,
   and uniqueness of `p5ExtremalGraph n` up to isomorphism.
4. **Harary graphs and Yuan's star-path construction**: `SimpleGraph.hararyGraph d m`, its
   near-regularity and parity regularity, and nearly `(k - 1)`-regular `P_{2k-1}`-free graphs on
   `n ≥ 2k` vertices (`k ≥ 2`).
5. **Yuan's many disjoint paths and stars lemma**: `q` vertex-disjoint copies of
   `pathGraph (k' + 2)` and `starGraph (0 : Fin (k' + 2))` in bounded-degree graphs of average
   degree at least `k' + ε`.

## Main declarations

- `SimpleGraph.IsNearlyRegular`,
  `SimpleGraph.isNearlyRegular_iff_forall_degree_le_and_card_edgeFinset_eq`
- `SimpleGraph.two_mul_maxMatchingSize_eq_maxMatchedOn`,
  `SimpleGraph.card_edgeFinset_le_maxMatchingSize_mul_add`
- `SimpleGraph.p5ExtremalGraph`, `SimpleGraph.extremalNumber_pathGraph_five`,
  `SimpleGraph.card_edgeFinset_eq_iff_nonempty_iso_p5ExtremalGraph`
- `SimpleGraph.hararyGraph`, `SimpleGraph.exists_isNearlyRegular_free_pathGraph_two_mul_sub_one`
- `SimpleGraph.free_starGraph_iff_forall_degree_lt`,
  `SimpleGraph.exists_disjoint_pathGraph_and_starGraph_of_card_edgeFinset`
-/

@[expose] public section

open Finset

namespace SimpleGraph

/-! ### 1. Nearly `d`-Regular Graphs -/

section NearlyRegular

variable {V W : Type*}

/-- A finite simple graph `G` is *nearly `d`-regular* if every vertex has degree `d` or `d - 1`
(expressed without natural subtraction as `G.degree v = d ∨ G.degree v + 1 = d`) and at most one
vertex has degree different from `d`. When `d = 0`, this reduces to `∀ v, G.degree v = 0`. -/
def IsNearlyRegular [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) : Prop :=
  (∀ v, G.degree v = d ∨ G.degree v + 1 = d) ∧
    (Finset.univ.filter fun v ↦ G.degree v ≠ d).card ≤ 1

/-- Definitional unfolding of `SimpleGraph.IsNearlyRegular`. -/
theorem isNearlyRegular_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) :
    G.IsNearlyRegular d ↔
      (∀ v, G.degree v = d ∨ G.degree v + 1 = d) ∧
        (Finset.univ.filter fun v ↦ G.degree v ≠ d).card ≤ 1 :=
  Iff.rfl

/-- Every vertex of a nearly `d`-regular graph has degree at most `d`. -/
theorem IsNearlyRegular.degree_le [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (h : G.IsNearlyRegular d) (v : V) : G.degree v ≤ d := by
  rcases h.1 v with hEq | hSucc <;> omega

/-- Every `d`-regular finite graph is nearly `d`-regular. -/
theorem IsRegularOfDegree.isNearlyRegular [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {d : ℕ} (h : G.IsRegularOfDegree d) : G.IsNearlyRegular d :=
  ⟨fun v ↦ Or.inl (h v), by
    have : (Finset.univ.filter fun v ↦ G.degree v ≠ d) = ∅ := by ext v; simp [h v]
    simp [this]⟩

private lemma sum_degrees_add_deficit [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {d : ℕ} (hdeg : ∀ v, G.degree v ≤ d) :
    (∑ v : V, G.degree v) + ∑ v : V, (d - G.degree v) = d * Fintype.card V := by
  rw [← Finset.sum_add_distrib]
  calc ∑ v : V, (G.degree v + (d - G.degree v))
      = ∑ _v : V, d := Finset.sum_congr rfl fun v _ ↦ Nat.add_sub_of_le (hdeg v)
    _ = d * Fintype.card V := by simp [mul_comm]

/-- A nearly `d`-regular graph on `V` has exactly `d * Fintype.card V / 2` edges. -/
theorem IsNearlyRegular.card_edgeFinset [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {d : ℕ} (h : G.IsNearlyRegular d) :
    G.edgeFinset.card = d * Fintype.card V / 2 := by
  have hdef : ∑ v : V, (d - G.degree v) = (Finset.univ.filter fun v ↦ G.degree v ≠ d).card := by
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rcases h.1 v with hEq | hSucc
    · simp [hEq]
    · simp [show G.degree v ≠ d by omega, show d - G.degree v = 1 by omega]
  have hsum := sum_degrees_add_deficit h.degree_le
  have hhand := G.sum_degrees_eq_twice_card_edges
  have hcard := h.2
  omega

/-- A finite graph is nearly `d`-regular if and only if every vertex has degree at most `d` and
it has `d * Fintype.card V / 2` edges. Holds uniformly for all `d : ℕ`, including `d = 0`. -/
theorem isNearlyRegular_iff_forall_degree_le_and_card_edgeFinset_eq [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} :
    G.IsNearlyRegular d ↔
      (∀ v, G.degree v ≤ d) ∧ G.edgeFinset.card = d * Fintype.card V / 2 := by
  refine ⟨fun h ↦ ⟨h.degree_le, h.card_edgeFinset⟩, fun ⟨hdeg, hedge⟩ ↦ ?_⟩
  have hsum := sum_degrees_add_deficit hdeg
  have hhand := G.sum_degrees_eq_twice_card_edges
  have hdef_le : ∑ v : V, (d - G.degree v) ≤ 1 := by omega
  refine ⟨fun v ↦ ?_, ?_⟩
  · have hv := Finset.single_le_sum (f := fun w : V ↦ d - G.degree w)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ v)
    have hdv := hdeg v
    omega
  · let S := Finset.univ.filter fun v ↦ G.degree v ≠ d
    have hS : S.card ≤ ∑ v ∈ S, (d - G.degree v) := by
      rw [Finset.card_eq_sum_ones]
      refine Finset.sum_le_sum fun v hv ↦ ?_
      have hne := (Finset.mem_filter.mp hv).2; have hdv := hdeg v; omega
    exact hS.trans ((Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _).trans hdef_le)

/-- Near regularity transfers along graph isomorphisms. -/
theorem IsNearlyRegular.congr [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] {d : ℕ} (e : G ≃g H) (hG : G.IsNearlyRegular d) :
    H.IsNearlyRegular d := by
  rw [isNearlyRegular_iff_forall_degree_le_and_card_edgeFinset_eq] at hG ⊢
  exact ⟨fun w ↦ e.symm.degree_eq w ▸ hG.1 (e.symm w),
    by rw [← e.card_edgeFinset_eq, ← Fintype.card_congr e.toEquiv]; exact hG.2⟩

/-- Isomorphic finite graphs have the same near-regularity. -/
theorem Iso.isNearlyRegular_iff [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] {d : ℕ} (e : G ≃g H) :
    G.IsNearlyRegular d ↔ H.IsNearlyRegular d :=
  ⟨fun h ↦ h.congr e, fun h ↦ h.congr e.symm⟩

/-- The disjoint sum of a `d`-regular graph on the left and a nearly `d`-regular graph on the
right is nearly `d`-regular. -/
theorem IsNearlyRegular.sum_of_isRegularOfDegree_left [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj] {d : ℕ}
    (hG : G.IsRegularOfDegree d) (hH : H.IsNearlyRegular d) :
    (G ⊕g H).IsNearlyRegular d := by
  rw [isNearlyRegular_iff_forall_degree_le_and_card_edgeFinset_eq] at hH ⊢
  refine ⟨fun x ↦ ?_, ?_⟩
  · rcases x with u | w
    · rw [degree_sum_inl]; exact (hG u).le
    · rw [degree_sum_inr]; exact hH.1 w
  · have hGe : 2 * G.edgeFinset.card = d * Fintype.card V := by
      rw [← G.sum_degrees_eq_twice_card_edges]
      simpa [mul_comm] using Finset.sum_congr (s₁ := Finset.univ) rfl fun v _ ↦ hG v
    rw [card_edgeFinset_sum, hH.2, Fintype.card_sum, mul_add]
    omega

/-- The disjoint sum of a nearly `d`-regular graph on the left and a `d`-regular graph on the
right is nearly `d`-regular. -/
theorem IsNearlyRegular.sum_of_isRegularOfDegree_right [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj] {d : ℕ}
    (hG : G.IsNearlyRegular d) (hH : H.IsRegularOfDegree d) :
    (G ⊕g H).IsNearlyRegular d :=
  (hG.sum_of_isRegularOfDegree_left hH).congr (Iso.sumComm (G := H) (H := G))

end NearlyRegular

/-! ### 2. Chvátal–Hanson Bound -/

section ChvatalHanson

variable {V : Type*}

/-- Twice the maximum matching size `G.maxMatchingSize` equals the Gallai–Edmonds maximum matched
vertex count `G.maxMatchedOn Finset.univ`. -/
theorem two_mul_maxMatchingSize_eq_maxMatchedOn [Fintype V] (G : SimpleGraph V) :
    2 * G.maxMatchingSize = G.maxMatchedOn Finset.univ := by
  classical
  refine le_antisymm ?_ ?_
  · obtain ⟨M, hM, hcard⟩ := G.exists_isMatchingSet_card_eq_maxMatchingSize
    let m : V → Option V := fun u ↦
      if h : ∃ w, s(u, w) ∈ M then some (Classical.choose h) else none
    have hm : G.IsMatchOn Finset.univ m := by
      refine ⟨fun u v huv ↦ ?_, fun u v huv ↦ ?_⟩
      · simp only [m] at huv; split_ifs at huv with hex
        cases huv; exact ⟨mem_univ _, mem_univ _, hM.1 (Classical.choose_spec hex)⟩
      · simp only [m] at huv; split_ifs at huv with hex; cases huv
        set v := Classical.choose hex
        have hmem : s(u, v) ∈ M := Classical.choose_spec hex
        have hexv : ∃ w, s(v, w) ∈ M := ⟨u, by rwa [Sym2.eq_swap]⟩
        simp only [m, hexv, ↓reduceDIte, Option.some.injEq]
        rcases Sym2.eq_iff.mp (hM.eq_of_mem (Classical.choose_spec hexv) hmem
          (Sym2.mem_mk_left _ _) (Sym2.mem_mk_right _ _)) with ⟨hvu, _⟩ | ⟨_, hwu⟩
        · exact (hM.not_isDiag hmem (Sym2.mk_isDiag_iff.mpr hvu.symm)).elim
        · exact hwu
    have hverts : (Finset.univ.filter fun u ↦ (m u).isSome) = edgeMatchingVerts M := by
      ext u; simp only [mem_filter, mem_univ, true_and, mem_edgeMatchingVerts_iff, m]
      refine ⟨fun hs ↦ ?_, fun ⟨e, heM, hue⟩ ↦ ?_⟩
      · split_ifs at hs with hex
        · exact ⟨s(u, Classical.choose hex), Classical.choose_spec hex, Sym2.mem_mk_left _ _⟩
        · simp at hs
      · induction e using Sym2.ind with | _ a b =>
        rcases Sym2.mem_iff.mp hue with rfl | rfl
        · exact by simp [show ∃ w, s(u, w) ∈ M from ⟨b, heM⟩]
        · exact by simp [show ∃ w, s(u, w) ∈ M from ⟨a, by rwa [Sym2.eq_swap]⟩]
    exact (by rw [matchedOn_def, hverts, hM.card_edgeMatchingVerts, hcard] :
      matchedOn Finset.univ m = 2 * G.maxMatchingSize) ▸ matchedOn_le_maxMatchedOn hm
  · obtain ⟨m, hm, hmax⟩ := G.exists_isMatchOn_maxMatchedOn Finset.univ
    let M : Finset (Sym2 V) := Finset.univ.biUnion fun u ↦
      match m u with | none => ∅ | some v => {s(u, v)}
    have hMmem : ∀ e, e ∈ M ↔ ∃ u v, m u = some v ∧ e = s(u, v) := fun e ↦ by
      simp only [M, mem_biUnion, mem_univ, true_and]
      refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun ⟨u, v, hmu, hEq⟩ ↦ ⟨u, by simp [hmu, hEq]⟩⟩
      cases hmu : m u with
      | none => simp [hmu] at hu
      | some v => simp only [hmu, mem_singleton] at hu; exact ⟨u, v, hmu, hu⟩
    have hM : G.IsMatchingSet (M : Set (Sym2 V)) := by
      refine ⟨fun e he ↦ ?_, fun e₁ he₁ e₂ he₂ hne ↦ Set.disjoint_left.mpr fun w hw₁ hw₂ ↦ hne ?_⟩
      · obtain ⟨u, v, hmu, rfl⟩ := (hMmem e).mp he; exact (hm.1 u v hmu).2.2
      · obtain ⟨u₁, v₁, hm₁, rfl⟩ := (hMmem e₁).mp he₁
        obtain ⟨u₂, v₂, hm₂, rfl⟩ := (hMmem e₂).mp he₂
        rcases Sym2.mem_iff.mp hw₁ with rfl | rfl <;> rcases Sym2.mem_iff.mp hw₂ with rfl | rfl
        · exact congrArg (s(w, ·)) (Option.some.inj (hm₁.symm.trans hm₂))
        · rw [Sym2.eq_swap]
          exact congrArg (s(·, w)) (Option.some.inj (hm₁.symm.trans (hm.2 u₂ w hm₂)))
        · rw [Sym2.eq_swap]
          exact congrArg (s(w, ·)) (Option.some.inj ((hm.2 u₁ w hm₁).symm.trans hm₂))
        · exact congrArg (s(·, w))
            (Option.some.inj ((hm.2 u₁ w hm₁).symm.trans (hm.2 u₂ w hm₂)))
    have hverts : edgeMatchingVerts M = Finset.univ.filter fun u ↦ (m u).isSome := by
      ext w; simp only [mem_edgeMatchingVerts_iff, mem_filter, mem_univ, true_and]
      refine ⟨fun ⟨e, heM, hwe⟩ ↦ ?_, fun hs ↦ ?_⟩
      · obtain ⟨u, v, hmu, rfl⟩ := (hMmem e).mp heM
        rcases Sym2.mem_iff.mp hwe with rfl | rfl
        · simp [hmu]
        · simp [hm.2 u w hmu]
      · obtain ⟨v, hmv⟩ := Option.isSome_iff_exists.mp hs
        exact ⟨s(w, v), (hMmem _).mpr ⟨w, v, hmv, rfl⟩, Sym2.mem_mk_left w v⟩
    have hcard : 2 * M.card = G.maxMatchedOn Finset.univ := by
      rw [← hmax, matchedOn_def, ← hverts, hM.card_edgeMatchingVerts]
    have hle := hM.card_le_maxMatchingSize; omega

private lemma two_mul_card_edgesIn_eq_sum [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) :
    let E := G.edgeFinset.filter fun e ↦ ∀ v ∈ e, v ∈ T
    2 * E.card = ∑ v ∈ T, (E.filter fun e ↦ v ∈ e).card := by
  intro E
  have h1 : ∀ e ∈ E, (T.filter fun v ↦ v ∈ e).card = 2 := fun e he ↦ by
    have he1 := mem_filter.mp he
    have heq : T.filter (fun v ↦ v ∈ e) = e.toFinset := by
      ext v; simp only [mem_filter, Sym2.mem_toFinset]
      exact ⟨And.right, fun hv ↦ ⟨he1.2 v hv, hv⟩⟩
    rw [heq]
    exact Sym2.card_toFinset_of_not_isDiag e
      (G.not_isDiag_of_mem_edgeSet (G.mem_edgeFinset.mp he1.1))
  calc 2 * E.card = ∑ _e ∈ E, 2 := by simp [mul_comm]
    _ = ∑ e ∈ E, (T.filter fun v ↦ v ∈ e).card := sum_congr rfl fun e he ↦ (h1 e he).symm
    _ = ∑ e ∈ E, ∑ v ∈ T, if v ∈ e then 1 else 0 := sum_congr rfl fun _ _ ↦ by rw [card_filter]
    _ = ∑ v ∈ T, ∑ e ∈ E, if v ∈ e then 1 else 0 := sum_comm
    _ = ∑ v ∈ T, (E.filter fun e ↦ v ∈ e).card := sum_congr rfl fun _ _ ↦ by rw [card_filter]

private lemma two_mul_card_edgesIn_le_deg [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {Δ : ℕ} (hΔ : ∀ v, G.degree v ≤ Δ) (T : Finset V) :
    2 * (G.edgeFinset.filter fun e ↦ ∀ v ∈ e, v ∈ T).card ≤ Δ * T.card := by
  rw [two_mul_card_edgesIn_eq_sum]
  calc ∑ v ∈ T, ((G.edgeFinset.filter fun e ↦ ∀ w ∈ e, w ∈ T).filter fun e ↦ v ∈ e).card
      ≤ ∑ v ∈ T, (G.incidenceFinset v).card := sum_le_sum fun v _ ↦ card_le_card fun e he ↦ by
        have h := mem_filter.mp he
        exact G.mem_incidenceFinset.mpr ⟨G.mem_edgeFinset.mp (mem_filter.mp h.1).1, h.2⟩
    _ = ∑ v ∈ T, G.degree v := sum_congr rfl fun v _ ↦ G.card_incidenceFinset_eq_degree v
    _ ≤ ∑ _v ∈ T, Δ := sum_le_sum fun v _ ↦ hΔ v
    _ = Δ * T.card := by simp [mul_comm]

private lemma two_mul_card_edgesIn_le_mul_pred [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) :
    2 * (G.edgeFinset.filter fun e ↦ ∀ v ∈ e, v ∈ T).card ≤ T.card * (T.card - 1) := by
  rw [two_mul_card_edgesIn_eq_sum]
  calc ∑ v ∈ T, ((G.edgeFinset.filter fun e ↦ ∀ w ∈ e, w ∈ T).filter fun e ↦ v ∈ e).card
      ≤ ∑ v ∈ T, ((T.erase v).image fun w ↦ s(v, w)).card :=
        sum_le_sum fun v _ ↦ card_le_card fun e he ↦ by
          have h1 := mem_filter.mp he; have h2 := mem_filter.mp h1.1
          induction e using Sym2.ind with | _ a b =>
          have hne := G.ne_of_adj (G.mem_edgeFinset.mp h2.1)
          rcases Sym2.mem_iff.mp h1.2 with rfl | rfl
          · exact mem_image.mpr ⟨b, mem_erase.mpr ⟨hne.symm, h2.2 b (Sym2.mem_mk_right _ _)⟩, rfl⟩
          · exact mem_image.mpr
              ⟨a, mem_erase.mpr ⟨hne, h2.2 a (Sym2.mem_mk_left _ _)⟩, Sym2.eq_swap⟩
    _ ≤ ∑ v ∈ T, (T.erase v).card := sum_le_sum fun _ _ ↦ card_image_le
    _ = ∑ _v ∈ T, (T.card - 1) := sum_congr rfl fun v hv ↦ card_erase_of_mem hv
    _ = T.card * (T.card - 1) := by simp

private lemma card_edgesIn_le_of_odd [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {Δ : ℕ} (hΔ : ∀ v, G.degree v ≤ Δ)
    {K : Finset V} (hodd : Odd K.card) :
    (G.edgeFinset.filter fun e ↦ ∀ v ∈ e, v ∈ K).card ≤ (Δ + 1) * (K.card / 2) := by
  obtain ⟨k, hk⟩ := hodd
  have h1 := two_mul_card_edgesIn_le_deg G hΔ K
  have h2 := two_mul_card_edgesIn_le_mul_pred G K
  rw [show K.card / 2 = k by omega]; rw [hk] at h1 h2
  by_cases hle : 2 * k ≤ Δ
  · rw [show (2 * k + 1) * (2 * k + 1 - 1) = 2 * ((2 * k + 1) * k) by
      rw [show 2 * k + 1 - 1 = 2 * k by omega]; ring] at h2
    exact (by omega : _ ≤ (2 * k + 1) * k).trans (Nat.mul_le_mul_right k (by omega))
  · rw [show Δ * (2 * k + 1) = 2 * (Δ * k) + Δ by ring] at h1
    have h3 : (G.edgeFinset.filter fun e ↦ ∀ v ∈ e, v ∈ K).card ≤ Δ * k + Δ / 2 := by omega
    calc (G.edgeFinset.filter fun e ↦ ∀ v ∈ e, v ∈ K).card ≤ Δ * k + k := by omega
      _ = (Δ + 1) * k := by ring

/-- **Chvátal–Hanson bound**: any finite graph `G` of maximum degree at most `Δ` satisfies
`|E(G)| ≤ ν(G) * Δ + ν(G)`, where `ν(G) = G.maxMatchingSize`. -/
theorem card_edgeFinset_le_maxMatchingSize_mul_add [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {Δ : ℕ} (hΔ : ∀ v, G.degree v ≤ Δ) :
    G.edgeFinset.card ≤ G.maxMatchingSize * Δ + G.maxMatchingSize := by
  classical
  obtain ⟨hodd, hform⟩ := G.gallai_edmonds_structure Finset.univ
  obtain ⟨_, hCclosed, hCdisj, hCun⟩ := G.gallaiEdmondsComps_props Finset.univ
  have hdisjDA := G.disjoint_gallaiEdmondsD_gallaiEdmondsA Finset.univ
  set D := G.gallaiEdmondsD Finset.univ; set A := G.gallaiEdmondsA Finset.univ
  set Comps := G.gallaiEdmondsComps Finset.univ
  have h1 := card_sdiff_add_card_eq_card (subset_univ (D ∪ A))
  set C := Finset.univ \ (D ∪ A)
  let edgesIn : Finset V → Finset (Sym2 V) :=
    fun T ↦ G.edgeFinset.filter fun e ↦ ∀ v ∈ e, v ∈ T
  have hcardV : Fintype.card V = D.card + A.card + C.card := by
    rw [card_univ, card_union_of_disjoint hdisjDA] at h1; omega
  have hcardD_split : D.card = Comps.card + 2 * ∑ K ∈ Comps, (K.card / 2) := by
    have hD : D.card = ∑ K ∈ Comps, K.card := by rw [← hCun, card_biUnion hCdisj]; rfl
    rw [hD, mul_sum, card_eq_sum_ones, ← sum_add_distrib]
    refine sum_congr rfl fun K hK ↦ ?_; obtain ⟨k, hk⟩ := hodd K hK; omega
  have hmatched : 2 * G.maxMatchingSize =
      C.card + 2 * A.card + 2 * ∑ K ∈ Comps, (K.card / 2) := by
    rw [G.two_mul_maxMatchingSize_eq_maxMatchedOn]; rw [card_univ] at hform; omega
  have hCeven : C.card = 2 * (C.card / 2) := by omega
  have hnu : G.maxMatchingSize = C.card / 2 + A.card + ∑ K ∈ Comps, (K.card / 2) := by omega
  have hcov : G.edgeFinset ⊆
      (A.biUnion fun a ↦ G.incidenceFinset a) ∪ edgesIn C ∪ Comps.biUnion edgesIn := by
    intro e he; induction e using Sym2.ind with | _ u v =>
    have huv : G.Adj u v := G.mem_edgeFinset.mp he
    by_cases huA : u ∈ A
    · exact mem_union_left _ (mem_union_left _
        (mem_biUnion.mpr ⟨u, huA, G.mem_incidenceFinset.mpr ⟨huv, Sym2.mem_mk_left u v⟩⟩))
    · by_cases hvA : v ∈ A
      · exact mem_union_left _ (mem_union_left _
          (mem_biUnion.mpr ⟨v, hvA, G.mem_incidenceFinset.mpr ⟨huv, Sym2.mem_mk_right u v⟩⟩))
      · by_cases huD : u ∈ D
        · have hvD : v ∈ D := by_contra fun hvD ↦
            hvA (mem_gallaiEdmondsA.mpr ⟨mem_univ v, hvD, u, huD, huv⟩)
          obtain ⟨K, hK, huK⟩ := mem_biUnion.mp (by rwa [hCun] : u ∈ Comps.biUnion id)
          have hvK : v ∈ K := hCclosed K hK u huK v hvD huv
          refine mem_union_right _ (mem_biUnion.mpr ⟨K, hK, mem_filter.mpr ⟨he, fun w hw ↦ ?_⟩⟩)
          rcases Sym2.mem_iff.mp hw with rfl | rfl <;> assumption
        · have hvD : v ∉ D := fun hvD ↦
            huA (mem_gallaiEdmondsA.mpr ⟨mem_univ u, huD, v, hvD, huv.symm⟩)
          refine mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨he, fun w hw ↦ ?_⟩))
          rcases Sym2.mem_iff.mp hw with rfl | rfl <;>
            exact mem_sdiff.mpr ⟨mem_univ _, by simp [huD, huA, hvD, hvA]⟩
  have hA_bound : (A.biUnion fun a ↦ G.incidenceFinset a).card ≤ Δ * A.card := by
    calc (A.biUnion fun a ↦ G.incidenceFinset a).card
        ≤ ∑ a ∈ A, (G.incidenceFinset a).card := card_biUnion_le
      _ = ∑ a ∈ A, G.degree a := sum_congr rfl fun a _ ↦ G.card_incidenceFinset_eq_degree a
      _ ≤ ∑ _a ∈ A, Δ := sum_le_sum fun a _ ↦ hΔ a
      _ = Δ * A.card := by simp [mul_comm]
  have hC_bound : (edgesIn C).card ≤ Δ * (C.card / 2) := by
    have hC2 := two_mul_card_edgesIn_le_deg G hΔ C
    change 2 * (edgesIn C).card ≤ Δ * C.card at hC2
    rw [hCeven, show Δ * (2 * (C.card / 2)) = 2 * (Δ * (C.card / 2)) by ring] at hC2; omega
  have hD_bound : (Comps.biUnion edgesIn).card ≤ (Δ + 1) * ∑ K ∈ Comps, (K.card / 2) := by
    calc (Comps.biUnion edgesIn).card
        ≤ ∑ K ∈ Comps, (edgesIn K).card := card_biUnion_le
      _ ≤ ∑ K ∈ Comps, (Δ + 1) * (K.card / 2) :=
          sum_le_sum fun K hK ↦ card_edgesIn_le_of_odd G hΔ (hodd K hK)
      _ = (Δ + 1) * ∑ K ∈ Comps, (K.card / 2) := (mul_sum _ _ _).symm
  have htot := (card_le_card hcov).trans
    ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
  have hcalc : Δ * A.card + Δ * (C.card / 2) + (Δ + 1) * ∑ K ∈ Comps, (K.card / 2) ≤
      (Δ + 1) * G.maxMatchingSize := by
    rw [hnu]
    have := Nat.mul_le_mul_right A.card (Nat.le_succ Δ)
    have := Nat.mul_le_mul_right (C.card / 2) (Nat.le_succ Δ); linarith
  have hfinal : (Δ + 1) * G.maxMatchingSize = G.maxMatchingSize * Δ + G.maxMatchingSize := by ring
  omega

/-- Corollary of the Chvátal–Hanson bound with explicit upper bounds `G.maxMatchingSize ≤ ν` and
`∀ v, G.degree v ≤ Δ`. -/
theorem card_edgeFinset_le_of_maxMatchingSize_le [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {ν Δ : ℕ} (hν : G.maxMatchingSize ≤ ν) (hΔ : ∀ v, G.degree v ≤ Δ) :
    G.edgeFinset.card ≤ ν * Δ + ν :=
  (G.card_edgeFinset_le_maxMatchingSize_mul_add hΔ).trans
    (Nat.add_le_add (Nat.mul_le_mul_right Δ hν) hν)

end ChvatalHanson

/-! ### 3. Faudree–Schelp / Kopylov Exact Turán Theorem for `P₅` -/

section PathFiveTuran

variable {V : Type*}

/-- The canonical `P₅`-free extremal graph on `Fin n`, consisting of `n / 4` vertex-disjoint copies
of `K₄` together with a remainder clique `K_{n % 4}`. -/
def p5ExtremalGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ u.val / 4 = v.val / 4
  symm.symm _ _ h := ⟨h.1.symm, h.2.symm⟩
  loopless.irrefl _ h := h.1 rfl

/-- Definitional unfolding of adjacency in `SimpleGraph.p5ExtremalGraph`. -/
theorem p5ExtremalGraph_def (n : ℕ) :
    (p5ExtremalGraph n).Adj = fun u v ↦ u ≠ v ∧ u.val / 4 = v.val / 4 :=
  rfl

@[simp, grind =]
theorem p5ExtremalGraph_adj {n : ℕ} {u v : Fin n} :
    (p5ExtremalGraph n).Adj u v ↔ u ≠ v ∧ u.val / 4 = v.val / 4 :=
  Iff.rfl

/-- Decidability of adjacency in `SimpleGraph.p5ExtremalGraph`. -/
instance instDecidableRelP5ExtremalGraphAdj (n : ℕ) :
    DecidableRel (p5ExtremalGraph n).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧ u.val / 4 = v.val / 4))

/-- Canonical isomorphism identifying `p5ExtremalGraph n` with the disjoint union of `n / 4`
copies of `K₄` and a remainder clique `K_{n % 4}`. -/
def p5ExtremalGraphIsoCliqueUnion (n : ℕ) :
    p5ExtremalGraph n ≃g
      cliqueUnion (fun _ : Fin (n / 4) ↦ 4) ⊕g (⊤ : SimpleGraph (Fin (n % 4))) where
  toFun u :=
    if h : u.val / 4 < n / 4 then
      .inl ⟨⟨u.val / 4, h⟩, ⟨u.val % 4, Nat.mod_lt _ (by omega)⟩⟩
    else
      .inr ⟨u.val % 4, by omega⟩
  invFun
    | .inl ⟨q, r⟩ => ⟨4 * q.val + r.val, by omega⟩
    | .inr r => ⟨4 * (n / 4) + r.val, by omega⟩
  left_inv u := by dsimp only; split_ifs <;> (apply Fin.ext; dsimp only; omega)
  right_inv x := by
    rcases x with ⟨q, r⟩ | r
    · simp only [show (4 * q.val + r.val) / 4 < n / 4 by omega, ↓reduceDIte, Sum.inl.injEq,
        Sigma.mk.inj_iff, heq_eq_eq]
      exact ⟨Fin.ext (by dsimp only; omega), Fin.ext (by dsimp only; omega)⟩
    · simp only [show ¬ (4 * (n / 4) + r.val) / 4 < n / 4 by omega, ↓reduceDIte, Sum.inr.injEq]
      exact Fin.ext (by dsimp only; omega)
  map_rel_iff' := by
    intro u v; dsimp only [Equiv.coe_fn_mk]
    split_ifs with hu hv
    · simp only [sum_adj_inl, cliqueUnion_adj, p5ExtremalGraph_adj, ne_eq, Sigma.mk.inj_iff,
        Fin.ext_iff, heq_eq_eq]
      exact ⟨fun ⟨hne, hq⟩ ↦ ⟨fun h ↦ hne ⟨by rw [h], by rw [h]⟩, hq⟩,
        fun ⟨hne, hq⟩ ↦ ⟨fun ⟨h1, h2⟩ ↦ hne (by omega), hq⟩⟩
    · simp only [sum_adj, p5ExtremalGraph_adj, false_iff, not_and]; intro _; omega
    · simp only [sum_adj, p5ExtremalGraph_adj, false_iff, not_and]; intro _; omega
    · simp only [sum_adj_inr, top_adj, p5ExtremalGraph_adj, ne_eq, Fin.ext_iff]
      exact ⟨fun hmod ↦ ⟨fun h ↦ hmod (by rw [h]), by omega⟩, fun ⟨hne, _⟩ hmod ↦ hne (by omega)⟩

/-- `p5ExtremalGraph n` is `P₅`-free for every `n : ℕ`. -/
theorem free_pathGraph_five_p5ExtremalGraph (n : ℕ) :
    (pathGraph 5).Free (p5ExtremalGraph n) := by
  rintro ⟨f⟩
  have hadj : ∀ i : Fin 4, (f ⟨i.val, by omega⟩).val / 4 = (f ⟨i.val + 1, by omega⟩).val / 4 :=
      fun i ↦
    ((p5ExtremalGraph_adj).mp (f.toHom.map_rel (by simp [pathGraph_adj]))).2
  have hsame : ∀ i : Fin 5, (f i).val / 4 = (f 0).val / 4 := fun i ↦ by
    induction hi : i.val generalizing i with
    | zero => exact congrArg (fun x : Fin 5 ↦ (f x).val / 4) (Fin.ext hi)
    | succ k ih =>
      have hk : k < 4 := by omega
      rw [← show (⟨k + 1, by omega⟩ : Fin 5) = i from Fin.ext hi.symm, ← hadj ⟨k, hk⟩]
      exact ih ⟨k, by omega⟩ rfl
  have hcard := Fintype.card_le_of_injective
    (fun i : Fin 5 ↦ (⟨(f i).val % 4, Nat.mod_lt _ (by omega)⟩ : Fin 4)) fun i j hij ↦ by
      have hmod : (f i).val % 4 = (f j).val % 4 := congrArg Fin.val hij
      have hdiv : (f i).val / 4 = (f j).val / 4 := (hsame i).trans (hsame j).symm
      exact f.injective (show f i = f j from Fin.ext (by omega))
  simp at hcard

/-- Exact edge count of `p5ExtremalGraph n`: `6 * (n / 4) + (n % 4).choose 2`. -/
theorem card_edgeFinset_p5ExtremalGraph (n : ℕ) :
    (p5ExtremalGraph n).edgeFinset.card = 6 * (n / 4) + (n % 4).choose 2 := by
  rw [(p5ExtremalGraphIsoCliqueUnion n).card_edgeFinset_eq, card_edgeFinset_sum,
    card_edgeFinset_cliqueUnion, card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
  simp [Nat.choose, mul_comm]

private lemma exists_isPath_of_length_le {G : SimpleGraph V} {u v : V} {p : G.Walk u v}
    (hp : p.IsPath) {k : ℕ} (hk : k ≤ p.length) :
    ∃ (a b : V) (q : G.Walk a b), q.IsPath ∧ q.length = k := by
  induction p generalizing k with
  | @nil u₀ =>
    cases k with
    | zero => exact ⟨u₀, u₀, Walk.nil, Walk.IsPath.nil, Walk.length_nil⟩
    | succ _ => simp at hk
  | @cons a b c hab rest ih =>
    cases k with
    | zero => exact ⟨a, a, Walk.nil, Walk.IsPath.nil, Walk.length_nil⟩
    | succ k =>
      simp only [Walk.length_cons] at hk
      by_cases hkr : k + 1 ≤ rest.length
      · exact ih hp.of_cons hkr
      · exact ⟨a, c, .cons hab rest, hp, by simp [show rest.length = k by omega]⟩

private lemma not_free_pathGraph_five_of_five {G : SimpleGraph V} {v₀ v₁ v₂ v₃ v₄ : V}
    (h01 : G.Adj v₀ v₁) (h12 : G.Adj v₁ v₂) (h23 : G.Adj v₂ v₃) (h34 : G.Adj v₃ v₄)
    (hnd : [v₀, v₁, v₂, v₃, v₄].Nodup) : ¬ (pathGraph 5).Free G := by
  rw [Free, not_not]
  exact (Walk.IsPath.mk' (p := .cons h01 (.cons h12 (.cons h23 (.cons h34 .nil))))
    hnd).isContained_pathGraph

private lemma exists_adj_out_in_of_connected {G : SimpleGraph V} (hconn : G.Connected)
    {S : Finset V} (hSne : S.Nonempty) (hSc : ∃ x : V, x ∉ S) :
    ∃ y ∉ S, ∃ s ∈ S, G.Adj y s := by
  obtain ⟨s₀, hs₀⟩ := hSne; obtain ⟨x, hx⟩ := hSc; obtain ⟨p⟩ := hconn x s₀
  have haux : ∀ {a b : V} (w : G.Walk a b), a ∉ S → b ∈ S → ∃ y ∉ S, ∃ s ∈ S, G.Adj y s := by
    intro a b w; induction w with
    | nil => intro ha hb; exact (ha hb).elim
    | @cons a b _ hab _ ih =>
      intro ha hc
      by_cases hb : b ∈ S
      · exact ⟨a, ha, b, hb, hab⟩
      · exact ih hb hc
  exact haux p hx hs₀

private lemma cycle_length_eq_three_of_connected_of_free_pathGraph_five [Fintype V]
    {G : SimpleGraph V} (hconn : G.Connected) (hm : 5 ≤ Fintype.card V)
    (hfree : (pathGraph 5).Free G) {v : V} {c : G.Walk v v} (hc : c.IsCycle) :
    c.length = 3 := by
  classical
  have hge3 := hc.three_le_length
  by_contra hne3
  cases c with
  | nil => simp at hge3
  | @cons _ v₁ _ h01 rest =>
    by_cases hge5 : 5 ≤ (Walk.cons h01 rest).length
    · obtain ⟨a, b, q, hq, hqlen⟩ := exists_isPath_of_length_le (Walk.IsPath.mk' hc.support_nodup)
        (k := 4) (by simp only [Walk.length_cons] at hge5; omega)
      exact hfree (by have h := hq.isContained_pathGraph; rwa [hqlen] at h)
    · have hlen3 : rest.length = 3 := by simp only [Walk.length_cons] at hge3 hne3 hge5; omega
      cases rest with | nil => simp at hlen3 | @cons _ v₂ _ h12 r2 =>
      cases r2 with | nil => simp at hlen3 | @cons _ v₃ _ h23 r3 =>
      cases r3 with | nil => simp at hlen3 | @cons _ v₄ _ h34 r4 =>
      cases r4 with | cons _ _ => simp at hlen3 | nil =>
      have hnd4 : [v₁, v₂, v₃, v].Nodup := hc.support_nodup
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, and_true] at hnd4
      rcases hnd4 with ⟨⟨h12', h13', h10'⟩, ⟨h23', h20'⟩, h30', -⟩
      set S : Finset V := {v, v₁, v₂, v₃}
      have hScard : S.card ≤ 4 := by
        have h1 := card_insert_le v {v₁, v₂, v₃}; have h2 := card_insert_le v₁ {v₂, v₃}
        have h3 := card_insert_le v₂ ({v₃} : Finset V); have h4 := card_singleton v₃
        dsimp only [S]; omega
      have hex : ∃ x : V, x ∉ S := by_contra fun hall ↦ by
        push Not at hall
        have := (eq_univ_iff_forall.mpr hall) ▸ hScard; rw [card_univ] at this; omega
      obtain ⟨y, hyS, s, hsS, hys⟩ := exists_adj_out_in_of_connected hconn ⟨v, by simp [S]⟩ hex
      have hy0 : y ≠ v := fun h ↦ hyS (by simp [S, h])
      have hy1 : y ≠ v₁ := fun h ↦ hyS (by simp [S, h])
      have hy2 : y ≠ v₂ := fun h ↦ hyS (by simp [S, h])
      have hy3 : y ≠ v₃ := fun h ↦ hyS (by simp [S, h])
      rcases (by simpa [S] using hsS : s = v ∨ s = v₁ ∨ s = v₂ ∨ s = v₃) with
        rfl | rfl | rfl | rfl
      · exact not_free_pathGraph_five_of_five hys h01 h12 h23
          (by simp [hy0, hy1, hy2, hy3, h12', h13', Ne.symm h10', h23', Ne.symm h20',
            Ne.symm h30']) hfree
      · exact not_free_pathGraph_five_of_five hys h12 h23 h34
          (by simp [hy0, hy1, hy2, hy3, h12', h13', h10', h23', h20', h30']) hfree
      · exact not_free_pathGraph_five_of_five hys h23 h34 h01
          (by simp [hy0, hy1, hy2, hy3, Ne.symm h12', Ne.symm h13', Ne.symm h10', h23', h20',
            h30']) hfree
      · exact not_free_pathGraph_five_of_five hys h34 h01 h12
          (by simp [hy0, hy1, hy2, hy3, h12', Ne.symm h13', Ne.symm h10', Ne.symm h23',
            Ne.symm h20', h30']) hfree

private lemma is3Clique_eq_of_connected_of_free_pathGraph_five [Fintype V]
    {G : SimpleGraph V} (hconn : G.Connected) (hm : 5 ≤ Fintype.card V)
    (hfree : (pathGraph 5).Free G) {T₁ T₂ : Finset V}
    (hT₁ : G.IsNClique 3 T₁) (hT₂ : G.IsNClique 3 T₂) : T₁ = T₂ := by
  classical
  by_contra hne
  have hle2 : (T₁ ∩ T₂).card ≤ 2 := by_contra fun hge3 ↦ by
    have hc : (T₁ ∩ T₂).card = 3 := by
      have := card_le_card (inter_subset_left (s₁ := T₁) (s₂ :=
          T₂)); rw [hT₁.card_eq] at this; omega
    exact hne ((eq_of_subset_of_card_le inter_subset_left (by rw [hc, hT₁.card_eq])).symm.trans
      (eq_of_subset_of_card_le inter_subset_right (by rw [hc, hT₂.card_eq])))
  by_cases h2 : (T₁ ∩ T₂).card = 2
  · obtain ⟨u, v, huv, hIeq⟩ := card_eq_two.mp h2
    obtain ⟨x, hxEq⟩ := card_eq_one.mp
      (by rw [card_sdiff_of_subset (inter_subset_left (s₁ := T₁) (s₂ := T₂)), hT₁.card_eq, h2])
    obtain ⟨y, hyEq⟩ := card_eq_one.mp
      (by rw [card_sdiff_of_subset (inter_subset_right (s₁ := T₁) (s₂ := T₂)), hT₂.card_eq, h2])
    have hx := mem_sdiff.mp (hxEq ▸ mem_singleton_self x)
    have hy := mem_sdiff.mp (hyEq ▸ mem_singleton_self y)
    have huI : u ∈ T₁ ∩ T₂ := hIeq ▸ by simp
    have hvI : v ∈ T₁ ∩ T₂ := hIeq ▸ by simp
    have hxu : x ≠ u := fun h ↦ hx.2 (h ▸ huI); have hxv : x ≠ v := fun h ↦ hx.2 (h ▸ hvI)
    have hyu : y ≠ u := fun h ↦ hy.2 (h ▸ huI); have hyv : y ≠ v := fun h ↦ hy.2 (h ▸ hvI)
    have hxy : x ≠ y := fun h ↦ hx.2 (mem_inter.mpr ⟨hx.1, h ▸ hy.1⟩)
    let c : G.Walk u u := .cons (hT₁.isClique (mem_inter.mp huI).1 hx.1 hxu.symm)
      (.cons (hT₁.isClique hx.1 (mem_inter.mp hvI).1 hxv)
        (.cons (hT₂.isClique (mem_inter.mp hvI).2 hy.1 hyv.symm)
          (.cons (hT₂.isClique hy.1 (mem_inter.mp huI).2 hyu) .nil)))
    have hc : c.IsCycle :=
      ⟨⟨⟨by simp only [c, Walk.edges_cons, Walk.edges_nil, List.nodup_cons, List.mem_cons,
            List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true, Sym2.eq_iff]; tauto⟩,
        by simp [c]⟩, by simp [c, hxv, hxy, hxu, hyv.symm, huv.symm, hyu]⟩
    have := cycle_length_eq_three_of_connected_of_free_pathGraph_five hconn hm hfree hc
    simp [c] at this
  · by_cases h1 : (T₁ ∩ T₂).card = 1
    · obtain ⟨v, hvEq⟩ := card_eq_one.mp h1
      have hvI : v ∈ T₁ ∩ T₂ := hvEq ▸ mem_singleton_self v
      obtain ⟨a, b, hab, h1eq⟩ := card_eq_two.mp
        (by rw [card_erase_of_mem (mem_inter.mp hvI).1, hT₁.card_eq])
      obtain ⟨c, d, hcd, h2eq⟩ := card_eq_two.mp
        (by rw [card_erase_of_mem (mem_inter.mp hvI).2, hT₂.card_eq])
      have ha1 : a ∈ T₁.erase v := by simp [h1eq]
      have hb1 : b ∈ T₁.erase v := by simp [h1eq]
      have hc2 : c ∈ T₂.erase v := by simp [h2eq]
      have hd2 : d ∈ T₂.erase v := by simp [h2eq]
      have hdisj : ∀ x ∈ T₁.erase v, ∀ y ∈ T₂.erase v, x ≠ y := fun x hx y hy hxy ↦
        (mem_erase.mp hx).1 <| mem_singleton.mp <|
          hvEq ▸ mem_inter.mpr ⟨mem_of_mem_erase hx, hxy ▸ mem_of_mem_erase hy⟩
      exact not_free_pathGraph_five_of_five
        (hT₁.isClique (mem_of_mem_erase ha1) (mem_of_mem_erase hb1) hab)
        (hT₁.isClique (mem_of_mem_erase hb1) (mem_inter.mp hvI).1 (mem_erase.mp hb1).1)
        (hT₂.isClique (mem_inter.mp hvI).2 (mem_of_mem_erase hc2) (mem_erase.mp hc2).1.symm)
        (hT₂.isClique (mem_of_mem_erase hc2) (mem_of_mem_erase hd2) hcd)
        (by simp [hab, (mem_erase.mp ha1).1, (mem_erase.mp hb1).1, (mem_erase.mp hc2).1.symm,
          (mem_erase.mp hd2).1.symm, hcd,
          hdisj a ha1 c hc2, hdisj a ha1 d hd2, hdisj b hb1 c hc2, hdisj b hb1 d hd2]) hfree
    · have hdisj : Disjoint T₁ T₂ := Finset.disjoint_iff_inter_eq_empty.mpr
        (card_eq_zero.mp (by omega))
      have hexL : ∃ ℓ, ∃ u ∈ T₁, ∃ v ∈ T₂, ∃ p : G.Walk u v, p.IsPath ∧ p.length = ℓ := by
        obtain ⟨u, hu⟩ := card_pos.mp (by rw [hT₁.card_eq]; omega)
        obtain ⟨v, hv⟩ := card_pos.mp (by rw [hT₂.card_eq]; omega)
        obtain ⟨p⟩ := hconn u v
        exact ⟨p.toPath.val.length, u, hu, v, hv, p.toPath.val, p.toPath.property, rfl⟩
      set ℓ := Nat.find hexL
      obtain ⟨u, huT₁, v, hvT₂, p, hp, hplen⟩ := Nat.find_spec hexL
      have hnoT₁ : ∀ x ∈ p.support, x ∈ T₁ → x = u := fun x hxp hxT₁ ↦ by_contra fun hxu ↦ by
        have hsum : (p.takeUntil x hxp).length + (p.dropUntil x hxp).length = p.length := by
          rw [← Walk.length_append, Walk.take_spec]
        have hpos : 0 < (p.takeUntil x hxp).length := by_contra fun h0' ↦
          hxu ((p.takeUntil x hxp).eq_of_length_eq_zero (by omega)).symm
        exact Nat.find_min hexL (by omega : (p.dropUntil x hxp).length < ℓ)
          ⟨x, hxT₁, v, hvT₂, p.dropUntil x hxp, hp.dropUntil hxp, rfl⟩
      have hnoT₂ : ∀ y ∈ p.support, y ∈ T₂ → y = v := fun y hyp hyT₂ ↦ by_contra fun hyv ↦ by
        have hsum : (p.takeUntil y hyp).length + (p.dropUntil y hyp).length = p.length := by
          rw [← Walk.length_append, Walk.take_spec]
        have hpos : 0 < (p.dropUntil y hyp).length := by_contra fun h0' ↦
          hyv ((p.dropUntil y hyp).eq_of_length_eq_zero (by omega))
        exact Nat.find_min hexL (by omega : (p.takeUntil y hyp).length < ℓ)
          ⟨u, huT₁, y, hyT₂, p.takeUntil y hyp, hp.takeUntil hyp, rfl⟩
      obtain ⟨a, b, hab, h1eq⟩ := card_eq_two.mp (by rw [card_erase_of_mem huT₁, hT₁.card_eq])
      obtain ⟨c, _, _, h2eq⟩ := card_eq_two.mp (by rw [card_erase_of_mem hvT₂, hT₂.card_eq])
      have ha1 : a ∈ T₁.erase u := by simp [h1eq]
      have hb1 : b ∈ T₁.erase u := by simp [h1eq]
      have hc2 : c ∈ T₂.erase v := by simp [h2eq]
      have ha_not : a ∉ p.support := fun h ↦ (mem_erase.mp ha1).1 (hnoT₁ a h (mem_of_mem_erase ha1))
      have hb_not : b ∉ p.support := fun h ↦ (mem_erase.mp hb1).1 (hnoT₁ b h (mem_of_mem_erase hb1))
      have hc_not : c ∉ p.support := fun h ↦ (mem_erase.mp hc2).1 (hnoT₂ c h (mem_of_mem_erase hc2))
      have hac : a ≠ c := fun h ↦ Finset.disjoint_left.mp hdisj (mem_of_mem_erase ha1)
        (h ▸ mem_of_mem_erase hc2)
      have hbc : b ≠ c := fun h ↦ Finset.disjoint_left.mp hdisj (mem_of_mem_erase hb1)
        (h ▸ mem_of_mem_erase hc2)
      have hp_pos : 1 ≤ p.length := by_contra fun h0' ↦
        Finset.disjoint_left.mp hdisj huT₁ ((p.eq_of_length_eq_zero (by omega)) ▸ hvT₂)
      let q : G.Walk a c :=
        .cons (hT₁.isClique (mem_of_mem_erase ha1) (mem_of_mem_erase hb1) hab)
          (.cons (hT₁.isClique (mem_of_mem_erase hb1) huT₁ (mem_erase.mp hb1).1)
            (p.concat (hT₂.isClique hvT₂ (mem_of_mem_erase hc2) (mem_erase.mp hc2).1.symm)))
      have hqpath : q.IsPath := ((hp.concat hc_not _).cons
        (by simp [Walk.support_concat, hb_not, hbc])).cons
        (by simp [Walk.support_cons, Walk.support_concat, ha_not, hab, hac])
      obtain ⟨x₀, y₀, r, hr, hrlen⟩ := exists_isPath_of_length_le hqpath (k := 4)
        (by simp [q]; omega)
      exact hfree (by have h := hr.isContained_pathGraph; rwa [hrlen] at h)

/-- Every connected finite `P₅`-free graph on `m ≥ 5` vertices has at most `m` edges. -/
theorem card_edgeFinset_le_card_of_connected_of_free_pathGraph_five [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) (hm : 5 ≤ Fintype.card V)
    (hfree : (pathGraph 5).Free G) : G.edgeFinset.card ≤ Fintype.card V := by
  classical
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  by_cases hacyc : G.IsAcyclic
  · have h := hacyc.ncard_edgeSet_add_one_le_card
    rw [← coe_edgeFinset, Set.ncard_coe_finset, Nat.card_eq_fintype_card] at h; omega
  · obtain ⟨v₀, c, hc⟩ := not_isAcyclic_iff_exists_isCycle.mp hacyc
    have hlen3 := cycle_length_eq_three_of_connected_of_free_pathGraph_five hconn hm hfree hc
    cases c with | nil => simp at hlen3 | @cons _ v₁ _ h01 r1 =>
    cases r1 with | nil => simp at hlen3 | @cons _ v₂ _ h12 r2 =>
    cases r2 with | nil => simp at hlen3 | @cons _ v₃ _ h20 r3 =>
    cases r3 with | cons _ _ => simp at hlen3 | nil =>
    have hT : G.IsNClique 3 {v₀, v₁, v₂} := is3Clique_triple_iff.mpr ⟨h01, h20.symm, h12⟩
    have hG'acyc : (G.deleteEdges {s(v₀, v₁)}).IsAcyclic := fun w c' hc' ↦ by
      have hle : G.deleteEdges {s(v₀, v₁)} ≤ G := deleteEdges_le _
      have hlen' : c'.length = 3 := by
        simpa using cycle_length_eq_three_of_connected_of_free_pathGraph_five hconn hm hfree
          (hc'.mapLe hle)
      cases c' with | nil => simp at hlen' | @cons _ w₁ _ ha01 r1' =>
      cases r1' with | nil => simp at hlen' | @cons _ w₂ _ ha12 r2' =>
      cases r2' with | nil => simp at hlen' | @cons _ w₃ _ ha20 r3' =>
      cases r3' with | cons _ _ => simp at hlen' | nil =>
      have hT'G' : (G.deleteEdges {s(v₀, v₁)}).IsNClique 3 {w, w₁, w₂} :=
        is3Clique_triple_iff.mpr ⟨ha01, ha20.symm, ha12⟩
      have heq := is3Clique_eq_of_connected_of_free_pathGraph_five hconn hm hfree
        (is3Clique_triple_iff.mpr ⟨hle ha01, hle ha20.symm, hle ha12⟩) hT
      exact ((deleteEdges_adj (G := G) (s := {s(v₀, v₁)})).mp
        (hT'G'.isClique (heq ▸ by simp) (heq ▸ by simp) h01.ne)).2 rfl
    have h1 := hG'acyc.ncard_edgeSet_add_one_le_card
    rw [← coe_edgeFinset, Set.ncard_coe_finset, Nat.card_eq_fintype_card] at h1
    have hsub : G.edgeFinset ⊆ insert s(v₀, v₁) (G.deleteEdges {s(v₀, v₁)}).edgeFinset :=
      fun e he ↦ by
        by_cases heq : e = s(v₀, v₁)
        · exact heq ▸ mem_insert_self _ _
        · refine mem_insert_of_mem ((G.deleteEdges {s(v₀, v₁)}).mem_edgeFinset.mpr ?_)
          rw [edgeSet_deleteEdges]; exact ⟨G.mem_edgeFinset.mp he, heq⟩
    have := (card_le_card hsub).trans (card_insert_le _ _); omega

private def p5Bound (n : ℕ) : ℕ := 6 * (n / 4) + (n % 4).choose 2

private lemma p5Bound_add_le (a b : ℕ) : p5Bound a + p5Bound b ≤ p5Bound (a + b) := by
  unfold p5Bound
  have ha4 := Nat.mod_lt a (by omega : 0 < 4); have hb4 := Nat.mod_lt b (by omega : 0 < 4)
  rw [Nat.add_mod a b 4, show (a + b) / 4 = a / 4 + b / 4 + (a % 4 + b % 4) / 4 by omega]
  interval_cases ha' : a % 4 <;> interval_cases hb' : b % 4 <;> norm_num [Nat.choose] <;> omega

private lemma p5Bound_add_lt_of_mod_ne_zero {a b : ℕ} (ha : a % 4 ≠ 0) (hb : b % 4 ≠ 0) :
    p5Bound a + p5Bound b < p5Bound (a + b) := by
  unfold p5Bound
  have ha4 := Nat.mod_lt a (by omega : 0 < 4); have hb4 := Nat.mod_lt b (by omega : 0 < 4)
  rw [Nat.add_mod a b 4, show (a + b) / 4 = a / 4 + b / 4 + (a % 4 + b % 4) / 4 by omega]
  interval_cases ha' : a % 4 <;> interval_cases hb' : b % 4 <;> norm_num [Nat.choose] <;> omega

private lemma lt_p5Bound_of_five_le {m : ℕ} (hm : 5 ≤ m) : m < p5Bound m := by
  unfold p5Bound; have h4 := Nat.mod_lt m (by omega : 0 < 4)
  interval_cases hm' : m % 4 <;> simp only [Nat.choose] <;> omega

private lemma choose_two_eq_p5Bound_of_le_four {m : ℕ} (hm : m ≤ 4) : m.choose 2 = p5Bound m := by
  unfold p5Bound; interval_cases m <;> decide

private lemma sum_p5Bound_le {ι : Type*} (s : Finset ι) (g : ι → ℕ) :
    ∑ i ∈ s, p5Bound (g i) ≤ p5Bound (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [p5Bound]
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]; exact (Nat.add_le_add_left ih _).trans (p5Bound_add_le _ _)

private lemma card_filter_mod_ne_zero_le_one_of_sum_p5Bound_eq {ι : Type*}
    (s : Finset ι) (g : ι → ℕ) (heq : ∑ i ∈ s, p5Bound (g i) = p5Bound (∑ i ∈ s, g i)) :
    (s.filter fun i ↦ g i % 4 ≠ 0).card ≤ 1 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha] at heq
    have h1 := sum_p5Bound_le s g; have h2 := p5Bound_add_le (g a) (∑ i ∈ s, g i)
    have hih := ih (by omega)
    by_cases hga : g a % 4 = 0
    · rw [filter_insert, ite_eq_right_iff.mpr fun h ↦ absurd hga h]; exact hih
    · have hsum_mod : (∑ i ∈ s, g i) % 4 = 0 := by_contra fun hne ↦ by
        have := p5Bound_add_lt_of_mod_ne_zero hga hne; omega
      have hall_zero : (s.filter fun i ↦ g i % 4 ≠ 0) = ∅ := by_contra fun hne ↦ by
        obtain ⟨b, hb⟩ := ne_empty_iff_nonempty.mp hne
        have hsing : s.filter (fun i ↦ g i % 4 ≠ 0) = {b} :=
          (eq_of_subset_of_card_le (singleton_subset_iff.mpr hb) (by simpa using hih)).symm
        have hdiv : 4 ∣ ∑ i ∈ s.erase b, g i := dvd_sum fun i hi ↦
          Nat.dvd_of_mod_eq_zero <| by_contra fun himod ↦
            (mem_erase.mp hi).1 (mem_singleton.mp
              (hsing ▸ mem_filter.mpr ⟨mem_of_mem_erase hi, himod⟩))
        have := add_sum_erase s g (mem_filter.mp hb).1
        have := (mem_filter.mp hb).2; obtain ⟨t, ht⟩ := hdiv; omega
      rw [filter_insert, ite_eq_left_iff.mpr fun h ↦ absurd hga h, hall_zero]; simp

private lemma card_edgeFinset_sigmaGraph {ι : Type*} [Fintype ι] {W : ι → Type*}
    [∀ i, Fintype (W i)] (G : ∀ i, SimpleGraph (W i)) [∀ i, DecidableRel (G i).Adj]
    [DecidableRel (sigmaGraph G).Adj] :
    (sigmaGraph G).edgeFinset.card = ∑ i : ι, (G i).edgeFinset.card := by
  classical
  refine Fintype.induction_empty_option
    (P := fun (α : Type _) [Fintype α] ↦
      ∀ (U : α → Type _) [∀ i, Fintype (U i)] (H : ∀ i, SimpleGraph (U i))
        [∀ i, DecidableRel (H i).Adj] [DecidableRel (sigmaGraph H).Adj],
        (sigmaGraph H).edgeFinset.card = ∑ i : α, (H i).edgeFinset.card)
    ?_ ?_ ?_ ι W G
  · intro β γ _ e ih U _ H _ _
    let _ : Fintype β := Fintype.ofEquiv γ e.symm
    rw [← (sigmaGraphCongrIso e fun i ↦ (Iso.refl : H (e i) ≃g H (e i))).card_edgeFinset_eq,
      ih (fun i ↦ U (e i)) (fun i ↦ H (e i))]
    exact Fintype.sum_equiv e _ _ fun _ ↦ rfl
  · intro U _ H _ _
    simp only [univ_eq_empty, sum_empty, card_eq_zero, eq_empty_iff_forall_notMem]
    intro e _; induction e using Sym2.ind with | _ a _ => exact IsEmpty.elim inferInstance a.1
  · intro β _ ih U _ H _ _
    rw [(sigmaGraphOptionIso H).card_edgeFinset_eq, card_edgeFinset_sum,
      ih (fun i ↦ U (some i)) (fun i ↦ H (some i)), Fintype.sum_option]

private lemma comp_card_edgeFinset_le_p5Bound {G : SimpleGraph V}
    (hG : (pathGraph 5).Free G) (c : G.ConnectedComponent) [Fintype c]
    [DecidableRel c.toSimpleGraph.Adj] :
    c.toSimpleGraph.edgeFinset.card ≤ p5Bound (Fintype.card c) := by
  classical
  have hfree_c : (pathGraph 5).Free c.toSimpleGraph := fun ⟨f⟩ ↦
    hG ⟨(Embedding.induce c.supp).toCopy.comp f⟩
  by_cases hm : 5 ≤ Fintype.card c
  · exact (card_edgeFinset_le_card_of_connected_of_free_pathGraph_five
      c.connected_toSimpleGraph hm hfree_c).trans (lt_p5Bound_of_five_le hm).le
  · rw [← choose_two_eq_p5Bound_of_le_four (by omega), ← card_edgeFinset_top_eq_card_choose_two]
    exact card_le_card (edgeFinset_mono le_top)

/-- **Faudree–Schelp / Kopylov upper bound**: every finite `P₅`-free graph on `n` vertices has at
most `6 * (n / 4) + (n % 4).choose 2` edges. -/
theorem card_edgeFinset_le_of_free_pathGraph_five [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : (pathGraph 5).Free G) :
    G.edgeFinset.card ≤ 6 * (Fintype.card V / 4) + (Fintype.card V % 4).choose 2 := by
  classical
  have hcomp_sum : G.edgeFinset.card =
      ∑ c : G.ConnectedComponent, c.toSimpleGraph.edgeFinset.card := by
    rw [G.connectedComponentSigmaIso.card_edgeFinset_eq, card_edgeFinset_sigmaGraph]
  have hcomp_card : ∑ c : G.ConnectedComponent, Fintype.card c = Fintype.card V := by
    rw [← Fintype.card_sigma]
    exact Fintype.card_congr G.verticesEquivSigmaConnectedComponent.symm
  change G.edgeFinset.card ≤ p5Bound (Fintype.card V)
  calc G.edgeFinset.card
      = ∑ c : G.ConnectedComponent, c.toSimpleGraph.edgeFinset.card := hcomp_sum
    _ ≤ ∑ c : G.ConnectedComponent, p5Bound (Fintype.card c) :=
        sum_le_sum fun c _ ↦ comp_card_edgeFinset_le_p5Bound hG c
    _ ≤ p5Bound (∑ c : G.ConnectedComponent, Fintype.card c) := sum_p5Bound_le _ _
    _ = p5Bound (Fintype.card V) := by rw [hcomp_card]

/-- **Faudree–Schelp / Kopylov extremal characterization**: a finite `P₅`-free graph on `n`
vertices attains `6 * (n / 4) + (n % 4).choose 2` edges if and only if it is isomorphic to
`p5ExtremalGraph n`. -/
theorem card_edgeFinset_eq_iff_nonempty_iso_p5ExtremalGraph [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : (pathGraph 5).Free G) :
    G.edgeFinset.card = 6 * (Fintype.card V / 4) + (Fintype.card V % 4).choose 2 ↔
      Nonempty (G ≃g p5ExtremalGraph (Fintype.card V)) := by
  classical
  refine ⟨fun hedge ↦ ?_, fun ⟨e⟩ ↦ by rw [e.card_edgeFinset_eq, card_edgeFinset_p5ExtremalGraph]⟩
  have hcomp_sum : G.edgeFinset.card =
      ∑ c : G.ConnectedComponent, c.toSimpleGraph.edgeFinset.card := by
    rw [G.connectedComponentSigmaIso.card_edgeFinset_eq, card_edgeFinset_sigmaGraph]
  have hcomp_card : ∑ c : G.ConnectedComponent, Fintype.card c = Fintype.card V := by
    rw [← Fintype.card_sigma]
    exact Fintype.card_congr G.verticesEquivSigmaConnectedComponent.symm
  have h1 : ∑ c : G.ConnectedComponent, c.toSimpleGraph.edgeFinset.card ≤
      ∑ c : G.ConnectedComponent, p5Bound (Fintype.card c) :=
    sum_le_sum fun c _ ↦ comp_card_edgeFinset_le_p5Bound hG c
  have h2 := sum_p5Bound_le (Finset.univ : Finset G.ConnectedComponent) (fun c ↦ Fintype.card c)
  have hedge' : G.edgeFinset.card = p5Bound (Fintype.card V) := hedge
  have hsum_eq1 : ∑ c : G.ConnectedComponent, c.toSimpleGraph.edgeFinset.card =
      ∑ c : G.ConnectedComponent, p5Bound (Fintype.card c) := by rw [hcomp_card] at h2; omega
  have hsum_eq2 : ∑ c : G.ConnectedComponent, p5Bound (Fintype.card c) =
      p5Bound (∑ c : G.ConnectedComponent, Fintype.card c) := by rw [hcomp_card] at h2 ⊢; omega
  have hcomp_eq : ∀ c : G.ConnectedComponent,
      c.toSimpleGraph.edgeFinset.card = p5Bound (Fintype.card c) := fun c ↦ by_contra fun hne ↦ by
    have := sum_lt_sum (fun c' _ ↦ comp_card_edgeFinset_le_p5Bound hG c')
      ⟨c, mem_univ c, lt_of_le_of_ne (comp_card_edgeFinset_le_p5Bound hG c) hne⟩
    omega
  have hle4 : ∀ c : G.ConnectedComponent, Fintype.card c ≤ 4 := fun c ↦ by_contra fun h5 ↦ by
    have hfree_c : (pathGraph 5).Free c.toSimpleGraph := fun ⟨f⟩ ↦
      hG ⟨(Embedding.induce c.supp).toCopy.comp f⟩
    have := card_edgeFinset_le_card_of_connected_of_free_pathGraph_five
      c.connected_toSimpleGraph (by omega) hfree_c
    have := lt_p5Bound_of_five_le (by omega : 5 ≤ Fintype.card c)
    have := hcomp_eq c; omega
  have htop : ∀ c : G.ConnectedComponent, c.toSimpleGraph = ⊤ := fun c ↦ by
    have heq : c.toSimpleGraph.edgeFinset.card = (⊤ : SimpleGraph c).edgeFinset.card := by
      rw [hcomp_eq c, ← choose_two_eq_p5Bound_of_le_four (hle4 c),
        card_edgeFinset_top_eq_card_choose_two]
    exact edgeFinset_inj.mp (eq_of_subset_of_card_le (edgeFinset_mono le_top) heq.ge)
  have hadj_iff : ∀ u v : V,
      G.Adj u v ↔ u ≠ v ∧ G.connectedComponentMk u = G.connectedComponentMk v := fun u v ↦ by
    refine ⟨fun huv ↦ ⟨huv.ne, ConnectedComponent.connectedComponentMk_eq_of_adj huv⟩, ?_⟩
    rintro ⟨hne, heq⟩
    have hvmem : v ∈ G.connectedComponentMk u := heq.symm
    have hadj : (G.connectedComponentMk u).toSimpleGraph.Adj ⟨u, rfl⟩ ⟨v, hvmem⟩ := by
      rw [htop (G.connectedComponentMk u)]; exact fun h ↦ hne (congrArg Subtype.val h)
    exact ((G.connectedComponentMk u).toSimpleGraph_adj rfl hvmem).mp hadj
  have hpos : ∀ c : G.ConnectedComponent, 1 ≤ Fintype.card c := fun c ↦
    @Fintype.card_pos _ _ ⟨⟨c.nonempty_supp.some, c.nonempty_supp.some_mem⟩⟩
  let remSet : Finset G.ConnectedComponent :=
    Finset.univ.filter fun c : G.ConnectedComponent ↦ Fintype.card c % 4 ≠ 0
  let fourSet : Finset G.ConnectedComponent :=
    Finset.univ.filter fun c : G.ConnectedComponent ↦ Fintype.card c = 4
  have hrem_le : remSet.card ≤ 1 :=
    card_filter_mod_ne_zero_le_one_of_sum_p5Bound_eq Finset.univ _ hsum_eq2
  have hdisj_rf : Disjoint fourSet remSet := Finset.disjoint_left.mpr fun c hf hr ↦
    (mem_filter.mp hr).2 (by rw [(mem_filter.mp hf).2])
  have hunion_rf : fourSet ∪ remSet = Finset.univ := by
    ext c; simp only [fourSet, remSet, mem_union, mem_filter, mem_univ, true_and, iff_true]
    have := hpos c; have := hle4 c; omega
  have hsplit_card : 4 * fourSet.card + ∑ c ∈ remSet, Fintype.card c = Fintype.card V := by
    rw [← hcomp_card, ← hunion_rf, sum_union hdisj_rf]
    have h4sum : ∑ c ∈ fourSet, Fintype.card c = 4 * fourSet.card := by
      calc ∑ c ∈ fourSet, Fintype.card c = ∑ _c ∈ fourSet, 4 :=
            sum_congr rfl fun c hc ↦ (mem_filter.mp hc).2
        _ = 4 * fourSet.card := by simp [mul_comm]
    rw [h4sum]
  have hrem_eq : ∀ c ∈ remSet, Fintype.card c = Fintype.card V % 4 := fun c hc ↦ by
    have hsing : remSet = {c} :=
      (eq_of_subset_of_card_le (singleton_subset_iff.mpr hc) (by simpa using hrem_le)).symm
    rw [hsing, sum_singleton] at hsplit_card
    have := hle4 c; have := (mem_filter.mp hc).2; omega
  have hfour_card : fourSet.card = Fintype.card V / 4 := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hrem_le with h0 | h1
    · rw [card_eq_zero.mp h0, sum_empty, add_zero] at hsplit_card; omega
    · obtain ⟨c₀, hc₀⟩ := card_eq_one.mp h1
      have := hrem_eq c₀ (hc₀ ▸ mem_singleton_self c₀)
      rw [hc₀, sum_singleton] at hsplit_card; omega
  let eFour : {c : G.ConnectedComponent // c ∈ fourSet} ≃ Fin (Fintype.card V / 4) :=
    Fintype.equivFinOfCardEq (by simp [hfour_card])
  let eComp : ∀ c : G.ConnectedComponent, c ≃ Fin (Fintype.card c) := fun c ↦ Fintype.equivFin c
  let idxOf : G.ConnectedComponent → ℕ := fun c ↦
    if h : c ∈ fourSet then (eFour ⟨c, h⟩).val else Fintype.card V / 4
  have hidx_inj : Function.Injective idxOf := fun c₁ c₂ hEq ↦ by
    dsimp only [idxOf] at hEq
    by_cases hc1 : c₁ ∈ fourSet <;> by_cases hc2 : c₂ ∈ fourSet
    · simp only [hc1, hc2, ↓reduceDIte] at hEq
      exact congrArg Subtype.val (eFour.injective (Fin.ext hEq))
    · simp only [hc1, hc2, ↓reduceDIte] at hEq; have := (eFour ⟨c₁, hc1⟩).isLt; omega
    · simp only [hc1, hc2, ↓reduceDIte] at hEq; have := (eFour ⟨c₂, hc2⟩).isLt; omega
    · have hm1 : c₁ ∈ remSet :=
        (mem_union.mp (hunion_rf.symm ▸ mem_univ c₁)).resolve_left hc1
      have hm2 : c₂ ∈ remSet :=
        (mem_union.mp (hunion_rf.symm ▸ mem_univ c₂)).resolve_left hc2
      have hsing : remSet = {c₁} :=
        (eq_of_subset_of_card_le (singleton_subset_iff.mpr hm1) (by simpa using hrem_le)).symm
      exact (mem_singleton.mp (hsing ▸ hm2)).symm
  let f : V → Fin (Fintype.card V) := fun u ↦
    let c := G.connectedComponentMk u
    ⟨4 * idxOf c + (eComp c ⟨u, rfl⟩).val, by
      dsimp only [idxOf]
      split_ifs with hc
      · have h4 := (mem_filter.mp hc).2
        have hlt := (eFour ⟨c, hc⟩).isLt; have hlu := (eComp c ⟨u, rfl⟩).isLt; omega
      · have hcr : c ∈ remSet := (mem_union.mp (hunion_rf.symm ▸ mem_univ c)).resolve_left hc
        have hr := hrem_eq c hcr; have hlu := (eComp c ⟨u, rfl⟩).isLt; omega⟩
  have hf_div : ∀ u : V, (f u).val / 4 = idxOf (G.connectedComponentMk u) := fun u ↦ by
    have hlt : (eComp (G.connectedComponentMk u) ⟨u, rfl⟩).val < 4 :=
      lt_of_lt_of_le (eComp _ _).isLt (hle4 _)
    dsimp only [f]; omega
  have hf_inj : Function.Injective f := fun u v huv ↦ by
    have hc : G.connectedComponentMk u = G.connectedComponentMk v :=
      hidx_inj ((hf_div u).symm.trans ((congrArg (fun x : Fin _ ↦ x.val / 4) huv).trans (hf_div v)))
    have haux : ∀ (c : G.ConnectedComponent) (hu : u ∈ c) (hv : v ∈ c),
        4 * idxOf c + (eComp c ⟨u, hu⟩).val = 4 * idxOf c + (eComp c ⟨v, hv⟩).val → u = v := by
      intro c hu hv hsum
      have hfin : eComp c ⟨u, hu⟩ = eComp c ⟨v, hv⟩ := Fin.ext (by omega)
      exact congrArg Subtype.val ((eComp c).injective hfin)
    have hval : 4 * idxOf (G.connectedComponentMk u) +
        (eComp (G.connectedComponentMk u) ⟨u, rfl⟩).val =
        4 * idxOf (G.connectedComponentMk v) + (eComp (G.connectedComponentMk v) ⟨v, rfl⟩).val :=
      congrArg Fin.val huv
    have hvmem : v ∈ G.connectedComponentMk u := hc.symm
    have hsame : (eComp (G.connectedComponentMk v) ⟨v, rfl⟩).val =
        (eComp (G.connectedComponentMk u) ⟨v, hvmem⟩).val := by
      revert hvmem; rw [hc]; intro _; rfl
    rw [hsame, ← hc] at hval
    exact haux (G.connectedComponentMk u) rfl hvmem hval
  let e : V ≃ Fin (Fintype.card V) :=
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, by simp⟩)
  refine ⟨{ toEquiv := e, map_rel_iff' := fun {u v} ↦ ?_ }⟩
  change (p5ExtremalGraph (Fintype.card V)).Adj (f u) (f v) ↔ G.Adj u v
  rw [p5ExtremalGraph_adj, hadj_iff, hf_div u, hf_div v, hf_inj.ne_iff, hidx_inj.eq_iff]

/-- **Faudree–Schelp / Kopylov exact Turán number for `P₅`**:
`extremalNumber n (pathGraph 5) = 6 * (n / 4) + (n % 4).choose 2`. -/
theorem extremalNumber_pathGraph_five (n : ℕ) :
    extremalNumber n (pathGraph 5) = 6 * (n / 4) + (n % 4).choose 2 := by
  refine le_antisymm ?_ ?_
  · rw [← Fintype.card_fin n, extremalNumber_le_iff]
    intro G _ hG
    simpa [Fintype.card_fin] using card_edgeFinset_le_of_free_pathGraph_five hG
  · rw [← card_edgeFinset_p5ExtremalGraph n]
    simpa [Fintype.card_fin] using
      card_edgeFinset_le_extremalNumber (free_pathGraph_five_p5ExtremalGraph n)

end PathFiveTuran

/-! ### 4. Harary Graphs and Yuan's Star-Path Construction -/

section HararyAndYuanStarPath

/-- The Harary graph `H_{d, m}` on `Fin m`: connects vertices at circular distance
`1 ≤ min ((u + m - v) % m) ((v + m - u) % m) ≤ d / 2`, and when `d` is odd additionally matches
`{j, j + m / 2}` for `j < m / 2`. For `d + 1 ≤ m`, it is nearly `d`-regular (and `d`-regular
whenever `Even (d * m)`). -/
def hararyGraph (d m : ℕ) : SimpleGraph (Fin m) where
  Adj u v :=
    (1 ≤ min ((u.val + m - v.val) % m) ((v.val + m - u.val) % m) ∧
      min ((u.val + m - v.val) % m) ((v.val + m - u.val) % m) ≤ d / 2) ∨
      (d % 2 = 1 ∧ ((u.val < m / 2 ∧ v.val = u.val + m / 2) ∨ (v.val < m / 2 ∧
          u.val = v.val + m / 2)))
  symm.symm u v h := by
    rcases h with ⟨h1, h2⟩ | ⟨hd, hmatch⟩
    · exact Or.inl ⟨by rwa [min_comm], by rwa [min_comm]⟩
    · exact Or.inr ⟨hd, hmatch.symm⟩
  loopless.irrefl u h := by
    rcases h with ⟨h1, _⟩ | ⟨_, ⟨_, _⟩ | ⟨_, _⟩⟩
    · simp at h1
    · omega
    · omega

/-- Definitional unfolding of adjacency in `SimpleGraph.hararyGraph`. -/
theorem hararyGraph_def (d m : ℕ) :
    (hararyGraph d m).Adj = fun u v ↦
      (1 ≤ min ((u.val + m - v.val) % m) ((v.val + m - u.val) % m) ∧
        min ((u.val + m - v.val) % m) ((v.val + m - u.val) % m) ≤ d / 2) ∨
        (d % 2 = 1 ∧ ((u.val < m / 2 ∧ v.val = u.val + m / 2) ∨ (v.val < m / 2 ∧
            u.val = v.val + m / 2))) :=
  rfl

@[simp, grind =]
theorem hararyGraph_adj {d m : ℕ} {u v : Fin m} :
    (hararyGraph d m).Adj u v ↔
      (1 ≤ min ((u.val + m - v.val) % m) ((v.val + m - u.val) % m) ∧
        min ((u.val + m - v.val) % m) ((v.val + m - u.val) % m) ≤ d / 2) ∨
      (d % 2 = 1 ∧ ((u.val < m / 2 ∧ v.val = u.val + m / 2) ∨ (v.val < m / 2 ∧
          u.val = v.val + m / 2))) :=
  Iff.rfl

/-- Decidability of adjacency in `SimpleGraph.hararyGraph`. -/
instance instDecidableRelHararyGraphAdj (d m : ℕ) :
    DecidableRel (hararyGraph d m).Adj :=
  fun u v ↦ inferInstanceAs (Decidable
    ((1 ≤ min ((u.val + m - v.val) % m) ((v.val + m - u.val) % m) ∧
      min ((u.val + m - v.val) % m) ((v.val + m - u.val) % m) ≤ d / 2) ∨
      (d % 2 = 1 ∧ ((u.val < m / 2 ∧ v.val = u.val + m / 2) ∨ (v.val < m / 2 ∧
          u.val = v.val + m / 2)))))

private lemma add_mod_sub_mod_eq {m u d : ℕ} (hu : u < m) (hd : d < m) :
    ((u + d) % m + m - u) % m = d := by
  have hm : (u + d) % m = if u + d < m then u + d else u + d - m := by
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · conv_lhs => rw [show u + d = m + (u + d - m) by omega]
      rw [Nat.add_mod_left]; exact Nat.mod_eq_of_lt (by omega)
  rw [hm]; split_ifs with hlt
  · rw [show u + d + m - u = m + d by omega, Nat.add_mod_left]; exact Nat.mod_eq_of_lt hd
  · rw [show u + d - m + m - u = d by omega]; exact Nat.mod_eq_of_lt hd

private lemma sub_add_mod_eq {m u d : ℕ} (hu : u < m) (hd1 : 1 ≤ d) (hd : d < m) :
    (u + m - (u + d) % m) % m = m - d := by
  have hm : (u + d) % m = if u + d < m then u + d else u + d - m := by
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · conv_lhs => rw [show u + d = m + (u + d - m) by omega]
      rw [Nat.add_mod_left]; exact Nat.mod_eq_of_lt (by omega)
  rw [hm]; split_ifs with hlt
  · rw [show u + m - (u + d) = m - d by omega]; exact Nat.mod_eq_of_lt (by omega)
  · rw [show u + m - (u + d - m) = m + (m - d) by omega, Nat.add_mod_left]
    exact Nat.mod_eq_of_lt (by omega)

private lemma add_sub_mod_eq {m a b : ℕ} (ha : a < m) (hb : b < m) :
    (a + (b + m - a) % m) % m = b := by
  rw [Nat.add_mod_mod, show a + (b + m - a) = m + b by omega, Nat.add_mod_left, Nat.mod_eq_of_lt hb]

private lemma card_circDist_filter {m r : ℕ} (hr : 2 * r < m) (u : Fin m) :
    (Finset.univ.filter fun v : Fin m ↦
      1 ≤ min ((u.val + m - v.val) % m) ((v.val + m - u.val) % m) ∧
        min ((u.val + m - v.val) % m) ((v.val + m - u.val) % m) ≤ r).card = 2 * r := by
  have hm : 0 < m := by omega
  have hu := u.isLt
  let fwd : Fin r ↪ Fin m :=
    ⟨fun t ↦ ⟨(u.val + (t.val + 1)) % m, Nat.mod_lt _ hm⟩, fun t₁ t₂ h ↦ by
      have h1 := add_mod_sub_mod_eq hu (d := t₁.val + 1) (by omega)
      have h2 := add_mod_sub_mod_eq hu (d := t₂.val + 1) (by omega)
      have hv : (u.val + (t₁.val + 1)) % m = (u.val + (t₂.val + 1)) % m := congrArg Fin.val h
      rw [hv] at h1; exact Fin.ext (by omega)⟩
  let bwd : Fin r ↪ Fin m :=
    ⟨fun t ↦ ⟨(u.val + (m - (t.val + 1))) % m, Nat.mod_lt _ hm⟩, fun t₁ t₂ h ↦ by
      have h1 := add_mod_sub_mod_eq hu (d := m - (t₁.val + 1)) (by omega)
      have h2 := add_mod_sub_mod_eq hu (d := m - (t₂.val + 1)) (by omega)
      have hv : (u.val + (m - (t₁.val + 1))) % m = (u.val + (m - (t₂.val + 1))) % m :=
          congrArg Fin.val h
      rw [hv] at h1; have := t₁.isLt; have := t₂.isLt; exact Fin.ext (by omega)⟩
  have hdisj : Disjoint (Finset.univ.map fwd) (Finset.univ.map bwd) :=
    Finset.disjoint_left.mpr fun v hvF hvB ↦ by
      obtain ⟨t₁, _, rfl⟩ := mem_map.mp hvF; obtain ⟨t₂, _, hEq⟩ := mem_map.mp hvB
      have h1 := add_mod_sub_mod_eq hu (d := t₁.val + 1) (by omega)
      have h2 := add_mod_sub_mod_eq hu (d := m - (t₂.val + 1)) (by omega)
      have hv : (u.val + (m - (t₂.val + 1))) % m = (u.val + (t₁.val + 1)) % m :=
          congrArg Fin.val hEq
      rw [hv] at h2; have := t₁.isLt; have := t₂.isLt; omega
  have heq : (Finset.univ.filter fun v : Fin m ↦
      1 ≤ min ((u.val + m - v.val) % m) ((v.val + m - u.val) % m) ∧
        min ((u.val + m - v.val) % m) ((v.val + m - u.val) % m) ≤ r) =
      Finset.univ.map fwd ∪ Finset.univ.map bwd := by
    ext v; have hv := v.isLt
    simp only [mem_filter, mem_univ, true_and, mem_union, mem_map]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases hle : (v.val + m - u.val) % m ≤ (u.val + m - v.val) % m
      · have hdr : 1 ≤ (v.val + m - u.val) % m ∧ (v.val + m - u.val) % m ≤ r := ⟨by omega, by omega⟩
        refine Or.inl ⟨⟨(v.val + m - u.val) % m - 1, by omega⟩, Fin.ext ?_⟩
        change (u.val + ((v.val + m - u.val) % m - 1 + 1)) % m = v.val
        rw [show (v.val + m - u.val) % m - 1 + 1 = (v.val + m - u.val) % m by omega]
        exact add_sub_mod_eq hu hv
      · have hdr : 1 ≤ (u.val + m - v.val) % m ∧ (u.val + m - v.val) % m ≤ r := ⟨by omega, by omega⟩
        refine Or.inr ⟨⟨(u.val + m - v.val) % m - 1, by omega⟩, Fin.ext ?_⟩
        change (u.val + (m - ((u.val + m - v.val) % m - 1 + 1))) % m = v.val
        have hd_eq : (v.val + m - u.val) % m = m - (u.val + m - v.val) % m := by
          have hs := sub_add_mod_eq hv hdr.1 (show (u.val + m - v.val) % m < m by omega)
          rwa [add_sub_mod_eq hv hu] at hs
        rw [show m - ((u.val + m - v.val) % m - 1 + 1) = (v.val + m - u.val) % m by omega]
        exact add_sub_mod_eq hu hv
    · rintro (⟨t, rfl⟩ | ⟨t, rfl⟩)
      · have hvf : (fwd t).val = (u.val + (t.val + 1)) % m := rfl
        rw [hvf, add_mod_sub_mod_eq hu (by omega), sub_add_mod_eq hu (by omega) (by omega)]
        have := t.isLt; omega
      · have hvb : (bwd t).val = (u.val + (m - (t.val + 1))) % m := rfl
        rw [hvb, add_mod_sub_mod_eq hu (by omega), sub_add_mod_eq hu (by omega) (by omega)]
        have := t.isLt; omega
  rw [heq, card_union_of_disjoint hdisj, card_map, card_map, card_univ, Fintype.card_fin]; omega

private lemma degree_hararyGraph {d m : ℕ} (hd : d + 1 ≤ m) (u : Fin m) :
    (hararyGraph d m).degree u =
      2 * (d / 2) + if d % 2 = 1 ∧ u.val < 2 * (m / 2) then 1 else 0 := by
  let S₁ : Finset (Fin m) := Finset.univ.filter fun v ↦
    1 ≤ min ((u.val + m - v.val) % m) ((v.val + m - u.val) % m) ∧
      min ((u.val + m - v.val) % m) ((v.val + m - u.val) % m) ≤ d / 2
  let S₂ : Finset (Fin m) := Finset.univ.filter fun v ↦
    d % 2 = 1 ∧ ((u.val < m / 2 ∧ v.val = u.val + m / 2) ∨ (v.val < m / 2 ∧ u.val = v.val + m / 2))
  have hnb : (hararyGraph d m).neighborFinset u = S₁ ∪ S₂ := by
    ext v; simp only [mem_neighborFinset, hararyGraph_adj, mem_union, S₁, S₂, mem_filter,
      mem_univ, true_and]
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun v hv1 hv2 ↦ by
    have h1 := (mem_filter.mp hv1).2; have h2 := (mem_filter.mp hv2).2
    have hu := u.isLt; have hv := v.isLt
    rcases h2 with ⟨hodd, ⟨hlu, hvu⟩ | ⟨hlv, huv⟩⟩
    · rw [show (v.val + m - u.val) % m = m / 2 by
          rw [show v.val + m - u.val = m + m / 2 by omega, Nat.add_mod_left]
          exact Nat.mod_eq_of_lt (by omega),
        show (u.val + m - v.val) % m = m - m / 2 by
          rw [show u.val + m - v.val = m - m / 2 by omega]; exact Nat.mod_eq_of_lt (by omega)] at h1
      omega
    · rw [show (u.val + m - v.val) % m = m / 2 by
          rw [show u.val + m - v.val = m + m / 2 by omega, Nat.add_mod_left]
          exact Nat.mod_eq_of_lt (by omega),
        show (v.val + m - u.val) % m = m - m / 2 by
          rw [show v.val + m - u.val = m - m / 2 by omega]; exact Nat.mod_eq_of_lt (by omega)] at h1
      omega
  have hS₂ : S₂.card = if d % 2 = 1 ∧ u.val < 2 * (m / 2) then 1 else 0 := by
    split_ifs with hcond
    · by_cases hlow : u.val < m / 2
      · rw [show S₂ = {⟨u.val + m / 2, by omega⟩} by
          ext v; simp only [S₂, mem_filter, mem_univ, true_and, mem_singleton, Fin.ext_iff,
            hcond.1]; omega]; simp
      · rw [show S₂ = {⟨u.val - m / 2, by omega⟩} by
          ext v; simp only [S₂, mem_filter, mem_univ, true_and, mem_singleton, Fin.ext_iff,
            hcond.1]; omega]; simp
    · rw [show S₂ = ∅ by
        ext v; simp only [S₂, mem_filter, mem_univ, true_and, notMem_empty, iff_false]
        intro; omega]; simp
  rw [← card_neighborFinset_eq_degree, hnb, card_union_of_disjoint hdisj,
    card_circDist_filter (by omega) u, hS₂]

/-- For `d + 1 ≤ m`, the Harary graph `hararyGraph d m` is nearly `d`-regular. -/
theorem isNearlyRegular_hararyGraph {d m : ℕ} (hd : d + 1 ≤ m) :
    (hararyGraph d m).IsNearlyRegular d := by
  refine ⟨fun u ↦ by rw [degree_hararyGraph hd u]; split_ifs <;> omega, ?_⟩
  have hsub : (Finset.univ.filter fun u : Fin m ↦ (hararyGraph d m).degree u ≠ d) ⊆
      {⟨m - 1, by omega⟩} := fun u hu ↦ by
    have hne := (mem_filter.mp hu).2; rw [degree_hararyGraph hd u] at hne
    rw [mem_singleton]; apply Fin.ext; dsimp only; split_ifs at hne <;> omega
  exact (card_le_card hsub).trans (by simp)

/-- For `d + 1 ≤ m` with `Even (d * m)`, the Harary graph `hararyGraph d m` is `d`-regular. -/
theorem isRegularOfDegree_hararyGraph {d m : ℕ} (hd : d + 1 ≤ m) (heven : Even (d * m)) :
    (hararyGraph d m).IsRegularOfDegree d := fun u ↦ by
  rw [degree_hararyGraph hd u]
  rcases Nat.even_mul.mp heven with ⟨k, hk⟩ | ⟨k, hk⟩ <;> (split_ifs <;> omega)

private lemma free_pathGraph_of_card_lt {V : Type*} [Fintype V] {G : SimpleGraph V} {r : ℕ}
    (hcard : Fintype.card V < r) : (pathGraph r).Free G := fun ⟨f⟩ ↦ by
  have := Fintype.card_le_of_injective f f.injective; rw [Fintype.card_fin] at this; omega

private lemma free_pathGraph_sum {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {r : ℕ} (hr : 1 ≤ r) (hG : (pathGraph r).Free G) (hH : (pathGraph r).Free H) :
    (pathGraph r).Free (G ⊕g H) := by
  rintro ⟨f⟩
  have hsame : ∀ i : Fin r, (∃ u, f i = .inl u) ↔ (∃ u, f ⟨0, by omega⟩ = .inl u) := fun i ↦ by
    induction hi : i.val generalizing i with
    | zero => rw [show i = ⟨0, by omega⟩ from Fin.ext hi]
    | succ k ih =>
      have hk : k < r := by omega
      have hadj : (G ⊕g H).Adj (f ⟨k, hk⟩) (f i) := f.toHom.map_rel (by simp [pathGraph_adj, hi])
      exact (by cases hfk : f ⟨k, hk⟩ <;> cases hfi : f i <;> rw [hfk, hfi] at hadj <;>
        simp at hadj ⊢ : (∃ u, f i = .inl u) ↔ _).trans (ih ⟨k, hk⟩ rfl)
  cases hf0 : f ⟨0, by omega⟩ with
  | inl u₀ =>
    choose g hg using fun i ↦ (hsame i).mpr ⟨u₀, hf0⟩
    refine hG ⟨⟨⟨g, fun {a b} hab ↦ ?_⟩, fun a b (hab : g a = g b) ↦
      f.injective (show f a = f b by rw [hg a, hg b, hab])⟩⟩
    have h : (G ⊕g H).Adj (f a) (f b) := f.toHom.map_rel hab; rwa [hg a, hg b, sum_adj_inl] at h
  | inr w₀ =>
    choose g hg using fun i ↦ show ∃ w, f i = .inr w from by
      cases hfi : f i with
      | inl u => obtain ⟨_, hu'⟩ := (hsame i).mp ⟨u, hfi⟩; rw [hf0] at hu'; cases hu'
      | inr w => exact ⟨w, rfl⟩
    refine hH ⟨⟨⟨g, fun {a b} hab ↦ ?_⟩, fun a b (hab : g a = g b) ↦
      f.injective (show f a = f b by rw [hg a, hg b, hab])⟩⟩
    have h : (G ⊕g H).Adj (f a) (f b) := f.toHom.map_rel hab; rwa [hg a, hg b, sum_adj_inr] at h

private lemma free_pathGraph_cliqueUnion_const {q k r : ℕ} (hr : 1 ≤ r) (hkr : k < r) :
    (pathGraph r).Free (cliqueUnion (fun _ : Fin q ↦ k)) := by
  rintro ⟨f⟩
  have hsame : ∀ i : Fin r, (f i).1 = (f ⟨0, by omega⟩).1 := fun i ↦ by
    induction hi : i.val generalizing i with
    | zero => exact congrArg (fun x ↦ (f x).1) (Fin.ext hi)
    | succ j ih =>
      exact (f.toHom.map_rel (by simp [pathGraph_adj, hi])).2.symm.trans
        (ih ⟨j, by omega⟩ rfl)
  have hle := Fintype.card_le_of_injective (fun i : Fin r ↦ (f i).2) fun a b hab ↦
    f.injective (Sigma.ext ((hsame a).trans (hsame b).symm) (heq_of_eq hab))
  simp only [Fintype.card_fin] at hle; omega

private lemma isRegularOfDegree_sum {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj] {d : ℕ}
    (hG : G.IsRegularOfDegree d) (hH : H.IsRegularOfDegree d) :
    (G ⊕g H).IsRegularOfDegree d := by
  rintro (u | w)
  · rw [degree_sum_inl]; exact hG u
  · rw [degree_sum_inr]; exact hH w

private lemma exists_fin_of_card_eq {W : Type*} [Fintype W] {n d r : ℕ}
    (G : SimpleGraph W) [DecidableRel G.Adj]
    (hcard : Fintype.card W = n) (hreg : G.IsNearlyRegular d) (hfree : (pathGraph r).Free G) :
    ∃ (H : SimpleGraph (Fin n)) (_ : DecidableRel H.Adj),
      H.IsNearlyRegular d ∧ (pathGraph r).Free H := by
  let e : W ≃ Fin n := Fintype.equivFinOfCardEq hcard
  let iso : G ≃g G.comap e.symm := (Iso.comap e.symm G).symm
  exact ⟨G.comap e.symm, fun u v ↦ inferInstanceAs (Decidable (G.Adj (e.symm u) (e.symm v))),
    hreg.congr iso, by rwa [← free_congr Iso.refl iso]⟩

/-- **Yuan's star-path extremal construction**: for every `2 ≤ k` and `2 * k ≤ n`, there exists a
nearly `(k - 1)`-regular `P_{2k-1}`-free simple graph on `Fin n` (hence with maximum degree at
most `k - 1` and `(k - 1) * n / 2` edges). -/
theorem exists_isNearlyRegular_free_pathGraph_two_mul_sub_one {k n : ℕ} (hk : 2 ≤ k)
    (hn : 2 * k ≤ n) :
    ∃ (H : SimpleGraph (Fin n)) (_ : DecidableRel H.Adj),
      H.IsNearlyRegular (k - 1) ∧ (pathGraph (2 * k - 1)).Free H := by
  by_cases hk2 : k = 2
  · subst hk2
    refine ⟨hararyGraph 1 n, inferInstance, isNearlyRegular_hararyGraph (by omega), fun ⟨f⟩ ↦ ?_⟩
    have h01 : (hararyGraph 1 n).Adj (f 0) (f 1) := f.toHom.map_rel (by decide)
    have h12 : (hararyGraph 1 n).Adj (f 1) (f 2) := f.toHom.map_rel (by decide)
    have hne : f 0 ≠ f 2 := fun h ↦ absurd (f.injective h) (by decide)
    have hsub : ({f 0, f 2} : Finset (Fin n)) ⊆ (hararyGraph 1 n).neighborFinset (f 1) := by
      intro x hx; rcases mem_insert.mp hx with rfl | hx
      · exact (mem_neighborFinset _ _ _).mpr h01.symm
      · rw [mem_singleton.mp hx]; exact (mem_neighborFinset _ _ _).mpr h12
    have h2 : 2 ≤ (hararyGraph 1 n).degree (f 1) := by
      rw [← card_neighborFinset_eq_degree]
      exact (by rw [card_pair hne] : 2 ≤ _).trans (card_le_card hsub)
    have := (isNearlyRegular_hararyGraph (d := 1) (m := n) (by omega)).degree_le (f 1); omega
  · set q := n / k; set r := n % k
    have hq2 : 2 ≤ q := (Nat.le_div_iff_mul_le (by omega)).mpr hn
    have hrk : r < k := Nat.mod_lt n (by omega)
    have hdiv : q * k + r = n := by rw [mul_comm]; exact Nat.div_add_mod n k
    by_cases hrle : r ≤ k - 2
    · have hcard : Fintype.card ((Σ _ : Fin (q - 1), Fin k) ⊕ Fin (k + r)) = n := by
        simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin, sum_const, card_univ,
          smul_eq_mul]
        have : (q - 1) * k + k = q * k := by
          rw [show (q - 1) * k + k = (q - 1 + 1) * k by ring, Nat.sub_add_cancel (by omega)]
        omega
      exact exists_fin_of_card_eq
        (cliqueUnion (fun _ : Fin (q - 1) ↦ k) ⊕g hararyGraph (k - 1) (k + r)) hcard
        (IsNearlyRegular.sum_of_isRegularOfDegree_left
          (fun u ↦ degree_cliqueUnion (fun _ : Fin (q - 1) ↦ k) u)
          (isNearlyRegular_hararyGraph (by omega)))
        (free_pathGraph_sum (by omega)
          (free_pathGraph_cliqueUnion_const (by omega) (by omega))
          (free_pathGraph_of_card_lt (by rw [Fintype.card_fin]; omega)))
    · have heven : Even ((k - 1) * (2 * k - 2)) := Even.mul_left ⟨k - 1, by omega⟩ (k - 1)
      have hcard : Fintype.card
          (((Σ _ : Fin (q - 2), Fin k) ⊕ Fin (2 * k - 2)) ⊕ Fin (k + 1)) = n := by
        simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin, sum_const, card_univ,
          smul_eq_mul]
        have : (q - 2) * k + 2 * k = q * k := by
          rw [show (q - 2) * k + 2 * k = (q - 2 + 2) * k by ring, Nat.sub_add_cancel hq2]
        omega
      exact exists_fin_of_card_eq
        ((cliqueUnion (fun _ : Fin (q - 2) ↦ k) ⊕g hararyGraph (k - 1) (2 * k - 2)) ⊕g
          hararyGraph (k - 1) (k + 1)) hcard
        (IsNearlyRegular.sum_of_isRegularOfDegree_left
          (isRegularOfDegree_sum (fun u ↦ degree_cliqueUnion (fun _ : Fin (q - 2) ↦ k) u)
            (isRegularOfDegree_hararyGraph (by omega) heven))
          (isNearlyRegular_hararyGraph (by omega)))
        (free_pathGraph_sum (by omega)
          (free_pathGraph_sum (by omega)
            (free_pathGraph_cliqueUnion_const (by omega) (by omega))
            (free_pathGraph_of_card_lt (by rw [Fintype.card_fin]; omega)))
          (free_pathGraph_of_card_lt (by rw [Fintype.card_fin]; omega)))

end HararyAndYuanStarPath

/-! ### 5. Yuan's Many Disjoint Paths and Stars Lemma -/

section ManyPathsAndStars

variable {V : Type*}

/-- For `1 ≤ r`, a finite graph `G` is `starGraph (0 : Fin r)`-free if and only if every vertex
has degree strictly less than `r - 1`. -/
theorem free_starGraph_iff_forall_degree_lt [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {r : ℕ} (hr : 1 ≤ r) :
    (starGraph (⟨0, by omega⟩ : Fin r)).Free G ↔ ∀ v : V, G.degree v < r - 1 := by
  classical
  refine ⟨fun hfree v ↦ by_contra fun hge ↦ ?_, fun hdeg ⟨f⟩ ↦ ?_⟩
  · obtain ⟨S, hSsub, hScard⟩ := exists_subset_card_eq
      (show r - 1 ≤ (G.neighborFinset v).card by rw [card_neighborFinset_eq_degree]; omega)
    let eS : Fin (r - 1) ≃ S := (Fintype.equivFinOfCardEq (by simp [hScard])).symm
    let f : Fin r → V := fun i ↦ if h : i.val = 0 then v else (eS ⟨i.val - 1, by omega⟩).val
    have hfinj : Function.Injective f := fun a b hab ↦ by
      dsimp only [f] at hab; split_ifs at hab with ha hb
      · exact Fin.ext (ha.trans hb.symm)
      · exact (G.irrefl ((mem_neighborFinset _ _ _).mp (hab ▸ hSsub (eS _).property))).elim
      · exact (G.irrefl ((mem_neighborFinset _ _ _).mp (hab.symm ▸ hSsub (eS _).property))).elim
      · have hval : a.val - 1 = b.val - 1 := congrArg Fin.val (eS.injective (Subtype.ext hab))
        exact Fin.ext (by omega)
    refine hfree ⟨⟨⟨f, fun {a b} hab ↦ ?_⟩, hfinj⟩⟩
    rcases (starGraph_adj).mp hab with ⟨hne, rfl | rfl⟩
    · simp only [f, ↓reduceDIte, show b.val ≠ 0 from fun h ↦ hne (Fin.ext h.symm)]
      exact (mem_neighborFinset _ _ _).mp (hSsub (eS _).property)
    · simp only [f, ↓reduceDIte, show a.val ≠ 0 from fun h ↦ hne (Fin.ext h)]
      exact ((mem_neighborFinset _ _ _).mp (hSsub (eS _).property)).symm
  · have hle : (starGraph (⟨0, by omega⟩ : Fin r)).degree ⟨0, by omega⟩ ≤
        G.degree (f ⟨0, by omega⟩) := by
      rw [← card_neighborSet_eq_degree, ← card_neighborSet_eq_degree]
      exact Fintype.card_le_of_injective _ (f.mapNeighborSet ⟨0, by omega⟩).injective
    rw [degree_starGraph_center, Fintype.card_fin] at hle
    have := hdeg (f ⟨0, by omega⟩); omega

private lemma exists_sigmaGraph_copy_of_induce_isContained
    {m q : ℕ} {F : SimpleGraph (Fin m)} {H : SimpleGraph V}
    (hstep : ∀ U : Finset V, U.card < q * m → F ⊑ H.induce (Uᶜ : Set V)) :
    sigmaGraph (fun _ : Fin q ↦ F) ⊑ H := by
  classical
  by_cases hm0 : m = 0
  · subst hm0
    exact ⟨⟨⟨fun x ↦ Fin.elim0 x.2, fun {a _} _ ↦ Fin.elim0 a.2⟩, fun a _ _ ↦ Fin.elim0 a.2⟩⟩
  · have haux : ∀ t : ℕ, t ≤ q → sigmaGraph (fun _ : Fin t ↦ F) ⊑ H := by
      intro t; induction t with
      | zero =>
        exact fun _ ↦
          ⟨⟨⟨fun x ↦ Fin.elim0 x.1, fun {a _} _ ↦ Fin.elim0 a.1⟩, fun a _ _ ↦ Fin.elim0 a.1⟩⟩
      | succ t ih =>
        intro htq; obtain ⟨f⟩ := ih (by omega)
        let U : Finset V := Finset.univ.image f
        have hUcard : U.card < q * m :=
          (card_image_le.trans (by simp : Fintype.card (Σ _ : Fin t, Fin m) ≤ t * m)).trans_lt
            (Nat.mul_lt_mul_of_pos_right (by omega) (by omega))
        obtain ⟨g⟩ := hstep U hUcard
        let f' : (Σ _ : Fin (t + 1), Fin m) → V := fun x ↦
          if h : x.1.val < t then f ⟨⟨x.1.val, h⟩, x.2⟩ else (g x.2).val
        have hfinj : Function.Injective f' := fun a b hab ↦ by
          dsimp only [f'] at hab; split_ifs at hab with ha hb
          · rcases Sigma.mk.inj_iff.mp (f.injective hab) with ⟨h1, h2⟩
            exact Sigma.ext (Fin.ext (congrArg (fun z : Fin t ↦ z.val) h1)) h2
          · exact ((g b.2).property (hab ▸ mem_image_of_mem f (mem_univ _))).elim
          · exact ((g a.2).property (hab.symm ▸ mem_image_of_mem f (mem_univ _))).elim
          · exact Sigma.ext (Fin.ext (by omega)) (heq_of_eq (g.injective (Subtype.ext hab)))
        refine ⟨⟨⟨f', ?_⟩, hfinj⟩⟩
        rintro ⟨ia, xa⟩ ⟨ib, xb⟩ ⟨hEq, hadj⟩
        dsimp only at hEq hadj; subst hEq; dsimp only [f']
        split_ifs with hlt
        · exact f.toHom.map_rel ⟨rfl, hadj⟩
        · exact g.toHom.map_rel hadj
    exact haux q le_rfl

private lemma card_edgeFinset_le_induce_compl_add_mul [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {d : ℕ} (hdeg : ∀ v, H.degree v ≤ d) (U : Finset V)
    [DecidableRel (H.induce (Uᶜ : Set V)).Adj] :
    H.edgeFinset.card ≤ (H.induce (Uᶜ : Set V)).edgeFinset.card + U.card * d := by
  have hsub : H.edgeFinset ⊆
      (H.induce (Uᶜ : Set V)).edgeFinset.image (Sym2.map Subtype.val) ∪
        U.biUnion (fun u ↦ H.incidenceFinset u) := by
    intro e he; induction e using Sym2.ind with | _ a b =>
    have hab : H.Adj a b := H.mem_edgeFinset.mp he
    by_cases ha : a ∈ U
    · exact mem_union_right _
        (mem_biUnion.mpr ⟨a, ha, H.mem_incidenceFinset.mpr ⟨hab, Sym2.mem_mk_left a b⟩⟩)
    · by_cases hb : b ∈ U
      · exact mem_union_right _
          (mem_biUnion.mpr ⟨b, hb, H.mem_incidenceFinset.mpr ⟨hab, Sym2.mem_mk_right a b⟩⟩)
      · exact mem_union_left _ (mem_image.mpr
          ⟨s(⟨a, ha⟩, ⟨b, hb⟩), (H.induce _).mem_edgeFinset.mpr hab, rfl⟩)
  have h1 := (card_le_card hsub).trans (card_union_le _ _)
  have h2 : ((H.induce (Uᶜ : Set V)).edgeFinset.image (Sym2.map Subtype.val)).card ≤
      (H.induce (Uᶜ : Set V)).edgeFinset.card := card_image_le
  have h3 : (U.biUnion fun u ↦ H.incidenceFinset u).card ≤ U.card * d := by
    calc (U.biUnion fun u ↦ H.incidenceFinset u).card
        ≤ ∑ u ∈ U, (H.incidenceFinset u).card := card_biUnion_le
      _ = ∑ u ∈ U, H.degree u := sum_congr rfl fun u _ ↦ H.card_incidenceFinset_eq_degree u
      _ ≤ ∑ _u ∈ U, d := sum_le_sum fun u _ ↦ hdeg u
      _ = U.card * d := by simp
  omega

/-- **Yuan's many disjoint paths and stars lemma**: for any `k, k', q : ℕ` and `0 < ε` (in
particular for `k' < k` and `1 ≤ q`), there exists `n₀` such that every finite graph `H` on at
least `n₀` vertices with maximum degree at most `k - 1` and at least `((k' + ε) * |V(H)|) / 2`
edges contains both `q` vertex-disjoint copies of `pathGraph (k' + 2)` and `q` vertex-disjoint
copies of `starGraph (0 : Fin (k' + 2))`. -/
theorem exists_disjoint_pathGraph_and_starGraph_of_card_edgeFinset
    {k k' q : ℕ} {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ {V : Type*} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj],
      n₀ ≤ Fintype.card V →
      (∀ v, H.degree v ≤ k - 1) →
      (((k' : ℝ) + ε) * Fintype.card V) / 2 ≤ (H.edgeFinset.card : ℝ) →
      sigmaGraph (fun _ : Fin q ↦ pathGraph (k' + 2)) ⊑ H ∧
        sigmaGraph (fun _ : Fin q ↦ starGraph (0 : Fin (k' + 2))) ⊑ H := by
  refine ⟨⌈(2 * ((q * (k' + 2) * k : ℕ) : ℝ)) / ε⌉₊ + 1, ?_⟩
  intro V _ H _ hn₀ hdeg hedge; classical
  have hεn : 2 * ((q * (k' + 2) * k : ℕ) : ℝ) < ε * (Fintype.card V : ℝ) := by
    have hceil := Nat.le_ceil ((2 * ((q * (k' + 2) * k : ℕ) : ℝ)) / ε)
    have hnat : (⌈(2 * ((q * (k' + 2) * k : ℕ) : ℝ)) / ε⌉₊ : ℝ) + 1 ≤ (Fintype.card V : ℝ) := by
      exact_mod_cast hn₀
    linarith [(div_lt_iff₀ hε).mp (by linarith :
      (2 * ((q * (k' + 2) * k : ℕ) : ℝ)) / ε < (Fintype.card V : ℝ))]
  have hdense : ∀ U : Finset V, U.card < q * (k' + 2) →
      k' * Fintype.card (Uᶜ : Set V) < 2 * (H.induce (Uᶜ : Set V)).edgeFinset.card := fun U hU ↦ by
    have hWle : Fintype.card (Uᶜ : Set V) ≤ Fintype.card V := Fintype.card_subtype_le _
    have h1 : (Fintype.card (Uᶜ : Set V) : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hWle
    have h2 : ((U.card * (k - 1) : ℕ) : ℝ) ≤ ((q * (k' + 2) * k : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_le_mul hU.le (Nat.sub_le k 1)
    have h3 : (H.edgeFinset.card : ℝ) ≤
        ((H.induce (Uᶜ : Set V)).edgeFinset.card : ℝ) + ((U.card * (k - 1) : ℕ) : ℝ) := by
      exact_mod_cast card_edgeFinset_le_induce_compl_add_mul H hdeg U
    have h4 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg k')
    exact_mod_cast (by push_cast; linarith : ((k' * Fintype.card (Uᶜ : Set V) : ℕ) : ℝ) <
      ((2 * (H.induce (Uᶜ : Set V)).edgeFinset.card : ℕ) : ℝ))
  refine ⟨exists_sigmaGraph_copy_of_induce_isContained fun U hU ↦ by_contra fun hfree ↦ ?_,
    exists_sigmaGraph_copy_of_induce_isContained fun U hU ↦ by_contra fun hfree ↦ ?_⟩
  · have hle := two_mul_card_edgeFinset_le_of_free_pathGraph (r := k' + 2) (by omega) hfree
    have hlt := hdense U hU; simp only [Nat.add_sub_cancel] at hle; omega
  · have hdeg' : ∀ w : (Uᶜ : Set V), (H.induce (Uᶜ : Set V)).degree w ≤ k' := fun w ↦ by
      have := (free_starGraph_iff_forall_degree_lt (r := k' + 2) (by omega)).mp hfree w; omega
    have hle : 2 * (H.induce (Uᶜ : Set V)).edgeFinset.card ≤ k' * Fintype.card (Uᶜ : Set V) := by
      rw [← (H.induce (Uᶜ : Set V)).sum_degrees_eq_twice_card_edges]
      calc ∑ w : (Uᶜ : Set V), (H.induce (Uᶜ : Set V)).degree w
          ≤ ∑ _w : (Uᶜ : Set V), k' := sum_le_sum fun w _ ↦ hdeg' w
        _ = k' * Fintype.card (Uᶜ : Set V) := by simp [mul_comm]
    have hlt := hdense U hU; omega

end ManyPathsAndStars

/-! ### 6. Concrete `[Nontrivial]` Witnesses -/

section Witnesses

/-- Positive and negative witnesses for `SimpleGraph.IsNearlyRegular` on `Fin 3`: `hararyGraph 1 3`
is nearly `1`-regular without being `1`-regular, while `pathGraph 3` is neither nearly `1`-regular
nor nearly `2`-regular. -/
theorem isNearlyRegular_witness_fin3 :
    (hararyGraph 1 3).IsNearlyRegular 1 ∧
      ¬ (hararyGraph 1 3).IsRegularOfDegree 1 ∧
      ¬ (pathGraph 3).IsNearlyRegular 1 ∧
      ¬ (pathGraph 3).IsNearlyRegular 2 := by
  refine ⟨isNearlyRegular_hararyGraph (by omega), fun h ↦ ?_, ?_, ?_⟩
  · have h2 := h 2; rw [degree_hararyGraph (by omega)] at h2; norm_num at h2
  · rw [isNearlyRegular_def]; decide
  · rw [isNearlyRegular_def]; decide

/-- Concrete witness for `p5ExtremalGraph` and `extremalNumber_pathGraph_five` on `Fin 5`:
`p5ExtremalGraph 5` is `P₅`-free with `6` edges, matching `extremalNumber 5 (pathGraph 5)`. -/
theorem p5ExtremalGraph_witness_fin5 :
    (pathGraph 5).Free (p5ExtremalGraph 5) ∧
      (p5ExtremalGraph 5).edgeFinset.card = 6 ∧
      extremalNumber 5 (pathGraph 5) = 6 :=
  ⟨free_pathGraph_five_p5ExtremalGraph 5,
    by rw [card_edgeFinset_p5ExtremalGraph]; decide,
    by rw [extremalNumber_pathGraph_five]; decide⟩

/-- Concrete witness for `SimpleGraph.hararyGraph` on `Fin 5`: `hararyGraph 3 5` is nearly
`3`-regular, not `3`-regular, and has `7` edges. -/
theorem hararyGraph_witness_fin5 :
    (hararyGraph 3 5).IsNearlyRegular 3 ∧
      ¬ (hararyGraph 3 5).IsRegularOfDegree 3 ∧
      (hararyGraph 3 5).edgeFinset.card = 7 := by
  have hnr : (hararyGraph 3 5).IsNearlyRegular 3 := isNearlyRegular_hararyGraph (by omega)
  refine ⟨hnr, ?_, by rw [hnr.card_edgeFinset, Fintype.card_fin]⟩
  intro hreg; have h4 := hreg 4; rw [degree_hararyGraph (by omega)] at h4; norm_num at h4

end Witnesses

end SimpleGraph
