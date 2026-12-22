module

public import PaperLib.Combinatorics.GraphMinor.InfiniteEnds.CanonicalTree
public import PaperLib.Combinatorics.GraphMinor.InfiniteEnds.Rays
public import PaperLib.Combinatorics.GraphMinor.InfiniteEnds.Tangles
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.Menger

/-!
# Infinite-Graph Menger, Quasi-Transitive Orbit Hitting, and Relative Quasi-4-Connectivity

Foundations (under standard Lean axioms) supporting Thomassen's thick-end quasi-4-connected
classification:

1. **Infinite-graph finite-order set-to-set Menger**
   (`SimpleGraph.exists_disjoint_paths_or_separator_lt`): for any simple graph `G` on an arbitrary
   vertex type `V`, subsets `A B : Set V`, and `k : ℕ`, either `G` contains `k` pairwise
   vertex-disjoint simple paths from `A` to `B` (internally disjoint from `A ∪ B`), or there is a
   `Finset V` of cardinality `< k` meeting every walk from `A` to `B`.
2. **Locally finite balls and quasi-transitive orbit hitting**:
   - `SimpleGraph.finite_walk_ball_of_locallyFinite`: for locally finite `G` and finite `F`, the
     set of vertices at walk-distance `≤ R` from `F` is finite.
   - `SimpleGraph.exists_walk_aut_le_of_isQuasiTransitive`: in a connected quasi-transitive graph,
     every vertex lies within bounded walk-distance `D` of the `Aut(G)`-orbit of any base vertex.
3. **Relative quasi-4-connectivity 4-path linkage**
   (`SimpleGraph.exists_four_paths_of_relQuasiFourConnected`): if no `≤ 3`-separation `(A, B)` of
   `H` with `C ⊆ B` has `|A \ B| ≥ 2`, then for any distinct `u, v ∉ C`, there are 4 pairwise
   vertex-disjoint paths in `H` avoiding `{u, v}` from `(N_H(u) ∪ N_H(v)) \ {u, v}` to `C`.
-/

@[expose] public section

namespace SimpleGraph

section InfiniteMenger

variable {V : Type*}

/-- Lift a walk whose support lies in `W : Set V` to a walk in `G.induce W`. -/
def liftWalkInduce {G : SimpleGraph V} {W : Set V} :
    ∀ {u v : V} (p : G.Walk u v) (hp : ∀ z ∈ p.support, z ∈ W),
      (G.induce W).Walk ⟨u, hp u p.start_mem_support⟩ ⟨v, hp v p.end_mem_support⟩
  | _, _, .nil, _ => .nil
  | u, v, .cons (v := w) hadj q, hp =>
    @Walk.cons _ (G.induce W)
      ⟨u, hp u List.mem_cons_self⟩
      ⟨w, hp w (List.mem_cons_of_mem _ q.start_mem_support)⟩
      ⟨v, hp v (List.mem_cons_of_mem _ q.end_mem_support)⟩
      hadj (liftWalkInduce q fun z hz ↦ hp z (List.mem_cons_of_mem _ hz))

lemma liftWalkInduce_support_map {G : SimpleGraph V} {W : Set V}
    {u v : V} (p : G.Walk u v) (hp : ∀ z ∈ p.support, z ∈ W) :
    (liftWalkInduce p hp).support.map Subtype.val = p.support := by
  induction p with
  | nil => rfl
  | cons hadj q ih =>
    simp only [liftWalkInduce, Walk.support_cons]
    exact congrArg (_ :: ·) (ih fun z hz ↦ hp z (List.mem_cons_of_mem _ hz))

lemma mem_support_liftWalkInduce {G : SimpleGraph V} {W : Set V}
    {u v : V} (p : G.Walk u v) (hp : ∀ z ∈ p.support, z ∈ W) {z : W} :
    z ∈ (liftWalkInduce p hp).support ↔ z.val ∈ p.support := by
  rw [← liftWalkInduce_support_map p hp, List.mem_map]
  exact ⟨fun h ↦ ⟨z, h, rfl⟩, fun ⟨w, hw, heq⟩ ↦ Subtype.ext heq ▸ hw⟩

/-- Directed step relation for a walk: `IsPathEdge p u v` holds when `u` is immediately followed
by `v` in `p.support`. -/
private def IsPathEdge {G : SimpleGraph V} {x y : V} (p : G.Walk x y) (u v : V) : Prop :=
  ∃ i : ℕ, ∃ hi : i + 1 < p.support.length,
    p.support[i]'(Nat.lt_of_succ_lt hi) = u ∧ p.support[i + 1]'hi = v

private lemma isPathEdge_adj {G : SimpleGraph V} {x y : V} {p : G.Walk x y} {u v : V}
    (h : IsPathEdge p u v) : G.Adj u v := by
  obtain ⟨i, hi, hu, hv⟩ := h
  have hadj := List.isChain_iff_getElem.mp p.isChain_adj_support i hi
  rwa [hu, hv] at hadj

/-- Residual directed relation on vertex-split nodes `V × Bool` (`false` = in, `true` = out)
relative to `k` pairwise disjoint simple paths `P`. -/
private def ResRel {G : SimpleGraph V} {k : ℕ} {a b : Fin k → V}
    (P : ∀ i : Fin k, G.Walk (a i) (b i)) (p q : V × Bool) : Prop :=
  let U : Set V := ⋃ i : Fin k, {v | v ∈ (P i).support}
  (p.2 = false ∧ q.2 = true ∧ p.1 = q.1 ∧ p.1 ∉ U) ∨
  (p.2 = true ∧ q.2 = false ∧ p.1 = q.1 ∧ p.1 ∈ U) ∨
  (p.2 = true ∧ q.2 = false ∧ G.Adj p.1 q.1 ∧ ¬ ∃ i, IsPathEdge (P i) p.1 q.1) ∨
  (p.2 = false ∧ q.2 = true ∧ ∃ i, IsPathEdge (P i) q.1 p.1)

/-- Directed finite-step reachability along `R`, recording visited vertices in a list. -/
private inductive DirPath {α : Type*} (R : α → α → Prop) : α → α → List α → Prop where
  | nil (x : α) : DirPath R x x [x]
  | cons {x y z : α} {l : List α} (hxy : R x y) (h : DirPath R y z l) : DirPath R x z (x :: l)

private lemma DirPath.head_mem {α : Type*} {R : α → α → Prop} {x y : α} {l : List α}
    (h : DirPath R x y l) : x ∈ l := by
  cases h <;> simp

private lemma DirPath.append_step {α : Type*} {R : α → α → Prop} {x y z : α} {l : List α}
    (h : DirPath R x y l) (hyz : R y z) : ∃ l', DirPath R x z l' := by
  induction h with
  | nil => exact ⟨_, .cons hyz (.nil _)⟩
  | cons hxy _ ih =>
    obtain ⟨l', hl'⟩ := ih hyz
    exact ⟨_, .cons hxy hl'⟩

private lemma DirPath.last_step {α : Type*} {R : α → α → Prop} {x y : α} {l : List α}
    (h : DirPath R x y l) (hne : x ≠ y) : ∃ p l', DirPath R x p l' ∧ R p y := by
  induction h with
  | nil => exact (hne rfl).elim
  | @cons a b c l hab hbc ih =>
    by_cases hbc_eq : b = c
    · subst hbc_eq; exact ⟨a, [a], .nil a, hab⟩
    · obtain ⟨p, lp, hlp, hpc⟩ := ih hbc_eq
      exact ⟨p, a :: lp, .cons hab hlp, hpc⟩

private lemma DirPath.invariant {α : Type*} {R : α → α → Prop} {Q : α → Prop}
    {x y : α} {l : List α} (h : DirPath R x y l)
    (hstep : ∀ ⦃p q : α⦄, p ∈ l → q ∈ l → R p q → Q p → Q q) (hx : Q x) : Q y := by
  induction h with
  | nil => exact hx
  | cons hxy hrest ih =>
    apply ih (fun p q hp hq hr ↦
      hstep (List.mem_cons_of_mem _ hp) (List.mem_cons_of_mem _ hq) hr)
    exact hstep List.mem_cons_self (List.mem_cons_of_mem _ hrest.head_mem) hxy hx

/-- Along a walk `p`, if vertices in `[i, j]` avoid `S` and stay in `W`, then `p[i]` reaches
`p[j]` in `G.induce (W \ S)`. -/
private lemma reachable_induce_sdiff_of_getElem {G : SimpleGraph V} {x y : V} (p : G.Walk x y)
    {W S : Set V} (hpW : ∀ z ∈ p.support, z ∈ W)
    {i j : ℕ} (hi : i < p.support.length) (hj : j < p.support.length) (hij : i ≤ j)
    (havoid : ∀ t : ℕ, (ht : t < p.support.length) → i ≤ t → t ≤ j → p.support[t]'ht ∉ S) :
    (G.induce (W \ S)).Reachable
      ⟨p.support[i]'hi, hpW _ (List.getElem_mem _), havoid i hi le_rfl hij⟩
      ⟨p.support[j]'hj, hpW _ (List.getElem_mem _), havoid j hj hij le_rfl⟩ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  induction d with
  | zero => exact .refl _
  | succ d ih =>
    have hlt : i + d < p.support.length := by omega
    have hprev := ih hlt (Nat.le_add_right i d) fun t ht h1 h2 ↦ havoid t ht h1 (by omega)
    have hadj : G.Adj (p.support[i + d]'hlt) (p.support[i + d + 1]'hj) :=
      List.isChain_iff_getElem.mp p.isChain_adj_support (i + d) hj
    exact hprev.trans (Adj.reachable hadj)

/-- Infinite-graph finite-order set-to-set Menger for disjoint terminal sets `A` and `B`. -/
private theorem exists_disjoint_paths_or_separator_lt_of_disjoint
    (G : SimpleGraph V) (A B : Set V) (hAB : Disjoint A B) (k : ℕ) :
    (∃ (a b : Fin k → V) (P : ∀ i : Fin k, G.Walk (a i) (b i)),
      (∀ i, a i ∈ A) ∧ (∀ i, b i ∈ B) ∧ (∀ i, (P i).IsPath) ∧
      (∀ i, ∀ v ∈ (P i).support, v ≠ a i → v ≠ b i → v ∉ A ∧ v ∉ B) ∧
      Pairwise (fun i j ↦ (P i).support.Disjoint (P j).support)) ∨
    (∃ S : Finset V, S.card < k ∧
      ∀ ⦃u v : V⦄, u ∈ A → v ∈ B → ∀ p : G.Walk u v, ∃ z ∈ p.support, z ∈ S) := by
  classical
  induction k with
  | zero =>
    left
    exact ⟨Fin.elim0, Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0,
      fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  | succ k ih =>
    rcases ih with ⟨a, b, P, ha, hb, hP, hint, hdisj⟩ | ⟨S, hScard, hSsep⟩
    · let U : Set V := ⋃ i : Fin k, {v | v ∈ (P i).support}
      let Reach : Set (V × Bool) :=
        {q | ∃ x ∈ A, x ∉ U ∧ ∃ l, DirPath (ResRel P) (x, false) q l}
      by_cases haug : ∃ y ∈ B, y ∉ U ∧ (y, true) ∈ Reach
      · -- Case 1: Augmenting path reaches `B \ U`; apply finite Menger on `U ∪ l`.
        obtain ⟨y₀, hy₀B, hy₀U, x₀, hx₀A, hx₀U, l, hl⟩ := haug
        let Vfin : Finset V :=
          (Finset.univ.biUnion fun i : Fin k ↦ (P i).support.toFinset) ∪ (l.map Prod.fst).toFinset
        have hP_sub : ∀ (i : Fin k) {z : V}, z ∈ (P i).support → z ∈ (Vfin : Set V) :=
          fun i {z} hz ↦ Finset.mem_coe.mpr (Finset.mem_union_left _
            (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, List.mem_toFinset.mpr hz⟩))
        have hl_sub : ∀ {q : V × Bool}, q ∈ l → q.1 ∈ (Vfin : Set V) := fun {q} hq ↦
          Finset.mem_coe.mpr (Finset.mem_union_right _
            (List.mem_toFinset.mpr (List.mem_map.mpr ⟨q, hq, rfl⟩)))
        let Gf : SimpleGraph Vfin := G.induce (Vfin : Set V)
        let Af : Finset Vfin := Finset.univ.filter fun z : Vfin ↦ z.val ∈ A
        let Bf : Finset Vfin := Finset.univ.filter fun z : Vfin ↦ z.val ∈ B
        have hno_sep : ∀ X : Finset Vfin, X.card < k + 1 →
            ∃ u ∈ Af, ∃ v ∈ Bf, ∃ w : Gf.Walk u v, ∀ z ∈ w.support, z ∉ X := by
          intro X hXcard
          by_contra hsep
          push Not at hsep
          let S : Finset V := X.image Subtype.val
          have hScard_eq : S.card = X.card := Finset.card_image_of_injective X Subtype.val_injective
          have hS_sep_Gf : ∀ ⦃u v : Vfin⦄, u.val ∈ A → v.val ∈ B → ∀ w : Gf.Walk u v,
              ∃ z ∈ w.support, z.val ∈ S := by
            intro u v hu hv w
            obtain ⟨z, hz, hzX⟩ := hsep u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩)
              v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩) w
            exact ⟨z, hz, Finset.mem_image_of_mem Subtype.val hzX⟩
          have hS_hit : ∀ i : Fin k, ∃ z ∈ (P i).support, z ∈ S := by
            intro i
            let w := liftWalkInduce (P i) (fun z hz ↦ hP_sub i hz)
            obtain ⟨z, hz, hzS⟩ := hS_sep_Gf (ha i) (hb i) w
            exact ⟨z.val, (mem_support_liftWalkInduce (P i) _).mp hz, hzS⟩
          let pick : Fin k → V := fun i ↦ (hS_hit i).choose
          have hpick_mem : ∀ i, pick i ∈ (P i).support := fun i ↦ (hS_hit i).choose_spec.1
          have hpick_S : ∀ i, pick i ∈ S := fun i ↦ (hS_hit i).choose_spec.2
          have hpick_inj : Function.Injective pick := by
            intro i j heq
            by_contra hne
            exact List.disjoint_left.mp (hdisj hne) (hpick_mem i) (heq ▸ hpick_mem j)
          have hS_eq_img : S = Finset.univ.image pick := by
            refine (Finset.eq_of_subset_of_card_le
              (Finset.image_subset_iff.mpr fun i _ ↦ hpick_S i) ?_).symm
            rw [Finset.card_image_of_injective _ hpick_inj, Finset.card_fin]
            omega
          have hS_sub_U : ∀ {z : V}, z ∈ S → z ∈ U := by
            intro z hz
            rw [hS_eq_img] at hz
            obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hz
            exact Set.mem_iUnion.mpr ⟨i, hpick_mem i⟩
          have hS_unique : ∀ (i : Fin k) {z : V}, z ∈ (P i).support → z ∈ S → z = pick i := by
            intro i z hz hzS
            rw [hS_eq_img] at hzS
            obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hzS
            by_cases hij : i = j
            · subst hij; rfl
            · exact (List.disjoint_left.mp (hdisj hij) hz (hpick_mem j)).elim
          let Left : Set V := {z | ∃ (hzW : z ∈ (Vfin : Set V)) (hzS : z ∉ (S : Set V)),
            ∃ (u : V) (huA : u ∈ A) (huW : u ∈ (Vfin : Set V)) (huS : u ∉ (S : Set V)),
              (G.induce ((Vfin : Set V) \ (S : Set V))).Reachable
                ⟨u, huW, huS⟩ ⟨z, hzW, hzS⟩}
          have hLeft_not_B : ∀ {z : V}, z ∈ Left → z ∉ B := by
            rintro z ⟨hzW, hzS, u, huA, huW, huS, ⟨w⟩⟩ hzB
            let ι : G.induce ((Vfin : Set V) \ (S : Set V)) →g Gf :=
              { toFun := fun x ↦ ⟨x.val, x.property.1⟩, map_rel' := id }
            obtain ⟨t, ht, htS⟩ := hS_sep_Gf huA hzB (w.map ι)
            rw [Walk.support_map] at ht
            obtain ⟨x, -, rfl⟩ := List.mem_map.mp ht
            exact x.property.2 (Finset.mem_coe.mpr htS)
          have hLeft_step : ∀ {u v : V}, u ∈ Left → v ∈ (Vfin : Set V) → v ∉ (S : Set V) →
              G.Adj u v → v ∈ Left := by
            rintro u v ⟨huW, huS, a', ha'A, ha'W, ha'S, hreach⟩ hvW hvS huv
            exact ⟨hvW, hvS, a', ha'A, ha'W, ha'S, hreach.trans (Adj.reachable huv)⟩
          let Good : V × Bool → Prop := fun q ↦
            if q.2 = false then q.1 ∈ Left ∨ q.1 ∈ S else q.1 ∈ Left
          have hGood_step : ∀ ⦃p q : V × Bool⦄, p ∈ l → q ∈ l → ResRel P p q →
              Good p → Good q := by
            intro p q hp hq hr hGp
            have hqW : q.1 ∈ (Vfin : Set V) := hl_sub hq
            rcases hr with ⟨hp2, hq2, h1, hpU⟩ | ⟨hp2, hq2, h1, _⟩ |
              ⟨hp2, hq2, hadj, _⟩ | ⟨hp2, hq2, i, hedge⟩
            · simp only [Good, hp2, hq2, ↓reduceIte, Bool.true_eq_false] at hGp ⊢
              rw [← h1]
              exact hGp.resolve_right fun hS ↦ hpU (hS_sub_U hS)
            · simp only [Good, hp2, hq2, ↓reduceIte, Bool.true_eq_false] at hGp ⊢
              rw [← h1]; exact .inl hGp
            · simp only [Good, hp2, hq2, ↓reduceIte, Bool.true_eq_false] at hGp ⊢
              by_cases hqS : q.1 ∈ S
              · exact .inr hqS
              · exact .inl (hLeft_step hGp hqW (by simpa using hqS) hadj)
            · simp only [Good, hp2, hq2, ↓reduceIte, Bool.true_eq_false] at hGp ⊢
              obtain ⟨idx, hidx, hq_eq, hp_eq⟩ := hedge
              have hidx_lt : idx < (P i).support.length := Nat.lt_of_succ_lt hidx
              have hnodup := (hP i).support_nodup
              by_cases hqS : q.1 ∈ S
              · have hq_pick : q.1 = pick i := hS_unique i (hq_eq ▸ List.getElem_mem _) hqS
                have hp_notS : p.1 ∉ S := fun hpS ↦ by
                  have hp_pick := hS_unique i (hp_eq ▸ List.getElem_mem _) hpS
                  have heq_idx := (List.Nodup.getElem_inj_iff hnodup).mp
                    (hq_eq.trans (hq_pick.trans (hp_pick.symm.trans hp_eq.symm)))
                  omega
                have hpL : p.1 ∈ Left := hGp.resolve_right hp_notS
                have hlast_lt : (P i).support.length - 1 < (P i).support.length := by
                  have := List.length_pos_of_ne_nil (P i).support_ne_nil; omega
                have hlast_eq : (P i).support[(P i).support.length - 1]'hlast_lt = b i := by
                  rw [← List.getLast_eq_getElem (P i).support_ne_nil, Walk.getLast_support]
                have havoid_suf : ∀ t : ℕ, (ht : t < (P i).support.length) →
                    idx + 1 ≤ t → t ≤ (P i).support.length - 1 →
                    (P i).support[t]'ht ∉ (S : Set V) := by
                  intro t ht h1 _ htS
                  have ht_pick := hS_unique i (List.getElem_mem _) (Finset.mem_coe.mp htS)
                  have heq_idx := (List.Nodup.getElem_inj_iff hnodup).mp
                    (hq_eq.trans (hq_pick.trans ht_pick.symm))
                  omega
                have hreach_b := reachable_induce_sdiff_of_getElem (P i) (fun z hz ↦ hP_sub i hz)
                  hidx hlast_lt (by omega) havoid_suf
                rcases hpL with ⟨hpW', hpS', u, huA, huW, huS, hru⟩
                have hbL : b i ∈ Left := by
                  refine ⟨hP_sub i (P i).end_mem_support,
                    hlast_eq ▸ havoid_suf _ hlast_lt (by omega) le_rfl, u, huA, huW, huS, ?_⟩
                  have hsub_eq : (⟨(P i).support[idx + 1]'hidx, hP_sub i (List.getElem_mem _),
                      havoid_suf (idx + 1) hidx le_rfl (by omega)⟩ :
                      ↥((Vfin : Set V) \ (S : Set V))) = ⟨p.1, hpW', hpS'⟩ := Subtype.ext hp_eq
                  have hsub_end : (⟨(P i).support[(P i).support.length - 1]'hlast_lt,
                      hP_sub i (List.getElem_mem _), havoid_suf _ hlast_lt (by omega) le_rfl⟩ :
                      ↥((Vfin : Set V) \ (S : Set V))) =
                      ⟨b i, hP_sub i (P i).end_mem_support,
                        hlast_eq ▸ havoid_suf _ hlast_lt (by omega) le_rfl⟩ := Subtype.ext hlast_eq
                  exact hru.trans ((hsub_eq ▸ hreach_b).trans (hsub_end ▸ .refl _))
                exact (hLeft_not_B hbL (hb i)).elim
              · rcases hGp with hpL | hpS
                · exact hLeft_step hpL hqW (by simpa using hqS)
                    (isPathEdge_adj ⟨idx, hidx, hq_eq, hp_eq⟩).symm
                · have hp_pick : p.1 = pick i := hS_unique i (hp_eq ▸ List.getElem_mem _) hpS
                  have h0_lt : 0 < (P i).support.length :=
                    List.length_pos_of_ne_nil (P i).support_ne_nil
                  have h0_eq : (P i).support[0]'h0_lt = a i := by
                    rw [← List.head_eq_getElem (P i).support_ne_nil, Walk.head_support]
                  have havoid_pre : ∀ t : ℕ, (ht : t < (P i).support.length) →
                      0 ≤ t → t ≤ idx → (P i).support[t]'ht ∉ (S : Set V) := by
                    intro t ht _ h2 htS
                    have ht_pick := hS_unique i (List.getElem_mem _) (Finset.mem_coe.mp htS)
                    have heq_idx := (List.Nodup.getElem_inj_iff hnodup).mp
                      (hp_eq.trans (hp_pick.trans ht_pick.symm))
                    omega
                  have hreach_q := reachable_induce_sdiff_of_getElem (P i) (fun z hz ↦ hP_sub i hz)
                    h0_lt hidx_lt (Nat.zero_le _) havoid_pre
                  refine ⟨hqW, by simpa using hqS, a i, ha i, hP_sub i (P i).start_mem_support,
                    h0_eq ▸ havoid_pre 0 h0_lt le_rfl (Nat.zero_le _), ?_⟩
                  have hsub0 : (⟨(P i).support[0]'h0_lt, hP_sub i (List.getElem_mem _),
                      havoid_pre 0 h0_lt le_rfl (Nat.zero_le _)⟩ :
                      ↥((Vfin : Set V) \ (S : Set V))) =
                      ⟨a i, hP_sub i (P i).start_mem_support,
                        h0_eq ▸ havoid_pre 0 h0_lt le_rfl (Nat.zero_le _)⟩ := Subtype.ext h0_eq
                  have hsubq : (⟨(P i).support[idx]'hidx_lt, hP_sub i (List.getElem_mem _),
                      havoid_pre idx hidx_lt (Nat.zero_le _) le_rfl⟩ :
                      ↥((Vfin : Set V) \ (S : Set V))) =
                      ⟨q.1, hqW, by simpa using hqS⟩ := Subtype.ext hq_eq
                  exact hsub0 ▸ hsubq ▸ hreach_q
          have hx₀_notS : x₀ ∉ (S : Set V) := fun hS ↦ hx₀U (hS_sub_U (Finset.mem_coe.mp hS))
          have hGstart : Good (x₀, false) := by
            simp only [Good, ↓reduceIte]
            exact .inl ⟨hl_sub hl.head_mem, hx₀_notS, x₀, hx₀A, hl_sub hl.head_mem, hx₀_notS,
              .refl _⟩
          have hGend : Good (y₀, true) := hl.invariant hGood_step hGstart
          simp only [Good, Bool.true_eq_false, ↓reduceIte] at hGend
          exact hLeft_not_B hGend hy₀B
        obtain ⟨a', b', P', ha', hb', hP', hint', hdisj'⟩ :=
          (Gf.forall_exists_walk_iff_exists_paths Af Bf (k + 1)).mp hno_sep
        let ι : Gf →g G := { toFun := Subtype.val, map_rel' := id }
        left
        refine ⟨fun i ↦ (a' i).val, fun i ↦ (b' i).val, fun i ↦ (P' i).map ι,
          fun i ↦ (Finset.mem_filter.mp (ha' i)).2,
          fun i ↦ (Finset.mem_filter.mp (hb' i)).2,
          fun i ↦ (hP' i).map Subtype.val_injective,
          fun i v hv hva hvb ↦ ?_,
          fun i j hij ↦ ?_⟩
        · rw [Walk.support_map] at hv
          obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hv
          have hne1 : z ≠ a' i := fun h ↦ hva (congrArg Subtype.val h)
          have hne2 : z ≠ b' i := fun h ↦ hvb (congrArg Subtype.val h)
          have ⟨hnotA, hnotB⟩ := hint' i z hz hne1 hne2
          exact ⟨fun hA ↦ hnotA (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA⟩),
            fun hB ↦ hnotB (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB⟩)⟩
        · dsimp only
          rw [List.disjoint_left]
          intro v hv1 hv2
          rw [Walk.support_map] at hv1 hv2
          obtain ⟨z1, hz1, rfl⟩ := List.mem_map.mp hv1
          obtain ⟨z2, hz2, heq⟩ := List.mem_map.mp hv2
          exact List.disjoint_left.mp (hdisj' hij) hz1 (Subtype.ext heq.symm ▸ hz2)
      · -- Case 2: No augmenting path reaches `B \ U`; construct a separator `S` of size `≤ k`.
        push Not at haug
        have hReach_step : ∀ {p q : V × Bool}, p ∈ Reach → ResRel P p q → q ∈ Reach := by
          rintro p q ⟨x, hxA, hxU, l, hl⟩ hpq
          obtain ⟨l', hl'⟩ := hl.append_step hpq
          exact ⟨x, hxA, hxU, l', hl'⟩
        have hReach_true_inU : ∀ {z : V}, z ∈ U → (z, true) ∈ Reach →
            ∃ w : V, (w, false) ∈ Reach ∧ ∃ i : Fin k, IsPathEdge (P i) z w := by
          rintro z hzU ⟨x, hxA, hxU, l, hl⟩
          have hne : (x, false) ≠ (z, true) := by simp
          obtain ⟨p, lp, hlp, hpz⟩ := hl.last_step hne
          rcases hpz with ⟨_, _, h1, hpU⟩ | ⟨_, hq2, _, _⟩ | ⟨_, hq2, _, _⟩ | ⟨hp2, _, i, hedge⟩
          · exact (hpU (h1 ▸ hzU)).elim
          · simp at hq2
          · simp at hq2
          · refine ⟨p.1, ⟨x, hxA, hxU, lp, ?_⟩, i, hedge⟩
            rwa [show p = (p.1, false) from Prod.ext rfl hp2] at hlp
        have hstep_back : ∀ (i : Fin k) (j : ℕ) (hj : j + 1 < (P i).support.length),
            ((P i).support[j + 1]'hj, false) ∈ Reach →
            ((P i).support[j]'(Nat.lt_of_succ_lt hj), true) ∈ Reach ∧
            ((P i).support[j]'(Nat.lt_of_succ_lt hj), false) ∈ Reach := by
          intro i j hj hnext
          have htrue : ((P i).support[j]'(Nat.lt_of_succ_lt hj), true) ∈ Reach :=
            hReach_step hnext (.inr (.inr (.inr ⟨rfl, rfl, i, j, hj, rfl, rfl⟩)))
          have hfalse : ((P i).support[j]'(Nat.lt_of_succ_lt hj), false) ∈ Reach :=
            hReach_step htrue
              (.inr (.inl ⟨rfl, rfl, rfl, Set.mem_iUnion.mpr ⟨i, List.getElem_mem _⟩⟩))
          exact ⟨htrue, hfalse⟩
        have hdown : ∀ (i : Fin k) (j₁ j₂ : ℕ) (h₁ : j₁ < (P i).support.length)
            (h₂ : j₂ < (P i).support.length), j₁ ≤ j₂ →
            ((P i).support[j₂]'h₂, false) ∈ Reach →
            ((P i).support[j₁]'h₁, false) ∈ Reach := by
          intro i j₁ j₂ h₁ h₂ hle
          obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
          induction d with
          | zero => intro h; exact h
          | succ d ih =>
            intro hnext
            exact ih (Nat.lt_of_succ_lt h₂) (Nat.le_add_right j₁ d)
              (hstep_back i (j₁ + d) h₂ hnext).2
        have hlen_pos : ∀ i : Fin k, 0 < (P i).support.length := fun i ↦
          List.length_pos_of_ne_nil (P i).support_ne_nil
        let reachFin : ∀ i : Fin k, Finset (Fin (P i).support.length) := fun i ↦
          Finset.univ.filter fun j : Fin (P i).support.length ↦
            ((P i).support[j.val]'j.isLt, false) ∈ Reach
        let cutFin : ∀ i : Fin k, Fin (P i).support.length := fun i ↦
          if h : (reachFin i).Nonempty then (reachFin i).max' h else ⟨0, hlen_pos i⟩
        let s : Fin k → V := fun i ↦ (P i).support[(cutFin i).val]'(cutFin i).isLt
        let S : Finset V := Finset.univ.image s
        have hScard : S.card < k + 1 := by
          have h1 : S.card ≤ k := (Finset.card_image_le).trans (by simp)
          omega
        have hreach_le_cut : ∀ (i : Fin k) (j : ℕ) (hj : j < (P i).support.length),
            ((P i).support[j]'hj, false) ∈ Reach → j ≤ (cutFin i).val := by
          intro i j hj hR
          have hjmem : (⟨j, hj⟩ : Fin (P i).support.length) ∈ reachFin i :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hR⟩
          have hne : (reachFin i).Nonempty := ⟨⟨j, hj⟩, hjmem⟩
          have hcut_eq : cutFin i = (reachFin i).max' hne := by
            dsimp only [cutFin]; exact dite_eq_left hne
          rw [hcut_eq]
          exact Finset.le_max' (reachFin i) ⟨j, hj⟩ hjmem
        have hlt_cut_true : ∀ (i : Fin k) (j : ℕ) (hj : j < (P i).support.length),
            j < (cutFin i).val → ((P i).support[j]'hj, true) ∈ Reach := by
          intro i j hj hlt
          have hne : (reachFin i).Nonempty := by
            by_contra hno
            have hcut_eq : cutFin i = ⟨0, hlen_pos i⟩ := by
              dsimp only [cutFin]; exact dite_eq_right hno
            simp [hcut_eq] at hlt
          have hcut_mem : cutFin i ∈ reachFin i := by
            have hcut_eq : cutFin i = (reachFin i).max' hne := by
              dsimp only [cutFin]; exact dite_eq_left hne
            rw [hcut_eq]
            exact Finset.max'_mem (reachFin i) hne
          have hcut_R : ((P i).support[(cutFin i).val]'(cutFin i).isLt, false) ∈ Reach :=
            (Finset.mem_filter.mp hcut_mem).2
          have hj1 : j + 1 < (P i).support.length := by have := (cutFin i).isLt; omega
          have hj1_R : ((P i).support[j + 1]'hj1, false) ∈ Reach :=
            hdown i (j + 1) (cutFin i).val hj1 (cutFin i).isLt hlt hcut_R
          exact (hstep_back i j hj1 hj1_R).1
        have hfalse_notS_true : ∀ {y : V}, y ∉ S → (y, false) ∈ Reach → (y, true) ∈ Reach := by
          intro y hyS hyF
          by_cases hyU : y ∈ U
          · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hyU
            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hi
            have hle : j ≤ (cutFin i).val := hreach_le_cut i j hj hyF
            have hne : j ≠ (cutFin i).val := fun hjeq ↦
              hyS (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, by simp [s, hjeq]⟩)
            exact hlt_cut_true i j hj (Nat.lt_of_le_of_ne hle hne)
          · exact hReach_step hyF (.inl ⟨rfl, rfl, rfl, hyU⟩)
        have hwalk_step : ∀ {x y : V}, (x, true) ∈ Reach → y ∉ S → G.Adj x y →
            (y, true) ∈ Reach := by
          intro x y hxT hyS hxy
          by_cases hedge : ∃ i : Fin k, IsPathEdge (P i) x y
          · obtain ⟨i, idx, hidx, hx_eq, hy_eq⟩ := hedge
            have hxU : x ∈ U := Set.mem_iUnion.mpr ⟨i, hx_eq ▸ List.getElem_mem _⟩
            obtain ⟨w, hwF, i', idx', hidx', hx_eq', hw_eq'⟩ := hReach_true_inU hxU hxT
            have hii' : i' = i := by
              by_contra hne
              exact List.disjoint_left.mp (hdisj hne)
                (hx_eq' ▸ List.getElem_mem _) (hx_eq ▸ List.getElem_mem _)
            subst hii'
            have hidx_eq : idx' = idx :=
              (List.Nodup.getElem_inj_iff (hP i').support_nodup).mp (hx_eq'.trans hx_eq.symm)
            subst hidx_eq
            have hwy : w = y := hw_eq'.symm.trans hy_eq
            exact hfalse_notS_true hyS (hwy ▸ hwF)
          · exact hfalse_notS_true hyS
              (hReach_step hxT (.inr (.inr (.inl ⟨rfl, rfl, hxy, hedge⟩))))
        have hwalk_prop : ∀ {x y : V} (q : G.Walk x y),
            (x, true) ∈ Reach → (∀ z ∈ q.support, z ∉ S) → (y, true) ∈ Reach := by
          intro x y q
          induction q with
          | nil => intro hx _; exact hx
          | cons hadj rest ih =>
            intro hx havoid
            have hyS : _ ∉ S := havoid _ (List.mem_cons_of_mem _ rest.start_mem_support)
            have hyT := hwalk_step hx hyS hadj
            exact ih hyT fun z hz ↦ havoid z (List.mem_cons_of_mem _ hz)
        right
        refine ⟨S, hScard, fun u v huA hvB p ↦ ?_⟩
        by_contra hnoS
        push Not at hnoS
        have hu_true : (u, true) ∈ Reach := by
          by_cases huU : u ∈ U
          · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp huU
            have hu_eq : u = a i := by
              by_contra hne
              have hub : u ≠ b i := fun heq ↦
                Set.disjoint_left.mp hAB huA (heq ▸ hb i)
              exact (hint i u hi hne hub).1 huA
            have h0_eq : (P i).support[0]'(hlen_pos i) = a i := by
              rw [← List.head_eq_getElem (P i).support_ne_nil, Walk.head_support]
            have hcut_ne0 : (cutFin i).val ≠ 0 := fun h0 ↦
              hnoS u p.start_mem_support (Finset.mem_image.mpr
                ⟨i, Finset.mem_univ _, by simp [s, h0, h0_eq, hu_eq]⟩)
            have h0T := hlt_cut_true i 0 (hlen_pos i) (Nat.pos_of_ne_zero hcut_ne0)
            rwa [h0_eq, ← hu_eq] at h0T
          · exact hReach_step ⟨u, huA, huU, [(u, false)], .nil _⟩ (.inl ⟨rfl, rfl, rfl, huU⟩)
        have hv_true : (v, true) ∈ Reach := hwalk_prop p hu_true hnoS
        by_cases hvU : v ∈ U
        · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hvU
          have hv_eq : v = b i := by
            by_contra hne
            have hva : v ≠ a i := fun heq ↦
              Set.disjoint_left.mp hAB (heq ▸ ha i) hvB
            exact (hint i v hi hva hne).2 hvB
          obtain ⟨w, -, i', idx, hidx, hv_eq', -⟩ := hReach_true_inU hvU hv_true
          have hii' : i' = i := by
            by_contra hne
            exact List.disjoint_left.mp (hdisj hne)
              (hv_eq' ▸ List.getElem_mem _) hi
          subst hii'
          have hlast_lt : (P i').support.length - 1 < (P i').support.length := by
            have := hlen_pos i'; omega
          have hlast_eq : (P i').support[(P i').support.length - 1]'hlast_lt = b i' := by
            rw [← List.getLast_eq_getElem (P i').support_ne_nil, Walk.getLast_support]
          have hidx_eq : idx = (P i').support.length - 1 :=
            (List.Nodup.getElem_inj_iff (hP i').support_nodup).mp
              (hv_eq'.trans (hv_eq.trans hlast_eq.symm))
          omega
        · exact haug v hvB hvU hv_true
    · exact .inr ⟨S, Nat.lt_succ_of_lt hScard, hSsep⟩

/-- **Infinite-graph finite-order set-to-set Menger's theorem**: on any simple graph `G` (without
any finiteness assumption), for any subsets `A B : Set V` and `k : ℕ`, either `G` contains `k`
pairwise vertex-disjoint simple paths from `A` to `B` whose internal vertices avoid `A ∪ B`, or
there exists a finite vertex set `S : Finset V` with `S.card < k` meeting every walk from `A` to
`B`. -/
theorem exists_disjoint_paths_or_separator_lt (G : SimpleGraph V) (A B : Set V) (k : ℕ) :
    (∃ (a b : Fin k → V) (P : ∀ i : Fin k, G.Walk (a i) (b i)),
      (∀ i, a i ∈ A) ∧ (∀ i, b i ∈ B) ∧ (∀ i, (P i).IsPath) ∧
      (∀ i, ∀ v ∈ (P i).support, v ≠ a i → v ≠ b i → v ∉ A ∧ v ∉ B) ∧
      Pairwise (fun i j ↦ (P i).support.Disjoint (P j).support)) ∨
    (∃ S : Finset V, S.card < k ∧
      ∀ ⦃u v : V⦄, u ∈ A → v ∈ B → ∀ p : G.Walk u v, ∃ z ∈ p.support, z ∈ S) := by
  classical
  let I : Set V := A ∩ B
  by_cases hI : (k : ENat) ≤ I.encard
  · have hex : ∃ F : Finset V, (F : Set V) ⊆ I ∧ F.card = k := by
      by_cases hfin : I.Finite
      · have hk : k ≤ hfin.toFinset.card := by
          rw [hfin.encard_eq_coe_toFinset_card] at hI
          exact Nat.cast_le.mp hI
        obtain ⟨F, hFsub, hFcard⟩ := Finset.exists_subset_card_eq hk
        exact ⟨F, fun x hx ↦ hfin.mem_toFinset.mp (hFsub hx), hFcard⟩
      · exact Set.Infinite.exists_subset_card_eq hfin k
    obtain ⟨F, hFsub, hFcard⟩ := hex
    let e : Fin k ≃ F := (Fintype.equivFinOfCardEq (by simp [hFcard])).symm
    left
    refine ⟨fun i ↦ (e i).val, fun i ↦ (e i).val, fun _ ↦ .nil,
      fun i ↦ (hFsub (e i).property).1, fun i ↦ (hFsub (e i).property).2, fun _ ↦ Walk.IsPath.nil,
      fun i v hv hva _ ↦ (hva (List.mem_singleton.mp hv)).elim,
      fun i j hij ↦ ?_⟩
    dsimp only
    rw [List.disjoint_left]
    intro v hv1 hv2
    have h1 : v = (e i).val := List.mem_singleton.mp hv1
    have h2 : v = (e j).val := List.mem_singleton.mp hv2
    exact hij (e.injective (Subtype.ext (h1.symm.trans h2)))
  · have hIlt : I.encard < (k : ENat) := lt_of_not_ge hI
    have hIfin : I.Finite := Set.encard_lt_top_iff.mp (lt_of_lt_of_le hIlt le_top)
    let Ifin : Finset V := hIfin.toFinset
    have hm : Ifin.card < k := by
      rw [hIfin.encard_eq_coe_toFinset_card] at hIlt
      exact Nat.cast_lt.mp hIlt
    let G' : SimpleGraph (Iᶜ : Set V) := G.induce Iᶜ
    let A' : Set (Iᶜ : Set V) := {x | x.val ∈ A \ B}
    let B' : Set (Iᶜ : Set V) := {x | x.val ∈ B \ A}
    have hAB' : Disjoint A' B' := Set.disjoint_left.mpr fun x hxA hxB ↦ hxA.2 hxB.1
    rcases exists_disjoint_paths_or_separator_lt_of_disjoint G' A' B' hAB' (k - Ifin.card) with
      ⟨a', b', P', ha', hb', hP', hint', hdisj'⟩ | ⟨S', hS'card, hS'sep⟩
    · let ι : G' →g G := { toFun := Subtype.val, map_rel' := id }
      let eI : Fin Ifin.card ≃ Ifin := (Fintype.equivFinOfCardEq (by simp)).symm
      let a0 : Fin Ifin.card ⊕ Fin (k - Ifin.card) → V :=
        Sum.elim (fun j ↦ (eI j).val) (fun j ↦ (a' j).val)
      let b0 : Fin Ifin.card ⊕ Fin (k - Ifin.card) → V :=
        Sum.elim (fun j ↦ (eI j).val) (fun j ↦ (b' j).val)
      let P0 : ∀ s : Fin Ifin.card ⊕ Fin (k - Ifin.card), G.Walk (a0 s) (b0 s)
        | .inl _ => .nil
        | .inr j => (P' j).map ι
      have ha0 : ∀ s, a0 s ∈ A := by
        rintro (j | j)
        · exact (hIfin.mem_toFinset.mp (eI j).property).1
        · exact (ha' j).1
      have hb0 : ∀ s, b0 s ∈ B := by
        rintro (j | j)
        · exact (hIfin.mem_toFinset.mp (eI j).property).2
        · exact (hb' j).1
      have hP0 : ∀ s, (P0 s).IsPath := by
        rintro (j | j)
        · exact Walk.IsPath.nil
        · exact (hP' j).map Subtype.val_injective
      have hint0 : ∀ s, ∀ v ∈ (P0 s).support, v ≠ a0 s → v ≠ b0 s → v ∉ A ∧ v ∉ B := by
        rintro (j | j) v hv hva hvb
        · exact (hva (List.mem_singleton.mp hv)).elim
        · change v ∈ ((P' j).map ι).support at hv
          rw [Walk.support_map] at hv
          obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hv
          have hne1 : z ≠ a' j := fun h ↦ hva (congrArg Subtype.val h)
          have hne2 : z ≠ b' j := fun h ↦ hvb (congrArg Subtype.val h)
          have ⟨hnotA', hnotB'⟩ := hint' j z hz hne1 hne2
          have hnotI : ¬ (z.val ∈ A ∧ z.val ∈ B) := z.property
          exact ⟨fun hzA ↦ hnotA' ⟨hzA, fun hzB ↦ hnotI ⟨hzA, hzB⟩⟩,
            fun hzB ↦ hnotB' ⟨hzB, fun hzA ↦ hnotI ⟨hzA, hzB⟩⟩⟩
      have hdisj0 : Pairwise (fun s t ↦ (P0 s).support.Disjoint (P0 t).support) := by
        rintro (j₁ | j₁) (j₂ | j₂) hne
        · dsimp only [P0]; rw [List.disjoint_left]; intro v hv1 hv2
          have h1 : v = (eI j₁).val := List.mem_singleton.mp hv1
          have h2 : v = (eI j₂).val := List.mem_singleton.mp hv2
          exact hne (congrArg Sum.inl (eI.injective (Subtype.ext (h1.symm.trans h2))))
        · dsimp only [P0]; rw [List.disjoint_left]; intro v hv1 hv2
          have h1 : v = (eI j₁).val := List.mem_singleton.mp hv1
          change v ∈ ((P' j₂).map ι).support at hv2
          rw [Walk.support_map] at hv2
          obtain ⟨z, -, rfl⟩ := List.mem_map.mp hv2
          have hz : z.val = (eI j₁).val := h1
          exact z.property (hIfin.mem_toFinset.mp (hz ▸ (eI j₁).property))
        · dsimp only [P0]; rw [List.disjoint_left]; intro v hv1 hv2
          have h2 : v = (eI j₂).val := List.mem_singleton.mp hv2
          change v ∈ ((P' j₁).map ι).support at hv1
          rw [Walk.support_map] at hv1
          obtain ⟨z, -, rfl⟩ := List.mem_map.mp hv1
          have hz : z.val = (eI j₂).val := h2
          exact z.property (hIfin.mem_toFinset.mp (hz ▸ (eI j₂).property))
        · dsimp only [P0]; rw [List.disjoint_left]; intro v hv1 hv2
          change v ∈ ((P' j₁).map ι).support at hv1
          change v ∈ ((P' j₂).map ι).support at hv2
          rw [Walk.support_map] at hv1 hv2
          obtain ⟨z1, hz1, rfl⟩ := List.mem_map.mp hv1
          obtain ⟨z2, hz2, heq⟩ := List.mem_map.mp hv2
          have hneq : j₁ ≠ j₂ := fun h ↦ hne (congrArg Sum.inr h)
          exact List.disjoint_left.mp (hdisj' hneq) hz1 (Subtype.ext heq.symm ▸ hz2)
      let split : Fin k ≃ Fin Ifin.card ⊕ Fin (k - Ifin.card) :=
        (finCongr (Nat.add_sub_of_le (Nat.le_of_lt hm)).symm).trans finSumFinEquiv.symm
      left
      exact ⟨fun i ↦ a0 (split i), fun i ↦ b0 (split i), fun i ↦ P0 (split i),
        fun i ↦ ha0 (split i), fun i ↦ hb0 (split i), fun i ↦ hP0 (split i),
        fun i ↦ hint0 (split i), fun i j hij ↦ hdisj0 (split.injective.ne hij)⟩
    · right
      let S : Finset V := Ifin ∪ S'.image Subtype.val
      refine ⟨S, ?_, fun u v huA hvB p ↦ ?_⟩
      · have h1 : S.card ≤ Ifin.card + (S'.image Subtype.val).card := Finset.card_union_le _ _
        have h2 : (S'.image Subtype.val).card ≤ S'.card := Finset.card_image_le
        omega
      · by_cases hhit : ∃ z ∈ p.support, z ∈ Ifin
        · obtain ⟨z, hz, hzI⟩ := hhit
          exact ⟨z, hz, Finset.mem_union_left _ hzI⟩
        · push Not at hhit
          have hpI : ∀ z ∈ p.support, z ∈ (Iᶜ : Set V) := fun z hz hI ↦
            hhit z hz (hIfin.mem_toFinset.mpr hI)
          let p' := liftWalkInduce p hpI
          have huA' : (⟨u, hpI u p.start_mem_support⟩ : (Iᶜ : Set V)) ∈ A' :=
            ⟨huA, fun huB ↦ hpI u p.start_mem_support ⟨huA, huB⟩⟩
          have hvB' : (⟨v, hpI v p.end_mem_support⟩ : (Iᶜ : Set V)) ∈ B' :=
            ⟨hvB, fun hvA ↦ hpI v p.end_mem_support ⟨hvA, hvB⟩⟩
          obtain ⟨z, hz, hzS'⟩ := hS'sep huA' hvB' p'
          exact ⟨z.val, (mem_support_liftWalkInduce p hpI).mp hz,
            Finset.mem_union_right _ (Finset.mem_image_of_mem Subtype.val hzS')⟩

end InfiniteMenger

section LocallyFiniteAndQuasiTransitive

variable {V : Type*}

/-- In a locally finite graph, the union of neighbor sets of a finite vertex set is finite. -/
theorem finite_biUnion_neighborSet_of_locallyFinite (G : SimpleGraph V) [G.LocallyFinite]
    {F : Set V} (hF : F.Finite) : (⋃ v ∈ F, G.neighborSet v).Finite :=
  hF.biUnion fun v _ ↦ Set.toFinite (G.neighborSet v)

/-- In a locally finite graph, the set of vertices reachable from a finite set `F` by a walk of
length `≤ R` is finite. -/
theorem finite_walk_ball_of_locallyFinite (G : SimpleGraph V) [G.LocallyFinite]
    {F : Set V} (hF : F.Finite) (R : ℕ) :
    {v : V | ∃ u ∈ F, ∃ w : G.Walk u v, w.length ≤ R}.Finite := by
  induction R with
  | zero =>
    refine hF.subset ?_
    rintro v ⟨u, hu, w, hlen⟩
    cases w with
    | nil => exact hu
    | cons _ _ => simp at hlen
  | succ R ih =>
    let B : Set V := {v : V | ∃ u ∈ F, ∃ w : G.Walk u v, w.length ≤ R}
    have hsub : {v : V | ∃ u ∈ F, ∃ w : G.Walk u v, w.length ≤ R + 1} ⊆
        B ∪ ⋃ x ∈ B, G.neighborSet x := by
      rintro v ⟨u, hu, w, hlen⟩
      by_cases h0 : w.length = 0
      · left; exact ⟨u, hu, w, by omega⟩
      · right
        have hpos : 0 < w.length := Nat.pos_of_ne_zero h0
        have hrev_pos : 0 < w.reverse.length := by simpa using hpos
        cases hr : w.reverse with
        | nil => rw [hr] at hrev_pos; simp at hrev_pos
        | @cons _ x _ hadj q =>
          have hqlen : q.length ≤ R := by
            have := congrArg Walk.length hr
            simp at this; omega
          refine Set.mem_iUnion₂.mpr ⟨x, ⟨u, hu, q.reverse, by simpa using hqlen⟩, hadj.symm⟩
    exact (ih.union (finite_biUnion_neighborSet_of_locallyFinite G ih)).subset hsub

/-- In a connected quasi-transitive graph, there is a uniform walk-distance bound `D` such that
every vertex lies within walk-distance `≤ D` of the `Aut(G)`-orbit of any base vertex `v₀`. -/
theorem exists_walk_aut_le_of_isQuasiTransitive (G : SimpleGraph V)
    (hconn : G.Connected) (hqt : G.IsQuasiTransitive) (v₀ : V) :
    ∃ D : ℕ, ∀ v : V, ∃ γ : G ≃g G, ∃ w : G.Walk v (γ v₀), w.length ≤ D := by
  classical
  let Q := MulAction.orbitRel.Quotient (G ≃g G) V
  have hQfin : Finite Q := hqt
  let _ : Fintype Q := Fintype.ofFinite Q
  let rep : Q → V := fun q ↦ q.out
  let walkToBase : ∀ q : Q, G.Walk (rep q) v₀ := fun q ↦ (hconn (rep q) v₀).some
  let D : ℕ := Finset.univ.sup fun q : Q ↦ (walkToBase q).length
  refine ⟨D, fun v ↦ ?_⟩
  let q : Q := Quotient.mk _ v
  have hrel : (MulAction.orbitRel (G ≃g G) V) (rep q) v := Quotient.mk_out v
  obtain ⟨γ, hγ⟩ := hrel
  have hγ_eq : γ.symm (rep q) = v := by
    have h1 : γ v = rep q := hγ
    rw [← h1, γ.symm_apply_apply]
  let w0 : G.Walk (γ.symm (rep q)) (γ.symm v₀) := (walkToBase q).map γ.symm.toHom
  let w : G.Walk v (γ.symm v₀) := w0.copy hγ_eq rfl
  refine ⟨γ.symm, w, ?_⟩
  have hlen : w.length = (walkToBase q).length := by
    simp [w, w0]
  rw [hlen]
  exact Finset.le_sup (f := fun q : Q ↦ (walkToBase q).length) (Finset.mem_univ q)

end LocallyFiniteAndQuasiTransitive

section RelativeQuasiFourConnected

variable {W : Type*}

/-- Relative quasi-4-connectivity 4-path linkage: if every `≤ 3`-separation `(A, B)` of `H` with
`C ⊆ B` has `|A \ B| ≤ 1`, then for any two distinct vertices `u, v ∉ C`, there exist `4` pairwise
vertex-disjoint simple paths in `H` avoiding `{u, v}` from `(N_H(u) ∪ N_H(v)) \ {u, v}` to `C`. -/
theorem exists_four_paths_of_relQuasiFourConnected (H : SimpleGraph W) (C : Set W)
    (hrel : ∀ ⦃A B : Set W⦄, H.IsSeparation A B → C ⊆ B → (A ∩ B).encard ≤ 3 →
      (A \ B).Subsingleton)
    {u v : W} (huv : u ≠ v) (huC : u ∉ C) (hvC : v ∉ C) :
    ∃ (a b : Fin 4 → W) (P : ∀ i : Fin 4, H.Walk (a i) (b i)),
      (∀ i, a i ∈ (H.neighborSet u ∪ H.neighborSet v) \ ({u, v} : Set W)) ∧
      (∀ i, b i ∈ C) ∧
      (∀ i, (P i).IsPath) ∧
      (∀ i, ∀ z ∈ (P i).support, z ≠ u ∧ z ≠ v) ∧
      Pairwise (fun i j ↦ (P i).support.Disjoint (P j).support) := by
  classical
  let U : Set W := ({u, v} : Set W)ᶜ
  let H' : SimpleGraph U := H.induce U
  let A₀ : Set W := (H.neighborSet u ∪ H.neighborSet v) \ ({u, v} : Set W)
  let A' : Set U := {x | x.val ∈ A₀}
  let B' : Set U := {x | x.val ∈ C}
  rcases exists_disjoint_paths_or_separator_lt H' A' B' 4 with
    ⟨a', b', P', ha', hb', hP', _, hdisj'⟩ | ⟨S', hS'card, hS'sep⟩
  · let ι : H' →g H := { toFun := Subtype.val, map_rel' := id }
    refine ⟨fun i ↦ (a' i).val, fun i ↦ (b' i).val, fun i ↦ (P' i).map ι,
      fun i ↦ ha' i, fun i ↦ hb' i,
      fun i ↦ (hP' i).map Subtype.val_injective,
      fun i z hz ↦ ?_,
      fun i j hij ↦ ?_⟩
    · rw [Walk.support_map] at hz
      obtain ⟨x, -, rfl⟩ := List.mem_map.mp hz
      exact ⟨fun h ↦ x.property (.inl h), fun h ↦ x.property (.inr h)⟩
    · dsimp only
      rw [List.disjoint_left]
      intro z hz1 hz2
      rw [Walk.support_map] at hz1 hz2
      obtain ⟨x1, hx1, rfl⟩ := List.mem_map.mp hz1
      obtain ⟨x2, hx2, heq⟩ := List.mem_map.mp hz2
      exact List.disjoint_left.mp (hdisj' hij) hx1 (Subtype.ext heq.symm ▸ hx2)
  · exfalso
    let S : Finset W := S'.image Subtype.val
    have hScard : S.card ≤ 3 := by
      have h1 : S.card ≤ S'.card := Finset.card_image_le
      omega
    have huS : u ∉ (S : Set W) := by
      intro h; obtain ⟨x, -, hx⟩ := Finset.mem_image.mp (Finset.mem_coe.mp h)
      exact x.property (.inl hx)
    have hvS : v ∉ (S : Set W) := by
      intro h; obtain ⟨x, -, hx⟩ := Finset.mem_image.mp (Finset.mem_coe.mp h)
      exact x.property (.inr hx)
    let R : Set W := {w | w ∉ (S : Set W) ∧
      ((∃ p : H.Walk u w, ∀ z ∈ p.support, z ∉ (S : Set W)) ∨
       (∃ p : H.Walk v w, ∀ z ∈ p.support, z ∉ (S : Set W)))}
    let A : Set W := R ∪ (S : Set W)
    let B : Set W := Rᶜ
    have hsep : H.IsSeparation A B := by
      refine ⟨?_, fun x hx y hy hxy ↦ ?_⟩
      · ext z; simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_univ, iff_true, A, B]
        tauto
      · have hxR : x ∈ R := by
          rcases hx.1 with h | h
          · exact h
          · exact (hx.2 (fun hR ↦ hR.1 h)).elim
        have hyS : y ∉ (S : Set W) := fun hyS ↦ hy.2 (.inr hyS)
        have hyR : y ∈ R := by
          refine ⟨hyS, ?_⟩
          rcases hxR.2 with ⟨p, hp⟩ | ⟨p, hp⟩
          · left
            refine ⟨p.concat hxy, fun z hz ↦ ?_⟩
            simp only [Walk.support_concat, List.mem_append, List.mem_singleton] at hz
            rcases hz with hz | rfl
            · exact hp z hz
            · exact hyS
          · right
            refine ⟨p.concat hxy, fun z hz ↦ ?_⟩
            simp only [Walk.support_concat, List.mem_append, List.mem_singleton] at hz
            rcases hz with hz | rfl
            · exact hp z hz
            · exact hyS
        exact hy.1 hyR
    have hAB_eq : A ∩ B = (S : Set W) := by
      ext z
      simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_compl_iff, A, B]
      constructor
      · rintro ⟨hR | hS, hnR⟩
        · exact (hnR hR).elim
        · exact hS
      · intro hS
        exact ⟨.inr hS, fun hR ↦ hR.1 hS⟩
    have hAB_card : (A ∩ B).encard ≤ 3 := by
      rw [hAB_eq, Set.encard_coe_eq_coe_finsetCard]
      exact_mod_cast hScard
    have hno_walk_to_C : ∀ {s w : W}, (s = u ∨ s = v) → w ∈ C →
        ∀ p : H.Walk s w, (∀ z ∈ p.support, z ∉ (S : Set W)) → False := by
      intro s w hs hwC p hpS
      suffices ∀ (n : ℕ) {s' : W} (hs' : s' = u ∨ s' = v) (q : H.Walk s' w),
          q.length ≤ n → (∀ z ∈ q.support, z ∉ (S : Set W)) → False from
        this p.length hs p le_rfl hpS
      intro n
      induction n with
      | zero =>
        intro s' hs' q hqlen _
        cases q with
        | nil => rcases hs' with rfl | rfl <;> contradiction
        | cons _ _ => simp at hqlen
      | succ n ih =>
        intro s' hs' q hqlen hqS
        cases q with
        | nil => rcases hs' with rfl | rfl <;> contradiction
        | @cons _ y _ hadj rest =>
          have hrest_len : rest.length ≤ n := by simp at hqlen; omega
          have hrestS : ∀ z ∈ rest.support, z ∉ (S : Set W) := fun z hz ↦
            hqS z (List.mem_cons_of_mem _ hz)
          by_cases hhit : ∃ z ∈ rest.support, z = u ∨ z = v
          · obtain ⟨z, hz, hzu⟩ := hhit
            let suf := rest.dropUntil z hz
            have hsuf_len : suf.length ≤ n :=
              (Walk.length_dropUntil_le_length rest hz).trans hrest_len
            have hsufS : ∀ t ∈ suf.support, t ∉ (S : Set W) := fun t ht ↦
              hrestS t (Walk.support_dropUntil_subset_support rest hz ht)
            exact ih hzu suf hsuf_len hsufS
          · push Not at hhit
            have hrestU : ∀ z ∈ rest.support, z ∈ U := fun z hz hmem ↦ by
              rcases hmem with rfl | rfl
              · exact (hhit z hz).1 rfl
              · exact (hhit z hz).2 rfl
            let q' := liftWalkInduce rest hrestU
            have hyA' : (⟨y, hrestU y rest.start_mem_support⟩ : U) ∈ A' := by
              refine ⟨?_, hrestU y rest.start_mem_support⟩
              rcases hs' with rfl | rfl
              · exact .inl hadj
              · exact .inr hadj
            have hwB' : (⟨w, hrestU w rest.end_mem_support⟩ : U) ∈ B' := hwC
            obtain ⟨z, hz, hzS'⟩ := hS'sep hyA' hwB' q'
            exact hrestS z.val ((mem_support_liftWalkInduce rest hrestU).mp hz)
              (Finset.mem_coe.mpr (Finset.mem_image_of_mem Subtype.val hzS'))
    have hCB : C ⊆ B := by
      intro w hwC hwR
      rcases hwR.2 with ⟨p, hp⟩ | ⟨p, hp⟩
      · exact hno_walk_to_C (.inl rfl) hwC p hp
      · exact hno_walk_to_C (.inr rfl) hwC p hp
    have huR : u ∈ R := ⟨huS, .inl ⟨.nil, fun z hz ↦ by
      rw [Walk.support_nil, List.mem_singleton] at hz; exact hz ▸ huS⟩⟩
    have hvR : v ∈ R := ⟨hvS, .inr ⟨.nil, fun z hz ↦ by
      rw [Walk.support_nil, List.mem_singleton] at hz; exact hz ▸ hvS⟩⟩
    have hsub := hrel hsep hCB hAB_card
    exact huv (hsub ⟨.inl huR, not_not.mpr huR⟩ ⟨.inl hvR, not_not.mpr hvR⟩)

end RelativeQuasiFourConnected

end SimpleGraph
