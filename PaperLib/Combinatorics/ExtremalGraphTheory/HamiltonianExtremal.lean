module

public import PaperLib.Combinatorics.SimpleGraph.Hamiltonian
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.Linarith

/-!
# Extremal Non-Hamiltonian Graphs and Hamiltonian Path Rigidity

This module introduces the canonical Hamiltonian-path predicate `SimpleGraph.HasHamiltonianPath`
and the apex-cone reduction `SimpleGraph.apexCone`, and establishes the classical extremal bounds
and rigidity characterizations for graphs without Hamiltonian cycles or Hamiltonian paths
(Ore, Erdős, Chvátal, Bollobás):

* Every non-Hamiltonian graph on $n \ge 3$ vertices has at most $\binom{n - 1}{2} + 1$ edges,
  with equality precisely for the clique $K_{n - 1}$ with a pendant vertex, together with the
  exceptional graph $K_2 \vee \overline{K_3}$ when $n = 5$.
* Every graph on $n \ge 2$ vertices without a Hamiltonian path has at most $\binom{n - 1}{2}$
  edges, with equality precisely for $K_{n - 1} \sqcup K_1$, together with the star $K_{1, 3}$
  when $n = 4$.
* The Turán extremal number of the spanning cycle is $\mathrm{ex}(n; C_n) = \binom{n - 1}{2} + 1$
  for all $n \ge 3$.

## Main declarations

* `SimpleGraph.HasHamiltonianPath`, `SimpleGraph.hasHamiltonianPath_def`,
  `SimpleGraph.HasHamiltonianPath.mono`, `SimpleGraph.Iso.hasHamiltonianPath_iff`,
  `SimpleGraph.IsHamiltonian.hasHamiltonianPath`, `SimpleGraph.hasHamiltonianPath_top`,
  `SimpleGraph.not_hasHamiltonianPath_bot`:
  canonical Hamiltonian-path predicate and basic API.
* `SimpleGraph.apexCone`, `SimpleGraph.apexCone_adj`, `SimpleGraph.degree_apexCone_some`,
  `SimpleGraph.degree_apexCone_none`, `SimpleGraph.card_edgeFinset_apexCone`,
  `SimpleGraph.hasHamiltonianPath_iff_apexCone_isHamiltonian`:
  apex-cone join $K_1 \vee G$ reducing Hamiltonian paths to Hamiltonian cycles.
* `SimpleGraph.not_isHamiltonian_of_neighbor_subset`: non-Hamiltonicity obstruction from an
  independent set whose neighborhood is contained in a set of smaller or equal size.
* `SimpleGraph.cliqueWithPendant`, `SimpleGraph.k2WithThreeIndep`,
  `SimpleGraph.cliqueDisjointSingleton`: extremal non-Hamiltonian and no-Hamiltonian-path graphs.
* `SimpleGraph.card_edgeFinset_le_of_not_isHamiltonian`,
  `SimpleGraph.not_isHamiltonian_and_card_edgeFinset_eq_iff`:
  extremal edge bound and rigidity characterization for non-Hamiltonian graphs.
* `SimpleGraph.card_edgeFinset_le_of_not_hasHamiltonianPath`,
  `SimpleGraph.not_hasHamiltonianPath_and_card_edgeFinset_eq_iff`:
  extremal edge bound and rigidity characterization for graphs without a Hamiltonian path.
* `SimpleGraph.extremalNumber_cycleGraph`: $\mathrm{ex}(n; C_n) = \binom{n - 1}{2} + 1$.

## Source correspondence

* `def:egt_has_hamiltonian_path`: `SimpleGraph.HasHamiltonianPath`,
  `SimpleGraph.hasHamiltonianPath_def`, `SimpleGraph.Iso.hasHamiltonianPath_iff`,
  `SimpleGraph.IsHamiltonian.hasHamiltonianPath`
* `lem:egt_apex_cone_hamiltonian`: `SimpleGraph.apexCone`,
  `SimpleGraph.hasHamiltonianPath_iff_apexCone_isHamiltonian`
* `lem:egt_non_hamiltonian_obstruction`: `SimpleGraph.not_isHamiltonian_of_neighbor_subset`
* `thm:egt_extremal_non_hamiltonian`: `SimpleGraph.card_edgeFinset_le_of_not_isHamiltonian`,
  `SimpleGraph.not_isHamiltonian_and_card_edgeFinset_eq_iff`,
  `SimpleGraph.extremalNumber_cycleGraph`
* `thm:egt_extremal_no_hamiltonian_path`:
  `SimpleGraph.card_edgeFinset_le_of_not_hasHamiltonianPath`,
  `SimpleGraph.not_hasHamiltonianPath_and_card_edgeFinset_eq_iff`
-/

@[expose] public section

open Finset Function

namespace SimpleGraph

section HasHamiltonianPathAPI

/-- A simple graph `G` has a Hamiltonian path if there exists a walk visiting every vertex
exactly once. -/
def HasHamiltonianPath {V : Type*} [DecidableEq V] (G : SimpleGraph V) : Prop :=
  ∃ (u v : V) (p : G.Walk u v), p.IsHamiltonian

/-- Definitional expansion of `SimpleGraph.HasHamiltonianPath`. -/
theorem hasHamiltonianPath_def {V : Type*} [DecidableEq V] (G : SimpleGraph V) :
    G.HasHamiltonianPath ↔ ∃ (u v : V) (p : G.Walk u v), p.IsHamiltonian := Iff.rfl

/-- Monotonicity of `HasHamiltonianPath` under spanning supergraphs. -/
theorem HasHamiltonianPath.mono {V : Type*} [DecidableEq V] {G H : SimpleGraph V}
    (hGH : G ≤ H) (hG : G.HasHamiltonianPath) : H.HasHamiltonianPath := by
  obtain ⟨u, v, p, hp⟩ := hG
  exact ⟨u, v, p.mapLe hGH, hp.mapLe hGH⟩

/-- Graph isomorphisms preserve `HasHamiltonianPath`. -/
theorem Iso.hasHamiltonianPath_iff {V W : Type*} [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.HasHamiltonianPath ↔ H.HasHamiltonianPath := by
  constructor
  · rintro ⟨u, v, p, hp⟩
    exact ⟨e u, e v, p.map e.toHom, hp.map e.bijective⟩
  · rintro ⟨u, v, p, hp⟩
    exact ⟨e.symm u, e.symm v, p.map e.symm.toHom, hp.map e.symm.bijective⟩

/-- Every graph on a singleton vertex type has a Hamiltonian path. -/
theorem hasHamiltonianPath_of_unique {V : Type*} [DecidableEq V] [Unique V]
    (G : SimpleGraph V) : G.HasHamiltonianPath :=
  ⟨default, default, .nil, Walk.IsHamiltonian.of_subsingleton⟩

/-- Every Hamiltonian graph on a finite vertex type has a Hamiltonian path. -/
theorem IsHamiltonian.hasHamiltonianPath {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.IsHamiltonian) : G.HasHamiltonianPath := by
  by_cases h1 : Fintype.card V = 1
  · obtain ⟨u, _⟩ := Fintype.card_eq_one_iff.mp h1
    have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp h1.le
    exact ⟨u, u, .nil, Walk.IsHamiltonian.of_subsingleton⟩
  · obtain ⟨a, c, hc⟩ := hG h1
    exact ⟨c.snd, a, c.tail, hc.isHamiltonian_tail⟩

/-- Every complete graph on a nonempty finite vertex type has a Hamiltonian path. -/
theorem hasHamiltonianPath_top {V : Type*} [Finite V] [DecidableEq V] [Nonempty V] :
    (completeGraph V).HasHamiltonianPath := by
  cases nonempty_fintype V
  classical
  exact exists_isHamiltonian_walk_of_ore Fintype.card_pos fun _ _ huv hnot ↦ (hnot huv).elim

/-- The empty graph on at least two vertices has no Hamiltonian path. -/
theorem not_hasHamiltonianPath_bot {V : Type*} [DecidableEq V] [Nontrivial V] :
    ¬ (⊥ : SimpleGraph V).HasHamiltonianPath := by
  rintro ⟨u, v, p, hp⟩
  obtain ⟨x, y, hxy⟩ := exists_pair_ne V
  have hnil : p.Nil := by
    cases p with
    | nil => exact Walk.Nil.nil
    | cons hadj _ => exact False.elim hadj
  have hx : x = u := by
    have hmem := hp.mem_support x
    rwa [Walk.nil_iff_support_eq.mp hnil, List.mem_singleton] at hmem
  have hy : y = u := by
    have hmem := hp.mem_support y
    rwa [Walk.nil_iff_support_eq.mp hnil, List.mem_singleton] at hmem
  exact hxy (hx.trans hy.symm)

end HasHamiltonianPathAPI

section ApexCone

/-- The apex cone `K_1 ∨ G` on `Option V`, obtained from `G` by adjoining a universal vertex
`none` adjacent to every vertex `some x`. -/
def apexCone {V : Type*} (G : SimpleGraph V) : SimpleGraph (Option V) where
  Adj a b := match a, b with
    | none, none => False
    | none, some _ => True
    | some _, none => True
    | some x, some y => G.Adj x y
  symm.symm a b := by cases a <;> cases b <;> simp [adj_comm]
  loopless.irrefl a := by cases a <;> simp

/-- Definitional expansion of `SimpleGraph.apexCone`. -/
theorem apexCone_def {V : Type*} (G : SimpleGraph V) :
    apexCone G =
      { Adj := fun a b ↦ match a, b with
          | none, none => False
          | none, some _ => True
          | some _, none => True
          | some x, some y => G.Adj x y
        symm.symm := fun a b ↦ by cases a <;> cases b <;> simp [adj_comm]
        loopless.irrefl := fun a ↦ by cases a <;> simp } :=
  rfl

/-- Definitional adjacency characterization of `SimpleGraph.apexCone`. -/
@[simp, grind =] theorem apexCone_adj {V : Type*} (G : SimpleGraph V) (a b : Option V) :
    (apexCone G).Adj a b ↔ match a, b with
      | none, none => False
      | none, some _ => True
      | some _, none => True
      | some x, some y => G.Adj x y := Iff.rfl

/-- Decidable adjacency instance for `SimpleGraph.apexCone`. -/
instance instDecidableRelApexCone {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] :
    DecidableRel (apexCone G).Adj := fun a b ↦ by
  cases a <;> cases b <;> dsimp [apexCone] <;> infer_instance

/-- Every original vertex gains degree `1` in `apexCone G`. -/
theorem degree_apexCone_some {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (x : V) :
    (apexCone G).degree (some x) = G.degree x + 1 := by
  classical
  have hset : (apexCone G).neighborFinset (some x) =
      insert none ((G.neighborFinset x).map ⟨Option.some, Option.some_injective V⟩) := by
    ext z; rw [mem_neighborFinset]; cases z <;> simp [apexCone]
  rw [← card_neighborFinset_eq_degree, hset, card_insert_of_notMem (by simp), card_map,
    card_neighborFinset_eq_degree]

/-- The apex vertex `none` has degree `Fintype.card V` in `apexCone G`. -/
theorem degree_apexCone_none {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (apexCone G).degree none = Fintype.card V := by
  classical
  have hset : (apexCone G).neighborFinset none =
      univ.map ⟨Option.some, Option.some_injective V⟩ := by
    ext z; rw [mem_neighborFinset]; cases z <;> simp [apexCone]
  rw [← card_neighborFinset_eq_degree, hset, card_map, card_univ]

/-- Adding a universal apex adds `Fintype.card V` edges. -/
theorem card_edgeFinset_apexCone {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (apexCone G).edgeFinset.card = G.edgeFinset.card + Fintype.card V := by
  have h1 := sum_degrees_eq_twice_card_edges (apexCone G)
  have h2 := sum_degrees_eq_twice_card_edges G
  rw [Fintype.sum_option, degree_apexCone_none,
    sum_congr rfl fun x _ ↦ degree_apexCone_some G x, sum_add_distrib, sum_const, card_univ,
    smul_eq_mul, mul_one, h2] at h1
  omega

private lemma lift_apexCone_walk {V : Type*} {G : SimpleGraph V} {a b : Option V}
    (w : (apexCone G).Walk a b) (hw : none ∉ w.support) :
    ∃ (u v : V) (_ : a = some u) (_ : b = some v) (p : G.Walk u v),
      p.support.map Option.some = w.support := by
  induction w with
  | @nil a =>
    cases a with
    | none => exact (hw (by simp)).elim
    | some u => exact ⟨u, u, rfl, rfl, .nil, rfl⟩
  | @cons a _ _ hadj w' ih =>
    have ha_ne : a ≠ none := fun h ↦ hw (by simp [h])
    obtain ⟨u₀, v, rfl, rfl, p', hp'⟩ := ih fun h ↦ hw (by simp [h])
    cases a with
    | none => exact (ha_ne rfl).elim
    | some u =>
      have hadj' : G.Adj u u₀ := hadj
      exact ⟨u, v, rfl, rfl, .cons hadj' p', by
        rw [Walk.support_cons, Walk.support_cons, List.map_cons, hp']⟩

/-- A graph `G` on `2 ≤ Fintype.card V` vertices has a Hamiltonian path if and only if its apex
cone `apexCone G` is Hamiltonian. -/
theorem hasHamiltonianPath_iff_apexCone_isHamiltonian {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} (hn : 2 ≤ Fintype.card V) :
    G.HasHamiltonianPath ↔ (apexCone G).IsHamiltonian := by
  constructor
  · rintro ⟨u, v, p, hp⟩
    let φ : G →g apexCone G := ⟨Option.some, fun h ↦ h⟩
    let p' : (apexCone G).Walk (some u) (some v) := p.map φ
    have hnone_not : none ∉ p'.support := by rw [Walk.support_map]; simp
    have hpath_p' : p'.IsPath := Walk.isPath_def p' |>.mpr
      (by rw [Walk.support_map]; exact hp.isPath.support_nodup.map (Option.some_injective V))
    have hadjv : (apexCone G).Adj (some v) none := trivial
    have hadju : (apexCone G).Adj none (some u) := trivial
    let q : (apexCone G).Walk (some u) none := p'.concat hadjv
    have hpath_q : q.IsPath := by
      rw [Walk.isPath_def]
      dsimp only [q]
      rw [Walk.support_concat, List.nodup_append]
      refine ⟨hpath_p'.support_nodup, List.nodup_singleton none, fun x hx y hy hxy ↦ ?_⟩
      rw [List.mem_singleton.mp hy] at hxy
      exact hnone_not (hxy ▸ hx)
    let c : (apexCone G).Walk none none := Walk.cons hadju q
    have hcyc : c.IsCycle := by
      rw [Walk.isCycle_def]
      refine ⟨?_, ?_, hpath_q.support_nodup⟩
      · rw [Walk.isTrail_def]
        dsimp only [c]
        rw [Walk.edges_cons, List.nodup_cons]
        refine ⟨?_, hpath_q.isTrail.edges_nodup⟩
        intro hmem
        dsimp only [q] at hmem
        rw [Walk.edges_concat, List.concat_eq_append, List.mem_append, List.mem_singleton] at hmem
        rcases hmem with hp_mem | heq
        · exact hnone_not (Walk.fst_mem_support_of_mem_edges p' hp_mem)
        · have huv : u = v := by
            rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩
            · cases h1
            · exact Option.some.inj h2
          have hlen := hp.length_eq
          have h0 : p.length = 0 := by
            have hnd := hp.isPath.support_nodup
            subst huv
            cases p with
            | nil => rfl
            | cons _ _ => simp [Walk.support_cons, Walk.end_mem_support] at hnd
          omega
      · dsimp only [c]; exact fun h ↦ by cases h
    have hlen_c : c.length = Fintype.card (Option V) := by
      dsimp only [c, q, p']
      rw [Walk.length_cons, Walk.length_concat, Walk.length_map, hp.length_eq, Fintype.card_option]
      omega
    exact (Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr ⟨hcyc, hlen_c⟩).isHamiltonian
  · intro hH
    have : Nontrivial (Option V) := Fintype.one_lt_card_iff_nontrivial.mp (by
      rw [Fintype.card_option]; omega)
    obtain ⟨c, hc⟩ := hH.exists_isHamiltonianCycle none
    have hpath_tail := hc.isCycle.isPath_tail
    have hlen_c : c.length = Fintype.card V + 1 := by rw [hc.length_eq, Fintype.card_option]
    let q := c.tail.dropLast
    have hlen_q : q.length = Fintype.card V - 1 := by
      simp only [q, Walk.length_dropLast, Walk.length_tail, hlen_c]; omega
    have hnone_not_mem : none ∉ q.support := fun hmem ↦ by
      have h1 : ¬ c.tail.Nil := by
        rw [Walk.not_nil_iff_lt_length, Walk.length_tail, hlen_c]; omega
      have hnd := hpath_tail.support_nodup
      rw [← c.tail.support_dropLast_concat h1, List.nodup_append'] at hnd
      exact hnd.2.2 hmem (List.mem_singleton_self none)
    obtain ⟨u, v, _, _, p, hp_supp⟩ := lift_apexCone_walk q hnone_not_mem
    have hp_path := Walk.isPath_def p |>.mpr
      (List.Nodup.of_map Option.some (hp_supp.symm ▸ hpath_tail.dropLast.support_nodup))
    have hp_len : p.length = Fintype.card V - 1 := by
      have hls := congrArg List.length hp_supp
      rw [List.length_map, Walk.length_support, Walk.length_support] at hls; omega
    exact ⟨u, v, p, Walk.isHamiltonian_iff_isPath_and_length_eq.mpr ⟨hp_path, hp_len⟩⟩

end ApexCone

section NonHamiltonianObstruction

/-- If a graph `G` on `3 ≤ Fintype.card V` vertices contains a nonempty set `S` whose neighbors all
lie in a set `T`, and either `T.card < S.card` or both `T.card = S.card` and some vertex lies
outside `S ∪ T`, then `G` is not Hamiltonian. -/
theorem not_isHamiltonian_of_neighbor_subset {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hn : 3 ≤ Fintype.card V) {S T : Finset V}
    (hS : S.Nonempty)
    (hN : ∀ u ∈ S, ∀ v : V, G.Adj u v → v ∈ T)
    (hcard : T.card < S.card ∨ (T.card = S.card ∧ ∃ z : V, z ∉ S ∧ z ∉ T)) :
    ¬ G.IsHamiltonian := by
  intro hH
  obtain ⟨a, haS⟩ := hS
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨c, hc⟩ := hH.exists_isHamiltonianCycle a
  let n := Fintype.card V
  have hlen : c.length = n := hc.length_eq
  have hn_pos : 0 < n := by omega
  let f : Fin n → V := fun i ↦ c.getVert i.val
  have hf_inj : Function.Injective f := by
    intro i j hij
    have hdrop : c.support.dropLast.Nodup := by
      have hrev := hc.isCycle.isPath_dropLast.support_nodup
      have hsp : c.dropLast.support = c.support.dropLast := by
        have hcat := c.support_dropLast_concat (Walk.not_nil_iff_lt_length.mpr (by omega))
        rw [← hcat, List.dropLast_concat]
      rwa [← hsp]
    have hi_lt : i.val < c.support.dropLast.length := by
      rw [List.length_dropLast, Walk.length_support, hlen]; omega
    have hj_lt : j.val < c.support.dropLast.length := by
      rw [List.length_dropLast, Walk.length_support, hlen]; omega
    have hget : c.support.dropLast[i.val]'hi_lt = c.support.dropLast[j.val]'hj_lt := by
      rw [List.getElem_dropLast, List.getElem_dropLast,
        ← Walk.getVert_eq_support_getElem c (by omega),
        ← Walk.getVert_eq_support_getElem c (by omega)]
      exact hij
    exact Fin.ext ((List.Nodup.getElem_inj_iff hdrop).mp hget)
  have hf_bij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hf_inj, Fintype.card_fin n⟩
  let step : Fin n → Fin n := fun i ↦ ⟨(i.val + 1) % n, Nat.mod_lt _ hn_pos⟩
  let back : Fin n → Fin n := fun i ↦ ⟨(i.val + n - 1) % n, Nat.mod_lt _ hn_pos⟩
  have hstep_back : ∀ i : Fin n, step (back i) = i := fun i ↦ Fin.ext (by
    dsimp [step, back]
    by_cases h0 : i.val = 0
    · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega : n - 1 < n), Nat.sub_add_cancel hn_pos,
        Nat.mod_self]
    · have h1 : (i.val + n - 1) % n = i.val - 1 := by
        rw [show i.val + n - 1 = (i.val - 1) + n by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      rw [h1, Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt i.isLt])
  have hback_step : ∀ i : Fin n, back (step i) = i := fun i ↦ Fin.ext (by
    dsimp [step, back]
    by_cases hl : i.val + 1 < n
    · rw [Nat.mod_eq_of_lt hl, show i.val + 1 + n - 1 = i.val + n by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
    · have hi : i.val = n - 1 := by omega
      rw [hi, Nat.sub_add_cancel hn_pos, Nat.mod_self, zero_add,
        Nat.mod_eq_of_lt (by omega : n - 1 < n)])
  have hstep_inj : Function.Injective step := Function.LeftInverse.injective hback_step
  have hback_inj : Function.Injective back := Function.LeftInverse.injective hstep_back
  have hf_adj : ∀ i : Fin n, G.Adj (f i) (f (step i)) := by
    intro i
    by_cases hlt : i.val + 1 < n
    · have hval : (step i).val = i.val + 1 := Nat.mod_eq_of_lt hlt
      change G.Adj (c.getVert i.val) (c.getVert (step i).val)
      rw [hval]
      exact c.adj_getVert_succ (by omega)
    · have hi_eq : i.val = n - 1 := by omega
      have hval : (step i).val = 0 := by
        dsimp [step]; rw [hi_eq, Nat.sub_add_cancel hn_pos, Nat.mod_self]
      change G.Adj (c.getVert i.val) (c.getVert (step i).val)
      rw [hval, Walk.getVert_zero]
      have hadj := c.adj_getVert_succ (i := i.val) (by omega)
      have hlast : c.getVert (i.val + 1) = a := by
        rw [show i.val + 1 = c.length by omega, Walk.getVert_length]
      rwa [hlast] at hadj
  let A : Finset (Fin n) := univ.filter fun i ↦ f i ∈ S
  let B : Finset (Fin n) := univ.filter fun i ↦ f i ∈ T
  have hA_card : A.card = S.card := by
    have hmap : A.image f = S := by
      ext v; simp only [A, mem_image, mem_filter, mem_univ, true_and]
      exact ⟨fun ⟨_, hi, h⟩ ↦ h ▸ hi, fun hv ↦ let ⟨i, hi⟩ := hf_bij.2 v; ⟨i, hi.symm ▸ hv, hi⟩⟩
    rw [← hmap, card_image_of_injective _ hf_inj]
  have hB_card : B.card = T.card := by
    have hmap : B.image f = T := by
      ext v; simp only [B, mem_image, mem_filter, mem_univ, true_and]
      exact ⟨fun ⟨_, hi, h⟩ ↦ h ▸ hi, fun hv ↦ let ⟨i, hi⟩ := hf_bij.2 v; ⟨i, hi.symm ▸ hv, hi⟩⟩
    rw [← hmap, card_image_of_injective _ hf_inj]
  have hsub_succ : A.image step ⊆ B := by
    intro j hj
    obtain ⟨i, hiA, rfl⟩ := mem_image.mp hj
    rw [mem_filter] at hiA ⊢
    exact ⟨mem_univ _, hN (f i) hiA.2 (f (step i)) (hf_adj i)⟩
  have hle : S.card ≤ T.card := by
    rw [← hA_card, ← hB_card, ← card_image_of_injective A hstep_inj]
    exact card_le_card hsub_succ
  rcases hcard with hlt | ⟨heq, z, hzS, hzT⟩
  · omega
  · have hsub_pred : A.image back ⊆ B := by
      intro j hj
      obtain ⟨i, hiA, rfl⟩ := mem_image.mp hj
      rw [mem_filter] at hiA ⊢
      have hadj : G.Adj (f i) (f (back i)) := by
        have := hf_adj (back i)
        rw [hstep_back i] at this
        exact this.symm
      exact ⟨mem_univ _, hN (f i) hiA.2 (f (back i)) hadj⟩
    have himg_pred : A.image back = B :=
      eq_of_subset_of_card_le hsub_pred (by
        rw [card_image_of_injective _ hback_inj, hA_card, hB_card, heq])
    have hclosed : ∀ i : Fin n, i ∈ A ∪ B → step i ∈ A ∪ B := by
      intro i hi
      rcases mem_union.mp hi with hiA | hiB
      · exact mem_union_right _ (hsub_succ (mem_image_of_mem _ hiA))
      · rw [← himg_pred] at hiB
        obtain ⟨j, hjA, rfl⟩ := mem_image.mp hiB
        rw [hstep_back j]
        exact mem_union_left _ hjA
    have h0_mem : (⟨0, hn_pos⟩ : Fin n) ∈ A ∪ B := by
      apply mem_union_left
      rw [mem_filter]
      exact ⟨mem_univ _, by simpa [f] using haS⟩
    have hall : ∀ k : ℕ, (⟨k % n, Nat.mod_lt _ hn_pos⟩ : Fin n) ∈ A ∪ B := by
      intro k
      induction k with
      | zero => simpa using h0_mem
      | succ k ih =>
        have hstep_eq : step ⟨k % n, Nat.mod_lt _ hn_pos⟩ =
            ⟨(k + 1) % n, Nat.mod_lt _ hn_pos⟩ := Fin.ext (by
          dsimp [step]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod])
        rw [← hstep_eq]
        exact hclosed _ ih
    obtain ⟨iz, hiz⟩ := hf_bij.2 z
    have hmem_iz : iz ∈ A ∪ B := by
      have h := hall iz.val
      have heq_iz : (⟨iz.val % n, Nat.mod_lt _ hn_pos⟩ : Fin n) = iz :=
        Fin.ext (Nat.mod_eq_of_lt iz.isLt)
      rwa [heq_iz] at h
    rcases mem_union.mp hmem_iz with hA | hB
    · rw [mem_filter] at hA; exact hzS (hiz ▸ hA.2)
    · rw [mem_filter] at hB; exact hzT (hiz ▸ hB.2)

end NonHamiltonianObstruction

section ExtremalGraphs

/-- The graph of order `n` obtained from `K_{n - 1}` by adding one vertex adjacent to a single
vertex of the clique (vertex `0` when `2 ≤ n`). -/
def cliqueWithPendant (n : ℕ) : SimpleGraph (Fin (n - 1) ⊕ Fin 1) where
  Adj u v := match u, v with
    | Sum.inl i, Sum.inl j => i ≠ j
    | Sum.inl i, Sum.inr _ => i.val = 0
    | Sum.inr _, Sum.inl j => j.val = 0
    | Sum.inr _, Sum.inr _ => False
  symm.symm u v := by cases u <;> cases v <;> simp [ne_comm]
  loopless.irrefl u := by cases u <;> simp

/-- Definitional expansion of `SimpleGraph.cliqueWithPendant`. -/
theorem cliqueWithPendant_def (n : ℕ) :
    cliqueWithPendant n =
      { Adj := fun u v ↦ match u, v with
          | Sum.inl i, Sum.inl j => i ≠ j
          | Sum.inl i, Sum.inr _ => i.val = 0
          | Sum.inr _, Sum.inl j => j.val = 0
          | Sum.inr _, Sum.inr _ => False
        symm.symm := fun u v ↦ by cases u <;> cases v <;> simp [ne_comm]
        loopless.irrefl := fun u ↦ by cases u <;> simp } :=
  rfl

/-- Definitional characterization of adjacency in `SimpleGraph.cliqueWithPendant`. -/
@[simp, grind =] theorem cliqueWithPendant_adj {n : ℕ} (u v : Fin (n - 1) ⊕ Fin 1) :
    (cliqueWithPendant n).Adj u v ↔ match u, v with
      | Sum.inl i, Sum.inl j => i ≠ j
      | Sum.inl i, Sum.inr _ => i.val = 0
      | Sum.inr _, Sum.inl j => j.val = 0
      | Sum.inr _, Sum.inr _ => False := Iff.rfl

/-- Decidable adjacency instance for `SimpleGraph.cliqueWithPendant`. -/
instance instDecidableRelCliqueWithPendant (n : ℕ) :
    DecidableRel (cliqueWithPendant n).Adj := fun u v ↦ by
  cases u <;> cases v <;> dsimp [cliqueWithPendant] <;> infer_instance

/-- The five-vertex graph `K_2 ∨ K̄_3` obtained from `K_2` by joining three pairwise non-adjacent
vertices to both vertices of `K_2`. -/
def k2WithThreeIndep : SimpleGraph (Fin 2 ⊕ Fin 3) where
  Adj u v := match u, v with
    | Sum.inl i, Sum.inl j => i ≠ j
    | Sum.inl _, Sum.inr _ => True
    | Sum.inr _, Sum.inl _ => True
    | Sum.inr _, Sum.inr _ => False
  symm.symm u v := by cases u <;> cases v <;> simp [ne_comm]
  loopless.irrefl u := by cases u <;> simp

/-- Definitional expansion of `SimpleGraph.k2WithThreeIndep`. -/
theorem k2WithThreeIndep_def :
    k2WithThreeIndep =
      { Adj := fun u v ↦ match u, v with
          | Sum.inl i, Sum.inl j => i ≠ j
          | Sum.inl _, Sum.inr _ => True
          | Sum.inr _, Sum.inl _ => True
          | Sum.inr _, Sum.inr _ => False
        symm.symm := fun u v ↦ by cases u <;> cases v <;> simp [ne_comm]
        loopless.irrefl := fun u ↦ by cases u <;> simp } :=
  rfl

/-- Definitional characterization of adjacency in `SimpleGraph.k2WithThreeIndep`. -/
@[simp, grind =] theorem k2WithThreeIndep_adj (u v : Fin 2 ⊕ Fin 3) :
    k2WithThreeIndep.Adj u v ↔ match u, v with
      | Sum.inl i, Sum.inl j => i ≠ j
      | Sum.inl _, Sum.inr _ => True
      | Sum.inr _, Sum.inl _ => True
      | Sum.inr _, Sum.inr _ => False := Iff.rfl

/-- Decidable adjacency instance for `SimpleGraph.k2WithThreeIndep`. -/
instance instDecidableRelK2WithThreeIndep : DecidableRel k2WithThreeIndep.Adj := fun u v ↦ by
  cases u <;> cases v <;> dsimp [k2WithThreeIndep] <;> infer_instance

/-- The disjoint union `K_{n - 1} ⊔ K_1` on `Fin (n - 1) ⊕ Fin 1`. -/
def cliqueDisjointSingleton (n : ℕ) : SimpleGraph (Fin (n - 1) ⊕ Fin 1) where
  Adj u v := match u, v with
    | Sum.inl i, Sum.inl j => i ≠ j
    | _, _ => False
  symm.symm u v := by cases u <;> cases v <;> simp [ne_comm]
  loopless.irrefl u := by cases u <;> simp

/-- Definitional expansion of `SimpleGraph.cliqueDisjointSingleton`. -/
theorem cliqueDisjointSingleton_def (n : ℕ) :
    cliqueDisjointSingleton n =
      { Adj := fun u v ↦ match u, v with
          | Sum.inl i, Sum.inl j => i ≠ j
          | _, _ => False
        symm.symm := fun u v ↦ by cases u <;> cases v <;> simp [ne_comm]
        loopless.irrefl := fun u ↦ by cases u <;> simp } :=
  rfl

/-- Definitional characterization of adjacency in `SimpleGraph.cliqueDisjointSingleton`. -/
@[simp, grind =] theorem cliqueDisjointSingleton_adj {n : ℕ} (u v : Fin (n - 1) ⊕ Fin 1) :
    (cliqueDisjointSingleton n).Adj u v ↔ match u, v with
      | Sum.inl i, Sum.inl j => i ≠ j
      | _, _ => False := Iff.rfl

/-- Decidable adjacency instance for `SimpleGraph.cliqueDisjointSingleton`. -/
instance instDecidableRelCliqueDisjointSingleton (n : ℕ) :
    DecidableRel (cliqueDisjointSingleton n).Adj := fun u v ↦ by
  cases u <;> cases v <;> dsimp [cliqueDisjointSingleton] <;> infer_instance

private lemma two_mul_choose_two (m : ℕ) : 2 * m.choose 2 = m * (m - 1) := by
  obtain ⟨c, hc⟩ := Nat.even_mul_pred_self m
  rw [Nat.choose_two_right, hc]; omega

private lemma cliqueWithPendant_card_edgeFinset {n : ℕ} (hn : 3 ≤ n) :
    (cliqueWithPendant n).edgeFinset.card = (n - 1).choose 2 + 1 := by
  have hsum := sum_degrees_eq_twice_card_edges (cliqueWithPendant n)
  have hdeg_r : (cliqueWithPendant n).degree (Sum.inr 0) = 1 := by
    rw [← card_neighborFinset_eq_degree]
    have hset : (cliqueWithPendant n).neighborFinset (Sum.inr 0) =
        {Sum.inl ⟨0, by omega⟩} := by
      ext x; cases x with | inl i => simp [Fin.ext_iff] | inr j => simp
    rw [hset, card_singleton]
  have hdeg_l0 : (cliqueWithPendant n).degree (Sum.inl ⟨0, by omega⟩) = n - 1 := by
    rw [← card_neighborFinset_eq_degree]
    have hset : (cliqueWithPendant n).neighborFinset (Sum.inl ⟨0, by omega⟩) =
        univ.erase (Sum.inl ⟨0, by omega⟩) := by
      ext x; cases x with | inl i => simp [ne_comm] | inr j => simp
    rw [hset, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_sum, Fintype.card_fin,
      Fintype.card_fin]
    omega
  have hdeg_l : ∀ i : Fin (n - 1), i.val ≠ 0 →
      (cliqueWithPendant n).degree (Sum.inl i) = n - 2 := by
    intro i hi
    rw [← card_neighborFinset_eq_degree]
    have hset : (cliqueWithPendant n).neighborFinset (Sum.inl i) =
        (univ.erase i).image Sum.inl := by
      ext x; cases x with | inl j => simp [ne_comm] | inr j => simp [hi]
    rw [hset, card_image_of_injective _ Sum.inl_injective, card_erase_of_mem (mem_univ _),
      card_univ, Fintype.card_fin]
    omega
  have hl_sum : ∑ i : Fin (n - 1), (cliqueWithPendant n).degree (Sum.inl i) =
      (n - 1) + (n - 2) * (n - 2) := by
    rw [← add_sum_erase _ _ (mem_univ (⟨0, by omega⟩ : Fin (n - 1))), hdeg_l0]
    have heq : ∑ i ∈ univ.erase (⟨0, by omega⟩ : Fin (n - 1)),
        (cliqueWithPendant n).degree (Sum.inl i) =
        ∑ _i ∈ univ.erase (⟨0, by omega⟩ : Fin (n - 1)), (n - 2) :=
      sum_congr rfl fun i hi ↦ hdeg_l i (by simpa [Fin.ext_iff] using (mem_erase.mp hi).1)
    rw [heq, sum_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, smul_eq_mul,
      show n - 1 - 1 = n - 2 by omega]
  rw [Fintype.sum_sum_type, hl_sum, Fin.sum_univ_one] at hsum
  change (n - 1) + (n - 2) * (n - 2) + (cliqueWithPendant n).degree (Sum.inr 0) = _ at hsum
  rw [hdeg_r] at hsum
  have hch := two_mul_choose_two (n - 1)
  have hsub : n - 1 - 1 = n - 2 := by omega
  rw [hsub] at hch
  zify [show 1 ≤ n by omega, show 2 ≤ n by omega] at hsum hch ⊢
  nlinarith

private lemma cliqueWithPendant_not_isHamiltonian {n : ℕ} (hn : 3 ≤ n) :
    ¬ (cliqueWithPendant n).IsHamiltonian := by
  have hcard : 3 ≤ Fintype.card (Fin (n - 1) ⊕ Fin 1) := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; omega
  refine not_isHamiltonian_of_neighbor_subset hcard (S := {Sum.inr 0})
    (T := {Sum.inl ⟨0, by omega⟩}) (singleton_nonempty _) ?_ ?_
  · intro u hu v huv
    rw [mem_singleton.mp hu] at huv
    cases v with
    | inl j =>
      simp only [cliqueWithPendant_adj] at huv
      exact mem_singleton.mpr (congrArg Sum.inl (Fin.ext huv))
    | inr _ => simp at huv
  · right
    refine ⟨by simp, Sum.inl ⟨1, by omega⟩, by simp, by simp [Fin.ext_iff]⟩

private lemma k2WithThreeIndep_card_edgeFinset : k2WithThreeIndep.edgeFinset.card = 7 := by
  decide

private lemma k2WithThreeIndep_not_isHamiltonian : ¬ k2WithThreeIndep.IsHamiltonian := by
  have hcard : 3 ≤ Fintype.card (Fin 2 ⊕ Fin 3) := by decide
  refine not_isHamiltonian_of_neighbor_subset hcard
    (S := univ.image Sum.inr) (T := univ.image Sum.inl)
    ⟨Sum.inr 0, mem_image_of_mem _ (mem_univ _)⟩ ?_ ?_
  · intro u hu v huv
    obtain ⟨_, _, rfl⟩ := mem_image.mp hu
    cases v with
    | inl j => exact mem_image_of_mem _ (mem_univ j)
    | inr _ => simp at huv
  · left
    rw [card_image_of_injective _ Sum.inl_injective, card_image_of_injective _ Sum.inr_injective,
      card_univ, card_univ, Fintype.card_fin, Fintype.card_fin]
    omega

private lemma cliqueDisjointSingleton_card_edgeFinset {n : ℕ} (hn : 2 ≤ n) :
    (cliqueDisjointSingleton n).edgeFinset.card = (n - 1).choose 2 := by
  have hsum := sum_degrees_eq_twice_card_edges (cliqueDisjointSingleton n)
  have hdeg_r : (cliqueDisjointSingleton n).degree (Sum.inr 0) = 0 := by
    rw [← card_neighborFinset_eq_degree]
    have hset : (cliqueDisjointSingleton n).neighborFinset (Sum.inr 0) = ∅ := by
      ext x; cases x <;> simp
    rw [hset, card_empty]
  have hdeg_l : ∀ i : Fin (n - 1), (cliqueDisjointSingleton n).degree (Sum.inl i) = n - 2 := by
    intro i
    rw [← card_neighborFinset_eq_degree]
    have hset : (cliqueDisjointSingleton n).neighborFinset (Sum.inl i) =
        (univ.erase i).image Sum.inl := by
      ext x; cases x with | inl j => simp [ne_comm] | inr j => simp
    rw [hset, card_image_of_injective _ Sum.inl_injective, card_erase_of_mem (mem_univ _),
      card_univ, Fintype.card_fin]
    omega
  rw [Fintype.sum_sum_type, Fin.sum_univ_one] at hsum
  change ∑ i : Fin (n - 1), (cliqueDisjointSingleton n).degree (Sum.inl i) +
    (cliqueDisjointSingleton n).degree (Sum.inr 0) = _ at hsum
  rw [hdeg_r, sum_congr rfl fun i _ ↦ hdeg_l i, sum_const, card_univ, Fintype.card_fin,
    smul_eq_mul, add_zero] at hsum
  have hch := two_mul_choose_two (n - 1)
  have hsub : n - 1 - 1 = n - 2 := by omega
  rw [hsub] at hch
  omega

private lemma cliqueDisjointSingleton_not_hasHamiltonianPath {n : ℕ} (hn : 2 ≤ n) :
    ¬ (cliqueDisjointSingleton n).HasHamiltonianPath := by
  rintro ⟨_, _, _, hp⟩
  obtain ⟨w⟩ := hp.connected.preconnected (Sum.inr 0) (Sum.inl ⟨0, by omega⟩)
  cases w with
  | cons hadj _ => simp at hadj

private lemma starK13_card_edgeFinset
    [DecidableRel (completeBipartiteGraph (Fin 1) (Fin 3)).Adj] :
    (completeBipartiteGraph (Fin 1) (Fin 3)).edgeFinset.card = 3 := by
  classical
  have hsum := sum_degrees_eq_twice_card_edges (completeBipartiteGraph (Fin 1) (Fin 3))
  have hl : (completeBipartiteGraph (Fin 1) (Fin 3)).degree (Sum.inl 0) = 3 := by
    rw [← card_neighborFinset_eq_degree]
    have hset : (completeBipartiteGraph (Fin 1) (Fin 3)).neighborFinset (Sum.inl 0) =
        univ.image Sum.inr := by ext x; cases x <;> simp
    rw [hset, card_image_of_injective _ Sum.inr_injective, card_univ, Fintype.card_fin]
  have hr : ∀ j : Fin 3, (completeBipartiteGraph (Fin 1) (Fin 3)).degree (Sum.inr j) = 1 := by
    intro j
    rw [← card_neighborFinset_eq_degree]
    have hset : (completeBipartiteGraph (Fin 1) (Fin 3)).neighborFinset (Sum.inr j) =
        {Sum.inl 0} := by
      ext x; cases x with | inl a => simp [Subsingleton.elim a 0] | inr _ => simp
    rw [hset, card_singleton]
  rw [Fintype.sum_sum_type, Fintype.sum_unique] at hsum
  change (completeBipartiteGraph (Fin 1) (Fin 3)).degree (Sum.inl 0) +
    ∑ j : Fin 3, (completeBipartiteGraph (Fin 1) (Fin 3)).degree (Sum.inr j) = _ at hsum
  rw [hl, sum_congr rfl fun j _ ↦ hr j, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hsum
  omega

private lemma starK13_not_hasHamiltonianPath :
    ¬ (completeBipartiteGraph (Fin 1) (Fin 3)).HasHamiltonianPath := by
  rintro ⟨_, _, p, hp⟩
  have hlen : p.length = 3 := by
    rw [hp.length_eq, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
  have h01 := p.adj_getVert_succ (i := 0) (by omega)
  have h12 := p.adj_getVert_succ (i := 1) (by omega)
  have h23 := p.adj_getVert_succ (i := 2) (by omega)
  have hnd := hp.isPath.support_nodup
  have hinj : ∀ i j : Fin 4, p.getVert i.val = p.getVert j.val → i = j := by
    intro i j hij
    have hi : i.val < p.support.length := by rw [Walk.length_support]; omega
    have hj : j.val < p.support.length := by rw [Walk.length_support]; omega
    have hget : p.support[i.val]'hi = p.support[j.val]'hj := by
      rw [← Walk.getVert_eq_support_getElem p (by omega),
        ← Walk.getVert_eq_support_getElem p (by omega)]
      exact hij
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hget)
  rcases h0 : p.getVert 0 with a | b <;> rcases h1 : p.getVert 1 with c | d <;>
    rcases h2 : p.getVert 2 with e | f <;> rcases h3 : p.getVert 3 with g | h
  all_goals simp only [h0, h1, h2, h3, completeBipartiteGraph_adj] at h01 h12 h23
  all_goals try tauto
  · have heq := congrArg Fin.val (hinj ⟨0, by omega⟩ ⟨2, by omega⟩
      (by rw [h0, h2, Subsingleton.elim a e]))
    dsimp at heq; omega
  · have heq := congrArg Fin.val (hinj ⟨1, by omega⟩ ⟨3, by omega⟩
      (by rw [h1, h3, Subsingleton.elim c g]))
    dsimp at heq; omega

end ExtremalGraphs

section ExtremalNonHamiltonian

private lemma sum_deg_le_of_chvatal_violation {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n : ℕ} (v : Fin n ≃ V) (hn : 3 ≤ n)
    (hmono : Monotone fun i ↦ G.degree (v i))
    {k : Fin n} (hk : 2 * (k.val + 1) < n)
    (hd1 : G.degree (v k) ≤ k.val + 1)
    (hd2 : G.degree (v ⟨n - 2 - k.val, sub_two_sub_val_lt hn k⟩) ≤ n - (k.val + 1) - 1) :
    2 * G.edgeFinset.card ≤ 2 * ((n - (k.val + 1)).choose 2 + (k.val + 1) ^ 2) := by
  set t := k.val + 1
  have hcard : Fintype.card V = n := by rw [← Fintype.card_congr v, Fintype.card_fin]
  have hsum : ∑ i : Fin n, G.degree (v i) = 2 * G.edgeFinset.card := by
    rw [Equiv.sum_comp v (fun x ↦ G.degree x), sum_degrees_eq_twice_card_edges]
  let S1 : Finset (Fin n) := univ.filter fun i ↦ i.val < t
  let S2 : Finset (Fin n) := univ.filter fun i ↦ t ≤ i.val ∧ i.val < n - t
  let S3 : Finset (Fin n) := univ.filter fun i ↦ n - t ≤ i.val
  have hdisj12 : Disjoint S1 S2 := disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
  have hdisj123 : Disjoint (S1 ∪ S2) S3 := Finset.disjoint_left.mpr fun i hi h3 ↦ by
    simp only [S1, S2, S3, mem_union, mem_filter, mem_univ, true_and] at hi h3; omega
  have hunion : (S1 ∪ S2) ∪ S3 = univ := by
    ext i; simp only [S1, S2, S3, mem_union, mem_filter, mem_univ, true_and, iff_true]; omega
  have hpart : ∑ i : Fin n, G.degree (v i) =
      (∑ i ∈ S1, G.degree (v i)) + (∑ i ∈ S2, G.degree (v i)) + (∑ i ∈ S3, G.degree (v i)) := by
    rw [← sum_union hdisj12, ← sum_union hdisj123, hunion]
  have h1_le : ∀ i ∈ S1, G.degree (v i) ≤ t := fun i hi ↦
    (hmono (show i ≤ k from Fin.mk_le_mk.mpr (by have := (mem_filter.mp hi).2; omega))).trans hd1
  have h2_le : ∀ i ∈ S2, G.degree (v i) ≤ n - t - 1 := fun i hi ↦
    (hmono (show i ≤ ⟨n - 2 - k.val, sub_two_sub_val_lt hn k⟩ from
      Fin.mk_le_mk.mpr (by have := (mem_filter.mp hi).2.2; omega))).trans hd2
  have h3_le : ∀ i ∈ S3, G.degree (v i) ≤ n - 1 := fun i _ ↦ by
    have := G.degree_lt_card_verts (v i); omega
  have hS1_card : S1.card = t := by
    have : S1 = (Finset.range t).attach.image
        fun x ↦ ⟨x.val, by have := Finset.mem_range.mp x.property; omega⟩ := by
      ext i; simp only [S1, mem_filter, mem_univ, true_and, mem_image, mem_attach, true_and,
        Subtype.exists, mem_range]
      exact ⟨fun h ↦ ⟨i.val, h, Fin.ext rfl⟩, fun ⟨_, ha, h⟩ ↦ by cases h; exact ha⟩
    rw [this, card_image_of_injective _ (fun _ _ h ↦ Subtype.ext (congrArg Fin.val h)),
      card_attach, card_range]
  have hS3_card : S3.card = t := by
    have : S3 = (Finset.range t).attach.image
        fun x ↦ ⟨n - t + x.val, by have := Finset.mem_range.mp x.property; omega⟩ := by
      ext i; simp only [S3, mem_filter, mem_univ, true_and, mem_image, mem_attach, true_and,
        Subtype.exists, mem_range]
      exact ⟨fun h ↦ ⟨i.val - (n - t), by omega, Fin.ext (by dsimp; omega)⟩,
        fun ⟨_, ha, h⟩ ↦ by cases h; dsimp; omega⟩
    rw [this, card_image_of_injective _ (fun _ _ h ↦ Subtype.ext (by
      have := congrArg Fin.val h; dsimp at this; omega)), card_attach, card_range]
  have hS2_card : S2.card = n - 2 * t := by
    have htot := congrArg Finset.card hunion
    rw [card_union_of_disjoint hdisj123, card_union_of_disjoint hdisj12, card_univ,
      Fintype.card_fin, hS1_card, hS3_card] at htot
    omega
  have hb1 : ∑ i ∈ S1, G.degree (v i) ≤ t * t := by
    calc ∑ i ∈ S1, G.degree (v i) ≤ ∑ _i ∈ S1, t := sum_le_sum h1_le
      _ = t * t := by rw [sum_const, hS1_card, smul_eq_mul]
  have hb2 : ∑ i ∈ S2, G.degree (v i) ≤ (n - 2 * t) * (n - t - 1) := by
    calc ∑ i ∈ S2, G.degree (v i) ≤ ∑ _i ∈ S2, (n - t - 1) := sum_le_sum h2_le
      _ = (n - 2 * t) * (n - t - 1) := by rw [sum_const, hS2_card, smul_eq_mul]
  have hb3 : ∑ i ∈ S3, G.degree (v i) ≤ t * (n - 1) := by
    calc ∑ i ∈ S3, G.degree (v i) ≤ ∑ _i ∈ S3, (n - 1) := sum_le_sum h3_le
      _ = t * (n - 1) := by rw [sum_const, hS3_card, smul_eq_mul]
  have hch := two_mul_choose_two (n - t)
  rw [← hsum, hpart]
  zify [show 2 * t ≤ n by omega, show t ≤ n by omega, show 1 ≤ n - t by omega,
    show 1 ≤ n by omega] at hb1 hb2 hb3 hch ⊢
  nlinarith

/-- **Ore's / Erdős's extremal bound for non-Hamiltonian graphs**: every non-Hamiltonian graph
on `n ≥ 3` vertices has at most `(n - 1).choose 2 + 1` edges. -/
theorem card_edgeFinset_le_of_not_isHamiltonian {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hn : 3 ≤ Fintype.card V)
    (hnot : ¬ G.IsHamiltonian) :
    G.edgeFinset.card ≤ (Fintype.card V - 1).choose 2 + 1 := by
  let n := Fintype.card V
  let e0 : Fin n ≃ V := (Fintype.equivFin V).symm
  let v : Fin n ≃ V := (Tuple.sort fun i ↦ G.degree (e0 i)).trans e0
  have hmono : Monotone fun i ↦ G.degree (v i) := Tuple.monotone_sort fun i ↦ G.degree (e0 i)
  have hfail : ¬ ∀ k : Fin n, 2 * (k.val + 1) < n → G.degree (v k) ≤ k.val + 1 →
      n - (k.val + 1) ≤ G.degree (v ⟨n - 2 - k.val, sub_two_sub_val_lt hn k⟩) :=
    fun hchv ↦ hnot (isHamiltonian_of_chvatal v hn hmono hchv)
  push Not at hfail
  obtain ⟨k, hk, hd1, hd2⟩ := hfail
  have hbound := sum_deg_le_of_chvatal_violation v hn hmono hk hd1 (by omega)
  set t := k.val + 1
  have hch1 := two_mul_choose_two (n - 1)
  have hcht := two_mul_choose_two (n - t)
  have hcmp : 2 * ((n - t).choose 2 + t ^ 2) ≤ 2 * ((n - 1).choose 2 + 1) := by
    by_cases ht1 : t = 1
    · rw [ht1]; simp
    · zify [show t ≤ n by omega, show 1 ≤ n - t by omega, show 1 ≤ n by omega,
        show 1 ≤ n - 1 by omega] at hch1 hcht ⊢
      have ht2 : (2 : ℤ) ≤ t := by omega
      have h2n : (4 * t + 2 : ℤ) ≤ 2 * n := by omega
      nlinarith
  change G.edgeFinset.card ≤ (n - 1).choose 2 + 1
  omega

private lemma iso_cliqueWithPendant_of_degree_profile {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n : ℕ} (v : Fin n ≃ V) (hn : 3 ≤ n)
    (hd0 : G.degree (v ⟨0, by omega⟩) = 1)
    (hdm : ∀ i : Fin n, 1 ≤ i.val → i.val < n - 1 → G.degree (v i) = n - 2)
    (hdlast : G.degree (v ⟨n - 1, by omega⟩) = n - 1) :
    Nonempty (G ≃g cliqueWithPendant n) := by
  classical
  have hcard : Fintype.card V = n := by rw [← Fintype.card_congr v, Fintype.card_fin]
  let v0 : V := v ⟨0, by omega⟩
  let vlast : V := v ⟨n - 1, by omega⟩
  have hlast_univ : ∀ x : V, x ≠ vlast → G.Adj vlast x := by
    have hnb : G.neighborFinset vlast = univ.erase vlast := by
      refine eq_of_subset_of_card_le (fun x hx ↦ mem_erase.mpr
        ⟨((mem_neighborFinset G vlast x).mp hx).ne', mem_univ x⟩) ?_
      rw [card_erase_of_mem (mem_univ _), card_univ, hcard, card_neighborFinset_eq_degree, hdlast]
    intro x hx
    exact (mem_neighborFinset G vlast x).mp (hnb ▸ mem_erase.mpr ⟨hx, mem_univ x⟩)
  have hv0_nb : G.neighborFinset v0 = {vlast} := by
    have hvne : vlast ≠ v0 := fun h ↦ by
      have := congrArg Fin.val (v.injective h); dsimp [vlast, v0] at this; omega
    have hmem : vlast ∈ G.neighborFinset v0 :=
      (mem_neighborFinset G v0 vlast).mpr (hlast_univ v0 hvne.symm).symm
    exact (eq_of_subset_of_card_le (singleton_subset_iff.mpr hmem) (by
      rw [card_neighborFinset_eq_degree, hd0, card_singleton])).symm
  have hmid_nb : ∀ i : Fin n, 1 ≤ i.val → i.val < n - 1 →
      G.neighborFinset (v i) = (univ.erase (v i)).erase v0 := by
    intro i hi1 hi2
    have hnot_v0 : v0 ∉ G.neighborFinset (v i) := by
      intro hmem
      have hvi_mem : v i ∈ G.neighborFinset v0 :=
        (mem_neighborFinset G v0 (v i)).mpr ((mem_neighborFinset G (v i) v0).mp hmem).symm
      rw [hv0_nb, mem_singleton] at hvi_mem
      have := congrArg Fin.val (v.injective hvi_mem); dsimp [vlast] at this; omega
    have hsub : G.neighborFinset (v i) ⊆ (univ.erase (v i)).erase v0 := fun x hx ↦
      mem_erase.mpr ⟨fun hxv0 ↦ hnot_v0 (hxv0 ▸ hx),
        mem_erase.mpr ⟨((mem_neighborFinset G (v i) x).mp hx).ne', mem_univ x⟩⟩
    have hv0_ne : v0 ≠ v i := fun h ↦ by
      have := congrArg Fin.val (v.injective h); dsimp [v0] at this; omega
    refine eq_of_subset_of_card_le hsub ?_
    rw [card_erase_of_mem (mem_erase.mpr ⟨hv0_ne, mem_univ _⟩), card_erase_of_mem (mem_univ _),
      card_univ, hcard, card_neighborFinset_eq_degree, hdm i hi1 hi2]
    omega
  let φ : Fin (n - 1) ⊕ Fin 1 → Fin n := fun x ↦ match x with
    | Sum.inl i => if i.val = 0 then ⟨n - 1, by omega⟩ else ⟨i.val, by omega⟩
    | Sum.inr _ => ⟨0, by omega⟩
  let ψ : Fin n → Fin (n - 1) ⊕ Fin 1 := fun i ↦
    if _ : i.val = 0 then Sum.inr 0
    else if _ : i.val = n - 1 then Sum.inl ⟨0, by omega⟩
    else Sum.inl ⟨i.val, by omega⟩
  have hleft : LeftInverse ψ φ := by
    intro x; cases x with
    | inl i =>
      by_cases hi : i.val = 0
      · simp [φ, ψ, hi, show n - 1 ≠ 0 by omega, Fin.ext_iff]
      · simp [φ, ψ, hi, show i.val ≠ n - 1 by omega]
    | inr j => simp [φ, ψ, Fin.ext_iff]
  have hright : RightInverse ψ φ := by
    intro i
    by_cases h0 : i.val = 0
    · simp [φ, ψ, h0, Fin.ext_iff]
    · by_cases hlast : i.val = n - 1
      · simp [φ, ψ, hlast, show n - 1 ≠ 0 by omega, Fin.ext_iff]
      · simp [φ, ψ, h0, hlast]
  let e : Fin (n - 1) ⊕ Fin 1 ≃ V := ⟨v ∘ φ, ψ ∘ v.symm,
    fun x ↦ by simp [hleft x], fun y ↦ by simp [hright (v.symm y)]⟩
  refine ⟨RelIso.symm ⟨e, ?_⟩⟩
  intro x y
  cases x with
  | inr a =>
    cases y with
    | inr b => rw [Subsingleton.elim a b]; simp [e, φ]
    | inl j =>
      simp only [e, Equiv.coe_fn_mk, comp_apply, φ, cliqueWithPendant_adj]
      by_cases hj : j.val = 0
      · simp only [hj, ↓reduceIte, iff_true]
        exact (hlast_univ v0 (fun h ↦ by
          have := congrArg Fin.val (v.injective h); dsimp [vlast, v0] at this; omega)).symm
      · simp only [hj, ↓reduceIte, iff_false]
        intro hadj
        have hmem : v ⟨j.val, by omega⟩ ∈ G.neighborFinset v0 :=
          (mem_neighborFinset G v0 _).mpr hadj
        rw [hv0_nb, mem_singleton] at hmem
        have := congrArg Fin.val (v.injective hmem); dsimp [vlast] at this; omega
  | inl i =>
    cases y with
    | inr _ =>
      simp only [e, Equiv.coe_fn_mk, comp_apply, φ, cliqueWithPendant_adj]
      by_cases hi : i.val = 0
      · simp only [hi, ↓reduceIte, iff_true]
        exact hlast_univ v0 (fun h ↦ by
          have := congrArg Fin.val (v.injective h); dsimp [vlast, v0] at this; omega)
      · simp only [hi, ↓reduceIte, iff_false]
        intro hadj
        have hmem : v ⟨i.val, by omega⟩ ∈ G.neighborFinset v0 :=
          (mem_neighborFinset G v0 _).mpr hadj.symm
        rw [hv0_nb, mem_singleton] at hmem
        have := congrArg Fin.val (v.injective hmem); dsimp [vlast] at this; omega
    | inl j =>
      simp only [e, Equiv.coe_fn_mk, comp_apply, φ, cliqueWithPendant_adj]
      by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
      · simp [hi, hj, Fin.ext_iff]
      · simp only [hi, hj, ↓reduceIte]
        exact ⟨fun _ heq ↦ hj (heq ▸ hi), fun _ ↦ hlast_univ _ (fun h ↦ by
          have := congrArg Fin.val (v.injective h); dsimp [vlast] at this; omega)⟩
      · simp only [hi, hj, ↓reduceIte]
        exact ⟨fun _ heq ↦ hi (heq.symm ▸ hj), fun _ ↦ (hlast_univ _ (fun h ↦ by
          have := congrArg Fin.val (v.injective h); dsimp [vlast] at this; omega)).symm⟩
      · simp only [hi, hj, ↓reduceIte]
        let i' : Fin n := ⟨i.val, by omega⟩
        have hnbi := hmid_nb i' (by dsimp [i']; omega) (by dsimp [i']; omega)
        rw [← mem_neighborFinset, hnbi, mem_erase, mem_erase]
        constructor
        · rintro ⟨_, hne, _⟩ heq
          exact hne (congrArg v (Fin.ext (by dsimp [i']; exact congrArg Fin.val heq.symm)))
        · intro hne
          refine ⟨fun h ↦ by
            have := congrArg Fin.val (v.injective h); dsimp [v0] at this; omega,
            fun h ↦ hne (Fin.ext (by
              have := congrArg Fin.val (v.injective h); dsimp [i'] at this; omega)),
            mem_univ _⟩

private lemma iso_k2WithThreeIndep_of_degree_profile {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (v : Fin 5 ≃ V)
    (hd0 : G.degree (v 0) = 2) (hd1 : G.degree (v 1) = 2) (hd2 : G.degree (v 2) = 2)
    (hd3 : G.degree (v 3) = 4) (hd4 : G.degree (v 4) = 4) :
    Nonempty (G ≃g k2WithThreeIndep) := by
  classical
  have hcard : Fintype.card V = 5 := by rw [← Fintype.card_congr v, Fintype.card_fin]
  have huniv : ∀ k : Fin 5, G.degree (v k) = 4 → ∀ x : V, x ≠ v k → G.Adj (v k) x := by
    intro k hdk x hx
    have hnb : G.neighborFinset (v k) = univ.erase (v k) := by
      refine eq_of_subset_of_card_le (fun y hy ↦ mem_erase.mpr
        ⟨((mem_neighborFinset G (v k) y).mp hy).ne', mem_univ y⟩) ?_
      rw [card_erase_of_mem (mem_univ _), card_univ, hcard, card_neighborFinset_eq_degree, hdk]
    exact (mem_neighborFinset G (v k) x).mp (hnb ▸ mem_erase.mpr ⟨hx, mem_univ x⟩)
  have h3_adj : ∀ x : V, x ≠ v 3 → G.Adj (v 3) x := huniv 3 hd3
  have h4_adj : ∀ x : V, x ≠ v 4 → G.Adj (v 4) x := huniv 4 hd4
  have hindep : ∀ i : Fin 5, i.val < 3 → G.neighborFinset (v i) = {v 3, v 4} := by
    intro i hi
    have hdi : G.degree (v i) = 2 := by fin_cases i <;> simp_all
    have h3m : v 3 ∈ G.neighborFinset (v i) :=
      (mem_neighborFinset G (v i) (v 3)).mpr (h3_adj (v i) (fun h ↦ by
        have := congrArg Fin.val (v.injective h); dsimp at this; omega)).symm
    have h4m : v 4 ∈ G.neighborFinset (v i) :=
      (mem_neighborFinset G (v i) (v 4)).mpr (h4_adj (v i) (fun h ↦ by
        have := congrArg Fin.val (v.injective h); dsimp at this; omega)).symm
    have hne34 : v 3 ≠ v 4 := fun h ↦ absurd (v.injective h) (by decide)
    have hsub : ({v 3, v 4} : Finset V) ⊆ G.neighborFinset (v i) := by
      intro x hx; rcases mem_insert.mp hx with rfl | hx
      · exact h3m
      · rw [mem_singleton.mp hx]; exact h4m
    exact (eq_of_subset_of_card_le hsub (by
      rw [card_neighborFinset_eq_degree, hdi, card_pair hne34])).symm
  let φ : Fin 2 ⊕ Fin 3 → Fin 5 := fun x ↦ match x with
    | Sum.inl i => ⟨i.val + 3, by omega⟩
    | Sum.inr j => ⟨j.val, by omega⟩
  let ψ : Fin 5 → Fin 2 ⊕ Fin 3 := fun i ↦
    if h : i.val < 3 then Sum.inr ⟨i.val, h⟩ else Sum.inl ⟨i.val - 3, by omega⟩
  have hleft : LeftInverse ψ φ := by
    intro x; cases x with
    | inl i => simp [φ, ψ, show ¬ (i.val + 3 < 3) by omega]
    | inr j => simp [φ, ψ, j.isLt]
  have hright : RightInverse ψ φ := by
    intro i; by_cases h : i.val < 3 <;> simp [φ, ψ, h, Fin.ext_iff]; omega
  let e : Fin 2 ⊕ Fin 3 ≃ V := ⟨v ∘ φ, ψ ∘ v.symm,
    fun x ↦ by simp [hleft x], fun y ↦ by simp [hright (v.symm y)]⟩
  refine ⟨RelIso.symm ⟨e, ?_⟩⟩
  intro x y
  cases x with
  | inl i =>
    cases y with
    | inl j =>
      simp only [e, Equiv.coe_fn_mk, comp_apply, φ, k2WithThreeIndep_adj]
      constructor
      · intro hadj heq; subst heq; exact G.loopless.irrefl _ hadj
      · intro hne
        fin_cases i <;> fin_cases j <;> simp_all
    | inr j =>
      simp only [e, Equiv.coe_fn_mk, comp_apply, φ, k2WithThreeIndep_adj, iff_true]
      fin_cases i
      · exact h3_adj (v ⟨j.val, by omega⟩) (fun h ↦ by
          have := congrArg Fin.val (v.injective h); dsimp at this; omega)
      · exact h4_adj (v ⟨j.val, by omega⟩) (fun h ↦ by
          have := congrArg Fin.val (v.injective h); dsimp at this; omega)
  | inr i =>
    cases y with
    | inl j =>
      simp only [e, Equiv.coe_fn_mk, comp_apply, φ, k2WithThreeIndep_adj, iff_true]
      fin_cases j
      · exact (h3_adj (v ⟨i.val, by omega⟩) (fun h ↦ by
          have := congrArg Fin.val (v.injective h); dsimp at this; omega)).symm
      · exact (h4_adj (v ⟨i.val, by omega⟩) (fun h ↦ by
          have := congrArg Fin.val (v.injective h); dsimp at this; omega)).symm
    | inr j =>
      simp only [e, Equiv.coe_fn_mk, comp_apply, φ, k2WithThreeIndep_adj, iff_false]
      intro hadj
      have hmem : v ⟨j.val, by omega⟩ ∈ G.neighborFinset (v ⟨i.val, by omega⟩) :=
        (mem_neighborFinset G _ _).mpr hadj
      rw [hindep ⟨i.val, by omega⟩ i.isLt, mem_insert, mem_singleton] at hmem
      rcases hmem with h | h <;>
        (have := congrArg Fin.val (v.injective h); dsimp at this; omega)

/-- **Rigidity for extremal non-Hamiltonian graphs**: a graph `G` on `n ≥ 3` vertices is
non-Hamiltonian with `(n - 1).choose 2 + 1` edges if and only if `G` is isomorphic to
`cliqueWithPendant n`, or `n = 5` and `G` is isomorphic to `k2WithThreeIndep`. -/
theorem not_isHamiltonian_and_card_edgeFinset_eq_iff {n : ℕ} {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcard : Fintype.card V = n) (hn : 3 ≤ n) :
    (¬ G.IsHamiltonian ∧ G.edgeFinset.card = (n - 1).choose 2 + 1) ↔
      Nonempty (G ≃g cliqueWithPendant n) ∨ (n = 5 ∧ Nonempty (G ≃g k2WithThreeIndep)) := by
  constructor
  · rintro ⟨hnot, hedge⟩
    let e0 : Fin n ≃ V := (Fintype.equivFinOfCardEq hcard).symm
    let v : Fin n ≃ V := (Tuple.sort fun i ↦ G.degree (e0 i)).trans e0
    have hmono : Monotone fun i ↦ G.degree (v i) := Tuple.monotone_sort fun i ↦ G.degree (e0 i)
    have hfail : ¬ ∀ k : Fin n, 2 * (k.val + 1) < n → G.degree (v k) ≤ k.val + 1 →
        n - (k.val + 1) ≤ G.degree (v ⟨n - 2 - k.val, sub_two_sub_val_lt hn k⟩) :=
      fun hchv ↦ hnot (isHamiltonian_of_chvatal v hn hmono hchv)
    push Not at hfail
    obtain ⟨k, hk, hd1, hd2⟩ := hfail
    have hbound := sum_deg_le_of_chvatal_violation v hn hmono hk hd1 (by omega)
    set t := k.val + 1
    have hch1 := two_mul_choose_two (n - 1)
    have hcht := two_mul_choose_two (n - t)
    have hdiff : (t - 1 : ℤ) * (2 * n - 3 * t - 4) ≤ 0 := by
      zify [show t ≤ n by omega, show 1 ≤ n - t by omega, show 1 ≤ n by omega,
        show 1 ≤ n - 1 by omega] at hch1 hcht hbound hedge ⊢
      nlinarith
    have hcases : t = 1 ∨ (t = 2 ∧ n = 5) := by
      have ht1 : (1 : ℤ) ≤ t := by omega
      have h2n : (4 * t + 2 : ℤ) ≤ 2 * n := by omega
      by_cases ht_eq : t = 1
      · exact .inl ht_eq
      · right
        have ht2 : (2 : ℤ) ≤ t := by omega
        have hfac : (0 : ℤ) ≤ 2 * n - 3 * t - 4 := by omega
        have hzero : (2 * n - 3 * t - 4 : ℤ) = 0 := by nlinarith
        omega
    have hsum : ∑ i : Fin n, G.degree (v i) = 2 * G.edgeFinset.card := by
      rw [Equiv.sum_comp v (fun x ↦ G.degree x), sum_degrees_eq_twice_card_edges]
    rcases hcases with ht1 | ⟨ht2, rfl⟩
    · left
      have hk0 : k.val = 0 := by omega
      have hub : ∀ i : Fin n, G.degree (v i) ≤
          if i.val = 0 then 1 else if i.val = n - 1 then n - 1 else n - 2 := by
        intro i
        split_ifs with h0 hlast
        · have : i = k := Fin.ext (by omega)
          rw [this]; omega
        · have := G.degree_lt_card_verts (v i); omega
        · have hle : i ≤ ⟨n - 2 - k.val, sub_two_sub_val_lt hn k⟩ := Fin.mk_le_mk.mpr (by omega)
          have hmi := hmono hle; dsimp only at hmi; omega
      have hsum_ub : ∑ i : Fin n,
          (if i.val = 0 then 1 else if i.val = n - 1 then n - 1 else n - 2) =
          2 * ((n - 1).choose 2 + 1) := by
        let i0 : Fin n := ⟨0, by omega⟩
        let il : Fin n := ⟨n - 1, by omega⟩
        have hne : il ≠ i0 := fun h ↦ by
          have := congrArg Fin.val h; dsimp [i0, il] at this; omega
        rw [← add_sum_erase _ _ (mem_univ i0),
          ← add_sum_erase _ _ (mem_erase.mpr ⟨hne, mem_univ il⟩)]
        have h0v : (if i0.val = 0 then 1 else if i0.val = n - 1 then n - 1 else n - 2) = 1 := rfl
        have hlv :
            (if il.val = 0 then 1 else if il.val = n - 1 then n - 1 else n - 2) = n - 1 := by
          simp [il, show n - 1 ≠ 0 by omega]
        have hmid : ∑ x ∈ (univ.erase i0).erase il,
            (if x.val = 0 then 1 else if x.val = n - 1 then n - 1 else n - 2) =
            ∑ _x ∈ (univ.erase i0).erase il, (n - 2) :=
          sum_congr rfl fun x hx ↦ by
            have h1 : x ≠ il := (mem_erase.mp hx).1
            have h2 : x ≠ i0 := (mem_erase.mp (mem_erase.mp hx).2).1
            have hv1 : x.val ≠ n - 1 := fun h ↦ h1 (Fin.ext h)
            have hv2 : x.val ≠ 0 := fun h ↦ h2 (Fin.ext h)
            simp [hv1, hv2]
        rw [h0v, hlv, hmid, sum_const, card_erase_of_mem (mem_erase.mpr ⟨hne, mem_univ il⟩),
          card_erase_of_mem (mem_univ i0), card_univ, Fintype.card_fin, smul_eq_mul,
          show n - 1 - 1 = n - 2 by omega]
        rw [show n - 1 - 1 = n - 2 by omega] at hch1
        zify [show 1 ≤ n by omega, show 2 ≤ n by omega] at hch1 ⊢
        nlinarith
      have hdeg_eq : ∀ i : Fin n, G.degree (v i) =
          if i.val = 0 then 1 else if i.val = n - 1 then n - 1 else n - 2 := by
        have heq_sum : ∑ i : Fin n, G.degree (v i) =
            ∑ i : Fin n, (if i.val = 0 then 1 else if i.val = n - 1 then n - 1 else n - 2) := by
          rw [hsum, hedge, hsum_ub]
        intro i
        exact (sum_eq_sum_iff_of_le (fun j _ ↦ hub j)).mp heq_sum i (mem_univ i)
      refine iso_cliqueWithPendant_of_degree_profile v hn ?_ ?_ ?_
      · simpa using hdeg_eq ⟨0, by omega⟩
      · intro i hi1 hi2
        have h := hdeg_eq i
        simp only [show i.val ≠ 0 by omega, show i.val ≠ n - 1 by omega, ↓reduceIte] at h
        exact h
      · have h := hdeg_eq ⟨n - 1, by omega⟩
        simpa [show n - 1 ≠ 0 by omega] using h
    · right
      refine ⟨rfl, ?_⟩
      have hk1 : k = 1 := Fin.ext (by omega)
      have h0 : G.degree (v 0) ≤ 2 := by
        have hmi := hmono (show (0 : Fin 5) ≤ k by rw [hk1]; decide)
        dsimp only at hmi; omega
      have h1 : G.degree (v 1) ≤ 2 := by rw [← hk1]; omega
      have h2 : G.degree (v 2) ≤ 2 := by
        have hidx : (⟨5 - 2 - k.val, sub_two_sub_val_lt hn k⟩ : Fin 5) = 2 :=
          Fin.ext (by dsimp; omega)
        rw [hidx] at hd2; omega
      have h3 : G.degree (v 3) ≤ 4 := by have := G.degree_lt_card_verts (v 3); omega
      have h4 : G.degree (v 4) ≤ 4 := by have := G.degree_lt_card_verts (v 4); omega
      rw [Fin.sum_univ_five] at hsum
      have htot : G.degree (v 0) + G.degree (v 1) + G.degree (v 2) + G.degree (v 3) +
          G.degree (v 4) = 14 := by
        rw [hsum, hedge]; decide
      exact iso_k2WithThreeIndep_of_degree_profile v (by omega) (by omega) (by omega)
        (by omega) (by omega)
  · intro h
    rcases h with he | ⟨rfl, he⟩
    · obtain ⟨e⟩ := he
      refine ⟨fun hH ↦ cliqueWithPendant_not_isHamiltonian hn ?_, ?_⟩
      · intro _
        obtain ⟨a, c, hc⟩ := hH (by rw [hcard]; omega)
        exact ⟨e a, c.map e.toHom, hc.map e.bijective⟩
      · rw [e.card_edgeFinset_eq, cliqueWithPendant_card_edgeFinset hn]
    · obtain ⟨e⟩ := he
      refine ⟨fun hH ↦ k2WithThreeIndep_not_isHamiltonian ?_, ?_⟩
      · intro _
        obtain ⟨a, c, hc⟩ := hH (by rw [hcard]; omega)
        exact ⟨e a, c.map e.toHom, hc.map e.bijective⟩
      · rw [e.card_edgeFinset_eq, k2WithThreeIndep_card_edgeFinset]; decide

/-- **Extremal number of the spanning cycle**: for all `n ≥ 3`,
`extremalNumber n (cycleGraph n) = (n - 1).choose 2 + 1`. -/
theorem extremalNumber_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    extremalNumber n (cycleGraph n) = (n - 1).choose 2 + 1 := by
  apply le_antisymm
  · have hle : extremalNumber (Fintype.card (Fin n)) (cycleGraph n) ≤ (n - 1).choose 2 + 1 := by
      rw [extremalNumber_le_iff]
      intro G _ hfree
      have hnot : ¬ G.IsHamiltonian := by
        rw [isHamiltonian_iff_cycleGraph_isContained (by rw [Fintype.card_fin]; exact hn),
          Fintype.card_fin]
        exact hfree
      have h := card_edgeFinset_le_of_not_isHamiltonian (G := G)
        (by rw [Fintype.card_fin]; exact hn) hnot
      rwa [Fintype.card_fin] at h
    rwa [Fintype.card_fin] at hle
  · let e : Fin (n - 1) ⊕ Fin 1 ≃ Fin n := Fintype.equivFinOfCardEq
      (by rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; omega)
    let G0 : SimpleGraph (Fin n) := (cliqueWithPendant n).map e.toEmbedding
    have hiso : cliqueWithPendant n ≃g G0 := Iso.map e (cliqueWithPendant n)
    have hnot : ¬ G0.IsHamiltonian := fun hH ↦ cliqueWithPendant_not_isHamiltonian hn fun _ ↦ by
      obtain ⟨a, c, hc⟩ := hH (by rw [Fintype.card_fin]; omega)
      exact ⟨hiso.symm a, c.map hiso.symm.toHom, hc.map hiso.symm.bijective⟩
    have hfree : (cycleGraph n).Free G0 := fun hcont ↦
      hnot ((isHamiltonian_iff_cycleGraph_isContained (by rw [Fintype.card_fin]; exact hn)).mpr
        (by rwa [Fintype.card_fin]))
    classical
    have hle := card_edgeFinset_le_extremalNumber hfree
    rw [Fintype.card_fin, ← hiso.card_edgeFinset_eq, cliqueWithPendant_card_edgeFinset hn] at hle
    exact hle

end ExtremalNonHamiltonian

section ExtremalNoHamiltonianPath

/-- **Extremal bound for graphs without a Hamiltonian path**: every graph on `n ≥ 2` vertices
without a Hamiltonian path has at most `(n - 1).choose 2` edges. -/
theorem card_edgeFinset_le_of_not_hasHamiltonianPath {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hn : 2 ≤ Fintype.card V)
    (hnot : ¬ G.HasHamiltonianPath) :
    G.edgeFinset.card ≤ (Fintype.card V - 1).choose 2 := by
  have hnot' : ¬ (apexCone G).IsHamiltonian := by
    rwa [← hasHamiltonianPath_iff_apexCone_isHamiltonian hn]
  have hub := card_edgeFinset_le_of_not_isHamiltonian (G := apexCone G)
    (by rw [Fintype.card_option]; omega) hnot'
  rw [card_edgeFinset_apexCone, Fintype.card_option, Nat.add_sub_cancel] at hub
  have hch1 := two_mul_choose_two (Fintype.card V)
  have hch2 := two_mul_choose_two (Fintype.card V - 1)
  have hsub : Fintype.card V - 1 - 1 = Fintype.card V - 2 := by omega
  rw [hsub] at hch2
  zify [show 1 ≤ Fintype.card V by omega, show 2 ≤ Fintype.card V by omega] at hch1 hch2 hub ⊢
  nlinarith

/-- **Rigidity for extremal graphs without a Hamiltonian path**: a graph `G` on `n ≥ 2` vertices
has no Hamiltonian path and `(n - 1).choose 2` edges if and only if `G` is isomorphic to
`cliqueDisjointSingleton n`, or `n = 4` and `G` is isomorphic to `K_{1, 3}`. -/
theorem not_hasHamiltonianPath_and_card_edgeFinset_eq_iff {n : ℕ} {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcard : Fintype.card V = n) (hn : 2 ≤ n) :
    (¬ G.HasHamiltonianPath ∧ G.edgeFinset.card = (n - 1).choose 2) ↔
      Nonempty (G ≃g cliqueDisjointSingleton n) ∨
        (n = 4 ∧ Nonempty (G ≃g completeBipartiteGraph (Fin 1) (Fin 3))) := by
  have hch : n.choose 2 + 1 = (n - 1).choose 2 + n := by
    have h1 := two_mul_choose_two n
    have h2 := two_mul_choose_two (n - 1)
    have hsub : n - 1 - 1 = n - 2 := by omega
    rw [hsub] at h2
    zify [show 1 ≤ n by omega, show 2 ≤ n by omega] at h1 h2 ⊢
    nlinarith
  constructor
  · rintro ⟨hnot, hedge⟩
    have hnot' : ¬ (apexCone G).IsHamiltonian := by
      rwa [← hasHamiltonianPath_iff_apexCone_isHamiltonian (by omega)]
    have hedge' : (apexCone G).edgeFinset.card = (n + 1 - 1).choose 2 + 1 := by
      rw [card_edgeFinset_apexCone, hedge, hcard, Nat.add_sub_cancel, hch]
    have hchar := (not_isHamiltonian_and_card_edgeFinset_eq_iff (G := apexCone G)
      (by rw [Fintype.card_option, hcard]) (by omega)).mp ⟨hnot', hedge'⟩
    rcases hchar with he | ⟨hn5, he⟩
    · obtain ⟨e⟩ := he
      left
      have hdeg_e : (cliqueWithPendant (n + 1)).degree (e none) = n := by
        rw [e.degree_eq, degree_apexCone_none, hcard]
      have he_none : e none = Sum.inl ⟨0, by omega⟩ := by
        cases hval : e none with
        | inr j =>
          rw [hval] at hdeg_e
          have h1 : (cliqueWithPendant (n + 1)).degree (Sum.inr j) = 1 := by
            rw [← card_neighborFinset_eq_degree]
            have hset : (cliqueWithPendant (n + 1)).neighborFinset (Sum.inr j) =
                {Sum.inl ⟨0, by omega⟩} := by
              ext x; cases x with | inl i => simp [Fin.ext_iff] | inr _ => simp
            rw [hset, card_singleton]
          omega
        | inl i =>
          by_cases hi : i.val = 0
          · exact congrArg Sum.inl (Fin.ext hi)
          · rw [hval] at hdeg_e
            have h2 : (cliqueWithPendant (n + 1)).degree (Sum.inl i) = n - 1 := by
              rw [← card_neighborFinset_eq_degree]
              have hset : (cliqueWithPendant (n + 1)).neighborFinset (Sum.inl i) =
                  (univ.erase i).image Sum.inl := by
                ext x; cases x with | inl j => simp [ne_comm] | inr _ => simp [hi]
              rw [hset, card_image_of_injective _ Sum.inl_injective,
                card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
              omega
            omega
      let inc : Fin (n - 1) ⊕ Fin 1 → Fin (n + 1 - 1) ⊕ Fin 1 := fun x ↦ match x with
        | Sum.inl i => Sum.inl ⟨i.val + 1, by omega⟩
        | Sum.inr j => Sum.inr j
      have hinc_ne : ∀ x, inc x ≠ e none := fun x h ↦ by
        rw [he_none] at h
        cases x with
        | inl i => simp only [inc, Sum.inl.injEq, Fin.ext_iff] at h; omega
        | inr _ => exact Sum.inr_ne_inl h
      let f : Fin (n - 1) ⊕ Fin 1 → V := fun x ↦
        (e.symm (inc x)).get (Option.isSome_iff_ne_none.mpr fun h ↦
          hinc_ne x (by rw [← h, e.apply_symm_apply]))
      have hf_some : ∀ x, some (f x) = e.symm (inc x) := fun x ↦ Option.some_get _
      have hf_inj : Function.Injective f := fun x y hxy ↦ by
        have h1 : e.symm (inc x) = e.symm (inc y) := by
          rw [← hf_some, ← hf_some, hxy]
        have h2 := e.symm.injective h1
        cases x <;> cases y <;> simp only [inc, Sum.inl.injEq, Sum.inr.injEq, Fin.ext_iff] at h2 ⊢
        · omega
        · exact absurd h2 Sum.inl_ne_inr
        · exact absurd h2 Sum.inr_ne_inl
        · omega
      have hf_bij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr
        ⟨hf_inj, by rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, hcard]; omega⟩
      refine ⟨RelIso.symm ⟨Equiv.ofBijective f hf_bij, ?_⟩⟩
      intro x y
      change G.Adj (f x) (f y) ↔ (cliqueDisjointSingleton n).Adj x y
      have h1 : G.Adj (f x) (f y) ↔ (apexCone G).Adj (some (f x)) (some (f y)) := Iff.rfl
      rw [h1, hf_some, hf_some, e.symm.map_rel_iff]
      cases x <;> cases y <;> simp [inc, Fin.ext_iff]
    · obtain ⟨e⟩ := he
      right
      have hn4 : n = 4 := by omega
      subst hn4
      refine ⟨rfl, ?_⟩
      have hdeg_e : k2WithThreeIndep.degree (e none) = 4 := by
        rw [e.degree_eq, degree_apexCone_none, hcard]
      obtain ⟨a, ha⟩ : ∃ a : Fin 2, e none = Sum.inl a := by
        cases hval : e none with
        | inl a => exact ⟨a, rfl⟩
        | inr j =>
          rw [hval] at hdeg_e
          have h2 : k2WithThreeIndep.degree (Sum.inr j) = 2 := by fin_cases j <;> decide
          omega
      let a' : Fin 2 := if a = 0 then 1 else 0
      have ha_ne : a' ≠ a := by fin_cases a <;> decide
      let inc : Fin 1 ⊕ Fin 3 → Fin 2 ⊕ Fin 3 := fun x ↦ match x with
        | Sum.inl _ => Sum.inl a'
        | Sum.inr j => Sum.inr j
      have hinc_ne : ∀ x, inc x ≠ e none := fun x h ↦ by
        rw [ha] at h
        cases x with
        | inl _ => exact ha_ne (Sum.inl.inj h)
        | inr _ => exact Sum.inr_ne_inl h
      let f : Fin 1 ⊕ Fin 3 → V := fun x ↦
        (e.symm (inc x)).get (Option.isSome_iff_ne_none.mpr fun h ↦
          hinc_ne x (by rw [← h, e.apply_symm_apply]))
      have hf_some : ∀ x, some (f x) = e.symm (inc x) := fun x ↦ Option.some_get _
      have hf_inj : Function.Injective f := fun x y hxy ↦ by
        have h1 : e.symm (inc x) = e.symm (inc y) := by
          rw [← hf_some, ← hf_some, hxy]
        have h2 := e.symm.injective h1
        cases x <;> cases y <;> simp only [inc] at h2
        · exact congrArg Sum.inl (Subsingleton.elim _ _)
        · exact absurd h2 Sum.inl_ne_inr
        · exact absurd h2 Sum.inr_ne_inl
        · exact congrArg Sum.inr (Sum.inr.inj h2)
      have hf_bij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr
        ⟨hf_inj, by rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, hcard]⟩
      refine ⟨RelIso.symm ⟨Equiv.ofBijective f hf_bij, ?_⟩⟩
      intro x y
      change G.Adj (f x) (f y) ↔ (completeBipartiteGraph (Fin 1) (Fin 3)).Adj x y
      have h1 : G.Adj (f x) (f y) ↔ (apexCone G).Adj (some (f x)) (some (f y)) := Iff.rfl
      rw [h1, hf_some, hf_some, e.symm.map_rel_iff]
      cases x <;> cases y <;> simp [inc]
  · intro h
    rcases h with he | ⟨rfl, he⟩
    · obtain ⟨e⟩ := he
      refine ⟨fun hP ↦ cliqueDisjointSingleton_not_hasHamiltonianPath hn
        (e.hasHamiltonianPath_iff.mp hP), ?_⟩
      rw [e.card_edgeFinset_eq, cliqueDisjointSingleton_card_edgeFinset hn]
    · obtain ⟨e⟩ := he
      classical
      refine ⟨fun hP ↦ starK13_not_hasHamiltonianPath (e.hasHamiltonianPath_iff.mp hP), ?_⟩
      rw [e.card_edgeFinset_eq, starK13_card_edgeFinset]; decide

end ExtremalNoHamiltonianPath

end SimpleGraph
