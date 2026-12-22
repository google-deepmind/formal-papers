module

public import PaperLib.GroupTheory.AsymptoticRigidity.OsajdaGroup.GirthObstruction
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Logic.Relation

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Logarithmic-Girth Bipartite Edge-Colored Graphs

Constructs, for every girth threshold `g : ℕ`, a finite connected nonempty simple bipartite
properly `5`-edge-colored graph `Z` with minimum degree at least `3`, maximum degree at most `5`,
no simple cycle of length in `[3, g]`, and vertex cardinality at most `2 * 100 ^ (max g 2 + 1)`.

## Construction overview

1. Consider `5` uniform permutations `π : Fin 5 → Equiv.Perm (Fin N)` with
   `N = 100 ^ (max g 2 + 1)`.
2. By exact permutation-constraint counting, the expected number of short colored cycles of even
   length `2k` (`1 ≤ k`, `2k ≤ max g 2`) — including parallel edges (`k = 1`) — is `< N / 2`.
3. Deleting one colored edge per short cycle produces a simple bipartite properly `5`-edge-colored
   graph on `2N` vertices with girth `> g` and more than `2 * (2N)` undirected edges.
4. Iteratively deleting vertices of degree `≤ 2` preserves `|E| > 2 |V|`, yielding a nonempty
   `3`-core; taking any connected component gives the desired logarithmic-girth graph.

## Main declarations

* `Group.LogGirthBipartiteGraph`: structure packaging a finite connected nonempty simple bipartite
  properly `5`-edge-colored graph with degrees in `[3, 5]`, girth `> g`, and `|V| ≤ 2 * 100^(g'+1)`.
* `Group.exists_logGirthBipartiteGraph`: existence of `LogGirthBipartiteGraph g` for every `g`.
-/

@[expose] public section

namespace Group

/-- A finite connected nonempty simple bipartite properly `5`-edge-colored graph with degrees in
`[3, 5]`, no simple cycle of length in `[3, g]`, and `|V| ≤ 2 * 100^(max g 2 + 1)`. -/
structure LogGirthBipartiteGraph (g : ℕ) where
  /-- Vertex type of the graph. -/
  V : Type
  /-- Finiteness of the vertex type. -/
  [fintypeV : Fintype V]
  /-- Decidable equality on vertices. -/
  [decEqV : DecidableEq V]
  /-- The graph has at least one vertex. -/
  nonemptyV : Nonempty V
  /-- Bipartition side of each vertex. -/
  side : V → Bool
  /-- Adjacency relation. -/
  adj : V → V → Prop
  /-- Decidability of adjacency. -/
  [decAdj : DecidableRel adj]
  /-- Adjacency is symmetric. -/
  symm : ∀ u v, adj u v → adj v u
  /-- Adjacency is irreflexive (no self-loops). -/
  irrefl : ∀ u, ¬ adj u u
  /-- Every edge crosses between the two bipartition sides. -/
  bipartite : ∀ u v, adj u v → side u ≠ side v
  /-- Edge-coloring function taking values in `Fin 5`. -/
  color : V → V → Fin 5
  /-- Edge colors are symmetric on edges. -/
  color_symm : ∀ u v, adj u v → color u v = color v u
  /-- Properness: distinct neighbors of a vertex receive distinct edge colors. -/
  color_proper :
    ∀ u v₁ v₂, adj u v₁ → adj u v₂ → color u v₁ = color u v₂ → v₁ = v₂
  /-- Minimum degree is at least `3`. -/
  minDeg : ∀ u : V, 3 ≤ (Finset.univ.filter (fun v ↦ adj u v)).card
  /-- The graph is connected. -/
  connected : ∀ u v : V, Relation.ReflTransGen adj u v
  /-- No simple cycle of length in `[3, g]`. -/
  girth : HasNoShortSimpleCycle adj g
  /-- Logarithmic-girth vertex bound `|V| ≤ 2 * 100 ^ (max g 2 + 1)`. -/
  card_le : Fintype.card V ≤ 2 * 100 ^ (max g 2 + 1)

attribute [instance] LogGirthBipartiteGraph.fintypeV
attribute [instance] LogGirthBipartiteGraph.decEqV
attribute [instance] LogGirthBipartiteGraph.decAdj

section PermConstraintCounting

private lemma card_perm_fixing_list_aux :
    ∀ (n : ℕ) {α : Type*} [Fintype α] [DecidableEq α] (l : List (α × α)),
      l.length = n → (l.map Prod.fst).Nodup → (l.map Prod.snd).Nodup →
      (Finset.univ.filter (fun σ : Equiv.Perm α ↦ ∀ p ∈ l, σ p.1 = p.2)).card =
        (Fintype.card α - l.length).factorial := by
  intro n
  induction n with
  | zero =>
    intro α _ _ l hlen _ _
    cases l with
    | nil => simp [Fintype.card_perm]
    | cons _ _ => simp at hlen
  | succ m ih =>
    intro α _ _ l hlen hnod1 hnod2
    cases l with
    | nil => simp at hlen
    | cons hd tl =>
    rcases hd with ⟨a, b⟩
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    simp only [List.map_cons, List.nodup_cons] at hnod1 hnod2
    rcases hnod1 with ⟨ha_not, htl1⟩
    rcases hnod2 with ⟨hb_not, htl2⟩
    let S := Finset.univ.filter (fun σ : Equiv.Perm α ↦ ∀ p ∈ (a, b) :: tl, σ p.1 = p.2)
    let T := Finset.univ.filter
      (fun σ : Equiv.Perm α ↦ σ a = a ∧ ∀ p ∈ tl, σ p.1 = Equiv.swap a b p.2)
    have hST : S.card = T.card := by
      refine Finset.card_bij (fun σ _ ↦ Equiv.swap a b * σ) ?_ ?_ ?_
      · intro σ hσ
        have h := (Finset.mem_filter.mp hσ).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
        · simp [Equiv.Perm.mul_apply, h (a, b) (List.mem_cons_self ..)]
        · intro p hp
          simp [Equiv.Perm.mul_apply, h p (List.mem_cons_of_mem _ hp)]
      · intro σ₁ _ σ₂ _ heq
        exact mul_left_cancel heq
      · intro τ hτ
        rcases (Finset.mem_filter.mp hτ).2 with ⟨hτa, hτtl⟩
        refine ⟨Equiv.swap a b * τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
          by simp [← mul_assoc]⟩
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hptl
        · simp [Equiv.Perm.mul_apply, hτa]
        · simp [Equiv.Perm.mul_apply, hτtl p hptl]
    rw [hST]
    have htl_mem : ∀ p ∈ tl, p.1 ≠ a ∧ Equiv.swap a b p.2 ≠ a := by
      intro p hp
      constructor
      · intro h1; exact ha_not (List.mem_map.mpr ⟨p, hp, h1⟩)
      · intro h2
        have hpb : p.2 = b := by
          have := congrArg (Equiv.swap a b) h2
          simpa using this
        exact hb_not (List.mem_map.mpr ⟨p, hp, hpb⟩)
    let tl' : List ({x : α // x ≠ a} × {x : α // x ≠ a}) :=
      tl.attach.map fun ⟨p, hp⟩ ↦
        (⟨p.1, (htl_mem p hp).1⟩, ⟨Equiv.swap a b p.2, (htl_mem p hp).2⟩)
    have htl'_len : tl'.length = tl.length := by simp [tl']
    have htl'_nod1 : (tl'.map Prod.fst).Nodup := by
      rw [show tl'.map Prod.fst =
          tl.attach.map (fun ⟨p, hp⟩ ↦ (⟨p.1, (htl_mem p hp).1⟩ : {x : α // x ≠ a})) by
        simp [tl', List.map_map, Function.comp_def]]
      refine List.Nodup.of_map Subtype.val ?_
      have hmap : (tl.attach.map fun x ↦ x.val.1) = tl.map Prod.fst :=
        List.attach_map_val (l := tl) (f := Prod.fst)
      simpa [List.map_map, Function.comp_def, hmap] using htl1
    have htl'_nod2 : (tl'.map Prod.snd).Nodup := by
      rw [show tl'.map Prod.snd =
          tl.attach.map (fun ⟨p, hp⟩ ↦ (⟨Equiv.swap a b p.2, (htl_mem p hp).2⟩ :
            {x : α // x ≠ a})) by
        simp [tl', List.map_map, Function.comp_def]]
      refine List.Nodup.of_map Subtype.val ?_
      have hmap : (tl.attach.map fun x ↦ Equiv.swap a b x.val.2) =
          (tl.map Prod.snd).map (Equiv.swap a b) := by
        rw [List.attach_map_val (l := tl) (f := fun p : α × α ↦ Equiv.swap a b p.2), List.map_map]
        rfl
      simpa [List.map_map, Function.comp_def, hmap] using htl2.map (Equiv.swap a b).injective
    let T' := Finset.univ.filter
      (fun ρ : Equiv.Perm {x : α // x ≠ a} ↦ ∀ q ∈ tl', ρ q.1 = q.2)
    have hTT' : T.card = T'.card := by
      refine Finset.card_bij
        (fun τ hτ ↦
          let hτa : τ a = a := (Finset.mem_filter.mp hτ).2.1
          { toFun := fun x ↦ ⟨τ x.val, fun h ↦ x.property (τ.injective (h.trans hτa.symm))⟩
            invFun := fun x ↦ ⟨τ.symm x.val, fun h ↦ x.property (by
              have := congrArg τ h; rwa [τ.apply_symm_apply, hτa] at this)⟩
            left_inv := fun x ↦ Subtype.ext (τ.symm_apply_apply x.val)
            right_inv := fun x ↦ Subtype.ext (τ.apply_symm_apply x.val) }) ?_ ?_ ?_
      · intro τ hτ
        rcases (Finset.mem_filter.mp hτ).2 with ⟨_, hτtl⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        intro q hq
        rcases List.mem_map.mp hq with ⟨⟨p, hp⟩, _, rfl⟩
        exact Subtype.ext (hτtl p hp)
      · intro τ₁ hτ₁ τ₂ hτ₂ heq
        have h1 : τ₁ a = a := (Finset.mem_filter.mp hτ₁).2.1
        have h2 : τ₂ a = a := (Finset.mem_filter.mp hτ₂).2.1
        ext x
        by_cases hx : x = a
        · subst hx; exact h1.trans h2.symm
        · exact congrArg Subtype.val (Equiv.Perm.ext_iff.mp heq ⟨x, hx⟩)
      · intro ρ hρ
        have hρtl := (Finset.mem_filter.mp hρ).2
        let τ : Equiv.Perm α :=
          { toFun := fun x ↦ if hx : x = a then a else (ρ ⟨x, hx⟩).val
            invFun := fun x ↦ if hx : x = a then a else (ρ.symm ⟨x, hx⟩).val
            left_inv := fun x ↦ by
              by_cases hx : x = a
              · simp [hx]
              · simp only [hx, ↓reduceDIte]
                have hne : (ρ ⟨x, hx⟩).val ≠ a := (ρ ⟨x, hx⟩).property
                simp only [hne, ↓reduceDIte]
                exact congrArg Subtype.val (ρ.symm_apply_apply ⟨x, hx⟩)
            right_inv := fun x ↦ by
              by_cases hx : x = a
              · simp [hx]
              · simp only [hx, ↓reduceDIte]
                have hne : (ρ.symm ⟨x, hx⟩).val ≠ a := (ρ.symm ⟨x, hx⟩).property
                simp only [hne, ↓reduceDIte]
                exact congrArg Subtype.val (ρ.apply_symm_apply ⟨x, hx⟩) }
        have hτT : τ ∈ T := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [τ], ?_⟩
          intro p hp
          have hq :
              (⟨p.1, (htl_mem p hp).1⟩, ⟨Equiv.swap a b p.2, (htl_mem p hp).2⟩) ∈ tl' :=
            List.mem_map.mpr ⟨⟨p, hp⟩, List.mem_attach _ _, rfl⟩
          have hval := congrArg Subtype.val (hρtl _ hq)
          simpa [τ, (htl_mem p hp).1] using hval
        refine ⟨τ, hτT, ?_⟩
        ext x
        simp [τ, x.property]
    rw [hTT']
    have hih : T'.card = (Fintype.card {x : α // x ≠ a} - tl'.length).factorial := by
      convert ih tl' (htl'_len.trans hlen) htl'_nod1 htl'_nod2
    rw [hih, htl'_len]
    have hcard_sub : Fintype.card {x : α // x ≠ a} = Fintype.card α - 1 := by
      rw [Fintype.card_subtype,
        show Finset.univ.filter (fun x : α ↦ x ≠ a) = Finset.univ.erase a by ext x; simp,
        Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ]
    rw [hcard_sub, List.length_cons]
    congr 1
    omega

private lemma card_perm_fixing_list {α : Type*} [Fintype α] [DecidableEq α]
    (l : List (α × α)) (hnod1 : (l.map Prod.fst).Nodup) (hnod2 : (l.map Prod.snd).Nodup) :
    (Finset.univ.filter (fun σ : Equiv.Perm α ↦ ∀ p ∈ l, σ p.1 = p.2)).card =
      (Fintype.card α - l.length).factorial :=
  card_perm_fixing_list_aux l.length l rfl hnod1 hnod2

private lemma factorial_mul_pow_le_factorial (N m B : ℕ) (hm : m ≤ B) (hB : B ≤ N) :
    (N - m).factorial * (N - B) ^ m ≤ N.factorial := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : (N - m).factorial = (N - m) * (N - (m + 1)).factorial := by
      have hsub : N - m = (N - (m + 1)) + 1 := by omega
      rw [hsub, Nat.factorial_succ]
    have hle : N - B ≤ N - m := by omega
    calc (N - (m + 1)).factorial * (N - B) ^ (m + 1)
        = ((N - (m + 1)).factorial * (N - B)) * (N - B) ^ m := by
            rw [pow_succ, mul_assoc]
            ring_nf
      _ ≤ ((N - (m + 1)).factorial * (N - m)) * (N - B) ^ m :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hle)
      _ = (N - m).factorial * (N - B) ^ m := by rw [mul_comm _ (N - m), ← h1]
      _ ≤ N.factorial := ih (by omega)

end PermConstraintCounting

section ShortCycleDeletion

/-- A colored cycle specification of length `2k` (`k ≥ 1`) in a `5`-permutation bipartite
multigraph on `Fin N + Fin N`. When `k = 1`, this represents a parallel edge (two distinct colors
sharing the same endpoints). -/
private structure CycleSpec (N k : ℕ) where
  v : Fin k → Fin N
  w : Fin k → Fin N
  c₁ : Fin k → Fin 5
  c₂ : Fin k → Fin 5
  v_inj : Function.Injective v
  w_inj : Function.Injective w
  c_ne_same : ∀ i : Fin k, c₁ i ≠ c₂ i
  c_ne_next : ∀ i : Fin k, c₂ i ≠ c₁ ⟨(i.val + 1) % k, Nat.mod_lt _ (Fin.pos i)⟩

private def CycleSpec.RealizedBy {N k : ℕ} (cs : CycleSpec N k)
    (π : Fin 5 → Equiv.Perm (Fin N)) : Prop :=
  ∀ i : Fin k, π (cs.c₁ i) (cs.v i) = cs.w i ∧
    π (cs.c₂ i) (cs.v ⟨(i.val + 1) % k, Nat.mod_lt _ (Fin.pos i)⟩) = cs.w i

private instance {N k : ℕ} (cs : CycleSpec N k) (π : Fin 5 → Equiv.Perm (Fin N)) :
    Decidable (cs.RealizedBy π) :=
  Fintype.decidableForallFintype

private def cycleSpecToTuple {N k : ℕ} (cs : CycleSpec N k) :
    (Fin k → Fin N) × (Fin k → Fin N) × (Fin k → Fin 5) × (Fin k → Fin 5) :=
  (cs.v, cs.w, cs.c₁, cs.c₂)

private lemma cycleSpecToTuple_injective (N k : ℕ) :
    Function.Injective (@cycleSpecToTuple N k) := by
  intro a b h
  cases a; cases b
  simp only [cycleSpecToTuple, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl⟩
  rfl

private def cycleSpecConstraints {N k : ℕ} (cs : CycleSpec N k) (c : Fin 5) :
    List (Fin N × Fin N) :=
  ((List.finRange k).filter (fun i ↦ cs.c₁ i = c)).map (fun i ↦ (cs.v i, cs.w i)) ++
  ((List.finRange k).filter (fun i ↦ cs.c₂ i = c)).map
    (fun i ↦ (cs.v ⟨(i.val + 1) % k, Nat.mod_lt _ (Fin.pos i)⟩, cs.w i))

private lemma cycleSpecConstraints_nodup_fst {N k : ℕ} (cs : CycleSpec N k) (c : Fin 5) :
    ((cycleSpecConstraints cs c).map Prod.fst).Nodup := by
  unfold cycleSpecConstraints
  rw [List.map_append, List.nodup_append]
  refine ⟨?_, ?_, ?_⟩
  · rw [List.map_map]
    refine ((List.nodup_finRange k).filter _).map ?_
    intro i j hij; exact cs.v_inj hij
  · rw [List.map_map]
    refine ((List.nodup_finRange k).filter _).map ?_
    intro i j hij
    have hidx := cs.v_inj hij
    have hmod : (i.val + 1) % k = (j.val + 1) % k := congrArg Fin.val hidx
    have hk : 0 < k := Fin.pos i
    have hi := i.isLt; have hj := j.isLt
    apply Fin.ext
    by_cases hi' : i.val + 1 = k <;> by_cases hj' : j.val + 1 = k
    · omega
    · rw [hi', Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hmod; omega
    · rw [hj', Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hmod; omega
    · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod; omega
  · intro x hx1 y hy2 heq
    subst heq
    rw [List.map_map] at hx1 hy2
    rcases List.mem_map.mp hx1 with ⟨i, hi, hxi⟩
    rcases List.mem_map.mp hy2 with ⟨j, hj, hxj⟩
    have hc1 : cs.c₁ i = c := of_decide_eq_true (List.mem_filter.mp hi).2
    have hc2 : cs.c₂ j = c := of_decide_eq_true (List.mem_filter.mp hj).2
    have hidx : i = ⟨(j.val + 1) % k, Nat.mod_lt _ (Fin.pos j)⟩ := cs.v_inj (hxi.trans hxj.symm)
    have hne := cs.c_ne_next j
    rw [← hidx, hc1, hc2] at hne
    exact hne rfl

private lemma cycleSpecConstraints_nodup_snd {N k : ℕ} (cs : CycleSpec N k) (c : Fin 5) :
    ((cycleSpecConstraints cs c).map Prod.snd).Nodup := by
  unfold cycleSpecConstraints
  rw [List.map_append, List.nodup_append]
  refine ⟨?_, ?_, ?_⟩
  · rw [List.map_map]
    exact ((List.nodup_finRange k).filter _).map fun _ _ h ↦ cs.w_inj h
  · rw [List.map_map]
    exact ((List.nodup_finRange k).filter _).map fun _ _ h ↦ cs.w_inj h
  · intro x hx1 y hy2 heq
    subst heq
    rw [List.map_map] at hx1 hy2
    rcases List.mem_map.mp hx1 with ⟨i, hi, hxi⟩
    rcases List.mem_map.mp hy2 with ⟨j, hj, hxj⟩
    have hc1 : cs.c₁ i = c := of_decide_eq_true (List.mem_filter.mp hi).2
    have hc2 : cs.c₂ j = c := of_decide_eq_true (List.mem_filter.mp hj).2
    have hidx : i = j := cs.w_inj (hxi.trans hxj.symm)
    subst hidx
    exact cs.c_ne_same i (hc1.trans hc2.symm)

private lemma cycleSpecConstraints_sum_length {N k : ℕ} (cs : CycleSpec N k) :
    ∑ c : Fin 5, (cycleSpecConstraints cs c).length = 2 * k := by
  have h1 : ∀ c : Fin 5, (cycleSpecConstraints cs c).length =
      ((Finset.univ : Finset (Fin k)).filter (fun i ↦ cs.c₁ i = c)).card +
      ((Finset.univ : Finset (Fin k)).filter (fun i ↦ cs.c₂ i = c)).card := by
    intro c
    unfold cycleSpecConstraints
    rw [List.length_append, List.length_map, List.length_map]
    have hlen : ∀ (f : Fin k → Fin 5),
        ((List.finRange k).filter (fun i ↦ decide (f i = c))).length =
          ((Finset.univ : Finset (Fin k)).filter (fun i ↦ f i = c)).card := by
      intro f
      rw [← List.toFinset_card_of_nodup ((List.nodup_finRange k).filter _)]
      congr 1; ext i
      simp
    exact congrArg₂ (· + ·) (hlen cs.c₁) (hlen cs.c₂)
  simp_rw [h1, Finset.sum_add_distrib]
  have hf : ∀ (f : Fin k → Fin 5),
      ∑ c : Fin 5, ((Finset.univ : Finset (Fin k)).filter (fun i ↦ f i = c)).card = k := by
    intro f
    rw [← Finset.card_eq_sum_card_fiberwise (f := f) (s := Finset.univ) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  rw [hf cs.c₁, hf cs.c₂]
  omega

private lemma realizedBy_iff_constraints {N k : ℕ} (cs : CycleSpec N k)
    (π : Fin 5 → Equiv.Perm (Fin N)) :
    cs.RealizedBy π ↔ ∀ c : Fin 5, ∀ p ∈ cycleSpecConstraints cs c, π c p.1 = p.2 := by
  constructor
  · intro h c p hp
    unfold cycleSpecConstraints at hp
    rcases List.mem_append.mp hp with hp1 | hp2
    · rcases List.mem_map.mp hp1 with ⟨i, hi, rfl⟩
      have hc : cs.c₁ i = c := of_decide_eq_true (List.mem_filter.mp hi).2
      rw [← hc]; exact (h i).1
    · rcases List.mem_map.mp hp2 with ⟨i, hi, rfl⟩
      have hc : cs.c₂ i = c := of_decide_eq_true (List.mem_filter.mp hi).2
      rw [← hc]; exact (h i).2
  · intro h i
    constructor
    · refine h (cs.c₁ i) (cs.v i, cs.w i) ?_
      unfold cycleSpecConstraints
      refine List.mem_append_left _ (List.mem_map.mpr ⟨i, ?_, rfl⟩)
      exact List.mem_filter.mpr ⟨List.mem_finRange i, decide_eq_true rfl⟩
    · refine h (cs.c₂ i) (cs.v ⟨(i.val + 1) % k, Nat.mod_lt _ (Fin.pos i)⟩, cs.w i) ?_
      unfold cycleSpecConstraints
      refine List.mem_append_right _ (List.mem_map.mpr ⟨i, ?_, rfl⟩)
      exact List.mem_filter.mpr ⟨List.mem_finRange i, decide_eq_true rfl⟩

private lemma card_realizing_perms_mul_le {N k : ℕ} (cs : CycleSpec N k) (h2k : 2 * k ≤ N) :
    (Finset.univ.filter (fun π : Fin 5 → Equiv.Perm (Fin N) ↦ cs.RealizedBy π)).card *
      (N - 2 * k) ^ (2 * k) ≤ Fintype.card (Fin 5 → Equiv.Perm (Fin N)) := by
  let A : Fin 5 → Finset (Equiv.Perm (Fin N)) := fun c ↦
    Finset.univ.filter
      (fun σ : Equiv.Perm (Fin N) ↦ ∀ p ∈ cycleSpecConstraints cs c, σ p.1 = p.2)
  have hfilt : Finset.univ.filter (fun π : Fin 5 → Equiv.Perm (Fin N) ↦ cs.RealizedBy π) =
      Fintype.piFinset A := by
    ext π
    simp [A, Fintype.mem_piFinset, realizedBy_iff_constraints]
  rw [hfilt, Fintype.card_piFinset]
  have hcardA : ∀ c : Fin 5, (A c).card = (N - (cycleSpecConstraints cs c).length).factorial := by
    intro c
    simpa [A, Fintype.card_fin] using card_perm_fixing_list (cycleSpecConstraints cs c)
      (cycleSpecConstraints_nodup_fst cs c) (cycleSpecConstraints_nodup_snd cs c)
  have hlen_le : ∀ c : Fin 5, (cycleSpecConstraints cs c).length ≤ 2 * k := by
    intro c
    have hsum := cycleSpecConstraints_sum_length cs
    have hmem : c ∈ (Finset.univ : Finset (Fin 5)) := Finset.mem_univ c
    have hle := Finset.single_le_sum (f := fun x : Fin 5 ↦ (cycleSpecConstraints cs x).length)
      (fun _ _ ↦ Nat.zero_le _) hmem
    omega
  have hpow_split : (N - 2 * k) ^ (2 * k) =
      ∏ c : Fin 5, (N - 2 * k) ^ (cycleSpecConstraints cs c).length := by
    rw [← cycleSpecConstraints_sum_length cs, Finset.prod_pow_eq_pow_sum]
  rw [hpow_split, ← Finset.prod_mul_distrib]
  have hcardΩ : Fintype.card (Fin 5 → Equiv.Perm (Fin N)) = ∏ _c : Fin 5, N.factorial := by
    simp [Fintype.card_pi, Fintype.card_perm]
  rw [hcardΩ]
  refine Finset.prod_le_prod fun c _ ↦ ?_
  rw [hcardA c]
  exact factorial_mul_pow_le_factorial N (cycleSpecConstraints cs c).length (2 * k) (hlen_le c) h2k

private lemma exists_good_five_perms (g : ℕ) :
    let g' := max g 2
    let N := 100 ^ (g' + 1)
    ∃ π : Fin 5 → Equiv.Perm (Fin N),
      ∃ E_good : Finset (Fin 5 × Fin N),
        2 * E_good.card ≥ 9 * N ∧
        (∀ (k : ℕ) (_ : 1 ≤ k) (_ : 2 * k ≤ g') (cs : CycleSpec N k),
          cs.RealizedBy π → ∃ i : Fin k, (cs.c₁ i, cs.v i) ∉ E_good) := by
  intro g' N
  classical
  let Ω := Fin 5 → Equiv.Perm (Fin N)
  have hN_ge : 2 * g' ≤ N := by
    have h1 : 100 ^ (g' + 1) ≥ 100 * (g' + 1) := by
      induction g' with
      | zero => decide
      | succ m ih =>
        calc 100 ^ (m + 2) = 100 * 100 ^ (m + 1) := by rw [pow_succ, mul_comm]
          _ ≥ 100 * (100 * (m + 1)) := Nat.mul_le_mul_left 100 ih
          _ ≥ 100 * (m + 2) := by omega
    omega
  -- Finite type of CycleSpec N k via embedding into tuples
  let specs (k : ℕ) : Finset (CycleSpec N k) := by
    let instF : Fintype (CycleSpec N k) := Fintype.ofInjective _ (cycleSpecToTuple_injective N k)
    exact @Finset.univ (CycleSpec N k) instF
  have hspecs_card : ∀ k : ℕ, (specs k).card ≤ (5 * N) ^ (2 * k) := by
    intro k
    let instF : Fintype (CycleSpec N k) := Fintype.ofInjective _ (cycleSpecToTuple_injective N k)
    have hle : @Fintype.card (CycleSpec N k) instF ≤
        Fintype.card
          ((Fin k → Fin N) × (Fin k → Fin N) × (Fin k → Fin 5) × (Fin k → Fin 5)) :=
      @Fintype.card_le_of_injective _ _ instF _ _ (cycleSpecToTuple_injective N k)
    have hrhs : Fintype.card
        ((Fin k → Fin N) × (Fin k → Fin N) × (Fin k → Fin 5) × (Fin k → Fin 5)) =
        (5 * N) ^ (2 * k) := by
      simp only [Fintype.card_prod, Fintype.card_pi, Fintype.card_fin, Finset.prod_const,
        Finset.card_univ]
      rw [show 2 * k = k + k by omega, pow_add, mul_pow]
      ring
    simpa [specs, ← hrhs] using hle
  let badCount (k : ℕ) (π : Ω) : ℕ := ((specs k).filter (fun cs ↦ cs.RealizedBy π)).card
  have hsum_k : ∀ k : ℕ, 1 ≤ k → 2 * k ≤ g' →
      ∑ π : Ω, badCount k π ≤ 10 ^ (2 * k) * Fintype.card Ω := by
    intro k hk1 hk2
    have h2kN : 2 * k ≤ N := by omega
    have hN_pos : 0 < N - 2 * k := by omega
    have hpow_pos : 0 < (N - 2 * k) ^ (2 * k) := Nat.pow_pos hN_pos
    have hmul : (∑ π : Ω, badCount k π) * (N - 2 * k) ^ (2 * k) ≤
        (5 * N) ^ (2 * k) * Fintype.card Ω := by
      calc (∑ π : Ω, badCount k π) * (N - 2 * k) ^ (2 * k)
          = (∑ cs ∈ specs k, (Finset.univ.filter (fun π : Ω ↦ cs.RealizedBy π)).card) *
              (N - 2 * k) ^ (2 * k) := by
                congr 1
                simp only [badCount, Finset.card_filter]
                exact Finset.sum_comm
        _ = ∑ cs ∈ specs k,
              (Finset.univ.filter (fun π : Ω ↦ cs.RealizedBy π)).card *
                (N - 2 * k) ^ (2 * k) := Finset.sum_mul ..
        _ ≤ ∑ _cs ∈ specs k, Fintype.card Ω :=
              Finset.sum_le_sum fun cs _ ↦ card_realizing_perms_mul_le cs h2kN
        _ = (specs k).card * Fintype.card Ω := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ (5 * N) ^ (2 * k) * Fintype.card Ω := Nat.mul_le_mul_right _ (hspecs_card k)
    have hN_le : N ≤ 2 * (N - 2 * k) := by omega
    have h5N_le : (5 * N) ^ (2 * k) ≤ 10 ^ (2 * k) * (N - 2 * k) ^ (2 * k) := by
      calc (5 * N) ^ (2 * k) ≤ (5 * (2 * (N - 2 * k))) ^ (2 * k) :=
              Nat.pow_le_pow_left (Nat.mul_le_mul_left 5 hN_le) _
        _ = (10 * (N - 2 * k)) ^ (2 * k) := by congr 1; omega
        _ = 10 ^ (2 * k) * (N - 2 * k) ^ (2 * k) := mul_pow ..
    have hle2 : (∑ π : Ω, badCount k π) * (N - 2 * k) ^ (2 * k) ≤
        (10 ^ (2 * k) * Fintype.card Ω) * (N - 2 * k) ^ (2 * k) := by
      calc (∑ π : Ω, badCount k π) * (N - 2 * k) ^ (2 * k)
          ≤ (5 * N) ^ (2 * k) * Fintype.card Ω := hmul
        _ ≤ (10 ^ (2 * k) * (N - 2 * k) ^ (2 * k)) * Fintype.card Ω :=
              Nat.mul_le_mul_right _ h5N_le
        _ = (10 ^ (2 * k) * Fintype.card Ω) * (N - 2 * k) ^ (2 * k) := by ring
    exact Nat.le_of_mul_le_mul_right hle2 hpow_pos
  let ks : Finset ℕ := Finset.Icc 1 (g' / 2)
  let totalBad (π : Ω) : ℕ := ∑ k ∈ ks, badCount k π
  have hsum_total : ∑ π : Ω, totalBad π ≤ (N / 2) * Fintype.card Ω := by
    have h1 : ∑ π : Ω, totalBad π = ∑ k ∈ ks, ∑ π : Ω, badCount k π := Finset.sum_comm
    rw [h1]
    have h2 :
        ∑ k ∈ ks, ∑ π : Ω, badCount k π ≤ ∑ _k ∈ ks, 10 ^ g' * Fintype.card Ω := by
      refine Finset.sum_le_sum fun k hk ↦ ?_
      rcases Finset.mem_Icc.mp hk with ⟨hk1, hk2⟩
      have h2k : 2 * k ≤ g' := by omega
      exact (hsum_k k hk1 h2k).trans
        (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) h2k))
    have hks_card : ks.card ≤ g' := by simp [ks]; omega
    have hbound : g' * 10 ^ g' ≤ N / 2 := by
      have hpow : 100 ^ (g' + 1) = 100 * 10 ^ g' * 10 ^ g' := by
        rw [pow_succ', show (100 : ℕ) = 10 * 10 by decide, mul_pow]
        ring
      have hg_le : 2 * g' ≤ 100 * 10 ^ g' := by
        have h10 : g' ≤ 10 ^ g' := Nat.le_of_lt (Nat.lt_pow_self (by decide))
        omega
      have hmul2 : 2 * (g' * 10 ^ g') ≤ N := by
        dsimp only [N]
        rw [hpow]
        have : 2 * (g' * 10 ^ g') = (2 * g') * 10 ^ g' := by ring
        rw [this]
        exact Nat.mul_le_mul_right (10 ^ g') hg_le
      omega
    calc ∑ k ∈ ks, ∑ π : Ω, badCount k π
        ≤ ∑ _k ∈ ks, 10 ^ g' * Fintype.card Ω := h2
      _ = ks.card * (10 ^ g' * Fintype.card Ω) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ g' * (10 ^ g' * Fintype.card Ω) := Nat.mul_le_mul_right _ hks_card
      _ = (g' * 10 ^ g') * Fintype.card Ω := by ring
      _ ≤ (N / 2) * Fintype.card Ω := Nat.mul_le_mul_right _ hbound
  have hΩ_ne : (Finset.univ : Finset Ω).Nonempty := ⟨fun _ ↦ 1, Finset.mem_univ _⟩
  obtain ⟨π, _, hπ_le⟩ : ∃ π ∈ (Finset.univ : Finset Ω), totalBad π ≤ N / 2 := by
    by_contra hall
    push Not at hall
    have hgt : (N / 2) * Fintype.card Ω < ∑ π : Ω, totalBad π := by
      have hcard_pos : 0 < Fintype.card Ω := Fintype.card_pos_iff.mpr ⟨fun _ ↦ 1⟩
      calc (N / 2) * Fintype.card Ω
          = ∑ _π : Ω, (N / 2) := by
              rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
        _ < ∑ π : Ω, totalBad π := Finset.sum_lt_sum_of_nonempty hΩ_ne fun x hx ↦ hall x hx
    omega
  let badEdges : Finset (Fin 5 × Fin N) :=
    ks.biUnion fun k ↦
      if hk : 0 < k then
        ((specs k).filter (fun cs ↦ cs.RealizedBy π)).image
          (fun cs ↦ (cs.c₁ ⟨0, hk⟩, cs.v ⟨0, hk⟩))
      else ∅
  have hbad_card : badEdges.card ≤ N / 2 := by
    calc badEdges.card
        ≤ ∑ k ∈ ks, (if hk : 0 < k then
            ((specs k).filter (fun cs ↦ cs.RealizedBy π)).image
              (fun cs ↦ (cs.c₁ ⟨0, hk⟩, cs.v ⟨0, hk⟩)) else ∅).card :=
            Finset.card_biUnion_le
      _ ≤ ∑ k ∈ ks, badCount k π := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            have hkpos : 0 < k := by have := (Finset.mem_Icc.mp hk).1; omega
            simp only [hkpos, ↓reduceDIte]
            exact Finset.card_image_le
      _ = totalBad π := rfl
      _ ≤ N / 2 := hπ_le
  let E_good : Finset (Fin 5 × Fin N) := Finset.univ \ badEdges
  refine ⟨π, E_good, ?_, ?_⟩
  · have hsub : badEdges ⊆ (Finset.univ : Finset (Fin 5 × Fin N)) := Finset.subset_univ _
    have hcard_univ : (Finset.univ : Finset (Fin 5 × Fin N)).card = 5 * N := by
      simp [Fintype.card_prod]
    have hEcard : E_good.card = 5 * N - badEdges.card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hcard_univ]
    omega
  · intro k hk1 hk2 cs hreal
    have hk_mem : k ∈ ks := Finset.mem_Icc.mpr ⟨hk1, by omega⟩
    have hkpos : 0 < k := by omega
    refine ⟨⟨0, hkpos⟩, ?_⟩
    intro hmem
    have hnotbad : (cs.c₁ ⟨0, hkpos⟩, cs.v ⟨0, hkpos⟩) ∉ badEdges :=
      (Finset.mem_sdiff.mp hmem).2
    apply hnotbad
    refine Finset.mem_biUnion.mpr ⟨k, hk_mem, ?_⟩
    simp only [hkpos, ↓reduceDIte]
    have hcs_mem : cs ∈ specs k := by
      let instF : Fintype (CycleSpec N k) := Fintype.ofInjective _ (cycleSpecToTuple_injective N k)
      exact @Finset.mem_univ (CycleSpec N k) instF cs
    exact Finset.mem_image.mpr ⟨cs, Finset.mem_filter.mpr ⟨hcs_mem, hreal⟩, rfl⟩

end ShortCycleDeletion

section ThreeCoreExtraction

private lemma exists_three_core {V : Type*} [Fintype V]
    (adj : V → V → Prop) [DecidableRel adj]
    (hsym : ∀ u v, adj u v → adj v u)
    (hedges : 4 * Fintype.card V <
      (Finset.univ.filter (fun p : V × V ↦ adj p.1 p.2)).card) :
    ∃ S : Finset V, S.Nonempty ∧
      ∀ u ∈ S, 3 ≤ (S.filter (fun v ↦ adj u v)).card := by
  classical
  suffices h : ∀ n : ℕ, ∀ S : Finset V, S.card = n →
      4 * S.card <
        (Finset.univ.filter (fun p : V × V ↦ p.1 ∈ S ∧ p.2 ∈ S ∧ adj p.1 p.2)).card →
      ∃ T : Finset V, T ⊆ S ∧ T.Nonempty ∧
        ∀ u ∈ T, 3 ≤ (T.filter (fun v ↦ adj u v)).card by
    have h0 : 4 * (Finset.univ : Finset V).card <
        (Finset.univ.filter (fun p : V × V ↦
          p.1 ∈ (Finset.univ : Finset V) ∧
          p.2 ∈ (Finset.univ : Finset V) ∧ adj p.1 p.2)).card := by
      simpa [Finset.card_univ] using hedges
    obtain ⟨T, _, hTne, hTdeg⟩ := h (Finset.univ : Finset V).card Finset.univ rfl h0
    exact ⟨T, hTne, hTdeg⟩
  intro n
  induction n with
  | zero =>
    intro S h0 hlt
    have hemp : S = ∅ := Finset.card_eq_zero.mp h0
    simp [hemp] at hlt
  | succ n ih =>
    intro S hcard hlt
    by_cases hall : ∀ u ∈ S, 3 ≤ (S.filter (fun v ↦ adj u v)).card
    · exact ⟨S, Finset.Subset.rfl, Finset.card_pos.mp (by omega), hall⟩
    · push Not at hall
      obtain ⟨u, huS, hdu⟩ := hall
      let S' := S.erase u
      have hS'card : S'.card = n := by rw [Finset.card_erase_of_mem huS, hcard]; omega
      let E_S := Finset.univ.filter (fun p : V × V ↦ p.1 ∈ S ∧ p.2 ∈ S ∧ adj p.1 p.2)
      let E_S' := Finset.univ.filter (fun p : V × V ↦ p.1 ∈ S' ∧ p.2 ∈ S' ∧ adj p.1 p.2)
      let E_out := (S.filter (fun v ↦ adj u v)).image (fun v ↦ (u, v))
      let E_in := (S.filter (fun v ↦ adj u v)).image (fun v ↦ (v, u))
      have hsub : E_S ⊆ E_S' ∪ (E_out ∪ E_in) := by
        intro p hp
        rcases Finset.mem_filter.mp hp with ⟨_, hp1, hp2, hadj⟩
        by_cases h1 : p.1 = u
        · refine Finset.mem_union_right _ (Finset.mem_union_left _ ?_)
          exact Finset.mem_image.mpr
            ⟨p.2, Finset.mem_filter.mpr ⟨hp2, h1 ▸ hadj⟩, Prod.ext h1.symm rfl⟩
        · by_cases h2 : p.2 = u
          · refine Finset.mem_union_right _ (Finset.mem_union_right _ ?_)
            exact Finset.mem_image.mpr
              ⟨p.1, Finset.mem_filter.mpr ⟨hp1, hsym _ _ (h2 ▸ hadj)⟩,
                Prod.ext rfl h2.symm⟩
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              Finset.mem_erase.mpr ⟨h1, hp1⟩, Finset.mem_erase.mpr ⟨h2, hp2⟩, hadj⟩)
      have hcard_le : E_S.card ≤ E_S'.card + E_out.card + E_in.card := by
        calc E_S.card ≤ (E_S' ∪ (E_out ∪ E_in)).card := Finset.card_le_card hsub
          _ ≤ E_S'.card + (E_out ∪ E_in).card := Finset.card_union_le _ _
          _ ≤ E_S'.card + (E_out.card + E_in.card) := by
              have := Finset.card_union_le E_out E_in; omega
          _ = E_S'.card + E_out.card + E_in.card := by omega
      have hout : E_out.card ≤ 2 := (Finset.card_image_le).trans (by omega)
      have hin : E_in.card ≤ 2 := (Finset.card_image_le).trans (by omega)
      have hlt' : 4 * S'.card < E_S'.card := by
        change 4 * S.card < E_S.card at hlt
        omega
      obtain ⟨T, hTS', hTne, hTdeg⟩ := ih S' hS'card hlt'
      exact ⟨T, hTS'.trans (Finset.erase_subset u S), hTne, hTdeg⟩

end ThreeCoreExtraction

section MainConstruction

/-- For every girth threshold `g : ℕ`, there exists a finite connected nonempty simple bipartite
properly `5`-edge-colored graph with degrees in `[3, 5]`, no simple cycle of length in `[3, g]`,
and vertex cardinality at most `2 * 100 ^ (max g 2 + 1)`. -/
theorem exists_logGirthBipartiteGraph (g : ℕ) : Nonempty (LogGirthBipartiteGraph g) := by
  classical
  let g' := max g 2
  let N := 100 ^ (g' + 1)
  obtain ⟨π, E_good, hE_card, hno_cycle⟩ := exists_good_five_perms g
  have hunique_color : ∀ (x : Fin N) (c₁ c₂ : Fin 5),
      (c₁, x) ∈ E_good → (c₂, x) ∈ E_good → π c₁ x = π c₂ x → c₁ = c₂ := by
    intro x c₁ c₂ h1 h2 heq
    by_contra hne
    let cs : CycleSpec N 1 :=
      { v := fun _ ↦ x
        w := fun _ ↦ π c₁ x
        c₁ := fun _ ↦ c₁
        c₂ := fun _ ↦ c₂
        v_inj := fun a b _ ↦ Subsingleton.elim a b
        w_inj := fun a b _ ↦ Subsingleton.elim a b
        c_ne_same := fun _ ↦ hne
        c_ne_next := fun _ ↦ Ne.symm hne }
    have hreal : cs.RealizedBy π := fun _ ↦ ⟨rfl, heq.symm⟩
    obtain ⟨i, hi⟩ := hno_cycle 1 (by omega) (by omega) cs hreal
    exact hi h1
  let adj0 : Bool × Fin N → Bool × Fin N → Prop := fun a b ↦
    (a.1 = false ∧ b.1 = true ∧ ∃ c : Fin 5, (c, a.2) ∈ E_good ∧ π c a.2 = b.2) ∨
    (a.1 = true ∧ b.1 = false ∧ ∃ c : Fin 5, (c, b.2) ∈ E_good ∧ π c b.2 = a.2)
  have hsym0 : ∀ a b, adj0 a b → adj0 b a := by
    intro a b h; rcases h with h1 | h2
    · exact Or.inr ⟨h1.2.1, h1.1, h1.2.2⟩
    · exact Or.inl ⟨h2.2.1, h2.1, h2.2.2⟩
  have hirr0 : ∀ a, ¬ adj0 a a := by
    intro a h; rcases h with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;> simp [h1] at h2
  have hbip0 : ∀ a b, adj0 a b → a.1 ≠ b.1 := by
    intro a b h; rcases h with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;> simp [h1, h2]
  have hdir_edges : 2 * E_good.card =
      (Finset.univ.filter (fun p : (Bool × Fin N) × (Bool × Fin N) ↦ adj0 p.1 p.2)).card := by
    let E_lr := Finset.univ.filter (fun p : (Bool × Fin N) × (Bool × Fin N) ↦
      p.1.1 = false ∧ p.2.1 = true ∧
        ∃ c : Fin 5, (c, p.1.2) ∈ E_good ∧ π c p.1.2 = p.2.2)
    let E_rl := Finset.univ.filter (fun p : (Bool × Fin N) × (Bool × Fin N) ↦
      p.1.1 = true ∧ p.2.1 = false ∧
        ∃ c : Fin 5, (c, p.2.2) ∈ E_good ∧ π c p.2.2 = p.1.2)
    have hlr : E_good.card = E_lr.card := by
      refine Finset.card_bij (fun e _ ↦ ((false, e.2), (true, π e.1 e.2))) ?_ ?_ ?_
      · intro e he
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, rfl, e.1, he, rfl⟩
      · intro e₁ he₁ e₂ he₂ heq
        simp only [Prod.mk.injEq, true_and] at heq
        rcases heq with ⟨hx, hy⟩
        have hπ : π e₁.1 e₁.2 = π e₂.1 e₁.2 := by rw [hy, hx]
        exact Prod.ext (hunique_color e₁.2 e₁.1 e₂.1 he₁ (hx ▸ he₂) hπ) hx
      · intro p hp
        rcases (Finset.mem_filter.mp hp).2 with ⟨h1, h2, c, hc, hπ⟩
        refine ⟨(c, p.1.2), hc, ?_⟩
        ext <;> simp [h1, h2, hπ]
    have hrl : E_lr.card = E_rl.card := by
      refine Finset.card_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_
      · intro p hp
        rcases (Finset.mem_filter.mp hp).2 with ⟨h1, h2, c, hc, hπ⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2, h1, c, hc, hπ⟩
      · intro p₁ _ p₂ _ h
        exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
      · intro p hp
        rcases (Finset.mem_filter.mp hp).2 with ⟨h1, h2, c, hc, hπ⟩
        exact ⟨(p.2, p.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2, h1, c, hc, hπ⟩, rfl⟩
    have hunion : E_lr ∪ E_rl =
        Finset.univ.filter (fun p : (Bool × Fin N) × (Bool × Fin N) ↦ adj0 p.1 p.2) := by
      ext p; simp [E_lr, E_rl, adj0]
    have hdisj : Disjoint E_lr E_rl := by
      rw [Finset.disjoint_left]
      intro p h1 h2
      have ha := (Finset.mem_filter.mp h1).2.1
      have hb := (Finset.mem_filter.mp h2).2.1
      simp [ha] at hb
    rw [← hunion, Finset.card_union_of_disjoint hdisj, ← hrl, ← hlr]
    omega
  have hedges_gt : 4 * Fintype.card (Bool × Fin N) <
      (Finset.univ.filter (fun p : (Bool × Fin N) × (Bool × Fin N) ↦ adj0 p.1 p.2)).card := by
    have hcard : Fintype.card (Bool × Fin N) = 2 * N := by simp
    have hNpos : 0 < N := by positivity
    have hE_card' : 2 * E_good.card ≥ 9 * N := hE_card
    omega
  obtain ⟨S, hSne, hSdeg⟩ := exists_three_core adj0 hsym0 hedges_gt
  obtain ⟨u₀, hu₀S⟩ := hSne
  let adjS : {u : Bool × Fin N // u ∈ S} → {u : Bool × Fin N // u ∈ S} → Prop :=
    fun u v ↦ adj0 u.val v.val
  let C : Finset (Bool × Fin N) :=
    S.filter fun v ↦ ∃ hv : v ∈ S, Relation.ReflTransGen adjS ⟨u₀, hu₀S⟩ ⟨v, hv⟩
  have hu₀C : u₀ ∈ C := Finset.mem_filter.mpr ⟨hu₀S, hu₀S, Relation.ReflTransGen.refl⟩
  let V := {u : Bool × Fin N // u ∈ C}
  let adj : V → V → Prop := fun u v ↦ adj0 u.val v.val
  have hcol_ex : ∀ u v : V, adj u v →
      ∃ c : Fin 5,
        ((u.val.1 = false ∧ v.val.1 = true ∧ (c, u.val.2) ∈ E_good ∧ π c u.val.2 = v.val.2) ∨
        (u.val.1 = true ∧ v.val.1 = false ∧ (c, v.val.2) ∈ E_good ∧ π c v.val.2 = u.val.2)) := by
    intro u v huv
    rcases huv with ⟨h1, h2, c, hc, hπ⟩ | ⟨h1, h2, c, hc, hπ⟩
    · exact ⟨c, Or.inl ⟨h1, h2, hc, hπ⟩⟩
    · exact ⟨c, Or.inr ⟨h1, h2, hc, hπ⟩⟩
  let color : V → V → Fin 5 := fun u v ↦
    if h : adj u v then (hcol_ex u v h).choose else 0
  have hcolor_spec : ∀ u v : V, (h : adj u v) →
      (u.val.1 = false ∧ v.val.1 = true ∧ (color u v, u.val.2) ∈ E_good ∧
        π (color u v) u.val.2 = v.val.2) ∨
      (u.val.1 = true ∧ v.val.1 = false ∧ (color u v, v.val.2) ∈ E_good ∧
        π (color u v) v.val.2 = u.val.2) := by
    intro u v h
    simp only [color, h, ↓reduceDIte]
    exact (hcol_ex u v h).choose_spec
  have hcolor_symm : ∀ u v : V, adj u v → color u v = color v u := by
    intro u v huv
    have hvu : adj v u := hsym0 u.val v.val huv
    rcases hcolor_spec u v huv with ⟨h1, h2, hc1, hπ1⟩ | ⟨h1, h2, hc1, hπ1⟩
    · rcases hcolor_spec v u hvu with ⟨h3, _, _, _⟩ | ⟨_, _, hc2, hπ2⟩
      · simp [h2] at h3
      · exact hunique_color u.val.2 _ _ hc1 hc2 (hπ1.trans hπ2.symm)
    · rcases hcolor_spec v u hvu with ⟨_, _, hc2, hπ2⟩ | ⟨h3, _, _, _⟩
      · exact hunique_color v.val.2 _ _ hc1 hc2 (hπ1.trans hπ2.symm)
      · simp [h2] at h3
  have hcolor_proper :
      ∀ u v₁ v₂ : V, adj u v₁ → adj u v₂ → color u v₁ = color u v₂ → v₁ = v₂ := by
    intro u v₁ v₂ h1 h2 hceq
    rcases hcolor_spec u v₁ h1 with ⟨hu1, hv1, _, hπ1⟩ | ⟨hu1, hv1, _, hπ1⟩
    · rcases hcolor_spec u v₂ h2 with ⟨_, hv2, _, hπ2⟩ | ⟨hu2, _, _, _⟩
      · apply Subtype.ext; apply Prod.ext (hv1.trans hv2.symm)
        rw [← hπ1, hceq, hπ2]
      · simp [hu1] at hu2
    · rcases hcolor_spec u v₂ h2 with ⟨hu2, _, _, _⟩ | ⟨_, hv2, _, hπ2⟩
      · simp [hu1] at hu2
      · apply Subtype.ext; apply Prod.ext (hv1.trans hv2.symm)
        rw [hceq] at hπ1
        exact (π (color u v₂)).injective (hπ1.trans hπ2.symm)
  have hgirth : HasNoShortSimpleCycle adj g := by
    intro L cyc hL3 hLg hinj hadj
    have hbool_ne_not : ∀ a b : Bool, a ≠ b → b = !a := by decide
    have hside_alt : ∀ i : Fin L, (cyc ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩).val.1 =
        !(cyc i).val.1 :=
      fun i ↦ hbool_ne_not _ _ (hbip0 _ _ (hadj i))
    have hparity : ∀ n : ℕ, n ≤ L →
        (cyc ⟨n % L, Nat.mod_lt _ (by omega)⟩).val.1 =
          if n % 2 = 0 then (cyc ⟨0, by omega⟩).val.1 else !(cyc ⟨0, by omega⟩).val.1 := by
      intro n
      induction n with
      | zero => intro _; simp [Nat.zero_mod]
      | succ n ih =>
        intro hn
        have hprev := ih (by omega)
        have hstep := hside_alt ⟨n % L, Nat.mod_lt _ (by omega)⟩
        have hmod : (n % L + 1) % L = (n + 1) % L := by simp [Nat.add_mod]
        simp only [hmod] at hstep
        rw [hstep, hprev]
        by_cases hp : n % 2 = 0
        · have hp1 : (n + 1) % 2 ≠ 0 := by omega
          simp [hp, hp1]
        · have hp1 : (n + 1) % 2 = 0 := by omega
          simp [hp, hp1]
    have hLeven : L % 2 = 0 := by
      have hL := hparity L le_rfl
      have hidx : (⟨L % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = ⟨0, by omega⟩ :=
        Fin.ext (by simp [Nat.mod_self])
      rw [hidx] at hL
      by_contra hodd
      simp only [hodd, ↓reduceIte] at hL
      cases h0 : (cyc ⟨0, by omega⟩).val.1 <;> simp [h0] at hL
    let k := L / 2
    have hL2k : L = 2 * k := by omega
    have hk1 : 1 ≤ k := by omega
    have hk2 : 2 * k ≤ g' := by omega
    let shift : ℕ := if (cyc ⟨0, by omega⟩).val.1 = false then 0 else 1
    let cyc' : Fin L → V := fun i ↦ cyc ⟨(i.val + shift) % L, Nat.mod_lt _ (by omega)⟩
    have hcyc'_side0 : (cyc' ⟨0, by omega⟩).val.1 = false := by
      dsimp only [cyc', shift]
      by_cases h0 : (cyc ⟨0, by omega⟩).val.1 = false
      · simp [h0]
      · have hsh1 : (if (cyc ⟨0, by omega⟩).val.1 = false then 0 else 1) = 1 :=
          ite_eq_right_iff.mpr fun h ↦ absurd h h0
        simp only [hsh1, zero_add]
        have hmod1 : 1 % L = 1 := Nat.mod_eq_of_lt (by omega)
        have hstep := hside_alt ⟨0, by omega⟩
        simp only [zero_add, hmod1] at hstep ⊢
        rw [hstep]
        cases hb : (cyc ⟨0, by omega⟩).val.1
        · exact absurd hb h0
        · rfl
    have hcyc'_inj : Function.Injective cyc' := by
      intro a b hab
      have h1 := hinj hab
      have hmod : (a.val + shift) % L = (b.val + shift) % L := congrArg Fin.val h1
      apply Fin.ext
      have ha := a.isLt; have hb := b.isLt
      have hsh : shift ≤ 1 := by dsimp [shift]; split_ifs <;> omega
      by_cases ha' : a.val + shift < L <;> by_cases hb' : b.val + shift < L
      · rw [Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] at hmod; omega
      · have : (b.val + shift) % L = 0 := by
          have : b.val + shift = L := by omega
          rw [this, Nat.mod_self]
        rw [Nat.mod_eq_of_lt ha', this] at hmod; omega
      · have : (a.val + shift) % L = 0 := by
          have : a.val + shift = L := by omega
          rw [this, Nat.mod_self]
        rw [Nat.mod_eq_of_lt hb', this] at hmod; omega
      · omega
    have hcyc'_adj :
        ∀ i : Fin L, adj (cyc' i) (cyc' ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩) := by
      intro i
      have h1 := hadj ⟨(i.val + shift) % L, Nat.mod_lt _ (by omega)⟩
      have hmod : ((i.val + shift) % L + 1) % L = ((i.val + 1) % L + shift) % L := by
        rw [Nat.mod_add_mod, Nat.mod_add_mod, show i.val + shift + 1 = i.val + 1 + shift by omega]
      simpa [cyc', hmod] using h1
    have hcyc'_side : ∀ i : Fin L, (cyc' i).val.1 = if i.val % 2 = 0 then false else true := by
      intro i
      rcases i with ⟨n, hn⟩
      induction n with
      | zero => simpa using hcyc'_side0
      | succ n ih =>
        have hprev := ih (by omega)
        have hstep := hbool_ne_not _ _ (hbip0 _ _ (hcyc'_adj ⟨n, by omega⟩))
        have hmod : (n + 1) % L = n + 1 := Nat.mod_eq_of_lt hn
        simp only [hmod] at hstep
        rw [hstep, hprev]
        by_cases hp : n % 2 = 0
        · have hp1 : (n + 1) % 2 ≠ 0 := by omega
          simp [hp, hp1]
        · have hp1 : (n + 1) % 2 = 0 := by omega
          simp [hp, hp1]
    let v : Fin k → Fin N := fun i ↦ (cyc' ⟨2 * i.val, by omega⟩).val.2
    let w : Fin k → Fin N := fun i ↦ (cyc' ⟨2 * i.val + 1, by omega⟩).val.2
    let c₁ : Fin k → Fin 5 :=
      fun i ↦ color (cyc' ⟨2 * i.val, by omega⟩) (cyc' ⟨2 * i.val + 1, by omega⟩)
    let c₂ : Fin k → Fin 5 := fun i ↦
      color (cyc' ⟨2 * i.val + 1, by omega⟩)
        (cyc' ⟨(2 * i.val + 2) % L, Nat.mod_lt _ (by omega)⟩)
    have hv_inj : Function.Injective v := by
      intro a b hab
      have hsidea : (cyc' ⟨2 * a.val, by omega⟩).val.1 = false := by
        simpa [Nat.mul_mod_right] using hcyc'_side ⟨2 * a.val, by omega⟩
      have hsideb : (cyc' ⟨2 * b.val, by omega⟩).val.1 = false := by
        simpa [Nat.mul_mod_right] using hcyc'_side ⟨2 * b.val, by omega⟩
      have heq : cyc' ⟨2 * a.val, by omega⟩ = cyc' ⟨2 * b.val, by omega⟩ :=
        Subtype.ext (Prod.ext (hsidea.trans hsideb.symm) hab)
      have hidx : 2 * a.val = 2 * b.val := congrArg Fin.val (hcyc'_inj heq)
      exact Fin.ext (by omega)
    have hw_inj : Function.Injective w := by
      intro a b hab
      have hsidea : (cyc' ⟨2 * a.val + 1, by omega⟩).val.1 = true := by
        have h := hcyc'_side ⟨2 * a.val + 1, by omega⟩
        have hodd : (2 * a.val + 1) % 2 ≠ 0 := by omega
        simpa [hodd] using h
      have hsideb : (cyc' ⟨2 * b.val + 1, by omega⟩).val.1 = true := by
        have h := hcyc'_side ⟨2 * b.val + 1, by omega⟩
        have hodd : (2 * b.val + 1) % 2 ≠ 0 := by omega
        simpa [hodd] using h
      have heq : cyc' ⟨2 * a.val + 1, by omega⟩ = cyc' ⟨2 * b.val + 1, by omega⟩ :=
        Subtype.ext (Prod.ext (hsidea.trans hsideb.symm) hab)
      have hidx : 2 * a.val + 1 = 2 * b.val + 1 := congrArg Fin.val (hcyc'_inj heq)
      exact Fin.ext (by omega)
    have hadj1 :
        ∀ i : Fin k, adj (cyc' ⟨2 * i.val, by omega⟩) (cyc' ⟨2 * i.val + 1, by omega⟩) := by
      intro i
      have h := hcyc'_adj ⟨2 * i.val, by omega⟩
      have hmod : (2 * i.val + 1) % L = 2 * i.val + 1 := Nat.mod_eq_of_lt (by omega)
      simpa [hmod] using h
    have hadj2 : ∀ i : Fin k,
        adj (cyc' ⟨2 * i.val + 1, by omega⟩)
          (cyc' ⟨(2 * i.val + 2) % L, Nat.mod_lt _ (by omega)⟩) :=
      fun i ↦ hcyc'_adj ⟨2 * i.val + 1, by omega⟩
    have hc_ne_same : ∀ i : Fin k, c₁ i ≠ c₂ i := by
      intro i heq
      have h1 := hadj1 i
      have h2 := hadj2 i
      have hsym1 : adj (cyc' ⟨2 * i.val + 1, by omega⟩) (cyc' ⟨2 * i.val, by omega⟩) :=
        hsym0 _ _ h1
      have hceq : color (cyc' ⟨2 * i.val + 1, by omega⟩) (cyc' ⟨2 * i.val, by omega⟩) =
          color (cyc' ⟨2 * i.val + 1, by omega⟩)
            (cyc' ⟨(2 * i.val + 2) % L, Nat.mod_lt _ (by omega)⟩) :=
        (hcolor_symm _ _ h1).symm.trans heq
      have hveq := hcolor_proper _ _ _ hsym1 h2 hceq
      have hidx : 2 * i.val = (2 * i.val + 2) % L := congrArg Fin.val (hcyc'_inj hveq)
      by_cases hlt : 2 * i.val + 2 < L
      · rw [Nat.mod_eq_of_lt hlt] at hidx; omega
      · have : 2 * i.val + 2 = L := by omega
        rw [this, Nat.mod_self] at hidx; omega
    have hc_ne_next :
        ∀ i : Fin k, c₂ i ≠ c₁ ⟨(i.val + 1) % k, Nat.mod_lt _ (Fin.pos i)⟩ := by
      intro i heq
      let j : Fin k := ⟨(i.val + 1) % k, Nat.mod_lt _ (Fin.pos i)⟩
      have hidx_eq : (2 * i.val + 2) % L = 2 * j.val := by
        dsimp [j]
        by_cases hlast : i.val + 1 = k
        · rw [hlast, Nat.mod_self, show 2 * i.val + 2 = L by omega, Nat.mod_self]
        · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      have h2 := hadj2 i
      have h2' : adj (cyc' ⟨2 * j.val, by omega⟩) (cyc' ⟨2 * i.val + 1, by omega⟩) := by
        have := hsym0 _ _ h2
        simpa [hidx_eq] using this
      have h1 := hadj1 j
      have hceq : color (cyc' ⟨2 * j.val, by omega⟩) (cyc' ⟨2 * i.val + 1, by omega⟩) =
          color (cyc' ⟨2 * j.val, by omega⟩) (cyc' ⟨2 * j.val + 1, by omega⟩) := by
        have hs := (hcolor_symm _ _ h2).symm
        simpa [c₂, c₁, hidx_eq] using hs.trans heq
      have hveq := hcolor_proper _ _ _ h2' h1 hceq
      have hidx : 2 * i.val + 1 = 2 * j.val + 1 := congrArg Fin.val (hcyc'_inj hveq)
      dsimp [j] at hidx
      by_cases hlast : i.val + 1 = k
      · rw [hlast, Nat.mod_self] at hidx; omega
      · rw [Nat.mod_eq_of_lt (by omega)] at hidx; omega
    let cs : CycleSpec N k :=
      { v := v, w := w, c₁ := c₁, c₂ := c₂,
        v_inj := hv_inj, w_inj := hw_inj,
        c_ne_same := hc_ne_same, c_ne_next := hc_ne_next }
    have hreal : cs.RealizedBy π ∧ ∀ i : Fin k, (cs.c₁ i, cs.v i) ∈ E_good := by
      have h1 : ∀ i : Fin k, (c₁ i, v i) ∈ E_good ∧ π (c₁ i) (v i) = w i := by
        intro i
        have hs : (cyc' ⟨2 * i.val, by omega⟩).val.1 = false := by
          simpa [Nat.mul_mod_right] using hcyc'_side ⟨2 * i.val, by omega⟩
        rcases hcolor_spec _ _ (hadj1 i) with ⟨_, _, hmem, hπ⟩ | ⟨hbad, _, _, _⟩
        · exact ⟨hmem, hπ⟩
        · simp [hs] at hbad
      have h2 :
          ∀ i : Fin k, π (c₂ i) (v ⟨(i.val + 1) % k, Nat.mod_lt _ (Fin.pos i)⟩) = w i := by
        intro i
        let j : Fin k := ⟨(i.val + 1) % k, Nat.mod_lt _ (Fin.pos i)⟩
        have hidx_eq : (2 * i.val + 2) % L = 2 * j.val := by
          dsimp [j]
          by_cases hlast : i.val + 1 = k
          · rw [hlast, Nat.mod_self, show 2 * i.val + 2 = L by omega, Nat.mod_self]
          · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
        have hs : (cyc' ⟨2 * i.val + 1, by omega⟩).val.1 = true := by
          have h := hcyc'_side ⟨2 * i.val + 1, by omega⟩
          have hodd : (2 * i.val + 1) % 2 ≠ 0 := by omega
          simpa [hodd] using h
        rcases hcolor_spec _ _ (hadj2 i) with ⟨hbad, _, _, _⟩ | ⟨_, _, _, hπ⟩
        · simp [hs] at hbad
        · simpa [c₂, v, w, j, hidx_eq] using hπ
      exact ⟨fun i ↦ ⟨(h1 i).2, h2 i⟩, fun i ↦ (h1 i).1⟩
    obtain ⟨i, hi⟩ := hno_cycle k hk1 hk2 cs hreal.1
    exact hi (hreal.2 i)
  have hminDeg : ∀ u : V, 3 ≤ (Finset.univ.filter (fun v : V ↦ adj u v)).card := by
    intro u
    have huC := Finset.mem_filter.mp u.property
    have huS : u.val ∈ S := huC.1
    obtain ⟨_, hreach_u⟩ := huC.2
    have hcard_eq : (Finset.univ.filter (fun v : V ↦ adj u v)).card =
        (S.filter (fun w ↦ adj0 u.val w)).card := by
      refine Finset.card_bij (fun v _ ↦ v.val) ?_ ?_ ?_
      · intro v hv
        exact Finset.mem_filter.mpr
          ⟨(Finset.mem_filter.mp v.property).1, (Finset.mem_filter.mp hv).2⟩
      · intro v₁ _ v₂ _ h; exact Subtype.ext h
      · intro w hw
        rcases Finset.mem_filter.mp hw with ⟨hwS, hadjw⟩
        have hwC : w ∈ C := Finset.mem_filter.mpr
          ⟨hwS, hwS, Relation.ReflTransGen.tail hreach_u hadjw⟩
        exact ⟨⟨w, hwC⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadjw⟩, rfl⟩
    rw [hcard_eq]
    exact hSdeg u.val huS
  have hconn : ∀ u v : V, Relation.ReflTransGen adj u v := by
    have hreach0 : ∀ u : V, Relation.ReflTransGen adj ⟨u₀, hu₀C⟩ u := by
      intro u
      obtain ⟨huS, hreach⟩ := (Finset.mem_filter.mp u.property).2
      have hgen : ∀ a b : {x : Bool × Fin N // x ∈ S},
          Relation.ReflTransGen adjS a b →
          ∀ (ha : a.val ∈ C) (hb : b.val ∈ C),
            Relation.ReflTransGen adj ⟨a.val, ha⟩ ⟨b.val, hb⟩ := by
        intro a b hab
        induction hab with
        | refl => intro ha hb; exact Relation.ReflTransGen.refl
        | @tail b c hab hbc ih =>
          intro ha hc
          have hb : b.val ∈ C := Finset.mem_filter.mpr
            ⟨b.property, b.property, Relation.ReflTransGen.trans
                (Finset.mem_filter.mp ha).2.choose_spec hab⟩
          exact Relation.ReflTransGen.tail (ih ha hb) hbc
      exact hgen ⟨u₀, hu₀S⟩ ⟨u.val, huS⟩ hreach hu₀C u.property
    have hsym_rtg :
        ∀ a b : V, Relation.ReflTransGen adj a b → Relation.ReflTransGen adj b a := by
      intro a b hab
      induction hab with
      | refl => exact Relation.ReflTransGen.refl
      | @tail b c _ hbc ih => exact Relation.ReflTransGen.head (hsym0 _ _ hbc) ih
    intro u v
    exact Relation.ReflTransGen.trans (hsym_rtg _ _ (hreach0 u)) (hreach0 v)
  have hcardV : Fintype.card V ≤ 2 * 100 ^ (max g 2 + 1) := by
    have h1 : Fintype.card V = C.card := Fintype.card_coe C
    have h2 : C.card ≤ Fintype.card (Bool × Fin N) := Finset.card_le_univ C
    have h3 : Fintype.card (Bool × Fin N) = 2 * 100 ^ (max g 2 + 1) := by simp [N, g']
    omega
  exact ⟨{
    V := V
    nonemptyV := ⟨⟨u₀, hu₀C⟩⟩
    side := fun u ↦ u.val.1
    adj := adj
    symm := fun u v h ↦ hsym0 u.val v.val h
    irrefl := fun u ↦ hirr0 u.val
    bipartite := fun u v h ↦ hbip0 u.val v.val h
    color := color
    color_symm := hcolor_symm
    color_proper := hcolor_proper
    minDeg := hminDeg
    connected := hconn
    girth := hgirth
    card_le := hcardV
  }⟩

end MainConstruction

end Group
