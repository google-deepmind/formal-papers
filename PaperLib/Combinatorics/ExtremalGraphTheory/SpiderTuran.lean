module

public import PaperLib.Combinatorics.ErdosHajnal.Closures
public import PaperLib.Combinatorics.SimpleGraph.MatchingNumber
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.Finite

import PaperLib.Combinatorics.SimpleGraph.GallaiEdmonds
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges

/-!
# Spider Turán Bound and Matching-Number Edge Bounds

This module establishes edge-count Turán bounds for spider graphs with legs of length $2$ and
related matching-number bounds on finite simple graphs, proved unconditionally under standard Lean
axioms:

1. **Matching-number edge bound**: for every finite simple graph `G` on `V`,
   `G.edgeFinset.card ≤ Fintype.card V * G.matchingNumber`, deduced from Vizing's matching-number
   bound `SimpleGraph.card_edgeFinset_le_maxDegree_add_one_mul_matchingNumber`.
2. **Spider Turán edge bound**: for every `t : ℕ` and every finite simple graph `G` on `V` free
   of the $t$-legged spider graph `spiderGraph (fun _ : Fin t ↦ 2)` whose legs all have length
   $2$, `G.edgeFinset.card ≤ t * Fintype.card V`. The proof combines minimal-counterexample pruning,
   handshaking to obtain a high-degree vertex `u`, reduction of a `2 * t`-vertex matching in an
   auxiliary neighborhood-incidence graph `H_u` to a spider centered at `u`, and the
   Gallai–Edmonds structure theorem.
3. **Sharpness and base witnesses**: the complete graph `⊤ : SimpleGraph (Fin (2 * t))` has
   `t * (2 * t - 1)` edges and is free of `spiderGraph (fun _ : Fin t ↦ 2)`, whereas
   `⊤ : SimpleGraph (Fin (2 * t + 1))` contains a copy for every `t : ℕ`.

## Main declarations

- `SimpleGraph.card_edgeFinset_le_card_mul_matchingNumber`: edge-count bound in terms of vertex
  cardinality and matching number.
- `SimpleGraph.card_edgeFinset_le_mul_card_of_free_spiderGraph_two`: extremal edge bound
  `G.edgeFinset.card ≤ t * Fintype.card V` for `(spiderGraph (fun _ : Fin t ↦ 2)).Free G`.
- `SimpleGraph.free_spiderGraph_two_completeGraph`: freeness witness on
  `⊤ : SimpleGraph (Fin (2 * t))`.
- `SimpleGraph.not_free_spiderGraph_two_completeGraph`: containment witness on
  `⊤ : SimpleGraph (Fin (2 * t + 1))` for every `t : ℕ`.
- `SimpleGraph.card_edgeFinset_top_fin_two_mul`: exact edge count `t * (2 * t - 1)` of
  `⊤ : SimpleGraph (Fin (2 * t))`.

## References

* Xiamiao Zhao, Xin Cheng, Cheng Chi, Ervin Győri, Casey Tompkins, et al., *The Turán number of
  the Cartesian product of a star and an edge*, arXiv:2604.11366 (2026) (source licensed under
  CC BY 4.0).
-/

public section

namespace SimpleGraph

section MatchingEdgeBound

/-- Every finite simple graph `G` on `V` has at most `Fintype.card V * G.matchingNumber` edges. -/
theorem card_edgeFinset_le_card_mul_matchingNumber {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.edgeFinset.card ≤ Fintype.card V * G.matchingNumber := by
  rcases isEmpty_or_nonempty V with hV | hV
  · have hzero : G.edgeFinset.card = 0 := Nat.eq_zero_of_le_zero
      (by simpa [Fintype.card_eq_zero] using G.card_edgeFinset_le_card_choose_two)
    simp [hzero]
  · have hdeg : G.maxDegree + 1 ≤ Fintype.card V := G.maxDegree_lt_card_verts
    exact G.card_edgeFinset_le_maxDegree_add_one_mul_matchingNumber.trans
      (Nat.mul_le_mul_right G.matchingNumber hdeg)

end MatchingEdgeBound

section SpiderTuran

private lemma card_edgeFinset_eq_of_iso {V W : Type*} [Fintype V] [Fintype W]
    {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (e : G₁ ≃g G₂) : G₁.edgeFinset.card = G₂.edgeFinset.card := by
  classical
  rw [edgeFinset_card, edgeFinset_card]
  refine Fintype.card_congr
    ⟨fun x ↦ ⟨Sym2.map e x.val, ?_⟩, fun y ↦ ⟨Sym2.map e.symm y.val, ?_⟩, ?_, ?_⟩
  · rcases x with ⟨z, hz⟩
    induction z using Sym2.ind with
    | _ a b => exact (e.map_adj_iff).mpr hz
  · rcases y with ⟨z, hz⟩
    induction z using Sym2.ind with
    | _ a b => exact (e.symm.map_adj_iff).mpr hz
  · rintro ⟨z, hz⟩
    ext1
    induction z using Sym2.ind with
    | _ a b => simp
  · rintro ⟨z, hz⟩
    ext1
    induction z using Sym2.ind with
    | _ a b => simp

private lemma card_edgeFinset_induce_erase {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (w : S) :
    (G.induce (S.erase w.val : Set V)).edgeFinset.card =
      (G.induce (S : Set V)).edgeFinset.card - (G.induce (S : Set V)).degree w := by
  classical
  let G' : SimpleGraph S := G.induce (S : Set V)
  let e : G.induce (S.erase w.val : Set V) ≃g G'.induce ({w}ᶜ : Set S) :=
    { toFun := fun x ↦
        ⟨⟨x.val, (Finset.mem_erase.mp x.property).2⟩,
          fun h ↦ (Finset.mem_erase.mp x.property).1 (congrArg Subtype.val h)⟩
      invFun := fun y ↦
        ⟨y.val.val, Finset.mem_erase.mpr ⟨fun h ↦ y.property (Subtype.ext h), y.val.property⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  rw [card_edgeFinset_eq_of_iso e, G'.card_edgeFinset_induce_compl_singleton w,
    G'.card_edgeFinset_deleteIncidenceSet w]

private lemma extract_disjoint_edges_of_isMatchOn {S : Type*}
    {H : SimpleGraph S} {N : Finset S}
    (hN : ∀ ⦃x y : S⦄, H.Adj x y → x ∈ N ∨ y ∈ N) :
    ∀ (k : ℕ) (T : Finset S) (m : S → Option S),
      H.IsMatchOn T m → 2 * k ≤ matchedOn T m →
      ∃ a b : Fin k → S,
        (∀ i, a i ∈ T) ∧ (∀ i, b i ∈ T) ∧ (∀ i, a i ∈ N) ∧
        (∀ i, H.Adj (a i) (b i)) ∧
        Function.Injective a ∧ Function.Injective b ∧ (∀ i j, a i ≠ b j) := by
  classical
  intro k
  induction k with
  | zero =>
    intro T m _ _
    exact ⟨Fin.elim0, Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0,
      fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  | succ k ih =>
    intro T m hm h2k
    have hpos : 0 < (T.filter fun v ↦ (m v).isSome).card := by
      rw [← matchedOn_def]; omega
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
    obtain ⟨hvT, hmv⟩ := Finset.mem_filter.mp hv
    obtain ⟨w, hvw⟩ := Option.isSome_iff_exists.mp hmv
    have hspec := (isMatchOn_def H T m).mp hm
    have hwT : w ∈ T := (hspec.1 v w hvw).2.1
    have hadj : H.Adj v w := (hspec.1 v w hvw).2.2
    have hwv : m w = some v := hspec.2 v w hvw
    have hne : v ≠ w := H.ne_of_adj hadj
    let T' : Finset S := (T.erase v).erase w
    let m' : S → Option S := fun x ↦ if x = v ∨ x = w then none else m x
    have hm' : H.IsMatchOn T' m' := by
      rw [isMatchOn_def]
      refine ⟨fun x y hxy ↦ ?_, fun x y hxy ↦ ?_⟩
      · by_cases hx : x = v ∨ x = w
        · simp only [m', hx, ↓reduceIte] at hxy; cases hxy
        · simp only [m', hx, ↓reduceIte] at hxy; push Not at hx
          have hxy_spec := hspec.1 x y hxy
          have hmyx : m y = some x := hspec.2 x y hxy
          have hyv : y ≠ v := fun hy ↦ hx.2 (Option.some.inj ((hy ▸ hmyx).symm.trans hvw))
          have hyw : y ≠ w := fun hy ↦ hx.1 (Option.some.inj ((hy ▸ hmyx).symm.trans hwv))
          exact ⟨Finset.mem_erase.mpr ⟨hx.2, Finset.mem_erase.mpr ⟨hx.1, hxy_spec.1⟩⟩,
            Finset.mem_erase.mpr ⟨hyw, Finset.mem_erase.mpr ⟨hyv, hxy_spec.2.1⟩⟩,
            hxy_spec.2.2⟩
      · by_cases hx : x = v ∨ x = w
        · simp only [m', hx, ↓reduceIte] at hxy; cases hxy
        · simp only [m', hx, ↓reduceIte] at hxy; push Not at hx
          have hmyx : m y = some x := hspec.2 x y hxy
          have hyv : y ≠ v := fun hy ↦ hx.2 (Option.some.inj ((hy ▸ hmyx).symm.trans hvw))
          have hyw : y ≠ w := fun hy ↦ hx.1 (Option.some.inj ((hy ▸ hmyx).symm.trans hwv))
          simp only [m', hyv, hyw, or_self, ↓reduceIte, hmyx]
    have hset : T.filter (fun x ↦ (m x).isSome) =
        insert v (insert w (T'.filter fun x ↦ (m' x).isSome)) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_insert]
      by_cases hxv : x = v
      · subst hxv; simp [hvT, hvw]
      · by_cases hxw : x = w
        · subst hxw; simp [hwT, hwv, hne.symm]
        · have hxT' : x ∈ T' ↔ x ∈ T := by simp [T', hxv, hxw]
          have hmx' : m' x = m x := by simp [m', hxv, hxw]
          simp [hxv, hxw, hxT', hmx']
    have hv_not : v ∉ insert w (T'.filter fun x ↦ (m' x).isSome) := by
      simp [hne, T']
    have hw_not : w ∉ T'.filter fun x ↦ (m' x).isSome := by
      simp [T']
    have hcard' : matchedOn T' m' + 2 = matchedOn T m := by
      rw [matchedOn_def, matchedOn_def, hset, Finset.card_insert_of_notMem hv_not,
        Finset.card_insert_of_notMem hw_not]
    obtain ⟨a', b', ha'T, hb'T, ha'N, hadj', hinj_a', hinj_b', hdisj'⟩ :=
      ih T' m' hm' (by omega)
    obtain ⟨a₀, b₀, ha₀T, hb₀T, ha₀N, ha₀b₀, ha₀_vw, hb₀_vw⟩ :
        ∃ a₀ b₀ : S, a₀ ∈ T ∧ b₀ ∈ T ∧ a₀ ∈ N ∧ H.Adj a₀ b₀ ∧
          (a₀ = v ∨ a₀ = w) ∧ (b₀ = v ∨ b₀ = w) := by
      rcases hN hadj with hvN | hwN
      · exact ⟨v, w, hvT, hwT, hvN, hadj, Or.inl rfl, Or.inr rfl⟩
      · exact ⟨w, v, hwT, hvT, hwN, hadj.symm, Or.inr rfl, Or.inl rfl⟩
    have hT'_sub : ∀ {x : S}, x ∈ T' → x ∈ T := fun hx ↦
      Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)
    have ha₀_not_T' : a₀ ∉ T' := by rcases ha₀_vw with rfl | rfl <;> simp [T']
    have hb₀_not_T' : b₀ ∉ T' := by rcases hb₀_vw with rfl | rfl <;> simp [T']
    let a : Fin (k + 1) → S := fun i ↦ if hi : i.val = 0 then a₀ else a' ⟨i.val - 1, by omega⟩
    let b : Fin (k + 1) → S := fun i ↦ if hi : i.val = 0 then b₀ else b' ⟨i.val - 1, by omega⟩
    refine ⟨a, b, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i; by_cases hi : i.val = 0 <;> simp only [a, hi, ↓reduceDIte]
      · exact ha₀T
      · exact hT'_sub (ha'T _)
    · intro i; by_cases hi : i.val = 0 <;> simp only [b, hi, ↓reduceDIte]
      · exact hb₀T
      · exact hT'_sub (hb'T _)
    · intro i; by_cases hi : i.val = 0 <;> simp only [a, hi, ↓reduceDIte]
      · exact ha₀N
      · exact ha'N _
    · intro i; by_cases hi : i.val = 0 <;> simp only [a, b, hi, ↓reduceDIte]
      · exact ha₀b₀
      · exact hadj' _
    · intro i j hij
      by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0 <;>
        simp only [a, hi, hj, ↓reduceDIte] at hij
      · exact Fin.ext (by omega)
      · exact False.elim (ha₀_not_T' (hij ▸ ha'T _))
      · exact False.elim (ha₀_not_T' (hij.symm ▸ ha'T _))
      · have hsub := Fin.ext_iff.mp (hinj_a' hij)
        exact Fin.ext (by dsimp only at hsub; omega)
    · intro i j hij
      by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0 <;>
        simp only [b, hi, hj, ↓reduceDIte] at hij
      · exact Fin.ext (by omega)
      · exact False.elim (hb₀_not_T' (hij ▸ hb'T _))
      · exact False.elim (hb₀_not_T' (hij.symm ▸ hb'T _))
      · have hsub := Fin.ext_iff.mp (hinj_b' hij)
        exact Fin.ext (by dsimp only at hsub; omega)
    · intro i j hij
      by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0 <;>
        simp only [a, b, hi, hj, ↓reduceDIte] at hij
      · exact H.ne_of_adj ha₀b₀ hij
      · exact ha₀_not_T' (hij ▸ hb'T _)
      · exact hb₀_not_T' (hij.symm ▸ ha'T _)
      · exact hdisj' _ _ hij

/-- **Spider Turán edge bound**: any finite simple graph `G` on `V` free of the $t$-legged spider
graph `spiderGraph (fun _ : Fin t ↦ 2)` with leg length $2$ has at most `t * Fintype.card V`
edges. -/
theorem card_edgeFinset_le_mul_card_of_free_spiderGraph_two {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ)
    (hfree : (spiderGraph (fun _ : Fin t ↦ 2)).Free G) :
    G.edgeFinset.card ≤ t * Fintype.card V := by
  classical
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · have hV : IsEmpty V := ⟨fun v ↦ by
      refine hfree ⟨⟨fun x ↦ match x with
        | none => v
        | some p => p.1.elim0, ?_⟩, ?_⟩
      · rintro (none | ⟨i, _⟩) (none | ⟨j, _⟩) h
        · exact h.elim
        · exact j.elim0
        · exact i.elim0
        · exact i.elim0
      · rintro (none | ⟨i, _⟩) (none | ⟨j, _⟩) _
        · rfl
        · exact j.elim0
        · exact i.elim0
        · exact i.elim0⟩
    have hzero : G.edgeFinset.card = 0 := Nat.eq_zero_of_le_zero
      (by simpa [Fintype.card_eq_zero] using G.card_edgeFinset_le_card_choose_two)
    simp [hzero]
  · by_contra hlt
    push Not at hlt
    let F : Finset (Finset V) := Finset.univ.powerset.filter fun S : Finset V ↦
      t * S.card < (G.induce (S : Set V)).edgeFinset.card
    have huniv_mem : Finset.univ ∈ F := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
      have heq : (G.induce ((Finset.univ : Finset V) : Set V)).edgeFinset.card =
          G.edgeFinset.card :=
        card_edgeFinset_eq_of_iso
          { toEquiv := { toFun := Subtype.val, invFun := fun v ↦ ⟨v, Finset.mem_univ v⟩,
                         left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
            map_rel_iff' := Iff.rfl }
      simpa [heq] using hlt
    obtain ⟨S, hS_mem, hS_min⟩ := Finset.exists_min_image F Finset.card ⟨Finset.univ, huniv_mem⟩
    have hS_lt : t * S.card < (G.induce (S : Set V)).edgeFinset.card :=
      (Finset.mem_filter.mp hS_mem).2
    let G' : SimpleGraph S := G.induce (S : Set V)
    have hG'_lt : t * Fintype.card S < G'.edgeFinset.card := by
      simpa [Fintype.card_coe] using hS_lt
    have hfree' : (spiderGraph (fun _ : Fin t ↦ 2)).Free G' := fun ⟨c⟩ ↦
      hfree ⟨(Copy.induce G (S : Set V)).comp c⟩
    have hdeg_min : ∀ w : S, t + 1 ≤ G'.degree w := fun w ↦ by
      by_contra hw
      push Not at hw
      let T : Finset V := S.erase w.val
      have hT_card : T.card + 1 = S.card := Finset.card_erase_add_one w.property
      have hT_not : T ∉ F := fun hTF ↦ by
        have := hS_min T hTF; omega
      have hT_le : (G.induce (T : Set V)).edgeFinset.card ≤ t * T.card := by
        by_contra hcon
        push Not at hcon
        exact hT_not
          (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hcon⟩)
      have hdel : (G.induce (T : Set V)).edgeFinset.card = G'.edgeFinset.card - G'.degree w :=
        card_edgeFinset_induce_erase G S w
      have hmul : t * S.card = t * T.card + t := by rw [← hT_card, mul_add, mul_one]
      have hG'_eq : G'.edgeFinset.card = (G.induce (S : Set V)).edgeFinset.card := rfl
      omega
    have hu_ex : ∃ u : S, 2 * t + 1 ≤ G'.degree u := by
      by_contra hu
      push Not at hu
      have hsum_le : ∑ w : S, G'.degree w ≤ 2 * (t * Fintype.card S) := by
        calc
          ∑ w : S, G'.degree w ≤ ∑ _w : S, 2 * t :=
            Finset.sum_le_sum fun w _ ↦ Nat.le_of_lt_succ (hu w)
          _ = 2 * (t * Fintype.card S) := by
            simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul]; ring
      have hshake := G'.sum_degrees_eq_twice_card_edges
      omega
    obtain ⟨u, hu⟩ := hu_ex
    let N : Finset S := G'.neighborFinset u
    let S₀ : Finset S := Finset.univ.erase u
    have hN_card : 2 * t + 1 ≤ N.card := by simpa [N, card_neighborFinset_eq_degree] using hu
    have hN_sub : N ⊆ S₀ := fun x hx ↦ by
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
      exact (G'.ne_of_adj ((mem_neighborFinset G' u x).mp hx)).symm
    let H_u : SimpleGraph S :=
      { Adj := fun x y ↦ G'.Adj x y ∧ x ≠ u ∧ y ≠ u ∧ (x ∈ N ∨ y ∈ N)
        symm := ⟨fun _ _ ⟨h1, h2, h3, h4⟩ ↦ ⟨h1.symm, h3, h2, h4.symm⟩⟩
        loopless := ⟨fun x ⟨h1, _⟩ ↦ G'.loopless.irrefl x h1⟩ }
    have hH_sub_N : ∀ ⦃x y : S⦄, H_u.Adj x y → x ∈ N ∨ y ∈ N := fun _ _ h ↦ h.2.2.2
    have hmatch_lt : ∀ m : S → Option S, H_u.IsMatchOn S₀ m → matchedOn S₀ m < 2 * t := by
      intro m hm
      by_contra hm_ge
      push Not at hm_ge
      obtain ⟨a, b, haS₀, hbS₀, haN, hadj, hinj_a, hinj_b, hdisj⟩ :=
        extract_disjoint_edges_of_isMatchOn hH_sub_N t S₀ m hm hm_ge
      let f : Option (Σ _ : Fin t, Fin 2) → S
        | none => u
        | some ⟨i, j⟩ => if j = 0 then a i else b i
      have hf_inj : Function.Injective f := by
        rintro (none | ⟨i₁, j₁⟩) (none | ⟨i₂, j₂⟩) hf
        · rfl
        · exfalso; dsimp only [f] at hf
          split_ifs at hf
          · exact (Finset.mem_erase.mp (haS₀ i₂)).1 hf.symm
          · exact (Finset.mem_erase.mp (hbS₀ i₂)).1 hf.symm
        · exfalso; dsimp only [f] at hf
          split_ifs at hf
          · exact (Finset.mem_erase.mp (haS₀ i₁)).1 hf
          · exact (Finset.mem_erase.mp (hbS₀ i₁)).1 hf
        · dsimp only [f] at hf
          have hfin : ∀ j : Fin 2, j = 0 ∨ j = 1 := fun j ↦ by omega
          rcases hfin j₁ with rfl | rfl <;> rcases hfin j₂ with rfl | rfl
          · simp only [↓reduceIte] at hf
            have hi := hinj_a hf; subst hi; rfl
          · exfalso; simp only [one_ne_zero, ↓reduceIte] at hf; exact hdisj i₁ i₂ hf
          · exfalso; simp only [one_ne_zero, ↓reduceIte] at hf; exact hdisj i₂ i₁ hf.symm
          · simp only [one_ne_zero, ↓reduceIte] at hf
            have hi := hinj_b hf; subst hi; rfl
      exact hfree' ⟨{
        toHom :=
          { toFun := f
            map_rel' := by
              rintro (none | ⟨i₁, j₁⟩) (none | ⟨i₂, j₂⟩) hadj_sp
              · exact hadj_sp.elim
              · simp only [spiderGraph_adj_none_some] at hadj_sp
                have hj2 : j₂ = 0 := Fin.ext hadj_sp
                subst hj2
                simpa [f, N] using haN i₂
              · simp only [spiderGraph_adj_some_none] at hadj_sp
                have hj1 : j₁ = 0 := Fin.ext hadj_sp
                subst hj1
                simpa [f, N] using ((mem_neighborFinset G' u (a i₁)).mp (haN i₁)).symm
              · simp only [spiderGraph_adj_some_some] at hadj_sp
                rcases hadj_sp with ⟨hi, hstep⟩
                subst hi
                have hfin : ∀ j : Fin 2, j = 0 ∨ j = 1 := fun j ↦ by omega
                rcases hfin j₁ with rfl | rfl <;> rcases hfin j₂ with rfl | rfl
                · simp at hstep
                · simpa [f] using (hadj i₁).1
                · simpa [f] using (hadj i₁).1.symm
                · simp at hstep }
        injective' := hf_inj }⟩
    have hmax_le : H_u.maxMatchedOn S₀ ≤ 2 * t - 2 := by
      obtain ⟨m, hm, hmax⟩ := H_u.exists_isMatchOn_maxMatchedOn S₀
      have hlt_m : H_u.maxMatchedOn S₀ < 2 * t := hmax ▸ hmatch_lt m hm
      obtain ⟨r, hr⟩ := H_u.even_maxMatchedOn S₀
      omega
    let D := H_u.gallaiEdmondsD S₀
    let A := H_u.gallaiEdmondsA S₀
    let Comps := H_u.gallaiEdmondsComps S₀
    let C := S₀ \ (D ∪ A)
    obtain ⟨_, hGE_eq⟩ := H_u.gallai_edmonds_structure S₀
    obtain ⟨hCbasic, hCclosed, hCdisj, hCun⟩ := H_u.gallaiEdmondsComps_props S₀
    change S₀.card + A.card = H_u.maxMatchedOn S₀ + Comps.card at hGE_eq
    have hD_card : D.card = ∑ K ∈ Comps, K.card := by
      dsimp only [D, Comps]
      rw [← hCun, Finset.card_biUnion fun K₁ hK₁ K₂ hK₂ hne ↦ hCdisj hK₁ hK₂ hne]
      simp
    have hsum_K_sub : ∑ K ∈ Comps, (K.card - 1) + Comps.card = D.card := by
      have h1 : ∀ K ∈ Comps, (K.card - 1) + 1 = K.card := fun K hK ↦ by
        have := Finset.card_pos.mpr (hCbasic K hK).1; omega
      calc
        ∑ K ∈ Comps, (K.card - 1) + Comps.card
            = ∑ K ∈ Comps, ((K.card - 1) + 1) := by
                rw [Finset.sum_add_distrib]; simp
        _ = ∑ K ∈ Comps, K.card := Finset.sum_congr rfl h1
        _ = D.card := hD_card.symm
    have hS₀_split : C.card + D.card + A.card = S₀.card := by
      have hsub : D ∪ A ⊆ S₀ := Finset.union_subset (H_u.gallaiEdmondsD_subset S₀)
        (H_u.gallaiEdmondsA_subset S₀)
      have hdisj_DA : Disjoint D A := H_u.disjoint_gallaiEdmondsD_gallaiEdmondsA S₀
      have h1 := Finset.card_sdiff_add_card_eq_card hsub
      have h2 := Finset.card_union_of_disjoint hdisj_DA
      dsimp only [C]; omega
    have hmain_eq : C.card + 2 * A.card + ∑ K ∈ Comps, (K.card - 1) = H_u.maxMatchedOn S₀ := by
      omega
    have hA_le : A.card ≤ t - 1 := by omega
    let CompsN := Comps.filter fun K ↦ (K ∩ N).Nonempty
    have hK_deg : ∀ K ∈ CompsN, t - A.card ≤ K.card - 1 := fun K hKN ↦ by
      obtain ⟨hK, hwKN⟩ := Finset.mem_filter.mp hKN
      obtain ⟨w, hw_mem⟩ := hwKN
      obtain ⟨hwK, hwN⟩ := Finset.mem_inter.mp hw_mem
      have hw_deg : t + 1 ≤ G'.degree w := hdeg_min w
      have hu_mem : u ∈ G'.neighborFinset w :=
        (mem_neighborFinset G' w u).mpr ((mem_neighborFinset G' u w).mp hwN).symm
      have herase_card : t ≤ ((G'.neighborFinset w).erase u).card := by
        rw [Finset.card_erase_of_mem hu_mem, card_neighborFinset_eq_degree]; omega
      have hsub : (G'.neighborFinset w).erase u ⊆ K.erase w ∪ A := fun z hz ↦ by
        obtain ⟨hzu, hz_adj⟩ := Finset.mem_erase.mp hz
        have hgwz : G'.Adj w z := (mem_neighborFinset G' w z).mp hz_adj
        have hwu : w ≠ u := (G'.ne_of_adj ((mem_neighborFinset G' u w).mp hwN)).symm
        have hH_adj : H_u.Adj w z := ⟨hgwz, hwu, hzu, Or.inl hwN⟩
        have hzw : z ≠ w := (H_u.ne_of_adj hH_adj).symm
        by_cases hzD : z ∈ D
        · exact Finset.mem_union_left _
            (Finset.mem_erase.mpr ⟨hzw, hCclosed K hK w hwK z hzD hH_adj⟩)
        · exact Finset.mem_union_right _ (mem_gallaiEdmondsA.mpr
            ⟨Finset.mem_erase.mpr ⟨hzu, Finset.mem_univ _⟩, hzD, w,
              (hCbasic K hK).2.1 hwK, hH_adj⟩)
      have hle_union := (Finset.card_le_card hsub).trans (Finset.card_union_le (K.erase w) A)
      have hK_erase : (K.erase w).card = K.card - 1 := Finset.card_erase_of_mem hwK
      omega
    have hCompsN_sum : CompsN.card * (t - A.card) ≤ ∑ K ∈ Comps, (K.card - 1) := by
      calc
        CompsN.card * (t - A.card) = ∑ _K ∈ CompsN, (t - A.card) := by simp
        _ ≤ ∑ K ∈ CompsN, (K.card - 1) := Finset.sum_le_sum fun K hK ↦ hK_deg K hK
        _ ≤ ∑ K ∈ Comps, (K.card - 1) :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ Comps)
    have hCompsN_le : CompsN.card ≤ 1 := by
      by_contra h2
      push Not at h2
      have hmul : 2 * (t - A.card) ≤ CompsN.card * (t - A.card) :=
        Nat.mul_le_mul_right (t - A.card) h2
      omega
    have hN_cover : N ⊆ C ∪ A ∪ CompsN.biUnion id := fun x hxN ↦ by
      have hxS₀ : x ∈ S₀ := hN_sub hxN
      by_cases hxD : x ∈ D
      · dsimp only [D] at hxD
        rw [← hCun, Finset.mem_biUnion] at hxD
        obtain ⟨K, hK, hxK⟩ := hxD
        have hKN : K ∈ CompsN :=
          Finset.mem_filter.mpr ⟨hK, ⟨x, Finset.mem_inter.mpr ⟨hxK, hxN⟩⟩⟩
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨K, hKN, hxK⟩)
      · by_cases hxA : x ∈ A
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ hxA)
        · exact Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_sdiff.mpr ⟨hxS₀, fun hxDA ↦ by
              rcases Finset.mem_union.mp hxDA with h | h <;> contradiction⟩))
    have hN_le : N.card ≤ 2 * t - 1 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hCompsN_le with h0 | h1
      · have hbi : CompsN.biUnion id = ∅ := by
          rw [Finset.card_eq_zero.mp h0, Finset.biUnion_empty]
        have hsub : N ⊆ C ∪ A := by simpa [hbi] using hN_cover
        have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le C A)
        omega
      · obtain ⟨K, hK_eq⟩ := Finset.card_eq_one.mp h1
        have hKN : K ∈ CompsN := hK_eq ▸ Finset.mem_singleton_self K
        have hK : K ∈ Comps := (Finset.mem_filter.mp hKN).1
        have hK_pos : 1 ≤ K.card := Finset.card_pos.mpr (hCbasic K hK).1
        have hK_sum : K.card - 1 ≤ ∑ K' ∈ Comps, (K'.card - 1) :=
          Finset.single_le_sum (f := fun K' : Finset S ↦ K'.card - 1)
            (fun _ _ ↦ Nat.zero_le _) hK
        have hbi : CompsN.biUnion id = K := by simp [hK_eq]
        have hsub : N ⊆ C ∪ A ∪ K := by simpa [hbi] using hN_cover
        have hcard := (Finset.card_le_card hsub).trans
          ((Finset.card_union_le (C ∪ A) K).trans
            (Nat.add_le_add_right (Finset.card_union_le C A) _))
        omega
    omega

end SpiderTuran

section Witnesses

/-- The complete graph on `2 * t` vertices contains no copy of the $t$-legged spider with leg
length $2$. -/
theorem free_spiderGraph_two_completeGraph (t : ℕ) :
    (spiderGraph (fun _ : Fin t ↦ 2)).Free (⊤ : SimpleGraph (Fin (2 * t))) := by
  rintro ⟨c⟩
  have hle := Fintype.card_le_of_injective c c.injective
  simp only [Fintype.card_option, Fintype.card_sigma, Fintype.card_fin, Finset.sum_const,
    Finset.card_univ, smul_eq_mul] at hle
  omega

/-- For every `t : ℕ`, the complete graph on `2 * t + 1` vertices contains a copy of the
$t$-legged spider with leg length $2$. -/
theorem not_free_spiderGraph_two_completeGraph (t : ℕ) :
    ¬ (spiderGraph (fun _ : Fin t ↦ 2)).Free (⊤ : SimpleGraph (Fin (2 * t + 1))) := by
  rw [not_free]
  let f : Option (Σ _ : Fin t, Fin 2) → Fin (2 * t + 1)
    | none => ⟨0, by omega⟩
    | some ⟨i, j⟩ => ⟨1 + (2 * i.val + j.val), by omega⟩
  have hf_inj : Function.Injective f := by
    rintro (none | ⟨i₁, j₁⟩) (none | ⟨i₂, j₂⟩) h
    · rfl
    · simp only [f, Fin.ext_iff] at h; omega
    · simp only [f, Fin.ext_iff] at h; omega
    · simp only [f, Fin.ext_iff] at h
      have hi : i₁ = i₂ := Fin.ext (by omega)
      have hj : j₁ = j₂ := Fin.ext (by omega)
      subst hi; subst hj; rfl
  refine ⟨⟨⟨f, fun {a b} hab ↦ ?_⟩, hf_inj⟩⟩
  rw [top_adj]
  exact hf_inj.ne ((spiderGraph _).ne_of_adj hab)

/-- The complete graph on `2 * t` vertices has exactly `t * (2 * t - 1)` edges. -/
theorem card_edgeFinset_top_fin_two_mul (t : ℕ) :
    (⊤ : SimpleGraph (Fin (2 * t))).edgeFinset.card = t * (2 * t - 1) := by
  rw [card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin, Nat.choose_two_right,
    Nat.mul_assoc, Nat.mul_div_cancel_left _ (by decide)]

end Witnesses

end SimpleGraph
