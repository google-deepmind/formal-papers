module

public import PaperLib.Combinatorics.ExtremalGraphTheory.TriangleLinkGraph

import PaperLib.Combinatorics.SimpleGraph.Matching.TutteBerge

/-!
# Tightness Constructions for the Henning–Yeo Matching Bounds

This module constructs explicit finite connected `k`-regular simple graphs attaining equality in
the Henning–Yeo matching lower bounds (`SimpleGraph.IsRegularOfDegree.henning_yeo_even` and
`SimpleGraph.IsRegularOfDegree.henning_yeo_odd`) for every even `k ≥ 2` and every odd `k ≥ 3`.

## Main declarations

- `SimpleGraph.exists_connected_regular_henning_yeo_even_eq`: exact tightness construction for
  every even `k ≥ 2` (`K₃` for `k = 2`, and two bridge vertices joined to `k` copies of
  `K_{k+1} - e` for `k ≥ 4`).
- `SimpleGraph.exists_connected_regular_henning_yeo_odd_eq`: exact tightness construction for
  every odd `k ≥ 3` (a center vertex joined to `k` copies of `K_{k+2}` minus two adjacent edges
  and a near-matching).

## References

* Saieed Akbari, Reza Hosseini Dolatabadi, Mohsen Jamaali, Sandi Klavžar, Nazanin Movarraei, *On
  the $Δ$-edge stability number of graphs*, arXiv:2403.05254 (2024) (source licensed under CC BY
  4.0).
-/

public section

universe u

namespace SimpleGraph

section Tightness

private lemma card_fin_erase2 {m : ℕ} {a b : Fin m} (hne : a ≠ b) :
    ((Finset.univ.erase a).erase b).card = m - 2 := by
  rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ b⟩),
    Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]; omega

private lemma card_fin_erase3 {m : ℕ} {a b c : Fin m} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (((Finset.univ.erase a).erase b).erase c).card = m - 3 := by
  rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr
    ⟨hbc.symm, Finset.mem_erase.mpr ⟨hac.symm, Finset.mem_univ c⟩⟩), card_fin_erase2 hab]; omega

private lemma card_sum_subtype {α β : Type*} [Fintype α] [Fintype β]
    (P : α ⊕ β → Prop) [DecidablePred P] :
    Fintype.card {x : α ⊕ β // P x} =
      Fintype.card {a : α // P (.inl a)} + Fintype.card {b : β // P (.inr b)} :=
  (Fintype.card_congr {
    toFun := fun ⟨x, h⟩ ↦ match x with | .inl a => .inl ⟨a, h⟩ | .inr b => .inr ⟨b, h⟩
    invFun := fun y ↦ match y with | .inl ⟨a, h⟩ => ⟨.inl a, h⟩ | .inr ⟨b, h⟩ => ⟨.inr b, h⟩
    left_inv := fun ⟨x, _⟩ ↦ by cases x <;> rfl
    right_inv := fun y ↦ by cases y <;> rfl }).trans Fintype.card_sum

private lemma two_mul_maxMatchingSize_ge_of_involution {V : Type*} [Fintype V]
    {G : SimpleGraph V} (m : V → Option V) (U : Finset V)
    (hadj : ∀ u v, m u = some v → G.Adj u v) (hinv : ∀ u v, m u = some v → m v = some u)
    (hunm : ∀ u, m u = none → u ∈ U) : Fintype.card V - U.card ≤ 2 * G.maxMatchingSize := by
  classical
  have hm : G.IsMatchOn Finset.univ m :=
    ⟨fun u v h ↦ ⟨Finset.mem_univ _, Finset.mem_univ _, hadj u v h⟩, hinv⟩
  have hunm_le : unmatchedOn Finset.univ m ≤ U.card := by
    rw [unmatchedOn_def]; exact Finset.card_le_card fun u hu ↦ hunm u (Finset.mem_filter.mp hu).2
  have := matchedOn_add_unmatchedOn Finset.univ m; have := matchedOn_le_maxMatchedOn hm
  rw [Finset.card_univ] at *; rw [← G.maxMatchedOn_univ_eq_two_mul_maxMatchingSize]; omega

private lemma card_filter_le_of_mem_matching {V : Type*}
    {G : SimpleGraph V} {M E : Finset (Sym2 V)} (hM : G.IsMatchingSet (M : Set (Sym2 V)))
    (hEM : E ⊆ M) (T : Finset V) (hT : ∀ e ∈ E, ∃ v ∈ e, v ∈ T) : E.card ≤ T.card := by
  classical
  by_cases hE : E = ∅; · simp [hE]
  · obtain ⟨e₀, he₀⟩ := Finset.ne_empty_iff_nonempty.mp hE
    let pick : Sym2 V → V := fun e ↦ if h : ∃ v ∈ e, v ∈ T then h.choose else (hT e₀ he₀).choose
    refine Finset.card_le_card_of_injOn pick (fun e he ↦ ?_) (fun e₁ he₁ e₂ he₂ heq ↦ ?_)
    · simp only [pick, hT e he, ↓reduceDIte]; exact (hT e he).choose_spec.2
    · have h1 := hT e₁ he₁; have h2 := hT e₂ he₂; simp only [pick, h1, h2, ↓reduceDIte] at heq
      exact hM.eq_of_mem (hEM he₁) (hEM he₂) h1.choose_spec.1 (heq ▸ h2.choose_spec.1)

private lemma barrier_odd_copy_bound {V : Type*} [Fintype V]
    {G : SimpleGraph V} {k m : ℕ} (hm_odd : Odd m) (S : Finset V) (Vi : Fin k → Finset V)
    (hVi_card : ∀ i, (Vi i).card = m)
    (hVi_disj : ∀ {i₁ i₂}, i₁ ≠ i₂ → Disjoint (Vi i₁) (Vi i₂)) (hVi_S_disj : ∀ i, Disjoint (Vi i) S)
    (hnoS : ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v)
    (hnoCross : ∀ i₁ i₂, i₁ ≠ i₂ → ∀ u ∈ Vi i₁, ∀ v ∈ Vi i₂, ¬ G.Adj u v)
    (hcov : ∀ v : V, v ∈ S ∨ ∃ i, v ∈ Vi i) :
    2 * G.maxMatchingSize ≤ k * (m - 1) + 2 * S.card := by
  classical
  obtain ⟨M, hM, hcard⟩ := G.exists_isMatchingSet_card_eq_maxMatchingSize; rw [← hcard]
  let Mi : Fin k → Finset (Sym2 V) := fun i ↦ M.filter fun e ↦ ∀ v ∈ e, v ∈ Vi i
  let Bi : Fin k → Finset (Sym2 V) :=
    fun i ↦ M.filter fun e ↦ (∃ v ∈ e, v ∈ Vi i) ∧ (∃ w ∈ e, w ∈ S)
  have hM_part : ∀ e ∈ M, ∃ i, e ∈ Mi i ∨ e ∈ Bi i := fun e he ↦ by
    have heG := hM.1 he; induction e using Sym2.ind with | _ u v =>
    rcases hcov u with huS | ⟨i, hi⟩ <;> rcases hcov v with hvS | ⟨j, hj⟩
    · exact (hnoS u huS v hvS heG).elim
    · exact ⟨j, Or.inr (Finset.mem_filter.mpr
        ⟨he, ⟨v, Sym2.mem_mk_right _ _, hj⟩, ⟨u, Sym2.mem_mk_left _ _, huS⟩⟩)⟩
    · exact ⟨i, Or.inr (Finset.mem_filter.mpr
        ⟨he, ⟨u, Sym2.mem_mk_left _ _, hi⟩, ⟨v, Sym2.mem_mk_right _ _, hvS⟩⟩)⟩
    · have hij : i = j := by by_contra hne; exact hnoCross i j hne u hi v hj heG
      subst hij; exact ⟨i, Or.inl (Finset.mem_filter.mpr ⟨he, fun w hw ↦
        (Sym2.mem_iff.mp hw).elim (· ▸ hi) (· ▸ hj)⟩)⟩
  have hM_le : M.card ≤ ∑ i : Fin k, ((Mi i).card + (Bi i).card) :=
    (Finset.card_le_card fun e he ↦ let ⟨i, hi⟩ := hM_part e he
      Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_union.mpr hi⟩).trans <|
    Finset.card_biUnion_le.trans_eq <| Finset.sum_congr rfl fun i _ ↦
      Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun e h1 h2 ↦
        let ⟨_, hw, hwS⟩ := (Finset.mem_filter.mp h2).2.2
        Finset.disjoint_left.mp (hVi_S_disj i) ((Finset.mem_filter.mp h1).2 _ hw) hwS)
  have hBi_sum : ∑ i : Fin k, (Bi i).card ≤ S.card := by
    have hdisjB : ((Finset.univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint Bi := by
      intro i₁ _ i₂ _ hne; change Disjoint (Bi i₁) (Bi i₂); rw [Finset.disjoint_left]; intro e h1 h2
      obtain ⟨_, ⟨v₁, hv₁e, hv₁V⟩, ⟨w₁, hw₁e, hw₁S⟩⟩ := Finset.mem_filter.mp h1
      obtain ⟨_, ⟨v₂, hv₂e, hv₂V⟩, _⟩ := Finset.mem_filter.mp h2
      induction e using Sym2.ind with | _ a b =>
      rcases Sym2.mem_iff.mp hv₁e with rfl | rfl <;> rcases Sym2.mem_iff.mp hv₂e with rfl | rfl <;>
        first | exact Finset.disjoint_left.mp (hVi_disj hne) hv₁V hv₂V
              | exact (Sym2.mem_iff.mp hw₁e).elim (fun h ↦ Finset.disjoint_left.mp
                  (hVi_S_disj i₁) hv₁V (h ▸ hw₁S)) (fun h ↦ Finset.disjoint_left.mp
                  (hVi_S_disj i₂) hv₂V (h ▸ hw₁S))
              | exact (Sym2.mem_iff.mp hw₁e).elim (fun h ↦ Finset.disjoint_left.mp
                  (hVi_S_disj i₂) hv₂V (h ▸ hw₁S)) (fun h ↦ Finset.disjoint_left.mp
                  (hVi_S_disj i₁) hv₁V (h ▸ hw₁S))
    rw [← Finset.card_biUnion hdisjB]; exact card_filter_le_of_mem_matching hM
      (Finset.biUnion_subset.mpr fun _ _ ↦ Finset.filter_subset _ _) S fun e he ↦
      let ⟨_, _, heB⟩ := Finset.mem_biUnion.mp he; (Finset.mem_filter.mp heB).2.2
  have hcopy : ∀ i, 2 * (Mi i).card + (Bi i).card ≤ m := fun i ↦ by
    let U1 := edgeMatchingVerts (Mi i)
    have hU1_sub : U1 ⊆ Vi i := fun v hv ↦
      let ⟨_, heMi, hve⟩ := mem_edgeMatchingVerts_iff.mp hv; (Finset.mem_filter.mp heMi).2 v hve
    have hU1_card : U1.card = 2 * (Mi i).card :=
      (hM.mono (Finset.filter_subset _ _)).card_edgeMatchingVerts
    have hBi_le : (Bi i).card ≤ (Vi i \ U1).card :=
      card_filter_le_of_mem_matching hM (Finset.filter_subset _ _) (Vi i \ U1) fun e he ↦ by
        obtain ⟨heM, ⟨v, hve, hvV⟩, ⟨w, hwe, hwS⟩⟩ := Finset.mem_filter.mp he
        obtain hnot : v ∉ U1 := fun hU ↦
          let ⟨e', he'Mi, hve'⟩ := mem_edgeMatchingVerts_iff.mp hU
          Finset.disjoint_left.mp (hVi_S_disj i) ((Finset.mem_filter.mp he'Mi).2 w
            (hM.eq_of_mem heM (Finset.mem_filter.mp he'Mi).1 hve hve' ▸ hwe)) hwS
        exact ⟨v, hve, Finset.mem_sdiff.mpr ⟨hvV, hnot⟩⟩
    have := Finset.card_sdiff_add_card_eq_card hU1_sub; have := hVi_card i; omega
  have hstep : ∀ i, 2 * (Mi i).card + 2 * (Bi i).card ≤ (m - 1) + 2 * (Bi i).card := fun i ↦ by
    have := hcopy i; obtain ⟨r, hr⟩ := hm_odd; by_cases h0 : (Bi i).card = 0 <;> omega
  have hsum : ∑ i : Fin k, (2 * (Mi i).card + 2 * (Bi i).card) ≤
      k * (m - 1) + 2 * ∑ i : Fin k, (Bi i).card :=
    (Finset.sum_le_sum fun i _ ↦ hstep i).trans_eq (by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, Finset.mul_sum])
  have : 2 * M.card ≤ ∑ i : Fin k, (2 * (Mi i).card + 2 * (Bi i).card) :=
    (Nat.mul_le_mul_left 2 hM_le).trans_eq (by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring)
  omega

private lemma tightCopyUpper {S₀ : Type*} [Fintype S₀] {k m : ℕ}
    (G : SimpleGraph (S₀ ⊕ (Fin k × Fin m))) (hm_odd : Odd m)
    (hnoS : ∀ s₁ s₂ : S₀, ¬ G.Adj (.inl s₁) (.inl s₂))
    (hnoCross : ∀ {i₁ i₂ : Fin k} {j₁ j₂ : Fin m}, i₁ ≠ i₂ →
      ¬ G.Adj (.inr (i₁, j₁)) (.inr (i₂, j₂))) :
    2 * G.maxMatchingSize ≤ k * (m - 1) + 2 * Fintype.card S₀ := by
  classical
  let S : Finset (S₀ ⊕ (Fin k × Fin m)) := Finset.univ.image Sum.inl
  let Vi : Fin k → Finset (S₀ ⊕ (Fin k × Fin m)) :=
    fun i ↦ Finset.univ.image fun j : Fin m ↦ .inr (i, j)
  have hupp := barrier_odd_copy_bound hm_odd S Vi
    (fun i ↦ by rw [Finset.card_image_of_injective _
        (fun _ _ h ↦ (Prod.mk.inj (Sum.inr.inj h)).2), Finset.card_univ, Fintype.card_fin])
    (fun {i₁ i₂} hne ↦ Finset.disjoint_left.mpr fun _ h1 h2 ↦
      let ⟨_, _, h1'⟩ := Finset.mem_image.mp h1; let ⟨_, _, h2'⟩ := Finset.mem_image.mp h2
      hne (Prod.mk.inj (Sum.inr.inj (h1'.trans h2'.symm))).1)
    (fun i ↦ Finset.disjoint_left.mpr fun _ hv hvS ↦ by
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hv; obtain ⟨_, _, hc⟩ := Finset.mem_image.mp hvS
      cases hc)
    (fun _ hu _ hv hadj ↦ let ⟨s₁, _, h1⟩ := Finset.mem_image.mp hu
      let ⟨s₂, _, h2⟩ := Finset.mem_image.mp hv; hnoS s₁ s₂ (h1 ▸ h2 ▸ hadj))
    (fun _ _ hne _ hu _ hv hadj ↦ let ⟨_, _, h1⟩ := Finset.mem_image.mp hu
      let ⟨_, _, h2⟩ := Finset.mem_image.mp hv; hnoCross hne (h1 ▸ h2 ▸ hadj))
    (fun v ↦ by rcases v with s | ⟨i, j⟩
                · exact Or.inl (Finset.mem_image.mpr ⟨s, Finset.mem_univ _, rfl⟩)
                · exact Or.inr ⟨i, Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩⟩)
  have : S.card = Fintype.card S₀ :=
    (Finset.card_image_of_injective _ Sum.inl_injective).trans Finset.card_univ
  omega

private def evenTightGraph (k : ℕ) : SimpleGraph (Bool ⊕ (Fin k × Fin (k + 1))) where
  Adj x y := match x, y with
    | .inl false, .inr p => p.2.val = 0 | .inr p, .inl false => p.2.val = 0
    | .inl true, .inr p => p.2.val = 1 | .inr p, .inl true => p.2.val = 1
    | .inr p₁, .inr p₂ => p₁.1 = p₂.1 ∧ p₁.2 ≠ p₂.2 ∧
        ¬ ((p₁.2.val = 0 ∧ p₂.2.val = 1) ∨ (p₁.2.val = 1 ∧ p₂.2.val = 0))
    | .inl _, .inl _ => False
  symm.symm := fun x y h ↦ by
    rcases x with b₁ | p₁ <;> rcases y with b₂ | p₂
    · cases b₁ <;> cases b₂ <;> exact h
    · cases b₁ <;> exact h
    · cases b₂ <;> exact h
    · exact ⟨h.1.symm, h.2.1.symm, fun hc ↦ h.2.2 (hc.elim (fun h1 ↦ Or.inr ⟨h1.2, h1.1⟩)
        (fun h1 ↦ Or.inl ⟨h1.2, h1.1⟩))⟩
  loopless.irrefl := fun x h ↦ by
    cases x with
    | inl b => cases b <;> exact h
    | inr p => exact h.2.1 rfl

private lemma evenTightGraph_connected {k : ℕ} (hk : 4 ≤ k) : (evenTightGraph k).Connected := by
  let G := evenTightGraph k
  have h01 : ∀ i' : Fin k, G.Reachable (.inr (i', ⟨0, by omega⟩)) (.inr (i', ⟨1, by omega⟩)) :=
    fun i' ↦ (Adj.reachable (show G.Adj (.inr (i', ⟨0, by omega⟩)) (.inr (i', ⟨2, by omega⟩)) from
        ⟨rfl, Fin.ext_iff.ne.mpr (by dsimp; omega), by dsimp; omega⟩)).trans
      (Adj.reachable (show G.Adj (.inr (i', ⟨2, by omega⟩)) (.inr (i', ⟨1, by omega⟩)) from
        ⟨rfl, Fin.ext_iff.ne.mpr (by dsimp; omega), by dsimp; omega⟩))
  have hreach0 : ∀ v, G.Reachable (.inl false) v := fun v ↦ by
    rcases v with b | ⟨i, j⟩
    · cases b
      · exact .rfl
      · exact (Adj.reachable (show G.Adj (.inl false) (.inr (⟨0, by omega⟩, ⟨0, by omega⟩)) from
          rfl)).trans ((h01 ⟨0, by omega⟩).trans
          (Adj.reachable (show G.Adj (.inr (⟨0, by omega⟩, ⟨1, by omega⟩)) (.inl true) from rfl)))
    · have p0 : G.Adj (.inl false) (.inr (i, ⟨0, by omega⟩)) := rfl
      by_cases hj0 : j.val = 0; · rw [show j = ⟨0, by omega⟩ from Fin.ext hj0]; exact p0.reachable
      by_cases hj1 : j.val = 1
      · rw [show j = ⟨1, by omega⟩ from Fin.ext hj1]; exact p0.reachable.trans (h01 i)
      · exact p0.reachable.trans (Adj.reachable (⟨rfl, fun h ↦ hj0 (congrArg Fin.val h).symm,
          by dsimp; omega⟩ : G.Adj (.inr (i, ⟨0, by omega⟩)) (.inr (i, j))))
  exact { preconnected := fun u v ↦ (hreach0 u).symm.trans (hreach0 v), nonempty := ⟨.inl false⟩ }

private lemma card_fin_subtype_eq {m : ℕ} {P : Fin m → Prop} [DecidablePred P] {s : Finset (Fin m)}
    (h : Finset.univ.filter P = s) : Fintype.card {x // P x} = s.card :=
  (Fintype.card_subtype P).trans (congrArg Finset.card h)

private lemma evenTightGraph_regular {k : ℕ} (hk : 4 ≤ k) [(evenTightGraph k).LocallyFinite] :
    (evenTightGraph k).IsRegularOfDegree k := by
  classical
  let G := evenTightGraph k; intro v
  rw [← G.card_neighborSet_eq_degree,
    Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ mem_neighborSet G v _)]
  rcases v with b | ⟨i, j⟩
  · rw [card_sum_subtype, Fintype.card_eq_zero_iff.mpr
        ⟨fun ⟨x, h⟩ ↦ by cases b <;> cases x <;> exact h⟩, zero_add]
    let z : Fin (k + 1) := if b then ⟨1, by omega⟩ else ⟨0, by omega⟩
    exact (Fintype.card_congr ⟨fun ⟨p, _⟩ ↦ p.1, fun i ↦ ⟨(i, z), by cases b <;> rfl⟩,
      fun ⟨p, hp⟩ ↦ Subtype.ext (Prod.ext rfl (Fin.ext (by
        cases b <;> dsimp [G, evenTightGraph] at hp <;> simp [z, hp]))), fun _ ↦ rfl⟩).trans
      (Fintype.card_fin k)
  · let z0 : Fin (k + 1) := ⟨0, by omega⟩; let z1 : Fin (k + 1) := ⟨1, by omega⟩
    have hz0 : z0.val = 0 := rfl; have hz1 : z1.val = 1 := rfl
    have hz01 : z0 ≠ z1 := Fin.ext_iff.ne.mpr (by rw [hz0, hz1]; omega)
    rw [card_sum_subtype, show Fintype.card {p : _ // G.Adj (.inr (i, j)) (.inr p)} =
        Fintype.card {j' : Fin (k + 1) // G.Adj (.inr (i, j)) (.inr (i, j'))} from
      Fintype.card_congr ⟨fun ⟨⟨_, j'⟩, h⟩ ↦ ⟨j', ⟨rfl, h.2⟩⟩, fun ⟨j', h⟩ ↦ ⟨⟨i, j'⟩, h⟩,
        fun ⟨⟨_, _⟩, h⟩ ↦ by cases h.1; rfl, fun _ ↦ rfl⟩]
    by_cases hj01 : j.val = 0 ∨ j.val = 1
    · have hb : Fintype.card {b' : Bool // G.Adj (.inr (i, j)) (.inl b')} = 1 :=
        Fintype.card_congr ⟨fun _ ↦ (), fun _ ↦ ⟨if j.val = 0 then false else true, by
            dsimp [G, evenTightGraph]; split_ifs <;> rcases hj01 with h | h <;> simp_all⟩,
          fun ⟨b', hb'⟩ ↦ Subtype.ext (by
            cases b' <;> dsimp [G, evenTightGraph] at hb' <;> rcases hj01 with h | h <;> simp_all),
          fun _ ↦ rfl⟩
      have hf : (Finset.univ.filter fun j' : Fin (k + 1) ↦
          G.Adj (.inr (i, j)) (.inr (i, j'))) = (Finset.univ.erase z0).erase z1 := by
        ext j'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq,
          and_true, G, evenTightGraph, Fin.ext_iff, hz0, hz1]; rcases hj01 with h | h <;> omega
      rw [hb, card_fin_subtype_eq hf, card_fin_erase2 hz01]; omega
    · rw [Fintype.card_eq_zero_iff.mpr ⟨fun ⟨b', hb'⟩ ↦ by
          cases b' <;> dsimp [G, evenTightGraph] at hb' <;> omega⟩, zero_add,
        card_fin_subtype_eq (show (Finset.univ.filter fun j' : Fin (k + 1) ↦
            G.Adj (.inr (i, j)) (.inr (i, j'))) = Finset.univ.erase j by
          ext j'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
            ne_eq, and_true, G, evenTightGraph, Fin.ext_iff]; omega),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; omega

private def pairGe1Nat (x : ℕ) : ℕ := if x = 0 then 0 else if x % 2 = 1 then x + 1 else x - 1

private lemma pairGe1Nat_props {k' x : ℕ} (heven : Even k') (hx0 : 0 < x) (hx : x < k' + 1) :
    pairGe1Nat x < k' + 1 ∧ pairGe1Nat (pairGe1Nat x) = x ∧ 0 < pairGe1Nat x ∧
    pairGe1Nat x ≠ x ∧ ¬ ((x = 0 ∧ pairGe1Nat x = 1) ∨ (x = 1 ∧ pairGe1Nat x = 0)) ∧
    (3 ≤ x → 3 ≤ pairGe1Nat x) := by
  obtain ⟨r, rfl⟩ := heven; by_cases h1 : x % 2 = 1
  · rw [show pairGe1Nat x = x + 1 by simp [pairGe1Nat, show x ≠ 0 by omega, h1]]
    exact ⟨by omega, by simp [pairGe1Nat, show (x + 1) % 2 ≠ 1 by omega],
      by omega, by omega, by omega, by omega⟩
  · rw [show pairGe1Nat x = x - 1 by simp [pairGe1Nat, show x ≠ 0 by omega, h1]]
    exact ⟨by omega, (by simp [pairGe1Nat, show x - 1 ≠ 0 by omega,
      show (x - 1) % 2 = 1 by omega]; omega), by omega, by omega, by omega, by omega⟩

private lemma evenTightGraph_maxMatchingSize_eq {k : ℕ} (heven : Even k) (hk : 4 ≤ k) :
    (evenTightGraph k).maxMatchingSize = (k ^ 2 + 4) / 2 := by
  classical
  let V := Bool ⊕ (Fin k × Fin (k + 1)); obtain ⟨r, rfl⟩ := heven
  have hk2_div : (r + r) ^ 2 + 4 = 2 * (((r + r) ^ 2 + 4) / 2) := by
    have : (r + r) ^ 2 = 4 * r ^ 2 := by ring
    omega
  refine le_antisymm ?_ ?_
  · have hupp := tightCopyUpper (evenTightGraph (r + r)) ⟨r, by ring⟩
      (fun b₁ b₂ h ↦ by cases b₁ <;> cases b₂ <;> exact h) (fun hne h ↦ hne h.1)
    rw [Fintype.card_bool, show r + r + 1 - 1 = r + r by omega, ← sq] at hupp; omega
  · let pairGe1 : Fin (r + r + 1) → Fin (r + r + 1) := fun j ↦ ⟨pairGe1Nat j.val, by
      by_cases hj0 : j.val = 0; · simp [pairGe1Nat, hj0]
      · exact (pairGe1Nat_props ⟨r, rfl⟩ (by omega) j.isLt).1⟩
    let m : V → Option V := fun x ↦ match x with
      | .inl false => some (.inr (⟨0, by omega⟩, ⟨0, by omega⟩))
      | .inl true => some (.inr (⟨1, by omega⟩, ⟨1, by omega⟩))
      | .inr (i, j) => if i.val = 0 ∧ j.val = 0 then some (.inl false)
          else if i.val = 1 ∧ j.val = 1 then some (.inl true)
          else if i.val = 1 ∧ j.val = 0 then some (.inr (i, ⟨2, by omega⟩))
          else if i.val = 1 ∧ j.val = 2 then some (.inr (i, ⟨0, by omega⟩))
          else if j.val = 0 then none else some (.inr (i, pairGe1 j))
    let U : Finset V :=
      (Finset.univ.filter fun i : Fin (r + r) ↦ 2 ≤ i.val).image fun i ↦ .inr (i, ⟨0, by omega⟩)
    have hm_le := two_mul_maxMatchingSize_ge_of_involution (G := evenTightGraph (r + r)) m U
      (fun u v huv ↦ by
        rcases u with b | ⟨i, j⟩
        · cases b <;> simp only [m, Option.some.injEq] at huv <;> subst huv <;> rfl
        · simp only [m] at huv; split_ifs at huv with h00 h11 h10 h12 hj0 <;> cases huv
          · exact h00.2
          · exact h11.2
          · exact ⟨rfl, Fin.ext_iff.ne.mpr (by dsimp; omega),
              by rintro (⟨_, h2⟩ | ⟨h1, _⟩) <;> dsimp at * <;> omega⟩
          · exact ⟨rfl, Fin.ext_iff.ne.mpr (by dsimp; omega),
              by rintro (⟨h1, _⟩ | ⟨_, h2⟩) <;> dsimp at * <;> omega⟩
          · obtain ⟨_, _, _, hne, hno, _⟩ := pairGe1Nat_props ⟨r, rfl⟩ (by omega) j.isLt
            exact ⟨rfl, Fin.ext_iff.ne.mpr hne.symm, hno⟩)
      (fun u v huv ↦ by
        rcases u with b | ⟨i, j⟩
        · cases b <;> simp only [m, Option.some.injEq] at huv <;> subst huv <;> simp [m]
        · simp only [m] at huv; split_ifs at huv with h00 h11 h10 h12 hj0 <;> cases huv
          · simp only [m]; exact congrArg (some ∘ Sum.inr)
              (Prod.ext (Fin.ext h00.1).symm (Fin.ext h00.2).symm)
          · simp only [m]; exact congrArg (some ∘ Sum.inr)
              (Prod.ext (Fin.ext h11.1).symm (Fin.ext h11.2).symm)
          · dsimp only [m]; simp only [h10.1, show (1 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega,
              show (2 : ℕ) ≠ 0 by omega, false_and, true_and, ↓reduceIte]
            exact congrArg some (congrArg Sum.inr (Prod.ext rfl (Fin.ext h10.2.symm)))
          · dsimp only [m]; simp only [h12.1, show (1 : ℕ) ≠ 0 by omega, show (0 : ℕ) ≠ 1 by omega,
              false_and, true_and, ↓reduceIte]
            exact congrArg some (congrArg Sum.inr (Prod.ext rfl (Fin.ext h12.2.symm)))
          · obtain ⟨_, hback, _, _, _, h3⟩ := pairGe1Nat_props ⟨r, rfl⟩ (by omega) j.isLt
            have hback' : pairGe1 (pairGe1 j) = j := Fin.ext hback
            have hj3 : i.val = 1 → 3 ≤ j.val := fun hi1 ↦ by
              by_contra hlt; rcases (by omega : j.val = 1 ∨ j.val = 2) with h | h
              · exact h11 ⟨hi1, h⟩
              · exact h12 ⟨hi1, h⟩
            dsimp only [m]; split_ifs with ha hb hc hd he
            · exfalso; exact (by omega : pairGe1Nat j.val ≠ 0) ha.2
            · exfalso; have := h3 (hj3 hb.1); exact (by omega : pairGe1Nat j.val ≠ 1) hb.2
            · exfalso; exact (by omega : pairGe1Nat j.val ≠ 0) hc.2
            · exfalso; have := h3 (hj3 hd.1); exact (by omega : pairGe1Nat j.val ≠ 2) hd.2
            · exfalso; exact (by omega : pairGe1Nat j.val ≠ 0) he
            · exact congrArg some (congrArg Sum.inr (Prod.ext rfl hback')))
      (fun u hu ↦ by
        rcases u with b | ⟨i, j⟩
        · cases b <;> simp [m] at hu
        · simp only [m] at hu; split_ifs at hu with h00 h11 h10 h12 hj0
          exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩,
            congrArg Sum.inr (Prod.ext rfl (Fin.ext hj0).symm)⟩)
    have hU_card : U.card = r + r - 2 := by
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj (Sum.inr.inj h)).1),
        show (Finset.univ.filter fun i : Fin (r + r) ↦ 2 ≤ i.val) =
          (Finset.univ.erase ⟨0, by omega⟩).erase ⟨1, by omega⟩ from
          Finset.ext fun i ↦ by simp [Fin.ext_iff]; omega,
        card_fin_erase2 (Fin.ext_iff.ne.mpr (by dsimp; omega))]
    rw [hU_card, show Fintype.card V = (r + r) ^ 2 + (r + r) + 2 from by
      simp [V, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; ring] at hm_le; omega

private lemma exists_ulift_graph_witness {V₀ : Type} [Fintype V₀] {G₀ : SimpleGraph V₀}
    [G₀.LocallyFinite] {k : ℕ} (hconn : G₀.Connected) (hreg : G₀.IsRegularOfDegree k) :
    ∃ (V : Type u) (_ : Fintype V) (G : SimpleGraph V) (_ : G.LocallyFinite),
      G.Connected ∧ G.IsRegularOfDegree k ∧
        Fintype.card V = Fintype.card V₀ ∧ G.maxMatchingSize = G₀.maxMatchingSize := by
  classical
  let G : SimpleGraph (ULift.{u} V₀) := G₀.comap ULift.down
  let e : G ≃g G₀ :=
    { toEquiv := Equiv.ulift
      map_rel_iff' := Iff.rfl }
  refine ⟨ULift.{u} V₀, inferInstance, G, inferInstance, e.connected_iff.mpr hconn,
    fun v ↦ (e.degree_eq v).symm.trans (hreg (e v)), Fintype.card_ulift V₀,
    maxMatchingSize_congr e⟩

/-- **Henning–Yeo tightness (even degree)**: for every even `k ≥ 2`, there exists a finite
connected `k`-regular simple graph attaining equality in `IsRegularOfDegree.henning_yeo_even`. -/
theorem exists_connected_regular_henning_yeo_even_eq {k : ℕ} (heven : Even k) (hk : 2 ≤ k) :
    ∃ (V : Type u) (_ : Fintype V) (G : SimpleGraph V) (_ : G.LocallyFinite),
      G.Connected ∧ G.IsRegularOfDegree k ∧
        (G.maxMatchingSize : ℝ) =
          min (((k ^ 2 + 4 : ℝ) * Fintype.card V) / (2 * (k ^ 2 + k + 2)))
            ((Fintype.card V - 1 : ℝ) / 2) := by
  by_cases hk2 : k = 2
  · subst hk2
    have hreg0 : (⊤ : SimpleGraph (Fin 3)).IsRegularOfDegree 2 := by
      simpa using (IsRegularOfDegree.top : (⊤ : SimpleGraph (Fin 3)).IsRegularOfDegree _)
    obtain ⟨V, _, G, _, hconn, hreg, hV, hm⟩ := exists_ulift_graph_witness connected_top hreg0
    refine ⟨V, inferInstance, G, inferInstance, hconn, hreg, ?_⟩
    have hmax : (⊤ : SimpleGraph (Fin 3)).maxMatchingSize = 1 := le_antisymm
      (by have := (⊤ : SimpleGraph (Fin 3)).two_mul_maxMatchingSize_le_card; simp at this; omega)
      (le_maxMatchingSize_of_hasMatchingOfSize ⟨{s((0 : Fin 3), 1)}, ⟨fun e he ↦ by
        rw [Finset.coe_singleton, Set.mem_singleton_iff] at he; subst he; decide,
        fun _ h₁ _ h₂ hne ↦ absurd (by simp_all : _ = _) hne⟩, by simp⟩)
    rw [hm, hmax, hV, Fintype.card_fin]; norm_num
  · have hk4 : 4 ≤ k := by obtain ⟨t, ht⟩ := heven; omega
    classical
    obtain ⟨V, _, G, _, hconn, hreg, hVcard, hm⟩ := exists_ulift_graph_witness
      (evenTightGraph_connected hk4) (evenTightGraph_regular hk4)
    refine ⟨V, inferInstance, G, inferInstance, hconn, hreg, ?_⟩
    rw [hm, evenTightGraph_maxMatchingSize_eq heven hk4, hVcard]
    have hV : (Fintype.card (Bool ⊕ (Fin k × Fin (k + 1))) : ℝ) = (k : ℝ) ^ 2 + k + 2 := by
      simp [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; ring
    have hLHS : (((k ^ 2 + 4) / 2 : ℕ) : ℝ) = ((k : ℝ) ^ 2 + 4) / 2 := by
      obtain ⟨t, rfl⟩ := heven
      have hR : ((((t + t) ^ 2 + 4) / 2 * 2 : ℕ) : ℝ) = (((t + t) ^ 2 + 4 : ℕ) : ℝ) := by
        exact_mod_cast (by have : (t + t) ^ 2 = 4 * t ^ 2 := (by ring); omega :
          ((t + t) ^ 2 + 4) / 2 * 2 = (t + t) ^ 2 + 4)
      push_cast at hR ⊢; linarith
    have hk_real : (4 : ℝ) ≤ k := by exact_mod_cast hk4
    have hden_pos : (0 : ℝ) < (k : ℝ) ^ 2 + k + 2 := by nlinarith
    have hfirst : ((k : ℝ) ^ 2 + 4) * Fintype.card (Bool ⊕ (Fin k × Fin (k + 1))) /
        (2 * ((k : ℝ) ^ 2 + k + 2)) = ((k : ℝ) ^ 2 + 4) / 2 := by rw [hV]; field_simp [hden_pos.ne']
    rw [hLHS, hfirst, min_eq_left (by rw [hV]; linarith)]

private def oddTightMiss {k : ℕ} (a b : Fin (k + 2)) : Prop :=
  (a.val = 0 ∧ (b.val = 1 ∨ b.val = 2)) ∨ (b.val = 0 ∧ (a.val = 1 ∨ a.val = 2)) ∨
    (3 ≤ a.val ∧ Odd a.val ∧ b.val = a.val + 1) ∨ (3 ≤ b.val ∧ Odd b.val ∧ a.val = b.val + 1)

private def oddTightGraph (k : ℕ) : SimpleGraph (Unit ⊕ (Fin k × Fin (k + 2))) where
  Adj x y := match x, y with
    | .inl _, .inr p => p.2.val = 0 | .inr p, .inl _ => p.2.val = 0
    | .inr p₁, .inr p₂ => p₁.1 = p₂.1 ∧ p₁.2 ≠ p₂.2 ∧ ¬ oddTightMiss p₁.2 p₂.2
    | .inl _, .inl _ => False
  symm.symm := fun x y h ↦ by
    rcases x with _ | p₁ <;> rcases y with _ | p₂ <;> first | exact h |
      refine ⟨h.1.symm, h.2.1.symm, fun hm ↦ h.2.2 ?_⟩
    rcases hm with h1 | h1 | h1 | h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inl h1
    · exact Or.inr (Or.inr (Or.inr h1))
    · exact Or.inr (Or.inr (Or.inl h1))
  loopless.irrefl := fun x h ↦ by
    cases x with
    | inl _ => exact h
    | inr p => exact h.2.1 rfl

private lemma oddTightGraph_connected {k : ℕ} (hk : 3 ≤ k) : (oddTightGraph k).Connected := by
  let G := oddTightGraph k; have hreach0 : ∀ v, G.Reachable (.inl ()) v := by
    rintro (_ | ⟨i, j⟩); · exact .rfl
    · have p0 : G.Adj (.inl ()) (.inr (i, ⟨0, by omega⟩)) := rfl
      have p03 : G.Adj (.inr (i, ⟨0, by omega⟩)) (.inr (i, ⟨3, by omega⟩)) := ⟨rfl,
        Fin.ext_iff.ne.mpr (by dsimp; omega), by rintro (h | h | h | h) <;> dsimp at h <;> omega⟩
      by_cases hj0 : j.val = 0; · rw [show j = ⟨0, by omega⟩ from Fin.ext hj0]; exact p0.reachable
      by_cases h12 : j.val = 1 ∨ j.val = 2
      · exact p0.reachable.trans (p03.reachable.trans (Adj.reachable (show G.Adj
          (.inr (i, ⟨3, by omega⟩)) (.inr (i, j)) from ⟨rfl, Fin.ext_iff.ne.mpr (by dsimp; omega),
          by rintro (h | h | h | h) <;> dsimp at h <;> omega⟩)))
      · exact p0.reachable.trans (Adj.reachable (show G.Adj (.inr (i, ⟨0, by omega⟩))
          (.inr (i, j)) from ⟨rfl, Fin.ext_iff.ne.mpr (by dsimp; omega),
          by rintro (h | h | h | h) <;> dsimp at h <;> omega⟩))
  exact { preconnected := fun u v ↦ (hreach0 u).symm.trans (hreach0 v), nonempty := ⟨.inl ()⟩ }

private lemma oddTightGraph_regular {k : ℕ} (hodd : Odd k) (hk : 3 ≤ k)
    [(oddTightGraph k).LocallyFinite] : (oddTightGraph k).IsRegularOfDegree k := by
  classical
  let G := oddTightGraph k; intro v
  rw [← G.card_neighborSet_eq_degree,
    Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ mem_neighborSet G v _)]
  rcases v with u | ⟨i, j⟩
  · rw [card_sum_subtype, Fintype.card_eq_zero_iff.mpr ⟨fun ⟨_, h⟩ ↦ h⟩, zero_add]
    exact (Fintype.card_congr ⟨fun ⟨p, _⟩ ↦ p.1, fun i ↦ ⟨(i, ⟨0, by omega⟩), rfl⟩,
      fun ⟨p, hp⟩ ↦ Subtype.ext (Prod.ext rfl (Fin.ext (show p.2.val = 0 from hp).symm)),
      fun _ ↦ rfl⟩).trans (Fintype.card_fin k)
  · let z0 : Fin (k + 2) := ⟨0, by omega⟩; let z1 : Fin (k + 2) := ⟨1, by omega⟩
    let z2 : Fin (k + 2) := ⟨2, by omega⟩
    have hz0 : z0.val = 0 := rfl; have hz1 : z1.val = 1 := rfl; have hz2 : z2.val = 2 := rfl
    have hz01 : z0 ≠ z1 := Fin.ext_iff.ne.mpr (by rw [hz0, hz1]; omega)
    have hz02 : z0 ≠ z2 := Fin.ext_iff.ne.mpr (by rw [hz0, hz2]; omega)
    have hz12 : z1 ≠ z2 := Fin.ext_iff.ne.mpr (by rw [hz1, hz2]; omega)
    have hr : Fintype.card {p : Fin k × Fin (k + 2) // G.Adj (.inr (i, j)) (.inr p)} =
        Fintype.card {j' : Fin (k + 2) // G.Adj (.inr (i, j)) (.inr (i, j'))} :=
      Fintype.card_congr ⟨fun ⟨⟨_, j'⟩, h⟩ ↦ ⟨j', ⟨rfl, h.2⟩⟩, fun ⟨j', h⟩ ↦ ⟨⟨i, j'⟩, h⟩,
        fun ⟨⟨_, _⟩, h⟩ ↦ by cases h.1; rfl, fun _ ↦ rfl⟩
    rw [card_sum_subtype, hr]; have hodd_iff : ∀ n : ℕ, Odd n ↔ n % 2 = 1 := fun _ ↦ Nat.odd_iff
    by_cases hj0 : j.val = 0
    · have hb : Fintype.card {_u : Unit // G.Adj (.inr (i, j)) (.inl _u)} = 1 :=
        Fintype.card_congr ⟨fun _ ↦ (), fun _ ↦ ⟨(), hj0⟩, fun ⟨⟨⟩, _⟩ ↦ rfl, fun _ ↦ rfl⟩
      have hf : (Finset.univ.filter fun j' : Fin (k + 2) ↦
          G.Adj (.inr (i, j)) (.inr (i, j'))) = ((Finset.univ.erase z0).erase z1).erase z2 := by
        ext j'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq,
          and_true, G, oddTightGraph, oddTightMiss, hj0, Fin.ext_iff, hz0, hz1, hz2, hodd_iff]
        omega
      rw [hb, card_fin_subtype_eq hf, card_fin_erase3 hz01 hz02 hz12]; omega
    · rw [Fintype.card_eq_zero_iff.mpr ⟨fun ⟨_, h⟩ ↦ hj0 h⟩, zero_add]
      by_cases hj12 : j.val = 1 ∨ j.val = 2
      · let zk : Fin (k + 2) := if j.val = 1 then z1 else z2
        have hzk0 : z0 ≠ zk := by
          dsimp [zk]; split_ifs
          · exact hz01
          · exact hz02
        have hzk_val : zk.val = j.val := by dsimp [zk]; split_ifs <;> omega
        have hf : (Finset.univ.filter fun j' : Fin (k + 2) ↦
            G.Adj (.inr (i, j)) (.inr (i, j'))) = (Finset.univ.erase z0).erase zk := by
          ext j'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq,
            and_true, G, oddTightGraph, oddTightMiss, Fin.ext_iff, hz0, hzk_val, hodd_iff]
          rcases hj12 with h | h <;> rw [h]
          · refine ⟨fun ⟨hne, hno⟩ ↦ ⟨fun h1 ↦ hne (by omega),
              fun h0 ↦ hno (Or.inr (Or.inl ⟨h0, Or.inl rfl⟩))⟩, fun ⟨h1, h0⟩ ↦ ⟨by omega, ?_⟩⟩
            rintro (⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨_, _, h1'⟩) <;> omega
          · refine ⟨fun ⟨hne, hno⟩ ↦ ⟨fun h2 ↦ hne (by omega),
              fun h0 ↦ hno (Or.inr (Or.inl ⟨h0, Or.inr rfl⟩))⟩, fun ⟨h2, h0⟩ ↦ ⟨by omega, ?_⟩⟩
            rintro (⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨_, _, h2'⟩) <;> omega
        rw [card_fin_subtype_eq hf, card_fin_erase2 hzk0]; omega
      · obtain ⟨r, hr⟩ := hodd; have hjlt := j.isLt
        let pj : Fin (k + 2) :=
            ⟨if j.val % 2 = 1 then j.val + 1 else j.val - 1, by split_ifs <;> omega⟩
        have hpj_val : pj.val = if j.val % 2 = 1 then j.val + 1 else j.val - 1 := rfl
        have hpj_ne : pj ≠ j := Fin.ext_iff.ne.mpr (by rw [hpj_val]; split_ifs <;> omega)
        have hf : (Finset.univ.filter fun j' : Fin (k + 2) ↦
            G.Adj (.inr (i, j)) (.inr (i, j'))) = (Finset.univ.erase j).erase pj := by
          ext j'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
            ne_eq, and_true, G, oddTightGraph, oddTightMiss, Fin.ext_iff, hpj_val, hodd_iff]
          split_ifs <;> omega
        rw [card_fin_subtype_eq hf, card_fin_erase2 hpj_ne.symm]; omega

private def pairInNat (t x : ℕ) : ℕ :=
  if x = 0 then 0 else if x = 1 then 3 else if x = 3 then 1
  else if x = 2 then 2 * t + 2 else if x = 2 * t + 2 then 2
  else if x % 2 = 0 then x + 1 else x - 1

private lemma pairInNat_props {t x : ℕ} (ht : 1 ≤ t) (hx0 : 0 < x) (hx : x < 2 * t + 3) :
    pairInNat t x < 2 * t + 3 ∧ pairInNat t (pairInNat t x) = x ∧
    0 < pairInNat t x ∧ pairInNat t x ≠ x ∧
    ¬ ((x = 0 ∧ (pairInNat t x = 1 ∨ pairInNat t x = 2)) ∨
       (pairInNat t x = 0 ∧ (x = 1 ∨ x = 2)) ∨
       (3 ≤ x ∧ Odd x ∧ pairInNat t x = x + 1) ∨
       (3 ≤ pairInNat t x ∧ Odd (pairInNat t x) ∧ x = pairInNat t x + 1)) := by
  have ho : ∀ n : ℕ, Odd n ↔ n % 2 = 1 := fun _ ↦ Nat.odd_iff
  by_cases h1 : x = 1; · subst h1; simp [pairInNat]; omega
  by_cases h3 : x = 3; · subst h3; simp [pairInNat]
  by_cases h2 : x = 2
  · subst h2; rw [show pairInNat t 2 = 2 * t + 2 by simp [pairInNat]]
    exact ⟨by omega, by simp [pairInNat], by omega, by omega, by simp [ho]⟩
  by_cases hl : x = 2 * t + 2
  · subst hl; rw [show pairInNat t (2 * t + 2) = 2 by simp [pairInNat]]
    exact ⟨by omega, by simp [pairInNat], by omega, by omega, by simp [ho]⟩
  by_cases hev : x % 2 = 0
  · rw [show pairInNat t x = x + 1 by simp [pairInNat, show x ≠ 0 by omega, h1, h3, h2, hl, hev]]
    refine ⟨by omega, ?_, by omega, by omega, by rw [ho, ho]; omega⟩
    rw [pairInNat, ite_eq_right_iff.mpr fun _ ↦ by omega, ite_eq_right_iff.mpr fun _ ↦ by omega,
      ite_eq_right_iff.mpr fun _ ↦ by omega, ite_eq_right_iff.mpr fun _ ↦ by omega,
      ite_eq_right_iff.mpr fun _ ↦ by omega, ite_eq_right_iff.mpr fun _ ↦ by omega]; omega
  · rw [show pairInNat t x = x - 1 by simp [pairInNat, show x ≠ 0 by omega, h1, h3, h2, hl, hev]]
    refine ⟨by omega, ?_, by omega, by omega, by rw [ho, ho]; omega⟩
    rw [pairInNat, ite_eq_right_iff.mpr fun _ ↦ by omega, ite_eq_right_iff.mpr fun _ ↦ by omega,
      ite_eq_right_iff.mpr fun _ ↦ by omega, ite_eq_right_iff.mpr fun _ ↦ by omega,
      ite_eq_right_iff.mpr fun _ ↦ by omega, ite_eq_left_iff.mpr fun _ ↦ by omega]; omega

private lemma oddTightGraph_maxMatchingSize_eq {k : ℕ} (hodd : Odd k) (hk : 3 ≤ k) :
    (oddTightGraph k).maxMatchingSize = 1 + k * (k + 1) / 2 := by
  classical
  let V := Unit ⊕ (Fin k × Fin (k + 2)); obtain ⟨t, ht⟩ := hodd; subst ht
  rw [show (2 * t + 1) * (2 * t + 1 + 1) / 2 = (2 * t + 1) * (t + 1) from by
    rw [show (2 * t + 1) * (2 * t + 1 + 1) = (2 * t + 1) * (t + 1) * 2 by ring,
      Nat.mul_div_cancel _ (by decide)]]
  refine le_antisymm ?_ ?_
  · have hupp := tightCopyUpper (oddTightGraph (2 * t + 1)) ⟨t + 1, by ring⟩
      (fun _ _ h ↦ h) (fun hne h ↦ hne h.1)
    rw [Fintype.card_unit, show 2 * t + 3 - 1 = 2 * (t + 1) by omega] at hupp
    have : (2 * t + 1) * (2 * (t + 1)) + 2 * 1 = 2 * (1 + (2 * t + 1) * (t + 1)) := by ring
    omega
  · let pairIn : Fin (2 * t + 3) → Fin (2 * t + 3) := fun j ↦ ⟨pairInNat t j.val, by
      by_cases hj0 : j.val = 0; · simp [pairInNat, hj0]
      · exact (pairInNat_props (by omega) (by omega) j.isLt).1⟩
    let m : V → Option V := fun x ↦ match x with
      | .inl _ => some (.inr (⟨0, by omega⟩, ⟨0, by omega⟩))
      | .inr (i, j) => if i.val = 0 ∧ j.val = 0 then some (.inl ())
          else if j.val = 0 then none else some (.inr (i, pairIn j))
    let U : Finset V :=
      (Finset.univ.erase (⟨0, by omega⟩ : Fin (2 * t + 1))).image fun i ↦ .inr (i, ⟨0, by omega⟩)
    have hm_le := two_mul_maxMatchingSize_ge_of_involution (G := oddTightGraph (2 * t + 1)) m U
      (fun u v huv ↦ by
        rcases u with _ | ⟨i, j⟩
        · simp only [m, Option.some.injEq] at huv; subst huv; rfl
        · simp only [m] at huv; split_ifs at huv with h00 hj0 <;> cases huv
          · exact h00.2
          · obtain ⟨_, _, _, hne, hno⟩ := pairInNat_props (by omega) (Nat.pos_of_ne_zero hj0) j.isLt
            exact ⟨rfl, Fin.ext_iff.ne.mpr hne.symm, hno⟩)
      (fun u v huv ↦ by
        rcases u with _ | ⟨i, j⟩
        · simp only [m, Option.some.injEq] at huv; subst huv; simp [m]
        · simp only [m] at huv; split_ifs at huv with h00 hj0 <;> cases huv
          · simp only [m]; exact congrArg (some ∘ Sum.inr)
              (Prod.ext (Fin.ext h00.1).symm (Fin.ext h00.2).symm)
          · obtain ⟨_, hback, _, _, _⟩ := pairInNat_props (by omega) (Nat.pos_of_ne_zero hj0) j.isLt
            have hne0 : (pairIn j).val ≠ 0 := by dsimp [pairIn]; omega
            have hback' : pairIn (pairIn j) = j := Fin.ext hback
            dsimp only [m]; simp only [hne0, and_false, ↓reduceIte, hback'])
      (fun u hu ↦ by
        rcases u with _ | ⟨i, j⟩; · simp [m] at hu
        · simp only [m] at hu; split_ifs at hu with h00 hj0
          exact Finset.mem_image.mpr ⟨i, Finset.mem_erase.mpr
            ⟨Fin.ext_iff.ne.mpr (fun hi0 ↦ h00 ⟨hi0, hj0⟩), Finset.mem_univ _⟩,
            congrArg Sum.inr (Prod.ext rfl (Fin.ext hj0).symm)⟩)
    rw [show U.card = 2 * t from by
        rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj (Sum.inr.inj h)).1),
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; omega,
      show Fintype.card V = (2 * t + 1) * (2 * t + 3) + 1 from by
        simp [V, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; ring,
      show (2 * t + 1) * (2 * t + 3) + 1 - 2 * t = 2 * (1 + (2 * t + 1) * (t + 1)) from by
        zify [show 2 * t ≤ (2 * t + 1) * (2 * t + 3) + 1 by nlinarith]; ring] at hm_le; omega

/-- **Henning–Yeo tightness (odd degree)**: for every odd `k ≥ 3`, there exists a finite
connected `k`-regular simple graph attaining equality in `IsRegularOfDegree.henning_yeo_odd`. -/
theorem exists_connected_regular_henning_yeo_odd_eq {k : ℕ} (hodd : Odd k) (hk : 3 ≤ k) :
    ∃ (V : Type u) (_ : Fintype V) (G : SimpleGraph V) (_ : G.LocallyFinite),
      G.Connected ∧ G.IsRegularOfDegree k ∧ (G.maxMatchingSize : ℝ) =
        (((k ^ 3 - k ^ 2 - 2 : ℝ) * Fintype.card V - 2 * k + 2) / (2 * (k ^ 3 - 3 * k))) := by
  classical
  obtain ⟨V, _, G, _, hconn, hreg, hVcard, hm⟩ := exists_ulift_graph_witness
    (oddTightGraph_connected hk) (oddTightGraph_regular hodd hk)
  refine ⟨V, inferInstance, G, inferInstance, hconn, hreg, ?_⟩
  rw [hm, oddTightGraph_maxMatchingSize_eq hodd hk, hVcard]
  have hV : (Fintype.card (Unit ⊕ (Fin k × Fin (k + 2))) : ℝ) = ((k : ℝ) + 1) ^ 2 := by
    simp [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; ring
  have hk_real : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hk2_real : (9 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
  have hden_pos : (0 : ℝ) < 2 * ((k : ℝ) ^ 3 - 3 * k) := by
    rw [show (k : ℝ) ^ 3 - 3 * k = k * ((k : ℝ) ^ 2 - 3) by ring]
    exact mul_pos zero_lt_two (mul_pos (by linarith) (by linarith))
  have hLHS : ((1 + k * (k + 1) / 2 : ℕ) : ℝ) = (2 + (k : ℝ) * (k + 1)) / 2 := by
    obtain ⟨t, rfl⟩ := hodd
    have hR : (((1 + (2 * t + 1) * (2 * t + 1 + 1) / 2 : ℕ) * 2 : ℕ) : ℝ) =
        ((2 + (2 * t + 1) * (2 * t + 1 + 1) : ℕ) : ℝ) := by
      exact_mod_cast (by
        rw [show (2 * t + 1) * (2 * t + 1 + 1) = (2 * t + 1) * (t + 1) * 2 by ring,
          Nat.mul_div_cancel _ (by decide)]; ring :
        (1 + (2 * t + 1) * (2 * t + 1 + 1) / 2 : ℕ) * 2 = 2 + (2 * t + 1) * (2 * t + 1 + 1))
    push_cast at hR ⊢; linarith
  rw [hLHS, hV, eq_div_iff hden_pos.ne']; ring

end Tightness

end SimpleGraph
