module

public import PaperLib.Combinatorics.LabeledTree.RootedForest

/-!
# Generalized Prüfer Bijection and Decorated Rooted Forest Enumeration

This module develops edge- and root-decorated rooted forests on `SimpleGraph V`, proves the
generalized Prüfer bijection between `SimpleGraph.DecoratedRootedForest V X Y` and
`SimpleGraph.GenPruferSeq V X Y` on finite nonempty linearly ordered vertex types, deduces the
forest enumeration formula `(m * |X| + |Y|) ^ (m - 1) * |Y|` and the classical Prüfer bijection
for labeled trees, and supplies concrete sharpness and separation witnesses.

## Main declarations

- `SimpleGraph.DecoratedRootedForest`, `SimpleGraph.GenPruferSeq`,
  `SimpleGraph.pruferEncode`, `SimpleGraph.pruferDecode`,
  `SimpleGraph.pruferDecode_pruferEncode`, `SimpleGraph.pruferEncode_pruferDecode`,
  `SimpleGraph.decoratedRootedForestEquivGenPruferSeq`
- `SimpleGraph.card_genPruferSeq`, `SimpleGraph.card_decoratedRootedForest`,
  `SimpleGraph.treeEquivPruferCode`
- `SimpleGraph.card_decoratedRootedForest_empty`,
  `SimpleGraph.card_decoratedRootedForest_fin_two`,
  `SimpleGraph.card_decoratedRootedForest_fin_three`,
  `SimpleGraph.exists_isRootedForest_fin_three`,
  `SimpleGraph.exists_isAcyclic_not_isRootedForest_fin_three`

## References

* Laurent Bartholdi, Persi Diaconis, *An algorithm for uniform generation of unlabeled trees
  (P\'olya trees), with an extension of Cayley's formula*, arXiv:2411.17613 (2024) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Decorated Rooted Forests and the Generalized Prüfer Bijection -/

section GeneralizedPrufer

private lemma heq_edge_val {V : Type*} {G₁ G₂ : SimpleGraph V} (h : G₁ = G₂)
    {a : G₁.edgeSet} {b : G₂.edgeSet} (hab : HEq a b) : a.val = b.val := by
  subst h; exact congrArg Subtype.val (eq_of_heq hab)

private lemma heq_mem_val {V : Type*} {S₁ S₂ : Set V} (h : S₁ = S₂)
    {a : S₁} {b : S₂} (hab : HEq a b) : a.val = b.val := by
  subst h; exact congrArg Subtype.val (eq_of_heq hab)

/-- A rooted forest on `V` equipped with edge labels in `X` and root labels in `Y`. -/
@[ext] structure DecoratedRootedForest (V X Y : Type*) where
  /-- Underlying simple graph of the rooted forest. -/ graph : SimpleGraph V
  /-- Set of root vertices, one per component. -/ roots : Set V
  /-- Proof that `graph` is a rooted forest with root set `roots`. -/
  isRootedForest : graph.IsRootedForest roots
  /-- Label in `X` assigned to each edge of `graph`. -/ edgeLabel : graph.edgeSet → X
  /-- Label in `Y` assigned to each root vertex in `roots`. -/ rootLabel : roots → Y

/-- Finite type instance for decorated rooted forests on finite vertex and label types. -/
noncomputable instance instFintypeDecoratedRootedForest (V X Y : Type*)
    [Fintype V] [Fintype X] [Fintype Y] : Fintype (DecoratedRootedForest V X Y) := by
  classical
  let toTuple (D : DecoratedRootedForest V X Y) :
      (Sym2 V → Bool) × (V → Bool) × (Sym2 V → Option X) × (V → Option Y) :=
    (fun e ↦ decide (e ∈ D.graph.edgeSet), fun v ↦ decide (v ∈ D.roots),
     fun e ↦ if h : e ∈ D.graph.edgeSet then some (D.edgeLabel ⟨e, h⟩) else none,
     fun v ↦ if h : v ∈ D.roots then some (D.rootLabel ⟨v, h⟩) else none)
  have hinj : Function.Injective toTuple := fun D₁ D₂ h ↦ by
    have hg : D₁.graph = D₂.graph := edgeSet_inj.mp (Set.ext fun e ↦ by
      simpa [toTuple] using congrFun (congrArg Prod.fst h) e)
    have hr : D₁.roots = D₂.roots := Set.ext fun v ↦ by
      simpa [toTuple] using congrFun (congrArg (fun p ↦ p.2.1) h) v
    cases D₁; cases D₂; dsimp only at hg hr; subst hg hr; congr 1
    · funext ⟨e, he⟩; simpa [toTuple, he] using congrFun (congrArg (fun p ↦ p.2.2.1) h) e
    · funext ⟨v, hv⟩; simpa [toTuple, hv] using congrFun (congrArg (fun p ↦ p.2.2.2) h) v
  let _ : Finite (DecoratedRootedForest V X Y) := Finite.of_injective toTuple hinj
  exact Fintype.ofFinite _

/-- Generalized Prüfer sequences of length `|V|` over `(V × X) ⊕ Y` with final entry in `Y`. -/
def GenPruferSeq (V X Y : Type*) [Fintype V] [Nonempty V] : Type _ :=
  {s : Fin (Fintype.card V) → (V × X) ⊕ Y //
    (s ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩).isRight}

/-- Adjoin the virtual root `none` to a finset `S : Finset V` inside `Option V`. -/
def sOpt {V : Type*} [DecidableEq V] (S : Finset V) : Finset (Option V) :=
  insert none (S.image some)

lemma mem_sOpt_iff {V : Type*} [DecidableEq V] (S : Finset V) (x : Option V) :
    x ∈ sOpt S ↔ x = none ∨ ∃ v ∈ S, x = some v := by
  simp only [sOpt, Finset.mem_insert, Finset.mem_image]
  exact ⟨fun h ↦ h.elim Or.inl (fun ⟨v, hv, he⟩ ↦ Or.inr ⟨v, hv, he.symm⟩),
    fun h ↦ h.elim Or.inl (fun ⟨v, hv, he⟩ ↦ Or.inr ⟨v, hv, he.symm⟩)⟩

lemma none_mem_sOpt {V : Type*} [DecidableEq V] (S : Finset V) : none ∈ sOpt S :=
  Finset.mem_insert_self _ _

lemma some_mem_sOpt {V : Type*} [DecidableEq V] (S : Finset V) (v : V) :
    some v ∈ sOpt S ↔ v ∈ S := by simp [mem_sOpt_iff]

lemma sOpt_erase {V : Type*} [DecidableEq V] (S : Finset V) (v : V) :
    sOpt (S.erase v) = (sOpt S).erase (some v) := by
  ext (_ | u) <;> simp [none_mem_sOpt, some_mem_sOpt]

lemma sOpt_univ {V : Type*} [Fintype V] [DecidableEq V] :
    sOpt (Finset.univ : Finset V) = Finset.univ := by
  ext (_ | v) <;> simp [none_mem_sOpt, some_mem_sOpt]

lemma sOpt_empty {V : Type*} [DecidableEq V] : sOpt (∅ : Finset V) = {none} := by
  ext (_ | v) <;> simp [none_mem_sOpt, some_mem_sOpt]

/-- Non-virtual leaf predicate: `v ∈ S` has a unique neighbor in `sOpt S` inside `T`. -/
def IsLeafOpt {V : Type*} [DecidableEq V] (T : SimpleGraph (Option V))
    (S : Finset V) (v : V) : Prop :=
  v ∈ S ∧ ∃! w : Option V, w ∈ sOpt S ∧ T.Adj (some v) w

lemma isLeafOpt_iff_degree_induce_eq_one {V : Type*} [DecidableEq V]
    {T : SimpleGraph (Option V)} {S : Finset V} {v : V} (hv : v ∈ S)
    [Fintype ↑((T.induce (sOpt S : Set (Option V))).neighborSet
      ⟨some v, (some_mem_sOpt S v).mpr hv⟩)] :
    IsLeafOpt T S v ↔ (T.induce (sOpt S : Set (Option V))).degree
      ⟨some v, (some_mem_sOpt S v).mpr hv⟩ = 1 := by
  rw [degree_eq_one_iff_existsUnique_adj]
  exact ⟨fun ⟨_, w, ⟨hwS, hvw⟩, hu⟩ ↦
      ⟨⟨w, hwS⟩, hvw, fun u h ↦ Subtype.ext (hu u.val ⟨u.property, h⟩)⟩,
    fun ⟨w, hvw, hu⟩ ↦
      ⟨hv, w.val, ⟨w.property, hvw⟩, fun u h ↦ congrArg Subtype.val (hu ⟨u, h.1⟩ h.2)⟩⟩

private lemma isLeafOpt_iff_card_filter_eq_one {V : Type*} [DecidableEq V]
    {T : SimpleGraph (Option V)} {S : Finset V} {v : V} (hv : v ∈ S)
    [DecidablePred (T.Adj (some v))] :
    IsLeafOpt T S v ↔ ((sOpt S).filter (T.Adj (some v))).card = 1 := by
  rw [Finset.card_eq_one]
  exact ⟨fun ⟨_, w, hw, hu⟩ ↦ ⟨w, Finset.ext fun u ↦ by
      simp only [Finset.mem_filter, Finset.mem_singleton]; exact ⟨hu u, (· ▸ hw)⟩⟩,
    fun ⟨w, hf⟩ ↦ ⟨hv, w, Finset.mem_filter.mp (hf ▸ Finset.mem_singleton_self w),
      fun u hu ↦ Finset.mem_singleton.mp (hf ▸ Finset.mem_filter.mpr hu)⟩⟩

lemma exists_leafOpt_of_isTree {V : Type*} [DecidableEq V] {T : SimpleGraph (Option V)}
    {S : Finset V} (hT : (T.induce (sOpt S : Set (Option V))).IsTree) (hne : S.Nonempty) :
    ∃ v, IsLeafOpt T S v := by
  classical
  obtain ⟨w₀, hw₀⟩ := hne
  have : Nontrivial (sOpt S : Set (Option V)) :=
    ⟨⟨⟨none, none_mem_sOpt S⟩, ⟨some w₀, (some_mem_sOpt S _).mpr hw₀⟩,
      fun h ↦ Option.some_ne_none _ (congrArg Subtype.val h).symm⟩⟩
  obtain ⟨u, v, huv, hu, hv⟩ := hT.exists_ne_and_degree_eq_one
  have of_ne : ∀ z : (sOpt S : Set (Option V)), z.val ≠ none →
      (T.induce (sOpt S : Set (Option V))).degree z = 1 → ∃ w, IsLeafOpt T S w := by
    rintro ⟨_ | w, hw⟩ hne1 hdeg
    · exact absurd rfl hne1
    · exact ⟨w, (isLeafOpt_iff_degree_induce_eq_one ((some_mem_sOpt S w).mp hw)).mpr hdeg⟩
  rcases eq_or_ne u.val none with hu0 | hu0
  · exact of_ne v (fun hv0 ↦ huv (Subtype.ext (hu0.trans hv0.symm))) hv
  · exact of_ne u hu0 hu

/-- Graph isomorphism between `T.induce (sOpt (S.erase ℓ))` and removing `some ℓ`. -/
def sOptEraseIso {V : Type*} [DecidableEq V] (T : SimpleGraph (Option V))
    (S : Finset V) {ℓ : V} (hℓ : ℓ ∈ S) :
    T.induce (sOpt (S.erase ℓ) : Set (Option V)) ≃g
      (T.induce (sOpt S : Set (Option V))).induce
        ({⟨some ℓ, (some_mem_sOpt S ℓ).mpr hℓ⟩}ᶜ : Set (sOpt S : Set (Option V))) where
  toFun x :=
    have hx : x.val ∈ (sOpt S).erase (some ℓ) := by rw [← sOpt_erase]; exact x.property
    ⟨⟨x.val, Finset.mem_of_mem_erase hx⟩,
      fun h ↦ Finset.ne_of_mem_erase hx (congrArg Subtype.val h)⟩
  invFun y := ⟨y.val.val, by
    rw [sOpt_erase]; exact Finset.mem_erase.mpr ⟨fun h ↦ y.property
        (Subtype.ext h), y.val.property⟩⟩
  left_inv _ := rfl; right_inv _ := rfl; map_rel_iff' := Iff.rfl

lemma isTree_induce_sOpt_erase {V : Type*} [DecidableEq V] {T : SimpleGraph (Option V)}
    {S : Finset V} {ℓ : V} (hT : (T.induce (sOpt S : Set (Option V))).IsTree)
    (hℓ : IsLeafOpt T S ℓ) : (T.induce (sOpt (S.erase ℓ) : Set (Option V))).IsTree := by
  classical
  rw [(sOptEraseIso T S hℓ.1).isTree_iff]
  exact ⟨hT.connected.induce_compl_singleton_of_degree_eq_one
    ((isLeafOpt_iff_degree_induce_eq_one hℓ.1).mp hℓ), hT.isAcyclic.induce _⟩

private lemma isTree_induce_sOpt_of_erase {V : Type*} [DecidableEq V]
    {T : SimpleGraph (Option V)} {S : Finset V} {ℓ : V} (hℓ : IsLeafOpt T S ℓ)
    (hT : (T.induce (sOpt (S.erase ℓ) : Set (Option V))).IsTree) :
    (T.induce (sOpt S : Set (Option V))).IsTree := by
  obtain ⟨p, ⟨hpS, hℓp⟩, hp_uniq⟩ := hℓ.2
  have hp_er : p ∈ sOpt (S.erase ℓ) := by
    rw [sOpt_erase]; exact Finset.mem_erase.mpr ⟨hℓp.ne', hpS⟩
  have _ : Nonempty (sOpt S : Set (Option V)) := ⟨⟨none, none_mem_sOpt S⟩⟩
  let inc : T.induce (sOpt (S.erase ℓ) : Set (Option V)) →g
      T.induce (sOpt S : Set (Option V)) :=
    ⟨fun z ↦ ⟨z.val, (Finset.mem_erase.mp (by rw [← sOpt_erase]; exact z.property)).2⟩, fun h ↦ h⟩
  have hreach : ∀ x : (sOpt S : Set (Option V)),
      (T.induce (sOpt S : Set (Option V))).Reachable x ⟨p, hpS⟩ := fun x ↦ by
    by_cases hx : x.val = some ℓ
    · rw [show x = ⟨some ℓ, (some_mem_sOpt S ℓ).mpr hℓ.1⟩ from Subtype.ext hx]
      exact Adj.reachable hℓp
    · exact (hT.connected ⟨x.val, by rw [sOpt_erase]; exact Finset.mem_erase.mpr ⟨hx, x.property⟩⟩
        ⟨p, hp_er⟩).map inc
  refine ⟨⟨fun x y ↦ (hreach x).trans (hreach y).symm⟩, fun v c hc ↦ ?_⟩
  have hnot : (⟨some ℓ, (some_mem_sOpt S ℓ).mpr hℓ.1⟩ : (sOpt S : Set (Option V))) ∉
      c.support := fun hm ↦ by
    let c' := c.rotate ⟨some ℓ, (some_mem_sOpt S ℓ).mpr hℓ.1⟩ hm; have hc' := hc.rotate hm
    exact hc'.snd_ne_penultimate <| Subtype.ext <|
      (hp_uniq _ ⟨c'.snd.property, c'.adj_snd hc'.not_nil⟩).trans
        (hp_uniq _ ⟨c'.penultimate.property, (c'.adj_penultimate hc'.not_nil).symm⟩).symm
  exact ((sOptEraseIso T S hℓ.1).isTree_iff.mp hT).isAcyclic _
    (Walk.IsCycle.of_map (f := (Embedding.induce _).toHom) (by rw [Walk.map_induce]; exact hc) :
      (c.induce ({⟨some ℓ, (some_mem_sOpt S ℓ).mpr hℓ.1⟩}ᶜ : Set _)
        (fun _ hz h ↦ hnot (h ▸ hz))).IsCycle)

/-- Specification of a complete rooted peeling `(S, ℓ, p)` of `T : SimpleGraph (Option V)`. -/
def IsRootedPeeling {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph (Option V)) (S : ℕ → Finset V)
    (ℓ : Fin (Fintype.card V) → V) (p : Fin (Fintype.card V) → Option V) : Prop :=
  S 0 = Finset.univ ∧ S (Fintype.card V) = ∅ ∧
  (∀ i : Fin (Fintype.card V), S (i.val + 1) = (S i.val).erase (ℓ i)) ∧
  (∀ i : Fin (Fintype.card V),
    ℓ i ∈ S i.val ∧ p i ∈ sOpt (S (i.val + 1)) ∧ T.Adj (some (ℓ i)) (p i) ∧
    ∀ w ∈ sOpt (S i.val), T.Adj (some (ℓ i)) w → w = p i) ∧
  (∀ i m : Fin (Fintype.card V), i.val ≤ m.val → p m ≠ some (ℓ i))

private lemma nat_down_ind {n : ℕ} {P : ℕ → Prop} (h0 : P n)
    (hstep : ∀ k < n, P (k + 1) → P k) : ∀ k ≤ n, P k := by
  suffices ∀ d ≤ n, P (n - d) from fun k hk ↦ by
    simpa [Nat.sub_sub_self hk] using this (n - k) (Nat.sub_le n k)
  intro d; induction d with
  | zero => exact fun _ ↦ h0
  | succ d ih =>
    intro hd; exact hstep (n - (d + 1)) (by omega)
      ((show n - (d + 1) + 1 = n - d by omega) ▸ ih (Nat.le_of_succ_le hd))

private lemma rootedPeeling_subset {V : Type*} [Fintype V] [DecidableEq V]
    {S : ℕ → Finset V} {ℓ : Fin (Fintype.card V) → V}
    (hstep : ∀ i : Fin (Fintype.card V), S (i.val + 1) = (S i.val).erase (ℓ i))
    {j k : ℕ} (hjk : j ≤ k) (hk : k ≤ Fintype.card V) : S k ⊆ S j := by
  induction k with
  | zero => obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hjk; exact Finset.Subset.rfl
  | succ k ih =>
    rcases eq_or_lt_of_le hjk with rfl | hlt
    · exact Finset.Subset.rfl
    · exact ((hstep ⟨k, hk⟩).symm ▸ Finset.erase_subset _ _).trans
        (ih (Nat.le_of_lt_succ hlt) (Nat.le_of_succ_le hk))

private lemma rootedPeeling_notMem_pair {V : Type*} [Fintype V] [DecidableEq V]
    {S : ℕ → Finset V} {ℓ : Fin (Fintype.card V) → V}
    (hstep : ∀ i : Fin (Fintype.card V), S (i.val + 1) = (S i.val).erase (ℓ i))
    {i : Fin (Fintype.card V)} {k : ℕ} (hik : i.val < k) (hk : k ≤ Fintype.card V)
    {a b : Option V} (ha : a ∈ sOpt (S k)) (hb : b ∈ sOpt (S k)) :
    some (ℓ i) ∉ s(a, b) := fun hmem ↦ (Sym2.mem_iff.mp hmem).elim
  (fun h ↦ Finset.notMem_erase _ _
    (hstep i ▸ rootedPeeling_subset hstep hik hk ((some_mem_sOpt _ _).mp (h ▸ ha))))
  (fun h ↦ Finset.notMem_erase _ _
    (hstep i ▸ rootedPeeling_subset hstep hik hk ((some_mem_sOpt _ _).mp (h ▸ hb))))

private lemma rootedPeeling_degree {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph (Option V)} {S : ℕ → Finset V}
    {ℓ : Fin (Fintype.card V) → V} {p : Fin (Fintype.card V) → Option V}
    (hP : IsRootedPeeling T S ℓ p) [DecidableRel T.Adj] :
    ∀ k ≤ Fintype.card V, ∀ v ∈ S k, ((sOpt (S k)).filter (T.Adj (some v))).card =
      (Finset.univ.filter
        (fun m : Fin (Fintype.card V) ↦ k ≤ m.val ∧ p m = some v)).card + 1 := by
  obtain ⟨_, hlast, hstep, hleaf, hnotmem⟩ := hP
  refine nat_down_ind (fun v hv ↦ (Finset.notMem_empty v (hlast ▸ hv)).elim) ?_
  intro k hk ih v hv; let idx : Fin (Fintype.card V) := ⟨k, hk⟩
  obtain ⟨hℓS, hpS, hℓp, huniq⟩ := hleaf idx
  have hpS_k : p idx ∈ sOpt (S k) := by
    rw [hstep idx, sOpt_erase] at hpS; exact Finset.mem_of_mem_erase hpS
  by_cases hvℓ : v = ℓ idx
  · subst hvℓ
    rw [(isLeafOpt_iff_card_filter_eq_one hℓS).mp
        ⟨hℓS, p idx, ⟨hpS_k, hℓp⟩, fun w ⟨hwS, hadj⟩ ↦ huniq w hwS hadj⟩,
      Finset.card_eq_zero.mpr
        (Finset.filter_eq_empty_iff.mpr fun m _ ⟨h, hm⟩ ↦ hnotmem idx m h hm)]
  · have hih := ih v (hstep idx ▸ Finset.mem_erase.mpr ⟨hvℓ, hv⟩)
    have hL_er : ((sOpt (S k)).filter (T.Adj (some v))).erase (some (ℓ idx)) =
        (sOpt (S (k + 1))).filter (T.Adj (some v)) := by
      rw [hstep idx, sOpt_erase, Finset.filter_erase]
    have hR_er : (Finset.univ.filter (fun m : Fin (Fintype.card V) ↦
          k ≤ m.val ∧ p m = some v)).erase idx =
        Finset.univ.filter (fun m : Fin (Fintype.card V) ↦ k + 1 ≤ m.val ∧ p m = some v) :=
      Finset.ext fun m ↦ by
        simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨hne, hle, hm⟩ ↦ ⟨lt_of_le_of_ne hle (fun h ↦ hne (Fin.ext h.symm)), hm⟩,
          fun ⟨hle, hm⟩ ↦ ⟨fun h ↦ by rw [h] at hle; exact Nat.not_succ_le_self k hle,
            Nat.le_of_succ_le hle, hm⟩⟩
    have hL_mem : some (ℓ idx) ∈ (sOpt (S k)).filter (T.Adj (some v)) ↔ p idx = some v := by
      rw [Finset.mem_filter]
      exact ⟨fun ⟨_, h⟩ ↦ (huniq (some v) ((some_mem_sOpt _ _).mpr hv) h.symm).symm,
        fun h ↦ ⟨(some_mem_sOpt _ _).mpr hℓS, h ▸ hℓp.symm⟩⟩
    have hR_mem : idx ∈ Finset.univ.filter (fun m : Fin (Fintype.card V) ↦
          k ≤ m.val ∧ p m = some v) ↔ p idx = some v := by simp [idx]
    by_cases hpi : p idx = some v
    · rw [← Finset.card_erase_add_one (hL_mem.mpr hpi),
        ← Finset.card_erase_add_one (hR_mem.mpr hpi), hL_er, hR_er, hih]
    · rw [← Finset.erase_eq_of_notMem (mt hL_mem.mp hpi),
        ← Finset.erase_eq_of_notMem (mt hR_mem.mp hpi), hL_er, hR_er, hih]

private lemma rootedPeeling_isLeafOpt_iff {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph (Option V)} {S : ℕ → Finset V}
    {ℓ : Fin (Fintype.card V) → V} {p : Fin (Fintype.card V) → Option V}
    (hP : IsRootedPeeling T S ℓ p) {k : ℕ} (hk : k ≤ Fintype.card V)
    {v : V} (hv : v ∈ S k) :
    IsLeafOpt T (S k) v ↔ ∀ m : Fin (Fintype.card V), k ≤ m.val → p m ≠ some v := by
  classical
  rw [isLeafOpt_iff_card_filter_eq_one hv, rootedPeeling_degree hP k hk v hv]
  simp only [Nat.add_eq_right, Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_univ,
    true_implies, not_and]

lemma rootedPeeling_mem_edgeSet_iff {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph (Option V)} {S : ℕ → Finset V}
    {ℓ : Fin (Fintype.card V) → V} {p : Fin (Fintype.card V) → Option V}
    (hP : IsRootedPeeling T S ℓ p) : ∀ k ≤ Fintype.card V, ∀ e : Sym2 (Option V),
      (∀ u ∈ e, u ∈ sOpt (S k)) →
      (e ∈ T.edgeSet ↔ ∃ m : Fin (Fintype.card V), k ≤ m.val ∧ e = s(some (ℓ m), p m)) := by
  obtain ⟨_, hlast, hstep, hleaf, _⟩ := hP
  refine nat_down_ind ?_ ?_
  · intro e he; rw [hlast, sOpt_empty] at he
    induction e using Sym2.inductionOn with | _ a b =>
      have ha : a = none := Finset.mem_singleton.mp (he a (Sym2.mem_mk_left a b))
      have hb : b = none := Finset.mem_singleton.mp (he b (Sym2.mem_mk_right a b))
      subst ha hb; exact ⟨fun h ↦ absurd h (T.loopless.irrefl none),
        fun ⟨m, hm, _⟩ ↦ (Nat.not_le.mpr m.isLt hm).elim⟩
  · intro k hk ih e he; let idx : Fin (Fintype.card V) := ⟨k, hk⟩
    obtain ⟨hℓS, hpS, hℓp, huniq⟩ := hleaf idx
    by_cases hmem : some (ℓ idx) ∈ e
    · obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hmem; simp only [mem_edgeSet]
      refine ⟨fun hadj ↦ ⟨idx, le_rfl, by rw [huniq w (he w (by simp)) hadj]⟩, ?_⟩
      rintro ⟨m, hle, heq⟩; rcases eq_or_lt_of_le hle with hkm | hkm
      · obtain rfl : m = idx := Fin.ext hkm.symm
        exact (Sym2.eq_iff.mp heq).elim
          (fun ⟨_, h⟩ ↦ h ▸ hℓp) (fun ⟨h, _⟩ ↦ absurd h hℓp.ne)
      · exact absurd (heq ▸ Sym2.mem_mk_left (some (ℓ idx)) w)
          (rootedPeeling_notMem_pair hstep hkm m.isLt.le ((some_mem_sOpt _ _).mpr (hleaf m).1)
            (Finset.mem_of_mem_erase (by rw [← sOpt_erase, ← hstep m]; exact (hleaf m).2.1)))
    · rw [ih e (fun u hu ↦ by
        rw [hstep idx, sOpt_erase]; exact Finset.mem_erase.mpr ⟨fun h ↦ hmem (h ▸ hu), he u hu⟩)]
      refine ⟨fun ⟨m, hle, hm⟩ ↦ ⟨m, Nat.le_of_succ_le hle, hm⟩, ?_⟩
      rintro ⟨m, hle, hm⟩; rcases eq_or_lt_of_le hle with hkm | hkm
      · obtain rfl : m = idx := Fin.ext hkm.symm; exact absurd (hm ▸ Sym2.mem_mk_left _ _) hmem
      · exact ⟨m, hkm, hm⟩

lemma rootedPeeling_edges_distinct {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph (Option V)} {S : ℕ → Finset V}
    {ℓ : Fin (Fintype.card V) → V} {p : Fin (Fintype.card V) → Option V}
    (hP : IsRootedPeeling T S ℓ p) :
    Function.Injective (fun i : Fin (Fintype.card V) ↦ s(some (ℓ i), p i)) := by
  obtain ⟨_, _, hstep, hleaf, _⟩ := hP
  have hne : ∀ a b : Fin (Fintype.card V), a.val < b.val →
      s(some (ℓ a), p a) ≠ s(some (ℓ b), p b) := fun a b h heq ↦
    rootedPeeling_notMem_pair hstep h b.isLt.le ((some_mem_sOpt _ _).mpr (hleaf b).1)
      (Finset.mem_of_mem_erase (by rw [← sOpt_erase, ← hstep b]; exact (hleaf b).2.1))
      (heq ▸ Sym2.mem_mk_left _ _)
  intro i j hij; rcases lt_trichotomy i.val j.val with hlt | heq | hlt
  · exact absurd hij (hne i j hlt)
  · exact Fin.ext heq
  · exact absurd hij.symm (hne j i hlt)

/-- Minimum-label non-virtual leaf in `S` for `T : SimpleGraph (Option V)`. -/
noncomputable def minLeafOpt {V : Type*} [LinearOrder V] (T : SimpleGraph (Option V))
    (S : Finset V) (hT : (T.induce (sOpt S : Set (Option V))).IsTree) (hne : S.Nonempty) : V := by
  classical
  exact (S.filter (IsLeafOpt T S)).min' <| by
    obtain ⟨v, hv⟩ := exists_leafOpt_of_isTree hT hne; exact ⟨v, Finset.mem_filter.mpr ⟨hv.1, hv⟩⟩

lemma minLeafOpt_spec {V : Type*} [LinearOrder V] (T : SimpleGraph (Option V)) (S : Finset V)
    (hT : (T.induce (sOpt S : Set (Option V))).IsTree) (hne : S.Nonempty) :
    IsLeafOpt T S (minLeafOpt T S hT hne) ∧
      ∀ v : V, IsLeafOpt T S v → minLeafOpt T S hT hne ≤ v := by
  classical
  dsimp only [minLeafOpt]
  exact ⟨(Finset.mem_filter.mp (Finset.min'_mem _ _)).2,
    fun v hv ↦ Finset.min'_le _ v (Finset.mem_filter.mpr ⟨hv.1, hv⟩)⟩

/-- Single encoding step given explicit leaf `ℓ`, parent `p : Option V`, and adjacency proof. -/
def pruferEncodeStep {V X Y : Type*} (D : DecoratedRootedForest V X Y) (ℓ : V) :
    ∀ (p : Option V), (optionTreeOfForest D.graph D.roots).Adj (some ℓ) p → (V × X) ⊕ Y
  | some j, hadj =>
    Sum.inl (j, D.edgeLabel ⟨s(ℓ, j), (optionTreeOfForest_adj_some _ _ _ _).mp hadj⟩)
  | none, hmem =>
    Sum.inr (D.rootLabel ⟨ℓ, (optionTreeOfForest_adj_some_none _ _ _).mp hmem⟩)

private lemma pruferEncodeStep_some {V X Y : Type*} (D : DecoratedRootedForest V X Y) (ℓ : V)
    {p : Option V} {j : V} (h : p = some j)
    (hadj : (optionTreeOfForest D.graph D.roots).Adj (some ℓ) p) :
    pruferEncodeStep D ℓ p hadj =
      Sum.inl (j, D.edgeLabel ⟨s(ℓ, j),
        (optionTreeOfForest_adj_some _ _ _ _).mp (by rw [h] at hadj; exact hadj)⟩) := by
  subst h; rfl

private lemma pruferEncodeStep_none {V X Y : Type*} (D : DecoratedRootedForest V X Y) (ℓ : V)
    {p : Option V} (h : p = none) (hadj : (optionTreeOfForest D.graph D.roots).Adj (some ℓ) p) :
    pruferEncodeStep D ℓ p hadj =
      Sum.inr (D.rootLabel ⟨ℓ,
        (optionTreeOfForest_adj_some_none _ _ _).mp (by rw [h] at hadj; exact hadj)⟩) := by
  subst h; rfl

private lemma pruferEncodeStep_congr {V X Y : Type*} (D : DecoratedRootedForest V X Y)
    {ℓ₁ ℓ₂ : V} (hℓ : ℓ₁ = ℓ₂) {p₁ p₂ : Option V} (hp : p₁ = p₂)
    (h1 : (optionTreeOfForest D.graph D.roots).Adj (some ℓ₁) p₁)
    (h2 : (optionTreeOfForest D.graph D.roots).Adj (some ℓ₂) p₂) :
    pruferEncodeStep D ℓ₁ p₁ h1 = pruferEncodeStep D ℓ₂ p₂ h2 := by subst hℓ hp; rfl

private lemma optTargetOfSeq_pruferEncodeStep {V X Y : Type*} (D : DecoratedRootedForest V X Y)
    (ℓ : V) (p : Option V) (h : (optionTreeOfForest D.graph D.roots).Adj (some ℓ) p) :
    (match pruferEncodeStep D ℓ p h with
      | Sum.inl (j, _) => some j | Sum.inr _ => none) = p := by cases p <;> rfl

private lemma isLeft_pruferEncodeStep {V X Y : Type*} (D : DecoratedRootedForest V X Y)
    (ℓ : V) (p : Option V) (h : (optionTreeOfForest D.graph D.roots).Adj (some ℓ) p)
    (hne : p ≠ none) : (pruferEncodeStep D ℓ p h).isLeft = true := by
  cases p with | none => exact absurd rfl hne | some _ => rfl

/-- Extract the `X` edge label from a left-tagged generalized Prüfer entry. -/
def decodeEdgeLabel {V X Y : Type*} : ∀ x : (V × X) ⊕ Y, x.isLeft → X
  | Sum.inl (_, a), _ => a

/-- Extract the `Y` root label from a right-tagged generalized Prüfer entry. -/
def decodeRootLabel {V X Y : Type*} : ∀ x : (V × X) ⊕ Y, x.isRight → Y
  | Sum.inr b, _ => b

private lemma decodeEdgeLabel_eq {V X Y : Type*} {x : (V × X) ⊕ Y} {j : V} {a : X}
    (h : x = Sum.inl (j, a)) (hx : x.isLeft) : decodeEdgeLabel x hx = a := by subst h; rfl

private lemma decodeRootLabel_eq {V X Y : Type*} {x : (V × X) ⊕ Y} {b : Y}
    (h : x = Sum.inr b) (hx : x.isRight) : decodeRootLabel x hx = b := by subst h; rfl

section EncodeSteps

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- Remaining vertex set after `k` steps of encoding a tree `T` on `Option V`. -/
noncomputable def encodeRemSet (T : SimpleGraph (Option V)) : ℕ → Finset V
  | 0 => Finset.univ
  | k + 1 => by
    classical
    exact let S := encodeRemSet T k
      if h : (T.induce (sOpt S : Set (Option V))).IsTree ∧ S.Nonempty then
        S.erase (minLeafOpt T S h.1 h.2)
      else ∅

lemma encodeRemSet_spec {T : SimpleGraph (Option V)} (hT : T.IsTree) :
    ∀ k ≤ Fintype.card V, (T.induce (sOpt (encodeRemSet T k) : Set (Option V))).IsTree ∧
      (encodeRemSet T k).card + k = Fintype.card V := by
  intro k hk; induction k with
  | zero =>
    refine ⟨?_, by simp [encodeRemSet]⟩
    rw [show (sOpt (encodeRemSet T 0) : Set (Option V)) = Set.univ by
      rw [encodeRemSet, sOpt_univ, Finset.coe_univ]]
    exact (induceUnivIso T).isTree_iff.mpr hT
  | succ k ih =>
    obtain ⟨hTk, hcard⟩ := ih (Nat.le_of_succ_le hk)
    have hne : (encodeRemSet T k).Nonempty := Finset.card_pos.mp (by omega)
    have hℓ := (minLeafOpt_spec T (encodeRemSet T k) hTk hne).1
    have hstep : encodeRemSet T (k + 1) =
        (encodeRemSet T k).erase (minLeafOpt T (encodeRemSet T k) hTk hne) := by
      simp only [encodeRemSet, hTk, hne, and_self, ↓reduceDIte]
    rw [hstep]; refine ⟨isTree_induce_sOpt_erase hTk hℓ, ?_⟩
    have := Finset.card_erase_add_one hℓ.1; omega

/-- The `i`-th minimum-label non-virtual leaf deleted while encoding `T`. -/
noncomputable def encodeLeaf (T : SimpleGraph (Option V)) (hT : T.IsTree)
    (i : Fin (Fintype.card V)) : V :=
  have hs := encodeRemSet_spec hT i.val i.isLt.le
  minLeafOpt T (encodeRemSet T i.val) hs.1 (Finset.card_pos.mp (by have := hs.2; omega))

lemma encodeLeaf_isLeafOpt (T : SimpleGraph (Option V)) (hT : T.IsTree)
    (i : Fin (Fintype.card V)) : IsLeafOpt T (encodeRemSet T i.val) (encodeLeaf T hT i) := by
  have hs := encodeRemSet_spec hT i.val i.isLt.le; dsimp only [encodeLeaf]
  exact (minLeafOpt_spec T (encodeRemSet T i.val) hs.1
    (Finset.card_pos.mp (by have := hs.2; omega))).1

/-- The unique remaining neighbor in `Option V` of the `i`-th deleted leaf. -/
noncomputable def encodeParentOpt (T : SimpleGraph (Option V)) (hT : T.IsTree)
    (i : Fin (Fintype.card V)) : Option V :=
  (encodeLeaf_isLeafOpt T hT i).2.choose

lemma encode_isRootedPeeling (T : SimpleGraph (Option V)) (hT : T.IsTree) :
    IsRootedPeeling T (encodeRemSet T) (encodeLeaf T hT) (encodeParentOpt T hT) := by
  have hlast : encodeRemSet T (Fintype.card V) = ∅ :=
    Finset.card_eq_zero.mp (by have := (encodeRemSet_spec hT (Fintype.card V) le_rfl).2; omega)
  have hstep : ∀ i : Fin (Fintype.card V),
      encodeRemSet T (i.val + 1) = (encodeRemSet T i.val).erase (encodeLeaf T hT i) := fun i ↦ by
    have hs := encodeRemSet_spec hT i.val i.isLt.le
    have hne : (encodeRemSet T i.val).Nonempty := Finset.card_pos.mp (by have := hs.2; omega)
    simp only [encodeRemSet, hs.1, hne, and_self, ↓reduceDIte]; rfl
  have hleaf := encodeLeaf_isLeafOpt T hT
  have hp_mem : ∀ i : Fin (Fintype.card V),
      encodeParentOpt T hT i ∈ sOpt (encodeRemSet T (i.val + 1)) := fun i ↦ by
    have hsp := (hleaf i).2.choose_spec.1
    change encodeParentOpt T hT i ∈ sOpt (encodeRemSet T (i.val + 1))
    rw [hstep i, sOpt_erase]; exact Finset.mem_erase.mpr ⟨hsp.2.ne', hsp.1⟩
  refine ⟨rfl, hlast, hstep, fun i ↦ ⟨(hleaf i).1, hp_mem i, (hleaf i).2.choose_spec.1.2,
    fun w hw h ↦ (hleaf i).2.choose_spec.2 w ⟨hw, h⟩⟩, fun i m him heq ↦ ?_⟩
  rcases eq_or_lt_of_le him with him_eq | him_lt
  · obtain rfl : i = m := Fin.ext him_eq; exact (hleaf i).2.choose_spec.1.2.ne' heq
  · have hp_m : encodeParentOpt T hT m ∈ sOpt (encodeRemSet T m.val) := by
      have hm := hp_mem m; rw [hstep m, sOpt_erase] at hm; exact Finset.mem_of_mem_erase hm
    exact rootedPeeling_notMem_pair hstep him_lt m.isLt.le ((some_mem_sOpt _ _).mpr (hleaf m).1)
      hp_m (by rw [heq]; exact Sym2.mem_mk_right _ _)

end EncodeSteps

section TargetSeq

variable {V X Y : Type*} [Fintype V] [Nonempty V]

/-- Target vertex in `Option V` extracted from the `i`-th entry of `s : GenPruferSeq V X Y`. -/
def optTargetOfSeq (s : GenPruferSeq V X Y) (i : Fin (Fintype.card V)) : Option V :=
  match s.val i with | Sum.inl (j, _) => some j | Sum.inr _ => none

lemma optTargetOfSeq_last (s : GenPruferSeq V X Y) :
    optTargetOfSeq s ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ = none := by
  have h := s.property; dsimp only [optTargetOfSeq]
  cases hlast : s.val ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ with
  | inl _ => simp [hlast] at h
  | inr _ => rfl

end TargetSeq

section EncodeDecode

variable {V X Y : Type*} [Fintype V] [LinearOrder V] [Nonempty V]

/-- Encode a decorated rooted forest `D : DecoratedRootedForest V X Y` into `GenPruferSeq V X Y`. -/
noncomputable def pruferEncode (D : DecoratedRootedForest V X Y) : GenPruferSeq V X Y :=
  ⟨fun i ↦
    pruferEncodeStep D (encodeLeaf _ (isTree_optionTreeOfForest D.isRootedForest) i)
      (encodeParentOpt _ (isTree_optionTreeOfForest D.isRootedForest) i)
      ((encode_isRootedPeeling _ (isTree_optionTreeOfForest D.isRootedForest)).2.2.2.1 i).2.2.1,
    by
      let T := optionTreeOfForest D.graph D.roots
      let hT := isTree_optionTreeOfForest D.isRootedForest
      have hP := encode_isRootedPeeling T hT
      have hlt : Fintype.card V - 1 < Fintype.card V := Nat.sub_lt Fintype.card_pos Nat.one_pos
      have hp_mem := (hP.2.2.2.1 ⟨Fintype.card V - 1, hlt⟩).2.1
      have hidx : (Fintype.card V - 1 : ℕ) + 1 = Fintype.card V := by omega
      dsimp only at hp_mem; rw [hidx, hP.2.1, sOpt_empty] at hp_mem
      have hp_eq : encodeParentOpt T hT ⟨Fintype.card V - 1, hlt⟩ = none :=
        Finset.mem_singleton.mp hp_mem
      dsimp only; rw [pruferEncodeStep_none D _ hp_eq]; rfl⟩

lemma decodeAvailOpt_nonempty (p : Fin (Fintype.card V) → Option V)
    (hp_last : p ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ = none)
    {S : Finset V} {k : ℕ} (hk : k < Fintype.card V) (hcard : S.card + k = Fintype.card V) :
    (S.filter (fun v ↦ ∀ m : Fin (Fintype.card V), k ≤ m.val → p m ≠ some v)).Nonempty := by
  let tail : Finset (Fin (Fintype.card V)) :=
    Finset.univ.filter (fun m : Fin (Fintype.card V) ↦ k ≤ m.val ∧ m.val < Fintype.card V - 1)
  have hsub : S.filter (fun v ↦ ∀ m : Fin (Fintype.card V), k ≤ m.val → p m ≠ some v) =
      S \ (tail.biUnion fun m ↦ match p m with | some v => {v} | none => ∅) := by
    ext v; simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_univ,
      true_and, tail]
    refine and_congr_right fun _ ↦
      ⟨fun hall ⟨m, ⟨hkm, _⟩, hm⟩ ↦ ?_, fun hnot m hkm heq ↦ ?_⟩
    · cases hpm : p m with
      | none => simp [hpm] at hm
      | some w => simp only [hpm, Finset.mem_singleton] at hm; exact hall m hkm (hm ▸ hpm)
    · rcases eq_or_lt_of_le (Nat.le_pred_of_lt m.isLt) with hmlast | hmlt
      · rw [show m = ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ from
          Fin.ext hmlast, hp_last] at heq; exact Option.some_ne_none _ heq.symm
      · exact hnot ⟨m, ⟨hkm, hmlt⟩, by simp [heq]⟩
  rw [hsub]
  have htail_card : tail.card ≤ Fintype.card V - 1 - k := by
    rw [← Nat.card_Ico k (Fintype.card V - 1)]
    exact Finset.card_le_card_of_injOn Fin.val
      (fun m hm ↦ Finset.mem_Ico.mpr (Finset.mem_filter.mp hm).2) (fun _ _ _ _ ↦ Fin.ext)
  have hbi_card :
      (tail.biUnion fun m ↦ match p m with | some v => {v} | none => (∅ : Finset V)).card ≤
        tail.card :=
    Finset.card_biUnion_le.trans <|
      (Finset.sum_le_sum (g := fun _ ↦ 1) fun m _ ↦ by cases p m <;> simp).trans (by simp)
  have hle := Finset.le_card_sdiff
    (tail.biUnion fun m ↦ match p m with | some v => {v} | none => ∅) S
  exact Finset.card_pos.mp (by omega)

/-- Remaining vertex set after `k` steps of decoding a target sequence `p`. -/
def decodeRemSet (p : Fin (Fintype.card V) → Option V) : ℕ → Finset V
  | 0 => Finset.univ
  | k + 1 =>
    let S := decodeRemSet p k
    let avail := S.filter (fun v ↦ ∀ m : Fin (Fintype.card V), k ≤ m.val → p m ≠ some v)
    if h : avail.Nonempty then S.erase (avail.min' h) else ∅

lemma decodeRemSet_card (p : Fin (Fintype.card V) → Option V)
    (hp_last : p ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ = none) :
    ∀ k ≤ Fintype.card V, (decodeRemSet p k).card + k = Fintype.card V := by
  intro k hk; induction k with
  | zero => simp [decodeRemSet]
  | succ k ih =>
    have hcard := ih (Nat.le_of_succ_le hk); have hne := decodeAvailOpt_nonempty p hp_last hk hcard
    have hstep : decodeRemSet p (k + 1) = (decodeRemSet p k).erase (Finset.min' _ hne) := by
      simp only [decodeRemSet, hne, ↓reduceDIte]
    have hmem : Finset.min' _ hne ∈ decodeRemSet p k :=
      (Finset.mem_filter.mp (Finset.min'_mem _ hne)).1
    rw [hstep, Finset.card_erase_of_mem hmem]; have := Finset.card_pos.mpr ⟨_, hmem⟩; omega

/-- The `i`-th vertex reconstructed as a leaf while decoding `p`. -/
def decodeLeafOpt (p : Fin (Fintype.card V) → Option V)
    (hp_last : p ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ = none)
    (i : Fin (Fintype.card V)) : V :=
  ((decodeRemSet p i.val).filter
      (fun v ↦ ∀ m : Fin (Fintype.card V), i.val ≤ m.val → p m ≠ some v)).min'
    (decodeAvailOpt_nonempty p hp_last i.isLt (decodeRemSet_card p hp_last i.val i.isLt.le))

private lemma decodeLeafOpt_spec (p : Fin (Fintype.card V) → Option V)
    (hp_last : p ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ = none)
    (i : Fin (Fintype.card V)) :
    decodeLeafOpt p hp_last i ∈ decodeRemSet p i.val ∧
      ∀ m : Fin (Fintype.card V), i.val ≤ m.val → p m ≠ some (decodeLeafOpt p hp_last i) :=
  Finset.mem_filter.mp (Finset.min'_mem _ _)

private lemma decodeCodeOpt_mem_sOpt (p : Fin (Fintype.card V) → Option V)
    (hp_last : p ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ = none) :
    ∀ k ≤ Fintype.card V, ∀ m : Fin (Fintype.card V),
      k ≤ m.val → p m ∈ sOpt (decodeRemSet p k) := by
  intro k hk; induction k with
  | zero => intro m _; rw [decodeRemSet, sOpt_univ]; exact Finset.mem_univ _
  | succ k ih =>
    intro m hkm; have hprev := ih (Nat.le_of_succ_le hk) m (Nat.le_of_succ_le hkm)
    have hne := decodeAvailOpt_nonempty p hp_last hk
      (decodeRemSet_card p hp_last k (Nat.le_of_succ_le hk))
    have hstep : decodeRemSet p (k + 1) =
        (decodeRemSet p k).erase (decodeLeafOpt p hp_last ⟨k, hk⟩) := by
      simp only [decodeRemSet, hne, ↓reduceDIte]; rfl
    rw [hstep, sOpt_erase]
    exact Finset.mem_erase.mpr ⟨(decodeLeafOpt_spec p hp_last ⟨k, hk⟩).2 m
      (Nat.le_of_succ_le hkm), hprev⟩

/-- The tree on `Option V` reconstructed from `p : Fin |V| → Option V` with `p (last) = none`. -/
def ofDecodedOpt (p : Fin (Fintype.card V) → Option V)
    (hp_last : p ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ = none) :
    SimpleGraph (Option V) :=
  SimpleGraph.fromEdgeSet
    (Set.range fun i : Fin (Fintype.card V) ↦ s(some (decodeLeafOpt p hp_last i), p i))

lemma decode_isRootedPeeling (p : Fin (Fintype.card V) → Option V)
    (hp_last : p ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ = none) :
    IsRootedPeeling (ofDecodedOpt p hp_last) (decodeRemSet p) (decodeLeafOpt p hp_last) p := by
  have hlast : decodeRemSet p (Fintype.card V) = ∅ := Finset.card_eq_zero.mp
    (by have := decodeRemSet_card p hp_last (Fintype.card V) le_rfl; omega)
  have hstep : ∀ i : Fin (Fintype.card V), decodeRemSet p (i.val + 1) =
      (decodeRemSet p i.val).erase (decodeLeafOpt p hp_last i) := fun i ↦ by
    have hne := decodeAvailOpt_nonempty p hp_last i.isLt
        (decodeRemSet_card p hp_last i.val i.isLt.le)
    simp only [decodeRemSet, hne, ↓reduceDIte]; rfl
  refine ⟨rfl, hlast, hstep, fun i ↦ ?_, fun i m him ↦ (decodeLeafOpt_spec p hp_last i).2 m him⟩
  have hℓ := decodeLeafOpt_spec p hp_last i
  have hℓ_ne : some (decodeLeafOpt p hp_last i) ≠ p i := (hℓ.2 i le_rfl).symm
  have hp_mem : p i ∈ sOpt (decodeRemSet p (i.val + 1)) := by
    rw [hstep i, sOpt_erase]
    exact Finset.mem_erase.mpr ⟨hℓ_ne.symm, decodeCodeOpt_mem_sOpt p hp_last i.val i.isLt.le i
        le_rfl⟩
  refine ⟨hℓ.1, hp_mem, ⟨⟨i, rfl⟩, hℓ_ne⟩, fun w hwS hlw ↦ ?_⟩
  rcases hlw.1 with ⟨m, hm⟩
  have hm' : s(some (decodeLeafOpt p hp_last m), p m) =
      s(some (decodeLeafOpt p hp_last i), w) := hm
  rcases lt_trichotomy m.val i.val with hlt | heq | hgt
  · exact absurd (hm' ▸ Sym2.mem_mk_left _ _)
      (rootedPeeling_notMem_pair hstep hlt i.isLt.le ((some_mem_sOpt _ _).mpr hℓ.1) hwS)
  · obtain rfl : m = i := Fin.ext heq
    exact (Sym2.eq_iff.mp hm').elim (·.2.symm) (fun h ↦ absurd h.2 hℓ_ne.symm)
  · exact absurd (hm'.symm ▸ Sym2.mem_mk_left _ _)
      (rootedPeeling_notMem_pair hstep (Nat.lt_succ_self i.val) i.isLt
        ((some_mem_sOpt _ _).mpr
          (rootedPeeling_subset hstep hgt m.isLt.le (decodeLeafOpt_spec p hp_last m).1))
        (decodeCodeOpt_mem_sOpt p hp_last (i.val + 1) i.isLt m hgt))

/-- Every target sequence `p : Fin |V| → Option V` with `p (last) = none` decodes to a tree. -/
theorem isTree_ofDecodedOpt (p : Fin (Fintype.card V) → Option V)
    (hp_last : p ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ = none) :
    (ofDecodedOpt p hp_last).IsTree := by
  have hP := decode_isRootedPeeling p hp_last
  have h0 := nat_down_ind (n := Fintype.card V) (P := fun k ↦
      ((ofDecodedOpt p hp_last).induce (sOpt (decodeRemSet p k) : Set (Option V))).IsTree)
    (by rw [hP.2.1, sOpt_empty, Finset.coe_singleton]
        have _ : Nonempty ({none} : Set (Option V)) := ⟨⟨none, Set.mem_singleton none⟩⟩
        exact IsTree.of_subsingleton)
    (fun k hk ih ↦
      let hs := hP.2.2.2.1 ⟨k, hk⟩
      have hstep := hP.2.2.1 ⟨k, hk⟩
      have hp_k : p ⟨k, hk⟩ ∈ sOpt (decodeRemSet p k) := by
        have hmem := hs.2.1; rw [hstep, sOpt_erase] at hmem; exact Finset.mem_of_mem_erase hmem
      isTree_induce_sOpt_of_erase
        ⟨hs.1, p ⟨k, hk⟩, ⟨hp_k, hs.2.2.1⟩, fun w hw ↦ hs.2.2.2 w hw.1 hw.2⟩
        (hstep ▸ ih)) 0 (Nat.zero_le _)
  rw [show (sOpt (decodeRemSet p 0) : Set (Option V)) = Set.univ by
    rw [decodeRemSet, sOpt_univ, Finset.coe_univ]] at h0
  exact (induceUnivIso (ofDecodedOpt p hp_last)).isTree_iff.mp h0

/-- Bijection between indices `Fin |V|` and edges of `ofDecodedOpt p hp_last`. -/
noncomputable def decodedEdgeEquiv (p : Fin (Fintype.card V) → Option V)
    (hp_last : p ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ = none) :
    Fin (Fintype.card V) ≃ (ofDecodedOpt p hp_last).edgeSet := by
  have hP := decode_isRootedPeeling p hp_last
  have hs0 : ∀ x : Option V, x ∈ sOpt (decodeRemSet p 0) := fun x ↦ by
    rw [decodeRemSet, sOpt_univ]; exact Finset.mem_univ x
  refine Equiv.ofBijective (fun i ↦
      ⟨s(some (decodeLeafOpt p hp_last i), p i),
        (rootedPeeling_mem_edgeSet_iff hP 0 (Nat.zero_le _) _ (fun x _ ↦ hs0 x)).mpr
          ⟨i, Nat.zero_le _, rfl⟩⟩)
    ⟨fun i j hij ↦ rootedPeeling_edges_distinct hP (congrArg Subtype.val hij), ?_⟩
  rintro ⟨e, he⟩
  obtain ⟨i, _, hi⟩ := (rootedPeeling_mem_edgeSet_iff hP 0 (Nat.zero_le _) e
    (fun x _ ↦ hs0 x)).mp he
  exact ⟨i, Subtype.ext hi.symm⟩

/-- Decode a generalized Prüfer sequence `s : GenPruferSeq V X Y` into `DecoratedRootedForest`. -/
noncomputable def pruferDecode (s : GenPruferSeq V X Y) : DecoratedRootedForest V X Y :=
  let p := optTargetOfSeq s; let hp_last := optTargetOfSeq_last s
  let base :=
    rootedForestEquivTreeOption.symm ⟨ofDecodedOpt p hp_last, isTree_ofDecodedOpt p hp_last⟩
  { graph := base.val.1, roots := base.val.2, isRootedForest := base.property
    edgeLabel := fun ⟨e, he⟩ ↦
      let i := (decodedEdgeEquiv p hp_last).symm ⟨e.map Option.some, by
        induction e using Sym2.inductionOn with | _ u v =>
          exact (rootedForestEquivTreeOption_symm_apply_adj _ u v).mp
            (base.val.1.mem_edgeSet.mp he)⟩
      decodeEdgeLabel (s.val i) <| by
        have hi : s(some (decodeLeafOpt p hp_last i), p i) = e.map Option.some :=
          congrArg Subtype.val ((decodedEdgeEquiv p hp_last).apply_symm_apply _)
        cases hs : s.val i with
        | inl _ => rfl
        | inr _ =>
          rw [show p i = none by simp [p, optTargetOfSeq, hs]] at hi
          obtain ⟨a, _, ha⟩ := Sym2.mem_map.mp (hi ▸ Sym2.mem_mk_right _ _)
          exact absurd ha (Option.some_ne_none a)
    rootLabel := fun ⟨r, hr⟩ ↦
      let i := (decodedEdgeEquiv p hp_last).symm
        ⟨s(none, some r), (rootedForestEquivTreeOption_symm_apply_mem_roots _ r).mp hr⟩
      decodeRootLabel (s.val i) <| by
        have hi : s(some (decodeLeafOpt p hp_last i), p i) = s(none, some r) :=
          congrArg Subtype.val ((decodedEdgeEquiv p hp_last).apply_symm_apply _)
        cases hs : s.val i with
        | inr _ => rfl
        | inl pjx =>
          rw [show p i = some pjx.1 by simp [p, optTargetOfSeq, hs]] at hi
          have hm : (none : Option V) ∈ s(some (decodeLeafOpt p hp_last i), some pjx.1) := by
            rw [hi]; exact Sym2.mem_mk_left _ _
          rcases Sym2.mem_iff.mp hm with h1 | h1 <;> exact absurd h1.symm (Option.some_ne_none _) }

private lemma rem_and_leaf_eq_of_rootedPeeling {T : SimpleGraph (Option V)} (hT : T.IsTree)
    (p : Fin (Fintype.card V) → Option V)
    (hp_last : p ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ = none)
    (hP : IsRootedPeeling T (encodeRemSet T) (encodeLeaf T hT) p ∨
      IsRootedPeeling T (decodeRemSet p) (decodeLeafOpt p hp_last) p) :
    (∀ k ≤ Fintype.card V, decodeRemSet p k = encodeRemSet T k) ∧
      ∀ i : Fin (Fintype.card V), decodeLeafOpt p hp_last i = encodeLeaf T hT i := by
  have hstep : ∀ i : Fin (Fintype.card V), decodeRemSet p i.val = encodeRemSet T i.val →
      decodeLeafOpt p hp_last i = encodeLeaf T hT i := fun i hprev ↦ by
    classical
    have hfilt : (decodeRemSet p i.val).filter
          (fun v ↦ ∀ m : Fin (Fintype.card V), i.val ≤ m.val → p m ≠ some v) =
        (encodeRemSet T i.val).filter (IsLeafOpt T (encodeRemSet T i.val)) :=
      Finset.ext fun v ↦ by
        rcases hP with h | h <;> [rw [hprev]; rw [← hprev]] <;>
          simp only [Finset.mem_filter, and_congr_right_iff] <;>
          exact fun hv ↦ (rootedPeeling_isLeafOpt_iff h i.isLt.le hv).symm
    have hmin : ∀ {s t : Finset V} (hst : s = t) (hs : s.Nonempty) (ht : t.Nonempty),
        s.min' hs = t.min' ht := fun hst _ _ ↦ by subst hst; rfl
    dsimp only [decodeLeafOpt, encodeLeaf, minLeafOpt]; exact hmin hfilt _ _
  have hrem : ∀ k ≤ Fintype.card V, decodeRemSet p k = encodeRemSet T k := fun k hk ↦ by
    induction k with
    | zero => rfl
    | succ k ih =>
      have hp := ih (Nat.le_of_succ_le hk)
      have hne_d := decodeAvailOpt_nonempty p hp_last hk
        (decodeRemSet_card p hp_last k (Nat.le_of_succ_le hk))
      have hs_e := encodeRemSet_spec hT k (Nat.le_of_succ_le hk)
      have hne_e : (encodeRemSet T k).Nonempty := Finset.card_pos.mp (by have := hs_e.2; omega)
      have h1 : decodeRemSet p (k + 1) =
          (decodeRemSet p k).erase (decodeLeafOpt p hp_last ⟨k, hk⟩) := by
        simp only [decodeRemSet, hne_d, ↓reduceDIte]; rfl
      have h2 : encodeRemSet T (k + 1) =
          (encodeRemSet T k).erase (encodeLeaf T hT ⟨k, hk⟩) := by
        simp only [encodeRemSet, hs_e.1, hne_e, and_self, ↓reduceDIte]; rfl
      rw [h1, h2, hp, hstep ⟨k, hk⟩ hp]
  exact ⟨hrem, fun i ↦ hstep i (hrem i.val i.isLt.le)⟩

/-- Decoding `pruferEncode D` recovers `D`. -/
@[simp, grind =]
theorem pruferDecode_pruferEncode (D : DecoratedRootedForest V X Y) :
    pruferDecode (pruferEncode D) = D := by
  let T := optionTreeOfForest D.graph D.roots
  let hT := isTree_optionTreeOfForest D.isRootedForest; let s := pruferEncode D
  have hp_eq : optTargetOfSeq s = encodeParentOpt T hT :=
    funext fun i ↦ optTargetOfSeq_pruferEncodeStep D _ _ _
  have hP := encode_isRootedPeeling T hT
  obtain ⟨_, hleaf_eq⟩ := rem_and_leaf_eq_of_rootedPeeling hT (optTargetOfSeq s)
    (optTargetOfSeq_last s) (Or.inl (hp_eq ▸ hP))
  have hT_eq : ofDecodedOpt (optTargetOfSeq s) (optTargetOfSeq_last s) = T := by
    apply edgeSet_inj.mp; ext e; rw [ofDecodedOpt, edgeSet_fromEdgeSet, Set.mem_sdiff]
    have hT_mem := rootedPeeling_mem_edgeSet_iff hP 0 (Nat.zero_le _) e
      (fun _ _ ↦ by rw [encodeRemSet, sOpt_univ]; exact Finset.mem_univ _)
    constructor
    · rintro ⟨⟨m, hm⟩, _⟩; dsimp only at hm
      exact hT_mem.mpr ⟨m, Nat.zero_le _, by rw [← hleaf_eq, ← hp_eq, ← hm]⟩
    · intro he; obtain ⟨m, _, hm⟩ := hT_mem.mp he
      exact ⟨⟨m, by dsimp only; rw [hleaf_eq, hp_eq, ← hm]⟩, T.not_isDiag_of_mem_edgeSet he⟩
  have hbase : (rootedForestEquivTreeOption.symm
      ⟨ofDecodedOpt (optTargetOfSeq s) (optTargetOfSeq_last s),
        isTree_ofDecodedOpt (optTargetOfSeq s) (optTargetOfSeq_last s)⟩).val =
      (D.graph, D.roots) := by
    rw [show (⟨ofDecodedOpt (optTargetOfSeq s) (optTargetOfSeq_last s),
        isTree_ofDecodedOpt (optTargetOfSeq s) (optTargetOfSeq_last s)⟩ :
        {T : SimpleGraph (Option V) // T.IsTree}) = ⟨T, hT⟩ from Subtype.ext hT_eq]
    exact congrArg Subtype.val
      (rootedForestEquivTreeOption.left_inv ⟨(D.graph, D.roots), D.isRootedForest⟩)
  have hgraph : (pruferDecode s).graph = D.graph := congrArg Prod.fst hbase
  have hroots : (pruferDecode s).roots = D.roots := congrArg Prod.snd hbase
  apply DecoratedRootedForest.ext hgraph hroots
  · refine Function.hfunext (by rw [hgraph]) fun ⟨e, he⟩ ⟨e', he'⟩ hab ↦ ?_
    obtain rfl : e = e' := heq_edge_val hgraph hab; refine heq_of_eq ?_
    induction e using Sym2.inductionOn with | _ u v =>
    dsimp only [pruferDecode]
    set i := (decodedEdgeEquiv (optTargetOfSeq s) (optTargetOfSeq_last s)).symm
      ⟨s(some u, some v),
        (rootedForestEquivTreeOption_symm_apply_adj _ u v).mp
          ((pruferDecode s).graph.mem_edgeSet.mp he)⟩
    have hi : s(some (encodeLeaf T hT i), encodeParentOpt T hT i) = s(some u, some v) := by
      rw [← hleaf_eq, ← hp_eq]
      exact congrArg Subtype.val ((decodedEdgeEquiv _ _).apply_symm_apply _)
    rcases hp : encodeParentOpt T hT i with _ | j
    · rw [hp] at hi
      have hm : (none : Option V) ∈ s(some u, some v) := by
        rw [← hi]; exact Sym2.mem_mk_right _ _
      rcases Sym2.mem_iff.mp hm with h1 | h1 <;> exact absurd h1.symm (Option.some_ne_none _)
    · have hs_i : s.val i = Sum.inl (j, D.edgeLabel ⟨s(encodeLeaf T hT i, j),
          (optionTreeOfForest_adj_some _ _ _ _).mp
            (by have h := (hP.2.2.2.1 i).2.2.1; rwa [hp] at h)⟩) :=
        pruferEncodeStep_some D _ hp _
      have he_eq : s(encodeLeaf T hT i, j) = s(u, v) := by
        rw [hp] at hi
        rcases Sym2.eq_iff.mp hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [Option.some.inj h1, Option.some.inj h2]
        · rw [Option.some.inj h1, Option.some.inj h2, Sym2.eq_swap]
      exact (decodeEdgeLabel_eq hs_i _).trans (congrArg D.edgeLabel (Subtype.ext he_eq))
  · refine Function.hfunext (by rw [hroots]) fun ⟨r, hr⟩ ⟨r', hr'⟩ hab ↦ ?_
    obtain rfl : r = r' := heq_mem_val hroots hab; refine heq_of_eq ?_
    dsimp only [pruferDecode]
    set i := (decodedEdgeEquiv (optTargetOfSeq s) (optTargetOfSeq_last s)).symm
      ⟨s(none, some r), (rootedForestEquivTreeOption_symm_apply_mem_roots _ r).mp hr⟩
    have hi : s(some (encodeLeaf T hT i), encodeParentOpt T hT i) = s(none, some r) := by
      rw [← hleaf_eq, ← hp_eq]
      exact congrArg Subtype.val ((decodedEdgeEquiv _ _).apply_symm_apply _)
    rcases hp : encodeParentOpt T hT i with _ | j
    · have hs_i : s.val i = Sum.inr (D.rootLabel ⟨encodeLeaf T hT i,
          (optionTreeOfForest_adj_some_none _ _ _).mp
            (by have h := (hP.2.2.2.1 i).2.2.1; rwa [hp] at h)⟩) :=
        pruferEncodeStep_none D _ hp _
      have hr_eq : encodeLeaf T hT i = r := by
        rw [hp] at hi
        rcases Sym2.eq_iff.mp hi with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact absurd h1 (Option.some_ne_none _)
        · exact Option.some.inj h1
      exact (decodeRootLabel_eq hs_i _).trans (congrArg D.rootLabel (Subtype.ext hr_eq))
    · rw [hp] at hi
      have hm : (none : Option V) ∈ s(some (encodeLeaf T hT i), some j) := by
        rw [hi]; exact Sym2.mem_mk_left _ _
      rcases Sym2.mem_iff.mp hm with h1 | h1 <;> exact absurd h1.symm (Option.some_ne_none _)

/-- Encoding `pruferDecode s` recovers `s`. -/
@[simp, grind =]
theorem pruferEncode_pruferDecode (s : GenPruferSeq V X Y) :
    pruferEncode (pruferDecode s) = s := by
  let p := optTargetOfSeq s; let hp_last := optTargetOfSeq_last s
  let T := ofDecodedOpt p hp_last; let hT := isTree_ofDecodedOpt p hp_last
  have hT_eq : optionTreeOfForest (pruferDecode s).graph (pruferDecode s).roots = T :=
    congrArg Subtype.val (rootedForestEquivTreeOption.right_inv ⟨T, hT⟩)
  obtain ⟨hrem, hleaf_eq⟩ := rem_and_leaf_eq_of_rootedPeeling hT p hp_last
    (Or.inr (decode_isRootedPeeling p hp_last))
  have hP_dec := decode_isRootedPeeling p hp_last
  have hP_enc := encode_isRootedPeeling T hT
  have hp_enc_eq : encodeParentOpt T hT = p := funext fun i ↦ by
    have hp_d : p i ∈ sOpt (decodeRemSet p i.val) := Finset.mem_of_mem_erase
      (by rw [← sOpt_erase, ← hP_dec.2.2.1 i]; exact (hP_dec.2.2.2.1 i).2.1)
    exact ((hP_enc.2.2.2.1 i).2.2.2 (p i) (hrem i.val i.isLt.le ▸ hp_d)
      ((hleaf_eq i) ▸ (hP_dec.2.2.2.1 i).2.2.1)).symm
  apply Subtype.ext; funext i
  have hleaf_cast : encodeLeaf (optionTreeOfForest (pruferDecode s).graph (pruferDecode s).roots)
      (isTree_optionTreeOfForest (pruferDecode s).isRootedForest) i =
      decodeLeafOpt p hp_last i := by
    have : ∀ {T₁ T₂ : SimpleGraph (Option V)} (h : T₁ = T₂) (h1 : T₁.IsTree)
        (h2 : T₂.IsTree), encodeLeaf T₁ h1 i = encodeLeaf T₂ h2 i := by rintro T₁ _ rfl _ _; rfl
    exact (this hT_eq _ hT).trans (hleaf_eq i).symm
  have hp_cast : encodeParentOpt
      (optionTreeOfForest (pruferDecode s).graph (pruferDecode s).roots)
      (isTree_optionTreeOfForest (pruferDecode s).isRootedForest) i = p i := by
    have : ∀ {T₁ T₂ : SimpleGraph (Option V)} (h : T₁ = T₂) (h1 : T₁.IsTree)
        (h2 : T₂.IsTree), encodeParentOpt T₁ h1 i = encodeParentOpt T₂ h2 i := by
      rintro T₁ _ rfl _ _; rfl
    exact (this hT_eq _ hT).trans (congrFun hp_enc_eq i)
  have hadj_dec : (optionTreeOfForest (pruferDecode s).graph (pruferDecode s).roots).Adj
      (some (decodeLeafOpt p hp_last i)) (p i) := by
    rw [hT_eq]; exact (hP_dec.2.2.2.1 i).2.2.1
  dsimp only [pruferEncode]
  refine (pruferEncodeStep_congr _ hleaf_cast hp_cast _ hadj_dec).trans ?_
  cases hs_i : s.val i with
  | inl pjx =>
    rcases pjx with ⟨j, x⟩
    have hpi : p i = some j := by dsimp [p, optTargetOfSeq]; rw [hs_i]
    rw [pruferEncodeStep_some _ _ hpi hadj_dec]; dsimp only [pruferDecode]
    have hmem_e : s(decodeLeafOpt p hp_last i, j).map Option.some ∈ T.edgeSet := by
      change s(some (decodeLeafOpt p hp_last i), some j) ∈ T.edgeSet
      rw [← hpi, ← hT_eq]; exact hadj_dec
    have hidx : (decodedEdgeEquiv p hp_last).symm
        ⟨s(decodeLeafOpt p hp_last i, j).map Option.some, hmem_e⟩ = i :=
      (decodedEdgeEquiv p hp_last).symm_apply_eq.mpr <| Subtype.ext <|
        congrArg (s(some (decodeLeafOpt p hp_last i), ·)) hpi.symm
    congr 1; exact Prod.ext rfl (decodeEdgeLabel_eq ((congrArg s.val hidx).trans hs_i) _)
  | inr y =>
    have hpi : p i = none := by dsimp [p, optTargetOfSeq]; rw [hs_i]
    rw [pruferEncodeStep_none _ _ hpi hadj_dec]; dsimp only [pruferDecode]
    have hmem_r : s(none, some (decodeLeafOpt p hp_last i)) ∈ T.edgeSet := by
      rw [Sym2.eq_swap, ← hpi, ← hT_eq]; exact hadj_dec
    have hidx : (decodedEdgeEquiv p hp_last).symm
        ⟨s(none, some (decodeLeafOpt p hp_last i)), hmem_r⟩ = i :=
      (decodedEdgeEquiv p hp_last).symm_apply_eq.mpr <| Subtype.ext <|
        Sym2.eq_swap.trans (congrArg (s(some (decodeLeafOpt p hp_last i), ·)) hpi.symm)
    congr 1; exact decodeRootLabel_eq ((congrArg s.val hidx).trans hs_i) _

/-- **Generalized Prüfer bijection**: explicit equivalence between edge/root-decorated rooted
forests on `V` and generalized Prüfer sequences in `GenPruferSeq V X Y`. -/
noncomputable def decoratedRootedForestEquivGenPruferSeq :
    DecoratedRootedForest V X Y ≃ GenPruferSeq V X Y where
  toFun := pruferEncode
  invFun := pruferDecode
  left_inv := pruferDecode_pruferEncode
  right_inv := pruferEncode_pruferDecode

@[simp, grind =] theorem decoratedRootedForestEquivGenPruferSeq_apply
    (D : DecoratedRootedForest V X Y) :
    decoratedRootedForestEquivGenPruferSeq D = pruferEncode D := rfl

@[simp, grind =] theorem decoratedRootedForestEquivGenPruferSeq_symm_apply
    (s : GenPruferSeq V X Y) :
    decoratedRootedForestEquivGenPruferSeq.symm s = pruferDecode s := rfl

end EncodeDecode

end GeneralizedPrufer

/-! ### 2. Forest Enumeration Corollary and Classical Prüfer Bijection -/

section Corollaries

/-- Splitting `GenPruferSeq V X Y` into its `(|V| - 1)`-prefix and final entry in `Y`. -/
def genPruferSeqEquivProd (V X Y : Type*) [Fintype V] [Nonempty V] :
    GenPruferSeq V X Y ≃ (Fin (Fintype.card V - 1) → (V × X) ⊕ Y) × Y where
  toFun s :=
    (fun i ↦ s.val ⟨i.val, lt_of_lt_of_le i.isLt (Nat.sub_le _ 1)⟩,
     match h : s.val ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ with
     | Sum.inr y => y | Sum.inl _ => False.elim <| by have h2 := s.property; simp [h] at h2)
  invFun p :=
    ⟨fun i ↦ if hi : i.val < Fintype.card V - 1 then p.1 ⟨i.val, hi⟩ else Sum.inr p.2, by simp⟩
  left_inv s := Subtype.ext <| funext fun i ↦ by
    dsimp only; split_ifs with hi
    · rfl
    · have hpos : 0 < Fintype.card V := Fintype.card_pos
      rw [show i = ⟨Fintype.card V - 1, Nat.sub_lt hpos Nat.one_pos⟩ from
        Fin.ext (by dsimp; omega)]
      split
      · next y hy => exact hy.symm
      · next h => exact False.elim (by have h2 := s.property; simp [h] at h2)
  right_inv p := Prod.ext (funext fun i ↦ by simp [i.isLt]) (by
    dsimp only; have hlt : ¬ (Fintype.card V - 1 < Fintype.card V - 1) := lt_irrefl _
    split
    · next y hy => simp only [hlt, ↓reduceDIte] at hy; exact Sum.inr.inj hy.symm
    · next h => simp only [hlt, ↓reduceDIte] at h; cases h)

/-- Finite type instance for generalized Prüfer sequences on finite vertex and label types. -/
noncomputable instance instFintypeGenPruferSeq (V X Y : Type*)
    [Fintype V] [Nonempty V] [Fintype X] [Fintype Y] : Fintype (GenPruferSeq V X Y) :=
  Fintype.ofEquiv _ (genPruferSeqEquivProd V X Y).symm

/-- Cardinality of `GenPruferSeq V X Y` for finite `V` (`Nonempty V`), `X`, and `Y`. -/
theorem card_genPruferSeq (V X Y : Type*) [Fintype V] [Nonempty V] [Fintype X] [Fintype Y] :
    Fintype.card (GenPruferSeq V X Y) =
      (Fintype.card V * Fintype.card X + Fintype.card Y) ^ (Fintype.card V - 1) *
        Fintype.card Y := by
  rw [Fintype.card_congr (genPruferSeqEquivProd V X Y), Fintype.card_prod, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_sum, Fintype.card_prod]

/-- **Forest Enumeration Corollary**: on any nonempty finite vertex set `V` of size `m`, the
number of rooted forests with `X`-labeled edges and `Y`-labeled roots equals
`(m * |X| + |Y|) ^ (m - 1) * |Y|`. -/
theorem card_decoratedRootedForest (V X Y : Type*)
    [Fintype V] [Nonempty V] [Fintype X] [Fintype Y] :
    Fintype.card (DecoratedRootedForest V X Y) =
      (Fintype.card V * Fintype.card X + Fintype.card Y) ^ (Fintype.card V - 1) *
        Fintype.card Y := by
  let _ : LinearOrder V := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  rw [Fintype.card_congr decoratedRootedForestEquivGenPruferSeq, card_genPruferSeq]

/-- Encoding a tree on `V` rooted at its maximum vertex produces `V`-targets on the first `|V|-2`
steps and lands on the root at step `|V|-2`. -/
lemma encode_tree_max_root (V : Type*) [Fintype V] [LinearOrder V]
    (hV : 2 ≤ Fintype.card V) (T : SimpleGraph V) (hT : T.IsTree) :
    let _ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    let r := Finset.univ.max' Finset.univ_nonempty
    let D : DecoratedRootedForest V Unit Unit :=
      ⟨T, {r}, hT.isRootedForest_singleton r, fun _ ↦ (), fun _ ↦ ()⟩
    let s := pruferEncode D
    (∀ i : Fin (Fintype.card V - 2), (s.val ⟨i.val, by omega⟩).isLeft) ∧
      s.val ⟨Fintype.card V - 2, by omega⟩ = Sum.inl (r, ()) := by
  classical
  have _ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let r : V := Finset.univ.max' Finset.univ_nonempty
  let D : DecoratedRootedForest V Unit Unit :=
    ⟨T, {r}, hT.isRootedForest_singleton r, fun _ ↦ (), fun _ ↦ ()⟩
  let Topt := optionTreeOfForest D.graph D.roots
  have hTopt : Topt.IsTree := isTree_optionTreeOfForest D.isRootedForest
  have hP := encode_isRootedPeeling Topt hTopt
  have hnot_r : ∀ k ≤ Fintype.card V - 1,
      r ∈ encodeRemSet Topt k ∧ (T.induce (encodeRemSet Topt k : Set V)).IsTree := by
    intro k hk; induction k with
    | zero =>
      refine ⟨Finset.mem_univ r, ?_⟩
      rw [encodeRemSet, Finset.coe_univ]; exact (induceUnivIso T).isTree_iff.mpr hT
    | succ k ih =>
      obtain ⟨hr_prev, hT_prev⟩ := ih (Nat.le_of_succ_le hk)
      let idx : Fin (Fintype.card V) := ⟨k, by omega⟩
      have hcard_k := (encodeRemSet_spec hTopt k idx.isLt.le).2
      obtain ⟨a, ha, b, hb, hab⟩ :=
        Finset.one_lt_card.mp (by omega : 1 < (encodeRemSet Topt k).card)
      have _ : Nontrivial (encodeRemSet Topt k : Set V) :=
        ⟨⟨⟨a, ha⟩, ⟨b, hb⟩, fun h ↦ hab (congrArg Subtype.val h)⟩⟩
      obtain ⟨u, v, huv, hu_deg, hv_deg⟩ := hT_prev.exists_ne_and_degree_eq_one
      obtain ⟨z, hzr, hzdeg⟩ : ∃ z : encodeRemSet Topt k, z.val ≠ r ∧
          (T.induce (encodeRemSet Topt k : Set V)).degree z = 1 :=
        by_cases
          (fun (h : u.val = r) ↦ ⟨v, fun hvr ↦ huv (Subtype.ext (h.trans hvr.symm)), hv_deg⟩)
          (fun h ↦ ⟨u, h, hu_deg⟩)
      obtain ⟨y, hy_adj, hy_uniq⟩ := (degree_eq_one_iff_existsUnique_adj).mp hzdeg
      have hw_leaf : IsLeafOpt Topt (encodeRemSet Topt k) z.val := by
        refine ⟨z.property, some y.val, ⟨(some_mem_sOpt _ _).mpr y.property, hy_adj⟩, ?_⟩
        rintro (_ | w) ⟨hwS, hzw⟩
        · exact absurd (by simpa [Topt, D] using hzw) hzr
        · exact congrArg (some ∘ Subtype.val) (hy_uniq ⟨w, (some_mem_sOpt _ _).mp hwS⟩ hzw)
      have hℓ_ne_r : encodeLeaf Topt hTopt idx ≠ r := fun h ↦ by
        have hs := encodeRemSet_spec hTopt k idx.isLt.le
        have hle : encodeLeaf Topt hTopt idx ≤ z.val :=
          (minLeafOpt_spec Topt (encodeRemSet Topt k) hs.1
            (Finset.card_pos.mp (by have := hs.2; omega))).2 z.val hw_leaf
        rw [h] at hle; exact hzr (le_antisymm (Finset.le_max' _ z.val (Finset.mem_univ z.val)) hle)
      have hr_er : r ∈ encodeRemSet Topt (k + 1) := by
        rw [hP.2.2.1 idx]; exact Finset.mem_erase.mpr ⟨hℓ_ne_r.symm, hr_prev⟩
      refine ⟨hr_er, ?_⟩
      have hdeg1 : (Topt.induce (sOpt (encodeRemSet Topt (k + 1)) : Set (Option V))).degree
          ⟨none, none_mem_sOpt _⟩ = 1 := by
        rw [← card_neighborSet_eq_degree]
        exact Fintype.card_eq_one_iff.mpr
          ⟨⟨⟨some r, (some_mem_sOpt _ _).mpr hr_er⟩, by simp [Topt, D]⟩,
           fun ⟨⟨v, hv⟩, hadj⟩ ↦ by cases v with
             | none =>
               rw [mem_neighborSet, induce_adj] at hadj
               exact absurd hadj (optionTreeOfForest_adj_none D.graph D.roots)
             | some v' =>
               rw [mem_neighborSet, induce_adj] at hadj
               have hv' : v' = r := (optionTreeOfForest_adj_none_some D.graph D.roots v').mp hadj
               exact Subtype.ext (Subtype.ext (congrArg some hv'))⟩
      let iso : T.induce (encodeRemSet Topt (k + 1) : Set V) ≃g
          (Topt.induce (sOpt (encodeRemSet Topt (k + 1)) : Set (Option V))).induce
            ({⟨none, none_mem_sOpt _⟩}ᶜ : _) :=
        { toFun := fun ⟨x, hx⟩ ↦ ⟨⟨some x, (some_mem_sOpt _ _).mpr hx⟩,
            fun h ↦ Option.some_ne_none x (congrArg Subtype.val h)⟩
          invFun := fun ⟨⟨x, hx⟩, hne⟩ ↦ by
            cases hx_eq : x with
            | none => exact False.elim (hne (Subtype.ext hx_eq))
            | some v => exact ⟨v, (some_mem_sOpt _ _).mp (hx_eq ▸ hx)⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun ⟨⟨x, _⟩, hne⟩ ↦ by
            cases x with | none => exact False.elim (hne rfl) | some _ => rfl
          map_rel_iff' := Iff.rfl }
      have hT_k1 := (encodeRemSet_spec hTopt (k + 1) (by omega)).1
      exact iso.isTree_iff.mpr ⟨hT_k1.connected.induce_compl_singleton_of_degree_eq_one hdeg1,
        hT_k1.isAcyclic.induce _⟩
  have hℓ_ne_r : ∀ i : Fin (Fintype.card V), i.val < Fintype.card V - 1 →
      encodeLeaf Topt hTopt i ≠ r := fun i hi heq ↦
    (Finset.notMem_erase r _) (heq ▸ (hP.2.2.1 i ▸ (hnot_r (i.val + 1) (by omega)).1))
  refine ⟨fun i ↦ ?_, ?_⟩
  · have hi : i.val < Fintype.card V - 1 :=
      Nat.lt_of_lt_of_le i.isLt (Nat.sub_le_sub_left (by omega) _)
    have hmem := (hP.2.2.2.1 ⟨i.val, by omega⟩).2.2.1; dsimp only [pruferEncode]
    exact isLeft_pruferEncodeStep D _ _ hmem fun hp ↦
      hℓ_ne_r ⟨i.val, by omega⟩ hi
        ((optionTreeOfForest_adj_some_none D.graph D.roots _).mp (by rwa [hp] at hmem))
  · let idx : Fin (Fintype.card V) := ⟨Fintype.card V - 2, by omega⟩
    have hidx1 : idx.val + 1 ≤ Fintype.card V - 1 := by dsimp [idx]; omega
    have hr_in := (hnot_r (idx.val + 1) hidx1).1
    have hcard_one : (encodeRemSet Topt (idx.val + 1)).card = 1 := by
      have := (encodeRemSet_spec hTopt (idx.val + 1) (by dsimp [idx]; omega)).2
      dsimp [idx] at this ⊢; omega
    have hrem_eq : encodeRemSet Topt (idx.val + 1) = {r} :=
      Finset.eq_singleton_iff_unique_mem.mpr ⟨hr_in, fun y hy ↦ by
        obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hcard_one
        rw [hz, Finset.mem_singleton] at hr_in hy; exact hy.trans hr_in.symm⟩
    have hp_mem := (hP.2.2.2.1 idx).2.1; rw [hrem_eq] at hp_mem
    have hp_some : encodeParentOpt Topt hTopt idx = some r := by
      rcases (mem_sOpt_iff _ _).mp hp_mem with h0 | ⟨u, hu, heq⟩
      · have hadj : Topt.Adj (some (encodeLeaf Topt hTopt idx)) none := by
          rw [← h0]; exact (hP.2.2.2.1 idx).2.2.1
        exact absurd ((optionTreeOfForest_adj_some_none D.graph D.roots _).mp hadj)
          (hℓ_ne_r idx (by dsimp [idx]; omega))
      · rw [Finset.mem_singleton] at hu; exact heq.trans (congrArg some hu)
    dsimp only [pruferEncode]; rw [pruferEncodeStep_some D _ hp_some]

/-- Decoding a generalized Prüfer sequence whose first `|V|-1` entries are left-tags with entry
`|V|-2` equal to `r` yields a singleton root set `{r}`. -/
lemma decoded_roots_singleton {V : Type*} [Fintype V] [LinearOrder V] [Nonempty V]
    (hV : 2 ≤ Fintype.card V) (r : V) (s : GenPruferSeq V Unit Unit)
    (hs_left : ∀ i : Fin (Fintype.card V), i.val < Fintype.card V - 1 → (s.val i).isLeft)
    (hs_pen : s.val ⟨Fintype.card V - 2, by omega⟩ = Sum.inl (r, ())) :
    (pruferDecode s).roots = {r} := by
  have hP := decode_isRootedPeeling (optTargetOfSeq s) (optTargetOfSeq_last s)
  have hr_leaf : decodeLeafOpt (optTargetOfSeq s) (optTargetOfSeq_last s)
      ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ = r := by
    have hrem_mem : ∀ k ≤ Fintype.card V - 1, r ∈ decodeRemSet (optTargetOfSeq s) k :=
      fun k hk ↦ by
        induction k with
        | zero => exact Finset.mem_univ r
        | succ k ih =>
          have hspec := (decodeLeafOpt_spec (optTargetOfSeq s) (optTargetOfSeq_last s)
            ⟨k, by omega⟩).2 ⟨Fintype.card V - 2, by omega⟩ (by dsimp; omega)
          have hne_r :
              decodeLeafOpt (optTargetOfSeq s) (optTargetOfSeq_last s) ⟨k, by omega⟩ ≠ r :=
            fun h ↦ hspec (by simp [optTargetOfSeq, hs_pen, h])
          rw [hP.2.2.1 ⟨k, by omega⟩]
          exact Finset.mem_erase.mpr ⟨hne_r.symm, ih (Nat.le_of_succ_le hk)⟩
    have hmem_last := (decodeLeafOpt_spec (optTargetOfSeq s) (optTargetOfSeq_last s)
      ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩).1
    have hr_last := hrem_mem (Fintype.card V - 1) le_rfl
    have hcard_one : (decodeRemSet (optTargetOfSeq s) (Fintype.card V - 1)).card = 1 := by
      have := decodeRemSet_card (optTargetOfSeq s) (optTargetOfSeq_last s)
        (Fintype.card V - 1) (Nat.sub_le _ 1); omega
    obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hcard_one
    rw [hz, Finset.mem_singleton] at hmem_last hr_last; exact hmem_last.trans hr_last.symm
  ext v; change v ∈ (rootedForestEquivTreeOption.symm _).val.2 ↔ v = r
  rw [rootedForestEquivTreeOption_symm_apply_mem_roots]
  change (ofDecodedOpt (optTargetOfSeq s) (optTargetOfSeq_last s)).Adj none (some v) ↔ v = r
  have hs0 : ∀ x : Option V, x ∈ sOpt (decodeRemSet (optTargetOfSeq s) 0) := fun x ↦ by
    rw [decodeRemSet, sOpt_univ]; exact Finset.mem_univ x
  rw [← mem_edgeSet, rootedPeeling_mem_edgeSet_iff hP 0 (Nat.zero_le _) _ (fun x _ ↦ hs0 x)]
  refine ⟨?_, fun h ↦ h ▸ ⟨⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩,
      Nat.zero_le _, by rw [optTargetOfSeq_last, hr_leaf, Sym2.eq_swap]⟩⟩
  rintro ⟨m, _, hm⟩
  have hm_none : optTargetOfSeq s m = none := by
    by_contra hne
    cases hm_s : s.val m with
    | inl pjx =>
      rw [show optTargetOfSeq s m = some pjx.1 by simp [optTargetOfSeq, hm_s]] at hm
      have hmem : (none : Option V) ∈ s(some (decodeLeafOpt (optTargetOfSeq s)
          (optTargetOfSeq_last s) m), some pjx.1) := by rw [← hm]; exact Sym2.mem_mk_left _ _
      rcases Sym2.mem_iff.mp hmem with h1 | h1 <;> exact absurd h1.symm (Option.some_ne_none _)
    | inr _ => exact hne (by simp [optTargetOfSeq, hm_s])
  have hm_last : m = ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
    by_contra hm_ne
    have hleft :=
      hs_left m (lt_of_le_of_ne (Nat.le_pred_of_lt m.isLt) (fun h ↦ hm_ne (Fin.ext h)))
    cases hm_s : s.val m with
    | inl _ => simp [optTargetOfSeq, hm_s] at hm_none
    | inr _ => simp [hm_s] at hleft
  subst hm_last; rw [optTargetOfSeq_last, hr_leaf] at hm
  rcases Sym2.eq_iff.mp hm with ⟨h1, _⟩ | ⟨_, h2⟩
  · exact absurd h1.symm (Option.some_ne_none _)
  · exact Option.some.inj h2

/-- **Classical Prüfer bijection**: for any finite linearly ordered vertex type `V` with
`2 ≤ Fintype.card V`, labeled trees on `V` are in bijection with sequences
`Fin (|V| - 2) → V`. -/
noncomputable def treeEquivPruferCode (V : Type*) [Fintype V] [LinearOrder V]
    (hV : 2 ≤ Fintype.card V) :
    {T : SimpleGraph V // T.IsTree} ≃ (Fin (Fintype.card V - 2) → V) := by
  classical
  have _ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let r : V := Finset.univ.max' Finset.univ_nonempty
  let mkSeq : (Fin (Fintype.card V - 2) → V) → GenPruferSeq V Unit Unit := fun f ↦
    ⟨fun i ↦
      if hi : i.val < Fintype.card V - 2 then Sum.inl (f ⟨i.val, hi⟩, ())
      else if i.val = Fintype.card V - 2 then Sum.inl (r, ())
      else Sum.inr (),
     by have h1 : ¬ (Fintype.card V - 1 < Fintype.card V - 2) := by omega
        have h2 : ¬ (Fintype.card V - 1 = Fintype.card V - 2) := by omega
        simp [h1, h2]⟩
  have hroots_mkSeq : ∀ f, (pruferDecode (mkSeq f)).roots = {r} := fun f ↦
    decoded_roots_singleton hV r (mkSeq f)
      (fun i hi ↦ by dsimp only [mkSeq]; split_ifs <;> first | rfl | omega)
      (by simp [mkSeq])
  let toFun : {T : SimpleGraph V // T.IsTree} → (Fin (Fintype.card V - 2) → V) := fun T i ↦
    let D : DecoratedRootedForest V Unit Unit :=
      ⟨T.val, {r}, T.property.isRootedForest_singleton r, fun _ ↦ (), fun _ ↦ ()⟩
    match (pruferEncode D).val ⟨i.val, by omega⟩ with | Sum.inl (v, _) => v | Sum.inr _ => r
  let invFun : (Fin (Fintype.card V - 2) → V) → {T : SimpleGraph V // T.IsTree} := fun f ↦
    let D := pruferDecode (mkSeq f)
    ⟨D.graph, ⟨Connected.mk (fun u v ↦ by
      have hru : D.isRootedForest.rootOf u = r :=
        Set.mem_singleton_iff.mp (hroots_mkSeq f ▸ D.isRootedForest.rootOf_mem_roots u)
      have hrv : D.isRootedForest.rootOf v = r :=
        Set.mem_singleton_iff.mp (hroots_mkSeq f ▸ D.isRootedForest.rootOf_mem_roots v)
      exact (hru ▸ D.isRootedForest.reachable_rootOf u).trans
        (hrv ▸ D.isRootedForest.reachable_rootOf v).symm), D.isRootedForest.isAcyclic⟩⟩
  refine Equiv.mk toFun invFun ?_ ?_
  · intro ⟨T, hT⟩; apply Subtype.ext
    let D : DecoratedRootedForest V Unit Unit :=
      ⟨T, {r}, hT.isRootedForest_singleton r, fun _ ↦ (), fun _ ↦ ()⟩
    have hprop := encode_tree_max_root V hV T hT
    have hs_eq : mkSeq (toFun ⟨T, hT⟩) = pruferEncode D := by
      apply Subtype.ext; funext i; have hi := i.isLt; dsimp only [mkSeq]
      split_ifs with hi1 hi2
      · dsimp only [toFun]; have hleft := hprop.1 ⟨i.val, hi1⟩
        cases h : (pruferEncode D).val ⟨i.val, by omega⟩ with
        | inl pjx => rcases pjx with ⟨v, ⟨⟩⟩; rfl
        | inr y => rw [h] at hleft; simp at hleft
      · rw [show i = ⟨Fintype.card V - 2, by omega⟩ from Fin.ext hi2]; exact hprop.2.symm
      · rw [show i = ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ from
          Fin.ext (by dsimp; omega)]
        have hright := (pruferEncode D).property
        cases h : (pruferEncode D).val
            ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ with
        | inl _ => simp [h] at hright
        | inr y => cases y; rfl
    change (pruferDecode (mkSeq (toFun ⟨T, hT⟩))).graph = T
    rw [hs_eq, pruferDecode_pruferEncode]
  · intro f; funext i
    have hroots_s := hroots_mkSeq f
    let D : DecoratedRootedForest V Unit Unit :=
      ⟨(invFun f).val, {r}, (invFun f).property.isRootedForest_singleton r, fun _ ↦ (), fun _ ↦ ()⟩
    have hD_eq : D = pruferDecode (mkSeq f) := by
      refine DecoratedRootedForest.ext rfl hroots_s.symm
        (Function.hfunext rfl fun _ _ _ ↦ heq_of_eq (Subsingleton.elim _ _))
        (Function.hfunext (congrArg (fun S : Set V ↦ (↥S : Type _)) hroots_s.symm)
          fun _ _ _ ↦ heq_of_eq (Subsingleton.elim _ _))
    change (match (pruferEncode D).val ⟨i.val, by have := i.isLt; omega⟩ with
      | Sum.inl (v, _) => v | Sum.inr _ => r) = f i
    rw [hD_eq, pruferEncode_pruferDecode]; simp [mkSeq, i.isLt]

end Corollaries

/-! ### 3. Concrete Witnesses and Sharpness Evaluations -/

section Witnesses

/-- On `Empty`, there is a unique decorated rooted forest `(⊥, ∅)` (showing `[Nonempty V]` is
sharp in `card_decoratedRootedForest`, as `(0 * 2 + 2) ^ (0 - 1) * 2 = 2 ≠ 1`). -/
theorem card_decoratedRootedForest_empty :
    Fintype.card (DecoratedRootedForest Empty (Fin 2) (Fin 2)) = 1 := by
  have he_false : ∀ e : Sym2 Empty, False := fun e ↦ Sym2.ind (fun a _ ↦ isEmptyElim a) e
  have hG : ∀ G : SimpleGraph Empty, G = ⊥ :=
    fun G ↦ SimpleGraph.ext (funext₂ fun a _ ↦ isEmptyElim a)
  have hS : ∀ S : Set Empty, S = ∅ := fun S ↦ Set.ext fun a ↦ isEmptyElim a
  have _ : Unique (DecoratedRootedForest Empty (Fin 2) (Fin 2)) :=
    { default := ⟨⊥, ∅, isRootedForest_empty, fun ⟨e, _⟩ ↦ (he_false e).elim,
        fun ⟨a, _⟩ ↦ isEmptyElim a⟩
      uniq := fun D ↦ by
        apply DecoratedRootedForest.ext (hG D.graph) (hS D.roots)
        · refine Function.hfunext (by rw [hG D.graph]) fun e _ _ ↦ (he_false e.val).elim
        · refine Function.hfunext (by rw [hS D.roots]) fun a _ _ ↦ isEmptyElim a.val }
  exact Fintype.card_unique

/-- On `Fin 2` with `2`-element edge and root alphabets, there are `12` decorated rooted forests. -/
theorem card_decoratedRootedForest_fin_two :
    Fintype.card (DecoratedRootedForest (Fin 2) (Fin 2) (Fin 2)) = 12 := by
  rw [card_decoratedRootedForest]; simp

/-- On `Fin 3` with `2`-element edge and root alphabets, there are `128` decorated rooted
forests. -/
theorem card_decoratedRootedForest_fin_three :
    Fintype.card (DecoratedRootedForest (Fin 3) (Fin 2) (Fin 2)) = 128 := by
  rw [card_decoratedRootedForest]; simp

/-- Non-vacuity witness on `[Nontrivial (Fin 3)]`: `pathGraph 3` rooted at `{0}` is a rooted
forest. -/
theorem exists_isRootedForest_fin_three :
    ∃ (F : SimpleGraph (Fin 3)) (roots : Set (Fin 3)), F.IsRootedForest roots :=
  ⟨pathGraph 3, {0}, (isTree_pathGraph_add_one 2).isRootedForest_singleton 0⟩

/-- Separation witness on `[Nontrivial (Fin 3)]`: `(⊥, {0})` is acyclic but not a rooted
forest. -/
theorem exists_isAcyclic_not_isRootedForest_fin_three :
    ∃ (F : SimpleGraph (Fin 3)) (roots : Set (Fin 3)),
      F.IsAcyclic ∧ ¬ F.IsRootedForest roots := by
  refine ⟨⊥, {0}, isAcyclic_bot, fun h ↦ ?_⟩
  obtain ⟨r, ⟨hr0, hcomp⟩, _⟩ :=
    h.existsUnique_root ((⊥ : SimpleGraph (Fin 3)).connectedComponentMk 1)
  have hr_eq : r = 0 := hr0; subst hr_eq
  obtain ⟨w⟩ := ConnectedComponent.exact hcomp
  cases w with | cons hadj _ => exact hadj

end Witnesses

end SimpleGraph
