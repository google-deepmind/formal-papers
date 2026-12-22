module

public import PaperLib.Combinatorics.GraphMinor.PlanarCubicLine

/-!
# Forbidden Cubic Subdivision Obstructions and Arch-Chain Rerouting

This module constructs `v8Graph` and `interlaceTenGraph`, verifies star minor models of
`SimpleGraph.k33PlusV` in their line graphs, and develops `K33Subdiv`, path slicing, and minimal
arch-chain rerouting (`K33Subdiv.k33PlusV_of_arch_chain`).

## Main declarations
* `v8Graph`, `interlaceTenGraph`, `isMinor_k33PlusV_lineGraph_v8Graph`,
  `isMinor_k33PlusV_lineGraph_interlaceTenGraph`.
* `walkSlice`, `length_walkSlice`, `isPath_walkSlice`, `mem_support_walkSlice_iff`,
  `path_getVert_inj`, `walk_mem_support_append_iff`, `isPath_append_of_inter`,
  `permFin3OfPair`, `permFin3OfPair_zero_one`.
* `K33Subdiv`, `K33Subdiv.length_pos`, `K33Subdiv.permute`, `K33Subdiv.permute_f`,
  `K33Subdiv.permute_path_props`, `K33Subdiv.swapShores`, `K33Subdiv.swapShores_path_support`,
  `K33Subdiv.internal_not_branch`, `K33Subdiv.internal_not_other_path`,
  `K33Subdiv.internal_ne_of_ne_pair`, `ArchChainProp`, `K33Subdiv.isTopologicalMinor_v8Graph`,
  `K33Subdiv.isTopologicalMinor_interlaceTenGraph`, `K33Subdiv.k33PlusV_of_arch_chain`.

## References

* Linsong Wei, Yuqi Xu, Weihua Yang, Yunxia Zhang, *A characterization of 4-connected graphs
  with no $K_{3,3}+v$-minor*, arXiv:2310.12283 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Combinatorics.GraphMinor

open _root_.SimpleGraph

/-! ### 1. Forbidden 8-Vertex and 10-Vertex Cubic Configurations -/
section ForbiddenCubicLineGraphs
private def v8AdjBool (x y : Fin 8) : Bool :=
  let a := min x.val y.val; let b := max x.val y.val
  (a == 0 && (b == 4 || b == 5 || b == 6)) || (a == 1 && (b == 3 || b == 5 || b == 7)) ||
  (a == 2 && (b == 3 || b == 4 || b == 5)) || (a == 3 && b == 6) ||
  (a == 4 && b == 7) || (a == 6 && b == 7)

/-- The `8`-vertex `3`-regular Wagner ladder graph $V_8$ obtained from $K_{3,3}$ by subdividing two
independent edges and joining the two subdivision vertices. -/
def v8Graph : SimpleGraph (Fin 8) where
  Adj x y := v8AdjBool x y = true
  symm := ⟨fun x y h ↦ by revert h; fin_cases x <;> fin_cases y <;> decide⟩
  loopless := ⟨fun x h ↦ by revert h; fin_cases x <;> decide⟩
private def interlaceTenAdjBool (x y : Fin 10) : Bool :=
  let a := min x.val y.val; let b := max x.val y.val
  (a == 0 && (b == 5 || b == 6 || b == 8)) || (a == 1 && (b == 4 || b == 5 || b == 9)) ||
  (a == 2 && (b == 3 || b == 4 || b == 5)) || (a == 3 && (b == 7 || b == 9)) ||
  (a == 4 && b == 8) || (a == 6 && (b == 7 || b == 9)) || (a == 7 && b == 8)

/-- The `10`-vertex `3`-regular interlacing two-bridge subdivision of $K_{3,3}$. -/
def interlaceTenGraph : SimpleGraph (Fin 10) where
  Adj x y := interlaceTenAdjBool x y = true
  symm := ⟨fun x y h ↦ by revert h; fin_cases x <;> fin_cases y <;> decide⟩
  loopless := ⟨fun x h ↦ by revert h; fin_cases x <;> decide⟩
private def k33PlusVVerts : List (Option (Fin 3 ⊕ Fin 3)) :=
  [none, some (.inl 0), some (.inl 1), some (.inl 2), some (.inr 0), some (.inr 1), some (.inr 2)]
private lemma mem_k33PlusVVerts (k : Option (Fin 3 ⊕ Fin 3)) : k ∈ k33PlusVVerts := by
  rcases k with _ | (i | j) <;> [decide; (fin_cases i <;> decide); (fin_cases j <;> decide)]
private def k33PlusVAdjBool : Option (Fin 3 ⊕ Fin 3) → Option (Fin 3 ⊕ Fin 3) → Bool
  | some (.inl _), some (.inr _) | some (.inr _), some (.inl _) => true
  | none, some (.inl i) | some (.inl i), none => decide (i.val < 2)
  | none, some (.inr j) | some (.inr j), none => decide (j.val < 2) | _, _ => false
private lemma k33PlusV_adj_iff_bool (u w : Option (Fin 3 ⊕ Fin 3)) :
    k33PlusV.Adj u w ↔ k33PlusVAdjBool u w = true := by
  rw [k33PlusV_def]; rcases u with _ | (i | j) <;> rcases w with _ | (i' | j') <;>
    simp [k33PlusVAdjBool, completeBipartiteGraph]
private def pairEq {n : ℕ} (p q : Fin n × Fin n) : Bool :=
  (p.1 == q.1 && p.2 == q.2) || (p.1 == q.2 && p.2 == q.1)
private lemma pairEq_iff_sym2 {n : ℕ} (p q : Fin n × Fin n) :
    pairEq p q = true ↔ s(p.1, p.2) = s(q.1, q.2) := by
  simp only [pairEq, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Sym2.eq_iff]
private def pairShare {n : ℕ} (p q : Fin n × Fin n) : Bool :=
  p.1 == q.1 || p.1 == q.2 || p.2 == q.1 || p.2 == q.2
private lemma pairShare_iff_exists {n : ℕ} (p q : Fin n × Fin n) :
    pairShare p q = true ↔ ∃ v : Fin n, v ∈ s(p.1, p.2) ∧ v ∈ s(q.1, q.2) := by
  simp only [pairShare, Bool.or_eq_true, beq_iff_eq]
  refine ⟨?_, fun ⟨v, hv1, hv2⟩ ↦ ?_⟩
  · rintro (((h | h) | h) | h)
    · exact ⟨p.1, Sym2.mem_iff.mpr (Or.inl rfl), Sym2.mem_iff.mpr (Or.inl h)⟩
    · exact ⟨p.1, Sym2.mem_iff.mpr (Or.inl rfl), Sym2.mem_iff.mpr (Or.inr h)⟩
    · exact ⟨p.2, Sym2.mem_iff.mpr (Or.inr rfl), Sym2.mem_iff.mpr (Or.inl h)⟩
    · exact ⟨p.2, Sym2.mem_iff.mpr (Or.inr rfl), Sym2.mem_iff.mpr (Or.inr h)⟩
  · rcases Sym2.mem_iff.mp hv1 with rfl | rfl <;> rcases Sym2.mem_iff.mp hv2 with h | h <;> tauto
private def validStarModel {n : ℕ} (adjB : Fin n → Fin n → Bool)
    (c : Option (Fin 3 ⊕ Fin 3) → Fin n × Fin n)
    (L : Option (Fin 3 ⊕ Fin 3) → List (Fin n × Fin n)) : Bool :=
  k33PlusVVerts.all (fun k ↦ (L k).contains (c k)) &&
  k33PlusVVerts.all (fun k ↦ (L k).all (fun p ↦ adjB p.1 p.2)) &&
  k33PlusVVerts.all (fun k ↦ (L k).all (fun p ↦ pairShare p (c k))) &&
  k33PlusVVerts.all (fun k₁ ↦ k33PlusVVerts.all (fun k₂ ↦
    (k₁ == k₂) || (L k₁).all (fun p₁ ↦ (L k₂).all (fun p₂ ↦ !pairEq p₁ p₂)))) &&
  k33PlusVVerts.all (fun k₁ ↦ k33PlusVVerts.all (fun k₂ ↦
    !k33PlusVAdjBool k₁ k₂ ||
      (L k₁).any (fun p₁ ↦ (L k₂).any (fun p₂ ↦ !pairEq p₁ p₂ && pairShare p₁ p₂))))
private lemma isMinor_k33PlusV_lineGraph_of_validStarModel {n : ℕ} {G : SimpleGraph (Fin n)}
    (adjB : Fin n → Fin n → Bool) (hadj : ∀ x y, adjB x y = true → G.Adj x y)
    (c : Option (Fin 3 ⊕ Fin 3) → Fin n × Fin n)
    (L : Option (Fin 3 ⊕ Fin 3) → List (Fin n × Fin n))
    (hvalid : validStarModel adjB c L = true) : IsMinor k33PlusV G.lineGraph := by
  simp only [validStarModel, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
    List.contains_iff_mem, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at hvalid
  obtain ⟨⟨⟨⟨hc_mem, hadj_m⟩, hstar_m⟩, hdisj_m⟩, hadj_mod⟩ := hvalid
  have hcL : ∀ k, c k ∈ L k := fun k ↦ hc_mem k (mem_k33PlusVVerts k)
  have hpAdj : ∀ k, ∀ p ∈ L k, G.Adj p.1 p.2 :=
    fun k p hp ↦ hadj p.1 p.2 (hadj_m k (mem_k33PlusVVerts k) p hp)
  let B : Option (Fin 3 ⊕ Fin 3) → Set G.edgeSet := fun k ↦ {e | ∃ p ∈ L k, s(p.1, p.2) = e.val}
  rw [isMinor_iff]; refine ⟨B, (isMinorModel_iff k33PlusV G.lineGraph B).mpr
    ⟨fun k ↦ ⟨⟨s((c k).1, (c k).2), G.mem_edgeSet.mpr (hpAdj k (c k) (hcL k))⟩, c k, hcL k, rfl⟩,
     fun k ↦ ?_, fun k₁ k₂ hne ↦ ?_, fun k₁ k₂ hk12 ↦ ?_⟩⟩
  · let e₀ : G.edgeSet := ⟨s((c k).1, (c k).2), G.mem_edgeSet.mpr (hpAdj k (c k) (hcL k))⟩
    have he₀ : e₀ ∈ B k := ⟨c k, hcL k, rfl⟩
    have hto₀ : ∀ (x : G.edgeSet) (hx : x ∈ B k),
        (G.lineGraph.induce (B k)).Reachable ⟨e₀, he₀⟩ ⟨x, hx⟩ := fun x ⟨p, hp, hpx⟩ ↦ by
      by_cases heq : e₀ = x
      · subst heq; exact .rfl
      · obtain ⟨v, hvp, hvc⟩ := (pairShare_iff_exists p (c k)).mp
          (hstar_m k (mem_k33PlusVVerts k) p hp)
        exact Adj.reachable (lineGraph_adj_iff_exists.mpr ⟨heq, v, hvc, hpx ▸ hvp⟩)
    exact (connected_iff _).mpr
      ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ (hto₀ x hx).symm.trans (hto₀ y hy), ⟨⟨e₀, he₀⟩⟩⟩
  · refine Set.disjoint_left.mpr fun e ⟨p₁, hp₁, he₁⟩ ⟨p₂, hp₂, he₂⟩ ↦ ?_
    have hd := (hdisj_m k₁ (mem_k33PlusVVerts k₁) k₂ (mem_k33PlusVVerts k₂)).resolve_left hne
      p₁ hp₁ p₂ hp₂
    exact Bool.eq_false_iff.mp hd ((pairEq_iff_sym2 p₁ p₂).mpr (he₁.trans he₂.symm))
  · have hbool : k33PlusVAdjBool k₁ k₂ = true := (k33PlusV_adj_iff_bool k₁ k₂).mp hk12
    obtain ⟨p₁, hp₁, p₂, hp₂, hneq, hsh⟩ :=
      (hadj_mod k₁ (mem_k33PlusVVerts k₁) k₂ (mem_k33PlusVVerts k₂)).resolve_left (by simp [hbool])
    obtain ⟨v, hv₁, hv₂⟩ := (pairShare_iff_exists p₁ p₂).mp hsh
    have hs_ne : s(p₁.1, p₁.2) ≠ s(p₂.1, p₂.2) :=
      fun hs ↦ Bool.eq_false_iff.mp hneq ((pairEq_iff_sym2 p₁ p₂).mpr hs)
    exact ⟨⟨s(p₁.1, p₁.2), G.mem_edgeSet.mpr (hpAdj k₁ p₁ hp₁)⟩, ⟨p₁, hp₁, rfl⟩,
      ⟨s(p₂.1, p₂.2), G.mem_edgeSet.mpr (hpAdj k₂ p₂ hp₂)⟩, ⟨p₂, hp₂, rfl⟩,
      lineGraph_adj_iff_exists.mpr ⟨fun h ↦ hs_ne (congrArg Subtype.val h), v, hv₁, hv₂⟩⟩

private def v8Center : Option (Fin 3 ⊕ Fin 3) → Fin 8 × Fin 8
  | some (.inl 0) => (0, 5) | some (.inl 1) => (2, 3) | some (.inl 2) => (1, 7)
  | some (.inr 0) => (1, 3) | some (.inr 1) => (0, 4) | some (.inr 2) => (0, 6) | none => (2, 5)
private def v8Branches : Option (Fin 3 ⊕ Fin 3) → List (Fin 8 × Fin 8)
  | some (.inl 0) => [(0, 5)] | some (.inl 1) => [(2, 3)] | some (.inl 2) => [(1, 7)]
  | some (.inr 0) => [(1, 3), (1, 5)] | some (.inr 1) => [(0, 4), (2, 4), (4, 7)]
  | some (.inr 2) => [(0, 6), (3, 6), (6, 7)] | none => [(2, 5)]

/-- The line graph of `v8Graph` contains `SimpleGraph.k33PlusV` as a minor. -/
theorem isMinor_k33PlusV_lineGraph_v8Graph : IsMinor k33PlusV v8Graph.lineGraph :=
  isMinor_k33PlusV_lineGraph_of_validStarModel v8AdjBool (fun _ _ h ↦ h)
    v8Center v8Branches (by decide)

private def interlaceCenter : Option (Fin 3 ⊕ Fin 3) → Fin 10 × Fin 10
  | some (.inl 0) => (0, 5) | some (.inl 1) => (1, 4) | some (.inl 2) => (2, 3)
  | some (.inr 0) => (2, 4) | some (.inr 1) => (6, 9) | some (.inr 2) => (7, 8) | none => (1, 5)
private def interlaceBranches : Option (Fin 3 ⊕ Fin 3) → List (Fin 10 × Fin 10)
  | some (.inl 0) => [(0, 5)] | some (.inl 1) => [(1, 4)] | some (.inl 2) => [(2, 3)]
  | some (.inr 0) => [(2, 4), (2, 5)] | some (.inr 1) => [(6, 9), (0, 6), (1, 9), (3, 9)]
  | some (.inr 2) => [(7, 8), (3, 7), (0, 8), (4, 8)] | none => [(1, 5)]

/-- The line graph of `interlaceTenGraph` contains `SimpleGraph.k33PlusV` as a minor. -/
theorem isMinor_k33PlusV_lineGraph_interlaceTenGraph :
    IsMinor k33PlusV interlaceTenGraph.lineGraph :=
  isMinor_k33PlusV_lineGraph_of_validStarModel interlaceTenAdjBool (fun _ _ h ↦ h)
    interlaceCenter interlaceBranches (by decide)

end ForbiddenCubicLineGraphs

/-! ### 2. Path Slicing, Subdivision Realizations, and Arch-Chain Rerouting -/

section SubdivisionAndArchChain

/-- Subwalk `p[a, b]` of a walk `p` between vertex indices `a ≤ b`. -/
def walkSlice {W : Type*} {G : SimpleGraph W} {u v : W}
    (p : G.Walk u v) (a b : ℕ) (hab : a ≤ b) : G.Walk (p.getVert a) (p.getVert b) :=
  ((p.drop a).take (b - a)).copy rfl (by rw [Walk.drop_getVert, Nat.add_sub_of_le hab])

/-- Vertex-index injectivity along a simple path `p`. -/
lemma path_getVert_inj {W : Type*} {G : SimpleGraph W} {u v : W}
    {p : G.Walk u v} (hp : p.IsPath) {i j : ℕ} (hi : i ≤ p.length) (hj : j ≤ p.length)
    (heq : p.getVert i = p.getVert j) : i = j := hp.getVert_injOn hi hj heq

/-- Support membership characterization for appended walks. -/
lemma walk_mem_support_append_iff {W : Type*} {G : SimpleGraph W} {x y z : W}
    {p : G.Walk x y} {q : G.Walk y z} {w : W} :
    w ∈ (p.append q).support ↔ w ∈ p.support ∨ w ∈ q.support := by
  rw [Walk.support_append, List.mem_append]
  refine ⟨fun h ↦ h.imp id List.mem_of_mem_tail, fun h ↦ h.elim Or.inl fun hq ↦ ?_⟩
  cases hs : q.support with
  | nil => exact (Walk.support_ne_nil q hs).elim
  | cons hd tl =>
    have hhd : hd = y := by simpa [hs] using Walk.head_support q
    rw [List.tail_cons]
    rcases List.mem_cons.mp (hs ▸ hq) with rfl | htl
    · exact Or.inl (hhd ▸ Walk.end_mem_support p)
    · exact Or.inr htl

private lemma walk_getVert_append_right {W : Type*} {G : SimpleGraph W} {x y z : W}
    (p : G.Walk x y) (q : G.Walk y z) {k : ℕ} (hk : p.length ≤ k) :
    (p.append q).getVert k = q.getVert (k - p.length) := by
  induction p generalizing k with
  | nil => simp
  | cons _ _ ih =>
    cases k with | zero => simp at hk | succ k' => simpa using ih q (Nat.le_of_succ_le_succ hk)

/-- Length of `walkSlice p a b hab` when `b ≤ p.length`. -/
lemma length_walkSlice {W : Type*} {G : SimpleGraph W} {u v : W}
    (p : G.Walk u v) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ p.length) :
    (walkSlice p a b hab).length = b - a := by
  simp only [walkSlice, Walk.length_copy, Walk.take_length, Walk.drop_length]; omega

private lemma support_walkSlice {W : Type*} {G : SimpleGraph W} {u v : W}
    (p : G.Walk u v) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ p.length) :
    (walkSlice p a b hab).support = (p.support.drop a).take (b - a + 1) := by
  simp only [walkSlice, Walk.support_copy, Walk.support_take, Walk.drop_support_eq_support_drop_min,
    Nat.min_eq_left (hab.trans hb)]
private lemma getVert_walkSlice {W : Type*} {G : SimpleGraph W} {u v : W}
    (p : G.Walk u v) {a b k : ℕ} (hab : a ≤ b) (hb : b ≤ p.length) (hk : k ≤ b - a) :
    (walkSlice p a b hab).getVert k = p.getVert (a + k) := by
  have hlen : (walkSlice p a b hab).length = b - a := length_walkSlice p hab hb
  rw [(walkSlice p a b hab).getVert_eq_support_getElem (hlen ▸ hk)]
  have hk_lt : k < ((p.support.drop a).take (b - a + 1)).length := by
    simp only [List.length_take, List.length_drop, p.length_support]; omega
  have hget : (walkSlice p a b hab).support[k]'(by rw [Walk.length_support, hlen]; omega) =
      ((p.support.drop a).take (b - a + 1))[k]'hk_lt := by simp only [support_walkSlice p hab hb]
  rw [hget, List.getElem_take, List.getElem_drop]
  exact (p.getVert_eq_support_getElem (by omega)).symm
/-- Subwalks `walkSlice p a b hab` of a simple path `p` are simple paths. -/
lemma isPath_walkSlice {W : Type*} {G : SimpleGraph W} {u v : W}
    {p : G.Walk u v} (hp : p.IsPath) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ p.length) :
    (walkSlice p a b hab).IsPath := by
  refine Walk.IsPath.mk' ?_; rw [support_walkSlice p hab hb]
  exact (hp.support_nodup.sublist (List.drop_sublist a p.support)).sublist (List.take_sublist _ _)
/-- Support membership characterization for `walkSlice p a b hab`. -/
lemma mem_support_walkSlice_iff {W : Type*} {G : SimpleGraph W} {u v : W}
    (p : G.Walk u v) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ p.length) (z : W) :
    z ∈ (walkSlice p a b hab).support ↔ ∃ k : ℕ, a ≤ k ∧ k ≤ b ∧ p.getVert k = z := by
  rw [support_walkSlice p hab hb, List.mem_iff_getElem]
  have hlen : p.support.length = p.length + 1 := p.length_support
  refine ⟨fun ⟨i, hi, heq⟩ ↦ ?_, fun ⟨k, hak, hkb, heq⟩ ↦ ?_⟩
  · subst heq; simp only [List.length_take, List.length_drop, hlen] at hi
    rw [List.getElem_take, List.getElem_drop]
    exact ⟨a + i, by omega, by omega, p.getVert_eq_support_getElem (by omega)⟩
  · subst heq; refine ⟨k - a, by simp only [List.length_take, List.length_drop, hlen]; omega, ?_⟩
    rw [List.getElem_take, List.getElem_drop]
    exact (p.getVert_eq_support_getElem (by omega)).symm.trans
      (congrArg p.getVert (Nat.add_sub_of_le hak))
/-- Appending two simple paths meeting only at their shared join vertex yields a simple path. -/
lemma isPath_append_of_inter {W : Type*} {G : SimpleGraph W} {x y z : W}
    {q₁ : G.Walk x y} {q₂ : G.Walk y z} (hq₁ : q₁.IsPath) (hq₂ : q₂.IsPath)
    (hinter : ∀ w : W, w ∈ q₁.support → w ∈ q₂.support → w = y) :
    (q₁.append q₂).IsPath := by
  refine Walk.IsPath.mk' ?_; rw [Walk.support_append_eq_support_dropLast_append]
  have hnd₁ : q₁.support.Nodup := hq₁.support_nodup
  have hconcat : q₁.support.dropLast ++ [y] = q₁.support := by
    have happ := List.dropLast_append_getLast (Walk.support_ne_nil q₁)
    rwa [Walk.getLast_support] at happ
  rw [← hconcat, List.nodup_append'] at hnd₁
  refine List.nodup_append'.mpr ⟨hnd₁.1, hq₂.support_nodup, fun w hw₁ hw₂ ↦ ?_⟩
  exact hnd₁.2.2 hw₁ (hinter w (hconcat ▸ List.mem_append_left _ hw₁) hw₂ ▸
    List.mem_singleton.mpr rfl)

private lemma isTopologicalMinor_of_fin_lt {n : ℕ} {W : Type*}
    {H : SimpleGraph (Fin n)} {G : SimpleGraph W} (f : Fin n → W) (hf : Function.Injective f)
    (Q : ∀ (i j : Fin n), i < j → H.Adj i j → G.Walk (f i) (f j))
    (hq_path : ∀ i j (hlt : i < j) (h : H.Adj i j), (Q i j hlt h).IsPath)
    (hq_avoid : ∀ i j (hlt : i < j) (h : H.Adj i j) (k : Fin n),
      f k ∈ (Q i j hlt h).support → k = i ∨ k = j)
    (hq_disj : ∀ i₁ j₁ (hlt₁ : i₁ < j₁) (h₁ : H.Adj i₁ j₁)
      i₂ j₂ (hlt₂ : i₂ < j₂) (h₂ : H.Adj i₂ j₂), (i₁, j₁) ≠ (i₂, j₂) → ∀ z : W,
        z ∈ (Q i₁ j₁ hlt₁ h₁).support → z ∈ (Q i₂ j₂ hlt₂ h₂).support →
          (z = f i₁ ∨ z = f j₁) ∧ (z = f i₂ ∨ z = f j₂)) :
    IsTopologicalMinor H G := by
  let P : ∀ ⦃u v : Fin n⦄, H.Adj u v → G.Walk (f u) (f v) := fun u v h ↦
    if hlt : u < v then Q u v hlt h
    else (Q v u (lt_of_le_of_ne (not_lt.mp hlt) h.ne.symm) h.symm).reverse
  have hP_norm : ∀ ⦃u v : Fin n⦄ (h : H.Adj u v),
      ∃ (a b : Fin n) (hlt : a < b) (hab : H.Adj a b),
      s(a, b) = s(u, v) ∧ ((P h).IsPath ↔ (Q a b hlt hab).IsPath) ∧
      (∀ z, z ∈ (P h).support ↔ z ∈ (Q a b hlt hab).support) ∧
      ∀ z, (z = f u ∨ z = f v) ↔ (z = f a ∨ z = f b) := fun u v h ↦ by
    by_cases hlt : u < v
    · exact ⟨u, v, hlt, h, rfl, by simp [P, hlt], fun z ↦ by simp [P, hlt], fun _ ↦ Iff.rfl⟩
    · refine ⟨v, u, lt_of_le_of_ne (not_lt.mp hlt) h.ne.symm, h.symm, Sym2.eq_swap, ?_,
        fun z ↦ by simp [P, hlt], fun _ ↦ or_comm⟩
      simp [P, hlt]
  rw [isTopologicalMinor_iff]
  refine ⟨f, IsTopologicalMinorModel.of_unsymmetrized hf P (fun u v h ↦ ?_)
    (fun u v h k hk ↦ ?_) (fun u₁ v₁ u₂ v₂ h₁ h₂ hs_ne z hz₁ hz₂ ↦ ?_)⟩
  · obtain ⟨a, b, hlt, hab, _, hp, _, _⟩ := hP_norm h; exact hp.mpr (hq_path a b hlt hab)
  · obtain ⟨a, b, hlt, hab, _, _, hs, hend⟩ := hP_norm h
    exact ((hend (f k)).mpr ((hq_avoid a b hlt hab k ((hs (f k)).mp hk)).imp
      (congrArg f) (congrArg f))).imp (fun h ↦ hf h) (fun h ↦ hf h)
  · obtain ⟨a₁, b₁, hlt₁, hab₁, hs₁, _, hsup₁, hend₁⟩ := hP_norm h₁
    obtain ⟨a₂, b₂, hlt₂, hab₂, hs₂, _, hsup₂, hend₂⟩ := hP_norm h₂
    have hne : (a₁, b₁) ≠ (a₂, b₂) := fun hp ↦ by
      rcases Prod.mk.inj hp with ⟨rfl, rfl⟩; exact hs_ne (hs₁.symm.trans hs₂)
    obtain ⟨e₁, e₂⟩ := hq_disj a₁ b₁ hlt₁ hab₁ a₂ b₂ hlt₂ hab₂ hne z
      ((hsup₁ z).mp hz₁) ((hsup₂ z).mp hz₂)
    exact ⟨(hend₁ z).mpr e₁, (hend₂ z).mpr e₂⟩

/-- Permutation of `Fin 3` sending `0 ↦ a` and `1 ↦ b` whenever `a ≠ b`. -/
def permFin3OfPair : Fin 3 → Fin 3 → Equiv.Perm (Fin 3)
  | 0, 1 => 1 | 0, 2 => Equiv.swap 1 2 | 1, 0 => Equiv.swap 0 1
  | 1, 2 => Equiv.swap 0 1 * Equiv.swap 1 2 | 2, 0 => Equiv.swap 1 2 * Equiv.swap 0 1
  | _, _ => Equiv.swap 0 2

/-- `permFin3OfPair a b` maps `0 ↦ a` and `1 ↦ b` whenever `a ≠ b`. -/
lemma permFin3OfPair_zero_one {a b : Fin 3} (hab : a ≠ b) :
    permFin3OfPair a b 0 = a ∧ permFin3OfPair a b 1 = b := by
  revert hab; fin_cases a <;> fin_cases b <;> intro hab <;> first | exact (hab rfl).elim | decide

/-- Structured package of `9` internally vertex-disjoint simple paths realizing a $K_{3,3}$
subdivision in `R`. -/
structure K33Subdiv {W : Type*} (R : SimpleGraph W) where
  /-- Branch-vertex placement `Fin 3 ⊕ Fin 3 → W`. -/
  f : Fin 3 ⊕ Fin 3 → W
  /-- Injectivity of the branch-vertex placement. -/
  hf : Function.Injective f
  /-- Subdivision path from left branch vertex `i` to right branch vertex `j`. -/
  path : ∀ (i j : Fin 3), R.Walk (f (.inl i)) (f (.inr j))
  /-- Every subdivision walk `path i j` is a simple path. -/
  isPath : ∀ i j, (path i j).IsPath
  /-- Branch vertices appear on `path i j` only as its two endpoints. -/
  avoid : ∀ i j w, f w ∈ (path i j).support → w = .inl i ∨ w = .inr j
  /-- Distinct subdivision paths intersect only at shared branch endpoints. -/
  disj : ∀ i₁ j₁ i₂ j₂, (i₁, j₁) ≠ (i₂, j₂) → ∀ z,
    z ∈ (path i₁ j₁).support → z ∈ (path i₂ j₂).support →
      (z = f (.inl i₁) ∨ z = f (.inr j₁)) ∧ (z = f (.inl i₂) ∨ z = f (.inr j₂))

/-- Every path in a `K33Subdiv` has positive length. -/
lemma K33Subdiv.length_pos {W : Type*} {R : SimpleGraph W} (S : K33Subdiv R) (i j : Fin 3) :
    0 < (S.path i j).length := by
  have hgen : ∀ {x y : W} (w : R.Walk x y), w.length = 0 → x = y := fun w hw ↦ by
    cases w with | nil => rfl | cons _ _ => simp at hw
  exact Nat.pos_of_ne_zero fun h0 ↦ S.hf.ne Sum.inl_ne_inr (hgen (S.path i j) h0)

/-- Relabel the left and right shores of `S : K33Subdiv R` by permutations of `Fin 3`. -/
def K33Subdiv.permute {W : Type*} {R : SimpleGraph W} (S : K33Subdiv R)
    (σL σR : Equiv.Perm (Fin 3)) : K33Subdiv R where
  f x := S.f (Equiv.sumCongr σL σR x)
  hf := S.hf.comp (Equiv.sumCongr σL σR).injective
  path i j := S.path (σL i) (σR j)
  isPath i j := S.isPath (σL i) (σR j)
  avoid i j w hw := by
    rcases w with k | k
    · exact (S.avoid (σL i) (σR j) (.inl (σL k)) hw).elim
        (fun h ↦ Or.inl (congrArg Sum.inl (σL.injective (Sum.inl.inj h))))
        (fun h ↦ (Sum.inl_ne_inr h).elim)
    · exact (S.avoid (σL i) (σR j) (.inr (σR k)) hw).elim (fun h ↦ (Sum.inr_ne_inl h).elim)
        (fun h ↦ Or.inr (congrArg Sum.inr (σR.injective (Sum.inr.inj h))))
  disj i₁ j₁ i₂ j₂ hne z hz₁ hz₂ :=
    S.disj (σL i₁) (σR j₁) (σL i₂) (σR j₂)
      (fun h ↦ hne (Prod.ext (σL.injective (Prod.mk.inj h).1) (σR.injective (Prod.mk.inj h).2)))
      z hz₁ hz₂

/-- Branch-vertex evaluation for `K33Subdiv.permute`. -/
@[simp] theorem K33Subdiv.permute_f {W : Type*} {R : SimpleGraph W} (S : K33Subdiv R)
    (σL σR : Equiv.Perm (Fin 3)) (x : Fin 3 ⊕ Fin 3) :
    (S.permute σL σR).f x = S.f (Equiv.sumCongr σL σR x) := by rfl

/-- Non-dependent length, vertex, support, and edge identities for `(S.permute σL σR).path i j`. -/
lemma K33Subdiv.permute_path_props {W : Type*} {R : SimpleGraph W} (S : K33Subdiv R)
    (σL σR : Equiv.Perm (Fin 3)) {i i' j j' : Fin 3} (hi : σL i = i') (hj : σR j = j') :
    ((S.permute σL σR).path i j).length = (S.path i' j').length ∧
    (∀ k : ℕ, ((S.permute σL σR).path i j).getVert k = (S.path i' j').getVert k) ∧
    ((S.permute σL σR).path i j).support = (S.path i' j').support ∧
    ((S.permute σL σR).path i j).edges = (S.path i' j').edges := by
  change (S.path (σL i) (σR j)).length = _ ∧ (∀ k, (S.path (σL i) (σR j)).getVert k = _) ∧
    (S.path (σL i) (σR j)).support = _ ∧ (S.path (σL i) (σR j)).edges = _
  rw [hi, hj]; exact ⟨rfl, fun _ ↦ rfl, rfl, rfl⟩

/-- Swap the two shores of `S : K33Subdiv R`, reversing all nine subdivision paths. -/
def K33Subdiv.swapShores {W : Type*} {R : SimpleGraph W} (S : K33Subdiv R) : K33Subdiv R where
  f x := S.f (Equiv.sumComm (Fin 3) (Fin 3) x)
  hf := S.hf.comp (Equiv.sumComm (Fin 3) (Fin 3)).injective
  path i j := (S.path j i).reverse
  isPath i j := (S.isPath j i).reverse
  avoid i j w hw := by
    rcases w with k | k
    · change S.f (.inr k) ∈ (S.path j i).reverse.support at hw
      rw [Walk.support_reverse, List.mem_reverse] at hw
      exact (S.avoid j i (.inr k) hw).elim (fun h ↦ (Sum.inr_ne_inl h).elim)
        (fun h ↦ Or.inl (congrArg Sum.inl (Sum.inr.inj h)))
    · change S.f (.inl k) ∈ (S.path j i).reverse.support at hw
      rw [Walk.support_reverse, List.mem_reverse] at hw
      exact (S.avoid j i (.inl k) hw).elim (fun h ↦ Or.inr (congrArg Sum.inr (Sum.inl.inj h)))
        (fun h ↦ (Sum.inl_ne_inr h).elim)
  disj i₁ j₁ i₂ j₂ hne z hz₁ hz₂ := by
    change z ∈ (S.path j₁ i₁).reverse.support at hz₁
    change z ∈ (S.path j₂ i₂).reverse.support at hz₂
    rw [Walk.support_reverse, List.mem_reverse] at hz₁ hz₂
    obtain ⟨e₁, e₂⟩ := S.disj j₁ i₁ j₂ i₂
      (fun h ↦ hne (Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1)) z hz₁ hz₂
    exact ⟨e₁.symm, e₂.symm⟩

/-- Support membership invariance under `K33Subdiv.swapShores`. -/
lemma K33Subdiv.swapShores_path_support {W : Type*} {R : SimpleGraph W} (S : K33Subdiv R)
    (i j : Fin 3) (z : W) :
    z ∈ (S.swapShores.path i j).support ↔ z ∈ (S.path j i).support := by
  change z ∈ (S.path j i).reverse.support ↔ _; rw [Walk.support_reverse, List.mem_reverse]

/-- Internal vertices of `S.path i j` are distinct from all six branch vertices. -/
lemma K33Subdiv.internal_not_branch {W : Type*} {R : SimpleGraph W} (S : K33Subdiv R)
    {i j : Fin 3} {k : ℕ} (hk0 : 0 < k) (hkL : k < (S.path i j).length) (w : Fin 3 ⊕ Fin 3) :
    (S.path i j).getVert k ≠ S.f w := by
  intro heq
  rcases S.avoid i j w (heq ▸ (S.path i j).getVert_mem_support k) with rfl | rfl
  · have := path_getVert_inj (S.isPath i j) hkL.le (Nat.zero_le _)
      (heq.trans (S.path i j).getVert_zero.symm); omega
  · have := path_getVert_inj (S.isPath i j) hkL.le le_rfl
      (heq.trans (S.path i j).getVert_length.symm); omega

/-- Any subdivision path containing an internal vertex of `S.path i j` must be `(i, j)` itself. -/
lemma K33Subdiv.internal_not_other_path {W : Type*} {R : SimpleGraph W} (S : K33Subdiv R)
    {i j i' j' : Fin 3} {k : ℕ} (hk0 : 0 < k) (hkL : k < (S.path i j).length)
    (hmem : (S.path i j).getVert k ∈ (S.path i' j').support) : (i', j') = (i, j) := by
  by_contra hne
  obtain ⟨h1 | h1, _⟩ := S.disj i j i' j' (Ne.symm hne) _ ((S.path i j).getVert_mem_support k) hmem
  · exact S.internal_not_branch hk0 hkL (.inl i) h1
  · exact S.internal_not_branch hk0 hkL (.inr j) h1

/-- An internal vertex of `S.path i₁ j₁` cannot equal any vertex of a distinct `S.path i₂ j₂`. -/
lemma K33Subdiv.internal_ne_of_ne_pair {W : Type*} {R : SimpleGraph W} (S : K33Subdiv R)
    {i₁ j₁ i₂ j₂ : Fin 3} {k₁ k₂ : ℕ} (hne : (i₁, j₁) ≠ (i₂, j₂))
    (hk1_0 : 0 < k₁) (hk1_L : k₁ < (S.path i₁ j₁).length) (_hk2_L : k₂ ≤ (S.path i₂ j₂).length) :
    (S.path i₁ j₁).getVert k₁ ≠ (S.path i₂ j₂).getVert k₂ := fun heq ↦
  hne (S.internal_not_other_path hk1_0 hk1_L
    (heq ▸ (S.path i₂ j₂).getVert_mem_support k₂)).symm

private lemma K33Subdiv.eq_of_internal_eq_internal {W : Type*} {R : SimpleGraph W}
    (S : K33Subdiv R) {i j i₀ j₀ : Fin 3} {m m₀ : ℕ}
    (hm0 : 0 < m) (hmL : m < (S.path i j).length) (hm₀L : m₀ ≤ (S.path i₀ j₀).length)
    (heq : (S.path i j).getVert m = (S.path i₀ j₀).getVert m₀) :
    i = i₀ ∧ j = j₀ ∧ m = m₀ := by
  have hmem : (S.path i j).getVert m ∈ (S.path i₀ j₀).support :=
    heq ▸ (S.path i₀ j₀).getVert_mem_support m₀
  obtain ⟨hi, hj⟩ := Prod.mk.inj (S.internal_not_other_path hm0 hmL hmem).symm
  subst hi; subst hj
  exact ⟨rfl, rfl, path_getVert_inj (S.isPath i j) hmL.le hm₀L heq⟩

private lemma K33Subdiv.walkSlice_mem_branch_iff {W : Type*} {R : SimpleGraph W}
    (S : K33Subdiv R) {i j : Fin 3} {a b : ℕ}
    (hab : a ≤ b) (hb : b ≤ (S.path i j).length) (w : Fin 3 ⊕ Fin 3) :
    S.f w ∈ (walkSlice (S.path i j) a b hab).support ↔
      (a = 0 ∧ w = .inl i) ∨ (b = (S.path i j).length ∧ w = .inr j) := by
  rw [mem_support_walkSlice_iff _ hab hb]
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨k, _, hkb, hfk⟩
    rcases S.avoid i j w (hfk ▸ (S.path i j).getVert_mem_support k) with rfl | rfl
    · have := path_getVert_inj (S.isPath i j) (hkb.trans hb) (Nat.zero_le _)
        (hfk.trans (S.path i j).getVert_zero.symm)
      exact Or.inl ⟨by omega, rfl⟩
    · have := path_getVert_inj (S.isPath i j) (hkb.trans hb) le_rfl
        (hfk.trans (S.path i j).getVert_length.symm)
      exact Or.inr ⟨by omega, rfl⟩
  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨0, le_rfl, hab, (S.path i j).getVert_zero⟩
    · exact ⟨(S.path i j).length, hab, le_rfl, (S.path i j).getVert_length⟩

private lemma K33Subdiv.walkSlice_mem_internal_iff {W : Type*} {R : SimpleGraph W}
    (S : K33Subdiv R) {i j i' j' : Fin 3} {a b m : ℕ}
    (hab : a ≤ b) (hb : b ≤ (S.path i j).length)
    (hm0 : 0 < m) (hmL : m < (S.path i' j').length) :
    (S.path i' j').getVert m ∈ (walkSlice (S.path i j) a b hab).support ↔
      (i', j') = (i, j) ∧ a ≤ m ∧ m ≤ b := by
  rw [mem_support_walkSlice_iff _ hab hb]
  refine ⟨?_, fun ⟨hp, ham, hmb⟩ ↦ ?_⟩
  · rintro ⟨k, _, hkb, heq⟩
    obtain ⟨hi, hj, hkm⟩ := S.eq_of_internal_eq_internal hm0 hmL (hkb.trans hb) heq.symm
    subst hi; subst hj; exact ⟨rfl, by omega, by omega⟩
  · rcases Prod.mk.inj hp with ⟨rfl, rfl⟩; exact ⟨m, ham, hmb, rfl⟩

private structure SliceChordEdge {W : Type*} {R : SimpleGraph W} {n : ℕ} (S : K33Subdiv R)
    (g : Fin n → W) (u v : Fin n) where
  isChord : Bool
  p1 : Fin 3 := 0
  p2 : Fin 3 := 0
  lo : ℕ := 0
  hi : ℕ := 0
  hlo_hi : isChord = false → lo ≤ hi
  hhi_L : isChord = false → hi ≤ (S.path p1 p2).length
  walk : R.Walk (g u) (g v)
  isPath : walk.IsPath
  supp_iff : ∀ (hcf : isChord = false) (z : W), z ∈ walk.support ↔
    z ∈ (walkSlice (S.path p1 p2) lo hi (hlo_hi hcf)).support
  end_eq : isChord = false →
    ((S.path p1 p2).getVert lo = g u ∧ (S.path p1 p2).getVert hi = g v) ∨
    ((S.path p1 p2).getVert lo = g v ∧ (S.path p1 p2).getVert hi = g u)
  chord_av : isChord = true → ∀ i j z, z ∈ walk.support → z ∈ (S.path i j).support →
    z = g u ∨ z = g v
private def SliceChordEdge.castUV {W : Type*} {R : SimpleGraph W} {n : ℕ} {S : K33Subdiv R}
    {g : Fin n → W} {u v u' v' : Fin n} (hu : u' = u) (hv : v' = v)
    (e : SliceChordEdge S g u v) : SliceChordEdge S g u' v' :=
  { isChord := e.isChord, p1 := e.p1, p2 := e.p2, lo := e.lo, hi := e.hi,
    hlo_hi := e.hlo_hi, hhi_L := e.hhi_L,
    walk := e.walk.copy (congrArg g hu.symm) (congrArg g hv.symm),
    isPath := by rw [Walk.isPath_copy]; exact e.isPath,
    supp_iff := fun hcf z ↦ by rw [Walk.support_copy]; exact e.supp_iff hcf z,
    end_eq := fun hcf ↦ by subst hu; subst hv; exact e.end_eq hcf,
    chord_av := fun hc i j z hz hzP ↦ by
      rw [Walk.support_copy] at hz; subst hu; subst hv; exact e.chord_av hc i j z hz hzP }
private def mkFwdSlice {W : Type*} {R : SimpleGraph W} {n : ℕ} (S : K33Subdiv R)
    (g : Fin n → W) (u v : Fin n) (i j : Fin 3) (a b : ℕ) (hab : a ≤ b)
    (hb : b ≤ (S.path i j).length) (hu : (S.path i j).getVert a = g u)
    (hv : (S.path i j).getVert b = g v) : SliceChordEdge S g u v :=
  { isChord := false, p1 := i, p2 := j, lo := a, hi := b,
    hlo_hi := fun _ ↦ hab, hhi_L := fun _ ↦ hb,
    walk := (walkSlice (S.path i j) a b hab).copy hu hv,
    isPath := by rw [Walk.isPath_copy]; exact isPath_walkSlice (S.isPath i j) hab hb,
    supp_iff := fun _ z ↦ by rw [Walk.support_copy],
    end_eq := fun _ ↦ Or.inl ⟨hu, hv⟩, chord_av := fun h ↦ by cases h }
private def mkRevSlice {W : Type*} {R : SimpleGraph W} {n : ℕ} (S : K33Subdiv R)
    (g : Fin n → W) (u v : Fin n) (i j : Fin 3) (a b : ℕ) (hab : a ≤ b)
    (hb : b ≤ (S.path i j).length) (hu : (S.path i j).getVert b = g u)
    (hv : (S.path i j).getVert a = g v) : SliceChordEdge S g u v :=
  { isChord := false, p1 := i, p2 := j, lo := a, hi := b,
    hlo_hi := fun _ ↦ hab, hhi_L := fun _ ↦ hb,
    walk := ((walkSlice (S.path i j) a b hab).reverse).copy hu hv,
    isPath := by rw [Walk.isPath_copy]; exact (isPath_walkSlice (S.isPath i j) hab hb).reverse,
    supp_iff := fun _ z ↦ by rw [Walk.support_copy, Walk.support_reverse, List.mem_reverse],
    end_eq := fun _ ↦ Or.inr ⟨hv, hu⟩, chord_av := fun h ↦ by cases h }
private def mkFullSlice {W : Type*} {R : SimpleGraph W} {n : ℕ} (S : K33Subdiv R)
    (g : Fin n → W) (u v : Fin n) (i j : Fin 3)
    (hu : S.f (.inl i) = g u) (hv : S.f (.inr j) = g v) : SliceChordEdge S g u v :=
  mkFwdSlice S g u v i j 0 (S.path i j).length (Nat.zero_le _) le_rfl
    ((S.path i j).getVert_zero.trans hu) ((S.path i j).getVert_length.trans hv)

private def mkChordEdge {W : Type*} {R : SimpleGraph W} {n : ℕ} (S : K33Subdiv R)
    (g : Fin n → W) (u v : Fin n) (Q : R.Walk (g u) (g v)) (hQ : Q.IsPath)
    (hav : ∀ i j z, z ∈ Q.support → z ∈ (S.path i j).support → z = g u ∨ z = g v) :
    SliceChordEdge S g u v :=
  { isChord := true, p1 := 0, p2 := 0, lo := 0, hi := 0,
    hlo_hi := fun h ↦ Bool.noConfusion h, hhi_L := fun h ↦ Bool.noConfusion h, walk := Q,
    isPath := hQ, supp_iff := fun h ↦ Bool.noConfusion h, end_eq := fun h ↦ Bool.noConfusion h,
    chord_av := fun _ ↦ hav }

private lemma K33Subdiv.isTopologicalMinor_of_sliceChord {W : Type*} {R : SimpleGraph W} {n : ℕ}
    {H : SimpleGraph (Fin n)} (S : K33Subdiv R) (g : Fin n → W) (hg : Function.Injective g)
    (hbr_range : ∀ w : Fin 3 ⊕ Fin 3, ∃ k : Fin n, S.f w = g k)
    (hg_spec : ∀ k : Fin n, (∃ w, g k = S.f w) ∨
      ∃ i j m, 0 < m ∧ m < (S.path i j).length ∧ g k = (S.path i j).getVert m)
    (E : ∀ u v : Fin n, u < v → H.Adj u v → SliceChordEdge S g u v)
    (hno_strict_mid : ∀ u v (hlt : u < v) (h : H.Adj u v),
      (E u v hlt h).isChord = false → ∀ i j m, 0 < m → m < (S.path i j).length →
        (∃ k, g k = (S.path i j).getVert m) →
        (i, j) = ((E u v hlt h).p1, (E u v hlt h).p2) →
        ¬ ((E u v hlt h).lo < m ∧ m < (E u v hlt h).hi))
    (hsame_p_ord : ∀ u₁ v₁ (hlt₁ : u₁ < v₁) (h₁ : H.Adj u₁ v₁)
      u₂ v₂ (hlt₂ : u₂ < v₂) (h₂ : H.Adj u₂ v₂), (u₁, v₁) ≠ (u₂, v₂) →
      (E u₁ v₁ hlt₁ h₁).isChord = false → (E u₂ v₂ hlt₂ h₂).isChord = false →
      ((E u₁ v₁ hlt₁ h₁).p1, (E u₁ v₁ hlt₁ h₁).p2) =
        ((E u₂ v₂ hlt₂ h₂).p1, (E u₂ v₂ hlt₂ h₂).p2) →
      (E u₁ v₁ hlt₁ h₁).hi ≤ (E u₂ v₂ hlt₂ h₂).lo ∨
        (E u₂ v₂ hlt₂ h₂).hi ≤ (E u₁ v₁ hlt₁ h₁).lo)
    (hchords_disj : ∀ u₁ v₁ (hlt₁ : u₁ < v₁) (h₁ : H.Adj u₁ v₁)
      u₂ v₂ (hlt₂ : u₂ < v₂) (h₂ : H.Adj u₂ v₂), (u₁, v₁) ≠ (u₂, v₂) →
      (E u₁ v₁ hlt₁ h₁).isChord = true → (E u₂ v₂ hlt₂ h₂).isChord = true →
      ∀ z, z ∈ (E u₁ v₁ hlt₁ h₁).walk.support → z ∈ (E u₂ v₂ hlt₂ h₂).walk.support → False) :
    IsTopologicalMinor H R := by
  have hg_in_some : ∀ k : Fin n, ∃ i j : Fin 3, g k ∈ (S.path i j).support := fun k ↦ by
    rcases hg_spec k with ⟨w | w, hgw⟩ | ⟨i, j, m, _, _, hgm⟩
    · exact ⟨w, 0, by rw [hgw]; exact Walk.start_mem_support _⟩
    · exact ⟨0, w, by rw [hgw]; exact Walk.end_mem_support _⟩
    · exact ⟨i, j, by rw [hgm]; exact (S.path i j).getVert_mem_support m⟩
  have hq_av : ∀ u v (hlt : u < v) (h : H.Adj u v) (k : Fin n),
      g k ∈ (E u v hlt h).walk.support → k = u ∨ k = v := by
    intro u v hlt h k hgk; let e := E u v hlt h
    by_cases hc : e.isChord = true
    · obtain ⟨i₀, j₀, hmem₀⟩ := hg_in_some k
      exact (e.chord_av hc i₀ j₀ (g k) hgk hmem₀).imp (fun h1 ↦ hg h1) (fun h2 ↦ hg h2)
    · have hcf : e.isChord = false := Bool.eq_false_iff.mpr hc
      have hmem_sl : g k ∈ (walkSlice (S.path e.p1 e.p2) e.lo e.hi (e.hlo_hi hcf)).support :=
        (e.supp_iff hcf (g k)).mp hgk
      have hend_or : g k = (S.path e.p1 e.p2).getVert e.lo ∨
          g k = (S.path e.p1 e.p2).getVert e.hi := by
        rcases hg_spec k with ⟨w, hgw⟩ | ⟨i, j, m, hm0, hmL, hgm⟩
        · rw [hgw, S.walkSlice_mem_branch_iff (e.hlo_hi hcf) (e.hhi_L hcf)] at hmem_sl
          rcases hmem_sl with ⟨hlo0, rfl⟩ | ⟨hhiL, rfl⟩
          · exact Or.inl (hgw.trans (hlo0 ▸ (S.path e.p1 e.p2).getVert_zero.symm))
          · exact Or.inr (hgw.trans (hhiL ▸ (S.path e.p1 e.p2).getVert_length.symm))
        · rw [hgm, S.walkSlice_mem_internal_iff (e.hlo_hi hcf) (e.hhi_L hcf) hm0 hmL] at hmem_sl
          obtain ⟨hp_eq, hlo_m, hm_hi⟩ := hmem_sl
          have hnm : ¬ (e.lo < m ∧ m < e.hi) :=
            hno_strict_mid u v hlt h hcf i j m hm0 hmL ⟨k, hgm⟩ hp_eq
          rcases Prod.mk.inj hp_eq with ⟨rfl, rfl⟩
          rcases (by omega : m = e.lo ∨ m = e.hi) with rfl | rfl <;>
            [exact Or.inl hgm; exact Or.inr hgm]
      rcases e.end_eq hcf with ⟨hu, hv⟩ | ⟨hv, hu⟩ <;> rcases hend_or with h1 | h1 <;>
        first | exact Or.inl (hg (h1.trans hu)) | exact Or.inr (hg (h1.trans hv))
  refine isTopologicalMinor_of_fin_lt g hg (fun u v hlt h ↦ (E u v hlt h).walk)
    (fun u v hlt h ↦ (E u v hlt h).isPath) hq_av
    (fun u₁ v₁ hlt₁ h₁ u₂ v₂ hlt₂ h₂ hne z hz₁ hz₂ ↦ ?_)
  suffices hex_k : ∃ k : Fin n, z = g k by
    obtain ⟨k, rfl⟩ := hex_k
    exact ⟨(hq_av u₁ v₁ hlt₁ h₁ k hz₁).imp (congrArg g) (congrArg g),
      (hq_av u₂ v₂ hlt₂ h₂ k hz₂).imp (congrArg g) (congrArg g)⟩
  let e₁ := E u₁ v₁ hlt₁ h₁; let e₂ := E u₂ v₂ hlt₂ h₂
  have hslice_in_P : ∀ {u v} (hlt : u < v) (h : H.Adj u v), (E u v hlt h).isChord = false →
      ∀ w ∈ (E u v hlt h).walk.support,
        w ∈ (S.path (E u v hlt h).p1 (E u v hlt h).p2).support := by
    intro u v hlt h hcf w hw
    obtain ⟨m, _, _, rfl⟩ := (mem_support_walkSlice_iff _ ((E u v hlt h).hlo_hi hcf)
      ((E u v hlt h).hhi_L hcf) w).mp (((E u v hlt h).supp_iff hcf w).mp hw)
    exact Walk.getVert_mem_support _ _
  by_cases hc₁ : e₁.isChord = true
  · by_cases hc₂ : e₂.isChord = true
    · exact (hchords_disj u₁ v₁ hlt₁ h₁ u₂ v₂ hlt₂ h₂ hne hc₁ hc₂ z hz₁ hz₂).elim
    · have hcf₂ : e₂.isChord = false := Bool.eq_false_iff.mpr hc₂
      exact (e₁.chord_av hc₁ e₂.p1 e₂.p2 z hz₁ (hslice_in_P hlt₂ h₂ hcf₂ z hz₂)).elim
        (fun h ↦ ⟨u₁, h⟩) (fun h ↦ ⟨v₁, h⟩)
  · have hcf₁ : e₁.isChord = false := Bool.eq_false_iff.mpr hc₁
    by_cases hc₂ : e₂.isChord = true
    · exact (e₂.chord_av hc₂ e₁.p1 e₁.p2 z hz₂ (hslice_in_P hlt₁ h₁ hcf₁ z hz₁)).elim
        (fun h ↦ ⟨u₂, h⟩) (fun h ↦ ⟨v₂, h⟩)
    · have hcf₂ : e₂.isChord = false := Bool.eq_false_iff.mpr hc₂
      by_cases hp : (e₁.p1, e₁.p2) = (e₂.p1, e₂.p2)
      · obtain ⟨k₁, hk₁_lo, hk₁_hi, hk₁_eq⟩ := (mem_support_walkSlice_iff _ (e₁.hlo_hi hcf₁)
          (e₁.hhi_L hcf₁) z).mp ((e₁.supp_iff hcf₁ z).mp hz₁)
        obtain ⟨k₂, hk₂_lo, hk₂_hi, hk₂_eq⟩ := (mem_support_walkSlice_iff _ (e₂.hlo_hi hcf₂)
          (e₂.hhi_L hcf₂) z).mp ((e₂.supp_iff hcf₂ z).mp hz₂)
        rcases Prod.mk.inj hp with ⟨hp1, hp2⟩
        have hk2_eq' : (S.path e₁.p1 e₁.p2).getVert k₂ = z := by rw [hp1, hp2]; exact hk₂_eq
        have hk2_L' : k₂ ≤ (S.path e₁.p1 e₁.p2).length := by
          rw [hp1, hp2]; exact hk₂_hi.trans (e₂.hhi_L hcf₂)
        have hk12 : k₁ = k₂ := path_getVert_inj (S.isPath e₁.p1 e₁.p2)
          (hk₁_hi.trans (e₁.hhi_L hcf₁)) hk2_L' (hk₁_eq.trans hk2_eq'.symm)
        rcases hsame_p_ord u₁ v₁ hlt₁ h₁ u₂ v₂ hlt₂ h₂ hne hcf₁ hcf₂ hp with
          (hle : e₁.hi ≤ e₂.lo) | (hle : e₂.hi ≤ e₁.lo)
        · have hz_hi : z = (S.path e₁.p1 e₁.p2).getVert e₁.hi :=
            hk₁_eq.symm.trans (by congr 1; omega)
          exact (e₁.end_eq hcf₁).elim (fun ⟨_, hv⟩ ↦ ⟨v₁, hz_hi.trans hv⟩)
            (fun ⟨_, hv⟩ ↦ ⟨u₁, hz_hi.trans hv⟩)
        · have hz_hi : z = (S.path e₂.p1 e₂.p2).getVert e₂.hi :=
            hk₂_eq.symm.trans (by congr 1; omega)
          exact (e₂.end_eq hcf₂).elim (fun ⟨_, hv⟩ ↦ ⟨v₂, hz_hi.trans hv⟩)
            (fun ⟨_, hv⟩ ↦ ⟨u₂, hz_hi.trans hv⟩)
      · obtain ⟨hbr | hbr, _⟩ := S.disj e₁.p1 e₁.p2 e₂.p1 e₂.p2 hp z
          (hslice_in_P hlt₁ h₁ hcf₁ z hz₁) (hslice_in_P hlt₂ h₂ hcf₂ z hz₂)
        · obtain ⟨k, hk⟩ := hbr_range (.inl e₁.p1); exact ⟨k, hbr.trans hk⟩
        · obtain ⟨k, hk⟩ := hbr_range (.inr e₁.p2); exact ⟨k, hbr.trans hk⟩

private def fin6ToSum (k : Fin 6) : Fin 3 ⊕ Fin 3 :=
  if h : k.val < 3 then .inl ⟨k.val, h⟩ else .inr ⟨k.val - 3, by omega⟩

private lemma fin6ToSum_bij : Function.Bijective fin6ToSum :=
  ⟨fun i j h ↦ by revert i j h; decide, fun w ↦ by revert w; decide⟩

private def k33ExtMap {W : Type*} {R : SimpleGraph W} {r : ℕ} (S : K33Subdiv R)
    (extra : Fin r → W) (k : Fin (6 + r)) : W :=
  if h : k.val < 6 then S.f (fin6ToSum ⟨k.val, h⟩) else extra ⟨k.val - 6, by omega⟩

private lemma k33ExtMap_props {W : Type*} {R : SimpleGraph W} {r : ℕ} (S : K33Subdiv R)
    (extra : Fin r → W) (hnb : ∀ t w, extra t ≠ S.f w) (hinj : Function.Injective extra) :
    Function.Injective (k33ExtMap S extra) ∧
    (∀ w : Fin 3 ⊕ Fin 3, ∃ k : Fin (6 + r), S.f w = k33ExtMap S extra k) ∧
    ∀ k : Fin (6 + r), (∃ w, k33ExtMap S extra k = S.f w) ∨
      ∃ t : Fin r, k.val = 6 + t.val ∧ k33ExtMap S extra k = extra t := by
  refine ⟨fun u v huv ↦ ?_, fun w ↦ ?_, fun k ↦ ?_⟩
  · dsimp only [k33ExtMap] at huv
    split_ifs at huv with hu hv hv
    · exact Fin.ext (Fin.mk.inj (fin6ToSum_bij.1 (S.hf huv)))
    · exact (hnb _ _ huv.symm).elim
    · exact (hnb _ _ huv).elim
    · have hr := Fin.mk.inj (hinj huv); exact Fin.ext (by omega)
  · obtain ⟨k6, rfl⟩ := fin6ToSum_bij.2 w
    exact ⟨⟨k6.val, by omega⟩, by simp [k33ExtMap, k6.isLt]⟩
  · by_cases hk : k.val < 6
    · exact Or.inl ⟨fin6ToSum ⟨k.val, hk⟩, by simp [k33ExtMap, hk]⟩
    · exact Or.inr ⟨⟨k.val - 6, by omega⟩, by dsimp; omega, by simp [k33ExtMap, hk]⟩

private def v8Tag (u v : Fin 8) : Fin 12 :=
  match u.val, v.val with
  | 0, 4 => 0 | 0, 5 => 1 | 0, 6 => 2 | 1, 3 => 3 | 1, 5 => 4 | 1, 7 => 5
  | 2, 3 => 6 | 2, 4 => 7 | 2, 5 => 8 | 3, 6 => 9 | 4, 7 => 10 | _, _ => 11
private def v8Endpoints : Fin 12 → Fin 8 × Fin 8
  | 0 => (0, 4) | 1 => (0, 5) | 2 => (0, 6) | 3 => (1, 3) | 4 => (1, 5) | 5 => (1, 7)
  | 6 => (2, 3) | 7 => (2, 4) | 8 => (2, 5) | 9 => (3, 6) | 10 => (4, 7) | 11 => (6, 7)
private lemma v8Tag_eq {u v : Fin 8} (hlt : u < v) (h : v8Graph.Adj u v) :
    u = (v8Endpoints (v8Tag u v)).1 ∧ v = (v8Endpoints (v8Tag u v)).2 := by
  change v8AdjBool u v = true at h; revert u v hlt h; decide
private def v8Meta (a b : ℕ) (L : Fin 3 → Fin 3 → ℕ) : Fin 12 → Bool × Fin 3 × Fin 3 × ℕ × ℕ
  | 0 => (false, 0, 1, 0, L 0 1) | 1 => (false, 0, 2, 0, L 0 2) | 2 => (false, 0, 0, 0, a)
  | 3 => (false, 1, 0, 0, L 1 0) | 4 => (false, 1, 2, 0, L 1 2) | 5 => (false, 1, 1, 0, b)
  | 6 => (false, 2, 0, 0, L 2 0) | 7 => (false, 2, 1, 0, L 2 1) | 8 => (false, 2, 2, 0, L 2 2)
  | 9 => (false, 0, 0, a, L 0 0) | 10 => (false, 1, 1, b, L 1 1) | 11 => (true, 0, 0, 0, 0)
private lemma v8Meta_no_mid {a b : ℕ} (L : Fin 3 → Fin 3 → ℕ) {t : Fin 12}
    (hcf : (v8Meta a b L t).1 = false) {i j : Fin 3} {m : ℕ}
    (hk : (i = 0 ∧ j = 0 ∧ m = a) ∨ (i = 1 ∧ j = 1 ∧ m = b))
    (hp : (i, j) = ((v8Meta a b L t).2.1, (v8Meta a b L t).2.2.1)) :
    ¬ ((v8Meta a b L t).2.2.2.1 < m ∧ m < (v8Meta a b L t).2.2.2.2) := by
  rcases hk with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> fin_cases t <;>
    dsimp only [v8Meta] at hcf hp ⊢ <;>
    first | exact Bool.noConfusion hcf | exact absurd hp (by decide) | omega
private lemma v8Meta_same_ord {a b : ℕ} (L : Fin 3 → Fin 3 → ℕ) {t₁ t₂ : Fin 12} (hne : t₁ ≠ t₂)
    (hcf₁ : (v8Meta a b L t₁).1 = false) (hcf₂ : (v8Meta a b L t₂).1 = false)
    (hp : ((v8Meta a b L t₁).2.1, (v8Meta a b L t₁).2.2.1) =
      ((v8Meta a b L t₂).2.1, (v8Meta a b L t₂).2.2.1)) :
    (v8Meta a b L t₁).2.2.2.2 ≤ (v8Meta a b L t₂).2.2.2.1 ∨
      (v8Meta a b L t₂).2.2.2.2 ≤ (v8Meta a b L t₁).2.2.2.1 := by
  fin_cases t₁ <;> fin_cases t₂ <;> dsimp only [v8Meta] at hcf₁ hcf₂ hp ⊢ <;>
    first | exact (hne rfl).elim | exact Bool.noConfusion hcf₁ | exact Bool.noConfusion hcf₂
          | exact absurd hp (by decide) | omega

/-- Cross-bridge realization: a path `Q` between `S.path 0 0` (at `a`) and `S.path 1 1` (at `b`)
internally avoiding all `9` subdivision paths yields `IsTopologicalMinor v8Graph R`. -/
theorem K33Subdiv.isTopologicalMinor_v8Graph {W : Type*} {R : SimpleGraph W}
    (S : K33Subdiv R) {a b : ℕ} (ha0 : 0 < a) (haL : a < (S.path 0 0).length)
    (hb0 : 0 < b) (hbL : b < (S.path 1 1).length)
    {Q : R.Walk ((S.path 0 0).getVert a) ((S.path 1 1).getVert b)} (hQ_path : Q.IsPath)
    (hQ_avoid : ∀ i j z, z ∈ Q.support → z ∈ (S.path i j).support →
      z = (S.path 0 0).getVert a ∨ z = (S.path 1 1).getVert b) :
    IsTopologicalMinor v8Graph R := by
  let extra : Fin 2 → W := ![(S.path 0 0).getVert a, (S.path 1 1).getVert b]
  have hex_nb : ∀ t w, extra t ≠ S.f w := fun t ↦ by
    fin_cases t <;> [exact S.internal_not_branch ha0 haL; exact S.internal_not_branch hb0 hbL]
  have hex_inj : Function.Injective extra := fun t₁ t₂ h ↦ by
    fin_cases t₁ <;> fin_cases t₂ <;> dsimp [extra] at h <;>
      first | rfl | exact (S.internal_ne_of_ne_pair (by decide) ha0 haL hbL.le h).elim
            | exact (S.internal_ne_of_ne_pair (by decide) ha0 haL hbL.le h.symm).elim
  let g : Fin 8 → W := k33ExtMap S extra
  obtain ⟨hg_inj, hbr_range, hg_cls⟩ := k33ExtMap_props S extra hex_nb hex_inj
  let L : Fin 3 → Fin 3 → ℕ := fun i j ↦ (S.path i j).length
  let v8E : ∀ t : Fin 12, SliceChordEdge S g (v8Endpoints t).1 (v8Endpoints t).2
    | 0 => mkFullSlice S g 0 4 0 1 rfl rfl | 1 => mkFullSlice S g 0 5 0 2 rfl rfl
    | 2 => mkFwdSlice S g 0 6 0 0 0 a (Nat.zero_le a) haL.le (S.path 0 0).getVert_zero rfl
    | 3 => mkFullSlice S g 1 3 1 0 rfl rfl | 4 => mkFullSlice S g 1 5 1 2 rfl rfl
    | 5 => mkFwdSlice S g 1 7 1 1 0 b (Nat.zero_le b) hbL.le (S.path 1 1).getVert_zero rfl
    | 6 => mkFullSlice S g 2 3 2 0 rfl rfl | 7 => mkFullSlice S g 2 4 2 1 rfl rfl
    | 8 => mkFullSlice S g 2 5 2 2 rfl rfl
    | 9 => mkRevSlice S g 3 6 0 0 a (L 0 0) haL.le le_rfl (S.path 0 0).getVert_length rfl
    | 10 => mkRevSlice S g 4 7 1 1 b (L 1 1) hbL.le le_rfl (S.path 1 1).getVert_length rfl
    | 11 => mkChordEdge S g 6 7 Q hQ_path hQ_avoid
  have hv8M : ∀ t : Fin 12,
      ((v8E t).isChord, (v8E t).p1, (v8E t).p2, (v8E t).lo, (v8E t).hi) = v8Meta a b L t :=
    fun t ↦ by fin_cases t <;> rfl
  have ht_ne : ∀ {u₁ v₁ u₂ v₂}, u₁ < v₁ → v8Graph.Adj u₁ v₁ →
      u₂ < v₂ → v8Graph.Adj u₂ v₂ →
      (u₁, v₁) ≠ (u₂, v₂) → v8Tag u₁ v₁ ≠ v8Tag u₂ v₂ :=
    fun h₁ ha₁ h₂ ha₂ hne ht ↦ hne (Prod.ext
      ((v8Tag_eq h₁ ha₁).1.trans (ht ▸ (v8Tag_eq h₂ ha₂).1.symm))
      ((v8Tag_eq h₁ ha₁).2.trans (ht ▸ (v8Tag_eq h₂ ha₂).2.symm)))
  let E : ∀ u v : Fin 8, u < v → v8Graph.Adj u v → SliceChordEdge S g u v := fun u v hlt h ↦
    (v8E (v8Tag u v)).castUV (v8Tag_eq hlt h).1 (v8Tag_eq hlt h).2
  refine S.isTopologicalMinor_of_sliceChord g hg_inj hbr_range (fun k ↦ ?_) E ?_ ?_ ?_
  · rcases hg_cls k with hbr | ⟨t, _, hgt⟩
    · exact Or.inl hbr
    · fin_cases t <;> [exact Or.inr ⟨0, 0, a, ha0, haL, hgt⟩;
        exact Or.inr ⟨1, 1, b, hb0, hbL, hgt⟩]
  · intro u v hlt h hcf i j m hm0 hmL ⟨k, hgk⟩ hp
    have hk_eq : (i = 0 ∧ j = 0 ∧ m = a) ∨ (i = 1 ∧ j = 1 ∧ m = b) := by
      rcases hg_cls k with ⟨w, hgw⟩ | ⟨t, _, hgt⟩
      · exact (S.internal_not_branch hm0 hmL w (hgk.symm.trans hgw)).elim
      · fin_cases t <;> dsimp [extra] at hgt
        · exact Or.inl (S.eq_of_internal_eq_internal hm0 hmL haL.le (hgk.symm.trans hgt))
        · exact Or.inr (S.eq_of_internal_eq_internal hm0 hmL hbL.le (hgk.symm.trans hgt))
    have hm := hv8M (v8Tag u v); dsimp only [E, SliceChordEdge.castUV] at hcf hp ⊢
    simpa only [← congrArg (fun x ↦ x.2.2.2.1) hm, ← congrArg (fun x ↦ x.2.2.2.2) hm] using
      v8Meta_no_mid L (congrArg Prod.fst hm ▸ hcf) hk_eq
        (hp.trans (Prod.ext (congrArg (fun x ↦ x.2.1) hm) (congrArg (fun x ↦ x.2.2.1) hm)))
  · intro u₁ v₁ hlt₁ h₁ u₂ v₂ hlt₂ h₂ hne hcf₁ hcf₂ hp
    have hm₁ := hv8M (v8Tag u₁ v₁); have hm₂ := hv8M (v8Tag u₂ v₂)
    dsimp only [E, SliceChordEdge.castUV] at hcf₁ hcf₂ hp ⊢
    have hord := v8Meta_same_ord L (ht_ne hlt₁ h₁ hlt₂ h₂ hne)
      (congrArg Prod.fst hm₁ ▸ hcf₁) (congrArg Prod.fst hm₂ ▸ hcf₂)
      ((Prod.ext (congrArg (fun x ↦ x.2.1) hm₁).symm (congrArg (fun x ↦ x.2.2.1) hm₁).symm).trans
        (hp.trans (Prod.ext (congrArg (fun x ↦ x.2.1) hm₂) (congrArg (fun x ↦ x.2.2.1) hm₂))))
    simpa only [← congrArg (fun x ↦ x.2.2.2.1) hm₁, ← congrArg (fun x ↦ x.2.2.2.2) hm₁,
      ← congrArg (fun x ↦ x.2.2.2.1) hm₂, ← congrArg (fun x ↦ x.2.2.2.2) hm₂] using hord
  · intro u₁ v₁ hlt₁ h₁ u₂ v₂ hlt₂ h₂ hne hc₁ hc₂
    have hc₁' : (v8Meta a b L (v8Tag u₁ v₁)).1 = true :=
      (congrArg Prod.fst (hv8M (v8Tag u₁ v₁))).symm.trans hc₁
    have hc₂' : (v8Meta a b L (v8Tag u₂ v₂)).1 = true :=
      (congrArg Prod.fst (hv8M (v8Tag u₂ v₂))).symm.trans hc₂
    have hne' := ht_ne hlt₁ h₁ hlt₂ h₂ hne
    generalize v8Tag u₁ v₁ = t₁ at hc₁' hne'; generalize v8Tag u₂ v₂ = t₂ at hc₂' hne'
    exfalso; fin_cases t₁ <;> fin_cases t₂ <;> dsimp [v8Meta] at hc₁' hc₂' <;>
      first | exact hne' rfl | exact Bool.noConfusion hc₁' | exact Bool.noConfusion hc₂'

private def tenTag (u v : Fin 10) : Fin 15 :=
  match u.val, v.val with
  | 0, 5 => 0 | 0, 6 => 1 | 0, 8 => 2 | 1, 4 => 3 | 1, 5 => 4 | 1, 9 => 5
  | 2, 3 => 6 | 2, 4 => 7 | 2, 5 => 8 | 3, 7 => 9 | 3, 9 => 10 | 4, 8 => 11
  | 6, 7 => 12 | 6, 9 => 13 | _, _ => 14

private def tenEndpoints : Fin 15 → Fin 10 × Fin 10
  | 0 => (0, 5) | 1 => (0, 6) | 2 => (0, 8) | 3 => (1, 4) | 4 => (1, 5) | 5 => (1, 9)
  | 6 => (2, 3) | 7 => (2, 4) | 8 => (2, 5) | 9 => (3, 7) | 10 => (3, 9) | 11 => (4, 8)
  | 12 => (6, 7) | 13 => (6, 9) | 14 => (7, 8)

private lemma tenTag_eq {u v : Fin 10} (hlt : u < v) (h : interlaceTenGraph.Adj u v) :
    u = (tenEndpoints (tenTag u v)).1 ∧ v = (tenEndpoints (tenTag u v)).2 := by
  change interlaceTenAdjBool u v = true at h; revert u v hlt h; decide

private def tenMeta (y x b c : ℕ) (L : Fin 3 → Fin 3 → ℕ) :
    Fin 15 → Bool × Fin 3 × Fin 3 × ℕ × ℕ
  | 0 => (false, 0, 2, 0, L 0 2) | 1 => (false, 0, 0, 0, y) | 2 => (false, 0, 1, 0, b)
  | 3 => (false, 1, 1, 0, L 1 1) | 4 => (false, 1, 2, 0, L 1 2) | 5 => (false, 1, 0, 0, c)
  | 6 => (false, 2, 0, 0, L 2 0) | 7 => (false, 2, 1, 0, L 2 1) | 8 => (false, 2, 2, 0, L 2 2)
  | 9 => (false, 0, 0, x, L 0 0) | 10 => (false, 1, 0, c, L 1 0) | 11 => (false, 0, 1, b, L 0 1)
  | 12 => (false, 0, 0, y, x) | 13 => (true, 0, 0, 0, 0) | 14 => (true, 0, 0, 0, 0)

private lemma tenMeta_no_mid {y x b c : ℕ} (hyx : y < x) (L : Fin 3 → Fin 3 → ℕ) {t : Fin 15}
    (hcf : (tenMeta y x b c L t).1 = false) {i j : Fin 3} {m : ℕ}
    (hk : (i = 0 ∧ j = 0 ∧ (m = y ∨ m = x)) ∨ (i = 0 ∧ j = 1 ∧ m = b) ∨ (i = 1 ∧ j = 0 ∧ m = c))
    (hp : (i, j) = ((tenMeta y x b c L t).2.1, (tenMeta y x b c L t).2.2.1)) :
    ¬ ((tenMeta y x b c L t).2.2.2.1 < m ∧ m < (tenMeta y x b c L t).2.2.2.2) := by
  rcases hk with ⟨rfl, rfl, rfl | rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> fin_cases t <;>
    dsimp only [tenMeta] at hcf hp ⊢ <;>
    first | exact Bool.noConfusion hcf | exact absurd hp (by decide) | omega

private lemma tenMeta_same_ord {y x b c : ℕ} (hyx : y < x) (L : Fin 3 → Fin 3 → ℕ)
    {t₁ t₂ : Fin 15} (hne : t₁ ≠ t₂)
    (hcf₁ : (tenMeta y x b c L t₁).1 = false) (hcf₂ : (tenMeta y x b c L t₂).1 = false)
    (hp : ((tenMeta y x b c L t₁).2.1, (tenMeta y x b c L t₁).2.2.1) =
      ((tenMeta y x b c L t₂).2.1, (tenMeta y x b c L t₂).2.2.1)) :
    (tenMeta y x b c L t₁).2.2.2.2 ≤ (tenMeta y x b c L t₂).2.2.2.1 ∨
      (tenMeta y x b c L t₂).2.2.2.2 ≤ (tenMeta y x b c L t₁).2.2.2.1 := by
  fin_cases t₁ <;> fin_cases t₂ <;> dsimp only [tenMeta] at hcf₁ hcf₂ hp ⊢ <;>
    first | exact (hne rfl).elim | exact Bool.noConfusion hcf₁ | exact Bool.noConfusion hcf₂
          | exact absurd hp (by decide) | omega

/-- Interlacing two-bridge realization yielding `IsTopologicalMinor interlaceTenGraph R`. -/
theorem K33Subdiv.isTopologicalMinor_interlaceTenGraph {W : Type*} {R : SimpleGraph W}
    (S : K33Subdiv R) {y x b c : ℕ}
    (hy0 : 0 < y) (hyx : y < x) (hxL : x < (S.path 0 0).length)
    (hb0 : 0 < b) (hbL : b < (S.path 0 1).length) (hc0 : 0 < c) (hcL : c < (S.path 1 0).length)
    {Qv : R.Walk ((S.path 0 0).getVert y) ((S.path 1 0).getVert c)} (hQv_path : Qv.IsPath)
    {Qu : R.Walk ((S.path 0 0).getVert x) ((S.path 0 1).getVert b)} (hQu_path : Qu.IsPath)
    (hQv_avoid : ∀ i j z, z ∈ Qv.support → z ∈ (S.path i j).support →
      z = (S.path 0 0).getVert y ∨ z = (S.path 1 0).getVert c)
    (hQu_avoid : ∀ i j z, z ∈ Qu.support → z ∈ (S.path i j).support →
      z = (S.path 0 0).getVert x ∨ z = (S.path 0 1).getVert b)
    (hQvu_disj : ∀ z, z ∈ Qv.support → z ∈ Qu.support → False) :
    IsTopologicalMinor interlaceTenGraph R := by
  have hyL : y < (S.path 0 0).length := hyx.trans hxL
  have hx0 : 0 < x := hy0.trans hyx
  let extra : Fin 4 → W :=
    ![(S.path 0 0).getVert y, (S.path 0 0).getVert x, (S.path 0 1).getVert b,
      (S.path 1 0).getVert c]
  have hex_nb : ∀ t w, extra t ≠ S.f w := fun t w ↦ by
    fin_cases t <;> [exact S.internal_not_branch hy0 hyL w; exact S.internal_not_branch hx0 hxL w;
      exact S.internal_not_branch hb0 hbL w; exact S.internal_not_branch hc0 hcL w]
  have hex_inj : Function.Injective extra := fun t₁ t₂ h ↦ by
    fin_cases t₁ <;> fin_cases t₂ <;> dsimp [extra] at h <;>
      first | rfl
            | (have := path_getVert_inj (S.isPath 0 0) (by omega) (by omega) h; omega)
            | exact (S.internal_ne_of_ne_pair (by decide) (by omega) (by omega) (by omega) h).elim
  let g : Fin 10 → W := k33ExtMap S extra
  obtain ⟨hg_inj, hbr_range, hg_cls⟩ := k33ExtMap_props S extra hex_nb hex_inj
  let L : Fin 3 → Fin 3 → ℕ := fun i j ↦ (S.path i j).length
  let tenE : ∀ t : Fin 15, SliceChordEdge S g (tenEndpoints t).1 (tenEndpoints t).2
    | 0 => mkFullSlice S g 0 5 0 2 rfl rfl
    | 1 => mkFwdSlice S g 0 6 0 0 0 y (Nat.zero_le y) hyL.le (S.path 0 0).getVert_zero rfl
    | 2 => mkFwdSlice S g 0 8 0 1 0 b (Nat.zero_le b) hbL.le (S.path 0 1).getVert_zero rfl
    | 3 => mkFullSlice S g 1 4 1 1 rfl rfl | 4 => mkFullSlice S g 1 5 1 2 rfl rfl
    | 5 => mkFwdSlice S g 1 9 1 0 0 c (Nat.zero_le c) hcL.le (S.path 1 0).getVert_zero rfl
    | 6 => mkFullSlice S g 2 3 2 0 rfl rfl | 7 => mkFullSlice S g 2 4 2 1 rfl rfl
    | 8 => mkFullSlice S g 2 5 2 2 rfl rfl
    | 9 => mkRevSlice S g 3 7 0 0 x (L 0 0) hxL.le le_rfl (S.path 0 0).getVert_length rfl
    | 10 => mkRevSlice S g 3 9 1 0 c (L 1 0) hcL.le le_rfl (S.path 1 0).getVert_length rfl
    | 11 => mkRevSlice S g 4 8 0 1 b (L 0 1) hbL.le le_rfl (S.path 0 1).getVert_length rfl
    | 12 => mkFwdSlice S g 6 7 0 0 y x hyx.le hxL.le rfl rfl
    | 13 => mkChordEdge S g 6 9 Qv hQv_path hQv_avoid
    | 14 => mkChordEdge S g 7 8 Qu hQu_path hQu_avoid
  have htenM : ∀ t : Fin 15,
      ((tenE t).isChord, (tenE t).p1, (tenE t).p2, (tenE t).lo, (tenE t).hi) =
        tenMeta y x b c L t := fun t ↦ by fin_cases t <;> rfl
  have ht_ne : ∀ {u₁ v₁ u₂ v₂}, u₁ < v₁ → interlaceTenGraph.Adj u₁ v₁ →
      u₂ < v₂ → interlaceTenGraph.Adj u₂ v₂ →
      (u₁, v₁) ≠ (u₂, v₂) → tenTag u₁ v₁ ≠ tenTag u₂ v₂ :=
    fun h₁ ha₁ h₂ ha₂ hne ht ↦ hne (Prod.ext
      ((tenTag_eq h₁ ha₁).1.trans (ht ▸ (tenTag_eq h₂ ha₂).1.symm))
      ((tenTag_eq h₁ ha₁).2.trans (ht ▸ (tenTag_eq h₂ ha₂).2.symm)))
  let E : ∀ u v : Fin 10, u < v → interlaceTenGraph.Adj u v → SliceChordEdge S g u v :=
    fun u v hlt h ↦ (tenE (tenTag u v)).castUV (tenTag_eq hlt h).1 (tenTag_eq hlt h).2
  refine S.isTopologicalMinor_of_sliceChord g hg_inj hbr_range (fun k ↦ ?_) E ?_ ?_ ?_
  · rcases hg_cls k with hbr | ⟨t, _, hgt⟩
    · exact Or.inl hbr
    · fin_cases t
      · exact Or.inr ⟨0, 0, y, hy0, hyL, hgt⟩
      · exact Or.inr ⟨0, 0, x, hx0, hxL, hgt⟩
      · exact Or.inr ⟨0, 1, b, hb0, hbL, hgt⟩
      · exact Or.inr ⟨1, 0, c, hc0, hcL, hgt⟩
  · intro u v hlt h hcf i j m hm0 hmL ⟨k, hgk⟩ hp
    have hk_eq : (i = 0 ∧ j = 0 ∧ (m = y ∨ m = x)) ∨
        (i = 0 ∧ j = 1 ∧ m = b) ∨ (i = 1 ∧ j = 0 ∧ m = c) := by
      rcases hg_cls k with ⟨w, hgw⟩ | ⟨t, _, hgt⟩
      · exact (S.internal_not_branch hm0 hmL w (hgk.symm.trans hgw)).elim
      · fin_cases t <;> dsimp [extra] at hgt
        · obtain ⟨hi, hj, hm⟩ := S.eq_of_internal_eq_internal hm0 hmL hyL.le (hgk.symm.trans hgt)
          exact Or.inl ⟨hi, hj, Or.inl hm⟩
        · obtain ⟨hi, hj, hm⟩ := S.eq_of_internal_eq_internal hm0 hmL hxL.le (hgk.symm.trans hgt)
          exact Or.inl ⟨hi, hj, Or.inr hm⟩
        · exact Or.inr (Or.inl (S.eq_of_internal_eq_internal hm0 hmL hbL.le (hgk.symm.trans hgt)))
        · exact Or.inr (Or.inr (S.eq_of_internal_eq_internal hm0 hmL hcL.le (hgk.symm.trans hgt)))
    have hm := htenM (tenTag u v); dsimp only [E, SliceChordEdge.castUV] at hcf hp ⊢
    simpa only [← congrArg (fun x ↦ x.2.2.2.1) hm, ← congrArg (fun x ↦ x.2.2.2.2) hm] using
      tenMeta_no_mid hyx L (congrArg Prod.fst hm ▸ hcf) hk_eq
        (hp.trans (Prod.ext (congrArg (fun x ↦ x.2.1) hm) (congrArg (fun x ↦ x.2.2.1) hm)))
  · intro u₁ v₁ hlt₁ h₁ u₂ v₂ hlt₂ h₂ hne hcf₁ hcf₂ hp
    have hm₁ := htenM (tenTag u₁ v₁); have hm₂ := htenM (tenTag u₂ v₂)
    dsimp only [E, SliceChordEdge.castUV] at hcf₁ hcf₂ hp ⊢
    have hord := tenMeta_same_ord hyx L (ht_ne hlt₁ h₁ hlt₂ h₂ hne)
      (congrArg Prod.fst hm₁ ▸ hcf₁) (congrArg Prod.fst hm₂ ▸ hcf₂)
      ((Prod.ext (congrArg (fun x ↦ x.2.1) hm₁).symm (congrArg (fun x ↦ x.2.2.1) hm₁).symm).trans
        (hp.trans (Prod.ext (congrArg (fun x ↦ x.2.1) hm₂) (congrArg (fun x ↦ x.2.2.1) hm₂))))
    simpa only [← congrArg (fun x ↦ x.2.2.2.1) hm₁, ← congrArg (fun x ↦ x.2.2.2.2) hm₁,
      ← congrArg (fun x ↦ x.2.2.2.1) hm₂, ← congrArg (fun x ↦ x.2.2.2.2) hm₂] using hord
  · intro u₁ v₁ hlt₁ h₁ u₂ v₂ hlt₂ h₂ hne hc₁ hc₂ z hz₁ hz₂
    change z ∈ ((tenE (tenTag u₁ v₁)).walk.copy _ _).support at hz₁
    change z ∈ ((tenE (tenTag u₂ v₂)).walk.copy _ _).support at hz₂
    rw [Walk.support_copy] at hz₁ hz₂
    have hc₁' : (tenMeta y x b c L (tenTag u₁ v₁)).1 = true :=
      (congrArg Prod.fst (htenM (tenTag u₁ v₁))).symm.trans hc₁
    have hc₂' : (tenMeta y x b c L (tenTag u₂ v₂)).1 = true :=
      (congrArg Prod.fst (htenM (tenTag u₂ v₂))).symm.trans hc₂
    have hne' := ht_ne hlt₁ h₁ hlt₂ h₂ hne
    generalize tenTag u₁ v₁ = t₁ at hc₁' hne' hz₁; generalize tenTag u₂ v₂ = t₂ at hc₂' hne' hz₂
    have ht12 : (t₁ = 13 ∧ t₂ = 14) ∨ (t₁ = 14 ∧ t₂ = 13) := by
      fin_cases t₁ <;> fin_cases t₂ <;> dsimp [tenMeta] at hc₁' hc₂' <;>
        first | exact (hne' rfl).elim | exact Bool.noConfusion hc₁' | exact Bool.noConfusion hc₂'
              | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩
    rcases ht12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> dsimp only [tenE, mkChordEdge] at hz₁ hz₂
    · exact hQvu_disj z hz₁ hz₂
    · exact hQvu_disj z hz₂ hz₁

private def K33Subdiv.replaceZeroZero {W : Type*} {R : SimpleGraph W} (S : K33Subdiv R)
    (P₀ : R.Walk (S.f (.inl 0)) (S.f (.inr 0))) (hP₀ : P₀.IsPath)
    (hP₀_other : ∀ i j, (i, j) ≠ (0, 0) → ∀ z ∈ P₀.support, z ∈ (S.path i j).support →
      (z = S.f (.inl 0) ∨ z = S.f (.inr 0)) ∧ (z = S.f (.inl i) ∨ z = S.f (.inr j))) :
    K33Subdiv R where
  f := S.f
  hf := S.hf
  path i j := if h : i = 0 ∧ j = 0 then h.1 ▸ h.2 ▸ P₀ else S.path i j
  isPath i j := by
    by_cases h : i = 0 ∧ j = 0
    · rcases h with ⟨rfl, rfl⟩; simpa using hP₀
    · simp only [h, ↓reduceDIte]; exact S.isPath i j
  avoid i j w hw := by
    by_cases h : i = 0 ∧ j = 0
    · rcases h with ⟨rfl, rfl⟩
      have hw' : S.f w ∈ P₀.support := by simpa using hw
      rcases w with k | k <;> by_cases hk : k = 0
      · exact Or.inl (congrArg Sum.inl hk)
      · obtain ⟨h0 | h0, _⟩ := hP₀_other k 0 (fun hp ↦ hk (Prod.mk.inj hp).1) _
          hw' (Walk.start_mem_support _)
        · exact (hk (Sum.inl.inj (S.hf h0))).elim
        · exact (Sum.inl_ne_inr (S.hf h0)).elim
      · exact Or.inr (congrArg Sum.inr hk)
      · obtain ⟨h0 | h0, _⟩ := hP₀_other 0 k (fun hp ↦ hk (Prod.mk.inj hp).2) _
          hw' (Walk.end_mem_support _)
        · exact (Sum.inr_ne_inl (S.hf h0)).elim
        · exact (hk (Sum.inr.inj (S.hf h0))).elim
    · simp only [h, ↓reduceDIte] at hw; exact S.avoid i j w hw
  disj i₁ j₁ i₂ j₂ hne z hz₁ hz₂ := by
    by_cases h1 : i₁ = 0 ∧ j₁ = 0
    · rcases h1 with ⟨rfl, rfl⟩
      have h2 : ¬ (i₂ = 0 ∧ j₂ = 0) := fun ⟨hi, hj⟩ ↦ hne (Prod.ext hi.symm hj.symm)
      simp only [h2, ↓reduceDIte] at hz₂
      exact hP₀_other i₂ j₂ hne.symm z (by simpa using hz₁) hz₂
    · simp only [h1, ↓reduceDIte] at hz₁
      by_cases h2 : i₂ = 0 ∧ j₂ = 0
      · rcases h2 with ⟨rfl, rfl⟩
        exact (hP₀_other i₁ j₁ hne z (by simpa using hz₂) hz₁).symm
      · simp only [h2, ↓reduceDIte] at hz₂; exact S.disj i₁ j₁ i₂ j₂ hne z hz₁ hz₂

private def K33Subdiv.rerouteArch {W : Type*} {R : SimpleGraph W} (S : K33Subdiv R)
    {p q : ℕ} (_hp0 : 0 < p) (hpq : p < q) (hqL : q < (S.path 0 0).length)
    (Q : R.Walk ((S.path 0 0).getVert p) ((S.path 0 0).getVert q)) (hQ : Q.IsPath)
    (hQ_av : ∀ i j z, z ∈ Q.support → z ∈ (S.path i j).support →
      z = (S.path 0 0).getVert p ∨ z = (S.path 0 0).getVert q) : K33Subdiv R :=
  S.replaceZeroZero
    (((walkSlice (S.path 0 0) 0 p (Nat.zero_le p)).append
      (Q.append (walkSlice (S.path 0 0) q (S.path 0 0).length hqL.le))).copy
      (S.path 0 0).getVert_zero (S.path 0 0).getVert_length)
    (by
      rw [Walk.isPath_copy]
      have hQR : (Q.append (walkSlice (S.path 0 0) q (S.path 0 0).length hqL.le)).IsPath := by
        refine isPath_append_of_inter hQ (isPath_walkSlice (S.isPath 0 0) hqL.le le_rfl)
          fun z h1 h2 ↦ ?_
        obtain ⟨k, _, hkL, rfl⟩ := (mem_support_walkSlice_iff _ hqL.le le_rfl z).mp h2
        rcases hQ_av 0 0 _ h1 ((S.path 0 0).getVert_mem_support k) with heq | heq
        · have := path_getVert_inj (S.isPath 0 0) hkL (hpq.trans hqL).le heq; omega
        · exact heq
      refine isPath_append_of_inter
        (isPath_walkSlice (S.isPath 0 0) (Nat.zero_le p) (hpq.trans hqL).le) hQR fun z h1 h2 ↦ ?_
      obtain ⟨k, _, hkp, rfl⟩ := (mem_support_walkSlice_iff _ (Nat.zero_le p)
        (hpq.trans hqL).le z).mp h1
      rcases walk_mem_support_append_iff.mp h2 with hQ' | hR'
      · rcases hQ_av 0 0 _ hQ' ((S.path 0 0).getVert_mem_support k) with heq | heq
        · exact heq
        · have := path_getVert_inj (S.isPath 0 0) (by omega) hqL.le heq; omega
      · obtain ⟨k₂, _, hk₂L, heq⟩ := (mem_support_walkSlice_iff _ hqL.le le_rfl _).mp hR'
        have := path_getVert_inj (S.isPath 0 0) hk₂L (by omega) heq; omega)
    (fun i j hij z hzP hzS ↦ by
      rw [Walk.support_copy] at hzP
      have hz00 : z ∈ (S.path 0 0).support := by
        rcases walk_mem_support_append_iff.mp hzP with hzL | hzQR
        · obtain ⟨k, _, _, rfl⟩ := (mem_support_walkSlice_iff _ (Nat.zero_le p)
            (hpq.trans hqL).le z).mp hzL; exact Walk.getVert_mem_support _ _
        · rcases walk_mem_support_append_iff.mp hzQR with hzQ | hzR
          · rcases hQ_av i j z hzQ hzS with rfl | rfl <;> exact Walk.getVert_mem_support _ _
          · obtain ⟨k, _, _, rfl⟩ := (mem_support_walkSlice_iff _ hqL.le le_rfl z).mp hzR
            exact Walk.getVert_mem_support _ _
      exact S.disj 0 0 i j hij.symm z hz00 hzS)

private lemma K33Subdiv.rerouteArch_other {W : Type*} {R : SimpleGraph W} (S : K33Subdiv R)
    {p q : ℕ} (hp0 : 0 < p) (hpq : p < q) (hqL : q < (S.path 0 0).length)
    (Q : R.Walk ((S.path 0 0).getVert p) ((S.path 0 0).getVert q)) (hQ : Q.IsPath)
    (hQ_av : ∀ i j z, z ∈ Q.support → z ∈ (S.path i j).support →
      z = (S.path 0 0).getVert p ∨ z = (S.path 0 0).getVert q)
    {i j : Fin 3} (hij : ¬ (i = 0 ∧ j = 0)) :
    ((S.rerouteArch hp0 hpq hqL Q hQ hQ_av).path i j).length = (S.path i j).length ∧
    (∀ k, ((S.rerouteArch hp0 hpq hqL Q hQ hQ_av).path i j).getVert k =
      (S.path i j).getVert k) ∧
    ((S.rerouteArch hp0 hpq hqL Q hQ hQ_av).path i j).support = (S.path i j).support := by
  simp [K33Subdiv.rerouteArch, K33Subdiv.replaceZeroZero, hij]
private lemma K33Subdiv.rerouteArch_length {W : Type*} {R : SimpleGraph W} (S : K33Subdiv R)
    {p q : ℕ} (hp0 : 0 < p) (hpq : p < q) (hqL : q < (S.path 0 0).length)
    (Q : R.Walk ((S.path 0 0).getVert p) ((S.path 0 0).getVert q)) (hQ : Q.IsPath)
    (hQ_av : ∀ i j z, z ∈ Q.support → z ∈ (S.path i j).support →
      z = (S.path 0 0).getVert p ∨ z = (S.path 0 0).getVert q) :
    ((S.rerouteArch hp0 hpq hqL Q hQ hQ_av).path 0 0).length =
      p + Q.length + ((S.path 0 0).length - q) := by
  simp only [K33Subdiv.rerouteArch, K33Subdiv.replaceZeroZero, and_self, ↓reduceDIte,
    Walk.length_copy, Walk.length_append,
    length_walkSlice (S.path 0 0) (Nat.zero_le p) (hpq.trans hqL).le,
    length_walkSlice (S.path 0 0) hqL.le le_rfl]; omega
private lemma K33Subdiv.rerouteArch_getVert_shift {W : Type*} {R : SimpleGraph W} (S : K33Subdiv R)
    {p q : ℕ} (hp0 : 0 < p) (hpq : p < q) (hqL : q < (S.path 0 0).length)
    (Q : R.Walk ((S.path 0 0).getVert p) ((S.path 0 0).getVert q)) (hQ : Q.IsPath)
    (hQ_av : ∀ i j z, z ∈ Q.support → z ∈ (S.path i j).support →
      z = (S.path 0 0).getVert p ∨ z = (S.path 0 0).getVert q)
    {idx : ℕ} (hq_le : q ≤ idx) (hidx_le : idx ≤ (S.path 0 0).length) :
    ((S.rerouteArch hp0 hpq hqL Q hQ hQ_av).path 0 0).getVert (p + Q.length + (idx - q)) =
      (S.path 0 0).getVert idx := by
  simp only [K33Subdiv.rerouteArch, K33Subdiv.replaceZeroZero, and_self, ↓reduceDIte,
    Walk.getVert_copy]
  have hlenL := length_walkSlice (S.path 0 0) (Nat.zero_le p) (hpq.trans hqL).le
  rw [walk_getVert_append_right _ _ (by omega),
    show p + Q.length + (idx - q) - (walkSlice (S.path 0 0) 0 p (Nat.zero_le p)).length =
      Q.length + (idx - q) by omega,
    walk_getVert_append_right _ _ (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
  exact (getVert_walkSlice (S.path 0 0) hqL.le le_rfl (by omega)).trans (by congr 1; omega)
private lemma K33Subdiv.rerouteArch_mem_cases {W : Type*} {R : SimpleGraph W} (S : K33Subdiv R)
    {p q : ℕ} (hp0 : 0 < p) (hpq : p < q) (hqL : q < (S.path 0 0).length)
    (Q : R.Walk ((S.path 0 0).getVert p) ((S.path 0 0).getVert q)) (hQ : Q.IsPath)
    (hQ_av : ∀ i j z, z ∈ Q.support → z ∈ (S.path i j).support →
      z = (S.path 0 0).getVert p ∨ z = (S.path 0 0).getVert q)
    {z : W} (hz : z ∈ ((S.rerouteArch hp0 hpq hqL Q hQ hQ_av).path 0 0).support) :
    (∃ k ≤ p, z = (S.path 0 0).getVert k) ∨ z ∈ Q.support ∨
      ∃ k, q ≤ k ∧ k ≤ (S.path 0 0).length ∧ z = (S.path 0 0).getVert k := by
  simp only [K33Subdiv.rerouteArch, K33Subdiv.replaceZeroZero, and_self, ↓reduceDIte,
    Walk.support_copy] at hz
  rcases walk_mem_support_append_iff.mp hz with hzL | hzQR
  · obtain ⟨k, _, hkp, rfl⟩ := (mem_support_walkSlice_iff _ (Nat.zero_le p)
      (hpq.trans hqL).le z).mp hzL; exact Or.inl ⟨k, hkp, rfl⟩
  · exact (walk_mem_support_append_iff.mp hzQR).elim (Or.inr ∘ Or.inl) fun hzR ↦ by
      obtain ⟨k, hkq, hkL, rfl⟩ := (mem_support_walkSlice_iff _ hqL.le le_rfl z).mp hzR
      exact Or.inr (Or.inr ⟨k, hkq, hkL, rfl⟩)

/-- Index-ordering invariant for an alternating `m`-arch chain along a subdivided path. -/
abbrev ArchChainProp (L0 x y : ℕ) : ∀ m : ℕ, (Fin m → ℕ) → (Fin m → ℕ) → Prop
  | 0, _, _ => y < x
  | m' + 1, pIdx, qIdx =>
    0 < pIdx 0 ∧ pIdx 0 < x ∧ y < qIdx ⟨m', Nat.lt_succ_self m'⟩ ∧
      qIdx ⟨m', Nat.lt_succ_self m'⟩ < L0 ∧
      (∀ r : Fin m', pIdx ⟨r.val + 1, Nat.add_lt_add_right r.isLt 1⟩ <
        qIdx ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩) ∧
      (m' = 0 → x < y) ∧
      (∀ hpos : 0 < m', x < pIdx ⟨1, Nat.succ_lt_succ hpos⟩ ∧ qIdx ⟨m' - 1, by omega⟩ < y) ∧
      ∀ (r₁ r₂ : Fin (m' + 1)), r₁.val + 2 ≤ r₂.val → qIdx r₁ < pIdx r₂

private def ArchChainStmt {W : Type*} (R : SimpleGraph W) (m : ℕ) : Prop :=
  ∀ (S : K33Subdiv R) {b c : ℕ}, 0 < b → b < (S.path 0 1).length →
    0 < c → c < (S.path 1 0).length → ∀ {x y : ℕ}, 0 < x → x < (S.path 0 0).length →
    0 < y → y < (S.path 0 0).length →
    ∀ {Qu : R.Walk ((S.path 0 0).getVert x) ((S.path 0 1).getVert b)}, Qu.IsPath →
    ∀ {Qv : R.Walk ((S.path 0 0).getVert y) ((S.path 1 0).getVert c)}, Qv.IsPath →
    (∀ i j z, z ∈ Qu.support → z ∈ (S.path i j).support →
      z = (S.path 0 0).getVert x ∨ z = (S.path 0 1).getVert b) →
    (∀ i j z, z ∈ Qv.support → z ∈ (S.path i j).support →
      z = (S.path 0 0).getVert y ∨ z = (S.path 1 0).getVert c) →
    (∀ z, z ∈ Qv.support → z ∈ Qu.support → False) →
    ∀ (pIdx qIdx : Fin m → ℕ), ArchChainProp (S.path 0 0).length x y m pIdx qIdx →
    ∀ (Qa : ∀ r : Fin m, R.Walk ((S.path 0 0).getVert (pIdx r)) ((S.path 0 0).getVert (qIdx r))),
    (∀ r, (Qa r).IsPath) →
    (∀ r i j z, z ∈ (Qa r).support → z ∈ (S.path i j).support →
      z = (S.path 0 0).getVert (pIdx r) ∨ z = (S.path 0 0).getVert (qIdx r)) →
    (∀ r₁ r₂, r₁ ≠ r₂ → ∀ z, z ∈ (Qa r₁).support → z ∈ (Qa r₂).support → False) →
    (∀ r z, z ∈ (Qa r).support → z ∈ Qu.support → False) →
    (∀ r z, z ∈ (Qa r).support → z ∈ Qv.support → False) →
    IsMinor k33PlusV R.lineGraph

private lemma archChainStmt_one {W : Type*} {R : SimpleGraph W} : ArchChainStmt R 1 := by
  intro S b c hb0 hbL hc0 hcL x y hx0 hxL hy0 hyL Qu hQu Qv hQv hQu_av hQv_av hQvu_disj
    pIdx qIdx hch Qa hQa_path hQa_av _ hQa_Qu hQa_Qv
  obtain ⟨hp0, hpx, hyq, hqL, _, hxy_fn, _, _⟩ := hch
  have hxy : x < y := hxy_fn rfl
  have hq0_eq : qIdx ⟨0, Nat.lt_succ_self 0⟩ = qIdx 0 := rfl
  rw [hq0_eq] at hyq hqL
  have hpq0 : pIdx 0 < qIdx 0 := by omega
  let SR := S.rerouteArch hp0 hpq0 hqL (Qa 0) (hQa_path 0) (hQa_av 0)
  let S' := SR.permute (Equiv.refl _) (Equiv.swap 0 1)
  have hP00 := SR.permute_path_props (Equiv.refl _) (Equiv.swap 0 1)
    (i := 0) (i' := 0) (j := 0) (j' := 1) rfl rfl
  have hP11 := SR.permute_path_props (Equiv.refl _) (Equiv.swap 0 1)
    (i := 1) (i' := 1) (j := 1) (j' := 0) rfl rfl
  have hSR_01 :=
    S.rerouteArch_other hp0 hpq0 hqL (Qa 0) (hQa_path 0) (hQa_av 0) (i := 0) (j := 1) (by decide)
  have hSR_10 :=
    S.rerouteArch_other hp0 hpq0 hqL (Qa 0) (hQa_path 0) (hQa_av 0) (i := 1) (j := 0) (by decide)
  have hvert00 : (S.path 0 1).getVert b = (S'.path 0 0).getVert b :=
    (hSR_01.2.1 b).symm.trans (hP00.2.1 b).symm
  have hvert11 : (S.path 1 0).getVert c = (S'.path 1 1).getVert c :=
    (hSR_10.2.1 c).symm.trans (hP11.2.1 c).symm
  let segM := walkSlice (S.path 0 0) x y hxy.le
  have hM_Qv : (segM.append Qv).IsPath := by
    refine isPath_append_of_inter (isPath_walkSlice (S.isPath 0 0) hxy.le hyL.le) hQv
      fun z hzM hzQv ↦ ?_
    obtain ⟨k, _, hky, rfl⟩ := (mem_support_walkSlice_iff _ hxy.le hyL.le z).mp hzM
    exact (hQv_av 0 0 _ hzQv ((S.path 0 0).getVert_mem_support k)).elim id fun hc_eq ↦
      (S.internal_ne_of_ne_pair (by decide) hc0 hcL (hky.trans hyL.le) hc_eq.symm).elim
  have hQjoin_raw : (Qu.reverse.append (segM.append Qv)).IsPath := by
    refine isPath_append_of_inter hQu.reverse hM_Qv fun z hzQu hzMQv ↦ ?_
    rw [Walk.support_reverse, List.mem_reverse] at hzQu
    rcases walk_mem_support_append_iff.mp hzMQv with hzM | hzQv
    · obtain ⟨k, _, hky, rfl⟩ := (mem_support_walkSlice_iff _ hxy.le hyL.le z).mp hzM
      exact (hQu_av 0 0 _ hzQu ((S.path 0 0).getVert_mem_support k)).elim id fun hb_eq ↦
        (S.internal_ne_of_ne_pair (by decide) hb0 hbL (hky.trans hyL.le) hb_eq.symm).elim
    · exact (hQvu_disj z hzQv hzQu).elim
  let Qjoin : R.Walk ((S'.path 0 0).getVert b) ((S'.path 1 1).getVert c) :=
    (Qu.reverse.append (segM.append Qv)).copy hvert00 hvert11
  have hnot_J : ∀ k ≤ (S.path 0 0).length, k ≤ pIdx 0 ∨ qIdx 0 ≤ k →
      (S.path 0 0).getVert k ∉ (Qu.reverse.append (segM.append Qv)).support := by
    intro k hkL hk_out hzJ
    rcases walk_mem_support_append_iff.mp hzJ with hzQu | hzMQv
    · rw [Walk.support_reverse, List.mem_reverse] at hzQu
      rcases hQu_av 0 0 _ hzQu ((S.path 0 0).getVert_mem_support k) with heq | heq
      · have := path_getVert_inj (S.isPath 0 0) hkL hxL.le heq; omega
      · exact S.internal_ne_of_ne_pair (by decide) hb0 hbL hkL heq.symm
    · rcases walk_mem_support_append_iff.mp hzMQv with hzM | hzQv
      · obtain ⟨k₂, _, _, heq⟩ := (mem_support_walkSlice_iff _ hxy.le hyL.le _).mp hzM
        have := path_getVert_inj (S.isPath 0 0) (by omega) hkL heq; omega
      · rcases hQv_av 0 0 _ hzQv ((S.path 0 0).getVert_mem_support k) with heq | heq
        · have := path_getVert_inj (S.isPath 0 0) hkL hyL.le heq; omega
        · exact S.internal_ne_of_ne_pair (by decide) hc0 hcL hkL heq.symm
  have hQjoin_av : ∀ i j z, z ∈ Qjoin.support → z ∈ (S'.path i j).support →
      z = (S'.path 0 0).getVert b ∨ z = (S'.path 1 1).getVert c := by
    intro i j z hzJ hzS'; rw [Walk.support_copy] at hzJ
    let j₀ : Fin 3 := Equiv.swap 0 1 j
    rw [(SR.permute_path_props (Equiv.refl _) (Equiv.swap 0 1) rfl (rfl : _ = j₀)).2.2.1] at hzS'
    change z ∈ (SR.path i j₀).support at hzS'
    by_cases h00 : i = 0 ∧ j₀ = 0
    · exfalso; rcases h00 with ⟨rfl, hj₀⟩; rw [hj₀] at hzS'
      rcases S.rerouteArch_mem_cases hp0 hpq0 hqL (Qa 0) (hQa_path 0) (hQa_av 0) hzS' with
        ⟨k, hkp, rfl⟩ | hzQ0 | ⟨k, hkq, hkL, rfl⟩
      · exact hnot_J k (by omega) (Or.inl hkp) hzJ
      · rcases walk_mem_support_append_iff.mp hzJ with hzQu | hzMQv
        · rw [Walk.support_reverse, List.mem_reverse] at hzQu; exact hQa_Qu 0 z hzQ0 hzQu
        · rcases walk_mem_support_append_iff.mp hzMQv with hzM | hzQv
          · obtain ⟨k, _, _, rfl⟩ := (mem_support_walkSlice_iff _ hxy.le hyL.le z).mp hzM
            rcases hQa_av 0 0 0 _ hzQ0 ((S.path 0 0).getVert_mem_support k) with heq | heq <;>
              (have := path_getVert_inj (S.isPath 0 0) (by omega) (by omega) heq; omega)
          · exact hQa_Qv 0 z hzQ0 hzQv
      · exact hnot_J k hkL (Or.inr hkq) hzJ
    · rw [(S.rerouteArch_other hp0 hpq0 hqL (Qa 0) (hQa_path 0) (hQa_av 0) h00).2.2] at hzS'
      rw [← hvert00, ← hvert11]
      rcases walk_mem_support_append_iff.mp hzJ with hzQu | hzMQv
      · rw [Walk.support_reverse, List.mem_reverse] at hzQu
        exact (hQu_av i j₀ z hzQu hzS').elim
          (fun hx_eq ↦ (h00 (Prod.mk.inj (S.internal_not_other_path hx0 hxL
            (hx_eq ▸ hzS')))).elim) Or.inl
      · rcases walk_mem_support_append_iff.mp hzMQv with hzM | hzQv
        · obtain ⟨k, _, _, rfl⟩ := (mem_support_walkSlice_iff _ hxy.le hyL.le z).mp hzM
          exact (h00 (Prod.mk.inj (S.internal_not_other_path (by omega) (by omega) hzS'))).elim
        · exact (hQv_av i j₀ z hzQv hzS').elim
            (fun hy_eq ↦ (h00 (Prod.mk.inj (S.internal_not_other_path hy0 hyL
              (hy_eq ▸ hzS')))).elim) Or.inr
  exact isMinor_k33PlusV_lineGraph_v8Graph.trans (isMinor_lineGraph_of_isTopologicalMinor
    (S'.isTopologicalMinor_v8Graph hb0 (by rw [hP00.1, hSR_01.1]; exact hbL)
      hc0 (by rw [hP11.1, hSR_10.1]; exact hcL)
      ((Walk.isPath_copy _ _ _).mpr hQjoin_raw) hQjoin_av))

private lemma archChainProp_step {L0 y len0 m'' : ℕ} {pIdx qIdx : Fin (m'' + 2) → ℕ}
    (hp0 : 0 < pIdx ⟨0, by omega⟩) (hq0q1 : qIdx ⟨0, by omega⟩ < qIdx ⟨1, by omega⟩)
    (hy_gt_q0 : qIdx ⟨0, by omega⟩ < y)
    (hyq_last : y < qIdx ⟨m'' + 1, by omega⟩) (hqL_last : qIdx ⟨m'' + 1, by omega⟩ < L0)
    (hqm_y : qIdx ⟨m'' + 1 - 1, by omega⟩ < y)
    (hstep : ∀ (k : ℕ) (hk : k + 1 < m'' + 2), pIdx ⟨k + 1, hk⟩ < qIdx ⟨k, by omega⟩)
    (hgap : ∀ (a b : ℕ) (ha : a < m'' + 2) (hb : b < m'' + 2), a + 2 ≤ b →
      qIdx ⟨a, ha⟩ < pIdx ⟨b, hb⟩)
    (hp_gt_q0 : ∀ r : Fin m'', qIdx ⟨0, by omega⟩ < pIdx ⟨r.val + 2, by omega⟩)
    (hp_lt_q : ∀ r : Fin m'', pIdx ⟨r.val + 2, by omega⟩ < qIdx ⟨r.val + 2, by omega⟩) :
    let sh := fun idx ↦ pIdx ⟨0, by omega⟩ + len0 + (idx - qIdx ⟨0, by omega⟩)
    ArchChainProp (pIdx ⟨0, by omega⟩ + len0 + (L0 - qIdx ⟨0, by omega⟩))
      (sh (qIdx ⟨1, by omega⟩)) (sh y) m''
      (fun r ↦ sh (pIdx ⟨r.val + 2, by omega⟩)) (fun r ↦ sh (qIdx ⟨r.val + 2, by omega⟩)) := by
  intro sh
  have hmon : ∀ {u v : ℕ}, qIdx ⟨0, by omega⟩ ≤ u → u < v → sh u < sh v :=
    fun _ _ ↦ by dsimp only [sh]; omega
  cases m'' with
  | zero => exact hmon hy_gt_q0.le hyq_last
  | succ m₃ =>
    have hp0'_eq : (fun r : Fin (m₃ + 1) ↦ sh (pIdx ⟨r.val + 2, by omega⟩)) 0 =
        sh (pIdx ⟨2, by omega⟩) := by
      change (fun r : Fin (m₃ + 1) ↦ sh (pIdx ⟨r.val + 2, by omega⟩)) ⟨0, Nat.succ_pos m₃⟩ = _; rfl
    refine ⟨by rw [hp0'_eq]; dsimp only [sh]; omega,
      by rw [hp0'_eq]; exact hmon (hp_gt_q0 ⟨0, Nat.succ_pos m₃⟩).le (hstep 1 (by omega)),
      hmon hy_gt_q0.le hyq_last, ?_, fun r ↦ ?_, fun hm₃ ↦ ?_, fun _ ↦ ⟨?_, ?_⟩,
      fun r₁ r₂ hr12 ↦ ?_⟩
    · dsimp only [sh]
      have hgt : qIdx ⟨0, by omega⟩ < qIdx ⟨m₃ + 2, by omega⟩ :=
        (hp_gt_q0 ⟨m₃, Nat.lt_succ_self m₃⟩).trans (hp_lt_q ⟨m₃, Nat.lt_succ_self m₃⟩)
      have hltL : qIdx ⟨m₃ + 2, by omega⟩ < L0 := hqL_last
      omega
    · exact hmon (hp_gt_q0 ⟨r.val + 1, by omega⟩).le (hstep (r.val + 2) (by omega))
    · subst hm₃; exact hmon hq0q1.le hqm_y
    · exact hmon hq0q1.le (hgap 1 3 (by omega) (by omega) (by omega))
    · have heq_idx : (⟨m₃ - 1 + 2, by omega⟩ : Fin (m₃ + 1 + 2)) =
          ⟨m₃ + 1 + 1 - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      exact hmon ((hp_gt_q0 ⟨m₃ - 1, by omega⟩).trans (hp_lt_q ⟨m₃ - 1, by omega⟩)).le
        (heq_idx.symm ▸ hqm_y)
    · exact hmon ((hp_gt_q0 r₁).trans (hp_lt_q r₁)).le
        (hgap (r₁.val + 2) (r₂.val + 2) (by omega) (by omega) (by omega))

private lemma archChainStmt_step {W : Type*} {R : SimpleGraph W} {m'' : ℕ}
    (ih : ArchChainStmt R m'') : ArchChainStmt R (m'' + 2) := by
  intro S b c hb0 hbL hc0 hcL x y hx0 hxL _hy0 hyL Qu hQu Qv hQv hQu_av hQv_av hQvu_disj
    pIdx qIdx hch Qa hQa_path hQa_av hQa_disj hQa_Qu hQa_Qv
  have hi0_eq : (0 : Fin (m'' + 2)) = ⟨0, by omega⟩ := Fin.ext (Nat.zero_mod _)
  obtain ⟨hp0_raw, hpx_raw, hyq_last, hqL_last, hstep_lt, _, hpos_fn, hgap2⟩ := hch
  have hstep : ∀ (k : ℕ) (hk : k + 1 < m'' + 2), pIdx ⟨k + 1, hk⟩ < qIdx ⟨k, by omega⟩ :=
    fun k _ ↦ hstep_lt ⟨k, by omega⟩
  have hgap : ∀ (a b : ℕ) (ha : a < m'' + 2) (hb : b < m'' + 2), a + 2 ≤ b →
      qIdx ⟨a, ha⟩ < pIdx ⟨b, hb⟩ := fun a b ha hb hab ↦ hgap2 ⟨a, ha⟩ ⟨b, hb⟩ hab
  have hp0 : 0 < pIdx ⟨0, by omega⟩ := hi0_eq ▸ hp0_raw
  have hpx : pIdx ⟨0, by omega⟩ < x := hi0_eq ▸ hpx_raw
  obtain ⟨hxp1, hqm_y⟩ := hpos_fn (Nat.succ_pos m'')
  have heq_m : (⟨m'' + 1 - 1, by omega⟩ : Fin (m'' + 2)) = ⟨m'', by omega⟩ :=
    Fin.ext (Nat.add_sub_cancel m'' 1)
  have hqm_y' : qIdx ⟨m'', by omega⟩ < y := heq_m ▸ hqm_y
  have hp1q0 : pIdx ⟨1, by omega⟩ < qIdx ⟨0, by omega⟩ := hstep 0 (by omega)
  have hpq0 : pIdx ⟨0, by omega⟩ < qIdx ⟨0, by omega⟩ := by omega
  have hq0q1 : qIdx ⟨0, by omega⟩ < qIdx ⟨1, by omega⟩ := by
    by_cases hm0 : m'' = 0
    · subst hm0; have h2 : y < qIdx ⟨1, by omega⟩ := hyq_last; omega
    · have := hgap 0 2 (by omega) (by omega) (by omega)
      have : pIdx ⟨2, by omega⟩ < qIdx ⟨1, by omega⟩ := hstep 1 (by omega); omega
  have hy_gt_q0 : qIdx ⟨0, by omega⟩ < y := by
    by_cases hm0 : m'' = 0
    · subst hm0; exact hqm_y'
    · have := hgap 0 (m'' + 1) (by omega) (by omega) (by omega)
      have := hstep m'' (by omega); omega
  have hq0L : qIdx ⟨0, by omega⟩ < (S.path 0 0).length := hy_gt_q0.trans hyL
  have hq1L : qIdx ⟨1, by omega⟩ < (S.path 0 0).length := by
    by_cases hm0 : m'' = 0
    · subst hm0; exact hqL_last
    · by_cases hm1 : m'' = 1
      · subst hm1; exact hqm_y'.trans hyL
      · have := hgap 1 (m'' + 1) (by omega) (by omega) (by omega)
        have := hstep m'' (by omega); omega
  let S' := S.rerouteArch hp0 hpq0 hq0L (Qa ⟨0, by omega⟩) (hQa_path _) (hQa_av _)
  have hS'_01 := S.rerouteArch_other hp0 hpq0 hq0L (Qa ⟨0, by omega⟩) (hQa_path _) (hQa_av _)
    (i := 0) (j := 1) (by decide)
  have hS'_10 := S.rerouteArch_other hp0 hpq0 hq0L (Qa ⟨0, by omega⟩) (hQa_path _) (hQa_av _)
    (i := 1) (j := 0) (by decide)
  obtain ⟨len0, hlen0⟩ : ∃ n, (Qa ⟨0, by omega⟩).length = n := ⟨_, rfl⟩
  have hS'_len : (S'.path 0 0).length =
      pIdx ⟨0, by omega⟩ + len0 + ((S.path 0 0).length - qIdx ⟨0, by omega⟩) :=
    hlen0 ▸ S.rerouteArch_length hp0 hpq0 hq0L (Qa ⟨0, by omega⟩) (hQa_path _) (hQa_av _)
  let shiftIdx : ℕ → ℕ := fun idx ↦ pIdx ⟨0, by omega⟩ + len0 + (idx - qIdx ⟨0, by omega⟩)
  have hshift_vert : ∀ {idx : ℕ}, qIdx ⟨0, by omega⟩ ≤ idx → idx ≤ (S.path 0 0).length →
      (S'.path 0 0).getVert (shiftIdx idx) = (S.path 0 0).getVert idx := by
    intro idx h1 h2; dsimp only [shiftIdx]; rw [← hlen0]
    exact S.rerouteArch_getVert_shift hp0 hpq0 hq0L (Qa ⟨0, by omega⟩) (hQa_path _) (hQa_av _) h1 h2
  have hX_le : pIdx ⟨1, by omega⟩ ≤ (S.path 0 0).length := (hp1q0.trans hq0L).le
  let segX := walkSlice (S.path 0 0) x (pIdx ⟨1, by omega⟩) hxp1.le
  have hX_Qu : (segX.reverse.append Qu).IsPath := by
    refine isPath_append_of_inter
      (isPath_walkSlice (S.isPath 0 0) hxp1.le hX_le).reverse hQu fun z hzX hzQu ↦ ?_
    rw [Walk.support_reverse, List.mem_reverse] at hzX
    obtain ⟨k, _, _, rfl⟩ := (mem_support_walkSlice_iff _ hxp1.le hX_le z).mp hzX
    exact (hQu_av 0 0 _ hzQu ((S.path 0 0).getVert_mem_support k)).elim id fun hb_eq ↦
      (S.internal_ne_of_ne_pair (by decide) hb0 hbL (by omega) hb_eq.symm).elim
  have hQu'_raw : ((Qa ⟨1, by omega⟩).reverse.append (segX.reverse.append Qu)).IsPath := by
    refine isPath_append_of_inter (hQa_path _).reverse hX_Qu fun z hzQ1 hzXQu ↦ ?_
    rw [Walk.support_reverse, List.mem_reverse] at hzQ1
    rcases walk_mem_support_append_iff.mp hzXQu with hzX | hzQu
    · rw [Walk.support_reverse, List.mem_reverse] at hzX
      obtain ⟨k, _, _, rfl⟩ := (mem_support_walkSlice_iff _ hxp1.le hX_le z).mp hzX
      rcases hQa_av ⟨1, by omega⟩ 0 0 _ hzQ1 ((S.path 0 0).getVert_mem_support k) with
        hp1_eq | hq1_eq
      · exact hp1_eq
      · have := path_getVert_inj (S.isPath 0 0) (by omega) hq1L.le hq1_eq; omega
    · exact (hQa_Qu ⟨1, by omega⟩ z hzQ1 hzQu).elim
  let x' := shiftIdx (qIdx ⟨1, by omega⟩); let y' := shiftIdx y
  let Qu' : R.Walk ((S'.path 0 0).getVert x') ((S'.path 0 1).getVert b) :=
    ((Qa ⟨1, by omega⟩).reverse.append (segX.reverse.append Qu)).copy
      (hshift_vert hq0q1.le hq1L.le).symm (hS'_01.2.1 b).symm
  let Qv' : R.Walk ((S'.path 0 0).getVert y') ((S'.path 1 0).getVert c) :=
    Qv.copy (hshift_vert hy_gt_q0.le hyL.le).symm (hS'_10.2.1 c).symm
  let pIdx' : Fin m'' → ℕ := fun r ↦ shiftIdx (pIdx ⟨r.val + 2, by omega⟩)
  let qIdx' : Fin m'' → ℕ := fun r ↦ shiftIdx (qIdx ⟨r.val + 2, by omega⟩)
  have hp_gt_q0 : ∀ r : Fin m'', qIdx ⟨0, by omega⟩ < pIdx ⟨r.val + 2, by omega⟩ :=
    fun r ↦ hgap 0 (r.val + 2) (by omega) (by omega) (by omega)
  have hp_lt_q : ∀ r : Fin m'', pIdx ⟨r.val + 2, by omega⟩ < qIdx ⟨r.val + 2, by omega⟩ := by
    intro r; by_cases hlast : r.val + 2 = m'' + 1
    · have hr_eq : (⟨r.val + 2, by omega⟩ : Fin (m'' + 2)) = ⟨m'' + 1, by omega⟩ := Fin.ext hlast
      have := hstep m'' (by omega); rw [hr_eq]; omega
    · have h1 := hgap (r.val + 1) (r.val + 3) (by omega) (by omega) (by omega)
      have h2 : pIdx ⟨r.val + 2, by omega⟩ < qIdx ⟨r.val + 1, by omega⟩ :=
          hstep (r.val + 1) (by omega)
      have h3 : pIdx ⟨r.val + 3, by omega⟩ < qIdx ⟨r.val + 2, by omega⟩ :=
          hstep (r.val + 2) (by omega)
      omega
  have hq_lt_L0 : ∀ r : Fin m'', qIdx ⟨r.val + 2, by omega⟩ < (S.path 0 0).length := by
    intro r; by_cases hlast : r.val + 2 = m'' + 1
    · have hr_eq : (⟨r.val + 2, by omega⟩ : Fin (m'' + 2)) = ⟨m'' + 1, by omega⟩ := Fin.ext hlast
      rw [hr_eq]; exact hqL_last
    · by_cases hpen : r.val + 2 = m''
      · have hr_eq : (⟨r.val + 2, by omega⟩ : Fin (m'' + 2)) = ⟨m'', by omega⟩ := Fin.ext hpen
        rw [hr_eq]; exact hqm_y'.trans hyL
      · have := hgap (r.val + 2) (m'' + 1) (by omega) (by omega) (by omega)
        have := hstep m'' (by omega); omega
  let Qa' : ∀ r : Fin m'', R.Walk ((S'.path 0 0).getVert (pIdx' r))
      ((S'.path 0 0).getVert (qIdx' r)) := fun r ↦
    (Qa ⟨r.val + 2, by omega⟩).copy
      (hshift_vert (hp_gt_q0 r).le ((hp_lt_q r).trans (hq_lt_L0 r)).le).symm
      (hshift_vert ((hp_gt_q0 r).trans (hp_lt_q r)).le (hq_lt_L0 r).le).symm
  have hav_pass : ∀ {u v : W} {Wlk : R.Walk u v},
      (∀ i j z, z ∈ Wlk.support → z ∈ (S.path i j).support → z = u ∨ z = v) →
      (∀ z, z ∈ (Qa ⟨0, by omega⟩).support → z ∈ Wlk.support → False) →
      ∀ {i j : Fin 3} {z : W}, z ∈ Wlk.support → z ∈ (S'.path i j).support → z = u ∨ z = v := by
    intro u v Wlk hav hno0 i j z hzW hzS'; by_cases h00 : i = 0 ∧ j = 0
    · rcases h00 with ⟨rfl, rfl⟩
      rcases S.rerouteArch_mem_cases hp0 hpq0 hq0L (Qa ⟨0, by omega⟩) (hQa_path _) (hQa_av _)
        hzS' with ⟨k, _, rfl⟩ | hzQ0 | ⟨k, _, _, rfl⟩
      · exact hav 0 0 _ hzW ((S.path 0 0).getVert_mem_support k)
      · exact (hno0 z hzQ0 hzW).elim
      · exact hav 0 0 _ hzW ((S.path 0 0).getVert_mem_support k)
    · rw [(S.rerouteArch_other hp0 hpq0 hq0L (Qa ⟨0, by omega⟩) (hQa_path _)
        (hQa_av _) h00).2.2] at hzS'
      exact hav i j z hzW hzS'
  refine ih S' hb0 (by rw [hS'_01.1]; exact hbL) hc0 (by rw [hS'_10.1]; exact hcL)
    (show 0 < x' by dsimp only [x', shiftIdx]; omega)
    (by rw [hS'_len]; dsimp only [x', shiftIdx]; omega)
    (show 0 < y' by dsimp only [y', shiftIdx]; omega)
    (by rw [hS'_len]; dsimp only [y', shiftIdx]; omega) (Qu := Qu') (Qv := Qv')
    ((Walk.isPath_copy _ _ _).mpr hQu'_raw) ((Walk.isPath_copy _ _ _).mpr hQv)
    ?_ ?_ ?_ pIdx' qIdx'
    (hS'_len ▸ archChainProp_step hp0 hq0q1 hy_gt_q0 hyq_last hqL_last hqm_y
      hstep hgap hp_gt_q0 hp_lt_q)
    Qa' (fun r ↦ (Walk.isPath_copy _ _ _).mpr (hQa_path _)) ?_ ?_ ?_ ?_
  · intro i j z hzQu' hzS'; dsimp only [Qu'] at hzQu'; rw [Walk.support_copy] at hzQu'
    rw [hshift_vert hq0q1.le hq1L.le, hS'_01.2.1 b]
    have hk_Qu' : ∀ k ≤ (S.path 0 0).length,
        k ≤ pIdx ⟨0, by omega⟩ ∨ qIdx ⟨0, by omega⟩ ≤ k →
        (S.path 0 0).getVert k ∈
          ((Qa ⟨1, by omega⟩).reverse.append (segX.reverse.append Qu)).support →
        (S.path 0 0).getVert k = (S.path 0 0).getVert (qIdx ⟨1, by omega⟩) ∨
          (S.path 0 0).getVert k = (S.path 0 1).getVert b := by
      intro k hkL hk_out hzK
      rcases walk_mem_support_append_iff.mp hzK with hzQ1 | hzXQu
      · rw [Walk.support_reverse, List.mem_reverse] at hzQ1
        rcases hQa_av ⟨1, by omega⟩ 0 0 _ hzQ1 ((S.path 0 0).getVert_mem_support k) with heq | heq
        · have := path_getVert_inj (S.isPath 0 0) hkL (by omega) heq; omega
        · exact Or.inl heq
      · rcases walk_mem_support_append_iff.mp hzXQu with hzX | hzQu
        · rw [Walk.support_reverse, List.mem_reverse] at hzX
          obtain ⟨k₂, _, _, heq⟩ := (mem_support_walkSlice_iff _ hxp1.le hX_le _).mp hzX
          have := path_getVert_inj (S.isPath 0 0) (by omega) hkL heq; omega
        · rcases hQu_av 0 0 _ hzQu ((S.path 0 0).getVert_mem_support k) with heq | heq
          · have := path_getVert_inj (S.isPath 0 0) hkL hxL.le heq; omega
          · exact Or.inr heq
    by_cases h00 : i = 0 ∧ j = 0
    · rcases h00 with ⟨rfl, rfl⟩
      rcases S.rerouteArch_mem_cases hp0 hpq0 hq0L (Qa ⟨0, by omega⟩) (hQa_path _) (hQa_av _)
        hzS' with ⟨k, hkp, rfl⟩ | hzQ0 | ⟨k, hkq, hkL, rfl⟩
      · exact hk_Qu' k (by omega) (Or.inl hkp) hzQu'
      · exfalso
        rcases walk_mem_support_append_iff.mp hzQu' with hzQ1 | hzXQu
        · rw [Walk.support_reverse, List.mem_reverse] at hzQ1
          exact hQa_disj ⟨0, by omega⟩ ⟨1, by omega⟩
            (Fin.ne_of_val_ne Nat.zero_ne_one) z hzQ0 hzQ1
        · rcases walk_mem_support_append_iff.mp hzXQu with hzX | hzQu
          · rw [Walk.support_reverse, List.mem_reverse] at hzX
            obtain ⟨k, _, _, rfl⟩ := (mem_support_walkSlice_iff _ hxp1.le hX_le z).mp hzX
            rcases hQa_av ⟨0, by omega⟩ 0 0 _ hzQ0 ((S.path 0 0).getVert_mem_support k) with
              heq | heq <;>
              (have := path_getVert_inj (S.isPath 0 0) (by omega) (by omega) heq; omega)
          · exact hQa_Qu ⟨0, by omega⟩ z hzQ0 hzQu
      · exact hk_Qu' k hkL (Or.inr hkq) hzQu'
    · rw [(S.rerouteArch_other hp0 hpq0 hq0L (Qa ⟨0, by omega⟩) (hQa_path _)
        (hQa_av _) h00).2.2] at hzS'
      rcases walk_mem_support_append_iff.mp hzQu' with hzQ1 | hzXQu
      · rw [Walk.support_reverse, List.mem_reverse] at hzQ1
        exact (hQa_av ⟨1, by omega⟩ i j z hzQ1 hzS').elim
          (fun heq ↦ (h00 (Prod.mk.inj (S.internal_not_other_path (by omega) (by omega)
            (heq ▸ hzS')))).elim) Or.inl
      · rcases walk_mem_support_append_iff.mp hzXQu with hzX | hzQu
        · rw [Walk.support_reverse, List.mem_reverse] at hzX
          obtain ⟨k, _, _, rfl⟩ := (mem_support_walkSlice_iff _ hxp1.le hX_le z).mp hzX
          exact (h00 (Prod.mk.inj (S.internal_not_other_path (by omega) (by omega) hzS'))).elim
        · exact (hQu_av i j z hzQu hzS').elim
            (fun hx_eq ↦ (h00 (Prod.mk.inj (S.internal_not_other_path hx0 hxL
              (hx_eq ▸ hzS')))).elim) Or.inr
  · intro i j z hzQv' hzS'; dsimp only [Qv'] at hzQv'; rw [Walk.support_copy] at hzQv'
    rw [hshift_vert hy_gt_q0.le hyL.le, hS'_10.2.1 c]
    exact hav_pass hQv_av (hQa_Qv ⟨0, by omega⟩) hzQv' hzS'
  · intro z hzQv' hzQu'; dsimp only [Qv', Qu'] at hzQv' hzQu'; rw [Walk.support_copy] at hzQv' hzQu'
    rcases walk_mem_support_append_iff.mp hzQu' with hzQ1 | hzXQu
    · rw [Walk.support_reverse, List.mem_reverse] at hzQ1
      exact hQa_Qv ⟨1, by omega⟩ z hzQ1 hzQv'
    · rcases walk_mem_support_append_iff.mp hzXQu with hzX | hzQu
      · rw [Walk.support_reverse, List.mem_reverse] at hzX
        obtain ⟨k, _, _, rfl⟩ := (mem_support_walkSlice_iff _ hxp1.le hX_le z).mp hzX
        rcases hQv_av 0 0 _ hzQv' ((S.path 0 0).getVert_mem_support k) with heq | heq
        · have := path_getVert_inj (S.isPath 0 0) (by omega) hyL.le heq; omega
        · exact S.internal_ne_of_ne_pair (by decide) hc0 hcL (by omega) heq.symm
      · exact hQvu_disj z hzQv' hzQu
  · intro r i j z hzQr hzS'; dsimp only [Qa'] at hzQr; rw [Walk.support_copy] at hzQr
    rw [hshift_vert (hp_gt_q0 r).le ((hp_lt_q r).trans (hq_lt_L0 r)).le,
      hshift_vert ((hp_gt_q0 r).trans (hp_lt_q r)).le (hq_lt_L0 r).le]
    exact hav_pass (hQa_av ⟨r.val + 2, by omega⟩)
      (hQa_disj ⟨0, by omega⟩ ⟨r.val + 2, by omega⟩ (Fin.ne_of_val_ne (by dsimp; omega))) hzQr hzS'
  · intro r₁ r₂ hne z hz1 hz2; dsimp only [Qa'] at hz1 hz2; rw [Walk.support_copy] at hz1 hz2
    exact hQa_disj ⟨r₁.val + 2, by omega⟩ ⟨r₂.val + 2, by omega⟩
      (fun h ↦ hne (Fin.ext (by have := Fin.mk.inj h; omega))) z hz1 hz2
  · intro r z hzQr hzQu'; dsimp only [Qa', Qu'] at hzQr hzQu'; rw [Walk.support_copy] at hzQr hzQu'
    rcases walk_mem_support_append_iff.mp hzQu' with hzQ1 | hzXQu
    · rw [Walk.support_reverse, List.mem_reverse] at hzQ1
      exact hQa_disj ⟨r.val + 2, by omega⟩ ⟨1, by omega⟩
        (fun h ↦ by have := Fin.mk.inj h; omega) z hzQr hzQ1
    · rcases walk_mem_support_append_iff.mp hzXQu with hzX | hzQu
      · rw [Walk.support_reverse, List.mem_reverse] at hzX
        obtain ⟨k, _, _, rfl⟩ := (mem_support_walkSlice_iff _ hxp1.le hX_le z).mp hzX
        have hpr := hp_gt_q0 r; have hqr := hp_lt_q r; have hqL' := hq_lt_L0 r
        rcases hQa_av ⟨r.val + 2, by omega⟩ 0 0 _ hzQr ((S.path 0 0).getVert_mem_support k) with
          heq | heq <;>
          (have := path_getVert_inj (S.isPath 0 0) (by omega) (by omega) heq; omega)
      · exact hQa_Qu ⟨r.val + 2, by omega⟩ z hzQr hzQu
  · intro r z hzQr hzQv'; dsimp only [Qa', Qv'] at hzQr hzQv'; rw [Walk.support_copy] at hzQr hzQv'
    exact hQa_Qv ⟨r.val + 2, by omega⟩ z hzQr hzQv'

/-- **Arch-Chain Reduction**: if `S` has a path `Qu` from `P_{00}[x]` to `P_{01}[b]`, a path `Qv`
from `P_{00}[y]` to `P_{10}[c]`, and `m` pairwise disjoint single-path arches `Qa r` on `P_{00}`
forming a minimal chain from `x` to `y`, then `R.lineGraph` contains `k33PlusV` as a minor. -/
theorem K33Subdiv.k33PlusV_of_arch_chain {W : Type*} {R : SimpleGraph W} (S : K33Subdiv R)
    (m : ℕ) {b c : ℕ} (hb0 : 0 < b) (hbL : b < (S.path 0 1).length)
    (hc0 : 0 < c) (hcL : c < (S.path 1 0).length) {x y : ℕ} (hx0 : 0 < x)
    (hxL : x < (S.path 0 0).length) (hy0 : 0 < y) (hyL : y < (S.path 0 0).length)
    {Qu : R.Walk ((S.path 0 0).getVert x) ((S.path 0 1).getVert b)} (hQu : Qu.IsPath)
    {Qv : R.Walk ((S.path 0 0).getVert y) ((S.path 1 0).getVert c)} (hQv : Qv.IsPath)
    (hQu_av : ∀ i j z, z ∈ Qu.support → z ∈ (S.path i j).support →
      z = (S.path 0 0).getVert x ∨ z = (S.path 0 1).getVert b)
    (hQv_av : ∀ i j z, z ∈ Qv.support → z ∈ (S.path i j).support →
      z = (S.path 0 0).getVert y ∨ z = (S.path 1 0).getVert c)
    (hQvu_disj : ∀ z, z ∈ Qv.support → z ∈ Qu.support → False) (pIdx qIdx : Fin m → ℕ)
    (hchain : ArchChainProp (S.path 0 0).length x y m pIdx qIdx)
    (Qa : ∀ r : Fin m, R.Walk ((S.path 0 0).getVert (pIdx r)) ((S.path 0 0).getVert (qIdx r)))
    (hQa_path : ∀ r, (Qa r).IsPath)
    (hQa_av : ∀ r i j z, z ∈ (Qa r).support → z ∈ (S.path i j).support →
      z = (S.path 0 0).getVert (pIdx r) ∨ z = (S.path 0 0).getVert (qIdx r))
    (hQa_disj : ∀ r₁ r₂, r₁ ≠ r₂ → ∀ z, z ∈ (Qa r₁).support → z ∈ (Qa r₂).support → False)
    (hQa_Qu : ∀ r z, z ∈ (Qa r).support → z ∈ Qu.support → False)
    (hQa_Qv : ∀ r z, z ∈ (Qa r).support → z ∈ Qv.support → False) :
    IsMinor k33PlusV R.lineGraph := by
  have hall : ∀ n, ArchChainStmt R n := fun n ↦ by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
    rcases n with _ | (_ | m'')
    · intro S₀ b₀ c₀ hb0' hbL' hc0' hcL' x₀ y₀ _ hxL' hy0' _ Qu₀ hQu₀ Qv₀ hQv₀ hQu_av₀ hQv_av₀
        hQvu_disj₀ _ _ hch₀ _ _ _ _ _ _
      exact isMinor_k33PlusV_lineGraph_interlaceTenGraph.trans
        (isMinor_lineGraph_of_isTopologicalMinor (S₀.isTopologicalMinor_interlaceTenGraph
          hy0' hch₀ hxL' hb0' hbL' hc0' hcL' hQv₀ hQu₀ hQv_av₀ hQu_av₀ hQvu_disj₀))
    · exact archChainStmt_one
    · exact archChainStmt_step (ih m'' (by omega))
  exact hall m S hb0 hbL hc0 hcL hx0 hxL hy0 hyL hQu hQv hQu_av hQv_av hQvu_disj
    pIdx qIdx hchain Qa hQa_path hQa_av hQa_disj hQa_Qu hQa_Qv

end SubdivisionAndArchChain

end PaperLib.Combinatorics.GraphMinor
