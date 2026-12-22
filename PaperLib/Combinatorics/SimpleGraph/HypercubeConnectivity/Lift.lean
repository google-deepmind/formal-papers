module

public import PaperLib.Combinatorics.SimpleGraph.GeneralizedConnectivity
public import PaperLib.Combinatorics.SimpleGraph.HammingGraph

/-!
# Coordinate-Lifting Constructions for Hypercube Steiner Tree Families

This module develops leaf-attachment and coordinate-lifting operations preserving
internally disjoint Steiner tree families across hypercube dimensions:

* `SimpleGraph.lift_const`: lifts an internally disjoint family of `k` Steiner trees for `S`
  in `Q_d` to a family of `k + 1` trees in `Q_{d+1}` when a coordinate is constant on `S`.
* `SimpleGraph.dupLiftMap` and `SimpleGraph.lift_duplicate`: lifts an internally disjoint
  family of `k` Steiner trees for `S` in `Q_d` to a family of `k + 1` trees for the
  duplicated terminal set `dupLiftMap j '' S` in `Q_{d+1}` by subdividing cross-edges along
  coordinate `j` and routing an additional tree through `z_j = true, z_{last} = false`.

## References

* Shu-Li Zhao, Rong-Xia Hao, Eddie Cheng, *Two kinds of generalized connectivity of dual cubes*,
  arXiv:1803.10414 (2018) (source licensed under CC0 1.0).
-/

@[expose] public section

open Finset

namespace SimpleGraph

section CoordinateLifting

private noncomputable def subgraphMapIso' {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G →g H) (hf : Function.Injective f) (T : G.Subgraph) :
    T.coe ≃g (T.map f).coe where
  toFun v := ⟨f v.val, ⟨v.val, v.property, rfl⟩⟩
  invFun w := ⟨Classical.choose w.property, (Classical.choose_spec w.property).1⟩
  left_inv v := Subtype.ext (hf (Classical.choose_spec
      (⟨v.val, v.property, rfl⟩ : f v.val ∈ f '' T.verts)).2)
  right_inv w := Subtype.ext (Classical.choose_spec w.property).2
  map_rel_iff' {u v} := by
    change (T.map f).Adj (f u.val) (f v.val) ↔ T.Adj u.val v.val
    refine ⟨?_, fun huv ↦ ⟨u.val, v.val, huv, rfl, rfl⟩⟩
    rintro ⟨a, b, hab, ha, hb⟩; rw [← hf ha, ← hf hb]; exact hab

private lemma isSteinerTree_map {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G →g H) (hf : Function.Injective f) {Q : Set V} {T : G.Subgraph}
    (hT : G.IsSteinerTree Q T) : H.IsSteinerTree (f '' Q) (T.map f) :=
  ⟨(subgraphMapIso' f hf T).isTree_iff.mp hT.1, Set.image_mono hT.2⟩

/-- Attach leaf vertices in `P` to a subgraph `K` along `attach : P → K.verts`. -/
def attachLeaves {V : Type*} {G : SimpleGraph V} (K : G.Subgraph) (P : Set V)
    (attach : V → V) (_hdisj : Disjoint P K.verts)
    (hattach : ∀ x ∈ P, attach x ∈ K.verts ∧ G.Adj x (attach x)) : G.Subgraph where
  verts := K.verts ∪ P
  Adj u v := K.Adj u v ∨ (u ∈ P ∧ v = attach u) ∨ (v ∈ P ∧ u = attach v)
  adj_sub {u v} h := by
    rcases h with h | ⟨hu, rfl⟩ | ⟨hv, rfl⟩
    · exact K.adj_sub h
    · exact (hattach u hu).2
    · exact (hattach v hv).2.symm
  edge_vert {u v} h := by
    rcases h with h | ⟨hu, rfl⟩ | ⟨hv, rfl⟩
    · exact Or.inl (K.edge_vert h)
    · exact Or.inr hu
    · exact Or.inl (hattach v hv).1
  symm := ⟨fun _ _ h ↦ by
    rcases h with h | h | h <;>
      [exact Or.inl h.symm; exact Or.inr (Or.inr h); exact Or.inr (Or.inl h)]⟩

/-- Vertex set of `SimpleGraph.attachLeaves`. -/
@[simp, grind =]
lemma attachLeaves_verts {V : Type*} {G : SimpleGraph V} (K : G.Subgraph) (P : Set V)
    (attach : V → V) (hdisj : Disjoint P K.verts)
    (hattach : ∀ x ∈ P, attach x ∈ K.verts ∧ G.Adj x (attach x)) :
    (attachLeaves K P attach hdisj hattach).verts = K.verts ∪ P := rfl

/-- Edge set of `SimpleGraph.attachLeaves`. -/
@[simp, grind =]
lemma attachLeaves_edgeSet {V : Type*} {G : SimpleGraph V} (K : G.Subgraph) (P : Set V)
    (attach : V → V) (hdisj : Disjoint P K.verts)
    (hattach : ∀ x ∈ P, attach x ∈ K.verts ∧ G.Adj x (attach x)) :
    (attachLeaves K P attach hdisj hattach).edgeSet =
      K.edgeSet ∪ (fun x : P ↦ s(x.val, attach x.val)) '' Set.univ := by
  ext e; induction e using Sym2.ind with | _ u v =>
  simp only [attachLeaves, Subgraph.mem_edgeSet, Set.mem_union, Set.mem_image, Set.mem_univ,
    true_and, Subtype.exists, Sym2.eq_iff]
  constructor
  · rintro (h | ⟨hu, rfl⟩ | ⟨hv, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨u, hu, Or.inl ⟨rfl, rfl⟩⟩
    · exact Or.inr ⟨v, hv, Or.inr ⟨rfl, rfl⟩⟩
  · rintro (h | ⟨x, hx, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨hx, rfl⟩)
    · exact Or.inr (Or.inr ⟨hx, rfl⟩)

/-- Attaching disjoint leaves to a tree produces a tree. -/
theorem isTree_attachLeaves {V : Type*} {G : SimpleGraph V} {K : G.Subgraph}
    (hK : K.coe.IsTree) (P : Set V) (attach : V → V) (hdisj : Disjoint P K.verts)
    (hattach : ∀ x ∈ P, attach x ∈ K.verts ∧ G.Adj x (attach x)) :
    (attachLeaves K P attach hdisj hattach).coe.IsTree := by
  classical
  let L := attachLeaves K P attach hdisj hattach
  have hKL : K ≤ L := ⟨Set.subset_union_left, fun {u v} h ↦ Or.inl h⟩
  have hconn : L.coe.Connected := by
    obtain ⟨u₀⟩ := hK.connected.nonempty
    have hstep (a : L.verts) : ∃ b : K.verts, L.coe.Reachable a ⟨b.val, Or.inl b.property⟩ := by
      rcases a.property with ha | ha
      · exact ⟨⟨a.val, ha⟩, .rfl⟩
      · exact ⟨⟨attach a.val, (hattach a.val ha).1⟩, Adj.reachable (Or.inr (Or.inl ⟨ha, rfl⟩))⟩
    refine { nonempty := ⟨⟨u₀.val, Or.inl u₀.property⟩⟩, preconnected := fun a b ↦ ?_ }
    obtain ⟨a', ha'⟩ := hstep a; obtain ⟨b', hb'⟩ := hstep b
    exact ha'.trans (((hK.connected a' b').map (Subgraph.inclusion hKL)).trans hb'.symm)
  refine ⟨hconn, fun w c hc ↦ ?_⟩
  by_cases hex : ∃ z ∈ c.support, z.val ∈ P
  · obtain ⟨z, hz, hzP⟩ := hex
    let c' := c.rotate z hz; have hc' : c'.IsCycle := hc.rotate hz
    have hleaf : ∀ y : L.verts, L.coe.Adj z y → y.val = attach z.val := by
      rintro y (h | ⟨_, heq⟩ | ⟨hy, heq⟩)
      · exact absurd (K.edge_vert h) (Set.disjoint_left.mp hdisj hzP)
      · exact heq
      · exact absurd (heq ▸ (hattach y.val hy).1) (Set.disjoint_left.mp hdisj hzP)
    exact hc'.snd_ne_penultimate (Subtype.ext
      ((hleaf c'.snd (c'.adj_snd hc'.not_nil)).trans
        (hleaf c'.penultimate (c'.adj_penultimate hc'.not_nil).symm).symm))
  · push Not at hex
    have hK_walk : ∀ {u v : L.verts} (q : L.coe.Walk u v), (∀ z ∈ q.support, z.val ∉ P) →
        ∀ hu : u.val ∈ K.verts, ∀ hv : v.val ∈ K.verts,
          ∃ p : K.coe.Walk ⟨u.val, hu⟩ ⟨v.val, hv⟩, p.map (Subgraph.inclusion hKL) = q := by
      intro u v q hq hu hv
      induction q with
      | nil => exact ⟨.nil, rfl⟩
      | @cons a b d hab q' ih =>
        have haP : a.val ∉ P := hq a (Walk.start_mem_support _)
        have hbP : b.val ∉ P := hq b (by simp)
        have hKadj : K.Adj a.val b.val := by
          rcases hab with h | ⟨ha, _⟩ | ⟨hb, _⟩
          · exact h
          · exact absurd ha haP
          · exact absurd hb hbP
        have hbK : b.val ∈ K.verts := K.edge_vert hKadj.symm
        obtain ⟨p, hp⟩ := ih (fun z hz ↦ hq z (List.mem_cons_of_mem _ hz)) hbK hv
        exact ⟨Walk.cons (show K.coe.Adj ⟨a.val, hu⟩ ⟨b.val, hbK⟩ from hKadj) p,
          by simp only [Walk.map_cons, hp]; rfl⟩
    have hwK : w.val ∈ K.verts := by
      have := w.property; exact this.resolve_right (hex w (Walk.start_mem_support _))
    obtain ⟨p, hp⟩ := hK_walk c hex hwK hwK
    have hed : p.edges.Nodup := by
      have hc_ed := congrArg Walk.edges hp
      rw [Walk.edges_map] at hc_ed
      exact List.Nodup.of_map _ (hc_ed ▸ hc.edges_nodup)
    have hnil : p ≠ .nil := fun he ↦ by
      have hlen : c.length = 0 := by
        have h := congrArg Walk.length hp
        rw [Walk.length_map, he, Walk.length_nil] at h
        exact h.symm
      exact hc.not_nil (Walk.length_eq_zero_iff.mp hlen)
    have hsup : p.support.tail.Nodup := by
      cases p with
      | nil => exact absurd rfl hnil
      | cons _ p' =>
        have h := congrArg (fun q : L.coe.Walk _ _ ↦ q.support.tail) hp
        simp only [Walk.map_cons, Walk.support_cons, List.tail_cons, Walk.support_map] at h
        change p'.support.Nodup
        exact List.Nodup.of_map _ (h ▸ hc.support_nodup)
    exact hK.isAcyclic p ⟨⟨⟨hed⟩, hnil⟩, hsup⟩

private def snocHom (d : ℕ) (b : Bool) : hypercubeGraph d →g hypercubeGraph (d + 1) where
  toFun x := Fin.snoc x b
  map_rel' {x y} h := by
    obtain ⟨i, hne, heq⟩ := h
    refine ⟨i.castSucc, by simpa using hne, fun j hj ↦ ?_⟩
    refine Fin.lastCases (motive := fun k ↦ k ≠ i.castSucc →
        Fin.snoc (α := fun _ ↦ Bool) x b k = Fin.snoc (α := fun _ ↦ Bool) y b k)
      (fun _ ↦ by simp) (fun k hk ↦ ?_) j hj
    simpa using heq k (fun h ↦ hk (congrArg Fin.castSucc h))

private lemma snocHom_injective (d : ℕ) (b : Bool) : Function.Injective (snocHom d b) :=
  fun _ _ h ↦ funext fun i ↦ by simpa [snocHom] using congrFun h i.castSucc

/-- Lifting an internally disjoint $S$-Steiner family from $Q_d$ to a constant-$b$ slice
in $Q_{d+1}$ adds one extra internally disjoint Steiner tree via the opposite slice. -/
theorem lift_const {d k : ℕ} {S : Set (Fin d → Bool)}
    {T : Fin k → (hypercubeGraph d).Subgraph} (b : Bool)
    (hT : (hypercubeGraph d).IsInternallyDisjointSteinerFamily S T) :
    ∃ T' : Fin (k + 1) → (hypercubeGraph (d + 1)).Subgraph,
      (hypercubeGraph (d + 1)).IsInternallyDisjointSteinerFamily
        ((fun x ↦ Fin.snoc x b) '' S) T' := by
  let f := snocHom d b; let g := snocHom d (!b)
  let S' : Set (Fin (d + 1) → Bool) := f '' S
  obtain ⟨K₀, hK₀⟩ := (connected_hypercubeGraph d).exists_isSteinerTree S
  let K : (hypercubeGraph (d + 1)).Subgraph := K₀.map g
  have hK : (hypercubeGraph (d + 1)).IsSteinerTree (g '' S) K :=
    isSteinerTree_map g (snocHom_injective d (!b)) hK₀
  have hK_last : ∀ z ∈ K.verts, z (Fin.last d) = !b := by rintro _ ⟨x, -, rfl⟩; simp [g, snocHom]
  have hS'_last : ∀ z ∈ S', z (Fin.last d) = b := by rintro _ ⟨x, -, rfl⟩; simp [f, snocHom]
  have hdisj : Disjoint S' K.verts := Set.disjoint_left.2 fun z hzS hzK ↦ by
    have h1 := hS'_last z hzS; have h2 := hK_last z hzK; cases b <;> simp_all
  let attach : (Fin (d + 1) → Bool) → (Fin (d + 1) → Bool) :=
    fun z ↦ Function.update z (Fin.last d) (!b)
  have hattach : ∀ z ∈ S', attach z ∈ K.verts ∧ (hypercubeGraph (d + 1)).Adj z (attach z) := by
    rintro _ ⟨x, hx, rfl⟩
    have heq : attach (f x) = g x := by
      ext i; refine Fin.lastCases (by simp [attach, g, snocHom])
        (fun j ↦ by simp [attach, f, g, snocHom, (Fin.castSucc_lt_last j).ne]) i
    exact ⟨heq ▸ hK.subset_verts ⟨x, hx, rfl⟩,
      adj_hypercubeGraph_update (f x) (Fin.last d) (by simp [f, snocHom])⟩
  let K' := attachLeaves K S' attach hdisj hattach
  have hK'_steiner : (hypercubeGraph (d + 1)).IsSteinerTree S' K' :=
    ⟨isTree_attachLeaves hK.1 S' attach hdisj hattach, Set.subset_union_right⟩
  let T' : Fin (k + 1) → (hypercubeGraph (d + 1)).Subgraph :=
    Fin.snoc (fun i : Fin k ↦ (T i).map f) K'
  refine ⟨T', fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · refine Fin.lastCases (motive := fun i ↦ (hypercubeGraph (d + 1)).IsSteinerTree S' (T' i))
      (by dsimp only [T']; rw [Fin.snoc_last]; exact hK'_steiner) (fun i₀ ↦ ?_) i
    dsimp only [T']; rw [Fin.snoc_castSucc]
    exact isSteinerTree_map f (snocHom_injective d b) (hT.isSteinerTree i₀)
  · have h_old_last : ∀ (i₀ : Fin k) (z : Fin (d + 1) → Bool),
        z ∈ ((T i₀).map f).verts → z (Fin.last d) = b := by
      rintro i₀ _ ⟨x, -, rfl⟩; simp [f, snocHom]
    have h_new_edge : ∀ e ∈ K'.edgeSet, ∃ w ∈ e, w (Fin.last d) = !b := by
      intro e he; rw [attachLeaves_edgeSet] at he
      rcases he with heK | ⟨⟨x, _⟩, -, rfl⟩
      · induction e using Sym2.ind with | _ u v =>
        exact ⟨u, Sym2.mem_mk_left _ _,
          hK_last u (K.mem_verts_of_mem_edge heK (Sym2.mem_mk_left _ _))⟩
      · exact ⟨attach x, Sym2.mem_mk_right _ _, by simp [attach]⟩
    have hpair (i₀ : Fin k) :
        ((T i₀).map f).verts ∩ K'.verts = S' ∧ Disjoint ((T i₀).map f).edgeSet K'.edgeSet := by
      refine ⟨Set.ext fun z ↦ ⟨fun ⟨hz1, hz2⟩ ↦ ?_, fun hz ↦ ?_⟩, ?_⟩
      · rcases hz2 with hzK | hzS
        · exfalso; have h1 := h_old_last i₀ z hz1; have h2 := hK_last z hzK; cases b <;> simp_all
        · exact hzS
      · obtain ⟨x, hx, rfl⟩ := hz
        exact ⟨⟨x, (hT.isSteinerTree i₀).subset_verts hx, rfl⟩, Or.inr ⟨x, hx, rfl⟩⟩
      · rw [Set.disjoint_left]; intro e he1 he2
        obtain ⟨w, hwe, hw⟩ := h_new_edge e he2
        have hw' := h_old_last i₀ w (((T i₀).map f).mem_verts_of_mem_edge he1 hwe)
        cases b <;> simp_all
    by_cases hi : i = Fin.last k
    · subst hi
      by_cases hj : j = Fin.last k
      · subst hj; exact absurd rfl hij
      · obtain ⟨j₀, rfl⟩ := Fin.eq_castSucc_of_ne_last hj
        dsimp only [T']; rw [Fin.snoc_last, Fin.snoc_castSucc]
        exact ⟨(Set.inter_comm _ _).trans (hpair j₀).1, (hpair j₀).2.symm⟩
    · obtain ⟨i₀, rfl⟩ := Fin.eq_castSucc_of_ne_last hi
      by_cases hj : j = Fin.last k
      · subst hj; dsimp only [T']; rw [Fin.snoc_castSucc, Fin.snoc_last]
        exact hpair i₀
      · obtain ⟨j₀, rfl⟩ := Fin.eq_castSucc_of_ne_last hj
        have hij₀ : i₀ ≠ j₀ := fun h ↦ hij (congrArg Fin.castSucc h)
        dsimp only [T']; rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
        refine ⟨?_, ?_⟩
        · rw [Subgraph.map_verts, Subgraph.map_verts,
            ← Set.image_inter (snocHom_injective d b), hT.inter_verts_eq hij₀]; rfl
        · rw [Subgraph.edgeSet_map, Subgraph.edgeSet_map,
            Set.disjoint_image_iff (Sym2.map.injective (snocHom_injective d b))]
          exact hT.disjoint_edgeSet hij₀

/-- Duplicate coordinate `j` of a binary vector in `Q_d` at the last index of `Q_{d+1}`. -/
def dupLiftMap {d : ℕ} (j : Fin d) (x : Fin d → Bool) : Fin (d + 1) → Bool :=
  Fin.snoc x (x j)

/-- Definitional expansion of `SimpleGraph.dupLiftMap`. -/
lemma dupLiftMap_def {d : ℕ} (j : Fin d) (x : Fin d → Bool) :
    dupLiftMap j x = Fin.snoc x (x j) := rfl

@[simp, grind =]
lemma dupLiftMap_apply_castSucc {d : ℕ} (j i : Fin d) (x : Fin d → Bool) :
    dupLiftMap j x i.castSucc = x i := by
  simp [dupLiftMap_def]

@[simp, grind =]
lemma dupLiftMap_apply_last {d : ℕ} (j : Fin d) (x : Fin d → Bool) :
    dupLiftMap j x (Fin.last d) = x j := by
  simp [dupLiftMap_def]

/-- Coordinate duplication `SimpleGraph.dupLiftMap` is injective. -/
lemma dupLiftMap_injective {d : ℕ} (j : Fin d) : Function.Injective (dupLiftMap j) :=
  fun _ _ h ↦ funext fun i ↦ by simpa [dupLiftMap] using congrFun h i.castSucc

private def vertOfEdge {d : ℕ} (hi : Bool) (j : Fin d) :
    Sym2 (Fin d → Bool) → (Fin d → Bool) :=
  Sym2.lift ⟨fun u v i ↦ if i = j then hi else (u i && v i),
    fun _ _ ↦ by ext i; simp [Bool.and_comm]⟩

private def sym2Mid {d : ℕ} (j : Fin d) (e : Sym2 (Fin d → Bool)) : Fin (d + 1) → Bool :=
  Fin.snoc (vertOfEdge false j e) true

private def isCrossEdge {d : ℕ} (j : Fin d) : Sym2 (Fin d → Bool) → Bool :=
  Sym2.lift ⟨fun u v ↦ u j != v j, fun _ _ ↦ by simp [bne_comm]⟩

private lemma vertOfEdge_pair_of_cross {d : ℕ} (j : Fin d) {u v : Fin d → Bool}
    (hadj : (hypercubeGraph d).Adj u v) (hcross : u j ≠ v j) :
    s(vertOfEdge false j s(u, v), vertOfEdge true j s(u, v)) = s(u, v) := by
  obtain ⟨k, _, heq⟩ := hadj
  have hkj : k = j := by_contra fun h ↦ hcross (heq j (Ne.symm h))
  rw [hkj] at heq
  have heq' : ∀ i, i ≠ j → ((u i && v i) = u i ∧ (u i && v i) = v i) := fun i hi ↦ by
    rw [heq i hi]; simp
  have hv (hi : Bool) (x y : Fin d → Bool) (hx : x j = hi)
      (hxy : ∀ i, i ≠ j → (x i && y i) = x i) : vertOfEdge hi j s(x, y) = x := by
    ext i; by_cases hik : i = j
    · simp [vertOfEdge, hik, hx]
    · simp only [vertOfEdge, Sym2.lift_mk, hik, ↓reduceIte]; exact hxy i hik
  cases huj : u j <;> cases hvj : v j
  · exact absurd (huj.trans hvj.symm) hcross
  · rw [hv false u v huj (fun i hi ↦ (heq' i hi).1),
      show vertOfEdge true j s(u, v) = v from by
        ext i; by_cases hik : i = j
        · simp [vertOfEdge, hik, hvj]
        · simp only [vertOfEdge, Sym2.lift_mk, hik, ↓reduceIte]; exact (heq' i hik).2]
  · rw [show vertOfEdge false j s(u, v) = v from by
        ext i; by_cases hik : i = j
        · simp [vertOfEdge, hik, hvj]
        · simp only [vertOfEdge, Sym2.lift_mk, hik, ↓reduceIte]; exact (heq' i hik).2,
      hv true u v huj (fun i hi ↦ (heq' i hi).1), Sym2.eq_swap]
  · exact absurd (huj.trans hvj.symm) hcross

private lemma sym2Mid_injOn_cross {d : ℕ} (j : Fin d) :
    Set.InjOn (sym2Mid j) {e : Sym2 (Fin d → Bool) |
      e ∈ (hypercubeGraph d).edgeSet ∧ isCrossEdge j e = true} := by
  intro e₁ he₁ e₂ he₂ heq
  induction e₁ using Sym2.ind with | _ u₁ v₁ =>
  induction e₂ using Sym2.ind with | _ u₂ v₂ =>
  have h1 : (hypercubeGraph d).Adj u₁ v₁ ∧ u₁ j ≠ v₁ j := by simpa [isCrossEdge] using he₁
  have h2 : (hypercubeGraph d).Adj u₂ v₂ ∧ u₂ j ≠ v₂ j := by simpa [isCrossEdge] using he₂
  have hlow : vertOfEdge false j s(u₁, v₁) = vertOfEdge false j s(u₂, v₂) :=
    funext fun i ↦ by simpa [sym2Mid] using congrFun heq i.castSucc
  have hhigh : vertOfEdge true j s(u₁, v₁) = vertOfEdge true j s(u₂, v₂) := by
    ext i; by_cases hij : i = j
    · simp [vertOfEdge, hij]
    · simpa [vertOfEdge, hij] using congrFun hlow i
  rw [← vertOfEdge_pair_of_cross j h1.1 h1.2, ← vertOfEdge_pair_of_cross j h2.1 h2.2,
    hlow, hhigh]

private lemma adj_dupLiftMap_of_eq {d : ℕ} (j : Fin d) {u v : Fin d → Bool}
    (hadj : (hypercubeGraph d).Adj u v) (heqj : u j = v j) :
    (hypercubeGraph (d + 1)).Adj (dupLiftMap j u) (dupLiftMap j v) := by
  obtain ⟨k, hkne, heq⟩ := hadj
  refine ⟨k.castSucc, by simpa [dupLiftMap] using hkne, fun i hi ↦ ?_⟩
  refine Fin.lastCases (by simp [dupLiftMap, heqj]) (fun t ht ↦ ?_) i hi
  simpa [dupLiftMap] using heq t (fun h ↦ ht (congrArg Fin.castSucc h))

private lemma adj_dupLiftMap_sym2Mid {d : ℕ} (hi : Bool) (j : Fin d) (e : Sym2 (Fin d → Bool)) :
    (hypercubeGraph (d + 1)).Adj (dupLiftMap j (vertOfEdge hi j e)) (sym2Mid j e) := by
  induction e using Sym2.ind with | _ u v =>
  cases hi
  · refine ⟨Fin.last d, by simp [dupLiftMap, vertOfEdge, sym2Mid], fun i hne ↦ ?_⟩
    exact Fin.lastCases (fun h ↦ absurd rfl h) (fun _ _ ↦ by simp [dupLiftMap, sym2Mid]) i hne
  · refine ⟨j.castSucc, by simp [dupLiftMap, vertOfEdge, sym2Mid], fun i hne ↦ ?_⟩
    refine Fin.lastCases (by simp [dupLiftMap, vertOfEdge, sym2Mid]) (fun t ht ↦ ?_) i hne
    have htj : t ≠ j := fun h ↦ ht (congrArg Fin.castSucc h)
    simp [dupLiftMap, vertOfEdge, sym2Mid, htj]

private lemma diag_ne_sym2Mid {d : ℕ} (j : Fin d) (x : Fin d → Bool) (e : Sym2 (Fin d → Bool)) :
    dupLiftMap j x ≠ sym2Mid j e := fun heq ↦ by
  have h1 := congrFun heq j.castSucc; have h2 := congrFun heq (Fin.last d)
  simp only [dupLiftMap, Fin.snoc_castSucc, Fin.snoc_last, sym2Mid] at h1 h2
  induction e using Sym2.ind with | _ u v =>
  simp only [vertOfEdge, Sym2.lift_mk, ↓reduceIte] at h1
  rw [h1] at h2; exact Bool.false_ne_true h2

private lemma eq_vertOfEdge_of_cross {d : ℕ} (j : Fin d) {u v : Fin d → Bool}
    (hadj : (hypercubeGraph d).Adj u v) (hc : u j ≠ v j) :
    ∃ hi : Bool, u = vertOfEdge hi j s(u, v) ∧ v = vertOfEdge (!hi) j s(u, v) := by
  have hs := vertOfEdge_pair_of_cross j hadj hc
  rw [Sym2.eq_iff] at hs
  rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨false, h1.symm, h2.symm⟩
  · exact ⟨true, h2.symm, h1.symm⟩

private def liftTree {d : ℕ} (j : Fin d) (T₀ : (hypercubeGraph d).Subgraph) :
    (hypercubeGraph (d + 1)).Subgraph where
  verts := (dupLiftMap j '' T₀.verts) ∪
    {w | ∃ e ∈ T₀.edgeSet, isCrossEdge j e = true ∧ w = sym2Mid j e}
  Adj a b :=
    (∃ u v, T₀.Adj u v ∧ u j = v j ∧ a = dupLiftMap j u ∧ b = dupLiftMap j v) ∨
      (∃ e ∈ T₀.edgeSet, isCrossEdge j e = true ∧
        ∃ hi : Bool, s(a, b) = s(dupLiftMap j (vertOfEdge hi j e), sym2Mid j e))
  adj_sub {a b} h := by
    rcases h with ⟨u, v, huv, heqj, rfl, rfl⟩ | ⟨e, _, _, hi, heq⟩
    · exact adj_dupLiftMap_of_eq j (T₀.adj_sub huv) heqj
    · rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact adj_dupLiftMap_sym2Mid hi j e
      · exact (adj_dupLiftMap_sym2Mid hi j e).symm
  edge_vert {a b} h := by
    rcases h with ⟨u, v, huv, _, rfl, rfl⟩ | ⟨e, he, hc, hi, heq⟩
    · exact Or.inl ⟨u, T₀.edge_vert huv, rfl⟩
    · induction e using Sym2.ind with | _ u v =>
      have huv : T₀.Adj u v := he
      have hcu : u j ≠ v j := by simpa [isCrossEdge] using hc
      have hm_vert : ∀ x ∈ s(vertOfEdge false j s(u, v), vertOfEdge true j s(u, v)),
          x ∈ T₀.verts := by
        rw [vertOfEdge_pair_of_cross j (T₀.adj_sub huv) hcu]
        intro x hx; rw [Sym2.mem_iff] at hx
        rcases hx with rfl | rfl
        · exact T₀.edge_vert huv
        · exact T₀.edge_vert huv.symm
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · refine Or.inl ⟨vertOfEdge hi j s(u, v), hm_vert _ ?_, rfl⟩
        cases hi <;> simp
      · exact Or.inr ⟨s(u, v), he, hc, rfl⟩
  symm := ⟨fun a b h ↦ by
    rcases h with ⟨u, v, huv, heqj, rfl, rfl⟩ | ⟨e, he, hc, hi, heq⟩
    · exact Or.inl ⟨v, u, huv.symm, heqj.symm, rfl, rfl⟩
    · exact Or.inr ⟨e, he, hc, hi, Sym2.eq_swap.trans heq⟩⟩

private lemma isTree_liftTree {d : ℕ} (j : Fin d) {T₀ : (hypercubeGraph d).Subgraph}
    (hT₀ : T₀.coe.IsTree) : (liftTree j T₀).coe.IsTree := by
  classical
  let H := liftTree j T₀
  have hconn : H.coe.Connected := by
    obtain ⟨u₀⟩ := hT₀.connected.nonempty
    have hdiag_reach : ∀ {u v : T₀.verts},
        H.coe.Reachable ⟨dupLiftMap j u.val, Or.inl ⟨u.val, u.property, rfl⟩⟩
          ⟨dupLiftMap j v.val, Or.inl ⟨v.val, v.property, rfl⟩⟩ := by
      intro u v; obtain ⟨w⟩ := hT₀.connected u v
      induction w with
      | nil => exact .rfl
      | @cons a b c hab _ ih =>
        have hstep : H.coe.Reachable ⟨dupLiftMap j a.val, Or.inl ⟨a.val, a.property, rfl⟩⟩
            ⟨dupLiftMap j b.val, Or.inl ⟨b.val, b.property, rfl⟩⟩ := by
          by_cases heqj : a.val j = b.val j
          · exact Adj.reachable (Or.inl ⟨a.val, b.val, hab, heqj, rfl, rfl⟩)
          · have hce : isCrossEdge j s(a.val, b.val) = true := by simpa [isCrossEdge] using heqj
            obtain ⟨hi, ha, hb⟩ := eq_vertOfEdge_of_cross j (T₀.adj_sub hab) heqj
            have ha' : dupLiftMap j a.val = dupLiftMap j (vertOfEdge hi j s(a.val, b.val)) :=
              congrArg (dupLiftMap j) ha
            have hb' : dupLiftMap j b.val = dupLiftMap j (vertOfEdge (!hi) j s(a.val, b.val)) :=
              congrArg (dupLiftMap j) hb
            have h1 : H.Adj (dupLiftMap j a.val) (sym2Mid j s(a.val, b.val)) :=
              Or.inr ⟨s(a.val, b.val), hab, hce, hi, by rw [ha']⟩
            have h2 : H.Adj (sym2Mid j s(a.val, b.val)) (dupLiftMap j b.val) :=
              Or.inr ⟨s(a.val, b.val), hab, hce, !hi, by rw [hb', Sym2.eq_swap]⟩
            exact (Adj.reachable
                (show H.coe.Adj ⟨dupLiftMap j a.val, Or.inl ⟨a.val, a.property, rfl⟩⟩
              ⟨sym2Mid j s(a.val, b.val), Or.inr ⟨s(a.val, b.val), hab, hce, rfl⟩⟩ from h1)).trans
              (Adj.reachable (show H.coe.Adj ⟨sym2Mid j s(a.val, b.val),
                Or.inr ⟨s(a.val, b.val), hab, hce, rfl⟩⟩
                ⟨dupLiftMap j b.val, Or.inl ⟨b.val, b.property, rfl⟩⟩ from h2))
        exact hstep.trans ih
    have htoDiag (z : H.verts) : ∃ u : T₀.verts,
        H.coe.Reachable z ⟨dupLiftMap j u.val, Or.inl ⟨u.val, u.property, rfl⟩⟩ := by
      rcases z.property with ⟨u, hu, hzu⟩ | ⟨e, he, hc, hzw⟩
      · have hzeq : z = ⟨dupLiftMap j u, Or.inl ⟨u, hu, rfl⟩⟩ := Subtype.ext hzu.symm
        exact ⟨⟨u, hu⟩, hzeq ▸ .rfl⟩
      · induction e using Sym2.ind with | _ u v =>
        have huv : T₀.Adj u v := he
        have hcu : u j ≠ v j := by simpa [isCrossEdge] using hc
        obtain ⟨hi, hu, _⟩ := eq_vertOfEdge_of_cross j (T₀.adj_sub huv) hcu
        have hu' : dupLiftMap j u = dupLiftMap j (vertOfEdge hi j s(u, v)) :=
          congrArg (dupLiftMap j) hu
        have h1 : H.Adj z.val (dupLiftMap j u) := by
          rw [hzw]; exact Or.inr ⟨s(u, v), he, hc, hi, by rw [hu', Sym2.eq_swap]⟩
        exact ⟨⟨u, T₀.edge_vert huv⟩, Adj.reachable
          (show H.coe.Adj z ⟨dupLiftMap j u, Or.inl ⟨u, T₀.edge_vert huv, rfl⟩⟩ from h1)⟩
    let _ : Nonempty H.verts := ⟨⟨dupLiftMap j u₀.val, Or.inl ⟨u₀.val, u₀.property, rfl⟩⟩⟩
    exact ⟨fun a b ↦ by
      obtain ⟨ua, ha⟩ := htoDiag a; obtain ⟨ub, hb⟩ := htoDiag b
      exact ha.trans (hdiag_reach.trans hb.symm)⟩
  rw [isTree_iff_connected_and_card]; refine ⟨hconn, ?_⟩
  let E_cross : Finset (Sym2 (Fin d → Bool)) := T₀.edgeFinset'.filter (fun e ↦ isCrossEdge j e)
  let E_non : Finset (Sym2 (Fin d → Bool)) := T₀.edgeFinset'.filter (fun e ↦ !isCrossEdge j e)
  have hE_sum : E_non.card + E_cross.card = T₀.edgeFinset'.card := by
    have hdis : Disjoint E_non E_cross := Finset.disjoint_filter.2 fun _ _ h1 h2 ↦ by simp_all
    have hun : E_non ∪ E_cross = T₀.edgeFinset' := by
      ext e; simp only [E_non, E_cross, Finset.mem_union, Finset.mem_filter]
      cases isCrossEdge j e <;> simp
    rw [← Finset.card_union_of_disjoint hdis, hun]
  have hverts_eq : H.verts = (dupLiftMap j '' T₀.verts) ∪ (sym2Mid j '' (E_cross : Set _)) := by
    ext z; simp only [H, liftTree, E_cross, Set.mem_union, Set.mem_image, Finset.mem_coe,
      Finset.mem_filter, Subgraph.mem_edgeFinset', Set.mem_ofPred_eq]
    constructor
    · rintro (⟨x, hx, rfl⟩ | ⟨e, he, hc, rfl⟩)
      · exact Or.inl ⟨x, hx, rfl⟩
      · exact Or.inr ⟨e, ⟨he, hc⟩, rfl⟩
    · rintro (⟨x, hx, rfl⟩ | ⟨e, ⟨he, hc⟩, rfl⟩)
      · exact Or.inl ⟨x, hx, rfl⟩
      · exact Or.inr ⟨e, he, hc, rfl⟩
  have hverts_disj : Disjoint (dupLiftMap j '' T₀.verts) (sym2Mid j '' (E_cross : Set _)) := by
    rw [Set.disjoint_left]; rintro _ ⟨x, -, rfl⟩ ⟨e, -, heq⟩; exact diag_ne_sym2Mid j x e heq.symm
  have hcross_inj : Set.InjOn (sym2Mid j) (E_cross : Set _) :=
    (sym2Mid_injOn_cross j).mono fun e he ↦ by
      simp only [Finset.mem_coe, Finset.mem_filter, Subgraph.mem_edgeFinset', E_cross] at he
      exact ⟨T₀.edgeSet_subset he.1, he.2⟩
  have hV_card : Nat.card H.verts = T₀.verts.ncard + E_cross.card := by
    rw [Nat.card_coe_set_eq, hverts_eq, Set.ncard_union_eq hverts_disj (Set.toFinite _)
      (Set.toFinite _), Set.ncard_image_of_injective _ (dupLiftMap_injective j),
      hcross_inj.ncard_image, Set.ncard_coe_finset]
  let E1 := E_non.image (Sym2.map (dupLiftMap j))
  let E2 := E_cross.image (fun e ↦ s(dupLiftMap j (vertOfEdge false j e), sym2Mid j e))
  let E3 := E_cross.image (fun e ↦ s(dupLiftMap j (vertOfEdge true j e), sym2Mid j e))
  have hE_eq : H.edgeFinset' = E1 ∪ (E2 ∪ E3) := by
    ext e; induction e using Sym2.ind with | _ a b =>
    simp only [Subgraph.mem_edgeFinset', Subgraph.mem_edgeSet, Finset.mem_union, Finset.mem_image,
      Finset.mem_filter, E1, E2, E3, E_non, E_cross]
    constructor
    · rintro (⟨u, v, huv, heqj, rfl, rfl⟩ | ⟨e, he, hc, hi, heq⟩)
      · exact Or.inl ⟨s(u, v), ⟨huv, by simpa [isCrossEdge] using heqj⟩, rfl⟩
      · cases hi <;> [exact Or.inr (Or.inl ⟨e, ⟨he, hc⟩, heq.symm⟩);
          exact Or.inr (Or.inr ⟨e, ⟨he, hc⟩, heq.symm⟩)]
    · rintro (⟨e, ⟨he, hnc⟩, heq⟩ | ⟨e, ⟨he, hc⟩, heq⟩ | ⟨e, ⟨he, hc⟩, heq⟩)
      · induction e using Sym2.ind with | _ u v =>
        have huv : T₀.Adj u v := he; have heqj : u j = v j := by simpa [isCrossEdge] using hnc
        rw [Sym2.map_mk, Sym2.eq_iff] at heq
        rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          [exact Or.inl ⟨u, v, huv, heqj, rfl, rfl⟩;
            exact Or.inl ⟨v, u, huv.symm, heqj.symm, rfl, rfl⟩]
      · exact Or.inr ⟨e, he, hc, false, heq.symm⟩
      · exact Or.inr ⟨e, he, hc, true, heq.symm⟩
  have h1_23 : Disjoint E1 (E2 ∪ E3) := by
    rw [Finset.disjoint_left]; intro e h1 h23
    obtain ⟨e1, -, rfl⟩ := Finset.mem_image.mp h1
    induction e1 using Sym2.ind with | _ u v =>
    rw [Sym2.map_mk] at h23
    rcases Finset.mem_union.mp h23 with h2 | h3
    · obtain ⟨e2, -, heq⟩ := Finset.mem_image.mp h2
      rw [Sym2.eq_iff] at heq; rcases heq with ⟨_, hb⟩ | ⟨_, hb⟩
      · exact diag_ne_sym2Mid j v e2 hb.symm
      · exact diag_ne_sym2Mid j u e2 hb.symm
    · obtain ⟨e3, -, heq⟩ := Finset.mem_image.mp h3
      rw [Sym2.eq_iff] at heq; rcases heq with ⟨_, hb⟩ | ⟨_, hb⟩
      · exact diag_ne_sym2Mid j v e3 hb.symm
      · exact diag_ne_sym2Mid j u e3 hb.symm
  have h23 : Disjoint E2 E3 := by
    rw [Finset.disjoint_left]; intro e h2 h3
    obtain ⟨e2, -, rfl⟩ := Finset.mem_image.mp h2; obtain ⟨e3, -, heq⟩ := Finset.mem_image.mp h3
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨hl, _⟩ | ⟨hl, _⟩
    · have h := congrFun hl j.castSucc
      induction e2 using Sym2.ind with | _ u2 v2 =>
      induction e3 using Sym2.ind with | _ u3 v3 =>
      simp [dupLiftMap, vertOfEdge] at h
    · exact diag_ne_sym2Mid j (vertOfEdge true j e3) e2 hl
  have hE_inj (hi : Bool) :
      Set.InjOn (fun e ↦ s(dupLiftMap j (vertOfEdge hi j e), sym2Mid j e)) (E_cross : Set _) := by
    intro e1 he1 e2 he2 heq; rw [Sym2.eq_iff] at heq
    rcases heq with ⟨_, hm⟩ | ⟨hl, _⟩
    · exact hcross_inj he1 he2 hm
    · exact absurd hl (diag_ne_sym2Mid j (vertOfEdge hi j e1) e2)
  have hE_card : H.edgeFinset'.card = T₀.edgeFinset'.card + E_cross.card := by
    rw [hE_eq, Finset.card_union_of_disjoint h1_23, Finset.card_union_of_disjoint h23,
      Finset.card_image_of_injective _ (Sym2.map.injective (dupLiftMap_injective j)),
      Finset.card_image_of_injOn (hE_inj false), Finset.card_image_of_injOn (hE_inj true)]
    omega
  have hcoe_edge : Nat.card H.coe.edgeSet = H.edgeFinset'.card := by
    have hinj := Sym2.map.injective (Subtype.val_injective (p := (· ∈ H.verts)))
    rw [Nat.card_coe_set_eq, ← Set.ncard_image_of_injective _ hinj, H.image_coe_edgeSet_coe,
      ← H.coe_edgeFinset', Set.ncard_coe_finset]
  have hT₀_card : T₀.edgeFinset'.card + 1 = T₀.verts.ncard := by
    have hinj := Sym2.map.injective (Subtype.val_injective (p := (· ∈ T₀.verts)))
    have h1 : T₀.coe.edgeSet.ncard = T₀.edgeFinset'.card := by
      rw [← Set.ncard_image_of_injective _ hinj, T₀.image_coe_edgeSet_coe,
        ← T₀.coe_edgeFinset', Set.ncard_coe_finset]
    rw [← h1, hT₀.ncard_edgeSet_add_one, Nat.card_coe_set_eq]
  rw [hcoe_edge, hE_card, hV_card]; omega

private lemma connected_induce_L10 {d : ℕ} (j : Fin d) :
    ((hypercubeGraph (d + 1)).induce
      {z : Fin (d + 1) → Bool | z j.castSucc = true ∧ z (Fin.last d) = false}).Connected := by
  let L10 : Set (Fin (d + 1) → Bool) := {z | z j.castSucc = true ∧ z (Fin.last d) = false}
  let base : Fin (d + 1) → Bool := fun k ↦ k == j.castSucc
  have hbase : base ∈ L10 := ⟨by simp [base], by simp [base, (Fin.castSucc_lt_last j).ne']⟩
  have hreach : ∀ (w : ℕ) (x : Fin (d + 1) → Bool) (hx : x ∈ L10),
      #(Finset.univ.filter (fun k : Fin (d + 1) ↦ x k ≠ base k)) = w →
      ((hypercubeGraph (d + 1)).induce L10).Reachable ⟨x, hx⟩ ⟨base, hbase⟩ := by
    intro w; induction w with
    | zero =>
      intro x hx hw
      have hxb : x = base := funext fun k ↦ by_contra fun hne ↦ by
        have hk : k ∈ Finset.univ.filter (fun r ↦ x r ≠ base r) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ k, hne⟩
        exact absurd (Finset.card_pos.mpr ⟨k, hk⟩) (by omega)
      subst hxb; exact .rfl
    | succ w ih =>
      intro x hx hw
      obtain ⟨k, hk⟩ := Finset.card_pos.mp (w.succ_pos.trans_eq hw.symm)
      have hxk : x k ≠ base k := (Finset.mem_filter.mp hk).2
      have hk1 : k ≠ j.castSucc := fun h ↦ by subst h; exact hxk (hx.1.trans hbase.1.symm)
      have hk2 : k ≠ Fin.last d := fun h ↦ by subst h; exact hxk (hx.2.trans hbase.2.symm)
      let x' := Function.update x k (base k)
      have hx' : x' ∈ L10 := ⟨by simp [x', hk1.symm, hx.1], by simp [x', hk2.symm, hx.2]⟩
      have hadj : ((hypercubeGraph (d + 1)).induce L10).Adj ⟨x, hx⟩ ⟨x', hx'⟩ :=
        adj_hypercubeGraph_update x k hxk.symm
      have herase : Finset.univ.filter (fun r ↦ x' r ≠ base r) =
          (Finset.univ.filter (fun r ↦ x r ≠ base r)).erase k := by
        ext r; by_cases hrk : r = k <;> simp [x', hrk]
      exact hadj.reachable.trans (ih x' hx' (by rw [herase, Finset.card_erase_of_mem hk, hw]; rfl))
  let _ : Nonempty L10 := ⟨⟨base, hbase⟩⟩
  exact ⟨fun u v ↦ (hreach _ u.val u.property rfl).trans (hreach _ v.val v.property rfl).symm⟩

/-- Lifting an internally disjoint $S$-Steiner family from $Q_d$ to the diagonal
`dupLiftMap j '' S` in $Q_{d+1}$ adds one extra internally disjoint Steiner tree
routed through the off-diagonal subcube `z_j = true, z_{last} = false`. -/
theorem lift_duplicate {d k : ℕ} (j : Fin d) {S : Set (Fin d → Bool)}
    {T : Fin k → (hypercubeGraph d).Subgraph}
    (hT : (hypercubeGraph d).IsInternallyDisjointSteinerFamily S T) :
    ∃ T' : Fin (k + 1) → (hypercubeGraph (d + 1)).Subgraph,
      (hypercubeGraph (d + 1)).IsInternallyDisjointSteinerFamily (dupLiftMap j '' S) T' := by
  let S' : Set (Fin (d + 1) → Bool) := dupLiftMap j '' S
  let L10 : Set (Fin (d + 1) → Bool) := {z | z j.castSucc = true ∧ z (Fin.last d) = false}
  let attach10 : (Fin (d + 1) → Bool) → (Fin (d + 1) → Bool) :=
    fun z ↦ Function.update (Function.update z j.castSucc true) (Fin.last d) false
  have hattach10_L10 : ∀ z, attach10 z ∈ L10 := fun z ↦
    ⟨by simp [attach10, (Fin.castSucc_lt_last j).ne], by simp [attach10]⟩
  have hattach10_adj : ∀ x : Fin d → Bool,
      (hypercubeGraph (d + 1)).Adj (dupLiftMap j x) (attach10 (dupLiftMap j x)) := by
    intro x; cases hxj : x j
    · have heq : attach10 (dupLiftMap j x) = Function.update (dupLiftMap j x) j.castSucc true := by
        ext i; refine Fin.lastCases (by
          simp only [attach10, dupLiftMap, Function.update_self]
          rw [Function.update_of_ne (Fin.castSucc_lt_last j).ne', Fin.snoc_last, hxj])
          (fun t ↦ by by_cases htj : t = j <;> simp [attach10, htj, (Fin.castSucc_lt_last j).ne]) i
      rw [heq]; exact adj_hypercubeGraph_update _ j.castSucc (by simp [dupLiftMap, hxj])
    · have heq : attach10 (dupLiftMap j x) =
          Function.update (dupLiftMap j x) (Fin.last d) false := by
        ext i; refine Fin.lastCases (by simp [attach10]) (fun t ↦ by
          by_cases htj : t = j <;>
            simp [attach10, dupLiftMap, hxj, htj, (Fin.castSucc_lt_last j).ne]) i
      rw [heq]; exact adj_hypercubeGraph_update _ (Fin.last d) (by simp [dupLiftMap, hxj])
  obtain ⟨K₀, hK₀⟩ := (connected_induce_L10 j).exists_isSteinerTree
    {z : ↥L10 | ∃ s ∈ S', z.val = attach10 s}
  let K : (hypercubeGraph (d + 1)).Subgraph := K₀.map (Embedding.induce L10).toHom
  have hK_verts : K.verts ⊆ L10 := by rintro _ ⟨z, -, rfl⟩; exact z.property
  have hdisj : Disjoint S' K.verts := Set.disjoint_left.2 fun z ⟨x, _, hx⟩ hzK ↦ by
    have hL := hK_verts (hx ▸ hzK)
    have he1 : dupLiftMap j x j.castSucc = dupLiftMap j x (Fin.last d) := by simp [dupLiftMap]
    rw [hL.1, hL.2] at he1; exact Bool.false_ne_true.symm he1
  have hattach : ∀ z ∈ S', attach10 z ∈ K.verts ∧ (hypercubeGraph (d + 1)).Adj z (attach10 z) := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨⟨⟨attach10 (dupLiftMap j x), hattach10_L10 _⟩,
      hK₀.subset_verts ⟨dupLiftMap j x, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩, hattach10_adj x⟩
  let K' := attachLeaves K S' attach10 hdisj hattach
  have hK'_steiner : (hypercubeGraph (d + 1)).IsSteinerTree S' K' :=
    ⟨isTree_attachLeaves ((subgraphMapIso' _ Subtype.val_injective K₀).isTree_iff.mp hK₀.1)
      S' attach10 hdisj hattach, Set.subset_union_right⟩
  let T' : Fin (k + 1) → (hypercubeGraph (d + 1)).Subgraph :=
    Fin.snoc (fun i : Fin k ↦ liftTree j (T i)) K'
  refine ⟨T', fun i ↦ ?_, fun i j' hij ↦ ?_⟩
  · refine Fin.lastCases (motive := fun i ↦ (hypercubeGraph (d + 1)).IsSteinerTree S' (T' i))
      (by dsimp only [T']; rw [Fin.snoc_last]; exact hK'_steiner) (fun i₀ ↦ ?_) i
    dsimp only [T']; rw [Fin.snoc_castSucc]
    exact ⟨isTree_liftTree j (hT.isSteinerTree i₀).1,
      by rintro _ ⟨x, hx, rfl⟩; exact Or.inl ⟨x, (hT.isSteinerTree i₀).subset_verts hx, rfl⟩⟩
  · have hnotL10 : ∀ (i₀ : Fin k) (z : Fin (d + 1) → Bool),
        z ∈ (liftTree j (T i₀)).verts → z ∉ L10 := by
      rintro i₀ z (⟨x, -, rfl⟩ | ⟨e, -, -, rfl⟩) hzL
      · have h1 : dupLiftMap j x j.castSucc = dupLiftMap j x (Fin.last d) := by simp [dupLiftMap]
        rw [hzL.1, hzL.2] at h1; exact Bool.false_ne_true.symm h1
      · have h1 := hzL.1
        induction e using Sym2.ind with | _ u v => simp [sym2Mid, vertOfEdge] at h1
    have hK'_edge_L10 : ∀ e ∈ K'.edgeSet, ∃ w ∈ e, w ∈ L10 := by
      intro e he; rw [attachLeaves_edgeSet] at he
      rcases he with heK | ⟨⟨x, _⟩, -, rfl⟩
      · induction e using Sym2.ind with | _ u v =>
        exact ⟨u, Sym2.mem_mk_left _ _,
          hK_verts (K.mem_verts_of_mem_edge heK (Sym2.mem_mk_left _ _))⟩
      · exact ⟨attach10 x, Sym2.mem_mk_right _ _, hattach10_L10 x⟩
    have hpair (i₀ : Fin k) :
        (liftTree j (T i₀)).verts ∩ K'.verts = S' ∧
          Disjoint (liftTree j (T i₀)).edgeSet K'.edgeSet := by
      refine ⟨Set.ext fun z ↦ ⟨fun ⟨hz1, hz2⟩ ↦ ?_, ?_⟩, ?_⟩
      · rcases hz2 with hzK | hzS
        · exact absurd (hK_verts hzK) (hnotL10 i₀ z hz1)
        · exact hzS
      · rintro ⟨x, hx, rfl⟩
        exact ⟨Or.inl ⟨x, (hT.isSteinerTree i₀).subset_verts hx, rfl⟩, Or.inr ⟨x, hx, rfl⟩⟩
      · rw [Set.disjoint_left]; intro e he1 he2
        obtain ⟨w, hwe, hwL⟩ := hK'_edge_L10 e he2
        exact hnotL10 i₀ w ((liftTree j (T i₀)).mem_verts_of_mem_edge he1 hwe) hwL
    by_cases hi : i = Fin.last k
    · subst hi
      by_cases hj : j' = Fin.last k
      · subst hj; exact absurd rfl hij
      · obtain ⟨j₀, rfl⟩ := Fin.eq_castSucc_of_ne_last hj
        dsimp only [T']; rw [Fin.snoc_last, Fin.snoc_castSucc]
        exact ⟨(Set.inter_comm _ _).trans (hpair j₀).1, (hpair j₀).2.symm⟩
    · obtain ⟨i₀, rfl⟩ := Fin.eq_castSucc_of_ne_last hi
      by_cases hj : j' = Fin.last k
      · subst hj; dsimp only [T']; rw [Fin.snoc_castSucc, Fin.snoc_last]
        exact hpair i₀
      · obtain ⟨j₀, rfl⟩ := Fin.eq_castSucc_of_ne_last hj
        have hij₀ : i₀ ≠ j₀ := fun h ↦ hij (congrArg Fin.castSucc h)
        dsimp only [T']; rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
        refine ⟨Set.ext fun z ↦ ⟨fun ⟨hz1, hz2⟩ ↦ ?_, ?_⟩, ?_⟩
        · rcases hz1 with ⟨x₁, hx₁, rfl⟩ | ⟨e₁, he₁, hc₁, rfl⟩ <;>
            rcases hz2 with ⟨x₂, hx₂, heq⟩ | ⟨e₂, he₂, hc₂, heq⟩
          · obtain rfl := dupLiftMap_injective j heq
            exact ⟨x₂, hT.inter_verts_eq hij₀ ▸ ⟨hx₁, hx₂⟩, rfl⟩
          · exact absurd heq (diag_ne_sym2Mid j x₁ e₂)
          · exact absurd heq (diag_ne_sym2Mid j x₂ e₁)
          · have he12 : e₁ = e₂ := sym2Mid_injOn_cross j
              ⟨(T i₀).edgeSet_subset he₁, hc₁⟩ ⟨(T j₀).edgeSet_subset he₂, hc₂⟩ heq
            exact absurd (he12 ▸ he₁) (Set.disjoint_left.mp (hT.disjoint_edgeSet hij₀) · he₂)
        · rintro ⟨x, hx, rfl⟩
          exact ⟨Or.inl ⟨x, (hT.isSteinerTree i₀).subset_verts hx, rfl⟩,
            Or.inl ⟨x, (hT.isSteinerTree j₀).subset_verts hx, rfl⟩⟩
        · rw [Set.disjoint_left]; intro e he1 he2
          induction e using Sym2.ind with | _ a b =>
          rw [Subgraph.mem_edgeSet] at he1 he2
          rcases he1 with ⟨u₁, v₁, huv₁, -, rfl, rfl⟩ | ⟨e₁, he₁, hc₁, hi₁, h1⟩
          · rcases he2 with ⟨u₂, v₂, huv₂, -, h2a, h2b⟩ | ⟨e₂, he₂, hc₂, hi₂, h2⟩
            · obtain rfl := dupLiftMap_injective j h2a
              obtain rfl := dupLiftMap_injective j h2b
              exact Set.disjoint_left.mp (hT.disjoint_edgeSet hij₀)
                ((T i₀).mem_edgeSet.mpr huv₁) ((T j₀).mem_edgeSet.mpr huv₂)
            · rw [Sym2.eq_iff] at h2
              rcases h2 with ⟨_, hb⟩ | ⟨ha, _⟩
              · exact diag_ne_sym2Mid j v₁ e₂ hb
              · exact diag_ne_sym2Mid j u₁ e₂ ha
          · rcases he2 with ⟨u₂, v₂, huv₂, -, rfl, rfl⟩ | ⟨e₂, he₂, hc₂, hi₂, h2⟩
            · rw [Sym2.eq_iff] at h1
              rcases h1 with ⟨_, hb⟩ | ⟨ha, _⟩
              · exact diag_ne_sym2Mid j v₂ e₁ hb
              · exact diag_ne_sym2Mid j u₂ e₁ ha
            · have hm_eq := h1.symm.trans h2
              rw [Sym2.eq_iff] at hm_eq
              have hmeq : sym2Mid j e₁ = sym2Mid j e₂ := by
                rcases hm_eq with ⟨_, hm⟩ | ⟨hx, _⟩
                · exact hm
                · exact absurd hx (diag_ne_sym2Mid j (vertOfEdge hi₁ j e₁) e₂)
              have he12 : e₁ = e₂ := sym2Mid_injOn_cross j
                ⟨(T i₀).edgeSet_subset he₁, hc₁⟩ ⟨(T j₀).edgeSet_subset he₂, hc₂⟩ hmeq
              exact Set.disjoint_left.mp (hT.disjoint_edgeSet hij₀) he₁ (he12 ▸ he₂)


end CoordinateLifting

end SimpleGraph
