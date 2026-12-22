module

public import PaperLib.Combinatorics.StructuralDecomposition.PlanarColoring

/-!
# DP-Coloring, Online DP-Paintability, and Vertex-Deletion Lifting

Develops correspondence coloring (DP-coloring, Dvořák--Postle 2018) and online DP-paintability
(Kim--Kostochka--Li--Zhu 2020) on canonical `SimpleGraph` carriers under standard Lean axioms:
DP-covers (`SimpleGraph.DPCover`), transversals and partial transversals, DP-colorability
(`SimpleGraph.IsDPColorable`), `SimpleGraph.dpChromaticNumber`, the multi-round online game
(`SimpleGraph.IsDPPaintable`), `SimpleGraph.dpPaintNumber`, one-step `Delete` and `DeleteSave`
lifting (`SimpleGraph.IsDPPaintable.of_delete_step`,
`SimpleGraph.IsDPPaintable.of_deleteSave_step`), the finite hierarchy $\chi(G) \le \mathrm{ch}(G)
\le \chi_{\mathrm{DP}}(G) \le \chi_{\mathrm{DPP}}(G) \le |V(G)|$, and $\mathrm{ch}(C_4) = 2 < 3 =
\chi_{\mathrm{DP}}(C_4) = \chi_{\mathrm{DPP}}(C_4)$ on `cycleGraph 4`.

## Main declarations

* `SimpleGraph.DPCover`, `SimpleGraph.DPCover.HasTransversal`,
  `SimpleGraph.DPCover.HasPartialTransversal`, `SimpleGraph.IsDPColorable`,
  `SimpleGraph.dpChromaticNumber`, `SimpleGraph.IsDPColorable.isChoosable`.
* `SimpleGraph.IsDPPaintable`, `SimpleGraph.IsDPPaintable.step`, `SimpleGraph.dpPaintNumber`,
  `SimpleGraph.IsDPPaintable.isDPColorable`, `SimpleGraph.IsDPPaintable.of_delete_step`,
  `SimpleGraph.IsDPPaintable.of_deleteSave_step`.
* `SimpleGraph.isDPPaintable_nat_card`, `SimpleGraph.listChromaticNumber_le_dpChromaticNumber`,
  `SimpleGraph.dpChromaticNumber_le_dpPaintNumber`.

## References

* Yuxuan Yang, *Weak degeneracy of regular graphs*, arXiv:2309.12670 (2023) (source licensed
  under CC BY 4.0).
-/

public section

namespace SimpleGraph

private lemma sigma_fin_mk_eq {α : Type*} {m : α → ℕ} {a b : α} (hab : a = b)
    {i : Fin (m a)} {j : Fin (m b)} (hij : i.val = j.val) :
    (⟨a, i⟩ : Σ x : α, Fin (m x)) = ⟨b, j⟩ := by
  subst hab; exact congrArg (Sigma.mk a) (Fin.ext hij)

/-! ### 1. DP-Covers, Transversals, and DP-Chromatic Number -/

section DPCover

variable {V W : Type*}

/-- A *DP-cover* (correspondence cover, Dvořák--Postle 2018) of a simple graph `G` with fiber-size
assignment `g : V → ℕ` is a simple graph on `Σ v : V, Fin (g v)` in which fibers are independent,
non-adjacent vertices of `G` have no cover edges between fibers, and cover edges across any edge
of `G` form a partial matching. -/
@[ext]
structure DPCover {V : Type*} (G : SimpleGraph V) (g : V → ℕ) where
  /-- Cover graph on the disjoint union of vertex fibers `Σ v : V, Fin (g v)`. -/
  graph : SimpleGraph (Σ v : V, Fin (g v))
  /-- Every fiber `{v} × Fin (g v)` is an independent set in `graph`. -/
  not_adj_same_fiber : ∀ (v : V) (i j : Fin (g v)), ¬ graph.Adj ⟨v, i⟩ ⟨v, j⟩
  /-- Non-adjacent vertices of `G` have no cover edges between their fibers. -/
  not_adj_of_not_adj : ∀ {u v : V} (i : Fin (g u)) (j : Fin (g v)),
    ¬ G.Adj u v → ¬ graph.Adj ⟨u, i⟩ ⟨v, j⟩
  /-- Across any edge of `G`, cover edges between fibers form a partial matching. -/
  adj_unique_right : ∀ {u v : V}, G.Adj u v → ∀ (i : Fin (g u)) (j₁ j₂ : Fin (g v)),
    graph.Adj ⟨u, i⟩ ⟨v, j₁⟩ → graph.Adj ⟨u, i⟩ ⟨v, j₂⟩ → j₁ = j₂

/-- Left uniqueness of cover edges across an edge `G.Adj u v` in a `DPCover`. -/
theorem DPCover.adj_unique_left {G : SimpleGraph V} {g : V → ℕ} (C : G.DPCover g)
    {u v : V} (huv : G.Adj u v) (i₁ i₂ : Fin (g u)) (j : Fin (g v))
    (h₁ : C.graph.Adj ⟨u, i₁⟩ ⟨v, j⟩) (h₂ : C.graph.Adj ⟨u, i₂⟩ ⟨v, j⟩) : i₁ = i₂ :=
  C.adj_unique_right huv.symm j i₁ i₂ h₁.symm h₂.symm

/-- The edgeless DP-cover on `G` with fiber sizes `g`. -/
@[expose] def DPCover.bot (G : SimpleGraph V) (g : V → ℕ) : G.DPCover g :=
  ⟨⊥, fun _ _ _ ↦ id, fun _ _ _ ↦ id, fun _ _ _ _ h ↦ h.elim⟩

@[simp, grind =]
theorem DPCover.bot_graph (G : SimpleGraph V) (g : V → ℕ) : (DPCover.bot G g).graph = ⊥ := rfl

/-- Canonical `Inhabited` instance on `G.DPCover g` via the edgeless cover. -/
instance instInhabitedDPCover (G : SimpleGraph V) (g : V → ℕ) : Inhabited (G.DPCover g) :=
  ⟨DPCover.bot G g⟩

/-- Restriction of a DP-cover `C : G.DPCover g` to an induced subgraph `G.induce S`. -/
@[expose] def DPCover.induce {G : SimpleGraph V} {g : V → ℕ} (C : G.DPCover g) (S : Set V) :
    (G.induce S).DPCover (fun v : S ↦ g v.val) where
  graph := C.graph.comap fun p : Σ v : S, Fin (g v.val) ↦ (⟨p.1.val, p.2⟩ : Σ x : V, Fin (g x))
  not_adj_same_fiber v i j h := C.not_adj_same_fiber v.val i j h
  not_adj_of_not_adj {u v} i j hnot h := C.not_adj_of_not_adj (u := u.val) (v := v.val) i j hnot h
  adj_unique_right {u v} huv i j₁ j₂ h₁ h₂ :=
    C.adj_unique_right (u := u.val) (v := v.val) huv i j₁ j₂ h₁ h₂

@[simp, grind =]
theorem DPCover.induce_graph_adj {G : SimpleGraph V} {g : V → ℕ} (C : G.DPCover g) (S : Set V)
    {p q : Σ v : S, Fin (g v.val)} :
    (C.induce S).graph.Adj p q ↔ C.graph.Adj ⟨p.1.val, p.2⟩ ⟨q.1.val, q.2⟩ := Iff.rfl

/-- Fiberwise restriction of a DP-cover `C : G.DPCover g` along `∀ v, Fin (g' v) ↪ Fin (g v)`. -/
@[expose] def DPCover.embedFiber {G : SimpleGraph V} {g g' : V → ℕ} (C : G.DPCover g)
    (emb : ∀ v : V, Fin (g' v) ↪ Fin (g v)) : G.DPCover g' where
  graph := C.graph.comap fun p : Σ v : V, Fin (g' v) ↦ ⟨p.1, emb p.1 p.2⟩
  not_adj_same_fiber v i j h := C.not_adj_same_fiber v (emb v i) (emb v j) h
  not_adj_of_not_adj {u v} i j hnot h := C.not_adj_of_not_adj (emb u i) (emb v j) hnot h
  adj_unique_right {u v} huv i j₁ j₂ h₁ h₂ :=
    (emb v).injective (C.adj_unique_right huv (emb u i) (emb v j₁) (emb v j₂) h₁ h₂)

@[simp, grind =]
theorem DPCover.embedFiber_graph_adj {G : SimpleGraph V} {g g' : V → ℕ} (C : G.DPCover g)
    (emb : ∀ v : V, Fin (g' v) ↪ Fin (g v)) {p q : Σ v : V, Fin (g' v)} :
    (C.embedFiber emb).graph.Adj p q ↔ C.graph.Adj ⟨p.1, emb p.1 p.2⟩ ⟨q.1, emb q.1 q.2⟩ := Iff.rfl

/-- Pullback of a DP-cover along a graph isomorphism `e : G ≃g H`. -/
@[expose] def DPCover.comapIso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {g : W → ℕ}
    (C : H.DPCover g) : G.DPCover (g ∘ e) where
  graph := C.graph.comap fun p : Σ v : V, Fin (g (e v)) ↦ ⟨e p.1, p.2⟩
  not_adj_same_fiber v i j h := C.not_adj_same_fiber (e v) i j h
  not_adj_of_not_adj i j hnot h := C.not_adj_of_not_adj i j (mt e.map_adj_iff.mp hnot) h
  adj_unique_right huv i j₁ j₂ h₁ h₂ :=
    C.adj_unique_right (e.map_adj_iff.mpr huv) i j₁ j₂ h₁ h₂

@[simp, grind =]
theorem DPCover.comapIso_graph_adj {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {g : W → ℕ} (C : H.DPCover g) {p q : Σ v : V, Fin (g (e v))} :
    (C.comapIso e).graph.Adj p q ↔ C.graph.Adj ⟨e p.1, p.2⟩ ⟨e q.1, q.2⟩ := Iff.rfl

/-- A DP-cover `C` *admits a transversal* avoiding cover edges across edges of `G`. -/
@[expose] def DPCover.HasTransversal {G : SimpleGraph V} {g : V → ℕ} (C : G.DPCover g) : Prop :=
  ∃ c : ∀ v : V, Fin (g v), ∀ ⦃u v : V⦄, G.Adj u v → ¬ C.graph.Adj ⟨u, c u⟩ ⟨v, c v⟩

/-- Definitional expansion of `SimpleGraph.DPCover.HasTransversal`. -/
theorem DPCover.hasTransversal_def {G : SimpleGraph V} {g : V → ℕ} (C : G.DPCover g) :
    C.HasTransversal =
      ∃ c : ∀ v : V, Fin (g v), ∀ ⦃u v : V⦄, G.Adj u v → ¬ C.graph.Adj ⟨u, c u⟩ ⟨v, c v⟩ := rfl

@[simp, grind =]
theorem DPCover.hasTransversal_iff {G : SimpleGraph V} {g : V → ℕ} {C : G.DPCover g} :
    C.HasTransversal ↔
      ∃ c : ∀ v : V, Fin (g v), ∀ ⦃u v : V⦄, G.Adj u v → ¬ C.graph.Adj ⟨u, c u⟩ ⟨v, c v⟩ := Iff.rfl

/-- Lifting a transversal from `C.embedFiber emb` back to `C`. -/
theorem DPCover.HasTransversal.of_embedFiber {G : SimpleGraph V} {g g' : V → ℕ} {C : G.DPCover g}
    {emb : ∀ v : V, Fin (g' v) ↪ Fin (g v)} (h : (C.embedFiber emb).HasTransversal) :
    C.HasTransversal := let ⟨c, hc⟩ := h; ⟨fun v ↦ emb v (c v), fun _ _ huv ↦ hc huv⟩

/-- A DP-cover `C` *admits a partial transversal* on `S : Set V`. -/
@[expose] def DPCover.HasPartialTransversal {G : SimpleGraph V} {g : V → ℕ} (C : G.DPCover g)
    (S : Set V) : Prop :=
  ∃ c : ∀ v : S, Fin (g v.val), ∀ ⦃u v : S⦄, G.Adj u.val v.val →
      ¬ C.graph.Adj ⟨u.val, c u⟩ ⟨v.val, c v⟩

/-- Definitional expansion of `SimpleGraph.DPCover.HasPartialTransversal`. -/
theorem DPCover.hasPartialTransversal_def {G : SimpleGraph V} {g : V → ℕ} (C : G.DPCover g)
    (S : Set V) : C.HasPartialTransversal S = ∃ c : ∀ v : S, Fin (g v.val),
      ∀ ⦃u v : S⦄, G.Adj u.val v.val → ¬ C.graph.Adj ⟨u.val, c u⟩ ⟨v.val, c v⟩ := rfl

@[simp, grind =]
theorem DPCover.hasPartialTransversal_iff {G : SimpleGraph V} {g : V → ℕ} {C : G.DPCover g}
    {S : Set V} : C.HasPartialTransversal S ↔ ∃ c : ∀ v : S, Fin (g v.val),
      ∀ ⦃u v : S⦄, G.Adj u.val v.val → ¬ C.graph.Adj ⟨u.val, c u⟩ ⟨v.val, c v⟩ := Iff.rfl

/-- A partial transversal of `C` on `S` is equivalently a transversal of `C.induce S`. -/
theorem DPCover.hasPartialTransversal_iff_induce {G : SimpleGraph V} {g : V → ℕ} (C : G.DPCover g)
    (S : Set V) : C.HasPartialTransversal S ↔ (C.induce S).HasTransversal := Iff.rfl

/-- A partial transversal of `C` on `Set.univ` is equivalent to a full transversal of `C`. -/
theorem DPCover.hasPartialTransversal_univ_iff {G : SimpleGraph V} {g : V → ℕ} (C : G.DPCover g) :
    C.HasPartialTransversal Set.univ ↔ C.HasTransversal :=
  ⟨fun ⟨c, hc⟩ ↦ ⟨fun v ↦ c ⟨v, trivial⟩,
      fun u v huv ↦ hc (u := ⟨u, trivial⟩) (v := ⟨v, trivial⟩) huv⟩,
    fun ⟨c, hc⟩ ↦ ⟨fun v ↦ c v.val, fun _ _ huv ↦ hc huv⟩⟩

/-- Lifting a partial transversal from `C.embedFiber emb` back to `C`. -/
theorem DPCover.HasPartialTransversal.of_embedFiber {G : SimpleGraph V} {g g' : V → ℕ}
    {C : G.DPCover g} {emb : ∀ v : V, Fin (g' v) ↪ Fin (g v)} {S : Set V}
    (h : (C.embedFiber emb).HasPartialTransversal S) : C.HasPartialTransversal S :=
  let ⟨c, hc⟩ := h; ⟨fun v ↦ emb v.val (c v), fun _ _ huv ↦ hc huv⟩

/-- A simple graph `G` is *`f`-DP-colorable* if every `f`-DP-cover of `G` admits a transversal. -/
@[expose] def IsDPColorable (G : SimpleGraph V) (f : V → ℕ) : Prop :=
  ∀ C : G.DPCover f, C.HasTransversal

/-- Definitional expansion of `SimpleGraph.IsDPColorable`. -/
theorem isDPColorable_def (G : SimpleGraph V) (f : V → ℕ) :
    G.IsDPColorable f = ∀ C : G.DPCover f, C.HasTransversal := rfl

@[simp, grind =]
theorem isDPColorable_iff {G : SimpleGraph V} {f : V → ℕ} :
    G.IsDPColorable f ↔ ∀ C : G.DPCover f, C.HasTransversal := Iff.rfl

/-- The *DP-chromatic number* $\chi_{\mathrm{DP}}(G) \in \mathbb{N}$ of `G`. -/
@[expose] noncomputable def dpChromaticNumber (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | G.IsDPColorable (fun _ ↦ k)}

/-- Definitional expansion of `SimpleGraph.dpChromaticNumber`. -/
theorem dpChromaticNumber_def (G : SimpleGraph V) :
    G.dpChromaticNumber = sInf {k : ℕ | G.IsDPColorable (fun _ ↦ k)} := rfl

/-- If `G` is `f`-DP-colorable, then `1 ≤ f v` at every vertex `v : V`. -/
theorem IsDPColorable.one_le {G : SimpleGraph V} {f : V → ℕ} (h : G.IsDPColorable f) (v : V) :
    1 ≤ f v := let ⟨c, _⟩ := h (DPCover.bot G f); (c v).pos

/-- Fiber-size monotonicity of DP-colorability (`f₁ ≤ f₂`). -/
theorem IsDPColorable.mono {G : SimpleGraph V} {f₁ f₂ : V → ℕ} (hle : ∀ v : V, f₁ v ≤ f₂ v)
    (h : G.IsDPColorable f₁) : G.IsDPColorable f₂ :=
  fun C ↦ (h (C.embedFiber fun v ↦ Fin.castLEEmb (hle v))).of_embedFiber

private lemma Iso.isDPColorable_imp {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {f : W → ℕ} (hH : H.IsDPColorable f) : G.IsDPColorable (f ∘ e) := by
  intro C
  let C_inv : H.DPCover (fun w ↦ f (e (e.symm w))) := C.comapIso e.symm
  let emb : ∀ w : W, Fin (f w) ↪ Fin (f (e (e.symm w))) :=
    fun w ↦ Fin.castLEEmb (le_of_eq (congrArg f (e.apply_symm_apply w).symm))
  obtain ⟨c, hc⟩ := (hH (C_inv.embedFiber emb)).of_embedFiber
  let pick : ∀ v : V, Fin (f (e v)) :=
    fun v ↦ Fin.cast (congrArg (f ∘ e) (e.symm_apply_apply v)) (c (e v))
  refine ⟨pick, fun u v huv hadj ↦ hc (e.map_adj_iff.mpr huv) ?_⟩
  rw [DPCover.comapIso_graph_adj]; dsimp only
  have hu := sigma_fin_mk_eq (m := fun x ↦ f (e x)) (i := c (e u)) (j := pick u)
    (e.symm_apply_apply u) rfl
  have hv := sigma_fin_mk_eq (m := fun x ↦ f (e x)) (i := c (e v)) (j := pick v)
    (e.symm_apply_apply v) rfl
  rwa [hu, hv]

/-- Graph isomorphisms preserve and reflect `f`-DP-colorability along vertex pullback. -/
theorem Iso.isDPColorable_comp_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {f : W → ℕ} : G.IsDPColorable (f ∘ e) ↔ H.IsDPColorable f :=
  ⟨fun hG ↦ (e.symm.isDPColorable_imp hG).mono fun w ↦ le_of_eq (congrArg f (e.apply_symm_apply w)),
    e.isDPColorable_imp⟩

/-- Graph isomorphisms preserve and reflect uniform `k`-DP-colorability. -/
theorem Iso.isDPColorable_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {k : ℕ} :
    G.IsDPColorable (fun _ ↦ k) ↔ H.IsDPColorable (fun _ ↦ k) :=
  e.isDPColorable_comp_iff (f := fun _ ↦ k)

/-- Graph isomorphisms preserve the DP-chromatic number. -/
theorem Iso.dpChromaticNumber_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.dpChromaticNumber = H.dpChromaticNumber := by
  simp only [dpChromaticNumber]; congr 1; ext k; exact e.isDPColorable_iff

/-- Every `f`-DP-colorable graph is `L`-list-colorable whenever `f v ≤ (L v).card` for all `v`. -/
theorem IsDPColorable.isListColorable {G : SimpleGraph V} {f : V → ℕ} {L : V → Finset ℕ}
    (hL : ∀ v : V, f v ≤ (L v).card) (h : G.IsDPColorable f) : G.IsListColorable L := by
  have hex : ∀ v : V, ∃ S ⊆ L v, S.card = f v := fun v ↦ Finset.exists_subset_card_eq (hL v)
  let φ : ∀ v : V, Fin (f v) ↪ ℕ :=
    fun v ↦ ((hex v).choose.orderEmbOfFin (hex v).choose_spec.2).toEmbedding
  have hφ_mem : ∀ (v : V) (i : Fin (f v)), φ v i ∈ L v := fun v i ↦
    (hex v).choose_spec.1 (Finset.orderEmbOfFin_mem (hex v).choose (hex v).choose_spec.2 i)
  let C : G.DPCover f :=
    { graph := { Adj p q := G.Adj p.1 q.1 ∧ φ p.1 p.2 = φ q.1 q.2
                 symm := ⟨fun _ _ ⟨hadj, heq⟩ ↦ ⟨hadj.symm, heq.symm⟩⟩
                 loopless := ⟨fun p ⟨hadj, _⟩ ↦ G.loopless.irrefl p.1 hadj⟩ }
      not_adj_same_fiber := fun v _ _ ⟨hadj, _⟩ ↦ G.loopless.irrefl v hadj
      not_adj_of_not_adj := fun _ _ hnot ⟨hadj, _⟩ ↦ hnot hadj
      adj_unique_right := fun {_ v} _ _ _ _ ⟨_, h₁⟩ ⟨_, h₂⟩ ↦ (φ v).injective (h₁.symm.trans h₂) }
  obtain ⟨idx, hidx⟩ := h C
  exact isListColorable_iff.mpr ⟨fun v ↦ φ v (idx v),
    isListColoring_iff.mpr ⟨fun v ↦ hφ_mem v (idx v), fun _ _ huv heq ↦ hidx huv ⟨huv, heq⟩⟩⟩

/-- Every uniformly `k`-DP-colorable graph is `k`-choosable. -/
theorem IsDPColorable.isChoosable {G : SimpleGraph V} {k : ℕ}
    (h : G.IsDPColorable (fun _ ↦ k)) : G.IsChoosable k :=
  isChoosable_iff.mpr fun _ hL ↦ h.isListColorable hL

/-- Every uniformly `k`-DP-colorable graph is `k`-colorable. -/
theorem IsDPColorable.colorable {G : SimpleGraph V} {k : ℕ}
    (h : G.IsDPColorable (fun _ ↦ k)) : G.Colorable k := h.isChoosable.colorable

end DPCover

/-! ### 2. Online DP-Paintability and DP-Paint Number -/

section DPPaintable

/-- Online *`t`-DP-paintability* of a simple graph `G` with token assignment `t : V → ℕ`
(Kim--Kostochka--Li--Zhu 2020), defined inductively over rounds in which Lister presents sizes
`g ≤ t` (`0 < g v` somewhere) and `C : G.DPCover g`, and Painter responds with a partial
transversal `S = sel g C` leaving `(G.induce Sᶜ, t - g)` DP-paintable. See
`SimpleGraph.IsDPPaintable.step` for the existential round constructor. -/
inductive IsDPPaintable.{u} : ∀ {V : Type u}, SimpleGraph V → (V → ℕ) → Prop
  | empty {V : Type u} [IsEmpty V] (G : SimpleGraph V) (t : V → ℕ) : IsDPPaintable G t
  | step' {V : Type u} [Nonempty V] {G : SimpleGraph V} {t : V → ℕ}
      (hpos : ∀ v : V, 1 ≤ t v) (sel : ∀ (g : V → ℕ), G.DPCover g → Set V)
      (htrans : ∀ (g : V → ℕ), (∀ v, g v ≤ t v) → (∃ v, 0 < g v) →
        ∀ C : G.DPCover g, C.HasPartialTransversal (sel g C))
      (hnext : ∀ (g : V → ℕ), (∀ v, g v ≤ t v) → (∃ v, 0 < g v) → ∀ C : G.DPCover g,
        IsDPPaintable (G.induce (sel g C)ᶜ) (fun v : ((sel g C)ᶜ : Set V) ↦ t v.val - g v.val)) :
      IsDPPaintable G t

/-- Existential round constructor for `SimpleGraph.IsDPPaintable`. -/
theorem IsDPPaintable.step.{u} {V : Type u} [Nonempty V] {G : SimpleGraph V} {t : V → ℕ}
    (hpos : ∀ v : V, 1 ≤ t v)
    (hplay : ∀ (g : V → ℕ), (∀ v, g v ≤ t v) → (∃ v, 0 < g v) →
      ∀ C : G.DPCover g, ∃ S : Set V, C.HasPartialTransversal S ∧
        IsDPPaintable (G.induce Sᶜ) (fun v : (Sᶜ : Set V) ↦ t v.val - g v.val)) :
    IsDPPaintable G t := by
  classical
  let sel (g : V → ℕ) (C : G.DPCover g) : Set V :=
    if h : (∀ v, g v ≤ t v) ∧ (∃ v, 0 < g v) then (hplay g h.1 h.2 C).choose else ∅
  refine .step' hpos sel (fun g hle hgp C ↦ ?_) (fun g hle hgp C ↦ ?_)
  · have hd : sel g C = (hplay g hle hgp C).choose := by simp [sel, hle, hgp]
    exact hd ▸ (hplay g hle hgp C).choose_spec.1
  · have hd : sel g C = (hplay g hle hgp C).choose := by simp [sel, hle, hgp]
    exact hd ▸ (hplay g hle hgp C).choose_spec.2

section BasicAPI

variable {V W : Type*}

/-- The *DP-paint number* $\chi_{\mathrm{DPP}}(G) \in \mathbb{N}$ of `G`. -/
@[expose] noncomputable def dpPaintNumber (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | G.IsDPPaintable (fun _ ↦ k)}

/-- Definitional expansion of `SimpleGraph.dpPaintNumber`. -/
theorem dpPaintNumber_def (G : SimpleGraph V) :
    G.dpPaintNumber = sInf {k : ℕ | G.IsDPPaintable (fun _ ↦ k)} := rfl

/-- If `G` is `t`-DP-paintable, then `1 ≤ t v` for every vertex `v : V`. -/
theorem IsDPPaintable.one_le {G : SimpleGraph V} {t : V → ℕ} (h : G.IsDPPaintable t) (v : V) :
    1 ≤ t v := by cases h with | empty => exact isEmptyElim v | step' hpos _ _ _ => exact hpos v

/-- On a nonempty vertex type, `(fun _ ↦ k)`-DP-paintability implies `0 < k`. -/
theorem IsDPPaintable.pos_of_nonempty [Nonempty V] {G : SimpleGraph V} {k : ℕ}
    (h : G.IsDPPaintable (fun _ ↦ k)) : 0 < k := let ⟨v⟩ := ‹Nonempty V›; h.one_le v

/-- Token monotonicity of DP-paintability (`t₁ ≤ t₂`). -/
theorem IsDPPaintable.mono {G : SimpleGraph V} {t₁ t₂ : V → ℕ}
    (hle : ∀ v : V, t₁ v ≤ t₂ v) (h : G.IsDPPaintable t₁) : G.IsDPPaintable t₂ := by
  induction h with
  | empty G _ => exact .empty G t₂
  | @step' U _ _ t₁' hpos sel htrans _ ih =>
    refine .step (fun v ↦ (hpos v).trans (hle v)) fun g hg_le ⟨v₀, hv₀⟩ C ↦ ?_
    let g' : U → ℕ := fun v ↦ min (g v) (t₁' v)
    have hg'_le : ∀ v, g' v ≤ t₁' v := fun _ ↦ Nat.min_le_right _ _
    have hg'_pos : ∃ v, 0 < g' v := ⟨v₀, lt_min hv₀ (hpos v₀)⟩
    let C' := C.embedFiber fun v ↦ Fin.castLEEmb (Nat.min_le_left (g v) (t₁' v))
    refine ⟨sel g' C', (htrans g' hg'_le hg'_pos C').of_embedFiber,
      ih g' hg'_le hg'_pos C' fun v ↦ ?_⟩
    have := hle v.val; have := hg_le v.val; dsimp only [g']; omega

private lemma Iso.isDPPaintable_imp {H : SimpleGraph W} {t : W → ℕ} (hH : H.IsDPPaintable t) :
    ∀ {V : Type*} {G : SimpleGraph V} (e : G ≃g H), G.IsDPPaintable (t ∘ e) := by
  induction hH with
  | empty _ t' => intro V G e; have : IsEmpty V := e.toEquiv.isEmpty; exact .empty G (t' ∘ e)
  | @step' U instU H' t' hpos sel htrans _ ih =>
    intro V G e; let ⟨u₀⟩ := instU; have : Nonempty V := ⟨e.symm u₀⟩
    refine .step (fun v ↦ hpos (e v)) fun g hg_le ⟨v₀, hv₀⟩ C ↦ ?_
    let g_U : U → ℕ := fun w ↦ g (e.symm w)
    have hg_U_le : ∀ w : U, g_U w ≤ t' w := fun w ↦ by
      simpa [g_U, Function.comp_apply, e.apply_symm_apply] using hg_le (e.symm w)
    have hg_U_pos : ∃ w : U, 0 < g_U w := ⟨e v₀, by simpa [g_U, e.symm_apply_apply] using hv₀⟩
    let C_U := C.comapIso e.symm; let S' : Set U := sel g_U C_U; let S : Set V := {v : V | e v ∈ S'}
    have hS : C.HasPartialTransversal S := by
      obtain ⟨c', hc'⟩ := htrans g_U hg_U_le hg_U_pos C_U
      let pick : ∀ v : S, Fin (g v.val) :=
        fun v ↦ Fin.cast (congrArg g (e.symm_apply_apply v.val)) (c' ⟨e v.val, v.property⟩)
      refine ⟨pick, fun u v huv hadj ↦
        hc' (u := ⟨e u.val, u.property⟩) (v := ⟨e v.val, v.property⟩) (e.map_adj_iff.mpr huv) ?_⟩
      rw [DPCover.comapIso_graph_adj]; dsimp only
      have hu := sigma_fin_mk_eq (m := g) (i := c' ⟨e u.val, u.property⟩) (j := pick u)
        (e.symm_apply_apply u.val) rfl
      have hv := sigma_fin_mk_eq (m := g) (i := c' ⟨e v.val, v.property⟩) (j := pick v)
        (e.symm_apply_apply v.val) rfl
      rwa [hu, hv]
    let e_compl : G.induce Sᶜ ≃g H'.induce S'ᶜ :=
      { toFun := fun v ↦ ⟨e v.val, v.property⟩
        invFun := fun w ↦ ⟨e.symm w.val, fun hm ↦ w.property
            (by simpa [S, e.apply_symm_apply] using hm)⟩
        left_inv := fun v ↦ Subtype.ext (e.symm_apply_apply v.val)
        right_inv := fun w ↦ Subtype.ext (e.apply_symm_apply w.val)
        map_rel_iff' := e.map_adj_iff }
    refine ⟨S, hS, (ih g_U hg_U_le hg_U_pos C_U e_compl).mono fun v ↦ ?_⟩
    change t' (e v.val) - g (e.symm (e v.val)) ≤ t' (e v.val) - g v.val; rw [e.symm_apply_apply]

/-- Graph isomorphisms preserve and reflect `t`-DP-paintability along vertex pullback. -/
theorem Iso.isDPPaintable_comp_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {t : W → ℕ} : G.IsDPPaintable (t ∘ e) ↔ H.IsDPPaintable t :=
  ⟨fun hG ↦ (Iso.isDPPaintable_imp hG e.symm).mono
      fun w ↦ le_of_eq (congrArg t (e.apply_symm_apply w)), fun hH ↦ Iso.isDPPaintable_imp hH e⟩

/-- Graph isomorphisms preserve and reflect uniform `k`-DP-paintability. -/
theorem Iso.isDPPaintable_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {k : ℕ} :
    G.IsDPPaintable (fun _ ↦ k) ↔ H.IsDPPaintable (fun _ ↦ k) :=
  e.isDPPaintable_comp_iff (t := fun _ ↦ k)

/-- Graph isomorphisms preserve the DP-paint number. -/
theorem Iso.dpPaintNumber_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.dpPaintNumber = H.dpPaintNumber := by
  simp only [dpPaintNumber]; congr 1; ext k; exact e.isDPPaintable_iff

/-- Every `f`-DP-paintable simple graph is `f`-DP-colorable. -/
theorem IsDPPaintable.isDPColorable {G : SimpleGraph V} {f : V → ℕ}
    (h : G.IsDPPaintable f) : G.IsDPColorable f := by
  intro C; cases h with
  | empty => exact ⟨isEmptyElim, fun u _ _ ↦ isEmptyElim u⟩
  | step' hpos sel htrans hnext =>
    let v₀ := Classical.arbitrary V
    have hS : C.HasPartialTransversal (sel f C) := htrans f (fun _ ↦ le_rfl) ⟨v₀, hpos v₀⟩ C
    have hrem := hnext f (fun _ ↦ le_rfl) ⟨v₀, hpos v₀⟩ C
    have hS_univ : sel f C = Set.univ := Set.eq_univ_of_forall fun v ↦ by
      by_contra hv; have h1 : 1 ≤ f v - f v := hrem.one_le ⟨v, hv⟩; omega
    exact C.hasPartialTransversal_univ_iff.mp (hS_univ ▸ hS)

end BasicAPI

/-! ### 3. One-Step Delete-Lifting and DeleteSave-Lifting -/

section Lifting

private def pullbackCoverCompl.{u} {U V : Type u} {H : SimpleGraph U} {G : SimpleGraph V}
    {g : V → ℕ} {g' : U → ℕ} {u : V} (e : H ≃g G.induce ({u}ᶜ : Set V)) (C : G.DPCover g)
    (emb : ∀ x : U, Fin (g' x) ↪ Fin (g (e x).val)) : H.DPCover g' where
  graph := C.graph.comap fun p : Σ x : U, Fin (g' x) ↦ ⟨(e p.1).val, emb p.1 p.2⟩
  not_adj_same_fiber x i j h := C.not_adj_same_fiber (e x).val (emb x i) (emb x j) h
  not_adj_of_not_adj {x y} i j hnot h :=
    C.not_adj_of_not_adj (emb x i) (emb y j) (mt e.map_adj_iff.mp hnot) h
  adj_unique_right {x y} hxy i j₁ j₂ h₁ h₂ :=
    (emb y).injective
      (C.adj_unique_right (e.map_adj_iff.mpr hxy) (emb x i) (emb y j₁) (emb y j₂) h₁ h₂)

private def uncoloredLiftSet.{u} {U V : Type u} {H : SimpleGraph U} {G : SimpleGraph V} {u : V}
    (e : H ≃g G.induce ({u}ᶜ : Set V)) (S' : Set U) : Set V :=
  {v : V | ∃ hv : v ≠ u, e.symm ⟨v, hv⟩ ∈ S'}

private lemma notMem_uncoloredLiftSet.{u} {U V : Type u} {H : SimpleGraph U} {G : SimpleGraph V}
    {u : V} (e : H ≃g G.induce ({u}ᶜ : Set V)) (S' : Set U) : u ∉ uncoloredLiftSet e S' :=
  fun ⟨hvu, _⟩ ↦ hvu rfl

private def induceComplSingletonIso.{u} {U V : Type u} {H : SimpleGraph U} {G : SimpleGraph V}
    {u : V} (e : H ≃g G.induce ({u}ᶜ : Set V)) (S' : Set U) :
    H.induce S'ᶜ ≃g (G.induce (uncoloredLiftSet e S')ᶜ).induce
      ({⟨u, notMem_uncoloredLiftSet e S'⟩}ᶜ : Set ((uncoloredLiftSet e S')ᶜ : Set V)) where
  toFun x := ⟨⟨(e x.val).val, fun ⟨hvu, hmem⟩ ↦ x.property (by
      have heq : (⟨(e x.val).val, hvu⟩ : ({u}ᶜ : Set V)) = e x.val := Subtype.ext rfl
      rwa [heq, e.symm_apply_apply] at hmem)⟩,
    fun heq ↦ (e x.val).property (congrArg Subtype.val heq)⟩
  invFun y :=
    let hyu : y.val.val ≠ u := fun hvu : y.val.val = u ↦ y.property (Subtype.ext hvu)
    ⟨e.symm ⟨y.val.val, hyu⟩, fun hxS' ↦ y.val.property ⟨hyu, hxS'⟩⟩
  left_inv x := Subtype.ext (by
    dsimp only; have hsub : (⟨(e x.val).val, _⟩ : ({u}ᶜ : Set V)) = e x.val := Subtype.ext rfl
    exact (congrArg e.symm hsub).trans (e.symm_apply_apply x.val))
  right_inv y := Subtype.ext (Subtype.ext (by
    dsimp only; exact congrArg Subtype.val
      (e.apply_symm_apply ⟨y.val.val, fun hvu : y.val.val = u ↦ y.property (Subtype.ext hvu)⟩)))
  map_rel_iff' := e.map_adj_iff

@[simp]
private lemma induceComplSingletonIso_val.{u} {U V : Type u} {H : SimpleGraph U}
    {G : SimpleGraph V} {u : V} (e : H ≃g G.induce ({u}ᶜ : Set V)) (S' : Set U)
    (x : (S'ᶜ : Set U)) : ((induceComplSingletonIso e S' x).val : V) = (e x.val).val := rfl

private noncomputable def liftUncoloredPick.{u} {U V : Type u} {H : SimpleGraph U}
    {G : SimpleGraph V} {g : V → ℕ} {g' : U → ℕ} {u : V}
    (e : H ≃g G.induce ({u}ᶜ : Set V)) (emb : ∀ x : U, Fin (g' x) ↪ Fin (g (e x).val))
    {S' : Set U} (c' : ∀ x : S', Fin (g' x.val)) (v : uncoloredLiftSet e S') : Fin (g v.val) :=
  have hex : (e (e.symm ⟨v.val, v.property.choose⟩)).val = v.val :=
    congrArg Subtype.val (e.apply_symm_apply ⟨v.val, v.property.choose⟩)
  Fin.cast (congrArg g hex)
    (emb (e.symm ⟨v.val, v.property.choose⟩)
        (c' ⟨e.symm ⟨v.val, v.property.choose⟩, v.property.choose_spec⟩))

private lemma lift_uncolored_pick_not_adj.{u} {U V : Type u} {H : SimpleGraph U}
    {G : SimpleGraph V} {g : V → ℕ} {g' : U → ℕ} {u : V}
    (e : H ≃g G.induce ({u}ᶜ : Set V)) (C : G.DPCover g)
    (emb : ∀ x : U, Fin (g' x) ↪ Fin (g (e x).val)) {S' : Set U}
    (c' : ∀ x : S', Fin (g' x.val))
    (hc' : ∀ ⦃x y : S'⦄, H.Adj x.val y.val →
      ¬ (pullbackCoverCompl e C emb).graph.Adj ⟨x.val, c' x⟩ ⟨y.val, c' y⟩)
    (a b : uncoloredLiftSet e S') (hab : G.Adj a.val b.val) :
    ¬ C.graph.Adj ⟨a.val, liftUncoloredPick e emb c' a⟩ ⟨b.val, liftUncoloredPick e emb c' b⟩ := by
  intro hadj
  let x : U := e.symm ⟨a.val, a.property.choose⟩; let y : U := e.symm ⟨b.val, b.property.choose⟩
  have hex : (e x).val = a.val :=
      congrArg Subtype.val (e.apply_symm_apply ⟨a.val, a.property.choose⟩)
  have hey : (e y).val = b.val :=
      congrArg Subtype.val (e.apply_symm_apply ⟨b.val, b.property.choose⟩)
  have hxy : H.Adj x y := e.symm.map_adj_iff.mpr
    (show (G.induce ({u}ᶜ : Set V)).Adj ⟨a.val, a.property.choose⟩ ⟨b.val, b.property.choose⟩ from
        hab)
  apply hc' (x := ⟨x, a.property.choose_spec⟩) (y := ⟨y, b.property.choose_spec⟩) hxy
  simp only [pullbackCoverCompl, SimpleGraph.comap_adj]
  have ha_eq := sigma_fin_mk_eq (m := g)
    (i := emb x (c' ⟨x, a.property.choose_spec⟩)) (j := liftUncoloredPick e emb c' a) hex rfl
  have hb_eq := sigma_fin_mk_eq (m := g)
    (i := emb y (c' ⟨y, b.property.choose_spec⟩)) (j := liftUncoloredPick e emb c' b) hey rfl
  rwa [ha_eq, hb_eq]

private lemma lift_uncolored_partial_transversal.{u} {U V : Type u} {H : SimpleGraph U}
    {G : SimpleGraph V} {g : V → ℕ} {g' : U → ℕ} {u : V}
    (e : H ≃g G.induce ({u}ᶜ : Set V)) (C : G.DPCover g)
    (emb : ∀ x : U, Fin (g' x) ↪ Fin (g (e x).val)) {S' : Set U}
    (hS' : (pullbackCoverCompl e C emb).HasPartialTransversal S') :
    C.HasPartialTransversal (uncoloredLiftSet e S') :=
  let ⟨c', hc'⟩ := hS'; ⟨liftUncoloredPick e emb c', lift_uncolored_pick_not_adj e C emb c' hc'⟩

private lemma color_vertex_round.{u} {U V : Type u} [Nonempty U] {H : SimpleGraph U}
    {t' : U → ℕ} (hH : H.IsDPPaintable t')
    {G : SimpleGraph V} {t g : V → ℕ} {u : V} (e : H ≃g G.induce ({u}ᶜ : Set V))
    (C : G.DPCover g) (i₀ : Fin (g u))
    (hcase : ∀ x : U,
      ((∀ j : Fin (g (e x).val), ¬ C.graph.Adj ⟨u, i₀⟩ ⟨(e x).val, j⟩) ∧ t' x ≤ t (e x).val) ∨
        (G.Adj u (e x).val ∧ t' x + 1 ≤ t (e x).val)) :
    ∃ S : Set V, C.HasPartialTransversal S ∧
      IsDPPaintable (G.induce Sᶜ) (fun v : (Sᶜ : Set V) ↦ t v.val - g v.val) := by
  classical
  cases hH with
  | empty => exact isEmptyElim (Classical.arbitrary U)
  | step' hpos' sel htrans hnext =>
    let avail : ∀ x : U, Finset (Fin (g (e x).val)) :=
      fun x ↦ Finset.univ.filter fun j ↦ ¬ C.graph.Adj ⟨u, i₀⟩ ⟨(e x).val, j⟩
    have havail_card : ∀ x : U,
        ((avail x).card = g (e x).val ∧ t' x ≤ t (e x).val) ∨
          (g (e x).val - 1 ≤ (avail x).card ∧ t' x + 1 ≤ t (e x).val) := fun x ↦ by
      rcases hcase x with ⟨hno, htx⟩ | ⟨hadj, htx⟩
      · have heq : avail x = Finset.univ := Finset.ext fun j ↦ by simp [avail, hno j]
        exact Or.inl ⟨by simp [heq], htx⟩
      · let bad := Finset.univ.filter fun j : Fin (g (e x).val) ↦ C.graph.Adj ⟨u, i₀⟩ ⟨(e x).val, j⟩
        have hbad_le : bad.card ≤ 1 := Finset.card_le_one.mpr fun j₁ hj₁ j₂ hj₂ ↦ by
          simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
          exact C.adj_unique_right hadj i₀ j₁ j₂ hj₁ hj₂
        have hcompl : avail x = badᶜ := Finset.ext fun j ↦ by simp [avail, bad]
        have hcard : (avail x).card = g (e x).val - bad.card := by
          rw [hcompl, Finset.card_compl, Fintype.card_fin]
        exact Or.inr ⟨by omega, htx⟩
    by_cases hall_zero : ∀ x : U, (avail x).card = 0
    · refine ⟨{u}, ⟨fun v ↦ Fin.cast (congrArg g v.property.symm) i₀, fun a b hab ↦ ?_⟩, ?_⟩
      · have ha : a.val = u := a.property; have hb : b.val = u := b.property
        exact (G.loopless.irrefl u (by rwa [ha, hb] at hab)).elim
      · refine (e.symm.isDPPaintable_comp_iff.mpr (.step' hpos' sel htrans hnext)).mono fun v ↦ ?_
        let x : U := e.symm v; have hex : e x = v := e.apply_symm_apply v; have := hall_zero x
        rcases havail_card x with ⟨hcard, htx⟩ | ⟨hcard, htx⟩ <;>
        · simp only [Function.comp_apply]; change t' x ≤ t v.val - g v.val; rw [← hex]; omega
    · push Not at hall_zero; obtain ⟨x₀, hx₀⟩ := hall_zero
      let g' : U → ℕ := fun x ↦ min (avail x).card (t' x)
      have hg'_le : ∀ x : U, g' x ≤ t' x := fun _ ↦ Nat.min_le_right _ _
      have hg'_pos : ∃ x : U, 0 < g' x := ⟨x₀, lt_min (Nat.pos_of_ne_zero hx₀) (hpos' x₀)⟩
      let emb : ∀ x : U, Fin (g' x) ↪ Fin (g (e x).val) := fun x ↦
        (Fin.castLEEmb (Nat.min_le_left _ _)).trans (((avail x).orderEmbOfFin rfl).toEmbedding)
      have hemb_not_adj : ∀ (x : U) (k : Fin (g' x)),
          ¬ C.graph.Adj ⟨u, i₀⟩ ⟨(e x).val, emb x k⟩ := fun x k ↦
        (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem (avail x) rfl
          (Fin.castLE (Nat.min_le_left (avail x).card (t' x)) k))).2
      let C' := pullbackCoverCompl e C emb; let S' : Set U := sel g' C'
      obtain ⟨c', hc'⟩ := htrans g' hg'_le hg'_pos C'
      let S : Set V := {v : V | v = u ∨ ∃ hv : v ≠ u, e.symm ⟨v, hv⟩ ∈ S'}
      have hS : C.HasPartialTransversal S := by
        let pick : ∀ v : S, Fin (g v.val) := fun v ↦
          if hv : v.val = u then Fin.cast (congrArg g hv.symm) i₀
          else liftUncoloredPick e emb c' ⟨v.val, v.property.resolve_left hv⟩
        have h_u : ∀ (a b : S), a.val = u → b.val ≠ u →
            ¬ C.graph.Adj ⟨a.val, pick a⟩ ⟨b.val, pick b⟩ :=
          fun a b ha hb hadj ↦ by
            have hbU : b.val ∈ uncoloredLiftSet e S' := b.property.resolve_left hb
            let y : U := e.symm ⟨b.val, hbU.choose⟩
            have hey : (e y).val = b.val := congrArg Subtype.val (e.apply_symm_apply _)
            apply hemb_not_adj y (c' ⟨y, hbU.choose_spec⟩)
            have ha_eq : (⟨u, i₀⟩ : Σ z : V, Fin (g z)) = ⟨a.val, pick a⟩ :=
              sigma_fin_mk_eq ha.symm (by simp [pick, ha])
            have hb_eq : (⟨(e y).val, emb y (c' ⟨y, hbU.choose_spec⟩)⟩ : Σ z : V, Fin (g z)) =
                ⟨b.val, pick b⟩ := sigma_fin_mk_eq hey (by simp [pick, hb, liftUncoloredPick, y])
            rwa [ha_eq, hb_eq]
        refine ⟨pick, fun a b hab hadj ↦ ?_⟩
        by_cases ha : a.val = u
        · by_cases hb : b.val = u
          · exact G.loopless.irrefl u (by rwa [ha, hb] at hab)
          · exact h_u a b ha hb hadj
        · by_cases hb : b.val = u
          · exact h_u b a hb ha hadj.symm
          · simp only [pick, ha, hb, ↓reduceDIte] at hadj
            exact lift_uncolored_pick_not_adj e C emb c' hc'
              ⟨a.val, a.property.resolve_left ha⟩ ⟨b.val, b.property.resolve_left hb⟩ hab hadj
      let e_rem : G.induce Sᶜ ≃g H.induce S'ᶜ :=
        { toFun := fun v ↦ ⟨e.symm ⟨v.val, fun h ↦ v.property (Or.inl h)⟩,
            fun hxS' ↦ v.property (Or.inr ⟨fun h ↦ v.property (Or.inl h), hxS'⟩)⟩
          invFun := fun x ↦ ⟨(e x.val).val, fun hvS ↦ by
            rcases hvS with hvu | ⟨hvu, hxS'⟩
            · exact (e x.val).property hvu
            · have hsub : (⟨(e x.val).val, hvu⟩ : ({u}ᶜ : Set V)) = e x.val := Subtype.ext rfl
              rw [hsub, e.symm_apply_apply] at hxS'; exact x.property hxS'⟩
          left_inv := fun v ↦ Subtype.ext (by
            dsimp only; exact congrArg Subtype.val (e.apply_symm_apply _))
          right_inv := fun x ↦ Subtype.ext (by
            dsimp only; have hsub : (⟨(e x.val).val, _⟩ : ({u}ᶜ : Set V)) = e x.val :=
                Subtype.ext rfl
            exact (congrArg e.symm hsub).trans (e.symm_apply_apply x.val))
          map_rel_iff' := e.symm.map_adj_iff }
      refine ⟨S, hS,
        (e_rem.isDPPaintable_comp_iff.mpr (hnext g' hg'_le hg'_pos C')).mono fun v ↦ ?_⟩
      let x : U := e.symm ⟨v.val, fun h ↦ v.property (Or.inl h)⟩
      have hex : (e x).val = v.val := congrArg Subtype.val (e.apply_symm_apply _)
      simp only [Function.comp_apply, e_rem]
      change t' x - min (avail x).card (t' x) ≤ t v.val - g v.val
      rcases havail_card x with ⟨hcard, htx⟩ | ⟨hcard, htx⟩ <;> · rw [← hex]; omega

private lemma of_delete_step_aux.{u} {U : Type u} {H : SimpleGraph U} {t' : U → ℕ}
    (hH : H.IsDPPaintable t') :
    ∀ {V : Type u} {G : SimpleGraph V} {t : V → ℕ} (u : V) (e : H ≃g G.induce ({u}ᶜ : Set V)),
      1 ≤ t u →
      (∀ x : U, (G.Adj u (e x).val → t' x + 1 ≤ t (e x).val) ∧ (¬ G.Adj u (e x).val →
          t' x ≤ t (e x).val)) →
      G.IsDPPaintable t := by
  induction hH with
  | empty _ _ =>
    intro V G t u e htu _; have : Nonempty V := ⟨u⟩
    have hall_eq : ∀ v : V, v = u := fun v ↦ by by_contra hvu; exact isEmptyElim (e.symm ⟨v, hvu⟩)
    refine .step (fun v ↦ (hall_eq v) ▸ htu) fun g _ ⟨v₀, hv₀⟩ _ ↦ ?_
    have : IsEmpty ((Set.univᶜ : Set V)) := by simp
    refine ⟨Set.univ, ⟨fun v ↦ Fin.cast (congrArg g (hall_eq v.val).symm) ⟨0, (hall_eq v₀) ▸ hv₀⟩,
      fun a b hab ↦ (G.loopless.irrefl u (by rwa [hall_eq a.val, hall_eq b.val] at hab)).elim⟩,
      .empty _ _⟩
  | @step' U _ _ t' hpos' sel htrans hnext ih =>
    intro V G t u e htu hbound; have : Nonempty V := ⟨u⟩
    have hpos : ∀ v : V, 1 ≤ t v := fun v ↦ by
      by_cases hvu : v = u
      · exact hvu ▸ htu
      · let x : U := e.symm ⟨v, hvu⟩
        have hex : (e x).val = v := congrArg Subtype.val (e.apply_symm_apply ⟨v, hvu⟩)
        have := hpos' x; by_cases hadj : G.Adj u v
        · have hb := (hbound x).1 (hex.symm ▸ hadj); rw [hex] at hb; omega
        · have hb := (hbound x).2 (hex.symm ▸ hadj); rw [hex] at hb; omega
    refine .step hpos fun g _ ⟨v₀, hv₀⟩ C ↦ ?_
    by_cases hgu : 0 < g u
    · refine color_vertex_round (.step' hpos' sel htrans hnext) e C ⟨0, hgu⟩ fun x ↦ ?_
      by_cases hadj : G.Adj u (e x).val
      · exact Or.inr ⟨hadj, (hbound x).1 hadj⟩
      · exact Or.inl ⟨fun j ↦ C.not_adj_of_not_adj ⟨0, hgu⟩ j hadj, (hbound x).2 hadj⟩
    · have hgu0 : g u = 0 := Nat.eq_zero_of_not_pos hgu
      let g' : U → ℕ := fun x ↦ min (g (e x).val) (t' x)
      have hg'_le : ∀ x : U, g' x ≤ t' x := fun _ ↦ Nat.min_le_right _ _
      let x₀ : U := e.symm ⟨v₀, fun h ↦ by subst h; omega⟩
      have hex₀ : (e x₀).val = v₀ := congrArg Subtype.val (e.apply_symm_apply _)
      have hg'_pos : ∃ x : U, 0 < g' x := ⟨x₀, lt_min (hex₀.symm ▸ hv₀) (hpos' x₀)⟩
      let emb : ∀ x : U, Fin (g' x) ↪ Fin (g (e x).val) :=
          fun _ ↦ Fin.castLEEmb (Nat.min_le_left _ _)
      let C' := pullbackCoverCompl e C emb; let S' : Set U := sel g' C'
      have hrem' := hnext g' hg'_le hg'_pos C'
      refine ⟨uncoloredLiftSet e S',
        lift_uncolored_partial_transversal e C emb (htrans g' hg'_le hg'_pos C'),
        ih g' hg'_le hg'_pos C' ⟨u, notMem_uncoloredLiftSet e S'⟩ (induceComplSingletonIso e S')
          (by change 1 ≤ t u - g u; omega) fun x ↦ ?_⟩
      have hx_rem : 1 ≤ t' x.val - g' x.val := hrem'.one_le x; have hb := hbound x.val
      simp only [g', induceComplSingletonIso_val] at hx_rem ⊢
      exact ⟨fun hadj ↦ by have := hb.1 hadj; omega, fun hadj ↦ by have := hb.2 hadj; omega⟩

/-- One-step `Delete`-lifting for online DP-paintability. -/
theorem IsDPPaintable.of_delete_step {V : Type*} {G : SimpleGraph V} {t : V → ℕ} (u : V)
    {t' : ({u}ᶜ : Set V) → ℕ} (htu : 1 ≤ t u)
    (hbound : ∀ v : ({u}ᶜ : Set V),
      (G.Adj u v.val → t' v + 1 ≤ t v.val) ∧ (¬ G.Adj u v.val → t' v ≤ t v.val))
    (hrest : (G.induce ({u}ᶜ : Set V)).IsDPPaintable t') : G.IsDPPaintable t :=
  of_delete_step_aux hrest u Iso.refl htu hbound

private lemma of_deleteSave_step_aux.{u} {U : Type u} {H : SimpleGraph U} {t' : U → ℕ}
    (hH : H.IsDPPaintable t') :
    ∀ {V : Type u} {G : SimpleGraph V} {t : V → ℕ} (u : V) (wU : U)
      (e : H ≃g G.induce ({u}ᶜ : Set V)), G.Adj u (e wU).val → t (e wU).val < t u →
      t' wU ≤ t (e wU).val → (∀ x : U, (x ≠ wU → G.Adj u (e x).val → t' x + 1 ≤ t (e x).val) ∧
        (¬ G.Adj u (e x).val → t' x ≤ t (e x).val)) → G.IsDPPaintable t := by
  induction hH with
  | empty _ _ => intro _ _ _ _ wU _ _ _ _ _; exact isEmptyElim wU
  | @step' U _ _ t' hpos' sel htrans hnext ih =>
    intro V G t u wU e hadj htuw htw hbound; have : Nonempty V := ⟨u⟩
    have hpos : ∀ v : V, 1 ≤ t v := fun v ↦ by
      by_cases hvu : v = u
      · have := hpos' wU; subst hvu; omega
      · let x : U := e.symm ⟨v, hvu⟩
        have hex : (e x).val = v := congrArg Subtype.val (e.apply_symm_apply ⟨v, hvu⟩)
        have := hpos' x; by_cases hxw : x = wU
        · subst hxw; rw [← hex]; omega
        · by_cases huv : G.Adj u v
          · have hb := (hbound x).1 hxw (hex.symm ▸ huv); rw [hex] at hb; omega
          · have hb := (hbound x).2 (hex.symm ▸ huv); rw [hex] at hb; omega
    refine .step hpos fun g hg_le ⟨v₀, hv₀⟩ C ↦ ?_
    by_cases hg_lt : g (e wU).val < g u
    · obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin (g u), ∀ j : Fin (g (e wU).val),
          ¬ C.graph.Adj ⟨u, i₀⟩ ⟨(e wU).val, j⟩ := by
        by_contra! hcon; choose fn hfn using hcon
        have hcard := Fintype.card_le_of_injective fn fun i₁ i₂ heq ↦
          C.adj_unique_left hadj i₁ i₂ (fn i₂) (heq ▸ hfn i₁) (hfn i₂)
        simp only [Fintype.card_fin] at hcard; omega
      refine color_vertex_round (.step' hpos' sel htrans hnext) e C i₀ fun x ↦ ?_
      by_cases hxw : x = wU
      · subst hxw; exact Or.inl ⟨hi₀, htw⟩
      · by_cases huv : G.Adj u (e x).val
        · exact Or.inr ⟨huv, (hbound x).1 hxw huv⟩
        · exact Or.inl ⟨fun j ↦ C.not_adj_of_not_adj i₀ j huv, (hbound x).2 huv⟩
    · have hgu_le_gw : g u ≤ g (e wU).val := not_lt.mp hg_lt
      let g' : U → ℕ := fun x ↦ min (g (e x).val) (t' x)
      have hg'_le : ∀ x : U, g' x ≤ t' x := fun _ ↦ Nat.min_le_right _ _
      have hg'_pos : ∃ x : U, 0 < g' x := by
        by_cases hv₀u : v₀ = u
        · subst hv₀u; exact ⟨wU, lt_min (lt_of_lt_of_le hv₀ hgu_le_gw) (hpos' wU)⟩
        · let x₀ : U := e.symm ⟨v₀, hv₀u⟩
          have hex₀ : (e x₀).val = v₀ := congrArg Subtype.val (e.apply_symm_apply _)
          exact ⟨x₀, lt_min (hex₀.symm ▸ hv₀) (hpos' x₀)⟩
      let emb : ∀ x : U, Fin (g' x) ↪ Fin (g (e x).val) :=
          fun _ ↦ Fin.castLEEmb (Nat.min_le_left _ _)
      let C' := pullbackCoverCompl e C emb; let S' : Set U := sel g' C'
      have hgw_le_tw := hg_le (e wU).val
      have hS := lift_uncolored_partial_transversal e C emb (htrans g' hg'_le hg'_pos C')
      have hrem' := hnext g' hg'_le hg'_pos C'
      by_cases hwU_mem : wU ∈ S'
      · refine ⟨uncoloredLiftSet e S', hS, of_delete_step_aux hrem'
          ⟨u, notMem_uncoloredLiftSet e S'⟩ (induceComplSingletonIso e S')
          (by change 1 ≤ t u - g u; omega) fun x ↦ ?_⟩
        have hx_ne : x.val ≠ wU := fun h ↦ x.property (h ▸ hwU_mem)
        have hx_rem : 1 ≤ t' x.val - g' x.val := hrem'.one_le x; have hb := hbound x.val
        simp only [g', induceComplSingletonIso_val] at hx_rem ⊢
        exact ⟨fun huv ↦ by have := hb.1 hx_ne huv; omega, fun huv ↦ by have := hb.2 huv; omega⟩
      · let wU_new : (S'ᶜ : Set U) := ⟨wU, hwU_mem⟩
        have hw_rem : 1 ≤ t' wU - g' wU := hrem'.one_le wU_new
        have hadj' : (G.induce (uncoloredLiftSet e S')ᶜ).Adj ⟨u, notMem_uncoloredLiftSet e S'⟩
            (induceComplSingletonIso e S' wU_new).val := hadj
        refine ⟨uncoloredLiftSet e S', hS, ih g' hg'_le hg'_pos C' ⟨u, notMem_uncoloredLiftSet e S'⟩
          wU_new (induceComplSingletonIso e S') hadj'
          (by change t (e wU).val - g (e wU).val < t u - g u; omega)
          (by simp only [g', induceComplSingletonIso_val, wU_new] at hw_rem ⊢; omega) fun x ↦ ?_⟩
        have hx_rem : 1 ≤ t' x.val - g' x.val := hrem'.one_le x; have hb := hbound x.val
        simp only [g', induceComplSingletonIso_val, wU_new] at hx_rem ⊢
        exact ⟨fun hxne huv ↦ by have := hb.1 (fun h ↦ hxne (Subtype.ext h)) huv; omega,
          fun huv ↦ by have := hb.2 huv; omega⟩

/-- One-step `DeleteSave`-lifting for online DP-paintability: saving a token at neighbor `w` when
`t w < t u` and `t' w ≤ t w`. -/
theorem IsDPPaintable.of_deleteSave_step {V : Type*} {G : SimpleGraph V} {t : V → ℕ}
    {u w : V} (hadj : G.Adj u w) {t' : ({u}ᶜ : Set V) → ℕ}
    (htuw : t w < t u) (htw : t' ⟨w, hadj.ne.symm⟩ ≤ t w)
    (hbound : ∀ v : ({u}ᶜ : Set V),
      (v.val ≠ w → G.Adj u v.val → t' v + 1 ≤ t v.val) ∧ (¬ G.Adj u v.val → t' v ≤ t v.val))
    (hrest : (G.induce ({u}ᶜ : Set V)).IsDPPaintable t') : G.IsDPPaintable t :=
  of_deleteSave_step_aux hrest u ⟨w, hadj.ne.symm⟩ Iso.refl hadj htuw htw fun v ↦
    ⟨fun hv ↦ (hbound v).1 fun heq ↦ hv (Subtype.ext heq), (hbound v).2⟩

end Lifting

end DPPaintable

/-! ### 4. Finite Upper Bounds and Coloring Hierarchy -/

section Hierarchy

variable {V : Type*}

private lemma isDPPaintable_fin_of_earlier :
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (t : Fin n → ℕ),
      (∀ i : Fin n, (Finset.univ.filter fun j : Fin n ↦ j < i ∧ G.Adj j i).card + 1 ≤ t i) →
      G.IsDPPaintable t
  | 0, G, _, t, _ => .empty G t
  | m + 1, G, _, t, h => by
    have ht0 : 1 ≤ t 0 := by have := h 0; omega
    let t_sub : Fin m → ℕ := fun k ↦ if G.Adj 0 k.succ then t k.succ - 1 else t k.succ
    have h_sub : ∀ k : Fin m,
        (Finset.univ.filter fun j : Fin m ↦ j < k ∧ (G.comap Fin.succ).Adj j k).card + 1 ≤
          t_sub k := fun k ↦ by
      let S_big := Finset.univ.filter fun j : Fin (m + 1) ↦ j < k.succ ∧ G.Adj j k.succ
      let S_small := Finset.univ.filter fun j : Fin m ↦ j < k ∧ G.Adj j.succ k.succ
      have hhk : S_big.card + 1 ≤ t k.succ := h k.succ
      by_cases hadj0 : G.Adj 0 k.succ
      · have hbij : S_big = insert 0 (S_small.map ⟨Fin.succ, Fin.succ_injective _⟩) := by
          ext j; rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩ <;>
            simp [S_big, S_small, hadj0, Fin.succ_lt_succ_iff]
        have hcard : S_big.card = S_small.card + 1 := by
          rw [hbij, Finset.card_insert_of_notMem (by simp), Finset.card_map]
        simp only [t_sub, hadj0, ↓reduceIte]; change S_small.card + 1 ≤ t k.succ - 1; omega
      · have hbij : S_big = S_small.map ⟨Fin.succ, Fin.succ_injective _⟩ := by
          ext j; rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩ <;>
            simp [S_big, S_small, hadj0, Fin.succ_lt_succ_iff]
        have hcard : S_big.card = S_small.card := by rw [hbij, Finset.card_map]
        simp only [t_sub, hadj0, ↓reduceIte]; change S_small.card + 1 ≤ t k.succ; omega
    let e_succ : G.induce ({(0 : Fin (m + 1))}ᶜ : Set (Fin (m + 1))) ≃g G.comap Fin.succ :=
      { toFun := fun v ↦ v.val.pred v.property, invFun := fun k ↦ ⟨k.succ, Fin.succ_ne_zero k⟩
        left_inv := fun v ↦ Subtype.ext (Fin.succ_pred v.val v.property)
        right_inv := fun k ↦ Fin.pred_succ k
        map_rel_iff' := fun {u v} ↦ by
          simp [SimpleGraph.comap_adj, Fin.succ_pred u.val u.property, Fin.succ_pred v.val
              v.property] }
    refine IsDPPaintable.of_delete_step 0 ht0 (fun v ↦ ?_) (e_succ.isDPPaintable_comp_iff.mpr
      (isDPPaintable_fin_of_earlier m (G.comap Fin.succ) t_sub h_sub))
    obtain ⟨k, hk⟩ : ∃ k : Fin m, k.succ = v.val :=
        ⟨v.val.pred v.property, Fin.succ_pred v.val v.property⟩
    have hv_eq : e_succ v = k := by simp [e_succ, ← hk]
    simp only [Function.comp_apply, hv_eq, t_sub, hk]
    have : 1 ≤ t v.val := by have := h v.val; omega
    exact ⟨fun hadj ↦ by simp only [hadj, ↓reduceIte]; omega,
      fun hadj ↦ by simp only [hadj, ↓reduceIte]; exact le_rfl⟩

/-- Every finite simple graph `G` on `V` is `(fun _ ↦ Nat.card V)`-DP-paintable. -/
theorem isDPPaintable_nat_card [Finite V] (G : SimpleGraph V) :
    G.IsDPPaintable (fun _ ↦ Nat.card V) := by
  classical
  let e : V ≃ Fin (Nat.card V) := Finite.equivFin V
  let iso : G ≃g G.comap e.symm := { e with map_rel_iff' := by simp }
  refine iso.isDPPaintable_iff.mpr (isDPPaintable_fin_of_earlier (Nat.card V) _ _ fun i ↦ ?_)
  have hsub : (Finset.univ.filter fun j : Fin (Nat.card V) ↦ j < i ∧ (G.comap e.symm).Adj j i) ⊆
      Finset.Iio i := fun _ hj ↦ Finset.mem_Iio.mpr (Finset.mem_filter.mp hj).2.1
  exact Nat.succ_le_of_lt (lt_of_le_of_lt ((Finset.card_le_card hsub).trans (by simp)) i.isLt)

/-- Every finite simple graph `G` on `V` is `(fun _ ↦ Nat.card V)`-DP-colorable. -/
theorem isDPColorable_nat_card [Finite V] (G : SimpleGraph V) :
    G.IsDPColorable (fun _ ↦ Nat.card V) := G.isDPPaintable_nat_card.isDPColorable

/-- Every finite simple graph `G` attains its DP-paint number. -/
theorem isDPPaintable_dpPaintNumber [Finite V] (G : SimpleGraph V) :
    G.IsDPPaintable (fun _ ↦ G.dpPaintNumber) :=
  Nat.sInf_mem (s := {k : ℕ | G.IsDPPaintable (fun _ ↦ k)}) ⟨Nat.card V, G.isDPPaintable_nat_card⟩

/-- On a finite graph `G`, `G.dpPaintNumber ≤ k` iff `G` is `(fun _ ↦ k)`-DP-paintable. -/
theorem dpPaintNumber_le_iff [Finite V] (G : SimpleGraph V) (k : ℕ) :
    G.dpPaintNumber ≤ k ↔ G.IsDPPaintable (fun _ ↦ k) :=
  ⟨fun h ↦ G.isDPPaintable_dpPaintNumber.mono fun _ ↦ h, fun h ↦ Nat.sInf_le h⟩

/-- Every finite simple graph `G` attains its DP-chromatic number. -/
theorem isDPColorable_dpChromaticNumber [Finite V] (G : SimpleGraph V) :
    G.IsDPColorable (fun _ ↦ G.dpChromaticNumber) :=
  Nat.sInf_mem (s := {k : ℕ | G.IsDPColorable (fun _ ↦ k)}) ⟨Nat.card V, G.isDPColorable_nat_card⟩

/-- On a finite graph `G`, `G.dpChromaticNumber ≤ k` iff `G` is `(fun _ ↦ k)`-DP-colorable. -/
theorem dpChromaticNumber_le_iff [Finite V] (G : SimpleGraph V) (k : ℕ) :
    G.dpChromaticNumber ≤ k ↔ G.IsDPColorable (fun _ ↦ k) :=
  ⟨fun h ↦ G.isDPColorable_dpChromaticNumber.mono fun _ ↦ h, fun h ↦ Nat.sInf_le h⟩

/-- On any finite simple graph `G`, $\mathrm{ch}(G) \le \chi_{\mathrm{DP}}(G)$. -/
theorem listChromaticNumber_le_dpChromaticNumber [Finite V] (G : SimpleGraph V) :
    G.listChromaticNumber ≤ G.dpChromaticNumber :=
  (G.listChromaticNumber_le_iff _).mpr G.isDPColorable_dpChromaticNumber.isChoosable

/-- On any finite simple graph `G`, $\chi_{\mathrm{DP}}(G) \le \chi_{\mathrm{DPP}}(G)$. -/
theorem dpChromaticNumber_le_dpPaintNumber [Finite V] (G : SimpleGraph V) :
    G.dpChromaticNumber ≤ G.dpPaintNumber :=
  (G.dpChromaticNumber_le_iff _).mpr G.isDPPaintable_dpPaintNumber.isDPColorable

/-- On any finite simple graph `G`, `G.chromaticNumber ≤ G.dpChromaticNumber` in `ℕ∞`. -/
theorem chromaticNumber_le_dpChromaticNumber [Finite V] (G : SimpleGraph V) :
    G.chromaticNumber ≤ G.dpChromaticNumber :=
  G.isDPColorable_dpChromaticNumber.colorable.chromaticNumber_le

/-- On any finite simple graph `G`, `G.chromaticNumber.toNat ≤ G.dpChromaticNumber`. -/
theorem toNat_chromaticNumber_le_dpChromaticNumber [Finite V] (G : SimpleGraph V) :
    G.chromaticNumber.toNat ≤ G.dpChromaticNumber :=
  ENat.toNat_le_of_le_natCast G.chromaticNumber_le_dpChromaticNumber

end Hierarchy
/-! ### 5. Four-Cycle Separation Witness ($C_4$) -/

section CycleFourWitness

private lemma isListColoring_cycleGraph_four {L : Fin 4 → Finset ℕ} {c0 c1 c2 c3 : ℕ}
    (h0 : c0 ∈ L 0) (h1 : c1 ∈ L 1) (h2 : c2 ∈ L 2) (h3 : c3 ∈ L 3)
    (h01 : c0 ≠ c1) (h12 : c1 ≠ c2) (h23 : c2 ≠ c3) (h30 : c3 ≠ c0) :
    (cycleGraph 4).IsListColoring L ![c0, c1, c2, c3] := by
  refine isListColoring_iff.mpr ⟨fun v ↦ by fin_cases v <;> assumption, fun u v huv ↦ ?_⟩
  fin_cases u <;> fin_cases v <;> first
    | exact h01 | exact h01.symm | exact h12 | exact h12.symm
    | exact h23 | exact h23.symm | exact h30 | exact h30.symm | (exfalso; revert huv; decide)

/-- The four-cycle `cycleGraph 4` ($C_4$) is `2`-choosable. -/
theorem isChoosable_two_cycleGraph_four : (cycleGraph 4).IsChoosable 2 := by
  refine isChoosable_iff.mpr fun L hL ↦ isListColorable_iff.mpr ?_
  by_cases h02 : Disjoint (L 0) (L 2)
  · by_cases h01 : Disjoint (L 0) (L 1)
    · obtain ⟨a, ha0⟩ : (L 0).Nonempty := Finset.card_pos.mp (by have := hL 0; omega)
      obtain ⟨y3, hy3, hy3a⟩ := Finset.exists_mem_ne (hL 3) a
      obtain ⟨y2, hy2, hy23⟩ := Finset.exists_mem_ne (hL 2) y3
      obtain ⟨y1, hy1, hy12⟩ := Finset.exists_mem_ne (hL 1) y2
      exact ⟨![a, y1, y2, y3], isListColoring_cycleGraph_four ha0 hy1 hy2 hy3
        (fun h ↦ Finset.disjoint_left.mp h01 ha0 (h ▸ hy1)) hy12 hy23 hy3a⟩
    · obtain ⟨x, hx0, hx1⟩ := Finset.not_disjoint_iff.mp h01
      obtain ⟨a, ha0, hax⟩ := Finset.exists_mem_ne (hL 0) x
      obtain ⟨y3, hy3, hy3a⟩ := Finset.exists_mem_ne (hL 3) a
      obtain ⟨y2, hy2, hy23⟩ := Finset.exists_mem_ne (hL 2) y3
      exact ⟨![a, x, y2, y3], isListColoring_cycleGraph_four ha0 hx1 hy2 hy3 hax
        (fun h ↦ Finset.disjoint_left.mp h02 hx0 (h ▸ hy2)) hy23 hy3a⟩
  · obtain ⟨x, hx0, hx2⟩ := Finset.not_disjoint_iff.mp h02
    obtain ⟨y1, hy1, hy1x⟩ := Finset.exists_mem_ne (hL 1) x
    obtain ⟨y3, hy3, hy3x⟩ := Finset.exists_mem_ne (hL 3) x
    exact ⟨![x, y1, x, y3],
      isListColoring_cycleGraph_four hx0 hy1 hx2 hy3 hy1x.symm hy1x hy3x.symm hy3x⟩

/-- The list chromatic number of the four-cycle `cycleGraph 4` equals `2`. -/
theorem listChromaticNumber_cycleGraph_four : (cycleGraph 4).listChromaticNumber = 2 := by
  refine le_antisymm (((cycleGraph 4).listChromaticNumber_le_iff 2).mpr
    isChoosable_two_cycleGraph_four) ?_
  by_contra! hlt
  obtain ⟨c⟩ := (((cycleGraph 4).listChromaticNumber_le_iff 1).mp (by omega)).colorable
  exact c.valid (show (cycleGraph 4).Adj 0 1 by decide) (Subsingleton.elim (c 0) (c 1))

/-- The twisted `2`-fold DP-cover of `cycleGraph 4` with a transposed matching on `3-0`. -/
@[expose] def twistedCycleFourCover : (cycleGraph 4).DPCover (fun _ ↦ 2) where
  graph := { Adj p q := (((p.1 = 0 ∧ q.1 = 3) ∨ (p.1 = 3 ∧ q.1 = 0)) ∧ p.2 ≠ q.2) ∨
               ((cycleGraph 4).Adj p.1 q.1 ∧ ¬ (p.1 = 0 ∧ q.1 = 3) ∧
                 ¬ (p.1 = 3 ∧ q.1 = 0) ∧ p.2 = q.2)
             symm := ⟨by decide⟩, loopless := ⟨by decide⟩ }
  not_adj_same_fiber := by decide
  not_adj_of_not_adj := by decide
  adj_unique_right := by decide

/-- `cycleGraph 4` is not `(fun _ ↦ 2)`-DP-colorable (`SimpleGraph.twistedCycleFourCover`). -/
theorem not_isDPColorable_two_cycleGraph_four : ¬ (cycleGraph 4).IsDPColorable (fun _ ↦ 2) := by
  intro h; obtain ⟨c, hc⟩ := h twistedCycleFourCover
  have hadj01 : (cycleGraph 4).Adj 0 1 := by decide
  have hadj12 : (cycleGraph 4).Adj 1 2 := by decide
  have hadj23 : (cycleGraph 4).Adj 2 3 := by decide
  have hadj30 : (cycleGraph 4).Adj 3 0 := by decide
  have h01 := hc hadj01; have h12 := hc hadj12; have h23 := hc hadj23; have h30 := hc hadj30
  simp only [twistedCycleFourCover, hadj01, hadj12, hadj23, hadj30] at h01 h12 h23 h30
  have hne01 : (c 0).val ≠ (c 1).val :=
    fun heq ↦ h01 (Or.inr ⟨trivial, by decide, by decide, Fin.ext heq⟩)
  have hne12 : (c 1).val ≠ (c 2).val :=
    fun heq ↦ h12 (Or.inr ⟨trivial, by decide, by decide, Fin.ext heq⟩)
  have hne23 : (c 2).val ≠ (c 3).val :=
    fun heq ↦ h23 (Or.inr ⟨trivial, by decide, by decide, Fin.ext heq⟩)
  have heq30 : (c 3).val = (c 0).val := by
    by_contra hne; exact h30 (Or.inl ⟨Or.inr ⟨trivial, trivial⟩, fun h ↦ hne (congrArg Fin.val h)⟩)
  have h0 : (c 0).val < 2 := (c 0).isLt; have h1 : (c 1).val < 2 := (c 1).isLt
  have h2 : (c 2).val < 2 := (c 2).isLt; have h3 : (c 3).val < 2 := (c 3).isLt
  omega

/-- The four-cycle `cycleGraph 4` is `(fun _ ↦ 3)`-DP-paintable. -/
theorem isDPPaintable_three_cycleGraph_four : (cycleGraph 4).IsDPPaintable (fun _ ↦ 3) :=
  isDPPaintable_fin_of_earlier 4 (cycleGraph 4) (fun _ ↦ 3) (by decide)

/-- The DP-paint number of `cycleGraph 4` equals `3`. -/
theorem dpPaintNumber_cycleGraph_four : (cycleGraph 4).dpPaintNumber = 3 := by
  refine le_antisymm
    (((cycleGraph 4).dpPaintNumber_le_iff 3).mpr isDPPaintable_three_cycleGraph_four) ?_
  by_contra! hlt; exact not_isDPColorable_two_cycleGraph_four
    (((cycleGraph 4).dpPaintNumber_le_iff 2).mp (by omega)).isDPColorable

/-- The DP-chromatic number of `cycleGraph 4` equals `3`. -/
theorem dpChromaticNumber_cycleGraph_four : (cycleGraph 4).dpChromaticNumber = 3 := by
  refine le_antisymm
    ((cycleGraph 4).dpChromaticNumber_le_dpPaintNumber.trans dpPaintNumber_cycleGraph_four.le) ?_
  by_contra! hlt; exact not_isDPColorable_two_cycleGraph_four
    (((cycleGraph 4).dpChromaticNumber_le_iff 2).mp (by omega))

-- Combined four-cycle separation witness: ch(C_4) = 2 < 3 = χ_DP(C_4) = χ_DPP(C_4).
example :
    (cycleGraph 4).listChromaticNumber = 2 ∧ ¬ (cycleGraph 4).IsDPColorable (fun _ ↦ 2) ∧
      (cycleGraph 4).dpChromaticNumber = 3 ∧ (cycleGraph 4).dpPaintNumber = 3 :=
  ⟨listChromaticNumber_cycleGraph_four, not_isDPColorable_two_cycleGraph_four,
    dpChromaticNumber_cycleGraph_four, dpPaintNumber_cycleGraph_four⟩

end CycleFourWitness

end SimpleGraph
