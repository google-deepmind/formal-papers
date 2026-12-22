module

public import PaperLib.Topology.SurfaceMappingClass.WalkHomotopy
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Data.ZMod.Defs

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# $\times$-Homotopy, Spider Pairs, Pleats, and Fundamental Groups of Simple Graphs

This module develops Chih–Scull $\times$-homotopy theory for simple graphs under standard Lean
axioms on top of `Mathlib`'s `SimpleGraph` and `PaperLib`'s `SimpleGraph.RelFundamentalGroup`:

1. **Stiff (pleat) graphs**: `SimpleGraph.IsPleat` (no two distinct vertices satisfy
   $N(u) \subseteq N(v)$), isomorphism invariance, completeness of `⊤`, and the $4$-cycle witness.
2. **Spider pairs and graph $\times$-homotopy**: `SimpleGraph.Hom.IsSpiderPair`,
   `SimpleGraph.Hom.XHomotopicOneStep`, and `SimpleGraph.Hom.XHomotopic` via morphisms
   $G \times I_n \to H$ (proved equivalent to `Relation.ReflTransGen Hom.XHomotopicOneStep`).
3. **Walk $\times$-homotopy rel endpoints**: `SimpleGraph.Walk.Prunable`, `Walk.PruneStep`,
   `Walk.SpiderStep`, `Walk.XHomotopic`, `Walk.XHomotopicSameLengthRelEndpoints`, and the bridge
   `Walk.xHomotopic_iff_relHomotopic_fourCycleCell` showing that $\times$-homotopy rel endpoints
   coincides with combinatorial walk homotopy relative to closed walks of length $4$.
4. **$\times$-homotopy fundamental group and complete graphs**: `SimpleGraph.timesFundamentalGroup`
   (an abbreviation for `SimpleGraph.RelFundamentalGroup G fourCycleCell v₀`), functoriality,
   length-parity homomorphism, and exact computations $\Pi(K_n) \cong \{1\}$ for $n \le 2$,
   $\Pi(K_3) \cong \mathbb{Z}$, and $\Pi(K_n) \cong \mathbb{Z}/2\mathbb{Z}$ for $n \ge 4$.

## Main declarations

- `SimpleGraph.IsPleat`, `SimpleGraph.isPleat_top`, `SimpleGraph.not_isPleat_cycleGraph_four`.
- `SimpleGraph.Hom.IsSpiderPair`, `SimpleGraph.Hom.XHomotopicOneStep`,
  `SimpleGraph.Hom.XHomotopic`, `SimpleGraph.Hom.xHomotopic_iff_reflTransGen`,
  `SimpleGraph.Hom.IsSpiderPair.xHomotopicOneStep`.
- `SimpleGraph.Walk.Prunable`, `SimpleGraph.Walk.PruneStep`, `SimpleGraph.Walk.SpiderStep`,
  `SimpleGraph.Walk.XHomotopic`, `SimpleGraph.Walk.XHomotopicSameLengthRelEndpoints`,
  `SimpleGraph.fourCycleCell`, `SimpleGraph.Walk.xHomotopic_iff_relHomotopic_fourCycleCell`.
- `SimpleGraph.timesFundamentalGroup`, `SimpleGraph.Hom.mapTimesFundamentalGroup`,
  `SimpleGraph.Iso.timesFundamentalGroupMulEquiv`,
  `SimpleGraph.timesFundamentalGroup.lengthParityHom`.
- `SimpleGraph.subsingleton_timesFundamentalGroup_top_of_le_two`,
  `SimpleGraph.timesFundamentalGroupTopThreeMulEquiv`,
  `SimpleGraph.timesFundamentalGroupTopGeFourMulEquiv`,
  `SimpleGraph.top_threeWalk_xHomotopic_of_ge_four`.

## References

* Keira Behal, Tien Chih, *Fundamental Groups of Hamming Graphs*, arXiv:2308.02938 (2023)
  (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### 1. Stiff (Pleat) Graphs -/

section Pleat

variable {V W : Type*}

/-- A simple graph `G` is a *pleat* (also called *stiff*) if no two distinct vertices satisfy
`G.neighborSet u ⊆ G.neighborSet v`. -/
def IsPleat (G : SimpleGraph V) : Prop :=
  ∀ ⦃u v : V⦄, u ≠ v → ¬ G.neighborSet u ⊆ G.neighborSet v

/-- Definitional expansion of `SimpleGraph.IsPleat`. -/
theorem isPleat_def (G : SimpleGraph V) :
    G.IsPleat = ∀ ⦃u v : V⦄, u ≠ v → ¬ G.neighborSet u ⊆ G.neighborSet v := by rfl

/-- Characterization of `SimpleGraph.IsPleat` via an explicit distinguishing neighbor. -/
theorem isPleat_iff {G : SimpleGraph V} :
    G.IsPleat ↔ ∀ ⦃u v : V⦄, u ≠ v → ∃ w : V, G.Adj u w ∧ ¬ G.Adj v w := by
  simp only [IsPleat, Set.not_subset, mem_neighborSet]

/-- Graph isomorphisms preserve the pleat property. -/
theorem Iso.isPleat_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    H.IsPleat ↔ G.IsPleat := by
  simp only [SimpleGraph.isPleat_iff]
  refine ⟨fun hH u v huv ↦ ?_, fun hG u v huv ↦ ?_⟩
  · obtain ⟨w, h1, h2⟩ := hH (e.injective.ne huv)
    exact ⟨e.symm w, by simpa using (e.symm.map_rel_iff).mpr h1,
      by simpa using mt (e.symm.map_rel_iff).mp h2⟩
  · obtain ⟨w, h1, h2⟩ := hG (e.symm.injective.ne huv)
    exact ⟨e w, by simpa [e.apply_symm_apply] using (e.map_rel_iff).mpr h1,
      by simpa [e.apply_symm_apply] using mt (e.map_rel_iff).mp h2⟩

/-- Every complete graph `⊤` is a pleat. -/
theorem isPleat_top (V : Type*) : (⊤ : SimpleGraph V).IsPleat := by
  rw [isPleat_iff]
  intro u v huv
  exact ⟨v, huv, SimpleGraph.irrefl (G := ⊤)⟩

/-- The $4$-cycle `cycleGraph 4` is not a pleat: opposite vertices `0` and `2` have identical
neighborhoods. -/
theorem not_isPleat_cycleGraph_four : ¬ (cycleGraph 4).IsPleat := by
  rw [isPleat_iff]
  push Not
  refine ⟨0, 2, by decide, fun w hw ↦ ?_⟩
  rw [cycleGraph_adj] at hw ⊢
  revert hw
  fin_cases w <;> decide

end Pleat

/-! ### 2. Spider Pairs and Graph $\times$-Homotopy -/

section GraphHomotopy

variable {V W U : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {K : SimpleGraph U}

/-- Two graph homomorphisms `f, g : G →g H` form a *spider pair* if they differ at a single
vertex and agree on all other vertices. -/
def Hom.IsSpiderPair (f g : G →g H) : Prop :=
  ∃ v : V, f v ≠ g v ∧ ∀ u : V, u ≠ v → f u = g u

/-- Definitional expansion of `SimpleGraph.Hom.IsSpiderPair`. -/
theorem Hom.isSpiderPair_def (f g : G →g H) :
    f.IsSpiderPair g = ∃ v : V, f v ≠ g v ∧ ∀ u : V, u ≠ v → f u = g u := by rfl

/-- Characterization of `SimpleGraph.Hom.IsSpiderPair`. -/
@[simp] theorem Hom.isSpiderPair_iff {f g : G →g H} :
    f.IsSpiderPair g ↔ ∃ v : V, f v ≠ g v ∧ ∀ u : V, u ≠ v → f u = g u := by rfl

/-- Being a spider pair is symmetric. -/
theorem Hom.IsSpiderPair.symm {f g : G →g H} (h : f.IsSpiderPair g) : g.IsSpiderPair f := by
  obtain ⟨v, hne, heq⟩ := h
  exact ⟨v, hne.symm, fun u hu ↦ (heq u hu).symm⟩

/-- One-step $\times$-homotopy between graph homomorphisms `f, g : G →g H`, corresponding to a
graph homomorphism $G \times I_1 \to H$ restricting to `f` at $0$ and `g` at $1$. -/
def Hom.XHomotopicOneStep (f g : G →g H) : Prop :=
  ∀ ⦃u v : V⦄, G.Adj u v → H.Adj (f u) (g v)

/-- Definitional expansion of `SimpleGraph.Hom.XHomotopicOneStep`. -/
theorem Hom.xHomotopicOneStep_def (f g : G →g H) :
    f.XHomotopicOneStep g = ∀ ⦃u v : V⦄, G.Adj u v → H.Adj (f u) (g v) := by rfl

/-- Characterization of `SimpleGraph.Hom.XHomotopicOneStep`. -/
@[simp] theorem Hom.xHomotopicOneStep_iff {f g : G →g H} :
    f.XHomotopicOneStep g ↔ ∀ ⦃u v : V⦄, G.Adj u v → H.Adj (f u) (g v) := by rfl

/-- One-step $\times$-homotopy is reflexive. -/
theorem Hom.XHomotopicOneStep.refl (f : G →g H) : f.XHomotopicOneStep f :=
  fun _ _ huv ↦ f.map_rel huv

/-- One-step $\times$-homotopy is symmetric. -/
theorem Hom.XHomotopicOneStep.symm {f g : G →g H} (h : f.XHomotopicOneStep g) :
    g.XHomotopicOneStep f :=
  fun _ _ huv ↦ (h huv.symm).symm

/-- Every spider pair is a one-step $\times$-homotopy. -/
theorem Hom.IsSpiderPair.xHomotopicOneStep {f g : G →g H} (h : f.IsSpiderPair g) :
    f.XHomotopicOneStep g := by
  obtain ⟨v₀, _, heq⟩ := h
  intro u v huv
  by_cases hv : v = v₀
  · have hu : u ≠ v₀ := fun h' ↦ G.loopless.irrefl u (by simp [h', hv] at huv)
    rw [heq u hu]
    exact g.map_rel huv
  · rw [← heq v hv]
    exact f.map_rel huv

/-- Two graph homomorphisms `f, g : G →g H` are $\times$-homotopic if there exists a finite
chain $\Lambda : G \times I_n \to H$ interpolating from `f` to `g` via one-step $\times$-homotopies
between consecutive slices. -/
def Hom.XHomotopic (f g : G →g H) : Prop :=
  ∃ (n : ℕ) (Λ : Fin (n + 1) → (G →g H)),
    Λ 0 = f ∧ Λ (Fin.last n) = g ∧ ∀ k : Fin n, (Λ k.castSucc).XHomotopicOneStep (Λ k.succ)

/-- Definitional expansion of `SimpleGraph.Hom.XHomotopic`. -/
theorem Hom.xHomotopic_def (f g : G →g H) :
    f.XHomotopic g = ∃ (n : ℕ) (Λ : Fin (n + 1) → (G →g H)),
      Λ 0 = f ∧ Λ (Fin.last n) = g ∧
      ∀ k : Fin n, (Λ k.castSucc).XHomotopicOneStep (Λ k.succ) := by rfl

/-- Graph $\times$-homotopy coincides with the reflexive-transitive closure of one-step
$\times$-homotopy. -/
theorem Hom.xHomotopic_iff_reflTransGen {f g : G →g H} :
    f.XHomotopic g ↔ Relation.ReflTransGen Hom.XHomotopicOneStep f g := by
  constructor
  · rintro ⟨n, Λ, h0, hlast, hstep⟩
    suffices ∀ m : ℕ, ∀ (hm : m ≤ n),
        Relation.ReflTransGen Hom.XHomotopicOneStep (Λ 0) (Λ ⟨m, Nat.lt_succ_of_le hm⟩) by
      have hn := this n le_rfl
      rw [h0] at hn
      rwa [show (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = Fin.last n from rfl, hlast] at hn
    intro m hm
    induction m with
    | zero => exact .refl
    | succ m ih => exact (ih (Nat.le_of_succ_le hm)).tail (hstep ⟨m, hm⟩)
  · intro h
    induction h with
    | refl => exact ⟨0, fun _ ↦ f, rfl, rfl, fun k ↦ k.elim0⟩
    | @tail b c _ hbc ih =>
      obtain ⟨n, Λ, h0, hlast, hstep⟩ := ih
      refine ⟨n + 1, Fin.snoc Λ c, ?_, by simp, fun k ↦ ?_⟩
      · simpa [Fin.snoc_castSucc] using h0
      · refine Fin.lastCases ?_ (fun j ↦ ?_) k
        · simpa [Fin.snoc_castSucc, Fin.snoc_last, hlast] using hbc
        · have hj1 : (j.castSucc : Fin (n + 1)).castSucc = j.castSucc.castSucc := rfl
          have hj2 : (j.castSucc : Fin (n + 1)).succ = j.succ.castSucc := rfl
          rw [hj1, hj2, Fin.snoc_castSucc, Fin.snoc_castSucc]
          exact hstep j

/-- Graph $\times$-homotopy is reflexive. -/
theorem Hom.XHomotopic.refl (f : G →g H) : f.XHomotopic f :=
  Hom.xHomotopic_iff_reflTransGen.mpr .refl

/-- Graph $\times$-homotopy is symmetric. -/
theorem Hom.XHomotopic.symm {f g : G →g H} (h : f.XHomotopic g) : g.XHomotopic f := by
  rw [Hom.xHomotopic_iff_reflTransGen] at h ⊢
  induction h with
  | refl => exact .refl
  | tail _ hbc ih => exact (Relation.ReflTransGen.single hbc.symm).trans ih

/-- Graph $\times$-homotopy is transitive. -/
theorem Hom.XHomotopic.trans {f g h : G →g H} (h₁ : f.XHomotopic g) (h₂ : g.XHomotopic h) :
    f.XHomotopic h := by
  rw [Hom.xHomotopic_iff_reflTransGen] at h₁ h₂ ⊢
  exact h₁.trans h₂

/-- A spider pair is $\times$-homotopic. -/
theorem Hom.IsSpiderPair.xHomotopic {f g : G →g H} (h : f.IsSpiderPair g) : f.XHomotopic g :=
  Hom.xHomotopic_iff_reflTransGen.mpr (Relation.ReflTransGen.single h.xHomotopicOneStep)

/-- Post-composition preserves $\times$-homotopy. -/
theorem Hom.XHomotopic.comp_left (φ : H →g K) {f g : G →g H} (h : f.XHomotopic g) :
    (φ.comp f).XHomotopic (φ.comp g) := by
  rw [Hom.xHomotopic_iff_reflTransGen] at h ⊢
  induction h with
  | refl => exact .refl
  | tail _ hbc ih => exact ih.tail (fun _ _ huv ↦ φ.map_rel (hbc huv))

/-- Pre-composition preserves $\times$-homotopy. -/
theorem Hom.XHomotopic.comp_right {f g : H →g K} (h : f.XHomotopic g) (φ : G →g H) :
    (f.comp φ).XHomotopic (g.comp φ) := by
  rw [Hom.xHomotopic_iff_reflTransGen] at h ⊢
  induction h with
  | refl => exact .refl
  | tail _ hbc ih => exact ih.tail (fun _ _ huv ↦ hbc (φ.map_rel huv))

end GraphHomotopy

/-! ### 3. Walk Prunes, Spider Moves, and $\times$-Homotopy Rel Endpoints -/

section WalkHomotopy

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- Graph isomorphism `pathGraph m ≃g pathGraph n` induced by `h : m = n`. -/
def pathGraphCastIso {m n : ℕ} (h : m = n) : pathGraph m ≃g pathGraph n where
  toEquiv := finCongr h
  map_rel_iff' := by subst h; simp

/-- Evaluation of `SimpleGraph.pathGraphCastIso`. -/
@[simp] theorem pathGraphCastIso_apply_val {m n : ℕ} (h : m = n) (i : Fin m) :
    (pathGraphCastIso h i).val = i.val := by subst h; rfl

/-- The graph homomorphism `pathGraph (w.length + 1) →g G` induced by a walk `w` without requiring
decidable equality on vertices. -/
def Walk.toPathGraphHom {u v : V} (w : G.Walk u v) : pathGraph (w.length + 1) →g G where
  toFun k := w.getVert k.val
  map_rel' {a b} hab := by
    rw [pathGraph_adj] at hab
    rcases hab with h | h
    · have ha : a.val < w.length := by omega
      rw [← h]
      exact w.adj_getVert_succ ha
    · have hb : b.val < w.length := by omega
      rw [← h]
      exact (w.adj_getVert_succ hb).symm

/-- Evaluation of `SimpleGraph.Walk.toPathGraphHom`. -/
@[simp] theorem Walk.toPathGraphHom_apply {u v : V} (w : G.Walk u v) (k : Fin (w.length + 1)) :
    w.toPathGraphHom k = w.getVert k.val := by rfl

/-- `SimpleGraph.Walk.toPathGraphHom` agrees with `SimpleGraph.Walk.pathGraphHom`. -/
theorem Walk.toPathGraphHom_eq_pathGraphHom {u v : V} (w : G.Walk u v) :
    w.toPathGraphHom = w.pathGraphHom := by
  ext k
  change w.getVert k.val = w.support[k.val]
  exact (w.support_getElem_eq_getVert (by rw [Walk.length_support]; exact k.isLt)).symm

/-- A walk `w` is *prunable* if it contains a two-step backtrack `x → y → x`. -/
def Walk.Prunable {u v : V} (w : G.Walk u v) : Prop :=
  ∃ (x y : V) (p : G.Walk u x) (h : G.Adj x y) (q : G.Walk x v),
    w = p.append (.cons h (.cons h.symm q))

/-- Definitional expansion of `SimpleGraph.Walk.Prunable`. -/
theorem Walk.prunable_def {u v : V} (w : G.Walk u v) :
    w.Prunable = ∃ (x y : V) (p : G.Walk u x) (h : G.Adj x y) (q : G.Walk x v),
      w = p.append (.cons h (.cons h.symm q)) := by rfl

/-- A single *prune* step deletes a two-step backtrack `x → y → x` inside a walk. -/
def Walk.PruneStep {u v : V} (w w' : G.Walk u v) : Prop :=
  ∃ (x y : V) (p : G.Walk u x) (h : G.Adj x y) (q : G.Walk x v),
    w = p.append (.cons h (.cons h.symm q)) ∧ w' = p.append q

/-- Definitional expansion of `SimpleGraph.Walk.PruneStep`. -/
theorem Walk.pruneStep_def {u v : V} (w w' : G.Walk u v) :
    w.PruneStep w' = ∃ (x y : V) (p : G.Walk u x) (h : G.Adj x y) (q : G.Walk x v),
      w = p.append (.cons h (.cons h.symm q)) ∧ w' = p.append q := by rfl

/-- A prunable walk admits a prune step, and conversely. -/
theorem Walk.prunable_iff_exists_pruneStep {u v : V} {w : G.Walk u v} :
    w.Prunable ↔ ∃ w' : G.Walk u v, w.PruneStep w' :=
  ⟨fun ⟨x, y, p, h, q, hw⟩ ↦ ⟨p.append q, x, y, p, h, q, hw, rfl⟩,
    fun ⟨_, x, y, p, h, q, hw, _⟩ ↦ ⟨x, y, p, h, q, hw⟩⟩

/-- A prune step decreases walk length by `2`. -/
theorem Walk.PruneStep.length_eq {u v : V} {w w' : G.Walk u v} (h : w.PruneStep w') :
    w.length = w'.length + 2 := by
  obtain ⟨_, _, p, _, q, rfl, rfl⟩ := h
  simp only [Walk.length_append, Walk.length_cons]
  omega

/-- A single interior *spider move* between walks `w, w' : G.Walk u v` replaces one interior
vertex `b` between `a` and `c` with a distinct common neighbor `b'`. -/
def Walk.SpiderStep {u v : V} (w w' : G.Walk u v) : Prop :=
  ∃ (a b b' c : V) (p : G.Walk u a) (hab : G.Adj a b) (hbc : G.Adj b c)
    (hab' : G.Adj a b') (hb'c : G.Adj b' c) (q : G.Walk c v),
    b ≠ b' ∧ w = p.append (.cons hab (.cons hbc q)) ∧ w' = p.append (.cons hab' (.cons hb'c q))

/-- Definitional expansion of `SimpleGraph.Walk.SpiderStep`. -/
theorem Walk.spiderStep_def {u v : V} (w w' : G.Walk u v) :
    w.SpiderStep w' = ∃ (a b b' c : V) (p : G.Walk u a) (hab : G.Adj a b) (hbc : G.Adj b c)
      (hab' : G.Adj a b') (hb'c : G.Adj b' c) (q : G.Walk c v),
      b ≠ b' ∧ w = p.append (.cons hab (.cons hbc q)) ∧
      w' = p.append (.cons hab' (.cons hb'c q)) := by rfl

/-- Spider steps are symmetric. -/
theorem Walk.SpiderStep.symm {u v : V} {w w' : G.Walk u v} (h : w.SpiderStep w') :
    w'.SpiderStep w := by
  obtain ⟨a, b, b', c, p, hab, hbc, hab', hb'c, q, hne, rfl, rfl⟩ := h
  exact ⟨a, b', b, c, p, hab', hb'c, hab, hbc, q, hne.symm, rfl, rfl⟩

/-- Spider steps preserve walk length. -/
theorem Walk.SpiderStep.length_eq {u v : V} {w w' : G.Walk u v} (h : w.SpiderStep w') :
    w.length = w'.length := by
  obtain ⟨_, _, _, _, p, _, _, _, _, q, _, rfl, rfl⟩ := h
  simp only [Walk.length_append, Walk.length_cons]

private theorem getVert_append_two {u v a b c : V} (p : G.Walk u a) (hab : G.Adj a b)
    (hbc : G.Adj b c) (q : G.Walk c v) (k : ℕ) :
    (p.append (.cons hab (.cons hbc q))).getVert k =
      if k ≤ p.length then p.getVert k
      else if k = p.length + 1 then b
      else q.getVert (k - (p.length + 2)) := by
  by_cases h1 : k ≤ p.length
  · rw [Walk.getVert_append]
    simp only [h1, ↓reduceIte]
    split_ifs with hlt
    · rfl
    · have hk : k = p.length := le_antisymm h1 (not_lt.mp hlt)
      subst hk; simp
  · have hnotlt : ¬ k < p.length := fun h ↦ h1 (le_of_lt h)
    rw [Walk.getVert_append]
    simp only [h1, hnotlt, ↓reduceIte]
    by_cases h2 : k = p.length + 1
    · subst h2; simp
    · simp only [h2, ↓reduceIte]
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show p.length + 2 ≤ k by omega)
      have hsub1 : p.length + 2 + m - p.length = m + 2 := by omega
      have hsub2 : p.length + 2 + m - (p.length + 2) = m := by omega
      rw [hsub1, hsub2]; rfl

/-- A walk spider step induces a spider pair on the associated path-graph homomorphisms. -/
theorem Walk.SpiderStep.isSpiderPair_toPathGraphHom {u v : V} {w w' : G.Walk u v}
    (h : w.SpiderStep w') :
    w.toPathGraphHom.IsSpiderPair
      (w'.toPathGraphHom.comp (pathGraphCastIso (congrArg (· + 1) h.length_eq)).toHom) := by
  obtain ⟨a, b, b', c, p, hab, hbc, hab', hb'c, q, hne, rfl, rfl⟩ := h
  refine ⟨⟨p.length + 1, by simp [Walk.length_append]⟩, ?_, fun k hk ↦ ?_⟩
  · change (p.append (.cons hab (.cons hbc q))).getVert (p.length + 1) ≠
      (p.append (.cons hab' (.cons hb'c q))).getVert (p.length + 1)
    rw [getVert_append_two, getVert_append_two]
    have hnotle : ¬ p.length + 1 ≤ p.length := by omega
    simp [hnotle, hne]
  · change (p.append (.cons hab (.cons hbc q))).getVert k.val =
      (p.append (.cons hab' (.cons hb'c q))).getVert k.val
    rw [getVert_append_two, getVert_append_two]
    have hkval : k.val ≠ p.length + 1 := fun heq ↦ hk (Fin.ext heq)
    by_cases hle : k.val ≤ p.length <;> simp [hle, hkval]

/-- Walk $\times$-homotopy rel endpoints, generated by prunes, anti-prunes, and interior spider
moves. -/
inductive Walk.XHomotopic {u v : V} : G.Walk u v → G.Walk u v → Prop
  /-- Reflexivity of walk $\times$-homotopy. -/
  | refl (w : G.Walk u v) : Walk.XHomotopic w w
  /-- Symmetry of walk $\times$-homotopy. -/
  | symm {w₁ w₂ : G.Walk u v} : Walk.XHomotopic w₁ w₂ → Walk.XHomotopic w₂ w₁
  /-- Transitivity of walk $\times$-homotopy. -/
  | trans {w₁ w₂ w₃ : G.Walk u v} :
      Walk.XHomotopic w₁ w₂ → Walk.XHomotopic w₂ w₃ → Walk.XHomotopic w₁ w₃
  /-- A prune step relates a walk to its pruned walk. -/
  | prune {w₁ w₂ : G.Walk u v} : w₁.PruneStep w₂ → Walk.XHomotopic w₁ w₂
  /-- An interior spider move relates the two walks. -/
  | spider {w₁ w₂ : G.Walk u v} : w₁.SpiderStep w₂ → Walk.XHomotopic w₁ w₂

/-- Same-length rel-endpoint $\times$-homotopy between walks `w₁, w₂ : G.Walk u v` via a morphism
$\Lambda : P_{m+1} \times I_k \to G$ keeping the endpoints `0` and `m` fixed at `u` and `v`. -/
def Walk.XHomotopicSameLengthRelEndpoints {u v : V} (w₁ w₂ : G.Walk u v) : Prop :=
  ∃ (hlen : w₁.length = w₂.length) (k : ℕ) (Λ : Fin (k + 1) → (pathGraph (w₁.length + 1) →g G)),
    Λ 0 = w₁.toPathGraphHom ∧
    Λ (Fin.last k) =
      w₂.toPathGraphHom.comp (pathGraphCastIso (congrArg (· + 1) hlen)).toHom ∧
    (∀ i : Fin (k + 1), Λ i 0 = u ∧ Λ i (Fin.last w₁.length) = v) ∧
    ∀ i : Fin k, (Λ i.castSucc).XHomotopicOneStep (Λ i.succ)

private def walkOfPathGraphHomAux :
    ∀ (n : ℕ) (f : pathGraph (n + 1) →g G), G.Walk (f 0) (f (Fin.last n))
  | 0, _ => .nil
  | n + 1, f =>
    let f' : pathGraph (n + 1) →g G :=
      { toFun := fun i ↦ f i.succ
        map_rel' := fun {a b} hab ↦ f.map_rel (by
          rw [pathGraph_adj] at hab ⊢
          rcases hab with h | h <;> [left; right] <;> simp [Fin.val_succ, h]) }
    have hadj : G.Adj (f 0) (f' 0) :=
      f.map_rel (by rw [pathGraph_adj]; left; rfl)
    Walk.cons hadj (walkOfPathGraphHomAux n f')

private theorem walkOfPathGraphHomAux_getVert :
    ∀ (n : ℕ) (f : pathGraph (n + 1) →g G) (i : Fin (n + 1)),
      (walkOfPathGraphHomAux n f).getVert i.val = f i
  | 0, f, i => by
    have hi : i = 0 := Fin.ext (by omega)
    subst hi; rfl
  | n + 1, f, i => Fin.cases rfl (fun j ↦ walkOfPathGraphHomAux_getVert n _ j) i

private theorem walkOfPathGraphHomAux_length :
    ∀ (n : ℕ) (f : pathGraph (n + 1) →g G), (walkOfPathGraphHomAux n f).length = n
  | 0, _ => rfl
  | n + 1, f => by
    change (walkOfPathGraphHomAux n _).length + 1 = n + 1
    rw [walkOfPathGraphHomAux_length]

private theorem walk_ext_of_getVert {u v : V} :
    ∀ {w₁ w₂ : G.Walk u v}, w₁.length = w₂.length →
      (∀ k : ℕ, k ≤ w₁.length → w₁.getVert k = w₂.getVert k) → w₁ = w₂
  | .nil, .nil, _, _ => rfl
  | .nil, .cons _ _, hlen, _ => by simp at hlen
  | .cons _ _, .nil, hlen, _ => by simp at hlen
  | @Walk.cons _ _ u a v h₁ p₁, @Walk.cons _ _ _ b _ h₂ p₂, hlen, hget => by
    have hab : a = b := by simpa using hget 1 (by simp)
    subst hab
    congr 1
    refine walk_ext_of_getVert (by simpa using hlen) (fun k hk ↦ ?_)
    simpa using hget (k + 1) (by simpa using Nat.succ_le_succ hk)

private def walkOfPathGraphHom {n : ℕ} {u v : V} (f : pathGraph (n + 1) →g G)
    (h0 : f 0 = u) (hlast : f (Fin.last n) = v) : G.Walk u v :=
  (walkOfPathGraphHomAux n f).copy h0 hlast

private theorem walkOfPathGraphHom_getVert {n : ℕ} {u v : V} (f : pathGraph (n + 1) →g G)
    (h0 : f 0 = u) (hlast : f (Fin.last n) = v) (i : Fin (n + 1)) :
    (walkOfPathGraphHom f h0 hlast).getVert i.val = f i := by
  simp only [walkOfPathGraphHom, Walk.getVert_copy]
  exact walkOfPathGraphHomAux_getVert n f i

private theorem walkOfPathGraphHom_length {n : ℕ} {u v : V} (f : pathGraph (n + 1) →g G)
    (h0 : f 0 = u) (hlast : f (Fin.last n) = v) :
    (walkOfPathGraphHom f h0 hlast).length = n := by
  simp [walkOfPathGraphHom, walkOfPathGraphHomAux_length]

private theorem walk_spiderStep_of_differ_at_one {n : ℕ} {u v : V}
    (f g : pathGraph (n + 1) →g G) (hf0 : f 0 = u) (hfl : f (Fin.last n) = v)
    (hg0 : g 0 = u) (hgl : g (Fin.last n) = v) (r : Fin (n + 1))
    (hr_ne : f r ≠ g r) (hagree : ∀ i : Fin (n + 1), i ≠ r → f i = g i) :
    (walkOfPathGraphHom f hf0 hfl).SpiderStep (walkOfPathGraphHom g hg0 hgl) := by
  have hr_pos : 0 < r.val := by
    by_contra h0
    have hr0 : r = 0 := Fin.ext (by change r.val = 0; omega)
    exact hr_ne (hr0 ▸ hf0.trans hg0.symm)
  have hr_lt : r.val < n := by
    by_contra hl
    have hrn : r.val ≤ n := Nat.lt_succ_iff.mp r.isLt
    have hrl : r = Fin.last n := Fin.ext (by change r.val = n; omega)
    exact hr_ne (hrl ▸ hfl.trans hgl.symm)
  let rPrev : Fin (n + 1) := ⟨r.val - 1, by omega⟩
  let rNext : Fin (n + 1) := ⟨r.val + 1, by omega⟩
  have hrPrev_val : rPrev.val = r.val - 1 := rfl
  have hrNext_val : rNext.val = r.val + 1 := rfl
  have hrPrev_ne : rPrev ≠ r := fun h ↦ by have := congrArg Fin.val h; omega
  have hrNext_ne : rNext ≠ r := fun h ↦ by have := congrArg Fin.val h; omega
  have hadj_pr : (pathGraph (n + 1)).Adj rPrev r := by
    rw [pathGraph_adj]; left; omega
  have hadj_rn : (pathGraph (n + 1)).Adj r rNext := by
    rw [pathGraph_adj]; left; omega
  let fPrefix : pathGraph (rPrev.val + 1) →g G :=
    { toFun := fun i ↦ f ⟨i.val, by omega⟩
      map_rel' := fun {x y} hxy ↦ f.map_rel (by rw [pathGraph_adj] at hxy ⊢; simpa using hxy) }
  let fSuffix : pathGraph (n - rNext.val + 1) →g G :=
    { toFun := fun i ↦ f ⟨rNext.val + i.val, by omega⟩
      map_rel' := fun {x y} hxy ↦ f.map_rel (by
        rw [pathGraph_adj] at hxy ⊢; rcases hxy with h | h <;> [left; right] <;> dsimp <;> omega) }
  have hp0 : fPrefix 0 = u := hf0
  have hpl : fPrefix (Fin.last rPrev.val) = f rPrev := by
    change f ⟨rPrev.val, _⟩ = f rPrev; rfl
  have hq0 : fSuffix 0 = f rNext := by
    change f ⟨rNext.val + 0, _⟩ = f rNext
    simp
  have hql : fSuffix (Fin.last (n - rNext.val)) = v := by
    change f ⟨rNext.val + (n - rNext.val), _⟩ = v
    rw [show (⟨rNext.val + (n - rNext.val), by omega⟩ : Fin (n + 1)) = Fin.last n from
      Fin.ext (by simp [hrNext_val]; omega)]
    exact hfl
  let p : G.Walk u (f rPrev) := walkOfPathGraphHom fPrefix hp0 hpl
  let q : G.Walk (f rNext) v := walkOfPathGraphHom fSuffix hq0 hql
  refine ⟨f rPrev, f r, g r, f rNext, p, f.map_rel hadj_pr, f.map_rel hadj_rn,
    hagree rPrev hrPrev_ne ▸ g.map_rel hadj_pr, hagree rNext hrNext_ne ▸ g.map_rel hadj_rn,
    q, hr_ne, ?_, ?_⟩
  · refine walk_ext_of_getVert (by
      simp only [p, q, Walk.length_append, Walk.length_cons, walkOfPathGraphHom_length]
      omega) (fun k hk ↦ ?_)
    have hkn : k ≤ n := by simpa [walkOfPathGraphHom_length] using hk
    rw [getVert_append_two, walkOfPathGraphHom_getVert f hf0 hfl ⟨k, Nat.lt_succ_of_le hkn⟩]
    simp only [p, q, walkOfPathGraphHom_length]
    by_cases h1 : k ≤ rPrev.val
    · simp only [h1, ↓reduceIte]
      rw [walkOfPathGraphHom_getVert fPrefix hp0 hpl ⟨k, Nat.lt_succ_of_le h1⟩]
      rfl
    · simp only [h1, ↓reduceIte]
      by_cases h2 : k = rPrev.val + 1
      · simp only [h2, ↓reduceIte]
        congr 1; exact Fin.ext (by simp; omega)
      · simp only [h2, ↓reduceIte]
        have hsub : k - (rPrev.val + 2) < n - rNext.val + 1 := by omega
        rw [walkOfPathGraphHom_getVert fSuffix hq0 hql ⟨k - (rPrev.val + 2), hsub⟩]
        change f ⟨k, _⟩ = f ⟨rNext.val + (k - (rPrev.val + 2)), _⟩
        congr 1; exact Fin.ext (by simp; omega)
  · refine walk_ext_of_getVert (by
      simp only [p, q, Walk.length_append, Walk.length_cons, walkOfPathGraphHom_length]
      omega) (fun k hk ↦ ?_)
    have hkn : k ≤ n := by simpa [walkOfPathGraphHom_length] using hk
    rw [getVert_append_two, walkOfPathGraphHom_getVert g hg0 hgl ⟨k, Nat.lt_succ_of_le hkn⟩]
    simp only [p, q, walkOfPathGraphHom_length]
    by_cases h1 : k ≤ rPrev.val
    · simp only [h1, ↓reduceIte]
      rw [walkOfPathGraphHom_getVert fPrefix hp0 hpl ⟨k, Nat.lt_succ_of_le h1⟩]
      have hkne : (⟨k, Nat.lt_succ_of_le hkn⟩ : Fin (n + 1)) ≠ r := by
        intro heq; have := congrArg Fin.val heq; simp only at this; omega
      exact (hagree ⟨k, Nat.lt_succ_of_le hkn⟩ hkne).symm
    · simp only [h1, ↓reduceIte]
      by_cases h2 : k = rPrev.val + 1
      · simp only [h2, ↓reduceIte]
        congr 1; exact Fin.ext (by simp; omega)
      · simp only [h2, ↓reduceIte]
        have hkne : (⟨k, Nat.lt_succ_of_le hkn⟩ : Fin (n + 1)) ≠ r := by
          intro heq; have := congrArg Fin.val heq; simp only at this; omega
        have hsub : k - (rPrev.val + 2) < n - rNext.val + 1 := by omega
        rw [walkOfPathGraphHom_getVert fSuffix hq0 hql ⟨k - (rPrev.val + 2), hsub⟩]
        change g ⟨k, _⟩ = f ⟨rNext.val + (k - (rPrev.val + 2)), _⟩
        have hidx : (⟨rNext.val + (k - (rPrev.val + 2)), by omega⟩ : Fin (n + 1)) =
            ⟨k, Nat.lt_succ_of_le hkn⟩ := Fin.ext (by simp; omega)
        rw [hidx]
        exact (hagree ⟨k, Nat.lt_succ_of_le hkn⟩ hkne).symm

private theorem walk_xHomotopic_of_oneStep_relEndpoints {n : ℕ} {u v : V}
    (f g : pathGraph (n + 1) →g G) (hf0 : f 0 = u) (hfl : f (Fin.last n) = v)
    (hg0 : g 0 = u) (hgl : g (Fin.last n) = v) (hstep : f.XHomotopicOneStep g) :
    (walkOfPathGraphHom f hf0 hfl).XHomotopic (walkOfPathGraphHom g hg0 hgl) := by
  classical
  let slice : (m : ℕ) → pathGraph (n + 1) →g G := fun m ↦
    { toFun := fun i ↦ if i.val < m then g i else f i
      map_rel' := fun {a b} hab ↦ by
        rw [pathGraph_adj] at hab
        rcases hab with h | h
        · by_cases ha : a.val < m
          · by_cases hb : b.val < m
            · simpa [ha, hb] using g.map_rel (by rw [pathGraph_adj]; left; exact h)
            · simpa [ha, hb] using (hstep.symm (by rw [pathGraph_adj]; left; exact h))
          · have hb : ¬ b.val < m := by omega
            simpa [ha, hb] using f.map_rel (by rw [pathGraph_adj]; left; exact h)
        · by_cases hb : b.val < m
          · by_cases ha : a.val < m
            · simpa [ha, hb] using g.map_rel (by rw [pathGraph_adj]; right; exact h)
            · simpa [ha, hb] using hstep (by rw [pathGraph_adj]; right; exact h)
          · have ha : ¬ a.val < m := by omega
            simpa [ha, hb] using f.map_rel (by rw [pathGraph_adj]; right; exact h) }
  have hslice0 : ∀ m, slice m 0 = u := fun m ↦ by
    change (if (0 : ℕ) < m then g 0 else f 0) = u
    split_ifs <;> assumption
  have hslicel : ∀ m, slice m (Fin.last n) = v := fun m ↦ by
    change (if n < m then g (Fin.last n) else f (Fin.last n)) = v
    split_ifs <;> assumption
  have hchain : ∀ m : ℕ, m ≤ n + 1 →
      (walkOfPathGraphHom (slice 0) (hslice0 0) (hslicel 0)).XHomotopic
        (walkOfPathGraphHom (slice m) (hslice0 m) (hslicel m)) := by
    intro m hm
    induction m with
    | zero => exact .refl _
    | succ m ih =>
      have ih' := ih (Nat.le_of_succ_le hm)
      let r : Fin (n + 1) := ⟨m, hm⟩
      have hagree : ∀ i : Fin (n + 1), i ≠ r → slice m i = slice (m + 1) i := by
        intro i hir
        have hne : i.val ≠ m := fun h ↦ hir (Fin.ext h)
        change (if i.val < m then g i else f i) = if i.val < m + 1 then g i else f i
        by_cases hlt : i.val < m
        · simp [hlt, show i.val < m + 1 by omega]
        · simp [hlt, show ¬ i.val < m + 1 by omega]
      by_cases hfg : slice m r = slice (m + 1) r
      · have hseq : slice m = slice (m + 1) := by
          ext i; by_cases hir : i = r
          · exact hir ▸ hfg
          · exact hagree i hir
        have hweq : walkOfPathGraphHom (slice m) (hslice0 m) (hslicel m) =
            walkOfPathGraphHom (slice (m + 1)) (hslice0 (m + 1)) (hslicel (m + 1)) := by
          refine walk_ext_of_getVert (by simp [walkOfPathGraphHom_length]) (fun k hk ↦ ?_)
          have hkn : k < n + 1 := Nat.lt_succ_of_le (by simpa [walkOfPathGraphHom_length] using hk)
          rw [walkOfPathGraphHom_getVert _ _ _ ⟨k, hkn⟩,
            walkOfPathGraphHom_getVert _ _ _ ⟨k, hkn⟩, hseq]
        exact hweq ▸ ih'
      · exact ih'.trans (.spider (walk_spiderStep_of_differ_at_one (slice m) (slice (m + 1))
          (hslice0 m) (hslicel m) (hslice0 (m + 1)) (hslicel (m + 1)) r hfg hagree))
  have hs0 : walkOfPathGraphHom (slice 0) (hslice0 0) (hslicel 0) =
      walkOfPathGraphHom f hf0 hfl := by
    refine walk_ext_of_getVert (by simp [walkOfPathGraphHom_length]) (fun k hk ↦ ?_)
    have hkn : k < n + 1 := Nat.lt_succ_of_le (by simpa [walkOfPathGraphHom_length] using hk)
    rw [walkOfPathGraphHom_getVert _ _ _ ⟨k, hkn⟩, walkOfPathGraphHom_getVert _ _ _ ⟨k, hkn⟩]
    simp [slice]
  have hsn : walkOfPathGraphHom (slice (n + 1)) (hslice0 (n + 1)) (hslicel (n + 1)) =
      walkOfPathGraphHom g hg0 hgl := by
    refine walk_ext_of_getVert (by simp [walkOfPathGraphHom_length]) (fun k hk ↦ ?_)
    have hkn : k < n + 1 := Nat.lt_succ_of_le (by simpa [walkOfPathGraphHom_length] using hk)
    rw [walkOfPathGraphHom_getVert _ _ _ ⟨k, hkn⟩, walkOfPathGraphHom_getVert _ _ _ ⟨k, hkn⟩]
    change (if k < n + 1 then g ⟨k, hkn⟩ else f ⟨k, hkn⟩) = g ⟨k, hkn⟩
    simp only [hkn, ↓reduceIte]
  simpa [hs0, hsn] using hchain (n + 1) le_rfl

/-- Every same-length rel-endpoint $\times$-homotopy between walks implies `Walk.XHomotopic`. -/
theorem Walk.XHomotopicSameLengthRelEndpoints.xHomotopic {u v : V} {w₁ w₂ : G.Walk u v}
    (h : w₁.XHomotopicSameLengthRelEndpoints w₂) : w₁.XHomotopic w₂ := by
  obtain ⟨hlen, k, Λ, h0, hlast, hend, hstep⟩ := h
  have hchain : ∀ m : ℕ, ∀ (hm : m ≤ k),
      (walkOfPathGraphHom (Λ 0) (hend 0).1 (hend 0).2).XHomotopic
        (walkOfPathGraphHom (Λ ⟨m, Nat.lt_succ_of_le hm⟩)
          (hend ⟨m, Nat.lt_succ_of_le hm⟩).1 (hend ⟨m, Nat.lt_succ_of_le hm⟩).2) := by
    intro m hm
    induction m with
    | zero => exact .refl _
    | succ m ih =>
      exact (ih (Nat.le_of_succ_le hm)).trans
        (walk_xHomotopic_of_oneStep_relEndpoints _ _ _ _ _ _ (hstep ⟨m, hm⟩))
  have hw1 : walkOfPathGraphHom (Λ 0) (hend 0).1 (hend 0).2 = w₁ := by
    refine walk_ext_of_getVert (walkOfPathGraphHom_length _ _ _) (fun i hi ↦ ?_)
    have hi' : i < w₁.length + 1 :=
      Nat.lt_succ_of_le (by simpa [walkOfPathGraphHom_length] using hi)
    rw [walkOfPathGraphHom_getVert _ _ _ ⟨i, hi'⟩, h0]
    rfl
  have hw2 : walkOfPathGraphHom (Λ (Fin.last k)) (hend (Fin.last k)).1 (hend (Fin.last k)).2 =
      w₂ := by
    refine walk_ext_of_getVert ((walkOfPathGraphHom_length _ _ _).trans hlen) (fun i hi ↦ ?_)
    have hi' : i < w₁.length + 1 :=
      Nat.lt_succ_of_le (by simpa [walkOfPathGraphHom_length] using hi)
    rw [walkOfPathGraphHom_getVert _ _ _ ⟨i, hi'⟩, hlast]
    change w₂.getVert (pathGraphCastIso (congrArg (· + 1) hlen) ⟨i, hi'⟩).val = w₂.getVert i
    rw [pathGraphCastIso_apply_val]
  have hfin := hchain k le_rfl
  rw [hw1] at hfin
  rwa [show walkOfPathGraphHom (Λ ⟨k, Nat.lt_succ_self k⟩) _ _ = w₂ from hw2] at hfin

/-- Every interior spider step gives a same-length rel-endpoint $\times$-homotopy. -/
theorem Walk.SpiderStep.xHomotopicSameLengthRelEndpoints {u v : V} {w₁ w₂ : G.Walk u v}
    (h : w₁.SpiderStep w₂) : w₁.XHomotopicSameLengthRelEndpoints w₂ := by
  refine ⟨h.length_eq, 1,
    ![w₁.toPathGraphHom,
      w₂.toPathGraphHom.comp (pathGraphCastIso (congrArg (· + 1) h.length_eq)).toHom],
    rfl, rfl, fun i ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i
    · exact ⟨w₁.getVert_zero, w₁.getVert_length⟩
    · refine ⟨?_, ?_⟩
      · change w₂.getVert (pathGraphCastIso (congrArg (· + 1) h.length_eq) 0).val = u
        rw [pathGraphCastIso_apply_val]; exact w₂.getVert_zero
      · change w₂.getVert
          (pathGraphCastIso (congrArg (· + 1) h.length_eq) (Fin.last w₁.length)).val = v
        rw [pathGraphCastIso_apply_val]; simp [h.length_eq]
  · fin_cases i
    exact h.isSpiderPair_toPathGraphHom.xHomotopicOneStep

/-- The $2$-cell family of closed walks of length $4$ on a simple graph `G`. -/
def fourCycleCell {v : V} (c : G.Walk v v) : Prop :=
  c.length = 4

/-- Definitional expansion of `SimpleGraph.fourCycleCell`. -/
theorem fourCycleCell_def {v : V} (c : G.Walk v v) :
    fourCycleCell c = (c.length = 4) := by rfl

/-- Characterization of `SimpleGraph.fourCycleCell`. -/
@[simp] theorem fourCycleCell_iff {v : V} {c : G.Walk v v} :
    fourCycleCell c ↔ c.length = 4 := by rfl

/-- Walk $\times$-homotopy rel endpoints (generated by prunes, anti-prunes, and interior spider
moves) coincides with combinatorial walk homotopy relative to closed walks of length $4$. -/
theorem Walk.xHomotopic_iff_relHomotopic_fourCycleCell {u v : V} {w₁ w₂ : G.Walk u v} :
    w₁.XHomotopic w₂ ↔ w₁.RelHomotopic fourCycleCell w₂ := by
  constructor
  · intro h
    induction h with
    | refl w => exact .refl w
    | symm _ ih => exact ih.symm
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    | prune hp =>
      obtain ⟨x, y, p, hadj, q, rfl, rfl⟩ := hp
      exact .cancel_backtrack p hadj q
    | spider hs =>
      obtain ⟨a, b, b', c, p, hab, hbc, hab', hb'c, q, _, rfl, rfl⟩ := hs
      let sq : G.Walk a a := .cons hab (.cons hbc (.cons hb'c.symm (.cons hab'.symm .nil)))
      have h1 : (p.append (.cons hab' (.cons hb'c q))).RelHomotopic fourCycleCell
          (p.append (sq.append (.cons hab' (.cons hb'c q)))) :=
        (Walk.RelHomotopic.cell p (rfl : fourCycleCell sq) (.cons hab' (.cons hb'c q))).symm
      have h2 : (p.append (sq.append (.cons hab' (.cons hb'c q)))).RelHomotopic fourCycleCell
          (p.append (.cons hab (.cons hbc (.cons hb'c.symm (.cons hb'c q))))) := by
        have hstep := Walk.RelHomotopic.cancel_backtrack (C := fourCycleCell)
          (p.append (.cons hab (.cons hbc (.cons hb'c.symm .nil)))) hab'.symm (.cons hb'c q)
        have h_l : (p.append (.cons hab (.cons hbc (.cons hb'c.symm .nil)))).append
            (.cons hab'.symm (.cons hab' (.cons hb'c q))) =
            p.append (sq.append (.cons hab' (.cons hb'c q))) := by
          rw [← Walk.append_assoc]; rfl
        have h_r : (p.append (.cons hab (.cons hbc (.cons hb'c.symm .nil)))).append
            (.cons hb'c q) =
            p.append (.cons hab (.cons hbc (.cons hb'c.symm (.cons hb'c q)))) := by
          rw [← Walk.append_assoc]; rfl
        rwa [h_l, h_r] at hstep
      have h3 : (p.append (.cons hab (.cons hbc (.cons hb'c.symm (.cons hb'c q))))).RelHomotopic
          fourCycleCell (p.append (.cons hab (.cons hbc q))) := by
        have hstep := Walk.RelHomotopic.cancel_backtrack (C := fourCycleCell)
          (p.append (.cons hab (.cons hbc .nil))) hb'c.symm q
        have h_l : (p.append (.cons hab (.cons hbc .nil))).append
            (.cons hb'c.symm (.cons hb'c q)) =
            p.append (.cons hab (.cons hbc (.cons hb'c.symm (.cons hb'c q)))) := by
          rw [← Walk.append_assoc]; rfl
        have h_r : (p.append (.cons hab (.cons hbc .nil))).append q =
            p.append (.cons hab (.cons hbc q)) := by
          rw [← Walk.append_assoc]; rfl
        rwa [h_l, h_r] at hstep
      exact (h1.trans (h2.trans h3)).symm
  · intro h
    induction h with
    | refl w => exact .refl w
    | symm _ ih => exact ih.symm
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    | cancel_backtrack p hadj q => exact .prune ⟨_, _, p, hadj, q, rfl, rfl⟩
    | @cell x p c hc q =>
      cases c with
      | nil => simp [fourCycleCell] at hc
      | @cons _ b _ hab c₁ =>
        cases c₁ with
        | nil => simp [fourCycleCell] at hc
        | @cons _ d _ hbd c₂ =>
          cases c₂ with
          | nil => simp [fourCycleCell] at hc
          | @cons _ e _ hde c₃ =>
            cases c₃ with
            | nil => simp [fourCycleCell] at hc
            | @cons _ x' _ hex c₄ =>
              cases c₄ with
              | cons _ _ => simp [fourCycleCell] at hc
              | nil =>
                have hprune_from_e :
                    (p.append (.cons hex.symm (.cons hde.symm
                      (.cons hde (.cons hex q))))).XHomotopic (p.append q) := by
                  have h1 : (p.append (.cons hex.symm (.cons hde.symm
                      (.cons hde (.cons hex q))))).XHomotopic
                      (p.append (.cons hex.symm (.cons hex q))) :=
                    .prune ⟨e, d, p.append (.cons hex.symm .nil), hde.symm, .cons hex q,
                      by rw [← Walk.append_assoc]; rfl, by rw [← Walk.append_assoc]; rfl⟩
                  exact h1.trans (.prune ⟨x, e, p, hex.symm, q, rfl, rfl⟩)
                by_cases hbe : b = e
                · subst hbe; exact hprune_from_e
                · exact (Walk.XHomotopic.spider
                    ⟨x, b, e, d, p, hab, hbd, hex.symm, hde.symm, .cons hde (.cons hex q),
                      hbe, rfl, rfl⟩).trans hprune_from_e

/-- Prepending a walk preserves `Walk.XHomotopic`. -/
theorem Walk.XHomotopic.append_left {s u v : V} (r : G.Walk s u) {w₁ w₂ : G.Walk u v}
    (h : w₁.XHomotopic w₂) : (r.append w₁).XHomotopic (r.append w₂) := by
  rw [Walk.xHomotopic_iff_relHomotopic_fourCycleCell] at h ⊢
  exact h.append_left r

/-- Appending a walk on the right preserves `Walk.XHomotopic`. -/
theorem Walk.XHomotopic.append_right {u v t : V} {w₁ w₂ : G.Walk u v}
    (h : w₁.XHomotopic w₂) (r : G.Walk v t) : (w₁.append r).XHomotopic (w₂.append r) := by
  rw [Walk.xHomotopic_iff_relHomotopic_fourCycleCell] at h ⊢
  exact h.append_right r

/-- Concatenation respects `Walk.XHomotopic` in both arguments. -/
theorem Walk.XHomotopic.append {u v t : V} {w₁ w₁' : G.Walk u v} {w₂ w₂' : G.Walk v t}
    (h₁ : w₁.XHomotopic w₁') (h₂ : w₂.XHomotopic w₂') :
    (w₁.append w₂).XHomotopic (w₁'.append w₂') :=
  (h₁.append_right w₂).trans (h₂.append_left w₁')

/-- Walk reversal preserves `Walk.XHomotopic`. -/
theorem Walk.XHomotopic.reverse {u v : V} {w₁ w₂ : G.Walk u v} (h : w₁.XHomotopic w₂) :
    w₁.reverse.XHomotopic w₂.reverse := by
  rw [Walk.xHomotopic_iff_relHomotopic_fourCycleCell] at h ⊢
  exact h.reverse

/-- Graph homomorphisms preserve `Walk.XHomotopic`. -/
theorem Walk.XHomotopic.map (f : G →g H) {u v : V} {w₁ w₂ : G.Walk u v}
    (h : w₁.XHomotopic w₂) : (w₁.map f).XHomotopic (w₂.map f) := by
  rw [Walk.xHomotopic_iff_relHomotopic_fourCycleCell] at h ⊢
  exact h.map f (fun _ hc ↦ by simpa [fourCycleCell] using hc)

/-- Walk $\times$-homotopy preserves walk length modulo `2`. -/
theorem Walk.XHomotopic.length_mod_two_eq {u v : V} {w₁ w₂ : G.Walk u v}
    (h : w₁.XHomotopic w₂) : w₁.length % 2 = w₂.length % 2 := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | prune hp => rw [hp.length_eq]; omega
  | spider hs => rw [hs.length_eq]

/-- No odd-length closed walk is $\times$-homotopic to the trivial walk. -/
theorem Walk.not_xHomotopic_nil_of_odd_length {v : V} {w : G.Walk v v} (hodd : w.length % 2 = 1) :
    ¬ w.XHomotopic .nil := by
  intro h
  have := h.length_mod_two_eq
  simp [hodd] at this

end WalkHomotopy

/-! ### 4. $\times$-Homotopy Fundamental Group and Complete Graphs -/

section FundamentalGroup

variable {V W U : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {K : SimpleGraph U}

/-- The Chih–Scull $\times$-homotopy fundamental group $\Pi(G, v_0)$ of a simple graph `G` at
basepoint `v₀`, realized as `RelFundamentalGroup G fourCycleCell v₀`. -/
abbrev timesFundamentalGroup (G : SimpleGraph V) (v₀ : V) : Type _ :=
  RelFundamentalGroup G fourCycleCell v₀

/-- Equality of classes in `timesFundamentalGroup G v₀` coincides with `Walk.XHomotopic`. -/
theorem timesFundamentalGroup_mk_eq_mk_iff {v₀ : V} {w₁ w₂ : G.Walk v₀ v₀} :
    (RelHomotopyClass.mk (C := fourCycleCell) w₁ : timesFundamentalGroup G v₀) =
      RelHomotopyClass.mk (C := fourCycleCell) w₂ ↔ w₁.XHomotopic w₂ := by
  rw [RelHomotopyClass.mk_eq_mk_iff, Walk.xHomotopic_iff_relHomotopic_fourCycleCell]

private def liftTimes {v₀ : V} {α : Sort*} (f : G.Walk v₀ v₀ → α)
    (hf : ∀ w₁ w₂, w₁.XHomotopic w₂ → f w₁ = f w₂) (a : timesFundamentalGroup G v₀) : α :=
  Quotient.liftOn a f fun w₁ w₂ h ↦ hf w₁ w₂ (Walk.xHomotopic_iff_relHomotopic_fourCycleCell.mpr h)

private theorem liftTimes_mk {v₀ : V} {α : Sort*} (f : G.Walk v₀ v₀ → α)
    (hf : ∀ w₁ w₂, w₁.XHomotopic w₂ → f w₁ = f w₂) (w : G.Walk v₀ v₀) :
    liftTimes f hf (RelHomotopyClass.mk w) = f w := by
  rw [liftTimes, RelHomotopyClass.mk_def]
  rfl

private theorem exists_mk_times {v₀ : V} (a : timesFundamentalGroup G v₀) :
    ∃ w : G.Walk v₀ v₀, RelHomotopyClass.mk (C := fourCycleCell) w = a :=
  Quotient.inductionOn a fun w ↦ ⟨w, RelHomotopyClass.mk_def w⟩

/-- Functorial group homomorphism on `timesFundamentalGroup` induced by a graph homomorphism. -/
def Hom.mapTimesFundamentalGroup (f : G →g H) (v₀ : V) :
    timesFundamentalGroup G v₀ →* timesFundamentalGroup H (f v₀) where
  toFun := liftTimes (fun w ↦ RelHomotopyClass.mk (w.map f))
    fun _ _ h ↦ timesFundamentalGroup_mk_eq_mk_iff.mpr (h.map f)
  map_one' := by rw [relFundamentalGroup_one, liftTimes_mk, Walk.map_nil, relFundamentalGroup_one]
  map_mul' a b := by
    obtain ⟨w₁, rfl⟩ := exists_mk_times a
    obtain ⟨w₂, rfl⟩ := exists_mk_times b
    rw [relFundamentalGroup_mul_mk, liftTimes_mk, liftTimes_mk, liftTimes_mk,
      relFundamentalGroup_mul_mk, Walk.map_append]

/-- Evaluation of `Hom.mapTimesFundamentalGroup` on a represented walk class. -/
@[simp] theorem Hom.mapTimesFundamentalGroup_mk (f : G →g H) {v₀ : V} (w : G.Walk v₀ v₀) :
    f.mapTimesFundamentalGroup v₀ (RelHomotopyClass.mk w) = RelHomotopyClass.mk (w.map f) := by
  dsimp only [Hom.mapTimesFundamentalGroup, MonoidHom.coe_mk, OneHom.coe_mk]
  exact liftTimes_mk _ _ w

/-- `Hom.mapTimesFundamentalGroup` preserves identity homomorphisms. -/
@[simp] theorem Hom.mapTimesFundamentalGroup_id (G : SimpleGraph V) (v₀ : V) :
    (Hom.id : G →g G).mapTimesFundamentalGroup v₀ = MonoidHom.id _ := by
  ext a
  obtain ⟨w, rfl⟩ := exists_mk_times a
  simp only [Hom.mapTimesFundamentalGroup_mk, Walk.map_id]
  rfl

/-- `Hom.mapTimesFundamentalGroup` preserves composition of homomorphisms. -/
theorem Hom.mapTimesFundamentalGroup_comp (g : H →g K) (f : G →g H) (v₀ : V) :
    (g.comp f).mapTimesFundamentalGroup v₀ =
      (g.mapTimesFundamentalGroup (f v₀)).comp (f.mapTimesFundamentalGroup v₀) := by
  ext a
  obtain ⟨w, rfl⟩ := exists_mk_times a
  change ((g.comp f).mapTimesFundamentalGroup v₀) (RelHomotopyClass.mk w) =
    g.mapTimesFundamentalGroup (f v₀) (f.mapTimesFundamentalGroup v₀ (RelHomotopyClass.mk w))
  simp only [Hom.mapTimesFundamentalGroup_mk, Walk.map_map]
  rfl

/-- Basepoint transport isomorphism for `timesFundamentalGroup` along an equality `h : v₁ = v₂`. -/
def timesFundamentalGroupCast {v₁ v₂ : V} (h : v₁ = v₂) :
    timesFundamentalGroup G v₁ ≃* timesFundamentalGroup G v₂ where
  toFun := liftTimes (fun w ↦ RelHomotopyClass.mk (w.copy h h)) fun _ _ hr ↦ by
    subst h; exact timesFundamentalGroup_mk_eq_mk_iff.mpr hr
  invFun := liftTimes (fun w ↦ RelHomotopyClass.mk (w.copy h.symm h.symm)) fun _ _ hr ↦ by
    subst h; exact timesFundamentalGroup_mk_eq_mk_iff.mpr hr
  left_inv a := by
    subst h
    obtain ⟨w, rfl⟩ := exists_mk_times a
    rw [liftTimes_mk, liftTimes_mk]
    rfl
  right_inv a := by
    subst h
    obtain ⟨w, rfl⟩ := exists_mk_times a
    rw [liftTimes_mk, liftTimes_mk]
    rfl
  map_mul' a b := by
    subst h
    obtain ⟨w₁, rfl⟩ := exists_mk_times a
    obtain ⟨w₂, rfl⟩ := exists_mk_times b
    rw [relFundamentalGroup_mul_mk, liftTimes_mk, liftTimes_mk, liftTimes_mk,
      relFundamentalGroup_mul_mk]
    rfl

/-- Evaluation of `timesFundamentalGroupCast` on a walk class. -/
@[simp] theorem timesFundamentalGroupCast_mk {v₁ v₂ : V} (h : v₁ = v₂) (w : G.Walk v₁ v₁) :
    timesFundamentalGroupCast h (RelHomotopyClass.mk w) = RelHomotopyClass.mk (w.copy h h) := by
  dsimp only [timesFundamentalGroupCast, MulEquiv.coe_mk, Equiv.coe_fn_mk]
  exact liftTimes_mk _ _ w

/-- Graph isomorphisms induce group isomorphisms on `timesFundamentalGroup`. -/
def Iso.timesFundamentalGroupMulEquiv (e : G ≃g H) (v₀ : V) :
    timesFundamentalGroup G v₀ ≃* timesFundamentalGroup H (e v₀) where
  toFun := e.toHom.mapTimesFundamentalGroup v₀
  invFun := timesFundamentalGroupCast (G := G) (e.symm_apply_apply v₀) ∘
    e.symm.toHom.mapTimesFundamentalGroup (e v₀)
  left_inv a := by
    obtain ⟨w, rfl⟩ := exists_mk_times a
    simp only [Function.comp_apply, Hom.mapTimesFundamentalGroup_mk, timesFundamentalGroupCast_mk]
    congr 1
    refine walk_ext_of_getVert (by simp only [Walk.length_copy, Walk.length_map]) (fun k _ ↦ ?_)
    simp only [Walk.getVert_copy, Walk.getVert_map]
    exact e.symm_apply_apply _
  right_inv a := by
    obtain ⟨w, rfl⟩ := exists_mk_times a
    simp only [Function.comp_apply, Hom.mapTimesFundamentalGroup_mk, timesFundamentalGroupCast_mk]
    congr 1
    refine walk_ext_of_getVert (by simp only [Walk.length_copy, Walk.length_map]) (fun k _ ↦ ?_)
    simp only [Walk.getVert_copy, Walk.getVert_map]
    exact e.apply_symm_apply _
  map_mul' a b := (e.toHom.mapTimesFundamentalGroup v₀).map_mul a b

/-- Evaluation of `Iso.timesFundamentalGroupMulEquiv` on a represented walk class. -/
@[simp] theorem Iso.timesFundamentalGroupMulEquiv_mk (e : G ≃g H) {v₀ : V} (w : G.Walk v₀ v₀) :
    e.timesFundamentalGroupMulEquiv v₀ (RelHomotopyClass.mk w) =
      RelHomotopyClass.mk (w.map e.toHom) :=
  Hom.mapTimesFundamentalGroup_mk e.toHom w

/-- The walk-length parity homomorphism
$\Pi(G, v_0) \to \mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z})$. -/
def timesFundamentalGroup.lengthParityHom (G : SimpleGraph V) (v₀ : V) :
    timesFundamentalGroup G v₀ →* Multiplicative (ZMod 2) where
  toFun := liftTimes (fun w ↦ Multiplicative.ofAdd (w.length : ZMod 2)) fun w₁ w₂ h ↦ by
    have hcast : (w₁.length : ZMod 2) = (w₂.length : ZMod 2) :=
      (ZMod.natCast_eq_natCast_iff' _ _ 2).mpr h.length_mod_two_eq
    exact congrArg Multiplicative.ofAdd hcast
  map_one' := by rw [relFundamentalGroup_one, liftTimes_mk]; rfl
  map_mul' a b := by
    obtain ⟨w₁, rfl⟩ := exists_mk_times a
    obtain ⟨w₂, rfl⟩ := exists_mk_times b
    rw [relFundamentalGroup_mul_mk, liftTimes_mk, liftTimes_mk, liftTimes_mk,
      Walk.length_append, Nat.cast_add, ofAdd_add]

/-- Evaluation of `timesFundamentalGroup.lengthParityHom` on a walk class. -/
@[simp] theorem timesFundamentalGroup.lengthParityHom_mk {v₀ : V} (w : G.Walk v₀ v₀) :
    timesFundamentalGroup.lengthParityHom G v₀ (RelHomotopyClass.mk w) =
      Multiplicative.ofAdd (w.length : ZMod 2) := by
  dsimp only [timesFundamentalGroup.lengthParityHom, MonoidHom.coe_mk, OneHom.coe_mk]
  exact liftTimes_mk _ _ w

/-- Basepoint-change isomorphism along a walk `p : G.Walk u v`. -/
def Walk.timesFundamentalGroupConj {u v : V} (p : G.Walk u v) :
    timesFundamentalGroup G u ≃* timesFundamentalGroup G v where
  toFun a := (RelHomotopyClass.mk p).inv.comp (a.comp (RelHomotopyClass.mk p))
  invFun b := (RelHomotopyClass.mk p).comp (b.comp (RelHomotopyClass.mk p).inv)
  left_inv a := by
    dsimp only
    rw [← RelHomotopyClass.comp_assoc, ← RelHomotopyClass.comp_assoc, RelHomotopyClass.comp_inv,
      RelHomotopyClass.id_comp, RelHomotopyClass.comp_assoc, RelHomotopyClass.comp_inv,
      RelHomotopyClass.comp_id]
  right_inv b := by
    dsimp only
    rw [← RelHomotopyClass.comp_assoc, ← RelHomotopyClass.comp_assoc, RelHomotopyClass.inv_comp,
      RelHomotopyClass.id_comp, RelHomotopyClass.comp_assoc, RelHomotopyClass.inv_comp,
      RelHomotopyClass.comp_id]
  map_mul' a b := by
    change (RelHomotopyClass.mk p).inv.comp ((a.comp b).comp (RelHomotopyClass.mk p)) =
      ((RelHomotopyClass.mk p).inv.comp (a.comp (RelHomotopyClass.mk p))).comp
        ((RelHomotopyClass.mk p).inv.comp (b.comp (RelHomotopyClass.mk p)))
    simp only [RelHomotopyClass.comp_assoc]
    congr 2
    rw [← RelHomotopyClass.comp_assoc (RelHomotopyClass.mk p), RelHomotopyClass.comp_inv,
      RelHomotopyClass.id_comp]

end FundamentalGroup

/-! ### 5. Fundamental Groups of Complete Graphs -/

section CompleteGraph

/-- For `n ≤ 2`, the $\times$-homotopy fundamental group of the complete graph $K_n$ is trivial. -/
theorem subsingleton_timesFundamentalGroup_top_of_le_two {n : ℕ} (hn : n ≤ 2) (v₀ : Fin n) :
    Subsingleton (timesFundamentalGroup (⊤ : SimpleGraph (Fin n)) v₀) := by
  refine ⟨fun a b ↦ ?_⟩
  suffices hnil : ∀ w : (⊤ : SimpleGraph (Fin n)).Walk v₀ v₀, w.XHomotopic .nil by
    obtain ⟨w₁, rfl⟩ := exists_mk_times a
    obtain ⟨w₂, rfl⟩ := exists_mk_times b
    exact timesFundamentalGroup_mk_eq_mk_iff.mpr ((hnil w₁).trans (hnil w₂).symm)
  intro w
  suffices ∀ (m : ℕ) (w : (⊤ : SimpleGraph (Fin n)).Walk v₀ v₀),
      w.length = m → w.XHomotopic .nil from this w.length w rfl
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro w hlen
    cases w with
    | nil => exact .refl .nil
    | @cons _ a _ h0a w₁ =>
      cases w₁ with
      | nil => exact (h0a rfl).elim
      | @cons _ b _ hab w₂ =>
        have hb : b = v₀ := by
          have ha_ne : v₀.val ≠ a.val := fun h ↦ h0a (Fin.ext h)
          have hb_ne : a.val ≠ b.val := fun h ↦ hab (Fin.ext h)
          exact Fin.ext (by omega)
        subst b
        exact (Walk.XHomotopic.prune ⟨v₀, a, .nil, h0a, w₂, rfl, rfl⟩).trans
          (ih w₂.length (by simp [Walk.length_cons] at hlen; omega) w₂ rfl)

private def k3StepWeight (a b : Fin 3) : ℤ :=
  if b = a + 1 then 1 else if a = b + 1 then -1 else 0

private theorem k3StepWeight_symm (a b : Fin 3) : k3StepWeight b a = -k3StepWeight a b := by
  fin_cases a <;> fin_cases b <;> decide

private theorem k3StepWeight_add_mod_three (a b : Fin 3) (h : (⊤ : SimpleGraph (Fin 3)).Adj a b) :
    (k3StepWeight a b : ZMod 3) = (b.val : ZMod 3) - (a.val : ZMod 3) := by
  fin_cases a <;> fin_cases b <;> first | exact (h rfl).elim | decide

private def k3WalkWeight : ∀ {u v : Fin 3}, (⊤ : SimpleGraph (Fin 3)).Walk u v → ℤ
  | _, _, .nil => 0
  | u, _, .cons (v := x) _ p => k3StepWeight u x + k3WalkWeight p

private theorem k3WalkWeight_append {u v w : Fin 3}
    (p : (⊤ : SimpleGraph (Fin 3)).Walk u v) (q : (⊤ : SimpleGraph (Fin 3)).Walk v w) :
    k3WalkWeight (p.append q) = k3WalkWeight p + k3WalkWeight q := by
  induction p with
  | nil => simp [k3WalkWeight]
  | cons _ p ih => simp [k3WalkWeight, ih, add_assoc]

private theorem k3WalkWeight_xHomotopic {u v : Fin 3}
    {w₁ w₂ : (⊤ : SimpleGraph (Fin 3)).Walk u v} (h : w₁.XHomotopic w₂) :
    k3WalkWeight w₁ = k3WalkWeight w₂ := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | prune hp =>
    obtain ⟨x, y, p, _, q, rfl, rfl⟩ := hp
    simp only [k3WalkWeight_append, k3WalkWeight]
    rw [k3StepWeight_symm y x]
    omega
  | spider hs =>
    obtain ⟨a, b, b', c, p, hab, hbc, hab', hb'c, q, hne, rfl, rfl⟩ := hs
    simp only [k3WalkWeight_append, k3WalkWeight]
    have hstep : k3StepWeight a b + k3StepWeight b c = k3StepWeight a b' + k3StepWeight b' c := by
      by_cases hac : a = c
      · subst hac; rw [k3StepWeight_symm b a, k3StepWeight_symm b' a]; omega
      · exfalso
        have h1 : a.val ≠ b.val := fun h ↦ hab (Fin.ext h)
        have h2 : b.val ≠ c.val := fun h ↦ hbc (Fin.ext h)
        have h3 : a.val ≠ b'.val := fun h ↦ hab' (Fin.ext h)
        have h4 : b'.val ≠ c.val := fun h ↦ hb'c (Fin.ext h)
        have h5 : a.val ≠ c.val := fun h ↦ hac (Fin.ext h)
        exact hne (Fin.ext (by omega))
    omega

private theorem k3WalkWeight_mod_three_closed {u v : Fin 3}
    (w : (⊤ : SimpleGraph (Fin 3)).Walk u v) :
    (k3WalkWeight w : ZMod 3) = (v.val : ZMod 3) - (u.val : ZMod 3) := by
  induction w with
  | nil => simp [k3WalkWeight]
  | @cons u x v h p ih =>
    simp only [k3WalkWeight, Int.cast_add, ih]
    rw [k3StepWeight_add_mod_three u x h]
    ring

private theorem three_dvd_k3WalkWeight_closed {v : Fin 3}
    (w : (⊤ : SimpleGraph (Fin 3)).Walk v v) : (3 : ℤ) ∣ k3WalkWeight w := by
  have hz : (k3WalkWeight w : ZMod 3) = 0 := by
    rw [k3WalkWeight_mod_three_closed w, sub_self]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd (k3WalkWeight w) 3).mp hz

/-- The canonical $3$-cycle generator `(0, 1, 2, 0)` of $\Pi(K_3, 0)$. -/
def completeGraphThreeLoop : (⊤ : SimpleGraph (Fin 3)).Walk 0 0 :=
  Walk.cons (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 0 1)
    (Walk.cons (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 1 2)
      (Walk.cons (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 2 0) .nil))

private theorem mem_closure_threeWalks_top {n : ℕ} (v₀ : Fin n)
    (w : (⊤ : SimpleGraph (Fin n)).Walk v₀ v₀) :
    (RelHomotopyClass.mk (C := fourCycleCell) w :
        timesFundamentalGroup (⊤ : SimpleGraph (Fin n)) v₀) ∈
      Subgroup.closure
        {g : timesFundamentalGroup (⊤ : SimpleGraph (Fin n)) v₀ |
          ∃ c : (⊤ : SimpleGraph (Fin n)).Walk v₀ v₀,
            c.length = 3 ∧ g = RelHomotopyClass.mk c} := by
  let S : Subgroup (timesFundamentalGroup (⊤ : SimpleGraph (Fin n)) v₀) :=
    Subgroup.closure {g | ∃ c : (⊤ : SimpleGraph (Fin n)).Walk v₀ v₀,
      c.length = 3 ∧ g = RelHomotopyClass.mk c}
  suffices ∀ (m : ℕ) (w : (⊤ : SimpleGraph (Fin n)).Walk v₀ v₀),
      w.length = m → (RelHomotopyClass.mk (C := fourCycleCell) w :
        timesFundamentalGroup (⊤ : SimpleGraph (Fin n)) v₀) ∈ S from this w.length w rfl
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro w hlen
    cases w with
    | nil => rw [← relFundamentalGroup_one]; exact S.one_mem
    | @cons _ a _ h0a w₁ =>
      cases w₁ with
      | nil => exact (h0a rfl).elim
      | @cons _ b _ hab w₂ =>
        by_cases hb : b = v₀
        · subst b
          have heq : (RelHomotopyClass.mk (C := fourCycleCell)
              (Walk.cons h0a (.cons hab w₂)) :
                timesFundamentalGroup (⊤ : SimpleGraph (Fin n)) v₀) =
              RelHomotopyClass.mk w₂ :=
            timesFundamentalGroup_mk_eq_mk_iff.mpr (.prune ⟨v₀, a, .nil, h0a, w₂, rfl, rfl⟩)
          rw [heq]
          exact ih w₂.length (by simp [Walk.length_cons] at hlen; omega) w₂ rfl
        · have hb0 : (⊤ : SimpleGraph (Fin n)).Adj b v₀ := hb
          let tri : (⊤ : SimpleGraph (Fin n)).Walk v₀ v₀ :=
            Walk.cons h0a (.cons hab (.cons hb0 .nil))
          let rest : (⊤ : SimpleGraph (Fin n)).Walk v₀ v₀ := Walk.cons hb0.symm w₂
          have heq : (RelHomotopyClass.mk (C := fourCycleCell)
              (Walk.cons h0a (.cons hab w₂)) :
                timesFundamentalGroup (⊤ : SimpleGraph (Fin n)) v₀) =
              RelHomotopyClass.mk tri * RelHomotopyClass.mk rest := by
            rw [relFundamentalGroup_mul_mk, timesFundamentalGroup_mk_eq_mk_iff]
            have hpr : (tri.append rest).PruneStep (Walk.cons h0a (.cons hab w₂)) :=
              ⟨b, v₀, Walk.cons h0a (.cons hab .nil), hb0, w₂,
                by simp [tri, rest], by simp⟩
            exact (Walk.XHomotopic.prune hpr).symm
          rw [heq]
          exact S.mul_mem (Subgroup.subset_closure ⟨tri, rfl, rfl⟩)
            (ih rest.length (by simp [rest, Walk.length_cons] at hlen ⊢; omega) rest rfl)

/-- The $\times$-homotopy fundamental group of $K_3$ is isomorphic to $\mathbb{Z}$. -/
def timesFundamentalGroupTopThreeMulEquiv :
    timesFundamentalGroup (⊤ : SimpleGraph (Fin 3)) 0 ≃* Multiplicative ℤ := by
  let g₀ : timesFundamentalGroup (⊤ : SimpleGraph (Fin 3)) 0 :=
    RelHomotopyClass.mk completeGraphThreeLoop
  let toZ : timesFundamentalGroup (⊤ : SimpleGraph (Fin 3)) 0 →* Multiplicative ℤ :=
    { toFun := liftTimes (fun w ↦ Multiplicative.ofAdd (k3WalkWeight w / 3))
        fun _ _ h ↦ by rw [k3WalkWeight_xHomotopic h]
      map_one' := by rw [relFundamentalGroup_one, liftTimes_mk]; rfl
      map_mul' := fun a b ↦ by
        obtain ⟨w₁, rfl⟩ := exists_mk_times a
        obtain ⟨w₂, rfl⟩ := exists_mk_times b
        rw [relFundamentalGroup_mul_mk, liftTimes_mk, liftTimes_mk, liftTimes_mk,
          k3WalkWeight_append, ← ofAdd_add]
        congr 1
        exact Int.add_ediv_of_dvd_left (three_dvd_k3WalkWeight_closed w₁) }
  have hto_g0 : toZ g₀ = Multiplicative.ofAdd (1 : ℤ) := by
    dsimp only [toZ, g₀, MonoidHom.coe_mk, OneHom.coe_mk]
    rw [liftTimes_mk]
    decide
  refine
    { toFun := toZ
      invFun := fun n ↦ g₀ ^ Multiplicative.toAdd n
      left_inv := fun a ↦ by
        obtain ⟨w, rfl⟩ := exists_mk_times a
        have hmem := mem_closure_threeWalks_top (0 : Fin 3) w
        have hsub : Subgroup.closure
            {g : timesFundamentalGroup (⊤ : SimpleGraph (Fin 3)) 0 |
              ∃ c : (⊤ : SimpleGraph (Fin 3)).Walk 0 0,
                c.length = 3 ∧ g = RelHomotopyClass.mk c} ≤
            Subgroup.zpowers g₀ := by
          rw [Subgroup.closure_le]
          rintro g ⟨c, hclen, rfl⟩
          cases c with
          | nil => simp at hclen
          | @cons _ a _ h0a c₁ =>
            cases c₁ with
            | nil => simp at hclen
            | @cons _ b _ hab c₂ =>
              cases c₂ with
              | nil => simp at hclen
              | @cons _ d _ hbd c₃ =>
                cases c₃ with
                | cons _ _ => simp at hclen
                | nil =>
                  have ha0 : a ≠ 0 := h0a.symm
                  have hb0 : b ≠ 0 := hbd
                  have hab' : a ≠ b := hab
                  fin_cases a <;> fin_cases b
                  · exact (ha0 rfl).elim
                  · exact (ha0 rfl).elim
                  · exact (ha0 rfl).elim
                  · exact (hb0 rfl).elim
                  · exact (hab' rfl).elim
                  · exact ⟨1, by simp [g₀, completeGraphThreeLoop]⟩
                  · exact (hb0 rfl).elim
                  · refine ⟨-1, ?_⟩
                    dsimp only
                    rw [zpow_neg_one]
                    simp only [g₀, relFundamentalGroup_inv_mk]
                    rfl
                  · exact (hab' rfl).elim
        obtain ⟨k, hk⟩ := hsub hmem
        dsimp only at hk ⊢
        rw [← hk, map_zpow, hto_g0, ← ofAdd_zsmul, zsmul_eq_mul, mul_one, Int.cast_id, toAdd_ofAdd]
      right_inv := fun x ↦ by
        change toZ (g₀ ^ Multiplicative.toAdd x) = x
        rw [map_zpow, hto_g0, ← ofAdd_zsmul, zsmul_eq_mul, mul_one, Int.cast_id, ofAdd_toAdd]
      map_mul' := toZ.map_mul }

/-- In $K_n$ for $n \ge 4$, any two closed walks of length $3$ at `v₀` are $\times$-homotopic. -/
theorem top_threeWalk_xHomotopic_of_ge_four {n : ℕ} (hn : 4 ≤ n) (v₀ : Fin n)
    {a b a' b' : Fin n} (h0a : (⊤ : SimpleGraph (Fin n)).Adj v₀ a)
    (hab : (⊤ : SimpleGraph (Fin n)).Adj a b) (hb0 : (⊤ : SimpleGraph (Fin n)).Adj b v₀)
    (h0a' : (⊤ : SimpleGraph (Fin n)).Adj v₀ a') (hab' : (⊤ : SimpleGraph (Fin n)).Adj a' b')
    (hb0' : (⊤ : SimpleGraph (Fin n)).Adj b' v₀) :
    (Walk.cons h0a (.cons hab (.cons hb0 .nil))).XHomotopic
      (Walk.cons h0a' (.cons hab' (.cons hb0' .nil))) := by
  have hspider1 : ∀ {x y z : Fin n} (h0x : (⊤ : SimpleGraph (Fin n)).Adj v₀ x)
      (hxy : (⊤ : SimpleGraph (Fin n)).Adj x y) (hy0 : (⊤ : SimpleGraph (Fin n)).Adj y v₀)
      (h0z : (⊤ : SimpleGraph (Fin n)).Adj v₀ z) (hzy : (⊤ : SimpleGraph (Fin n)).Adj z y),
      (Walk.cons h0x (.cons hxy (.cons hy0 .nil))).XHomotopic
        (Walk.cons h0z (.cons hzy (.cons hy0 .nil))) := by
    intro x y z h0x hxy hy0 h0z hzy
    by_cases hxz : x = z
    · subst hxz; exact .refl _
    · exact .spider ⟨v₀, x, z, y, .nil, h0x, hxy, h0z, hzy, .cons hy0 .nil, hxz, rfl, rfl⟩
  have hspider2 : ∀ {x y z : Fin n} (h0x : (⊤ : SimpleGraph (Fin n)).Adj v₀ x)
      (hxy : (⊤ : SimpleGraph (Fin n)).Adj x y) (hy0 : (⊤ : SimpleGraph (Fin n)).Adj y v₀)
      (hxz : (⊤ : SimpleGraph (Fin n)).Adj x z) (hz0 : (⊤ : SimpleGraph (Fin n)).Adj z v₀),
      (Walk.cons h0x (.cons hxy (.cons hy0 .nil))).XHomotopic
        (Walk.cons h0x (.cons hxz (.cons hz0 .nil))) := by
    intro x y z h0x hxy hy0 hxz hz0
    by_cases hyz : y = z
    · subst hyz; exact .refl _
    · exact .spider ⟨x, y, z, v₀, Walk.cons h0x .nil, hxy, hy0, hxz, hz0, .nil, hyz, rfl, rfl⟩
  by_cases ha'b : a' = b
  · by_cases hab'eq : a = b'
    · have hex : ∃ d : Fin n, d ≠ v₀ ∧ d ≠ a ∧ d ≠ b := by
        have hcard : ({v₀, a, b} : Finset (Fin n)).card < Fintype.card (Fin n) := by
          have hle : ({v₀, a, b} : Finset (Fin n)).card ≤ 3 := by
            calc ({v₀, a, b} : Finset (Fin n)).card
                ≤ ({a, b} : Finset (Fin n)).card + 1 := Finset.card_insert_le _ _
              _ ≤ ({b} : Finset (Fin n)).card + 1 + 1 := by
                  gcongr; exact Finset.card_insert_le _ _
              _ = 3 := by simp
          rw [Fintype.card_fin]; omega
        obtain ⟨d, _, hd⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hd
        exact ⟨d, hd.1, hd.2.1, hd.2.2⟩
      obtain ⟨d, hd0, hda, hdb⟩ := hex
      subst ha'b; subst hab'eq
      have h0d : (⊤ : SimpleGraph (Fin n)).Adj v₀ d := hd0.symm
      exact ((hspider1 h0a hab hb0 h0d hdb).trans
        (hspider2 h0d hdb hb0 hda h0a.symm)).trans
        (hspider1 h0d hda h0a.symm h0a' hab')
    · exact (hspider2 h0a hab hb0 hab'eq hb0').trans (hspider1 h0a hab'eq hb0' h0a' hab')
  · exact (hspider1 h0a hab hb0 h0a' ha'b).trans (hspider2 h0a' ha'b hb0 hab' hb0')

/-- The canonical $3$-cycle generator `(0, 1, 2, 0)` of $\Pi(K_n, 0)$ for $n \ge 3$. -/
def completeGraphLoop {n : ℕ} (hn : 3 ≤ n) :
    (⊤ : SimpleGraph (Fin n)).Walk ⟨0, by omega⟩ ⟨0, by omega⟩ :=
  Walk.cons (by simp [Fin.ext_iff] : (⊤ : SimpleGraph (Fin n)).Adj ⟨0, by omega⟩ ⟨1, by omega⟩)
    (Walk.cons (by simp [Fin.ext_iff] : (⊤ : SimpleGraph (Fin n)).Adj ⟨1, by omega⟩ ⟨2, by omega⟩)
      (Walk.cons (by simp [Fin.ext_iff] : (⊤ : SimpleGraph (Fin n)).Adj ⟨2, by omega⟩ ⟨0, by omega⟩)
        .nil))

/-- For $n \ge 4$, the $\times$-homotopy fundamental group of $K_n$ is isomorphic to
$\mathbb{Z}/2\mathbb{Z}$. -/
def timesFundamentalGroupTopGeFourMulEquiv {n : ℕ} (hn : 4 ≤ n) :
    timesFundamentalGroup (⊤ : SimpleGraph (Fin n)) ⟨0, by omega⟩ ≃* Multiplicative (ZMod 2) := by
  let v₀ : Fin n := ⟨0, by omega⟩
  have hn3 : 3 ≤ n := by omega
  let g₀ : timesFundamentalGroup (⊤ : SimpleGraph (Fin n)) v₀ :=
    RelHomotopyClass.mk (completeGraphLoop hn3)
  have hg₀_sq : g₀ * g₀ = 1 := by
    have hinv : g₀⁻¹ = g₀ := by
      dsimp only [g₀]
      rw [relFundamentalGroup_inv_mk, timesFundamentalGroup_mk_eq_mk_iff]
      exact top_threeWalk_xHomotopic_of_ge_four hn v₀ _ _ _ _ _ _
    calc g₀ * g₀ = g₀ * g₀⁻¹ := by rw [hinv]
      _ = 1 := mul_inv_cancel g₀
  let toZ2 : timesFundamentalGroup (⊤ : SimpleGraph (Fin n)) v₀ →* Multiplicative (ZMod 2) :=
    timesFundamentalGroup.lengthParityHom (⊤ : SimpleGraph (Fin n)) v₀
  have hto_g0 : toZ2 g₀ = Multiplicative.ofAdd (1 : ZMod 2) := by
    change timesFundamentalGroup.lengthParityHom _ _
      (RelHomotopyClass.mk (completeGraphLoop hn3)) = _
    rw [timesFundamentalGroup.lengthParityHom_mk]
    have hlen : (completeGraphLoop hn3).length = 3 := rfl
    rw [hlen]; decide
  refine
    { toFun := toZ2
      invFun := fun x ↦ g₀ ^ (Multiplicative.toAdd x).val
      left_inv := fun a ↦ by
        obtain ⟨w, rfl⟩ := exists_mk_times a
        have hmem := mem_closure_threeWalks_top v₀ w
        have hsub : Subgroup.closure
            {g : timesFundamentalGroup (⊤ : SimpleGraph (Fin n)) v₀ |
              ∃ c : (⊤ : SimpleGraph (Fin n)).Walk v₀ v₀,
                c.length = 3 ∧ g = RelHomotopyClass.mk c} ≤
            Subgroup.zpowers g₀ := by
          rw [Subgroup.closure_le]
          rintro g ⟨c, hclen, rfl⟩
          cases c with
          | nil => simp at hclen
          | @cons _ a _ h0a c₁ =>
            cases c₁ with
            | nil => simp at hclen
            | @cons _ b _ hab c₂ =>
              cases c₂ with
              | nil => simp at hclen
              | @cons _ d _ hbd c₃ =>
                cases c₃ with
                | cons _ _ => simp at hclen
                | nil =>
                  refine ⟨1, ?_⟩
                  dsimp only
                  rw [zpow_one]
                  exact (timesFundamentalGroup_mk_eq_mk_iff.mpr
                    (top_threeWalk_xHomotopic_of_ge_four hn v₀ h0a hab hbd _ _ _)).symm
        obtain ⟨k, hk⟩ := hsub hmem
        dsimp only at hk ⊢
        rw [← hk]
        have hg₀_sq' : g₀ ^ 2 = 1 := by rw [sq, hg₀_sq]
        have hord : orderOf g₀ = 2 := by
          refine orderOf_eq_prime hg₀_sq' ?_
          intro h1
          have h2 : toZ2 g₀ = toZ2 1 := congrArg toZ2 h1
          rw [hto_g0, toZ2.map_one] at h2
          exact (by decide : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1) h2
        have hg0_zpow : g₀ ^ k = g₀ ^ ((k : ZMod 2).val) := by
          have hk0 : 0 ≤ k % 2 := Int.emod_nonneg k (by norm_num)
          have hlt : (k % 2).toNat < 2 := by
            have := Int.emod_lt_of_pos k (by norm_num : (0 : ℤ) < 2); omega
          have h1 : (k : ZMod 2) = (((k % 2).toNat : ℕ) : ZMod 2) := by
            rw [← Int.cast_natCast (R := ZMod 2), Int.toNat_of_nonneg hk0]
            exact (ZMod.intCast_mod k 2).symm
          have hmod : k % (orderOf g₀ : ℤ) = ((k : ZMod 2).val : ℤ) := by
            rw [hord, h1, ZMod.val_natCast_of_lt hlt]; omega
          rw [← zpow_mod_orderOf, hmod, zpow_natCast]
        rw [hg0_zpow]
        change g₀ ^ (Multiplicative.toAdd (toZ2 (g₀ ^ (k : ZMod 2).val))).val =
          g₀ ^ (k : ZMod 2).val
        rw [map_pow, hto_g0, ← ofAdd_nsmul, nsmul_eq_mul, mul_one, toAdd_ofAdd,
          ZMod.val_natCast_of_lt (ZMod.val_lt _)]
      right_inv := fun x ↦ by
        generalize ha : Multiplicative.toAdd x = a
        have hx : x = Multiplicative.ofAdd a := by rw [← ha, ofAdd_toAdd]
        rw [hx]
        change toZ2 (g₀ ^ a.val) = Multiplicative.ofAdd a
        rw [map_pow, hto_g0, ← ofAdd_nsmul, nsmul_eq_mul, mul_one]
        fin_cases a <;> decide
      map_mul' := toZ2.map_mul }

end CompleteGraph

end SimpleGraph
