module

public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Sum

import Mathlib.Order.Lattice.Nat

/-!
# Graph Bootstrap Percolation: Core Process and Extremal Running Time

This module formalizes the $H$-bootstrap percolation process (weak saturation dynamics) on
`SimpleGraph V`:

1. **Single-step and iterated operators**: `SimpleGraph.bootstrapStep`,
   `SimpleGraph.bootstrapIter`, monotonicity in both the step count and the starting graph,
   `SimpleGraph.IsBootstrapStable` with the finite `SimpleGraph.copyCount` characterization, and
   functorial `Copy`/`Iso` transport and right-congruence in `H`.
2. **Running time, closure, and extremal function**: `SimpleGraph.bootstrapTime` bounded by
   `(Nat.card V).choose 2` on finite vertex types, `SimpleGraph.bootstrapClosure` as the least
   `H`-bootstrap stable supergraph, `SimpleGraph.maxBootstrapTime` (`M_H(n)`), and isolated-vertex
   invariance / monotonicity under `2 ≤ H.minDegree`.

## Main declarations

- `SimpleGraph.bootstrapStep`, `SimpleGraph.bootstrapStep_def`, `SimpleGraph.bootstrapStep_adj`,
  `SimpleGraph.le_bootstrapStep`, `SimpleGraph.bootstrapStep_mono`,
  `SimpleGraph.bootstrapStep_adj_iff_copyCount_lt`
- `SimpleGraph.bootstrapIter`, `SimpleGraph.bootstrapIter_add`, `SimpleGraph.le_bootstrapIter`,
  `SimpleGraph.bootstrapIter_mono_nat`, `SimpleGraph.bootstrapIter_mono_left`
- `SimpleGraph.IsBootstrapStable`, `SimpleGraph.isBootstrapStable_def`,
  `SimpleGraph.isBootstrapStable_iff`, `SimpleGraph.isBootstrapStable_iff_forall_copyCount_eq`
- `SimpleGraph.Copy.bootstrapStep`, `SimpleGraph.Copy.bootstrapIter`,
  `SimpleGraph.Iso.bootstrapStep`, `SimpleGraph.Iso.bootstrapIter`,
  `SimpleGraph.bootstrapStep_congr_right`, `SimpleGraph.bootstrapIter_congr_right`
- `SimpleGraph.bootstrapTime`, `SimpleGraph.bootstrapTime_le_iff`,
  `SimpleGraph.le_bootstrapTime_iff`, `SimpleGraph.bootstrapTime_eq_zero_iff`,
  `SimpleGraph.bootstrapTime_le_choose_two`, `SimpleGraph.Iso.bootstrapTime_eq`,
  `SimpleGraph.bootstrapTime_congr_right`
- `SimpleGraph.bootstrapClosure`, `SimpleGraph.le_bootstrapClosure`,
  `SimpleGraph.isBootstrapStable_bootstrapClosure`,
  `SimpleGraph.bootstrapClosure_le_of_isBootstrapStable`, `SimpleGraph.bootstrapClosure_mono`,
  `SimpleGraph.Iso.bootstrapClosure`
- `SimpleGraph.maxBootstrapTime`, `SimpleGraph.bootstrapTime_le_maxBootstrapTime`,
  `SimpleGraph.exists_bootstrapTime_eq_maxBootstrapTime`, `SimpleGraph.maxBootstrapTime_le_iff`,
  `SimpleGraph.le_maxBootstrapTime_iff`, `SimpleGraph.bootstrapTime_sum_bot`,
  `SimpleGraph.maxBootstrapTime_mono_of_two_le_minDegree`

## References

* David Fabian, Patrick Morris, Tibor Szabó, *Slow graph bootstrap percolation II: Accelerating
  properties*, arXiv:2311.18786 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Single-Step and Iterated Bootstrap Operators -/

section BootstrapStep

variable {V W : Type*}

/-- One step of `H`-bootstrap percolation on `G`: distinct vertices `u, v` become adjacent if
`G.Adj u v` or if adding `{u, v}` completes an injective homomorphic copy of `H`. -/
def bootstrapStep (G : SimpleGraph V) (H : SimpleGraph W) : SimpleGraph V where
  Adj u v := G.Adj u v ∨
    ∃ (a b : W) (_ : H.Adj a b) (φ : W ↪ V),
      φ a = u ∧ φ b = v ∧ ∀ ⦃x y : W⦄, H.Adj x y → s(x, y) ≠ s(a, b) → G.Adj (φ x) (φ y)
  symm := ⟨by
    rintro u v (h | ⟨a, b, hab, φ, rfl, rfl, hφ⟩)
    exacts [.inl h.symm, .inr ⟨b, a, hab.symm, φ, rfl, rfl,
      fun x y hxy hne ↦ hφ hxy (by simpa [Sym2.eq_swap] using hne)⟩]⟩
  loopless := ⟨by
    rintro v (h | ⟨a, b, hab, φ, ha, hb, _⟩)
    exacts [G.loopless.irrefl v h, hab.ne (φ.injective (ha.trans hb.symm))]⟩

/-- Definitional expansion of `SimpleGraph.bootstrapStep`. -/
lemma bootstrapStep_def (G : SimpleGraph V) (H : SimpleGraph W) :
    G.bootstrapStep H =
      { Adj := fun u v ↦ G.Adj u v ∨
          ∃ (a b : W) (_ : H.Adj a b) (φ : W ↪ V),
            φ a = u ∧ φ b = v ∧ ∀ ⦃x y : W⦄, H.Adj x y → s(x, y) ≠ s(a, b) → G.Adj (φ x) (φ y)
        symm := (G.bootstrapStep H).symm, loopless := (G.bootstrapStep H).loopless } := rfl

/-- Adjacency characterization of `SimpleGraph.bootstrapStep`. -/
@[simp, grind =] theorem bootstrapStep_adj {G : SimpleGraph V} {H : SimpleGraph W} {u v : V} :
    (G.bootstrapStep H).Adj u v ↔
      G.Adj u v ∨ ∃ (a b : W) (_ : H.Adj a b) (φ : W ↪ V), φ a = u ∧ φ b = v ∧
        ∀ ⦃x y : W⦄, H.Adj x y → s(x, y) ≠ s(a, b) → G.Adj (φ x) (φ y) := Iff.rfl

/-- Every graph is a subgraph of its single-step `H`-bootstrap completion. -/
theorem le_bootstrapStep (G : SimpleGraph V) (H : SimpleGraph W) : G ≤ G.bootstrapStep H :=
  fun _ _ h ↦ .inl h

/-- Monotonicity of `SimpleGraph.bootstrapStep` in the host graph. -/
@[gcongr] theorem bootstrapStep_mono {G₁ G₂ : SimpleGraph V} {H : SimpleGraph W} (h : G₁ ≤ G₂) :
    G₁.bootstrapStep H ≤ G₂.bootstrapStep H := by
  rintro u v (huv | ⟨a, b, hab, φ, rfl, rfl, hφ⟩)
  exacts [.inl (h huv), .inr ⟨a, b, hab, φ, rfl, rfl, fun x y hxy hne ↦ h (hφ hxy hne)⟩]

/-- The complete graph `⊤` is fixed by `SimpleGraph.bootstrapStep`. -/
@[simp] theorem bootstrapStep_top (H : SimpleGraph W) : (⊤ : SimpleGraph V).bootstrapStep H = ⊤ :=
  le_antisymm le_top (le_bootstrapStep ⊤ H)

/-- An edgeless target graph `⊥` adds no edges in `SimpleGraph.bootstrapStep`. -/
@[simp] theorem bootstrapStep_bot_right (G : SimpleGraph V) :
    G.bootstrapStep (⊥ : SimpleGraph W) = G := by ext u v; simp

private def pushSubgraph {G G' : SimpleGraph V} (hle : G ≤ G') (K : G.Subgraph) : G'.Subgraph :=
  ⟨K.verts, K.Adj, fun h ↦ hle (K.adj_sub h), K.edge_vert, K.symm⟩

private lemma pushSubgraph_injective {G G' : SimpleGraph V} (hle : G ≤ G') :
    Function.Injective (pushSubgraph hle) := by
  rintro ⟨_, _, _, _, _⟩ ⟨_, _, _, _, _⟩ h; cases h; rfl

private lemma copyCount_eq_ncard [Fintype V] (G : SimpleGraph V) (H : SimpleGraph W) :
    G.copyCount H = ({K : G.Subgraph | Nonempty (H ≃g K.coe)} : Set G.Subgraph).ncard := by
  classical rw [copyCount, ← Nat.card_eq_fintype_card]; rfl

/-- A missing pair `{u, v}` is added by `G.bootstrapStep H` on a finite vertex type iff
inserting `{u, v}` strictly increases `G.copyCount H`. -/
theorem bootstrapStep_adj_iff_copyCount_lt [Fintype V] {G : SimpleGraph V} {H : SimpleGraph W}
    {u v : V} (huv : ¬ G.Adj u v) :
    (G.bootstrapStep H).Adj u v ↔
      G.copyCount H < (G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}).copyCount H := by
  let G' := G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}
  let S : Set G.Subgraph := {K | Nonempty (H ≃g K.coe)}
  let S' : Set G'.Subgraph := {K' | Nonempty (H ≃g K'.coe)}
  have hmaps : Set.MapsTo (pushSubgraph (le_sup_left : G ≤ G')) S S' := fun _ hK ↦ hK
  have hinj : Set.InjOn (pushSubgraph (le_sup_left : G ≤ G')) S :=
    fun _ _ _ _ h ↦ pushSubgraph_injective le_sup_left h
  have hcard_eq : (pushSubgraph (le_sup_left : G ≤ G') '' S).ncard = G.copyCount H := by
    rw [hinj.ncard_image, copyCount_eq_ncard]
  rw [copyCount_eq_ncard G' H]; constructor
  · rintro (hG | ⟨a, b, hab, φ, rfl, rfl, hφ⟩)
    · exact absurd hG huv
    let ψ : H.Copy G' := ⟨⟨φ, fun {x y} hxy ↦ by
      rw [sup_adj, fromEdgeSet_adj]; by_cases heq : s(x, y) = s(a, b)
      · exact .inr ⟨by simpa using congrArg (Sym2.map φ) heq, φ.injective.ne hxy.ne⟩
      · exact .inl (hφ hxy heq)⟩, φ.injective⟩
    have hnot : ψ.toSubgraph ∉ pushSubgraph (le_sup_left : G ≤ G') '' S := by
      rintro ⟨K, -, hK⟩; have hadj : ψ.toSubgraph.Adj (φ a) (φ b) := ⟨a, b, hab, rfl, rfl⟩
      rw [← hK] at hadj; exact huv (K.adj_sub hadj)
    rw [← hcard_eq]; exact Set.ncard_lt_ncard (Set.ssubset_iff_subset_ne.mpr
      ⟨hmaps.image_subset, fun h ↦ hnot (h ▸ (⟨ψ.isoToSubgraph⟩ : ψ.toSubgraph ∈ S'))⟩)
      (Set.toFinite S')
  · intro hlt; rw [← hcard_eq] at hlt
    have hne : pushSubgraph (le_sup_left : G ≤ G') '' S ≠ S' :=
      fun h ↦ by rw [h] at hlt; exact lt_irrefl _ hlt
    obtain ⟨K', ⟨e⟩, hnot⟩ :=
      Set.exists_of_ssubset (Set.ssubset_iff_subset_ne.mpr ⟨hmaps.image_subset, hne⟩)
    obtain ⟨x₀, y₀, hKxy, hGxy⟩ : ∃ x y : V, K'.Adj x y ∧ ¬ G.Adj x y := by
      by_contra! hall; exact hnot ⟨⟨K'.verts, K'.Adj, @hall, K'.edge_vert, K'.symm⟩, ⟨e⟩, rfl⟩
    have hpair : s(x₀, y₀) = s(u, v) := by
      have hadj := K'.adj_sub hKxy; rw [sup_adj, fromEdgeSet_adj] at hadj
      rcases hadj with hG | ⟨hm, _⟩; exacts [absurd hG hGxy, by simpa using hm]
    have hKuv : K'.Adj u v := by
      rcases Sym2.eq_iff.mp hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hKxy; exact hKxy.symm]
    let a := e.symm ⟨u, K'.edge_vert hKuv⟩; let b := e.symm ⟨v, K'.edge_vert hKuv.symm⟩
    let φ : W ↪ V := ⟨fun w ↦ (e w).val, Subtype.val_injective.comp e.injective⟩
    refine .inr ⟨a, b, e.symm.map_rel_iff.mpr hKuv, φ, by simp [φ, a], by simp [φ, b],
      fun x y hxy hne ↦ ?_⟩
    have hadj := K'.adj_sub (e.map_rel_iff.mpr hxy); rw [sup_adj, fromEdgeSet_adj] at hadj
    rcases hadj with hG_φ | ⟨hm_φ, _⟩
    · exact hG_φ
    · exfalso; apply hne
      have hm_φ' : s(φ x, φ y) = s(u, v) := by simpa [φ, Sym2.eq_iff] using hm_φ
      have hab_uv : s(φ a, φ b) = s(u, v) := by simp [φ, a, b]
      exact Sym2.map.injective φ.injective (by simpa using hm_φ'.trans hab_uv.symm)

end BootstrapStep

section BootstrapIter

variable {V W : Type*}

/-- The `i`-th iterate of the `H`-bootstrap percolation process starting from `G`. -/
def bootstrapIter (G : SimpleGraph V) (H : SimpleGraph W) : ℕ → SimpleGraph V
  | 0 => G | i + 1 => (G.bootstrapIter H i).bootstrapStep H

/-- At time `0`, `SimpleGraph.bootstrapIter` returns `G`. -/
@[simp] theorem bootstrapIter_zero (G : SimpleGraph V) (H : SimpleGraph W) :
    G.bootstrapIter H 0 = G := rfl

/-- At time `i + 1`, `SimpleGraph.bootstrapIter` applies one `bootstrapStep` to time `i`. -/
@[simp] theorem bootstrapIter_succ (G : SimpleGraph V) (H : SimpleGraph W) (i : ℕ) :
    G.bootstrapIter H (i + 1) = (G.bootstrapIter H i).bootstrapStep H := rfl

/-- Additivity of `SimpleGraph.bootstrapIter` in the step count. -/
theorem bootstrapIter_add (G : SimpleGraph V) (H : SimpleGraph W) (i j : ℕ) :
    G.bootstrapIter H (i + j) = (G.bootstrapIter H i).bootstrapIter H j := by
  induction j with | zero => rfl | succ j ih => rw [← Nat.add_assoc, bootstrapIter_succ, ih]; rfl

/-- The starting graph `G` is a subgraph of every iterate `G.bootstrapIter H i`. -/
theorem le_bootstrapIter (G : SimpleGraph V) (H : SimpleGraph W) (i : ℕ) :
    G ≤ G.bootstrapIter H i := by
  induction i with | zero => exact le_rfl | succ i ih => exact ih.trans (le_bootstrapStep _ _)

/-- Monotonicity of `SimpleGraph.bootstrapIter` in the step count. -/
theorem bootstrapIter_mono_nat (G : SimpleGraph V) (H : SimpleGraph W) {i j : ℕ}
    (hij : i ≤ j) : G.bootstrapIter H i ≤ G.bootstrapIter H j := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij; rw [bootstrapIter_add]
  exact le_bootstrapIter _ _ _

/-- Monotonicity of `SimpleGraph.bootstrapIter` in the starting graph. -/
@[gcongr] theorem bootstrapIter_mono_left {G₁ G₂ : SimpleGraph V} {H : SimpleGraph W}
    (h : G₁ ≤ G₂) (i : ℕ) : G₁.bootstrapIter H i ≤ G₂.bootstrapIter H i := by
  induction i with | zero => exact h | succ i ih => exact bootstrapStep_mono ih

/-- Every iterate `G.bootstrapIter H i` is a subgraph of `⊤`. -/
theorem bootstrapIter_le_top (G : SimpleGraph V) (H : SimpleGraph W) (i : ℕ) :
    G.bootstrapIter H i ≤ ⊤ := le_top

/-- Iterating on `⊤` preserves `⊤`. -/
@[simp] theorem bootstrapIter_top (H : SimpleGraph W) (i : ℕ) :
    (⊤ : SimpleGraph V).bootstrapIter H i = ⊤ := le_antisymm le_top (le_bootstrapIter ⊤ H i)

/-- Iterating with edgeless `⊥` preserves `G`. -/
@[simp] theorem bootstrapIter_bot_right (G : SimpleGraph V) (i : ℕ) :
    G.bootstrapIter (⊥ : SimpleGraph W) i = G := by
  induction i with | zero => rfl | succ i ih => simp [ih]

/-- A graph `G` is `H`-bootstrap stable if `G.bootstrapStep H = G`. -/
def IsBootstrapStable (G : SimpleGraph V) (H : SimpleGraph W) : Prop := G.bootstrapStep H = G

/-- Definitional expansion of `SimpleGraph.IsBootstrapStable`. -/
lemma isBootstrapStable_def (G : SimpleGraph V) (H : SimpleGraph W) :
    G.IsBootstrapStable H = (G.bootstrapStep H = G) := rfl

/-- Logical characterization of `SimpleGraph.IsBootstrapStable`. -/
@[simp, grind =] theorem isBootstrapStable_iff {G : SimpleGraph V} {H : SimpleGraph W} :
    G.IsBootstrapStable H ↔ G.bootstrapStep H = G := Iff.rfl

-- `@[simp]` omitted: subsumed by `isBootstrapStable_iff` and `bootstrapStep_bot_right` (`simpNF`).
/-- Any graph is stable for the edgeless target graph `⊥`. -/
theorem isBootstrapStable_bot_right (G : SimpleGraph V) :
    G.IsBootstrapStable (⊥ : SimpleGraph W) := bootstrapStep_bot_right G

/-- A finite graph `G` is `H`-bootstrap stable iff adding any missing edge preserves
`G.copyCount H`. -/
theorem isBootstrapStable_iff_forall_copyCount_eq [Fintype V] {G : SimpleGraph V}
    {H : SimpleGraph W} :
    G.IsBootstrapStable H ↔ ∀ u v : V, ¬ G.Adj u v →
      (G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}).copyCount H = G.copyCount H := by
  rw [isBootstrapStable_iff]; constructor
  · intro h u v huv
    have hnot : ¬ (G.bootstrapStep H).Adj u v := by rwa [h]
    rw [bootstrapStep_adj_iff_copyCount_lt huv, not_lt] at hnot
    refine le_antisymm hnot ?_; rw [copyCount_eq_ncard, copyCount_eq_ncard]
    exact Set.ncard_le_ncard_of_injOn (pushSubgraph le_sup_left) (fun _ hK ↦ hK)
      (fun _ _ _ _ hK ↦ pushSubgraph_injective le_sup_left hK) (Set.toFinite _)
  · intro h; refine le_antisymm ?_ (le_bootstrapStep G H)
    intro u v hadj; by_contra huv
    have hlt := (bootstrapStep_adj_iff_copyCount_lt huv).mp hadj
    rw [h u v huv] at hlt; exact lt_irrefl _ hlt

/-- Every iterate of an `H`-bootstrap stable graph equals the graph itself. -/
theorem IsBootstrapStable.bootstrapIter_eq {G : SimpleGraph V} {H : SimpleGraph W}
    (h : G.IsBootstrapStable H) (i : ℕ) : G.bootstrapIter H i = G := by
  induction i with | zero => rfl | succ i ih => rw [bootstrapIter_succ, ih, h]

-- `@[simp]` omitted: subsumed by `isBootstrapStable_iff` and `bootstrapStep_top` (`simpNF`).
/-- The complete graph `⊤` is `H`-bootstrap stable for every target graph `H`. -/
theorem IsBootstrapStable.top (H : SimpleGraph W) : (⊤ : SimpleGraph V).IsBootstrapStable H :=
  bootstrapStep_top H

end BootstrapIter

section Transport

variable {V W V' W' : Type*}

/-- An injective graph homomorphism (`Copy`) lifts to `SimpleGraph.bootstrapStep`. -/
def Copy.bootstrapStep {G₁ : SimpleGraph V} {G₂ : SimpleGraph V'} (f : G₁.Copy G₂)
    (H : SimpleGraph W) : (G₁.bootstrapStep H).Copy (G₂.bootstrapStep H) :=
  ⟨⟨f, by
    rintro u v (huv | ⟨a, b, hab, φ, rfl, rfl, hφ⟩)
    exacts [.inl (f.toHom.map_adj huv), .inr ⟨a, b, hab, φ.trans f.toEmbedding, rfl, rfl,
      fun x y hxy hne ↦ f.toHom.map_adj (hφ hxy hne)⟩]⟩, f.injective⟩

/-- Coercion of `Copy.bootstrapStep` agrees with the underlying copy map. -/
@[simp] lemma Copy.coe_bootstrapStep {G₁ : SimpleGraph V} {G₂ : SimpleGraph V'}
    (f : G₁.Copy G₂) (H : SimpleGraph W) : ⇑(f.bootstrapStep H) = f := rfl

/-- An injective graph homomorphism (`Copy`) lifts to every iterate `SimpleGraph.bootstrapIter`. -/
def Copy.bootstrapIter {G₁ : SimpleGraph V} {G₂ : SimpleGraph V'} (f : G₁.Copy G₂)
    (H : SimpleGraph W) : ∀ i : ℕ, (G₁.bootstrapIter H i).Copy (G₂.bootstrapIter H i)
  | 0 => f | i + 1 => (f.bootstrapIter H i).bootstrapStep H

/-- Coercion of `Copy.bootstrapIter` agrees with the underlying copy map. -/
@[simp] lemma Copy.coe_bootstrapIter {G₁ : SimpleGraph V} {G₂ : SimpleGraph V'}
    (f : G₁.Copy G₂) (H : SimpleGraph W) (i : ℕ) : ⇑(f.bootstrapIter H i) = f := by
  induction i with | zero => rfl | succ i ih => exact ih

/-- A graph isomorphism commutes with `SimpleGraph.bootstrapStep`. -/
def Iso.bootstrapStep {G₁ : SimpleGraph V} {G₂ : SimpleGraph V'} (e : G₁ ≃g G₂)
    (H : SimpleGraph W) : G₁.bootstrapStep H ≃g G₂.bootstrapStep H :=
  ⟨e.toEquiv, fun {u v} ↦
    ⟨fun h ↦ by simpa using (e.symm.toCopy.bootstrapStep H).toHom.map_adj h,
     fun h ↦ by simpa using (e.toCopy.bootstrapStep H).toHom.map_adj h⟩⟩

/-- Underlying map of `Iso.bootstrapStep`. -/
@[simp] lemma Iso.coe_bootstrapStep {G₁ : SimpleGraph V} {G₂ : SimpleGraph V'} (e : G₁ ≃g G₂)
    (H : SimpleGraph W) : ⇑(e.bootstrapStep H) = e := rfl

/-- A graph isomorphism commutes with every iterate `SimpleGraph.bootstrapIter`. -/
def Iso.bootstrapIter {G₁ : SimpleGraph V} {G₂ : SimpleGraph V'} (e : G₁ ≃g G₂)
    (H : SimpleGraph W) (i : ℕ) : G₁.bootstrapIter H i ≃g G₂.bootstrapIter H i :=
  ⟨e.toEquiv, fun {u v} ↦
    ⟨fun h ↦ by simpa using (e.symm.toCopy.bootstrapIter H i).toHom.map_adj h,
     fun h ↦ by simpa using (e.toCopy.bootstrapIter H i).toHom.map_adj h⟩⟩

/-- Underlying map of `Iso.bootstrapIter`. -/
@[simp] lemma Iso.coe_bootstrapIter {G₁ : SimpleGraph V} {G₂ : SimpleGraph V'} (e : G₁ ≃g G₂)
    (H : SimpleGraph W) (i : ℕ) : ⇑(e.bootstrapIter H i) = e := rfl

private lemma bootstrapStep_le_of_iso {G : SimpleGraph V} {H₁ : SimpleGraph W}
    {H₂ : SimpleGraph W'} (e : H₁ ≃g H₂) : G.bootstrapStep H₁ ≤ G.bootstrapStep H₂ := by
  rintro u v (huv | ⟨a, b, hab, φ, rfl, rfl, hφ⟩)
  · exact .inl huv
  · refine .inr ⟨e a, e b, e.map_rel_iff.mpr hab, e.symm.toEquiv.toEmbedding.trans φ,
      by simp, by simp, fun x y hxy hne ↦ hφ (e.symm.map_rel_iff.mpr hxy) fun heq ↦ hne ?_⟩
    simpa using congrArg (Sym2.map e) heq

/-- Isomorphic target graphs `H₁ ≃g H₂` induce identical single-step bootstrap operators. -/
theorem bootstrapStep_congr_right (G : SimpleGraph V) {H₁ : SimpleGraph W}
    {H₂ : SimpleGraph W'} (e : H₁ ≃g H₂) : G.bootstrapStep H₁ = G.bootstrapStep H₂ :=
  le_antisymm (bootstrapStep_le_of_iso e) (bootstrapStep_le_of_iso e.symm)

/-- Isomorphic target graphs `H₁ ≃g H₂` induce identical iterated bootstrap processes. -/
theorem bootstrapIter_congr_right (G : SimpleGraph V) {H₁ : SimpleGraph W}
    {H₂ : SimpleGraph W'} (e : H₁ ≃g H₂) (i : ℕ) :
    G.bootstrapIter H₁ i = G.bootstrapIter H₂ i := by
  induction i with | zero => rfl | succ i ih => simp [ih, bootstrapStep_congr_right _ e]

end Transport

/-! ### 2. Running Time, Closure, and Extremal Function -/

section BootstrapTimeAndClosure

variable {V W V' W' : Type*}

/-- On a finite vertex type, the `H`-bootstrap process stabilizes within `(Nat.card V).choose 2`
steps. -/
theorem exists_bootstrapIter_eq_succ_le_choose_two [Finite V] (G : SimpleGraph V)
    (H : SimpleGraph W) :
    ∃ i ≤ (Nat.card V).choose 2, G.bootstrapIter H i = G.bootstrapIter H (i + 1) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V; by_contra! hne
  have hcard : ∀ i ≤ (Nat.card V).choose 2 + 1, i ≤ (G.bootstrapIter H i).edgeFinset.card := by
    intro i hi; induction i with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      have hlt : G.bootstrapIter H i < G.bootstrapIter H (i + 1) :=
        lt_of_le_of_ne (le_bootstrapStep _ _) (hne i (Nat.lt_succ_iff.mp hi))
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (Nat.le_of_succ_le hi))
        (Finset.card_lt_card (edgeFinset_strict_mono hlt)))
  have h1 := hcard ((Nat.card V).choose 2 + 1) le_rfl
  have h2 := (G.bootstrapIter H ((Nat.card V).choose 2 + 1)).card_edgeFinset_le_card_choose_two
  rw [← Nat.card_eq_fintype_card] at h2; omega

/-- On a finite vertex type, the `H`-bootstrap process stabilizes at some step `i`. -/
theorem exists_bootstrapIter_eq_succ [Finite V] (G : SimpleGraph V) (H : SimpleGraph W) :
    ∃ i : ℕ, G.bootstrapIter H i = G.bootstrapIter H (i + 1) :=
  let ⟨i, _, hi⟩ := G.exists_bootstrapIter_eq_succ_le_choose_two H; ⟨i, hi⟩

/-- The running time `G.bootstrapTime H`: the smallest `i` with
`G.bootstrapIter H i = G.bootstrapIter H (i + 1)`, or `0` if the process never stabilizes. -/
noncomputable def bootstrapTime (G : SimpleGraph V) (H : SimpleGraph W) : ℕ := by
  classical
  exact if h : ∃ i, G.bootstrapIter H i = G.bootstrapIter H (i + 1) then Nat.find h else 0

/-- Definitional expansion of `SimpleGraph.bootstrapTime`. -/
lemma bootstrapTime_def (G : SimpleGraph V) (H : SimpleGraph W) :
    G.bootstrapTime H = by classical
      exact if h : ∃ i, G.bootstrapIter H i = G.bootstrapIter H (i + 1)
        then Nat.find h else 0 := rfl

private lemma bootstrapTime_eq_find [Finite V] (G : SimpleGraph V) (H : SimpleGraph W) :
    G.bootstrapTime H = by classical exact Nat.find (G.exists_bootstrapIter_eq_succ H) := by
  classical
  have hex := G.exists_bootstrapIter_eq_succ H; simp only [bootstrapTime, hex, ↓reduceDIte]

/-- Stabilization at time `i` implies `G.bootstrapTime H ≤ i` without requiring `[Finite V]`. -/
theorem bootstrapTime_le_of_iter_eq {G : SimpleGraph V} {H : SimpleGraph W} {i : ℕ}
    (hi : G.bootstrapIter H i = G.bootstrapIter H (i + 1)) : G.bootstrapTime H ≤ i := by
  classical
  have hex : ∃ j, G.bootstrapIter H j = G.bootstrapIter H (j + 1) := ⟨i, hi⟩
  simp only [bootstrapTime, hex, ↓reduceDIte]; exact Nat.find_min' hex hi

/-- On a finite vertex type, `G.bootstrapIter H (G.bootstrapTime H + 1)` equals the iterate at
`G.bootstrapTime H`. -/
theorem bootstrapIter_bootstrapTime_add_one [Finite V] (G : SimpleGraph V) (H : SimpleGraph W) :
    G.bootstrapIter H (G.bootstrapTime H + 1) = G.bootstrapIter H (G.bootstrapTime H) := by
  classical
  rw [bootstrapTime_eq_find]; exact (Nat.find_spec (G.exists_bootstrapIter_eq_succ H)).symm

/-- On a finite vertex type, every iterate at `i ≥ G.bootstrapTime H` equals the iterate at
`G.bootstrapTime H`. -/
theorem bootstrapIter_eq_of_bootstrapTime_le [Finite V] {G : SimpleGraph V} {H : SimpleGraph W}
    {i : ℕ} (hi : G.bootstrapTime H ≤ i) :
    G.bootstrapIter H i = G.bootstrapIter H (G.bootstrapTime H) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi; induction k with
  | zero => rfl
  | succ k ih => rw [← Nat.add_assoc, bootstrapIter_succ, ih (Nat.le_add_right _ _),
      ← bootstrapIter_succ, bootstrapIter_bootstrapTime_add_one]

/-- On a finite vertex type, `G.bootstrapTime H ≤ i` iff the process stabilizes by time `i`. -/
theorem bootstrapTime_le_iff [Finite V] {G : SimpleGraph V} {H : SimpleGraph W} {i : ℕ} :
    G.bootstrapTime H ≤ i ↔ G.bootstrapIter H i = G.bootstrapIter H (i + 1) := by
  refine ⟨fun h ↦ ?_, fun h ↦ bootstrapTime_le_of_iter_eq h⟩
  rw [bootstrapIter_eq_of_bootstrapTime_le h,
    bootstrapIter_eq_of_bootstrapTime_le (h.trans (Nat.le_succ _))]

/-- On a finite vertex type, `i ≤ G.bootstrapTime H` iff every earlier step adds an edge. -/
theorem le_bootstrapTime_iff [Finite V] {G : SimpleGraph V} {H : SimpleGraph W} {i : ℕ} :
    i ≤ G.bootstrapTime H ↔ ∀ j < i, G.bootstrapIter H j ≠ G.bootstrapIter H (j + 1) := by
  refine ⟨fun hi j hj heq ↦ by have := bootstrapTime_le_iff.mpr heq; omega, fun h ↦ ?_⟩
  by_contra! hlt; exact h _ hlt (bootstrapTime_le_iff.mp le_rfl)

/-- On a finite vertex type, `G.bootstrapTime H = 0` iff `G` is `H`-bootstrap stable. -/
theorem bootstrapTime_eq_zero_iff [Finite V] {G : SimpleGraph V} {H : SimpleGraph W} :
    G.bootstrapTime H = 0 ↔ G.IsBootstrapStable H := by
  rw [← Nat.le_zero, bootstrapTime_le_iff, isBootstrapStable_iff,
    bootstrapIter_zero, bootstrapIter_succ, bootstrapIter_zero, eq_comm]

/-- On a finite vertex type, `G.bootstrapTime H ≤ (Nat.card V).choose 2`. -/
theorem bootstrapTime_le_choose_two [Finite V] (G : SimpleGraph V) (H : SimpleGraph W) :
    G.bootstrapTime H ≤ (Nat.card V).choose 2 :=
  let ⟨_, hi, heq⟩ := G.exists_bootstrapIter_eq_succ_le_choose_two H
  (bootstrapTime_le_iff.mpr heq).trans hi

/-- Equality of stabilization predicates across all times implies equal `bootstrapTime`. -/
theorem bootstrapTime_eq_of_iter_iff {G₁ : SimpleGraph V} {H₁ : SimpleGraph W}
    {G₂ : SimpleGraph V'} {H₂ : SimpleGraph W'}
    (hiff : ∀ i : ℕ, G₁.bootstrapIter H₁ i = G₁.bootstrapIter H₁ (i + 1) ↔
      G₂.bootstrapIter H₂ i = G₂.bootstrapIter H₂ (i + 1)) :
    G₁.bootstrapTime H₁ = G₂.bootstrapTime H₂ := by
  classical
  simp only [bootstrapTime_def]
  have hex : (∃ i, G₁.bootstrapIter H₁ i = G₁.bootstrapIter H₁ (i + 1)) ↔
      (∃ i, G₂.bootstrapIter H₂ i = G₂.bootstrapIter H₂ (i + 1)) := exists_congr (fun i ↦ hiff i)
  split_ifs with h₁ h₂ h₂
  exacts [Nat.find_congr' (hiff _), absurd (hex.mp h₁) h₂, absurd (hex.mpr h₂) h₁, rfl]

/-- Graph isomorphism invariance of `SimpleGraph.bootstrapTime`. -/
theorem Iso.bootstrapTime_eq {G₁ : SimpleGraph V} {G₂ : SimpleGraph V'} (e : G₁ ≃g G₂)
    (H : SimpleGraph W) : G₁.bootstrapTime H = G₂.bootstrapTime H := by
  refine bootstrapTime_eq_of_iter_iff (fun i ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩) <;> ext x y
  · rw [← (e.symm.bootstrapIter H i).map_rel_iff,
      ← (e.symm.bootstrapIter H (i + 1)).map_rel_iff]; simp only [Iso.coe_bootstrapIter]; rw [h]
  · rw [← (e.bootstrapIter H i).map_rel_iff,
      ← (e.bootstrapIter H (i + 1)).map_rel_iff]; simp only [Iso.coe_bootstrapIter]; rw [h]

/-- Isomorphic target graphs `H₁ ≃g H₂` yield equal bootstrap running times. -/
theorem bootstrapTime_congr_right (G : SimpleGraph V) {H₁ : SimpleGraph W}
    {H₂ : SimpleGraph W'} (e : H₁ ≃g H₂) : G.bootstrapTime H₁ = G.bootstrapTime H₂ :=
  bootstrapTime_eq_of_iter_iff fun i ↦ by
    rw [bootstrapIter_congr_right G e, bootstrapIter_congr_right G e]

/-- The complete graph `⊤` has `H`-bootstrap running time `0`. -/
@[simp] theorem bootstrapTime_top (H : SimpleGraph W) :
    (⊤ : SimpleGraph V).bootstrapTime H = 0 := by classical simp [bootstrapTime_def]

/-- Any graph has bootstrap running time `0` for the edgeless target graph `⊥`. -/
@[simp] theorem bootstrapTime_bot_right (G : SimpleGraph V) :
    G.bootstrapTime (⊥ : SimpleGraph W) = 0 := by classical simp [bootstrapTime_def]

/-- The final closure graph `G.bootstrapClosure H = G.bootstrapIter H (G.bootstrapTime H)`. -/
noncomputable def bootstrapClosure (G : SimpleGraph V) (H : SimpleGraph W) : SimpleGraph V :=
  G.bootstrapIter H (G.bootstrapTime H)

/-- Definitional expansion of `SimpleGraph.bootstrapClosure`. -/
lemma bootstrapClosure_def (G : SimpleGraph V) (H : SimpleGraph W) :
    G.bootstrapClosure H = G.bootstrapIter H (G.bootstrapTime H) := rfl

/-- Every graph is a subgraph of its `H`-bootstrap closure. -/
theorem le_bootstrapClosure (G : SimpleGraph V) (H : SimpleGraph W) :
    G ≤ G.bootstrapClosure H := G.le_bootstrapIter H (G.bootstrapTime H)

/-- On a finite vertex type, `G.bootstrapClosure H` is `H`-bootstrap stable. -/
theorem isBootstrapStable_bootstrapClosure [Finite V] (G : SimpleGraph V) (H : SimpleGraph W) :
    (G.bootstrapClosure H).IsBootstrapStable H := by
  rw [isBootstrapStable_iff, bootstrapClosure_def, ← bootstrapIter_succ,
    bootstrapIter_bootstrapTime_add_one]

/-- On a finite vertex type, every iterate at `i ≥ G.bootstrapTime H` equals
`G.bootstrapClosure H`. -/
theorem bootstrapIter_eq_bootstrapClosure_of_le [Finite V] {G : SimpleGraph V} {H : SimpleGraph W}
    {i : ℕ} (hi : G.bootstrapTime H ≤ i) : G.bootstrapIter H i = G.bootstrapClosure H :=
  bootstrapIter_eq_of_bootstrapTime_le hi

/-- Any `H`-bootstrap stable supergraph of `G` contains every iterate `G.bootstrapIter H i`. -/
theorem bootstrapIter_le_of_isBootstrapStable {G K : SimpleGraph V} {H : SimpleGraph W}
    (hle : G ≤ K) (hK : K.IsBootstrapStable H) (i : ℕ) : G.bootstrapIter H i ≤ K :=
  (bootstrapIter_mono_left hle i).trans (le_of_eq (hK.bootstrapIter_eq i))

/-- Any `H`-bootstrap stable supergraph of `G` contains `G.bootstrapClosure H`. -/
theorem bootstrapClosure_le_of_isBootstrapStable {G K : SimpleGraph V} {H : SimpleGraph W}
    (hle : G ≤ K) (hK : K.IsBootstrapStable H) : G.bootstrapClosure H ≤ K :=
  bootstrapIter_le_of_isBootstrapStable hle hK (G.bootstrapTime H)

/-- Monotonicity of `SimpleGraph.bootstrapClosure` in the starting graph on finite vertex types.
-/
@[gcongr] theorem bootstrapClosure_mono [Finite V] {G₁ G₂ : SimpleGraph V} {H : SimpleGraph W}
    (h : G₁ ≤ G₂) : G₁.bootstrapClosure H ≤ G₂.bootstrapClosure H :=
  bootstrapClosure_le_of_isBootstrapStable (h.trans (le_bootstrapClosure G₂ H))
    (isBootstrapStable_bootstrapClosure G₂ H)

/-- The `H`-bootstrap closure of `⊤` is `⊤`. -/
@[simp] theorem bootstrapClosure_top (H : SimpleGraph W) :
    (⊤ : SimpleGraph V).bootstrapClosure H = ⊤ := by simp [bootstrapClosure_def]

/-- The `⊥`-bootstrap closure of `G` is `G`. -/
@[simp] theorem bootstrapClosure_bot_right (G : SimpleGraph V) :
    G.bootstrapClosure (⊥ : SimpleGraph W) = G := by simp [bootstrapClosure_def]

/-- A graph isomorphism induces an isomorphism between `H`-bootstrap closures. -/
noncomputable def Iso.bootstrapClosure {G₁ : SimpleGraph V} {G₂ : SimpleGraph V'} (e : G₁ ≃g G₂)
    (H : SimpleGraph W) : G₁.bootstrapClosure H ≃g G₂.bootstrapClosure H := by
  simpa [SimpleGraph.bootstrapClosure, e.bootstrapTime_eq H] using
    e.bootstrapIter H (G₂.bootstrapTime H)

/-- Isomorphic target graphs `H₁ ≃g H₂` yield identical bootstrap closures. -/
theorem bootstrapClosure_congr_right (G : SimpleGraph V) {H₁ : SimpleGraph W}
    {H₂ : SimpleGraph W'} (e : H₁ ≃g H₂) : G.bootstrapClosure H₁ = G.bootstrapClosure H₂ := by
  rw [bootstrapClosure_def, bootstrapClosure_def, bootstrapTime_congr_right G e,
    bootstrapIter_congr_right G e]

end BootstrapTimeAndClosure

section MaxBootstrapTime

variable {V W W' : Type*}

/-- The extremal running time `M_H(n)` over all `n`-vertex starting graphs `SimpleGraph (Fin n)`. -/
noncomputable def maxBootstrapTime (H : SimpleGraph W) (n : ℕ) : ℕ := by
  classical exact sSup { G.bootstrapTime H | G : SimpleGraph (Fin n) }

/-- Definitional expansion of `SimpleGraph.maxBootstrapTime`. -/
lemma maxBootstrapTime_def (H : SimpleGraph W) (n : ℕ) :
    maxBootstrapTime H n =
      by classical exact sSup { G.bootstrapTime H | G : SimpleGraph (Fin n) } := rfl

private lemma bddAbove_bootstrapTime_set (H : SimpleGraph W) (n : ℕ) :
    BddAbove { G.bootstrapTime H | G : SimpleGraph (Fin n) } :=
  ⟨n.choose 2, by rintro k ⟨G, rfl⟩; simpa using G.bootstrapTime_le_choose_two H⟩

private lemma nonempty_bootstrapTime_set (H : SimpleGraph W) (n : ℕ) :
    ({ G.bootstrapTime H | G : SimpleGraph (Fin n) } : Set ℕ).Nonempty :=
  ⟨(⊥ : SimpleGraph (Fin n)).bootstrapTime H, ⊥, rfl⟩

/-- Every `n`-vertex graph has `H`-bootstrap running time at most `maxBootstrapTime H n`. -/
theorem bootstrapTime_le_maxBootstrapTime {n : ℕ} (G : SimpleGraph (Fin n))
    (H : SimpleGraph W) : G.bootstrapTime H ≤ maxBootstrapTime H n :=
  le_csSup (bddAbove_bootstrapTime_set H n) ⟨G, rfl⟩

/-- Every finite graph on `n` vertices has `H`-bootstrap running time at most
`maxBootstrapTime H n`. -/
theorem bootstrapTime_le_maxBootstrapTime_of_card [Finite V] {n : ℕ} (hcard : Nat.card V = n)
    (G : SimpleGraph V) (H : SimpleGraph W) : G.bootstrapTime H ≤ maxBootstrapTime H n := by
  let _ : Fintype V := Fintype.ofFinite V; rw [Nat.card_eq_fintype_card] at hcard
  let e : V ≃ Fin n := Fintype.equivFinOfCardEq hcard
  let G' : SimpleGraph (Fin n) := G.comap e.symm; let iso : G ≃g G' := ⟨e, by simp [G']⟩
  rw [Iso.bootstrapTime_eq iso H]; exact bootstrapTime_le_maxBootstrapTime G' H

/-- There exists an `n`-vertex graph attaining `maxBootstrapTime H n`. -/
theorem exists_bootstrapTime_eq_maxBootstrapTime (H : SimpleGraph W) (n : ℕ) :
    ∃ G : SimpleGraph (Fin n), G.bootstrapTime H = maxBootstrapTime H n :=
  Nat.sSup_mem (nonempty_bootstrapTime_set H n) (bddAbove_bootstrapTime_set H n)

/-- Upper-bound characterization of `SimpleGraph.maxBootstrapTime`. -/
theorem maxBootstrapTime_le_iff {H : SimpleGraph W} {n k : ℕ} :
    maxBootstrapTime H n ≤ k ↔ ∀ G : SimpleGraph (Fin n), G.bootstrapTime H ≤ k :=
  ⟨fun h G ↦ (bootstrapTime_le_maxBootstrapTime G H).trans h,
   fun h ↦ csSup_le (nonempty_bootstrapTime_set H n) (by rintro _ ⟨G, rfl⟩; exact h G)⟩

/-- Lower-bound characterization of `SimpleGraph.maxBootstrapTime`. -/
theorem le_maxBootstrapTime_iff {H : SimpleGraph W} {n k : ℕ} :
    k ≤ maxBootstrapTime H n ↔ ∃ G : SimpleGraph (Fin n), k ≤ G.bootstrapTime H :=
  ⟨fun h ↦ let ⟨G, hG⟩ := exists_bootstrapTime_eq_maxBootstrapTime H n; ⟨G, hG ▸ h⟩,
   fun ⟨G, hG⟩ ↦ hG.trans (bootstrapTime_le_maxBootstrapTime G H)⟩

/-- Isomorphic target graphs have equal extremal bootstrap running times. -/
theorem maxBootstrapTime_congr {H₁ : SimpleGraph W} {H₂ : SimpleGraph W'}
    (e : H₁ ≃g H₂) (n : ℕ) : maxBootstrapTime H₁ n = maxBootstrapTime H₂ n := by
  simp only [maxBootstrapTime_def]; congr 1; ext k; simp [bootstrapTime_congr_right _ e]

/-- Trivial quadratic upper bound `maxBootstrapTime H n ≤ n.choose 2`. -/
theorem maxBootstrapTime_le_choose_two (H : SimpleGraph W) (n : ℕ) :
    maxBootstrapTime H n ≤ n.choose 2 :=
  maxBootstrapTime_le_iff.mpr fun G ↦ by simpa using G.bootstrapTime_le_choose_two H

/-- The extremal running time on `0` vertices is `0`. -/
@[simp] theorem maxBootstrapTime_zero (H : SimpleGraph W) : maxBootstrapTime H 0 = 0 :=
  Nat.le_zero.mp (maxBootstrapTime_le_choose_two H 0)

/-- The extremal running time on `1` vertex is `0`. -/
@[simp] theorem maxBootstrapTime_one (H : SimpleGraph W) : maxBootstrapTime H 1 = 0 :=
  Nat.le_zero.mp (maxBootstrapTime_le_choose_two H 1)

/-- The extremal running time for an edgeless target graph `⊥` is `0`. -/
@[simp] theorem maxBootstrapTime_bot (n : ℕ) : maxBootstrapTime (⊥ : SimpleGraph W) n = 0 := by
  rw [← Nat.le_zero, maxBootstrapTime_le_iff]; intro G; simp

private lemma exists_neighbor_ne_of_two_le_minDegree [Fintype W] {H : SimpleGraph W}
    [DecidableRel H.Adj] (hδ : 2 ≤ H.minDegree) (w t : W) : ∃ c : W, H.Adj w c ∧ c ≠ t := by
  classical
  have hdeg : 2 ≤ H.degree w := hδ.trans (H.minDegree_le_degree w)
  have hcard : 1 ≤ ((H.neighborFinset w).erase t).card := by
    have := Finset.pred_card_le_card_erase (s := H.neighborFinset w) (a := t)
    rw [card_neighborFinset_eq_degree] at this; omega
  obtain ⟨c, hc⟩ := Finset.card_pos.mp hcard
  obtain ⟨hct, hwc⟩ := Finset.mem_erase.mp hc; exact ⟨c, (H.mem_neighborFinset w c).mp hwc, hct⟩

private lemma exists_neighbor_edge_ne_of_two_le_minDegree [Fintype W] {H : SimpleGraph W}
    [DecidableRel H.Adj] (hδ : 2 ≤ H.minDegree) {a b : W} (hab : H.Adj a b) (w : W) :
    ∃ c : W, H.Adj w c ∧ s(w, c) ≠ s(a, b) := by
  by_cases hwb : w = b
  · obtain ⟨c, hwc, hca⟩ := exists_neighbor_ne_of_two_le_minDegree hδ w a; subst hwb
    refine ⟨c, hwc, fun heq ↦ ?_⟩
    rcases Sym2.eq_iff.mp heq with ⟨hba, _⟩ | ⟨_, rfl⟩; exacts [hab.ne hba.symm, hca rfl]
  · obtain ⟨c, hwc, hcb⟩ := exists_neighbor_ne_of_two_le_minDegree hδ w b
    refine ⟨c, hwc, fun heq ↦ ?_⟩
    rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨hwb', _⟩; exacts [hcb rfl, hwb hwb']

private lemma not_adj_bootstrapStep_sum_bot_of_inr [Fintype W] {H : SimpleGraph W}
    [DecidableRel H.Adj] (hδ : 2 ≤ H.minDegree) {G : SimpleGraph V} {U : Type*}
    {u : U} {z : V ⊕ U} : ¬ ((G ⊕g (⊥ : SimpleGraph U)).bootstrapStep H).Adj (.inr u) z := by
  rw [bootstrapStep_adj]; rintro (h | ⟨a, b, hab, φ, ha, -, hφ⟩)
  · cases z <;> simp at h
  · obtain ⟨c, hac, hne⟩ := exists_neighbor_edge_ne_of_two_le_minDegree hδ hab a
    have hadj := hφ hac hne; rw [ha] at hadj; cases hφc : φ c <;> rw [hφc] at hadj <;> simp at hadj

/-- Adding isolated vertices (`⊥`) commutes with `bootstrapStep` whenever `2 ≤ H.minDegree`. -/
theorem bootstrapStep_sum_bot [Fintype W] {H : SimpleGraph W} [DecidableRel H.Adj]
    (hδ : 2 ≤ H.minDegree) (G : SimpleGraph V) (U : Type*) :
    (G ⊕g (⊥ : SimpleGraph U)).bootstrapStep H = G.bootstrapStep H ⊕g (⊥ : SimpleGraph U) := by
  ext (x | x) (y | y)
  · simp only [bootstrapStep_adj, sum_adj_inl]; constructor
    · rintro (h | ⟨a, b, hab, φ, ha, hb, hφ⟩)
      · exact .inl h
      · have hrange : ∀ w : W, ∃ v : V, φ w = .inl v := fun w ↦ by
          obtain ⟨c, hwc, hne⟩ := exists_neighbor_edge_ne_of_two_le_minDegree hδ hab w
          have hadj := hφ hwc hne; cases hφw : φ w with
          | inl v => exact ⟨v, rfl⟩
          | inr u => rw [hφw] at hadj; cases hφc : φ c <;> rw [hφc] at hadj <;> simp at hadj
        choose ψ hψ using hrange
        refine .inr ⟨a, b, hab, ⟨ψ, fun z₁ z₂ hz ↦ φ.injective
          ((hψ z₁).trans ((congrArg Sum.inl hz).trans (hψ z₂).symm))⟩,
          Sum.inl.inj ((hψ a).symm.trans ha), Sum.inl.inj ((hψ b).symm.trans hb),
          fun x' y' hx'y' hne' ↦ ?_⟩
        have hGadj := hφ hx'y' hne'; rwa [hψ x', hψ y', sum_adj_inl] at hGadj
    · rintro (h | ⟨a, b, hab, φ, rfl, rfl, hφ⟩)
      exacts [.inl h, .inr ⟨a, b, hab, φ.trans Function.Embedding.inl, rfl, rfl,
        fun x' y' hx'y' hne' ↦ sum_adj_inl.mpr (hφ hx'y' hne')⟩]
  · simp only [sum_adj, iff_false]; exact fun h ↦ not_adj_bootstrapStep_sum_bot_of_inr hδ h.symm
  · simp only [sum_adj, iff_false]; exact not_adj_bootstrapStep_sum_bot_of_inr hδ
  · simp only [sum_adj, bot_adj, iff_false]; exact not_adj_bootstrapStep_sum_bot_of_inr hδ

/-- Adding isolated vertices (`⊥`) commutes with `bootstrapIter` whenever `2 ≤ H.minDegree`. -/
theorem bootstrapIter_sum_bot [Fintype W] {H : SimpleGraph W} [DecidableRel H.Adj]
    (hδ : 2 ≤ H.minDegree) (G : SimpleGraph V) (U : Type*) (i : ℕ) :
    (G ⊕g (⊥ : SimpleGraph U)).bootstrapIter H i = G.bootstrapIter H i ⊕g (⊥ : SimpleGraph U) := by
  induction i with | zero => rfl | succ i ih => simp [ih, bootstrapStep_sum_bot hδ]

/-- Adding isolated vertices (`⊥`) preserves `bootstrapTime` whenever `2 ≤ H.minDegree`. -/
theorem bootstrapTime_sum_bot [Fintype W] {H : SimpleGraph W} [DecidableRel H.Adj]
    (hδ : 2 ≤ H.minDegree) (G : SimpleGraph V) (U : Type*) :
    (G ⊕g (⊥ : SimpleGraph U)).bootstrapTime H = G.bootstrapTime H := by
  refine bootstrapTime_eq_of_iter_iff fun i ↦ ?_
  rw [bootstrapIter_sum_bot hδ, bootstrapIter_sum_bot hδ]; refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  ext u v; simpa using congrArg (fun K : SimpleGraph (V ⊕ U) ↦ K.Adj (.inl u) (.inl v)) h

/-- When `2 ≤ H.minDegree`, `maxBootstrapTime H n` is non-decreasing in `n`. -/
theorem maxBootstrapTime_mono_of_two_le_minDegree [Fintype W] {H : SimpleGraph W}
    [DecidableRel H.Adj] (hδ : 2 ≤ H.minDegree) {m n : ℕ} (hmn : m ≤ n) :
    maxBootstrapTime H m ≤ maxBootstrapTime H n := by
  obtain ⟨G, hG⟩ := exists_bootstrapTime_eq_maxBootstrapTime H m
  rw [← hG, ← bootstrapTime_sum_bot hδ G (Fin (n - m))]
  exact bootstrapTime_le_maxBootstrapTime_of_card (by simp [Nat.add_sub_of_le hmn]) _ H

end MaxBootstrapTime

/-! ### 3. `[Nontrivial]` Witnesses -/

section Witnesses

private def p3Fin3 : SimpleGraph (Fin 3) :=
  SimpleGraph.fromEdgeSet {s((0 : Fin 3), 1), s(0, 2)}

private lemma p3Fin3_adj {u v : Fin 3} :
    p3Fin3.Adj u v ↔ u ≠ v ∧ (u = 0 ∨ v = 0) := by
  simp only [p3Fin3, fromEdgeSet_adj, Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff]
  fin_cases u <;> fin_cases v <;> decide

private lemma bootstrapStep_p3Fin3_K3 :
    p3Fin3.bootstrapStep (completeGraph (Fin 3)) = completeGraph (Fin 3) := by
  refine le_antisymm le_top (fun u v huv ↦ ?_); fin_cases u <;> fin_cases v <;> first
    | exact absurd rfl huv | (refine le_bootstrapStep _ _ ?_; rw [p3Fin3_adj]; decide)
    | refine bootstrapStep_adj.mpr (.inr ⟨1, 2, by decide, Function.Embedding.refl _, rfl, rfl,
        fun x y _ _ ↦ by fin_cases x <;> fin_cases y <;> simp_all [p3Fin3_adj]⟩)
    | refine bootstrapStep_adj.mpr (.inr ⟨2, 1, by decide, Function.Embedding.refl _, rfl, rfl,
        fun x y _ _ ↦ by fin_cases x <;> fin_cases y <;> simp_all [p3Fin3_adj]⟩)

private lemma bootstrapStep_bot_fin3_K3 :
    (⊥ : SimpleGraph (Fin 3)).bootstrapStep (completeGraph (Fin 3)) = ⊥ := by
  refine le_antisymm (fun u v hadj ↦ ?_) bot_le; rw [bootstrapStep_adj] at hadj
  rcases hadj with h | ⟨a, b, -, φ, -, -, hφ⟩
  · exact absurd h (by simp)
  · obtain ⟨c, hc⟩ : ∃ c : Fin 3, c ≠ a ∧ c ≠ b := by fin_cases a <;> fin_cases b <;> first
      | exact ⟨2, by decide, by decide⟩ | exact ⟨1, by decide, by decide⟩
      | exact ⟨0, by decide, by decide⟩
    exact absurd (hφ hc.1 fun heq ↦ by
      rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h2, _⟩; exacts [hc.1 h1, hc.2 h2]) (by simp)

private lemma not_isBootstrapStable_p3Fin3_K3 :
    ¬ p3Fin3.IsBootstrapStable (completeGraph (Fin 3)) := by
  intro h; rw [isBootstrapStable_iff, bootstrapStep_p3Fin3_K3] at h
  exact absurd (by decide : (completeGraph (Fin 3)).Adj 1 2) (by rw [h, p3Fin3_adj]; decide)

/-- `[Nontrivial]` separation witness on `Fin 3` for `SimpleGraph.IsBootstrapStable`:
`completeGraph (Fin 3)` and `⊥` are `K_3`-stable, whereas a `2`-edge path on `Fin 3` is not. -/
theorem exists_nontrivial_isBootstrapStable_and_not :
    Nontrivial (Fin 3) ∧
      (completeGraph (Fin 3)).IsBootstrapStable (completeGraph (Fin 3)) ∧
      (⊥ : SimpleGraph (Fin 3)).IsBootstrapStable (completeGraph (Fin 3)) ∧
      ∃ G : SimpleGraph (Fin 3), ¬ G.IsBootstrapStable (completeGraph (Fin 3)) :=
  ⟨inferInstance, IsBootstrapStable.top _, bootstrapStep_bot_fin3_K3,
    p3Fin3, not_isBootstrapStable_p3Fin3_K3⟩

/-- `[Nontrivial]` positive and negative witness for `SimpleGraph.bootstrapStep` and
`SimpleGraph.bootstrapTime` on `Fin 3`. -/
theorem exists_nontrivial_bootstrapStep_adj_and_not :
    Nontrivial (Fin 3) ∧
      (∃ G : SimpleGraph (Fin 3),
        (G.bootstrapStep (completeGraph (Fin 3))).Adj 1 2 ∧
        ¬ G.Adj 1 2 ∧
        G.bootstrapTime (completeGraph (Fin 3)) = 1) ∧
      ¬ ((⊥ : SimpleGraph (Fin 3)).bootstrapStep (completeGraph (Fin 3))).Adj 0 1 := by
  refine ⟨inferInstance, ⟨p3Fin3, ?_, by rw [p3Fin3_adj]; decide, le_antisymm ?_ ?_⟩, ?_⟩
  · rw [bootstrapStep_p3Fin3_K3]; decide
  · have h1 : p3Fin3.bootstrapIter (completeGraph (Fin 3)) 1 = ⊤ := by
      rw [bootstrapIter_succ, bootstrapIter_zero, bootstrapStep_p3Fin3_K3, completeGraph_eq_top]
    rw [bootstrapTime_le_iff]; conv_rhs => rw [bootstrapIter_succ, h1, bootstrapStep_top]
    exact h1
  · rw [Nat.succ_le_iff, Nat.pos_iff_ne_zero, ne_eq, bootstrapTime_eq_zero_iff]
    exact not_isBootstrapStable_p3Fin3_K3
  · rw [bootstrapStep_bot_fin3_K3]; simp

end Witnesses

end SimpleGraph
