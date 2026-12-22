module

public import PaperLib.Combinatorics.SimpleGraph.LocalAntimagic
public import PaperLib.Combinatorics.SimpleGraph.EdgeMagic.Basic
public import PaperLib.Combinatorics.StructuralDecomposition.Modular

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.IntervalCases

/-!
# Local Antimagic Total Labelings and Local Antimagic Total Chromatic Number

Reusable theory of total additive vertex weights, local antimagic total labelings, the local
antimagic total chromatic number $\chi_{\mathrm{lat}}(G)$, universal existence on finite simple
graphs, the join-with-$K_1$ bridge relating $\chi_{\mathrm{lat}}(G)$ and
$\chi_{\mathrm{la}}(G \bowtie K_1)$, and exact-value and sharpness witnesses on $K_1$, $P_2$,
$P_3$, and stars $K_{1, n}$ ($1 \le n$), built on `SimpleGraph`,
`SimpleGraph.IsBijectiveTotalLabeling`, and `SimpleGraph.join` under standard Lean axioms.




and.

## References

* Xue Yang, Hong Bian, Xueliang Li, Zhixia Yang, Haizheng Yu, *The local antimagic (total)
  chromatic numbers of firecracker graphs and edge-corona product graphs*, arXiv:2602.01562
  (2026) (source licensed under CC BY 4.0).
-/

public section
namespace SimpleGraph

section TotalWeights
variable {V W M : Type*} [AddCommMonoid M] {G : SimpleGraph V} {H : SimpleGraph W}

/-- The **induced total weight** of `v` under `f : V ⊕ G.edgeSet → M`. -/
noncomputable def inducedTotalWeight (G : SimpleGraph V) [Finite G.edgeSet]
    (f : V ⊕ G.edgeSet → M) (v : V) : M := f (Sum.inl v) + G.inducedWeight (f ∘ Sum.inr) v

lemma inducedTotalWeight_def (G : SimpleGraph V) [Finite G.edgeSet] (f : V ⊕ G.edgeSet → M) :
    G.inducedTotalWeight f = fun v ↦ f (Sum.inl v) + G.inducedWeight (f ∘ Sum.inr) v := by rfl

lemma inducedTotalWeight_apply (G : SimpleGraph V) [Finite G.edgeSet] (f : V ⊕ G.edgeSet → M)
    (v : V) : G.inducedTotalWeight f v = f (Sum.inl v) + G.inducedWeight (f ∘ Sum.inr) v := by rfl

/-- The zero total labeling induces total weight `0` at every vertex. -/
@[simp] lemma inducedTotalWeight_zero (G : SimpleGraph V) [Finite G.edgeSet] (v : V) :
    G.inducedTotalWeight (fun _ ↦ (0 : M)) v = 0 :=
  (inducedTotalWeight_apply G _ v).trans
    ((congrArg ((0 : M) + ·) (inducedWeight_zero G v)).trans (zero_add _))

/-- Induced total weights are additive in the total labeling. -/
lemma inducedTotalWeight_add (G : SimpleGraph V) [Finite G.edgeSet] (f g : V ⊕ G.edgeSet → M)
    (v : V) : G.inducedTotalWeight (fun x ↦ f x + g x) v =
      G.inducedTotalWeight f v + G.inducedTotalWeight g v := by
  simp only [inducedTotalWeight_apply]; exact (congrArg (f (Sum.inl v) + g (Sum.inl v) + ·)
    (inducedWeight_add G (f ∘ Sum.inr) (g ∘ Sum.inr) v)).trans (add_add_add_comm _ _ _ _)

/-- Incidence-finset formula for `G.inducedTotalWeight f v`. -/
theorem inducedTotalWeight_eq_add_sum_incidenceFinset [Finite G.edgeSet] (f : V ⊕ G.edgeSet → M)
    (v : V) [Fintype (G.incidenceSet v)] : G.inducedTotalWeight f v = f (Sum.inl v) +
      ∑ e ∈ (G.incidenceFinset v).attach,
        f (Sum.inr ⟨e.val, G.incidenceSet_subset v (G.mem_incidenceFinset.mp e.property)⟩) :=
  (inducedTotalWeight_apply G f v).trans
    (congrArg (f (Sum.inl v) + ·) (inducedWeight_eq_sum_incidenceFinset (f ∘ Sum.inr) v))

/-- Neighbor-finset formula for `G.inducedTotalWeight f v`. -/
theorem inducedTotalWeight_eq_add_sum_neighborFinset [Finite G.edgeSet] (f : V ⊕ G.edgeSet → M)
    (v : V) [Fintype (G.neighborSet v)] : G.inducedTotalWeight f v = f (Sum.inl v) +
      ∑ w ∈ (G.neighborFinset v).attach,
        f (Sum.inr ⟨s(v, w.val), G.mem_edgeSet.mpr
            ((mem_neighborFinset G v w.val).mp w.property)⟩) :=
  (inducedTotalWeight_apply G f v).trans
    (congrArg (f (Sum.inl v) + ·) (inducedWeight_eq_sum_neighborFinset (f ∘ Sum.inr) v))

/-- Leaf formula for `G.inducedTotalWeight f v`. -/
theorem inducedTotalWeight_of_isLeaf [Finite G.edgeSet] (f : V ⊕ G.edgeSet → M) {v w : V}
    (hv : G.IsLeaf v) (hvw : G.Adj v w) :
    G.inducedTotalWeight f v = f (Sum.inl v) + f (Sum.inr ⟨s(v, w), G.mem_edgeSet.mpr hvw⟩) :=
  (inducedTotalWeight_apply G f v).trans
    (congrArg (f (Sum.inl v) + ·) (inducedWeight_of_isLeaf (f ∘ Sum.inr) hv hvw))

/-- An isolated vertex has induced total weight equal to its vertex label `f (Sum.inl v)`. -/
lemma inducedTotalWeight_eq_of_forall_not_adj [Finite G.edgeSet] (f : V ⊕ G.edgeSet → M) {v : V}
    (hv : ∀ w, ¬ G.Adj v w) : G.inducedTotalWeight f v = f (Sum.inl v) :=
  (inducedTotalWeight_apply G f v).trans ((congrArg (f (Sum.inl v) + ·)
    (inducedWeight_eq_zero_of_forall_not_adj (f ∘ Sum.inr) hv)).trans (add_zero _))

/-- Graph isomorphisms preserve induced total weights under pullback. -/
theorem Iso.inducedTotalWeight_pullback [Finite G.edgeSet] [Finite H.edgeSet] (φ : G ≃g H)
    (f : W ⊕ H.edgeSet → M) (v : V) :
    G.inducedTotalWeight (f ∘ Sum.map φ φ.mapEdgeSet) v = H.inducedTotalWeight f (φ v) := by
  simp only [inducedTotalWeight_apply]; exact congrArg (f (Sum.inl (φ v)) + ·)
    (φ.inducedWeight_pullback (f ∘ Sum.inr : H.EdgeLabeling M) v)

/-- Weighted total handshaking lemma (general `AddCommMonoid`). -/
theorem sum_inducedTotalWeight_nsmul [Fintype V] [Fintype G.edgeSet] (f : V ⊕ G.edgeSet → M) :
    ∑ v : V, G.inducedTotalWeight f v =
      ∑ v : V, f (Sum.inl v) + 2 • ∑ e : G.edgeSet, f (Sum.inr e) := by
  simp only [inducedTotalWeight_apply, Finset.sum_add_distrib]; exact congrArg
    (∑ v : V, f (Sum.inl v) + ·) (sum_inducedWeight_nsmul (f ∘ Sum.inr : G.EdgeLabeling M))

/-- Weighted total handshaking lemma (`ℕ`). -/
theorem sum_inducedTotalWeight [Fintype V] [Fintype G.edgeSet] (f : V ⊕ G.edgeSet → ℕ) :
    ∑ v : V, G.inducedTotalWeight f v =
      ∑ v : V, f (Sum.inl v) + 2 * ∑ e : G.edgeSet, f (Sum.inr e) := by
  simpa [two_nsmul, two_mul] using sum_inducedTotalWeight_nsmul (G := G) f

/-- Weighted total handshaking lemma via the total sum over `V ⊕ G.edgeSet`. -/
theorem sum_inducedTotalWeight_eq_sum_add [Fintype V] [Fintype G.edgeSet]
    (f : V ⊕ G.edgeSet → ℕ) : ∑ v : V, G.inducedTotalWeight f v =
      ∑ x : V ⊕ G.edgeSet, f x + ∑ e : G.edgeSet, f (Sum.inr e) := by
  rw [sum_inducedTotalWeight, Fintype.sum_sum_type]; omega

/-- The **total weight set** (realized induced total vertex weights) of `f`. -/
noncomputable def totalWeightSet (G : SimpleGraph V) [Finite G.edgeSet]
    (f : V ⊕ G.edgeSet → M) : Set M := Set.range (G.inducedTotalWeight f)

lemma totalWeightSet_def (G : SimpleGraph V) [Finite G.edgeSet] (f : V ⊕ G.edgeSet → M) :
    G.totalWeightSet f = Set.range (G.inducedTotalWeight f) := by rfl

@[simp, grind =] lemma mem_totalWeightSet_iff [Finite G.edgeSet] {f : V ⊕ G.edgeSet → M} {c : M} :
    c ∈ G.totalWeightSet f ↔ ∃ v : V, G.inducedTotalWeight f v = c := by rfl

/-- On a finite vertex set, `(G.totalWeightSet f).ncard ≤ Nat.card V`. -/
theorem totalWeightSet_ncard_le_natCard [Finite V] [Finite G.edgeSet] (f : V ⊕ G.edgeSet → M) :
    (G.totalWeightSet f).ncard ≤ Nat.card V := by
  rw [totalWeightSet_def, ← Set.image_univ]
  exact (Set.ncard_image_le (Set.toFinite _)).trans (by rw [Set.ncard_univ])

/-- Graph isomorphisms preserve the realized total weight set under pullback. -/
theorem Iso.totalWeightSet_pullback [Finite G.edgeSet] [Finite H.edgeSet] (φ : G ≃g H)
    (f : W ⊕ H.edgeSet → M) :
    G.totalWeightSet (f ∘ Sum.map φ φ.mapEdgeSet) = H.totalWeightSet f := by
  ext c; simp only [mem_totalWeightSet_iff]
  exact ⟨fun ⟨v, hv⟩ ↦ ⟨φ v, (φ.inducedTotalWeight_pullback f v).symm.trans hv⟩,
    fun ⟨w, hw⟩ ↦ ⟨φ.symm w, by rw [φ.inducedTotalWeight_pullback, φ.apply_symm_apply, hw]⟩⟩
end TotalWeights

section LocalAntimagicTotalDefs
variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- A total labeling `f : V ⊕ G.edgeSet → ℕ` is **local antimagic total** if it bijects
`V ⊕ G.edgeSet` onto `{1, ..., |V| + |E(G)|}` and separates adjacent vertex weights. -/
def IsLocalAntimagicTotalLabeling (G : SimpleGraph V) [Finite V] [Finite G.edgeSet]
    (f : V ⊕ G.edgeSet → ℕ) : Prop :=
  G.IsBijectiveTotalLabeling f ∧
    ∀ ⦃u v : V⦄, G.Adj u v → G.inducedTotalWeight f u ≠ G.inducedTotalWeight f v

lemma isLocalAntimagicTotalLabeling_def (G : SimpleGraph V) [Finite V] [Finite G.edgeSet]
    (f : V ⊕ G.edgeSet → ℕ) : G.IsLocalAntimagicTotalLabeling f = (G.IsBijectiveTotalLabeling f ∧
      ∀ ⦃u v : V⦄, G.Adj u v → G.inducedTotalWeight f u ≠ G.inducedTotalWeight f v) := by rfl

@[simp, grind =] lemma isLocalAntimagicTotalLabeling_iff [Finite V] [Finite G.edgeSet]
    {f : V ⊕ G.edgeSet → ℕ} : G.IsLocalAntimagicTotalLabeling f ↔ G.IsBijectiveTotalLabeling f ∧
      ∀ ⦃u v : V⦄, G.Adj u v → G.inducedTotalWeight f u ≠ G.inducedTotalWeight f v := by rfl

lemma IsLocalAntimagicTotalLabeling.isBijectiveTotalLabeling [Finite V] [Finite G.edgeSet]
    {f : V ⊕ G.edgeSet → ℕ} (hf : G.IsLocalAntimagicTotalLabeling f) :
    G.IsBijectiveTotalLabeling f := hf.1

lemma IsLocalAntimagicTotalLabeling.inducedTotalWeight_ne [Finite V] [Finite G.edgeSet]
    {f : V ⊕ G.edgeSet → ℕ} (hf : G.IsLocalAntimagicTotalLabeling f) {u v : V} (h : G.Adj u v) :
    G.inducedTotalWeight f u ≠ G.inducedTotalWeight f v := hf.2 h

/-- The proper vertex `ℕ`-coloring induced by a local antimagic total labeling. -/
noncomputable def IsLocalAntimagicTotalLabeling.toColoring [Finite V] [Finite G.edgeSet]
    {f : V ⊕ G.edgeSet → ℕ} (hf : G.IsLocalAntimagicTotalLabeling f) : G.Coloring ℕ :=
  Coloring.mk (G.inducedTotalWeight f) fun h ↦ hf.2 h

@[simp] lemma IsLocalAntimagicTotalLabeling.toColoring_apply [Finite V] [Finite G.edgeSet]
    {f : V ⊕ G.edgeSet → ℕ} (hf : G.IsLocalAntimagicTotalLabeling f) (v : V) :
    hf.toColoring v = G.inducedTotalWeight f v := by rfl

/-- Graph isomorphisms preserve local antimagic total labelings under pullback. -/
theorem Iso.isLocalAntimagicTotalLabeling_pullback_iff [Finite V] [Finite G.edgeSet]
    [Finite W] [Finite H.edgeSet] (φ : G ≃g H) (f : W ⊕ H.edgeSet → ℕ) :
    G.IsLocalAntimagicTotalLabeling (f ∘ Sum.map φ φ.mapEdgeSet) ↔
      H.IsLocalAntimagicTotalLabeling f := by
  simp only [isLocalAntimagicTotalLabeling_iff]
  refine and_congr (φ.isBijectiveTotalLabeling_pullback_iff f)
    ⟨fun h x y hxy ↦ ?_, fun h u v huv ↦ ?_⟩
  · have := h (φ.symm.map_adj_iff.mpr hxy)
    rwa [φ.inducedTotalWeight_pullback, φ.inducedTotalWeight_pullback,
      φ.apply_symm_apply, φ.apply_symm_apply] at this
  · rw [φ.inducedTotalWeight_pullback, φ.inducedTotalWeight_pullback]
    exact h (φ.map_adj_iff.mpr huv)

/-- A finite simple graph `G` is **local antimagic total** if it admits such a labeling. -/
def IsLocalAntimagicTotal (G : SimpleGraph V) [Finite V] [Finite G.edgeSet] : Prop :=
  ∃ f : V ⊕ G.edgeSet → ℕ, G.IsLocalAntimagicTotalLabeling f

lemma isLocalAntimagicTotal_def (G : SimpleGraph V) [Finite V] [Finite G.edgeSet] :
    G.IsLocalAntimagicTotal = ∃ f : V ⊕ G.edgeSet → ℕ, G.IsLocalAntimagicTotalLabeling f := by rfl

@[simp, grind =] lemma isLocalAntimagicTotal_iff [Finite V] [Finite G.edgeSet] :
    G.IsLocalAntimagicTotal ↔ ∃ f : V ⊕ G.edgeSet → ℕ, G.IsLocalAntimagicTotalLabeling f := by rfl

/-- Graph isomorphisms preserve `SimpleGraph.IsLocalAntimagicTotal`. -/
theorem Iso.isLocalAntimagicTotal_iff [Finite V] [Finite G.edgeSet] [Finite W] [Finite H.edgeSet]
    (φ : G ≃g H) : G.IsLocalAntimagicTotal ↔ H.IsLocalAntimagicTotal := by
  simp only [SimpleGraph.isLocalAntimagicTotal_iff]
  exact ⟨fun ⟨f, hf⟩ ↦ ⟨f ∘ Sum.map φ.symm φ.mapEdgeSet.symm,
      (φ.symm.isLocalAntimagicTotalLabeling_pullback_iff f).mpr hf⟩,
    fun ⟨f, hf⟩ ↦ ⟨f ∘ Sum.map φ φ.mapEdgeSet,
      (φ.isLocalAntimagicTotalLabeling_pullback_iff f).mpr hf⟩⟩

/-- The **local antimagic total chromatic number**
$\chi_{\mathrm{lat}}(G) \in \mathbb{N} \cup \{\infty\}$. -/
noncomputable def localAntimagicTotalChromaticNumber (G : SimpleGraph V)
    [Finite V] [Finite G.edgeSet] : ℕ∞ :=
  ⨅ f : {f : V ⊕ G.edgeSet → ℕ // G.IsLocalAntimagicTotalLabeling f},
    ((G.totalWeightSet f.val).ncard : ℕ∞)

lemma localAntimagicTotalChromaticNumber_def (G : SimpleGraph V) [Finite V] [Finite G.edgeSet] :
    G.localAntimagicTotalChromaticNumber =
      ⨅ f : {f : V ⊕ G.edgeSet → ℕ // G.IsLocalAntimagicTotalLabeling f},
        ((G.totalWeightSet f.val).ncard : ℕ∞) := by rfl

/-- Any local antimagic total labeling `f` bounds `G.localAntimagicTotalChromaticNumber` above. -/
theorem localAntimagicTotalChromaticNumber_le_of_isLocalAntimagicTotalLabeling
    [Finite V] [Finite G.edgeSet] {f : V ⊕ G.edgeSet → ℕ} (hf : G.IsLocalAntimagicTotalLabeling f) :
    G.localAntimagicTotalChromaticNumber ≤ ((G.totalWeightSet f).ncard : ℕ∞) := by
  rw [localAntimagicTotalChromaticNumber_def]
  exact iInf_le (fun g : {g : V ⊕ G.edgeSet → ℕ // G.IsLocalAntimagicTotalLabeling g} ↦
    ((G.totalWeightSet g.val).ncard : ℕ∞)) ⟨f, hf⟩

/-- Lower-bound characterization of `G.localAntimagicTotalChromaticNumber`. -/
theorem le_localAntimagicTotalChromaticNumber_iff [Finite V] [Finite G.edgeSet] {k : ℕ∞} :
    k ≤ G.localAntimagicTotalChromaticNumber ↔ ∀ f : V ⊕ G.edgeSet → ℕ,
      G.IsLocalAntimagicTotalLabeling f → k ≤ ((G.totalWeightSet f).ncard : ℕ∞) := by
  rw [localAntimagicTotalChromaticNumber_def, le_iInf_iff]
  exact ⟨fun h f hf ↦ h ⟨f, hf⟩, fun h ⟨f, hf⟩ ↦ h f hf⟩

/-- `G.localAntimagicTotalChromaticNumber = ⊤` iff `G` admits no local antimagic total labeling. -/
theorem localAntimagicTotalChromaticNumber_eq_top_iff [Finite V] [Finite G.edgeSet] :
    G.localAntimagicTotalChromaticNumber = ⊤ ↔ ¬ G.IsLocalAntimagicTotal := by
  rw [isLocalAntimagicTotal_iff]; refine ⟨fun h ⟨f, hf⟩ ↦ ?_, fun h ↦ ?_⟩
  · have hle := localAntimagicTotalChromaticNumber_le_of_isLocalAntimagicTotalLabeling hf
    rw [h] at hle; exact not_lt.mpr hle (ENat.natCast_lt_top _)
  · rw [eq_top_iff, le_localAntimagicTotalChromaticNumber_iff]; exact fun f hf ↦ absurd ⟨f, hf⟩ h

/-- `G.localAntimagicTotalChromaticNumber < ⊤` iff `G` admits a local antimagic total labeling. -/
theorem localAntimagicTotalChromaticNumber_lt_top_iff [Finite V] [Finite G.edgeSet] :
    G.localAntimagicTotalChromaticNumber < ⊤ ↔ G.IsLocalAntimagicTotal := by
  rw [lt_top_iff_ne_top, ne_eq, localAntimagicTotalChromaticNumber_eq_top_iff, not_not]

/-- Every local antimagic total graph admits an optimal labeling attaining `χ_{lat}(G)`. -/
theorem IsLocalAntimagicTotal.exists_isLocalAntimagicTotalLabeling_ncard_eq
    [Finite V] [Finite G.edgeSet] (h : G.IsLocalAntimagicTotal) :
    ∃ f : V ⊕ G.edgeSet → ℕ, G.IsLocalAntimagicTotalLabeling f ∧
      ((G.totalWeightSet f).ncard : ℕ∞) = G.localAntimagicTotalChromaticNumber := by
  let S := {n | ∃ f : V ⊕ G.edgeSet → ℕ,
    G.IsLocalAntimagicTotalLabeling f ∧ (G.totalWeightSet f).ncard = n}
  obtain ⟨f, hf, hcard⟩ := Nat.sInf_mem
    (let ⟨f, hf⟩ := isLocalAntimagicTotal_iff.mp h; ⟨_, f, hf, rfl⟩ : S.Nonempty)
  refine ⟨f, hf, le_antisymm ?_
    (localAntimagicTotalChromaticNumber_le_of_isLocalAntimagicTotalLabeling hf)⟩
  rw [hcard, le_localAntimagicTotalChromaticNumber_iff]
  exact fun g hg ↦ Nat.cast_le.mpr (Nat.sInf_le ⟨g, hg, rfl⟩)

/-- If `G.IsLocalAntimagicTotal`, then `G.localAntimagicTotalChromaticNumber ≤ Nat.card V`. -/
theorem IsLocalAntimagicTotal.localAntimagicTotalChromaticNumber_le_natCard
    [Finite V] [Finite G.edgeSet] (h : G.IsLocalAntimagicTotal) :
    G.localAntimagicTotalChromaticNumber ≤ (Nat.card V : ℕ∞) :=
  let ⟨f, hf⟩ := isLocalAntimagicTotal_iff.mp h
  (localAntimagicTotalChromaticNumber_le_of_isLocalAntimagicTotalLabeling hf).trans
    (Nat.cast_le.mpr (totalWeightSet_ncard_le_natCard f))

/-- On a finite graph, `χ(G) ≤ χ_{lat}(G)`. -/
theorem chromaticNumber_le_localAntimagicTotalChromaticNumber [Finite V] [Finite G.edgeSet] :
    G.chromaticNumber ≤ G.localAntimagicTotalChromaticNumber := by
  rw [le_localAntimagicTotalChromaticNumber_iff]; intro f hf
  have hfin : (G.totalWeightSet f).Finite := by rw [totalWeightSet_def]; exact Set.finite_range _
  have : Finite (G.totalWeightSet f : Set ℕ) := hfin.to_subtype
  let e : (G.totalWeightSet f : Set ℕ) ≃ Fin (G.totalWeightSet f).ncard :=
    Finite.equivFinOfCardEq (Nat.card_coe_set_eq _)
  exact Colorable.chromaticNumber_le ⟨Coloring.mk
    (fun v ↦ e ⟨G.inducedTotalWeight f v, mem_totalWeightSet_iff.mpr ⟨v, rfl⟩⟩) fun huv ↦
    e.injective.ne (fun h ↦ hf.inducedTotalWeight_ne huv (congrArg Subtype.val h))⟩

/-- Graph isomorphisms preserve `localAntimagicTotalChromaticNumber`. -/
theorem Iso.localAntimagicTotalChromaticNumber_eq
    [Finite V] [Finite G.edgeSet] [Finite W] [Finite H.edgeSet] (φ : G ≃g H) :
    G.localAntimagicTotalChromaticNumber = H.localAntimagicTotalChromaticNumber := by
  refine le_antisymm ?_ ?_ <;> rw [le_localAntimagicTotalChromaticNumber_iff] <;> intro f hf
  · rw [← φ.totalWeightSet_pullback f]
    exact localAntimagicTotalChromaticNumber_le_of_isLocalAntimagicTotalLabeling
      ((φ.isLocalAntimagicTotalLabeling_pullback_iff f).mpr hf)
  · rw [← φ.symm.totalWeightSet_pullback f]
    exact localAntimagicTotalChromaticNumber_le_of_isLocalAntimagicTotalLabeling
      ((φ.symm.isLocalAntimagicTotalLabeling_pullback_iff f).mpr hf)

/-- On an empty vertex type, `G.localAntimagicTotalChromaticNumber = 0`. -/
theorem localAntimagicTotalChromaticNumber_eq_zero_of_isEmpty
    [IsEmpty V] [Finite V] [Finite G.edgeSet] : G.localAntimagicTotalChromaticNumber = 0 := by
  have : IsEmpty (V ⊕ G.edgeSet) := ⟨fun x ↦ match x with
    | .inl v => isEmptyElim v
    | .inr ⟨e, _⟩ => by induction e using Sym2.ind with | _ u _ => exact isEmptyElim u⟩
  have hf : G.IsLocalAntimagicTotalLabeling isEmptyElim := by
    rw [isLocalAntimagicTotalLabeling_iff, isBijectiveTotalLabeling_iff]
    refine ⟨⟨fun x _ ↦ isEmptyElim x, fun x _ ↦ isEmptyElim x, fun k hk ↦ ?_⟩,
      fun u _ ↦ isEmptyElim u⟩
    have hE : G.edgeSet.ncard = 0 := by rw [← Nat.card_coe_set_eq]; exact Nat.card_of_isEmpty
    rw [Nat.card_of_isEmpty, hE] at hk; exact absurd hk.1 (by have := hk.2; omega)
  have hle := localAntimagicTotalChromaticNumber_le_of_isLocalAntimagicTotalLabeling hf
  rw [show G.totalWeightSet (isEmptyElim : V ⊕ G.edgeSet → ℕ) = ∅ from by
    ext c; simp [mem_totalWeightSet_iff], Set.ncard_empty] at hle
  exact le_antisymm (by simpa using hle) zero_le

/-- On any nonempty finite graph, `1 ≤ G.localAntimagicTotalChromaticNumber`. -/
theorem one_le_localAntimagicTotalChromaticNumber_of_nonempty
    [Nonempty V] [Finite V] [Finite G.edgeSet] : 1 ≤ G.localAntimagicTotalChromaticNumber := by
  rw [le_localAntimagicTotalChromaticNumber_iff]; intro f _; obtain ⟨v⟩ := ‹Nonempty V›
  rw [totalWeightSet_def]
  exact Nat.cast_le.mpr
    ((Set.ncard_pos (Set.finite_range _)).mpr ⟨G.inducedTotalWeight f v, v, rfl⟩)

/-- Any finite graph with at least one edge has `2 ≤ G.localAntimagicTotalChromaticNumber`. -/
theorem two_le_localAntimagicTotalChromaticNumber_of_edgeSet_nonempty
    [Finite V] [Finite G.edgeSet] (hne : G.edgeSet.Nonempty) :
    2 ≤ G.localAntimagicTotalChromaticNumber := by
  rw [le_localAntimagicTotalChromaticNumber_iff]; intro f hf
  obtain ⟨e, he⟩ := hne; induction e using Sym2.ind with | _ u v =>
    have hsub : {G.inducedTotalWeight f u, G.inducedTotalWeight f v} ⊆ G.totalWeightSet f := by
      rintro c (rfl | rfl) <;> rw [mem_totalWeightSet_iff] <;> [exact ⟨u, rfl⟩; exact ⟨v, rfl⟩]
    have hfin : (G.totalWeightSet f).Finite := by rw [totalWeightSet_def]; exact Set.finite_range _
    have hcard := Set.ncard_le_ncard hsub hfin
    rw [Set.ncard_pair (hf.inducedTotalWeight_ne (G.mem_edgeSet.mp he))] at hcard
    exact Nat.cast_le.mpr hcard

private lemma bijOn_Icc_of_inv {α : Type*} {n : ℕ} (f : α → ℕ) (g : ℕ → α)
    (hf : ∀ x, 1 ≤ f x ∧ f x ≤ n) (hl : ∀ x, g (f x) = x) (hr : ∀ k ∈ Set.Icc 1 n, f (g k) = k) :
    Set.BijOn f Set.univ (Set.Icc 1 n) :=
  ⟨fun x _ ↦ hf x, fun _ _ _ _ h ↦ by simpa [hl] using congrArg g h,
    fun k hk ↦ ⟨g k, Set.mem_univ _, hr k hk⟩⟩

/-- **Universal existence theorem**: every finite simple graph admits a local antimagic total
labeling (inducing pairwise distinct total weights across all vertices). -/
theorem isLocalAntimagicTotal (G : SimpleGraph V) [Finite V] [Finite G.edgeSet] :
    G.IsLocalAntimagicTotal := by
  classical
  let _ : Fintype V := Fintype.ofFinite V; let _ : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  set p : ℕ := Nat.card V; set q : ℕ := G.edgeSet.ncard
  let eE : G.edgeSet ≃ Fin q :=
    Fintype.equivFinOfCardEq (by rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq])
  let fE : G.EdgeLabeling ℕ := fun e ↦ (eE e).val + 1
  let eV₀ : Fin p ≃ V := (Fintype.equivFinOfCardEq Nat.card_eq_fintype_card.symm).symm
  let eV : Fin p ≃ V := (Tuple.sort fun i : Fin p ↦ G.inducedWeight fE (eV₀ i)).trans eV₀
  have hmono : Monotone fun i : Fin p ↦ G.inducedWeight fE (eV i) :=
    Tuple.monotone_sort fun i : Fin p ↦ G.inducedWeight fE (eV₀ i)
  let f : V ⊕ G.edgeSet → ℕ := Sum.elim (fun v ↦ q + (eV.symm v).val + 1) fE
  have hbij : G.IsBijectiveTotalLabeling f := by
    rw [isBijectiveTotalLabeling_iff]
    refine ⟨fun x _ ↦ ?_, fun x₁ _ x₂ _ hx ↦ ?_, fun k ⟨hk1, hkpq⟩ ↦ ?_⟩
    · rcases x with v | e <;> [have := (eV.symm v).isLt; have := (eE e).isLt] <;>
        [change 1 ≤ q + _ + 1 ∧ q + _ + 1 ≤ p + q;
         change 1 ≤ (eE e).val + 1 ∧ (eE e).val + 1 ≤ p + q] <;> omega
    · rcases x₁ with v₁ | e₁ <;> rcases x₂ with v₂ | e₂
      · exact congrArg Sum.inl (eV.symm.injective (Fin.ext (by
          change q + (eV.symm v₁).val + 1 = q + (eV.symm v₂).val + 1 at hx; omega)))
      · have := (eE e₂).isLt; change q + _ + 1 = (eE e₂).val + 1 at hx; omega
      · have := (eE e₁).isLt; change (eE e₁).val + 1 = q + _ + 1 at hx; omega
      · exact congrArg Sum.inr (eE.injective (Fin.ext (by
          change (eE e₁).val + 1 = (eE e₂).val + 1 at hx; omega)))
    · by_cases hkq : k ≤ q
      · refine ⟨Sum.inr (eE.symm ⟨k - 1, by omega⟩), Set.mem_univ _, ?_⟩
        change (eE (eE.symm _)).val + 1 = k; rw [eE.apply_symm_apply]; dsimp only; omega
      · refine ⟨Sum.inl (eV ⟨k - q - 1, by omega⟩), Set.mem_univ _, ?_⟩
        change q + (eV.symm (eV _)).val + 1 = k; rw [eV.symm_apply_apply]; dsimp only; omega
  rw [isLocalAntimagicTotal_iff]; refine ⟨f, isLocalAntimagicTotalLabeling_iff.mpr ⟨hbij, ?_⟩⟩
  intro u v huv heq; let i : Fin p := eV.symm u; let j : Fin p := eV.symm v
  have hij : i ≠ j := eV.symm.injective.ne (G.ne_of_adj huv)
  have heq' : q + i.val + 1 + G.inducedWeight fE (eV i) =
      q + j.val + 1 + G.inducedWeight fE (eV j) := by
    rw [inducedTotalWeight_apply, inducedTotalWeight_apply] at heq
    have hw1 : G.inducedWeight (f ∘ Sum.inr : G.EdgeLabeling ℕ) u = G.inducedWeight fE (eV i) := by
      rw [← eV.apply_symm_apply u]; rfl
    have hw2 : G.inducedWeight (f ∘ Sum.inr : G.EdgeLabeling ℕ) v = G.inducedWeight fE (eV j) := by
      rw [← eV.apply_symm_apply v]; rfl
    exact (show q + i.val + 1 + G.inducedWeight fE (eV i) =
        f (Sum.inl u) + G.inducedWeight (f ∘ Sum.inr) u from congrArg (_ + ·) hw1.symm).trans
      (heq.trans (congrArg (_ + ·) hw2))
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt <;>
    [have := hmono (le_of_lt (Fin.lt_def.mpr hlt));
     have := hmono (le_of_lt (Fin.lt_def.mpr hgt))] <;>
    [have : G.inducedWeight fE (eV i) ≤ G.inducedWeight fE (eV j) := this;
     have : G.inducedWeight fE (eV j) ≤ G.inducedWeight fE (eV i) := this] <;> omega

/-- Every finite simple graph has finite local antimagic total chromatic number. -/
theorem localAntimagicTotalChromaticNumber_lt_top (G : SimpleGraph V)
    [Finite V] [Finite G.edgeSet] : G.localAntimagicTotalChromaticNumber < ⊤ :=
  localAntimagicTotalChromaticNumber_lt_top_iff.mpr G.isLocalAntimagicTotal

/-- Every finite simple graph satisfies `χ_{lat}(G) ≤ Nat.card V`. -/
theorem localAntimagicTotalChromaticNumber_le_natCard (G : SimpleGraph V)
    [Finite V] [Finite G.edgeSet] : G.localAntimagicTotalChromaticNumber ≤ (Nat.card V : ℕ∞) :=
  G.isLocalAntimagicTotal.localAntimagicTotalChromaticNumber_le_natCard
end LocalAntimagicTotalDefs

section JoinWithK1Bridge
variable {V M : Type*} {G : SimpleGraph V}

/-- Canonical bijection between `V ⊕ G.edgeSet` and `(G.join (⊤ : SimpleGraph Unit)).edgeSet`. -/
noncomputable def joinTopUnitEdgeEquiv (G : SimpleGraph V) :
    V ⊕ G.edgeSet ≃ (G.join (⊤ : SimpleGraph Unit)).edgeSet :=
  Equiv.ofBijective (fun x ↦ match x with
    | .inl v => ⟨s(Sum.inl v, Sum.inr ()),
        (G.join (⊤ : SimpleGraph Unit)).mem_edgeSet.mpr (join_adj_inl_inr v ())⟩
    | .inr ⟨e, he⟩ => ⟨e.map Sum.inl, by
        induction e using Sym2.ind with | _ u w =>
          exact (G.join (⊤ : SimpleGraph Unit)).mem_edgeSet.mpr
            (join_adj_inl.mpr (G.mem_edgeSet.mp he))⟩) <| by
    refine ⟨fun a b hab ↦ ?_, fun ⟨e', he'⟩ ↦ ?_⟩
    · rcases a with v₁ | ⟨e₁, _⟩ <;> rcases b with v₂ | ⟨e₂, _⟩
      · rcases Sym2.eq_iff.mp (congrArg Subtype.val hab) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
          [exact congrArg Sum.inl (Sum.inl.inj h1); exact absurd h1 Sum.inl_ne_inr]
      · exfalso; induction e₂ using Sym2.ind with | _ u w =>
          rcases Sym2.eq_iff.mp (congrArg Subtype.val hab) with ⟨_, h2⟩ | ⟨_, h2⟩ <;>
            exact absurd h2 Sum.inr_ne_inl
      · exfalso; induction e₁ using Sym2.ind with | _ u w =>
          rcases Sym2.eq_iff.mp (congrArg Subtype.val hab) with ⟨_, h2⟩ | ⟨h1, _⟩ <;>
            [exact absurd h2 Sum.inl_ne_inr; exact absurd h1 Sum.inl_ne_inr]
      · exact congrArg Sum.inr (Subtype.ext
          (Sym2.map.injective Sum.inl_injective (congrArg Subtype.val hab)))
    · induction e' using Sym2.ind with | _ x y =>
        have hadj := (G.join (⊤ : SimpleGraph Unit)).mem_edgeSet.mp he'
        rcases x with u | ⟨⟩ <;> rcases y with w | ⟨⟩ <;>
          [exact ⟨.inr ⟨s(u, w), G.mem_edgeSet.mpr (join_adj_inl.mp hadj)⟩, rfl⟩;
           exact ⟨.inl u, rfl⟩; exact ⟨.inl w, Subtype.ext Sym2.eq_swap⟩;
           exact absurd hadj (by simp)]

/-- The edge count of `G.join (⊤ : SimpleGraph Unit)` equals `Nat.card V + G.edgeSet.ncard`. -/
theorem ncard_edgeSet_join_top_unit (G : SimpleGraph V) [Finite V] [Finite G.edgeSet] :
    (G.join (⊤ : SimpleGraph Unit)).edgeSet.ncard = Nat.card V + G.edgeSet.ncard := by
  rw [← Nat.card_coe_set_eq, Nat.card_congr (joinTopUnitEdgeEquiv G).symm,
    Nat.card_sum, Nat.card_coe_set_eq]

/-- Transferring `f : V ⊕ G.edgeSet → M` onto the edges of `G.join (⊤ : SimpleGraph Unit)`. -/
noncomputable def joinTopUnitEdgeLabeling (G : SimpleGraph V) (f : V ⊕ G.edgeSet → M) :
    (G.join (⊤ : SimpleGraph Unit)).EdgeLabeling M := f ∘ (joinTopUnitEdgeEquiv G).symm

lemma joinTopUnitEdgeLabeling_def (G : SimpleGraph V) (f : V ⊕ G.edgeSet → M) :
    G.joinTopUnitEdgeLabeling f = f ∘ (joinTopUnitEdgeEquiv G).symm := by rfl

@[simp] lemma joinTopUnitEdgeLabeling_inl (G : SimpleGraph V) (f : V ⊕ G.edgeSet → M) (v : V)
    (h : s(Sum.inl v, Sum.inr ()) ∈ (G.join (⊤ : SimpleGraph Unit)).edgeSet) :
    G.joinTopUnitEdgeLabeling f ⟨s(Sum.inl v, Sum.inr ()), h⟩ = f (Sum.inl v) := by
  rw [joinTopUnitEdgeLabeling_def]; change f ((joinTopUnitEdgeEquiv G).symm _) = f (Sum.inl v)
  exact congrArg f ((joinTopUnitEdgeEquiv G).symm_apply_eq.mpr (by rw [joinTopUnitEdgeEquiv]; rfl))

@[simp] lemma joinTopUnitEdgeLabeling_inr (G : SimpleGraph V) (f : V ⊕ G.edgeSet → M) {u w : V}
    (h : G.Adj u w) (h' : s(Sum.inl u, Sum.inl w) ∈ (G.join (⊤ : SimpleGraph Unit)).edgeSet) :
    G.joinTopUnitEdgeLabeling f ⟨s(Sum.inl u, Sum.inl w), h'⟩ =
      f (Sum.inr ⟨s(u, w), G.mem_edgeSet.mpr h⟩) := by
  rw [joinTopUnitEdgeLabeling_def]; change f ((joinTopUnitEdgeEquiv G).symm _) = _
  exact congrArg f ((joinTopUnitEdgeEquiv G).symm_apply_eq.mpr (by rw [joinTopUnitEdgeEquiv]; rfl))

private lemma joinTopUnitEdgeLabeling_comp_equiv (G : SimpleGraph V)
    (g : (G.join (⊤ : SimpleGraph Unit)).EdgeLabeling M) :
    G.joinTopUnitEdgeLabeling (fun x ↦ g (joinTopUnitEdgeEquiv G x)) = g := by
  funext e; rw [joinTopUnitEdgeLabeling_def]
  change g (joinTopUnitEdgeEquiv G ((joinTopUnitEdgeEquiv G).symm e)) = g e
  rw [Equiv.apply_symm_apply]

/-- `G.joinTopUnitEdgeLabeling f` is bijective iff `f` is a bijective total labeling of `G`. -/
theorem isBijectiveEdgeLabeling_joinTopUnitEdgeLabeling_iff
    [Finite V] [Finite G.edgeSet] (f : V ⊕ G.edgeSet → ℕ) :
    (G.join (⊤ : SimpleGraph Unit)).IsBijectiveEdgeLabeling (G.joinTopUnitEdgeLabeling f) ↔
      G.IsBijectiveTotalLabeling f := by
  rw [isBijectiveEdgeLabeling_iff, isBijectiveTotalLabeling_iff, ncard_edgeSet_join_top_unit,
    joinTopUnitEdgeLabeling_def]
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp (joinTopUnitEdgeEquiv G).symm.bijective.bijOn_univ⟩
  have h' := h.comp (joinTopUnitEdgeEquiv G).bijective.bijOn_univ
  rwa [show (f ∘ (joinTopUnitEdgeEquiv G).symm) ∘ joinTopUnitEdgeEquiv G = f from
    funext fun x ↦ congrArg f ((joinTopUnitEdgeEquiv G).symm_apply_apply x)] at h'

/-- Under `G.joinTopUnitEdgeLabeling f`, `Sum.inl v` has induced weight
`G.inducedTotalWeight f v`. -/
theorem inducedWeight_joinTopUnitEdgeLabeling_inl [AddCommMonoid M]
    [Finite V] [Finite G.edgeSet] (f : V ⊕ G.edgeSet → M) (v : V) :
    (G.join (⊤ : SimpleGraph Unit)).inducedWeight (G.joinTopUnitEdgeLabeling f) (Sum.inl v) =
      G.inducedTotalWeight f v := by
  classical
  let _ : Fintype V := Fintype.ofFinite V; let H := G.join (⊤ : SimpleGraph Unit)
  rw [inducedWeight_eq_sum_neighborFinset, inducedTotalWeight_eq_add_sum_neighborFinset]
  let w₀ : ↥(H.neighborFinset (Sum.inl v)) := ⟨Sum.inr (),
    (mem_neighborFinset H (Sum.inl v) (Sum.inr ())).mpr (join_adj_inl_inr v ())⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_attach _ w₀),
    joinTopUnitEdgeLabeling_inl G f v _]; congr 1
  refine (Finset.sum_bij (fun w _ ↦ (⟨Sum.inl w.val, (mem_neighborFinset H _ _).mpr
      (join_adj_inl.mpr ((mem_neighborFinset G v w.val).mp w.property))⟩ :
        ↥(H.neighborFinset (Sum.inl v))))
    (fun w _ ↦ Finset.mem_erase.mpr ⟨fun h ↦ Sum.inl_ne_inr (congrArg Subtype.val h),
      Finset.mem_attach _ _⟩)
    (fun _ _ _ _ h ↦ Subtype.ext (Sum.inl.inj (congrArg Subtype.val h)))
    (fun y hy ↦ by
      have hadj := (mem_neighborFinset H (Sum.inl v) y.val).mp y.property
      rcases hyval : y.val with w | ⟨⟩ <;>
        [exact ⟨⟨w, (mem_neighborFinset G v w).mpr (join_adj_inl.mp (hyval ▸ hadj))⟩,
           Finset.mem_attach _ _, Subtype.ext hyval.symm⟩;
         exact absurd (Subtype.ext hyval) (Finset.ne_of_mem_erase hy)])
    (fun w _ ↦ (joinTopUnitEdgeLabeling_inr G f
      ((mem_neighborFinset G v w.val).mp w.property) _).symm)).symm

/-- Under `G.joinTopUnitEdgeLabeling f`, `Sum.inr ()` has induced weight `∑ v, f (.inl v)`. -/
theorem inducedWeight_joinTopUnitEdgeLabeling_inr [AddCommMonoid M] [Fintype V]
    (f : V ⊕ G.edgeSet → M) :
    (G.join (⊤ : SimpleGraph Unit)).inducedWeight (G.joinTopUnitEdgeLabeling f) (Sum.inr ()) =
      ∑ v : V, f (Sum.inl v) := by
  classical
  let H := G.join (⊤ : SimpleGraph Unit); rw [inducedWeight_eq_sum_neighborFinset]
  refine (Finset.sum_bij (fun v _ ↦ (⟨Sum.inl v, (mem_neighborFinset H (Sum.inr ()) _).mpr
      (join_adj_inl_inr v ()).symm⟩ : ↥(H.neighborFinset (Sum.inr ()))))
    (fun _ _ ↦ Finset.mem_attach _ _) (fun _ _ _ _ h ↦ Sum.inl.inj (congrArg Subtype.val h))
    (fun y _ ↦ by
      have hadj := (mem_neighborFinset H (Sum.inr ()) y.val).mp y.property
      rcases hy : y.val with v | ⟨⟩ <;>
        [exact ⟨v, Finset.mem_univ v, Subtype.ext hy.symm⟩; exact absurd (hy ▸ hadj) (by simp)])
    (fun v _ ↦ by
      have hmk : ∀ h, (⟨s(Sum.inr (), Sum.inl v), h⟩ : H.edgeSet) =
          ⟨s(Sum.inl v, Sum.inr ()), H.mem_edgeSet.mpr (join_adj_inl_inr v ())⟩ :=
        fun _ ↦ Subtype.ext Sym2.eq_swap
      dsimp only; rw [hmk, joinTopUnitEdgeLabeling_inl])).symm

/-- Weight set of `G.joinTopUnitEdgeLabeling f` in `G.join (⊤ : SimpleGraph Unit)`. -/
theorem weightSet_joinTopUnitEdgeLabeling [AddCommMonoid M] [Fintype V] [Finite G.edgeSet]
    (f : V ⊕ G.edgeSet → M) :
    (G.join (⊤ : SimpleGraph Unit)).weightSet (G.joinTopUnitEdgeLabeling f) =
      insert (∑ v : V, f (Sum.inl v)) (G.totalWeightSet f) := by
  ext c; simp only [mem_weightSet_iff, mem_totalWeightSet_iff, Set.mem_insert_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases h with ⟨v | ⟨⟩, rfl⟩ <;>
      [exact Or.inr ⟨v, (inducedWeight_joinTopUnitEdgeLabeling_inl f v).symm⟩;
       exact Or.inl (by rw [inducedWeight_joinTopUnitEdgeLabeling_inr])]
  · rcases h with rfl | ⟨v, rfl⟩ <;>
      [exact ⟨Sum.inr (), inducedWeight_joinTopUnitEdgeLabeling_inr f⟩;
       exact ⟨Sum.inl v, inducedWeight_joinTopUnitEdgeLabeling_inl f v⟩]

/-- Exact characterization of when `G.joinTopUnitEdgeLabeling f` is local antimagic. -/
theorem isLocalAntimagicLabeling_joinTopUnitEdgeLabeling_iff
    [Fintype V] [Finite G.edgeSet] (f : V ⊕ G.edgeSet → ℕ) :
    (G.join (⊤ : SimpleGraph Unit)).IsLocalAntimagicLabeling (G.joinTopUnitEdgeLabeling f) ↔
      G.IsLocalAntimagicTotalLabeling f ∧ (∑ v : V, f (Sum.inl v)) ∉ G.totalWeightSet f := by
  rw [isLocalAntimagicLabeling_iff, isLocalAntimagicTotalLabeling_iff,
    isBijectiveEdgeLabeling_joinTopUnitEdgeLabeling_iff, mem_totalWeightSet_iff]; push Not
  refine ⟨fun ⟨hb, hadj⟩ ↦ ⟨⟨hb, fun u v huv ↦ ?_⟩, fun v ↦ ?_⟩,
      fun ⟨⟨hb, hadj⟩, hsum⟩ ↦ ⟨hb, fun x y hxy ↦ ?_⟩⟩
  · have h := hadj (join_adj_inl.mpr huv)
    rwa [inducedWeight_joinTopUnitEdgeLabeling_inl, inducedWeight_joinTopUnitEdgeLabeling_inl] at h
  · have h := hadj (join_adj_inl_inr v ())
    rwa [inducedWeight_joinTopUnitEdgeLabeling_inl, inducedWeight_joinTopUnitEdgeLabeling_inr] at h
  · rcases x with u | ⟨⟩ <;> rcases y with v | ⟨⟩ <;>
      [(rw [inducedWeight_joinTopUnitEdgeLabeling_inl, inducedWeight_joinTopUnitEdgeLabeling_inl];
        exact hadj (join_adj_inl.mp hxy));
       (rw [inducedWeight_joinTopUnitEdgeLabeling_inl, inducedWeight_joinTopUnitEdgeLabeling_inr];
        exact hsum u);
       (rw [inducedWeight_joinTopUnitEdgeLabeling_inr, inducedWeight_joinTopUnitEdgeLabeling_inl];
        exact (hsum v).symm);
       exact absurd hxy (by simp)]

/-- Transferring a local antimagic total labeling `f` avoiding `∑ v, f (.inl v)` yields a local
antimagic edge labeling of `G.join (⊤ : SimpleGraph Unit)`. -/
theorem IsLocalAntimagicTotalLabeling.isLocalAntimagicLabeling_joinTopUnit
    [Fintype V] [Finite G.edgeSet] {f : V ⊕ G.edgeSet → ℕ} (hf : G.IsLocalAntimagicTotalLabeling f)
    (hsum : (∑ v : V, f (Sum.inl v)) ∉ G.totalWeightSet f) :
    (G.join (⊤ : SimpleGraph Unit)).IsLocalAntimagicLabeling (G.joinTopUnitEdgeLabeling f) :=
  (isLocalAntimagicLabeling_joinTopUnitEdgeLabeling_iff f).mpr ⟨hf, hsum⟩

/-- Upper bound on `(G.join (⊤ : SimpleGraph Unit)).localAntimagicChromaticNumber` from vertex-sum
avoidance. -/
theorem localAntimagicChromaticNumber_join_top_unit_le_of_notMem [Fintype V] [Finite G.edgeSet]
    {f : V ⊕ G.edgeSet → ℕ} (hf : G.IsLocalAntimagicTotalLabeling f)
    (hsum : (∑ v : V, f (Sum.inl v)) ∉ G.totalWeightSet f) :
    (G.join (⊤ : SimpleGraph Unit)).localAntimagicChromaticNumber ≤
      ((G.totalWeightSet f).ncard + 1 : ℕ) := by
  have hfin : (G.totalWeightSet f).Finite := by rw [totalWeightSet_def]; exact Set.finite_range _
  have hcard : ((G.join (⊤ : SimpleGraph Unit)).weightSet (G.joinTopUnitEdgeLabeling f)).ncard =
      (G.totalWeightSet f).ncard + 1 := by
    rw [weightSet_joinTopUnitEdgeLabeling, Set.ncard_insert_of_notMem hsum hfin]
  simpa [hcard] using localAntimagicChromaticNumber_le_of_isLocalAntimagicLabeling
    (hf.isLocalAntimagicLabeling_joinTopUnit hsum)

/-- Unconditional lower bound:
`G.localAntimagicTotalChromaticNumber + 1 ≤ (G.join ⊤).localAntimagicChromaticNumber`. -/
theorem localAntimagicTotalChromaticNumber_add_one_le_join [Finite V] [Finite G.edgeSet] :
    G.localAntimagicTotalChromaticNumber + 1 ≤
      (G.join (⊤ : SimpleGraph Unit)).localAntimagicChromaticNumber := by
  let _ : Fintype V := Fintype.ofFinite V
  rw [le_localAntimagicChromaticNumber_iff]; intro g hg
  let f : V ⊕ G.edgeSet → ℕ := fun x ↦ g (joinTopUnitEdgeEquiv G x)
  have hg' : G.joinTopUnitEdgeLabeling f = g := joinTopUnitEdgeLabeling_comp_equiv G g
  rw [← hg'] at hg
  obtain ⟨hf, hsum⟩ := (isLocalAntimagicLabeling_joinTopUnitEdgeLabeling_iff f).mp hg
  have hfin : (G.totalWeightSet f).Finite := by rw [totalWeightSet_def]; exact Set.finite_range _
  have hcard : ((G.join (⊤ : SimpleGraph Unit)).weightSet g).ncard =
      (G.totalWeightSet f).ncard + 1 := by
    rw [← hg', weightSet_joinTopUnitEdgeLabeling, Set.ncard_insert_of_notMem hsum hfin]
  rw [hcard, Nat.cast_add, Nat.cast_one]
  exact add_le_add (localAntimagicTotalChromaticNumber_le_of_isLocalAntimagicTotalLabeling hf)
    le_rfl

/-- Exact equality `χ_{la}(G ⋈ K_1) = χ_{lat}(G) + 1` under optimal vertex-sum avoidance. -/
theorem localAntimagicChromaticNumber_join_top_unit_eq_of_exists [Fintype V] [Finite G.edgeSet]
    (h : ∃ f : V ⊕ G.edgeSet → ℕ, G.IsLocalAntimagicTotalLabeling f ∧
      ((G.totalWeightSet f).ncard : ℕ∞) = G.localAntimagicTotalChromaticNumber ∧
      (∑ v : V, f (Sum.inl v)) ∉ G.totalWeightSet f) :
    (G.join (⊤ : SimpleGraph Unit)).localAntimagicChromaticNumber =
      G.localAntimagicTotalChromaticNumber + 1 := by
  obtain ⟨f, hf, hcard, hsum⟩ := h
  refine le_antisymm ?_ localAntimagicTotalChromaticNumber_add_one_le_join
  simpa [Nat.cast_add, Nat.cast_one, hcard] using
    localAntimagicChromaticNumber_join_top_unit_le_of_notMem hf hsum
end JoinWithK1Bridge

section Witnesses
private lemma fin_two_cases (v : Fin 2) : v = 0 ∨ v = 1 := by fin_cases v <;> decide

private lemma fin_three_cases (v : Fin 3) : v = 0 ∨ v = 1 ∨ v = 2 := by fin_cases v <;> decide

private noncomputable def pathGraphTwoLabeling : Fin 2 ⊕ (pathGraph 2).edgeSet → ℕ :=
  Sum.elim ![2, 3] (fun _ ↦ 1)

private lemma pathGraph_two_edgeSet_ncard : (pathGraph 2).edgeSet.ncard = 1 := by
  have h := (isTree_pathGraph.mpr (by decide : 2 ≠ 0)).ncard_edgeSet_add_one
  rw [Nat.card_eq_fintype_card, Fintype.card_fin] at h; omega

private lemma pathGraphTwoLabeling_weights :
    (pathGraph 2).inducedTotalWeight pathGraphTwoLabeling 0 = 3 ∧
      (pathGraph 2).inducedTotalWeight pathGraphTwoLabeling 1 = 4 := by
  have h01 : (pathGraph 2).Adj 0 1 := by decide
  have hl0 : (pathGraph 2).IsLeaf 0 :=
    ⟨1, h01, fun w hw ↦ Fin.ext (by have := pathGraph_adj.mp hw; have := w.isLt; omega)⟩
  have hl1 : (pathGraph 2).IsLeaf 1 :=
    ⟨0, h01.symm, fun w hw ↦ Fin.ext (by have := pathGraph_adj.mp hw; have := w.isLt; omega)⟩
  exact ⟨by rw [inducedTotalWeight_of_isLeaf _ hl0 h01]; rfl,
    by rw [inducedTotalWeight_of_isLeaf _ hl1 h01.symm]; rfl⟩

private lemma isLocalAntimagicTotalLabeling_pathGraphTwoLabeling :
    (pathGraph 2).IsLocalAntimagicTotalLabeling pathGraphTwoLabeling := by
  let ed : (pathGraph 2).edgeSet := ⟨s(0, 1), (pathGraph 2).mem_edgeSet.mpr (by decide)⟩
  have he_uniq : ∀ e : (pathGraph 2).edgeSet, e = ed := fun ⟨e, he⟩ ↦ by
    induction e using Sym2.ind with | _ a b =>
      have hab := (pathGraph 2).mem_edgeSet.mp he
      rcases fin_two_cases a with rfl | rfl <;> rcases fin_two_cases b with rfl | rfl <;>
        [exact absurd hab (by decide); rfl; exact Subtype.ext Sym2.eq_swap;
         exact absurd hab (by decide)]
  let g : ℕ → Fin 2 ⊕ (pathGraph 2).edgeSet := fun | 1 => .inr ed | 2 => .inl 0 | _ => .inl 1
  have hbij : (pathGraph 2).IsBijectiveTotalLabeling pathGraphTwoLabeling := by
    rw [isBijectiveTotalLabeling_iff, Nat.card_eq_fintype_card, Fintype.card_fin,
      pathGraph_two_edgeSet_ncard]
    refine bijOn_Icc_of_inv pathGraphTwoLabeling g (fun x ↦ ?_) (fun x ↦ ?_)
      fun k ⟨h1, h3⟩ ↦ by interval_cases k <;> rfl
    · rcases x with i | _ <;> [fin_cases i <;> decide; simp [pathGraphTwoLabeling]]
    · rcases x with i | e <;> [fin_cases i <;> rfl; (rw [he_uniq e]; rfl)]
  obtain ⟨hw0, hw1⟩ := pathGraphTwoLabeling_weights
  rw [isLocalAntimagicTotalLabeling_iff]; refine ⟨hbij, fun u v huv ↦ ?_⟩
  rcases fin_two_cases u with rfl | rfl <;> rcases fin_two_cases v with rfl | rfl <;>
    [exact absurd huv (by decide); (rw [hw0, hw1]; decide); (rw [hw1, hw0]; decide);
     exact absurd huv (by decide)]

/-- The single-edge path `P_2` (`K_2`) is local antimagic total. -/
theorem isLocalAntimagicTotal_pathGraph_two : (pathGraph 2).IsLocalAntimagicTotal :=
  isLocalAntimagicTotal_iff.mpr ⟨pathGraphTwoLabeling,
    isLocalAntimagicTotalLabeling_pathGraphTwoLabeling⟩

/-- The local antimagic total chromatic number of `P_2` equals `2`. -/
theorem localAntimagicTotalChromaticNumber_pathGraph_two :
    (pathGraph 2).localAntimagicTotalChromaticNumber = 2 := by
  refine le_antisymm ?_ (two_le_localAntimagicTotalChromaticNumber_of_edgeSet_nonempty
    ⟨s(0, 1), (pathGraph 2).mem_edgeSet.mpr (by decide)⟩)
  exact (localAntimagicTotalChromaticNumber_le_of_isLocalAntimagicTotalLabeling
    isLocalAntimagicTotalLabeling_pathGraphTwoLabeling).trans
    (Nat.cast_le.mpr (by simpa using totalWeightSet_ncard_le_natCard pathGraphTwoLabeling))

/-- Joining `P_2` with `K_1` yields local antimagic chromatic number `3`. -/
theorem localAntimagicChromaticNumber_join_pathGraph_two_top_unit :
    ((pathGraph 2).join (⊤ : SimpleGraph Unit)).localAntimagicChromaticNumber = 3 := by
  obtain ⟨hw0, hw1⟩ := pathGraphTwoLabeling_weights
  have hnot : (∑ v : Fin 2, pathGraphTwoLabeling (Sum.inl v)) ∉
      (pathGraph 2).totalWeightSet pathGraphTwoLabeling := by
    rw [show ∑ v : Fin 2, pathGraphTwoLabeling (Sum.inl v) = 5 from by decide,
      mem_totalWeightSet_iff]
    rintro ⟨v, hv⟩; rcases fin_two_cases v with rfl | rfl <;>
      [rw [hw0] at hv; rw [hw1] at hv] <;> omega
  have hcard : ((pathGraph 2).totalWeightSet pathGraphTwoLabeling).ncard ≤ 2 := by
    simpa using totalWeightSet_ncard_le_natCard pathGraphTwoLabeling
  refine le_antisymm ((localAntimagicChromaticNumber_join_top_unit_le_of_notMem
    isLocalAntimagicTotalLabeling_pathGraphTwoLabeling hnot).trans
    (by exact_mod_cast Nat.succ_le_succ hcard)) ?_
  have hle := localAntimagicTotalChromaticNumber_add_one_le_join (G := pathGraph 2)
  rw [localAntimagicTotalChromaticNumber_pathGraph_two] at hle; exact le_trans (by norm_num) hle

private def ed01 : (pathGraph 3).edgeSet := ⟨s(0, 1), (pathGraph 3).mem_edgeSet.mpr (by decide)⟩

private def ed12 : (pathGraph 3).edgeSet := ⟨s(1, 2), (pathGraph 3).mem_edgeSet.mpr (by decide)⟩

private lemma ed12_ne_ed01 : ed12 ≠ ed01 := fun h ↦ absurd (congrArg Subtype.val h) (by decide)

private lemma pathGraph_three_edgeSet_ncard : (pathGraph 3).edgeSet.ncard = 2 := by
  have h := (isTree_pathGraph.mpr (by decide : 3 ≠ 0)).ncard_edgeSet_add_one
  rw [Nat.card_eq_fintype_card, Fintype.card_fin] at h; omega

private lemma pathGraph_three_edge_cases (e : (pathGraph 3).edgeSet) : e = ed01 ∨ e = ed12 := by
  rcases e with ⟨e, he⟩; induction e using Sym2.ind with | _ a b =>
    have hab := (pathGraph 3).mem_edgeSet.mp he
    rcases fin_three_cases a with rfl | rfl | rfl <;>
      rcases fin_three_cases b with rfl | rfl | rfl <;>
        first | exact absurd hab (by decide) | exact Or.inl rfl |
          exact Or.inl (Subtype.ext Sym2.eq_swap) | exact Or.inr rfl |
          exact Or.inr (Subtype.ext Sym2.eq_swap)

private noncomputable def pathGraphThreeLabeling (v0 v1 v2 e01 e12 : ℕ) :
    Fin 3 ⊕ (pathGraph 3).edgeSet → ℕ :=
  Sum.elim (fun i ↦ match i with | 0 => v0 | 1 => v1 | 2 => v2)
    (fun e ↦ if e = ed01 then e01 else e12)

private lemma pathGraphThreeLabeling_inr_ed01 (v0 v1 v2 e01 e12 : ℕ) :
    pathGraphThreeLabeling v0 v1 v2 e01 e12 (Sum.inr ed01) = e01 := by simp [pathGraphThreeLabeling]

private lemma pathGraphThreeLabeling_inr_ed12 (v0 v1 v2 e01 e12 : ℕ) :
    pathGraphThreeLabeling v0 v1 v2 e01 e12 (Sum.inr ed12) = e12 := by
  simp [pathGraphThreeLabeling, ed12_ne_ed01]

private lemma pathGraphThreeLabeling_isBijective {v0 v1 v2 e01 e12 : ℕ}
    (g : ℕ → Fin 3 ⊕ (pathGraph 3).edgeSet)
    (hv : (1 ≤ v0 ∧ v0 ≤ 5) ∧ (1 ≤ v1 ∧ v1 ≤ 5) ∧ (1 ≤ v2 ∧ v2 ≤ 5) ∧
      (1 ≤ e01 ∧ e01 ≤ 5) ∧ (1 ≤ e12 ∧ e12 ≤ 5))
    (hl : g v0 = .inl 0 ∧ g v1 = .inl 1 ∧ g v2 = .inl 2 ∧ g e01 = .inr ed01 ∧ g e12 = .inr ed12)
    (hr : ∀ k ∈ Set.Icc 1 5, pathGraphThreeLabeling v0 v1 v2 e01 e12 (g k) = k) :
    (pathGraph 3).IsBijectiveTotalLabeling (pathGraphThreeLabeling v0 v1 v2 e01 e12) := by
  let f := pathGraphThreeLabeling v0 v1 v2 e01 e12
  have h01 : f (Sum.inr ed01) = e01 := pathGraphThreeLabeling_inr_ed01 v0 v1 v2 e01 e12
  have h12 : f (Sum.inr ed12) = e12 := pathGraphThreeLabeling_inr_ed12 v0 v1 v2 e01 e12
  rw [isBijectiveTotalLabeling_iff, Nat.card_eq_fintype_card, Fintype.card_fin,
    pathGraph_three_edgeSet_ncard]
  refine bijOn_Icc_of_inv f g (fun x ↦ ?_) (fun x ↦ ?_) hr
  · rcases x with i | e <;> [fin_cases i <;> [exact hv.1; exact hv.2.1; exact hv.2.2.1];
      (rcases pathGraph_three_edge_cases e with rfl | rfl <;>
        [exact h01 ▸ hv.2.2.2.1; exact h12 ▸ hv.2.2.2.2])]
  · rcases x with i | e <;> [fin_cases i <;> [exact hl.1; exact hl.2.1; exact hl.2.2.1];
      (rcases pathGraph_three_edge_cases e with rfl | rfl <;>
        [exact h01.symm ▸ hl.2.2.2.1; exact h12.symm ▸ hl.2.2.2.2])]

private lemma pathGraphThreeLabeling_weights (v0 v1 v2 e01 e12 : ℕ) :
    let f := pathGraphThreeLabeling v0 v1 v2 e01 e12
    (pathGraph 3).inducedTotalWeight f 0 = v0 + e01 ∧
      (pathGraph 3).inducedTotalWeight f 1 = v1 + (e01 + e12) ∧
      (pathGraph 3).inducedTotalWeight f 2 = v2 + e12 := by
  intro f
  have hl0 : (pathGraph 3).IsLeaf 0 := ⟨1, by decide, fun w hw ↦ by
    dsimp only at hw; rw [pathGraph_adj] at hw; exact Fin.ext (by omega)⟩
  have hl2 : (pathGraph 3).IsLeaf 2 := ⟨1, by decide, fun w hw ↦ by
    dsimp only at hw; rw [pathGraph_adj] at hw; exact Fin.ext (by omega)⟩
  have hw0 : (pathGraph 3).inducedTotalWeight f 0 = v0 + e01 := by
    rw [inducedTotalWeight_of_isLeaf _ hl0 (by decide : (pathGraph 3).Adj 0 1)]
    exact congrArg (v0 + ·) (pathGraphThreeLabeling_inr_ed01 v0 v1 v2 e01 e12)
  have hw2 : (pathGraph 3).inducedTotalWeight f 2 = v2 + e12 := by
    rw [inducedTotalWeight_of_isLeaf _ hl2 (by decide : (pathGraph 3).Adj 2 1),
      show (⟨s(2, 1), (pathGraph 3).mem_edgeSet.mpr (by decide)⟩ :
        (pathGraph 3).edgeSet) = ed12 from Subtype.ext Sym2.eq_swap]
    exact congrArg (v2 + ·) (pathGraphThreeLabeling_inr_ed12 v0 v1 v2 e01 e12)
  have hsum := sum_inducedTotalWeight (G := pathGraph 3) f
  have hedge_sum : ∑ e : (pathGraph 3).edgeSet, f (Sum.inr e) = e01 + e12 := by
    rw [show (Finset.univ : Finset (pathGraph 3).edgeSet) = {ed01, ed12} from by
      ext e; simp [pathGraph_three_edge_cases e], Finset.sum_pair ed12_ne_ed01.symm]
    exact congrArg₂ (· + ·) (pathGraphThreeLabeling_inr_ed01 v0 v1 v2 e01 e12)
      (pathGraphThreeLabeling_inr_ed12 v0 v1 v2 e01 e12)
  rw [Fin.sum_univ_three, hw0, hw2, show ∑ v : Fin 3, f (Sum.inl v) = v0 + v1 + v2 from by
    rw [Fin.sum_univ_three]; rfl, hedge_sum] at hsum
  exact ⟨hw0, by omega, hw2⟩

/-- Negative `[Nontrivial]` witness on `pathGraph 3`: `(5, 1, 3)` and `(2, 4)` collide at `0, 1`. -/
theorem exists_not_isLocalAntimagicTotalLabeling_pathGraph_three :
    ∃ f : Fin 3 ⊕ (pathGraph 3).edgeSet → ℕ, (pathGraph 3).IsBijectiveTotalLabeling f ∧
      ¬ (pathGraph 3).IsLocalAntimagicTotalLabeling f := by
  let g : ℕ → Fin 3 ⊕ (pathGraph 3).edgeSet := fun
    | 1 => .inl 1 | 2 => .inr ed01 | 3 => .inl 2 | 4 => .inr ed12 | _ => .inl 0
  have hbij := pathGraphThreeLabeling_isBijective (v0 := 5) (v1 := 1) (v2 := 3) (e01 := 2)
    (e12 := 4) g (by decide) ⟨rfl, rfl, rfl, rfl, rfl⟩ fun k ⟨h1, h5⟩ ↦ by
      interval_cases k <;> [rfl; exact pathGraphThreeLabeling_inr_ed01 5 1 3 2 4; rfl;
        exact pathGraphThreeLabeling_inr_ed12 5 1 3 2 4; rfl]
  obtain ⟨hw0, hw1, _⟩ := pathGraphThreeLabeling_weights 5 1 3 2 4
  exact ⟨_, hbij, fun hloc ↦ hloc.inducedTotalWeight_ne (by decide : (pathGraph 3).Adj 0 1)
    (by rw [hw0, hw1])⟩

/-- Canonical bijection between `Fin n` and `(starGraph (none : Option (Fin n))).edgeSet`. -/
noncomputable def starEdgeEquiv (n : ℕ) : Fin n ≃ (starGraph (none : Option (Fin n))).edgeSet :=
  Equiv.ofBijective
    (fun i ↦ ⟨s(none, some i), (starGraph (none : Option (Fin n))).mem_edgeSet.mpr
      (starGraph_center_adj (Option.some_ne_none i).symm)⟩) <| by
    refine ⟨fun i j hij ↦ ?_, fun ⟨e, he⟩ ↦ ?_⟩
    · rcases Sym2.eq_iff.mp (congrArg Subtype.val hij) with ⟨_, h2⟩ | ⟨h1, _⟩ <;>
        [exact Option.some.inj h2; exact absurd h1 (Option.some_ne_none j).symm]
    · induction e using Sym2.ind with | _ x y =>
        have hadj := starGraph_adj.mp ((starGraph (none : Option (Fin n))).mem_edgeSet.mp he)
        rcases hadj.2 with rfl | rfl
        · rcases y with _ | i <;> [exact absurd rfl hadj.1; exact ⟨i, rfl⟩]
        · rcases x with _ | i <;> [exact absurd rfl hadj.1; exact ⟨i, Subtype.ext Sym2.eq_swap⟩]

/-- Explicit optimal local antimagic total labeling of `starGraph (none : Option (Fin n))`. -/
noncomputable def starTotalLabeling (n : ℕ) :
    Option (Fin n) ⊕ (starGraph (none : Option (Fin n))).edgeSet → ℕ :=
  Sum.elim (fun v ↦ match v with | none => 2 * n + 1 | some i => 2 * n - i.val)
    (fun e ↦ ((starEdgeEquiv n).symm e).val + 1)

lemma starTotalLabeling_def (n : ℕ) : starTotalLabeling n =
    Sum.elim (fun v ↦ match v with | none => 2 * n + 1 | some i => 2 * n - i.val)
      (fun e ↦ ((starEdgeEquiv n).symm e).val + 1) := by rfl

@[simp] lemma starTotalLabeling_inl_none (n : ℕ) :
    starTotalLabeling n (Sum.inl none) = 2 * n + 1 := by rfl

@[simp] lemma starTotalLabeling_inl_some (n : ℕ) (i : Fin n) :
    starTotalLabeling n (Sum.inl (some i)) = 2 * n - i.val := by rfl

@[simp] lemma starTotalLabeling_inr (n : ℕ) (i : Fin n) :
    starTotalLabeling n (Sum.inr (starEdgeEquiv n i)) = i.val + 1 := by
  rw [starTotalLabeling_def, Sum.elim_inr, Equiv.symm_apply_apply]

private lemma starGraph_edgeSet_ncard (n : ℕ) :
    (starGraph (none : Option (Fin n))).edgeSet.ncard = n := by
  rw [← Nat.card_coe_set_eq, ← Nat.card_congr (starEdgeEquiv n),
    Nat.card_eq_fintype_card, Fintype.card_fin]

private lemma starGraph_isLeaf_some (n : ℕ) (i : Fin n) :
    (starGraph (none : Option (Fin n))).IsLeaf (some i) :=
  ⟨none, starGraph_center_adj' (Option.some_ne_none i).symm,
    fun _ hu ↦ (starGraph_adj.mp hu).2.resolve_left (Option.some_ne_none i)⟩

private lemma starTotalLabeling_inducedTotalWeight_some (n : ℕ) (i : Fin n) :
    (starGraph (none : Option (Fin n))).inducedTotalWeight (starTotalLabeling n) (some i) =
      2 * n + 1 := by
  have hadj : (starGraph (none : Option (Fin n))).Adj (some i) none :=
    starGraph_center_adj' (Option.some_ne_none i).symm
  rw [inducedTotalWeight_of_isLeaf _ (starGraph_isLeaf_some n i) hadj, starTotalLabeling_inl_some,
    show (⟨s(some i, none), (starGraph (none : Option (Fin n))).mem_edgeSet.mpr hadj⟩ :
      (starGraph (none : Option (Fin n))).edgeSet) = starEdgeEquiv n i from by
      rw [starEdgeEquiv]; exact Subtype.ext Sym2.eq_swap, starTotalLabeling_inr]
  have := i.isLt; omega

private lemma starTotalLabeling_inducedTotalWeight_none (n : ℕ) :
    (starGraph (none : Option (Fin n))).inducedTotalWeight (starTotalLabeling n) none =
      (2 * n + 1) + ∑ i : Fin n, (i.val + 1) := by
  classical
  let S := starGraph (none : Option (Fin n))
  rw [inducedTotalWeight_eq_add_sum_neighborFinset, starTotalLabeling_inl_none]; congr 1
  refine (Finset.sum_bij (fun i _ ↦ (⟨some i, (mem_neighborFinset S none (some i)).mpr
      (starGraph_center_adj (Option.some_ne_none i).symm)⟩ : ↥(S.neighborFinset none)))
    (fun _ _ ↦ Finset.mem_attach _ _) (fun _ _ _ _ h ↦ Option.some.inj (congrArg Subtype.val h))
    (fun w _ ↦ by
      have hadj := (mem_neighborFinset S none w.val).mp w.property
      rcases hw : w.val with _ | i <;>
        [exact absurd hw.symm hadj.ne; exact ⟨i, Finset.mem_univ i, Subtype.ext hw.symm⟩])
    (fun i _ ↦ by
      have hmk : ∀ h, (⟨s(none, some i), h⟩ : S.edgeSet) = starEdgeEquiv n i := fun _ ↦ by
        rw [starEdgeEquiv]; rfl
      dsimp only; rw [hmk, starTotalLabeling_inr])).symm

/-- For every `1 ≤ n`, `starTotalLabeling n` is a local antimagic total labeling of `K_{1, n}`. -/
theorem isLocalAntimagicTotalLabeling_starTotalLabeling {n : ℕ} (hn : 1 ≤ n) :
    (starGraph (none : Option (Fin n))).IsLocalAntimagicTotalLabeling (starTotalLabeling n) := by
  let g : ℕ → Option (Fin n) ⊕ (starGraph (none : Option (Fin n))).edgeSet := fun k ↦
    if hk : 1 ≤ k ∧ k ≤ n then .inr (starEdgeEquiv n ⟨k - 1, by omega⟩)
    else if hk2 : n < k ∧ k ≤ 2 * n then .inl (some ⟨2 * n - k, by omega⟩) else .inl none
  have hbij : (starGraph (none : Option (Fin n))).IsBijectiveTotalLabeling
      (starTotalLabeling n) := by
    rw [isBijectiveTotalLabeling_iff, Nat.card_eq_fintype_card, Fintype.card_option,
      Fintype.card_fin, starGraph_edgeSet_ncard]
    refine bijOn_Icc_of_inv (starTotalLabeling n) g (fun x ↦ ?_) (fun x ↦ ?_)
      fun k ⟨hk1, hk2n1⟩ ↦ ?_
    · rcases x with (_ | i) | e <;> [rw [starTotalLabeling_inl_none];
        (have := i.isLt; rw [starTotalLabeling_inl_some]);
        (have := ((starEdgeEquiv n).symm e).isLt; rw [starTotalLabeling_def, Sum.elim_inr])] <;>
        omega
    · rcases x with (_ | i) | e
      · rw [starTotalLabeling_inl_none]; dsimp only [g]; split_ifs <;> first | rfl | omega
      · have := i.isLt; rw [starTotalLabeling_inl_some]; dsimp only [g]; split_ifs <;>
          [omega; exact congrArg (Sum.inl ∘ Option.some) (Fin.ext (by dsimp only; omega)); omega]
      · have hj := ((starEdgeEquiv n).symm e).isLt
        rw [starTotalLabeling_def, Sum.elim_inr]; dsimp only [g]; split_ifs <;> try omega
        exact congrArg Sum.inr (by
          have heq : (⟨((starEdgeEquiv n).symm e).val + 1 - 1, by omega⟩ : Fin n) =
              (starEdgeEquiv n).symm e := Fin.ext (by dsimp only; omega)
          rw [heq, Equiv.apply_symm_apply])
    · dsimp only [g]; split_ifs <;>
        [(rw [starTotalLabeling_inr]; dsimp only; omega);
         (rw [starTotalLabeling_inl_some]; dsimp only; omega);
         (rw [starTotalLabeling_inl_none]; omega)]
  have hsum_pos : 1 ≤ ∑ i : Fin n, (i.val + 1) :=
    Finset.single_le_sum (f := fun i : Fin n ↦ i.val + 1) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ (⟨0, hn⟩ : Fin n))
  rw [isLocalAntimagicTotalLabeling_iff]; refine ⟨hbij, fun u v huv ↦ ?_⟩
  rcases (starGraph_adj.mp huv).2 with rfl | rfl
  · rcases v with _ | i <;> [exact absurd rfl huv.ne;
      (rw [starTotalLabeling_inducedTotalWeight_none, starTotalLabeling_inducedTotalWeight_some];
       omega)]
  · rcases u with _ | i <;> [exact absurd rfl huv.ne;
      (rw [starTotalLabeling_inducedTotalWeight_some, starTotalLabeling_inducedTotalWeight_none];
       omega)]

private lemma starTotalLabeling_totalWeightSet_ncard (n : ℕ) :
    ((starGraph (none : Option (Fin n))).totalWeightSet (starTotalLabeling n)).ncard ≤ 2 := by
  have hsub : (starGraph (none : Option (Fin n))).totalWeightSet (starTotalLabeling n) ⊆
      {2 * n + 1, (2 * n + 1) + ∑ i : Fin n, (i.val + 1)} := by
    rintro c hc; obtain ⟨_ | i, rfl⟩ := mem_totalWeightSet_iff.mp hc <;>
      [rw [starTotalLabeling_inducedTotalWeight_none];
       rw [starTotalLabeling_inducedTotalWeight_some]] <;> simp
  exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans ((Set.ncard_insert_le _ _).trans (by simp))

/-- Every star `K_{1, n}` (`1 ≤ n`) is local antimagic total. -/
theorem isLocalAntimagicTotal_starGraph {n : ℕ} (hn : 1 ≤ n) :
    (starGraph (none : Option (Fin n))).IsLocalAntimagicTotal :=
  isLocalAntimagicTotal_iff.mpr
    ⟨starTotalLabeling n, isLocalAntimagicTotalLabeling_starTotalLabeling hn⟩

/-- Every star `K_{1, n}` (`1 ≤ n`) has local antimagic total chromatic number `2`. -/
theorem localAntimagicTotalChromaticNumber_starGraph {n : ℕ} (hn : 1 ≤ n) :
    (starGraph (none : Option (Fin n))).localAntimagicTotalChromaticNumber = 2 := by
  refine le_antisymm ?_ (two_le_localAntimagicTotalChromaticNumber_of_edgeSet_nonempty
    ⟨(starEdgeEquiv n ⟨0, hn⟩).val, (starEdgeEquiv n ⟨0, hn⟩).property⟩)
  exact (localAntimagicTotalChromaticNumber_le_of_isLocalAntimagicTotalLabeling
    (isLocalAntimagicTotalLabeling_starTotalLabeling hn)).trans
    (Nat.cast_le.mpr (starTotalLabeling_totalWeightSet_ncard n))

/-- For every `1 ≤ n`, joining `K_{1, n}` with `K_1` yields local antimagic chromatic number `3`. -/
theorem localAntimagicChromaticNumber_join_starGraph_top_unit {n : ℕ} (hn : 1 ≤ n) :
    ((starGraph (none : Option (Fin n))).join
      (⊤ : SimpleGraph Unit)).localAntimagicChromaticNumber = 3 := by
  let S := starGraph (none : Option (Fin n))
  have hsum_eq : ∑ v : Option (Fin n), starTotalLabeling n (Sum.inl v) =
      (2 * n + 1) + ∑ i : Fin n, (2 * n - i.val) := by
    rw [Fintype.sum_option, starTotalLabeling_inl_none]; congr 1
  have hlt : ∑ i : Fin n, (i.val + 1) < ∑ i : Fin n, (2 * n - i.val) :=
    Finset.sum_lt_sum_of_nonempty ⟨⟨0, hn⟩, Finset.mem_univ _⟩ fun i _ ↦ by
      have := i.isLt; omega
  have hnot : (∑ v : Option (Fin n), starTotalLabeling n (Sum.inl v)) ∉
      S.totalWeightSet (starTotalLabeling n) := by
    rw [mem_totalWeightSet_iff]; rintro ⟨_ | i, hv⟩
    · rw [starTotalLabeling_inducedTotalWeight_none, hsum_eq] at hv; omega
    · rw [starTotalLabeling_inducedTotalWeight_some, hsum_eq] at hv
      have hpos : 0 < ∑ i : Fin n, (2 * n - i.val) :=
        lt_of_lt_of_le (Finset.sum_pos (fun i _ ↦ Nat.succ_pos i.val)
          ⟨⟨0, hn⟩, Finset.mem_univ _⟩) hlt.le
      omega
  refine le_antisymm ((localAntimagicChromaticNumber_join_top_unit_le_of_notMem
    (isLocalAntimagicTotalLabeling_starTotalLabeling hn) hnot).trans
    (by exact_mod_cast Nat.succ_le_succ (starTotalLabeling_totalWeightSet_ncard n))) ?_
  have hle := localAntimagicTotalChromaticNumber_add_one_le_join (G := S)
  rw [localAntimagicTotalChromaticNumber_starGraph hn] at hle; exact le_trans (by norm_num) hle

/-- Sharpness witness for the join-with-$K_1$ bridge on `pathGraph 3`: `(1, 3, 2)` on vertices
and `(5, 4)` on edges is local antimagic total, yet `joinTopUnitEdgeLabeling` fails. -/
theorem exists_isLocalAntimagicTotalLabeling_not_joinTopUnit :
    ∃ f : Fin 3 ⊕ (pathGraph 3).edgeSet → ℕ, (pathGraph 3).IsLocalAntimagicTotalLabeling f ∧
      ¬ ((pathGraph 3).join (⊤ : SimpleGraph Unit)).IsLocalAntimagicLabeling
          ((pathGraph 3).joinTopUnitEdgeLabeling f) := by
  let f := pathGraphThreeLabeling 1 3 2 5 4
  let g : ℕ → Fin 3 ⊕ (pathGraph 3).edgeSet := fun
    | 1 => .inl 0 | 2 => .inl 2 | 3 => .inl 1 | 4 => .inr ed12 | _ => .inr ed01
  have hbij := pathGraphThreeLabeling_isBijective (v0 := 1) (v1 := 3) (v2 := 2) (e01 := 5)
    (e12 := 4) g (by decide) ⟨rfl, rfl, rfl, rfl, rfl⟩ fun k ⟨h1, h5⟩ ↦ by
      interval_cases k <;> [rfl; rfl; rfl; exact pathGraphThreeLabeling_inr_ed12 1 3 2 5 4;
        exact pathGraphThreeLabeling_inr_ed01 1 3 2 5 4]
  obtain ⟨hw0, hw1, hw2⟩ := pathGraphThreeLabeling_weights 1 3 2 5 4
  have hloc : (pathGraph 3).IsLocalAntimagicTotalLabeling f := by
    rw [isLocalAntimagicTotalLabeling_iff]; refine ⟨hbij, fun u v huv ↦ ?_⟩
    rcases fin_three_cases u with rfl | rfl | rfl <;>
      rcases fin_three_cases v with rfl | rfl | rfl <;> try exact absurd huv (by decide)
    · rw [hw0, hw1]; decide
    · rw [hw1, hw0]; decide
    · rw [hw1, hw2]; decide
    · rw [hw2, hw1]; decide
  have hnot : ¬ ((pathGraph 3).join (⊤ : SimpleGraph Unit)).IsLocalAntimagicLabeling
      ((pathGraph 3).joinTopUnitEdgeLabeling f) := by
    rw [isLocalAntimagicLabeling_joinTopUnitEdgeLabeling_iff]; intro ⟨_, hnotmem⟩
    exact hnotmem (mem_totalWeightSet_iff.mpr
      ((by decide : ∑ v : Fin 3, f (Sum.inl v) = 6) ▸ ⟨0, hw0⟩))
  exact ⟨f, hloc, hnot⟩

/-- The single-vertex graph `K_1` (`⊥ : SimpleGraph Unit`) has `χ_{lat}(K_1) = 1`. -/
theorem localAntimagicTotalChromaticNumber_bot_unit :
    (⊥ : SimpleGraph Unit).localAntimagicTotalChromaticNumber = 1 :=
  le_antisymm (by simpa using (⊥ : SimpleGraph Unit).localAntimagicTotalChromaticNumber_le_natCard)
    one_le_localAntimagicTotalChromaticNumber_of_nonempty

/-- Joining `K_1` with `K_1` yields `K_2 ≃g P_2`, which has local antimagic chromatic number `⊤`
(showing that `χ_{la}(G ⋈ K_1) ≤ χ_{lat}(G) + 1` fails for `G = K_1`). -/
theorem localAntimagicChromaticNumber_join_bot_unit_top_unit :
    ((⊥ : SimpleGraph Unit).join (⊤ : SimpleGraph Unit)).localAntimagicChromaticNumber = ⊤ := by
  let φ : (⊥ : SimpleGraph Unit).join (⊤ : SimpleGraph Unit) ≃g pathGraph 2 :=
    { toFun := fun x ↦ match x with | .inl () => 0 | .inr () => 1
      invFun := fun i ↦ if i = 0 then .inl () else .inr ()
      left_inv := fun x ↦ by rcases x with ⟨⟩ | ⟨⟩ <;> simp
      right_inv := fun i ↦ by fin_cases i <;> rfl
      map_rel_iff' := fun {x y} ↦ by
        rcases x with ⟨⟩ | ⟨⟩ <;> rcases y with ⟨⟩ | ⟨⟩ <;> simp [pathGraph_adj] }
  rw [φ.localAntimagicChromaticNumber_eq, localAntimagicChromaticNumber_pathGraph_two]
end Witnesses
end SimpleGraph
