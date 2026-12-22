module

public import PaperLib.Combinatorics.AssociationScheme.Eigenmatrix
public import PaperLib.Combinatorics.SetFamily.JohnsonSpace
public import PaperLib.Combinatorics.SimpleGraph.GeneralizedJohnson
public import PaperLib.Combinatorics.SpectralGraph.QuantumStateTransfer
public import TauCeti.Combinatorics.SimpleGraph.Transitive

import PaperLib.Combinatorics.SimpleGraph.JohnsonMetric
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Data.Nat.Choose.Vandermonde

/-!
# The Johnson Association Scheme, Eberlein Eigenvalues, and Middle-Slice Kneser State Transfer

Reusable theory of union symmetries, regularity, and connectedness for generalized Johnson graphs
$J(V, k, i)$, middle-slice Kneser perfect state transfer on $K(V, k)$ when $|V| = 2k$, and the
$k$-class symmetric Johnson association scheme $J(V, k)$ ($2k \le |V|$) with its Delsarte--Wilson
harmonic idempotent basis and closed-form Eberlein first eigenmatrix $E_m(n, k; j) \in \mathbb{Z}$.

## Main declarations

* `SimpleGraph.iSupGeneralizedJohnsonGraphIso`, `SimpleGraph.supGeneralizedJohnsonGraphIso`,
  `SimpleGraph.isVertexTransitive_generalizedJohnsonGraph`,
  `SimpleGraph.isVertexTransitive_iSup_generalizedJohnsonGraph`,
  `SimpleGraph.isVertexTransitive_sup_generalizedJohnsonGraph`,
  `SimpleGraph.isRegularOfDegree_generalizedJohnsonGraph`,
  `SimpleGraph.connected_generalizedJohnsonGraph`.
* `SimpleGraph.johnsonComplementVertex`, `SimpleGraph.quantumWalk_kneserGraph_pi_div_two`,
  `SimpleGraph.hasPerfectStateTransferAt_kneserGraph_of_card_eq_two_mul`,
  `SimpleGraph.hasPerfectStateTransfer_kneserGraph_of_card_eq_two_mul`.
* `AssociationScheme.eberleinEigenvalue`, `AssociationScheme.generalizedJohnsonEigenvalue`,
  `AssociationScheme.johnsonSchemeAdj`, `AssociationScheme.johnsonSchemeIdempotent`,
  `AssociationScheme.isSymmAssociationScheme_johnsonSchemeAdj`,
  `AssociationScheme.isPrimitiveIdempotentBasis_johnsonSchemeIdempotent`,
  `AssociationScheme.firstEigenmatrix_johnsonScheme`, `AssociationScheme.valency_johnsonSchemeAdj`,
  `SimpleGraph.charpoly_adjMatrix_generalizedJohnsonGraph`,
  `SimpleGraph.mem_spectrumMultiset_generalizedJohnsonGraph_iff`,
  `SimpleGraph.exists_int_eq_of_mem_spectrumMultiset_iSup_generalizedJohnsonGraph`.

## References

* Bahman Ahmadi, M. H. Shirdareh Haghighi, Ahmad Mokhtar, *Perfect quantum state transfer on the
  Johnson scheme*, arXiv:1710.09096 (2017) (source licensed under CC0 1.0).
-/

@[expose] public section

open scoped Matrix Polynomial

/-! ### 1. Union Symmetries, Vertex-Transitivity, Regularity, and Connectedness -/

namespace SimpleGraph

section GeneralizedJohnsonGraph

variable {V W : Type*}

/-- Functorial graph isomorphism on `⨆ i ∈ S, generalizedJohnsonGraph V k i` from `e : V ≃ W`. -/
def iSupGeneralizedJohnsonGraphIso [DecidableEq V] [DecidableEq W] (e : V ≃ W) (k : ℕ)
    (S : Set ℕ) :
    (⨆ i ∈ S, generalizedJohnsonGraph V k i) ≃g (⨆ i ∈ S, generalizedJohnsonGraph W k i) where
  toEquiv := (generalizedJohnsonGraphIso e k 0).toEquiv
  map_rel_iff' {s t} := by
    change (⨆ i ∈ S, generalizedJohnsonGraph W k i).Adj (generalizedJohnsonGraphIso e k 0 s)
      (generalizedJohnsonGraphIso e k 0 t) ↔ (⨆ i ∈ S, generalizedJohnsonGraph V k i).Adj s t
    simp only [iSup_adj]
    exact exists_congr fun i ↦ exists_congr fun _ ↦ (generalizedJohnsonGraphIso e k i).map_rel_iff'

/-- Underlying `Finset` evaluation of `SimpleGraph.iSupGeneralizedJohnsonGraphIso`. -/
@[simp, grind =]
theorem iSupGeneralizedJohnsonGraphIso_apply_val [DecidableEq V] [DecidableEq W] (e : V ≃ W)
    (k : ℕ) (S : Set ℕ) (s : {s : Finset V // s.card = k}) :
    (iSupGeneralizedJohnsonGraphIso e k S s).val = s.val.map e.toEmbedding := rfl

/-- Inverse `Finset` evaluation of `SimpleGraph.iSupGeneralizedJohnsonGraphIso`. -/
@[simp, grind =]
theorem iSupGeneralizedJohnsonGraphIso_symm_apply_val [DecidableEq V] [DecidableEq W] (e : V ≃ W)
    (k : ℕ) (S : Set ℕ) (t : {t : Finset W // t.card = k}) :
    ((iSupGeneralizedJohnsonGraphIso e k S).symm t).val = t.val.map e.symm.toEmbedding := rfl

/-- Functorial graph isomorphism on `S.sup (generalizedJohnsonGraph V k)` induced by `e : V ≃ W`. -/
def supGeneralizedJohnsonGraphIso [DecidableEq V] [DecidableEq W] (e : V ≃ W) (k : ℕ)
    (S : Finset ℕ) :
    S.sup (generalizedJohnsonGraph V k) ≃g S.sup (generalizedJohnsonGraph W k) where
  toEquiv := (generalizedJohnsonGraphIso e k 0).toEquiv
  map_rel_iff' {s t} := by
    let φ := iSupGeneralizedJohnsonGraphIso e k (S : Set ℕ)
    change (S.sup (generalizedJohnsonGraph W k)).Adj (φ s) (φ t) ↔ _
    rw [Finset.sup_eq_iSup, Finset.sup_eq_iSup]; exact φ.map_rel_iff'

/-- Underlying `Finset` evaluation of `SimpleGraph.supGeneralizedJohnsonGraphIso`. -/
@[simp, grind =]
theorem supGeneralizedJohnsonGraphIso_apply_val [DecidableEq V] [DecidableEq W] (e : V ≃ W)
    (k : ℕ) (S : Finset ℕ) (s : {s : Finset V // s.card = k}) :
    (supGeneralizedJohnsonGraphIso e k S s).val = s.val.map e.toEmbedding := rfl

/-- Inverse `Finset` evaluation of `SimpleGraph.supGeneralizedJohnsonGraphIso`. -/
@[simp, grind =]
theorem supGeneralizedJohnsonGraphIso_symm_apply_val [DecidableEq V] [DecidableEq W] (e : V ≃ W)
    (k : ℕ) (S : Finset ℕ) (t : {t : Finset W // t.card = k}) :
    ((supGeneralizedJohnsonGraphIso e k S).symm t).val = t.val.map e.symm.toEmbedding := rfl

private lemma exists_perm_map_finset_of_card_eq {k : ℕ}
    (s t : {s : Finset V // s.card = k}) :
    ∃ π : Equiv.Perm V, s.val.map π.toEmbedding = t.val := by
  classical
  have hcard : (s.val \ t.val).card = (t.val \ s.val).card := by
    have hs := Finset.card_sdiff_add_card_inter s.val t.val
    have ht := Finset.card_sdiff_add_card_inter t.val s.val
    rw [Finset.inter_comm, t.property] at ht; rw [s.property] at hs; omega
  let β : {x // x ∈ s.val \ t.val} ≃ {y // y ∈ t.val \ s.val} :=
    Fintype.equivOfCardEq (by simpa [Fintype.card_coe] using hcard)
  let f : V → V := fun x ↦
    if hx : x ∈ s.val \ t.val then (β ⟨x, hx⟩).val
    else if hx' : x ∈ t.val \ s.val then (β.symm ⟨x, hx'⟩).val else x
  have hf1 {x : V} (hx : x ∈ s.val \ t.val) : f x = (β ⟨x, hx⟩).val := by
    dsimp only [f]; simp only [hx, ↓reduceDIte]
  have hf2 {x : V} (hx : x ∉ s.val \ t.val) (hx' : x ∈ t.val \ s.val) : f x =
      (β.symm ⟨x, hx'⟩).val := by
    dsimp only [f]; simp only [hx, hx', ↓reduceDIte]
  have hf3 {x : V} (hx : x ∉ s.val \ t.val) (hx' : x ∉ t.val \ s.val) : f x = x := by
    dsimp only [f]; simp only [hx, hx', ↓reduceDIte]
  have hinv : Function.Involutive f := fun x ↦ by
    by_cases hx : x ∈ s.val \ t.val
    · have hy := (β ⟨x, hx⟩).property
      have hny : (β ⟨x, hx⟩).val ∉ s.val \ t.val := fun h ↦
        (Finset.mem_sdiff.mp h).2 (Finset.mem_sdiff.mp hy).1
      rw [hf1 hx, hf2 hny hy]; simp
    · by_cases hx' : x ∈ t.val \ s.val
      · rw [hf2 hx hx', hf1 (β.symm ⟨x, hx'⟩).property]; simp
      · rw [hf3 hx hx', hf3 hx hx']
  let π : Equiv.Perm V := ⟨f, f, hinv, hinv⟩
  refine ⟨π, Finset.eq_of_subset_of_card_le ?_ (by rw [Finset.card_map, s.property, t.property])⟩
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
  change f x ∈ t.val
  by_cases hxt : x ∈ t.val
  · rw [hf3 (fun h ↦ (Finset.mem_sdiff.mp h).2 hxt) (fun h ↦ (Finset.mem_sdiff.mp h).2 hx)]
    exact hxt
  · have hxs : x ∈ s.val \ t.val := Finset.mem_sdiff.mpr ⟨hx, hxt⟩
    rw [hf1 hxs]; exact (Finset.mem_sdiff.mp (β ⟨x, hxs⟩).property).1

/-- Every generalized Johnson graph `generalizedJohnsonGraph V k i` is vertex-transitive. -/
theorem isVertexTransitive_generalizedJohnsonGraph (V : Type*) [DecidableEq V] (k i : ℕ) :
    (generalizedJohnsonGraph V k i).IsVertexTransitive := by
  rw [isVertexTransitive_iff]; intro s t
  obtain ⟨π, hπ⟩ := exists_perm_map_finset_of_card_eq s t
  exact ⟨generalizedJohnsonGraphIso π k i, Subtype.ext hπ⟩

/-- Every union `⨆ i ∈ S, generalizedJohnsonGraph V k i` (`S : Set ℕ`) is vertex-transitive. -/
theorem isVertexTransitive_iSup_generalizedJohnsonGraph (V : Type*) [DecidableEq V] (k : ℕ)
    (S : Set ℕ) :
    (⨆ i ∈ S, generalizedJohnsonGraph V k i).IsVertexTransitive := by
  rw [isVertexTransitive_iff]; intro s t
  obtain ⟨π, hπ⟩ := exists_perm_map_finset_of_card_eq s t
  exact ⟨iSupGeneralizedJohnsonGraphIso π k S, Subtype.ext hπ⟩

/-- Every finite union `S.sup (generalizedJohnsonGraph V k)` (`S : Finset ℕ`) is
vertex-transitive. -/
theorem isVertexTransitive_sup_generalizedJohnsonGraph (V : Type*) [DecidableEq V] (k : ℕ)
    (S : Finset ℕ) :
    (S.sup (generalizedJohnsonGraph V k)).IsVertexTransitive := by
  rw [Finset.sup_eq_iSup]; exact isVertexTransitive_iSup_generalizedJohnsonGraph V k (S : Set ℕ)

/-- For `i < k`, `generalizedJohnsonGraph V k i` is regular of degree
`k.choose i * (Fintype.card V - k).choose (k - i)`. -/
theorem isRegularOfDegree_generalizedJohnsonGraph [Fintype V] [DecidableEq V] {k i : ℕ}
    (hik : i < k) :
    (generalizedJohnsonGraph V k i).IsRegularOfDegree
      (k.choose i * (Fintype.card V - k).choose (k - i)) := by
  intro s
  rw [SimpleGraph.degree]
  have hcard : (s.val.powersetCard i ×ˢ (Finset.univ \ s.val).powersetCard (k - i)).card =
      k.choose i * (Fintype.card V - k).choose (k - i) := by
    rw [Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard,
      Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, s.property]
  rw [← hcard]; symm
  refine Finset.card_bij (fun p hp ↦ ⟨p.1 ∪ p.2, ?_⟩) ?_ ?_ ?_
  · obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
    rw [Finset.mem_powersetCard] at hp1 hp2
    have hd : Disjoint p.1 p.2 :=
      Finset.disjoint_left.mpr fun x hx1 hx2 ↦ (Finset.mem_sdiff.mp (hp2.1 hx2)).2 (hp1.1 hx1)
    rw [Finset.card_union_of_disjoint hd, hp1.2, hp2.2]; omega
  · intro p hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
    rw [Finset.mem_powersetCard] at hp1 hp2
    have hds : Disjoint s.val p.2 :=
      Finset.disjoint_left.mpr fun x hxs hx2 ↦ (Finset.mem_sdiff.mp (hp2.1 hx2)).2 hxs
    rw [mem_neighborFinset, generalizedJohnsonGraph_adj_iff_of_ne hik.ne']
    change (s.val ∩ (p.1 ∪ p.2)).card = i
    rw [Finset.inter_union_distrib_left, Finset.inter_eq_right.mpr hp1.1,
      Finset.disjoint_iff_inter_eq_empty.mp hds, Finset.union_empty, hp1.2]
  · rintro ⟨A₁, B₁⟩ hp₁ ⟨A₂, B₂⟩ hp₂ heq
    simp only [Finset.mem_product, Finset.mem_powersetCard] at hp₁ hp₂
    rw [Subtype.mk.injEq] at heq
    have hds₁ : Disjoint s.val B₁ :=
      Finset.disjoint_left.mpr fun x hxs hxB ↦ (Finset.mem_sdiff.mp (hp₁.2.1 hxB)).2 hxs
    have hds₂ : Disjoint s.val B₂ :=
      Finset.disjoint_left.mpr fun x hxs hxB ↦ (Finset.mem_sdiff.mp (hp₂.2.1 hxB)).2 hxs
    have hA := congrArg (s.val ∩ ·) heq
    rw [Finset.inter_union_distrib_left, Finset.inter_union_distrib_left,
      Finset.inter_eq_right.mpr hp₁.1.1, Finset.inter_eq_right.mpr hp₂.1.1,
      Finset.disjoint_iff_inter_eq_empty.mp hds₁, Finset.disjoint_iff_inter_eq_empty.mp hds₂,
      Finset.union_empty, Finset.union_empty] at hA
    have hB := congrArg (· \ s.val) heq
    rw [Finset.union_sdiff_distrib, Finset.union_sdiff_distrib,
      Finset.sdiff_eq_empty_iff_subset.mpr hp₁.1.1, Finset.sdiff_eq_empty_iff_subset.mpr hp₂.1.1,
      Finset.sdiff_eq_self_of_disjoint hds₁.symm, Finset.sdiff_eq_self_of_disjoint hds₂.symm,
      Finset.empty_union, Finset.empty_union] at hB
    exact Prod.ext hA hB
  · intro t ht
    rw [mem_neighborFinset, generalizedJohnsonGraph_adj_iff_of_ne hik.ne'] at ht
    refine ⟨⟨s.val ∩ t.val, t.val \ s.val⟩, Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr
      ⟨Finset.inter_subset_left, ht⟩, Finset.mem_powersetCard.mpr
      ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ _) subset_rfl, ?_⟩⟩, Subtype.ext ?_⟩
    · rw [Finset.card_sdiff, ht, t.property]
    · ext x; by_cases hx : x ∈ s.val <;> simp [hx]

/-- Whenever `2 * k - |V| < i < k` (in `ℤ`), `generalizedJohnsonGraph V k i` is connected. -/
theorem connected_generalizedJohnsonGraph [Fintype V] [DecidableEq V] {k i : ℕ}
    (hlow : (2 : ℤ) * (k : ℤ) - (Fintype.card V : ℤ) < (i : ℤ)) (hik : i < k) :
    (generalizedJohnsonGraph V k i).Connected := by
  obtain ⟨s₀, -, hs₀⟩ :=
    (Finset.univ : Finset V).exists_subset_card_eq (by rw [Finset.card_univ]; omega : k ≤ _)
  have : Nonempty {s : Finset V // s.card = k} := ⟨⟨s₀, hs₀⟩⟩
  refine ⟨fun s t ↦ ?_⟩
  have hreach_step : ∀ {a b : {s : Finset V // s.card = k}},
      (johnsonGraph V k).Adj a b → (generalizedJohnsonGraph V k i).Reachable a b := by
    intro a b hab
    have hint : (a.val ∩ b.val).card = k - 1 := by rw [johnsonGraph_adj] at hab; omega
    have hunion : (a.val ∪ b.val).card = k + 1 := (johnsonGraph_adj_iff_card_union k a b).mp hab
    obtain ⟨U, hUab, hUc⟩ :=
        (a.val ∩ b.val).exists_subset_card_eq (by omega : i ≤ (a.val ∩ b.val).card)
    have hsdiff_card : (Finset.univ \ (a.val ∪ b.val)).card = Fintype.card V - (k + 1) := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hunion]
    obtain ⟨W, hWsub, hWc⟩ := (Finset.univ \ (a.val ∪ b.val)).exists_subset_card_eq
      (by rw [hsdiff_card]; omega : k - i ≤ (Finset.univ \ (a.val ∪ b.val)).card)
    have hdisjUW : Disjoint U W := Finset.disjoint_left.mpr fun x hxU hxW ↦
      (Finset.mem_sdiff.mp (hWsub hxW)).2
        (Finset.mem_union_left _ ((Finset.mem_inter.mp (hUab hxU)).1))
    let c : {s : Finset V // s.card = k} := ⟨U ∪ W, by
      rw [Finset.card_union_of_disjoint hdisjUW, hUc, hWc]; omega⟩
    have hdisjAW : Disjoint a.val W := Finset.disjoint_left.mpr fun x hxa hxW ↦
      (Finset.mem_sdiff.mp (hWsub hxW)).2 (Finset.mem_union_left _ hxa)
    have hdisjBW : Disjoint b.val W := Finset.disjoint_left.mpr fun x hxb hxW ↦
      (Finset.mem_sdiff.mp (hWsub hxW)).2 (Finset.mem_union_right _ hxb)
    have hinter {x : Finset V} (hx : U ⊆ x) (hd : Disjoint x W) : (x ∩ (U ∪ W)).card = i := by
      rw [Finset.inter_union_distrib_left, Finset.inter_eq_right.mpr hx,
        Finset.disjoint_iff_inter_eq_empty.mp hd, Finset.union_empty, hUc]
    have hac : (generalizedJohnsonGraph V k i).Adj a c :=
      (generalizedJohnsonGraph_adj_iff_of_ne hik.ne' a c).mpr
        (hinter (hUab.trans Finset.inter_subset_left) hdisjAW)
    have hcb : (generalizedJohnsonGraph V k i).Adj c b :=
      ((generalizedJohnsonGraph_adj_iff_of_ne hik.ne' b c).mpr
        (hinter (hUab.trans Finset.inter_subset_right) hdisjBW)).symm
    exact hac.reachable.trans hcb.reachable
  obtain ⟨w⟩ := preconnected_johnsonGraph V k s t
  induction w with
  | nil => exact Reachable.refl _
  | cons hab _ ih => exact (hreach_step hab).trans ih

end GeneralizedJohnsonGraph

/-! ### 2. Middle-Slice Kneser Involution and Perfect State Transfer -/

section MiddleSliceKneserPST

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The complement vertex `Finset.univ \ s.1` in `{s : Finset V // s.card = k}` when
`Fintype.card V = 2 * k`. -/
def johnsonComplementVertex {k : ℕ} (hn : Fintype.card V = 2 * k)
    (s : {s : Finset V // s.card = k}) : {s : Finset V // s.card = k} :=
  ⟨Finset.univ \ s.val, by
    rw [Finset.card_sdiff_of_subset
        (Finset.subset_univ _), Finset.card_univ, hn, s.property]; omega⟩

/-- Definitional unfolding of `SimpleGraph.johnsonComplementVertex`. -/
theorem johnsonComplementVertex_def {k : ℕ} (hn : Fintype.card V = 2 * k)
    (s : {s : Finset V // s.card = k}) :
    johnsonComplementVertex hn s =
      ⟨Finset.univ \ s.val, by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hn, s.property]
        omega⟩ := rfl

/-- Underlying `Finset` of `SimpleGraph.johnsonComplementVertex`. -/
@[simp, grind =]
theorem johnsonComplementVertex_val {k : ℕ} (hn : Fintype.card V = 2 * k)
    (s : {s : Finset V // s.card = k}) :
    (johnsonComplementVertex hn s).val = Finset.univ \ s.val := rfl

/-- Applying `SimpleGraph.johnsonComplementVertex` twice returns the original vertex. -/
@[simp, grind =]
theorem johnsonComplementVertex_apply_self {k : ℕ} (hn : Fintype.card V = 2 * k)
    (s : {s : Finset V // s.card = k}) :
    johnsonComplementVertex hn (johnsonComplementVertex hn s) = s := by ext x; simp

/-- `SimpleGraph.johnsonComplementVertex` is an involution on `{s : Finset V // s.card = k}`. -/
theorem johnsonComplementVertex_involutive {k : ℕ} (hn : Fintype.card V = 2 * k) :
    Function.Involutive (johnsonComplementVertex (V := V) hn) :=
  johnsonComplementVertex_apply_self hn

/-- For `1 ≤ k`, `SimpleGraph.johnsonComplementVertex` has no fixed points. -/
theorem johnsonComplementVertex_ne_self {k : ℕ} (hk : 1 ≤ k) (hn : Fintype.card V = 2 * k)
    (s : {s : Finset V // s.card = k}) :
    johnsonComplementVertex hn s ≠ s := by
  intro heq
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (by rw [s.property]; omega)
  have hx' : x ∈ (johnsonComplementVertex hn s).val := by rw [heq]; exact hx
  exact (Finset.mem_sdiff.mp hx').2 hx

/-- When `1 ≤ k` and `Fintype.card V = 2 * k`, two vertices in `kneserGraph V k` are adjacent if
and only if one is `johnsonComplementVertex` of the other. -/
theorem kneserGraph_adj_iff_eq_johnsonComplementVertex {k : ℕ} (hk : 1 ≤ k)
    (hn : Fintype.card V = 2 * k) (s t : {s : Finset V // s.card = k}) :
    (kneserGraph V k).Adj s t ↔ t = johnsonComplementVertex hn s := by
  rw [kneserGraph_adj_iff_disjoint hk]
  constructor
  · intro hdisj
    refine Subtype.ext (Finset.eq_of_subset_of_card_le
      (Finset.subset_sdiff.mpr ⟨Finset.subset_univ _, hdisj.symm⟩) ?_)
    rw [johnsonComplementVertex_val, Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ, hn, s.property, t.property]; omega
  · rintro rfl; rw [johnsonComplementVertex_val]; exact disjoint_sdiff_self_right

/-- When `1 ≤ k` and `Fintype.card V = 2 * k`, the adjacency matrix of `kneserGraph V k` over any
semiring `R` satisfies `A * A = 1`. -/
theorem adjMatrix_kneserGraph_mul_self_eq_one (R : Type*) [Semiring R] {k : ℕ} (hk : 1 ≤ k)
    (hn : Fintype.card V = 2 * k) :
    (kneserGraph V k).adjMatrix R * (kneserGraph V k).adjMatrix R = 1 := by
  ext s u
  rw [Matrix.mul_apply, Finset.sum_eq_single (johnsonComplementVertex hn s)]
  · simp only [adjMatrix_apply, kneserGraph_adj_iff_eq_johnsonComplementVertex hk hn, ↓reduceIte,
      johnsonComplementVertex_apply_self, one_mul, Matrix.one_apply]
    by_cases hsu : s = u <;> simp [hsu, eq_comm]
  · intro t _ hne
    simp only [adjMatrix_apply, kneserGraph_adj_iff_eq_johnsonComplementVertex hk hn, hne,
      ↓reduceIte, zero_mul]
  · exact fun habs ↦ False.elim (habs (Finset.mem_univ _))

/-- When `1 ≤ k` and `Fintype.card V = 2 * k`, `((kneserGraph V k).adjMatrix R) ^ 2 = 1`. -/
theorem adjMatrix_kneserGraph_sq_eq_one (R : Type*) [Semiring R] {k : ℕ} (hk : 1 ≤ k)
    (hn : Fintype.card V = 2 * k) :
    ((kneserGraph V k).adjMatrix R) ^ 2 = 1 := by
  rw [sq, adjMatrix_kneserGraph_mul_self_eq_one R hk hn]

private lemma exp_smul_of_mul_self_eq_one {X : Type*} [Fintype X] [DecidableEq X]
    {M : Matrix X X ℂ} (hM : M * M = 1) (z : ℂ) :
    NormedSpace.exp (z • M) =
      Complex.exp z • ((2⁻¹ : ℂ) • (1 + M)) + Complex.exp (-z) • ((2⁻¹ : ℂ) • (1 - M)) := by
  let Ppos : Matrix X X ℂ := (2⁻¹ : ℂ) • (1 + M)
  let Pneg : Matrix X X ℂ := (2⁻¹ : ℂ) • (1 - M)
  have hsum : Ppos + Pneg = 1 := by
    ext x y; simp only [Ppos, Pneg, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul]; ring
  have hPpos : Ppos * M = Ppos := by
    dsimp only [Ppos]; rw [Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul, hM, add_comm]
  have hPneg : Pneg * M = -Pneg := by
    dsimp only [Pneg]; rw [Matrix.smul_mul, Matrix.sub_mul, Matrix.one_mul, hM]
    ext x y; simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.neg_apply, smul_eq_mul]; ring
  have hpow (r : ℕ) : (z • M) ^ r = z ^ r • Ppos + (-z) ^ r • Pneg := by
    induction r with
    | zero => simp [hsum]
    | succ r ih =>
      rw [pow_succ, ih, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul, hPpos,
        Matrix.smul_mul, Matrix.mul_smul, hPneg]
      ext x y; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul,
        pow_succ]; ring
  have hs1 : Summable (fun r : ℕ ↦ (r.factorial : ℂ)⁻¹ • z ^ r) :=
    NormedSpace.expSeries_summable' (𝕂 := ℂ) z
  have hs2 : Summable (fun r : ℕ ↦ (r.factorial : ℂ)⁻¹ • (-z) ^ r) :=
    NormedSpace.expSeries_summable' (𝕂 := ℂ) (-z)
  rw [NormedSpace.exp_eq_tsum ℂ (𝔸 := Matrix X X ℂ), Complex.exp_eq_exp_ℂ,
    NormedSpace.exp_eq_tsum ℂ (𝔸 := ℂ)]; dsimp only
  have hterm (r : ℕ) : ((r.factorial : ℂ)⁻¹ • (z • M) ^ r) =
      ((r.factorial : ℂ)⁻¹ • z ^ r) • Ppos + ((r.factorial : ℂ)⁻¹ • (-z) ^ r) • Pneg := by
    rw [hpow r]; ext x y; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  simp_rw [hterm]
  rw [(hs1.smul_const Ppos).tsum_add (hs2.smul_const Pneg),
    hs1.tsum_smul_const Ppos, hs2.tsum_smul_const Pneg]

/-- When `1 ≤ k` and `Fintype.card V = 2 * k`, the continuous-time quantum walk on `kneserGraph V k`
at time `π / 2` equals `Complex.I • (kneserGraph V k).adjMatrix ℂ`. -/
theorem quantumWalk_kneserGraph_pi_div_two {k : ℕ} (hk : 1 ≤ k) (hn : Fintype.card V = 2 * k) :
    (kneserGraph V k).quantumWalk (Real.pi / 2) =
      Complex.I • (kneserGraph V k).adjMatrix ℂ := by
  rw [quantumWalk_def, exp_smul_of_mul_self_eq_one (adjMatrix_kneserGraph_mul_self_eq_one ℂ hk hn)]
  have hexp1 : Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = Complex.I := by
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_two, Real.sin_pi_div_two]; simp
  have hexp2 : Complex.exp (-(Complex.I * ((Real.pi / 2 : ℝ) : ℂ))) = -Complex.I := by
    rw [Complex.exp_neg, hexp1, Complex.inv_I]
  rw [hexp1, hexp2]
  ext s t; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring

/-- When `1 ≤ k` and `Fintype.card V = 2 * k`, `kneserGraph V k` admits perfect state transfer from
every vertex `s` to `johnsonComplementVertex hn s` at time `π / 2`. -/
theorem hasPerfectStateTransferAt_kneserGraph_of_card_eq_two_mul {k : ℕ} (hk : 1 ≤ k)
    (hn : Fintype.card V = 2 * k) (s : {s : Finset V // s.card = k}) :
    (kneserGraph V k).HasPerfectStateTransferAt s (johnsonComplementVertex hn s) (Real.pi / 2) := by
  rw [hasPerfectStateTransferAt_iff_norm_eq_one]
  refine ⟨(johnsonComplementVertex_ne_self hk hn s).symm, by positivity, ?_⟩
  have hadj : (kneserGraph V k).Adj s (johnsonComplementVertex hn s) :=
    (kneserGraph_adj_iff_eq_johnsonComplementVertex hk hn s _).mpr rfl
  rw [quantumWalk_kneserGraph_pi_div_two hk hn, Matrix.smul_apply]
  simp only [adjMatrix_apply, hadj, ↓reduceIte, smul_eq_mul, mul_one, Complex.norm_I]

/-- Existential PST corollary: when `1 ≤ k` and `Fintype.card V = 2 * k`, `kneserGraph V k` admits
perfect state transfer from `s` to `johnsonComplementVertex hn s`. -/
theorem hasPerfectStateTransfer_kneserGraph_of_card_eq_two_mul {k : ℕ} (hk : 1 ≤ k)
    (hn : Fintype.card V = 2 * k) (s : {s : Finset V // s.card = k}) :
    (kneserGraph V k).HasPerfectStateTransfer s (johnsonComplementVertex hn s) := by
  rw [hasPerfectStateTransfer_def]
  exact ⟨Real.pi / 2, hasPerfectStateTransferAt_kneserGraph_of_card_eq_two_mul hk hn s⟩

end MiddleSliceKneserPST

end SimpleGraph

/-! ### 3. Eberlein Eigenvalues and the Johnson Association Scheme -/

namespace AssociationScheme

/-- The **Eberlein eigenvalue** $E_m(n, k; j) \in \mathbb{Z}$ of the $m$-th relation of the Johnson
scheme $J(n, k)$ on the $j$-th harmonic eigenspace. -/
def eberleinEigenvalue (n k m j : ℕ) : ℤ :=
  ∑ l ∈ Finset.range (m + 1),
    (-1 : ℤ) ^ l * (j.choose l : ℤ) * ((k - j).choose (m - l) : ℤ) *
      ((n - k - j).choose (m - l) : ℤ)

/-- Definitional unfolding of `AssociationScheme.eberleinEigenvalue`. -/
theorem eberleinEigenvalue_def (n k m j : ℕ) :
    eberleinEigenvalue n k m j =
      ∑ l ∈ Finset.range (m + 1),
        (-1 : ℤ) ^ l * (j.choose l : ℤ) * ((k - j).choose (m - l) : ℤ) *
          ((n - k - j).choose (m - l) : ℤ) := rfl

/-- At `m = 0`, `eberleinEigenvalue n k 0 j = 1`. -/
@[simp, grind =]
theorem eberleinEigenvalue_zero_left (n k j : ℕ) : eberleinEigenvalue n k 0 j = 1 := by
  simp [eberleinEigenvalue_def]

/-- At `j = 0` and `m ≤ k`, `eberleinEigenvalue n k m 0` equals the valency
`k.choose (k - m) * (n - k).choose m`. -/
theorem eberleinEigenvalue_zero_right {n k m : ℕ} (hmk : m ≤ k) :
    eberleinEigenvalue n k m 0 = (k.choose (k - m) : ℤ) * ((n - k).choose m : ℤ) := by
  rw [eberleinEigenvalue_def, Finset.sum_eq_single 0]
  · simp [Nat.choose_symm hmk]
  · intro l _ hl0; simp [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hl0)]
  · simp

/-- Middle-slice Kneser evaluation: for `j ≤ k`, `eberleinEigenvalue (2 * k) k k j = (-1) ^ j`. -/
theorem eberleinEigenvalue_two_mul_self (k j : ℕ) (hjk : j ≤ k) :
    eberleinEigenvalue (2 * k) k k j = (-1 : ℤ) ^ j := by
  rw [eberleinEigenvalue_def, show 2 * k - k - j = k - j by omega, Finset.sum_eq_single j]
  · simp
  · intro l _ hlj
    rcases lt_or_gt_of_ne hlj with hlt | hgt
    · simp [Nat.choose_eq_zero_of_lt (by omega : k - j < k - l)]
    · simp [Nat.choose_eq_zero_of_lt hgt]
  · intro hj; exact False.elim (hj (Finset.mem_range.mpr (by omega)))

/-- The **generalized Johnson eigenvalue** $\lambda_j^i(n, k) \coloneqq E_{k - i}(n, k; j) \in
\mathbb{Z}$ of $J(V, k, i)$ (`|V| = n`, `i < k`) on the $j$-th harmonic eigenspace. -/
def generalizedJohnsonEigenvalue (n k i j : ℕ) : ℤ :=
  eberleinEigenvalue n k (k - i) j

/-- Definitional unfolding of `AssociationScheme.generalizedJohnsonEigenvalue`. -/
@[simp, grind =]
theorem generalizedJohnsonEigenvalue_def (n k i j : ℕ) :
    generalizedJohnsonEigenvalue n k i j = eberleinEigenvalue n k (k - i) j := rfl

section JohnsonSchemeMatrices

/-- The $m$-th complex adjacency matrix $A_m$ (`m : Fin (k + 1)`) of the Johnson scheme $J(V, k)$ on
`{s : Finset V // s.card = k}`, with $(A_m)_{s, t} = 1$ iff `|s ∩ t| = k - m`. -/
def johnsonSchemeAdj (V : Type*) [DecidableEq V] (k : ℕ) (m : Fin (k + 1)) :
    Matrix {s : Finset V // s.card = k} {s : Finset V // s.card = k} ℂ :=
  Matrix.of fun s t ↦ if (s.val ∩ t.val).card = k - m.val then 1 else 0

/-- Definitional unfolding of `AssociationScheme.johnsonSchemeAdj`. -/
theorem johnsonSchemeAdj_def (V : Type*) [DecidableEq V] (k : ℕ) (m : Fin (k + 1)) :
    johnsonSchemeAdj V k m =
      Matrix.of fun s t ↦ if (s.val ∩ t.val).card = k - m.val then 1 else 0 := rfl

private noncomputable def johnsonRealAdj (V : Type*) [DecidableEq V] (k : ℕ) (m : Fin (k + 1)) :
    Matrix {s : Finset V // s.card = k} {s : Finset V // s.card = k} ℝ :=
  Matrix.of fun s t ↦ if (s.val ∩ t.val).card = k - m.val then 1 else 0

variable {V : Type*} [DecidableEq V]

/-- Entrywise evaluation of `AssociationScheme.johnsonSchemeAdj`. -/
@[simp, grind =]
theorem johnsonSchemeAdj_apply (k : ℕ) (m : Fin (k + 1))
    (s t : {s : Finset V // s.card = k}) :
    johnsonSchemeAdj V k m s t = if (s.val ∩ t.val).card = k - m.val then 1 else 0 := rfl

/-- At `m = 0`, `johnsonSchemeAdj V k 0` equals the identity matrix. -/
@[simp]
theorem johnsonSchemeAdj_zero (k : ℕ) :
    johnsonSchemeAdj V k 0 = 1 := by
  ext s t
  rw [johnsonSchemeAdj_apply, Fin.val_zero, Nat.sub_zero, Matrix.one_apply]
  have hiff : (s.val ∩ t.val).card = k ↔ s = t := by
    refine ⟨fun h ↦ Subtype.ext ?_, fun h ↦ by subst h; simp [s.property]⟩
    have hs := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [s.property, h])
    have ht := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [t.property, h])
    exact hs.symm.trans ht
  by_cases hst : s = t
  · subst hst; simp [s.property]
  · simp [hst, hiff]

/-- For `m ≠ 0`, `johnsonSchemeAdj V k m` is the complex adjacency matrix of
`generalizedJohnsonGraph V k (k - m.1)`. -/
theorem johnsonSchemeAdj_eq_adjMatrix {k : ℕ} {m : Fin (k + 1)} (hm : m ≠ 0) :
    johnsonSchemeAdj V k m =
      (SimpleGraph.generalizedJohnsonGraph V k (k - m.val)).adjMatrix ℂ := by
  have hm_pos : 0 < m.val := Fin.pos_iff_ne_zero.mpr hm
  ext s t
  simp only [johnsonSchemeAdj_apply, SimpleGraph.adjMatrix_apply,
    SimpleGraph.generalizedJohnsonGraph_adj_iff_of_ne (by omega : k ≠ k - m.val)]

private lemma johnsonRealAdj_map_complex (k : ℕ) (m : Fin (k + 1)) :
    (johnsonRealAdj V k m).map Complex.ofRealHom = johnsonSchemeAdj V k m := by
  ext s t; dsimp [johnsonRealAdj]; by_cases h : (s.val ∩ t.val).card = k - m.val <;> simp [h]

private lemma johnsonSchemeAdj_isZeroOne (k : ℕ) (m : Fin (k + 1)) :
    IsZeroOneMatrix (johnsonSchemeAdj V k m) := by
  rw [isZeroOneMatrix_iff]; intro s t; rw [johnsonSchemeAdj_apply]; split_ifs <;> simp

private lemma johnsonSchemeAdj_sum_eq_allOnes (k : ℕ) :
    ∑ m : Fin (k + 1), johnsonSchemeAdj V k m = allOnes {s : Finset V // s.card = k} ℂ := by
  ext s t; rw [Matrix.sum_apply, allOnes_apply]
  have hint : (s.val ∩ t.val).card ≤ k :=
      (Finset.card_le_card Finset.inter_subset_left).trans_eq s.property
  let m₀ : Fin (k + 1) := ⟨k - (s.val ∩ t.val).card, by omega⟩
  rw [Finset.sum_eq_single m₀]
  · simp [m₀, show k - (k - (s.val ∩ t.val).card) = (s.val ∩ t.val).card by omega]
  · intro m _ hm
    have hne : (s.val ∩ t.val).card ≠ k - m.val := fun heq ↦ hm (by ext; dsimp [m₀]; omega)
    simp [hne]
  · simp
end JohnsonSchemeMatrices

section HarmonicIdempotentsAndEberlein

private noncomputable def johnsonRealIdempotent (V : Type*) [Fintype V] [DecidableEq V]
    (k : ℕ) (j : Fin (k + 1)) :
    Matrix {s : Finset V // s.card = k} {s : Finset V // s.card = k} ℝ :=
  Matrix.toEuclideanLin.symm (Johnson.harmonicSubspace V k j.val).starProjection.toLinearMap

/-- The $j$-th spectral idempotent $E_j$ (`j : Fin (k + 1)`) of the Johnson scheme $J(V, k)$,
defined as the complexification of the real orthogonal projection matrix onto the Delsarte--Wilson
harmonic subspace `Johnson.harmonicSubspace V k j.1`. -/
noncomputable def johnsonSchemeIdempotent (V : Type*) [Fintype V] [DecidableEq V]
    (k : ℕ) (j : Fin (k + 1)) :
    Matrix {s : Finset V // s.card = k} {s : Finset V // s.card = k} ℂ :=
  (Matrix.toEuclideanLin.symm
    (Johnson.harmonicSubspace V k j.val).starProjection.toLinearMap).map Complex.ofRealHom

/-- Definitional unfolding of `AssociationScheme.johnsonSchemeIdempotent`. -/
theorem johnsonSchemeIdempotent_def (V : Type*) [Fintype V] [DecidableEq V]
    (k : ℕ) (j : Fin (k + 1)) :
    johnsonSchemeIdempotent V k j =
      (Matrix.toEuclideanLin.symm
        (Johnson.harmonicSubspace V k j.val).starProjection.toLinearMap).map Complex.ofRealHom :=
            rfl

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma johnsonSchemeIdempotent_eq_map (k : ℕ) (j : Fin (k + 1)) :
    johnsonSchemeIdempotent V k j = (johnsonRealIdempotent V k j).map Complex.ofRealHom := rfl

private lemma johnsonRealIdempotent_isSymm (k : ℕ) (j : Fin (k + 1)) :
    (johnsonRealIdempotent V k j).IsSymm := by
  have hH : (johnsonRealIdempotent V k j).IsHermitian := by
    rw [← Matrix.isSymmetric_toEuclideanLin_iff]
    dsimp [johnsonRealIdempotent]; rw [Matrix.toEuclideanLin.apply_symm_apply]
    exact (Johnson.harmonicSubspace V k j.val).starProjection_isSymmetric
  simpa [Matrix.IsHermitian, Matrix.IsSymm, Matrix.conjTranspose_eq_transpose_of_trivial] using hH

private lemma johnsonSchemeIdempotent_isHermitian (k : ℕ) (j : Fin (k + 1)) :
    (johnsonSchemeIdempotent V k j).IsHermitian := by
  ext s t; simp only [johnsonSchemeIdempotent_eq_map, Matrix.conjTranspose_apply, Matrix.map_apply,
    Complex.ofRealHom_eq_coe, Complex.star_def, Complex.conj_ofReal]
  exact congrArg Complex.ofReal ((johnsonRealIdempotent_isSymm (V := V) k j).apply s t)

private lemma johnsonRealIdempotent_mul_eq (k : ℕ) (j l : Fin (k + 1)) :
    johnsonRealIdempotent V k j * johnsonRealIdempotent V k l =
      if j = l then johnsonRealIdempotent V k j else 0 := by
  apply Matrix.toEuclideanLin.injective
  refine LinearMap.ext fun x ↦ ?_
  have hmul : Matrix.toEuclideanLin (johnsonRealIdempotent V k j * johnsonRealIdempotent V k l) x =
      Matrix.toEuclideanLin (johnsonRealIdempotent V k j)
        (Matrix.toEuclideanLin (johnsonRealIdempotent V k l) x) := by simp
  rw [hmul]; dsimp only [johnsonRealIdempotent]
  rw [Matrix.toEuclideanLin.apply_symm_apply, Matrix.toEuclideanLin.apply_symm_apply]
  by_cases hjl : j = l
  · subst hjl
    simp only [↓reduceIte, Matrix.toEuclideanLin.apply_symm_apply, ContinuousLinearMap.coe_coe]
    exact (Johnson.harmonicSubspace V k j.val).starProjection_eq_self_iff.mpr
      ((Johnson.harmonicSubspace V k j.val).starProjection_apply_mem x)
  · simp only [hjl, ↓reduceIte, map_zero, LinearMap.zero_apply, ContinuousLinearMap.coe_coe]
    have horth : Johnson.harmonicSubspace V k j.val ⟂ Johnson.harmonicSubspace V k l.val :=
      fun u hu v hv ↦ Johnson.harmonicSubspace_orthogonal (by omega) (by omega)
        (Fin.val_ne_of_ne (Ne.symm hjl)) hv hu
    simpa [ContinuousLinearMap.comp_apply] using
      DFunLike.congr_fun horth.starProjection_comp_starProjection x

private lemma johnsonSchemeIdempotent_mul_eq (k : ℕ) (j l : Fin (k + 1)) :
    johnsonSchemeIdempotent V k j * johnsonSchemeIdempotent V k l =
      if j = l then johnsonSchemeIdempotent V k j else 0 := by
  rw [johnsonSchemeIdempotent_eq_map, johnsonSchemeIdempotent_eq_map, ← Matrix.map_mul,
    johnsonRealIdempotent_mul_eq]
  by_cases hjl : j = l <;> simp [hjl]

private lemma johnsonRealIdempotent_sum_eq_one (k : ℕ) :
    ∑ j : Fin (k + 1), johnsonRealIdempotent V k j = 1 := by
  apply Matrix.toEuclideanLin.injective
  refine LinearMap.ext fun x ↦ ?_
  have hone : Matrix.toEuclideanLin (1 : Matrix _ _ ℝ) x = x := by simp
  rw [map_sum, LinearMap.sum_apply, hone]
  obtain ⟨f, hmem, hx⟩ := Johnson.exists_decomp_space (α := V) k x
  have hx' : x = ∑ i : Fin (k + 1), f i.val := by rw [hx, ← Fin.sum_univ_eq_sum_range]
  have hproj (j : Fin (k + 1)) :
      (Johnson.harmonicSubspace V k j.val).starProjection x = f j.val := by
    rw [hx', map_sum, Finset.sum_eq_single j]
    · exact (Johnson.harmonicSubspace V k j.val).starProjection_eq_self_iff.mpr
        (hmem j.val (by omega))
    · intro i _ hij
      exact (Johnson.harmonicSubspace V k j.val).starProjection_apply_eq_zero_iff.mpr
        ((Submodule.mem_orthogonal _ _).mpr fun u hu ↦
          Johnson.harmonicSubspace_orthogonal (by omega) (by omega)
            (Fin.val_ne_of_ne (Ne.symm hij)) hu (hmem i.val (by omega)))
    · exact fun habs ↦ False.elim (habs (Finset.mem_univ j))
  calc ∑ j : Fin (k + 1), Matrix.toEuclideanLin (johnsonRealIdempotent V k j) x
      = ∑ j : Fin (k + 1), (Johnson.harmonicSubspace V k j.val).starProjection x := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          dsimp [johnsonRealIdempotent]
          rw [Matrix.toEuclideanLin.apply_symm_apply, ContinuousLinearMap.coe_coe]
    _ = ∑ j : Fin (k + 1), f j.val := Finset.sum_congr rfl fun j _ ↦ hproj j
    _ = x := hx'.symm

private lemma johnsonSchemeIdempotent_sum_eq_one (k : ℕ) :
    ∑ j : Fin (k + 1), johnsonSchemeIdempotent V k j = 1 := by
  simp_rw [johnsonSchemeIdempotent_eq_map]
  ext s t
  have h := congrArg (fun M : Matrix _ _ ℝ ↦ (M s t : ℂ))
    (johnsonRealIdempotent_sum_eq_one (V := V) k)
  simp only [Matrix.sum_apply, Complex.ofReal_sum, Matrix.one_apply, Matrix.map_apply,
    Complex.ofRealHom_eq_coe] at h ⊢
  rw [h]; by_cases hst : s = t <;> simp [hst]

private lemma johnsonRealIdempotent_zero {k : ℕ} (hk : k ≤ Fintype.card V) :
    johnsonRealIdempotent V k 0 =
      ((Fintype.card {s : Finset V // s.card = k} : ℝ)⁻¹) •
        allOnes {s : Finset V // s.card = k} ℝ := by
  let X := {s : Finset V // s.card = k}
  have hX_pos : 0 < Fintype.card X := by
    rw [SimpleGraph.card_finset_card_eq]; exact Nat.choose_pos hk
  have hX_ne : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hX_pos.ne'
  apply Matrix.toEuclideanLin.injective
  refine LinearMap.ext fun v ↦ ?_
  dsimp only [johnsonRealIdempotent]; rw [Matrix.toEuclideanLin.apply_symm_apply]
  change (Johnson.harmonicSubspace V k 0).starProjection v = _
  let c : ℝ := (Fintype.card X : ℝ)⁻¹ * ∑ s : X, v s
  let u : Johnson.Space V k := WithLp.toLp 2 fun _ ↦ c
  have hu_mem : u ∈ Johnson.harmonicSubspace V k 0 := by
    rw [Johnson.harmonicSubspace_zero, Johnson.mem_inclSubspace_zero_iff]
    exact ⟨c, fun _ ↦ rfl⟩
  have hsub_orth : v - u ∈ (Johnson.harmonicSubspace V k 0)ᗮ := by
    rw [Submodule.mem_orthogonal]; intro w hw
    rw [Johnson.harmonicSubspace_zero, Johnson.mem_inclSubspace_zero_iff] at hw
    obtain ⟨d, hd⟩ := hw
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    calc ∑ s : X, (v - u).ofLp s * star (w.ofLp s)
        = ∑ s : X, (v s - c) * d := Finset.sum_congr rfl fun s _ ↦ by simp [u, hd s]
      _ = (∑ s : X, v s - ∑ _s : X, c) * d := by rw [← Finset.sum_mul, Finset.sum_sub_distrib]
      _ = 0 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          dsimp [c]; rw [mul_inv_cancel_left₀ hX_ne, sub_self, zero_mul]
  have hproj : (Johnson.harmonicSubspace V k 0).starProjection v = u := by
    have h1 : v = u + (v - u) := by abel
    conv_lhs => rw [h1]
    rw [map_add, (Johnson.harmonicSubspace V k 0).starProjection_eq_self_iff.mpr hu_mem,
      (Johnson.harmonicSubspace V k 0).starProjection_apply_eq_zero_iff.mpr hsub_orth, add_zero]
  rw [hproj]; ext s
  simp [u, c, X, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, allOnes_apply]

private lemma johnsonSchemeIdempotent_zero {k : ℕ} (hk : k ≤ Fintype.card V) :
    johnsonSchemeIdempotent V k 0 =
      ((Fintype.card {s : Finset V // s.card = k} : ℂ)⁻¹) •
        allOnes {s : Finset V // s.card = k} ℂ := by
  rw [johnsonSchemeIdempotent_eq_map, johnsonRealIdempotent_zero hk]
  ext s t; simp [allOnes_apply]

private lemma sum_Icc_alternating_choose {k m d : ℕ} (hmk : m ≤ k) (hdk : d ≤ k) :
    (∑ s ∈ Finset.Icc m k, (-1 : ℝ) ^ (s - m) * (s.choose m : ℝ) * (d.choose s : ℝ)) =
      if d = m then 1 else 0 := by
  rcases lt_or_ge d m with hlt | hmd
  · simp only [ne_of_lt hlt, ↓reduceIte]
    refine Finset.sum_eq_zero fun s hs ↦ ?_
    rw [Nat.choose_eq_zero_of_lt (lt_of_lt_of_le hlt (Finset.mem_Icc.mp hs).1)]; simp
  · calc (∑ s ∈ Finset.Icc m k, (-1 : ℝ) ^ (s - m) * (s.choose m : ℝ) * (d.choose s : ℝ))
        = ∑ s ∈ Finset.Icc m d, (-1 : ℝ) ^ (s - m) * (s.choose m : ℝ) * (d.choose s : ℝ) := by
            refine (Finset.sum_subset (Finset.Icc_subset_Icc_right hdk) fun s hs hnot ↦ ?_).symm
            rw [Finset.mem_Icc] at hs hnot; simp [Nat.choose_eq_zero_of_lt (by omega : d < s)]
      _ = (d.choose m : ℝ) *
            ∑ s ∈ Finset.Icc m d, (-1 : ℝ) ^ (s - m) * ((d - m).choose (s - m) : ℝ) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s hs ↦ ?_
            rw [Finset.mem_Icc] at hs
            have hcm : (d.choose s : ℝ) * (s.choose m : ℝ) =
                (d.choose m : ℝ) * ((d - m).choose (s - m) : ℝ) := by
              exact_mod_cast @Nat.choose_mul d s m hs.1
            linear_combination ((-1 : ℝ) ^ (s - m)) * hcm
      _ = (d.choose m : ℝ) *
            ∑ t ∈ Finset.range (d - m + 1), (-1 : ℝ) ^ t * ((d - m).choose t : ℝ) := by
            congr 1; refine Finset.sum_bij (fun s _ ↦ s - m) ?_ ?_ ?_ (fun _ _ ↦ rfl)
            · intro s hs; rw [Finset.mem_Icc] at hs; rw [Finset.mem_range]; omega
            · intro s₁ hs₁ s₂ hs₂ h; rw [Finset.mem_Icc] at hs₁ hs₂; omega
            · intro t ht; rw [Finset.mem_range] at ht
              exact ⟨m + t, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      _ = if d = m then 1 else 0 := by
            have halt : (∑ t ∈ Finset.range (d - m + 1), (-1 : ℝ) ^ t * ((d - m).choose t : ℝ)) =
                if d - m = 0 then 1 else 0 := by
              exact_mod_cast Int.alternating_sum_range_choose (n := d - m)
            rw [halt]; by_cases hdm : d = m
            · subst hdm; simp
            · simp [hdm, show d - m ≠ 0 by omega]

private lemma toEuclideanLin_johnsonRealAdj_eq_sum_disjPairOp (k : ℕ) (m : Fin (k + 1))
    (v : Johnson.Space V k) :
    Matrix.toEuclideanLin (johnsonRealAdj V k m) v =
      ∑ s ∈ Finset.Icc m.val k,
        ((-1 : ℝ) ^ (s - m.val) * (s.choose m.val : ℝ)) • Johnson.disjPairOp k (k - s) v := by
  ext A
  simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct]
  change (∑ B : Johnson.Slice V k, johnsonRealAdj V k m A B * v B) =
    (∑ s ∈ Finset.Icc m.val k,
      ((-1 : ℝ) ^ (s - m.val) * (s.choose m.val : ℝ)) • Johnson.disjPairOp k (k - s) v) A
  have hrhs : (∑ s ∈ Finset.Icc m.val k,
      ((-1 : ℝ) ^ (s - m.val) * (s.choose m.val : ℝ)) • Johnson.disjPairOp k (k - s) v) A =
      ∑ s ∈ Finset.Icc m.val k,
        ((-1 : ℝ) ^ (s - m.val) * (s.choose m.val : ℝ)) * Johnson.disjPairOp k (k - s) v A := by
            simp
  rw [hrhs]; simp_rw [Johnson.disjPairOp_apply, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun B _ ↦ ?_
  have hd_le : k - (A.val ∩ B.val).card ≤ k := Nat.sub_le _ _
  have hint_le : (A.val ∩ B.val).card ≤ k :=
      (Finset.card_le_card Finset.inter_subset_left).trans_eq A.property
  have hsum := sum_Icc_alternating_choose (m := m.val) (d :=
      k - (A.val ∩ B.val).card) (by omega) hd_le
  have hterm : (∑ s ∈ Finset.Icc m.val k,
      (-1 : ℝ) ^ (s - m.val) * (s.choose m.val : ℝ) *
        (((k - (A.val ∩ B.val).card).choose (k - (k - s)) : ℝ) * v B)) =
      (∑ s ∈ Finset.Icc m.val k,
        (-1 : ℝ) ^ (s - m.val) * (s.choose m.val : ℝ) * ((k - (A.val ∩ B.val).card).choose s : ℝ)) *
          v B := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [Finset.mem_Icc] at hs; rw [show k - (k - s) = s by omega]; ring
  rw [hterm, hsum]; dsimp only [johnsonRealAdj, Matrix.of_apply]
  have hiff : (A.val ∩ B.val).card = k - m.val ↔ k - (A.val ∩ B.val).card = m.val := by omega
  by_cases h : k - (A.val ∩ B.val).card = m.val
  · have h' : (A.val ∩ B.val).card = k - m.val := hiff.mpr h
    rw [show (if k - (A.val ∩ B.val).card = m.val then (1 : ℝ) else 0) =
        1 by simp only [h, ↓reduceIte],
      show (if (A.val ∩ B.val).card = k - m.val then (1 : ℝ) else 0) =
          1 by simp only [h', ↓reduceIte]]
  · have h' : (A.val ∩ B.val).card ≠ k - m.val := mt hiff.mp h
    rw [show (if k - (A.val ∩ B.val).card = m.val then (1 : ℝ) else 0) =
        0 by simp only [h, ↓reduceIte],
      show (if (A.val ∩ B.val).card = k - m.val then (1 : ℝ) else 0) =
          0 by simp only [h', ↓reduceIte]]

private lemma neg_one_pow_eq_of_even_add {a b : ℕ} (h : Even (a + b)) :
    (-1 : ℤ) ^ a = (-1 : ℤ) ^ b := by
  have h1 : (-1 : ℤ) ^ a * (-1 : ℤ) ^ b = 1 := by rw [← pow_add]; exact h.neg_one_pow
  have h2 : (-1 : ℤ) ^ b * (-1 : ℤ) ^ b = 1 := by rw [← mul_pow]; simp
  linear_combination (-1 : ℤ) ^ b * h1 - (-1 : ℤ) ^ a * h2

private lemma finite_diff_choose_shift (u j m : ℕ) :
    (∑ r ∈ Finset.range (u + 1),
      (-1 : ℤ) ^ (u - r) * (u.choose r : ℤ) * ((j + r).choose m : ℤ)) =
      if u ≤ m then (j.choose (m - u) : ℤ) else 0 := by
  induction u generalizing j with
  | zero => simp
  | succ u ih =>
    let F (n i : ℕ) : ℤ :=
      ∑ r ∈ Finset.range (n + 1), (-1 : ℤ) ^ (n - r) * (n.choose r : ℤ) * ((i + r).choose m : ℤ)
    let R : ℤ := ∑ t ∈ Finset.range (u + 1),
      (-1 : ℤ) ^ (u - t) * (u.choose (t + 1) : ℤ) * ((j + (t + 1)).choose m : ℤ)
    change F (u + 1) j = _
    have hstep : F (u + 1) j = F u (j + 1) - F u j := by
      dsimp only [F]; rw [Finset.sum_range_succ' _ (u + 1)]
      have hsplit : (∑ t ∈ Finset.range (u + 1),
          (-1 : ℤ) ^ (u + 1 - (t + 1)) * ((u + 1).choose (t + 1) : ℤ) *
            ((j + (t + 1)).choose m : ℤ)) = F u (j + 1) + R := by
        dsimp only [F, R]; rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun t _ ↦ ?_
        have hp : ((u + 1).choose (t + 1) : ℤ) = (u.choose t : ℤ) + (u.choose (t + 1) : ℤ) := by
          exact_mod_cast Nat.choose_succ_succ u t
        rw [show u + 1 - (t + 1) = u - t by omega, hp, show j + (t + 1) = j + 1 + t by omega]; ring
      have hsecond :
          R + (-1 : ℤ) ^ (u + 1 - 0) * ((u + 1).choose 0 : ℤ) * ((j + 0).choose m : ℤ) =
            -F u j := by
        dsimp only [F, R]; rw [Finset.sum_range_succ _ u, Finset.sum_range_succ' _ u]
        simp only [Nat.choose_succ_self, Nat.cast_zero, mul_zero, zero_mul, add_zero, Nat.sub_zero,
          Nat.choose_zero_right, Nat.cast_one, mul_one, neg_add_rev]
        have hneg : (∑ t ∈ Finset.range u,
            (-1 : ℤ) ^ (u - t) * (u.choose (t + 1) : ℤ) * ((j + (t + 1)).choose m : ℤ)) =
            -(∑ t ∈ Finset.range u, (-1 : ℤ) ^ (u - (t + 1)) * (u.choose (t + 1) : ℤ) *
              ((j + (t + 1)).choose m : ℤ)) := by
          rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun t ht ↦ ?_
          rw [Finset.mem_range] at ht; rw [show u - t = (u - (t + 1)) + 1 by omega, pow_succ]; ring
        rw [hneg, pow_succ]; ring
      rw [hsplit, add_assoc, hsecond, sub_eq_add_neg]
    rw [hstep]; dsimp only [F]; rw [ih (j + 1), ih j]
    by_cases hum1 : u + 1 ≤ m
    · simp only [hum1, show u ≤ m by omega, ↓reduceIte]
      have hp : ((j + 1).choose (m - (u + 1) + 1) : ℤ) =
          (j.choose (m - (u + 1)) : ℤ) + (j.choose (m - (u + 1) + 1) : ℤ) := by
        exact_mod_cast Nat.choose_succ_succ j (m - (u + 1))
      rw [show m - u = m - (u + 1) + 1 by omega, hp]; ring
    · simp only [hum1, ↓reduceIte]
      by_cases hum : u ≤ m
      · obtain rfl : m = u := by omega
        simp
      · simp [hum]

private lemma sum_wilson_eq_eberleinEigenvalue {n k m j : ℕ} (hjk : j ≤ k) :
    (∑ s ∈ Finset.Icc m k,
      (-1 : ℤ) ^ (s - m) * (s.choose m : ℤ) * (-1 : ℤ) ^ j * ((k - j).choose (k - s) : ℤ) *
        ((n - k - j + (k - s)).choose (k - j) : ℤ)) =
      eberleinEigenvalue n k m j := by
  set a := n - k - j
  let T (s : ℕ) : ℤ :=
    (-1 : ℤ) ^ (s + j + m) * (s.choose m : ℤ) * ((k - j).choose (k - s) : ℤ) *
      ((a + (k - s)).choose (k - j) : ℤ)
  calc (∑ s ∈ Finset.Icc m k,
        (-1 : ℤ) ^ (s - m) * (s.choose m : ℤ) * (-1 : ℤ) ^ j * ((k - j).choose (k - s) : ℤ) *
          ((a + (k - s)).choose (k - j) : ℤ))
      = ∑ s ∈ Finset.Icc m k, T s := by
          refine Finset.sum_congr rfl fun s hs ↦ ?_
          rw [Finset.mem_Icc] at hs
          have hsign : (-1 : ℤ) ^ (s - m) * (-1 : ℤ) ^ j = (-1 : ℤ) ^ (s + j + m) := by
            rw [← pow_add]; exact neg_one_pow_eq_of_even_add ⟨s + j, by omega⟩
          dsimp [T]; rw [← hsign]; ring
    _ = ∑ s ∈ Finset.range (k + 1), T s := by
          refine Finset.sum_subset
            (fun s hs ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hs; omega)) fun s hs hn ↦ ?_
          rw [Finset.mem_range] at hs; rw [Finset.mem_Icc] at hn
          simp [T, Nat.choose_eq_zero_of_lt (by omega : s < m)]
    _ = ∑ s ∈ Finset.Icc j k, T s := by
          refine (Finset.sum_subset
            (fun s hs ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hs; omega))
              fun s hs hn ↦ ?_).symm
          rw [Finset.mem_range] at hs; rw [Finset.mem_Icc] at hn
          simp [T, Nat.choose_eq_zero_of_lt (by omega : k - j < k - s)]
    _ = ∑ r ∈ Finset.range (k - j + 1),
          (-1 : ℤ) ^ (r + m) * ((j + r).choose m : ℤ) * ((k - j).choose r : ℤ) *
            ((a + (k - j - r)).choose (k - j) : ℤ) := by
          refine Finset.sum_bij (fun s _ ↦ s - j) ?_ ?_ ?_ ?_
          · intro s hs; rw [Finset.mem_Icc] at hs; rw [Finset.mem_range]; omega
          · intro s₁ hs₁ s₂ hs₂ h; rw [Finset.mem_Icc] at hs₁ hs₂; omega
          · intro r hr; rw [Finset.mem_range] at hr
            exact ⟨j + r, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro s hs; rw [Finset.mem_Icc] at hs; dsimp [T]
            have hks : k - j - (s - j) = k - s := by omega
            rw [show j + (s - j) = s by omega, hks,
              show (k - j).choose (k - s) = (k - j).choose (s - j) by
                rw [← hks]; exact Nat.choose_symm (by omega),
              neg_one_pow_eq_of_even_add (a := s + j + m) (b := s - j + m) ⟨s + m, by omega⟩]
    _ = ∑ u ∈ Finset.range (k - j + 1),
          ∑ r ∈ Finset.range (k - j + 1),
            (-1 : ℤ) ^ (r + m) * ((j + r).choose m : ℤ) * ((k - j).choose r : ℤ) *
              ((a.choose u : ℤ) * ((k - j - r).choose (k - j - u) : ℤ)) := by
          rw [← Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ ↦ ?_
          have hn1 := Nat.add_choose_eq a (k - j - r) (k - j)
          rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
            (fun x y ↦ a.choose x * (k - j - r).choose y) (k - j)] at hn1
          have hadd : ((a + (k - j - r)).choose (k - j) : ℤ) =
              ∑ u ∈ Finset.range (k - j + 1),
                (a.choose u : ℤ) * ((k - j - r).choose (k - j - u) : ℤ) := by exact_mod_cast hn1
          rw [hadd, Finset.mul_sum]
    _ = ∑ u ∈ Finset.range (k - j + 1),
          if u ≤ m then
            (-1 : ℤ) ^ (m + u) * (j.choose (m - u) : ℤ) * ((k - j).choose u : ℤ) * (a.choose u : ℤ)
          else 0 := by
          refine Finset.sum_congr rfl fun u hu ↦ ?_
          rw [Finset.mem_range] at hu
          have hrest :
              (∑ r ∈ Finset.range (k - j + 1),
                (-1 : ℤ) ^ (r + m) * ((j + r).choose m : ℤ) * ((k - j).choose r : ℤ) *
                  ((a.choose u : ℤ) * ((k - j - r).choose (k - j - u) : ℤ))) =
              ∑ r ∈ Finset.range (u + 1),
                ((-1 : ℤ) ^ (m + u) * ((k - j).choose u : ℤ) * (a.choose u : ℤ)) *
                  ((-1 : ℤ) ^ (u - r) * (u.choose r : ℤ) * ((j + r).choose m : ℤ)) := by
            rw [← Finset.sum_subset (Finset.range_mono (by omega : u + 1 ≤ k - j + 1))]
            · refine Finset.sum_congr rfl fun r hr ↦ ?_
              rw [Finset.mem_range] at hr
              have hsym : (k - j - r).choose (k - j - u) = (k - j - r).choose (u - r) := by
                rw [← Nat.choose_symm (by omega : u - r ≤ k - j - r)]; congr 1; omega
              have hmul_ch : ((k - j).choose r : ℤ) * ((k - j - r).choose (u - r) : ℤ) =
                  ((k - j).choose u : ℤ) * (u.choose r : ℤ) := by
                exact_mod_cast (@Nat.choose_mul (k - j) u r (by omega : r ≤ u)).symm
              have hsign : (-1 : ℤ) ^ (r + m) = (-1 : ℤ) ^ (m + u) * (-1 : ℤ) ^ (u - r) := by
                rw [← pow_add]; exact neg_one_pow_eq_of_even_add ⟨m + u, by omega⟩
              rw [hsym, hsign]
              linear_combination ((-1 : ℤ) ^ (m + u) * (-1 : ℤ) ^ (u - r) *
                ((j + r).choose m : ℤ) * (a.choose u : ℤ)) * hmul_ch
            · intro r hr hn; rw [Finset.mem_range] at hr hn
              simp [Nat.choose_eq_zero_of_lt (by omega : k - j - r < k - j - u)]
          rw [hrest, ← Finset.mul_sum, finite_diff_choose_shift]
          by_cases hum : u ≤ m
          · simp [hum]; ring
          · simp [hum]
    _ = ∑ u ∈ Finset.range (m + 1),
          (-1 : ℤ) ^ (m + u) * (j.choose (m - u) : ℤ) * ((k - j).choose u : ℤ) *
            (a.choose u : ℤ) := by
          let g (u : ℕ) : ℤ :=
            (-1 : ℤ) ^ (m + u) * (j.choose (m - u) : ℤ) * ((k - j).choose u : ℤ) * (a.choose u : ℤ)
          have hL : (∑ u ∈ Finset.range (k - j + 1), if u ≤ m then g u else 0) =
              ∑ u ∈ Finset.range (min (k - j) m + 1), g u := by
            rw [← Finset.sum_subset (Finset.range_mono (by omega : min (k - j) m + 1 ≤ k - j + 1))]
            · refine Finset.sum_congr rfl fun u hu ↦ ?_
              rw [Finset.mem_range] at hu; simp [show u ≤ m by omega]
            · intro u hu hn; rw [Finset.mem_range] at hu hn; simp [show ¬ u ≤ m by omega]
          have hR : (∑ u ∈ Finset.range (m + 1), g u) =
              ∑ u ∈ Finset.range (min (k - j) m + 1), g u := by
            refine (Finset.sum_subset (Finset.range_mono (by omega : min (k - j) m + 1 ≤ m + 1))
              fun u hu hn ↦ ?_).symm
            rw [Finset.mem_range] at hu hn
            simp [g, Nat.choose_eq_zero_of_lt (by omega : k - j < u)]
          exact hL.trans hR.symm
    _ = eberleinEigenvalue n k m j := by
          rw [eberleinEigenvalue_def]
          refine Finset.sum_bij (fun u _ ↦ m - u) ?_ ?_ ?_ ?_
          · intro u _; rw [Finset.mem_range]; omega
          · intro u₁ hu₁ u₂ hu₂ h; rw [Finset.mem_range] at hu₁ hu₂; omega
          · intro l hl; rw [Finset.mem_range] at hl
            exact ⟨m - l, Finset.mem_range.mpr (by omega), by omega⟩
          · intro u hu; rw [Finset.mem_range] at hu
            rw [show m - (m - u) = u by omega,
              neg_one_pow_eq_of_even_add (a := m + u) (b := m - u) ⟨m, by omega⟩]

private lemma toEuclideanLin_johnsonRealAdj_apply_harmonic {k : ℕ}
    (h2k : 2 * k ≤ Fintype.card V) (m j : Fin (k + 1)) {v : Johnson.Space V k}
    (hv : v ∈ Johnson.harmonicSubspace V k j.val) :
    Matrix.toEuclideanLin (johnsonRealAdj V k m) v =
      (eberleinEigenvalue (Fintype.card V) k m.val j.val : ℝ) • v := by
  rw [toEuclideanLin_johnsonRealAdj_eq_sum_disjPairOp]
  have hterm : ∀ s ∈ Finset.Icc m.val k,
      ((-1 : ℝ) ^ (s - m.val) * (s.choose m.val : ℝ)) • Johnson.disjPairOp k (k - s) v =
      ((-1 : ℝ) ^ (s - m.val) * (s.choose m.val : ℝ) * (-1 : ℝ) ^ j.val *
        ((k - j.val).choose (k - s) : ℝ) *
        ((Fintype.card V - k - j.val + (k - s)).choose (k - j.val) : ℝ)) • v := by
    intro s _
    rw [Johnson.disjPairOp_apply_of_mem_harmonicSubspace h2k (Nat.sub_le _ _) (by omega) hv,
      smul_smul]
    congr 1; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_smul]
  congr 1; exact_mod_cast sum_wilson_eq_eberleinEigenvalue (n := Fintype.card V) (by omega)

private lemma johnsonRealAdj_mul_idempotent {k : ℕ} (h2k : 2 * k ≤ Fintype.card V)
    (m j : Fin (k + 1)) :
    johnsonRealAdj V k m * johnsonRealIdempotent V k j =
      (eberleinEigenvalue (Fintype.card V) k m.val j.val : ℝ) • johnsonRealIdempotent V k j := by
  apply Matrix.toEuclideanLin.injective
  refine LinearMap.ext fun w ↦ ?_
  have hmul : Matrix.toEuclideanLin (johnsonRealAdj V k m * johnsonRealIdempotent V k j) w =
      Matrix.toEuclideanLin (johnsonRealAdj V k m)
        (Matrix.toEuclideanLin (johnsonRealIdempotent V k j) w) := by simp
  rw [hmul, map_smul, LinearMap.smul_apply]
  have hmem : Matrix.toEuclideanLin (johnsonRealIdempotent V k j) w ∈
      Johnson.harmonicSubspace V k j.val := by
    dsimp [johnsonRealIdempotent]; rw [Matrix.toEuclideanLin.apply_symm_apply]
    exact (Johnson.harmonicSubspace V k j.val).starProjection_apply_mem w
  exact toEuclideanLin_johnsonRealAdj_apply_harmonic h2k m j hmem

/-- Spectral eigenvalue equation $A_m E_j = E_m(|V|, k; j)\, E_j$ in the Johnson scheme
($2k \le |V|$). -/
theorem johnsonSchemeAdj_mul_idempotent {k : ℕ} (h2k : 2 * k ≤ Fintype.card V)
    (m j : Fin (k + 1)) :
    johnsonSchemeAdj V k m * johnsonSchemeIdempotent V k j =
      (eberleinEigenvalue (Fintype.card V) k m.val j.val : ℂ) • johnsonSchemeIdempotent V k j := by
  rw [← johnsonRealAdj_map_complex, johnsonSchemeIdempotent_eq_map, ← Matrix.map_mul,
    johnsonRealAdj_mul_idempotent h2k m j]
  ext s t; simp

private lemma johnsonSchemeAdj_eq_sum_idempotent {k : ℕ} (h2k : 2 * k ≤ Fintype.card V)
    (m : Fin (k + 1)) :
    johnsonSchemeAdj V k m =
      ∑ j : Fin (k + 1),
        (eberleinEigenvalue (Fintype.card V) k m.val j.val : ℂ) • johnsonSchemeIdempotent V k j :=
            by
  calc johnsonSchemeAdj V k m
      = johnsonSchemeAdj V k m * ∑ j : Fin (k + 1), johnsonSchemeIdempotent V k j := by
          rw [johnsonSchemeIdempotent_sum_eq_one, Matrix.mul_one]
    _ = ∑ j : Fin (k + 1), johnsonSchemeAdj V k m * johnsonSchemeIdempotent V k j :=
          Matrix.mul_sum _ _ _
    _ = _ := Finset.sum_congr rfl fun j _ ↦ johnsonSchemeAdj_mul_idempotent h2k m j

private lemma johnsonSchemeAdj_ne_zero {k : ℕ} (h2k : 2 * k ≤ Fintype.card V) (m : Fin (k + 1)) :
    johnsonSchemeAdj V k m ≠ 0 := by
  obtain ⟨U, -, hUc⟩ := (Finset.univ : Finset V).exists_subset_card_eq
    (by rw [Finset.card_univ]; omega : k + m.val ≤ _)
  obtain ⟨s₀, hsU, hs₀⟩ := U.exists_subset_card_eq (by omega : k ≤ U.card)
  obtain ⟨C, hCs, hCc⟩ := s₀.exists_subset_card_eq (by omega : k - m.val ≤ s₀.card)
  have hdisj : Disjoint C (U \ s₀) := Finset.disjoint_left.mpr fun x hxC hxU ↦
    (Finset.mem_sdiff.mp hxU).2 (hCs hxC)
  let s : {s : Finset V // s.card = k} := ⟨s₀, hs₀⟩
  let t : {s : Finset V // s.card = k} := ⟨C ∪ (U \ s₀), by
    rw [Finset.card_union_of_disjoint hdisj, hCc, Finset.card_sdiff_of_subset hsU, hUc, hs₀]
    omega⟩
  have hint : (s.val ∩ t.val).card = k - m.val := by
    have hds : Disjoint s₀ (U \ s₀) := disjoint_sdiff_self_right
    change (s₀ ∩ (C ∪ (U \ s₀))).card = k - m.val
    rw [Finset.inter_union_distrib_left, Finset.inter_eq_right.mpr hCs,
      Finset.disjoint_iff_inter_eq_empty.mp hds, Finset.union_empty, hCc]
  intro h0
  have heval := congrFun (congrFun h0 s) t
  simp only [johnsonSchemeAdj_apply, hint, ↓reduceIte, Matrix.zero_apply] at heval
  exact one_ne_zero heval

private lemma span_johnsonSchemeIdempotent_eq_and_ne_zero {k : ℕ} (h2k : 2 * k ≤ Fintype.card V) :
    Submodule.span ℂ (Set.range (johnsonSchemeIdempotent V k)) =
      Submodule.span ℂ (Set.range (johnsonSchemeAdj V k)) ∧
    ∀ j : Fin (k + 1), johnsonSchemeIdempotent V k j ≠ 0 := by
  let X := {s : Finset V // s.card = k}
  let W_A : Submodule ℂ (Matrix X X ℂ) := Submodule.span ℂ (Set.range (johnsonSchemeAdj V k))
  let W_E : Submodule ℂ (Matrix X X ℂ) := Submodule.span ℂ (Set.range (johnsonSchemeIdempotent V k))
  have hle : W_A ≤ W_E := Submodule.span_le.mpr fun _ ⟨m, hm⟩ ↦ by
    rw [← hm, johnsonSchemeAdj_eq_sum_idempotent h2k m]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have hli_A : LinearIndependent ℂ (johnsonSchemeAdj V k) :=
    linearIndependent_of_sum_allOnes (johnsonSchemeAdj_isZeroOne k)
      (johnsonSchemeAdj_ne_zero h2k) (johnsonSchemeAdj_sum_eq_allOnes k)
  have hdim_A : Module.finrank ℂ W_A = k + 1 := by
    rw [finrank_span_eq_card hli_A, Fintype.card_fin]
  let S_all : Finset (Matrix X X ℂ) := Finset.univ.image (johnsonSchemeIdempotent V k)
  have hS_all : (S_all : Set (Matrix X X ℂ)) = Set.range (johnsonSchemeIdempotent V k) := by
    simp [S_all]
  have hdim_E_le : Module.finrank ℂ W_E ≤ k + 1 := by
    change Module.finrank ℂ (Submodule.span ℂ (Set.range (johnsonSchemeIdempotent V k))) ≤ k + 1
    rw [← hS_all]
    exact (finrank_span_finset_le_card (R := ℂ) (M := Matrix X X ℂ) S_all).trans
      (Finset.card_image_le.trans (by simp))
  have hdim_le : Module.finrank ℂ W_A ≤ Module.finrank ℂ W_E := Submodule.finrank_mono hle
  have hW_eq : W_E = W_A := (Submodule.eq_of_le_of_finrank_eq hle (by omega)).symm
  have hdim_E : Module.finrank ℂ W_E = k + 1 := hW_eq ▸ hdim_A
  refine ⟨hW_eq, fun j₀ hj₀ ↦ ?_⟩
  let S₀ : Finset (Matrix X X ℂ) := (Finset.univ.erase j₀).image (johnsonSchemeIdempotent V k)
  have hsub : W_E ≤ Submodule.span ℂ (S₀ : Set (Matrix X X ℂ)) :=
    Submodule.span_le.mpr fun _ ⟨j, hj⟩ ↦ by
      rw [← hj]
      by_cases hjj : j = j₀
      · subst hjj; rw [hj₀]; exact Submodule.zero_mem _
      · exact Submodule.subset_span (Finset.mem_coe.mpr
          (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hjj, Finset.mem_univ j⟩)))
  have hfin_lt : Module.finrank ℂ (Submodule.span ℂ (S₀ : Set (Matrix X X ℂ))) ≤ k :=
    (finrank_span_finset_le_card (R := ℂ) (M := Matrix X X ℂ) S₀).trans
      (Finset.card_image_le.trans (by simp))
  have hcontra := (Submodule.finrank_mono hsub).trans hfin_lt
  omega

/-- For `2 * k ≤ Fintype.card V`, `(johnsonSchemeAdj V k m)_{m : Fin (k + 1)}` is a symmetric
association scheme on `{s : Finset V // s.card = k}` with diagonal index `0`. -/
theorem isSymmAssociationScheme_johnsonSchemeAdj {k : ℕ} (h2k : 2 * k ≤ Fintype.card V) :
    IsSymmAssociationScheme 0 (johnsonSchemeAdj V k) := by
  obtain ⟨hspan, _⟩ := span_johnsonSchemeIdempotent_eq_and_ne_zero h2k
  have hsymm : ∀ m : Fin (k + 1), (johnsonSchemeAdj V k m).IsSymm := fun m ↦ by
    ext s t; simp [Finset.inter_comm]
  rw [isSymmAssociationScheme_iff, isAssociationScheme_iff]
  refine ⟨⟨johnsonSchemeAdj_isZeroOne k, johnsonSchemeAdj_ne_zero h2k, johnsonSchemeAdj_zero k,
    johnsonSchemeAdj_sum_eq_allOnes k, fun m ↦ ⟨m, hsymm m⟩, fun m₁ m₂ ↦ ?_⟩, hsymm⟩
  have hprod_mem : johnsonSchemeAdj V k m₁ * johnsonSchemeAdj V k m₂ ∈
      Submodule.span ℂ (Set.range (johnsonSchemeIdempotent V k)) := by
    rw [johnsonSchemeAdj_eq_sum_idempotent h2k m₁, johnsonSchemeAdj_eq_sum_idempotent h2k m₂,
      Finset.sum_mul]
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    rw [Finset.mul_sum]; refine Submodule.sum_mem _ fun l _ ↦ ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, johnsonSchemeIdempotent_mul_eq]
    by_cases hjl : j = l
    · subst hjl; simp only [↓reduceIte]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    · simp [hjl]
  rw [hspan, Submodule.mem_span_range_iff_exists_fun] at hprod_mem
  obtain ⟨p, hp⟩ := hprod_mem
  exact ⟨p, hp.symm⟩

/-- For `2 * k ≤ Fintype.card V`, `(johnsonSchemeIdempotent V k j)_{j : Fin (k + 1)}` is a primitive
idempotent basis for `johnsonSchemeAdj V k` with distinguished index `0`. -/
theorem isPrimitiveIdempotentBasis_johnsonSchemeIdempotent {k : ℕ}
    (h2k : 2 * k ≤ Fintype.card V) :
    (isSymmAssociationScheme_johnsonSchemeAdj h2k).1.IsPrimitiveIdempotentBasis 0
      (johnsonSchemeIdempotent V k) := by
  obtain ⟨hspan, hne⟩ := span_johnsonSchemeIdempotent_eq_and_ne_zero h2k
  rw [IsAssociationScheme.isPrimitiveIdempotentBasis_iff,
    IsAssociationScheme.boseMesnerSubmodule_def]
  exact ⟨fun j ↦ hspan ▸ Submodule.subset_span ⟨j, rfl⟩, hspan, hne,
    johnsonSchemeIdempotent_isHermitian k, johnsonSchemeIdempotent_mul_eq k,
    johnsonSchemeIdempotent_sum_eq_one k, johnsonSchemeIdempotent_zero (by omega)⟩

/-- **Eberlein first eigenmatrix theorem**: for `2 * k ≤ Fintype.card V`, the `(j, m)`-entry of the
first eigenmatrix of the Johnson scheme $J(V, k)$ equals
`eberleinEigenvalue (Fintype.card V) k m j`. -/
theorem firstEigenmatrix_johnsonScheme {k : ℕ} (h2k : 2 * k ≤ Fintype.card V)
    (j m : Fin (k + 1)) :
    firstEigenmatrix (johnsonSchemeAdj V k) (johnsonSchemeIdempotent V k) j m =
      (eberleinEigenvalue (Fintype.card V) k m.val j.val : ℂ) := by
  have hE := isPrimitiveIdempotentBasis_johnsonSchemeIdempotent h2k
  have hdiff : (firstEigenmatrix (johnsonSchemeAdj V k) (johnsonSchemeIdempotent V k) j m -
      (eberleinEigenvalue (Fintype.card V) k m.val j.val : ℂ)) • johnsonSchemeIdempotent V k j =
          0 := by
    rw [sub_smul, sub_eq_zero]
    exact (hE.adj_mul_idempotent m j).symm.trans (johnsonSchemeAdj_mul_idempotent h2k m j)
  exact sub_eq_zero.mp ((smul_eq_zero.mp hdiff).resolve_right (hE.ne_zero j))

/-- Valency formula for the $m$-th relation of the Johnson scheme ($2k \le |V|$):
`valency (johnsonSchemeAdj V k) m = k.choose (k - m.1) * (Fintype.card V - k).choose m.1`. -/
theorem valency_johnsonSchemeAdj {k : ℕ} (h2k : 2 * k ≤ Fintype.card V) (m : Fin (k + 1)) :
    valency (johnsonSchemeAdj V k) m =
      k.choose (k - m.val) * (Fintype.card V - k).choose m.val := by
  have hE := isPrimitiveIdempotentBasis_johnsonSchemeIdempotent h2k
  apply Nat.cast_injective (R := ℂ)
  rw [← hE.firstEigenmatrix_j₀ m, firstEigenmatrix_johnsonScheme h2k 0 m, Fin.val_zero,
    eberleinEigenvalue_zero_right (by omega)]
  push_cast; rfl

end HarmonicIdempotentsAndEberlein

end AssociationScheme

/-! ### 4. Characteristic Polynomials and Integer Spectra of Generalized Johnson Graphs -/

namespace SimpleGraph

section GeneralizedJohnsonSpectrum

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
private lemma adjMatrix_generalizedJohnsonGraph_map_complex {k i : ℕ} (hik : i < k) :
    ((generalizedJohnsonGraph V k i).adjMatrix ℝ).map Complex.ofReal =
      ∑ r ∈ ({⟨k - i, by omega⟩} : Finset (Fin (k + 1))),
        ((1 : ℝ) : ℂ) • AssociationScheme.johnsonSchemeAdj V k r := by
  have hm_ne : (⟨k - i, by omega⟩ : Fin (k + 1)) ≠ 0 := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  rw [Finset.sum_singleton, Complex.ofReal_one, one_smul,
    AssociationScheme.johnsonSchemeAdj_eq_adjMatrix hm_ne,
    show k - (⟨k - i, by omega⟩ : Fin (k + 1)).val = i by dsimp; omega]
  ext s t
  simp only [Matrix.map_apply, adjMatrix_apply]
  split_ifs <;> simp

/-- Characteristic polynomial of the real adjacency matrix of `generalizedJohnsonGraph V k i`
(`i < k`, `2 * k ≤ Fintype.card V`). -/
theorem charpoly_adjMatrix_generalizedJohnsonGraph {k i : ℕ} (h2k : 2 * k ≤ Fintype.card V)
    (hik : i < k) :
    ((generalizedJohnsonGraph V k i).adjMatrix ℝ).charpoly =
      ∏ j : Fin (k + 1),
        (Polynomial.X -
          Polynomial.C (AssociationScheme.generalizedJohnsonEigenvalue
            (Fintype.card V) k i j.val : ℝ)) ^
          AssociationScheme.multiplicity (AssociationScheme.johnsonSchemeIdempotent V k j) := by
  have hE := AssociationScheme.isPrimitiveIdempotentBasis_johnsonSchemeIdempotent h2k
  rw [hE.charpoly_real_symm_eq (isSymm_adjMatrix _)
    ({⟨k - i, by omega⟩} : Finset (Fin (k + 1))) (fun _ ↦ 1)
    (adjMatrix_generalizedJohnsonGraph_map_complex hik)]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_singleton, one_mul, AssociationScheme.firstEigenmatrix_johnsonScheme h2k,
    AssociationScheme.generalizedJohnsonEigenvalue_def]; simp

/-- Membership in `spectrumMultiset` of `generalizedJohnsonGraph V k i` (`i < k`,
`2 * k ≤ Fintype.card V`). -/
theorem mem_spectrumMultiset_generalizedJohnsonGraph_iff {k i : ℕ}
    (h2k : 2 * k ≤ Fintype.card V) (hik : i < k) (θ : ℝ) :
    θ ∈ (generalizedJohnsonGraph V k i).spectrumMultiset ↔
      ∃ j : Fin (k + 1),
        θ = (AssociationScheme.generalizedJohnsonEigenvalue (Fintype.card V) k i j.val : ℝ) := by
  have hE := AssociationScheme.isPrimitiveIdempotentBasis_johnsonSchemeIdempotent h2k
  rw [spectrumMultiset_def, ← Multiset.count_pos,
    hE.root_count_charpoly_real_symm (isSymm_adjMatrix _)
      ({⟨k - i, by omega⟩} : Finset (Fin (k + 1))) (fun _ ↦ 1)
      (adjMatrix_generalizedJohnsonGraph_map_complex hik) θ]
  have hval : ∀ j : Fin (k + 1),
      (∑ r ∈ ({⟨k - i, by omega⟩} : Finset (Fin (k + 1))),
        (1 : ℝ) * (AssociationScheme.firstEigenmatrix
          (AssociationScheme.johnsonSchemeAdj V k)
          (AssociationScheme.johnsonSchemeIdempotent V k) j r).re) =
      (AssociationScheme.generalizedJohnsonEigenvalue (Fintype.card V) k i j.val : ℝ) := fun j ↦ by
    rw [Finset.sum_singleton, one_mul, AssociationScheme.firstEigenmatrix_johnsonScheme h2k]
    simp [AssociationScheme.generalizedJohnsonEigenvalue_def]
  simp_rw [hval]
  constructor
  · intro hpos
    obtain ⟨j, hj, _⟩ := Finset.sum_pos_iff.mp hpos
    exact ⟨j, (Finset.mem_filter.mp hj).2.symm⟩
  · rintro ⟨j, rfl⟩
    exact lt_of_lt_of_le (hE.multiplicity_pos j)
      (Finset.single_le_sum
        (f := fun x ↦ AssociationScheme.multiplicity
          (AssociationScheme.johnsonSchemeIdempotent V k x))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩))

/-- Distinct real eigenvalues (`spectrumMultiset.toFinset`) of `generalizedJohnsonGraph V k i`
(`i < k`, `2 * k ≤ Fintype.card V`). -/
theorem toFinset_spectrumMultiset_generalizedJohnsonGraph {k i : ℕ}
    (h2k : 2 * k ≤ Fintype.card V) (hik : i < k) :
    (generalizedJohnsonGraph V k i).spectrumMultiset.toFinset =
      Finset.univ.image (fun j : Fin (k + 1) ↦
        (AssociationScheme.generalizedJohnsonEigenvalue (Fintype.card V) k i j.val : ℝ)) := by
  ext θ; rw [Multiset.mem_toFinset, mem_spectrumMultiset_generalizedJohnsonGraph_iff h2k hik,
    Finset.mem_image]; simp [eq_comm]

/-- Every real adjacency eigenvalue of `generalizedJohnsonGraph V k i` (`i < k`,
`2 * k ≤ Fintype.card V`) is an integer. -/
theorem exists_int_eq_of_mem_spectrumMultiset_generalizedJohnsonGraph {k i : ℕ}
    (h2k : 2 * k ≤ Fintype.card V) (hik : i < k) {θ : ℝ}
    (hθ : θ ∈ (generalizedJohnsonGraph V k i).spectrumMultiset) :
    ∃ z : ℤ, (z : ℝ) = θ := by
  obtain ⟨j, rfl⟩ := (mem_spectrumMultiset_generalizedJohnsonGraph_iff h2k hik θ).mp hθ
  exact ⟨_, rfl⟩

/-- Every real adjacency eigenvalue of any union `⨆ i ∈ S, generalizedJohnsonGraph V k i`
(`S : Set ℕ`, `2 * k ≤ Fintype.card V`) is an integer. -/
theorem exists_int_eq_of_mem_spectrumMultiset_iSup_generalizedJohnsonGraph {k : ℕ}
    (h2k : 2 * k ≤ Fintype.card V) (S : Set ℕ)
    [DecidableRel (⨆ i ∈ S, generalizedJohnsonGraph V k i).Adj]
    {θ : ℝ} (hθ : θ ∈ (⨆ i ∈ S, generalizedJohnsonGraph V k i).spectrumMultiset) :
    ∃ z : ℤ, (z : ℝ) = θ := by
  classical
  have hE := AssociationScheme.isPrimitiveIdempotentBasis_johnsonSchemeIdempotent h2k
  let M : Finset (Fin (k + 1)) := Finset.univ.filter fun m : Fin (k + 1) ↦ m ≠ 0 ∧ k - m.val ∈ S
  have hmap : (((⨆ i ∈ S, generalizedJohnsonGraph V k i).adjMatrix ℝ).map Complex.ofReal) =
      ∑ m ∈ M, ((1 : ℝ) : ℂ) • AssociationScheme.johnsonSchemeAdj V k m := by
    ext s t
    have hadj_iff : (⨆ i ∈ S, generalizedJohnsonGraph V k i).Adj s t ↔
        s ≠ t ∧ (s.val ∩ t.val).card ∈ S := by simp [iSup_adj]
    simp only [Matrix.map_apply, adjMatrix_apply, Matrix.sum_apply, Complex.ofReal_one, one_smul,
      AssociationScheme.johnsonSchemeAdj_apply]
    by_cases hst : s = t
    · subst hst; simp only [SimpleGraph.irrefl, ↓reduceIte, Complex.ofReal_zero]
      refine (Finset.sum_eq_zero fun m hm ↦ ?_).symm
      have hm0 : 0 < m.val := Fin.pos_iff_ne_zero.mpr (Finset.mem_filter.mp hm).2.1
      rw [Finset.inter_self, s.property]; simp [show k ≠ k - m.val by omega]
    · have hle : (s.val ∩ t.val).card ≤ k :=
        (Finset.card_le_card Finset.inter_subset_left).trans_eq s.property
      have hint_lt : (s.val ∩ t.val).card < k := lt_of_le_of_ne hle fun heq ↦ hst <| Subtype.ext <|
        (Finset.eq_of_subset_of_card_le Finset.inter_subset_left
            (by rw [s.property, heq])).symm.trans
          (Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [t.property, heq]))
      let m₀ : Fin (k + 1) := ⟨k - (s.val ∩ t.val).card, by omega⟩
      have hm₀_val : k - m₀.val = (s.val ∩ t.val).card := by dsimp [m₀]; omega
      have hm₀_ne : m₀ ≠ 0 := by intro h; have := congrArg Fin.val h; dsimp [m₀] at this; omega
      by_cases hmemS : (s.val ∩ t.val).card ∈ S
      · simp only [hadj_iff.mpr ⟨hst, hmemS⟩, ↓reduceIte, Complex.ofReal_one]
        rw [Finset.sum_eq_single m₀]
        · rw [hm₀_val]; simp
        · intro m _ hne
          have hne_c : (s.val ∩ t.val).card ≠ k - m.val := fun heq ↦ hne (by ext; dsimp [m₀]; omega)
          simp only [hne_c, ↓reduceIte]
        · exact fun habs ↦ False.elim (habs
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm₀_ne, hm₀_val.symm ▸ hmemS⟩))
      · have hnad : ¬ (⨆ i ∈ S, generalizedJohnsonGraph V k i).Adj s t :=
          fun h ↦ hmemS (hadj_iff.mp h).2
        simp only [hnad, ↓reduceIte, Complex.ofReal_zero]
        refine (Finset.sum_eq_zero fun m hm ↦ ?_).symm
        have hne_c : (s.val ∩ t.val).card ≠ k - m.val :=
          fun heq ↦ hmemS (heq ▸ (Finset.mem_filter.mp hm).2.2)
        simp only [hne_c, ↓reduceIte]
  rw [spectrumMultiset_def, ← Multiset.count_pos] at hθ
  have hcount := hE.root_count_charpoly_real_symm
    (isSymm_adjMatrix (⨆ i ∈ S, generalizedJohnsonGraph V k i)) M (fun _ ↦ 1) hmap θ
  rw [hcount] at hθ
  obtain ⟨j, hj, _⟩ := Finset.sum_pos_iff.mp hθ
  have hj_eq := (Finset.mem_filter.mp hj).2
  refine ⟨∑ m ∈ M, AssociationScheme.eberleinEigenvalue (Fintype.card V) k m.val j.val, ?_⟩
  rw [← hj_eq, Int.cast_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [one_mul, AssociationScheme.firstEigenmatrix_johnsonScheme h2k]; simp

/-- Every real adjacency eigenvalue of any finite union `S.sup (generalizedJohnsonGraph V k)`
(`S : Finset ℕ`, `2 * k ≤ Fintype.card V`) is an integer. -/
theorem exists_int_eq_of_mem_spectrumMultiset_sup_generalizedJohnsonGraph {k : ℕ}
    (h2k : 2 * k ≤ Fintype.card V) (S : Finset ℕ)
    [DecidableRel (S.sup (generalizedJohnsonGraph V k)).Adj] {θ : ℝ}
    (hθ : θ ∈ (S.sup (generalizedJohnsonGraph V k)).spectrumMultiset) :
    ∃ z : ℤ, (z : ℝ) = θ := by
  have heqG : S.sup (generalizedJohnsonGraph V k) =
      ⨆ i ∈ (S : Set ℕ), generalizedJohnsonGraph V k i := Finset.sup_eq_iSup S _
  classical
  have hadj : (S.sup (generalizedJohnsonGraph V k)).adjMatrix ℝ =
      (⨆ i ∈ (S : Set ℕ), generalizedJohnsonGraph V k i).adjMatrix ℝ := by
    ext s t; simp [adjMatrix_apply, heqG]
  have hθ' : θ ∈ (⨆ i ∈ (S : Set ℕ), generalizedJohnsonGraph V k i).spectrumMultiset := by
    rw [spectrumMultiset_def, ← hadj, ← spectrumMultiset_def]; exact hθ
  exact exists_int_eq_of_mem_spectrumMultiset_iSup_generalizedJohnsonGraph h2k (S : Set ℕ) hθ'

end GeneralizedJohnsonSpectrum

end SimpleGraph

/-! ### 5. Concrete Witnesses on `Fin 4` (`J(4, 2)`) -/

section ConcreteWitnesses

namespace AssociationScheme

/-- Concrete positive witness: `johnsonSchemeAdj (Fin 4) 2` is a symmetric `2`-class association
scheme on the `6`-element vertex set `{s : Finset (Fin 4) // s.card = 2}`. -/
theorem isSymmAssociationScheme_johnsonSchemeAdj_fin_four_two :
    IsSymmAssociationScheme 0 (johnsonSchemeAdj (Fin 4) 2) :=
  isSymmAssociationScheme_johnsonSchemeAdj (by decide)

/-- Explicit valencies `(1, 4, 1)` of `johnsonSchemeAdj (Fin 4) 2`. -/
theorem valency_johnsonSchemeAdj_fin_four_two :
    valency (johnsonSchemeAdj (Fin 4) 2) 0 = 1 ∧
    valency (johnsonSchemeAdj (Fin 4) 2) 1 = 4 ∧
    valency (johnsonSchemeAdj (Fin 4) 2) 2 = 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> · rw [valency_johnsonSchemeAdj (by decide)]; decide

/-- Explicit $3 \times 3$ Eberlein first eigenmatrix of `J(Fin 4, 2)`:
rows `(1, 4, 1)`, `(1, 0, -1)`, and `(1, -2, 1)`. -/
theorem firstEigenmatrix_johnsonScheme_fin_four_two :
    firstEigenmatrix (johnsonSchemeAdj (Fin 4) 2) (johnsonSchemeIdempotent (Fin 4) 2) 0 0 = 1 ∧
    firstEigenmatrix (johnsonSchemeAdj (Fin 4) 2) (johnsonSchemeIdempotent (Fin 4) 2) 0 1 = 4 ∧
    firstEigenmatrix (johnsonSchemeAdj (Fin 4) 2) (johnsonSchemeIdempotent (Fin 4) 2) 0 2 = 1 ∧
    firstEigenmatrix (johnsonSchemeAdj (Fin 4) 2) (johnsonSchemeIdempotent (Fin 4) 2) 1 0 = 1 ∧
    firstEigenmatrix (johnsonSchemeAdj (Fin 4) 2) (johnsonSchemeIdempotent (Fin 4) 2) 1 1 = 0 ∧
    firstEigenmatrix (johnsonSchemeAdj (Fin 4) 2) (johnsonSchemeIdempotent (Fin 4) 2) 1 2 = -1 ∧
    firstEigenmatrix (johnsonSchemeAdj (Fin 4) 2) (johnsonSchemeIdempotent (Fin 4) 2) 2 0 = 1 ∧
    firstEigenmatrix (johnsonSchemeAdj (Fin 4) 2) (johnsonSchemeIdempotent (Fin 4) 2) 2 1 = -2 ∧
    firstEigenmatrix (johnsonSchemeAdj (Fin 4) 2) (johnsonSchemeIdempotent (Fin 4) 2) 2 2 = 1 := by
  have heval (j m : Fin 3) :
      firstEigenmatrix (johnsonSchemeAdj (Fin 4) 2) (johnsonSchemeIdempotent (Fin 4) 2) j m =
        (eberleinEigenvalue 4 2 m.val j.val : ℂ) := by
    simpa [Fintype.card_fin] using
      firstEigenmatrix_johnsonScheme (V := Fin 4) (k := 2) (by decide) j m
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · rw [heval]; exact_mod_cast (by decide : eberleinEigenvalue 4 2 _ _ = _)

/-- Explicit harmonic multiplicities `(1, 3, 2)` of `johnsonSchemeIdempotent (Fin 4) 2`. -/
theorem multiplicity_johnsonSchemeIdempotent_fin_four_two :
    multiplicity (johnsonSchemeIdempotent (Fin 4) 2 0) = 1 ∧
    multiplicity (johnsonSchemeIdempotent (Fin 4) 2 1) = 3 ∧
    multiplicity (johnsonSchemeIdempotent (Fin 4) 2 2) = 2 := by
  have hE := isPrimitiveIdempotentBasis_johnsonSchemeIdempotent (V := Fin 4) (k := 2) (by decide)
  obtain ⟨hv0, hv1, hv2⟩ := valency_johnsonSchemeAdj_fin_four_two
  obtain ⟨_, _, _, hp10, hp11, hp12, hp20, hp21, hp22⟩ :=
    firstEigenmatrix_johnsonScheme_fin_four_two
  have hcard : Fintype.card {s : Finset (Fin 4) // s.card = 2} = 6 := by
    rw [SimpleGraph.card_finset_card_eq]; decide
  have hm1 : multiplicity (johnsonSchemeIdempotent (Fin 4) 2 1) = 3 := by
    have hrow := hE.row_orthogonality 1 1
    rw [Fin.sum_univ_three, hv0, hv1, hv2, hp10, hp11, hp12, hcard] at hrow; norm_num at hrow
    exact Nat.cast_injective (R := ℂ) (by linear_combination (2⁻¹ : ℂ) * hrow)
  have hm2 : multiplicity (johnsonSchemeIdempotent (Fin 4) 2 2) = 2 := by
    have hrow := hE.row_orthogonality 2 2
    rw [Fin.sum_univ_three, hv0, hv1, hv2, hp20, hp21, hp22, hcard] at hrow; norm_num at hrow
    exact Nat.cast_injective (R := ℂ) (by linear_combination (3⁻¹ : ℂ) * hrow)
  exact ⟨hE.multiplicity_j₀, hm1, hm2⟩

end AssociationScheme

namespace SimpleGraph

/-- Concrete PST witness on `kneserGraph (Fin 4) 2` from `{0, 1}` to `{2, 3}` at time `π / 2`. -/
theorem hasPerfectStateTransferAt_kneserGraph_fin_four_two :
    (kneserGraph (Fin 4) 2).HasPerfectStateTransferAt ⟨{0, 1}, by decide⟩ ⟨{2, 3}, by decide⟩
      (Real.pi / 2) := by
  have h := hasPerfectStateTransferAt_kneserGraph_of_card_eq_two_mul (V := Fin 4) (k := 2)
    (by decide) (by decide) ⟨{0, 1}, by decide⟩
  have hcomp : johnsonComplementVertex (V := Fin 4) (k := 2) (by decide) ⟨{0, 1}, by decide⟩ =
      ⟨{2, 3}, by decide⟩ := Subtype.ext (by decide)
  rwa [hcomp] at h

/-- Positive connectedness witness on `Fin 4` (`generalizedJohnsonGraph (Fin 4) 2 1`). -/
theorem connected_generalizedJohnsonGraph_fin_four_two_one :
    (generalizedJohnsonGraph (Fin 4) 2 1).Connected :=
  connected_generalizedJohnsonGraph (by decide) (by decide)

/-- Negative connectedness witness at `i = 0 = 2 * k - |V|`: `generalizedJohnsonGraph (Fin 4) 2 0`
is not connected. -/
theorem not_connected_generalizedJohnsonGraph_fin_four_two_zero :
    ¬ (generalizedJohnsonGraph (Fin 4) 2 0).Connected := by
  rw [generalizedJohnsonGraph_zero_right]; intro hconn
  have hn : Fintype.card (Fin 4) = 2 * 2 := by decide
  have hwalk : ∀ {a b : {s : Finset (Fin 4) // s.card = 2}}, (kneserGraph (Fin 4) 2).Walk a b →
      b = a ∨ b = johnsonComplementVertex hn a := by
    intro a b w; induction w with
    | nil => exact Or.inl rfl
    | @cons x y _ hxy _ ih =>
      rw [(kneserGraph_adj_iff_eq_johnsonComplementVertex (by decide) hn x y).mp hxy] at ih
      rcases ih with rfl | rfl
      · exact Or.inr rfl
      · rw [johnsonComplementVertex_apply_self]; exact Or.inl rfl
  obtain ⟨w⟩ := hconn.preconnected ⟨{0, 1}, by decide⟩ ⟨{0, 2}, by decide⟩
  rcases hwalk w with heq | heq
  · exact absurd (congrArg Subtype.val heq) (by decide)
  · have hval := congrArg Subtype.val heq
    rw [johnsonComplementVertex_val] at hval; exact absurd hval (by decide)

/-- Negative connectedness witness at `i = 2 = k`: `generalizedJohnsonGraph (Fin 4) 2 2` is not
connected. -/
theorem not_connected_generalizedJohnsonGraph_fin_four_two_two :
    ¬ (generalizedJohnsonGraph (Fin 4) 2 2).Connected := by
  rw [generalizedJohnsonGraph_self]; intro hconn
  have hbot : ∀ {a b : {s : Finset (Fin 4) // s.card = 2}},
      (⊥ : SimpleGraph {s : Finset (Fin 4) // s.card = 2}).Walk a b → a = b := by
    intro a b w; cases w with | nil => rfl | cons h _ => exact False.elim h
  obtain ⟨w⟩ := hconn.preconnected ⟨{0, 1}, by decide⟩ ⟨{0, 2}, by decide⟩
  exact absurd (congrArg Subtype.val (hbot w)) (by decide)

end SimpleGraph

end ConcreteWitnesses
