module

public import PaperLib.Combinatorics.PermutationPattern.SeparableTree
public import PaperLib.Combinatorics.StructuralDecomposition.Cograph

/-!
# Inversion Graphs of Separable Permutations and Binary Cotrees

Inversion graphs of permutations, their correspondence with cographs (`P₄`-free graphs), and
binary cotree enumeration and `⊕` (`0`-decoration) invariance:

1. **Inversion graphs (`PatternPerm.inversionGraph`)**: simple graph on `Fin π.size` whose edges are
   inversions of `π`, commuting with direct sum (`⊕g`), skew sum (`SimpleGraph.join`), and
   complement (`ᶜ`), pulling back along `PatternEmbedding`, and yielding
   `π.inversionGraph.IsCograph ↔ π.IsSeparablePerm` via explicit `pathGraph 4` isomorphisms onto
   `perm2413.inversionGraph` and `perm3142.inversionGraph`.
2. **Binary cotrees (`SignedBinTree.evalGraph`, `SignedIncBinTree.evalGraph`)**: interpreting `true`
   (`0`/`⊕`) as `⊕g` and `false` (`1`/`⊖`) as `SimpleGraph.join`, proving
   `T.evalGraph ≃g T.evalPerm.inversionGraph`, and proving invariance of the `0`-decoration count
   across isomorphic binary cotrees (`plusCount_eq_of_evalGraph_iso`).
3. **Cograph invariants and fiber identity (`SimpleGraph.cographZeroCount`, `incCotreeCount`)**:
   constructing binary cotrees for every nonempty finite cograph, proving
   `H.cographZeroCount = π.size - 1 - π.des` for every separable `π` with `π.inversionGraph ≃g H`,
   establishing the exact fiber sum identity
   `∑ π ∈ permsOfSize n with π.inversionGraph ≃g H, π.incBinTreeCount = H.incCotreeCount`, and
   giving concrete `[Nontrivial]` witnesses on `perm3412`, `perm2413`, `perm12`, `⊥`, `⊤`,
   `cycleGraph 4`, and `pathGraph 4`.

## Main declarations

- `PatternPerm.inversionGraph`, `PatternPerm.inversionGraph_def`,
  `PatternPerm.inversionGraph_adj`, `PatternPerm.inversionGraphDirectSumIso`,
  `PatternPerm.inversionGraphSkewSumIso`, `PatternPerm.inversionGraphComplementIso`,
  `PatternEmbedding.toInversionGraphEmbedding`,
  `PatternPerm.isCograph_inversionGraph_of_isSeparablePerm`,
  `PatternPerm.isCograph_inversionGraph_iff_isSeparablePerm`,
  `PatternPerm.isCotree_inversionGraph_of_isSeparablePerm`.
- `SignedBinTree.evalGraphType`, `SignedBinTree.evalGraphRaw`, `SignedBinTree.evalGraph`,
  `SignedBinTree.evalGraphIsoInversionGraph`, `SignedBinTree.flipSigns`,
  `SignedBinTree.plusCount_eq_of_evalGraphRaw_iso`, `SignedBinTree.plusCount_eq_of_evalGraph_iso`.
- `SignedIncBinTree.evalGraph`, `SignedIncBinTree.evalGraphIsoInversionGraph`,
  `SignedIncBinTree.plusCount_eq_of_evalGraph_iso`.
- `SimpleGraph.exists_signedIncBinTree_evalGraph_iso`,
  `SimpleGraph.isCograph_iff_exists_signedIncBinTree_evalGraph_iso`, `SimpleGraph.cographZeroCount`,
  `SimpleGraph.cographZeroCount_eq_plusCount_of_evalGraph_iso`,
  `SimpleGraph.cographZeroCount_eq_zero_of_not_isCograph`,
  `SimpleGraph.cographZeroCount_eq_sub_des_of_isSeparablePerm`,
  `SimpleGraph.cographZeroCount_eq_sub_des`, `SimpleGraph.incCotreeCount`,
  `SimpleGraph.incCotreeCount_pos_iff_isCograph`,
  `SimpleGraph.sum_incBinTreeCount_inversionGraph_iso`.

## References

* Valentin Féray, Kelvin Rivera-Lopez, *The permuton limit of random recursive separable
  permutations*, arXiv:2306.04278 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace PatternPerm

/-! ### 1. Inversion graphs and cographs -/

section InversionGraphs

/-- The inversion graph `G_π` of a permutation `π : PatternPerm` on `Fin π.size`: vertices `i` and
`j` are adjacent iff `(i, j)` forms an inversion (`i < j` and `π(j) < π(i)`, or symmetrically). -/
def inversionGraph (π : PatternPerm) : SimpleGraph (Fin π.size) where
  Adj i j := (i < j ∧ π.perm j < π.perm i) ∨ (j < i ∧ π.perm i < π.perm j)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ h.elim (fun h1 ↦ lt_irrefl _ h1.1) (fun h1 ↦ lt_irrefl _ h1.1)⟩

theorem inversionGraph_def (π : PatternPerm) :
    π.inversionGraph =
      { Adj := fun i j ↦ (i < j ∧ π.perm j < π.perm i) ∨ (j < i ∧ π.perm i < π.perm j)
        symm := ⟨fun _ _ h ↦ h.symm⟩
        loopless := ⟨fun _ h ↦
          h.elim (fun h1 ↦ lt_irrefl _ h1.1) (fun h1 ↦ lt_irrefl _ h1.1)⟩ } := rfl

@[simp, grind =] theorem inversionGraph_adj (π : PatternPerm) (i j : Fin π.size) :
    π.inversionGraph.Adj i j ↔
      (i < j ∧ π.perm j < π.perm i) ∨ (j < i ∧ π.perm i < π.perm j) := Iff.rfl

/-- Computable decidability of adjacency in `π.inversionGraph`. -/
instance instDecidableRelInversionGraphAdj (π : PatternPerm) :
    DecidableRel π.inversionGraph.Adj := fun _ _ ↦
  inferInstanceAs (Decidable ((_ < _ ∧ _ < _) ∨ (_ < _ ∧ _ < _)))

/-- The inversion graph of a direct sum `σ ⊕ τ` is isomorphic to the disjoint sum
`σ.inversionGraph ⊕g τ.inversionGraph`. -/
def inversionGraphDirectSumIso (σ τ : PatternPerm) :
    (σ.directSum τ).inversionGraph ≃g (σ.inversionGraph ⊕g τ.inversionGraph) :=
  let e : Fin σ.size ⊕ Fin τ.size ≃ Fin (σ.directSum τ).size :=
    finSumFinEquiv.trans (Fin.castOrderIso (size_directSum σ τ).symm).toEquiv
  SimpleGraph.Iso.symm
    { toEquiv := e
      map_rel_iff' := fun {x y} ↦ by
        have hL (a : Fin σ.size) : (e (.inl a)).val = a.val := by
          simp only [e, Equiv.trans_apply, finSumFinEquiv_apply_left]; rfl
        have hR (b : Fin τ.size) : (e (.inr b)).val = σ.size + b.val := by
          simp only [e, Equiv.trans_apply, finSumFinEquiv_apply_right]; rfl
        have hvL (a : Fin σ.size) : ((σ.directSum τ).perm (e (.inl a))).val = (σ.perm a).val := by
          have he : e (.inl a) = Fin.castAdd τ.size a := Fin.ext (hL a)
          rw [he, perm_directSum_castAdd]; rfl
        have hvR (b : Fin τ.size) :
            ((σ.directSum τ).perm (e (.inr b))).val = σ.size + (τ.perm b).val := by
          have he : e (.inr b) = Fin.natAdd σ.size b := Fin.ext (hR b)
          rw [he, perm_directSum_natAdd]; rfl
        rcases x with i | i <;> rcases y with j | j
        · simp only [inversionGraph_adj, SimpleGraph.sum_adj_inl, Fin.lt_def, hL, hvL]
        · simp only [inversionGraph_adj, SimpleGraph.not_adj_sum_inl_inr, iff_false, not_or,
            not_and, not_lt, Fin.lt_def, hL, hR, hvL, hvR]
          have h1 := (σ.perm i).isLt
          exact ⟨fun _ ↦ by omega, fun h ↦ absurd h (by omega)⟩
        · simp only [inversionGraph_adj, SimpleGraph.sum_adj, iff_false, not_or,
            not_and, not_lt, Fin.lt_def, hL, hR, hvL, hvR]
          have h1 := (σ.perm j).isLt
          exact ⟨fun h ↦ absurd h (by omega), fun _ ↦ by omega⟩
        · simp only [inversionGraph_adj, SimpleGraph.sum_adj_inr, Fin.lt_def, hR, hvR,
            Nat.add_lt_add_iff_left] }

/-- The inversion graph of a skew sum `σ ⊖ τ` is isomorphic to the complete join
`σ.inversionGraph.join τ.inversionGraph`. -/
def inversionGraphSkewSumIso (σ τ : PatternPerm) :
    (σ.skewSum τ).inversionGraph ≃g (σ.inversionGraph.join τ.inversionGraph) :=
  let e : Fin σ.size ⊕ Fin τ.size ≃ Fin (σ.skewSum τ).size :=
    finSumFinEquiv.trans (Fin.castOrderIso (size_skewSum σ τ).symm).toEquiv
  SimpleGraph.Iso.symm
    { toEquiv := e
      map_rel_iff' := fun {x y} ↦ by
        have hL (a : Fin σ.size) : (e (.inl a)).val = a.val := by
          simp only [e, Equiv.trans_apply, finSumFinEquiv_apply_left]; rfl
        have hR (b : Fin τ.size) : (e (.inr b)).val = σ.size + b.val := by
          simp only [e, Equiv.trans_apply, finSumFinEquiv_apply_right]; rfl
        have hvL (a : Fin σ.size) :
            ((σ.skewSum τ).perm (e (.inl a))).val = τ.size + (σ.perm a).val := by
          have he : e (.inl a) = Fin.castAdd τ.size a := Fin.ext (hL a)
          rw [he, perm_skewSum_castAdd]; simp [Nat.add_comm]
        have hvR (b : Fin τ.size) : ((σ.skewSum τ).perm (e (.inr b))).val = (τ.perm b).val := by
          have he : e (.inr b) = Fin.natAdd σ.size b := Fin.ext (hR b)
          rw [he, perm_skewSum_natAdd]; rfl
        rcases x with i | i <;> rcases y with j | j
        · simp only [inversionGraph_adj, SimpleGraph.join_adj_inl, Fin.lt_def, hL, hvL,
            Nat.add_lt_add_iff_left]
        · simp only [inversionGraph_adj, SimpleGraph.join_adj_inl_inr, iff_true, Fin.lt_def]
          rw [hL, hR, hvL, hvR]
          have h1 := (τ.perm j).isLt
          exact Or.inl ⟨by omega, by omega⟩
        · simp only [inversionGraph_adj, SimpleGraph.join_adj_inr_inl, iff_true, Fin.lt_def]
          rw [hL, hR, hvL, hvR]
          have h1 := (τ.perm i).isLt
          exact Or.inr ⟨by omega, by omega⟩
        · simp only [inversionGraph_adj, SimpleGraph.join_adj_inr, Fin.lt_def, hR, hvR,
            Nat.add_lt_add_iff_left] }

/-- The inversion graph of the complement `πᶜ` is isomorphic to the graph complement
`π.inversionGraphᶜ`. -/
def inversionGraphComplementIso (π : PatternPerm) :
    π.complement.inversionGraph ≃g π.inversionGraphᶜ where
  toEquiv := (Fin.castOrderIso (size_complement π)).toEquiv
  map_rel_iff' {i j} := by
    have hv : ∀ a : Fin π.complement.size,
        (π.complement.perm a).val = π.size - 1 - (π.perm (a.cast (size_complement π))).val :=
      fun a ↦ by
        change ((π.perm (a.cast (size_complement π))).rev).val = _
        have := (π.perm (a.cast (size_complement π))).isLt
        rw [Fin.val_rev]; omega
    have hlt_lt : ∀ a b : Fin π.complement.size,
        π.complement.perm a < π.complement.perm b ↔
          π.perm (b.cast (size_complement π)) < π.perm (a.cast (size_complement π)) := fun a b ↦ by
      have ha := (π.perm (a.cast (size_complement π))).isLt
      have hb := (π.perm (b.cast (size_complement π))).isLt
      simp only [Fin.lt_def, hv]
      omega
    change (i.cast (size_complement π) ≠ j.cast (size_complement π) ∧
        ¬ π.inversionGraph.Adj (i.cast (size_complement π)) (j.cast (size_complement π))) ↔
      π.complement.inversionGraph.Adj i j
    simp only [inversionGraph_adj, ne_eq, not_or, not_and, not_lt, hlt_lt, Fin.lt_def,
      Fin.val_cast]
    have hinj : ∀ a b : Fin π.complement.size,
        (π.perm (a.cast (size_complement π))).val = (π.perm (b.cast (size_complement π))).val →
          a.val = b.val := fun a b h ↦ by
      have := congrArg Fin.val (π.perm.injective (Fin.ext h))
      simpa only [Fin.val_cast] using this
    constructor
    · rintro ⟨hne, h1, h2⟩
      have hnev : i.val ≠ j.val := fun h ↦ hne (Fin.ext (by simpa only [Fin.val_cast] using h))
      rcases lt_or_gt_of_ne hnev with h | h
      · exact Or.inl ⟨h, lt_of_le_of_ne (h1 h) fun he ↦ hnev (hinj i j he)⟩
      · exact Or.inr ⟨h, lt_of_le_of_ne (h2 h) fun he ↦ hnev (hinj j i he).symm⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨fun h ↦ h1.ne (congrArg Fin.val h), fun _ ↦ h2.le, fun h3 ↦ (lt_asymm h1 h3).elim⟩
      · exact ⟨fun h ↦ h1.ne' (congrArg Fin.val h), fun h3 ↦ (lt_asymm h1 h3).elim, fun _ ↦ h2.le⟩

end InversionGraphs

end PatternPerm

/-- Every pattern embedding `f : PatternEmbedding σ π` induces an induced subgraph embedding
`σ.inversionGraph ↪g π.inversionGraph`. -/
def PatternEmbedding.toInversionGraphEmbedding {σ π : PatternPerm} (f : PatternEmbedding σ π) :
    σ.inversionGraph ↪g π.inversionGraph where
  toEmbedding := f.toOrderEmbedding.toEmbedding
  map_rel_iff' {i j} := by
    simp [PatternPerm.inversionGraph_adj, f.strictMono.lt_iff_lt, f.perm_apply_lt_iff]

namespace PatternPerm

section CographCharacterization

/-- Explicit induced graph isomorphism `pathGraph 4 ≃g perm2413.inversionGraph` (`0,2,1,3`). -/
def pathGraphFourIsoPerm2413InversionGraph :
    SimpleGraph.pathGraph 4 ≃g perm2413.inversionGraph where
  toEquiv := Equiv.swap 1 2
  map_rel_iff' {i j} := by fin_cases i <;> fin_cases j <;> decide

/-- Explicit induced graph isomorphism `pathGraph 4 ≃g perm3142.inversionGraph` (`1,0,3,2`). -/
def pathGraphFourIsoPerm3142InversionGraph :
    SimpleGraph.pathGraph 4 ≃g perm3142.inversionGraph where
  toEquiv :=
    ({ toFun := ![1, 0, 3, 2]
       invFun := ![1, 0, 3, 2]
       left_inv := by decide
       right_inv := by decide } : Fin 4 ≃ Fin 4).trans
      (Fin.castOrderIso size_perm3142.symm).toEquiv
  map_rel_iff' {i j} := by fin_cases i <;> fin_cases j <;> decide

/-- The inversion graph of every separable permutation is a cograph (`P₄`-free). -/
theorem isCograph_inversionGraph_of_isSeparablePerm {π : PatternPerm}
    (hsep : π.IsSeparablePerm) : π.inversionGraph.IsCograph := by
  suffices ∀ n : ℕ, ∀ π : PatternPerm, π.size = n → π.IsSeparablePerm →
      π.inversionGraph.IsCograph from this π.size π rfl hsep
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro π hn hsep
    by_cases h1 : π.size = 1
    · have : Subsingleton (Fin π.size) := ⟨fun a b ↦ Fin.ext (by omega)⟩
      exact SimpleGraph.isCograph_of_subsingleton
    · have hsz : 1 < π.size := by have := π.size_pos; omega
      rcases exists_directSum_or_skewSum_of_isSeparablePerm hsep hsz with
        ⟨σ, τ, hσlt, hτlt, rfl⟩ | ⟨σ, τ, hσlt, hτlt, rfl⟩
      · obtain ⟨hσs, hτs⟩ := (isSeparablePerm_directSum_iff σ τ).mp hsep
        have hcσ := ih σ.size (hn ▸ hσlt) σ rfl hσs
        have hcτ := ih τ.size (hn ▸ hτlt) τ rfl hτs
        exact (inversionGraphDirectSumIso σ τ).isCograph_iff.mpr (hcσ.sum hcτ)
      · obtain ⟨hσs, hτs⟩ := (isSeparablePerm_skewSum_iff σ τ).mp hsep
        have hcσ := ih σ.size (hn ▸ hσlt) σ rfl hσs
        have hcτ := ih τ.size (hn ▸ hτlt) τ rfl hτs
        exact (inversionGraphSkewSumIso σ τ).isCograph_iff.mpr (hcσ.join hcτ)

/-- A permutation's inversion graph is a cograph if and only if the permutation is separable. -/
theorem isCograph_inversionGraph_iff_isSeparablePerm (π : PatternPerm) :
    π.inversionGraph.IsCograph ↔ π.IsSeparablePerm := by
  refine ⟨fun hcog ↦ ?_, isCograph_inversionGraph_of_isSeparablePerm⟩
  rw [isSeparablePerm_iff, avoids_iff, avoids_iff]
  refine ⟨fun h2413 ↦ ?_, fun h3142 ↦ ?_⟩
  · obtain ⟨f⟩ := h2413
    exact hcog.false (f.toInversionGraphEmbedding.comp
      pathGraphFourIsoPerm2413InversionGraph.toEmbedding)
  · obtain ⟨f⟩ := h3142
    exact hcog.false (f.toInversionGraphEmbedding.comp
      pathGraphFourIsoPerm3142InversionGraph.toEmbedding)

/-- Every separable permutation has a cotree-generated inversion graph. -/
theorem isCotree_inversionGraph_of_isSeparablePerm {π : PatternPerm}
    (hsep : π.IsSeparablePerm) : π.inversionGraph.IsCotree :=
  (isCograph_inversionGraph_of_isSeparablePerm hsep).isCotree

end CographCharacterization

end PatternPerm

/-! ### 2. Binary cotrees and invariance of the `0`-decoration (`⊕`) count -/

namespace SignedBinTree

section EvalGraph

/-- Leaf-indexed vertex type of a `SignedBinTree`: `Fin 1` at leaves, disjoint sum at nodes. -/
def evalGraphType : SignedBinTree → Type
  | .leaf => Fin 1
  | .node _ _ l r => l.evalGraphType ⊕ r.evalGraphType

/-- Computable `Fintype` instance on `t.evalGraphType`. -/
instance instFintypeEvalGraphType (t : SignedBinTree) : Fintype t.evalGraphType :=
  match t with
  | .leaf => inferInstanceAs (Fintype (Fin 1))
  | .node _ _ l r =>
    let _ := instFintypeEvalGraphType l
    let _ := instFintypeEvalGraphType r
    inferInstanceAs (Fintype (l.evalGraphType ⊕ r.evalGraphType))

/-- Computable `DecidableEq` instance on `t.evalGraphType`. -/
instance instDecidableEqEvalGraphType (t : SignedBinTree) : DecidableEq t.evalGraphType :=
  match t with
  | .leaf => inferInstanceAs (DecidableEq (Fin 1))
  | .node _ _ l r =>
    let _ := instDecidableEqEvalGraphType l
    let _ := instDecidableEqEvalGraphType r
    inferInstanceAs (DecidableEq (l.evalGraphType ⊕ r.evalGraphType))

/-- Every `t.evalGraphType` is nonempty. -/
instance instNonemptyEvalGraphType (t : SignedBinTree) : Nonempty t.evalGraphType :=
  match t with
  | .leaf => ⟨(0 : Fin 1)⟩
  | .node _ _ l _ =>
    let _ := instNonemptyEvalGraphType l
    ⟨Sum.inl (Classical.arbitrary _)⟩

/-- Canonical bijection from `t.evalGraphType` to `Fin t.leafCount`. -/
def evalLeafEquiv : (t : SignedBinTree) → t.evalGraphType ≃ Fin t.leafCount
  | .leaf => Equiv.refl (Fin 1)
  | .node _ _ l r => (l.evalLeafEquiv.sumCongr r.evalLeafEquiv).trans finSumFinEquiv

/-- The cardinality of `t.evalGraphType` equals `t.leafCount`. -/
theorem card_evalGraphType (t : SignedBinTree) :
    Fintype.card t.evalGraphType = t.leafCount := by
  rw [Fintype.card_congr t.evalLeafEquiv, Fintype.card_fin]

/-- Evaluate a `SignedBinTree` to a simple graph on `t.evalGraphType` (`true` = `⊕g`,
`false` = `.join`). -/
def evalGraphRaw : (t : SignedBinTree) → SimpleGraph t.evalGraphType
  | .leaf => (⊥ : SimpleGraph (Fin 1))
  | .node _ true l r => l.evalGraphRaw ⊕g r.evalGraphRaw
  | .node _ false l r => l.evalGraphRaw.join r.evalGraphRaw

/-- Computable decidability of adjacency in `t.evalGraphRaw`. -/
instance instDecidableRelEvalGraphRawAdj : (t : SignedBinTree) → DecidableRel t.evalGraphRaw.Adj
  | .leaf => inferInstanceAs (DecidableRel (⊥ : SimpleGraph (Fin 1)).Adj)
  | .node _ true l r =>
    let _ := instDecidableRelEvalGraphRawAdj l
    let _ := instDecidableRelEvalGraphRawAdj r
    fun x y ↦ match x, y with
      | .inl a, .inl b => ‹DecidableRel l.evalGraphRaw.Adj› a b
      | .inr a, .inr b => ‹DecidableRel r.evalGraphRaw.Adj› a b
      | .inl _, .inr _ => isFalse (SimpleGraph.not_adj_sum_inl_inr _ _)
      | .inr _, .inl _ => isFalse (fun h ↦ SimpleGraph.not_adj_sum_inl_inr _ _ h.symm)
  | .node _ false l r =>
    let _ := instDecidableRelEvalGraphRawAdj l
    let _ := instDecidableRelEvalGraphRawAdj r
    SimpleGraph.instDecidableRelJoinAdj l.evalGraphRaw r.evalGraphRaw

/-- Evaluate a `SignedBinTree` to a simple graph on `Fin t.leafCount`. -/
def evalGraph (t : SignedBinTree) : SimpleGraph (Fin t.leafCount) :=
  t.evalGraphRaw.comap t.evalLeafEquiv.symm

/-- Computable decidability of adjacency in `t.evalGraph`. -/
instance instDecidableRelEvalGraphAdj (t : SignedBinTree) : DecidableRel t.evalGraph.Adj :=
  fun x y ↦ instDecidableRelEvalGraphRawAdj t (t.evalLeafEquiv.symm x) (t.evalLeafEquiv.symm y)

/-- Canonical graph isomorphism `t.evalGraphRaw ≃g t.evalGraph`. -/
def evalGraphIso (t : SignedBinTree) : t.evalGraphRaw ≃g t.evalGraph where
  toEquiv := t.evalLeafEquiv
  map_rel_iff' {x y} := by simp [evalGraph]

/-- Evaluating a `SignedBinTree` to a graph agrees up to isomorphism with the inversion graph of
`t.evalPerm`. -/
def evalGraphIsoInversionGraph :
    (t : SignedBinTree) → t.evalGraph ≃g t.evalPerm.inversionGraph
  | .leaf =>
    { toEquiv := Equiv.refl (Fin 1)
      map_rel_iff' := fun {i j} ↦ by
        fin_cases i; fin_cases j
        exact iff_of_false (PatternPerm.perm1.inversionGraph.loopless.irrefl _)
          (SignedBinTree.leaf.evalGraph.loopless.irrefl _) }
  | .node _ true l r =>
    let hiso := (SimpleGraph.Iso.sumCongr
      l.evalGraphIsoInversionGraph r.evalGraphIsoInversionGraph).trans
      (PatternPerm.inversionGraphDirectSumIso l.evalPerm r.evalPerm).symm
    ((evalGraphIso (node _ true l r)).symm).trans
      ((SimpleGraph.Iso.sumCongr l.evalGraphIso r.evalGraphIso).trans hiso)
  | .node _ false l r =>
    let hiso := (SimpleGraph.Iso.joinCongr
      l.evalGraphIsoInversionGraph r.evalGraphIsoInversionGraph).trans
      (PatternPerm.inversionGraphSkewSumIso l.evalPerm r.evalPerm).symm
    ((evalGraphIso (node _ false l r)).symm).trans
      ((SimpleGraph.Iso.joinCongr l.evalGraphIso r.evalGraphIso).trans hiso)

/-- Every graph evaluated from a `SignedBinTree` is cotree-generated. -/
theorem isCotree_evalGraph (t : SignedBinTree) : t.evalGraph.IsCotree :=
  (t.evalGraphIsoInversionGraph.symm.isCotree_iff).mp
    (PatternPerm.isCotree_inversionGraph_of_isSeparablePerm t.isSeparablePerm_evalPerm)

/-- Every graph evaluated from a `SignedBinTree` is a cograph. -/
theorem isCograph_evalGraph (t : SignedBinTree) : t.evalGraph.IsCograph :=
  t.isCotree_evalGraph.isCograph

end EvalGraph

section CotreeInvariance

/-- Flip every internal-node decoration `⊕ ↔ ⊖` in a `SignedBinTree`. -/
def flipSigns : SignedBinTree → SignedBinTree
  | .leaf => .leaf
  | .node lab s l r => .node lab (!s) l.flipSigns r.flipSigns

@[simp, grind =] theorem internalCount_flipSigns (t : SignedBinTree) :
    t.flipSigns.internalCount = t.internalCount := by
  induction t with | leaf => rfl | node _ _ _ _ ihl ihr => simp [flipSigns, ihl, ihr]

@[simp, grind =] theorem leafCount_flipSigns (t : SignedBinTree) :
    t.flipSigns.leafCount = t.leafCount := by
  induction t with | leaf => rfl | node _ _ _ _ ihl ihr => simp [flipSigns, ihl, ihr]

@[simp, grind =] theorem plusCount_flipSigns (t : SignedBinTree) :
    t.flipSigns.plusCount = t.minusCount := by
  induction t with
  | leaf => rfl
  | node _ s _ _ ihl ihr => cases s <;> simp [flipSigns, ihl, ihr]

@[simp, grind =] theorem minusCount_flipSigns (t : SignedBinTree) :
    t.flipSigns.minusCount = t.plusCount := by
  induction t with
  | leaf => rfl
  | node _ s _ _ ihl ihr => cases s <;> simp [flipSigns, ihl, ihr]

/-- Flipping all node signs complements `evalGraphRaw`. -/
def evalGraphRawFlipSignsIso : (t : SignedBinTree) → t.flipSigns.evalGraphRaw ≃g t.evalGraphRawᶜ
  | .leaf =>
    { toEquiv := Equiv.refl (Fin 1)
      map_rel_iff' := fun {i j} ↦ by fin_cases i; fin_cases j; simp [flipSigns, evalGraphRaw] }
  | .node _ true l r =>
    (SimpleGraph.Iso.joinCongr (evalGraphRawFlipSignsIso l) (evalGraphRawFlipSignsIso r)).trans
      { toEquiv := Equiv.refl _
        map_rel_iff' := by
          intro x y
          rw [← SimpleGraph.compl_sum_eq_join_compl]
          rfl }
  | .node _ false l r =>
    (SimpleGraph.Iso.sumCongr (evalGraphRawFlipSignsIso l) (evalGraphRawFlipSignsIso r)).trans
      { toEquiv := Equiv.refl _
        map_rel_iff' := by
          intro x y
          rw [← SimpleGraph.compl_join_eq_sum_compl]
          rfl }

private lemma preconnected_join {V W : Type*} [Nonempty V] [Nonempty W]
    (G : SimpleGraph V) (H : SimpleGraph W) : (G.join H).Preconnected := by
  intro x y
  rcases x with u | w <;> rcases y with u' | w'
  · obtain ⟨w₀⟩ := ‹Nonempty W›
    exact (SimpleGraph.Adj.reachable (SimpleGraph.join_adj_inl_inr u w₀)).trans
      (SimpleGraph.Adj.reachable (SimpleGraph.join_adj_inr_inl w₀ u'))
  · exact SimpleGraph.Adj.reachable (SimpleGraph.join_adj_inl_inr u w')
  · exact SimpleGraph.Adj.reachable (SimpleGraph.join_adj_inr_inl w u')
  · obtain ⟨u₀⟩ := ‹Nonempty V›
    exact (SimpleGraph.Adj.reachable (SimpleGraph.join_adj_inr_inl w u₀)).trans
      (SimpleGraph.Adj.reachable (SimpleGraph.join_adj_inl_inr u₀ w'))

private lemma iso_preconnected_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.Preconnected ↔ H.Preconnected :=
  ⟨fun h x y ↦ by
    obtain ⟨w⟩ := h (e.symm x) (e.symm y)
    exact ⟨by simpa using w.map e.toHom⟩,
   fun h x y ↦ by
    obtain ⟨w⟩ := h (e x) (e y)
    exact ⟨by simpa using w.map e.symm.toHom⟩⟩

/-- Induced sub-cotree on a nonempty subset `S` of `t.evalGraphType`. -/
noncomputable def induce :
    (t : SignedBinTree) → (S : Set t.evalGraphType) → S.Nonempty → SignedBinTree
  | .leaf, _, _ => .leaf
  | .node lab s l r, S, hS => by
    classical
    let SL : Set l.evalGraphType := Sum.inl ⁻¹' S
    let SR : Set r.evalGraphType := Sum.inr ⁻¹' S
    exact if hL : SL.Nonempty then
      if hR : SR.Nonempty then .node lab s (l.induce SL hL) (r.induce SR hR)
      else l.induce SL hL
    else
      if hR : SR.Nonempty then r.induce SR hR
      else .leaf

private lemma nonempty_preimage_inl_or_inr {V W : Type*} {S : Set (V ⊕ W)} (hS : S.Nonempty) :
    (Sum.inl ⁻¹' S).Nonempty ∨ (Sum.inr ⁻¹' S).Nonempty := by
  obtain ⟨x | y, hx⟩ := hS
  · exact Or.inl ⟨x, hx⟩
  · exact Or.inr ⟨y, hx⟩

private lemma induce_evalGraphRaw_iso :
    ∀ (t : SignedBinTree) (S : Set t.evalGraphType) (hS : S.Nonempty),
      Nonempty ((t.induce S hS).evalGraphRaw ≃g t.evalGraphRaw.induce S)
  | .leaf, S, hS => by
    let eS : Fin 1 ≃ S :=
      { toFun := fun _ ↦ ⟨Classical.choose hS, Classical.choose_spec hS⟩
        invFun := fun _ ↦ (0 : Fin 1)
        left_inv := fun (a : Fin 1) ↦ Subsingleton.elim (0 : Fin 1) a
        right_inv := fun ⟨a, _⟩ ↦ Subtype.ext (Subsingleton.elim (α := Fin 1) _ a) }
    refine ⟨{ toEquiv := eS, map_rel_iff' := fun {a b} ↦ ?_ }⟩
    change (⊥ : SimpleGraph (Fin 1)).Adj (eS a).val (eS b).val ↔
      (⊥ : SimpleGraph (Fin 1)).Adj a b
    have hab : (a : Fin 1) = b := Subsingleton.elim (α := Fin 1) a b
    rw [hab]
    exact ⟨fun h ↦ (⊥ : SimpleGraph (Fin 1)).loopless.irrefl _ h,
      fun h ↦ (⊥ : SimpleGraph (Fin 1)).loopless.irrefl _ h⟩
  | .node lab s l r, S, hS => by
    classical
    let SL : Set l.evalGraphType := Sum.inl ⁻¹' S
    let SR : Set r.evalGraphType := Sum.inr ⁻¹' S
    dsimp only [induce]
    by_cases hL : SL.Nonempty <;> by_cases hR : SR.Nonempty
    · rw [dite_eq_left hL, dite_eq_left hR]
      obtain ⟨eL⟩ := induce_evalGraphRaw_iso l SL hL
      obtain ⟨eR⟩ := induce_evalGraphRaw_iso r SR hR
      let eType : (l.induce SL hL).evalGraphType ⊕ (r.induce SR hR).evalGraphType ≃ S :=
        { toFun := fun x ↦ match x with
            | .inl u => ⟨.inl (eL u).val, (eL u).property⟩
            | .inr v => ⟨.inr (eR v).val, (eR v).property⟩
          invFun := fun z ↦ match z with
            | ⟨.inl u, hu⟩ => .inl (eL.symm ⟨u, hu⟩)
            | ⟨.inr v, hv⟩ => .inr (eR.symm ⟨v, hv⟩)
          left_inv := fun x ↦ by cases x <;> simp
          right_inv := fun z ↦ by rcases z with ⟨u | v, h⟩ <;> simp }
      refine ⟨{ toEquiv := eType, map_rel_iff' := fun {x y} ↦ ?_ }⟩
      cases s <;> rcases x with u | u <;> rcases y with v | v
      · exact eL.map_rel_iff
      · exact iff_of_true trivial trivial
      · exact iff_of_true trivial trivial
      · exact eR.map_rel_iff
      · exact eL.map_rel_iff
      · exact iff_of_false (SimpleGraph.not_adj_sum_inl_inr (G := l.evalGraphRaw)
            (H := r.evalGraphRaw) (eL u).val (eR v).val)
          (SimpleGraph.not_adj_sum_inl_inr (G := (l.induce SL hL).evalGraphRaw)
            (H := (r.induce SR hR).evalGraphRaw) u v)
      · exact iff_of_false (fun h ↦ SimpleGraph.not_adj_sum_inl_inr (G := l.evalGraphRaw)
            (H := r.evalGraphRaw) (eL v).val (eR u).val h.symm)
          (fun h ↦ SimpleGraph.not_adj_sum_inl_inr (G := (l.induce SL hL).evalGraphRaw)
            (H := (r.induce SR hR).evalGraphRaw) v u h.symm)
      · exact eR.map_rel_iff
    · rw [dite_eq_left hL, dite_eq_right hR]
      obtain ⟨eL⟩ := induce_evalGraphRaw_iso l SL hL
      let eType : (l.induce SL hL).evalGraphType ≃ S :=
        { toFun := fun u ↦ ⟨.inl (eL u).val, (eL u).property⟩
          invFun := fun z ↦ match z with
            | ⟨.inl u, hu⟩ => eL.symm ⟨u, hu⟩
            | ⟨.inr v, hv⟩ => False.elim (hR ⟨v, hv⟩)
          left_inv := fun u ↦ by simp
          right_inv := fun z ↦ by
            rcases z with ⟨u | v, h⟩
            · simp
            · exact False.elim (hR ⟨v, h⟩) }
      refine ⟨{ toEquiv := eType, map_rel_iff' := fun {x y} ↦ ?_ }⟩
      cases s <;> exact eL.map_rel_iff
    · rw [dite_eq_right hL, dite_eq_left hR]
      obtain ⟨eR⟩ := induce_evalGraphRaw_iso r SR hR
      let eType : (r.induce SR hR).evalGraphType ≃ S :=
        { toFun := fun v ↦ ⟨.inr (eR v).val, (eR v).property⟩
          invFun := fun z ↦ match z with
            | ⟨.inl u, hu⟩ => False.elim (hL ⟨u, hu⟩)
            | ⟨.inr v, hv⟩ => eR.symm ⟨v, hv⟩
          left_inv := fun v ↦ by simp
          right_inv := fun z ↦ by
            rcases z with ⟨u | v, h⟩
            · exact False.elim (hL ⟨u, h⟩)
            · simp }
      refine ⟨{ toEquiv := eType, map_rel_iff' := fun {x y} ↦ ?_ }⟩
      cases s <;> exact eR.map_rel_iff
    · exact ((nonempty_preimage_inl_or_inr hS).elim hL hR).elim

private lemma induce_leafCount_le :
    ∀ (t : SignedBinTree) (S : Set t.evalGraphType) (hS : S.Nonempty),
      (t.induce S hS).leafCount ≤ t.leafCount
  | .leaf, _, _ => le_rfl
  | .node _ _ l r, S, hS => by
    classical
    dsimp only [induce]
    split_ifs with hL hR hR
    · exact Nat.add_le_add (induce_leafCount_le l _ hL) (induce_leafCount_le r _ hR)
    · exact (induce_leafCount_le l _ hL).trans (Nat.le_add_right _ _)
    · exact (induce_leafCount_le r _ hR).trans (Nat.le_add_left _ _)
    · exact ((nonempty_preimage_inl_or_inr hS).elim hL hR).elim

private lemma induce_plusCount_eq_of_eq_univ :
    ∀ (t : SignedBinTree) {S : Set t.evalGraphType} (hS : S.Nonempty),
      S = Set.univ → (t.induce S hS).plusCount = t.plusCount
  | .leaf, _, _, _ => rfl
  | .node lab s l r, S, hS, huniv => by
    subst huniv
    classical
    have hL : (Sum.inl ⁻¹' (Set.univ : Set (node lab s l r).evalGraphType)).Nonempty :=
      ⟨Classical.arbitrary _, Set.mem_univ _⟩
    have hR : (Sum.inr ⁻¹' (Set.univ : Set (node lab s l r).evalGraphType)).Nonempty :=
      ⟨Classical.arbitrary _, Set.mem_univ _⟩
    dsimp only [induce]
    rw [dite_eq_left hL, dite_eq_left hR, plusCount_node, plusCount_node]
    rw [induce_plusCount_eq_of_eq_univ l hL rfl, induce_plusCount_eq_of_eq_univ r hR rfl]

private def IsClopenIn {V : Type*} (G : SimpleGraph V) (S : Set V) : Prop :=
  ∀ ⦃u v : V⦄, u ∈ S → v ∉ S → ¬ G.Adj u v

private noncomputable def optPlus (t : SignedBinTree) (S : Set t.evalGraphType) : ℕ := by
  classical exact if h : S.Nonempty then (t.induce S h).plusCount + 1 else 0

private lemma optPlus_node_true (lab : ℕ) (l r : SignedBinTree)
    (S : Set (node lab true l r).evalGraphType) :
    optPlus (node lab true l r) S =
      optPlus l (Sum.inl ⁻¹' S) + optPlus r (Sum.inr ⁻¹' S) := by
  classical
  let SL : Set l.evalGraphType := Sum.inl ⁻¹' S
  let SR : Set r.evalGraphType := Sum.inr ⁻¹' S
  by_cases hS : S.Nonempty
  · rw [optPlus, dite_eq_left hS]
    dsimp only [induce]
    by_cases hL : SL.Nonempty <;> by_cases hR : SR.Nonempty
    · rw [dite_eq_left hL, dite_eq_left hR, plusCount_node, optPlus, dite_eq_left hL,
        optPlus, dite_eq_left hR]
      simp only [↓reduceIte]; omega
    · rw [dite_eq_left hL, dite_eq_right hR, optPlus, dite_eq_left hL, optPlus, dite_eq_right hR]
    · rw [dite_eq_right hL, dite_eq_left hR, optPlus, dite_eq_right hL, optPlus, dite_eq_left hR]
      omega
    · exact ((nonempty_preimage_inl_or_inr hS).elim hL hR).elim
  · have hL : ¬ SL.Nonempty := fun ⟨u, hu⟩ ↦ hS ⟨.inl u, hu⟩
    have hR : ¬ SR.Nonempty := fun ⟨v, hv⟩ ↦ hS ⟨.inr v, hv⟩
    rw [optPlus, dite_eq_right hS, optPlus, dite_eq_right hL, optPlus, dite_eq_right hR]

private lemma optPlus_add_compl :
    ∀ (t : SignedBinTree) {S : Set t.evalGraphType},
      IsClopenIn t.evalGraphRaw S → optPlus t S + optPlus t Sᶜ = t.plusCount + 1
  | .leaf, S, _ => by
    classical
    by_cases hS : (S : Set (Fin 1)).Nonempty
    · have huniv : (S : Set (Fin 1)) = Set.univ := Set.eq_univ_of_forall fun y ↦ by
        obtain ⟨x, hx⟩ := hS; exact Subsingleton.elim (α := Fin 1) x y ▸ hx
      have hSc : ¬ ((S : Set (Fin 1))ᶜ).Nonempty := by rw [huniv, Set.compl_univ]; simp
      rw [optPlus, dite_eq_left hS, optPlus, dite_eq_right hSc]
      simp [induce]
    · have hemp : (S : Set (Fin 1)) = ∅ := Set.not_nonempty_iff_eq_empty.mp hS
      have hSc : ((S : Set (Fin 1))ᶜ).Nonempty := by
        rw [hemp, Set.compl_empty]; exact ⟨(0 : Fin 1), trivial⟩
      rw [optPlus, dite_eq_right hS, optPlus, dite_eq_left hSc]
      simp [induce]
  | .node lab true l r, S, hcl => by
    have hclL : IsClopenIn l.evalGraphRaw (Sum.inl ⁻¹' S) := fun u v hu hv hadj ↦
      hcl hu hv (SimpleGraph.sum_adj_inl.mpr hadj)
    have hclR : IsClopenIn r.evalGraphRaw (Sum.inr ⁻¹' S) := fun u v hu hv hadj ↦
      hcl hu hv (SimpleGraph.sum_adj_inr.mpr hadj)
    have ihL := optPlus_add_compl l hclL
    have ihR := optPlus_add_compl r hclR
    rw [optPlus_node_true, optPlus_node_true]
    change (optPlus l (Sum.inl ⁻¹' S) + optPlus r (Sum.inr ⁻¹' S)) +
        (optPlus l (Sum.inl ⁻¹' S)ᶜ + optPlus r (Sum.inr ⁻¹' S)ᶜ) =
      (1 + l.plusCount + r.plusCount) + 1
    omega
  | .node lab false l r, S, hcl => by
    classical
    have hconn : (node lab false l r).evalGraphRaw.Preconnected :=
      preconnected_join l.evalGraphRaw r.evalGraphRaw
    by_cases hS : S.Nonempty
    · have hSc_empty : ¬ (Sᶜ : Set (node lab false l r).evalGraphType).Nonempty := by
        rintro ⟨v, hv⟩
        obtain ⟨u, hu⟩ := hS
        obtain ⟨w⟩ := hconn u v
        obtain ⟨d, _, hdfst, hdsnd⟩ := w.exists_boundary_dart S hu hv
        exact hcl hdfst hdsnd d.adj
      have huniv : S = Set.univ := Set.eq_univ_of_forall fun x ↦
        by_contra fun hx ↦ hSc_empty ⟨x, hx⟩
      rw [optPlus, dite_eq_left hS, optPlus, dite_eq_right hSc_empty,
        induce_plusCount_eq_of_eq_univ _ hS huniv]
    · have hSc : (Sᶜ : Set (node lab false l r).evalGraphType).Nonempty := by
        have hemp : S = ∅ := Set.not_nonempty_iff_eq_empty.mp hS
        rw [hemp, Set.compl_empty]
        exact ⟨Sum.inl (Classical.arbitrary _), Set.mem_univ _⟩
      have huniv : Sᶜ = Set.univ := by
        rw [Set.not_nonempty_iff_eq_empty.mp hS, Set.compl_empty]
      rw [optPlus, dite_eq_right hS, optPlus, dite_eq_left hSc,
        induce_plusCount_eq_of_eq_univ _ hSc huniv, zero_add]

private lemma optPlus_eq_of_induce_iso {N : ℕ}
    (ih : ∀ a b : SignedBinTree, a.leafCount < N →
      Nonempty (a.evalGraphRaw ≃g b.evalGraphRaw) → a.plusCount = b.plusCount)
    {t₁ t₂ : SignedBinTree} (ht₁ : t₁.leafCount < N)
    {S : Set t₁.evalGraphType} {T : Set t₂.evalGraphType}
    (hbij : S.Nonempty ↔ T.Nonempty)
    (hiso : ∀ (_ : S.Nonempty) (_ : T.Nonempty),
      Nonempty (t₁.evalGraphRaw.induce S ≃g t₂.evalGraphRaw.induce T)) :
    optPlus t₁ S = optPlus t₂ T := by
  classical
  by_cases hS : S.Nonempty
  · have hT : T.Nonempty := hbij.mp hS
    obtain ⟨e₁⟩ := induce_evalGraphRaw_iso t₁ S hS
    obtain ⟨e₂⟩ := induce_evalGraphRaw_iso t₂ T hT
    obtain ⟨e⟩ := hiso hS hT
    have hlt : (t₁.induce S hS).leafCount < N := (induce_leafCount_le t₁ S hS).trans_lt ht₁
    have hpl := ih (t₁.induce S hS) (t₂.induce T hT) hlt ⟨(e₁.trans e).trans e₂.symm⟩
    rw [optPlus, dite_eq_left hS, optPlus, dite_eq_left hT, hpl]
  · have hT : ¬ T.Nonempty := fun h ↦ hS (hbij.mpr h)
    rw [optPlus, dite_eq_right hS, optPlus, dite_eq_right hT]

private lemma optPlus_eq_of_embedding_iso {N : ℕ}
    (ih : ∀ a b : SignedBinTree, a.leafCount < N →
      Nonempty (a.evalGraphRaw ≃g b.evalGraphRaw) → a.plusCount = b.plusCount)
    {t₁ t₂ : SignedBinTree} (ht₁ : t₁.leafCount < N)
    {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : t₁.evalGraphRaw ↪g G) (g : t₂.evalGraphRaw ↪g H) (e : G ≃g H)
    (S : Set t₁.evalGraphType) (T : Set t₂.evalGraphType)
    (hS : ∀ x, x ∈ S ↔ ∃ y, e (f x) = g y)
    (hT : ∀ y, y ∈ T ↔ ∃ x, e (f x) = g y) :
    optPlus t₁ S = optPlus t₂ T := by
  refine optPlus_eq_of_induce_iso ih ht₁
    ⟨fun ⟨x, hx⟩ ↦ let ⟨y, hy⟩ := (hS x).mp hx; ⟨y, (hT y).mpr ⟨x, hy⟩⟩,
     fun ⟨y, hy⟩ ↦ let ⟨x, hx⟩ := (hT y).mp hy; ⟨x, (hS x).mpr ⟨y, hx⟩⟩⟩
    fun _ _ ↦ ?_
  have hex : ∀ x ∈ S, ∃ y, e (f x) = g y := fun x hx ↦ (hS x).mp hx
  have hey : ∀ y ∈ T, ∃ x, e (f x) = g y := fun y hy ↦ (hT y).mp hy
  let f₀ : S → T := fun ⟨x, hx⟩ ↦ ⟨(hex x hx).choose, (hT _).mpr ⟨x, (hex x hx).choose_spec⟩⟩
  let g₀ : T → S := fun ⟨y, hy⟩ ↦ ⟨(hey y hy).choose, (hS _).mpr ⟨y, (hey y hy).choose_spec⟩⟩
  refine ⟨
    { toEquiv :=
        { toFun := f₀
          invFun := g₀
          left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext <| f.injective <| e.injective <|
            ((hey (f₀ ⟨x, hx⟩).val (f₀ ⟨x, hx⟩).property).choose_spec).trans
              ((hex x hx).choose_spec).symm
          right_inv := fun ⟨y, hy⟩ ↦ Subtype.ext <| g.injective <|
            ((hex (g₀ ⟨y, hy⟩).val (g₀ ⟨y, hy⟩).property).choose_spec).symm.trans
              ((hey y hy).choose_spec) }
      map_rel_iff' := fun {a b} ↦ by
        change t₂.evalGraphRaw.Adj (f₀ a).val (f₀ b).val ↔ t₁.evalGraphRaw.Adj a.val b.val
        rw [← g.map_adj_iff, ← (hex a.val a.property).choose_spec, ←
            (hex b.val b.property).choose_spec,
          e.map_adj_iff, f.map_adj_iff] }⟩

private lemma plusCount_node_true_eq {N : ℕ}
    (ih : ∀ a b : SignedBinTree, a.leafCount < N →
      Nonempty (a.evalGraphRaw ≃g b.evalGraphRaw) → a.plusCount = b.plusCount)
    {lab₁ lab₂ : ℕ} {l₁ r₁ l₂ r₂ : SignedBinTree}
    (hleaf : (node lab₁ true l₁ r₁).leafCount = N)
    (e : (node lab₁ true l₁ r₁).evalGraphRaw ≃g (node lab₂ true l₂ r₂).evalGraphRaw) :
    (node lab₁ true l₁ r₁).plusCount = (node lab₂ true l₂ r₂).plusCount := by
  let e' : l₁.evalGraphRaw ⊕g r₁.evalGraphRaw ≃g l₂.evalGraphRaw ⊕g r₂.evalGraphRaw := e
  let A : Set (l₁.evalGraphType ⊕ r₁.evalGraphType) := e' ⁻¹' Set.range Sum.inl
  let S₁ : Set l₁.evalGraphType := Sum.inl ⁻¹' A
  let S₂ : Set r₁.evalGraphType := Sum.inr ⁻¹' A
  let T₁ : Set l₂.evalGraphType := {y | ∃ x : l₁.evalGraphType, e' (.inl x) = .inl y}
  let T₂ : Set r₂.evalGraphType := {z | ∃ x : l₁.evalGraphType, e' (.inl x) = .inr z}
  have hcl : IsClopenIn (l₁.evalGraphRaw ⊕g r₁.evalGraphRaw) A := fun u v hu hv hadj ↦ by
    have hadj' : (l₂.evalGraphRaw ⊕g r₂.evalGraphRaw).Adj (e' u) (e' v) :=
      e'.map_adj_iff.mpr hadj
    rcases hu with ⟨y, hy⟩
    cases hv_eq : e' v with
    | inl y' => exact (hv ⟨y', hv_eq.symm⟩).elim
    | inr z' => rw [← hy, hv_eq] at hadj'; simp at hadj'
  have hcl₁ : IsClopenIn l₁.evalGraphRaw S₁ := fun u v hu hv hadj ↦
    hcl hu hv (SimpleGraph.sum_adj_inl.mpr hadj)
  have hcl₂ : IsClopenIn r₁.evalGraphRaw S₂ := fun u v hu hv hadj ↦
    hcl hu hv (SimpleGraph.sum_adj_inr.mpr hadj)
  have hclT₁ : IsClopenIn l₂.evalGraphRaw T₁ := by
    intro y₁ y₂ hy₁ hy₂ hadj
    obtain ⟨x₁, hx₁⟩ := Set.mem_ofPred_eq.mp hy₁
    have hpre : (l₁.evalGraphRaw ⊕g r₁.evalGraphRaw).Adj (.inl x₁) (e'.symm (.inl y₂)) := by
      rw [← e'.map_adj_iff, e'.apply_symm_apply, hx₁]
      exact SimpleGraph.sum_adj_inl.mpr hadj
    cases hv : e'.symm (.inl y₂) with
    | inl x₂ => exact hy₂ ⟨x₂, by rw [← hv, e'.apply_symm_apply]⟩
    | inr w₂ => rw [hv] at hpre; simp at hpre
  have hclT₂ : IsClopenIn r₂.evalGraphRaw T₂ := by
    intro z₁ z₂ hz₁ hz₂ hadj
    obtain ⟨x₁, hx₁⟩ := Set.mem_ofPred_eq.mp hz₁
    have hpre : (l₁.evalGraphRaw ⊕g r₁.evalGraphRaw).Adj (.inl x₁) (e'.symm (.inr z₂)) := by
      rw [← e'.map_adj_iff, e'.apply_symm_apply, hx₁]
      exact SimpleGraph.sum_adj_inr.mpr hadj
    cases hv : e'.symm (.inr z₂) with
    | inl x₂ => exact hz₂ ⟨x₂, by rw [← hv, e'.apply_symm_apply]⟩
    | inr w₂ => rw [hv] at hpre; simp at hpre
  have hl₁_lt : l₁.leafCount < N := by
    have := r₁.leafCount_pos; rw [← hleaf, leafCount_node]; omega
  have hr₁_lt : r₁.leafCount < N := by
    have := l₁.leafCount_pos; rw [← hleaf, leafCount_node]; omega
  have h11 : optPlus l₁ S₁ = optPlus l₂ T₁ :=
    optPlus_eq_of_embedding_iso ih hl₁_lt SimpleGraph.Embedding.sumInl
      SimpleGraph.Embedding.sumInl e' S₁ T₁
      (fun x ↦ by simp [S₁, A, eq_comm])
      (fun y ↦ by simp [T₁])
  have h12 : optPlus l₁ S₁ᶜ = optPlus r₂ T₂ :=
    optPlus_eq_of_embedding_iso ih hl₁_lt SimpleGraph.Embedding.sumInl
      SimpleGraph.Embedding.sumInr e' S₁ᶜ T₂
      (fun x ↦ by
        simp only [Set.mem_compl_iff, S₁, A, Set.mem_preimage, Set.mem_range,
          SimpleGraph.Embedding.sumInl_apply, SimpleGraph.Embedding.sumInr_apply]
        refine ⟨fun hx ↦ ?_, fun ⟨z, hz⟩ ⟨y, hy⟩ ↦ by cases hy.trans hz⟩
        cases heq : e' (.inl x) with
        | inl y => exact (hx ⟨y, heq.symm⟩).elim
        | inr z => exact ⟨z, rfl⟩)
      (fun z ↦ by simp [T₂])
  have h21 : optPlus r₁ S₂ = optPlus l₂ T₁ᶜ :=
    optPlus_eq_of_embedding_iso ih hr₁_lt SimpleGraph.Embedding.sumInr
      SimpleGraph.Embedding.sumInl e' S₂ T₁ᶜ
      (fun w ↦ by simp [S₂, A, eq_comm])
      (fun y ↦ by
        simp only [Set.mem_compl_iff, T₁, Set.mem_ofPred_eq,
          SimpleGraph.Embedding.sumInr_apply, SimpleGraph.Embedding.sumInl_apply]
        refine ⟨fun hy ↦ ?_, fun ⟨w, hw⟩ ⟨x, hx⟩ ↦ Sum.inl_ne_inr (e'.injective (hx.trans hw.symm))⟩
        cases heq : e'.symm (.inl y) with
        | inl x => exact (hy ⟨x, by rw [← heq, e'.apply_symm_apply]⟩).elim
        | inr w => exact ⟨w, by rw [← heq, e'.apply_symm_apply]⟩)
  have h22 : optPlus r₁ S₂ᶜ = optPlus r₂ T₂ᶜ :=
    optPlus_eq_of_embedding_iso ih hr₁_lt SimpleGraph.Embedding.sumInr
      SimpleGraph.Embedding.sumInr e' S₂ᶜ T₂ᶜ
      (fun w ↦ by
        simp only [Set.mem_compl_iff, S₂, A, Set.mem_preimage, Set.mem_range,
          SimpleGraph.Embedding.sumInr_apply]
        refine ⟨fun hw ↦ ?_, fun ⟨z, hz⟩ ⟨y, hy⟩ ↦ by cases hy.trans hz⟩
        cases heq : e' (.inr w) with
        | inl y => exact (hw ⟨y, heq.symm⟩).elim
        | inr z => exact ⟨z, rfl⟩)
      (fun z ↦ by
        simp only [Set.mem_compl_iff, T₂, Set.mem_ofPred_eq, SimpleGraph.Embedding.sumInr_apply]
        refine ⟨fun hz ↦ ?_, fun ⟨w, hw⟩ ⟨x, hx⟩ ↦ Sum.inl_ne_inr (e'.injective (hx.trans hw.symm))⟩
        cases heq : e'.symm (.inr z) with
        | inl x => exact (hz ⟨x, by rw [← heq, e'.apply_symm_apply]⟩).elim
        | inr w => exact ⟨w, by rw [← heq, e'.apply_symm_apply]⟩)
  have s1 := optPlus_add_compl l₁ hcl₁
  have s2 := optPlus_add_compl r₁ hcl₂
  have t1 := optPlus_add_compl l₂ hclT₁
  have t2 := optPlus_add_compl r₂ hclT₂
  simp only [plusCount_node]
  omega

private lemma plusCount_eq_of_evalGraphRaw_iso_aux :
    ∀ N : ℕ, ∀ t₁ t₂ : SignedBinTree,
      t₁.leafCount = N → Nonempty (t₁.evalGraphRaw ≃g t₂.evalGraphRaw) →
      t₁.plusCount = t₂.plusCount := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro t₁ t₂ hN ⟨e⟩
    have hcard : t₁.leafCount = t₂.leafCount := by
      rw [← card_evalGraphType t₁, ← card_evalGraphType t₂]
      exact Fintype.card_congr e.toEquiv
    have hint : t₁.internalCount = t₂.internalCount := by
      have h1 := t₁.leafCount_eq_internalCount_add_one
      have h2 := t₂.leafCount_eq_internalCount_add_one
      omega
    cases t₁ with
    | leaf =>
      have h0 : t₂.internalCount = 0 := by simp at hint; omega
      have h2 : t₂ = .leaf := (labels_eq_nil_iff t₂).mp (List.length_eq_zero_iff.mp
        (by rw [length_labels, h0]))
      subst h2; rfl
    | node lab₁ s₁ l₁ r₁ =>
      cases t₂ with
      | leaf =>
        have h0 : (node lab₁ s₁ l₁ r₁).internalCount = 0 := by simp at hint
        simp at h0
      | node lab₂ s₂ l₂ r₂ =>
        have ih' : ∀ a b : SignedBinTree, a.leafCount < N →
            Nonempty (a.evalGraphRaw ≃g b.evalGraphRaw) → a.plusCount = b.plusCount :=
          fun a b hlt he ↦ ih a.leafCount hlt a b rfl he
        cases s₁ <;> cases s₂
        · have he' : (node lab₁ false l₁ r₁).flipSigns.evalGraphRaw ≃g
              (node lab₂ false l₂ r₂).flipSigns.evalGraphRaw :=
            (evalGraphRawFlipSignsIso _).trans (e.compl.trans (evalGraphRawFlipSignsIso _).symm)
          have hf' : (node lab₁ false l₁ r₁).flipSigns.plusCount =
              (node lab₂ false l₂ r₂).flipSigns.plusCount :=
            plusCount_node_true_eq ih' (by simpa using hN) he'
          rw [plusCount_flipSigns, plusCount_flipSigns] at hf'
          have hm1 := (node lab₁ false l₁ r₁).plusCount_add_minusCount
          have hm2 := (node lab₂ false l₂ r₂).plusCount_add_minusCount
          omega
        · exfalso
          exact SimpleGraph.not_preconnected_sum
            ((iso_preconnected_iff e).mp (preconnected_join l₁.evalGraphRaw r₁.evalGraphRaw))
        · exfalso
          exact SimpleGraph.not_preconnected_sum
            ((iso_preconnected_iff e).mpr (preconnected_join l₂.evalGraphRaw r₂.evalGraphRaw))
        · exact plusCount_node_true_eq ih' hN e

/-- Two raw signed binary trees with isomorphic evaluated graphs have the same number of `⊕`
(`0`-labeled) internal nodes. -/
theorem plusCount_eq_of_evalGraphRaw_iso {t₁ t₂ : SignedBinTree}
    (h : Nonempty (t₁.evalGraphRaw ≃g t₂.evalGraphRaw)) :
    t₁.plusCount = t₂.plusCount :=
  plusCount_eq_of_evalGraphRaw_iso_aux t₁.leafCount t₁ t₂ rfl h

/-- Two signed binary trees with isomorphic evaluated graphs have the same number of `⊕`
(`0`-labeled) internal nodes. -/
theorem plusCount_eq_of_evalGraph_iso {t₁ t₂ : SignedBinTree}
    (h : Nonempty (t₁.evalGraph ≃g t₂.evalGraph)) :
    t₁.plusCount = t₂.plusCount := by
  obtain ⟨e⟩ := h
  exact plusCount_eq_of_evalGraphRaw_iso ⟨(t₁.evalGraphIso.trans e).trans t₂.evalGraphIso.symm⟩

end CotreeInvariance

end SignedBinTree

namespace SignedIncBinTree

section Cotree

/-- Evaluate a `SignedIncBinTree n` to a simple graph on `Fin (n + 1)`. -/
def evalGraph {n : ℕ} (T : SignedIncBinTree n) : SimpleGraph (Fin (n + 1)) :=
  T.toTree.evalGraph.comap (Fin.cast T.leafCount_toTree.symm)

/-- Computable decidability of adjacency in `T.evalGraph`. -/
instance instDecidableRelEvalGraphAdj {n : ℕ} (T : SignedIncBinTree n) :
    DecidableRel T.evalGraph.Adj := fun x y ↦
  SignedBinTree.instDecidableRelEvalGraphAdj T.toTree
    (x.cast T.leafCount_toTree.symm) (y.cast T.leafCount_toTree.symm)

/-- Canonical graph isomorphism `T.toTree.evalGraph ≃g T.evalGraph`. -/
def evalGraphIsoTree {n : ℕ} (T : SignedIncBinTree n) : T.toTree.evalGraph ≃g T.evalGraph where
  toEquiv := (Fin.castOrderIso T.leafCount_toTree).toEquiv
  map_rel_iff' := by intro x y; simp [evalGraph]

/-- Graph isomorphism between `T.evalGraph` and the inversion graph of `T.evalPerm`. -/
def evalGraphIsoInversionGraph {n : ℕ} (T : SignedIncBinTree n) :
    T.evalGraph ≃g T.evalPerm.inversionGraph :=
  T.evalGraphIsoTree.symm.trans T.toTree.evalGraphIsoInversionGraph

/-- Every graph evaluated from a `SignedIncBinTree n` is cotree-generated. -/
theorem isCotree_evalGraph {n : ℕ} (T : SignedIncBinTree n) : T.evalGraph.IsCotree :=
  (T.evalGraphIsoTree.isCotree_iff).mp T.toTree.isCotree_evalGraph

/-- Every graph evaluated from a `SignedIncBinTree n` is a cograph. -/
theorem isCograph_evalGraph {n : ℕ} (T : SignedIncBinTree n) : T.evalGraph.IsCograph :=
  T.isCotree_evalGraph.isCograph

/-- **Invariance of the `0`-decoration (`⊕`) count across binary cotrees**: any two signed
increasing binary trees with isomorphic evaluated graphs have the same `plusCount`. -/
theorem plusCount_eq_of_evalGraph_iso {m₁ m₂ : ℕ} {T₁ : SignedIncBinTree m₁}
    {T₂ : SignedIncBinTree m₂} (h : Nonempty (T₁.evalGraph ≃g T₂.evalGraph)) :
    T₁.plusCount = T₂.plusCount := by
  obtain ⟨e⟩ := h
  exact SignedBinTree.plusCount_eq_of_evalGraph_iso
    ⟨(T₁.evalGraphIsoTree.trans e).trans T₂.evalGraphIsoTree.symm⟩

end Cotree

end SignedIncBinTree

/-! ### 3. Cograph cotree existence, invariants, fiber identity, and concrete witnesses -/

namespace SimpleGraph

section DecidableIso

/-- Computable decidability of graph isomorphism on finite vertex types with decidable equality
and adjacency. -/
instance instDecidableNonemptyIso {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] :
    Decidable (Nonempty (G ≃g H)) :=
  decidable_of_iff
    (∃ f : V → W, (∀ u v : V, f u = f v → u = v) ∧ (∀ w : W, ∃ u : V, f u = w) ∧
      (∀ u v : V, H.Adj (f u) (f v) ↔ G.Adj u v))
    ⟨fun ⟨f, hinj, hsurj, hadj⟩ ↦
        ⟨{ toEquiv := Equiv.ofBijective f ⟨hinj, hsurj⟩, map_rel_iff' := fun {u v} ↦ hadj u v }⟩,
     fun ⟨e⟩ ↦ ⟨e, fun _ _ h ↦ e.injective h, e.surjective, fun _ _ ↦ e.map_adj_iff⟩⟩

end DecidableIso

section CographCotrees

private def inversionGraphIsoOfEq {σ τ : PatternPerm} (h : σ = τ) :
    σ.inversionGraph ≃g τ.inversionGraph := by
  subst h; exact SimpleGraph.Iso.refl

private lemma exists_signedBinTree_evalGraphRaw_iso_aux :
    ∀ k : ℕ, ∀ {V : Type} [Fintype V] [Nonempty V] (G : SimpleGraph V),
      Fintype.card V = k → G.IsCograph → ∃ t : SignedBinTree, Nonempty (t.evalGraphRaw ≃g G) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro V _ _ G hcard hG
    classical
    by_cases hsub : Subsingleton V
    · let eV : Fin 1 ≃ V :=
        { toFun := fun _ ↦ Classical.arbitrary V
          invFun := fun _ ↦ (0 : Fin 1)
          left_inv := fun (a : Fin 1) ↦ Subsingleton.elim (0 : Fin 1) a
          right_inv := fun v ↦ Subsingleton.elim _ _ }
      refine ⟨.leaf, ⟨{ toEquiv := eV, map_rel_iff' := fun {a b} ↦ ?_ }⟩⟩
      change G.Adj (eV a) (eV b) ↔ (⊥ : SimpleGraph (Fin 1)).Adj a b
      have hab : (a : Fin 1) = b := Subsingleton.elim (α := Fin 1) a b
      rw [hab]
      exact iff_of_false (G.loopless.irrefl _)
        ((⊥ : SimpleGraph (Fin 1)).loopless.irrefl _)
    · have : Nontrivial V := not_subsingleton_iff_nontrivial.mp hsub
      have hcard_split : ∀ A : Set V, A.Nonempty → Aᶜ.Nonempty →
          Fintype.card A < k ∧ Fintype.card ↥Aᶜ < k := fun A ⟨a, ha⟩ ⟨b, hb⟩ ↦ by
        subst hcard
        exact ⟨Fintype.card_lt_of_injective_of_notMem Subtype.val Subtype.coe_injective
          (b := b) fun ⟨⟨_, hx⟩, rfl⟩ ↦ hb hx,
          Fintype.card_lt_of_injective_of_notMem Subtype.val Subtype.coe_injective
            (b := a) fun ⟨⟨_, hx⟩, rfl⟩ ↦ hx ha⟩
      rcases hG.not_preconnected_or_not_preconnected_compl with hdisc | hdiscC
      · simp only [Preconnected, not_forall] at hdisc
        obtain ⟨u₀, v₀, hnr⟩ := hdisc
        let A : Set V := {w | G.Reachable u₀ w}
        have hAne : A.Nonempty := ⟨u₀, Reachable.rfl⟩
        have hAcne : Aᶜ.Nonempty := ⟨v₀, hnr⟩
        have hno : ∀ ⦃u v : V⦄, u ∈ A → v ∉ A → ¬ G.Adj u v :=
          fun _ _ hu hv hadj ↦ hv (hu.trans hadj.reachable)
        have : Nonempty A := Set.Nonempty.to_subtype hAne
        have : Nonempty ↥Aᶜ := Set.Nonempty.to_subtype hAcne
        obtain ⟨hltA, hltAc⟩ := hcard_split A hAne hAcne
        obtain ⟨t₁, ⟨e₁⟩⟩ := ih _ hltA (G.induce A) rfl (hG.induce A)
        obtain ⟨t₂, ⟨e₂⟩⟩ := ih _ hltAc (G.induce Aᶜ) rfl (hG.induce Aᶜ)
        exact ⟨.node 0 true t₁ t₂,
          ⟨(SimpleGraph.Iso.sumCongr e₁ e₂).trans (induceComplSumIso G A hno)⟩⟩
      · simp only [Preconnected, not_forall] at hdiscC
        obtain ⟨u₀, v₀, hnr⟩ := hdiscC
        let A : Set V := {w | Gᶜ.Reachable u₀ w}
        have hAne : A.Nonempty := ⟨u₀, Reachable.rfl⟩
        have hAcne : Aᶜ.Nonempty := ⟨v₀, hnr⟩
        have hall : ∀ ⦃u v : V⦄, u ∈ A → v ∉ A → G.Adj u v := fun u v hu hv ↦ by
          by_contra hnadj
          exact hv (hu.trans (Adj.reachable ⟨fun h ↦ hv (h ▸ hu), hnadj⟩))
        have : Nonempty A := Set.Nonempty.to_subtype hAne
        have : Nonempty ↥Aᶜ := Set.Nonempty.to_subtype hAcne
        obtain ⟨hltA, hltAc⟩ := hcard_split A hAne hAcne
        obtain ⟨t₁, ⟨e₁⟩⟩ := ih _ hltA (G.induce A) rfl (hG.induce A)
        obtain ⟨t₂, ⟨e₂⟩⟩ := ih _ hltAc (G.induce Aᶜ) rfl (hG.induce Aᶜ)
        exact ⟨.node 0 false t₁ t₂,
          ⟨(SimpleGraph.Iso.joinCongr e₁ e₂).trans (induceComplJoinIso G A hall)⟩⟩

/-- Every cograph on `Fin n` (`0 < n`) is isomorphic to `T.evalGraph` for some signed increasing
binary tree `T : SignedIncBinTree (n - 1)`. -/
theorem exists_signedIncBinTree_evalGraph_iso {n : ℕ} (hn : 0 < n) {H : SimpleGraph (Fin n)}
    (hH : H.IsCograph) :
    ∃ T : SignedIncBinTree (n - 1), Nonempty (T.evalGraph ≃g H) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨t, ⟨e⟩⟩ := exists_signedBinTree_evalGraphRaw_iso_aux (Fintype.card (Fin n)) H rfl hH
  have hcard : t.leafCount = n := by
    rw [← SignedBinTree.card_evalGraphType t, Fintype.card_congr e.toEquiv, Fintype.card_fin]
  have hcast : t.internalCount = n - 1 := by
    have := t.leafCount_eq_internalCount_add_one; omega
  let T : SignedIncBinTree (n - 1) := t.toIncTree.cast hcast
  have hperm : T.evalPerm = t.evalPerm := by
    dsimp only [T]
    rw [SignedIncBinTree.evalPerm_cast, SignedBinTree.evalPerm_toIncTree]
  exact ⟨T, ⟨T.evalGraphIsoInversionGraph.trans
    ((inversionGraphIsoOfEq hperm).trans
      (t.evalGraphIsoInversionGraph.symm.trans (t.evalGraphIso.symm.trans e)))⟩⟩

/-- A finite simple graph on `Fin n` (`0 < n`) is a cograph iff it is isomorphic to `T.evalGraph`
for some `T : SignedIncBinTree (n - 1)`. -/
theorem isCograph_iff_exists_signedIncBinTree_evalGraph_iso {n : ℕ} (hn : 0 < n)
    (H : SimpleGraph (Fin n)) :
    H.IsCograph ↔ ∃ T : SignedIncBinTree (n - 1), Nonempty (T.evalGraph ≃g H) :=
  ⟨exists_signedIncBinTree_evalGraph_iso hn, fun ⟨T, ⟨e⟩⟩ ↦
    e.isCograph_iff.mp T.isCograph_evalGraph⟩

/-- For a cograph `H` on `Fin n` (`0 < n`), the invariant number `Z(H)` of `⊕` (`0`) internal
nodes in any binary cotree encoding `H` (defaulting to `0` when `n = 0` or `H` is not a
cograph). -/
noncomputable def cographZeroCount {n : ℕ} (H : SimpleGraph (Fin n)) : ℕ := by
  classical
  exact if h : 0 < n ∧ H.IsCograph then
    (exists_signedIncBinTree_evalGraph_iso h.1 h.2).choose.plusCount
  else 0

/-- For any binary cotree `T` whose evaluated graph is isomorphic to `H`,
`H.cographZeroCount = T.plusCount`. -/
theorem cographZeroCount_eq_plusCount_of_evalGraph_iso {m n : ℕ} {T : SignedIncBinTree m}
    {H : SimpleGraph (Fin n)} (h : Nonempty (T.evalGraph ≃g H)) :
    H.cographZeroCount = T.plusCount := by
  classical
  obtain ⟨e⟩ := h
  have hn : 0 < n := by
    have hc : m + 1 = n := by
      simpa only [Fintype.card_fin] using Fintype.card_congr e.toEquiv
    omega
  have hH : H.IsCograph := e.isCograph_iff.mp T.isCograph_evalGraph
  have hcond : 0 < n ∧ H.IsCograph := ⟨hn, hH⟩
  rw [cographZeroCount, dite_eq_left hcond]
  obtain ⟨e₀⟩ := (exists_signedIncBinTree_evalGraph_iso hn hH).choose_spec
  exact SignedIncBinTree.plusCount_eq_of_evalGraph_iso ⟨e₀.trans e.symm⟩

/-- Non-cographs default to `H.cographZeroCount = 0`. -/
theorem cographZeroCount_eq_zero_of_not_isCograph {n : ℕ} {H : SimpleGraph (Fin n)}
    (h : ¬ H.IsCograph) : H.cographZeroCount = 0 := by
  classical
  exact dite_eq_right (fun hc ↦ h hc.2)

@[simp] theorem cographZeroCount_eq_zero_of_zero (H : SimpleGraph (Fin 0)) :
    H.cographZeroCount = 0 := by
  classical
  exact dite_eq_right (fun hc ↦ Nat.lt_irrefl 0 hc.1)

/-- For any separable permutation `π` whose inversion graph is isomorphic to `H`,
`H.cographZeroCount = π.size - 1 - π.des`. -/
theorem cographZeroCount_eq_sub_des_of_isSeparablePerm {n : ℕ} {π : PatternPerm}
    (hsep : π.IsSeparablePerm) {H : SimpleGraph (Fin n)}
    (h : Nonempty (π.inversionGraph ≃g H)) :
    H.cographZeroCount = π.size - 1 - π.des := by
  obtain ⟨e⟩ := h
  obtain ⟨T, hT⟩ := PatternPerm.exists_signedIncBinTree_of_isSeparablePerm hsep
  have hsz : T.evalPerm.size = π.size := congrArg PatternPerm.size hT
  have hdes : T.evalPerm.des = π.des := congrArg PatternPerm.des hT
  have hplus : T.plusCount = T.evalPerm.size - 1 - T.evalPerm.des := by
    have hsum := T.plusCount_add_minusCount
    rw [T.des_evalPerm, T.size_evalPerm]
    omega
  have h3 : T.evalPerm.size - 1 - T.evalPerm.des = π.size - 1 - π.des := by rw [hsz, hdes]
  rw [cographZeroCount_eq_plusCount_of_evalGraph_iso
      ⟨T.evalGraphIsoInversionGraph.trans ((inversionGraphIsoOfEq hT).trans e)⟩]
  exact hplus.trans h3

/-- If `H` is a cograph isomorphic to `π.inversionGraph`, then
`π.size - 1 - π.des = H.cographZeroCount`. -/
theorem cographZeroCount_eq_sub_des {n : ℕ} {H : SimpleGraph (Fin n)} (hH : H.IsCograph)
    {π : PatternPerm} (h : Nonempty (π.inversionGraph ≃g H)) :
    π.size - 1 - π.des = H.cographZeroCount := by
  obtain ⟨e⟩ := h
  have hsep : π.IsSeparablePerm :=
    (PatternPerm.isCograph_inversionGraph_iff_isSeparablePerm π).mp (e.isCograph_iff.mpr hH)
  exact (cographZeroCount_eq_sub_des_of_isSeparablePerm hsep ⟨e⟩).symm

/-- The number of signed increasing binary cotrees on `n` vertices whose evaluated graph is
isomorphic to `H : SimpleGraph (Fin n)`. -/
noncomputable def incCotreeCount {n : ℕ} (H : SimpleGraph (Fin n)) : ℕ :=
  Nat.card {T : SignedIncBinTree (n - 1) // Nonempty (T.evalGraph ≃g H)}

/-- Finset-filter formula for `H.incCotreeCount` under `[DecidableRel H.Adj]`. -/
theorem incCotreeCount_eq_card_filter {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] :
    H.incCotreeCount =
      (Finset.univ.filter fun T : SignedIncBinTree (n - 1) ↦ Nonempty (T.evalGraph ≃g H)).card := by
  rw [incCotreeCount, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- A finite simple graph on `Fin n` (`0 < n`) is a cograph iff `0 < H.incCotreeCount`. -/
theorem incCotreeCount_pos_iff_isCograph {n : ℕ} (hn : 0 < n) (H : SimpleGraph (Fin n)) :
    0 < H.incCotreeCount ↔ H.IsCograph := by
  classical
  rw [incCotreeCount, Nat.card_pos_iff]
  constructor
  · rintro ⟨⟨T, ⟨e⟩⟩, _⟩
    exact e.isCograph_iff.mp T.isCograph_evalGraph
  · intro hH
    obtain ⟨T, hT⟩ := exists_signedIncBinTree_evalGraph_iso hn hH
    exact ⟨⟨T, hT⟩, Finite.of_fintype _⟩

/-- Fiber sum identity linking permutations and cographs (`0 < n`): summing `π.incBinTreeCount`
over all permutations `π` of size `n` with `π.inversionGraph ≃g H` equals `H.incCotreeCount`. -/
theorem sum_incBinTreeCount_inversionGraph_iso {n : ℕ} (hn : 0 < n) (H : SimpleGraph (Fin n))
    [DecidablePred fun π : PatternPerm ↦ Nonempty (π.inversionGraph ≃g H)] :
    ∑ π ∈ (PatternPerm.permsOfSize n).filter (fun π ↦ Nonempty (π.inversionGraph ≃g H)),
      π.incBinTreeCount = H.incCotreeCount := by
  cases n with
  | zero => omega
  | succ m =>
    let t : Finset PatternPerm :=
      (PatternPerm.permsOfSize (m + 1)).filter fun π ↦ Nonempty (π.inversionGraph ≃g H)
    classical
    let s : Finset (SignedIncBinTree m) :=
      Finset.univ.filter fun T : SignedIncBinTree m ↦ Nonempty (T.evalGraph ≃g H)
    have hcot : H.incCotreeCount = s.card := by
      rw [incCotreeCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
      refine congrArg Finset.card ?_
      ext T
      simp [s]
    have hmap : ∀ T ∈ s, T.evalPerm ∈ t := fun T hT ↦ by
      obtain ⟨e⟩ := (Finset.mem_filter.mp hT).2
      exact Finset.mem_filter.mpr
        ⟨PatternPerm.mem_permsOfSize.mpr T.size_evalPerm,
          ⟨T.evalGraphIsoInversionGraph.symm.trans e⟩⟩
    rw [hcot, Finset.card_eq_sum_card_fiberwise (f := SignedIncBinTree.evalPerm) (t := t) hmap]
    refine Finset.sum_congr rfl fun π hπ ↦ ?_
    obtain ⟨hsz, ⟨eπ⟩⟩ := Finset.mem_filter.mp hπ
    rw [PatternPerm.incBinTreeCount_eq_card_filter_of_size_eq (PatternPerm.mem_permsOfSize.mp hsz)]
    refine congrArg Finset.card ?_
    ext T
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦
      ⟨⟨T.evalGraphIsoInversionGraph.trans ((inversionGraphIsoOfEq h).trans eπ)⟩, h⟩,
      fun ⟨_, h⟩ ↦ h⟩

end CographCotrees

section Witnesses

private def tree3412 : SignedIncBinTree 3 :=
  (SignedIncBinTree.leaf.join true SignedIncBinTree.leaf).join false
    (SignedIncBinTree.leaf.join true SignedIncBinTree.leaf)

private lemma evalPerm_tree3412 : tree3412.evalPerm = PatternPerm.perm3412 := by decide

private def cycleGraphFourIsoPerm3412InversionGraph :
    SimpleGraph.cycleGraph 4 ≃g PatternPerm.perm3412.inversionGraph where
  toEquiv := Equiv.swap 1 2
  map_rel_iff' {i j} := by fin_cases i <;> fin_cases j <;> decide

private lemma inversionGraph_increasingPerm (n : ℕ) (hn : 0 < n) :
    (PatternPerm.increasingPerm n hn).inversionGraph = ⊥ := by
  ext i j
  simp only [PatternPerm.inversionGraph_adj, PatternPerm.perm_increasingPerm,
    SimpleGraph.bot_adj, iff_false, not_or, not_and, not_lt]
  exact ⟨fun h ↦ le_of_lt h, fun h ↦ le_of_lt h⟩

private lemma inversionGraph_decreasingPerm (n : ℕ) (hn : 0 < n) :
    (PatternPerm.decreasingPerm n hn).inversionGraph = ⊤ := by
  ext i j
  simp only [PatternPerm.inversionGraph_adj, PatternPerm.perm_decreasingPerm,
    Fin.revPerm_apply, Fin.rev_lt_rev, SimpleGraph.top_adj]
  constructor
  · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> [exact h.ne; exact h.ne']
  · intro hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact Or.inl ⟨h, h⟩
    · exact Or.inr ⟨h, h⟩

private lemma eq_inflateLeaf_of_signedIncBinTree_one (T : SignedIncBinTree 1) :
    T = SignedIncBinTree.leaf.inflateLeaf true 0 ∨
      T = SignedIncBinTree.leaf.inflateLeaf false 0 := by
  have hsurj := (SignedIncBinTree.inflateLeafEquiv 0).right_inv T
  change (SignedIncBinTree.inflateLeafEquiv 0)
    ((SignedIncBinTree.inflateLeafEquiv 0).symm T) = T at hsurj
  rcases h : (SignedIncBinTree.inflateLeafEquiv 0).symm T with ⟨T₀, s, j⟩
  have hT₀ : T₀ = SignedIncBinTree.leaf := Subsingleton.elim T₀ _
  have hj : j = 0 := Fin.eq_zero j
  rw [h, hT₀, hj, SignedIncBinTree.inflateLeafEquiv_apply] at hsurj
  cases s
  · exact Or.inr hsurj.symm
  · exact Or.inl hsurj.symm

/-- Concrete `[Nontrivial]` witnesses for separability, `incBinTreeCount`, `cographZeroCount`,
and `incCotreeCount`:
- `perm3412` is separable (realized by `tree3412`), `cycleGraph 4 ≃g perm3412.inversionGraph`,
  `cographZeroCount (cycleGraph 4) = 2`, and `0 < perm3412.incBinTreeCount`.
- `perm2413` is not separable, `perm2413.incBinTreeCount = 0`, and
  `cographZeroCount (pathGraph 4) = 0`.
- `perm12.incBinTreeCount = 1`, `(⊥ : SimpleGraph (Fin 2)).incCotreeCount = 1`,
  `cographZeroCount (⊥ : SimpleGraph (Fin n)) = n - 1` (`0 < n`), and
  `cographZeroCount (⊤ : SimpleGraph (Fin n)) = 0`. -/
theorem separable_witnesses (n : ℕ) (hn : 0 < n) :
    PatternPerm.perm3412.IsSeparablePerm ∧
      0 < PatternPerm.perm3412.incBinTreeCount ∧
      (SimpleGraph.cycleGraph 4).cographZeroCount = 2 ∧
      ¬ PatternPerm.perm2413.IsSeparablePerm ∧
      PatternPerm.perm2413.incBinTreeCount = 0 ∧
      (SimpleGraph.pathGraph 4).cographZeroCount = 0 ∧
      PatternPerm.perm12.incBinTreeCount = 1 ∧
      (⊥ : SimpleGraph (Fin 2)).incCotreeCount = 1 ∧
      (⊥ : SimpleGraph (Fin n)).cographZeroCount = n - 1 ∧
      (⊤ : SimpleGraph (Fin n)).cographZeroCount = 0 := by
  have h3412 : PatternPerm.perm3412.IsSeparablePerm := by
    rw [← evalPerm_tree3412]
    exact tree3412.isSeparablePerm_evalPerm
  have h2413 : ¬ PatternPerm.perm2413.IsSeparablePerm := fun h ↦
    not_isCograph_pathGraph_four
      ((PatternPerm.pathGraphFourIsoPerm2413InversionGraph.isCograph_iff).mpr
        (PatternPerm.isCograph_inversionGraph_of_isSeparablePerm h))
  let t0 : SignedIncBinTree 1 := SignedIncBinTree.leaf.inflateLeaf true 0
  let t1 : SignedIncBinTree 1 := SignedIncBinTree.leaf.inflateLeaf false 0
  have ht0_perm : t0.evalPerm = PatternPerm.perm12 := by decide
  have ht1_perm : t1.evalPerm = PatternPerm.perm21 := by decide
  have h12_cnt : PatternPerm.perm12.incBinTreeCount = 1 := by
    rw [PatternPerm.incBinTreeCount_eq_card_filter_of_size_eq rfl]
    have hfilt : (Finset.univ.filter fun T : SignedIncBinTree 1 ↦ T.evalPerm = PatternPerm.perm12) =
        {t0} := by
      ext T
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hT
        rcases eq_inflateLeaf_of_signedIncBinTree_one T with rfl | rfl
        · rfl
        · exfalso; rw [ht1_perm] at hT; exact absurd hT (by decide)
      · rintro rfl; exact ht0_perm
    rw [hfilt, Finset.card_singleton]
  have hbot2_cnt : (⊥ : SimpleGraph (Fin 2)).incCotreeCount = 1 := by
    rw [incCotreeCount_eq_card_filter]
    have h12_eq : PatternPerm.perm12 = PatternPerm.increasingPerm 2 (by decide) := by decide
    have ht0_iso : Nonempty (t0.evalGraph ≃g (⊥ : SimpleGraph (Fin 2))) := by
      refine ⟨t0.evalGraphIsoInversionGraph.trans
        ((inversionGraphIsoOfEq (ht0_perm.trans h12_eq)).trans ?_)⟩
      rw [inversionGraph_increasingPerm]
      exact SimpleGraph.Iso.refl
    have ht1_niso : ¬ Nonempty (t1.evalGraph ≃g (⊥ : SimpleGraph (Fin 2))) := by
      rintro ⟨e⟩
      have hadj : PatternPerm.perm21.inversionGraph.Adj ⟨0, by decide⟩ ⟨1, by decide⟩ := by decide
      have hadj1 : t1.evalPerm.inversionGraph.Adj
          ((inversionGraphIsoOfEq ht1_perm).symm ⟨0, by decide⟩)
          ((inversionGraphIsoOfEq ht1_perm).symm ⟨1, by decide⟩) :=
        (inversionGraphIsoOfEq ht1_perm).symm.map_rel_iff.mpr hadj
      exact (t1.evalGraphIsoInversionGraph.symm.trans e).map_rel_iff.mpr hadj1
    have hfilt : (Finset.univ.filter fun T : SignedIncBinTree 1 ↦
        Nonempty (T.evalGraph ≃g (⊥ : SimpleGraph (Fin 2)))) = {t0} := by
      ext T
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hT
        rcases eq_inflateLeaf_of_signedIncBinTree_one T with rfl | rfl
        · rfl
        · exact (ht1_niso hT).elim
      · rintro rfl; exact ht0_iso
    rw [hfilt, Finset.card_singleton]
  have hbot_iso : Nonempty ((PatternPerm.increasingPerm n hn).inversionGraph ≃g
      (⊥ : SimpleGraph (Fin n))) :=
    ⟨by rw [inversionGraph_increasingPerm n hn]; exact SimpleGraph.Iso.refl⟩
  have htop_iso : Nonempty ((PatternPerm.decreasingPerm n hn).inversionGraph ≃g
      (⊤ : SimpleGraph (Fin n))) :=
    ⟨by rw [inversionGraph_decreasingPerm n hn]; exact SimpleGraph.Iso.refl⟩
  refine ⟨h3412, (PatternPerm.incBinTreeCount_pos_iff_isSeparablePerm _).mpr h3412, ?_,
    h2413, Nat.eq_zero_of_not_pos ((PatternPerm.incBinTreeCount_pos_iff_isSeparablePerm _).not.mpr
      h2413),
    cographZeroCount_eq_zero_of_not_isCograph not_isCograph_pathGraph_four,
    h12_cnt, hbot2_cnt, ?_, ?_⟩
  · rw [cographZeroCount_eq_plusCount_of_evalGraph_iso
      ⟨tree3412.evalGraphIsoInversionGraph.trans
        ((inversionGraphIsoOfEq evalPerm_tree3412).trans
          cycleGraphFourIsoPerm3412InversionGraph.symm)⟩]
    rfl
  · rw [cographZeroCount_eq_sub_des_of_isSeparablePerm
      ((PatternPerm.isCograph_inversionGraph_iff_isSeparablePerm _).mp
        (by rw [inversionGraph_increasingPerm]; exact isCograph_bot))
      hbot_iso]
    simp
  · rw [cographZeroCount_eq_sub_des_of_isSeparablePerm
      ((PatternPerm.isCograph_inversionGraph_iff_isSeparablePerm _).mp
        (by rw [inversionGraph_decreasingPerm]; exact isCograph_top))
      htop_iso]
    simp

end Witnesses

end SimpleGraph

