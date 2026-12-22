module

public import Mathlib.Combinatorics.SimpleGraph.Clique

/-!
# Graph XOR Products and XOR Powers

This module develops the binary XOR product `SimpleGraph.xorProd`, the finite indexed XOR product
`SimpleGraph.piXorProd`, and the $n$-th XOR power `SimpleGraph.xorPow` on canonical Mathlib
`SimpleGraph` carriers:

1. **Binary XOR product (`SimpleGraph.xorProd`)**: adjacency via exclusive-or
   `Xor (G.Adj x.1 y.1) (H.Adj x.2 y.2)`, edge characterizations, edgeless-factor reductions,
   decidable adjacency, commutativity `SimpleGraph.xorProdComm`, associativity
   `SimpleGraph.xorProdAssoc`, slice embeddings `SimpleGraph.xorProdLeft` /
   `SimpleGraph.xorProdRight`, functoriality on graph embeddings `SimpleGraph.Embedding.xorProdMap`
   and isomorphisms `SimpleGraph.Iso.xorProdCongr`, and clique-number lower bounds.
2. **Indexed XOR products (`SimpleGraph.piXorProd`) and XOR powers (`SimpleGraph.xorPow`)**:
   adjacency via odd cardinality of the set of adjacent coordinates, `Fintype` filter
   characterization, empty-index and edgeless-factor collapses, decidability, index and fiber
   congruences and embedding maps, canonical XOR-power isomorphisms (`xorPowOneIso`,
   `xorPowTwoIso`, `xorPowSuccIso` for every `n : ℕ` including `n = 0`, and `xorPowAddIso`),
   the extension embedding `SimpleGraph.xorPowCastSuccEmb`, clique characterization
   `SimpleGraph.isClique_xorPow_iff`, and clique-number monotonicity theorems.
3. **Concrete non-vacuity and sharpness witnesses**: explicit adjacent and distinct non-adjacent
   pairs in $K_2 \oplus_{\mathrm{xor}} K_2$, exact value $\omega(K_2^{\oplus 2}) = 2$, and
   sharpness counterexamples for nonemptiness and positive-exponent guards on empty vertex types.

## Main declarations

* **Binary XOR product**: `SimpleGraph.xorProd`, `SimpleGraph.xorProd_def`,
  `SimpleGraph.xorProd_adj`, `SimpleGraph.xorProd_adj_left`, `SimpleGraph.xorProd_adj_right`,
  `SimpleGraph.xorProd_bot_right`, `SimpleGraph.xorProd_bot_left`,
  `SimpleGraph.instDecidableRelXorProdAdj`, `SimpleGraph.xorProdComm`, `SimpleGraph.xorProdAssoc`,
  `SimpleGraph.xorProdLeft`, `SimpleGraph.xorProdRight`, `SimpleGraph.Embedding.xorProdMap`,
  `SimpleGraph.Embedding.xorProdMap_id`, `SimpleGraph.Embedding.xorProdMap_comp`,
  `SimpleGraph.Iso.xorProdCongr`, `SimpleGraph.le_cliqueNum_xorProd_left`,
  `SimpleGraph.le_cliqueNum_xorProd_right`, `SimpleGraph.max_cliqueNum_le_cliqueNum_xorProd`.
* **Indexed XOR products and XOR powers**: `SimpleGraph.piXorProd`, `SimpleGraph.piXorProd_def`,
  `SimpleGraph.piXorProd_adj`, `SimpleGraph.piXorProd_adj_iff_odd_card_filter`,
  `SimpleGraph.piXorProd_of_isEmpty`, `SimpleGraph.piXorProd_bot`,
  `SimpleGraph.instDecidableRelPiXorProdAdj`, `SimpleGraph.piXorProdCongr`,
  `SimpleGraph.Iso.piXorProdCongr`, `SimpleGraph.Embedding.piXorProdMap`,
  `SimpleGraph.Embedding.piXorProdMap_id`, `SimpleGraph.Embedding.piXorProdMap_comp`,
  `SimpleGraph.xorPow`, `SimpleGraph.xorPow_def`, `SimpleGraph.xorPow_adj`,
  `SimpleGraph.xorPow_adj_iff_odd_card_filter`, `SimpleGraph.xorPow_zero`,
  `SimpleGraph.xorPow_bot`, `SimpleGraph.instDecidableRelXorPowAdj`,
  `SimpleGraph.xorPowOneIso`, `SimpleGraph.xorPowTwoIso`, `SimpleGraph.xorPowSuccIso`,
  `SimpleGraph.xorPowAddIso`, `SimpleGraph.xorPowCastSuccEmb`,
  `SimpleGraph.Embedding.xorPowMap`, `SimpleGraph.Embedding.xorPowMap_id`,
  `SimpleGraph.Embedding.xorPowMap_comp`, `SimpleGraph.Iso.xorPowCongr`,
  `SimpleGraph.isClique_xorPow_iff`, `SimpleGraph.isNClique_xorPow_iff`,
  `SimpleGraph.cliqueNum_xorPow_one`, `SimpleGraph.cliqueNum_xorPow_two`,
  `SimpleGraph.cliqueNum_xorPow_succ_le`, `SimpleGraph.cliqueNum_xorPow_mono`,
  `SimpleGraph.cliqueNum_xorPow_mono_of_pos`.
* **Witnesses**: `SimpleGraph.exists_adj_and_not_adj_top_fin_two_xorProd`,
  `SimpleGraph.cliqueNum_top_fin_two_xorPow_two`,
  `SimpleGraph.cliqueNum_top_fin_two_xorProd_empty_eq_zero`,
  `SimpleGraph.cliqueNum_empty_xorPow_zero_gt_one`.

## References

* Zoltán Füredi, András Imolay, Ádám Schweitzer, *Clique number of xor-powers of Kneser graphs*,
  arXiv:2510.01509 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

private lemma odd_add_iff_xor {m n : ℕ} : Odd (m + n) ↔ Xor (Odd m) (Odd n) := by
  rw [Nat.odd_add, ← Nat.not_odd_iff_even]
  by_cases hm : Odd m <;> by_cases hn : Odd n <;> simp [Xor, hm, hn]

private lemma map_isNClique' {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {n : ℕ} {s : Finset V} (hs : G.IsNClique n s) :
    H.IsNClique n (s.map e.toEquiv.toEmbedding) := by
  refine ⟨fun x hx y hy hxy ↦ ?_, by simp [hs.card_eq]⟩
  simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe] at hx hy
  obtain ⟨u, hu, rfl⟩ := hx
  obtain ⟨v, hv, rfl⟩ := hy
  exact e.map_adj_iff.mpr (hs.isClique hu hv fun huv ↦ hxy (congrArg e huv))

private lemma cliqueNum_eq_of_iso' {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.cliqueNum = H.cliqueNum := by
  have heq : {n | ∃ s, G.IsNClique n s} = {n | ∃ t, H.IsNClique n t} := Set.ext fun n ↦
    ⟨fun ⟨s, hs⟩ ↦ ⟨_, map_isNClique' e hs⟩, fun ⟨t, ht⟩ ↦ ⟨_, map_isNClique' e.symm ht⟩⟩
  simp only [cliqueNum, heq]

private lemma cliqueNum_le_of_embedding {V W : Type*} [Finite V] {H : SimpleGraph W}
    {G : SimpleGraph V} (f : H ↪g G) : H.cliqueNum ≤ G.cliqueNum := by
  classical
  obtain ⟨s, hs⟩ := H.exists_isNClique_cliqueNum
  have hcl : G.IsClique ((s.map f.toEmbedding : Finset V) : Set V) := by
    intro x hx y hy hxy
    simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe] at hx hy
    obtain ⟨u, hu, rfl⟩ := hx
    obtain ⟨v, hv, rfl⟩ := hy
    exact f.map_adj_iff.mpr (hs.isClique hu hv fun huv ↦ hxy (congrArg f huv))
  simpa [hs.card_eq] using hcl.card_le_cliqueNum

/-! ### 1. Binary XOR Product -/

section XorProd

variable {V V₁ V₂ W W₁ W₂ X : Type*}

/-- Binary XOR product of simple graphs `G` and `H` on `V × W`: two pairs `(u₁, w₁)` and
`(u₂, w₂)` are adjacent iff exactly one of `G.Adj u₁ u₂` and `H.Adj w₁ w₂` holds. -/
def xorProd (G : SimpleGraph V) (H : SimpleGraph W) : SimpleGraph (V × W) where
  Adj x y := Xor (G.Adj x.1 y.1) (H.Adj x.2 y.2)
  symm.symm _ _ h := h.imp (fun ⟨hG, hH⟩ ↦ ⟨hG.symm, fun h' ↦ hH h'.symm⟩)
    fun ⟨hH, hG⟩ ↦ ⟨hH.symm, fun h' ↦ hG h'.symm⟩
  loopless.irrefl _ h := h.elim (fun ⟨hG, _⟩ ↦ G.loopless.irrefl _ hG)
    fun ⟨hH, _⟩ ↦ H.loopless.irrefl _ hH

/-- Definitional equality for adjacency in `SimpleGraph.xorProd`. -/
theorem xorProd_def (G : SimpleGraph V) (H : SimpleGraph W) (x y : V × W) :
    (G.xorProd H).Adj x y = Xor (G.Adj x.1 y.1) (H.Adj x.2 y.2) := rfl

/-- Adjacency characterization for `SimpleGraph.xorProd`. -/
@[simp, grind =]
theorem xorProd_adj {G : SimpleGraph V} {H : SimpleGraph W} {x y : V × W} :
    (G.xorProd H).Adj x y ↔ Xor (G.Adj x.1 y.1) (H.Adj x.2 y.2) := Iff.rfl

/-- Along a fixed right coordinate `b`, adjacency in `G.xorProd H` reduces to adjacency in `G`. -/
theorem xorProd_adj_left {G : SimpleGraph V} {H : SimpleGraph W} {a₁ a₂ : V} {b : W} :
    (G.xorProd H).Adj (a₁, b) (a₂, b) ↔ G.Adj a₁ a₂ := by simp [Xor]

/-- Along a fixed left coordinate `a`, adjacency in `G.xorProd H` reduces to adjacency in `H`. -/
theorem xorProd_adj_right {G : SimpleGraph V} {H : SimpleGraph W} {a : V} {b₁ b₂ : W} :
    (G.xorProd H).Adj (a, b₁) (a, b₂) ↔ H.Adj b₁ b₂ := by simp [Xor]

/-- Taking the XOR product on the right with `⊥` yields the pullback along `Prod.fst`. -/
@[simp]
theorem xorProd_bot_right (G : SimpleGraph V) (W : Type*) :
    G.xorProd (⊥ : SimpleGraph W) = G.comap Prod.fst := by ext x y; simp [Xor]

/-- Taking the XOR product on the left with `⊥` yields the pullback along `Prod.snd`. -/
@[simp]
theorem xorProd_bot_left (V : Type*) (H : SimpleGraph W) :
    (⊥ : SimpleGraph V).xorProd H = H.comap Prod.snd := by ext x y; simp [Xor]

/-- Decidable adjacency for `SimpleGraph.xorProd` when both factors have decidable adjacency. -/
instance instDecidableRelXorProdAdj (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] : DecidableRel (G.xorProd H).Adj :=
  fun x y ↦ inferInstanceAs (Decidable (Xor (G.Adj x.1 y.1) (H.Adj x.2 y.2)))

/-- Commutativity isomorphism `G.xorProd H ≃g H.xorProd G` swapping coordinates. -/
def xorProdComm (G : SimpleGraph V) (H : SimpleGraph W) : G.xorProd H ≃g H.xorProd G where
  toEquiv := Equiv.prodComm V W
  map_rel_iff' := by
    intro x y
    change Xor (H.Adj x.2 y.2) (G.Adj x.1 y.1) ↔ Xor (G.Adj x.1 y.1) (H.Adj x.2 y.2)
    exact (xor_comm _ _).to_iff

/-- Definitional formula for `SimpleGraph.xorProdComm`. -/
theorem xorProdComm_def (G : SimpleGraph V) (H : SimpleGraph W) :
    (G.xorProdComm H : V × W → W × V) = Prod.swap := rfl

@[simp, grind =] theorem xorProdComm_apply (G : SimpleGraph V) (H : SimpleGraph W) (x : V × W) :
    G.xorProdComm H x = (x.2, x.1) := rfl

@[simp, grind =] theorem xorProdComm_symm_apply (G : SimpleGraph V) (H : SimpleGraph W)
    (y : W × V) : (G.xorProdComm H).symm y = (y.2, y.1) := rfl

/-- Associativity isomorphism `(G.xorProd H).xorProd K ≃g G.xorProd (H.xorProd K)`. -/
def xorProdAssoc (G : SimpleGraph V) (H : SimpleGraph W) (K : SimpleGraph X) :
    (G.xorProd H).xorProd K ≃g G.xorProd (H.xorProd K) where
  toEquiv := Equiv.prodAssoc V W X
  map_rel_iff' := by
    intro x y
    change Xor (G.Adj x.1.1 y.1.1) (Xor (H.Adj x.1.2 y.1.2) (K.Adj x.2 y.2)) ↔
      Xor (Xor (G.Adj x.1.1 y.1.1) (H.Adj x.1.2 y.1.2)) (K.Adj x.2 y.2)
    grind [Xor]

/-- Definitional formula for `SimpleGraph.xorProdAssoc`. -/
theorem xorProdAssoc_def (G : SimpleGraph V) (H : SimpleGraph W) (K : SimpleGraph X) :
    (G.xorProdAssoc H K).toEquiv = Equiv.prodAssoc V W X := rfl

@[simp, grind =] theorem xorProdAssoc_apply (G : SimpleGraph V) (H : SimpleGraph W)
    (K : SimpleGraph X) (x : (V × W) × X) :
    G.xorProdAssoc H K x = (x.1.1, (x.1.2, x.2)) := rfl

@[simp, grind =] theorem xorProdAssoc_symm_apply (G : SimpleGraph V) (H : SimpleGraph W)
    (K : SimpleGraph X) (y : V × W × X) :
    (G.xorProdAssoc H K).symm y = ((y.1, y.2.1), y.2.2) := rfl

/-- Induced embedding of `G` into `G.xorProd H` at a fixed right coordinate `b : W`. -/
def xorProdLeft (G : SimpleGraph V) (H : SimpleGraph W) (b : W) : G ↪g G.xorProd H where
  toFun a := (a, b)
  inj' _ _ h := (Prod.mk.inj h).1
  map_rel_iff' := xorProd_adj_left

/-- Definitional formula for `SimpleGraph.xorProdLeft`. -/
theorem xorProdLeft_def (G : SimpleGraph V) (H : SimpleGraph W) (b : W) :
    (G.xorProdLeft H b : V → V × W) = fun a ↦ (a, b) := rfl

@[simp, grind =] theorem xorProdLeft_apply (G : SimpleGraph V) (H : SimpleGraph W) (b : W)
    (a : V) : G.xorProdLeft H b a = (a, b) := rfl

/-- Induced embedding of `H` into `G.xorProd H` at a fixed left coordinate `a : V`. -/
def xorProdRight (G : SimpleGraph V) (H : SimpleGraph W) (a : V) : H ↪g G.xorProd H where
  toFun b := (a, b)
  inj' _ _ h := (Prod.mk.inj h).2
  map_rel_iff' := xorProd_adj_right

/-- Definitional formula for `SimpleGraph.xorProdRight`. -/
theorem xorProdRight_def (G : SimpleGraph V) (H : SimpleGraph W) (a : V) :
    (G.xorProdRight H a : W → V × W) = Prod.mk a := rfl

@[simp, grind =] theorem xorProdRight_apply (G : SimpleGraph V) (H : SimpleGraph W) (a : V)
    (b : W) : G.xorProdRight H a b = (a, b) := rfl

/-- Functorial action of `SimpleGraph.xorProd` on graph embeddings `f : G₁ ↪g G₂` and
`g : H₁ ↪g H₂`. Arbitrary graph homomorphisms do not preserve `xorProd` in general due to the
negations in `Xor`. -/
def Embedding.xorProdMap {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {H₁ : SimpleGraph W₁}
    {H₂ : SimpleGraph W₂} (f : G₁ ↪g G₂) (g : H₁ ↪g H₂) : G₁.xorProd H₁ ↪g G₂.xorProd H₂ where
  toEmbedding := f.toEmbedding.prodMap g.toEmbedding
  map_rel_iff' := fun {x y} ↦ by simp [xorProd_adj, f.map_adj_iff, g.map_adj_iff]

/-- Definitional formula for `SimpleGraph.Embedding.xorProdMap`. -/
theorem Embedding.xorProdMap_def {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} (f : G₁ ↪g G₂) (g : H₁ ↪g H₂) :
    (f.xorProdMap g : V₁ × W₁ → V₂ × W₂) = Prod.map f g := rfl

@[simp, grind =] theorem Embedding.xorProdMap_apply {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} (f : G₁ ↪g G₂) (g : H₁ ↪g H₂)
    (x : V₁ × W₁) : f.xorProdMap g x = (f x.1, g x.2) := rfl

/-- The XOR product of identity embeddings is the identity embedding. -/
@[simp] theorem Embedding.xorProdMap_id {G : SimpleGraph V} {H : SimpleGraph W} :
    (Embedding.refl : G ↪g G).xorProdMap (Embedding.refl : H ↪g H) = Embedding.refl := by
  ext x <;> rfl

/-- The XOR product of graph embeddings respects composition. -/
theorem Embedding.xorProdMap_comp {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {G₃ : SimpleGraph X} {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} {H₃ : SimpleGraph V}
    (f₂ : G₂ ↪g G₃) (f₁ : G₁ ↪g G₂) (g₂ : H₂ ↪g H₃) (g₁ : H₁ ↪g H₂) :
    (f₂.comp f₁).xorProdMap (g₂.comp g₁) = (f₂.xorProdMap g₂).comp (f₁.xorProdMap g₁) := by
  ext x <;> rfl

/-- Congruence isomorphism `G₁.xorProd H₁ ≃g G₂.xorProd H₂` induced by `e₁ : G₁ ≃g G₂` and
`e₂ : H₁ ≃g H₂`. -/
def Iso.xorProdCongr {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {H₁ : SimpleGraph W₁}
    {H₂ : SimpleGraph W₂} (e₁ : G₁ ≃g G₂) (e₂ : H₁ ≃g H₂) :
    G₁.xorProd H₁ ≃g G₂.xorProd H₂ where
  toEquiv := e₁.toEquiv.prodCongr e₂.toEquiv
  map_rel_iff' := fun {x y} ↦ by simp [xorProd_adj, e₁.map_adj_iff, e₂.map_adj_iff]

/-- Definitional formula for `SimpleGraph.Iso.xorProdCongr`. -/
theorem Iso.xorProdCongr_def {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} (e₁ : G₁ ≃g G₂) (e₂ : H₁ ≃g H₂) :
    (e₁.xorProdCongr e₂ : V₁ × W₁ → V₂ × W₂) = Prod.map e₁ e₂ := rfl

@[simp, grind =] theorem Iso.xorProdCongr_apply {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} (e₁ : G₁ ≃g G₂) (e₂ : H₁ ≃g H₂)
    (x : V₁ × W₁) : e₁.xorProdCongr e₂ x = (e₁ x.1, e₂ x.2) := rfl

@[simp, grind =] theorem Iso.xorProdCongr_symm_apply {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} (e₁ : G₁ ≃g G₂) (e₂ : H₁ ≃g H₂)
    (y : V₂ × W₂) : (e₁.xorProdCongr e₂).symm y = (e₁.symm y.1, e₂.symm y.2) := rfl

/-- Left clique-number lower bound: `G.cliqueNum ≤ (G.xorProd H).cliqueNum` for finite `V`, `W`
and nonempty `W`. -/
theorem le_cliqueNum_xorProd_left [Finite V] [Finite W] [Nonempty W]
    (G : SimpleGraph V) (H : SimpleGraph W) : G.cliqueNum ≤ (G.xorProd H).cliqueNum :=
  cliqueNum_le_of_embedding (G.xorProdLeft H (Classical.arbitrary W))

/-- Right clique-number lower bound: `H.cliqueNum ≤ (G.xorProd H).cliqueNum` for finite `V`, `W`
and nonempty `V`. -/
theorem le_cliqueNum_xorProd_right [Finite V] [Finite W] [Nonempty V]
    (G : SimpleGraph V) (H : SimpleGraph W) : H.cliqueNum ≤ (G.xorProd H).cliqueNum :=
  cliqueNum_le_of_embedding (G.xorProdRight H (Classical.arbitrary V))

/-- Maximum clique-number lower bound for finite nonempty XOR products:
`max G.cliqueNum H.cliqueNum ≤ (G.xorProd H).cliqueNum`. -/
theorem max_cliqueNum_le_cliqueNum_xorProd [Finite V] [Finite W] [Nonempty V] [Nonempty W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    max G.cliqueNum H.cliqueNum ≤ (G.xorProd H).cliqueNum :=
  max_le (G.le_cliqueNum_xorProd_left H) (G.le_cliqueNum_xorProd_right H)

end XorProd

/-! ### 2. Indexed XOR Products and XOR Powers -/

section PiXorProdAndPow

variable {ι ι' : Type*} {U : ι → Type*} {U' : ι' → Type*} {V W X : Type*}

/-- Indexed XOR product of a family `G : ∀ i : ι, SimpleGraph (U i)` over a finite index type `ι`:
two tuples `x, y : ∀ i, U i` are adjacent iff an odd number of coordinates `i : ι` satisfy
`(G i).Adj (x i) (y i)`. Requiring `[Finite ι]` prevents `Set.ncard` from taking its infinite-set
junk value `0`. -/
@[nolint unusedArguments]
def piXorProd [Finite ι] (G : ∀ i, SimpleGraph (U i)) : SimpleGraph (∀ i, U i) where
  Adj x y := Odd {i : ι | (G i).Adj (x i) (y i)}.ncard
  symm.symm x y h := by
    have heq : {i : ι | (G i).Adj (y i) (x i)} = {i : ι | (G i).Adj (x i) (y i)} := by
      ext i; exact (G i).adj_comm (y i) (x i)
    rwa [heq]
  loopless.irrefl x h := by
    have hempty : {i : ι | (G i).Adj (x i) (x i)} = ∅ := by ext i; simp
    rw [hempty, Set.ncard_empty] at h
    exact Nat.not_odd_zero h

/-- Definitional equality for adjacency in `SimpleGraph.piXorProd`. -/
theorem piXorProd_def [Finite ι] (G : ∀ i, SimpleGraph (U i)) (x y : ∀ i, U i) :
    (piXorProd G).Adj x y = Odd {i : ι | (G i).Adj (x i) (y i)}.ncard := rfl

/-- Adjacency characterization for `SimpleGraph.piXorProd`. -/
@[simp, grind =]
theorem piXorProd_adj [Finite ι] {G : ∀ i, SimpleGraph (U i)} {x y : ∀ i, U i} :
    (piXorProd G).Adj x y ↔ Odd {i : ι | (G i).Adj (x i) (y i)}.ncard := Iff.rfl

/-- Decidable-filter characterization of adjacency in `SimpleGraph.piXorProd` when `[Fintype ι]`
and each factor has decidable adjacency. -/
theorem piXorProd_adj_iff_odd_card_filter [Fintype ι] {G : ∀ i, SimpleGraph (U i)}
    [∀ i, DecidableRel (G i).Adj] {x y : ∀ i, U i} :
    (piXorProd G).Adj x y ↔ Odd (Finset.univ.filter fun i ↦ (G i).Adj (x i) (y i)).card := by
  have heq : {i : ι | (G i).Adj (x i) (y i)} =
      ((Finset.univ.filter fun i ↦ (G i).Adj (x i) (y i) : Finset ι) : Set ι) := by ext i; simp
  rw [piXorProd_adj, heq, Set.ncard_coe_finset]

/-- Over an empty index type `ι`, the indexed XOR product is the edgeless graph `⊥`. -/
@[simp]
theorem piXorProd_of_isEmpty [IsEmpty ι] (G : ∀ i, SimpleGraph (U i)) : piXorProd G = ⊥ := by
  ext x y; simp [Set.eq_empty_of_isEmpty {i : ι | (G i).Adj (x i) (y i)}]

/-- The indexed XOR product of edgeless graphs is edgeless. -/
@[simp]
theorem piXorProd_bot [Finite ι] : piXorProd (fun i : ι ↦ (⊥ : SimpleGraph (U i))) = ⊥ := by
  ext x y; simp

/-- Decidable adjacency for `SimpleGraph.piXorProd` over a `Fintype` index type when each factor
has decidable adjacency. -/
instance instDecidableRelPiXorProdAdj [Fintype ι] (G : ∀ i, SimpleGraph (U i))
    [∀ i, DecidableRel (G i).Adj] : DecidableRel (piXorProd G).Adj := fun x y ↦
  decidable_of_iff (Odd (Finset.univ.filter fun i ↦ (G i).Adj (x i) (y i)).card)
    piXorProd_adj_iff_odd_card_filter.symm

/-- Reindexing and fiberwise congruence isomorphism `piXorProd G ≃g piXorProd G'` induced by an
index bijection `eι : ι ≃ ι'` and fiber graph isomorphisms `e : ∀ i, G i ≃g G' (eι i)`. -/
def piXorProdCongr [Finite ι] [Finite ι'] {G : ∀ i, SimpleGraph (U i)}
    {G' : ∀ i', SimpleGraph (U' i')} (eι : ι ≃ ι') (e : ∀ i, G i ≃g G' (eι i)) :
    piXorProd G ≃g piXorProd G' where
  toEquiv := Equiv.piCongr eι fun i ↦ (e i).toEquiv
  map_rel_iff' := by
    intro x y
    let eqv := Equiv.piCongr eι fun i ↦ (e i).toEquiv
    have himg : eι '' {i : ι | (G i).Adj (x i) (y i)} =
        {j : ι' | (G' j).Adj (eqv x j) (eqv y j)} := by
      ext j
      refine ⟨?_, fun hj ↦ ?_⟩
      · rintro ⟨i, hi, rfl⟩
        simpa [eqv, Equiv.piCongr_apply_apply, (e i).map_adj_iff] using hi
      · obtain ⟨i, rfl⟩ := eι.surjective j
        exact ⟨i, by simpa [eqv, Equiv.piCongr_apply_apply, (e i).map_adj_iff] using hj, rfl⟩
    change Odd {j : ι' | (G' j).Adj (eqv x j) (eqv y j)}.ncard ↔
      Odd {i : ι | (G i).Adj (x i) (y i)}.ncard
    rw [← himg, Set.ncard_image_of_injective _ eι.injective]

/-- Definitional formula for the underlying equivalence of `SimpleGraph.piXorProdCongr`. -/
theorem piXorProdCongr_def [Finite ι] [Finite ι'] {G : ∀ i, SimpleGraph (U i)}
    {G' : ∀ i', SimpleGraph (U' i')} (eι : ι ≃ ι') (e : ∀ i, G i ≃g G' (eι i)) :
    (piXorProdCongr eι e).toEquiv = Equiv.piCongr eι fun i ↦ (e i).toEquiv := rfl

@[simp, grind =] theorem piXorProdCongr_apply_apply [Finite ι] [Finite ι']
    {G : ∀ i, SimpleGraph (U i)} {G' : ∀ i', SimpleGraph (U' i')} (eι : ι ≃ ι')
    (e : ∀ i, G i ≃g G' (eι i)) (x : ∀ i, U i) (i : ι) :
    piXorProdCongr eι e x (eι i) = e i (x i) :=
  Equiv.piCongr_apply_apply eι (fun i ↦ (e i).toEquiv) x i

@[simp, grind =] theorem piXorProdCongr_symm_apply [Finite ι] [Finite ι']
    {G : ∀ i, SimpleGraph (U i)} {G' : ∀ i', SimpleGraph (U' i')} (eι : ι ≃ ι')
    (e : ∀ i, G i ≃g G' (eι i)) (y : ∀ i', U' i') (i : ι) :
    (piXorProdCongr eι e).symm y i = (e i).symm (y (eι i)) := rfl

/-- Fiberwise congruence isomorphism `piXorProd G ≃g piXorProd G'` over a fixed index type `ι`. -/
def Iso.piXorProdCongr [Finite ι] {U₁ U₂ : ι → Type*} {G : ∀ i, SimpleGraph (U₁ i)}
    {G' : ∀ i, SimpleGraph (U₂ i)} (e : ∀ i, G i ≃g G' i) :
    piXorProd G ≃g piXorProd G' where
  toFun x i := e i (x i)
  invFun y i := (e i).symm (y i)
  left_inv x := funext fun i ↦ (e i).symm_apply_apply (x i)
  right_inv y := funext fun i ↦ (e i).apply_symm_apply (y i)
  map_rel_iff' := fun {x y} ↦ by simp only [Equiv.coe_fn_mk, piXorProd_adj, (e _).map_adj_iff]

/-- Definitional formula for `SimpleGraph.Iso.piXorProdCongr`. -/
theorem Iso.piXorProdCongr_def [Finite ι] {U₁ U₂ : ι → Type*} {G : ∀ i, SimpleGraph (U₁ i)}
    {G' : ∀ i, SimpleGraph (U₂ i)} (e : ∀ i, G i ≃g G' i) :
    (Iso.piXorProdCongr e : (∀ i, U₁ i) → (∀ i, U₂ i)) = fun x i ↦ e i (x i) := rfl

@[simp, grind =] theorem Iso.piXorProdCongr_apply [Finite ι] {U₁ U₂ : ι → Type*}
    {G : ∀ i, SimpleGraph (U₁ i)} {G' : ∀ i, SimpleGraph (U₂ i)} (e : ∀ i, G i ≃g G' i)
    (x : ∀ i, U₁ i) (i : ι) : Iso.piXorProdCongr e x i = e i (x i) := rfl

@[simp, grind =] theorem Iso.piXorProdCongr_symm_apply [Finite ι] {U₁ U₂ : ι → Type*}
    {G : ∀ i, SimpleGraph (U₁ i)} {G' : ∀ i, SimpleGraph (U₂ i)} (e : ∀ i, G i ≃g G' i)
    (y : ∀ i, U₂ i) (i : ι) : (Iso.piXorProdCongr e).symm y i = (e i).symm (y i) := rfl

/-- Functorial action of `SimpleGraph.piXorProd` on graph embeddings `f : ∀ i, G i ↪g G' i`. -/
def Embedding.piXorProdMap [Finite ι] {U₁ U₂ : ι → Type*} {G : ∀ i, SimpleGraph (U₁ i)}
    {G' : ∀ i, SimpleGraph (U₂ i)} (f : ∀ i, G i ↪g G' i) :
    piXorProd G ↪g piXorProd G' where
  toEmbedding :=
    ({ toFun := fun x i ↦ f i (x i)
       inj' := fun _ _ h ↦ funext fun i ↦ (f i).injective (congrFun h i) } :
      (∀ i, U₁ i) ↪ (∀ i, U₂ i))
  map_rel_iff' := by
    intro x y
    change Odd {i : ι | (G' i).Adj (f i (x i)) (f i (y i))}.ncard ↔
      Odd {i : ι | (G i).Adj (x i) (y i)}.ncard
    simp only [(f _).map_adj_iff]

/-- Definitional formula for `SimpleGraph.Embedding.piXorProdMap`. -/
theorem Embedding.piXorProdMap_def [Finite ι] {U₁ U₂ : ι → Type*} {G : ∀ i, SimpleGraph (U₁ i)}
    {G' : ∀ i, SimpleGraph (U₂ i)} (f : ∀ i, G i ↪g G' i) :
    (Embedding.piXorProdMap f : (∀ i, U₁ i) → (∀ i, U₂ i)) = fun x i ↦ f i (x i) := rfl

@[simp, grind =] theorem Embedding.piXorProdMap_apply [Finite ι] {U₁ U₂ : ι → Type*}
    {G : ∀ i, SimpleGraph (U₁ i)} {G' : ∀ i, SimpleGraph (U₂ i)} (f : ∀ i, G i ↪g G' i)
    (x : ∀ i, U₁ i) (i : ι) : Embedding.piXorProdMap f x i = f i (x i) := rfl

/-- The indexed XOR product of identity embeddings is the identity embedding. -/
@[simp] theorem Embedding.piXorProdMap_id [Finite ι] {G : ∀ i, SimpleGraph (U i)} :
    Embedding.piXorProdMap (fun i ↦ (Embedding.refl : G i ↪g G i)) = Embedding.refl := by
  ext x i; rfl

/-- The indexed XOR product of graph embeddings respects composition. -/
theorem Embedding.piXorProdMap_comp [Finite ι] {U₁ U₂ U₃ : ι → Type*}
    {G₁ : ∀ i, SimpleGraph (U₁ i)} {G₂ : ∀ i, SimpleGraph (U₂ i)}
    {G₃ : ∀ i, SimpleGraph (U₃ i)} (g : ∀ i, G₂ i ↪g G₃ i) (f : ∀ i, G₁ i ↪g G₂ i) :
    Embedding.piXorProdMap (fun i ↦ (g i).comp (f i)) =
      (Embedding.piXorProdMap g).comp (Embedding.piXorProdMap f) := by
  ext x i; rfl

/-- The `n`-th XOR power `G.xorPow n` of a simple graph `G` on `V`, defined on `Fin n → V` as the
`Fin n`-indexed XOR product of copies of `G`. -/
def xorPow (G : SimpleGraph V) (n : ℕ) : SimpleGraph (Fin n → V) :=
  piXorProd fun _ : Fin n ↦ G

/-- Definitional equality for `SimpleGraph.xorPow`. -/
theorem xorPow_def (G : SimpleGraph V) (n : ℕ) :
    G.xorPow n = piXorProd fun _ : Fin n ↦ G := rfl

/-- Adjacency characterization for `SimpleGraph.xorPow`. -/
@[simp, grind =]
theorem xorPow_adj {G : SimpleGraph V} {n : ℕ} {x y : Fin n → V} :
    (G.xorPow n).Adj x y ↔ Odd {i : Fin n | G.Adj (x i) (y i)}.ncard := Iff.rfl

/-- Decidable-filter characterization of adjacency in `SimpleGraph.xorPow` when
`[DecidableRel G.Adj]`. -/
theorem xorPow_adj_iff_odd_card_filter {G : SimpleGraph V} {n : ℕ} [DecidableRel G.Adj]
    {x y : Fin n → V} :
    (G.xorPow n).Adj x y ↔ Odd (Finset.univ.filter fun i : Fin n ↦ G.Adj (x i) (y i)).card :=
  piXorProd_adj_iff_odd_card_filter

/-- The `0`-th XOR power of any simple graph is the edgeless graph `⊥`. -/
@[simp]
theorem xorPow_zero (G : SimpleGraph V) : G.xorPow 0 = ⊥ := piXorProd_of_isEmpty _

/-- Every XOR power of the edgeless graph `⊥` is `⊥`. -/
@[simp]
theorem xorPow_bot (n : ℕ) : (⊥ : SimpleGraph V).xorPow n = ⊥ := piXorProd_bot

/-- Adjacency in `G.xorPow n` is decidable whenever adjacency in `G` is decidable. -/
instance instDecidableRelXorPowAdj (G : SimpleGraph V) (n : ℕ) [DecidableRel G.Adj] :
    DecidableRel (G.xorPow n).Adj :=
  inferInstanceAs (DecidableRel (piXorProd fun _ : Fin n ↦ G).Adj)

/-- Canonical graph isomorphism `G.xorPow 1 ≃g G` evaluating a 1-tuple at `0`. -/
def xorPowOneIso (G : SimpleGraph V) : G.xorPow 1 ≃g G where
  toFun x := x 0
  invFun v _ := v
  left_inv x := funext fun i ↦ congrArg x (Subsingleton.elim 0 i)
  right_inv _ := rfl
  map_rel_iff' := by
    intro x y
    change G.Adj (x 0) (y 0) ↔ (G.xorPow 1).Adj x y
    rw [xorPow_adj]
    by_cases h : G.Adj (x 0) (y 0)
    · have heq : {i : Fin 1 | G.Adj (x i) (y i)} = Set.univ := by
        ext i; simpa [Subsingleton.elim i 0] using h
      simp [h, heq]
    · have heq : {i : Fin 1 | G.Adj (x i) (y i)} = ∅ := by
        ext i; simpa [Subsingleton.elim i 0] using h
      simp [h, heq]

/-- Definitional formula for `SimpleGraph.xorPowOneIso`. -/
theorem xorPowOneIso_def (G : SimpleGraph V) :
    (G.xorPowOneIso : (Fin 1 → V) → V) = fun x ↦ x 0 := rfl

@[simp, grind =]
theorem xorPowOneIso_apply (G : SimpleGraph V) (x : Fin 1 → V) : G.xorPowOneIso x = x 0 := rfl

@[simp, grind =]
theorem xorPowOneIso_symm_apply (G : SimpleGraph V) (v : V) :
    G.xorPowOneIso.symm v = fun _ ↦ v := rfl

/-- Canonical graph isomorphism `G.xorPow 2 ≃g G.xorProd G` pairing coordinates `0` and `1`. -/
def xorPowTwoIso (G : SimpleGraph V) : G.xorPow 2 ≃g G.xorProd G where
  toFun x := (x 0, x 1)
  invFun p i := if i = 0 then p.1 else p.2
  left_inv x := funext fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
  right_inv _ := rfl
  map_rel_iff' := by
    intro x y
    change (G.xorProd G).Adj (x 0, x 1) (y 0, y 1) ↔ (G.xorPow 2).Adj x y
    rw [xorProd_adj, xorPow_adj]
    by_cases h0 : G.Adj (x 0) (y 0) <;> by_cases h1 : G.Adj (x 1) (y 1)
    · have heq : {i : Fin 2 | G.Adj (x i) (y i)} = Set.univ := by
        ext ⟨i, _⟩; match i with | 0 => simp [h0] | 1 => simp [h1]
      simp [Xor, h0, h1, heq]
    · have heq : {i : Fin 2 | G.Adj (x i) (y i)} = {0} := by
        ext ⟨i, _⟩; match i with | 0 => simp [h0] | 1 => simp [h1]
      simp [Xor, h0, h1, heq]
    · have heq : {i : Fin 2 | G.Adj (x i) (y i)} = {1} := by
        ext ⟨i, _⟩; match i with | 0 => simp [h0] | 1 => simp [h1]
      simp [Xor, h0, h1, heq]
    · have heq : {i : Fin 2 | G.Adj (x i) (y i)} = ∅ := by
        ext ⟨i, _⟩; match i with | 0 => simp [h0] | 1 => simp [h1]
      simp [Xor, h0, h1, heq]

/-- Definitional formula for `SimpleGraph.xorPowTwoIso`. -/
theorem xorPowTwoIso_def (G : SimpleGraph V) :
    (G.xorPowTwoIso : (Fin 2 → V) → V × V) = fun x ↦ (x 0, x 1) := rfl

@[simp, grind =]
theorem xorPowTwoIso_apply (G : SimpleGraph V) (x : Fin 2 → V) :
    G.xorPowTwoIso x = (x 0, x 1) := rfl

@[simp, grind =]
theorem xorPowTwoIso_symm_apply (G : SimpleGraph V) (p : V × V) (i : Fin 2) :
    G.xorPowTwoIso.symm p i = if i = 0 then p.1 else p.2 := rfl

/-- Canonical graph isomorphism `G.xorPow (n + 1) ≃g G.xorProd (G.xorPow n)` for every `n : ℕ`
(including `n = 0`), splitting a tuple into its head and tail. -/
def xorPowSuccIso (G : SimpleGraph V) (n : ℕ) :
    G.xorPow (n + 1) ≃g G.xorProd (G.xorPow n) where
  toEquiv :=
    ({ toFun := fun x ↦ (x 0, Fin.tail x)
       invFun := fun p ↦ Fin.cons p.1 p.2
       left_inv := Fin.cons_self_tail
       right_inv := fun p ↦ by simp } : (Fin (n + 1) → V) ≃ V × (Fin n → V))
  map_rel_iff' := by
    intro x y
    change (G.xorProd (G.xorPow n)).Adj (x 0, Fin.tail x) (y 0, Fin.tail y) ↔
      (G.xorPow (n + 1)).Adj x y
    rw [xorProd_adj, xorPow_adj, xorPow_adj]
    set S : Set (Fin (n + 1)) := {i : Fin (n + 1) | G.Adj (x i) (y i)}
    set T : Set (Fin n) := {j : Fin n | G.Adj (Fin.tail x j) (Fin.tail y j)}
    have hnot : (0 : Fin (n + 1)) ∉ Fin.succ '' T := by
      rintro ⟨j, -, hj⟩; exact Fin.succ_ne_zero j hj
    by_cases h0 : G.Adj (x 0) (y 0)
    · have hS : S = insert 0 (Fin.succ '' T) := by
        ext i; refine Fin.cases (by simp [S, h0]) (fun j ↦ by simp [S, T, Fin.tail]) i
      rw [hS, Set.ncard_insert_of_notMem hnot,
        Set.ncard_image_of_injective T (Fin.succ_injective n)]
      simp [Xor, h0, Nat.odd_add]
    · have hS : S = Fin.succ '' T := by
        ext i; refine Fin.cases (by simp [S, h0, Fin.succ_ne_zero])
          (fun j ↦ by simp [S, T, Fin.tail]) i
      rw [hS, Set.ncard_image_of_injective T (Fin.succ_injective n)]
      simp [Xor, h0]

/-- Definitional formula for `SimpleGraph.xorPowSuccIso`. -/
theorem xorPowSuccIso_def (G : SimpleGraph V) (n : ℕ) :
    (G.xorPowSuccIso n : (Fin (n + 1) → V) → V × (Fin n → V)) =
      fun x ↦ (x 0, Fin.tail x) := rfl

@[simp, grind =] theorem xorPowSuccIso_apply (G : SimpleGraph V) (n : ℕ) (x : Fin (n + 1) → V) :
    G.xorPowSuccIso n x = (x 0, Fin.tail x) := rfl

@[simp, grind =] theorem xorPowSuccIso_symm_apply (G : SimpleGraph V) (n : ℕ)
    (p : V × (Fin n → V)) : (G.xorPowSuccIso n).symm p = Fin.cons p.1 p.2 := rfl

/-- Canonical graph isomorphism `G.xorPow (m + n) ≃g (G.xorPow m).xorProd (G.xorPow n)` for
all `m, n : ℕ`, splitting and appending tuples along `Fin.castAdd` / `Fin.natAdd`. -/
def xorPowAddIso (G : SimpleGraph V) (m n : ℕ) :
    G.xorPow (m + n) ≃g (G.xorPow m).xorProd (G.xorPow n) where
  toFun x := (fun i ↦ x (Fin.castAdd n i), fun j ↦ x (Fin.natAdd m j))
  invFun p := Fin.append p.1 p.2
  left_inv _ := Fin.append_castAdd_natAdd
  right_inv p := Prod.ext (funext fun i ↦ Fin.append_left p.1 p.2 i)
    (funext fun j ↦ Fin.append_right p.1 p.2 j)
  map_rel_iff' := by
    intro x y
    change ((G.xorPow m).xorProd (G.xorPow n)).Adj
        (fun i ↦ x (Fin.castAdd n i), fun j ↦ x (Fin.natAdd m j))
        (fun i ↦ y (Fin.castAdd n i), fun j ↦ y (Fin.natAdd m j)) ↔
      (G.xorPow (m + n)).Adj x y
    rw [xorProd_adj, xorPow_adj, xorPow_adj, xorPow_adj]
    set S : Set (Fin (m + n)) := {k : Fin (m + n) | G.Adj (x k) (y k)}
    set S₁ : Set (Fin m) := {i : Fin m | G.Adj (x (Fin.castAdd n i)) (y (Fin.castAdd n i))}
    set S₂ : Set (Fin n) := {j : Fin n | G.Adj (x (Fin.natAdd m j)) (y (Fin.natAdd m j))}
    have hne : ∀ (i : Fin m) (j : Fin n), Fin.castAdd n i ≠ Fin.natAdd m j := fun i j h ↦ by
      have hv := congrArg Fin.val h; simp only [Fin.val_castAdd, Fin.val_natAdd] at hv; omega
    have hinj : Function.Injective (Fin.natAdd m : Fin n → Fin (m + n)) :=
      fun _ _ h ↦ Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))
    have hS : S = (Fin.castAdd n '' S₁) ∪ (Fin.natAdd m '' S₂) := by
      ext k
      refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
      · simp only [S, S₁, S₂, Set.mem_ofPred_eq, Set.mem_union, Set.mem_image]
        refine ⟨fun h ↦ Or.inl ⟨i, h, rfl⟩, ?_⟩
        rintro (⟨i', hi', hEq⟩ | ⟨j', _, hEq⟩)
        · exact (Fin.castAdd_injective m n hEq) ▸ hi'
        · exact absurd hEq.symm (hne i j')
      · simp only [S, S₁, S₂, Set.mem_ofPred_eq, Set.mem_union, Set.mem_image]
        refine ⟨fun h ↦ Or.inr ⟨j, h, rfl⟩, ?_⟩
        rintro (⟨i', _, hEq⟩ | ⟨j', hj', hEq⟩)
        · exact absurd hEq (hne i' j)
        · exact (hinj hEq) ▸ hj'
    have hdisj : Disjoint (Fin.castAdd n '' S₁) (Fin.natAdd m '' S₂) := by
      rw [Set.disjoint_left]; rintro _ ⟨i, -, rfl⟩ ⟨j, -, hEq⟩; exact hne i j hEq.symm
    rw [hS, Set.ncard_union_eq hdisj, Set.ncard_image_of_injective S₁ (Fin.castAdd_injective m n),
      Set.ncard_image_of_injective S₂ hinj, odd_add_iff_xor]

/-- Definitional formula for `SimpleGraph.xorPowAddIso`. -/
theorem xorPowAddIso_def (G : SimpleGraph V) (m n : ℕ) :
    (G.xorPowAddIso m n : (Fin (m + n) → V) → (Fin m → V) × (Fin n → V)) =
      fun x ↦ (fun i ↦ x (Fin.castAdd n i), fun j ↦ x (Fin.natAdd m j)) := rfl

@[simp, grind =]
theorem xorPowAddIso_apply (G : SimpleGraph V) (m n : ℕ) (x : Fin (m + n) → V) :
    G.xorPowAddIso m n x = (fun i ↦ x (Fin.castAdd n i), fun j ↦ x (Fin.natAdd m j)) := rfl

@[simp, grind =]
theorem xorPowAddIso_symm_apply (G : SimpleGraph V) (m n : ℕ) (p : (Fin m → V) × (Fin n → V)) :
    (G.xorPowAddIso m n).symm p = Fin.append p.1 p.2 := rfl

/-- Extension embedding `G.xorPow n ↪g G.xorPow (n + 1)` appending a fixed vertex `v : V` at the
last coordinate via `Fin.snoc`. Works for every `n : ℕ` (including `n = 0`). -/
def xorPowCastSuccEmb (G : SimpleGraph V) (n : ℕ) (v : V) : G.xorPow n ↪g G.xorPow (n + 1) where
  toEmbedding :=
    ({ toFun := fun x ↦ Fin.snoc (α := fun _ ↦ V) x v
       inj' := Fin.snoc_left_injective (α := fun _ ↦ V) v } : (Fin n → V) ↪ (Fin (n + 1) → V))
  map_rel_iff' := by
    intro x y
    change (G.xorPow (n + 1)).Adj (Fin.snoc (α := fun _ ↦ V) x v)
        (Fin.snoc (α := fun _ ↦ V) y v) ↔ (G.xorPow n).Adj x y
    rw [xorPow_adj, xorPow_adj]
    have himg : {k : Fin (n + 1) | G.Adj (Fin.snoc (α := fun _ ↦ V) x v k)
          (Fin.snoc (α := fun _ ↦ V) y v k)} =
        Fin.castSucc '' {i : Fin n | G.Adj (x i) (y i)} := by
      ext k
      refine Fin.lastCases (by simp [Fin.castSucc_ne_last]) (fun i ↦ ?_) k
      simp [Fin.snoc_castSucc, (Fin.castSucc_injective n).eq_iff]
    rw [himg, Set.ncard_image_of_injective _ (Fin.castSucc_injective n)]

/-- Definitional formula for `SimpleGraph.xorPowCastSuccEmb`. -/
theorem xorPowCastSuccEmb_def (G : SimpleGraph V) (n : ℕ) (v : V) :
    (G.xorPowCastSuccEmb n v : (Fin n → V) → (Fin (n + 1) → V)) =
      fun x ↦ Fin.snoc (α := fun _ ↦ V) x v := rfl

@[simp, grind =]
theorem xorPowCastSuccEmb_apply (G : SimpleGraph V) (n : ℕ) (v : V) (x : Fin n → V) :
    G.xorPowCastSuccEmb n v x = Fin.snoc (α := fun _ ↦ V) x v := rfl

/-- Functorial action of `SimpleGraph.xorPow` on a graph embedding `f : H ↪g G`. -/
def Embedding.xorPowMap {H : SimpleGraph W} {G : SimpleGraph V} (f : H ↪g G) (n : ℕ) :
    H.xorPow n ↪g G.xorPow n where
  toEmbedding :=
    ({ toFun := fun x i ↦ f (x i)
       inj' := fun _ _ h ↦ funext fun i ↦ f.injective (congrFun h i) } :
      (Fin n → W) ↪ (Fin n → V))
  map_rel_iff' := by
    intro x y
    change Odd {i : Fin n | G.Adj (f (x i)) (f (y i))}.ncard ↔
      Odd {i : Fin n | H.Adj (x i) (y i)}.ncard
    simp only [f.map_adj_iff]

/-- Definitional formula for `SimpleGraph.Embedding.xorPowMap`. -/
theorem Embedding.xorPowMap_def {H : SimpleGraph W} {G : SimpleGraph V} (f : H ↪g G) (n : ℕ) :
    (f.xorPowMap n : (Fin n → W) → (Fin n → V)) = fun x i ↦ f (x i) := rfl

@[simp, grind =]
theorem Embedding.xorPowMap_apply {H : SimpleGraph W} {G : SimpleGraph V} (f : H ↪g G) (n : ℕ)
    (x : Fin n → W) (i : Fin n) : f.xorPowMap n x i = f (x i) := rfl

/-- The `n`-th XOR power of the identity embedding is the identity embedding. -/
@[simp]
theorem Embedding.xorPowMap_id {G : SimpleGraph V} (n : ℕ) :
    (Embedding.refl : G ↪g G).xorPowMap n = Embedding.refl := by ext x i; rfl

/-- The `n`-th XOR power of graph embeddings respects composition. -/
theorem Embedding.xorPowMap_comp {H : SimpleGraph W} {G : SimpleGraph V} {K : SimpleGraph X}
    (g : G ↪g K) (f : H ↪g G) (n : ℕ) :
    (g.comp f).xorPowMap n = (g.xorPowMap n).comp (f.xorPowMap n) := by ext x i; rfl

/-- Congruence isomorphism `H.xorPow n ≃g G.xorPow n` induced by `e : H ≃g G`. -/
def Iso.xorPowCongr {H : SimpleGraph W} {G : SimpleGraph V} (e : H ≃g G) (n : ℕ) :
    H.xorPow n ≃g G.xorPow n where
  toFun x i := e (x i)
  invFun y i := e.symm (y i)
  left_inv x := funext fun i ↦ e.symm_apply_apply (x i)
  right_inv y := funext fun i ↦ e.apply_symm_apply (y i)
  map_rel_iff' := fun {x y} ↦ by simp only [Equiv.coe_fn_mk, xorPow_adj, e.map_adj_iff]

/-- Definitional formula for `SimpleGraph.Iso.xorPowCongr`. -/
theorem Iso.xorPowCongr_def {H : SimpleGraph W} {G : SimpleGraph V} (e : H ≃g G) (n : ℕ) :
    (e.xorPowCongr n : (Fin n → W) → (Fin n → V)) = fun x i ↦ e (x i) := rfl

@[simp, grind =]
theorem Iso.xorPowCongr_apply {H : SimpleGraph W} {G : SimpleGraph V} (e : H ≃g G) (n : ℕ)
    (x : Fin n → W) (i : Fin n) : e.xorPowCongr n x i = e (x i) := rfl

@[simp, grind =]
theorem Iso.xorPowCongr_symm_apply {H : SimpleGraph W} {G : SimpleGraph V} (e : H ≃g G)
    (n : ℕ) (y : Fin n → V) (i : Fin n) : (e.xorPowCongr n).symm y i = e.symm (y i) := rfl

/-- Characterization of cliques in `G.xorPow n`: `s` is a clique iff every pair of distinct
tuples in `s` is adjacent in `G` at an odd number of coordinates. -/
theorem isClique_xorPow_iff {G : SimpleGraph V} {n : ℕ} {s : Set (Fin n → V)} :
    (G.xorPow n).IsClique s ↔
      ∀ x ∈ s, ∀ y ∈ s, x ≠ y → Odd {i : Fin n | G.Adj (x i) (y i)}.ncard := Iff.rfl

/-- Characterization of `k`-cliques in `G.xorPow n`. -/
theorem isNClique_xorPow_iff {G : SimpleGraph V} {n k : ℕ} {s : Finset (Fin n → V)} :
    (G.xorPow n).IsNClique k s ↔
      (∀ x ∈ s, ∀ y ∈ s, x ≠ y → Odd {i : Fin n | G.Adj (x i) (y i)}.ncard) ∧ s.card = k := by
  simpa [isClique_xorPow_iff] using (G.xorPow n).isNClique_iff (n := k) (s := s)

/-- For every graph `G` (finite or infinite), `(G.xorPow 1).cliqueNum = G.cliqueNum`. -/
theorem cliqueNum_xorPow_one (G : SimpleGraph V) : (G.xorPow 1).cliqueNum = G.cliqueNum :=
  cliqueNum_eq_of_iso' G.xorPowOneIso

/-- For every graph `G` (finite or infinite), `(G.xorPow 2).cliqueNum = (G.xorProd G).cliqueNum`. -/
theorem cliqueNum_xorPow_two (G : SimpleGraph V) :
    (G.xorPow 2).cliqueNum = (G.xorProd G).cliqueNum :=
  cliqueNum_eq_of_iso' G.xorPowTwoIso

/-- One-step clique-number monotonicity for XOR powers of a finite graph given an explicit vertex
`v : V`: `(G.xorPow n).cliqueNum ≤ (G.xorPow (n + 1)).cliqueNum`. -/
theorem cliqueNum_xorPow_succ_le [Finite V] (G : SimpleGraph V) (n : ℕ) (v : V) :
    (G.xorPow n).cliqueNum ≤ (G.xorPow (n + 1)).cliqueNum :=
  cliqueNum_le_of_embedding (G.xorPowCastSuccEmb n v)

/-- Clique-number monotonicity for XOR powers of a finite nonempty graph:
`m ≤ n → (G.xorPow m).cliqueNum ≤ (G.xorPow n).cliqueNum`. -/
theorem cliqueNum_xorPow_mono [Finite V] [Nonempty V] (G : SimpleGraph V) {m n : ℕ}
    (h : m ≤ n) : (G.xorPow m).cliqueNum ≤ (G.xorPow n).cliqueNum := by
  induction n with
  | zero => obtain rfl : m = 0 := Nat.le_zero.mp h; exact le_rfl
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le h with rfl | hlt
    · exact le_rfl
    · exact (ih (Nat.lt_succ_iff.mp hlt)).trans
        (G.cliqueNum_xorPow_succ_le n (Classical.arbitrary V))

/-- Clique-number monotonicity for positive XOR powers of any finite graph (without requiring
`[Nonempty V]`): when `V` is empty and `1 ≤ m ≤ n`, both `Fin m → V` and `Fin n → V` are empty,
so both clique numbers equal `0`. -/
theorem cliqueNum_xorPow_mono_of_pos [Finite V] (G : SimpleGraph V) {m n : ℕ} (hm : 1 ≤ m)
    (h : m ≤ n) : (G.xorPow m).cliqueNum ≤ (G.xorPow n).cliqueNum := by
  rcases isEmpty_or_nonempty V with _ | _
  · have hm_empty : IsEmpty (Fin m → V) := ⟨fun x ↦ isEmptyElim (x ⟨0, hm⟩)⟩
    have hn_empty : IsEmpty (Fin n → V) := ⟨fun x ↦ isEmptyElim (x ⟨0, hm.trans h⟩)⟩
    simp [cliqueNum_of_isEmpty]
  · exact G.cliqueNum_xorPow_mono h

end PiXorProdAndPow

/-! ### 3. Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Non-vacuity witness: in `K_2.xorProd K_2`, `((0, 0), (0, 1))` is an adjacent pair while
`((0, 0), (1, 1))` is a distinct non-adjacent pair. -/
theorem exists_adj_and_not_adj_top_fin_two_xorProd :
    (∃ x y : Fin 2 × Fin 2,
      ((⊤ : SimpleGraph (Fin 2)).xorProd (⊤ : SimpleGraph (Fin 2))).Adj x y) ∧
      (∃ x y : Fin 2 × Fin 2, x ≠ y ∧
        ¬ ((⊤ : SimpleGraph (Fin 2)).xorProd (⊤ : SimpleGraph (Fin 2))).Adj x y) := by
  refine ⟨⟨(0, 0), (0, 1), by simp [Xor]⟩, ⟨(0, 0), (1, 1), by decide, by simp [Xor]⟩⟩

/-- Exact clique number witness: `((⊤ : SimpleGraph (Fin 2)).xorPow 2).cliqueNum = 2`. -/
theorem cliqueNum_top_fin_two_xorPow_two :
    ((⊤ : SimpleGraph (Fin 2)).xorPow 2).cliqueNum = 2 := by
  rw [cliqueNum_xorPow_two]
  refine le_antisymm ?_ (by simpa [cliqueNum_top] using
    (⊤ : SimpleGraph (Fin 2)).le_cliqueNum_xorProd_left (⊤ : SimpleGraph (Fin 2)))
  obtain ⟨s, hs⟩ :=
    ((⊤ : SimpleGraph (Fin 2)).xorProd (⊤ : SimpleGraph (Fin 2))).exists_isNClique_cliqueNum
  rw [← hs.card_eq]
  have hnot00_11 : ¬ ((0, 0) ∈ s ∧ (1, 1) ∈ s) := fun ⟨h00, h11⟩ ↦ by
    have hadj := hs.isClique h00 h11 (by decide); simp [Xor] at hadj
  have hnot01_10 : ¬ ((0, 1) ∈ s ∧ (1, 0) ∈ s) := fun ⟨h01, h10⟩ ↦ by
    have hadj := hs.isClique h01 h10 (by decide); simp [Xor] at hadj
  let x₁ : Fin 2 × Fin 2 := if (0, 0) ∈ s then (1, 1) else (0, 0)
  let x₂ : Fin 2 × Fin 2 := if (0, 1) ∈ s then (1, 0) else (0, 1)
  have hx₁ : x₁ ∉ s := by
    by_cases h : (0, 0) ∈ s
    · simp only [x₁, h, ↓reduceIte]; exact fun h11 ↦ hnot00_11 ⟨h, h11⟩
    · simp only [x₁, h, ↓reduceIte, not_false_eq_true]
  have hx₂ : x₂ ∉ s := by
    by_cases h : (0, 1) ∈ s
    · simp only [x₂, h, ↓reduceIte]; exact fun h10 ↦ hnot01_10 ⟨h, h10⟩
    · simp only [x₂, h, ↓reduceIte, not_false_eq_true]
  have hne : x₁ ≠ x₂ := by
    by_cases h1 : (0, 0) ∈ s <;> by_cases h2 : (0, 1) ∈ s <;> simp [x₁, x₂, h1, h2]
  have hle : (insert x₁ (insert x₂ s)).card ≤ (Finset.univ : Finset (Fin 2 × Fin 2)).card :=
    Finset.card_le_univ _
  rw [Finset.card_insert_of_notMem (by simp [hx₁, hne]), Finset.card_insert_of_notMem hx₂] at hle
  have huniv : (Finset.univ : Finset (Fin 2 × Fin 2)).card = 4 := by decide
  omega

/-- Sharpness of `[Nonempty W]` in `SimpleGraph.le_cliqueNum_xorProd_left`:
`((⊤ : SimpleGraph (Fin 2)).xorProd (⊥ : SimpleGraph Empty)).cliqueNum = 0` whereas
`(⊤ : SimpleGraph (Fin 2)).cliqueNum = 2`. -/
theorem cliqueNum_top_fin_two_xorProd_empty_eq_zero :
    ((⊤ : SimpleGraph (Fin 2)).xorProd (⊥ : SimpleGraph Empty)).cliqueNum = 0 :=
  cliqueNum_of_isEmpty _

/-- Sharpness of `1 ≤ m` (and `[Nonempty V]`) in XOR-power clique-number monotonicity:
`((⊥ : SimpleGraph Empty).xorPow 0).cliqueNum = 1` whereas
`((⊥ : SimpleGraph Empty).xorPow 1).cliqueNum = 0`. -/
theorem cliqueNum_empty_xorPow_zero_gt_one :
    ((⊥ : SimpleGraph Empty).xorPow 0).cliqueNum = 1 ∧
      ((⊥ : SimpleGraph Empty).xorPow 1).cliqueNum = 0 := by
  have h1 : IsEmpty (Fin 1 → Empty) := ⟨fun x ↦ isEmptyElim (x 0)⟩
  refine ⟨?_, cliqueNum_of_isEmpty _⟩
  rw [xorPow_zero]
  exact cliqueNum_bot (Fin 0 → Empty)

end Witnesses

end SimpleGraph
