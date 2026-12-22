module

public import PaperLib.Combinatorics.ErdosHajnal.Basic

import PaperLib.Combinatorics.ErdosHajnal.Virality

/-!
# Vertex Substitution, Attachment Closures, and the Escape Criterion

Layer-3 Erdős–Hajnal closure machinery on `SimpleGraph`: vertex substitution
$H_1[v_0 \leftarrow H_2]$ (`SimpleGraph.substGraph`), extension-fiber copy counting, viral
substitution closure (Alon–Pach–Solymosi / Fox–Nguyen–Scott–Seymour), isolated/universal vertex
and cograph virality, attachment closure operators $\mathcal{J}(\mathcal{B})$ (`InJClosure`) and
$\mathcal{H}(\mathcal{B})$ (`InHClosure`), structural decomposition, the prime/degree escape
criterion, tree primality, and escaping path and spider tree families.

## Main declarations

- `SimpleGraph.substGraph`, `SimpleGraph.compl_substGraph`, `SimpleGraph.natCard_substGraph_vert`,
  `SimpleGraph.isModule_substGraph_inr`, `SimpleGraph.not_isPrimeGraph_substGraph`,
  `SimpleGraph.substFiber`, `SimpleGraph.indCopyCount_eq_sum_substFiber`,
  `SimpleGraph.indCopyCount_substGraph_eq_sum`.
- `SimpleGraph.IsViral.substGraph`, `SimpleGraph.HasErdosHajnalGraph.substGraph`,
  `SimpleGraph.hasErdosHajnalGraph_substGraph_of_isViral`, `SimpleGraph.isViral_of_unique`,
  `SimpleGraph.isViral_of_isolated_vertex`, `SimpleGraph.isViral_of_universal_vertex`,
  `SimpleGraph.IsViral.sum`, `SimpleGraph.IsViral.join`, `SimpleGraph.IsCograph.isViral`.
- `SimpleGraph.InJClosure`, `SimpleGraph.InHClosure`, `SimpleGraph.inJClosure_decomp`,
  `SimpleGraph.inJClosure_idem`, `SimpleGraph.inHClosure_compl_iff`,
  `SimpleGraph.IsCograph.inHClosure`, `SimpleGraph.not_inJClosure_of_isPrimeGraph`,
  `SimpleGraph.not_inJClosure_compl_of_isPrimeGraph`, `SimpleGraph.not_inHClosure_of_order_le`,
  `SimpleGraph.IsTree.isPrimeGraph_iff_no_twin_leaves`, `SimpleGraph.isPrimeGraph_pathGraph_iff`,
  `SimpleGraph.spiderGraph`, `SimpleGraph.isTree_spiderGraph`,
  `SimpleGraph.isPrimeGraph_spiderGraph`, `SimpleGraph.not_inHClosure_pathGraph`,
  `SimpleGraph.not_inHClosure_spiderGraph_one_two`.

## References

* Zhiwei Guo, Haixing Zhao, Hong-Jian Lai, Yaping Mao, *On the regular k-independence number of
  graphs*, arXiv:1505.04867 (2015) (source licensed under CC BY 4.0).
-/

@[expose] public section

universe u

namespace SimpleGraph

/-! ### 1. Vertex Substitution -/

section VertexSubstitution
variable {W₁ W₂ : Type*}

/-- **Vertex substitution** $H_1[v_0 \leftarrow H_2]$ on `{v : W₁ // v ≠ v₀} ⊕ W₂`. -/
def substGraph (H₁ : SimpleGraph W₁) (H₂ : SimpleGraph W₂) (v₀ : W₁) :
    SimpleGraph ({v : W₁ // v ≠ v₀} ⊕ W₂) where
  Adj
    | .inl u, .inl w => H₁.Adj u.val w.val | .inr x, .inr y => H₂.Adj x y
    | .inl u, .inr _ => H₁.Adj u.val v₀ | .inr _, .inl u => H₁.Adj v₀ u.val
  symm.symm
    | .inl _, .inl _ => H₁.adj_symm | .inr _, .inr _ => H₂.adj_symm
    | .inl _, .inr _ => H₁.adj_symm | .inr _, .inl _ => H₁.adj_symm
  loopless.irrefl | .inl u => H₁.loopless.irrefl u.val | .inr x => H₂.loopless.irrefl x

lemma substGraph_def (H₁ : SimpleGraph W₁) (H₂ : SimpleGraph W₂) (v₀ : W₁) :
    (H₁.substGraph H₂ v₀).Adj = fun a b ↦ match a, b with
      | .inl u, .inl w => H₁.Adj u.val w.val | .inr x, .inr y => H₂.Adj x y
      | .inl u, .inr _ => H₁.Adj u.val v₀ | .inr _, .inl u => H₁.Adj v₀ u.val := rfl

section
variable {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} {v₀ : W₁}
@[simp, grind =] lemma substGraph_adj_inl_inl {u w : {v : W₁ // v ≠ v₀}} :
    (H₁.substGraph H₂ v₀).Adj (.inl u) (.inl w) ↔ H₁.Adj u.val w.val := .rfl

@[simp, grind =] lemma substGraph_adj_inr_inr {x y : W₂} :
    (H₁.substGraph H₂ v₀).Adj (.inr x) (.inr y) ↔ H₂.Adj x y := .rfl

@[simp, grind =] lemma substGraph_adj_inl_inr {u : {v : W₁ // v ≠ v₀}} {x : W₂} :
    (H₁.substGraph H₂ v₀).Adj (.inl u) (.inr x) ↔ H₁.Adj u.val v₀ := .rfl

@[simp, grind =] lemma substGraph_adj_inr_inl {x : W₂} {u : {v : W₁ // v ≠ v₀}} :
    (H₁.substGraph H₂ v₀).Adj (.inr x) (.inl u) ↔ H₁.Adj v₀ u.val := .rfl
end

instance instDecidableRelSubstGraphAdj (H₁ : SimpleGraph W₁) (H₂ : SimpleGraph W₂) (v₀ : W₁)
    [DecidableRel H₁.Adj] [DecidableRel H₂.Adj] : DecidableRel (H₁.substGraph H₂ v₀).Adj
  | .inl u, .inl w => ‹DecidableRel H₁.Adj› u.val w.val
  | .inr x, .inr y => ‹DecidableRel H₂.Adj› x y
  | .inl u, .inr _ => ‹DecidableRel H₁.Adj› u.val v₀
  | .inr _, .inl u => ‹DecidableRel H₁.Adj› v₀ u.val

/-- Complementation commutes with vertex substitution. -/
@[simp, grind =] lemma compl_substGraph (H₁ : SimpleGraph W₁) (H₂ : SimpleGraph W₂) (v₀ : W₁) :
    (H₁.substGraph H₂ v₀)ᶜ = H₁ᶜ.substGraph H₂ᶜ v₀ := by
  ext (u | x) (w | y)
  · simp [compl_adj, Subtype.ext_iff]
  · simp [compl_adj, u.property]
  · simp [compl_adj, w.property.symm]
  · simp [compl_adj]

/-- Vertex count of a finite substitution: $|V(H_1[v_0 \leftarrow H_2])| = |W_1| - 1 + |W_2|$. -/
lemma natCard_substGraph_vert [Finite W₁] [Finite W₂] (v₀ : W₁) :
    Nat.card ({v : W₁ // v ≠ v₀} ⊕ W₂) = Nat.card W₁ - 1 + Nat.card W₂ := by
  classical
  have : Fintype W₁ := Fintype.ofFinite W₁; have : Fintype W₂ := Fintype.ofFinite W₂
  simp only [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_subtype_compl,
    Fintype.card_subtype_eq]

/-- The substituted fiber `Set.range Sum.inr` is always a module of `H₁.substGraph H₂ v₀`. -/
lemma isModule_substGraph_inr (H₁ : SimpleGraph W₁) (H₂ : SimpleGraph W₂) (v₀ : W₁) :
    (H₁.substGraph H₂ v₀).IsModule (Set.range Sum.inr) := by
  rintro (u | z) hx _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; · simp
  · exact (hx ⟨z, rfl⟩).elim

/-- Substituting a nontrivial graph into a nontrivial graph never yields a prime graph. -/
theorem not_isPrimeGraph_substGraph [Nontrivial W₁] [Nontrivial W₂]
    (H₁ : SimpleGraph W₁) (H₂ : SimpleGraph W₂) (v₀ : W₁) :
    ¬ (H₁.substGraph H₂ v₀).IsPrimeGraph := by
  obtain ⟨u, hu⟩ := exists_ne v₀; obtain ⟨x, y, hxy⟩ := exists_pair_ne W₂
  exact not_isPrimeGraph_iff.mpr ⟨Set.range Sum.inr, isModule_substGraph_inr H₁ H₂ v₀,
    fun huniv ↦ (by simp : (Sum.inl ⟨u, hu⟩ : {v : W₁ // v ≠ v₀} ⊕ W₂) ∉ Set.range Sum.inr)
      (huniv ▸ Set.mem_univ _), ⟨.inr x, ⟨x, rfl⟩, .inr y, ⟨y, rfl⟩, Sum.inr_injective.ne hxy⟩⟩

/-- Substituting `H₂` into a 1-vertex graph `H₁` yields a graph isomorphic to `H₂`. -/
def substGraphIsoRightOfSubsingleton [Subsingleton W₁]
    (H₁ : SimpleGraph W₁) (H₂ : SimpleGraph W₂) (v₀ : W₁) : H₁.substGraph H₂ v₀ ≃g H₂ :=
  ⟨⟨fun | .inl u => (u.property (Subsingleton.elim _ _)).elim | .inr x => x, .inr,
    fun | .inl u => (u.property (Subsingleton.elim _ _)).elim | .inr _ => rfl, fun _ ↦ rfl⟩,
    fun {a b} ↦ match a, b with
      | .inl u, _ => (u.property (Subsingleton.elim _ _)).elim
      | .inr _, .inl w => (w.property (Subsingleton.elim _ _)).elim | .inr _, .inr _ => .rfl⟩

@[simp] lemma substGraphIsoRightOfSubsingleton_apply_inr [Subsingleton W₁]
    (H₁ : SimpleGraph W₁) (H₂ : SimpleGraph W₂) (v₀ : W₁) (x : W₂) :
    substGraphIsoRightOfSubsingleton H₁ H₂ v₀ (.inr x) = x := rfl

@[simp] lemma substGraphIsoRightOfSubsingleton_symm_apply [Subsingleton W₁]
    (H₁ : SimpleGraph W₁) (H₂ : SimpleGraph W₂) (v₀ : W₁) (x : W₂) :
    (substGraphIsoRightOfSubsingleton H₁ H₂ v₀).symm x = .inr x := rfl

/-- Substituting a 1-vertex graph `H₂` into `H₁` yields a graph isomorphic to `H₁`. -/
noncomputable def substGraphIsoLeftOfSubsingleton [Subsingleton W₂]
    (H₁ : SimpleGraph W₁) (H₂ : SimpleGraph W₂) (v₀ : W₁) (w₀ : W₂) :
    H₁.substGraph H₂ v₀ ≃g H₁ := by
  classical
  exact ⟨⟨fun | .inl u => u.val | .inr _ => v₀,
    fun v ↦ if hv : v = v₀ then .inr w₀ else .inl ⟨v, hv⟩,
    fun | .inl u => by simp [u.property] | .inr x => by simp [Subsingleton.elim w₀ x],
    fun v ↦ by by_cases hv : v = v₀ <;> simp [hv]⟩, fun {a b} ↦ by
    rcases a with _ | x <;> rcases b with _ | y <;> first | rfl | simp [Subsingleton.elim x y]⟩

@[simp] lemma substGraphIsoLeftOfSubsingleton_apply_inl [Subsingleton W₂]
    (H₁ : SimpleGraph W₁) (H₂ : SimpleGraph W₂) (v₀ : W₁) (w₀ : W₂) (u : {v : W₁ // v ≠ v₀}) :
    substGraphIsoLeftOfSubsingleton H₁ H₂ v₀ w₀ (.inl u) = u.val := rfl

@[simp] lemma substGraphIsoLeftOfSubsingleton_apply_inr [Subsingleton W₂]
    (H₁ : SimpleGraph W₁) (H₂ : SimpleGraph W₂) (v₀ : W₁) (w₀ : W₂) (x : W₂) :
    substGraphIsoLeftOfSubsingleton H₁ H₂ v₀ w₀ (.inr x) = v₀ := rfl

@[simp] lemma substGraphIsoLeftOfSubsingleton_symm_apply_self [Subsingleton W₂]
    (H₁ : SimpleGraph W₁) (H₂ : SimpleGraph W₂) (v₀ : W₁) (w₀ : W₂) :
    (substGraphIsoLeftOfSubsingleton H₁ H₂ v₀ w₀).symm v₀ = .inr w₀ :=
  (substGraphIsoLeftOfSubsingleton H₁ H₂ v₀ w₀).symm_apply_eq.mpr rfl

@[simp] lemma substGraphIsoLeftOfSubsingleton_symm_apply_of_ne [Subsingleton W₂]
    (H₁ : SimpleGraph W₁) (H₂ : SimpleGraph W₂) (v₀ : W₁) (w₀ : W₂) {v : W₁} (hv : v ≠ v₀) :
    (substGraphIsoLeftOfSubsingleton H₁ H₂ v₀ w₀).symm v = .inl ⟨v, hv⟩ :=
  (substGraphIsoLeftOfSubsingleton H₁ H₂ v₀ w₀).symm_apply_eq.mpr rfl

/-- Iterated vertex substitution into $\overline{K_2}$ produces the disjoint sum `H₁ ⊕g H₂`. -/
def substGraphBotBoolIsoSum (H₁ : SimpleGraph W₁) (H₂ : SimpleGraph W₂) :
    ((⊥ : SimpleGraph (ULift.{u} Bool)).substGraph H₁ (.up false)).substGraph H₂
      (.inl ⟨.up true, by decide⟩) ≃g H₁ ⊕g H₂ :=
  ⟨⟨fun | .inl ⟨.inl ⟨⟨false⟩, h⟩, _⟩ => (h rfl).elim | .inl ⟨.inl ⟨⟨true⟩, _⟩, h⟩ => (h rfl).elim
        | .inl ⟨.inr x, _⟩ => .inl x | .inr y => .inr y,
    fun | .inl x => .inl ⟨.inr x, Sum.inr_ne_inl⟩ | .inr y => .inr y,
    fun | .inl ⟨.inl ⟨⟨false⟩, h⟩, _⟩ => (h rfl).elim | .inl ⟨.inl ⟨⟨true⟩, _⟩, h⟩ => (h rfl).elim
        | .inl ⟨.inr _, _⟩ => rfl | .inr _ => rfl,
    fun | .inl _ => rfl | .inr _ => rfl⟩, fun {a b} ↦ by
    rcases a with ⟨⟨⟨false | true⟩, h0⟩ | _, h1⟩ | _ <;>
      first | exact (h0 rfl).elim | exact (h1 rfl).elim |
        (rcases b with ⟨⟨⟨false | true⟩, h0⟩ | _, h1⟩ | _ <;>
          first | exact (h0 rfl).elim | exact (h1 rfl).elim | rfl | simp)⟩

@[simp] lemma substGraphBotBoolIsoSum_apply_inl (H₁ : SimpleGraph W₁) (H₂ : SimpleGraph W₂)
    (x : W₁) (h : (Sum.inr x : {v : ULift.{u} Bool // v ≠ .up false} ⊕ W₁) ≠
      .inl ⟨.up true, by decide⟩) :
    substGraphBotBoolIsoSum.{u} H₁ H₂ (.inl ⟨.inr x, h⟩) = .inl x := rfl

@[simp] lemma substGraphBotBoolIsoSum_apply_inr (H₁ : SimpleGraph W₁) (H₂ : SimpleGraph W₂)
    (y : W₂) : substGraphBotBoolIsoSum.{u} H₁ H₂ (.inr y) = .inr y := rfl

@[simp] lemma substGraphBotBoolIsoSum_symm_apply_inl (H₁ : SimpleGraph W₁) (H₂ : SimpleGraph W₂)
    (x : W₁) : (substGraphBotBoolIsoSum.{u} H₁ H₂).symm (.inl x) =
      .inl ⟨.inr x, Sum.inr_ne_inl⟩ := rfl

@[simp] lemma substGraphBotBoolIsoSum_symm_apply_inr (H₁ : SimpleGraph W₁) (H₂ : SimpleGraph W₂)
    (y : W₂) : (substGraphBotBoolIsoSum.{u} H₁ H₂).symm (.inr y) = .inr y := rfl

/-- Iterated vertex substitution into $K_2$ produces the complete join `H₁.join H₂`. -/
def substGraphTopBoolIsoJoin (H₁ : SimpleGraph W₁) (H₂ : SimpleGraph W₂) :
    ((⊤ : SimpleGraph (ULift.{u} Bool)).substGraph H₁ (.up false)).substGraph H₂
      (.inl ⟨.up true, by decide⟩) ≃g H₁.join H₂ where
  toEquiv := (substGraphBotBoolIsoSum.{u} H₁ᶜ H₂ᶜ).toEquiv
  map_rel_iff' {a b} := by
    have h := (substGraphBotBoolIsoSum.{u} H₁ᶜ H₂ᶜ).compl.map_rel_iff' (a := a) (b := b)
    simpa [compl_substGraph, compl_sum_eq_join_compl] using h

@[simp] lemma substGraphTopBoolIsoJoin_apply_inl (H₁ : SimpleGraph W₁) (H₂ : SimpleGraph W₂)
    (x : W₁) (h : (Sum.inr x : {v : ULift.{u} Bool // v ≠ .up false} ⊕ W₁) ≠
      .inl ⟨.up true, by decide⟩) :
    substGraphTopBoolIsoJoin.{u} H₁ H₂ (.inl ⟨.inr x, h⟩) = .inl x := rfl

@[simp] lemma substGraphTopBoolIsoJoin_apply_inr (H₁ : SimpleGraph W₁) (H₂ : SimpleGraph W₂)
    (y : W₂) : substGraphTopBoolIsoJoin.{u} H₁ H₂ (.inr y) = .inr y := rfl

@[simp] lemma substGraphTopBoolIsoJoin_symm_apply_inl (H₁ : SimpleGraph W₁) (H₂ : SimpleGraph W₂)
    (x : W₁) : (substGraphTopBoolIsoJoin.{u} H₁ H₂).symm (.inl x) =
      .inl ⟨.inr x, Sum.inr_ne_inl⟩ := rfl

@[simp] lemma substGraphTopBoolIsoJoin_symm_apply_inr (H₁ : SimpleGraph W₁) (H₂ : SimpleGraph W₂)
    (y : W₂) : (substGraphTopBoolIsoJoin.{u} H₁ H₂).symm (.inr y) = .inr y := rfl

end VertexSubstitution

/-! ### 2. Extension Fibers and Viral Substitution Closure -/

section SubstitutionVirality
variable {V W W₁ W₂ : Type*}

/-- The **extension fiber** $X_\psi \subseteq V(G)$ of $\psi : (H_1 - v_0) \hookrightarrow G$. -/
def substFiber (G : SimpleGraph V) (H₁ : SimpleGraph W₁) (v₀ : W₁)
    (ψ : H₁.induce {v : W₁ | v ≠ v₀} ↪g G) : Set V :=
  {x : V | (∀ u : {v : W₁ // v ≠ v₀}, x ≠ ψ u) ∧
    ∀ u : {v : W₁ // v ≠ v₀}, G.Adj (ψ u) x ↔ H₁.Adj u.val v₀}

lemma substFiber_def (G : SimpleGraph V) (H₁ : SimpleGraph W₁) (v₀ : W₁)
    (ψ : H₁.induce {v : W₁ | v ≠ v₀} ↪g G) :
    substFiber G H₁ v₀ ψ = {x : V | (∀ u : {v : W₁ // v ≠ v₀}, x ≠ ψ u) ∧
      ∀ u : {v : W₁ // v ≠ v₀}, G.Adj (ψ u) x ↔ H₁.Adj u.val v₀} := rfl

@[simp, grind =] lemma mem_substFiber {G : SimpleGraph V} {H₁ : SimpleGraph W₁} {v₀ : W₁}
    {ψ : H₁.induce {v : W₁ | v ≠ v₀} ↪g G} {x : V} :
    x ∈ substFiber G H₁ v₀ ψ ↔ (∀ u : {v : W₁ // v ≠ v₀}, x ≠ ψ u) ∧
      ∀ u : {v : W₁ // v ≠ v₀}, G.Adj (ψ u) x ↔ H₁.Adj u.val v₀ := .rfl

/-- Fiber decomposition bijection: $(H_1 \hookrightarrow G) \simeq \Sigma_\psi X_\psi$. -/
noncomputable def embeddingEquivSigmaSubstFiber
    (G : SimpleGraph V) (H₁ : SimpleGraph W₁) (v₀ : W₁) :
    (H₁ ↪g G) ≃ Σ ψ : H₁.induce {v : W₁ | v ≠ v₀} ↪g G, substFiber G H₁ v₀ ψ := by
  classical
  have hsig : ∀ {a b : Σ ψ, substFiber G H₁ v₀ ψ}, a.1 = b.1 → a.2.val = b.2.val → a = b := by
    rintro ⟨_, _, _⟩ ⟨_, _, _⟩ rfl rfl; rfl
  exact ⟨fun f ↦ ⟨f.comp (Embedding.induce {v : W₁ | v ≠ v₀}),
      ⟨f v₀, fun u h ↦ u.property (f.injective h.symm), fun u ↦ f.map_rel_iff'⟩⟩,
    fun ⟨ψ, ⟨x, hx_ne, hx_adj⟩⟩ ↦ ⟨⟨fun v ↦ if hv : v = v₀ then x else ψ ⟨v, hv⟩, fun a b hab ↦ by
      by_cases ha : a = v₀ <;> by_cases hb : b = v₀
      · exact ha.trans hb.symm
      · simp only [ha, hb, ↓reduceDIte] at hab; exact (hx_ne ⟨b, hb⟩ hab).elim
      · simp only [ha, hb, ↓reduceDIte] at hab; exact (hx_ne ⟨a, ha⟩ hab.symm).elim
      · simp only [ha, hb, ↓reduceDIte] at hab; exact congrArg Subtype.val (ψ.injective hab)⟩,
      fun {a b} ↦ by
        by_cases ha : a = v₀ <;> by_cases hb : b = v₀
        · subst ha hb; simp
        · subst ha; simpa [hb, G.adj_comm, H₁.adj_comm] using hx_adj ⟨b, hb⟩
        · subst hb; simpa [ha] using hx_adj ⟨a, ha⟩
        · simp [ha, hb]⟩,
    fun f ↦ by ext v; by_cases hv : v = v₀ <;> simp [hv],
    fun ⟨ψ, ⟨x, _, _⟩⟩ ↦ hsig (by ext u; have hu : u.val ≠ v₀ := u.property; simp [hu]) (by simp)⟩

@[simp] lemma embeddingEquivSigmaSubstFiber_apply_fst (G : SimpleGraph V) (H₁ : SimpleGraph W₁)
    (v₀ : W₁) (f : H₁ ↪g G) :
    (embeddingEquivSigmaSubstFiber G H₁ v₀ f).1 = f.comp (Embedding.induce {v : W₁ | v ≠ v₀}) :=
  rfl

@[simp] lemma embeddingEquivSigmaSubstFiber_apply_snd_val (G : SimpleGraph V) (H₁ : SimpleGraph W₁)
    (v₀ : W₁) (f : H₁ ↪g G) : (embeddingEquivSigmaSubstFiber G H₁ v₀ f).2.val = f v₀ := rfl

@[simp] lemma embeddingEquivSigmaSubstFiber_symm_apply_self (G : SimpleGraph V)
    (H₁ : SimpleGraph W₁) (v₀ : W₁)
    (p : Σ ψ : H₁.induce {v : W₁ | v ≠ v₀} ↪g G, substFiber G H₁ v₀ ψ) :
    (embeddingEquivSigmaSubstFiber G H₁ v₀).symm p v₀ = p.2.val := by
  have h := (embeddingEquivSigmaSubstFiber G H₁ v₀).apply_symm_apply p
  exact (congrArg (fun q ↦ q.2.val) h : _)

@[simp] lemma embeddingEquivSigmaSubstFiber_symm_apply_of_ne (G : SimpleGraph V)
    (H₁ : SimpleGraph W₁) (v₀ : W₁)
    (p : Σ ψ : H₁.induce {v : W₁ | v ≠ v₀} ↪g G, substFiber G H₁ v₀ ψ) {v : W₁} (hv : v ≠ v₀) :
    (embeddingEquivSigmaSubstFiber G H₁ v₀).symm p v = p.1 ⟨v, hv⟩ := by
  have h := congrArg Sigma.fst ((embeddingEquivSigmaSubstFiber G H₁ v₀).apply_symm_apply p)
  exact DFunLike.congr_fun h ⟨v, hv⟩

/-- Substitution-embedding bijection into extension-fiber embeddings of `H₂`. -/
def substEmbeddingEquivSigma (G : SimpleGraph V) (H₁ : SimpleGraph W₁) (H₂ : SimpleGraph W₂)
    (v₀ : W₁) :
    (H₁.substGraph H₂ v₀ ↪g G) ≃
      Σ ψ : H₁.induce {v : W₁ | v ≠ v₀} ↪g G, H₂ ↪g G.induce (substFiber G H₁ v₀ ψ) where
  toFun F := ⟨⟨⟨fun u ↦ F (.inl u), fun _ _ h ↦ Sum.inl_injective (F.injective h)⟩,
      fun {u w} ↦ F.map_rel_iff' (a := .inl u) (b := .inl w)⟩,
    ⟨⟨fun x ↦ ⟨F (.inr x), fun u h ↦ Sum.inr_ne_inl (F.injective h),
        fun u ↦ F.map_rel_iff' (a := .inl u) (b := .inr x)⟩,
      fun _ _ h ↦ Sum.inr_injective (F.injective (congrArg Subtype.val h))⟩,
      fun {x y} ↦ F.map_rel_iff' (a := .inr x) (b := .inr y)⟩⟩
  invFun p := ⟨⟨fun | .inl u => p.1 u | .inr x => (p.2 x).val,
    fun | .inl _, .inl _, h => congrArg Sum.inl (p.1.injective h)
        | .inl u, .inr y, h => ((p.2 y).property.1 u h.symm).elim
        | .inr x, .inl w, h => ((p.2 x).property.1 w h).elim
        | .inr _, .inr _, h => congrArg Sum.inr (p.2.injective (Subtype.ext h))⟩,
    fun {a b} ↦ match a, b with
      | .inl _, .inl _ => p.1.map_rel_iff' | .inl u, .inr y => (p.2 y).property.2 u
      | .inr x, .inl w => by
        rw [G.adj_comm, substGraph_adj_inr_inl, H₁.adj_comm]; exact (p.2 x).property.2 w
      | .inr _, .inr _ => p.2.map_rel_iff'⟩
  left_inv F := by ext (u | x) <;> rfl
  right_inv := fun ⟨_, _⟩ ↦ Sigma.ext (by ext u; rfl) (heq_of_eq (by ext x; rfl))

@[simp] lemma substEmbeddingEquivSigma_apply_fst (G : SimpleGraph V) (H₁ : SimpleGraph W₁)
    (H₂ : SimpleGraph W₂) (v₀ : W₁) (F : H₁.substGraph H₂ v₀ ↪g G) (u : {v : W₁ // v ≠ v₀}) :
    (substEmbeddingEquivSigma G H₁ H₂ v₀ F).1 u = F (.inl u) := rfl

@[simp] lemma substEmbeddingEquivSigma_apply_snd_val (G : SimpleGraph V) (H₁ : SimpleGraph W₁)
    (H₂ : SimpleGraph W₂) (v₀ : W₁) (F : H₁.substGraph H₂ v₀ ↪g G) (x : W₂) :
    ((substEmbeddingEquivSigma G H₁ H₂ v₀ F).2 x).val = F (.inr x) := rfl

@[simp] lemma substEmbeddingEquivSigma_symm_apply_inl (G : SimpleGraph V) (H₁ : SimpleGraph W₁)
    (H₂ : SimpleGraph W₂) (v₀ : W₁)
    (p : Σ ψ : H₁.induce {v : W₁ | v ≠ v₀} ↪g G, H₂ ↪g G.induce (substFiber G H₁ v₀ ψ))
    (u : {v : W₁ // v ≠ v₀}) :
    (substEmbeddingEquivSigma G H₁ H₂ v₀).symm p (.inl u) = p.1 u := rfl

@[simp] lemma substEmbeddingEquivSigma_symm_apply_inr (G : SimpleGraph V) (H₁ : SimpleGraph W₁)
    (H₂ : SimpleGraph W₂) (v₀ : W₁)
    (p : Σ ψ : H₁.induce {v : W₁ | v ≠ v₀} ↪g G, H₂ ↪g G.induce (substFiber G H₁ v₀ ψ))
    (x : W₂) :
    (substEmbeddingEquivSigma G H₁ H₂ v₀).symm p (.inr x) = (p.2 x).val := rfl

/-- Exact extension-fiber identity: $\mathrm{ind}_{H_1}(G) = \sum_\psi |X_\psi|$. -/
theorem indCopyCount_eq_sum_substFiber [Finite V]
    (G : SimpleGraph V) (H₁ : SimpleGraph W₁) (v₀ : W₁)
    [Fintype (H₁.induce {v : W₁ | v ≠ v₀} ↪g G)] :
    G.indCopyCount H₁ =
      ∑ ψ : H₁.induce {v : W₁ | v ≠ v₀} ↪g G, Nat.card (substFiber G H₁ v₀ ψ) := by
  have : ∀ ψ, Fintype (substFiber G H₁ v₀ ψ) := fun _ ↦ Fintype.ofFinite _
  rw [indCopyCount_def, Nat.card_congr (embeddingEquivSigmaSubstFiber G H₁ v₀),
    Nat.card_eq_fintype_card, Fintype.card_sigma]
  exact Finset.sum_congr rfl fun _ _ ↦ (Nat.card_eq_fintype_card).symm

/-- Exact substitution copy-counting identity:
$\mathrm{ind}_{H_1[v_0 \leftarrow H_2]}(G) = \sum_\psi \mathrm{ind}_{H_2}(G[X_\psi])$. -/
theorem indCopyCount_substGraph_eq_sum [Finite V] [Finite W₂]
    (G : SimpleGraph V) (H₁ : SimpleGraph W₁) (H₂ : SimpleGraph W₂) (v₀ : W₁)
    [Fintype (H₁.induce {v : W₁ | v ≠ v₀} ↪g G)] :
    G.indCopyCount (H₁.substGraph H₂ v₀) =
      ∑ ψ : H₁.induce {v : W₁ | v ≠ v₀} ↪g G,
        (G.induce (substFiber G H₁ v₀ ψ)).indCopyCount H₂ := by
  have : ∀ ψ, Finite (H₂ ↪g G.induce (substFiber G H₁ v₀ ψ)) := fun _ ↦
    Finite.of_injective (fun f ↦ (f : W₂ → _)) DFunLike.coe_injective
  have : ∀ ψ, Fintype (H₂ ↪g G.induce (substFiber G H₁ v₀ ψ)) := fun _ ↦ Fintype.ofFinite _
  rw [indCopyCount_def, Nat.card_congr (substEmbeddingEquivSigma G H₁ H₂ v₀),
    Nat.card_eq_fintype_card, Fintype.card_sigma]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [indCopyCount_def, Nat.card_eq_fintype_card]

private abbrev ViralAt {U : Type*} (H : SimpleGraph U) (d : ℝ) : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 1 ≤ n → ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
    (G.indCopyCount H : ℝ) ≤ (ε ^ d * (n : ℝ)) ^ (Nat.card U) →
    ∃ S : Finset (Fin n), (G.induce (S : Set (Fin n))).IsEpsRestricted ε ∧
      ε ^ d * (n : ℝ) ≤ (S.card : ℝ)

private lemma ViralAt.mono {U : Type*} {H : SimpleGraph U} {a d : ℝ}
    (hv : ViralAt H a) (had : a ≤ d) : ViralAt H d := fun n G hn ε hε0 hε1 hcnt ↦ by
  have hmul : ε ^ d * (n : ℝ) ≤ ε ^ a * (n : ℝ) := mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_ge hε0 (by linarith) had) (Nat.cast_nonneg n)
  obtain ⟨S, hres, hcard⟩ :=
    hv n G hn ε hε0 hε1 (hcnt.trans (pow_le_pow_left₀ (by positivity) hmul _))
  exact ⟨S, hres, hmul.trans hcard⟩

private lemma ViralAt.on_induce {H : SimpleGraph W} {d : ℝ} (hv : ViralAt H d)
    {n : ℕ} (G : SimpleGraph (Fin n)) (X : Finset (Fin n)) (hX : X.Nonempty)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (hcnt : ((G.induce (X : Set (Fin n))).indCopyCount H : ℝ) ≤
      (ε ^ d * (X.card : ℝ)) ^ (Nat.card W)) :
    ∃ S : Finset (Fin n), (G.induce (S : Set (Fin n))).IsEpsRestricted ε ∧
      ε ^ d * (X.card : ℝ) ≤ (S.card : ℝ) := by
  classical
  let e : Fin X.card ≃ ↥(X : Set (Fin n)) := (Fintype.equivFinOfCardEq (Fintype.card_coe X)).symm
  obtain ⟨S', hres', hcard'⟩ := hv X.card ((G.induce (X : Set (Fin n))).comap e)
    (Finset.card_pos.mpr hX) ε hε0 hε1
    (by rwa [indCopyCount_congr_left (Iso.comap e (G.induce (X : Set (Fin n)))) H])
  let emb : Fin X.card ↪ Fin n := ⟨fun i ↦ (e i).val, Subtype.val_injective.comp e.injective⟩
  let eS : ((G.induce (X : Set (Fin n))).comap e).induce (S' : Set (Fin X.card)) ≃g
      G.induce ((S'.map emb : Finset (Fin n)) : Set (Fin n)) :=
    ⟨⟨fun i ↦ ⟨emb i.val, Finset.mem_map_of_mem emb i.property⟩, fun v ↦
      have hvX : v.val ∈ X := by
        obtain ⟨i, _, hi⟩ := Finset.mem_map.mp v.property; exact hi ▸ (e i).property
      ⟨e.symm ⟨v.val, hvX⟩, by
        obtain ⟨i, hiS', hi⟩ := Finset.mem_map.mp v.property
        simpa [show (⟨v.val, hvX⟩ : ↥(X : Set (Fin n))) = e i from Subtype.ext hi.symm] using hiS'⟩,
      fun i ↦ Subtype.ext (e.symm_apply_apply i.val), fun v ↦ Subtype.ext (by simp [emb])⟩,
      fun {_ _} ↦ .rfl⟩
  exact ⟨S'.map emb, eS.isEpsRestricted_iff.mp hres', by simpa using hcard'⟩

private lemma substGraph_avg_bound_to_fiber
    {h1 h2 n : ℕ} {d d' ε X_card Ψ_card ind_F : ℝ}
    (hh1 : 2 ≤ h1) (hh2 : 1 ≤ h2) (hn : 1 ≤ n) (hd : 1 ≤ d)
    (hd' : d' = d + (h1 : ℝ) * d + (h1 : ℝ)) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (hind : 0 ≤ ind_F)
    (hX : ε ^ ((h1 : ℝ) * d + 1) * (n : ℝ) ≤ X_card)
    (hΨ : (1 / 2 : ℝ) * ε ^ ((h1 : ℝ) * d) * (n : ℝ) ^ (h1 - 1) < Ψ_card)
    (havg : Ψ_card * ind_F ≤ (ε ^ d' * (n : ℝ)) ^ (h1 - 1 + h2)) :
    ind_F ≤ (ε ^ d * X_card) ^ h2 := by
  let htot : ℕ := h1 - 1 + h2; have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  let den : ℝ := (1 / 2 : ℝ) * ε ^ ((h1 : ℝ) * d) * (n : ℝ) ^ (h1 - 1)
  have hden : 0 < den := by positivity
  have hexp : (h2 : ℝ) * (d + (h1 : ℝ) * d + 1) ≤ (htot : ℝ) * d' - (h1 : ℝ) * d - 1 := by
    have : (htot : ℝ) = (h1 : ℝ) - 1 + (h2 : ℝ) := by
      dsimp [htot]; rw [Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_one]
    have : (2 : ℝ) ≤ (h1 : ℝ) := by exact_mod_cast hh1
    have : (1 : ℝ) ≤ (h2 : ℝ) := by exact_mod_cast hh2
    rw [‹(htot : ℝ) = _›, hd']; nlinarith [mul_nonneg (show 0 ≤ (h1 : ℝ) - 2 by linarith)
      (show 0 ≤ (h1 : ℝ) * d by positivity)]
  have hpow : (ε ^ d' * (n : ℝ)) ^ htot ≤ den * (ε ^ d * X_card) ^ h2 :=
    calc (ε ^ d' * (n : ℝ)) ^ htot
        = (ε ^ ((h1 : ℝ) * d) * ε * ε ^ ((htot : ℝ) * d' - (h1 : ℝ) * d - 1)) *
            ((n : ℝ) ^ (h1 - 1) * (n : ℝ) ^ h2) := by
          rw [mul_pow, pow_add (n : ℝ), ← Real.rpow_natCast (ε ^ d') htot, ← Real.rpow_mul hε0.le,
            ← Real.rpow_add_one hε0.ne' ((h1 : ℝ) * d), ← Real.rpow_add hε0]; congr 2; ring
      _ ≤ (ε ^ ((h1 : ℝ) * d) * (1 / 2 : ℝ) * ε ^ ((h2 : ℝ) * (d + (h1 : ℝ) * d + 1))) *
            ((n : ℝ) ^ (h1 - 1) * (n : ℝ) ^ h2) := mul_le_mul_of_nonneg_right (mul_le_mul
          (mul_le_mul_of_nonneg_left hε1.le (by positivity))
          (Real.rpow_le_rpow_of_exponent_ge hε0 (by linarith) hexp)
          (by positivity) (by positivity)) (by positivity)
      _ = den * (ε ^ (d + (h1 : ℝ) * d + 1) * (n : ℝ)) ^ h2 := by
          rw [mul_pow, ← Real.rpow_natCast (ε ^ _) h2, ← Real.rpow_mul hε0.le, mul_comm (h2 : ℝ)]
          dsimp [den]; ring
      _ ≤ den * (ε ^ d * X_card) ^ h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
          (by rw [show ε ^ (d + (h1 : ℝ) * d + 1) = ε ^ d * ε ^ ((h1 : ℝ) * d + 1) by
                rw [← Real.rpow_add hε0]; congr 1; ring, mul_assoc]
              exact mul_le_mul_of_nonneg_left hX (by positivity)) h2) hden.le
  exact le_of_mul_le_mul_left ((mul_le_mul_of_nonneg_right hΨ.le hind).trans (havg.trans hpow)) hden

/-- **Viral substitution closure (Alon–Pach–Solymosi / Fox–Nguyen–Scott–Seymour).** If finite
graphs `H₁` and `H₂` are viral, then `H₁.substGraph H₂ v₀` is viral. -/
theorem IsViral.substGraph [Finite W₁] [Finite W₂] {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    (h₁ : IsViral H₁) (h₂ : IsViral H₂) (v₀ : W₁) : IsViral (H₁.substGraph H₂ v₀) := by
  classical
  have : Nonempty W₁ := ⟨v₀⟩
  have : Nonempty W₂ := not_isEmpty_iff.mp fun _ ↦ not_isViral_of_isEmpty H₂ h₂
  let h1 : ℕ := Nat.card W₁; let h2 : ℕ := Nat.card W₂
  have hh1_pos : 1 ≤ h1 := Nat.card_pos; have hh2_pos : 1 ≤ h2 := Nat.card_pos
  rcases eq_or_ne h1 1 with hh1_one | hh1_ne
  · have := Finite.card_le_one_iff_subsingleton.mp hh1_one.le
    exact (substGraphIsoRightOfSubsingleton H₁ H₂ v₀).isViral_iff.mpr h₂
  have hh1_two : 2 ≤ h1 := by omega
  obtain ⟨d₁, _, hv₁⟩ := h₁; obtain ⟨d₂, _, hv₂⟩ := h₂
  let d : ℝ := max (max d₁ d₂) 1; let d' : ℝ := d + (h1 : ℝ) * d + (h1 : ℝ)
  have hd_one : 1 ≤ d := le_max_right _ _
  have hv₁' : ViralAt H₁ d := ViralAt.mono hv₁ ((le_max_left d₁ d₂).trans (le_max_left _ 1))
  have hv₂' : ViralAt H₂ d := ViralAt.mono hv₂ ((le_max_right d₁ d₂).trans (le_max_left _ 1))
  refine ⟨d', by dsimp [d']; nlinarith, fun n G hn ε hε0 hε1 hcnt ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  by_cases hcase : (G.indCopyCount H₁ : ℝ) ≤ (ε ^ d * (n : ℝ)) ^ h1
  · obtain ⟨S, hres, hcard⟩ := hv₁' n G hn ε hε0 hε1 hcase
    exact ⟨S, hres, (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_ge hε0 (by linarith)
      (by dsimp [d']; nlinarith)) (Nat.cast_nonneg n)).trans hcard⟩
  · push Not at hcase
    let H₁' := H₁.induce {v : W₁ | v ≠ v₀}
    have : Finite (H₁' ↪g G) := Finite.of_injective
      (fun ψ : H₁' ↪g G ↦ (ψ : ↑{v : W₁ | v ≠ v₀} → Fin n)) DFunLike.coe_injective
    have : Fintype (H₁' ↪g G) := Fintype.ofFinite _
    let X : (H₁' ↪g G) → Finset (Fin n) := fun ψ ↦ (substFiber G H₁ v₀ ψ).toFinset
    let τ : ℝ := (1 / 2 : ℝ) * ε ^ ((h1 : ℝ) * d) * (n : ℝ)
    let ΨL := Finset.univ.filter (fun ψ : H₁' ↪g G ↦ τ ≤ ((X ψ).card : ℝ))
    let ΨS := Finset.univ.filter (fun ψ : H₁' ↪g G ↦ ¬ τ ≤ ((X ψ).card : ℝ))
    have hBase : (Fintype.card (H₁' ↪g G) : ℝ) ≤ (n : ℝ) ^ (h1 - 1) := by
      have : Fintype W₁ := Fintype.ofFinite W₁
      have h1' := Fintype.card_le_of_injective
        (fun ψ : H₁' ↪g G ↦ (ψ : ↑{v : W₁ | v ≠ v₀} → Fin n)) DFunLike.coe_injective
      rw [Fintype.card_fun, Fintype.card_fin, show Fintype.card ↑{v : W₁ | v ≠ v₀} = h1 - 1 by
        simp only [h1, Nat.card_eq_fintype_card]; change Fintype.card {v : W₁ // ¬ v = v₀} = _
        rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]] at h1'
      exact_mod_cast h1'
    have hpow_h1 : (ε ^ d * (n : ℝ)) ^ h1 = ε ^ ((h1 : ℝ) * d) * (n : ℝ) ^ (h1 - 1) * (n : ℝ) := by
      rw [mul_pow, ← Real.rpow_natCast (ε ^ d) h1, ← Real.rpow_mul hε0.le, mul_comm d,
        show (n : ℝ) ^ h1 = (n : ℝ) ^ (h1 - 1) * (n : ℝ) by
          rw [← pow_succ, Nat.sub_add_cancel hh1_pos]]; ring
    have hsum_tot : (G.indCopyCount H₁ : ℝ) =
        ∑ ψ ∈ ΨL, ((X ψ).card : ℝ) + ∑ ψ ∈ ΨS, ((X ψ).card : ℝ) := by
      have hfib : (G.indCopyCount H₁ : ℝ) = ∑ ψ : H₁' ↪g G, ((X ψ).card : ℝ) := by
        rw [indCopyCount_eq_sum_substFiber G H₁ v₀, Nat.cast_sum]
        exact Finset.sum_congr rfl fun ψ _ ↦ by simp [X, Nat.card_eq_fintype_card]
      rw [hfib, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun ψ ↦ τ ≤ ((X ψ).card : ℝ))]
    have hsum_small : ∑ ψ ∈ ΨS, ((X ψ).card : ℝ) ≤ (1 / 2 : ℝ) * (ε ^ d * (n : ℝ)) ^ h1 :=
      ((Finset.sum_le_sum fun ψ hψ ↦ (not_le.mp (Finset.mem_filter.mp hψ).2).le).trans_eq
        (by rw [Finset.sum_const, nsmul_eq_mul])).trans
        ((mul_le_mul_of_nonneg_right ((by exact_mod_cast Finset.card_le_univ ΨS :
          (ΨS.card : ℝ) ≤ _).trans hBase) (by dsimp [τ]; positivity)).trans_eq
          (by rw [hpow_h1]; dsimp [τ]; ring))
    have hsum_large_le : ∑ ψ ∈ ΨL, ((X ψ).card : ℝ) ≤ (ΨL.card : ℝ) * (n : ℝ) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun ψ _ ↦ by
        exact_mod_cast (Finset.card_le_univ (X ψ)).trans_eq (Fintype.card_fin n)
    have hΨL_gt : (1 / 2 : ℝ) * ε ^ ((h1 : ℝ) * d) * (n : ℝ) ^ (h1 - 1) < (ΨL.card : ℝ) :=
      lt_of_mul_lt_mul_right (by linarith [hpow_h1]) hn_pos.le
    obtain ⟨ψ₀, hψ₀, hψ₀_min⟩ := Finset.exists_min_image ΨL
      (fun ψ ↦ (G.induce (X ψ : Set (Fin n))).indCopyCount H₂) (Finset.card_pos.mp (by
        have : (0 : ℝ) < (ΨL.card : ℝ) := lt_trans (by positivity) hΨL_gt; exact_mod_cast this))
    have hX₀_ge : ε ^ ((h1 : ℝ) * d + 1) * (n : ℝ) ≤ ((X ψ₀).card : ℝ) :=
      (mul_le_mul_of_nonneg_right (by
          rw [Real.rpow_add_one hε0.ne', mul_comm _ ε]
          exact mul_le_mul_of_nonneg_right hε1.le (by positivity))
        (Nat.cast_nonneg n)).trans (Finset.mem_filter.mp hψ₀).2
    have havg : (ΨL.card : ℝ) * ((G.induce (X ψ₀ : Set (Fin n))).indCopyCount H₂ : ℝ) ≤
        (ε ^ d' * (n : ℝ)) ^ (h1 - 1 + h2) := by
      have hle_nat : ΨL.card * (G.induce (X ψ₀ : Set (Fin n))).indCopyCount H₂ ≤
          G.indCopyCount (H₁.substGraph H₂ v₀) := by
        rw [← smul_eq_mul, ← Finset.sum_const, indCopyCount_substGraph_eq_sum G H₁ H₂ v₀]
        exact (Finset.sum_le_sum hψ₀_min).trans
          ((Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _).trans_eq
            (Finset.sum_congr rfl fun ψ _ ↦ by dsimp only [X]; rw [Set.coe_toFinset]))
      rw [natCard_substGraph_vert v₀] at hcnt
      exact (by exact_mod_cast hle_nat : (ΨL.card : ℝ) * _ ≤ _).trans hcnt
    obtain ⟨S, hres, hcard⟩ := hv₂'.on_induce G (X ψ₀) (Finset.card_pos.mp (by
      have : (0 : ℝ) < ((X ψ₀).card : ℝ) := lt_of_lt_of_le (by positivity) hX₀_ge
      exact_mod_cast this)) hε0 hε1 (substGraph_avg_bound_to_fiber hh1_two hh2_pos hn hd_one rfl
        hε0 hε1 (Nat.cast_nonneg _) hX₀_ge hΨL_gt havg)
    have hεd' : ε ^ d' ≤ ε ^ d * ε ^ ((h1 : ℝ) * d + 1) := by
      rw [← Real.rpow_add hε0]; exact Real.rpow_le_rpow_of_exponent_ge hε0 (by linarith)
        (by dsimp [d']; linarith [show (1 : ℝ) ≤ (h1 : ℝ) by exact_mod_cast hh1_pos])
    exact ⟨S, hres, by nlinarith [show 0 ≤ ε ^ d by positivity]⟩

/-- Substituting viral finite graphs yields a graph with the Erdős–Hajnal property. -/
theorem hasErdosHajnalGraph_substGraph_of_isViral [Finite W₁] [Finite W₂]
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} (h₁ : IsViral H₁) (h₂ : IsViral H₂) (v₀ : W₁) :
    HasErdosHajnalGraph (H₁.substGraph H₂ v₀) :=
  isViral_imp_hasErdosHajnalGraph (h₁.substGraph h₂ v₀)

/-- **Alon–Pach–Solymosi substitution closure.** If finite graphs $H_1, H_2$ satisfy the
Erdős–Hajnal property, then so does $H_1[v_0 \leftarrow H_2]$. -/
theorem HasErdosHajnalGraph.substGraph [Finite W₁] [Finite W₂]
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    (h₁ : HasErdosHajnalGraph H₁) (h₂ : HasErdosHajnalGraph H₂) (v₀ : W₁) :
    HasErdosHajnalGraph (H₁.substGraph H₂ v₀) := by
  have : Nonempty W₁ := ⟨v₀⟩
  rcases isEmpty_or_nonempty W₂ with _ | _
  · refine h₁.of_isIndContained ⟨⟨⟨fun | .inl u => u.val | .inr x => isEmptyElim x, ?_⟩, ?_⟩⟩
    · rintro (u | x) (v | y) h <;>
        first | exact congrArg Sum.inl (Subtype.ext h) | exact isEmptyElim x | exact isEmptyElim y
    · rintro (u | x) (v | y) <;> first | exact .rfl | exact isEmptyElim x | exact isEmptyElim y
  · exact hasErdosHajnalGraph_substGraph_of_isViral h₁.isViral h₂.isViral v₀

/-- Every 1-vertex graph $K_1$ is viral (vacuously with exponent $d = 1$). -/
theorem isViral_of_unique [Unique W] (H : SimpleGraph W) : IsViral H := by
  refine ⟨1, by norm_num, fun n G hn ε hε0 hε1 hcnt ↦ ?_⟩
  let e : (H ↪g G) ≃ Fin n :=
    ⟨fun f ↦ f default, fun v ↦ ⟨⟨fun _ ↦ v, fun _ _ _ ↦ Subsingleton.elim _ _⟩,
      fun {a b} ↦ by rw [Subsingleton.elim a b]; simp⟩,
      fun f ↦ by ext x; rw [Subsingleton.elim x default]; rfl, fun _ ↦ rfl⟩
  rw [indCopyCount_def, Nat.card_congr e, Nat.card_fin, Nat.card_unique, pow_one,
    Real.rpow_one] at hcnt
  nlinarith [show (0 : ℝ) < (n : ℝ) by positivity]

/-- Disjoint sum preserves virality of finite graphs. -/
theorem IsViral.sum [Finite W₁] [Finite W₂] {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    (h₁ : IsViral H₁) (h₂ : IsViral H₂) : IsViral (H₁ ⊕g H₂) := by
  let eB : ULift.{0} Bool ≃ Fin 2 := ⟨fun b ↦ if b.down then 1 else 0, fun i ↦ .up (i = 1),
    fun ⟨b⟩ ↦ by cases b <;> rfl, fun i ↦ by fin_cases i <;> rfl⟩
  exact (substGraphBotBoolIsoSum H₁ H₂).isViral_iff.mp
    ((((Iso.comap eB (⊥ : SimpleGraph (Fin 2))).isViral_iff.mpr isViral_bot_fin_two).substGraph
      h₁ (.up false)).substGraph h₂ (.inl ⟨.up true, by decide⟩))

/-- Complete join preserves virality of finite graphs. -/
theorem IsViral.join [Finite W₁] [Finite W₂] {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    (h₁ : IsViral H₁) (h₂ : IsViral H₂) : IsViral (H₁.join H₂) := by
  rw [← isViral_compl_iff, compl_join_eq_sum_compl]
  exact ((isViral_compl_iff H₁).mpr h₁).sum ((isViral_compl_iff H₂).mpr h₂)

/-- Attaching an isolated vertex ($\deg_H(v_0) = 0$) preserves virality. -/
theorem isViral_of_isolated_vertex [Finite W] {H : SimpleGraph W} {v₀ : W}
    (hiso : ∀ u : W, ¬ H.Adj v₀ u) (hsub : IsViral (H.induce {v : W | v ≠ v₀})) : IsViral H := by
  classical
  let e : H ≃g (⊥ : SimpleGraph Unit) ⊕g H.induce {v : W | v ≠ v₀} :=
    ⟨⟨fun v ↦ if hv : v = v₀ then .inl () else .inr ⟨v, hv⟩, fun | .inl _ => v₀ | .inr u => u.val,
      fun v ↦ by by_cases hv : v = v₀ <;> simp [hv],
      fun | .inl () => by simp
          | .inr u => by have h : u.val ≠ v₀ := u.property; simp [h]⟩, fun {a b} ↦ by
      by_cases ha : a = v₀ <;> by_cases hb : b = v₀
      · subst ha hb; simp
      · subst ha; simp [hb, hiso b]
      · subst hb; rw [H.adj_comm]; simp [ha, hiso a]
      · simp [ha, hb]⟩
  exact e.isViral_iff.mpr ((isViral_of_unique (⊥ : SimpleGraph Unit)).sum hsub)

/-- Attaching a universal vertex ($\deg_{\overline{H}}(v_0) = 0$) preserves virality. -/
theorem isViral_of_universal_vertex [Finite W] {H : SimpleGraph W} {v₀ : W}
    (huniv : ∀ u : W, u ≠ v₀ → H.Adj v₀ u)
    (hsub : IsViral (H.induce {v : W | v ≠ v₀})) : IsViral H :=
  (isViral_compl_iff H).mp <| isViral_of_isolated_vertex (v₀ := v₀)
    (fun u hadj ↦ hadj.2 (huniv u hadj.1.symm)) (by rwa [induce_compl, isViral_compl_iff])

private lemma isCograph_nonempty_rec {P : ∀ {V : Type u}, SimpleGraph V → Prop}
    (huniq : ∀ {V : Type u} [Unique V] (G : SimpleGraph V), P G)
    (hsum : ∀ {V W : Type u} [Finite V] [Nonempty V] [Finite W] [Nonempty W]
      {G : SimpleGraph V} {H : SimpleGraph W}, P G → P H → P (G ⊕g H))
    (hjoin : ∀ {V W : Type u} [Finite V] [Nonempty V] [Finite W] [Nonempty W]
      {G : SimpleGraph V} {H : SimpleGraph W}, P G → P H → P (G.join H))
    (hiso : ∀ {V W : Type u} {G : SimpleGraph V} {H : SimpleGraph W}, (G ≃g H) → P G → P H)
    {V : Type u} [Finite V] [Nonempty V] {G : SimpleGraph V} (hG : G.IsCograph) : P G := by
  have hbin : ∀ {V W : Type u} {G : SimpleGraph V} {H : SimpleGraph W} (F : SimpleGraph (V ⊕ W)),
      (∀ {u w}, F.Adj (.inl u) (.inl w) ↔ G.Adj u w) →
      (∀ {x y}, F.Adj (.inr x) (.inr y) ↔ H.Adj x y) →
      (∀ [Finite V] [Nonempty V] [Finite W] [Nonempty W], P G → P H → P F) →
      (Finite V → Nonempty V → P G) → (Finite W → Nonempty W → P H) →
      Finite (V ⊕ W) → Nonempty (V ⊕ W) → P F := fun {V W _ _} F hL hR hb ihG ihH _ hne ↦ by
    have := Finite.of_injective (Sum.inl : V → V ⊕ W) Sum.inl_injective
    have := Finite.of_injective (Sum.inr : W → V ⊕ W) Sum.inr_injective
    by_cases hV : Nonempty V <;> by_cases hW : Nonempty W
    · exact hb (ihG ‹_› hV) (ihH ‹_› hW)
    · have := not_nonempty_iff.mp hW; exact hiso ⟨(Equiv.sumEmpty V W).symm, hL⟩ (ihG ‹_› hV)
    · have := not_nonempty_iff.mp hV; exact hiso ⟨(Equiv.emptySum V W).symm, hR⟩ (ihH ‹_› hW)
    · exact False.elim (hne.elim fun x ↦ x.elim (fun v ↦ hV ⟨v⟩) (fun w ↦ hW ⟨w⟩))
  suffices ∀ {V : Type u} {G : SimpleGraph V}, G.IsCotree → Finite V → Nonempty V → P G from
    this hG.isCotree inferInstance inferInstance
  intro V G hcot; induction hcot with
  | @of_subsingleton V _ G =>
    intro _ hne; have : Unique V := ⟨⟨hne.some⟩, fun _ ↦ Subsingleton.elim _ _⟩; exact huniq G
  | sum _ _ a b => exact hbin _ (fun {_ _} ↦ .rfl) (fun {_ _} ↦ .rfl) hsum a b
  | join _ _ a b => exact hbin _ (fun {_ _} ↦ .rfl) (fun {_ _} ↦ .rfl) hjoin a b
  | of_iso e _ ih =>
    exact fun _ hne ↦ hiso e (ih (Finite.of_equiv _ e.symm.toEquiv) (hne.map e.symm))

/-- Every nonempty finite cograph is viral. -/
theorem IsCograph.isViral [Finite W] [Nonempty W] {H : SimpleGraph W} (hH : H.IsCograph) :
    IsViral H :=
  isCograph_nonempty_rec isViral_of_unique (fun h₁ h₂ ↦ h₁.sum h₂)
    (fun h₁ h₂ ↦ h₁.join h₂) (fun e h ↦ e.isViral_iff.mp h) hH

end SubstitutionVirality

/-! ### 3. Attachment Closure Operators $\mathcal{J}(\mathcal{B})$ and $\mathcal{H}(\mathcal{B})$ -/

/-- The **substitution-and-leaf closure** $\mathcal{J}(\mathcal{B})$: smallest class of nonempty
finite graphs containing nonempty finite `B`-graphs closed under iso, substitution, and leaves. -/
inductive InJClosure (B : ∀ {W : Type u}, SimpleGraph W → Prop) :
    ∀ {W : Type u}, SimpleGraph W → Prop
  | base {W : Type u} [Finite W] [Nonempty W] {H : SimpleGraph W} : B H → InJClosure B H
  | iso {W₁ W₂ : Type u} {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} (e : H₁ ≃g H₂) :
      InJClosure B H₁ → InJClosure B H₂
  | subst {W₁ W₂ : Type u} {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} (v₀ : W₁) :
      InJClosure B H₁ → InJClosure B H₂ → InJClosure B (H₁.substGraph H₂ v₀)
  | add_leaf {W : Type u} {H : SimpleGraph W} (v₀ : W) :
      (H.neighborSet v₀).ncard ≤ 1 → InJClosure B (H.induce {v : W | v ≠ v₀}) → InJClosure B H

/-- The **symmetric closure** $\mathcal{H}(\mathcal{B}) := \mathcal{J}(\mathcal{B}) \cap
\overline{\mathcal{J}(\mathcal{B})}$. -/
def InHClosure (B : ∀ {W : Type u}, SimpleGraph W → Prop) {W : Type u}
    (H : SimpleGraph W) : Prop := InJClosure B H ∧ InJClosure B Hᶜ

section ClosureBasic
variable {B B₁ B₂ : ∀ {W : Type u}, SimpleGraph W → Prop}
variable {W W₁ W₂ : Type u} {H : SimpleGraph W} {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}

lemma InJClosure.finite (h : InJClosure B H) : Finite W := by
  induction h with
  | base _ => infer_instance | iso e _ ih => exact Finite.of_equiv _ e.toEquiv
  | subst _ _ _ _ _ => infer_instance
  | @add_leaf W _ v₀ _ _ ih =>
    classical
    exact Finite.of_injective
      (fun v : W ↦ if hv : v = v₀ then none else some (⟨v, hv⟩ : {x : W // x ≠ v₀}))
      fun a b hab ↦ by by_cases ha : a = v₀ <;> by_cases hb : b = v₀ <;> simp_all

lemma InJClosure.nonempty (h : InJClosure B H) : Nonempty W := by
  induction h with
  | base _ => infer_instance | iso e _ ih => exact ih.map e
  | subst _ _ _ _ ih₂ => exact ih₂.map Sum.inr | add_leaf v₀ _ _ _ => exact ⟨v₀⟩

lemma Iso.inJClosure_iff (e : H₁ ≃g H₂) : InJClosure B H₁ ↔ InJClosure B H₂ := ⟨.iso e, .iso e.symm⟩

lemma InJClosure.mono
    (hsub : ∀ {W : Type u} [Finite W] [Nonempty W] {H : SimpleGraph W}, B₁ H → B₂ H)
    (h : InJClosure B₁ H) : InJClosure B₂ H := by
  induction h with
  | base hB => exact .base (hsub hB) | iso e _ ih => exact .iso e ih
  | subst v₀ _ _ a b => exact .subst v₀ a b | add_leaf v₀ hd _ a => exact .add_leaf v₀ hd a

/-- Idempotence: $\mathcal{J}(\mathcal{J}(\mathcal{B})) = \mathcal{J}(\mathcal{B})$. -/
@[simp] theorem inJClosure_idem : InJClosure (InJClosure B) H ↔ InJClosure B H := by
  refine ⟨fun h ↦ ?_, fun h ↦ by have := h.finite; have := h.nonempty; exact .base h⟩
  induction h with
  | base hJ => exact hJ | iso e _ ih => exact .iso e ih
  | subst v₀ _ _ a b => exact .subst v₀ a b | add_leaf v₀ hd _ a => exact .add_leaf v₀ hd a

lemma inHClosure_def (B : ∀ {W : Type u}, SimpleGraph W → Prop) {W : Type u} (H : SimpleGraph W) :
    InHClosure B H = (InJClosure B H ∧ InJClosure B Hᶜ) := rfl

@[grind =] lemma inHClosure_iff : InHClosure B H ↔ InJClosure B H ∧ InJClosure B Hᶜ := .rfl

@[simp, grind =] lemma inHClosure_compl_iff : InHClosure B Hᶜ ↔ InHClosure B H := by
  simp [inHClosure_iff, and_comm]

lemma InHClosure.finite (h : InHClosure B H) : Finite W := h.1.finite

lemma InHClosure.nonempty (h : InHClosure B H) : Nonempty W := h.1.nonempty

lemma Iso.inHClosure_iff (e : H₁ ≃g H₂) : InHClosure B H₁ ↔ InHClosure B H₂ :=
  ⟨fun h ↦ ⟨e.inJClosure_iff.mp h.1, e.compl.inJClosure_iff.mp h.2⟩,
   fun h ↦ ⟨e.inJClosure_iff.mpr h.1, e.compl.inJClosure_iff.mpr h.2⟩⟩

lemma InHClosure.mono
    (hsub : ∀ {W : Type u} [Finite W] [Nonempty W] {H : SimpleGraph W}, B₁ H → B₂ H)
    (h : InHClosure B₁ H) : InHClosure B₂ H := ⟨h.1.mono hsub, h.2.mono hsub⟩

private def isoInduceNe {W₁ W₂ : Type*} {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    (e : H₁ ≃g H₂) (v₀ : W₁) : H₁.induce {v : W₁ | v ≠ v₀} ≃g H₂.induce {w : W₂ | w ≠ e v₀} :=
  ⟨⟨fun u ↦ ⟨e u.val, fun h ↦ u.property (e.injective h)⟩,
    fun w ↦ ⟨e.symm w.val, fun h ↦ w.property (by simpa [h] using (e.apply_symm_apply w.val).symm)⟩,
    fun _ ↦ Subtype.ext (e.symm_apply_apply _), fun _ ↦ Subtype.ext (e.apply_symm_apply _)⟩,
    fun {_ _} ↦ e.map_adj_iff⟩

/-- **Structural classification of $\mathcal{J}(\mathcal{B})$.** -/
theorem inJClosure_decomp
    (hB_iso : ∀ {W₁ W₂ : Type u} {G₁ : SimpleGraph W₁} {G₂ : SimpleGraph W₂},
      (G₁ ≃g G₂) → B G₁ → B G₂) (hH : InJClosure B H) :
    B H ∨
    (∃ (Wa Wb : Type u) (Ha : SimpleGraph Wa) (Hb : SimpleGraph Wb) (v₀ : Wa), 2 ≤ Nat.card Wa ∧
      2 ≤ Nat.card Wb ∧ InJClosure B Ha ∧ InJClosure B Hb ∧ Nonempty (H ≃g Ha.substGraph Hb v₀)) ∨
    (∃ v₀ : W, (H.neighborSet v₀).ncard ≤ 1 ∧ InJClosure B (H.induce {v : W | v ≠ v₀})) := by
  let P : ∀ {V : Type u}, SimpleGraph V → Prop := fun {V} G ↦ B G ∨
    (∃ (Wa Wb : Type u) (Ha : SimpleGraph Wa) (Hb : SimpleGraph Wb) (v₀ : Wa), 2 ≤ Nat.card Wa ∧
      2 ≤ Nat.card Wb ∧ InJClosure B Ha ∧ InJClosure B Hb ∧ Nonempty (G ≃g Ha.substGraph Hb v₀)) ∨
    (∃ v₀ : V, (G.neighborSet v₀).ncard ≤ 1 ∧ InJClosure B (G.induce {v : V | v ≠ v₀}))
  change P H
  have h_iso : ∀ {W₁ W₂ : Type u} {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂},
      (H₁ ≃g H₂) → P H₁ → P H₂ := fun e h ↦ by
    rcases h with hB | ⟨Wa, Wb, Ha, Hb, v₀, hWa, hWb, hJa, hJb, ⟨e₀⟩⟩ | ⟨v₀, hdeg, hJsub⟩
    · exact Or.inl (hB_iso e hB)
    · exact Or.inr (Or.inl ⟨Wa, Wb, Ha, Hb, v₀, hWa, hWb, hJa, hJb, ⟨e.symm.trans e₀⟩⟩)
    · refine Or.inr (Or.inr ⟨e v₀, ?_, .iso (isoInduceNe e v₀) hJsub⟩)
      rwa [← e.image_neighborSet, Set.ncard_image_of_injective _ e.injective]
  induction hH with
  | base hB => exact Or.inl hB | iso e _ ih => exact h_iso e ih
  | @subst W₁ W₂ H₁ H₂ v₀ hJ₁ hJ₂ ih₁ ih₂ =>
    have := hJ₁.finite; have := hJ₁.nonempty; have := hJ₂.finite; have := hJ₂.nonempty
    have : 1 ≤ Nat.card W₁ := Nat.card_pos; have : 1 ≤ Nat.card W₂ := Nat.card_pos
    by_cases h1 : Nat.card W₁ = 1
    · have := Finite.card_le_one_iff_subsingleton.mp h1.le
      exact h_iso (substGraphIsoRightOfSubsingleton H₁ H₂ v₀).symm ih₂
    · by_cases h2 : Nat.card W₂ = 1
      · have := Finite.card_le_one_iff_subsingleton.mp h2.le
        exact h_iso (substGraphIsoLeftOfSubsingleton H₁ H₂ v₀ (Classical.arbitrary W₂)).symm ih₁
      · exact Or.inr (Or.inl ⟨W₁, W₂, H₁, H₂, v₀, by omega, by omega, hJ₁, hJ₂, ⟨Iso.refl⟩⟩)
  | add_leaf v₀ hdeg hJsub _ => exact Or.inr (Or.inr ⟨v₀, hdeg, hJsub⟩)

private lemma inJClosure_of_unique {U V : Type u} [Unique U] [Unique V]
    {K : SimpleGraph U} (hK : B K) (G : SimpleGraph V) : InJClosure B G :=
  .iso ⟨⟨fun _ ↦ default, fun _ ↦ default, fun _ ↦ Subsingleton.elim _ _,
    fun _ ↦ Subsingleton.elim _ _⟩, fun {a b} ↦ by rw [Subsingleton.elim a b]; simp⟩ (.base hK)

/-- If $K_1 \in \mathcal{B}$, every nonempty finite cograph lies in $\mathcal{J}(\mathcal{B})$. -/
theorem IsCograph.inJClosure {U : Type u} [Unique U] [Finite W] [Nonempty W]
    {K : SimpleGraph U} (hK : B K) (hH : H.IsCograph) : InJClosure B H := by
  have : Unique {v : ULift.{u} Bool // v ≠ .up false} :=
    ⟨⟨⟨.up true, by decide⟩⟩, fun | ⟨⟨false⟩, h⟩ => (h rfl).elim | ⟨⟨true⟩, _⟩ => rfl⟩
  have hK2_bot : InJClosure B (⊥ : SimpleGraph (ULift.{u} Bool)) :=
    .add_leaf (.up false) (by simp) (inJClosure_of_unique hK _)
  have hK2_top : InJClosure B (⊤ : SimpleGraph (ULift.{u} Bool)) :=
    .add_leaf (.up false) (by rw [show (⊤ : SimpleGraph (ULift.{u} Bool)).neighborSet (.up false) =
      {.up true} by ext ⟨b⟩; cases b <;> simp, Set.ncard_singleton]) (inJClosure_of_unique hK _)
  exact isCograph_nonempty_rec (inJClosure_of_unique hK)
    (fun h₁ h₂ ↦ .iso (substGraphBotBoolIsoSum _ _)
      ((hK2_bot.subst (.up false) h₁).subst (.inl ⟨.up true, by decide⟩) h₂))
    (fun h₁ h₂ ↦ .iso (substGraphTopBoolIsoJoin _ _)
      ((hK2_top.subst (.up false) h₁).subst (.inl ⟨.up true, by decide⟩) h₂))
    (fun e ↦ .iso e) hH

/-- If $K_1 \in \mathcal{B}$, every nonempty finite cograph lies in $\mathcal{H}(\mathcal{B})$. -/
theorem IsCograph.inHClosure {U : Type u} [Unique U] [Finite W] [Nonempty W]
    {K : SimpleGraph U} (hK : B K) (hH : H.IsCograph) : InHClosure B H :=
  ⟨hH.inJClosure hK, hH.compl.inJClosure hK⟩

end ClosureBasic

/-! ### 4. The Escape Criterion from $\mathcal{H}(\mathcal{B})$ -/

/-- Complement degree identity: $|N_H(v)| + |N_{\overline{H}}(v)| + 1 = |V(H)|$. -/
lemma ncard_neighborSet_add_compl {W : Type*} [Finite W] (H : SimpleGraph W) (v : W) :
    (H.neighborSet v).ncard + (Hᶜ.neighborSet v).ncard + 1 = Nat.card W := by
  have hdisj : Disjoint (H.neighborSet v) (Hᶜ.neighborSet v) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1
  have hcard := congrArg Set.ncard (show insert v (H.neighborSet v ∪ Hᶜ.neighborSet v) = Set.univ by
    ext u; by_cases h : u = v <;> by_cases ha : H.Adj v u <;> simp [h, ha, Ne.symm])
  rwa [Set.ncard_insert_of_notMem (by simp) (Set.toFinite _),
    Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), Set.ncard_univ] at hcard

section EscapeTheorems
variable {B : ∀ {W : Type u}, SimpleGraph W → Prop}
  (hB_iso : ∀ {W₁ W₂ : Type u} {G₁ : SimpleGraph W₁} {G₂ : SimpleGraph W₂},
    (G₁ ≃g G₂) → B G₁ → B G₂)
  {W : Type u} {H : SimpleGraph W}
include hB_iso

/-- **Escape criterion from $\mathcal{J}(\mathcal{B})$ (minimum degree form).** -/
theorem not_inJClosure_of_isPrimeGraph (hprime : H.IsPrimeGraph) (hnotB : ¬ B H)
    (hdeg : ∀ v : W, 2 ≤ (H.neighborSet v).ncard) : ¬ InJClosure B H := fun hJ ↦ by
  rcases inJClosure_decomp hB_iso hJ with
    hB | ⟨Wa, Wb, Ha, Hb, v₀, hWa, hWb, hJa, hJb, ⟨e⟩⟩ | ⟨v₀, hdeg₀, _⟩
  · exact hnotB hB
  · have := hJa.finite; have := hJb.finite
    have := Finite.one_lt_card_iff_nontrivial.mp (by omega : 1 < Nat.card Wa)
    have := Finite.one_lt_card_iff_nontrivial.mp (by omega : 1 < Nat.card Wb)
    exact not_isPrimeGraph_substGraph Ha Hb v₀ (e.isPrimeGraph_iff.mp hprime)
  · have := hdeg v₀; omega

/-- **Escape criterion from $\mathcal{H}(\mathcal{B})$ (minimum degree form).** -/
theorem not_inHClosure_of_isPrimeGraph_minDegree (hprime : H.IsPrimeGraph) (hnotB : ¬ B H)
    (hdeg : ∀ v : W, 2 ≤ (H.neighborSet v).ncard) : ¬ InHClosure B H :=
  fun h ↦ not_inJClosure_of_isPrimeGraph hB_iso hprime hnotB hdeg h.1

/-- **Escape criterion from $\overline{\mathcal{J}(\mathcal{B})}$ (maximum degree form).** -/
theorem not_inJClosure_compl_of_isPrimeGraph (hprime : H.IsPrimeGraph) (hnotB : ¬ B Hᶜ)
    (hdeg : ∀ v : W, (H.neighborSet v).ncard + 3 ≤ Nat.card W) : ¬ InJClosure B Hᶜ := fun hJc ↦
  have := hJc.finite
  not_inJClosure_of_isPrimeGraph hB_iso (isPrimeGraph_compl.mpr hprime) hnotB
    (fun v ↦ by have := ncard_neighborSet_add_compl H v; have := hdeg v; omega) hJc

/-- **Escape criterion from $\mathcal{H}(\mathcal{B})$ (maximum degree form).** -/
theorem not_inHClosure_of_isPrimeGraph_maxDegree (hprime : H.IsPrimeGraph) (hnotB : ¬ B Hᶜ)
    (hdeg : ∀ v : W, (H.neighborSet v).ncard + 3 ≤ Nat.card W) : ¬ InHClosure B H :=
  fun h ↦ not_inJClosure_compl_of_isPrimeGraph hB_iso hprime hnotB hdeg h.2

/-- **Order-bounded escape criterion.** -/
theorem not_inHClosure_of_order_le {k : ℕ}
    (hB_le : ∀ {W : Type u} [Finite W] [Nonempty W] {G : SimpleGraph W}, B G → Nat.card W ≤ k)
    [Finite W] [Nonempty W] (hprime : H.IsPrimeGraph) (hcard : k + 1 ≤ Nat.card W)
    (hdeg : (∀ v : W, 2 ≤ (H.neighborSet v).ncard) ∨
      (∀ v : W, (H.neighborSet v).ncard + 3 ≤ Nat.card W)) : ¬ InHClosure B H :=
  hdeg.elim
    (not_inHClosure_of_isPrimeGraph_minDegree hB_iso hprime (fun hB ↦ by have := hB_le hB; omega))
    (not_inHClosure_of_isPrimeGraph_maxDegree hB_iso hprime (fun hB ↦ by have := hB_le hB; omega))

end EscapeTheorems

/-! ### 5. Primality of Trees and Concrete Escaping Families -/

section TreePrimalityAndFamilies
variable {V : Type*}

private lemma ncard_neighborSet_ne_one_of_ne {G : SimpleGraph V} {v a b : V}
    (hab : a ≠ b) (ha : G.Adj v a) (hb : G.Adj v b) : (G.neighborSet v).ncard ≠ 1 := fun h1 ↦ by
  obtain ⟨w, hw⟩ := Set.ncard_eq_one.mp h1
  exact hab ((Set.mem_singleton_iff.mp (hw ▸ ha : a ∈ {w})).trans
    (Set.mem_singleton_iff.mp (hw ▸ hb : b ∈ {w})).symm)

/-- **Tree primality.** A tree is prime iff no vertex is adjacent to two distinct leaves. -/
theorem IsTree.isPrimeGraph_iff_no_twin_leaves {T : SimpleGraph V} (hT : T.IsTree) :
    T.IsPrimeGraph ↔
      ¬ ∃ (u x y : V), x ≠ y ∧ T.Adj u x ∧ T.Adj u y ∧
        (T.neighborSet x).ncard = 1 ∧ (T.neighborSet y).ncard = 1 := by
  constructor
  · rintro hprime ⟨u, x, y, hxy, hux, huy, hx1, hy1⟩
    have hN : ∀ {a}, T.Adj u a → (T.neighborSet a).ncard = 1 → ∀ z, T.Adj z a ↔ z = u := by
      intro a hua ha1 z; obtain ⟨w, hw⟩ := Set.ncard_eq_one.mp ha1
      obtain rfl : u = w := Set.mem_singleton_iff.mp (hw ▸ (hua.symm : u ∈ T.neighborSet a))
      rw [T.adj_comm, ← mem_neighborSet, hw, Set.mem_singleton_iff]
    have hNx := hN hux hx1; have hNy := hN huy hy1
    rcases hprime (M := {x, y}) (fun z _ a b ha hb ↦ by
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [hNx, hNy]) with huniv | hsub
    · rcases (huniv ▸ Set.mem_univ u : u ∈ ({x, y} : Set V)) with rfl | rfl <;>
        exact T.loopless.irrefl _ ‹_›
    · exact hxy (hsub (by simp) (by simp))
  · intro hnotwin; by_contra hnp
    obtain ⟨M, hM, hM_univ, x, hxM, y, hyM, hxy⟩ := not_isPrimeGraph_iff.mp hnp
    obtain ⟨z, hzM⟩ : ∃ z : V, z ∉ M := not_forall.mp (hM_univ ∘ Set.eq_univ_of_forall)
    obtain ⟨p⟩ := hT.connected x z
    obtain ⟨d, _, hdfst, hdsnd⟩ := p.exists_boundary_dart M hxM hzM
    set u : V := d.snd
    have hu_all : ∀ w ∈ M, T.Adj u w := fun w hw ↦ (hM hdsnd hdfst hw).mp d.adj.symm
    let mkPath2 : ∀ {a b c : V}, T.Adj a b → T.Adj b c → a ≠ c → T.Path a c :=
      fun hab hbc hac ↦ ⟨.cons hab (.cons hbc .nil), by simp [Walk.isPath_def, hab.ne, hac, hbc.ne]⟩
    have hM_indep : ∀ w₁ ∈ M, ∀ w₂ ∈ M, ¬ T.Adj w₁ w₂ := fun w₁ hw₁ w₂ hw₂ hadj ↦ by
      have heq := congrArg (fun q : T.Path u w₂ ↦ q.val.length)
        ((hT.isAcyclic.subsingleton_path u w₂).elim (Path.singleton (hu_all w₂ hw₂))
          (mkPath2 (hu_all w₁ hw₁) hadj (fun h ↦ hdsnd (h ▸ hw₂))))
      simp [mkPath2] at heq
    have hno_other : ∀ v : V, v ∉ M → v ≠ u → ∀ w ∈ M, ¬ T.Adj v w := fun v hvM hvu w hw hadj ↦
      hxy (congrArg (fun q : T.Path u v ↦ q.val.snd)
        ((hT.isAcyclic.subsingleton_path u v).elim
          (mkPath2 (hu_all x hxM) ((hM hvM hw hxM).mp hadj).symm hvu.symm)
          (mkPath2 (hu_all y hyM) ((hM hvM hw hyM).mp hadj).symm hvu.symm)))
    have hleaf : ∀ w ∈ M, (T.neighborSet w).ncard = 1 := fun w hw ↦ by
      rw [show T.neighborSet w = {u} from Set.ext fun v ↦ ⟨fun hadj ↦ by
        by_contra hvu; exact (em (v ∈ M)).elim (hM_indep w hw v · hadj)
          (hno_other v · hvu w hw hadj.symm), fun h ↦ h ▸ (hu_all w hw).symm⟩, Set.ncard_singleton]
    exact hnotwin ⟨u, x, y, hxy, hu_all x hxM, hu_all y hyM, hleaf x hxM, hleaf y hyM⟩

/-- Sharpness witness for `IsTree.isPrimeGraph_iff_no_twin_leaves`: `pathGraph 3` is not prime. -/
theorem not_isPrimeGraph_pathGraph_three : ¬ (pathGraph 3).IsPrimeGraph :=
  not_isPrimeGraph_iff.mpr ⟨{0, 2}, fun z hz a b ha hb ↦ by
    fin_cases z <;> fin_cases a <;> fin_cases b <;> simp_all [pathGraph_adj],
    fun h ↦ by have : (1 : Fin 3) ∈ ({0, 2} : Set (Fin 3)) := h ▸ Set.mem_univ 1; simp at this,
    ⟨0, by simp, 2, by simp, by decide⟩⟩

/-- Every vertex in `pathGraph k` has degree at most $2$. -/
lemma ncard_neighborSet_pathGraph_le_two (k : ℕ) (v : Fin k) :
    ((pathGraph k).neighborSet v).ncard ≤ 2 := by
  have hsub : (pathGraph k).neighborSet v ⊆
      ({⟨v.val - 1, by omega⟩, ⟨min (v.val + 1) (k - 1), by omega⟩} : Set (Fin k)) := fun u hu ↦ by
    rw [mem_neighborSet, pathGraph_adj] at hu
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Fin.ext_iff]; omega
  exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans ((Set.ncard_insert_le _ _).trans (by simp))

/-- Exact primality characterization of finite paths: `pathGraph k` is prime iff `k ≠ 3`. -/
theorem isPrimeGraph_pathGraph_iff {k : ℕ} : (pathGraph k).IsPrimeGraph ↔ k ≠ 3 := by
  refine ⟨fun hp h ↦ not_isPrimeGraph_pathGraph_three (h ▸ hp), fun hne ↦ ?_⟩
  by_cases hk2 : k ≤ 2
  · exact isPrimeGraph_of_ncard_le_two (by simpa [Set.ncard_univ, Nat.card_fin] using hk2)
  · rw [(isTree_pathGraph.mpr (by omega)).isPrimeGraph_iff_no_twin_leaves]
    rintro ⟨u, x, y, hxy, hux, huy, hx1, hy1⟩
    have hend : ∀ v : Fin k, ((pathGraph k).neighborSet v).ncard = 1 → v.val = 0 ∨ v.val + 1 = k :=
      fun v hv ↦ by
        by_contra h; push Not at h
        exact ncard_neighborSet_ne_one_of_ne (G := pathGraph k) (a := ⟨v.val - 1, by omega⟩)
          (b := ⟨v.val + 1, by omega⟩) (by simp only [ne_eq, Fin.ext_iff]; omega)
          (by rw [pathGraph_adj]; dsimp only; omega) (by rw [pathGraph_adj]; dsimp only; omega) hv
    have := hend x hx1; have := hend y hy1
    rw [pathGraph_adj] at hux huy; have : x.val ≠ y.val := fun h ↦ hxy (Fin.ext h); omega

/-- Every path `pathGraph k` with $k \ge 4$ is prime. -/
theorem isPrimeGraph_pathGraph {k : ℕ} (hk : 4 ≤ k) : (pathGraph k).IsPrimeGraph :=
  isPrimeGraph_pathGraph_iff.mpr (by omega)

/-- **Spider graph** `spiderGraph legs`: center `none` joined to legs of lengths `legs i`. -/
def spiderGraph {ι : Type*} (legs : ι → ℕ) : SimpleGraph (Option (Σ i : ι, Fin (legs i))) where
  Adj
    | none, none => False | none, some p => p.2.val = 0 | some p, none => p.2.val = 0
    | some p, some q => p.1 = q.1 ∧ (p.2.val + 1 = q.2.val ∨ q.2.val + 1 = p.2.val)
  symm.symm
    | none, none, h => h | none, some _, h => h | some _, none, h => h
    | some _, some _, ⟨h, hd⟩ => ⟨h.symm, hd.symm⟩
  loopless.irrefl | none => id | some _ => fun ⟨_, hd⟩ ↦ by omega

lemma spiderGraph_def {ι : Type*} (legs : ι → ℕ) :
    (spiderGraph legs).Adj = fun a b ↦ match a, b with
      | none, none => False | none, some p => p.2.val = 0 | some p, none => p.2.val = 0
      | some p, some q => p.1 = q.1 ∧ (p.2.val + 1 = q.2.val ∨ q.2.val + 1 = p.2.val) := rfl

@[simp, grind =] lemma spiderGraph_adj_none_some {ι : Type*} (legs : ι → ℕ)
    (p : Σ i : ι, Fin (legs i)) : (spiderGraph legs).Adj none (some p) ↔ p.2.val = 0 := .rfl

@[simp, grind =] lemma spiderGraph_adj_some_none {ι : Type*} (legs : ι → ℕ)
    (p : Σ i : ι, Fin (legs i)) : (spiderGraph legs).Adj (some p) none ↔ p.2.val = 0 := .rfl

@[simp, grind =] lemma spiderGraph_adj_some_some {ι : Type*} (legs : ι → ℕ)
    (p q : Σ i : ι, Fin (legs i)) :
    (spiderGraph legs).Adj (some p) (some q) ↔
      p.1 = q.1 ∧ (p.2.val + 1 = q.2.val ∨ q.2.val + 1 = p.2.val) := .rfl

instance instDecidableRelSpiderGraphAdj {ι : Type*} [DecidableEq ι] (legs : ι → ℕ) :
    DecidableRel (spiderGraph legs).Adj
  | none, none => isFalse id
  | none, some p => inferInstanceAs (Decidable (p.2.val = 0))
  | some p, none => inferInstanceAs (Decidable (p.2.val = 0))
  | some p, some q =>
      inferInstanceAs (Decidable (p.1 = q.1 ∧ (p.2.val + 1 = q.2.val ∨ q.2.val + 1 = p.2.val)))

private lemma isAcyclic_of_depth_parent {G : SimpleGraph V}
    (depth : V → ℕ) (parent : V → Option V)
    (hstep : ∀ ⦃u v : V⦄, G.Adj u v →
      (depth u < depth v ∧ parent v = some u) ∨ (depth v < depth u ∧ parent u = some v)) :
    G.IsAcyclic := fun v c hc ↦ by
  classical
  obtain ⟨m, hm_fin, hm_max⟩ :=
    Finset.exists_max_image c.support.toFinset depth ⟨v, List.mem_toFinset.mpr c.start_mem_support⟩
  have hm : m ∈ c.support := List.mem_toFinset.mp hm_fin; let c' := c.rotate m hm
  have hc' : c'.IsCycle := hc.rotate hm
  have hp : ∀ {w : V}, w ∈ c'.support → G.Adj m w → parent m = some w := fun {w} hw hadj ↦ by
    have := hm_max w (List.mem_toFinset.mpr ((c.mem_support_rotate_iff m hm).mp hw))
    rcases hstep hadj with ⟨_, _⟩ | ⟨_, hp⟩ <;> [omega; exact hp]
  exact hc'.snd_ne_penultimate (Option.some.inj
    ((hp (c'.getVert_mem_support 1) (c'.adj_snd hc'.not_nil)).symm.trans
      (hp (c'.getVert_mem_support (c'.length - 1)) (c'.adj_penultimate hc'.not_nil).symm)))

/-- Every spider graph is a tree. -/
theorem isTree_spiderGraph {ι : Type*} (legs : ι → ℕ) : (spiderGraph legs).IsTree := by
  refine ⟨⟨fun a b ↦ ?_⟩, ?_⟩
  · have hto : ∀ x : Option (Σ i : ι, Fin (legs i)), (spiderGraph legs).Reachable x none := by
      rintro (none | ⟨i, ⟨k, hk⟩⟩); · exact .refl none
      · induction k with
        | zero => exact Adj.reachable rfl
        | succ k ih => exact (Adj.reachable (⟨rfl, Or.inr rfl⟩ : (spiderGraph legs).Adj
            (some ⟨i, ⟨k + 1, hk⟩⟩) (some ⟨i, ⟨k, by omega⟩⟩))).trans (ih (by omega))
    exact (hto a).trans (hto b).symm
  · let depth : Option (Σ i : ι, Fin (legs i)) → ℕ | none => 0 | some p => p.2.val + 1
    let parent : Option (Σ i : ι, Fin (legs i)) → Option (Option (Σ i : ι, Fin (legs i)))
      | none => none | some ⟨_, ⟨0, _⟩⟩ => some none
      | some ⟨i, ⟨k + 1, hk⟩⟩ => some (some ⟨i, ⟨k, by omega⟩⟩)
    refine isAcyclic_of_depth_parent depth parent fun u v hadj ↦ ?_
    rcases u with none | ⟨i₁, ⟨k₁, hk₁⟩⟩ <;> rcases v with none | ⟨i₂, ⟨k₂, hk₂⟩⟩
    · exact hadj.elim
    · cases hadj; exact Or.inl ⟨by dsimp [depth]; omega, rfl⟩
    · cases hadj; exact Or.inr ⟨by dsimp [depth]; omega, rfl⟩
    · simp only [spiderGraph_adj_some_some] at hadj
      rcases hadj with ⟨rfl, rfl | rfl⟩ <;>
        [exact Or.inl ⟨by dsimp [depth]; omega, rfl⟩; exact Or.inr ⟨by dsimp [depth]; omega, rfl⟩]

/-- Degree bound in a finite spider graph: every vertex has degree $\le \max(|\iota|, 2)$. -/
lemma ncard_neighborSet_spiderGraph_le {ι : Type*} [Fintype ι] (legs : ι → ℕ)
    (v : Option (Σ i : ι, Fin (legs i))) :
    ((spiderGraph legs).neighborSet v).ncard ≤ max (Fintype.card ι) 2 := by
  rcases v with none | ⟨i, ⟨k, hk⟩⟩
  · have hsub : (spiderGraph legs).neighborSet none ⊆
        (fun p : {i : ι // 0 < legs i} ↦ some ⟨p.val, ⟨0, p.property⟩⟩) '' Set.univ := by
      rintro (none | ⟨j, ⟨m, hm⟩⟩) h; · exact h.elim
      · change m = 0 at h; subst h; exact ⟨⟨j, hm⟩, Set.mem_univ _, rfl⟩
    exact (((Set.ncard_le_ncard hsub (Set.toFinite _)).trans
      (Set.ncard_image_le (Set.toFinite _))).trans_eq (by rw [Set.ncard_univ,
      Nat.card_eq_fintype_card])).trans ((Fintype.card_subtype_le _).trans (le_max_left _ _))
  · let a : Option (Σ i : ι, Fin (legs i)) :=
      if hk0 : k = 0 then none else some ⟨i, ⟨k - 1, by omega⟩⟩
    let b : Option (Σ i : ι, Fin (legs i)) := some ⟨i, ⟨min (k + 1) (legs i - 1), by omega⟩⟩
    have hsub : (spiderGraph legs).neighborSet (some ⟨i, ⟨k, hk⟩⟩) ⊆ {a, b} := by
      rintro (none | ⟨j, ⟨m, hm⟩⟩) h
      · change k = 0 at h; exact Or.inl (by simp [a, h])
      · simp only [mem_neighborSet, spiderGraph_adj_some_some] at h
        rcases h with ⟨rfl, rfl | rfl⟩
        · exact Or.inr (by simp only [Set.mem_singleton_iff, b]; congr 2; ext; dsimp; omega)
        · exact Or.inl (by simp [a])
    exact ((Set.ncard_le_ncard hsub (Set.toFinite _)).trans
      ((Set.ncard_insert_le _ _).trans (by simp))).trans (le_max_right _ _)

/-- A spider graph with at least two positive legs and at most one leg of length $1$ is prime. -/
theorem isPrimeGraph_spiderGraph {ι : Type*} {legs : ι → ℕ}
    (htwo : ∃ i₁ i₂ : ι, i₁ ≠ i₂ ∧ 0 < legs i₁ ∧ 0 < legs i₂)
    (hone : ∀ i₁ i₂ : ι, legs i₁ = 1 → legs i₂ = 1 → i₁ = i₂) :
    (spiderGraph legs).IsPrimeGraph := by
  rw [(isTree_spiderGraph legs).isPrimeGraph_iff_no_twin_leaves]
  rintro ⟨u, x, y, hxy, hux, huy, hx1, hy1⟩
  have hnone : ((spiderGraph legs).neighborSet none).ncard ≠ 1 := by
    obtain ⟨i₁, i₂, hi, h1pos, h2pos⟩ := htwo
    exact ncard_neighborSet_ne_one_of_ne (G := spiderGraph legs) (a := some ⟨i₁, ⟨0, h1pos⟩⟩)
      (b := some ⟨i₂, ⟨0, h2pos⟩⟩) (fun h ↦ hi (congrArg Sigma.fst (Option.some.inj h))) rfl rfl
  have hleaf : ∀ (i : ι) (j : Fin (legs i)),
      ((spiderGraph legs).neighborSet (some ⟨i, j⟩)).ncard = 1 → j.val + 1 = legs i := by
    intro i ⟨k, hk⟩ hcard; by_contra hlt; dsimp only at hlt
    have hnxt : (spiderGraph legs).Adj (some ⟨i, ⟨k, hk⟩⟩)
        (some ⟨i, ⟨k + 1, by omega⟩⟩) := ⟨rfl, Or.inl rfl⟩
    cases k with
    | zero => exact ncard_neighborSet_ne_one_of_ne (Option.some_ne_none _).symm rfl hnxt hcard
    | succ k =>
      exact ncard_neighborSet_ne_one_of_ne (G := spiderGraph legs) (v := some ⟨i, ⟨k + 1, hk⟩⟩)
        (a := some ⟨i, ⟨k, by omega⟩⟩) (b := some ⟨i, ⟨k + 2, by omega⟩⟩) (by simp)
        ⟨rfl, Or.inr rfl⟩ hnxt hcard
  rcases x with none | ⟨ix, jx⟩; · exact hnone hx1
  rcases y with none | ⟨iy, jy⟩; · exact hnone hy1
  have hjx := hleaf ix jx hx1; have hjy := hleaf iy jy hy1
  have hcontra : ix = iy → jx.val = jy.val → False := fun hi hv ↦ by
    subst hi; exact hxy (congrArg some (Sigma.ext rfl (heq_of_eq (Fin.ext hv))))
  rcases u with none | ⟨iu, ju⟩
  · have : jx.val = 0 := hux; have : jy.val = 0 := huy
    exact hcontra (hone ix iy (by omega) (by omega)) (by omega)
  · simp only [spiderGraph_adj_some_some] at hux huy
    rcases hux with ⟨rfl, hux | hux⟩ <;> rcases huy with ⟨rfl, huy | huy⟩ <;>
      exact hcontra rfl (by omega)

/-- For every $d \ge 2$, the spider tree $S_{1, 2, d}$ (`spiderGraph ![1, 2, d]`) is prime. -/
theorem isPrimeGraph_spiderGraph_one_two {d : ℕ} (hd : 2 ≤ d) :
    (spiderGraph (![1, 2, d] : Fin 3 → ℕ)).IsPrimeGraph :=
  isPrimeGraph_spiderGraph ⟨0, 1, by decide, by simp, by simp⟩
    (fun i₁ i₂ h1 h2 ↦ by fin_cases i₁ <;> fin_cases i₂ <;> simp_all)

end TreePrimalityAndFamilies

section EscapingFamilies
variable {B : ∀ {W : Type}, SimpleGraph W → Prop}
  (hB_iso : ∀ {W₁ W₂ : Type} {G₁ : SimpleGraph W₁} {G₂ : SimpleGraph W₂},
    (G₁ ≃g G₂) → B G₁ → B G₂)
  (hB_le : ∀ {W : Type} [Finite W] [Nonempty W] {G : SimpleGraph W}, B G → Nat.card W ≤ 5)
include hB_iso hB_le

/-- Every path `pathGraph k` ($k \ge 6$) escapes $\mathcal{H}(\mathcal{B})$ for `|V| ≤ 5` `B`. -/
theorem not_inHClosure_pathGraph {k : ℕ} (hk : 6 ≤ k) : ¬ InHClosure B (pathGraph k) := by
  have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  refine not_inHClosure_of_order_le hB_iso hB_le (isPrimeGraph_pathGraph (by omega))
    (by simpa [Nat.card_fin] using hk) (Or.inr fun v ↦ ?_)
  have := ncard_neighborSet_pathGraph_le_two k v; rw [Nat.card_fin]; omega

/-- Every spider $S_{1, 2, d}$ ($d \ge 2$) escapes $\mathcal{H}(\mathcal{B})$ for `|V| ≤ 5` `B`. -/
theorem not_inHClosure_spiderGraph_one_two {d : ℕ} (hd : 2 ≤ d) :
    ¬ InHClosure B (spiderGraph (![1, 2, d] : Fin 3 → ℕ)) := by
  let legs : Fin 3 → ℕ := ![1, 2, d]; change ¬ InHClosure B (spiderGraph legs)
  have hcard : Nat.card (Option (Σ i : Fin 3, Fin (legs i))) = d + 4 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_sigma]
    simp [Fin.sum_univ_three, legs]; omega
  refine not_inHClosure_of_order_le hB_iso hB_le (isPrimeGraph_spiderGraph_one_two hd)
    (by omega) (Or.inr fun v ↦ ?_)
  have := ncard_neighborSet_spiderGraph_le legs v; simp only [Fintype.card_fin] at this; omega

end EscapingFamilies

/-! ### 6. Concrete `[Nontrivial]` Witnesses -/
/-- Positive witness on `Fin 6`: $K_6 \in \mathcal{H}(\mathcal{B}_5)$. -/
theorem inHClosure_top_fin_six :
    InHClosure (fun {W : Type} (_ : SimpleGraph W) ↦ 1 ≤ Nat.card W ∧ Nat.card W ≤ 5)
      (⊤ : SimpleGraph (Fin 6)) :=
  (isCograph_top (V := Fin 6)).inHClosure (U := Fin 1) (K := (⊥ : SimpleGraph (Fin 1))) (by simp)

/-- Separation witness: `pathGraph 6` lies in $\mathcal{J}(\mathcal{B}_5)$ (not $\mathcal{H}$). -/
theorem inJClosure_pathGraph_six :
    InJClosure (fun {W : Type} (_ : SimpleGraph W) ↦ 1 ≤ Nat.card W ∧ Nat.card W ≤ 5)
      (pathGraph 6) := by
  refine .add_leaf (5 : Fin 6) (by
    rw [show (pathGraph 6).neighborSet 5 = {4} by ext v; fin_cases v <;> simp [pathGraph_adj],
      Set.ncard_singleton]) ?_
  have : Nonempty {v : Fin 6 // v ≠ 5} := ⟨⟨0, by decide⟩⟩
  exact .base ⟨Nat.card_pos, by rw [Nat.card_eq_fintype_card]; decide⟩

/-- Concrete escape witness: `cycleGraph 6` escapes $\mathcal{J}(\mathcal{B}_5)$. -/
theorem not_inJClosure_cycleGraph_six :
    ¬ InJClosure (fun {W : Type} (_ : SimpleGraph W) ↦ 1 ≤ Nat.card W ∧ Nat.card W ≤ 5)
      (cycleGraph 6) := by
  refine not_inJClosure_of_isPrimeGraph (fun e h ↦ by rwa [← Nat.card_congr e.toEquiv])
    (isPrimeGraph_cycleGraph_of_five_le (by decide)) (by simp) fun v ↦ ?_
  rw [cycleGraph_neighborSet, Set.ncard_pair (by fin_cases v <;> decide)]

/-- Positive `[Nontrivial]` witness: substituting $K_2$ into $K_2$ is viral. -/
theorem isViral_substGraph_top_fin_two :
    IsViral ((⊤ : SimpleGraph (Fin 2)).substGraph (⊤ : SimpleGraph (Fin 2)) 0) :=
  isViral_top_fin_two.substGraph isViral_top_fin_two 0
end SimpleGraph
