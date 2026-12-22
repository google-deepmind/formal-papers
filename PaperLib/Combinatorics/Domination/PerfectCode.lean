module

public import PaperLib.Combinatorics.Domination.Basic

/-!
# Perfect Codes and Efficient Dominating Sets in Simple Graphs

Reusable Layer-3 theory of perfect codes (also called efficient dominating sets or independent
perfect dominating sets) on canonical Mathlib `SimpleGraph` carriers: closed-neighborhood partition
characterizations, domination and isomorphism covariance on arbitrary (possibly infinite) graphs,
extreme-graph characterizations on `⊥` and `⊤`, Bange–Barkauskas–Slater minimum-domination
optimality $\gamma(G) = |C|$, the regular sphere-packing identity $|C|(k + 1) = |V|$, and concrete
positive and negative cycle benchmarks on $C_3$, $C_4$, and $C_6$.

## Main declarations

- **Definition and projections**: `SimpleGraph.IsPerfectCode`, `SimpleGraph.isPerfectCode_def`,
  `SimpleGraph.isPerfectCode_iff`, `SimpleGraph.IsPerfectCode.isIndepSet`,
  `SimpleGraph.IsPerfectCode.existsUnique_adj`.
- **Closed-neighborhood characterizations and invariance**:
  `SimpleGraph.isPerfectCode_iff_existsUnique_closedNeighborSet`,
  `SimpleGraph.IsPerfectCode.existsUnique_closedNeighborSet`,
  `SimpleGraph.isPerfectCode_iff_pairwiseDisjoint_closedNeighborSet`,
  `SimpleGraph.IsPerfectCode.pairwiseDisjoint_closedNeighborSet`,
  `SimpleGraph.IsPerfectCode.iUnion_closedNeighborSet`,
  `SimpleGraph.IsPerfectCode.setClosedNeighborSet_eq_univ`,
  `SimpleGraph.IsPerfectCode.isDominatingSet`,
  `SimpleGraph.IsPerfectCode.sigmaClosedNeighborSetEquiv`,
  `SimpleGraph.Iso.isPerfectCode_image_iff`, `SimpleGraph.Iso.isPerfectCode_preimage_iff`,
  `SimpleGraph.isPerfectCode_empty_iff`, `SimpleGraph.isPerfectCode_bot_iff`,
  `SimpleGraph.isPerfectCode_bot_univ`, `SimpleGraph.isPerfectCode_top_singleton`,
  `SimpleGraph.isPerfectCode_top_iff`.
- **Finite optimality and regular sphere packing**:
  `SimpleGraph.IsPerfectCode.natCard_le_of_isDominatingSet`,
  `SimpleGraph.IsPerfectCode.dominationNumber_eq`,
  `SimpleGraph.IsPerfectCode.card_eq_dominationNumber`,
  `SimpleGraph.IsPerfectCode.natCard_mul_succ_eq_of_isRegularOfDegree`,
  `SimpleGraph.IsPerfectCode.natCard_mul_succ_eq_card_of_isRegularOfDegree`.
- **Cycle benchmarks**: `SimpleGraph.isPerfectCode_cycleGraph_three_singleton`,
  `SimpleGraph.not_isPerfectCode_cycleGraph_four`,
  `SimpleGraph.isPerfectCode_cycleGraph_six_pair`.

## References

* Junyang Zhang, Sanming Zhou, *Corrigendum to "On subgroup perfect codes in Cayley graphs"
  [European J. Combin. 91 (2021) 103228]*, arXiv:2201.08073 (2022) (source licensed under CC BY
  4.0).
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Definition and Closed-Neighborhood Characterizations -/

section ArbitraryGraph

variable {V W : Type*}

/-- A subset `C ⊆ V` is a **perfect code** (also called an **efficient dominating set** or
**independent perfect dominating set**) of a simple graph `G` if `C` is an independent set of `G`
and every vertex `v ∉ C` is adjacent to a unique vertex `c ∈ C`. -/
def IsPerfectCode (G : SimpleGraph V) (C : Set V) : Prop :=
  G.IsIndepSet C ∧ ∀ v ∉ C, ∃! c : V, c ∈ C ∧ G.Adj v c

/-- Definitional unfolding of `SimpleGraph.IsPerfectCode`. -/
theorem isPerfectCode_def (G : SimpleGraph V) (C : Set V) :
    G.IsPerfectCode C = (G.IsIndepSet C ∧ ∀ v ∉ C, ∃! c : V, c ∈ C ∧ G.Adj v c) := rfl

@[simp, grind =]
theorem isPerfectCode_iff {G : SimpleGraph V} {C : Set V} :
    G.IsPerfectCode C ↔ G.IsIndepSet C ∧ ∀ v ∉ C, ∃! c : V, c ∈ C ∧ G.Adj v c := Iff.rfl

/-- Every perfect code of `G` is an independent set of `G`. -/
theorem IsPerfectCode.isIndepSet {G : SimpleGraph V} {C : Set V} (h : G.IsPerfectCode C) :
    G.IsIndepSet C := h.1

/-- Every vertex outside a perfect code `C` has a unique neighbor in `C`. -/
theorem IsPerfectCode.existsUnique_adj {G : SimpleGraph V} {C : Set V} (h : G.IsPerfectCode C)
    {v : V} (hv : v ∉ C) : ∃! c : V, c ∈ C ∧ G.Adj v c := h.2 v hv

/-- Closed-neighborhood membership characterization of `SimpleGraph.IsPerfectCode`: `C` is a
perfect code of `G` if and only if every vertex `v : V` belongs to the closed neighborhood
`G.closedNeighborSet c` of a unique codeword `c ∈ C`. -/
theorem isPerfectCode_iff_existsUnique_closedNeighborSet {G : SimpleGraph V} {C : Set V} :
    G.IsPerfectCode C ↔ ∀ v : V, ∃! c : V, c ∈ C ∧ v ∈ G.closedNeighborSet c := by
  rw [isPerfectCode_iff]
  refine ⟨fun ⟨hindep, huniq⟩ v ↦ ?_, fun h ↦ ⟨?_, fun v hv ↦ ?_⟩⟩
  · by_cases hv : v ∈ C
    · refine ⟨v, ⟨hv, G.self_mem_closedNeighborSet v⟩, fun c ⟨hc, hvc⟩ ↦ ?_⟩
      rcases (G.mem_closedNeighborSet c v).mp hvc with rfl | hadj
      · rfl
      · exact False.elim (hindep hc hv (fun hEq ↦ G.loopless.irrefl v (hEq ▸ hadj)) hadj)
    · obtain ⟨c, ⟨hc, hadj⟩, hcuniq⟩ := huniq v hv
      refine ⟨c, ⟨hc, Or.inr hadj.symm⟩, fun c' ⟨hc', hvc'⟩ ↦ hcuniq c' ⟨hc', ?_⟩⟩
      rcases (G.mem_closedNeighborSet c' v).mp hvc' with rfl | hadj'
      · exact absurd hc' hv
      · exact hadj'.symm
  · intro c₁ hc₁ c₂ hc₂ hne hadj
    obtain ⟨c, -, hcuniq⟩ := h c₁
    have h₁ : c₁ = c := hcuniq c₁ ⟨hc₁, G.self_mem_closedNeighborSet c₁⟩
    have h₂ : c₂ = c := hcuniq c₂ ⟨hc₂, Or.inr hadj.symm⟩
    exact hne (h₁.trans h₂.symm)
  · obtain ⟨c, ⟨hc, hvc⟩, hcuniq⟩ := h v
    refine ⟨c, ⟨hc, ?_⟩, fun c' ⟨hc', hadj'⟩ ↦ hcuniq c' ⟨hc', Or.inr hadj'.symm⟩⟩
    rcases (G.mem_closedNeighborSet c v).mp hvc with rfl | hadj
    · exact absurd hc hv
    · exact hadj.symm

/-- Every vertex of `G` lies in the closed neighborhood of a unique vertex of a perfect code `C`. -/
theorem IsPerfectCode.existsUnique_closedNeighborSet {G : SimpleGraph V} {C : Set V}
    (h : G.IsPerfectCode C) (v : V) : ∃! c : V, c ∈ C ∧ v ∈ G.closedNeighborSet c :=
  isPerfectCode_iff_existsUnique_closedNeighborSet.mp h v

/-- Closed-neighborhood partition characterization of `SimpleGraph.IsPerfectCode`: `C` is a perfect
code of `G` if and only if the closed neighborhoods `{G.closedNeighborSet c}_{c ∈ C}` are pairwise
disjoint and cover `Set.univ`. -/
theorem isPerfectCode_iff_pairwiseDisjoint_closedNeighborSet {G : SimpleGraph V} {C : Set V} :
    G.IsPerfectCode C ↔
      C.PairwiseDisjoint G.closedNeighborSet ∧ (⋃ c ∈ C, G.closedNeighborSet c) = Set.univ := by
  rw [isPerfectCode_iff_existsUnique_closedNeighborSet]
  refine ⟨fun h ↦ ⟨fun c₁ hc₁ c₂ hc₂ hne ↦ Set.disjoint_left.mpr fun v hv₁ hv₂ ↦ hne ?_, ?_⟩,
    fun ⟨hdisj, hcov⟩ v ↦ ?_⟩
  · obtain ⟨c, -, hcuniq⟩ := h v
    exact (hcuniq c₁ ⟨hc₁, hv₁⟩).trans (hcuniq c₂ ⟨hc₂, hv₂⟩).symm
  · refine Set.eq_univ_iff_forall.mpr fun v ↦ ?_
    obtain ⟨c, ⟨hc, hv⟩, -⟩ := h v
    exact Set.mem_biUnion hc hv
  · have hv : v ∈ ⋃ c ∈ C, G.closedNeighborSet c := hcov.symm ▸ Set.mem_univ v
    obtain ⟨c, hc, hvc⟩ := Set.mem_iUnion₂.mp hv
    refine ⟨c, ⟨hc, hvc⟩, fun c' ⟨hc', hvc'⟩ ↦ by_contra fun hne ↦ ?_⟩
    exact Set.disjoint_left.mp (hdisj hc' hc hne) hvc' hvc

/-- Closed neighborhoods of distinct vertices in a perfect code are disjoint. -/
theorem IsPerfectCode.pairwiseDisjoint_closedNeighborSet {G : SimpleGraph V} {C : Set V}
    (h : G.IsPerfectCode C) : C.PairwiseDisjoint G.closedNeighborSet :=
  (isPerfectCode_iff_pairwiseDisjoint_closedNeighborSet.mp h).1

/-- The closed neighborhoods of a perfect code cover the entire vertex type. -/
theorem IsPerfectCode.iUnion_closedNeighborSet {G : SimpleGraph V} {C : Set V}
    (h : G.IsPerfectCode C) : (⋃ c ∈ C, G.closedNeighborSet c) = Set.univ :=
  (isPerfectCode_iff_pairwiseDisjoint_closedNeighborSet.mp h).2

/-- The set closed neighborhood `N[C]` of a perfect code `C` equals `Set.univ`. -/
theorem IsPerfectCode.setClosedNeighborSet_eq_univ {G : SimpleGraph V} {C : Set V}
    (h : G.IsPerfectCode C) : G.setClosedNeighborSet C = Set.univ := by
  rw [G.setClosedNeighborSet_eq_biUnion_closedNeighborSet, h.iUnion_closedNeighborSet]

/-- Every perfect code of `G` is a dominating set of `G`. -/
theorem IsPerfectCode.isDominatingSet {G : SimpleGraph V} {C : Set V} (h : G.IsPerfectCode C) :
    G.IsDominatingSet C :=
  (G.isDominatingSet_iff_setClosedNeighborSet_eq_univ C).mpr h.setClosedNeighborSet_eq_univ

/-- A perfect code `C` partitions `V` into the sigma type of closed neighborhoods `(c : C)` and
`G.closedNeighborSet c`. -/
noncomputable def IsPerfectCode.sigmaClosedNeighborSetEquiv {G : SimpleGraph V} {C : Set V}
    (h : G.IsPerfectCode C) : ((c : C) × G.closedNeighborSet c.val) ≃ V where
  toFun p := p.2.val
  invFun v :=
    ⟨⟨(h.existsUnique_closedNeighborSet v).choose,
        (h.existsUnique_closedNeighborSet v).choose_spec.1.1⟩,
      ⟨v, (h.existsUnique_closedNeighborSet v).choose_spec.1.2⟩⟩
  left_inv := by
    rintro ⟨⟨c, hc⟩, ⟨v, hv⟩⟩
    have hEq : (h.existsUnique_closedNeighborSet v).choose = c :=
      ((h.existsUnique_closedNeighborSet v).choose_spec.2 c ⟨hc, hv⟩).symm
    ext
    · exact hEq
    · rfl
  right_inv _ := rfl

@[simp]
lemma IsPerfectCode.sigmaClosedNeighborSetEquiv_apply {G : SimpleGraph V} {C : Set V}
    (h : G.IsPerfectCode C) (p : (c : C) × G.closedNeighborSet c.val) :
    h.sigmaClosedNeighborSetEquiv p = p.2.val := rfl

/-- Graph isomorphisms preserve and reflect perfect codes under direct images. -/
theorem Iso.isPerfectCode_image_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {C : Set V} : H.IsPerfectCode (e '' C) ↔ G.IsPerfectCode C := by
  simp only [isPerfectCode_iff_existsUnique_closedNeighborSet]
  refine ⟨fun h v ↦ ?_, fun h w ↦ ?_⟩
  · obtain ⟨c', ⟨⟨c, hc, rfl⟩, hmem⟩, hcuniq⟩ := h (e v)
    rw [← e.image_closedNeighborSet] at hmem
    obtain ⟨v', hv', hvEq⟩ := hmem
    have hv : v = v' := e.injective hvEq.symm
    refine ⟨c, ⟨hc, hv ▸ hv'⟩, fun c₁ ⟨hc₁, hv₁⟩ ↦ e.injective ?_⟩
    refine hcuniq (e c₁) ⟨⟨c₁, hc₁, rfl⟩, ?_⟩
    rw [← e.image_closedNeighborSet]
    exact ⟨v, hv₁, rfl⟩
  · obtain ⟨c, ⟨hc, hmem⟩, hcuniq⟩ := h (e.symm w)
    refine ⟨e c, ⟨⟨c, hc, rfl⟩, ?_⟩, ?_⟩
    · rw [← e.image_closedNeighborSet]
      exact ⟨e.symm w, hmem, e.apply_symm_apply w⟩
    · rintro c' ⟨⟨c₁, hc₁, rfl⟩, hmem₁⟩
      rw [← e.image_closedNeighborSet] at hmem₁
      obtain ⟨u, hu, huEq⟩ := hmem₁
      have hu' : u = e.symm w := by
        apply e.injective
        rw [huEq, e.apply_symm_apply]
      exact congrArg e (hcuniq c₁ ⟨hc₁, hu' ▸ hu⟩)

/-- Graph isomorphisms preserve and reflect perfect codes under preimages. -/
theorem Iso.isPerfectCode_preimage_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {D : Set W} : G.IsPerfectCode (e ⁻¹' D) ↔ H.IsPerfectCode D := by
  have hpre : e ⁻¹' D = e.symm '' D := Set.ext fun v ↦
    ⟨fun hv ↦ ⟨e v, hv, e.symm_apply_apply v⟩, by rintro ⟨w, hw, rfl⟩; simpa using hw⟩
  rw [hpre, e.symm.isPerfectCode_image_iff]

/-- The empty set is a perfect code of `G` if and only if `V` is empty. Tagged `@[simp high]` so it
fires before `isPerfectCode_iff` expands the predicate. -/
@[simp high]
theorem isPerfectCode_empty_iff {G : SimpleGraph V} : G.IsPerfectCode ∅ ↔ IsEmpty V :=
  ⟨fun h ↦ (G.isDominatingSet_empty_iff).mp h.isDominatingSet,
    fun _ ↦ isPerfectCode_iff_existsUnique_closedNeighborSet.mpr fun v ↦ isEmptyElim v⟩

/-- On the edgeless graph `⊥`, a subset `C` is a perfect code if and only if `C = Set.univ`. Tagged
`@[simp high]` so it fires before `isPerfectCode_iff` expands the predicate. -/
@[simp high]
theorem isPerfectCode_bot_iff {C : Set V} : (⊥ : SimpleGraph V).IsPerfectCode C ↔ C = Set.univ := by
  rw [isPerfectCode_iff_pairwiseDisjoint_closedNeighborSet]
  refine ⟨fun h ↦ ?_, fun h ↦ ⟨fun c₁ _ c₂ _ hne ↦ ?_, ?_⟩⟩
  · simpa only [closedNeighborSet_bot, Set.biUnion_of_singleton] using h.2
  · rw [Function.onFun, closedNeighborSet_bot, closedNeighborSet_bot]
    exact Set.disjoint_singleton.mpr hne
  · simpa only [closedNeighborSet_bot, Set.biUnion_of_singleton] using h

/-- `Set.univ` is a perfect code of the edgeless graph `⊥`. -/
theorem isPerfectCode_bot_univ : (⊥ : SimpleGraph V).IsPerfectCode Set.univ :=
  isPerfectCode_bot_iff.mpr rfl

/-- Every singleton `{v}` is a perfect code of the complete graph `⊤`. -/
theorem isPerfectCode_top_singleton (v : V) : (⊤ : SimpleGraph V).IsPerfectCode {v} := by
  rw [isPerfectCode_iff_existsUnique_closedNeighborSet]
  intro w
  exact ⟨v, ⟨Set.mem_singleton v, by simp⟩, fun c ⟨hc, _⟩ ↦ Set.mem_singleton_iff.mp hc⟩

/-- On a nonempty complete graph `⊤`, `C` is a perfect code if and only if `C` is a singleton. -/
theorem isPerfectCode_top_iff [Nonempty V] {C : Set V} :
    (⊤ : SimpleGraph V).IsPerfectCode C ↔ ∃ v : V, C = {v} := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨v₀⟩ := ‹Nonempty V›
    obtain ⟨c, ⟨hc, -⟩, hcuniq⟩ := h.existsUnique_closedNeighborSet v₀
    refine ⟨c, Set.ext fun x ↦ ⟨fun hx ↦ ?_, fun hx ↦ Set.mem_singleton_iff.mp hx ▸ hc⟩⟩
    exact Set.mem_singleton_iff.mpr (hcuniq x ⟨hx, by simp⟩)
  · rintro ⟨v, rfl⟩
    exact isPerfectCode_top_singleton v

end ArbitraryGraph

/-! ### 2. Optimality and Regular Sphere-Packing Identity -/

section FiniteGraph

variable {V : Type*} [Finite V]

private lemma natCard_closedNeighborSet_eq_degree_add_one (G : SimpleGraph V) (v : V)
    [Fintype (G.neighborSet v)] : Nat.card (G.closedNeighborSet v) = G.degree v + 1 := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  rw [← G.coe_closedNeighborFinset v, Nat.card_coe_set_eq, Set.ncard_coe_finset,
    G.closedNeighborFinset_def v, Finset.card_insert_of_notMem (G.notMem_neighborFinset_self v),
    G.card_neighborFinset_eq_degree]

/-- **Bange–Barkauskas–Slater optimality** (subset-cardinality form): in a finite graph `G`, any
perfect code `C` has cardinality at most that of any dominating set `D` of `G`. -/
theorem IsPerfectCode.natCard_le_of_isDominatingSet {G : SimpleGraph V} {C D : Set V}
    (hC : G.IsPerfectCode C) (hD : G.IsDominatingSet D) : Nat.card C ≤ Nat.card D := by
  have hex : ∀ c : C, ∃ d : D, d.val ∈ G.closedNeighborSet c.val := fun ⟨c, hc⟩ ↦ by
    have hmem : c ∈ G.setClosedNeighborSet D := by
      rw [(G.isDominatingSet_iff_setClosedNeighborSet_eq_univ D).mp hD]
      trivial
    rcases (G.mem_setClosedNeighborSet D c).mp hmem with hcD | ⟨d, hd, hadj⟩
    · exact ⟨⟨c, hcD⟩, G.self_mem_closedNeighborSet c⟩
    · exact ⟨⟨d, hd⟩, Or.inr hadj.symm⟩
  choose f hf using hex
  refine Nat.card_le_card_of_injective f fun c₁ c₂ hEq ↦ Subtype.ext ?_
  by_contra hne
  have hd₁ : (f c₁).val ∈ G.closedNeighborSet c₁.val := hf c₁
  have hd₂ : (f c₁).val ∈ G.closedNeighborSet c₂.val := hEq ▸ hf c₂
  exact Set.disjoint_left.mp
      (hC.pairwiseDisjoint_closedNeighborSet c₁.property c₂.property hne) hd₁ hd₂

/-- **Regular sphere-packing identity**: if `C` is a perfect code of a finite `k`-regular graph
`G`, then `|C| * (k + 1) = |V|`. -/
theorem IsPerfectCode.natCard_mul_succ_eq_of_isRegularOfDegree {G : SimpleGraph V}
    [G.LocallyFinite] {C : Set V} {k : ℕ} (hC : G.IsPerfectCode C)
    (hreg : G.IsRegularOfDegree k) : Nat.card C * (k + 1) = Nat.card V := by
  let eFib : ∀ c : C, G.closedNeighborSet c.val ≃ Fin (k + 1) := fun c ↦
    Finite.equivFinOfCardEq
        (by rw [natCard_closedNeighborSet_eq_degree_add_one G c.val, hreg c.val])
  have eProd : (C × Fin (k + 1)) ≃ V :=
    (Equiv.sigmaEquivProd C (Fin (k + 1))).symm.trans
      ((Equiv.sigmaCongrRight fun c ↦ (eFib c).symm).trans hC.sigmaClosedNeighborSetEquiv)
  simpa [Nat.card_prod, Nat.card_fin] using Nat.card_congr eProd

end FiniteGraph

section FintypeGraph

variable {V : Type*} [Fintype V]

/-- **Bange–Barkauskas–Slater optimality** (`dominationNumber` form): in a finite graph `G`, every
perfect code `C` achieves the domination number `γ(G) = |C|`. -/
theorem IsPerfectCode.dominationNumber_eq {G : SimpleGraph V} {C : Set V}
    (hC : G.IsPerfectCode C) : G.dominationNumber = Nat.card C := by
  classical
  refine le_antisymm ?_ ?_
  · have hdom : G.IsDominatingSet (C.toFinset : Set V) := by
      simpa using hC.isDominatingSet
    simpa [Nat.card_eq_fintype_card, Set.toFinset_card] using
      G.dominationNumber_le_of_isDominatingSet hdom
  · obtain ⟨S, hS, hcard⟩ := G.exists_isDominatingSet_card_eq_dominationNumber
    exact (hC.natCard_le_of_isDominatingSet hS).trans_eq
      (by simpa [Nat.card_eq_fintype_card] using hcard)

/-- Finset-cardinality specialization of `SimpleGraph.IsPerfectCode.dominationNumber_eq`. -/
theorem IsPerfectCode.card_eq_dominationNumber {G : SimpleGraph V} {C : Finset V}
    (hC : G.IsPerfectCode (C : Set V)) : C.card = G.dominationNumber := by
  classical
  simpa [Nat.card_eq_fintype_card] using hC.dominationNumber_eq.symm

/-- **Regular sphere-packing identity** (`Fintype.card` form): if `C` is a perfect code of a finite
`k`-regular graph `G`, then `|C| * (k + 1) = Fintype.card V`. -/
theorem IsPerfectCode.natCard_mul_succ_eq_card_of_isRegularOfDegree {G : SimpleGraph V}
    [G.LocallyFinite] {C : Set V} {k : ℕ} (hC : G.IsPerfectCode C)
    (hreg : G.IsRegularOfDegree k) : Nat.card C * (k + 1) = Fintype.card V := by
  rw [hC.natCard_mul_succ_eq_of_isRegularOfDegree hreg, Nat.card_eq_fintype_card]

end FintypeGraph

/-! ### 3. Small-Cycle Benchmarks -/

section CycleBenchmarks

/-- Every singleton `{v}` is a perfect code of the `3`-cycle `cycleGraph 3`. -/
theorem isPerfectCode_cycleGraph_three_singleton (v : Fin 3) :
    (cycleGraph 3).IsPerfectCode {v} := by
  rw [cycleGraph_three_eq_top]
  exact isPerfectCode_top_singleton v

/-- The `4`-cycle `cycleGraph 4` (`2`-regular of order `4`, with `3 ∤ 4`) admits no perfect code. -/
theorem not_isPerfectCode_cycleGraph_four (C : Set (Fin 4)) :
    ¬ (cycleGraph 4).IsPerfectCode C := by
  intro hC
  have hreg : (cycleGraph 4).IsRegularOfDegree 2 :=
    fun v ↦ cycleGraph_degree_three_le (n := 1) (v := v)
  have hmul := hC.natCard_mul_succ_eq_card_of_isRegularOfDegree hreg
  rw [Fintype.card_fin] at hmul
  omega

/-- Non-degenerate benchmark witness on a graph neither `⊤` nor `⊥`: the antipodal pair `{0, 3}` is
a perfect code of the `6`-cycle `cycleGraph 6`. -/
theorem isPerfectCode_cycleGraph_six_pair :
    (cycleGraph 6).IsPerfectCode ({0, 3} : Set (Fin 6)) := by
  rw [isPerfectCode_iff_existsUnique_closedNeighborSet]
  have hmem_iff (v c : Fin 6) :
      (c ∈ ({0, 3} : Set (Fin 6)) ∧ v ∈ (cycleGraph 6).closedNeighborSet c) ↔
        (c = 0 ∨ c = 3) ∧ (v = c ∨ (c - v = 1 ∨ v - c = 1)) := by
    simp [mem_closedNeighborSet, cycleGraph_adj]
  simp_rw [ExistsUnique, hmem_iff]
  decide

end CycleBenchmarks

end SimpleGraph
