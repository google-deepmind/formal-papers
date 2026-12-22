module

public import PaperLib.Combinatorics.Hypergraph.CartesianProduct
public import PaperLib.Combinatorics.Hypergraph.SpectralTensor
public import PaperLib.NumberTheory.PseudoCographsPolar.UnitaryCayley

/-!
# Bijection-Graph Kronecker Products of Hypergraphs and Spectral Tensor Identities

Canonical bijection-graph Kronecker (direct / tensor) product `Hypergraph.kroneckerProd` of
set-based undirected hypergraphs (`Hypergraph V`), its algebraic isomorphisms and cardinal
invariants, Gaifman primal-graph commutation with `SimpleGraph.tensorProd`, and Cooper–Dutle / Qi
spectral hypermatrix identities with `Hypermatrix.kronecker`.

## Main declarations

- `Hypermatrix`: `diagonalTensor_smul`, `diagonalTensor_kronecker`, `sub_kronecker`,
  `kronecker_sub`, `kronecker_sub_kronecker`.
- `Hypergraph` product & uniformity: `kroneckerProd`, `fst_image_range_equiv`,
  `snd_image_range_equiv`, `range_equiv_eq_iff`, `range_equiv_eq_iff_eq`,
  `IsUniform.kroneckerProd`, `IsUniform.kroneckerProd_of_right`,
  `IsUniform.mem_kroneckerProd_edgeSet_iff_range`, `IsUniform.range_mem_kroneckerProd_edgeSet_iff`,
  `kroneckerEdgeFiberEquivPerm`, `ncard_kroneckerEdgeFiber`.
- Isomorphisms & invariants: `kroneckerProdComm`, `kroneckerProdAssoc`, `Iso.kroneckerProdCongr`,
  `kroneckerProd_order`, `IsUniform.kroneckerProdEdgeEquiv`, `IsUniform.kroneckerProd_size`,
  `IsUniform.kroneckerProd_degree`, `IsUniform.kroneckerProd_degree_of_le_two`,
  `IsRegularOfDegree.kroneckerProd`, `IsRegular.kroneckerProd`.
- Primal graph, spectral tensors & witnesses: `primalGraph_kroneckerProd_le`,
  `IsUniform.primalGraph_kroneckerProd`, `IsUniform.adjTensor_kroneckerProd`,
  `IsUniform.degTensor_kroneckerProd`, `IsUniform.signlessLapTensor_kroneckerProd`,
  `IsUniform.lapTensor_kroneckerProd`, `IsUniform.isEigenvector_adjTensor_kroneckerProd`,
  `IsRegularOfDegree.spectralRadius_kroneckerProd`, `singleEdgeCube_three_kroneckerProd_size`,
  `singleEdgeCube_three_kroneckerProd_isRegularOfDegree_two`,
  `not_singleEdgeCube_three_kroneckerProd_isRegularOfDegree_one`,
  `singleEdgeCube_three_adjTensor_kroneckerProd_ne`,
  `singleEdgeCube_three_primalGraph_kroneckerProd`,
  `exists_primalGraph_kroneckerProd_ne_tensorProd`.

## References

* Joshua Pickard, Can Chen, Cooper Stansbury, Amit Surana, Anthony Bloch, et al., *Kronecker
  Product of Tensors and Hypergraphs: Structure and Dynamics*, arXiv:2305.03875 (2023) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

/-! ### Section 0: Diagonal and multilinear Kronecker identities for hypermatrices -/

namespace Hypermatrix

variable {k : ℕ} {V W : Type*}

/-- Scalar multiplication commutes with `Hypermatrix.diagonalTensor`. -/
theorem diagonalTensor_smul {R S : Type*} [DecidableEq V] [Zero R] [SMulZeroClass S R]
    (k : ℕ) (c : S) (d : V → R) : diagonalTensor k (c • d) = c • diagonalTensor k d := by
  funext m; simp only [Pi.smul_apply]; by_cases hk : 0 < k <;> simp [hk, smul_ite]

/-- The Kronecker product of two order-`k` diagonal hypermatrices is the order-`k` diagonal
hypermatrix of the Kronecker product of their diagonal vectors. -/
theorem diagonalTensor_kronecker {R : Type*} [DecidableEq V] [DecidableEq W] [MulZeroClass R]
    (k : ℕ) (d₁ : V → R) (d₂ : W → R) :
    kronecker (diagonalTensor k d₁) (diagonalTensor k d₂) =
      diagonalTensor k (kroneckerVec d₁ d₂) := by
  funext m
  by_cases hk : 0 < k
  · have hprod : (∀ j : Fin k, m j = m ⟨0, hk⟩) ↔
        (∀ j : Fin k, (m j).1 = (m ⟨0, hk⟩).1) ∧ (∀ j : Fin k, (m j).2 = (m ⟨0, hk⟩).2) := by
      simp_rw [Prod.ext_iff]; exact forall_and
    simp only [kronecker_apply, diagonalTensor_apply_of_pos hk, Function.comp_apply,
      kroneckerVec_apply, hprod]
    by_cases h₁ : ∀ j : Fin k, (m j).1 = (m ⟨0, hk⟩).1 <;>
      by_cases h₂ : ∀ j : Fin k, (m j).2 = (m ⟨0, hk⟩).2 <;> simp [h₁, h₂]
  · simp [hk]

/-- Right-distributivity of `Hypermatrix.kronecker` over subtraction. -/
theorem sub_kronecker {R : Type*} [Ring R] (A₁ A₂ : Hypermatrix k V R) (B : Hypermatrix k W R) :
    kronecker (A₁ - A₂) B = kronecker A₁ B - kronecker A₂ B := funext fun _ ↦ sub_mul _ _ _

/-- Left-distributivity of `Hypermatrix.kronecker` over subtraction. -/
theorem kronecker_sub {R : Type*} [Ring R] (A : Hypermatrix k V R) (B₁ B₂ : Hypermatrix k W R) :
    kronecker A (B₁ - B₂) = kronecker A B₁ - kronecker A B₂ := funext fun _ ↦ mul_sub _ _ _

/-- Multilinear difference expansion expressing `D₁ ⊗ D₂ - A₁ ⊗ A₂` in terms of `D₁`, `D₂`, and
the differences `D₁ - A₁` and `D₂ - A₂`. -/
theorem kronecker_sub_kronecker {R : Type*} [Ring R]
    (D₁ A₁ : Hypermatrix k V R) (D₂ A₂ : Hypermatrix k W R) :
    kronecker D₁ D₂ - kronecker A₁ A₂ =
      kronecker D₁ (D₂ - A₂) + kronecker (D₁ - A₁) D₂ - kronecker (D₁ - A₁) (D₂ - A₂) := by
  funext m; simp only [kronecker_apply, Pi.sub_apply, Pi.add_apply, mul_sub, sub_mul]; abel

end Hypermatrix

namespace Hypergraph

/-! ### Section 1: Bijection-graph Kronecker product, projection recovery, and uniformity -/

section KroneckerProdDefs

variable {V W : Type*}

/-- The *Kronecker (direct / tensor) product* `G.kroneckerProd H` of hypergraphs
`G : Hypergraph V` and `H : Hypergraph W`, with vertex set `V(G) ×ˢ V(H)` and hyperedges equal
to the graphs `Set.range (fun x : e₁ ↦ ((x : V), (φ x : W)))` of bijections `φ : e₁ ≃ e₂`
between hyperedges `e₁ ∈ E(G)` and `e₂ ∈ E(H)`. -/
def kroneckerProd (G : Hypergraph V) (H : Hypergraph W) : Hypergraph (V × W) where
  vertexSet := V(G) ×ˢ V(H)
  edgeSet := {f : Set (V × W) | ∃ e₁ ∈ E(G), ∃ e₂ ∈ E(H), ∃ φ : e₁ ≃ e₂,
    f = Set.range (fun x : e₁ ↦ ((x : V), (φ x : W)))}
  subset_vertexSet_of_mem_edgeSet' := by
    rintro _ ⟨e₁, he₁, e₂, he₂, φ, rfl⟩ _ ⟨x, rfl⟩
    exact ⟨G.mem_vertexSet_of_mem_edgeSet he₁ x.property, H.mem_vertexSet_of_mem_edgeSet he₂
        (φ x).property⟩

/-- Definitional unfolding of `Hypergraph.kroneckerProd`. -/
lemma kroneckerProd_def (G : Hypergraph V) (H : Hypergraph W) :
    G.kroneckerProd H = ⟨V(G) ×ˢ V(H), {f : Set (V × W) | ∃ e₁ ∈ E(G), ∃ e₂ ∈ E(H), ∃ φ : e₁ ≃ e₂,
      f = Set.range (fun x : e₁ ↦ ((x : V), (φ x : W)))},
      fun _ hf ↦ (G.kroneckerProd H).subset_vertexSet_of_mem_edgeSet hf⟩ := rfl

@[simp] theorem kroneckerProd_vertexSet (G : Hypergraph V) (H : Hypergraph W) :
    V(G.kroneckerProd H) = V(G) ×ˢ V(H) := rfl

@[grind =] theorem mem_kroneckerProd_vertexSet_iff {G : Hypergraph V} {H : Hypergraph W}
    {p : V × W} : p ∈ V(G.kroneckerProd H) ↔ p.1 ∈ V(G) ∧ p.2 ∈ V(H) := Iff.rfl

@[simp, grind =] theorem mem_kroneckerProd_edgeSet_iff {G : Hypergraph V} {H : Hypergraph W}
    {f : Set (V × W)} : f ∈ E(G.kroneckerProd H) ↔ ∃ e₁ ∈ E(G), ∃ e₂ ∈ E(H), ∃ φ : e₁ ≃ e₂,
      f = Set.range (fun x : e₁ ↦ ((x : V), (φ x : W))) := Iff.rfl

/-- Left Kronecker product with the empty hypergraph `⊥` is `⊥`. -/
@[simp] theorem bot_kroneckerProd (H : Hypergraph W) : (⊥ : Hypergraph V).kroneckerProd H = ⊥ := by
  ext <;> simp

/-- Right Kronecker product with the empty hypergraph `⊥` is `⊥`. -/
@[simp] theorem kroneckerProd_bot (G : Hypergraph V) : G.kroneckerProd (⊥ : Hypergraph W) = ⊥ := by
  ext <;> simp

/-- Monotonicity of `Hypergraph.kroneckerProd` with respect to `Hypergraph.IsSubhypergraph`. -/
theorem IsSubhypergraph.kroneckerProd {G₁ G₂ : Hypergraph V} {H₁ H₂ : Hypergraph W}
    (hG : G₁.IsSubhypergraph G₂) (hH : H₁.IsSubhypergraph H₂) :
    (G₁.kroneckerProd H₁).IsSubhypergraph (G₂.kroneckerProd H₂) :=
  ⟨Set.prod_mono hG.1 hH.1, fun _ ⟨e₁, he₁, e₂, he₂, φ, hf⟩ ↦ ⟨e₁, hG.2 he₁, e₂, hH.2 he₂, φ, hf⟩⟩

/-- Membership characterization for the graph of a bijection `φ : e₁ ≃ e₂`. -/
theorem mem_range_equiv_iff {e₁ : Set V} {e₂ : Set W} (φ : e₁ ≃ e₂) {p : V × W} :
    p ∈ Set.range (fun x : e₁ ↦ ((x : V), (φ x : W))) ↔
      ∃ hv : p.1 ∈ e₁, (φ ⟨p.1, hv⟩ : W) = p.2 :=
  ⟨by rintro ⟨x, rfl⟩; exact ⟨x.property, rfl⟩, fun ⟨hv, hw⟩ ↦ ⟨⟨p.1, hv⟩, Prod.ext rfl hw⟩⟩

/-- Projecting the graph of any bijection `φ : e₁ ≃ e₂` onto `V` recovers `e₁`. -/
@[simp] theorem fst_image_range_equiv {e₁ : Set V} {e₂ : Set W} (φ : e₁ ≃ e₂) :
    Prod.fst '' Set.range (fun x : e₁ ↦ ((x : V), (φ x : W))) = e₁ := by
  ext v; simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and]
  exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ x.property, fun hv ↦ ⟨⟨v, hv⟩, rfl⟩⟩

/-- Projecting the graph of any bijection `φ : e₁ ≃ e₂` onto `W` recovers `e₂`. -/
@[simp] theorem snd_image_range_equiv {e₁ : Set V} {e₂ : Set W} (φ : e₁ ≃ e₂) :
    Prod.snd '' Set.range (fun x : e₁ ↦ ((x : V), (φ x : W))) = e₂ := by
  ext w; simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and]
  exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ (φ x).property, fun hw ↦ ⟨φ.symm ⟨w, hw⟩, by simp⟩⟩

/-- **Uniqueness of bijection-graph representations**: two triples `(e₁, e₂, φ)` and
`(e₁', e₂', ψ)` generate the same graph in `Set (V × W)` iff `e₁ = e₁'`, `e₂ = e₂'`, and `φ`
agrees pointwise with `ψ`. -/
theorem range_equiv_eq_iff {e₁ e₁' : Set V} {e₂ e₂' : Set W} (φ : e₁ ≃ e₂) (ψ : e₁' ≃ e₂') :
    Set.range (fun x : e₁ ↦ ((x : V), (φ x : W))) =
      Set.range (fun x : e₁' ↦ ((x : V), (ψ x : W))) ↔
      e₁ = e₁' ∧ e₂ = e₂' ∧
        ∀ (v : V) (hv : v ∈ e₁) (hv' : v ∈ e₁'), (φ ⟨v, hv⟩ : W) = (ψ ⟨v, hv'⟩ : W) := by
  refine ⟨fun h ↦ ⟨by rw [← fst_image_range_equiv φ, h, fst_image_range_equiv ψ],
      by rw [← snd_image_range_equiv φ, h, snd_image_range_equiv ψ], fun v hv _ ↦ ?_⟩,
    fun ⟨he₁, _, hpt⟩ ↦ ?_⟩
  · have hm : (v, (φ ⟨v, hv⟩ : W)) ∈ Set.range (fun x : e₁ ↦ ((x : V), (φ x : W))) :=
      ⟨⟨v, hv⟩, rfl⟩
    rw [h, mem_range_equiv_iff] at hm; exact hm.2.symm
  · subst he₁; ext ⟨v, w⟩; rw [mem_range_equiv_iff, mem_range_equiv_iff]
    exact exists_congr fun hv ↦ by rw [hpt v hv hv]

/-- Two bijections `φ, ψ : e₁ ≃ e₂` generate the same graph iff `φ = ψ`. -/
@[simp] theorem range_equiv_eq_iff_eq {e₁ : Set V} {e₂ : Set W} (φ ψ : e₁ ≃ e₂) :
    Set.range (fun x : e₁ ↦ ((x : V), (φ x : W))) =
      Set.range (fun x : e₁ ↦ ((x : V), (ψ x : W))) ↔ φ = ψ := by
  rw [range_equiv_eq_iff]
  exact ⟨fun ⟨_, _, h⟩ ↦ Equiv.ext fun x ↦ Subtype.ext (h x.val x.property x.property),
    fun h ↦ h ▸ ⟨rfl, rfl, fun _ _ _ ↦ rfl⟩⟩

/-- Every hyperedge of `G.kroneckerProd H` projects onto a hyperedge of `G` under `Prod.fst`. -/
theorem fst_image_mem_edgeSet {G : Hypergraph V} {H : Hypergraph W} {f : Set (V × W)}
    (hf : f ∈ E(G.kroneckerProd H)) : Prod.fst '' f ∈ E(G) := by
  obtain ⟨_, he₁, _, -, φ, rfl⟩ := hf; simpa using he₁

/-- Every hyperedge of `G.kroneckerProd H` projects onto a hyperedge of `H` under `Prod.snd`. -/
theorem snd_image_mem_edgeSet {G : Hypergraph V} {H : Hypergraph W} {f : Set (V × W)}
    (hf : f ∈ E(G.kroneckerProd H)) : Prod.snd '' f ∈ E(H) := by
  obtain ⟨_, -, _, he₂, φ, rfl⟩ := hf; simpa using he₂

/-- For `e₁ ∈ E(G)` and `e₂ ∈ E(H)`, the hyperedges of `G.kroneckerProd H` projecting to `(e₁, e₂)`
are precisely the graphs of bijections `φ : e₁ ≃ e₂`. -/
theorem mem_kroneckerProd_edgeSet_and_images_iff {G : Hypergraph V} {H : Hypergraph W}
    {e₁ : Set V} {e₂ : Set W} (he₁ : e₁ ∈ E(G)) (he₂ : e₂ ∈ E(H)) {f : Set (V × W)} :
    f ∈ E(G.kroneckerProd H) ∧ Prod.fst '' f = e₁ ∧ Prod.snd '' f = e₂ ↔
      ∃ φ : e₁ ≃ e₂, f = Set.range (fun x : e₁ ↦ ((x : V), (φ x : W))) := by
  refine ⟨?_, fun ⟨φ, hφ⟩ ↦ hφ ▸
    ⟨⟨e₁, he₁, e₂, he₂, φ, rfl⟩, fst_image_range_equiv φ, snd_image_range_equiv φ⟩⟩
  rintro ⟨⟨_, _, _, _, ψ, rfl⟩, h₁, h₂⟩
  rw [fst_image_range_equiv] at h₁; rw [snd_image_range_equiv] at h₂
  subst h₁; subst h₂; exact ⟨ψ, rfl⟩

/-- Finiteness of the graph of `φ : e₁ ≃ e₂` is equivalent to finiteness of `e₁`. -/
theorem finite_range_equiv_iff {e₁ : Set V} {e₂ : Set W} (φ : e₁ ≃ e₂) :
    (Set.range (fun x : e₁ ↦ ((x : V), (φ x : W)))).Finite ↔ e₁.Finite := by
  refine ⟨fun hf ↦ fst_image_range_equiv φ ▸ hf.image Prod.fst, fun he₁ ↦ ?_⟩
  have : Finite e₁ := he₁.to_subtype; exact Set.finite_range _

/-- The natural cardinality `ncard` of the graph of `φ : e₁ ≃ e₂` equals `e₁.ncard`. -/
@[simp] theorem ncard_range_equiv {e₁ : Set V} {e₂ : Set W} (φ : e₁ ≃ e₂) :
    (Set.range (fun x : e₁ ↦ ((x : V), (φ x : W)))).ncard = e₁.ncard := by
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Nat.card_congr (Equiv.ofInjective (fun x : e₁ ↦ ((x : V), (φ x : W)))
    fun _ _ h ↦ Subtype.ext (congrArg Prod.fst h)).symm

/-- If `G` is `k`-uniform, then `G.kroneckerProd H` is `k`-uniform for every hypergraph `H`. -/
theorem IsUniform.kroneckerProd {G : Hypergraph V} {H : Hypergraph W} {k : ℕ}
    (hG : G.IsUniform k) : (G.kroneckerProd H).IsUniform k := by
  rintro _ ⟨e₁, he₁, _, -, φ, rfl⟩
  exact ⟨(finite_range_equiv_iff φ).mpr (hG.finite_of_mem he₁),
    (ncard_range_equiv φ).trans (hG.ncard_eq he₁)⟩

/-- Symmetric uniformity preservation: if `H` is `k`-uniform, then `G.kroneckerProd H` is
`k`-uniform for every hypergraph `G`. -/
theorem IsUniform.kroneckerProd_of_right {G : Hypergraph V} {H : Hypergraph W} {k : ℕ}
    (hH : H.IsUniform k) : (G.kroneckerProd H).IsUniform k := by
  rintro _ ⟨e₁, -, e₂, he₂, φ, rfl⟩
  have he₁_fin : e₁.Finite := by
    have : Finite e₂ := (hH.finite_of_mem he₂).to_subtype
    have : Finite e₁ := Finite.of_equiv e₂ φ.symm
    exact Set.toFinite e₁
  have he₁_card : e₁.ncard = k := by
    rw [← Nat.card_coe_set_eq, Nat.card_congr φ, Nat.card_coe_set_eq, hH.ncard_eq he₂]
  exact ⟨(finite_range_equiv_iff φ).mpr he₁_fin, (ncard_range_equiv φ).trans he₁_card⟩

private noncomputable def equivFinOfFiniteNcard {α : Type*} {s : Set α} {k : ℕ}
    (hs : s.Finite) (hcard : s.ncard = k) : Fin k ≃ s := by
  classical
  let _ : Fintype s := hs.fintype
  exact (Fintype.equivFinOfCardEq (by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hcard])).symm

private noncomputable def equivRangeOfNcardEq {α : Type*} {k : ℕ} (u : Fin k → α)
    (hcard : (Set.range u).ncard = k) : Fin k ≃ Set.range u := by
  classical
  let _ : Fintype (Set.range u) := (Set.finite_range u).fintype
  exact Equiv.ofBijective (Set.rangeFactorization u)
    ((Fintype.bijective_iff_surjective_and_card _).mpr ⟨Set.rangeFactorization_surjective, by
      rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hcard]⟩)

/-- **Tuple-range characterization of hyperedges in `G.kroneckerProd H`** when `G` and `H` are
`k`-uniform. -/
theorem IsUniform.mem_kroneckerProd_edgeSet_iff_range {G : Hypergraph V} {H : Hypergraph W}
    {k : ℕ} (hG : G.IsUniform k) (hH : H.IsUniform k) {f : Set (V × W)} :
    f ∈ E(G.kroneckerProd H) ↔ ∃ (u : Fin k → V) (v : Fin k → W),
      Set.range u ∈ E(G) ∧ Set.range v ∈ E(H) ∧ f = Set.range (fun i : Fin k ↦ (u i, v i)) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨e₁, he₁, e₂, he₂, φ, rfl⟩
    let α : Fin k ≃ e₁ := equivFinOfFiniteNcard (hG.finite_of_mem he₁) (hG.ncard_eq he₁)
    refine ⟨fun i ↦ (α i : V), fun i ↦ (φ (α i) : W), ?_, ?_, ?_⟩
    · convert he₁; ext x; simp only [Set.mem_range]
      exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (α i).property, fun hx ↦ ⟨α.symm ⟨x, hx⟩, by simp⟩⟩
    · convert he₂; ext y; simp only [Set.mem_range]
      exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (φ (α i)).property, fun hy ↦ ⟨α.symm (φ.symm ⟨y, hy⟩), by simp⟩⟩
    · ext p; simp only [Set.mem_range]
      exact ⟨fun ⟨x, hx⟩ ↦ ⟨α.symm x, by simpa using hx⟩, fun ⟨i, hi⟩ ↦ ⟨α i, hi⟩⟩
  · rintro ⟨u, v, hu, hv, rfl⟩
    let α : Fin k ≃ Set.range u := equivRangeOfNcardEq u (hG.ncard_eq hu)
    let β : Fin k ≃ Set.range v := equivRangeOfNcardEq v (hH.ncard_eq hv)
    have hα : ∀ i : Fin k, (α i : V) = u i := fun _ ↦ rfl
    have hβ : ∀ i : Fin k, (β i : W) = v i := fun _ ↦ rfl
    refine ⟨Set.range u, hu, Set.range v, hv, α.symm.trans β, ?_⟩
    ext p; simp only [Set.mem_range, Equiv.trans_apply]
    refine ⟨fun ⟨i, hi⟩ ↦ ⟨α i, by simp [hα, hβ, hi]⟩, fun ⟨x, hx⟩ ↦ ⟨α.symm x, ?_⟩⟩
    have hux : u (α.symm x) = (x : V) := (hα (α.symm x)).symm.trans
      (congrArg Subtype.val (α.apply_symm_apply x))
    rw [hux]; simpa [hβ] using hx

/-- **Coordinate-projection range criterion**: when `G` and `H` are `k`-uniform, the range of any
tuple `m : Fin k → V × W` is a hyperedge of `G.kroneckerProd H` iff its coordinate ranges
`Set.range (Prod.fst ∘ m)` and `Set.range (Prod.snd ∘ m)` belong to `E(G)` and `E(H)`. -/
theorem IsUniform.range_mem_kroneckerProd_edgeSet_iff {G : Hypergraph V} {H : Hypergraph W}
    {k : ℕ} (hG : G.IsUniform k) (hH : H.IsUniform k) (m : Fin k → V × W) :
    Set.range m ∈ E(G.kroneckerProd H) ↔
      Set.range (Prod.fst ∘ m) ∈ E(G) ∧ Set.range (Prod.snd ∘ m) ∈ E(H) :=
  ⟨fun hm ↦ by
      rw [Set.range_comp, Set.range_comp]
      exact ⟨fst_image_mem_edgeSet hm, snd_image_mem_edgeSet hm⟩,
    fun ⟨h₁, h₂⟩ ↦ (hG.mem_kroneckerProd_edgeSet_iff_range hH).mpr
      ⟨Prod.fst ∘ m, Prod.snd ∘ m, h₁, h₂, rfl⟩⟩

private lemma range_perm_eq_range_equiv {e₁ : Set V} {e₂ : Set W} {k : ℕ}
    (u : Fin k ≃ e₁) (v : Fin k ≃ e₂) (π : Equiv.Perm (Fin k)) :
    Set.range (fun i : Fin k ↦ ((u i : V), (v (π i) : W))) =
      Set.range (fun x : e₁ ↦ ((x : V), ((u.symm.trans (π.trans v)) x : W))) := by
  ext p; simp only [Set.mem_range, Equiv.trans_apply]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨u i, by simpa using hi⟩, fun ⟨x, hx⟩ ↦ ⟨u.symm x, by simpa using hx⟩⟩

/-- Given explicit enumerations `u : Fin k ≃ e₁` and `v : Fin k ≃ e₂` of `e₁ ∈ E(G)` and
`e₂ ∈ E(H)`, permutations `π : Equiv.Perm (Fin k)` bijectively index the hyperedges of
`G.kroneckerProd H` projecting to `(e₁, e₂)`. -/
noncomputable def kroneckerEdgeFiberEquivPerm {G : Hypergraph V} {H : Hypergraph W}
    {e₁ : Set V} {e₂ : Set W} (he₁ : e₁ ∈ E(G)) (he₂ : e₂ ∈ E(H))
    {k : ℕ} (u : Fin k ≃ e₁) (v : Fin k ≃ e₂) :
    Equiv.Perm (Fin k) ≃
      {f : Set (V × W) // f ∈ E(G.kroneckerProd H) ∧ Prod.fst '' f = e₁ ∧ Prod.snd '' f = e₂} :=
  Equiv.ofBijective
    (fun π ↦ ⟨Set.range (fun i : Fin k ↦ ((u i : V), (v (π i) : W))), by
      rw [range_perm_eq_range_equiv u v π]
      exact (mem_kroneckerProd_edgeSet_and_images_iff he₁ he₂).mpr ⟨_, rfl⟩⟩)
    (by
      refine ⟨fun π₁ π₂ h ↦ ?_, fun ⟨f, hf⟩ ↦ ?_⟩
      · have hset : Set.range (fun i : Fin k ↦ ((u i : V), (v (π₁ i) : W))) =
            Set.range (fun i : Fin k ↦ ((u i : V), (v (π₂ i) : W))) := congrArg Subtype.val h
        rw [range_perm_eq_range_equiv, range_perm_eq_range_equiv, range_equiv_eq_iff_eq] at hset
        exact Equiv.ext fun i ↦ v.injective (by simpa using Equiv.congr_fun hset (u i))
      · obtain ⟨φ, rfl⟩ := (mem_kroneckerProd_edgeSet_and_images_iff he₁ he₂).mp hf
        refine ⟨u.trans (φ.trans v.symm), Subtype.ext ?_⟩
        dsimp only; rw [range_perm_eq_range_equiv]
        exact congrArg (fun ψ : e₁ ≃ e₂ ↦ Set.range (fun x : e₁ ↦ ((x : V), (ψ x : W))))
          (Equiv.ext fun x ↦ by simp))

@[simp] theorem kroneckerEdgeFiberEquivPerm_apply_coe {G : Hypergraph V} {H : Hypergraph W}
    {e₁ : Set V} {e₂ : Set W} (he₁ : e₁ ∈ E(G)) (he₂ : e₂ ∈ E(H))
    {k : ℕ} (u : Fin k ≃ e₁) (v : Fin k ≃ e₂) (π : Equiv.Perm (Fin k)) :
    (kroneckerEdgeFiberEquivPerm he₁ he₂ u v π : Set (V × W)) =
      Set.range (fun i : Fin k ↦ ((u i : V), (v (π i) : W))) := rfl

private lemma natCard_perm_fin (k : ℕ) : Nat.card (Equiv.Perm (Fin k)) = k.factorial := by
  classical rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]

/-- Given `u : Fin k ≃ e₁` and `v : Fin k ≃ e₂` for `e₁ ∈ E(G)` and `e₂ ∈ E(H)`, the fiber of
hyperedges in `E(G.kroneckerProd H)` projecting to `(e₁, e₂)` has cardinality `k!`. -/
theorem ncard_kroneckerEdgeFiber {G : Hypergraph V} {H : Hypergraph W}
    {e₁ : Set V} {e₂ : Set W} (he₁ : e₁ ∈ E(G)) (he₂ : e₂ ∈ E(H))
    {k : ℕ} (u : Fin k ≃ e₁) (v : Fin k ≃ e₂) :
    {f : Set (V × W) |
      f ∈ E(G.kroneckerProd H) ∧ Prod.fst '' f = e₁ ∧ Prod.snd '' f = e₂}.ncard = k.factorial := by
  rw [← Nat.card_coe_set_eq]
  exact (Nat.card_congr (kroneckerEdgeFiberEquivPerm he₁ he₂ u v).symm).trans (natCard_perm_fin k)

end KroneckerProdDefs

/-! ### Section 2: Algebraic isomorphisms, order, size, degree, and regularity -/

section IsosAndInvariants

variable {U V W V₁ V₂ W₁ W₂ : Type*}

private theorem iso_map_edge_of_equiv {A : Hypergraph V} {B : Hypergraph W} (e : V(A) ≃ V(B))
    (s : Set V) (t : Set W) (ht : t ⊆ V(B)) (hiff : ∀ b : V(B), b.val ∈ t ↔ (e.symm b).val ∈ s) :
    mapSet e s = t := by
  ext w; simp only [mapSet_def, Set.mem_image, Set.mem_preimage]
  exact ⟨fun ⟨_, ⟨a, ha, h1⟩, h2⟩ ↦ h2 ▸ h1 ▸ (hiff (e a)).mpr (by simpa using ha),
    fun hw ↦ ⟨⟨w, ht hw⟩, ⟨e.symm ⟨w, ht hw⟩, (hiff ⟨w, ht hw⟩).mp hw, e.apply_symm_apply _⟩, rfl⟩⟩

private theorem kroneckerProdComm_map_edge {G : Hypergraph V} {H : Hypergraph W}
    (eEquiv : V(G.kroneckerProd H) ≃ V(H.kroneckerProd G))
    (hsymm : ∀ q : V(H.kroneckerProd G), (eEquiv.symm q : V × W) = q.val.swap)
    (f : Set (V × W)) (hf : f ∈ E(G.kroneckerProd H)) :
    mapSet eEquiv f ∈ E(H.kroneckerProd G) := by
  obtain ⟨e₁, he₁, e₂, he₂, φ, rfl⟩ := hf
  have hmem : Set.range (fun y : e₂ ↦ ((y : W), (φ.symm y : V))) ∈ E(H.kroneckerProd G) :=
    ⟨e₂, he₂, e₁, he₁, φ.symm, rfl⟩
  suffices mapSet eEquiv (Set.range (fun x : e₁ ↦ ((x : V), (φ x : W)))) =
      Set.range (fun y : e₂ ↦ ((y : W), (φ.symm y : V))) from this ▸ hmem
  refine iso_map_edge_of_equiv eEquiv _ _
    ((H.kroneckerProd G).subset_vertexSet_of_mem_edgeSet hmem) fun ⟨⟨w, v⟩, hq⟩ ↦ ?_
  rw [hsymm ⟨(w, v), hq⟩, mem_range_equiv_iff, mem_range_equiv_iff]; dsimp only [Prod.swap]
  exact ⟨fun ⟨hw, hv⟩ ↦ ⟨hv ▸ (φ.symm ⟨w, hw⟩).property, by subst hv; simp⟩,
    fun ⟨hv, hw⟩ ↦ ⟨hw ▸ (φ ⟨v, hv⟩).property, by subst hw; simp⟩⟩

/-- Canonical commutativity isomorphism `(G.kroneckerProd H).Iso (H.kroneckerProd G)`. -/
def kroneckerProdComm (G : Hypergraph V) (H : Hypergraph W) :
    (G.kroneckerProd H).Iso (H.kroneckerProd G) :=
  Iso.ofBijectiveEdges
    ⟨fun p ↦ ⟨p.val.swap, p.property.2, p.property.1⟩, fun q ↦ ⟨q.val.swap, q.property.2,
        q.property.1⟩,
      fun ⟨⟨_, _⟩, _⟩ ↦ rfl, fun ⟨⟨_, _⟩, _⟩ ↦ rfl⟩
    (by exact kroneckerProdComm_map_edge _ fun _ ↦ rfl)
    (by exact kroneckerProdComm_map_edge _ fun _ ↦ rfl)

@[simp] theorem kroneckerProdComm_apply (G : Hypergraph V) (H : Hypergraph W)
    (p : V(G.kroneckerProd H)) : (kroneckerProdComm G H).apply p = p.val.swap := rfl

@[simp] theorem kroneckerProdComm_symm_apply (G : Hypergraph V) (H : Hypergraph W)
    (q : V(H.kroneckerProd G)) : (kroneckerProdComm G H).symm.apply q = q.val.swap := rfl

private def rangeGraphEquiv {e₁ : Set V} {e₂ : Set W} (φ : e₁ ≃ e₂) :
    e₁ ≃ Set.range (fun x : e₁ ↦ ((x : V), (φ x : W))) where
  toFun x := ⟨((x : V), (φ x : W)), ⟨x, rfl⟩⟩
  invFun p := ⟨p.val.1, (mem_range_equiv_iff φ).mp p.property |>.fst⟩
  left_inv _ := rfl
  right_inv p := Subtype.ext (Prod.ext rfl ((mem_range_equiv_iff φ).mp p.property).2)

/-- Canonical associativity isomorphism
`((G.kroneckerProd H).kroneckerProd K).Iso (G.kroneckerProd (H.kroneckerProd K))`. -/
def kroneckerProdAssoc (G : Hypergraph U) (H : Hypergraph V) (K : Hypergraph W) :
    ((G.kroneckerProd H).kroneckerProd K).Iso (G.kroneckerProd (H.kroneckerProd K)) :=
  Iso.ofBijectiveEdges
    ⟨fun p ↦ ⟨(p.val.1.1, (p.val.1.2, p.val.2)), p.property.1.1, p.property.1.2, p.property.2⟩,
      fun q ↦ ⟨((q.val.1, q.val.2.1), q.val.2.2), ⟨q.property.1, q.property.2.1⟩, q.property.2.2⟩,
      fun ⟨⟨⟨_, _⟩, _⟩, _⟩ ↦ rfl, fun ⟨⟨_, ⟨_, _⟩⟩, _⟩ ↦ rfl⟩
    (by
      rintro _ ⟨_, ⟨e₁, he₁, e₂, he₂, φ, rfl⟩, e₃, he₃, ψ, rfl⟩
      let g₁₂ := rangeGraphEquiv φ
      let χ : e₂ ≃ e₃ := φ.symm.trans (g₁₂.trans ψ)
      let f₂₃ : Set (V × W) := Set.range (fun y : e₂ ↦ ((y : V), (χ y : W)))
      let θ : e₁ ≃ f₂₃ := φ.trans (rangeGraphEquiv χ)
      have hmem : Set.range (fun x : e₁ ↦ ((x : U), (θ x : V × W))) ∈
          E(G.kroneckerProd (H.kroneckerProd K)) :=
        ⟨e₁, he₁, f₂₃, ⟨e₂, he₂, e₃, he₃, χ, rfl⟩, θ, rfl⟩
      suffices mapSet _ _ = Set.range (fun x : e₁ ↦ ((x : U), (θ x : V × W))) from this ▸ hmem
      refine iso_map_edge_of_equiv _ _ _
        ((G.kroneckerProd (H.kroneckerProd K)).subset_vertexSet_of_mem_edgeSet hmem)
        fun ⟨⟨u, v, w⟩, _⟩ ↦ ?_
      change (u, (v, w)) ∈ Set.range (fun x : e₁ ↦ ((x : U), (θ x : V × W))) ↔
        ((u, v), w) ∈ Set.range (fun p : Set.range (fun x : e₁ ↦ ((x : U), (φ x : V))) ↦
          ((p : U × V), (ψ p : W)))
      rw [mem_range_equiv_iff θ, mem_range_equiv_iff ψ]
      refine ⟨fun ⟨hu, hvw⟩ ↦ ?_, fun ⟨hp, hw⟩ ↦ ?_⟩
      · have hv : (φ ⟨u, hu⟩ : V) = v := congrArg Prod.fst hvw
        have hw : (χ (φ ⟨u, hu⟩) : W) = w := congrArg Prod.snd hvw
        have hp : (u, v) ∈ Set.range (fun x : e₁ ↦ ((x : U), (φ x : V))) :=
          ⟨⟨u, hu⟩, Prod.ext rfl hv⟩
        have hgeq : g₁₂ ⟨u, hu⟩ = ⟨(u, v), hp⟩ := Subtype.ext (Prod.ext rfl hv)
        exact ⟨hp, by simpa [χ, Equiv.trans_apply, hgeq] using hw⟩
      · obtain ⟨hu, hv⟩ := (mem_range_equiv_iff φ).mp hp
        have hgeq : g₁₂ ⟨u, hu⟩ = ⟨(u, v), hp⟩ := Subtype.ext (Prod.ext rfl hv)
        have hθ : (θ ⟨u, hu⟩ : V × W) = ((φ ⟨u, hu⟩ : V), (χ (φ ⟨u, hu⟩) : W)) := rfl
        exact ⟨hu, hθ.trans (Prod.ext hv (by simpa [χ, Equiv.trans_apply, hgeq] using hw))⟩)
    (by
      rintro _ ⟨e₁, he₁, _, ⟨e₂, he₂, e₃, he₃, χ, rfl⟩, ψ, rfl⟩
      let g₂₃ := rangeGraphEquiv χ
      let φ : e₁ ≃ e₂ := ψ.trans g₂₃.symm
      let f₁₂ : Set (U × V) := Set.range (fun x : e₁ ↦ ((x : U), (φ x : V)))
      let θ : f₁₂ ≃ e₃ := (rangeGraphEquiv φ).symm.trans (φ.trans χ)
      have hmem : Set.range (fun p : f₁₂ ↦ ((p : U × V), (θ p : W))) ∈
          E((G.kroneckerProd H).kroneckerProd K) :=
        ⟨f₁₂, ⟨e₁, he₁, e₂, he₂, φ, rfl⟩, e₃, he₃, θ, rfl⟩
      suffices mapSet _ _ = Set.range (fun p : f₁₂ ↦ ((p : U × V), (θ p : W))) from this ▸ hmem
      refine iso_map_edge_of_equiv _ _ _
        (((G.kroneckerProd H).kroneckerProd K).subset_vertexSet_of_mem_edgeSet hmem)
        fun ⟨⟨⟨u, v⟩, w⟩, _⟩ ↦ ?_
      change ((u, v), w) ∈ Set.range (fun p : f₁₂ ↦ ((p : U × V), (θ p : W))) ↔
        (u, (v, w)) ∈ Set.range (fun x : e₁ ↦ ((x : U), (ψ x : V × W)))
      rw [mem_range_equiv_iff θ, mem_range_equiv_iff ψ]
      refine ⟨fun ⟨hp, hw⟩ ↦ ?_, fun ⟨hu, hvw⟩ ↦ ?_⟩
      · obtain ⟨hu, hv⟩ := (mem_range_equiv_iff φ).mp hp
        have hg : g₂₃ (φ ⟨u, hu⟩) = ψ ⟨u, hu⟩ := by simp [φ]
        have hψ : (ψ ⟨u, hu⟩ : V × W) = (v, (χ (φ ⟨u, hu⟩) : W)) := by
          simpa [g₂₃, rangeGraphEquiv, hv] using congrArg Subtype.val hg.symm
        exact ⟨hu, hψ.trans (Prod.ext rfl hw)⟩
      · have hψ₁ : (φ ⟨u, hu⟩ : V) = v := by
          simpa [φ, g₂₃, rangeGraphEquiv] using congrArg Prod.fst hvw
        have hg : g₂₃ (φ ⟨u, hu⟩) = ψ ⟨u, hu⟩ := by simp [φ]
        exact ⟨⟨⟨u, hu⟩, Prod.ext rfl hψ₁⟩,
          (congrArg Prod.snd (congrArg Subtype.val hg)).trans (congrArg Prod.snd hvw)⟩)

@[simp] theorem kroneckerProdAssoc_apply (G : Hypergraph U) (H : Hypergraph V) (K : Hypergraph W)
    (p : V((G.kroneckerProd H).kroneckerProd K)) :
    (kroneckerProdAssoc G H K).apply p = (p.val.1.1, (p.val.1.2, p.val.2)) := rfl

@[simp] theorem kroneckerProdAssoc_symm_apply (G : Hypergraph U) (H : Hypergraph V)
    (K : Hypergraph W) (q : V(G.kroneckerProd (H.kroneckerProd K))) :
    (kroneckerProdAssoc G H K).symm.apply q = ((q.val.1, q.val.2.1), q.val.2.2) := rfl

private def isoSubsetEquiv {G₁ : Hypergraph V₁} {G₂ : Hypergraph V₂} (φ : G₁.Iso G₂)
    {e : Set V₁} (he : e ⊆ V(G₁)) : e ≃ φ.mapSet e where
  toFun x := ⟨(φ.toEquiv ⟨x.val, he x.property⟩ : V₂), φ.apply_mem_mapSet_iff.mpr x.property⟩
  invFun y := ⟨(φ.toEquiv.symm ⟨y.val, (φ.mem_mapSet_iff.mp y.property).1⟩ : V₁),
    (φ.mem_mapSet_iff.mp y.property).2⟩
  left_inv _ := Subtype.ext (by simp)
  right_inv _ := Subtype.ext (by simp)

private theorem kroneckerProdCongr_map_edge {G₁ : Hypergraph V₁} {G₂ : Hypergraph V₂}
    {H₁ : Hypergraph W₁} {H₂ : Hypergraph W₂} (φ : G₁.Iso G₂) (ψ : H₁.Iso H₂)
    (eEquiv : V(G₁.kroneckerProd H₁) ≃ V(G₂.kroneckerProd H₂))
    (hsymm : ∀ q : V(G₂.kroneckerProd H₂), (eEquiv.symm q : V₁ × W₁) =
      ((φ.toEquiv.symm ⟨q.val.1, q.property.1⟩ : V₁),
          (ψ.toEquiv.symm ⟨q.val.2, q.property.2⟩ : W₁)))
    (f : Set (V₁ × W₁)) (hf : f ∈ E(G₁.kroneckerProd H₁)) :
    mapSet eEquiv f ∈ E(G₂.kroneckerProd H₂) := by
  obtain ⟨e₁, he₁, e₂, he₂, α, rfl⟩ := hf
  have hsub₁ := G₁.subset_vertexSet_of_mem_edgeSet he₁
  have hsub₂ := H₁.subset_vertexSet_of_mem_edgeSet he₂
  let β : φ.mapSet e₁ ≃ ψ.mapSet e₂ :=
    (isoSubsetEquiv φ hsub₁).symm.trans (α.trans (isoSubsetEquiv ψ hsub₂))
  have hmem : Set.range (fun x : φ.mapSet e₁ ↦ ((x : V₂), (β x : W₂))) ∈
      E(G₂.kroneckerProd H₂) :=
    ⟨φ.mapSet e₁, φ.mapSet_mem_edgeSet he₁, ψ.mapSet e₂, ψ.mapSet_mem_edgeSet he₂, β, rfl⟩
  suffices mapSet eEquiv (Set.range (fun x : e₁ ↦ ((x : V₁), (α x : W₁)))) =
      Set.range (fun x : φ.mapSet e₁ ↦ ((x : V₂), (β x : W₂))) from this ▸ hmem
  refine iso_map_edge_of_equiv eEquiv _ _
    ((G₂.kroneckerProd H₂).subset_vertexSet_of_mem_edgeSet hmem)
    fun ⟨⟨v₂, w₂⟩, hv₂, hw₂⟩ ↦ ?_
  rw [hsymm ⟨(v₂, w₂), hv₂, hw₂⟩, mem_range_equiv_iff, mem_range_equiv_iff]; dsimp only
  refine ⟨fun ⟨hv, hw⟩ ↦ ?_, fun ⟨hv₁, hw₁⟩ ↦ ?_⟩
  · have hv₁ : (φ.toEquiv.symm ⟨v₂, hv₂⟩ : V₁) ∈ e₁ := (φ.mem_mapSet_iff.mp hv).2
    have hsub : (⟨w₂, hw₂⟩ : V(H₂)) =
        ψ.toEquiv ⟨(α ⟨(φ.toEquiv.symm ⟨v₂, hv₂⟩ : V₁), hv₁⟩ : W₁), hsub₂ (α _).property⟩ :=
      Subtype.ext hw.symm
    exact ⟨hv₁, congrArg Subtype.val (ψ.toEquiv.symm_apply_eq.mpr hsub).symm⟩
  · refine ⟨φ.mem_mapSet_iff.mpr ⟨hv₂, hv₁⟩, ?_⟩
    have hsub : ⟨(α ⟨(φ.toEquiv.symm ⟨v₂, hv₂⟩ : V₁), hv₁⟩ : W₁), hsub₂ (α _).property⟩ =
        ψ.toEquiv.symm ⟨w₂, hw₂⟩ := Subtype.ext hw₁
    have hval := congrArg (fun z ↦ (ψ.toEquiv z : W₂)) hsub
    simp only [Equiv.apply_symm_apply] at hval; exact hval

/-- Functorial congruence isomorphism `(G₁.kroneckerProd H₁).Iso (G₂.kroneckerProd H₂)` induced by
`φ : G₁.Iso G₂` and `ψ : H₁.Iso H₂`. -/
def Iso.kroneckerProdCongr {G₁ : Hypergraph V₁} {G₂ : Hypergraph V₂}
    {H₁ : Hypergraph W₁} {H₂ : Hypergraph W₂} (φ : G₁.Iso G₂) (ψ : H₁.Iso H₂) :
    (G₁.kroneckerProd H₁).Iso (G₂.kroneckerProd H₂) :=
  Iso.ofBijectiveEdges
    ⟨fun p ↦ ⟨((φ.toEquiv ⟨p.val.1, p.property.1⟩ : V₂), (ψ.toEquiv ⟨p.val.2, p.property.2⟩ : W₂)),
        (φ.toEquiv ⟨p.val.1, p.property.1⟩).property, (ψ.toEquiv ⟨p.val.2, p.property.2⟩).property⟩,
      fun q ↦ ⟨((φ.toEquiv.symm ⟨q.val.1, q.property.1⟩ : V₁),
          (ψ.toEquiv.symm ⟨q.val.2, q.property.2⟩ : W₁)),
        (φ.toEquiv.symm ⟨q.val.1, q.property.1⟩).property,
            (ψ.toEquiv.symm ⟨q.val.2, q.property.2⟩).property⟩,
      fun ⟨⟨_, _⟩, _, _⟩ ↦ by ext <;> simp, fun ⟨⟨_, _⟩, _, _⟩ ↦ by ext <;> simp⟩
    (by exact kroneckerProdCongr_map_edge φ ψ _ fun _ ↦ rfl)
    (by exact kroneckerProdCongr_map_edge φ.symm ψ.symm _ fun _ ↦ rfl)

@[simp] theorem Iso.kroneckerProdCongr_apply {G₁ : Hypergraph V₁} {G₂ : Hypergraph V₂}
    {H₁ : Hypergraph W₁} {H₂ : Hypergraph W₂} (φ : G₁.Iso G₂) (ψ : H₁.Iso H₂)
    (p : V(G₁.kroneckerProd H₁)) : (φ.kroneckerProdCongr ψ).apply p =
      (φ.apply ⟨p.val.1, p.property.1⟩, ψ.apply ⟨p.val.2, p.property.2⟩) := rfl

@[simp] theorem Iso.kroneckerProdCongr_symm_apply {G₁ : Hypergraph V₁} {G₂ : Hypergraph V₂}
    {H₁ : Hypergraph W₁} {H₂ : Hypergraph W₂} (φ : G₁.Iso G₂) (ψ : H₁.Iso H₂)
    (q : V(G₂.kroneckerProd H₂)) : (φ.kroneckerProdCongr ψ).symm.apply q =
      (φ.symm.apply ⟨q.val.1, q.property.1⟩, ψ.symm.apply ⟨q.val.2, q.property.2⟩) := rfl

/-- The vertex order of `G.kroneckerProd H` equals `G.order * H.order`. -/
@[simp] theorem kroneckerProd_order (G : Hypergraph V) (H : Hypergraph W) :
    (G.kroneckerProd H).order = G.order * H.order := by
  rw [order_def, order_def, order_def, kroneckerProd_vertexSet, Set.ncard_prod]

/-- Finiteness of vertex sets is preserved under `Hypergraph.kroneckerProd`. -/
theorem finite_kroneckerProd_vertexSet {G : Hypergraph V} {H : Hypergraph W}
    (hVG : V(G).Finite) (hVH : V(H).Finite) : V(G.kroneckerProd H).Finite := hVG.prod hVH

/-- When `V(G)` and `V(H)` are finite, `E(G.kroneckerProd H)` is finite. -/
theorem finite_kroneckerProd_edgeSet {G : Hypergraph V} {H : Hypergraph W}
    (hVG : V(G).Finite) (hVH : V(H).Finite) : E(G.kroneckerProd H).Finite :=
  (G.kroneckerProd H).finite_edgeSet_of_finite_vertexSet (finite_kroneckerProd_vertexSet hVG hVH)

/-- Canonical bijection `E(G) × E(H) × Equiv.Perm (Fin k) ≃ E(G.kroneckerProd H)` for `k`-uniform
hypergraphs `G` and `H`. -/
noncomputable def IsUniform.kroneckerProdEdgeEquiv {G : Hypergraph V} {H : Hypergraph W} {k : ℕ}
    (hG : G.IsUniform k) (hH : H.IsUniform k) :
    (E(G) × E(H) × Equiv.Perm (Fin k)) ≃ E(G.kroneckerProd H) := by
  classical
  let u : ∀ e₁ : E(G), Fin k ≃ (e₁ : Set V) := fun e₁ ↦
    let _ : Fintype (e₁ : Set V) := (hG.finite_of_mem e₁.property).fintype
    (Fintype.equivFinOfCardEq (by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hG.ncard_eq e₁.property])).symm
  let v : ∀ e₂ : E(H), Fin k ≃ (e₂ : Set W) := fun e₂ ↦
    let _ : Fintype (e₂ : Set W) := (hH.finite_of_mem e₂.property).fintype
    (Fintype.equivFinOfCardEq (by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hH.ncard_eq e₂.property])).symm
  exact Equiv.ofBijective
    (fun t ↦ ⟨(kroneckerEdgeFiberEquivPerm t.1.property t.2.1.property (u t.1)
        (v t.2.1) t.2.2 : Set (V × W)),
      (kroneckerEdgeFiberEquivPerm t.1.property t.2.1.property (u t.1) (v t.2.1) t.2.2).property.1⟩)
    (by
      refine ⟨fun ⟨e₁, e₂, π₁⟩ ⟨e₁', e₂', π₂⟩ h ↦ ?_, fun ⟨f, hf⟩ ↦ ?_⟩
      · have hval := congrArg Subtype.val h
        have hf₁ := (kroneckerEdgeFiberEquivPerm e₁.property e₂.property (u e₁) (v e₂) π₁).property
        have hf₂ := (kroneckerEdgeFiberEquivPerm e₁'.property e₂'.property (u e₁')
            (v e₂') π₂).property
        have he₁ : e₁ = e₁' := Subtype.ext (hf₁.2.1.symm.trans (hval ▸ hf₂.2.1))
        have he₂ : e₂ = e₂' := Subtype.ext (hf₁.2.2.symm.trans (hval ▸ hf₂.2.2))
        subst he₁; subst he₂
        exact Prod.ext rfl (Prod.ext rfl
          ((kroneckerEdgeFiberEquivPerm e₁.property e₂.property (u e₁) (v e₂)).injective
              (Subtype.ext hval)))
      · obtain ⟨e₁, he₁, e₂, he₂, φ, rfl⟩ := hf
        let f₀ := Set.range (fun x : e₁ ↦ ((x : V), (φ x : W)))
        have hfib := (mem_kroneckerProd_edgeSet_and_images_iff he₁ he₂).mpr ⟨φ, rfl⟩
        let π :=
          (kroneckerEdgeFiberEquivPerm he₁ he₂ (u ⟨e₁, he₁⟩) (v ⟨e₂, he₂⟩)).symm ⟨f₀, hfib⟩
        refine ⟨(⟨e₁, he₁⟩, ⟨e₂, he₂⟩, π), Subtype.ext ?_⟩; dsimp only
        exact congrArg Subtype.val
          ((kroneckerEdgeFiberEquivPerm he₁ he₂ (u ⟨e₁, he₁⟩) (v ⟨e₂, he₂⟩)).apply_symm_apply
            ⟨f₀, hfib⟩))

/-- **Hyperedge count of the Kronecker product**: for `k`-uniform hypergraphs `G` and `H` (for all
`k : ℕ`, including `k = 0`), `(G.kroneckerProd H).size = G.size * H.size * k.factorial`. -/
theorem IsUniform.kroneckerProd_size {G : Hypergraph V} {H : Hypergraph W} {k : ℕ}
    (hG : G.IsUniform k) (hH : H.IsUniform k) :
    (G.kroneckerProd H).size = G.size * H.size * k.factorial := by
  rw [size_def, size_def, size_def, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq,
    ← Nat.card_coe_set_eq, Nat.card_congr (hG.kroneckerProdEdgeEquiv hH).symm,
    Nat.card_prod, Nat.card_prod, natCard_perm_fin, mul_assoc]

private lemma degree_eq_zero_of_isUniform_zero {α : Type*} {K : Hypergraph α}
    (hK : K.IsUniform 0) (x : α) : K.degree x = 0 := by
  rw [degree_def]
  have hemp : K.incEdges x = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun e he ↦ by
    obtain ⟨heE, hx⟩ := mem_incEdges_iff.mp he
    have h0 : e = ∅ := (Set.ncard_eq_zero (hK.finite_of_mem heE)).mp (hK.ncard_eq heE)
    exact Set.notMem_empty x (h0 ▸ hx)
  rw [hemp, Set.ncard_empty]

private noncomputable def extendSdiffEquiv {e₁ : Set V} {e₂ : Set W} {v : V} {w : W}
    (hv : v ∈ e₁) (hw : w ∈ e₂) (ψ : (e₁ \ {v} : Set V) ≃ (e₂ \ {w} : Set W)) : e₁ ≃ e₂ := by
  classical
  exact
    { toFun := fun x ↦ if hx : (x : V) =
        v then ⟨w, hw⟩ else ⟨(ψ ⟨x.val, x.property, hx⟩ : W), (ψ _).property.1⟩
      invFun := fun y ↦
        if hy : (y : W) =
            w then ⟨v, hv⟩ else ⟨(ψ.symm ⟨y.val, y.property, hy⟩ : V), (ψ.symm _).property.1⟩
      left_inv := fun x ↦ by
        by_cases hx : (x : V) = v
        · simp only [hx, ↓reduceDIte]; exact Subtype.ext hx.symm
        · have hne : (ψ ⟨x.val, x.property, hx⟩ : W) ≠ w :=
            (ψ ⟨x.val, x.property, hx⟩).property.2; simp [hx, hne]
      right_inv := fun y ↦ by
        by_cases hy : (y : W) = w
        · simp only [hy, ↓reduceDIte]; exact Subtype.ext hy.symm
        · have hne : (ψ.symm ⟨y.val, y.property, hy⟩ : V) ≠ v :=
            (ψ.symm ⟨y.val, y.property, hy⟩).property.2
          simp [hy, hne] }

private def restrictSdiffEquiv {e₁ : Set V} {e₂ : Set W} {v : V} {w : W}
    (hv : v ∈ e₁) (φ : e₁ ≃ e₂) (hφ : (φ ⟨v, hv⟩ : W) = w) :
    (e₁ \ {v} : Set V) ≃ (e₂ \ {w} : Set W) where
  toFun x := ⟨(φ ⟨x.val, x.property.1⟩ : W), (φ _).property, fun h ↦
    x.property.2 (congrArg Subtype.val (φ.injective (Subtype.ext (h.trans hφ.symm))))⟩
  invFun y := ⟨(φ.symm ⟨y.val, y.property.1⟩ : V), (φ.symm _).property, fun h ↦ by
    have hv' : φ.symm ⟨y.val, y.property.1⟩ = ⟨v, hv⟩ := Subtype.ext h
    have hyw : (y : W) = (φ ⟨v, hv⟩ : W) := by simpa using congrArg (fun z ↦ (φ z : W)) hv'
    exact y.property.2 (hyw.trans hφ)⟩
  left_inv _ := Subtype.ext (by simp)
  right_inv _ := Subtype.ext (by simp)

/-- **Vertex degree of the Kronecker product**: for `k`-uniform hypergraphs `G` and `H` (for all
`k : ℕ`, including `k = 0`) and all `v : V`, `w : W`,
`(G.kroneckerProd H).degree (v, w) = (k - 1).factorial * G.degree v * H.degree w`. -/
theorem IsUniform.kroneckerProd_degree {G : Hypergraph V} {H : Hypergraph W} {k : ℕ}
    (hG : G.IsUniform k) (hH : H.IsUniform k) (v : V) (w : W) :
    (G.kroneckerProd H).degree (v, w) = (k - 1).factorial * G.degree v * H.degree w := by
  classical
  rcases k with _ | m
  · rw [degree_eq_zero_of_isUniform_zero hH.kroneckerProd_of_right (v, w),
      degree_eq_zero_of_isUniform_zero hG v, mul_zero, zero_mul]
  · simp only [Nat.add_sub_cancel]
    let u : ∀ e₁ : G.incEdges v, Fin m ≃ ((e₁ : Set V) \ {v} : Set V) := fun e₁ ↦
      equivFinOfFiniteNcard ((hG.finite_of_mem e₁.property.1).sdiff)
        (by rw [Set.ncard_sdiff_singleton_of_mem e₁.property.2, hG.ncard_eq e₁.property.1]; omega)
    let z : ∀ e₂ : H.incEdges w, Fin m ≃ ((e₂ : Set W) \ {w} : Set W) := fun e₂ ↦
      equivFinOfFiniteNcard ((hH.finite_of_mem e₂.property.1).sdiff)
        (by rw [Set.ncard_sdiff_singleton_of_mem e₂.property.2, hH.ncard_eq e₂.property.1]; omega)
    let E_bij : (G.incEdges v × H.incEdges w × Equiv.Perm (Fin m)) ≃
        (G.kroneckerProd H).incEdges (v, w) :=
      Equiv.ofBijective
        (fun ⟨e₁, e₂, π⟩ ↦
          let φ := extendSdiffEquiv e₁.property.2 e₂.property.2 ((u e₁).symm.trans (π.trans (z e₂)))
          ⟨Set.range (fun x : (e₁ : Set V) ↦ ((x : V), (φ x : W))),
            mem_incEdges_iff.mpr ⟨⟨e₁.val, e₁.property.1, e₂.val, e₂.property.1, φ, rfl⟩,
              (mem_range_equiv_iff φ).mpr ⟨e₁.property.2, by simp [φ, extendSdiffEquiv]⟩⟩⟩)
        ⟨fun ⟨e₁, e₂, π₁⟩ ⟨e₁', e₂', π₂⟩ h ↦ by
          have hset := congrArg Subtype.val h
          have he₁ : e₁ = e₁' := Subtype.ext
            (by simpa only [fst_image_range_equiv] using congrArg (Prod.fst '' ·) hset)
          have he₂ : e₂ = e₂' := Subtype.ext
            (by simpa only [snd_image_range_equiv] using congrArg (Prod.snd '' ·) hset)
          subst he₁; subst he₂; rw [range_equiv_eq_iff_eq] at hset
          refine Prod.ext rfl (Prod.ext rfl (Equiv.ext fun i ↦ (z e₂).injective ?_))
          have hne : ((u e₁ i : ((e₁ : Set V) \ {v} : Set V)) : V) ≠ v := (u e₁ i).property.2
          have hval := congrArg Subtype.val
            (Equiv.congr_fun hset ⟨(u e₁ i : V), (u e₁ i).property.1⟩)
          simp only [extendSdiffEquiv, Equiv.coe_fn_mk, hne, ↓reduceDIte,
            Equiv.trans_apply] at hval
          have hux : (u e₁).symm ⟨(u e₁ i : V), (u e₁ i).property.1, hne⟩ = i :=
            (u e₁).symm_apply_eq.mpr rfl
          rw [hux] at hval; exact Subtype.ext hval,
         fun ⟨f, hinc⟩ ↦ by
          obtain ⟨⟨e₁, he₁, e₂, he₂, φ, rfl⟩, hvw⟩ := mem_incEdges_iff.mp hinc
          obtain ⟨hv, hw_eq⟩ := (mem_range_equiv_iff φ).mp hvw; dsimp only at hv hw_eq
          have hw : w ∈ e₂ := hw_eq ▸ (φ ⟨v, hv⟩).property
          let e₁' : G.incEdges v := ⟨e₁, mem_incEdges_iff.mpr ⟨he₁, hv⟩⟩
          let e₂' : H.incEdges w := ⟨e₂, mem_incEdges_iff.mpr ⟨he₂, hw⟩⟩
          let ψ := restrictSdiffEquiv hv φ hw_eq
          let π : Equiv.Perm (Fin m) := (u e₁').trans (ψ.trans (z e₂').symm)
          refine ⟨(e₁', e₂', π), Subtype.ext ?_⟩; dsimp only; rw [range_equiv_eq_iff_eq]
          refine Equiv.ext fun x ↦ Subtype.ext ?_
          by_cases hx : (x : V) = v
          · have hxv : x = ⟨v, hv⟩ := Subtype.ext hx; subst hxv; simp [extendSdiffEquiv, hw_eq]
          · simp [extendSdiffEquiv, hx, π, ψ, restrictSdiffEquiv]⟩
    rw [degree_def, degree_def, degree_def, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq,
      ← Nat.card_coe_set_eq, Nat.card_congr E_bij.symm, Nat.card_prod, Nat.card_prod,
      natCard_perm_fin]
    ring

private lemma factorial_sub_one_eq_one_of_le_two {k : ℕ} (hk : k ≤ 2) : (k - 1).factorial = 1 :=
  Nat.factorial_eq_one.mpr (by omega)

/-- For `k ≤ 2`, the vertex degree in `G.kroneckerProd H` simplifies to
`G.degree v * H.degree w`. -/
theorem IsUniform.kroneckerProd_degree_of_le_two {G : Hypergraph V} {H : Hypergraph W} {k : ℕ}
    (hk : k ≤ 2) (hG : G.IsUniform k) (hH : H.IsUniform k) (v : V) (w : W) :
    (G.kroneckerProd H).degree (v, w) = G.degree v * H.degree w := by
  rw [hG.kroneckerProd_degree hH v w, factorial_sub_one_eq_one_of_le_two hk, one_mul]

/-- If `G` and `H` are `k`-uniform and regular of degrees `d₁` and `d₂`, then `G.kroneckerProd H`
is regular of degree `(k - 1).factorial * d₁ * d₂`. -/
theorem IsRegularOfDegree.kroneckerProd {G : Hypergraph V} {H : Hypergraph W} {k d₁ d₂ : ℕ}
    (hG : G.IsUniform k) (hH : H.IsUniform k)
    (hd₁ : G.IsRegularOfDegree d₁) (hd₂ : H.IsRegularOfDegree d₂) :
    (G.kroneckerProd H).IsRegularOfDegree ((k - 1).factorial * d₁ * d₂) := by
  rintro ⟨v, w⟩ ⟨hv, hw⟩; rw [hG.kroneckerProd_degree hH v w, hd₁ v hv, hd₂ w hw]

/-- For `k ≤ 2`, the Kronecker product of a `d₁`-regular `k`-uniform hypergraph and a `d₂`-regular
`k`-uniform hypergraph is `(d₁ * d₂)`-regular. -/
theorem IsRegularOfDegree.kroneckerProd_of_le_two {G : Hypergraph V} {H : Hypergraph W}
    {k d₁ d₂ : ℕ} (hk : k ≤ 2) (hG : G.IsUniform k) (hH : H.IsUniform k)
    (hd₁ : G.IsRegularOfDegree d₁) (hd₂ : H.IsRegularOfDegree d₂) :
    (G.kroneckerProd H).IsRegularOfDegree (d₁ * d₂) := by
  simpa [factorial_sub_one_eq_one_of_le_two hk] using hd₁.kroneckerProd hG hH hd₂

/-- The Kronecker product of two regular `k`-uniform hypergraphs is regular. -/
theorem IsRegular.kroneckerProd {G : Hypergraph V} {H : Hypergraph W} {k : ℕ}
    (hG : G.IsUniform k) (hH : H.IsUniform k) (hrG : G.IsRegular) (hrH : H.IsRegular) :
    (G.kroneckerProd H).IsRegular := by
  obtain ⟨d₁, hd₁⟩ := hrG; obtain ⟨d₂, hd₂⟩ := hrH; exact ⟨_, hd₁.kroneckerProd hG hH hd₂⟩

end IsosAndInvariants

/-! ### Section 3: Primal (clique-expansion) graph commutation -/

section PrimalGraph

variable {V W : Type*}

/-- For arbitrary hypergraphs `G` and `H` (without uniformity), the Gaifman primal graph of
`G.kroneckerProd H` is a subgraph of `G.primalGraph.tensorProd H.primalGraph`. -/
theorem primalGraph_kroneckerProd_le (G : Hypergraph V) (H : Hypergraph W) :
    (G.kroneckerProd H).primalGraph ≤ G.primalGraph.tensorProd H.primalGraph := by
  rintro ⟨u₁, w₁⟩ ⟨u₂, w₂⟩ hadj
  obtain ⟨hne, -, _, ⟨e₁, he₁, e₂, he₂, φ, rfl⟩, ⟨x, hx⟩, ⟨y, hy⟩⟩ := primalGraph_adj.mp hadj
  have hu₁ : (x : V) = u₁ := congrArg Prod.fst hx
  have hw₁ : (φ x : W) = w₁ := congrArg Prod.snd hx
  have hu₂ : (y : V) = u₂ := congrArg Prod.fst hy
  have hw₂ : (φ y : W) = w₂ := congrArg Prod.snd hy
  subst hu₁; subst hw₁; subst hu₂; subst hw₂
  have hxy : x ≠ y := fun h ↦ hne (by subst h; rfl)
  have h₁ : (x : V) ≠ (y : V) := fun h ↦ hxy (Subtype.ext h)
  have h₂ : (φ x : W) ≠ (φ y : W) := fun h ↦ hxy (φ.injective (Subtype.ext h))
  exact SimpleGraph.tensorProd_adj.mpr
    ⟨primalGraph_adj.mpr ⟨h₁, h₁, e₁, he₁, x.property, y.property⟩,
     primalGraph_adj.mpr ⟨h₂, h₂, e₂, he₂, (φ x).property, (φ y).property⟩⟩

/-- **Primal graph commutation for uniform hypergraphs**: when `G` and `H` are `k`-uniform (for
every `k : ℕ` and arbitrary vertex types `V, W`), the primal graph of `G.kroneckerProd H` equals
`G.primalGraph.tensorProd H.primalGraph`. -/
theorem IsUniform.primalGraph_kroneckerProd {G : Hypergraph V} {H : Hypergraph W} {k : ℕ}
    (hG : G.IsUniform k) (hH : H.IsUniform k) :
    (G.kroneckerProd H).primalGraph = G.primalGraph.tensorProd H.primalGraph := by
  classical
  refine le_antisymm (primalGraph_kroneckerProd_le G H) fun p q hadj ↦ ?_
  obtain ⟨h₁, h₂⟩ := SimpleGraph.tensorProd_adj.mp hadj
  obtain ⟨hne₁, -, e₁, he₁, hp₁, hq₁⟩ := primalGraph_adj.mp h₁
  obtain ⟨hne₂, -, e₂, he₂, hp₂, hq₂⟩ := primalGraph_adj.mp h₂
  let α₀ : e₁ ≃ e₂ :=
    (equivFinOfFiniteNcard (hG.finite_of_mem he₁) (hG.ncard_eq he₁)).symm.trans
      (equivFinOfFiniteNcard (hH.finite_of_mem he₂) (hH.ncard_eq he₂))
  let a₁ : e₁ := ⟨p.1, hp₁⟩; let b₁ : e₁ := ⟨q.1, hq₁⟩
  let a₂ : e₂ := ⟨p.2, hp₂⟩; let b₂ : e₂ := ⟨q.2, hq₂⟩
  have hab₁ : a₁ ≠ b₁ := fun h ↦ hne₁ (congrArg Subtype.val h)
  have hab₂ : a₂ ≠ b₂ := fun h ↦ hne₂ (congrArg Subtype.val h)
  let α₁ : e₁ ≃ e₂ := α₀.trans (Equiv.swap (α₀ a₁) a₂)
  have hα₁a : α₁ a₁ = a₂ := by simp [α₁]
  let φ : e₁ ≃ e₂ := α₁.trans (Equiv.swap (α₁ b₁) b₂)
  have hφa : φ a₁ = a₂ := by
    simp only [φ, Equiv.trans_apply, hα₁a]
    exact Equiv.swap_apply_of_ne_of_ne (fun h ↦ hab₁ (α₁.injective (hα₁a.trans h))) hab₂
  have hφb : φ b₁ = b₂ := by simp [φ]
  have hpq : p ≠ q := fun h ↦ hne₁ (congrArg Prod.fst h)
  exact primalGraph_adj.mpr ⟨hpq, hpq,
    Set.range (fun x : e₁ ↦ ((x : V), (φ x : W))), ⟨e₁, he₁, e₂, he₂, φ, rfl⟩,
    ⟨a₁, Prod.ext rfl (congrArg Subtype.val hφa)⟩,
    ⟨b₁, Prod.ext rfl (congrArg Subtype.val hφb)⟩⟩

end PrimalGraph

/-! ### Section 4: Cooper–Dutle and Qi spectral tensor identities -/

section SpectralTensors

variable {V W : Type*}

/-- **Cooper–Dutle adjacency tensor of the Kronecker product**: for `k`-uniform hypergraphs `G`
and `H` (for every `k : ℕ` and arbitrary vertex types `V, W`),
`(G.kroneckerProd H).adjTensor k = ((k - 1).factorial : ℝ) •
Hypermatrix.kronecker (G.adjTensor k) (H.adjTensor k)`. -/
theorem IsUniform.adjTensor_kroneckerProd {G : Hypergraph V} {H : Hypergraph W} {k : ℕ}
    (hG : G.IsUniform k) (hH : H.IsUniform k) :
    (G.kroneckerProd H).adjTensor k =
      ((k - 1).factorial : ℝ) • Hypermatrix.kronecker (G.adjTensor k) (H.adjTensor k) := by
  classical
  funext m; simp only [adjTensor_apply, Pi.smul_apply, smul_eq_mul, Hypermatrix.kronecker_apply,
    hG.range_mem_kroneckerProd_edgeSet_iff hH]
  have hfact : ((k - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  by_cases h₁ : Set.range (Prod.fst ∘ m) ∈ E(G) <;>
    by_cases h₂ : Set.range (Prod.snd ∘ m) ∈ E(H)
  · simp only [h₁, h₂, and_self, ↓reduceIte]; field_simp [hfact]
  · simp [h₁, h₂]
  · simp [h₁, h₂]
  · simp [h₁, h₂]

/-- For `k ≤ 2`, `(G.kroneckerProd H).adjTensor k` equals the unscaled Kronecker product. -/
theorem IsUniform.adjTensor_kroneckerProd_of_le_two {G : Hypergraph V} {H : Hypergraph W}
    {k : ℕ} (hk : k ≤ 2) (hG : G.IsUniform k) (hH : H.IsUniform k) :
    (G.kroneckerProd H).adjTensor k = Hypermatrix.kronecker (G.adjTensor k) (H.adjTensor k) := by
  rw [hG.adjTensor_kroneckerProd hH, factorial_sub_one_eq_one_of_le_two hk, Nat.cast_one, one_smul]

/-- **Degree tensor of the Kronecker product** for `k`-uniform hypergraphs `G` and `H`. -/
theorem IsUniform.degTensor_kroneckerProd {G : Hypergraph V} {H : Hypergraph W} {k : ℕ}
    (hG : G.IsUniform k) (hH : H.IsUniform k) :
    (G.kroneckerProd H).degTensor k =
      ((k - 1).factorial : ℝ) • Hypermatrix.kronecker (G.degTensor k) (H.degTensor k) := by
  classical
  rw [degTensor_def, degTensor_def, degTensor_def, Hypermatrix.diagonalTensor_kronecker,
    ← Hypermatrix.diagonalTensor_smul]
  have hvec : (fun p : V × W ↦ ((G.kroneckerProd H).degree p : ℝ)) = ((k - 1).factorial : ℝ) •
      Hypermatrix.kroneckerVec (fun v : V ↦ (G.degree v : ℝ)) (fun w : W ↦ (H.degree w : ℝ)) :=
    funext fun ⟨v, w⟩ ↦ by simp only [hG.kroneckerProd_degree hH v w, Nat.cast_mul, Pi.smul_apply,
      smul_eq_mul, Hypermatrix.kroneckerVec_apply, mul_assoc]
  rw [hvec]; congr!

/-- For `k ≤ 2`, `(G.kroneckerProd H).degTensor k` equals the unscaled Kronecker product. -/
theorem IsUniform.degTensor_kroneckerProd_of_le_two {G : Hypergraph V} {H : Hypergraph W}
    {k : ℕ} (hk : k ≤ 2) (hG : G.IsUniform k) (hH : H.IsUniform k) :
    (G.kroneckerProd H).degTensor k = Hypermatrix.kronecker (G.degTensor k) (H.degTensor k) := by
  rw [hG.degTensor_kroneckerProd hH, factorial_sub_one_eq_one_of_le_two hk, Nat.cast_one, one_smul]

/-- **Qi signless Laplacian tensor of the Kronecker product** for `k`-uniform `G` and `H`. -/
theorem IsUniform.signlessLapTensor_kroneckerProd {G : Hypergraph V} {H : Hypergraph W} {k : ℕ}
    (hG : G.IsUniform k) (hH : H.IsUniform k) :
    (G.kroneckerProd H).signlessLapTensor k = ((k - 1).factorial : ℝ) •
      (Hypermatrix.kronecker (G.degTensor k) (H.degTensor k) +
        Hypermatrix.kronecker (G.adjTensor k) (H.adjTensor k)) := by
  rw [signlessLapTensor_def, hG.degTensor_kroneckerProd hH, hG.adjTensor_kroneckerProd hH,
    ← smul_add]

/-- Difference form of Qi's Laplacian tensor on `G.kroneckerProd H`. -/
theorem IsUniform.lapTensor_kroneckerProd_sub {G : Hypergraph V} {H : Hypergraph W} {k : ℕ}
    (hG : G.IsUniform k) (hH : H.IsUniform k) :
    (G.kroneckerProd H).lapTensor k = ((k - 1).factorial : ℝ) •
      (Hypermatrix.kronecker (G.degTensor k) (H.degTensor k) -
        Hypermatrix.kronecker (G.adjTensor k) (H.adjTensor k)) := by
  rw [lapTensor_def, hG.degTensor_kroneckerProd hH, hG.adjTensor_kroneckerProd hH, ← smul_sub]

/-- **Multilinear expansion of Qi's Laplacian tensor on the Kronecker product**:
`ℒ(G × H) = (k - 1)! • (𝒟(G) ⊗ ℒ(H) + ℒ(G) ⊗ 𝒟(H) - ℒ(G) ⊗ ℒ(H))`. -/
theorem IsUniform.lapTensor_kroneckerProd {G : Hypergraph V} {H : Hypergraph W} {k : ℕ}
    (hG : G.IsUniform k) (hH : H.IsUniform k) :
    (G.kroneckerProd H).lapTensor k = ((k - 1).factorial : ℝ) •
      (Hypermatrix.kronecker (G.degTensor k) (H.lapTensor k) +
        Hypermatrix.kronecker (G.lapTensor k) (H.degTensor k) -
        Hypermatrix.kronecker (G.lapTensor k) (H.lapTensor k)) := by
  rw [hG.lapTensor_kroneckerProd_sub hH, Hypermatrix.kronecker_sub_kronecker,
    ← lapTensor_def, ← lapTensor_def]

/-- For `k ≤ 2`, Qi's Laplacian tensor of `G.kroneckerProd H` satisfies the unscaled identity. -/
theorem IsUniform.lapTensor_kroneckerProd_of_le_two {G : Hypergraph V} {H : Hypergraph W}
    {k : ℕ} (hk : k ≤ 2) (hG : G.IsUniform k) (hH : H.IsUniform k) :
    (G.kroneckerProd H).lapTensor k = Hypermatrix.kronecker (G.degTensor k) (H.lapTensor k) +
      Hypermatrix.kronecker (G.lapTensor k) (H.degTensor k) -
      Hypermatrix.kronecker (G.lapTensor k) (H.lapTensor k) := by
  rw [hG.lapTensor_kroneckerProd hH, factorial_sub_one_eq_one_of_le_two hk, Nat.cast_one, one_smul]

/-- **Eigenpair transport for `adjTensor` under Kronecker products** on finite `V` and `W`. -/
theorem IsUniform.isEigenvector_adjTensor_kroneckerProd [Fintype V] [Fintype W]
    {G : Hypergraph V} {H : Hypergraph W} {k : ℕ} (hG : G.IsUniform k) (hH : H.IsUniform k)
    {μ₁ μ₂ : ℝ} {u : V → ℝ} {v : W → ℝ}
    (hu : (G.adjTensor k).IsEigenvector μ₁ u) (hv : (H.adjTensor k).IsEigenvector μ₂ v) :
    ((G.kroneckerProd H).adjTensor k).IsEigenvector
      (((k - 1).factorial : ℝ) * (μ₁ * μ₂)) (Hypermatrix.kroneckerVec u v) :=
  ⟨(hu.kronecker hv).1, by
    rw [hG.adjTensor_kroneckerProd hH, Hypermatrix.contract_smul_left, (hu.kronecker hv).2,
      ← mul_smul]⟩

/-- **Adjacency spectral radius of regular Kronecker products** on nonempty finite `V` and `W`. -/
theorem IsRegularOfDegree.spectralRadius_kroneckerProd [Fintype V] [Fintype W]
    [Nonempty V] [Nonempty W] {G : Hypergraph V} {H : Hypergraph W} {k d₁ d₂ : ℕ}
    (hk : 1 ≤ k) (hVG : V(G) = Set.univ) (hVH : V(H) = Set.univ)
    (hG : G.IsUniform k) (hH : H.IsUniform k)
    (hd₁ : G.IsRegularOfDegree d₁) (hd₂ : H.IsRegularOfDegree d₂) :
    (G.kroneckerProd H).spectralRadius k =
      ((k - 1).factorial : ℝ) * G.spectralRadius k * H.spectralRadius k := by
  have hVGH : V(G.kroneckerProd H) = Set.univ := by simp [hVG, hVH]
  rw [(hd₁.kroneckerProd hG hH hd₂).spectralRadius_eq hk hVGH hG.kroneckerProd,
    hd₁.spectralRadius_eq hk hVG hG, hd₂.spectralRadius_eq hk hVH hH]; push_cast; ring

end SpectralTensors

/-! ### Section 5: Nontrivial witnesses and sharpness of `(k - 1)!` and uniformity -/

section NonVacuityWitnesses

/-- For `1 ≤ k`, `singleEdgeCube k` is regular of degree `1`. -/
theorem isRegularOfDegree_singleEdgeCube {k : ℕ} (hk : 1 ≤ k) :
    (singleEdgeCube k).IsRegularOfDegree 1 := by
  intro v _; rw [degree_def]
  have hinc : (singleEdgeCube k).incEdges v = {Set.univ} := by
    ext e; simp only [mem_incEdges_iff, mem_singleEdgeCube_edgeSet_iff, hk, true_and,
      Set.mem_singleton_iff]
    exact ⟨fun ⟨h, _⟩ ↦ h, fun h ↦ ⟨h, h ▸ Set.mem_univ v⟩⟩
  rw [hinc, Set.ncard_singleton]

/-- For `2 ≤ k`, the Gaifman primal graph of `singleEdgeCube k` is the complete graph `⊤`. -/
theorem primalGraph_singleEdgeCube {k : ℕ} (hk : 2 ≤ k) :
    (singleEdgeCube k).primalGraph = ⊤ := by
  ext u v; simp only [primalGraph_adj, SimpleGraph.top_adj, and_iff_left_iff_imp]
  exact fun huv ↦ ⟨huv, Set.univ, mem_singleEdgeCube_edgeSet_iff.mpr ⟨by omega, rfl⟩,
    Set.mem_univ u, Set.mem_univ v⟩

/-- The Kronecker square of `singleEdgeCube 3` on `Fin 3` has size `6`. -/
theorem singleEdgeCube_three_kroneckerProd_size :
    ((singleEdgeCube 3).kroneckerProd (singleEdgeCube 3)).size = 6 := by
  rw [(isUniform_singleEdgeCube 3).kroneckerProd_size (isUniform_singleEdgeCube 3),
    singleEdgeCube_size (by decide)]; decide

/-- The Kronecker square of `singleEdgeCube 3` on `Fin 3 × Fin 3` is `2`-regular. -/
theorem singleEdgeCube_three_kroneckerProd_isRegularOfDegree_two :
    ((singleEdgeCube 3).kroneckerProd (singleEdgeCube 3)).IsRegularOfDegree 2 := by
  simpa using (isRegularOfDegree_singleEdgeCube (k := 3) (by decide)).kroneckerProd
    (isUniform_singleEdgeCube 3) (isUniform_singleEdgeCube 3)
    (isRegularOfDegree_singleEdgeCube (k := 3) (by decide))

/-- Sharpness of the `(k - 1)!` degree factor at `k = 3`: although `singleEdgeCube 3` is
`1`-regular, its Kronecker square on `Fin 3 × Fin 3` is not `(1 * 1)`-regular. -/
theorem not_singleEdgeCube_three_kroneckerProd_isRegularOfDegree_one :
    ¬ ((singleEdgeCube 3).kroneckerProd (singleEdgeCube 3)).IsRegularOfDegree (1 * 1) := by
  intro h1
  have hmem : ((0 : Fin 3), (0 : Fin 3)) ∈
      V((singleEdgeCube 3).kroneckerProd (singleEdgeCube 3)) := by simp
  have h2 := singleEdgeCube_three_kroneckerProd_isRegularOfDegree_two (0, 0) hmem
  have h1' := h1 (0, 0) hmem; omega

/-- Sharpness of the `(k - 1)!` tensor scaling factor at `k = 3` on `singleEdgeCube 3`. -/
theorem singleEdgeCube_three_adjTensor_kroneckerProd_ne :
    ((singleEdgeCube 3).kroneckerProd (singleEdgeCube 3)).adjTensor 3 ≠
      Hypermatrix.kronecker ((singleEdgeCube 3).adjTensor 3)
        ((singleEdgeCube 3).adjTensor 3) := by
  intro heq
  let m : Fin 3 → Fin 3 × Fin 3 := fun i ↦ (i, i)
  have hm := congrFun heq m
  have hr₁ : Set.range (Prod.fst ∘ m) = Set.univ := by
    ext x; exact ⟨fun _ ↦ Set.mem_univ x, fun _ ↦ ⟨x, rfl⟩⟩
  have hr₂ : Set.range (Prod.snd ∘ m) = Set.univ := hr₁
  have hmem : Set.range m ∈ E((singleEdgeCube 3).kroneckerProd (singleEdgeCube 3)) :=
    ((isUniform_singleEdgeCube 3).range_mem_kroneckerProd_edgeSet_iff
      (isUniform_singleEdgeCube 3) m).mpr ⟨by simp [hr₁], by simp [hr₂]⟩
  simp only [adjTensor_apply, Hypermatrix.kronecker_apply, hmem, hr₁, hr₂,
    mem_singleEdgeCube_edgeSet_iff, Nat.reduceLeDiff, true_and, ↓reduceIte] at hm
  norm_num [Nat.factorial] at hm

/-- The primal graph of `(singleEdgeCube 3).kroneckerProd (singleEdgeCube 3)` equals
`(⊤ : SimpleGraph (Fin 3)).tensorProd (⊤ : SimpleGraph (Fin 3))`. -/
theorem singleEdgeCube_three_primalGraph_kroneckerProd :
    ((singleEdgeCube 3).kroneckerProd (singleEdgeCube 3)).primalGraph =
      (⊤ : SimpleGraph (Fin 3)).tensorProd (⊤ : SimpleGraph (Fin 3)) := by
  rw [(isUniform_singleEdgeCube 3).primalGraph_kroneckerProd (isUniform_singleEdgeCube 3),
    primalGraph_singleEdgeCube (by decide)]

/-- Sharpness of common `k`-uniformity in `IsUniform.primalGraph_kroneckerProd` on `Fin 3`. -/
theorem exists_primalGraph_kroneckerProd_ne_tensorProd :
    ∃ G H : Hypergraph (Fin 3), G.IsUniform 2 ∧ H.IsUniform 3 ∧
      (G.kroneckerProd H).primalGraph ≠ G.primalGraph.tensorProd H.primalGraph := by
  let G : Hypergraph (Fin 3) := ⟨Set.univ, {{0, 1}}, fun _ _ ↦ Set.subset_univ _⟩
  refine ⟨G, singleEdgeCube 3, ?_, isUniform_singleEdgeCube 3, fun heq ↦ ?_⟩
  · rintro e rfl; exact ⟨Set.toFinite _, Set.ncard_pair (by decide)⟩
  · have hadj : (G.primalGraph.tensorProd (singleEdgeCube 3).primalGraph).Adj (0, 0) (1, 1) :=
      SimpleGraph.tensorProd_adj.mpr
        ⟨primalGraph_adj.mpr ⟨by decide, by decide, {0, 1}, rfl, by simp, by simp⟩,
         primalGraph_adj.mpr ⟨by decide, by decide, Set.univ, by simp, trivial, trivial⟩⟩
    rw [← heq, primalGraph_adj] at hadj
    obtain ⟨-, -, _, ⟨e₁, rfl, e₂, he₂, φ, _⟩, -⟩ := hadj
    obtain ⟨-, rfl⟩ := mem_singleEdgeCube_edgeSet_iff.mp he₂
    have hcard : ({(0 : Fin 3), 1} : Set (Fin 3)).ncard = (Set.univ : Set (Fin 3)).ncard := by
      rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]; exact Nat.card_congr φ
    rw [Set.ncard_pair (by decide), Set.ncard_univ, Nat.card_eq_fintype_card,
      Fintype.card_fin] at hcard; omega

end NonVacuityWitnesses

end Hypergraph
