module

public import PaperLib.Combinatorics.Domination.PerfectCode
public import Mathlib.Combinatorics.SimpleGraph.Cayley
public import Mathlib.GroupTheory.Complement
public import Mathlib.GroupTheory.Sylow

/-!
# Left Cayley Graphs, Bi-Cayley Graphs, and Subgroup Perfect Codes

Reusable theory of open-neighborhood and disjoint-sum decompositions for perfect codes in simple
graphs, left-multiplication Cayley graphs (`SimpleGraph.leftCayley`) and bi-Cayley (semi-Cayley)
graphs (`SimpleGraph.biCayleySum`) over arbitrary groups, and the Huang–Xia–Zhou characterizations
of subgroup perfect codes in Cayley graphs via left complements, normal involutive cosets, Sylow
$2$-subgroup reduction, and direct-product cyclic $2$-factor projections.

## Main declarations

- **Open-neighborhood partitions and disjoint sums for perfect codes**:
  `SimpleGraph.IsPerfectCode.disjoint_neighborSet`,
  `SimpleGraph.IsPerfectCode.pairwiseDisjoint_neighborSet`,
  `SimpleGraph.IsPerfectCode.disjoint_iUnion_neighborSet`,
  `SimpleGraph.IsPerfectCode.union_iUnion_neighborSet_eq_univ`,
  `SimpleGraph.IsPerfectCode.isPartition_insert_image_neighborSet`,
  `SimpleGraph.IsPerfectCode.card_insert_image_neighborSet`,
  `SimpleGraph.isPerfectCode_sum_iff`.
- **Left Cayley and bi-Cayley graphs**:
  `SimpleGraph.leftCayley`, `SimpleGraph.leftCayley_def`, `SimpleGraph.leftCayley_adj'`,
  `SimpleGraph.instDecidableRelLeftCayleyAdj`, `SimpleGraph.leftCayley_adj_of_inv_eq_self`,
  `SimpleGraph.neighborSet_leftCayley`, `SimpleGraph.leftCayley_empty`,
  `SimpleGraph.leftCayleyIsoMulCayley`, `SimpleGraph.biCayleySum`, `SimpleGraph.biCayleySum_def`,
  `SimpleGraph.biCayleySum_adj_inl_inr`, `SimpleGraph.biCayleySum_adj_inr_inl`,
  `SimpleGraph.biCayleySum_adj_inr_inl_iff_mem_inv`, `SimpleGraph.biCayleySum_adj_inl_inl`,
  `SimpleGraph.biCayleySum_adj_inr_inr`, `SimpleGraph.neighborSet_biCayleySum_inl`,
  `SimpleGraph.neighborSet_biCayleySum_inr`, `SimpleGraph.biCayleySum_empty`,
  `SimpleGraph.not_connected_biCayleySum_empty`.
- **Huang–Xia–Zhou subgroup perfect codes in Cayley graphs**:
  `SimpleGraph.isPerfectCode_leftCayley_iff_isComplement`,
  `SimpleGraph.exists_isPerfectCode_leftCayley_iff_forall_sq_mem`,
  `SimpleGraph.exists_isPerfectCode_leftCayley_iff_sylow`,
  `SimpleGraph.directProductCyclicEquiv`, `SimpleGraph.coe_directProductCyclicEquiv_apply`,
  `SimpleGraph.directFactorProj`, `SimpleGraph.directFactorProj_directProductCyclicEquiv`,
  `SimpleGraph.directFactorProj_mulSingle_same`, `SimpleGraph.directFactorProj_mulSingle_ne`,
  `SimpleGraph.prod_coe_directFactorProj`, `SimpleGraph.subgroupOfInfEquiv`,
  `SimpleGraph.isCyclic_subgroupOf_iff_inf`,
  `SimpleGraph.eq_bot_or_exists_surjective_directFactorProj_of_isPerfectCode_leftCayley`,
  `SimpleGraph.exists_isPerfectCode_leftCayley_iff_of_isCyclic_inf_sylow`.
- **Group perfect-code benchmarks**:
  `SimpleGraph.not_exists_isPerfectCode_leftCayley_zmod_four_two`,
  `SimpleGraph.exists_isPerfectCode_leftCayley_zmod_two_prod_zmod_four_diag`,
  `SimpleGraph.not_exists_isPerfectCode_leftCayley_zmod_two_prod_zmod_four_noncyclic`.

## References

* Masoumeh Koohestani, Nasrin Soltankhah, Mohsen Ghasemi, *Subgroup Perfect Codes in Bi-Cayley
  Graphs*, arXiv:2610.16235 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Pointwise

namespace SimpleGraph

/-! ### 1. Open-Neighborhood Partitions and Disjoint Sums for Perfect Codes -/

section OpenNeighborhoodAndSum

variable {V W : Type*}

/-- For a perfect code `C`, `C` is disjoint from the open neighborhood of every codeword `c ∈ C`. -/
theorem IsPerfectCode.disjoint_neighborSet {G : SimpleGraph V} {C : Set V}
    (h : G.IsPerfectCode C) {c : V} (hc : c ∈ C) : Disjoint C (G.neighborSet c) :=
  Set.disjoint_left.mpr fun {_} hx hxc ↦ h.1 hc hx (G.ne_of_adj hxc) hxc

/-- For a perfect code `C`, the open neighborhoods `G.neighborSet c` (`c ∈ C`) are pairwise
disjoint. -/
theorem IsPerfectCode.pairwiseDisjoint_neighborSet {G : SimpleGraph V} {C : Set V}
    (h : G.IsPerfectCode C) : C.PairwiseDisjoint G.neighborSet :=
  h.pairwiseDisjoint_closedNeighborSet.mono fun c ↦
    G.neighborSet_subset_closedNeighborSet c

/-- A perfect code `C` is disjoint from the union of open neighborhoods of its elements. -/
theorem IsPerfectCode.disjoint_iUnion_neighborSet {G : SimpleGraph V} {C : Set V}
    (h : G.IsPerfectCode C) : Disjoint C (⋃ c ∈ C, G.neighborSet c) :=
  Set.disjoint_iUnion₂_right.mpr fun _ hc ↦ h.disjoint_neighborSet hc

/-- A perfect code `C` together with the open neighborhoods of its elements covers `Set.univ`. -/
theorem IsPerfectCode.union_iUnion_neighborSet_eq_univ {G : SimpleGraph V} {C : Set V}
    (h : G.IsPerfectCode C) : C ∪ (⋃ c ∈ C, G.neighborSet c) = Set.univ := by
  rw [Set.union_comm, ← G.setNeighborSet_def, ← G.setClosedNeighborSet_def]
  exact (G.isDominatingSet_iff_setClosedNeighborSet_eq_univ C).mp h.isDominatingSet

/-- When a perfect code `C` is nonempty and every codeword has a nonempty open neighborhood, the
collection `insert C (G.neighborSet '' C)` forms a set partition of the vertex type `V`. -/
theorem IsPerfectCode.isPartition_insert_image_neighborSet {G : SimpleGraph V} {C : Set V}
    (h : G.IsPerfectCode C) (hC : C.Nonempty) (hnb : ∀ c ∈ C, (G.neighborSet c).Nonempty) :
    Setoid.IsPartition (insert C (G.neighborSet '' C)) := by
  refine ⟨fun h0 ↦ h0.elim (fun hC0 ↦ hC.ne_empty hC0.symm) fun ⟨c, hc, hnc0⟩ ↦
      (hnb c hc).ne_empty hnc0, fun v ↦ ?_⟩
  by_cases hv : v ∈ C
  · refine ⟨C, ⟨Set.mem_insert C _, hv⟩, fun B ⟨hB, hvB⟩ ↦ ?_⟩
    exact hB.elim id fun ⟨c, hc, hBc⟩ ↦
      False.elim (Set.disjoint_left.mp (h.disjoint_neighborSet hc) hv (hBc ▸ hvB))
  · obtain ⟨c, ⟨hc, hadj⟩, huniq⟩ := h.existsUnique_adj hv
    refine ⟨G.neighborSet c, ⟨Set.mem_insert_of_mem C ⟨c, hc, rfl⟩, hadj.symm⟩,
      fun B ⟨hB, hvB⟩ ↦ ?_⟩
    exact hB.elim (fun hBC ↦ False.elim (hv (hBC ▸ hvB))) fun ⟨c', hc', hBc'⟩ ↦
      hBc' ▸ congrArg G.neighborSet (huniq c' ⟨hc', (hBc' ▸ hvB).symm⟩)

/-- For a finite nonempty perfect code `C` in which no codeword is isolated, the open-neighborhood
partition `insert C (G.neighborSet '' C)` has cardinality `Nat.card C + 1`. -/
theorem IsPerfectCode.card_insert_image_neighborSet {G : SimpleGraph V} {C : Set V} [Finite C]
    (h : G.IsPerfectCode C) (hC : C.Nonempty) (hnb : ∀ c ∈ C, (G.neighborSet c).Nonempty) :
    Nat.card (insert C (G.neighborSet '' C) : Set (Set V)) = Nat.card C + 1 := by
  have hnotMem : C ∉ G.neighborSet '' C := fun ⟨c, hc, hcc⟩ ↦
    let ⟨x, hx⟩ := hC; Set.disjoint_left.mp (h.disjoint_neighborSet hc) hx (hcc ▸ hx)
  have hinj : Set.InjOn G.neighborSet C := fun c₁ hc₁ c₂ hc₂ heq ↦ by_contra fun hne ↦
    let ⟨w, hw⟩ := hnb c₁ hc₁
    Set.disjoint_left.mp (h.pairwiseDisjoint_neighborSet hc₁ hc₂ hne) hw (heq ▸ hw)
  let φ : Option C → (insert C (G.neighborSet '' C) : Set (Set V))
    | none => ⟨C, Set.mem_insert C _⟩
    | some c => ⟨G.neighborSet c.val, Set.mem_insert_of_mem C ⟨c.val, c.property, rfl⟩⟩
  have hbij : Function.Bijective φ := ⟨by
      rintro (_ | c₁) (_ | c₂) heq
      · rfl
      · exact False.elim (hnotMem ⟨c₂.val, c₂.property, (Subtype.ext_iff.mp heq).symm⟩)
      · exact False.elim (hnotMem ⟨c₁.val, c₁.property, Subtype.ext_iff.mp heq⟩)
      · exact congrArg some (Subtype.ext (hinj c₁.property c₂.property (Subtype.ext_iff.mp heq))),
    fun ⟨B, hB⟩ ↦ hB.elim (fun hBC ↦ ⟨none, Subtype.ext hBC.symm⟩)
      fun ⟨c, hc, hBc⟩ ↦ ⟨some ⟨c, hc⟩, Subtype.ext hBc⟩⟩
  cases nonempty_fintype C
  rw [← Nat.card_congr (Equiv.ofBijective φ hbij), Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, Fintype.card_option]


/-- A subset `C` of `V ⊕ W` is a perfect code in the binary disjoint sum `G₁ ⊕g G₂` if and only if
its left and right preimages are perfect codes in `G₁` and `G₂`. -/
theorem isPerfectCode_sum_iff (G₁ : SimpleGraph V) (G₂ : SimpleGraph W) (C : Set (V ⊕ W)) :
    (G₁ ⊕g G₂).IsPerfectCode C ↔
      G₁.IsPerfectCode (Sum.inl ⁻¹' C) ∧ G₂.IsPerfectCode (Sum.inr ⁻¹' C) := by
  simp only [isPerfectCode_iff]
  refine ⟨fun ⟨hind, hdom⟩ ↦ ⟨⟨fun _ h₁ _ h₂ hne hadj ↦
      hind h₁ h₂ (Sum.inl_injective.ne hne) (sum_adj_inl.mpr hadj), fun u hu ↦ ?_⟩,
    ⟨fun _ h₁ _ h₂ hne hadj ↦
      hind h₁ h₂ (Sum.inr_injective.ne hne) (sum_adj_inr.mpr hadj), fun w hw ↦ ?_⟩⟩,
    fun ⟨⟨hind₁, hdom₁⟩, ⟨hind₂, hdom₂⟩⟩ ↦ ⟨?_, ?_⟩⟩
  · obtain ⟨c₁ | c₂, ⟨hc, hadj⟩, huniq⟩ := hdom (.inl u) hu
    · exact ⟨c₁, ⟨hc, sum_adj_inl.mp hadj⟩, fun c' ⟨hc', hadj'⟩ ↦
        Sum.inl_injective (huniq (.inl c') ⟨hc', sum_adj_inl.mpr hadj'⟩)⟩
    · simp at hadj
  · obtain ⟨c₁ | c₂, ⟨hc, hadj⟩, huniq⟩ := hdom (.inr w) hw
    · simp at hadj
    · exact ⟨c₂, ⟨hc, sum_adj_inr.mp hadj⟩, fun c' ⟨hc', hadj'⟩ ↦
        Sum.inr_injective (huniq (.inr c') ⟨hc', sum_adj_inr.mpr hadj'⟩)⟩
  · rintro (u₁ | w₁) h₁ (u₂ | w₂) h₂ hne hadj
    · exact hind₁ h₁ h₂ (fun h ↦ hne (congrArg Sum.inl h)) (sum_adj_inl.mp hadj)
    · simp at hadj
    · simp at hadj
    · exact hind₂ h₁ h₂ (fun h ↦ hne (congrArg Sum.inr h)) (sum_adj_inr.mp hadj)
  · rintro (u | w) hx
    · obtain ⟨c, ⟨hc, hadj⟩, huniq⟩ := hdom₁ u hx
      refine ⟨.inl c, ⟨hc, sum_adj_inl.mpr hadj⟩, fun x ⟨hc', hadj'⟩ ↦ ?_⟩
      rcases x with c₁ | c₂ <;> [exact congrArg Sum.inl (huniq c₁ ⟨hc', sum_adj_inl.mp hadj'⟩);
        simp at hadj']
    · obtain ⟨c, ⟨hc, hadj⟩, huniq⟩ := hdom₂ w hx
      refine ⟨.inr c, ⟨hc, sum_adj_inr.mpr hadj⟩, fun x ⟨hc', hadj'⟩ ↦ ?_⟩
      rcases x with c₁ | c₂ <;> [simp at hadj';
        exact congrArg Sum.inr (huniq c₂ ⟨hc', sum_adj_inr.mp hadj'⟩)]


end OpenNeighborhoodAndSum

/-! ### 2. Left Cayley Graphs and Bi-Cayley Graphs -/

section CayleyAndBiCayley

variable {G : Type*} [Group G]

/-- The **left-multiplication Cayley graph** $\mathrm{Cay}_{\mathrm{L}}(G, R)$ over a group `G`
with connection set `R`, symmetrized and loop-erased from the relation `h * g⁻¹ ∈ R`. -/
def leftCayley (R : Set G) : SimpleGraph G := SimpleGraph.fromRel fun g h ↦ h * g⁻¹ ∈ R

lemma leftCayley_def (R : Set G) :
    leftCayley R = SimpleGraph.fromRel (fun g h ↦ h * g⁻¹ ∈ R) := rfl

/-- General adjacency formula in `leftCayley R` without symmetry or loop-freeness assumptions. -/
theorem leftCayley_adj' (R : Set G) (g h : G) :
    (leftCayley R).Adj g h ↔ g ≠ h ∧ (h * g⁻¹ ∈ R ∨ g * h⁻¹ ∈ R) := by simp [leftCayley]

/-- Decidability of adjacency in `leftCayley R` from decidable equality and membership in `R`. -/
instance instDecidableRelLeftCayleyAdj (R : Set G) [DecidableEq G] [DecidablePred (· ∈ R)] :
    DecidableRel (leftCayley R).Adj :=
  fun g h ↦ decidable_of_iff _ (leftCayley_adj' R g h).symm

/-- When `R` is inverse-closed (`R⁻¹ = R`) and `1 ∉ R`, two elements `g, h` are adjacent in
`leftCayley R` if and only if `h * g⁻¹ ∈ R`. -/
@[simp]
theorem leftCayley_adj_of_inv_eq_self {R : Set G} (hR : R⁻¹ = R) (hR₁ : (1 : G) ∉ R) (g h : G) :
    (leftCayley R).Adj g h ↔ h * g⁻¹ ∈ R := by
  rw [leftCayley_adj']
  refine ⟨fun ⟨_, hmem⟩ ↦ hmem.elim id fun hgh ↦ ?_, fun hmem ↦ ⟨?_, Or.inl hmem⟩⟩
  · have hinv : (g * h⁻¹)⁻¹ ∈ R⁻¹ := Set.inv_mem_inv.mpr hgh
    rwa [mul_inv_rev, inv_inv, hR] at hinv
  · rintro rfl; rw [mul_inv_cancel] at hmem; exact hR₁ hmem

private lemma mem_mul_singleton_iff {T : Set G} {x y : G} : y ∈ T * {x} ↔ y * x⁻¹ ∈ T := by
  rw [Set.mem_mul]
  refine ⟨?_, fun hy ↦ ⟨y * x⁻¹, hy, x, rfl, inv_mul_cancel_right y x⟩⟩
  rintro ⟨t, ht, _, rfl, rfl⟩; rwa [mul_inv_cancel_right]

/-- For inverse-closed `R`, `1 ∉ R`, the open neighborhood of `x` in `leftCayley R` is `R * {x}`. -/
theorem neighborSet_leftCayley {R : Set G} (hR : R⁻¹ = R) (hR₁ : (1 : G) ∉ R) (x : G) :
    (leftCayley R).neighborSet x = R * {x} := by
  ext y; rw [mem_neighborSet, leftCayley_adj_of_inv_eq_self hR hR₁, mem_mul_singleton_iff]

@[simp]
theorem leftCayley_empty : leftCayley (∅ : Set G) = ⊥ := by ext g h; simp [leftCayley]

/-- Group inversion `g ↦ g⁻¹` defines a canonical graph isomorphism between the left Cayley graph
`leftCayley R` and Mathlib's right-multiplication Cayley graph `mulCayley R`. -/
@[simps!]
def leftCayleyIsoMulCayley (R : Set G) : leftCayley R ≃g mulCayley R where
  toEquiv := Equiv.inv G
  map_rel_iff' {g h} := by rw [mulCayley_adj, leftCayley_adj']; simp [inv_inj, or_comm]

/-- The **bi-Cayley** (or **semi-Cayley**) **graph** $\mathrm{BC}(G; R, L, S)$ on `G ⊕ G`, built
by symmetrizing and deleting loops from `h * g⁻¹ ∈ R` on the left copy, `h * g⁻¹ ∈ L` on the right
copy, and `h * g⁻¹ ∈ S` from the left copy to the right copy. -/
def biCayleySum (R L S : Set G) : SimpleGraph (G ⊕ G) :=
  SimpleGraph.fromRel fun u v ↦ match u, v with
    | .inl g, .inl h => h * g⁻¹ ∈ R | .inr g, .inr h => h * g⁻¹ ∈ L
    | .inl g, .inr h => h * g⁻¹ ∈ S | .inr g, .inl h => h * g⁻¹ ∈ S⁻¹

lemma biCayleySum_def (R L S : Set G) :
    biCayleySum R L S = SimpleGraph.fromRel (fun u v ↦ match u, v with
      | .inl g, .inl h => h * g⁻¹ ∈ R | .inr g, .inr h => h * g⁻¹ ∈ L
      | .inl g, .inr h => h * g⁻¹ ∈ S | .inr g, .inl h => h * g⁻¹ ∈ S⁻¹) := rfl

@[simp]
theorem biCayleySum_adj_inl_inr (R L S : Set G) (g h : G) :
    (biCayleySum R L S).Adj (Sum.inl g) (Sum.inr h) ↔ h * g⁻¹ ∈ S := by simp [biCayleySum]

@[simp]
theorem biCayleySum_adj_inr_inl (R L S : Set G) (h g : G) :
    (biCayleySum R L S).Adj (Sum.inr h) (Sum.inl g) ↔ h * g⁻¹ ∈ S := by
  rw [adj_comm, biCayleySum_adj_inl_inr]

/-- Equivalent inverse-set characterization of cross-part adjacency from right to left. -/
theorem biCayleySum_adj_inr_inl_iff_mem_inv (R L S : Set G) (h g : G) :
    (biCayleySum R L S).Adj (Sum.inr h) (Sum.inl g) ↔ g * h⁻¹ ∈ S⁻¹ := by
  rw [biCayleySum_adj_inr_inl, Set.mem_inv, mul_inv_rev, inv_inv]

private lemma biCayleySum_adj_inl_inl' (R L S : Set G) (g h : G) :
    (biCayleySum R L S).Adj (Sum.inl g) (Sum.inl h) ↔ (leftCayley R).Adj g h := by
  simp [biCayleySum, leftCayley_adj']

private lemma biCayleySum_adj_inr_inr' (R L S : Set G) (g h : G) :
    (biCayleySum R L S).Adj (Sum.inr g) (Sum.inr h) ↔ (leftCayley L).Adj g h := by
  simp [biCayleySum, leftCayley_adj']

/-- Adjacency within the left copy of `biCayleySum R L S` when `R` is inverse-closed and `1 ∉ R`. -/
theorem biCayleySum_adj_inl_inl {R : Set G} (L S : Set G) (hR : R⁻¹ = R) (hR₁ : (1 : G) ∉ R)
    (g h : G) : (biCayleySum R L S).Adj (Sum.inl g) (Sum.inl h) ↔ h * g⁻¹ ∈ R := by
  rw [biCayleySum_adj_inl_inl', leftCayley_adj_of_inv_eq_self hR hR₁]

/-- Adjacency within the right copy of `biCayleySum R L S` when `L` is inverse-closed and
`1 ∉ L`. -/
theorem biCayleySum_adj_inr_inr (R : Set G) {L : Set G} (S : Set G) (hL : L⁻¹ = L)
    (hL₁ : (1 : G) ∉ L) (g h : G) :
    (biCayleySum R L S).Adj (Sum.inr g) (Sum.inr h) ↔ h * g⁻¹ ∈ L := by
  rw [biCayleySum_adj_inr_inr', leftCayley_adj_of_inv_eq_self hL hL₁]

/-- Open neighborhood of a left-copy vertex `Sum.inl x` in `biCayleySum R L S` when `R⁻¹ = R` and
`1 ∉ R`. -/
theorem neighborSet_biCayleySum_inl {R : Set G} (L S : Set G) (hR : R⁻¹ = R) (hR₁ : (1 : G) ∉ R)
    (x : G) : (biCayleySum R L S).neighborSet (Sum.inl x) =
      Sum.inl '' (R * {x}) ∪ Sum.inr '' (S * {x}) := by
  ext (y | y) <;> [simp [biCayleySum_adj_inl_inl L S hR hR₁]; simp]

/-- Open neighborhood of a right-copy vertex `Sum.inr x` in `biCayleySum R L S` when `L⁻¹ = L` and
`1 ∉ L`. -/
theorem neighborSet_biCayleySum_inr (R : Set G) {L : Set G} (S : Set G) (hL : L⁻¹ = L)
    (hL₁ : (1 : G) ∉ L) (x : G) : (biCayleySum R L S).neighborSet (Sum.inr x) =
      Sum.inr '' (L * {x}) ∪ Sum.inl '' (S⁻¹ * {x}) := by
  ext (y | y) <;> [simp; simp [biCayleySum_adj_inr_inr R S hL hL₁]]

@[simp]
theorem biCayleySum_empty (R L : Set G) :
    biCayleySum R L (∅ : Set G) = leftCayley R ⊕g leftCayley L := by
  ext (g | g) (h | h) <;>
    [exact biCayleySum_adj_inl_inl' R L ∅ g h; simp; simp;
      exact biCayleySum_adj_inr_inr' R L ∅ g h]

private lemma isLeft_eq_of_sum_walk {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {u v : V₁ ⊕ V₂} (p : (G₁ ⊕g G₂).Walk u v) : u.isLeft = v.isLeft := by
  induction p with
  | nil => rfl
  | @cons a b _ hadj _ ih =>
    rcases a with _ | _ <;> rcases b with _ | _ <;> first | exact ih | simp at hadj

/-- When the cross-connection set `S` is empty, `biCayleySum R L ∅` is disconnected because no walk
joins `Sum.inl 1` and `Sum.inr 1`. -/
theorem not_connected_biCayleySum_empty (R L : Set G) :
    ¬ (biCayleySum R L (∅ : Set G)).Connected := by
  rw [biCayleySum_empty]; intro hconn
  obtain ⟨p⟩ := hconn (Sum.inl 1) (Sum.inr 1)
  have heq := isLeft_eq_of_sum_walk p; simp at heq

end CayleyAndBiCayley

/-! ### 3. Huang–Xia–Zhou Subgroup Perfect Codes in Cayley Graphs -/

section SubgroupPerfectCodes

/-- **Left-transversal criterion (Huang–Xia–Zhou 2018)**: for an inverse-closed subset
`R ⊆ G \ {1}`, a subgroup `H ≤ G` is a perfect code in `leftCayley R` if and only if `R ∪ {1}` is a
left complement (left transversal) of `H` in `G`. -/
theorem isPerfectCode_leftCayley_iff_isComplement {G : Type*} [Group G] {R : Set G}
    (hR : R⁻¹ = R) (hR₁ : (1 : G) ∉ R) (H : Subgroup G) :
    (leftCayley R).IsPerfectCode (H : Set G) ↔ Subgroup.IsComplement (R ∪ {1}) (H : Set G) := by
  rw [isPerfectCode_iff_existsUnique_closedNeighborSet, Subgroup.isComplement_iff_existsUnique]
  have hmem_closed : ∀ g h : G, g ∈ (leftCayley R).closedNeighborSet h ↔ g * h⁻¹ ∈ R ∪ {1} := by
    intro g h
    rw [mem_closedNeighborSet, leftCayley_adj_of_inv_eq_self hR hR₁, Set.mem_union,
      Set.mem_singleton_iff, mul_inv_eq_one, or_comm]
  refine ⟨fun hperf g ↦ ?_, fun hcomp g ↦ ?_⟩
  · obtain ⟨h, ⟨hh, hgh⟩, huniq⟩ := hperf g
    rw [hmem_closed] at hgh
    refine ⟨(⟨g * h⁻¹, hgh⟩, ⟨h, hh⟩), inv_mul_cancel_right g h, ?_⟩
    rintro ⟨⟨s, hs⟩, ⟨h', hh'⟩⟩ hmul
    have hs_eq : g * h'⁻¹ = s := (eq_mul_inv_of_mul_eq hmul).symm
    have hh_eq : h' = h := huniq h' ⟨hh', (hmem_closed g h').mpr (hs_eq ▸ hs)⟩
    subst hh_eq
    exact Prod.ext (Subtype.ext hs_eq.symm) rfl
  · obtain ⟨⟨⟨s, hs⟩, ⟨h, hh⟩⟩, hmul, huniq⟩ := hcomp g
    have hs_eq : g * h⁻¹ = s := (eq_mul_inv_of_mul_eq hmul).symm
    refine ⟨h, ⟨hh, (hmem_closed g h).mpr (hs_eq ▸ hs)⟩, fun h' ⟨hh', hgh'⟩ ↦ ?_⟩
    rw [hmem_closed] at hgh'
    have hprod_eq := huniq (⟨g * h'⁻¹, hgh'⟩, ⟨h', hh'⟩) (inv_mul_cancel_right g h')
    exact Subtype.ext_iff.mp (Prod.ext_iff.mp hprod_eq).2

private lemma isComplement_range_of_section {G : Type*} [Group G] (H : Subgroup G) [H.Normal]
    (σ : G ⧸ H → G) (hσ : ∀ q : G ⧸ H, QuotientGroup.mk (σ q) = q) :
    Subgroup.IsComplement (Set.range σ) (H : Set G) := by
  rw [Subgroup.isComplement_iff_existsUnique]; intro g
  let q : G ⧸ H := QuotientGroup.mk g
  refine ⟨(⟨σ q, q, rfl⟩, ⟨(σ q)⁻¹ * g, QuotientGroup.eq.mp (hσ q)⟩),
    mul_inv_cancel_left (σ q) g, ?_⟩
  rintro ⟨⟨s, q', rfl⟩, ⟨h', hh'⟩⟩ hmul
  have hq : q' = q := by
    rw [← hσ q', ← mul_one (QuotientGroup.mk (σ q')), ← (QuotientGroup.eq_one_iff h').mpr hh',
      ← QuotientGroup.mk_mul, hmul]
  subst hq
  exact Prod.ext rfl (Subtype.ext (mul_left_cancel (hmul.trans (mul_inv_cancel_left _ g).symm)))

private lemma exists_inv_eq_self_isComplement_of_forall_sq_mem {G : Type*} [Group G]
    (H : Subgroup G) [H.Normal] (hsq : ∀ g : G, g ^ 2 ∈ H → ∃ h ∈ H, (g * h) ^ 2 = 1) :
    ∃ R : Set G, R⁻¹ = R ∧ (1 : G) ∉ R ∧ Subgroup.IsComplement (R ∪ {1}) (H : Set G) := by
  classical
  let liftQ : G ⧸ H → G := fun q ↦ Classical.choose (QuotientGroup.mk_surjective q)
  have hliftQ : ∀ q : G ⧸ H, QuotientGroup.mk (liftQ q) = q :=
    fun q ↦ Classical.choose_spec (QuotientGroup.mk_surjective q)
  have hex_inv : ∀ q : G ⧸ H, q = q⁻¹ → ∃ z : G, QuotientGroup.mk z = q ∧ z ^ 2 = 1 := fun q hq ↦ by
    have hx2 : (liftQ q) ^ 2 ∈ H := by
      rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, hliftQ, sq, mul_eq_one_iff_eq_inv]
      exact hq
    obtain ⟨h, hh, hzh⟩ := hsq (liftQ q) hx2
    refine ⟨liftQ q * h, ?_, hzh⟩
    rw [QuotientGroup.mk_mul, hliftQ, (QuotientGroup.eq_one_iff h).mpr hh, mul_one]
  let pairRep : Sym2 (G ⧸ H) → G ⧸ H := fun p ↦
    if hp : ∃ q : G ⧸ H, p = s(q, q⁻¹) then Classical.choose hp else 1
  have hpairRep : ∀ q : G ⧸ H, pairRep s(q, q⁻¹) = q ∨ pairRep s(q, q⁻¹) = q⁻¹ := fun q ↦ by
    have hex : ∃ q' : G ⧸ H, s(q, q⁻¹) = s(q', q'⁻¹) := ⟨q, rfl⟩
    have hspec : s(q, q⁻¹) = s(pairRep s(q, q⁻¹), (pairRep s(q, q⁻¹))⁻¹) := by
      simp only [pairRep, hex, ↓reduceDIte]; exact Classical.choose_spec hex
    exact (Sym2.eq_iff.mp hspec.symm).imp And.left And.left
  let σ : G ⧸ H → G := fun q ↦
    if q = 1 then 1 else if hq : q = q⁻¹ then Classical.choose (hex_inv q hq)
    else if q = pairRep s(q, q⁻¹) then liftQ (pairRep s(q, q⁻¹)) else (liftQ (pairRep s(q, q⁻¹)))⁻¹
  have hσ1 : σ 1 = 1 := by simp [σ]
  have hσ_mk : ∀ q : G ⧸ H, QuotientGroup.mk (σ q) = q := fun q ↦ by
    dsimp only [σ]; split_ifs with hq1 hqi hqp
    · subst hq1; exact QuotientGroup.mk_one H
    · exact (Classical.choose_spec (hex_inv q hqi)).1
    · rw [← hqp, hliftQ]
    · rw [QuotientGroup.mk_inv, hliftQ]
      exact (hpairRep q).elim (fun h1 ↦ False.elim (hqp h1.symm)) fun h1 ↦ by rw [h1, inv_inv]
  have hσ_fixed : ∀ (x : G ⧸ H), x ≠ 1 → ∀ (hx : x = x⁻¹),
      σ x = Classical.choose (hex_inv x hx) := fun x hx1 hxi ↦ by
    dsimp only [σ]; split_ifs with h1 <;> [exact False.elim (hx1 h1); rfl]
  have hσ_pair : ∀ (x : G ⧸ H), x ≠ 1 → x ≠ x⁻¹ →
      σ x = if x = pairRep s(x, x⁻¹) then liftQ (pairRep s(x, x⁻¹))
            else (liftQ (pairRep s(x, x⁻¹)))⁻¹ := fun x hx1 hxi ↦ by
    dsimp only [σ]; split_ifs with h1 <;> first | exact False.elim (hx1 h1) | rfl
  have hσ_inv : ∀ q : G ⧸ H, (σ q)⁻¹ = σ q⁻¹ := fun q ↦ by
    by_cases hq1 : q = 1
    · rw [hq1, inv_one, hσ1, inv_one]
    · by_cases hqi : q = q⁻¹
      · conv_rhs => rw [← hqi]
        rw [hσ_fixed q hq1 hqi]
        have hz2 := (Classical.choose_spec (hex_inv q hqi)).2
        rw [sq] at hz2; exact mul_eq_one_iff_inv_eq.mp hz2
      · have hsym : s(q⁻¹, (q⁻¹)⁻¹) = s(q, q⁻¹) := by rw [inv_inv, Sym2.eq_swap]
        rw [hσ_pair q hq1 hqi,
          hσ_pair q⁻¹ (inv_ne_one.mpr hq1) (by rw [inv_inv]; exact Ne.symm hqi), hsym]
        by_cases hqp : q = pairRep s(q, q⁻¹)
        · have hqp' : q⁻¹ ≠ pairRep s(q, q⁻¹) := fun h ↦ hqi (hqp.trans h.symm)
          split_ifs; rfl
        · have hqp' : q⁻¹ = pairRep s(q, q⁻¹) := ((hpairRep q).resolve_left (Ne.symm hqp)).symm
          split_ifs; exact inv_inv _
  let R : Set G := σ '' {q : G ⧸ H | q ≠ 1}
  have hR_inv : R⁻¹ = R := by
    ext x; simp only [R, Set.mem_inv, Set.mem_image, Set.mem_ofPred_eq]
    refine ⟨fun ⟨q, hq, hxq⟩ ↦ ⟨q⁻¹, inv_ne_one.mpr hq, by rw [← hσ_inv q, hxq, inv_inv]⟩, ?_⟩
    rintro ⟨q, hq, rfl⟩; exact ⟨q⁻¹, inv_ne_one.mpr hq, (hσ_inv q).symm⟩
  have hR_one : (1 : G) ∉ R := fun ⟨q, hq, hσq⟩ ↦
    hq (by rw [← hσ_mk q, hσq, QuotientGroup.mk_one H])
  have hR_union : R ∪ {1} = Set.range σ := by
    ext x; simp only [R, Set.mem_union, Set.mem_image, Set.mem_ofPred_eq, Set.mem_singleton_iff,
      Set.mem_range]
    refine ⟨fun h ↦ h.elim (fun ⟨q, _, hq⟩ ↦ ⟨q, hq⟩) fun hx ↦ ⟨1, hx ▸ hσ1⟩, ?_⟩
    rintro ⟨q, rfl⟩
    by_cases hq1 : q = 1 <;> [exact Or.inr (hq1 ▸ hσ1); exact Or.inl ⟨q, hq1, rfl⟩]
  exact ⟨R, hR_inv, hR_one, hR_union ▸ isComplement_range_of_section H σ hσ_mk⟩

/-- **Normal involutive-coset criterion (Huang–Xia–Zhou 2018)**: a normal subgroup `H ⊴ G` is a
perfect code in `leftCayley R` for some inverse-closed `R ⊆ G \ {1}` if and only if every `g : G`
with `g ^ 2 ∈ H` admits `h ∈ H` satisfying `(g * h) ^ 2 = 1`. -/
theorem exists_isPerfectCode_leftCayley_iff_forall_sq_mem {G : Type*} [Group G]
    (H : Subgroup G) [H.Normal] :
    (∃ R : Set G, R⁻¹ = R ∧ (1 : G) ∉ R ∧ (leftCayley R).IsPerfectCode (H : Set G)) ↔
      ∀ g : G, g ^ 2 ∈ H → ∃ h ∈ H, (g * h) ^ 2 = 1 := by
  refine ⟨?_, fun hsq ↦ ?_⟩
  · rintro ⟨R, hR, hR₁, hperf⟩ g hg2
    have hcomp := (isPerfectCode_leftCayley_iff_isComplement hR hR₁ H).mp hperf
    by_cases hg : g ∈ H
    · exact ⟨g⁻¹, H.inv_mem hg, by simp⟩
    · obtain ⟨⟨⟨r, hr⟩, ⟨h₁, hh₁⟩⟩, hmul, _⟩ := hcomp.existsUnique g
      have hrR : r ∈ R := hr.resolve_right fun hr1 : r = 1 ↦ by
        change r * h₁ = g at hmul; rw [hr1, one_mul] at hmul; exact hg (hmul ▸ hh₁)
      have hrinvR : r⁻¹ ∈ R := hR ▸ Set.inv_mem_inv.mpr hrR
      have hmk_r : (QuotientGroup.mk r : G ⧸ H) = QuotientGroup.mk g := by
        rw [← hmul, QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff h₁).mpr hh₁, mul_one]
      have hr2_mem : r ^ 2 ∈ H := by
        rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, hmk_r, ← QuotientGroup.mk_pow]
        exact (QuotientGroup.eq_one_iff _).mpr hg2
      have hprod1 : (⟨r⁻¹, Set.mem_union_left _ hrinvR⟩ : ↥(R ∪ {1})).val *
          (⟨1, H.one_mem⟩ : ↥(H : Set G)).val = r⁻¹ := mul_one r⁻¹
      have hprod2 : (⟨r, Set.mem_union_left _ hrR⟩ : ↥(R ∪ {1})).val *
          (⟨(r ^ 2)⁻¹, H.inv_mem hr2_mem⟩ : ↥(H : Set G)).val = r⁻¹ := by
        change r * (r ^ 2)⁻¹ = r⁻¹; rw [sq, mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul]
      obtain ⟨_, _, huniq_inv⟩ := hcomp.existsUnique r⁻¹
      have heq := (huniq_inv (⟨r⁻¹, Set.mem_union_left _ hrinvR⟩, ⟨1, H.one_mem⟩) hprod1).trans
        (huniq_inv (⟨r, Set.mem_union_left _ hrR⟩, ⟨(r ^ 2)⁻¹, H.inv_mem hr2_mem⟩) hprod2).symm
      have hr_eq : r⁻¹ = r := Subtype.ext_iff.mp (Prod.ext_iff.mp heq).1
      refine ⟨h₁⁻¹, H.inv_mem hh₁, ?_⟩
      have hgh : g * h₁⁻¹ = r := (eq_mul_inv_of_mul_eq hmul).symm
      calc (g * h₁⁻¹) ^ 2 = r * r := by rw [hgh, sq]
        _ = r⁻¹ * r := by conv_lhs => arg 1; rw [← hr_eq]
        _ = 1 := inv_mul_cancel r
  · obtain ⟨R, hR, hR₁, hcomp⟩ := exists_inv_eq_self_isComplement_of_forall_sq_mem H hsq
    exact ⟨R, hR, hR₁, (isPerfectCode_leftCayley_iff_isComplement hR hR₁ H).mpr hcomp⟩

private lemma mem_sylow_two_of_pow_two_eq_one {G : Type*} [CommGroup G] (P : Sylow 2 G) {x : G}
    {k : ℕ} (hx : x ^ (2 ^ k) = 1) : x ∈ P := by
  have hp : IsPGroup 2 (Subgroup.zpowers x) := fun ⟨_, ⟨m, rfl⟩⟩ ↦ ⟨k, Subtype.ext <| by
    change (x ^ m) ^ (2 ^ k) = 1
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hx, one_zpow]⟩
  exact hp.le_sylow_of_normal P (Subgroup.mem_zpowers x)

/-- **Abelian Sylow `2`-subgroup reduction (Huang–Xia–Zhou 2018)**: in a finite abelian group `G`
with Sylow `2`-subgroup `P`, a subgroup `H ≤ G` is a Cayley subgroup perfect code of `G` if and
only if `H ∩ P` (`H.subgroupOf P`) is a Cayley subgroup perfect code of `P`. -/
theorem exists_isPerfectCode_leftCayley_iff_sylow {G : Type*} [CommGroup G] [Finite G]
    (P : Sylow 2 G) (H : Subgroup G) :
    (∃ R : Set G, R⁻¹ = R ∧ (1 : G) ∉ R ∧ (leftCayley R).IsPerfectCode (H : Set G)) ↔
      ∃ R_P : Set P, R_P⁻¹ = R_P ∧ (1 : P) ∉ R_P ∧
        (leftCayley R_P).IsPerfectCode (H.subgroupOf P : Set P) := by
  rw [exists_isPerfectCode_leftCayley_iff_forall_sq_mem H,
    exists_isPerfectCode_leftCayley_iff_forall_sq_mem (H.subgroupOf (P : Subgroup G))]
  refine ⟨fun hG g hg2 ↦ ?_, fun hP g hg2 ↦ ?_⟩
  · obtain ⟨h, hh, hgh⟩ := hG g.val hg2
    obtain ⟨r, hr⟩ := P.isPGroup g
    have hh_pow : h ^ (2 ^ (r + 1)) = 1 := by
      have hh2 : h ^ 2 = ((g.val) ^ 2)⁻¹ := eq_inv_of_mul_eq_one_right (by rwa [mul_pow] at hgh)
      have hg_pow : (g.val) ^ (2 ^ r) = 1 := congrArg Subtype.val hr
      rw [pow_succ', pow_mul, hh2, inv_pow, ← pow_mul, mul_comm, pow_mul, hg_pow, one_pow, inv_one]
    exact ⟨⟨h, mem_sylow_two_of_pow_two_eq_one P hh_pow⟩, hh, Subtype.ext hgh⟩
  · obtain ⟨k, m, hm_odd, hn_eq⟩ := Nat.exists_eq_two_pow_mul_odd (orderOf_pos g).ne'
    have hcop : IsCoprime ((2 : ℤ) ^ k) (m : ℤ) := by
      simpa [Nat.cast_pow] using (hm_odd.coprime_two_left.pow_left k).isCoprime
    obtain ⟨u, v, huv⟩ := hcop
    let gp : G := g ^ (v * (m : ℤ))
    let gq : G := g ^ (u * (2 : ℤ) ^ k)
    have hgp_gq : gp * gq = g := by dsimp only [gp, gq]; rw [← zpow_add, add_comm, huv, zpow_one]
    have hgp_pow : gp ^ (2 ^ k) = 1 := by
      dsimp only [gp]; rw [← zpow_natCast, ← zpow_mul]
      have hexp : v * (m : ℤ) * ((2 ^ k : ℕ) : ℤ) = ((orderOf g : ℕ) : ℤ) * v := by
        rw [hn_eq, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]; ring
      rw [hexp, zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow]
    have hgp_P : gp ∈ P := mem_sylow_two_of_pow_two_eq_one P hgp_pow
    have hgp2_H : gp ^ 2 ∈ H := by
      dsimp only [gp]; rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
      exact H.zpow_mem hg2 _
    obtain ⟨hp, hhp, hgp_hp⟩ := hP ⟨gp, hgp_P⟩ hgp2_H
    have hgq_pow : gq ^ m = 1 := by
      dsimp only [gq]; rw [← zpow_natCast, ← zpow_mul]
      have hexp : u * (2 : ℤ) ^ k * (m : ℤ) = ((orderOf g : ℕ) : ℤ) * u := by
        rw [hn_eq, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]; ring
      rw [hexp, zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow]
    have hgq2_H : gq ^ 2 ∈ H := by
      dsimp only [gq]; rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
      exact H.zpow_mem hg2 _
    obtain ⟨t, rfl⟩ := hm_odd
    have hgq_H : gq ∈ H := by
      have heq : (gq ^ 2) ^ t * gq = 1 := by rw [← pow_mul, ← pow_succ, hgq_pow]
      rw [eq_inv_of_mul_eq_one_right heq]; exact H.inv_mem (H.pow_mem hgq2_H t)
    refine ⟨hp.val * gq⁻¹, H.mul_mem hhp (H.inv_mem hgq_H), ?_⟩
    rw [← hgp_gq, mul_assoc gp gq, mul_left_comm gq hp.val gq⁻¹, mul_inv_cancel, mul_one]
    exact congrArg Subtype.val hgp_hp

section DirectProduct

variable {G : Type*} [CommGroup G] {P : Sylow 2 G} {ι : Type*} [Fintype ι] {a : ι → G}

/-- Canonical multiplicative isomorphism from the direct product of independent cyclic subgroups
`Subgroup.zpowers (a i)` onto `P` when their supremum equals `P`. -/
noncomputable def directProductCyclicEquiv
    (h_indep : iSupIndep (fun i ↦ Subgroup.zpowers (a i)))
    (h_sup : (⨆ i, Subgroup.zpowers (a i)) = (P : Subgroup G)) :
    ((i : ι) → Subgroup.zpowers (a i)) ≃* P := by
  let hcomm : Pairwise fun i j : ι ↦
      ∀ x y : G, x ∈ Subgroup.zpowers (a i) → y ∈ Subgroup.zpowers (a j) → Commute x y :=
    fun _ _ _ x y _ _ ↦ Commute.all x y
  let φ := Subgroup.noncommPiCoprod hcomm
  have hφ : ∀ f : (i : ι) → Subgroup.zpowers (a i), φ f = ∏ i, (f i : G) := fun f ↦ by
    rw [Subgroup.noncommPiCoprod_apply, Finset.noncommProd_eq_prod]
  have hmem : ∀ f : (i : ι) → Subgroup.zpowers (a i), (∏ i, (f i : G)) ∈ P := fun f ↦ by
    change (∏ i, (f i : G)) ∈ (P : Subgroup G)
    rw [← h_sup, ← Subgroup.noncommPiCoprod_range (hcomm := hcomm)]; exact ⟨f, hφ f⟩
  let ψ : ((i : ι) → Subgroup.zpowers (a i)) →* P :=
    { toFun := fun f ↦ ⟨∏ i, (f i : G), hmem f⟩
      map_one' := Subtype.ext Finset.prod_const_one
      map_mul' := fun f g ↦ Subtype.ext Finset.prod_mul_distrib }
  refine MulEquiv.ofBijective ψ ⟨fun f₁ f₂ heq ↦
    Subgroup.injective_noncommPiCoprod_of_iSupIndep (hcomm := hcomm) h_indep ?_, fun p ↦ ?_⟩
  · rw [hφ, hφ]; exact congrArg Subtype.val heq
  · obtain ⟨f, hf⟩ : p.val ∈ φ.range := by
      rw [Subgroup.noncommPiCoprod_range, h_sup]; exact p.property
    exact ⟨f, Subtype.ext ((hφ f).symm.trans hf)⟩

@[simp]
theorem coe_directProductCyclicEquiv_apply
    (h_indep : iSupIndep (fun i ↦ Subgroup.zpowers (a i)))
    (h_sup : (⨆ i, Subgroup.zpowers (a i)) = (P : Subgroup G))
    (f : (i : ι) → Subgroup.zpowers (a i)) :
    ((directProductCyclicEquiv h_indep h_sup f : P) : G) = ∏ i, (f i : G) := rfl

/-- The `i`-th coordinate projection homomorphism `P →* Subgroup.zpowers (a i)` associated to an
internal direct-product decomposition `P = ∏ i, ⟨a i⟩`. -/
noncomputable def directFactorProj
    (h_indep : iSupIndep (fun i ↦ Subgroup.zpowers (a i)))
    (h_sup : (⨆ i, Subgroup.zpowers (a i)) = (P : Subgroup G)) (i : ι) :
    P →* Subgroup.zpowers (a i) :=
  (Pi.evalMonoidHom (fun j ↦ Subgroup.zpowers (a j)) i).comp
    (directProductCyclicEquiv h_indep h_sup).symm.toMonoidHom

/-- Coordinate projection of `directProductCyclicEquiv` recovers the `i`-th tuple entry. -/
theorem directFactorProj_directProductCyclicEquiv
    (h_indep : iSupIndep (fun i ↦ Subgroup.zpowers (a i)))
    (h_sup : (⨆ i, Subgroup.zpowers (a i)) = (P : Subgroup G))
    (f : (i : ι) → Subgroup.zpowers (a i)) (i : ι) :
    directFactorProj h_indep h_sup i (directProductCyclicEquiv h_indep h_sup f) = f i := by
  simp [directFactorProj]

@[simp]
theorem directFactorProj_mulSingle_same [DecidableEq ι]
    (h_indep : iSupIndep (fun i ↦ Subgroup.zpowers (a i)))
    (h_sup : (⨆ i, Subgroup.zpowers (a i)) = (P : Subgroup G))
    (i : ι) (x : Subgroup.zpowers (a i)) :
    directFactorProj h_indep h_sup i
      (directProductCyclicEquiv h_indep h_sup (Pi.mulSingle i x)) = x := by
  rw [directFactorProj_directProductCyclicEquiv, Pi.mulSingle_eq_same]

@[simp]
theorem directFactorProj_mulSingle_ne [DecidableEq ι]
    (h_indep : iSupIndep (fun i ↦ Subgroup.zpowers (a i)))
    (h_sup : (⨆ i, Subgroup.zpowers (a i)) = (P : Subgroup G))
    {i j : ι} (hij : i ≠ j) (x : Subgroup.zpowers (a j)) :
    directFactorProj h_indep h_sup i
      (directProductCyclicEquiv h_indep h_sup (Pi.mulSingle j x)) = 1 := by
  rw [directFactorProj_directProductCyclicEquiv, Pi.mulSingle_eq_of_ne hij]

@[simp]
theorem prod_coe_directFactorProj
    (h_indep : iSupIndep (fun i ↦ Subgroup.zpowers (a i)))
    (h_sup : (⨆ i, Subgroup.zpowers (a i)) = (P : Subgroup G)) (p : P) :
    (∏ i, (directFactorProj h_indep h_sup i p : G)) = (p : G) := by
  let f := (directProductCyclicEquiv h_indep h_sup).symm p
  have hp : p = directProductCyclicEquiv h_indep h_sup f :=
    ((directProductCyclicEquiv h_indep h_sup).apply_symm_apply p).symm
  conv_lhs => arg 2; ext i; rw [hp, directFactorProj_directProductCyclicEquiv]
  rw [← coe_directProductCyclicEquiv_apply h_indep h_sup f, ← hp]

end DirectProduct

/-- Canonical multiplicative equivalence between `↥(H.subgroupOf K)` and `↥(H ⊓ K)`. -/
@[simps]
def subgroupOfInfEquiv {G : Type*} [Group G] (H K : Subgroup G) :
    ↥(H.subgroupOf K) ≃* ↥(H ⊓ K) :=
  { toFun := fun x ↦ ⟨x.val.val, x.property, x.val.property⟩, invFun :=
      fun y ↦ ⟨⟨y.val, y.property.2⟩, y.property.1⟩,
    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_mul' := fun _ _ ↦ rfl }

/-- `H.subgroupOf K` is cyclic if and only if the intersection `H ⊓ K` is cyclic. -/
theorem isCyclic_subgroupOf_iff_inf {G : Type*} [Group G] (H K : Subgroup G) :
    IsCyclic ↥(H.subgroupOf K) ↔ IsCyclic ↥(H ⊓ K) :=
  ⟨fun _ ↦ isCyclic_of_surjective _ (subgroupOfInfEquiv H K).surjective,
   fun _ ↦ isCyclic_of_surjective _ (subgroupOfInfEquiv H K).symm.surjective⟩

private lemma exists_nonsquare_in_subgroupOf_sylow_two {G : Type*} [CommGroup G] [Finite G]
    (P : Sylow 2 G) {H : Subgroup G} (hbot : H ⊓ (P : Subgroup G) ≠ ⊥) :
    ∃ x : ↥(H.subgroupOf (P : Subgroup G)),
      ∀ y : ↥(H.subgroupOf (P : Subgroup G)), y ^ 2 ≠ x := by
  let M : Subgroup P := H.subgroupOf (P : Subgroup G)
  obtain ⟨g₀, hg₀_ne⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hbot
  let w : M := ⟨⟨g₀.val, g₀.property.2⟩, g₀.property.1⟩
  have hw_ne : w ≠ 1 := fun hw ↦ hg₀_ne (Subtype.ext (congrArg (fun z : M ↦ z.val.val) hw))
  obtain ⟨k, hk⟩ := P.isPGroup w.val
  obtain ⟨t, _, ht_eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
    (orderOf_dvd_iff_pow_eq_one.mpr (Subtype.ext hk : w ^ (2 ^ k) = 1))
  have ht_pos : 1 ≤ t := by
    by_contra! ht0
    rw [Nat.lt_one_iff.mp ht0, pow_zero, orderOf_eq_one_iff] at ht_eq
    exact hw_ne ht_eq
  let u : M := w ^ (2 ^ (t - 1))
  have hu_sq : u ^ 2 = 1 := by
    dsimp only [u]
    rw [← pow_mul, ← pow_succ, Nat.sub_add_cancel ht_pos, ← ht_eq, pow_orderOf_eq_one]
  have hu_ne : u ≠ 1 := fun hu1 ↦ by
    have hle := orderOf_le_of_pow_eq_one (by positivity) hu1
    have hlt : 2 ^ (t - 1) < 2 ^ t := Nat.pow_lt_pow_right (by omega) (by omega)
    omega
  have hnot_inj : ¬ Function.Injective (fun y : M ↦ y ^ 2) := fun hinj ↦
    hu_ne (hinj (hu_sq.trans (one_pow 2).symm))
  simpa [Function.Surjective] using Finite.injective_iff_surjective.not.mp hnot_inj

/-- **Necessary projection condition for abelian Cayley subgroup perfect codes
(Huang–Xia–Zhou 2018)**: if the Sylow `2`-subgroup `P` of a finite abelian group `G` is the
internal direct product of cyclic subgroups `⟨a i⟩` of orders `2 ^ m i` and `H ≤ G` is a perfect
code in `leftCayley R` (`R⁻¹ = R`, `1 ∉ R`), then either `H ⊓ P = ⊥` or `H ⊓ P` projects
surjectively onto at least one direct factor `⟨a i⟩`. -/
theorem eq_bot_or_exists_surjective_directFactorProj_of_isPerfectCode_leftCayley
    {G : Type*} [CommGroup G] [Finite G] {P : Sylow 2 G} {ι : Type*} [Fintype ι]
    {a : ι → G} {m : ι → ℕ}
    (h_indep : iSupIndep (fun i ↦ Subgroup.zpowers (a i)))
    (h_sup : (⨆ i, Subgroup.zpowers (a i)) = (P : Subgroup G))
    (ha : ∀ i, orderOf (a i) = 2 ^ m i)
    {R : Set G} (hR : R⁻¹ = R) (hR₁ : (1 : G) ∉ R) {H : Subgroup G}
    (hperf : (leftCayley R).IsPerfectCode (H : Set G)) :
    H ⊓ (P : Subgroup G) = ⊥ ∨
      ∃ i : ι, Function.Surjective
        (fun x : ↥(H.subgroupOf P) ↦ directFactorProj h_indep h_sup i x.val) := by
  by_cases hbot : H ⊓ (P : Subgroup G) = ⊥
  · exact Or.inl hbot
  · right
    let M : Subgroup P := H.subgroupOf (P : Subgroup G)
    obtain ⟨x, hx_nonsq⟩ := exists_nonsquare_in_subgroupOf_sylow_two P hbot
    have hsq_P : ∀ p : P, p ^ 2 ∈ M → ∃ h ∈ M, (p * h) ^ 2 = 1 :=
      (exists_isPerfectCode_leftCayley_iff_forall_sq_mem M).mp
        ((exists_isPerfectCode_leftCayley_iff_sylow P H).mp ⟨R, hR, hR₁, hperf⟩)
    have hnot_all_sq :
        ¬ ∀ i : ι, ∃ z : Subgroup.zpowers (a i), z ^ 2 =
            directFactorProj h_indep h_sup i x.val := by
      intro hall
      choose f hf using hall
      let p : P := directProductCyclicEquiv h_indep h_sup f
      have hp2 : p ^ 2 = x.val := by
        apply (directProductCyclicEquiv h_indep h_sup).symm.injective
        funext i
        change directFactorProj h_indep h_sup i (p ^ 2) = directFactorProj h_indep h_sup i x.val
        rw [map_pow, directFactorProj_directProductCyclicEquiv, hf i]
      obtain ⟨h, hhM, hph⟩ := hsq_P p (hp2 ▸ x.property)
      refine hx_nonsq ⟨h⁻¹, M.inv_mem hhM⟩ (Subtype.ext ?_)
      change (h⁻¹) ^ 2 = x.val
      have hmul_one : p ^ 2 * h ^ 2 = 1 := by rwa [mul_pow] at hph
      rw [← hp2, inv_pow, eq_inv_of_mul_eq_one_right hmul_one, inv_inv]
    push Not at hnot_all_sq
    obtain ⟨i, hi⟩ := hnot_all_sq
    let c := directFactorProj h_indep h_sup i x.val
    obtain ⟨r, hr⟩ := c.property
    have hr_odd : Odd r := by
      rw [← Int.not_even_iff_odd]; rintro ⟨s, rfl⟩
      refine hi ⟨a i ^ s, Subgroup.zpow_mem_zpowers (a i) s⟩ (Subtype.ext ?_)
      change (a i ^ s) ^ 2 = (c : G)
      have hs2 : s * ((2 : ℕ) : ℤ) = s + s := by push_cast; ring
      rw [← zpow_natCast, ← zpow_mul, hs2]; exact hr
    obtain ⟨k₀, hk₀⟩ := hr_odd
    have hcop2 : IsCoprime r (2 : ℤ) := ⟨1, -k₀, by omega⟩
    obtain ⟨u₀, v₀, huv₀⟩ := hcop2.pow_right (n := m i)
    have hai_pow : a i ^ ((2 : ℤ) ^ m i) = 1 := by
      rw [← Nat.cast_ofNat, ← Nat.cast_pow, zpow_natCast, ← ha i, pow_orderOf_eq_one]
    have hcu : (c : G) ^ u₀ = a i := by
      rw [← hr, ← zpow_mul, mul_comm r u₀]
      calc a i ^ (u₀ * r) = a i ^ (u₀ * r) * (a i ^ ((2 : ℤ) ^ m i)) ^ v₀ := by
            rw [hai_pow, one_zpow, mul_one]
        _ = a i ^ (u₀ * r + v₀ * (2 : ℤ) ^ m i) := by rw [← zpow_mul, mul_comm _ v₀, ← zpow_add]
        _ = a i := by rw [huv₀, zpow_one]
    refine ⟨i, fun ⟨_, ⟨s, rfl⟩⟩ ↦ ⟨x ^ (u₀ * s), Subtype.ext ?_⟩⟩
    change ((directFactorProj h_indep h_sup i (x.val ^ (u₀ * s)) : Subgroup.zpowers (a i)) : G) =
      a i ^ s
    rw [map_zpow]; change (c : G) ^ (u₀ * s) = a i ^ s; rw [zpow_mul, hcu]

/-- **Characterization of cyclic-intersection abelian Cayley subgroup perfect codes
(Huang–Xia–Zhou 2018)**: if the Sylow `2`-subgroup `P` of a finite abelian group `G` is the
internal direct product of nontrivial cyclic `2`-groups `⟨a i⟩` of orders `2 ^ m i` (`0 < m i`) and
`H.subgroupOf P` is cyclic, then `H` is a Cayley subgroup perfect code of `G` if and only if
`H ⊓ P = ⊥` or `H ⊓ P` projects surjectively onto at least one direct factor `⟨a i⟩`. -/
theorem exists_isPerfectCode_leftCayley_iff_of_isCyclic_inf_sylow
    {G : Type*} [CommGroup G] [Finite G] {P : Sylow 2 G} {ι : Type*} [Fintype ι]
    {a : ι → G} {m : ι → ℕ}
    (h_indep : iSupIndep (fun i ↦ Subgroup.zpowers (a i)))
    (h_sup : (⨆ i, Subgroup.zpowers (a i)) = (P : Subgroup G))
    (ha : ∀ i, orderOf (a i) = 2 ^ m i) (hm : ∀ i, 0 < m i)
    (H : Subgroup G) [IsCyclic ↥(H.subgroupOf P)] :
    (∃ R : Set G, R⁻¹ = R ∧ (1 : G) ∉ R ∧ (leftCayley R).IsPerfectCode (H : Set G)) ↔
      (H ⊓ (P : Subgroup G) = ⊥ ∨
        ∃ i : ι, Function.Surjective
          (fun x : ↥(H.subgroupOf P) ↦ directFactorProj h_indep h_sup i x.val)) := by
  refine ⟨fun ⟨R, hR, hR₁, hperf⟩ ↦
    eq_bot_or_exists_surjective_directFactorProj_of_isPerfectCode_leftCayley
      h_indep h_sup ha hR hR₁ hperf, fun hcond ↦ ?_⟩
  rw [exists_isPerfectCode_leftCayley_iff_sylow P H,
    exists_isPerfectCode_leftCayley_iff_forall_sq_mem (H.subgroupOf (P : Subgroup G))]
  intro g hg2
  rcases hcond with hbot | ⟨i₀, hsurj⟩
  · have hg2_bot : (g ^ 2).val ∈ H ⊓ (P : Subgroup G) := ⟨hg2, (g ^ 2).property⟩
    rw [hbot, Subgroup.mem_bot] at hg2_bot
    exact ⟨1, Subgroup.one_mem _, by rw [mul_one]; exact Subtype.ext hg2_bot⟩
  · let M : Subgroup P := H.subgroupOf (P : Subgroup G)
    obtain ⟨z, hz⟩ := IsCyclic.exists_generator (α := M)
    obtain ⟨r, hr⟩ := hz ⟨g ^ 2, hg2⟩
    have hg2_eq : z.val ^ r = g ^ 2 := congrArg Subtype.val hr
    obtain ⟨x₀, hx₀⟩ := hsurj ⟨a i₀, Subgroup.mem_zpowers (a i₀)⟩
    obtain ⟨s, hs⟩ := hz x₀
    let π := directFactorProj h_indep h_sup i₀
    have hπ_pow : ∀ w : Subgroup.zpowers (a i₀), w ^ (2 ^ m i₀) = 1 := by
      rintro ⟨_, ⟨t, rfl⟩⟩; apply Subtype.ext; change (a i₀ ^ t) ^ (2 ^ m i₀) = 1
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, ← ha i₀,
        pow_orderOf_eq_one, one_zpow]
    have hhm : 2 * 2 ^ (m i₀ - 1) = 2 ^ m i₀ := by rw [← pow_succ', Nat.sub_add_cancel (hm i₀)]
    have hai_zpow : a i₀ ^ (r * (2 ^ (m i₀ - 1) : ℤ)) = 1 := by
      have hgen_eq : (π z.val) ^ s = ⟨a i₀, Subgroup.mem_zpowers (a i₀)⟩ := by
        rw [← hx₀, ← hs]; exact (map_zpow π z.val s).symm
      have hexp : s * (r * (2 ^ (m i₀ - 1) : ℤ)) = r * ((2 ^ (m i₀ - 1) : ℕ) : ℤ) * s := by
        push_cast; ring
      refine congrArg Subtype.val (?_ :
        (⟨a i₀, Subgroup.mem_zpowers (a i₀)⟩ : Subgroup.zpowers (a i₀)) ^
          (r * (2 ^ (m i₀ - 1) : ℤ)) = 1)
      rw [← hgen_eq, ← zpow_mul, hexp, zpow_mul, zpow_mul, ← map_zpow, hg2_eq, map_pow,
        zpow_natCast, ← pow_mul, hhm, hπ_pow, one_zpow]
    have hdvd : ((orderOf (a i₀) : ℕ) : ℤ) ∣ r * (2 ^ (m i₀ - 1) : ℤ) :=
      orderOf_dvd_iff_zpow_eq_one.mpr hai_zpow
    rw [ha i₀, ← hhm, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, Nat.cast_ofNat] at hdvd
    obtain ⟨k, rfl⟩ : (2 : ℤ) ∣ r := (mul_dvd_mul_iff_right (by positivity)).mp hdvd
    refine ⟨(z ^ (-k)).val, (z ^ (-k)).property, ?_⟩
    have hzk : (z ^ (-k)).val = z.val ^ (-k) := rfl
    rw [hzk, mul_pow, ← hg2_eq, ← zpow_natCast, ← zpow_mul, ← zpow_add]
    have hzero_exp : 2 * k + -k * ((2 : ℕ) : ℤ) = 0 := by push_cast; ring
    rw [hzero_exp, zpow_zero]

/-! ### 4. Group Perfect Code Benchmarks -/

/-- Negative benchmark on $\mathbb{Z}/4\mathbb{Z}$: the unique subgroup of order `2` in
`Multiplicative (ZMod 4)` is not a perfect code in any `leftCayley` graph over
`Multiplicative (ZMod 4)`. -/
theorem not_exists_isPerfectCode_leftCayley_zmod_four_two :
    ¬ ∃ R : Set (Multiplicative (ZMod 4)), R⁻¹ = R ∧ (1 : Multiplicative (ZMod 4)) ∉ R ∧
      (leftCayley R).IsPerfectCode
        (Subgroup.zpowers (Multiplicative.ofAdd (2 : ZMod 4)) : Set (Multiplicative (ZMod 4))) := by
  rw [exists_isPerfectCode_leftCayley_iff_forall_sq_mem]; push Not
  refine ⟨Multiplicative.ofAdd 1, ⟨1, rfl⟩, ?_⟩
  rintro _ ⟨k, rfl⟩ heq
  have hadd := congrArg Multiplicative.toAdd heq
  rw [toAdd_pow, toAdd_mul, toAdd_zpow, toAdd_ofAdd, toAdd_ofAdd, toAdd_one, smul_add,
    smul_comm (2 : ℕ) k] at hadd
  have h21 : (2 : ℕ) • (1 : ZMod 4) = 2 := by decide
  have h22 : (2 : ℕ) • (2 : ZMod 4) = 0 := by decide
  rw [h21, h22, smul_zero, add_zero] at hadd
  exact absurd hadd (by decide)

/-- Positive benchmark on $(\mathbb{Z}/2\mathbb{Z}) \times (\mathbb{Z}/4\mathbb{Z})$: the cyclic
diagonal subgroup generated by `(1, 2)` is a Cayley subgroup perfect code. -/
theorem exists_isPerfectCode_leftCayley_zmod_two_prod_zmod_four_diag :
    ∃ R : Set (Multiplicative (ZMod 2 × ZMod 4)),
      R⁻¹ = R ∧ (1 : Multiplicative (ZMod 2 × ZMod 4)) ∉ R ∧
      (leftCayley R).IsPerfectCode
        (Subgroup.zpowers (Multiplicative.ofAdd ((1, 2) : ZMod 2 × ZMod 4)) :
          Set (Multiplicative (ZMod 2 × ZMod 4))) := by
  rw [exists_isPerfectCode_leftCayley_iff_forall_sq_mem]
  intro g ⟨k, hk⟩
  refine ⟨1, Subgroup.one_mem _, ?_⟩
  rw [mul_one]; apply Multiplicative.toAdd.injective; rw [toAdd_one]
  have hk_add := congrArg Multiplicative.toAdd hk
  rw [toAdd_zpow, toAdd_ofAdd, toAdd_pow] at hk_add
  have hfst0 : 2 • (Multiplicative.toAdd g).1 = (0 : ZMod 2) := by
    generalize (Multiplicative.toAdd g).1 = x; fin_cases x <;> decide
  have hk1 : k • (1 : ZMod 2) = 0 :=
    (congrArg Prod.fst hk_add : k • (1 : ZMod 2) = 2 • (Multiplicative.toAdd g).1).trans hfst0
  obtain ⟨m, rfl⟩ : Even k := (Int.even_or_odd k).resolve_right fun ⟨m, hm⟩ ↦ by
    have h20 : (2 : ℤ) • (1 : ZMod 2) = 0 := by decide
    have hm1 : k • (1 : ZMod 2) = 1 := by
      rw [hm, add_zsmul, mul_comm, mul_zsmul, h20, smul_zero, one_zsmul, zero_add]
    exact absurd (hm1.symm.trans hk1) (by decide)
  rw [← hk, toAdd_zpow, toAdd_ofAdd, ← two_mul, mul_zsmul, smul_comm]
  have h2_pair : (2 : ℤ) • ((1, 2) : ZMod 2 × ZMod 4) = 0 := by decide
  rw [h2_pair, smul_zero]

/-- Sharpness benchmark on $(\mathbb{Z}/2\mathbb{Z}) \times (\mathbb{Z}/4\mathbb{Z})$: the
non-cyclic subgroup $(\mathbb{Z}/2\mathbb{Z}) \times 2(\mathbb{Z}/4\mathbb{Z})$ projects
surjectively onto $\mathbb{Z}/2\mathbb{Z}$ yet is not a Cayley subgroup perfect code, showing that
cyclicity cannot be dropped in `exists_isPerfectCode_leftCayley_iff_of_isCyclic_inf_sylow`. -/
theorem not_exists_isPerfectCode_leftCayley_zmod_two_prod_zmod_four_noncyclic :
    let H : Subgroup (Multiplicative (ZMod 2 × ZMod 4)) :=
      { carrier := {g | (Multiplicative.toAdd g).2 = 0 ∨ (Multiplicative.toAdd g).2 = 2}
        mul_mem' := fun {a b} ha hb ↦ by
          change (Multiplicative.toAdd (a * b)).2 = 0 ∨ (Multiplicative.toAdd (a * b)).2 = 2
          rw [toAdd_mul, Prod.snd_add]
          rcases ha with h1 | h1 <;> rcases hb with h2 | h2 <;> rw [h1, h2] <;> decide
        one_mem' := Or.inl rfl
        inv_mem' := fun {a} ha ↦ by
          change (Multiplicative.toAdd a⁻¹).2 = 0 ∨ (Multiplicative.toAdd a⁻¹).2 = 2
          rw [toAdd_inv, Prod.snd_neg]; rcases ha with h1 | h1 <;> rw [h1] <;> decide }
    ¬ ∃ R : Set (Multiplicative (ZMod 2 × ZMod 4)),
        R⁻¹ = R ∧ (1 : Multiplicative (ZMod 2 × ZMod 4)) ∉ R ∧
        (leftCayley R).IsPerfectCode (H : Set (Multiplicative (ZMod 2 × ZMod 4))) := by
  intro H; rw [exists_isPerfectCode_leftCayley_iff_forall_sq_mem]; push Not
  refine ⟨Multiplicative.ofAdd (0, 1), Or.inr (by decide), fun h hh heq ↦ ?_⟩
  have hsnd : (2 : ℕ) • ((1 : ZMod 4) + (Multiplicative.toAdd h).2) = 0 := by
    simpa [toAdd_pow, toAdd_mul] using
      congrArg (fun z : Multiplicative (ZMod 2 × ZMod 4) ↦ z.toAdd.2) heq
  have hy_mem : (Multiplicative.toAdd h).2 = 0 ∨ (Multiplicative.toAdd h).2 = 2 := hh
  rcases hy_mem with hy | hy <;> rw [hy] at hsnd <;> exact absurd hsnd (by decide)

end SubgroupPerfectCodes

end SimpleGraph
