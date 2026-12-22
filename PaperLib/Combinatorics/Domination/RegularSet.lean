module

public import PaperLib.Combinatorics.Domination.PerfectCode

/-!
# Regular Sets in Simple Graphs

Reusable theory of `(a, b)`-regular sets (also known as perfect `2`-colorings or
equitable `2`-partitions) on canonical Mathlib `SimpleGraph` carriers: `Set.encard`-based
definition on arbitrary (possibly infinite) graphs, `Set.ncard` and `Finset.card` finite
characterizations, isomorphism covariance, boundary and extreme-graph characterizations (`∅`,
`Set.univ`, `⊥`, `⊤`), exact equivalence between `(0, 1)`-regular sets and
`SimpleGraph.IsPerfectCode`, the regular-graph degree-balance identity, and positive/negative
small-cycle witnesses on $C_4$ and $C_6$.

## Main declarations

- **Definition and cardinality characterizations**: `SimpleGraph.IsRegularSet`,
  `SimpleGraph.isRegularSet_def`, `SimpleGraph.isRegularSet_iff`,
  `SimpleGraph.IsRegularSet.encard_inter_mem`, `SimpleGraph.IsRegularSet.encard_inter_notMem`,
  `SimpleGraph.IsRegularSet.ncard_inter_mem`, `SimpleGraph.IsRegularSet.ncard_inter_notMem`,
  `SimpleGraph.isRegularSet_iff_ncard_of_locallyFinite`, `SimpleGraph.isRegularSet_iff_ncard`,
  `SimpleGraph.isRegularSet_iff_card_filter`.
- **Invariance, extreme graphs, and perfect-code bridge**:
  `SimpleGraph.Iso.isRegularSet_image_iff`, `SimpleGraph.Iso.isRegularSet_preimage_iff`,
  `SimpleGraph.isRegularSet_empty_iff`, `SimpleGraph.isRegularSet_univ_iff`,
  `SimpleGraph.isRegularSet_univ_iff_isRegularOfDegree`, `SimpleGraph.isRegularSet_bot_iff`,
  `SimpleGraph.isRegularSet_top_iff`, `SimpleGraph.isRegularSet_top_iff_ncard`,
  `SimpleGraph.isRegularSet_zero_one_iff_isPerfectCode`,
  `SimpleGraph.IsPerfectCode.isRegularSet`, `SimpleGraph.IsRegularSet.isPerfectCode`.
- **Regular-graph degree-balance identity**:
  `SimpleGraph.IsRegularSet.le_of_isRegularOfDegree`,
  `SimpleGraph.IsRegularSet.natCard_mul_add_eq_of_isRegularOfDegree`,
  `SimpleGraph.IsRegularSet.natCard_mul_eq_of_isRegularOfDegree`,
  `SimpleGraph.IsRegularSet.natCard_mul_add_eq_card_of_isRegularOfDegree`,
  `SimpleGraph.IsRegularSet.natCard_mul_eq_card_of_isRegularOfDegree`.
- **Cycle witnesses**: `SimpleGraph.isRegularSet_cycleGraph_six_pair`,
  `SimpleGraph.isRegularSet_cycleGraph_six_triple`,
  `SimpleGraph.not_isRegularSet_cycleGraph_four`.

## References

* Yasamin Khaefi, Zeinab Akhlaghi, Behrooz Khosravi, *On the subgroup regular set in Cayley
  graphs*, arXiv:2308.11434 (2023) (source licensed under CC0 1.0).
-/

@[expose] public section

open scoped Finset

namespace SimpleGraph

/-! ### 1. Definition and Basic Characterizations -/

section ArbitraryGraph

variable {V W : Type*}

/-- A subset `C ⊆ V` is an **`(a, b)`-regular set** in a simple graph `G` if every vertex `v ∈ C`
has `a` neighbors in `C` and every vertex `v ∉ C` has `b` neighbors in `C`, measured via
`Set.encard` in `ℕ∞` so the definition applies to arbitrary (possibly infinite) graphs. -/
def IsRegularSet (G : SimpleGraph V) (a b : ℕ) (C : Set V) : Prop :=
  (∀ v ∈ C, (G.neighborSet v ∩ C).encard = a) ∧
    (∀ v ∉ C, (G.neighborSet v ∩ C).encard = b)

/-- Definitional unfolding of `SimpleGraph.IsRegularSet`. -/
theorem isRegularSet_def (G : SimpleGraph V) (a b : ℕ) (C : Set V) :
    G.IsRegularSet a b C =
      ((∀ v ∈ C, (G.neighborSet v ∩ C).encard = a) ∧
        (∀ v ∉ C, (G.neighborSet v ∩ C).encard = b)) := rfl

/-- Equivalence characterization of `SimpleGraph.IsRegularSet`. -/
@[simp, grind =]
theorem isRegularSet_iff {G : SimpleGraph V} {a b : ℕ} {C : Set V} :
    G.IsRegularSet a b C ↔
      (∀ v ∈ C, (G.neighborSet v ∩ C).encard = a) ∧
        (∀ v ∉ C, (G.neighborSet v ∩ C).encard = b) := Iff.rfl

/-- Every vertex inside an `(a, b)`-regular set `C` has extended-cardinality `a` neighbors in
`C`. -/
theorem IsRegularSet.encard_inter_mem {G : SimpleGraph V} {a b : ℕ} {C : Set V}
    (h : G.IsRegularSet a b C) {v : V} (hv : v ∈ C) :
    (G.neighborSet v ∩ C).encard = a := h.1 v hv

/-- Every vertex outside an `(a, b)`-regular set `C` has extended-cardinality `b` neighbors in
`C`. -/
theorem IsRegularSet.encard_inter_notMem {G : SimpleGraph V} {a b : ℕ} {C : Set V}
    (h : G.IsRegularSet a b C) {v : V} (hv : v ∉ C) :
    (G.neighborSet v ∩ C).encard = b := h.2 v hv

/-- Every vertex inside an `(a, b)`-regular set `C` has `Set.ncard` `a` neighbors in `C`. -/
theorem IsRegularSet.ncard_inter_mem {G : SimpleGraph V} {a b : ℕ} {C : Set V}
    (h : G.IsRegularSet a b C) {v : V} (hv : v ∈ C) :
    (G.neighborSet v ∩ C).ncard = a := by
  rw [Set.ncard_def, h.encard_inter_mem hv, ENat.toNat_natCast]

/-- Every vertex outside an `(a, b)`-regular set `C` has `Set.ncard` `b` neighbors in `C`. -/
theorem IsRegularSet.ncard_inter_notMem {G : SimpleGraph V} {a b : ℕ} {C : Set V}
    (h : G.IsRegularSet a b C) {v : V} (hv : v ∉ C) :
    (G.neighborSet v ∩ C).ncard = b := by
  rw [Set.ncard_def, h.encard_inter_notMem hv, ENat.toNat_natCast]

/-- On a locally finite graph, `C` is `(a, b)`-regular iff every `v ∈ C` has `Set.ncard` `a`
neighbors in `C` and every `v ∉ C` has `Set.ncard` `b` neighbors in `C`. -/
theorem isRegularSet_iff_ncard_of_locallyFinite {G : SimpleGraph V} [G.LocallyFinite]
    {a b : ℕ} {C : Set V} :
    G.IsRegularSet a b C ↔
      (∀ v ∈ C, (G.neighborSet v ∩ C).ncard = a) ∧
        (∀ v ∉ C, (G.neighborSet v ∩ C).ncard = b) := by
  have hfin : ∀ v : V, (G.neighborSet v ∩ C).Finite := fun v ↦
    (Set.toFinite (G.neighborSet v)).subset Set.inter_subset_left
  simp only [isRegularSet_iff]
  refine and_congr (forall₂_congr fun v _ ↦ ?_) (forall₂_congr fun v _ ↦ ?_)
  · rw [← (hfin v).cast_ncard_eq, Nat.cast_inj]
  · rw [← (hfin v).cast_ncard_eq, Nat.cast_inj]

/-! ### 2. Invariance, Extreme Graphs, and Perfect Codes -/

/-- Graph isomorphisms preserve and reflect `(a, b)`-regular sets under direct images. -/
theorem Iso.isRegularSet_image_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {a b : ℕ} {C : Set V} : H.IsRegularSet a b (e '' C) ↔ G.IsRegularSet a b C := by
  have hencard : ∀ v : V,
      (H.neighborSet (e v) ∩ (e '' C)).encard = (G.neighborSet v ∩ C).encard := fun v ↦ by
    rw [← e.image_neighborSet, ← Set.image_inter e.injective, e.injective.encard_image]
  simp only [isRegularSet_iff]
  refine ⟨fun ⟨hmem, hnot⟩ ↦ ⟨fun v hv ↦ ?_, fun v hv ↦ ?_⟩,
      fun ⟨hmem, hnot⟩ ↦ ⟨fun w hw ↦ ?_, fun w hw ↦ ?_⟩⟩
  · rw [← hencard v]
    exact hmem (e v) ⟨v, hv, rfl⟩
  · rw [← hencard v]
    exact hnot (e v) fun ⟨u, hu, heq⟩ ↦ hv (e.injective heq ▸ hu)
  · obtain ⟨v, hv, rfl⟩ := hw
    rw [hencard v]
    exact hmem v hv
  · have hsymm : e.symm w ∉ C := fun hmemC ↦ hw ⟨e.symm w, hmemC, e.apply_symm_apply w⟩
    have heq : H.neighborSet w ∩ (e '' C) = H.neighborSet (e (e.symm w)) ∩ (e '' C) := by
      rw [e.apply_symm_apply]
    rw [heq, hencard (e.symm w)]
    exact hnot (e.symm w) hsymm

/-- Graph isomorphisms preserve and reflect `(a, b)`-regular sets under preimages. -/
theorem Iso.isRegularSet_preimage_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {a b : ℕ} {D : Set W} : G.IsRegularSet a b (e ⁻¹' D) ↔ H.IsRegularSet a b D := by
  have hpre : e ⁻¹' D = e.symm '' D := Set.ext fun v ↦
    ⟨fun hv ↦ ⟨e v, hv, e.symm_apply_apply v⟩, by rintro ⟨w, hw, rfl⟩; simpa using hw⟩
  rw [hpre, e.symm.isRegularSet_image_iff]

/-- The empty set is `(a, b)`-regular in `G` if and only if `V` is empty or `b = 0`. Tagged
`@[simp high]` so it fires before `isRegularSet_iff` expands the predicate. -/
@[simp high]
theorem isRegularSet_empty_iff {G : SimpleGraph V} {a b : ℕ} :
    G.IsRegularSet a b ∅ ↔ IsEmpty V ∨ b = 0 := by
  simp only [isRegularSet_iff, Set.mem_empty_iff_false, IsEmpty.forall_iff,
    not_false_eq_true, Set.inter_empty, Set.encard_empty, forall_true_left]
  refine ⟨fun h ↦ or_iff_not_imp_left.mpr fun hne ↦ ?_,
    fun h ↦ ⟨fun _ ↦ trivial, fun v ↦ h.elim (fun _ ↦ isEmptyElim v) fun hb ↦ by simp [hb]⟩⟩
  obtain ⟨v⟩ := not_isEmpty_iff.mp hne
  exact Nat.cast_eq_zero.mp (h.2 v).symm

/-- `Set.univ` is `(a, b)`-regular in `G` if and only if every vertex `v : V` has neighbor-set
extended cardinality `a`. -/
theorem isRegularSet_univ_iff {G : SimpleGraph V} {a b : ℕ} :
    G.IsRegularSet a b Set.univ ↔ ∀ v : V, (G.neighborSet v).encard = a := by
  simp [isRegularSet_iff]

/-- On a locally finite graph `G`, `Set.univ` is `(a, b)`-regular in `G` if and only if `G` is
regular of degree `a`. -/
theorem isRegularSet_univ_iff_isRegularOfDegree {G : SimpleGraph V} [G.LocallyFinite]
    {a b : ℕ} : G.IsRegularSet a b Set.univ ↔ G.IsRegularOfDegree a := by
  rw [isRegularSet_univ_iff]
  simp [IsRegularOfDegree]

/-- On the edgeless graph `⊥`, a subset `C` is `(a, b)`-regular if and only if
`(C = ∅ ∨ a = 0) ∧ (C = Set.univ ∨ b = 0)`. Tagged `@[simp high]` so it fires before
`isRegularSet_iff` expands the predicate. -/
@[simp high]
theorem isRegularSet_bot_iff {a b : ℕ} {C : Set V} :
    (⊥ : SimpleGraph V).IsRegularSet a b C ↔ (C = ∅ ∨ a = 0) ∧ (C = Set.univ ∨ b = 0) := by
  simp only [isRegularSet_iff, neighborSet_bot, Set.empty_inter, Set.encard_empty]
  refine and_congr ⟨fun h ↦ or_iff_not_imp_left.mpr fun hne ↦ ?_, fun h v hv ↦ ?_⟩
    ⟨fun h ↦ or_iff_not_imp_left.mpr fun hne ↦ ?_, fun h v hv ↦ ?_⟩
  · obtain ⟨v, hv⟩ := Set.ne_empty_iff_nonempty.mp hne
    exact Nat.cast_eq_zero.mp (h v hv).symm
  · rcases h with rfl | rfl
    · exact absurd hv (Set.notMem_empty v)
    · rfl
  · obtain ⟨v, hv⟩ := (Set.ne_univ_iff_exists_notMem C).mp hne
    exact Nat.cast_eq_zero.mp (h v hv).symm
  · rcases h with rfl | rfl
    · exact absurd (Set.mem_univ v) hv
    · rfl

/-- On the complete graph `⊤`, a subset `C` is `(a, b)`-regular if and only if
`(C = ∅ ∨ C.encard = a + 1) ∧ (C = Set.univ ∨ C.encard = b)`. -/
theorem isRegularSet_top_iff {a b : ℕ} {C : Set V} :
    (⊤ : SimpleGraph V).IsRegularSet a b C ↔
      (C = ∅ ∨ C.encard = a + 1) ∧ (C = Set.univ ∨ C.encard = b) := by
  have hinter : ∀ v : V, (⊤ : SimpleGraph V).neighborSet v ∩ C = C \ {v} := fun v ↦ by
    ext w
    simp [and_comm]
  simp only [isRegularSet_iff, hinter]
  refine and_congr ⟨fun h ↦ or_iff_not_imp_left.mpr fun hne ↦ ?_, fun h v hv ↦ ?_⟩
    ⟨fun h ↦ or_iff_not_imp_left.mpr fun hne ↦ ?_, fun h v hv ↦ ?_⟩
  · obtain ⟨v, hv⟩ := Set.ne_empty_iff_nonempty.mp hne
    rw [← Set.encard_sdiff_singleton_add_one hv, h v hv]
  · rcases h with rfl | hcard
    · exact absurd hv (Set.notMem_empty v)
    · have hadd : (C \ {v}).encard + 1 = (a : ℕ∞) + 1 := by
        rw [Set.encard_sdiff_singleton_add_one hv, hcard]
      exact (ENat.addLECancellable_of_ne_top ENat.one_ne_top).inj_left.mp hadd
  · obtain ⟨v, hv⟩ := (Set.ne_univ_iff_exists_notMem C).mp hne
    rw [← Set.sdiff_singleton_eq_self hv, h v hv]
  · rcases h with rfl | hcard
    · exact absurd (Set.mem_univ v) hv
    · rw [Set.sdiff_singleton_eq_self hv, hcard]

/-- Equivalence between `(0, 1)`-regular sets and `SimpleGraph.IsPerfectCode` on an arbitrary
simple graph. -/
theorem isRegularSet_zero_one_iff_isPerfectCode {G : SimpleGraph V} {C : Set V} :
    G.IsRegularSet 0 1 C ↔ G.IsPerfectCode C := by
  rw [isRegularSet_iff, isPerfectCode_iff]
  refine and_congr ?_ (forall₂_congr fun v _ ↦ ?_)
  · simp only [Nat.cast_zero, Set.encard_eq_zero, Set.eq_empty_iff_forall_notMem,
      Set.mem_inter_iff, mem_neighborSet, not_and]
    refine ⟨fun h u hu v hv _ hadj ↦ h u hu v hadj hv, fun h u hu v hadj hv ↦ ?_⟩
    exact h hu hv (fun hEq ↦ G.loopless.irrefl u (hEq ▸ hadj)) hadj
  · simp only [Nat.cast_one, Set.encard_eq_one, Set.ext_iff, Set.mem_inter_iff,
      mem_neighborSet, Set.mem_singleton_iff, ExistsUnique]
    refine ⟨fun ⟨c, hc⟩ ↦ ?_, fun ⟨c, ⟨hc, hadj⟩, huniq⟩ ↦ ?_⟩
    · have hcc : G.Adj v c ∧ c ∈ C := (hc c).mpr rfl
      exact ⟨c, ⟨hcc.2, hcc.1⟩, fun c' hc' ↦ (hc c').mp ⟨hc'.2, hc'.1⟩⟩
    · exact ⟨c, fun w ↦ ⟨fun ⟨hwadj, hwc⟩ ↦ huniq w ⟨hwc, hwadj⟩,
        fun hweq ↦ hweq ▸ ⟨hadj, hc⟩⟩⟩

/-- Every perfect code of `G` is a `(0, 1)`-regular set of `G`. -/
theorem IsPerfectCode.isRegularSet {G : SimpleGraph V} {C : Set V} (h : G.IsPerfectCode C) :
    G.IsRegularSet 0 1 C :=
  isRegularSet_zero_one_iff_isPerfectCode.mpr h

/-- Every `(0, 1)`-regular set of `G` is a perfect code of `G`. -/
theorem IsRegularSet.isPerfectCode {G : SimpleGraph V} {C : Set V} (h : G.IsRegularSet 0 1 C) :
    G.IsPerfectCode C :=
  isRegularSet_zero_one_iff_isPerfectCode.mp h

/-- If a nonempty subset `C` is `(a, b)`-regular in a locally finite `k`-regular graph `G`, then
`a ≤ k`. -/
theorem IsRegularSet.le_of_isRegularOfDegree {G : SimpleGraph V} [G.LocallyFinite]
    {a b k : ℕ} {C : Set V} (hC : G.IsRegularSet a b C) (hreg : G.IsRegularOfDegree k)
    (hne : C.Nonempty) : a ≤ k := by
  obtain ⟨v, hv⟩ := hne
  have hle : (G.neighborSet v ∩ C).encard ≤ (G.neighborSet v).encard :=
    Set.encard_le_encard Set.inter_subset_left
  rw [hC.encard_inter_mem hv, G.encard_neighborSet, hreg v, Nat.cast_le] at hle
  exact hle

end ArbitraryGraph

/-! ### 3. Finite Characterizations and Regular-Graph Degree-Balance Identity -/

section FiniteGraph

variable {V : Type*} [Finite V]

/-- On a finite vertex type, `C` is `(a, b)`-regular in `G` if and only if every `v ∈ C` has
`Set.ncard` `a` neighbors in `C` and every `v ∉ C` has `Set.ncard` `b` neighbors in `C`. -/
theorem isRegularSet_iff_ncard {G : SimpleGraph V} {a b : ℕ} {C : Set V} :
    G.IsRegularSet a b C ↔
      (∀ v ∈ C, (G.neighborSet v ∩ C).ncard = a) ∧
        (∀ v ∉ C, (G.neighborSet v ∩ C).ncard = b) := by
  simp only [isRegularSet_iff]
  refine and_congr (forall₂_congr fun v _ ↦ ?_) (forall₂_congr fun v _ ↦ ?_)
  · rw [← (Set.toFinite _).cast_ncard_eq, Nat.cast_inj]
  · rw [← (Set.toFinite _).cast_ncard_eq, Nat.cast_inj]

/-- On a finite complete graph `⊤`, a subset `C` is `(a, b)`-regular if and only if
`(C = ∅ ∨ C.ncard = a + 1) ∧ (C = Set.univ ∨ C.ncard = b)`. -/
theorem isRegularSet_top_iff_ncard {a b : ℕ} {C : Set V} :
    (⊤ : SimpleGraph V).IsRegularSet a b C ↔
      (C = ∅ ∨ C.ncard = a + 1) ∧ (C = Set.univ ∨ C.ncard = b) := by
  rw [isRegularSet_top_iff, ← (Set.toFinite C).cast_ncard_eq,
    ← ENat.natCast_one, ← ENat.natCast_add, Nat.cast_inj, Nat.cast_inj]

/-- **Regular-graph degree-balance identity** (additive form, avoiding natural-number
subtraction): for a finite `k`-regular graph `G` and an `(a, b)`-regular set `C`,
`|C| * k + |C| * b = |C| * a + b * |V|`. -/
theorem IsRegularSet.natCard_mul_add_eq_of_isRegularOfDegree {G : SimpleGraph V}
    [G.LocallyFinite] {a b k : ℕ} {C : Set V} (hC : G.IsRegularSet a b C)
    (hreg : G.IsRegularOfDegree k) :
    Nat.card C * k + Nat.card C * b = Nat.card C * a + b * Nat.card V := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let Cfin : Finset V := C.toFinset
  let Dfin : Finset V := Cᶜ.toFinset
  have hCmem : ∀ v : V, v ∈ Cfin ↔ v ∈ C := fun v ↦ Set.mem_toFinset
  have hDmem : ∀ v : V, v ∈ Dfin ↔ v ∉ C := fun v ↦ by simp [Dfin]
  have hcardC : Cfin.card = Nat.card C := by
    rw [← Set.ncard_coe_finset, ← Nat.card_coe_set_eq]
    simp [Cfin]
  have hcardCD : Cfin.card + Dfin.card = Nat.card V := by
    have hdisj : Disjoint Cfin Dfin := by
      rw [Finset.disjoint_left]
      intro v hv hdv
      exact (hDmem v).mp hdv ((hCmem v).mp hv)
    have huniv : Cfin ∪ Dfin = Finset.univ := by
      ext v
      simp [Cfin, Dfin]
    rw [← Finset.card_union_of_disjoint hdisj, huniv, Finset.card_univ, Nat.card_eq_fintype_card]
  have hdegIn : ∀ v : V, #{w ∈ G.neighborFinset v | w ∈ Cfin} =
      (G.neighborSet v ∩ C).ncard := fun v ↦ by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext w
    simp [Cfin]
  have hdegIn_mem : ∀ v ∈ Cfin, #{w ∈ G.neighborFinset v | w ∈ Cfin} = a := fun v hv ↦ by
    rw [hdegIn v, hC.ncard_inter_mem ((hCmem v).mp hv)]
  have hdegIn_notMem : ∀ v ∈ Dfin, #{w ∈ G.neighborFinset v | w ∈ Cfin} = b := fun v hv ↦ by
    rw [hdegIn v, hC.ncard_inter_notMem ((hDmem v).mp hv)]
  have hsplit : ∀ v : V,
      #{w ∈ G.neighborFinset v | w ∈ Cfin} + #{w ∈ G.neighborFinset v | w ∉ Cfin} = k :=
    fun v ↦ by
      rw [Finset.card_filter_add_card_filter_not, G.card_neighborFinset_eq_degree, hreg v]
  have hdouble :
      (∑ u ∈ Cfin, #{w ∈ G.neighborFinset u | w ∉ Cfin}) =
        ∑ v ∈ Dfin, #{w ∈ G.neighborFinset v | w ∈ Cfin} := by
    have hL : ∀ u : V, #{w ∈ G.neighborFinset u | w ∉ Cfin} = #{v ∈ Dfin | G.Adj u v} :=
      fun u ↦ congrArg Finset.card <| Finset.ext fun v ↦ by
        simp [hDmem v, hCmem v, and_comm]
    have hR : ∀ v : V, #{w ∈ G.neighborFinset v | w ∈ Cfin} = #{u ∈ Cfin | G.Adj v u} :=
      fun v ↦ congrArg Finset.card <| Finset.ext fun u ↦ by
        simp [and_comm]
    simp_rw [hL, hR, Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
    simp [G.adj_comm]
  have hsum_add :
      (∑ u ∈ Cfin, #{w ∈ G.neighborFinset u | w ∈ Cfin}) +
          ∑ u ∈ Cfin, #{w ∈ G.neighborFinset u | w ∉ Cfin} =
        Cfin.card * k := by
    rw [← Finset.sum_add_distrib]
    simp_rw [hsplit]
    simp [Finset.sum_const]
  have hsum_in : (∑ u ∈ Cfin, #{w ∈ G.neighborFinset u | w ∈ Cfin}) = Cfin.card * a := by
    rw [Finset.sum_congr rfl hdegIn_mem, Finset.sum_const, smul_eq_mul]
  have hsum_out : (∑ v ∈ Dfin, #{w ∈ G.neighborFinset v | w ∈ Cfin}) = Dfin.card * b := by
    rw [Finset.sum_congr rfl hdegIn_notMem, Finset.sum_const, smul_eq_mul]
  rw [← hcardC, ← hcardCD]
  linarith [hsum_add, hsum_in, hsum_out, hdouble]

/-- **Regular-graph degree-balance identity** (subtracted form, guarded by `a ≤ k`): for a finite
`k`-regular graph `G` and an `(a, b)`-regular set `C` with `a ≤ k`,
`|C| * (k - a + b) = b * |V|`. -/
theorem IsRegularSet.natCard_mul_eq_of_isRegularOfDegree {G : SimpleGraph V} [G.LocallyFinite]
    {a b k : ℕ} {C : Set V} (hC : G.IsRegularSet a b C) (hreg : G.IsRegularOfDegree k)
    (ha : a ≤ k) :
    Nat.card C * (k - a + b) = b * Nat.card V := by
  have hadd := hC.natCard_mul_add_eq_of_isRegularOfDegree hreg
  have hmul : Nat.card C * (k - a) + Nat.card C * a = Nat.card C * k := by
    rw [← Nat.mul_add, Nat.sub_add_cancel ha]
  rw [Nat.mul_add]
  omega

end FiniteGraph

section FintypeGraph

variable {V : Type*} [Fintype V]

/-- On a `Fintype` vertex type with decidable adjacency and set membership, `C` is `(a, b)`-regular
in `G` if and only if the `Finset.filter` counts `#{w : V | G.Adj v w ∧ w ∈ C}` equal `a` for
`v ∈ C` and `b` for `v ∉ C`. -/
theorem isRegularSet_iff_card_filter {G : SimpleGraph V} [DecidableRel G.Adj]
    {a b : ℕ} {C : Set V} [DecidablePred (· ∈ C)] :
    G.IsRegularSet a b C ↔
      (∀ v ∈ C, #{w : V | G.Adj v w ∧ w ∈ C} = a) ∧
        (∀ v ∉ C, #{w : V | G.Adj v w ∧ w ∈ C} = b) := by
  have hcard : ∀ v : V,
      (G.neighborSet v ∩ C).encard = (#{w : V | G.Adj v w ∧ w ∈ C} : ℕ∞) := fun v ↦ by
    rw [← Set.encard_coe_eq_coe_finsetCard]
    congr 1
    ext w
    simp [mem_neighborSet]
  simp only [isRegularSet_iff, hcard, Nat.cast_inj]

/-- **Regular-graph degree-balance identity** (`Fintype.card`, additive form): for a `k`-regular
graph `G` on a `Fintype` vertex type `V` and an `(a, b)`-regular set `C`,
`|C| * k + |C| * b = |C| * a + b * Fintype.card V`. -/
theorem IsRegularSet.natCard_mul_add_eq_card_of_isRegularOfDegree {G : SimpleGraph V}
    [G.LocallyFinite] {a b k : ℕ} {C : Set V} (hC : G.IsRegularSet a b C)
    (hreg : G.IsRegularOfDegree k) :
    Nat.card C * k + Nat.card C * b = Nat.card C * a + b * Fintype.card V := by
  rw [← Nat.card_eq_fintype_card]
  exact hC.natCard_mul_add_eq_of_isRegularOfDegree hreg

/-- **Regular-graph degree-balance identity** (`Fintype.card`, subtracted form guarded by `a ≤ k`):
for a `k`-regular graph `G` on a `Fintype` vertex type `V` and an `(a, b)`-regular set `C` with
`a ≤ k`, `|C| * (k - a + b) = b * Fintype.card V`. -/
theorem IsRegularSet.natCard_mul_eq_card_of_isRegularOfDegree {G : SimpleGraph V}
    [G.LocallyFinite] {a b k : ℕ} {C : Set V} (hC : G.IsRegularSet a b C)
    (hreg : G.IsRegularOfDegree k) (ha : a ≤ k) :
    Nat.card C * (k - a + b) = b * Fintype.card V := by
  rw [← Nat.card_eq_fintype_card]
  exact hC.natCard_mul_eq_of_isRegularOfDegree hreg ha

end FintypeGraph

/-! ### 4. Small-Cycle Benchmarks -/

section CycleBenchmarks

/-- Positive witness: the antipodal pair `{0, 3}` is a `(0, 1)`-regular set (and perfect code) of
the `6`-cycle `cycleGraph 6`. -/
theorem isRegularSet_cycleGraph_six_pair :
    (cycleGraph 6).IsRegularSet 0 1 ({0, 3} : Set (Fin 6)) :=
  isPerfectCode_cycleGraph_six_pair.isRegularSet

/-- Positive witness: the even-vertex triple `{0, 2, 4}` is a `(0, 2)`-regular set of the
`6`-cycle `cycleGraph 6`. -/
theorem isRegularSet_cycleGraph_six_triple :
    (cycleGraph 6).IsRegularSet 0 2 ({0, 2, 4} : Set (Fin 6)) := by
  rw [isRegularSet_iff_card_filter]
  have hmem (v : Fin 6) : v ∈ ({0, 2, 4} : Set (Fin 6)) ↔ v = 0 ∨ v = 2 ∨ v = 4 := by simp
  simp only [hmem, cycleGraph_adj]
  decide

/-- Negative witness: the `4`-cycle `cycleGraph 4` (`2`-regular of order `4`, where `3 ∤ 4`) admits
no `(0, 1)`-regular set. -/
theorem not_isRegularSet_cycleGraph_four (C : Set (Fin 4)) :
    ¬ (cycleGraph 4).IsRegularSet 0 1 C := by
  intro hC
  have hreg : (cycleGraph 4).IsRegularOfDegree 2 :=
    fun v ↦ cycleGraph_degree_three_le (n := 1) (v := v)
  have hmul := hC.natCard_mul_eq_card_of_isRegularOfDegree hreg (Nat.zero_le 2)
  rw [Fintype.card_fin] at hmul
  omega

end CycleBenchmarks

end SimpleGraph
