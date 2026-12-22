module

public import Mathlib.Analysis.Asymptotics.Theta
public import PaperLib.Combinatorics.Digraph.Copy

/-!
# Oriented Graph Saturation and Semisaturation

Oriented-graph saturation and semisaturation host predicates, greedy saturation extension with
quantitative added-arc bounds, saturation and semisaturation extremal functions
`orientedSat n G` ($\mathrm{sat}_{\to}(n, G)$) and `orientedSemisat n G`
($\mathrm{ssat}_{\to}(n, G)$), isolated-vertex invariance, the bounded-vs-linear dichotomy for
oriented graphs with an isolated arc, and the universal `n / 2` semisaturation lower bound for
digraphs without isolated arcs.

## Main declarations

- `Digraph.CreatesNewCopy`, `Digraph.IsFree.createsNewCopy_iff`, `Digraph.IsOrientedSemisat`,
  `Digraph.IsOrientedSat`, `Digraph.IsOrientedSat.isOrientedSemisat`
- `Digraph.IsOriented.arcCount_le_choose_two`, `Digraph.exists_isOrientedSat_ge`,
  `Digraph.arcCount_le_add_card_of_forall_containsCopy`,
  `Digraph.arcCount_le_add_card_prod_of_forall_containsCopy`,
  `Digraph.arcCount_add_card_le_choose_two_of_forall_containsCopy`,
  `Digraph.exists_isOrientedSat_ge_arcCount_le`, `Digraph.exists_isOrientedSat_ge_arcCount_le_prod`
- `Digraph.orientedSatSet`, `Digraph.orientedSemisatSet`, `Digraph.orientedSat`,
  `Digraph.orientedSemisat`, `Digraph.orientedSatSet_nonempty_iff`,
  `Digraph.orientedSatSet_nonempty_of_arc`, `Digraph.orientedSemisatSet_nonempty`,
  `Digraph.orientedSemisat_le_orientedSat`, `Digraph.orientedSat_addIsoVertex`,
  `Digraph.orientedSemisat_addIsoVertex`
- `Digraph.isBigO_const_one_nat_iff`, `Digraph.isTheta_nonneg_atTop_iff`,
  `Digraph.containsCopy_sum_bot_iff`, `Digraph.IsOrientedSat.sum_bot_of_exists_two_isolated`,
  `Digraph.orientedSat_addIsoEdge_le_choose_sub`, `Digraph.orientedSat_addIsoEdge_le`,
  `Digraph.isBigO_id_orientedSat_of_hasIsolatedArc`,
  `Digraph.isBigO_one_orientedSat_iff_exists_two_isolated`,
  `Digraph.isBigO_one_orientedSat_addIsoEdge_iff`,
  `Digraph.dichotomy_orientedSat_of_hasIsolatedArc`,
  `Digraph.half_le_orientedSemisat_of_not_hasIsolatedArc`,
  `Digraph.half_le_orientedSat_of_not_hasIsolatedArc`
- `Digraph.orientedSat_singleArc`, `Digraph.orientedSemisat_singleArc`,
  `Digraph.exists_fin_three_not_hasIsolatedArc_half_le_orientedSemisat`

## References

* Vladimir Bošković, Balázs Keszegh, *Saturation and semisaturation of oriented graphs*,
  arXiv:2610.18600 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Asymptotics Filter Finset Function

namespace Digraph

section SaturationPredicates
variable {U V W : Type*}

/-- Inserting `(u, v)` into `H` creates a new copy of `G` if some copy
`f : G.Copy (H.insertArc u v)` uses the directed arc `(u, v)`. -/
def CreatesNewCopy (G : Digraph U) (H : Digraph V) (u v : V) : Prop :=
  ∃ f : G.Copy (H.insertArc u v), ∃ x y : U, G.Adj x y ∧ f x = u ∧ f y = v

/-- Definitional unfolding of `Digraph.CreatesNewCopy`. -/
lemma createsNewCopy_def (G : Digraph U) (H : Digraph V) (u v : V) :
    G.CreatesNewCopy H u v =
      (∃ f : G.Copy (H.insertArc u v), ∃ x y : U, G.Adj x y ∧ f x = u ∧ f y = v) := rfl

@[grind =] theorem createsNewCopy_iff {G : Digraph U} {H : Digraph V} {u v : V} :
    G.CreatesNewCopy H u v ↔
      ∃ f : G.Copy (H.insertArc u v), ∃ x y : U, G.Adj x y ∧ f x = u ∧ f y = v := .rfl

/-- Creating a new copy of `G` by inserting `(u, v)` implies `H.insertArc u v` contains `G`. -/
theorem CreatesNewCopy.containsCopy {G : Digraph U} {H : Digraph V} {u v : V}
    (h : G.CreatesNewCopy H u v) : G.ContainsCopy (H.insertArc u v) := let ⟨f, _⟩ := h; ⟨f⟩

/-- When `H` is `G`-free, `G.CreatesNewCopy H u v` is equivalent to
`G.ContainsCopy (H.insertArc u v)`. -/
theorem IsFree.createsNewCopy_iff {G : Digraph U} {H : Digraph V} (hfree : G.IsFree H) {u v : V} :
    G.CreatesNewCopy H u v ↔ G.ContainsCopy (H.insertArc u v) :=
  ⟨CreatesNewCopy.containsCopy, fun ⟨f⟩ ↦ by_contra fun hnot ↦
    hfree ⟨⟨⟨f, fun {x y} hxy ↦ (f.map_adj hxy).resolve_right fun h ↦
      hnot ⟨f, x, y, hxy, h.1, h.2⟩⟩, f.injective⟩⟩⟩

/-- When `¬ H.Adj u v`, creating a new copy of `G` means some copy into `H.insertArc u v` is not a
copy into `H`. -/
theorem createsNewCopy_iff_exists_not_adj_of_not_adj {G : Digraph U} {H : Digraph V} {u v : V}
    (huv : ¬ H.Adj u v) :
    G.CreatesNewCopy H u v ↔
      ∃ f : G.Copy (H.insertArc u v), ¬ ∀ x y : U, G.Adj x y → H.Adj (f x) (f y) := by
  refine ⟨fun ⟨f, x, y, hxy, hx, hy⟩ ↦ ⟨f, fun hall ↦ ?_⟩, fun ⟨f, hnot⟩ ↦ ?_⟩
  · have h := hall x y hxy; rw [hx, hy] at h; exact huv h
  · push Not at hnot; obtain ⟨x, y, hxy, hnotH⟩ := hnot
    exact ⟨f, x, y, hxy, (f.map_adj hxy).resolve_left hnotH⟩

private def isoInsertArc {H₁ : Digraph V} {H₂ : Digraph W} (φ : H₁.Iso H₂) (u v : V) :
    (H₁.insertArc u v).Iso (H₂.insertArc (φ u) (φ v)) where
  toEquiv := φ.toEquiv
  map_rel_iff' := by intro a b; simp [insertArc_adj, φ.map_rel_iff, φ.injective.eq_iff]

/-- Isomorphic pattern digraphs create new copies on the same inserted arcs. -/
theorem Iso.createsNewCopy_iff_left {G₁ : Digraph U} {G₂ : Digraph W} {H : Digraph V}
    (φ : G₁.Iso G₂) {u v : V} : G₁.CreatesNewCopy H u v ↔ G₂.CreatesNewCopy H u v :=
  ⟨fun ⟨f, x, y, hxy, hx, hy⟩ ↦ ⟨f.comp (Copy.ofIso φ.symm), φ x, φ y, φ.map_rel_iff.mpr hxy,
    by simpa using hx, by simpa using hy⟩,
   fun ⟨f, x, y, hxy, hx, hy⟩ ↦ ⟨f.comp (Copy.ofIso φ), φ.symm x, φ.symm y,
    φ.symm.map_rel_iff.mpr hxy, by simpa using hx, by simpa using hy⟩⟩

/-- Isomorphic host digraphs create new copies on corresponding inserted arcs. -/
theorem Iso.createsNewCopy_iff_right {G : Digraph U} {H₁ : Digraph V} {H₂ : Digraph W}
    (φ : H₁.Iso H₂) (u v : V) : G.CreatesNewCopy H₁ u v ↔ G.CreatesNewCopy H₂ (φ u) (φ v) := by
  refine ⟨fun ⟨f, x, y, hxy, hx, hy⟩ ↦ ⟨(Copy.ofIso (isoInsertArc φ u v)).comp f, x, y, hxy,
    by simp [isoInsertArc, hx], by simp [isoInsertArc, hy]⟩, fun ⟨f, x, y, hxy, hx, hy⟩ ↦ ?_⟩
  refine ⟨(Copy.ofIso (isoInsertArc φ u v).symm).comp f, x, y, hxy, ?_, ?_⟩
  · change φ.symm (f x) = u; rw [hx, φ.symm_apply_apply]
  · change φ.symm (f y) = v; rw [hy, φ.symm_apply_apply]

/-- Reversing both digraphs and swapping the inserted endpoints preserves `CreatesNewCopy`. -/
@[simp] theorem createsNewCopy_reverse_iff {G : Digraph U} {H : Digraph V} {u v : V} :
    G.reverse.CreatesNewCopy H.reverse v u ↔ G.CreatesNewCopy H u v :=
  ⟨fun ⟨f, x, y, hxy, hx, hy⟩ ↦
      ⟨⟨⟨f, fun {a b} hab ↦ by simpa [insertArc_adj, and_comm] using f.map_adj (u := b) hab⟩,
        f.injective⟩, y, x, hxy, hy, hx⟩,
   fun ⟨f, x, y, hxy, hx, hy⟩ ↦
      ⟨⟨⟨f, fun {a b} hab ↦ by simpa [insertArc_adj, and_comm] using f.map_adj (u := b) hab⟩,
        f.injective⟩, y, x, hxy, hy, hx⟩⟩

/-- `H` is oriented `G`-semisaturated if `H` is oriented and inserting any missing oriented arc
creates a new copy of `G`. -/
def IsOrientedSemisat (G : Digraph U) (H : Digraph V) : Prop :=
  H.IsOriented ∧ ∀ ⦃u v : V⦄, u ≠ v → ¬ H.Adj u v → ¬ H.Adj v u → G.CreatesNewCopy H u v

/-- Definitional unfolding of `Digraph.IsOrientedSemisat`. -/
lemma isOrientedSemisat_def (G : Digraph U) (H : Digraph V) :
    G.IsOrientedSemisat H =
      (H.IsOriented ∧ ∀ ⦃u v : V⦄, u ≠ v → ¬ H.Adj u v → ¬ H.Adj v u →
        G.CreatesNewCopy H u v) := rfl

@[grind =] theorem isOrientedSemisat_iff {G : Digraph U} {H : Digraph V} :
    G.IsOrientedSemisat H ↔
      H.IsOriented ∧ ∀ ⦃u v : V⦄, u ≠ v → ¬ H.Adj u v → ¬ H.Adj v u →
        G.CreatesNewCopy H u v := .rfl

/-- Isomorphic pattern digraphs have the same oriented semisaturated hosts. -/
theorem Iso.isOrientedSemisat_iff_left {G₁ : Digraph U} {G₂ : Digraph W} {H : Digraph V}
    (φ : G₁.Iso G₂) : G₁.IsOrientedSemisat H ↔ G₂.IsOrientedSemisat H :=
  and_congr_right fun _ ↦ forall₅_congr fun _ _ _ _ _ ↦ φ.createsNewCopy_iff_left

/-- Oriented semisaturation is invariant under host digraph isomorphism. -/
theorem Iso.isOrientedSemisat_iff_right {G : Digraph U} {H₁ : Digraph V} {H₂ : Digraph W}
    (φ : H₁.Iso H₂) : G.IsOrientedSemisat H₁ ↔ G.IsOrientedSemisat H₂ := by
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨φ.isOriented_iff.mp h1, fun x y hne hxy hyx ↦ ?_⟩,
    fun ⟨h1, h2⟩ ↦ ⟨φ.isOriented_iff.mpr h1, fun u v hne huv hvu ↦
      (φ.createsNewCopy_iff_right u v).mpr (h2 (φ.injective.ne hne)
        (fun h ↦ huv (φ.map_rel_iff.mp h)) (fun h ↦ hvu (φ.map_rel_iff.mp h)))⟩⟩
  obtain ⟨u, rfl⟩ := φ.surjective x; obtain ⟨v, rfl⟩ := φ.surjective y
  exact (φ.createsNewCopy_iff_right u v).mp (h2 (fun h ↦ hne (congrArg φ h))
    (fun h ↦ hxy (φ.map_rel_iff.mpr h)) (fun h ↦ hyx (φ.map_rel_iff.mpr h)))

/-- Reversing both pattern and host digraphs preserves oriented semisaturation. -/
@[simp] theorem isOrientedSemisat_reverse_iff {G : Digraph U} {H : Digraph V} :
    G.reverse.IsOrientedSemisat H.reverse ↔ G.IsOrientedSemisat H :=
  ⟨fun ⟨h1, h2⟩ ↦ ⟨isOriented_reverse_iff.mp h1, fun _ _ hne huv hvu ↦
      createsNewCopy_reverse_iff.mp (h2 hne.symm huv hvu)⟩,
   fun ⟨h1, h2⟩ ↦ ⟨isOriented_reverse_iff.mpr h1, fun _ _ hne huv hvu ↦
      createsNewCopy_reverse_iff.mpr (h2 hne.symm huv hvu)⟩⟩

/-- `H` is oriented `G`-saturated if `H` is oriented, `G`-free, and inserting any missing oriented
arc creates a copy of `G`. -/
def IsOrientedSat (G : Digraph U) (H : Digraph V) : Prop :=
  H.IsOriented ∧ G.IsFree H ∧
    ∀ ⦃u v : V⦄, u ≠ v → ¬ H.Adj u v → ¬ H.Adj v u → G.ContainsCopy (H.insertArc u v)

/-- Definitional unfolding of `Digraph.IsOrientedSat`. -/
lemma isOrientedSat_def (G : Digraph U) (H : Digraph V) :
    G.IsOrientedSat H =
      (H.IsOriented ∧ G.IsFree H ∧
        ∀ ⦃u v : V⦄, u ≠ v → ¬ H.Adj u v → ¬ H.Adj v u → G.ContainsCopy (H.insertArc u v)) := rfl

@[grind =] theorem isOrientedSat_iff {G : Digraph U} {H : Digraph V} :
    G.IsOrientedSat H ↔
      H.IsOriented ∧ G.IsFree H ∧
        ∀ ⦃u v : V⦄, u ≠ v → ¬ H.Adj u v → ¬ H.Adj v u → G.ContainsCopy (H.insertArc u v) := .rfl

/-- Every oriented `G`-saturated host digraph is oriented `G`-semisaturated. -/
theorem IsOrientedSat.isOrientedSemisat {G : Digraph U} {H : Digraph V}
    (h : G.IsOrientedSat H) : G.IsOrientedSemisat H :=
  ⟨h.1, fun _ _ hne huv hvu ↦ (h.2.1.createsNewCopy_iff).mpr (h.2.2 hne huv hvu)⟩

/-- Oriented saturation is equivalent to being `G`-free and oriented `G`-semisaturated. -/
theorem isOrientedSat_iff_isFree_and_isOrientedSemisat {G : Digraph U} {H : Digraph V} :
    G.IsOrientedSat H ↔ G.IsFree H ∧ G.IsOrientedSemisat H :=
  ⟨fun h ↦ ⟨h.2.1, h.isOrientedSemisat⟩,
   fun ⟨hfree, hH, hsemi⟩ ↦ ⟨hH, hfree, fun _ _ hne huv hvu ↦ (hsemi hne huv hvu).containsCopy⟩⟩

/-- Isomorphic pattern digraphs have the same oriented saturated hosts. -/
theorem Iso.isOrientedSat_iff_left {G₁ : Digraph U} {G₂ : Digraph W} {H : Digraph V}
    (φ : G₁.Iso G₂) : G₁.IsOrientedSat H ↔ G₂.IsOrientedSat H := by
  simp only [isOrientedSat_iff_isFree_and_isOrientedSemisat, isFree_iff]
  exact and_congr (not_congr φ.containsCopy_iff_left) φ.isOrientedSemisat_iff_left

/-- Oriented saturation is invariant under host digraph isomorphism. -/
theorem Iso.isOrientedSat_iff_right {G : Digraph U} {H₁ : Digraph V} {H₂ : Digraph W}
    (φ : H₁.Iso H₂) : G.IsOrientedSat H₁ ↔ G.IsOrientedSat H₂ := by
  simp only [isOrientedSat_iff_isFree_and_isOrientedSemisat, isFree_iff]
  exact and_congr (not_congr φ.containsCopy_iff_right) φ.isOrientedSemisat_iff_right

/-- Reversing both pattern and host digraphs preserves oriented saturation. -/
@[simp] theorem isOrientedSat_reverse_iff {G : Digraph U} {H : Digraph V} :
    G.reverse.IsOrientedSat H.reverse ↔ G.IsOrientedSat H := by
  simp only [isOrientedSat_iff_isFree_and_isOrientedSemisat, isFree_iff, containsCopy_reverse_iff,
    isOrientedSemisat_reverse_iff]

end SaturationPredicates

section GreedyExtension
variable {U V : Type*}

private theorem isOrientationOf_toSimpleGraphInclusive {H : Digraph V} (hH : H.IsOriented) :
    H.IsOrientationOf H.toSimpleGraphInclusive := isOrientationOf_iff.mpr ⟨hH, rfl⟩

private theorem insertArc_le_of_adj {H₀ H : Digraph V} (hle : H₀ ≤ H) {u v : V}
    (huv : H.Adj u v) : H₀.insertArc u v ≤ H :=
  fun _ _ h ↦ h.elim (fun h' ↦ hle h') fun ⟨hx, hy⟩ ↦ hx ▸ hy ▸ huv

/-- Every finite oriented digraph on `V` has at most `(Fintype.card V).choose 2` arcs. -/
theorem IsOriented.arcCount_le_choose_two [Fintype V] {H : Digraph V} (hH : H.IsOriented) :
    H.arcCount ≤ (Fintype.card V).choose 2 := by
  classical
  rw [(isOrientationOf_toSimpleGraphInclusive hH).arcCount_eq_card_edgeFinset]
  exact (Finset.card_le_card (SimpleGraph.edgeFinset_mono le_top)).trans_eq
    SimpleGraph.card_edgeFinset_top_eq_card_choose_two

/-- **Greedy oriented saturation extension**: every finite `G`-free oriented digraph `H₀` extends
to a spanning oriented `G`-saturated superdigraph `H ≥ H₀`. -/
theorem exists_isOrientedSat_ge [Finite V] {G : Digraph U} {H₀ : Digraph V}
    (hH₀ : H₀.IsOriented) (hfree : G.IsFree H₀) :
    ∃ H : Digraph V, H₀ ≤ H ∧ G.IsOrientedSat H := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let P : ℕ → Prop := fun k ↦ ∃ H : Digraph V, H₀ ≤ H ∧ H.IsOriented ∧ G.IsFree H ∧ H.arcCount = k
  let N : ℕ := (Fintype.card V).choose 2
  let m : ℕ := Nat.findGreatest P N
  obtain ⟨H, hle, hH, hfreeH, hcount⟩ :=
    Nat.findGreatest_spec (P := P) (m := H₀.arcCount) hH₀.arcCount_le_choose_two
      ⟨H₀, le_rfl, hH₀, hfree, rfl⟩
  refine ⟨H, hle, hH, hfreeH, fun u v hne huv hvu ↦ by_contra fun hfree' ↦ ?_⟩
  have hH' : (H.insertArc u v).IsOriented := insertArc_isOriented hH hne hvu
  have hcount' : (H.insertArc u v).arcCount = m + 1 := by
    rw [arcCount_insertArc_of_not_adj huv, hcount]
  have hle_max : m + 1 ≤ m := Nat.le_findGreatest (hcount' ▸ hH'.arcCount_le_choose_two)
    (⟨H.insertArc u v, hle.trans (H.le_insertArc u v), hH', hfree', hcount'⟩ : P (m + 1))
  omega

/-- Unordered-pair upper bound: if every missing unordered pair `s(u, v) ∉ S` of `H₀` creates a
copy of `G` upon arc insertion, then any oriented `G`-free `H ≥ H₀` satisfies
`H.arcCount ≤ H₀.arcCount + #S`. -/
theorem arcCount_le_add_card_of_forall_containsCopy [Fintype V] {G : Digraph U}
    {H₀ H : Digraph V} (hle : H₀ ≤ H) (hH : H.IsOriented) (hfree : G.IsFree H)
    (S : Finset (Sym2 V))
    (hS : ∀ ⦃u v : V⦄, u ≠ v → ¬ H₀.Adj u v → ¬ H₀.Adj v u → s(u, v) ∉ S →
      G.ContainsCopy (H₀.insertArc u v)) : H.arcCount ≤ H₀.arcCount + #S := by
  classical
  rw [(isOrientationOf_toSimpleGraphInclusive hH).arcCount_eq_card_edgeFinset,
    (isOrientationOf_toSimpleGraphInclusive (hH.anti hle)).arcCount_eq_card_edgeFinset]
  have hsub : H.toSimpleGraphInclusive.edgeFinset ⊆ H₀.toSimpleGraphInclusive.edgeFinset ∪ S := by
    intro e he; by_cases he₀ : e ∈ H₀.toSimpleGraphInclusive.edgeFinset
    · exact Finset.mem_union_left S he₀
    · refine Finset.mem_union_right _ ?_; rw [SimpleGraph.mem_edgeFinset] at he he₀
      induction e using Sym2.ind with
      | _ u v =>
        rw [SimpleGraph.mem_edgeSet, toSimpleGraphInclusive, SimpleGraph.fromRel_adj] at he he₀
        obtain ⟨hne, huv | hvu⟩ := he <;> by_contra hnotS
        · exact hfree ((hS hne (fun h ↦ he₀ ⟨hne, .inl h⟩) (fun h ↦ he₀ ⟨hne, .inr h⟩) hnotS).trans
            (ContainsCopy.of_le (insertArc_le_of_adj hle huv)))
        · exact hfree ((hS hne.symm (fun h ↦ he₀ ⟨hne, .inr h⟩) (fun h ↦ he₀ ⟨hne, .inl h⟩)
            (by simpa [Sym2.eq_swap] using hnotS)).trans
            (ContainsCopy.of_le (insertArc_le_of_adj hle hvu)))
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

/-- Ordered-pair upper bound: if every missing ordered pair `(u, v) ∉ S` of `H₀` creates a copy of
`G` upon arc insertion, then any oriented `G`-free `H ≥ H₀` satisfies
`H.arcCount ≤ H₀.arcCount + #S`. -/
theorem arcCount_le_add_card_prod_of_forall_containsCopy [Fintype V] {G : Digraph U}
    {H₀ H : Digraph V} (hle : H₀ ≤ H) (hH : H.IsOriented) (hfree : G.IsFree H)
    (S : Finset (V × V))
    (hS : ∀ ⦃u v : V⦄, u ≠ v → ¬ H₀.Adj u v → ¬ H₀.Adj v u → (u, v) ∉ S →
      G.ContainsCopy (H₀.insertArc u v)) : H.arcCount ≤ H₀.arcCount + #S := by
  classical
  have hsub : H.arcSet ⊆ H₀.arcSet ∪ (S : Set (V × V)) := by
    rintro ⟨u, v⟩ huv; by_cases h0 : H₀.Adj u v
    · exact .inl h0
    · refine .inr (by_contra fun hnotS ↦ hfree ((hS (hH.isLoopless.ne_of_adj huv) h0
        (fun h ↦ hH.not_adj_symm huv (hle h)) (by simpa using hnotS)).trans
        (ContainsCopy.of_le (insertArc_le_of_adj hle huv))))
  calc H.arcCount = H.arcSet.ncard := arcCount_def H
    _ ≤ (H₀.arcSet ∪ (S : Set (V × V))).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
    _ ≤ H₀.arcSet.ncard + ((S : Set (V × V))).ncard := Set.ncard_union_le _ _
    _ = H₀.arcCount + #S := by rw [arcCount_def, Set.ncard_coe_finset]

/-- Subtractive complement bound: if `F : Finset (Sym2 V)` consists of non-diagonal pairs whose
both orientations create a copy of `G` in `H₀`, then any oriented `G`-free `H ≥ H₀` satisfies
`H.arcCount + #F ≤ (Fintype.card V).choose 2`. -/
theorem arcCount_add_card_le_choose_two_of_forall_containsCopy [Fintype V] {G : Digraph U}
    {H₀ H : Digraph V} (hle : H₀ ≤ H) (hH : H.IsOriented) (hfree : G.IsFree H)
    (F : Finset (Sym2 V))
    (hF : ∀ ⦃u v : V⦄, s(u, v) ∈ F → u ≠ v ∧ G.ContainsCopy (H₀.insertArc u v)) :
    H.arcCount + #F ≤ (Fintype.card V).choose 2 := by
  classical
  rw [(isOrientationOf_toSimpleGraphInclusive hH).arcCount_eq_card_edgeFinset]
  have hdisj : Disjoint H.toSimpleGraphInclusive.edgeFinset F := by
    rw [Finset.disjoint_left]; intro e heH heF; rw [SimpleGraph.mem_edgeFinset] at heH
    induction e using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeSet, toSimpleGraphInclusive, SimpleGraph.fromRel_adj] at heH
      rcases heH.2 with huv | hvu
      · exact hfree ((hF heF).2.trans (ContainsCopy.of_le (insertArc_le_of_adj hle huv)))
      · exact hfree ((hF (by simpa [Sym2.eq_swap] using heF)).2.trans
          (ContainsCopy.of_le (insertArc_le_of_adj hle hvu)))
  have hsub : H.toSimpleGraphInclusive.edgeFinset ∪ F ⊆ (⊤ : SimpleGraph V).edgeFinset := by
    intro e he; rcases Finset.mem_union.mp he with heH | heF
    · exact SimpleGraph.edgeFinset_mono le_top heH
    · induction e using Sym2.ind with
      | _ u v =>
        simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.top_adj]
        exact (hF heF).1
  calc #H.toSimpleGraphInclusive.edgeFinset + #F
      = #(H.toSimpleGraphInclusive.edgeFinset ∪ F) := (Finset.card_union_of_disjoint hdisj).symm
    _ ≤ #(⊤ : SimpleGraph V).edgeFinset := Finset.card_le_card hsub
    _ = (Fintype.card V).choose 2 := SimpleGraph.card_edgeFinset_top_eq_card_choose_two

/-- Quantitative greedy extension bound by unsaturated unordered pairs. -/
theorem exists_isOrientedSat_ge_arcCount_le [Fintype V] {G : Digraph U} {H₀ : Digraph V}
    (hH₀ : H₀.IsOriented) (hfree : G.IsFree H₀) :
    ∃ H : Digraph V, H₀ ≤ H ∧ G.IsOrientedSat H ∧
      H.arcCount ≤ H₀.arcCount +
        {e : Sym2 V | ¬ e.IsDiag ∧ ∃ u v : V, e = s(u, v) ∧ ¬ H₀.Adj u v ∧ ¬ H₀.Adj v u ∧
          (¬ G.ContainsCopy (H₀.insertArc u v) ∨ ¬ G.ContainsCopy (H₀.insertArc v u))}.ncard := by
  classical
  obtain ⟨H, hle, hSat⟩ := exists_isOrientedSat_ge (G := G) hH₀ hfree
  let S : Finset (Sym2 V) := Finset.univ.filter fun e ↦
    ¬ e.IsDiag ∧ ∃ u v : V, e = s(u, v) ∧ ¬ H₀.Adj u v ∧ ¬ H₀.Adj v u ∧
      (¬ G.ContainsCopy (H₀.insertArc u v) ∨ ¬ G.ContainsCopy (H₀.insertArc v u))
  have hb := arcCount_le_add_card_of_forall_containsCopy hle hSat.1 hSat.2.1 S
    fun u v hne huv hvu hnotS ↦ by_contra fun hnc ↦ hnotS (by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Sym2.mk_isDiag_iff]
      exact ⟨hne, u, v, rfl, huv, hvu, .inl hnc⟩)
  refine ⟨H, hle, hSat, hb.trans_eq ?_⟩
  rw [← Set.ncard_coe_finset]; congr 2; ext; simp [S]

/-- Quantitative greedy extension bound by unsaturated ordered pairs. -/
theorem exists_isOrientedSat_ge_arcCount_le_prod [Fintype V] {G : Digraph U} {H₀ : Digraph V}
    (hH₀ : H₀.IsOriented) (hfree : G.IsFree H₀) :
    ∃ H : Digraph V, H₀ ≤ H ∧ G.IsOrientedSat H ∧
      H.arcCount ≤ H₀.arcCount +
        {p : V × V | p.1 ≠ p.2 ∧ ¬ H₀.Adj p.1 p.2 ∧ ¬ H₀.Adj p.2 p.1 ∧
          ¬ G.ContainsCopy (H₀.insertArc p.1 p.2)}.ncard := by
  classical
  obtain ⟨H, hle, hSat⟩ := exists_isOrientedSat_ge (G := G) hH₀ hfree
  let S : Finset (V × V) := Finset.univ.filter fun p ↦
    p.1 ≠ p.2 ∧ ¬ H₀.Adj p.1 p.2 ∧ ¬ H₀.Adj p.2 p.1 ∧ ¬ G.ContainsCopy (H₀.insertArc p.1 p.2)
  have hb := arcCount_le_add_card_prod_of_forall_containsCopy hle hSat.1 hSat.2.1 S
    fun u v hne huv hvu hnotS ↦ by_contra fun hnc ↦ hnotS (by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hne, huv, hvu, hnc⟩)
  refine ⟨H, hle, hSat, hb.trans_eq ?_⟩
  rw [← Set.ncard_coe_finset]; congr 2; ext; simp [S]

end GreedyExtension

section SaturationNumbers
variable {U V W : Type*}

/-- The set of arc counts of oriented `G`-saturated digraphs on `Fin n`. -/
def orientedSatSet (n : ℕ) (G : Digraph U) : Set ℕ :=
  {m : ℕ | ∃ H : Digraph (Fin n), G.IsOrientedSat H ∧ H.arcCount = m}

/-- Definitional unfolding of `Digraph.orientedSatSet`. -/
lemma orientedSatSet_def (n : ℕ) (G : Digraph U) :
    G.orientedSatSet n = {m : ℕ | ∃ H : Digraph (Fin n), G.IsOrientedSat H ∧ H.arcCount = m} := rfl

@[simp, grind =] theorem mem_orientedSatSet_iff {n : ℕ} {G : Digraph U} {m : ℕ} :
    m ∈ G.orientedSatSet n ↔ ∃ H : Digraph (Fin n), G.IsOrientedSat H ∧ H.arcCount = m := .rfl

/-- The set of arc counts of oriented `G`-semisaturated digraphs on `Fin n`. -/
def orientedSemisatSet (n : ℕ) (G : Digraph U) : Set ℕ :=
  {m : ℕ | ∃ H : Digraph (Fin n), G.IsOrientedSemisat H ∧ H.arcCount = m}

/-- Definitional unfolding of `Digraph.orientedSemisatSet`. -/
lemma orientedSemisatSet_def (n : ℕ) (G : Digraph U) :
    G.orientedSemisatSet n =
      {m : ℕ | ∃ H : Digraph (Fin n), G.IsOrientedSemisat H ∧ H.arcCount = m} := rfl

@[simp, grind =] theorem mem_orientedSemisatSet_iff {n : ℕ} {G : Digraph U} {m : ℕ} :
    m ∈ G.orientedSemisatSet n ↔
      ∃ H : Digraph (Fin n), G.IsOrientedSemisat H ∧ H.arcCount = m := .rfl

/-- The oriented saturation number $\mathrm{sat}_{\to}(n, G) = \inf \mathcal{S}_{\to}(n, G)$. -/
noncomputable def orientedSat (n : ℕ) (G : Digraph U) : ℕ := sInf (G.orientedSatSet n)

/-- Definitional unfolding of `Digraph.orientedSat`. -/
lemma orientedSat_def (n : ℕ) (G : Digraph U) :
    G.orientedSat n = sInf (G.orientedSatSet n) := rfl

/-- The oriented semisaturation number $\mathrm{ssat}_{\to}(n, G) = \inf \mathcal{SS}_{\to}(n, G)$.
-/
noncomputable def orientedSemisat (n : ℕ) (G : Digraph U) : ℕ := sInf (G.orientedSemisatSet n)

/-- Definitional unfolding of `Digraph.orientedSemisat`. -/
lemma orientedSemisat_def (n : ℕ) (G : Digraph U) :
    G.orientedSemisat n = sInf (G.orientedSemisatSet n) := rfl

/-- `G.orientedSatSet n` is nonempty if and only if the empty digraph on `Fin n` is `G`-free. -/
theorem orientedSatSet_nonempty_iff {n : ℕ} {G : Digraph U} :
    (G.orientedSatSet n).Nonempty ↔ G.IsFree (⊥ : Digraph (Fin n)) :=
  ⟨fun h ↦ let ⟨_, _, hSat, _⟩ := h; hSat.2.1.anti (ContainsCopy.of_le bot_le), fun hfree ↦
    let ⟨H, _, hSat⟩ := exists_isOrientedSat_ge (G := G) isOriented_bot hfree
    ⟨H.arcCount, H, hSat, rfl⟩⟩

/-- Any digraph `G` with at least one arc has nonempty `G.orientedSatSet n` for every `n : ℕ`. -/
theorem orientedSatSet_nonempty_of_arc {n : ℕ} {G : Digraph U} (harc : ∃ x y : U, G.Adj x y) :
    (G.orientedSatSet n).Nonempty :=
  orientedSatSet_nonempty_iff.mpr fun ⟨f⟩ ↦ let ⟨_, _, hxy⟩ := harc; (f.map_adj hxy).elim

/-- `G.orientedSemisatSet n` is always nonempty, witnessed by the transitive tournament on `Fin n`.
-/
theorem orientedSemisatSet_nonempty (n : ℕ) (G : Digraph U) :
    (G.orientedSemisatSet n).Nonempty :=
  let T : Digraph (Fin n) := ofLinearOrder (inferInstance : LinearOrder (Fin n))
  have hT : T.IsTournament := isTournament_ofLinearOrder _
  ⟨T.arcCount, T, ⟨hT.isOriented, fun _ _ hne huv hvu ↦
    ((hT.adj_or_adj hne).elim huv hvu).elim⟩, rfl⟩

/-- When `G.orientedSatSet n` is nonempty, `G.orientedSat n` is attained on `Fin n`. -/
theorem exists_isOrientedSat_arcCount_eq {n : ℕ} {G : Digraph U}
    (hne : (G.orientedSatSet n).Nonempty) :
    ∃ H : Digraph (Fin n), G.IsOrientedSat H ∧ H.arcCount = G.orientedSat n := Nat.sInf_mem hne

/-- For every `n` and `G`, `G.orientedSemisat n` is attained on `Fin n`. -/
theorem exists_isOrientedSemisat_arcCount_eq (n : ℕ) (G : Digraph U) :
    ∃ H : Digraph (Fin n), G.IsOrientedSemisat H ∧ H.arcCount = G.orientedSemisat n :=
  Nat.sInf_mem (orientedSemisatSet_nonempty n G)

/-- Every oriented `G`-saturated digraph on `Fin n` upper-bounds `G.orientedSat n`. -/
theorem orientedSat_le_of_isOrientedSat {n : ℕ} {G : Digraph U} {H : Digraph (Fin n)}
    (h : G.IsOrientedSat H) : G.orientedSat n ≤ H.arcCount := Nat.sInf_le ⟨H, h, rfl⟩

/-- Every oriented `G`-semisaturated digraph on `Fin n` upper-bounds `G.orientedSemisat n`. -/
theorem orientedSemisat_le_of_isOrientedSemisat {n : ℕ} {G : Digraph U} {H : Digraph (Fin n)}
    (h : G.IsOrientedSemisat H) : G.orientedSemisat n ≤ H.arcCount := Nat.sInf_le ⟨H, h, rfl⟩

private def isoComapEquiv {H : Digraph V} (e : V ≃ W) :
    H.Iso ⟨fun x y ↦ H.Adj (e.symm x) (e.symm y)⟩ where
  toEquiv := e; map_rel_iff' := by intro a b; simp

/-- Any oriented `G`-saturated `H` on `V` with `Fintype.card V = n` gives
`G.orientedSat n ≤ H.arcCount`. -/
theorem orientedSat_le_of_isOrientedSat_of_card_eq [Fintype V] {n : ℕ} {G : Digraph U}
    {H : Digraph V} (hcard : Fintype.card V = n) (h : G.IsOrientedSat H) :
    G.orientedSat n ≤ H.arcCount :=
  let φ := isoComapEquiv (H := H) (Fintype.equivFinOfCardEq hcard)
  by simpa [φ.arcCount_eq] using orientedSat_le_of_isOrientedSat (φ.isOrientedSat_iff_right.mp h)

/-- Any oriented `G`-semisaturated `H` on `V` with `Fintype.card V = n` gives
`G.orientedSemisat n ≤ H.arcCount`. -/
theorem orientedSemisat_le_of_isOrientedSemisat_of_card_eq [Fintype V] {n : ℕ} {G : Digraph U}
    {H : Digraph V} (hcard : Fintype.card V = n) (h : G.IsOrientedSemisat H) :
    G.orientedSemisat n ≤ H.arcCount :=
  let φ := isoComapEquiv (H := H) (Fintype.equivFinOfCardEq hcard)
  by simpa [φ.arcCount_eq] using
    orientedSemisat_le_of_isOrientedSemisat (φ.isOrientedSemisat_iff_right.mp h)

/-- Lower-bound characterization for `G.orientedSat n` when `G.orientedSatSet n` is nonempty. -/
theorem le_orientedSat_iff {n : ℕ} {G : Digraph U} (hne : (G.orientedSatSet n).Nonempty)
    {k : ℕ} : k ≤ G.orientedSat n ↔ ∀ H : Digraph (Fin n), G.IsOrientedSat H → k ≤ H.arcCount :=
  ⟨fun h _ hSat ↦ h.trans (orientedSat_le_of_isOrientedSat hSat), fun hall ↦
    let ⟨H, hSat, hc⟩ := exists_isOrientedSat_arcCount_eq hne; hc ▸ hall H hSat⟩

/-- Lower-bound characterization for `G.orientedSemisat n`. -/
theorem le_orientedSemisat_iff {n : ℕ} {G : Digraph U} {k : ℕ} :
    k ≤ G.orientedSemisat n ↔ ∀ H : Digraph (Fin n), G.IsOrientedSemisat H → k ≤ H.arcCount :=
  ⟨fun h _ hS ↦ h.trans (orientedSemisat_le_of_isOrientedSemisat hS), fun hall ↦
    let ⟨H, hS, hc⟩ := exists_isOrientedSemisat_arcCount_eq n G; hc ▸ hall H hS⟩

/-- Isomorphic pattern digraphs have equal oriented saturation numbers. -/
theorem Iso.orientedSat_eq {G₁ : Digraph U} {G₂ : Digraph V} (φ : G₁.Iso G₂) (n : ℕ) :
    G₁.orientedSat n = G₂.orientedSat n := by
  rw [orientedSat_def, orientedSat_def]
  congr 1; ext m; exact exists_congr fun _ ↦ and_congr_left fun _ ↦ φ.isOrientedSat_iff_left

/-- Isomorphic pattern digraphs have equal oriented semisaturation numbers. -/
theorem Iso.orientedSemisat_eq {G₁ : Digraph U} {G₂ : Digraph V} (φ : G₁.Iso G₂) (n : ℕ) :
    G₁.orientedSemisat n = G₂.orientedSemisat n := by
  rw [orientedSemisat_def, orientedSemisat_def]
  congr 1; ext m; exact exists_congr fun _ ↦ and_congr_left fun _ ↦ φ.isOrientedSemisat_iff_left

/-- Reversing all arcs of `G` preserves `G.orientedSat n`. -/
@[simp] theorem orientedSat_reverse (n : ℕ) (G : Digraph U) :
    G.reverse.orientedSat n = G.orientedSat n := by
  rw [orientedSat_def, orientedSat_def]; congr 1; ext m
  exact ⟨fun ⟨H, hSat, hc⟩ ↦ ⟨H.reverse,
      (isOrientedSat_reverse_iff (G := G) (H := H.reverse)).mp (by simpa using hSat),
      by simpa using hc⟩,
    fun ⟨H, hSat, hc⟩ ↦ ⟨H.reverse, isOrientedSat_reverse_iff.mpr hSat, by simpa using hc⟩⟩

/-- Reversing all arcs of `G` preserves `G.orientedSemisat n`. -/
@[simp] theorem orientedSemisat_reverse (n : ℕ) (G : Digraph U) :
    G.reverse.orientedSemisat n = G.orientedSemisat n := by
  rw [orientedSemisat_def, orientedSemisat_def]; congr 1; ext m
  exact ⟨fun ⟨H, hS, hc⟩ ↦ ⟨H.reverse,
      (isOrientedSemisat_reverse_iff (G := G) (H := H.reverse)).mp (by simpa using hS),
      by simpa using hc⟩,
    fun ⟨H, hS, hc⟩ ↦ ⟨H.reverse, isOrientedSemisat_reverse_iff.mpr hS, by simpa using hc⟩⟩

/-- Universal upper bound `G.orientedSat n ≤ n.choose 2`. -/
theorem orientedSat_le_choose_two (n : ℕ) (G : Digraph U) : G.orientedSat n ≤ n.choose 2 := by
  by_cases hne : (G.orientedSatSet n).Nonempty
  · obtain ⟨_, hSat, hc⟩ := exists_isOrientedSat_arcCount_eq hne
    simpa [hc] using hSat.1.arcCount_le_choose_two
  · rw [orientedSat_def, Set.not_nonempty_iff_eq_empty.mp hne, Nat.sInf_empty]; exact Nat.zero_le _

/-- Universal upper bound `G.orientedSemisat n ≤ n.choose 2`. -/
theorem orientedSemisat_le_choose_two (n : ℕ) (G : Digraph U) :
    G.orientedSemisat n ≤ n.choose 2 :=
  let ⟨_, hS, hc⟩ := exists_isOrientedSemisat_arcCount_eq n G
  by simpa [hc] using hS.1.arcCount_le_choose_two

/-- Whenever `G.orientedSatSet n` is nonempty, `G.orientedSemisat n ≤ G.orientedSat n`. -/
theorem orientedSemisat_le_orientedSat {n : ℕ} {G : Digraph U}
    (hne : (G.orientedSatSet n).Nonempty) : G.orientedSemisat n ≤ G.orientedSat n :=
  let ⟨_, hSat, hc⟩ := exists_isOrientedSat_arcCount_eq hne
  hc ▸ orientedSemisat_le_of_isOrientedSemisat hSat.isOrientedSemisat

/-- For any digraph `G` with at least one arc, `G.orientedSemisat n ≤ G.orientedSat n`. -/
theorem orientedSemisat_le_orientedSat_of_arc {n : ℕ} {G : Digraph U}
    (harc : ∃ x y : U, G.Adj x y) : G.orientedSemisat n ≤ G.orientedSat n :=
  orientedSemisat_le_orientedSat (orientedSatSet_nonempty_of_arc harc)

/-- When `Fintype.card U < Fintype.card V`, `G.addIsoVertex` and `G` agree on `CreatesNewCopy`. -/
theorem createsNewCopy_addIsoVertex_iff [Fintype U] [Fintype V] {G : Digraph U} {H : Digraph V}
    (hcard : Fintype.card U < Fintype.card V) {u v : V} :
    G.addIsoVertex.CreatesNewCopy H u v ↔ G.CreatesNewCopy H u v := by
  constructor
  · rintro ⟨f, x, y, hxy, hx, hy⟩
    cases x with | none => exact hxy.elim | some x₀ => cases y with
      | none => exact hxy.elim | some y₀ =>
        exact ⟨⟨⟨fun a ↦ f (some a), fun hab ↦ f.map_adj hab⟩,
          f.injective.comp (Option.some_injective U)⟩, x₀, y₀, hxy, hx, hy⟩
  · rintro ⟨f, x₀, y₀, hxy, hx, hy⟩; classical
    have hlt : #(Finset.univ.image f) < #(@Finset.univ V _) := by
      rwa [Finset.card_image_of_injective _ f.injective, Finset.card_univ, Finset.card_univ]
    obtain ⟨v₀, -, hv₀⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    have hv₀_ne : ∀ a : U, f a ≠ v₀ := fun a h ↦ hv₀ (Finset.mem_image.mpr ⟨a, mem_univ a, h⟩)
    refine ⟨⟨⟨Option.elim' v₀ f, fun {x y} hab ↦ ?_⟩, fun x y hab ↦ ?_⟩,
      some x₀, some y₀, hxy, hx, hy⟩
    · cases x with | none => exact hab.elim | some _ =>
        cases y with | none => exact hab.elim | some _ => exact f.map_adj hab
    · cases x with
      | none => cases y with | none => rfl | some a => exact (hv₀_ne a hab.symm).elim
      | some a => cases y with
        | none => exact (hv₀_ne a hab).elim | some _ => exact congrArg some (f.injective hab)

/-- When `Fintype.card U < Fintype.card V`, `G.addIsoVertex` and `G` have the same oriented
semisaturated hosts on `V`. -/
theorem isOrientedSemisat_addIsoVertex_iff [Fintype U] [Fintype V] {G : Digraph U}
    {H : Digraph V} (hcard : Fintype.card U < Fintype.card V) :
    G.addIsoVertex.IsOrientedSemisat H ↔ G.IsOrientedSemisat H :=
  and_congr_right fun _ ↦ forall₅_congr fun _ _ _ _ _ ↦ createsNewCopy_addIsoVertex_iff hcard

/-- When `Fintype.card U < Fintype.card V`, `G.addIsoVertex` and `G` have the same oriented
saturated hosts on `V`. -/
theorem isOrientedSat_addIsoVertex_iff [Fintype U] [Fintype V] {G : Digraph U} {H : Digraph V}
    (hcard : Fintype.card U < Fintype.card V) :
    G.addIsoVertex.IsOrientedSat H ↔ G.IsOrientedSat H := by
  simp only [isOrientedSat_iff_isFree_and_isOrientedSemisat, isFree_iff,
    containsCopy_addIsoVertex_iff hcard, isOrientedSemisat_addIsoVertex_iff hcard]

/-- Adjoining an isolated vertex to `G` preserves `orientedSat n` for `n > Fintype.card U`. -/
theorem orientedSat_addIsoVertex [Fintype U] {n : ℕ} {G : Digraph U} (hn : Fintype.card U < n) :
    G.addIsoVertex.orientedSat n = G.orientedSat n := by
  rw [orientedSat_def, orientedSat_def]; congr 1; ext m
  exact exists_congr fun _ ↦ and_congr_left fun _ ↦
    isOrientedSat_addIsoVertex_iff (by simpa using hn)

/-- Adjoining an isolated vertex to `G` preserves `orientedSemisat n` for `n > Fintype.card U`. -/
theorem orientedSemisat_addIsoVertex [Fintype U] {n : ℕ} {G : Digraph U}
    (hn : Fintype.card U < n) : G.addIsoVertex.orientedSemisat n = G.orientedSemisat n := by
  rw [orientedSemisat_def, orientedSemisat_def]; congr 1; ext m
  exact exists_congr fun _ ↦ and_congr_left fun _ ↦
    isOrientedSemisat_addIsoVertex_iff (by simpa using hn)

end SaturationNumbers

section Dichotomy
variable {U V W : Type*}

/-- A `ℕ`-valued sequence is `O(1)` at `atTop` iff it is eventually bounded by some `C : ℕ`. -/
theorem isBigO_const_one_nat_iff {f : ℕ → ℕ} :
    (fun n : ℕ ↦ (f n : ℝ)) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) ↔
      ∃ C : ℕ, ∀ᶠ n in atTop, f n ≤ C := by
  refine ⟨fun h ↦ ?_, fun ⟨C, hC⟩ ↦ isBigO_iff.mpr ⟨(C : ℝ), hC.mono fun n hn ↦ ?_⟩⟩
  · obtain ⟨c, hc⟩ := isBigO_iff.mp h; refine ⟨Nat.ceil c, hc.mono fun n hn ↦ ?_⟩
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg zero_le_one, mul_one] at hn
    exact_mod_cast hn.trans (Nat.le_ceil c)
  · rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg zero_le_one, mul_one]
    exact_mod_cast hn

/-- Explicit positive-constant characterization of `f =Θ[atTop] g` for eventually nonnegative
sequences `f, g : ℕ → ℝ`. -/
theorem isTheta_nonneg_atTop_iff {f g : ℕ → ℝ} (hf : ∀ᶠ n in atTop, 0 ≤ f n)
    (hg : ∀ᶠ n in atTop, 0 ≤ g n) :
    f =Θ[atTop] g ↔
      ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ), ∀ᶠ n in atTop, c₁ * g n ≤ f n ∧ f n ≤ c₂ * g n := by
  constructor
  · rintro ⟨hfg, hgf⟩
    obtain ⟨C₂, hC₂⟩ := isBigO_iff.mp hfg; obtain ⟨C₁, hC₁⟩ := isBigO_iff.mp hgf
    refine ⟨(max C₁ 1)⁻¹, by positivity, max C₂ 1, by positivity, ?_⟩
    filter_upwards [hf, hg, hC₁, hC₂] with n hfn hgn h1 h2
    rw [Real.norm_of_nonneg hfn, Real.norm_of_nonneg hgn] at h1 h2
    exact ⟨(inv_mul_le_iff₀ (by positivity)).mpr
        (h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hfn)),
      h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hgn)⟩
  · rintro ⟨c₁, hc₁, c₂, _, h⟩
    refine ⟨isBigO_iff.mpr ⟨c₂, ?_⟩, isBigO_iff.mpr ⟨c₁⁻¹, ?_⟩⟩
    · filter_upwards [hf, hg, h] with n hfn hgn hn
      rw [Real.norm_of_nonneg hfn, Real.norm_of_nonneg hgn]; exact hn.2
    · filter_upwards [hf, hg, h] with n hfn hgn hn
      rw [Real.norm_of_nonneg hfn, Real.norm_of_nonneg hgn]; exact (le_inv_mul_iff₀ hc₁).mpr hn.1

/-- Adding isolated vertices (`H.sum ⊥`) does not create a copy of a finite digraph `K` whose
vertex count is already at most `Fintype.card V`. -/
theorem containsCopy_sum_bot_iff [Fintype U] [Fintype V] {K : Digraph U} {H : Digraph V}
    (hcard : Fintype.card U ≤ Fintype.card V) :
    K.ContainsCopy (H.sum (⊥ : Digraph W)) ↔ K.ContainsCopy H := by
  refine ⟨fun ⟨f⟩ ↦ ?_, fun ⟨f⟩ ↦ ⟨(Copy.inl H (⊥ : Digraph W)).comp f⟩⟩; classical
  let A : Finset U := Finset.univ.filter fun u ↦ (f u).isLeft
  have hmemA : ∀ u : U, u ∈ A ↔ ∃ v : V, f u = .inl v := fun u ↦ by cases h : f u <;> simp [A, h]
  let g₀ : {u : U // u ∈ A} → V := fun u ↦ ((hmemA u.val).mp u.property).choose
  have hg₀_spec : ∀ u : {u : U // u ∈ A}, f u.val = .inl (g₀ u) := fun u ↦
    ((hmemA u.val).mp u.property).choose_spec
  have hg₀_inj : Injective g₀ := fun u₁ u₂ h ↦
    Subtype.ext (f.injective (by rw [hg₀_spec u₁, hg₀_spec u₂, h]))
  let imgV : Finset V := Finset.univ.image g₀
  have hcard_coe : Fintype.card {u : U // u ∈ (Finset.univ \ A : Finset U)} ≤
      Fintype.card {v : V // v ∈ (Finset.univ \ imgV : Finset V)} := by
    simp only [Fintype.card_coe, Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ, imgV, Finset.card_image_of_injective _ hg₀_inj]
    exact Nat.sub_le_sub_right hcard #A
  obtain ⟨g₁⟩ := Function.Embedding.nonempty_of_card_le hcard_coe
  let g : U → V := fun u ↦
    if hu : u ∈ A then g₀ ⟨u, hu⟩ else (g₁ ⟨u, Finset.mem_sdiff.mpr ⟨mem_univ u, hu⟩⟩).val
  refine ⟨⟨⟨g, fun {x y} hxy ↦ ?_⟩, fun x y hxy ↦ ?_⟩⟩
  · have hadj := f.map_adj hxy
    cases hx : f x with
    | inr _ => rw [hx] at hadj; cases hy : f y <;> rw [hy] at hadj <;> exact hadj.elim
    | inl vx => cases hy : f y with
      | inr _ => rw [hx, hy] at hadj; exact hadj.elim
      | inl vy =>
        have hxA : x ∈ A := (hmemA x).mpr ⟨vx, hx⟩; have hyA : y ∈ A := (hmemA y).mpr ⟨vy, hy⟩
        rw [hg₀_spec ⟨x, hxA⟩, hg₀_spec ⟨y, hyA⟩, sum_adj_inl_inl] at hadj
        simpa only [g, hxA, hyA, ↓reduceDIte] using hadj
  · change g x = g y at hxy
    by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;> simp only [g, hx, hy, ↓reduceDIte] at hxy
    · exact congrArg Subtype.val (hg₀_inj hxy)
    · exact ((Finset.mem_sdiff.mp (g₁ ⟨y, Finset.mem_sdiff.mpr ⟨mem_univ y, hy⟩⟩).property).2
        (hxy ▸ Finset.mem_image.mpr ⟨⟨x, hx⟩, mem_univ _, rfl⟩)).elim
    · exact ((Finset.mem_sdiff.mp (g₁ ⟨x, Finset.mem_sdiff.mpr ⟨mem_univ x, hx⟩⟩).property).2
        (hxy.symm ▸ Finset.mem_image.mpr ⟨⟨y, hy⟩, mem_univ _, rfl⟩)).elim
    · exact congrArg Subtype.val (g₁.injective (Subtype.ext hxy))

/-- If a finite oriented `K`-saturated host `H` has at least two distinct isolated vertices, then
adjoining arbitrarily many isolated vertices (`H.sum ⊥`) preserves oriented `K`-saturation. -/
theorem IsOrientedSat.sum_bot_of_exists_two_isolated [Finite U] [Finite V] {K : Digraph U}
    {H : Digraph V} (hSat : K.IsOrientedSat H) {u₀ v₀ : V} (hne : u₀ ≠ v₀)
    (hu₀ : H.IsIsolatedVertex u₀) (hv₀ : H.IsIsolatedVertex v₀) :
    K.IsOrientedSat (H.sum (⊥ : Digraph W)) := by
  classical
  have : Fintype U := Fintype.ofFinite U; have : Fintype V := Fintype.ofFinite V
  have hcopy₀ : K.ContainsCopy (H.insertArc u₀ v₀) := hSat.2.2 hne (hu₀ v₀).1 (hu₀ v₀).2
  have hcard : Fintype.card U ≤ Fintype.card V := let ⟨f⟩ := hcopy₀; f.card_le
  refine ⟨isOriented_sum_iff.mpr ⟨hSat.1, isOriented_bot⟩,
    fun h ↦ hSat.2.1 ((containsCopy_sum_bot_iff hcard).mp h), fun x y hxy hnot1 hnot2 ↦ ?_⟩
  have hswap : ∀ {z : V} (_ : H.IsIsolatedVertex z) (w : W) {a b : V},
      let φ : V → V ⊕ W := fun v ↦ if v = z then .inr w else .inl v
      (H.insertArc a b).Copy ((H.sum (⊥ : Digraph W)).insertArc (φ a) (φ b)) := by
    intro z hz w a b φ
    refine ⟨⟨φ, fun {p q} hpq ↦ hpq.elim (fun hHpq ↦ by
        simp only [φ, show p ≠ z from fun h ↦ (hz q).1 (h ▸ hHpq),
          show q ≠ z from fun h ↦ (hz p).2 (h ▸ hHpq), ↓reduceIte]; exact .inl hHpq)
      fun ⟨hp, hq⟩ ↦ .inr ⟨congrArg φ hp, congrArg φ hq⟩⟩, fun p q hpq ↦ ?_⟩
    change φ p = φ q at hpq; by_cases hp : p = z <;> by_cases hq : q = z <;> simp_all [φ]
  cases x with
  | inl a => cases y with
    | inl b =>
      refine (hSat.2.2 (fun h ↦ hxy (congrArg Sum.inl h)) hnot1 hnot2).trans
        ⟨⟨⟨Sum.inl, fun hpq ↦ hpq.elim .inl fun ⟨hp, hq⟩ ↦
          .inr ⟨congrArg Sum.inl hp, congrArg Sum.inl hq⟩⟩, Sum.inl_injective⟩⟩
    | inr w =>
      obtain ⟨z, haz, hz⟩ : ∃ z : V, a ≠ z ∧ H.IsIsolatedVertex z :=
        if h : a = v₀ then ⟨u₀, h ▸ hne.symm, hu₀⟩ else ⟨v₀, h, hv₀⟩
      have hc := hswap hz w (a := a) (b := z); simp only [haz, ↓reduceIte] at hc
      exact (hSat.2.2 haz (hz a).2 (hz a).1).trans ⟨hc⟩
  | inr w => cases y with
    | inl b =>
      obtain ⟨z, hzb, hz⟩ : ∃ z : V, z ≠ b ∧ H.IsIsolatedVertex z :=
        if h : b = v₀ then ⟨u₀, h ▸ hne, hu₀⟩ else ⟨v₀, Ne.symm h, hv₀⟩
      have hc := hswap hz w (a := z) (b := b); simp only [hzb.symm, ↓reduceIte] at hc
      exact (hSat.2.2 hzb (hz b).1 (hz b).2).trans ⟨hc⟩
    | inr w₂ =>
      have hwne : w ≠ w₂ := fun h ↦ hxy (congrArg Sum.inr h)
      let ψ : V → V ⊕ W := fun v ↦ if v = u₀ then .inr w else if v = v₀ then .inr w₂ else .inl v
      refine hcopy₀.trans ⟨⟨⟨ψ, fun {p q} hpq ↦ ?_⟩, fun p q hpq ↦ ?_⟩⟩
      · rcases hpq with hHpq | ⟨rfl, rfl⟩
        · simp only [ψ, show p ≠ u₀ from fun h ↦ (hu₀ q).1 (h ▸ hHpq),
            show p ≠ v₀ from fun h ↦ (hv₀ q).1 (h ▸ hHpq),
            show q ≠ u₀ from fun h ↦ (hu₀ p).2 (h ▸ hHpq),
            show q ≠ v₀ from fun h ↦ (hv₀ p).2 (h ▸ hHpq), ↓reduceIte]; exact .inl hHpq
        · simp only [ψ, hne.symm, ↓reduceIte]; exact .inr ⟨rfl, rfl⟩
      · change ψ p = ψ q at hpq
        by_cases hpu : p = u₀ <;> by_cases hpv : p = v₀ <;>
          by_cases hqu : q = u₀ <;> by_cases hqv : q = v₀ <;> simp_all [ψ]

private theorem choose_two_add_le (m k : ℕ) : (m + k).choose 2 ≤ m.choose 2 + k * (m + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc, Nat.choose_succ_succ, Nat.choose_one_right, add_comm (m + k)]
    calc (m + k).choose 2 + (m + k)
        ≤ m.choose 2 + k * (m + k) + (m + k) := Nat.add_le_add_right ih _
      _ = m.choose 2 + (k + 1) * (m + k) := by ring
      _ ≤ m.choose 2 + (k + 1) * (m + (k + 1)) := by gcongr; omega

/-- Sharp binomial-difference upper bound: for any finite oriented `G` on `U` and
`n ≥ Fintype.card U`, `G.addIsoEdge.orientedSat n ≤ n.choose 2 - (n - Fintype.card U).choose 2`. -/
theorem orientedSat_addIsoEdge_le_choose_sub [Fintype U] {G : Digraph U} (hG : G.IsOriented)
    {n : ℕ} (hn : Fintype.card U ≤ n) :
    G.addIsoEdge.orientedSat n ≤ n.choose 2 - (n - Fintype.card U).choose 2 := by
  classical
  let k := Fintype.card U
  let H₀ : Digraph (U ⊕ Fin (n - k)) := G.sum (⊥ : Digraph (Fin (n - k)))
  have hfree₀ : G.addIsoEdge.IsFree H₀ := fun ⟨f⟩ ↦ by
    have hle := f.arcCount_le; rw [arcCount_addIsoEdge, arcCount_sum, arcCount_bot, add_zero] at hle
    omega
  obtain ⟨H, hle, hSat⟩ := exists_isOrientedSat_ge (G := G.addIsoEdge)
    (isOriented_sum_iff.mpr ⟨hG, isOriented_bot⟩) hfree₀
  have hcardV : Fintype.card (U ⊕ Fin (n - k)) = n := by
    simp only [Fintype.card_sum, Fintype.card_fin, k]; omega
  let F : Finset (Sym2 (U ⊕ Fin (n - k))) := ((⊤ : SimpleGraph (Fin (n - k))).edgeFinset).map
    ⟨Sym2.map Sum.inr, Sym2.map.injective Sum.inr_injective⟩
  have hmk : ∀ {a b : Fin (n - k)}, a ≠ b →
      (.inr a : U ⊕ Fin (n - k)) ≠ .inr b ∧
        G.addIsoEdge.ContainsCopy (H₀.insertArc (.inr a) (.inr b)) := by
    intro a b hab
    let φ : U ⊕ Fin 2 → U ⊕ Fin (n - k) :=
      fun z ↦ match z with | .inl u => .inl u | .inr t => if t = 0 then .inr a else .inr b
    refine ⟨fun h ↦ hab (Sum.inr.inj h), ⟨⟨⟨φ, fun {p q} hpq ↦ ?_⟩, fun p q hpq ↦ ?_⟩⟩⟩
    · cases p with
      | inl _ => cases q with | inl _ => exact .inl hpq | inr _ => exact hpq.elim
      | inr _ => cases q with
        | inl _ => exact hpq.elim | inr _ => rcases hpq with ⟨rfl, rfl⟩; exact .inr ⟨rfl, rfl⟩
    · change φ p = φ q at hpq; cases p with
      | inl _ => cases q with
        | inl _ => exact congrArg Sum.inl (Sum.inl.inj hpq)
        | inr _ => dsimp only [φ] at hpq; split_ifs at hpq
      | inr t₁ => cases q with
        | inl _ => dsimp only [φ] at hpq; split_ifs at hpq
        | inr t₂ => fin_cases t₁ <;> fin_cases t₂ <;> simp_all [φ]
  have hF_prop : ∀ ⦃x y : U ⊕ Fin (n - k)⦄, s(x, y) ∈ F →
      x ≠ y ∧ G.addIsoEdge.ContainsCopy (H₀.insertArc x y) := by
    intro x y hmem; rw [Finset.mem_map] at hmem; obtain ⟨e, he, heq⟩ := hmem
    induction e using Sym2.ind with
    | _ i j =>
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.top_adj] at he
      change s((.inr i : U ⊕ Fin (n - k)), .inr j) = s(x, y) at heq
      rcases Sym2.eq_iff.mp heq.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [hmk he, hmk he.symm]
  have hb := arcCount_add_card_le_choose_two_of_forall_containsCopy hle hSat.1 hSat.2.1 F hF_prop
  rw [hcardV, Finset.card_map, SimpleGraph.card_edgeFinset_top_eq_card_choose_two,
    Fintype.card_fin] at hb
  exact (orientedSat_le_of_isOrientedSat_of_card_eq hcardV hSat).trans (Nat.le_sub_of_add_le hb)

/-- Linear upper bound for `G.addIsoEdge`: `G.addIsoEdge.orientedSat n ≤ Fintype.card U * n` for
all finite oriented `G` on `U` and `n ≥ Fintype.card U`. -/
theorem orientedSat_addIsoEdge_le [Fintype U] {G : Digraph U} (hG : G.IsOriented)
    {n : ℕ} (hn : Fintype.card U ≤ n) :
    G.addIsoEdge.orientedSat n ≤ Fintype.card U * n := by
  refine (orientedSat_addIsoEdge_le_choose_sub hG hn).trans (Nat.sub_le_of_le_add ?_)
  have h := choose_two_add_le (n - Fintype.card U) (Fintype.card U)
  rw [Nat.sub_add_cancel hn] at h; exact h.trans (by omega)

/-- Every finite oriented digraph `G` with an isolated arc satisfies `orientedSat · G =O[atTop] n`.
-/
theorem isBigO_id_orientedSat_of_hasIsolatedArc [Finite U] {G : Digraph U} (hG : G.IsOriented)
    (hiso : G.HasIsolatedArc) :
    (fun n : ℕ ↦ (G.orientedSat n : ℝ)) =O[atTop] (fun n : ℕ ↦ (n : ℝ)) := by
  classical
  have : Fintype U := Fintype.ofFinite U
  obtain ⟨u, v, huv⟩ := hiso; obtain ⟨φ⟩ := hG.iso_addIsoEdge_of_isIsolatedArc huv
  let S : Set U := ({u, v} : Set U)ᶜ
  refine isBigO_iff.mpr ⟨(Fintype.card S : ℝ), eventually_atTop.mpr ⟨Fintype.card S, fun n hn ↦ ?_⟩⟩
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  have hle : G.orientedSat n ≤ Fintype.card S * n := by
    rw [φ.orientedSat_eq n]; exact orientedSat_addIsoEdge_le (hG.induce S) hn
  exact_mod_cast hle

private theorem card_iso_add_nonIsolatedCount [Fintype V] (H : Digraph V)
    [DecidablePred fun v ↦ H.IsIsolatedVertex v] :
    #(Finset.univ.filter fun v ↦ H.IsIsolatedVertex v) + H.nonIsolatedCount = Fintype.card V := by
  have hnoniso : #(Finset.univ.filter fun v ↦ ¬ H.IsIsolatedVertex v) = H.nonIsolatedCount := by
    rw [nonIsolatedCount_def, ← Set.ncard_coe_finset]; congr 1; ext v; simp
  rw [← hnoniso, Finset.card_filter_add_card_filter_not, Finset.card_univ]

private theorem half_le_arcCount_of_at_most_one_isolated [Fintype V] {H : Digraph V}
    (hiso : ∀ ⦃u v : V⦄, u ≠ v → H.IsIsolatedVertex u → H.IsIsolatedVertex v → False) :
    Fintype.card V / 2 ≤ H.arcCount := by
  classical
  have hiso_le : #(Finset.univ.filter fun v ↦ H.IsIsolatedVertex v) ≤ 1 :=
    Finset.card_le_one.mpr fun u hu v hv ↦ by
      by_contra hne; exact hiso hne (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2
  have hsum := card_iso_add_nonIsolatedCount H; have h2 := H.nonIsolatedCount_le_two_mul_arcCount
  omega

/-- Structural characterization of bounded oriented saturation: for a finite digraph `G` with an
arc, `orientedSat · G =O[atTop] 1` iff some finite oriented `G`-saturated host has two distinct
isolated vertices. -/
theorem isBigO_one_orientedSat_iff_exists_two_isolated [Finite U] {G : Digraph U}
    (harc : ∃ x y : U, G.Adj x y) :
    (fun n : ℕ ↦ (G.orientedSat n : ℝ)) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) ↔
      ∃ (n₀ : ℕ) (H : Digraph (Fin n₀)), G.IsOrientedSat H ∧
        ∃ u v : Fin n₀, u ≠ v ∧ H.IsIsolatedVertex u ∧ H.IsIsolatedVertex v := by
  rw [isBigO_const_one_nat_iff]; constructor
  · rintro ⟨C, hC⟩; obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hC; let n₀ := max N₀ (2 * C + 2)
    obtain ⟨H, hSat, hcount⟩ :=
      exists_isOrientedSat_arcCount_eq (orientedSatSet_nonempty_of_arc harc) (n := n₀)
    have harc_le : H.arcCount ≤ C := hcount.symm ▸ hN₀ n₀ (le_max_left _ _)
    refine ⟨n₀, H, hSat, ?_⟩; classical
    have hsum := card_iso_add_nonIsolatedCount H; rw [Fintype.card_fin] at hsum
    have h2 := H.nonIsolatedCount_le_two_mul_arcCount
    have hgt : 1 < #(Finset.univ.filter fun v : Fin n₀ ↦ H.IsIsolatedVertex v) := by
      have : 2 * C + 2 ≤ n₀ := le_max_right _ _; omega
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp hgt
    exact ⟨u, v, huv, (Finset.mem_filter.mp hu).2, (Finset.mem_filter.mp hv).2⟩
  · rintro ⟨n₀, H, hSat, u, v, huv, hu, hv⟩
    refine ⟨H.arcCount, eventually_atTop.mpr ⟨n₀, fun n hn ↦ ?_⟩⟩
    have hcard : Fintype.card (Fin n₀ ⊕ Fin (n - n₀)) = n := by
      simp only [Fintype.card_sum, Fintype.card_fin]; omega
    simpa [arcCount_sum, arcCount_bot] using orientedSat_le_of_isOrientedSat_of_card_eq hcard
      (hSat.sum_bot_of_exists_two_isolated (W := Fin (n - n₀)) huv hu hv)

/-- Specialization of `isBigO_one_orientedSat_iff_exists_two_isolated` to `G.addIsoEdge`. -/
theorem isBigO_one_orientedSat_addIsoEdge_iff [Finite U] (G : Digraph U) :
    (fun n : ℕ ↦ (G.addIsoEdge.orientedSat n : ℝ)) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) ↔
      ∃ (n₀ : ℕ) (H : Digraph (Fin n₀)), G.addIsoEdge.IsOrientedSat H ∧
        ∃ u v : Fin n₀, u ≠ v ∧ H.IsIsolatedVertex u ∧ H.IsIsolatedVertex v :=
  isBigO_one_orientedSat_iff_exists_two_isolated ⟨.inr 0, .inr 1, rfl, rfl⟩

/-- **Dichotomy for oriented graphs with an isolated arc**: for every finite oriented digraph `G`
having an isolated arc, its oriented saturation function is either `O(1)` or `Θ(n)`. -/
theorem dichotomy_orientedSat_of_hasIsolatedArc [Finite U] {G : Digraph U} (hG : G.IsOriented)
    (hiso : G.HasIsolatedArc) :
    (fun n : ℕ ↦ (G.orientedSat n : ℝ)) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) ∨
      (fun n : ℕ ↦ (G.orientedSat n : ℝ)) =Θ[atTop] (fun n : ℕ ↦ (n : ℝ)) := by
  have harc : ∃ x y : U, G.Adj x y := let ⟨u, v, huv⟩ := hiso; ⟨u, v, huv.1⟩
  by_cases hbdd : (fun n : ℕ ↦ (G.orientedSat n : ℝ)) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ))
  · exact .inl hbdd
  · refine .inr ⟨isBigO_id_orientedSat_of_hasIsolatedArc hG hiso,
      isBigO_iff.mpr ⟨(4 : ℝ), eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩⟩⟩
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
    have hlow : n / 2 ≤ G.orientedSat n :=
      (le_orientedSat_iff (orientedSatSet_nonempty_of_arc harc)).mpr fun H hSat ↦ by
        simpa [Fintype.card_fin] using half_le_arcCount_of_at_most_one_isolated fun u v huv hu hv ↦
          hbdd ((isBigO_one_orientedSat_iff_exists_two_isolated harc).mpr
            ⟨n, H, hSat, u, v, huv, hu, hv⟩)
    exact_mod_cast (show n ≤ 4 * G.orientedSat n by omega)

/-- If `G` has no isolated arc, then every finite oriented `G`-semisaturated host `H` has at least
`Fintype.card V / 2` arcs. -/
theorem half_le_arcCount_of_isOrientedSemisat_of_not_hasIsolatedArc [Fintype V] {G : Digraph U}
    {H : Digraph V} (hno : ¬ G.HasIsolatedArc) (hSemi : G.IsOrientedSemisat H) :
    Fintype.card V / 2 ≤ H.arcCount := by
  refine half_le_arcCount_of_at_most_one_isolated fun u v huv hu hv ↦ hno ?_
  obtain ⟨f, x, y, hxy, hfx, hfy⟩ := hSemi.2 huv (hu v).1 (hu v).2
  refine ⟨x, y, hxy, fun w ↦ ⟨fun hxw ↦ ?_, fun hyw ↦ ?_⟩⟩
  · rcases hxw.2 with hxw' | hwx'
    · rcases f.map_adj hxw' with hH | ⟨_, hfw⟩
      · rw [hfx] at hH; exact ((hu (f w)).1 hH).elim
      · exact f.injective (hfw.trans hfy.symm)
    · rcases f.map_adj hwx' with hH | ⟨_, hvu⟩
      · rw [hfx] at hH; exact ((hu (f w)).2 hH).elim
      · exact (huv (hfx.symm.trans hvu)).elim
  · rcases hyw.2 with hyw' | hwy'
    · rcases f.map_adj hyw' with hH | ⟨huv', _⟩
      · rw [hfy] at hH; exact ((hv (f w)).1 hH).elim
      · exact (huv (huv'.symm.trans hfy)).elim
    · rcases f.map_adj hwy' with hH | ⟨hfw, _⟩
      · rw [hfy] at hH; exact ((hv (f w)).2 hH).elim
      · exact f.injective (hfw.trans hfx.symm)

/-- For any digraph `G` without isolated arcs and any `n : ℕ`, `n / 2 ≤ G.orientedSemisat n`. -/
theorem half_le_orientedSemisat_of_not_hasIsolatedArc {G : Digraph U} (hno : ¬ G.HasIsolatedArc)
    (n : ℕ) : n / 2 ≤ G.orientedSemisat n :=
  le_orientedSemisat_iff.mpr fun H hSemi ↦ by
    simpa [Fintype.card_fin] using
      half_le_arcCount_of_isOrientedSemisat_of_not_hasIsolatedArc hno hSemi

/-- For any digraph `G` with an arc and no isolated arc, `n / 2 ≤ G.orientedSat n`. -/
theorem half_le_orientedSat_of_not_hasIsolatedArc {G : Digraph U} (harc : ∃ x y : U, G.Adj x y)
    (hno : ¬ G.HasIsolatedArc) (n : ℕ) : n / 2 ≤ G.orientedSat n :=
  (half_le_orientedSemisat_of_not_hasIsolatedArc hno n).trans
    (orientedSemisat_le_orientedSat_of_arc harc)

end Dichotomy

section Witnesses

/-- The empty digraph on `Fin n` is oriented `singleArc`-saturated. -/
theorem isOrientedSat_singleArc_bot (n : ℕ) :
    singleArc.IsOrientedSat (⊥ : Digraph (Fin n)) := by
  refine ⟨isOriented_bot, fun ⟨f⟩ ↦ (f.map_adj (u := 0) (v := 1) ⟨rfl, rfl⟩).elim,
    fun u v huv _ _ ↦ ⟨⟨⟨fun i ↦ if i = 0 then u else v, fun {a b} hab ↦ ?_⟩, fun a b hab ↦ ?_⟩⟩⟩
  · rcases hab with ⟨rfl, rfl⟩; exact .inr ⟨rfl, rfl⟩
  · fin_cases a <;> fin_cases b <;> first | rfl | exact (huv hab).elim | exact (huv hab.symm).elim

/-- The oriented saturation number of a single arc is `0` for all `n : ℕ`. -/
@[simp] theorem orientedSat_singleArc (n : ℕ) : singleArc.orientedSat n = 0 :=
  Nat.eq_zero_of_le_zero <| by
    simpa using orientedSat_le_of_isOrientedSat (isOrientedSat_singleArc_bot n)

/-- The oriented semisaturation number of a single arc is `0` for all `n : ℕ`. -/
@[simp] theorem orientedSemisat_singleArc (n : ℕ) : singleArc.orientedSemisat n = 0 :=
  Nat.eq_zero_of_le_zero <|
    (orientedSemisat_le_orientedSat_of_arc (G := singleArc) ⟨0, 1, rfl, rfl⟩).trans (by simp)

/-- Nontrivial witness on `Fin 3`: the directed `2`-path `0 → 1 → 2` is oriented, has no isolated
arc, satisfies `n / 2 ≤ P₂.orientedSemisat n ≤ P₂.orientedSat n` for all `n`, and is not
semisaturated (hence not saturated) by the empty digraph on `Fin 2`. -/
theorem exists_fin_three_not_hasIsolatedArc_half_le_orientedSemisat :
    ∃ G : Digraph (Fin 3), G.IsOriented ∧ ¬ G.HasIsolatedArc ∧
      (∀ n : ℕ, n / 2 ≤ G.orientedSemisat n ∧ G.orientedSemisat n ≤ G.orientedSat n) ∧
      ¬ G.IsOrientedSemisat (⊥ : Digraph (Fin 2)) ∧ ¬ G.IsOrientedSat (⊥ : Digraph (Fin 2)) := by
  let P : Digraph (Fin 3) := ⟨fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2)⟩
  have hP_or : P.IsOriented := by
    intro u v huv hvu
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hvu with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  have hP_no : ¬ P.HasIsolatedArc := by
    rintro ⟨u, v, huv, hiso⟩
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd ((hiso 2).2 ⟨by decide, .inl (.inr ⟨rfl, rfl⟩)⟩) (by decide)
    · exact absurd ((hiso 0).1 ⟨by decide, .inr (.inl ⟨rfl, rfl⟩)⟩) (by decide)
  have hnotSemi : ¬ P.IsOrientedSemisat (⊥ : Digraph (Fin 2)) := fun hSemi ↦ by
    have h := half_le_arcCount_of_isOrientedSemisat_of_not_hasIsolatedArc hP_no hSemi; simp at h
  exact ⟨P, hP_or, hP_no, fun n ↦ ⟨half_le_orientedSemisat_of_not_hasIsolatedArc hP_no n,
      orientedSemisat_le_orientedSat_of_arc ⟨0, 1, .inl ⟨rfl, rfl⟩⟩⟩,
    hnotSemi, fun hSat ↦ hnotSemi hSat.isOrientedSemisat⟩

end Witnesses

end Digraph
