module

public import PaperLib.Combinatorics.Hypergraph.Component

/-!
# $\delta$-Cycles, Trinks's Broken-Cycle Cancellation, and Chromatic Counting for Hypergraphs

This module develops component-preserving edge families, $\delta$-cycles, broken cycles relative to
a strict total order on `E(H)`, broken-cycle-avoiding (`NBC`) families, $\delta$-cycle cardinality
bounds, Trinks's sign-reversing involution cancellation theorem over arbitrary additive abelian
groups, and the powerset and `NBC` chromatic counting expansions for finite simple hypergraphs.

## Main declarations

- `Hypergraph.IsComponentPreserving`, `Hypergraph.IsDeltaCycle`, `Hypergraph.IsBrokenCycle`,
  `Hypergraph.nbcFamily`, `Hypergraph.nbcAll`, `Hypergraph.chromaticCount`: component-preserving
  edge subsets, minimal $\delta$-cycles, broken cycles, broken-cycle-avoiding edge families, and
  the proper `k`-coloring count on `V(H)`.
- `Hypergraph.IsComponentPreserving.exists_isDeltaCycle_subset`,
  `Hypergraph.IsDeltaCycle.three_le_ncard`, `Hypergraph.IsBrokenCycle.two_le_ncard`,
  `Hypergraph.empty_mem_nbcAll`, `Hypergraph.singleton_mem_nbcAll`,
  `Hypergraph.not_subset_of_mem_nbcAll_of_isDeltaCycle`: $\delta$-cycle containment and minimum
  cardinality laws when every hyperedge has rank at least `2`.
- `Hypergraph.finsum_powerset_eq_finsum_nbcFamily`, `Hypergraph.sum_powerset_eq_sum_nbcFamily`,
  `Hypergraph.chromaticCount_eq_finsum_powerset`, `Hypergraph.chromaticCount_eq_sum_powerset`,
  `Hypergraph.chromaticCount_eq_finsum_nbcAll`, `Hypergraph.chromaticCount_eq_sum_nbcAll`:
  Trinks's general broken-cycle cancellation theorem and chromatic counting formulas.
-/

@[expose] public section

open scoped Finset

namespace Hypergraph

section BrokenCycleDefs

variable {V : Type*}

/-- An edge subset `F` has the *component-preservation property* in `H` if `F ⊆ E(H)`, `F` is
nonempty, and removing any single hyperedge `f ∈ F` leaves `(H.spanningSub F).componentCount`
unchanged. -/
def IsComponentPreserving (H : Hypergraph V) (F : Set (Set V)) : Prop :=
  F ⊆ E(H) ∧ F.Nonempty ∧
    ∀ f ∈ F, (H.spanningSub (F \ {f})).componentCount = (H.spanningSub F).componentCount

/-- Definitional unfolding of `Hypergraph.IsComponentPreserving`. -/
lemma isComponentPreserving_def (H : Hypergraph V) (F : Set (Set V)) :
    H.IsComponentPreserving F ↔ F ⊆ E(H) ∧ F.Nonempty ∧
      ∀ f ∈ F, (H.spanningSub (F \ {f})).componentCount = (H.spanningSub F).componentCount :=
  Iff.rfl

/-- Characterization of `Hypergraph.IsComponentPreserving`. -/
@[simp, grind =]
theorem isComponentPreserving_iff {H : Hypergraph V} {F : Set (Set V)} :
    H.IsComponentPreserving F ↔ F ⊆ E(H) ∧ F.Nonempty ∧
      ∀ f ∈ F, (H.spanningSub (F \ {f})).componentCount = (H.spanningSub F).componentCount :=
  Iff.rfl

/-- Every component-preserving edge family in `H` is a subset of `E(H)`. -/
theorem IsComponentPreserving.subset_edgeSet {H : Hypergraph V} {F : Set (Set V)}
    (hF : H.IsComponentPreserving F) : F ⊆ E(H) := hF.1

/-- Every component-preserving edge family in `H` is nonempty. -/
theorem IsComponentPreserving.nonempty {H : Hypergraph V} {F : Set (Set V)}
    (hF : H.IsComponentPreserving F) : F.Nonempty := hF.2.1

/-- An edge subset `F` is a *$\delta$-cycle* of `H` if `F` is inclusion-minimal among edge subsets
with the component-preservation property in `H`. -/
def IsDeltaCycle (H : Hypergraph V) (F : Set (Set V)) : Prop := Minimal H.IsComponentPreserving F

/-- Definitional unfolding of `Hypergraph.IsDeltaCycle`. -/
lemma isDeltaCycle_def (H : Hypergraph V) (F : Set (Set V)) :
    H.IsDeltaCycle F ↔ Minimal H.IsComponentPreserving F := Iff.rfl

/-- Characterization of `H.IsDeltaCycle F` by `H.IsComponentPreserving F` and inclusion
minimality. -/
theorem isDeltaCycle_iff {H : Hypergraph V} {F : Set (Set V)} :
    H.IsDeltaCycle F ↔
      H.IsComponentPreserving F ∧ ∀ ⦃F'⦄, H.IsComponentPreserving F' → F' ⊆ F → F = F' :=
  minimal_subset_iff

/-- Every $\delta$-cycle of `H` has the component-preservation property. -/
theorem IsDeltaCycle.isComponentPreserving {H : Hypergraph V} {F : Set (Set V)}
    (hF : H.IsDeltaCycle F) : H.IsComponentPreserving F := hF.prop

/-- Every $\delta$-cycle of `H` is contained in `E(H)`. -/
theorem IsDeltaCycle.subset_edgeSet {H : Hypergraph V} {F : Set (Set V)} (hF : H.IsDeltaCycle F) :
    F ⊆ E(H) := hF.prop.1

/-- Every $\delta$-cycle of `H` is nonempty. -/
theorem IsDeltaCycle.nonempty {H : Hypergraph V} {F : Set (Set V)} (hF : H.IsDeltaCycle F) :
    F.Nonempty := hF.prop.2.1

/-- Relative to `r` on `E(H)`, `B` is a *broken cycle* of `H` if `B = F \ {e}` for some
$\delta$-cycle `F` of `H` and some `r`-maximum element `e ∈ F`. -/
def IsBrokenCycle (H : Hypergraph V) (r : E(H) → E(H) → Prop) (B : Set (Set V)) : Prop :=
  ∃ (F : Set (Set V)) (hF : H.IsDeltaCycle F) (e : Set V) (he : e ∈ F),
    (∀ f (hf : f ∈ F), f ≠ e → r ⟨f, hF.prop.1 hf⟩ ⟨e, hF.prop.1 he⟩) ∧ B = F \ {e}

/-- Definitional unfolding of `Hypergraph.IsBrokenCycle`. -/
lemma isBrokenCycle_def (H : Hypergraph V) (r : E(H) → E(H) → Prop) (B : Set (Set V)) :
    H.IsBrokenCycle r B ↔
      ∃ (F : Set (Set V)) (hF : H.IsDeltaCycle F) (e : Set V) (he : e ∈ F),
        (∀ f (hf : f ∈ F), f ≠ e → r ⟨f, hF.prop.1 hf⟩ ⟨e, hF.prop.1 he⟩) ∧ B = F \ {e} :=
  Iff.rfl

/-- Every broken cycle of `H` is a subset of `E(H)`. -/
theorem IsBrokenCycle.subset_edgeSet {H : Hypergraph V} {r : E(H) → E(H) → Prop} {B : Set (Set V)}
    (hB : H.IsBrokenCycle r B) : B ⊆ E(H) := by
  obtain ⟨F, hF, _, -, -, rfl⟩ := hB
  exact Set.sdiff_subset.trans hF.subset_edgeSet

/-- The *`𝒞`-avoiding family* `H.nbcFamily 𝒞`: edge subsets `S ⊆ E(H)` avoiding every `B ∈ 𝒞`. -/
def nbcFamily (H : Hypergraph V) (𝒞 : Set (Set (Set V))) : Set (Set (Set V)) :=
  {S : Set (Set V) | S ⊆ E(H) ∧ ∀ B ∈ 𝒞, ¬ B ⊆ S}

/-- Definitional unfolding of `Hypergraph.nbcFamily`. -/
lemma nbcFamily_def (H : Hypergraph V) (𝒞 : Set (Set (Set V))) :
    H.nbcFamily 𝒞 = {S : Set (Set V) | S ⊆ E(H) ∧ ∀ B ∈ 𝒞, ¬ B ⊆ S} := rfl

/-- Membership characterization for the `𝒞`-avoiding family `H.nbcFamily 𝒞`. -/
@[simp, grind =]
theorem mem_nbcFamily_iff {H : Hypergraph V} {𝒞 : Set (Set (Set V))} {S : Set (Set V)} :
    S ∈ H.nbcFamily 𝒞 ↔ S ⊆ E(H) ∧ ∀ B ∈ 𝒞, ¬ B ⊆ S := Iff.rfl

/-- Every `𝒞`-avoiding edge family is contained in `𝒫 E(H)`. -/
theorem nbcFamily_subset_powerset (H : Hypergraph V) (𝒞 : Set (Set (Set V))) :
    H.nbcFamily 𝒞 ⊆ 𝒫 E(H) := fun _ h ↦ h.1

/-- The *broken-cycle-avoiding (`NBC`) family* `H.nbcAll r` avoiding all `r`-broken cycles of
`H`. -/
def nbcAll (H : Hypergraph V) (r : E(H) → E(H) → Prop) : Set (Set (Set V)) :=
  H.nbcFamily {B | H.IsBrokenCycle r B}

/-- Definitional unfolding of `Hypergraph.nbcAll`. -/
lemma nbcAll_def (H : Hypergraph V) (r : E(H) → E(H) → Prop) :
    H.nbcAll r = H.nbcFamily {B | H.IsBrokenCycle r B} := rfl

/-- Membership characterization for the `r`-broken-cycle-avoiding family `H.nbcAll r`. -/
@[simp, grind =]
theorem mem_nbcAll_iff {H : Hypergraph V} {r : E(H) → E(H) → Prop} {S : Set (Set V)} :
    S ∈ H.nbcAll r ↔ S ⊆ E(H) ∧ ∀ B, H.IsBrokenCycle r B → ¬ B ⊆ S := Iff.rfl

/-- Every `r`-broken-cycle-avoiding edge subset lies in `𝒫 E(H)`. -/
theorem nbcAll_subset_powerset (H : Hypergraph V) (r : E(H) → E(H) → Prop) :
    H.nbcAll r ⊆ 𝒫 E(H) := H.nbcFamily_subset_powerset _

/-- The *chromatic counting function* `H.chromaticCount k`: the natural cardinality of the type of
vertex maps `c : V(H) → Fin k` that are non-monochromatic on every hyperedge `e ∈ E(H)`. -/
noncomputable def chromaticCount (H : Hypergraph V) (k : ℕ) : ℕ :=
  Nat.card {c : V(H) → Fin k //
    ∀ e ∈ E(H), ∃ (u : V(H)) (v : V(H)), (u : V) ∈ e ∧ (v : V) ∈ e ∧ c u ≠ c v}

/-- Definitional unfolding of `Hypergraph.chromaticCount`. -/
lemma chromaticCount_def (H : Hypergraph V) (k : ℕ) :
    H.chromaticCount k = Nat.card {c : V(H) → Fin k //
      ∀ e ∈ E(H), ∃ (u : V(H)) (v : V(H)), (u : V) ∈ e ∧ (v : V) ∈ e ∧ c u ≠ c v} := rfl

/-- The empty hypergraph `⊥` has chromatic count `1` for every `k : ℕ`. -/
@[simp]
theorem bot_chromaticCount (k : ℕ) : (⊥ : Hypergraph V).chromaticCount k = 1 := by
  rw [chromaticCount_def]
  have : Unique {c : V((⊥ : Hypergraph V)) → Fin k //
      ∀ e ∈ E((⊥ : Hypergraph V)),
        ∃ (u : V((⊥ : Hypergraph V))) (v : V((⊥ : Hypergraph V))),
          (u : V) ∈ e ∧ (v : V) ∈ e ∧ c u ≠ c v} :=
    { default := ⟨fun u ↦ (Set.notMem_empty _ u.property).elim, by simp⟩
      uniq := fun ⟨_, _⟩ ↦ Subtype.ext (funext fun u ↦ (Set.notMem_empty _ u.property).elim) }
  exact Nat.card_unique

/-- A total coloring `c' : V → C` extending `c : V(H) → C` on `V(H)` is proper if and only if `c`
is non-monochromatic on every `e ∈ E(H)`. -/
theorem isProperColoring_iff_on_vertexSet {C : Type*} {H : Hypergraph V} {c' : V → C}
    {c : V(H) → C} (hc : ∀ u : V(H), c' u = c u) :
    H.IsProperColoring c' ↔
      ∀ e ∈ E(H), ∃ (u : V(H)) (v : V(H)), (u : V) ∈ e ∧ (v : V) ∈ e ∧ c u ≠ c v := by
  rw [isProperColoring_def]
  refine ⟨fun h e he ↦ ?_, fun h e he ↦ ?_⟩
  · obtain ⟨u, hu, v, hv, hne⟩ := h e he
    let u' : V(H) := ⟨u, H.mem_vertexSet_of_mem_edgeSet he hu⟩
    let v' : V(H) := ⟨v, H.mem_vertexSet_of_mem_edgeSet he hv⟩
    exact ⟨u', v', hu, hv, by rwa [← hc u', ← hc v']⟩
  · obtain ⟨u, v, hu, hv, hne⟩ := h e he
    exact ⟨u, hu, v, hv, by rwa [hc u, hc v]⟩

/-- When `V(H) = Set.univ`, non-monochromatic `Fin k`-colorings on `V(H)` are in canonical
bijection with `{c : V → Fin k // H.IsProperColoring c}`. -/
def properColoringEquivOfVertexSetEqUniv {H : Hypergraph V} (hV : V(H) = Set.univ) (k : ℕ) :
    {c : V(H) → Fin k //
      ∀ e ∈ E(H), ∃ (u : V(H)) (v : V(H)), (u : V) ∈ e ∧ (v : V) ∈ e ∧ c u ≠ c v} ≃
      {c : V → Fin k // H.IsProperColoring c} where
  toFun c := ⟨fun v ↦ c.val ⟨v, hV ▸ Set.mem_univ v⟩,
    (H.isProperColoring_iff_on_vertexSet (fun _ ↦ rfl)).mpr c.property⟩
  invFun c := ⟨fun u ↦ c.val u.val, (H.isProperColoring_iff_on_vertexSet
      (fun _ ↦ rfl)).mp c.property⟩
  left_inv _ := Subtype.ext (funext fun ⟨_, _⟩ ↦ rfl)
  right_inv _ := Subtype.ext rfl

/-- Evaluation of the forward map of `properColoringEquivOfVertexSetEqUniv` at a vertex `v`. -/
@[simp, grind =]
theorem properColoringEquivOfVertexSetEqUniv_apply_coe {H : Hypergraph V} (hV : V(H) = Set.univ)
    (k : ℕ)
    (c : {c : V(H) → Fin k //
      ∀ e ∈ E(H), ∃ (u : V(H)) (v : V(H)), (u : V) ∈ e ∧ (v : V) ∈ e ∧ c u ≠ c v})
    (v : V) :
    (H.properColoringEquivOfVertexSetEqUniv hV k c : V → Fin k) v =
      c.val ⟨v, hV ▸ Set.mem_univ v⟩ := rfl

/-- Evaluation of the inverse map of `properColoringEquivOfVertexSetEqUniv` at `u : V(H)`. -/
@[simp, grind =]
theorem properColoringEquivOfVertexSetEqUniv_symm_apply_coe {H : Hypergraph V}
    (hV : V(H) = Set.univ) (k : ℕ) (c : {c : V → Fin k // H.IsProperColoring c}) (u : V(H)) :
    ((H.properColoringEquivOfVertexSetEqUniv hV k).symm c : V(H) → Fin k) u = c.val u.val := rfl

/-- When `V(H) = Set.univ`, `H.chromaticCount k = Nat.card {c : V → Fin k //
H.IsProperColoring c}`. -/
theorem chromaticCount_eq_card_isProperColoring {H : Hypergraph V} (hV : V(H) = Set.univ) (k : ℕ) :
    H.chromaticCount k = Nat.card {c : V → Fin k // H.IsProperColoring c} := by
  rw [chromaticCount_def]
  exact Nat.card_congr (H.properColoringEquivOfVertexSetEqUniv hV k)

end BrokenCycleDefs

section DeltaCycleLaws

variable {V : Type*}

/-- If `V(H)` is finite, then `H.nbcFamily 𝒞` is finite for every `𝒞`. -/
theorem finite_nbcFamily {H : Hypergraph V} (hV : V(H).Finite) (𝒞 : Set (Set (Set V))) :
    (H.nbcFamily 𝒞).Finite :=
  (H.finite_edgeSet_of_finite_vertexSet hV).powerset.subset (H.nbcFamily_subset_powerset 𝒞)

/-- If `V(H)` is finite, then `H.nbcAll r` is finite. -/
theorem finite_nbcAll {H : Hypergraph V} (hV : V(H).Finite) (r : E(H) → E(H) → Prop) :
    (H.nbcAll r).Finite := H.finite_nbcFamily hV _

/-- When `V(H)` is finite, every component-preserving edge subset `F` contains a $\delta$-cycle
`F₀ ⊆ F`. -/
theorem IsComponentPreserving.exists_isDeltaCycle_subset {H : Hypergraph V} (hV : V(H).Finite)
    {F : Set (Set V)} (hF : H.IsComponentPreserving F) :
    ∃ F₀ ⊆ F, H.IsDeltaCycle F₀ := by
  let P : Set (Set V) → Prop := fun X ↦ X ⊆ F ∧ H.IsComponentPreserving X
  obtain ⟨F₀, hmin⟩ := exists_minimalFor_of_wellFoundedLT P Set.ncard ⟨F, Set.Subset.rfl, hF⟩
  have hsmono : StrictMonoOn Set.ncard (Set.ofPred P) := fun _ _ _ hY hlt ↦
    Set.ncard_lt_ncard hlt ((H.finite_edgeSet_of_finite_vertexSet hV).subset hY.2.subset_edgeSet)
  have hminP : Minimal P F₀ := hmin.minimal_of_strictMonoOn hsmono
  exact ⟨F₀, hminP.prop.1, hminP.prop.2, fun _ hF' hsub ↦
    hminP.le_of_le ⟨hsub.trans hminP.prop.1, hF'⟩ hsub⟩

private lemma subset_of_componentCount_pair_eq {H : Hypergraph V} (hV : V(H).Finite)
    (hcard : ∀ e ∈ E(H), 2 ≤ e.ncard) {e₁ e₂ : Set V} (he₁ : e₁ ∈ E(H)) (he₂ : e₂ ∈ E(H))
    (heq : (H.spanningSub {e₁}).componentCount = (H.spanningSub ({e₁} ∪ {e₂})).componentCount) :
    e₂ ⊆ e₁ := by
  have hne₂ : e₂.Nonempty :=
    (Set.ncard_pos (H.finite_of_mem_edgeSet hV he₂)).mp (by have := hcard e₂ he₂; omega)
  obtain ⟨C, hC, he₂C⟩ :=
    (H.componentCount_spanningSub_union_singleton_eq_iff hV {e₁} he₂ hne₂).mp heq.symm
  rcases mem_components_spanningSub_singleton he₁ hC with rfl | ⟨u, -, rfl⟩
  · exact he₂C
  · have hle := Set.ncard_le_ncard he₂C (Set.finite_singleton u)
    rw [Set.ncard_singleton] at hle; have h2 := hcard e₂ he₂; omega

/-- When `V(H)` is finite and every hyperedge of `H` has cardinality at least `2`, every
$\delta$-cycle `F` of `H` satisfies `3 ≤ F.ncard`. -/
theorem IsDeltaCycle.three_le_ncard {H : Hypergraph V} (hV : V(H).Finite)
    (hcard : ∀ e ∈ E(H), 2 ≤ e.ncard) {F : Set (Set V)} (hF : H.IsDeltaCycle F) :
    3 ≤ F.ncard := by
  have hFfin : F.Finite := (H.finite_edgeSet_of_finite_vertexSet hV).subset hF.subset_edgeSet
  have hpos : 0 < F.ncard := (Set.ncard_pos hFfin).mpr hF.nonempty
  by_contra hlt
  rcases (by omega : F.ncard = 1 ∨ F.ncard = 2) with h1 | h2
  · obtain ⟨e, rfl⟩ := Set.ncard_eq_one.mp h1
    have he : e ∈ E(H) := hF.subset_edgeSet (Set.mem_singleton e)
    have hne : e.Nonempty :=
      (Set.ncard_pos (H.finite_of_mem_edgeSet hV he)).mp (by have := hcard e he; omega)
    have hpres := hF.prop.2.2 e (Set.mem_singleton e)
    rw [Set.sdiff_self, H.componentCount_spanningSub_empty] at hpres
    have hadd := H.componentCount_spanningSub_singleton_add_ncard hV he hne
    have hge := hcard e he; omega
  · obtain ⟨e₁, e₂, hne₁₂, rfl⟩ := Set.ncard_eq_two.mp h2
    have he₁ : e₁ ∈ E(H) := hF.subset_edgeSet (Set.mem_insert e₁ {e₂})
    have he₂ : e₂ ∈ E(H) := hF.subset_edgeSet (Set.mem_insert_of_mem e₁ (Set.mem_singleton e₂))
    have hpair : ({e₁, e₂} : Set (Set V)) = {e₁} ∪ {e₂} := Set.singleton_union.symm
    have hdiff₂ : ({e₁, e₂} : Set (Set V)) \ {e₂} = {e₁} := by
      ext f; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
      exact ⟨fun ⟨hf, hne⟩ ↦ hf.resolve_right hne, fun hf ↦ ⟨Or.inl hf, hf ▸ hne₁₂⟩⟩
    have hdiff₁ : ({e₁, e₂} : Set (Set V)) \ {e₁} = {e₂} := by
      ext f; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
      exact ⟨fun ⟨hf, hne⟩ ↦ hf.resolve_left hne, fun hf ↦ ⟨Or.inr hf, hf ▸ hne₁₂.symm⟩⟩
    have hp₂ := hF.prop.2.2 e₂ (Set.mem_insert_of_mem e₁ (Set.mem_singleton e₂))
    rw [hdiff₂, hpair] at hp₂
    have hp₁ := hF.prop.2.2 e₁ (Set.mem_insert e₁ {e₂})
    rw [hdiff₁, hpair, Set.union_comm] at hp₁
    exact hne₁₂ (Set.Subset.antisymm
      (subset_of_componentCount_pair_eq hV hcard he₂ he₁ hp₁)
      (subset_of_componentCount_pair_eq hV hcard he₁ he₂ hp₂))

/-- When `V(H)` is finite and every hyperedge of `H` has cardinality at least `2`, every broken
cycle `B` of `H` satisfies `2 ≤ B.ncard`. -/
theorem IsBrokenCycle.two_le_ncard {H : Hypergraph V} (hV : V(H).Finite)
    (hcard : ∀ e ∈ E(H), 2 ≤ e.ncard) {r : E(H) → E(H) → Prop} {B : Set (Set V)}
    (hB : H.IsBrokenCycle r B) : 2 ≤ B.ncard := by
  obtain ⟨F, hF, e, he, -, rfl⟩ := hB
  have h3 := hF.three_le_ncard hV hcard
  rw [Set.ncard_sdiff_singleton_of_mem he]; omega

/-- When `V(H)` is finite and every hyperedge has cardinality at least `2`, `∅ ∈ H.nbcAll r`. -/
theorem empty_mem_nbcAll {H : Hypergraph V} (hV : V(H).Finite)
    (hcard : ∀ e ∈ E(H), 2 ≤ e.ncard) (r : E(H) → E(H) → Prop) : ∅ ∈ H.nbcAll r := by
  refine mem_nbcAll_iff.mpr ⟨Set.empty_subset _, fun B hB hsub ↦ ?_⟩
  have h2 := hB.two_le_ncard hV hcard
  rw [Set.subset_empty_iff.mp hsub, Set.ncard_empty] at h2; omega

/-- When `V(H)` is finite and every hyperedge has cardinality at least `2`, `{e} ∈ H.nbcAll r` for
every `e ∈ E(H)`. -/
theorem singleton_mem_nbcAll {H : Hypergraph V} (hV : V(H).Finite)
    (hcard : ∀ e ∈ E(H), 2 ≤ e.ncard) (r : E(H) → E(H) → Prop) {e : Set V} (he : e ∈ E(H)) :
    {e} ∈ H.nbcAll r := by
  refine mem_nbcAll_iff.mpr ⟨Set.singleton_subset_iff.mpr he, fun B hB hsub ↦ ?_⟩
  have h2 := hB.two_le_ncard hV hcard
  have hle := Set.ncard_le_ncard hsub (Set.finite_singleton e)
  rw [Set.ncard_singleton] at hle; omega

private lemma exists_max_of_isStrictTotalOrder {α : Type*} (r : α → α → Prop)
    [IsStrictTotalOrder α r] {s : Finset α} (hne : s.Nonempty) :
    ∃ m ∈ s, ∀ x ∈ s, x ≠ m → r x m := by
  classical
  let _ : LinearOrder α := linearOrderOfSTO r
  obtain ⟨m, hm, hmax⟩ := s.exists_max_image id hne
  exact ⟨m, hm, fun x hx hxm ↦ (hmax x hx).resolve_left hxm⟩

/-- Relative to any strict total order `r` on `E(H)`, no `S ∈ H.nbcAll r` contains a
$\delta$-cycle of a hypergraph `H` with finite vertex set. -/
theorem not_subset_of_mem_nbcAll_of_isDeltaCycle {H : Hypergraph V} (hV : V(H).Finite)
    {r : E(H) → E(H) → Prop} [IsStrictTotalOrder E(H) r] {S F : Set (Set V)}
    (hS : S ∈ H.nbcAll r) (hF : H.IsDeltaCycle F) : ¬ F ⊆ S := by
  intro hFS
  have : Finite E(H) := (H.finite_edgeSet_of_finite_vertexSet hV).to_subtype
  let t : Set E(H) := {x : E(H) | (x : Set V) ∈ F}
  have htfin : t.Finite := Set.toFinite t
  obtain ⟨e₀, he₀F⟩ := hF.nonempty
  obtain ⟨m, hm, hmax⟩ := exists_max_of_isStrictTotalOrder r
    (s := htfin.toFinset) ⟨⟨e₀, hF.subset_edgeSet he₀F⟩, htfin.mem_toFinset.mpr he₀F⟩
  have hB : H.IsBrokenCycle r (F \ {(m : Set V)}) :=
    ⟨F, hF, m.val, htfin.mem_toFinset.mp hm, fun f hf hne ↦ hmax ⟨f, hF.subset_edgeSet hf⟩
      (htfin.mem_toFinset.mpr hf) fun heq ↦ hne (congrArg Subtype.val heq), rfl⟩
  exact (mem_nbcAll_iff.mp hS).2 _ hB (Set.sdiff_subset.trans hFS)

end DeltaCycleLaws

section TrinksBrokenCycle

variable {V : Type*}

/-- **Trinks's general broken-cycle cancellation theorem (`Finset.sum`).** Over any additive
abelian group `M`, for any family `𝒞` of `r`-broken cycles of a finite-vertex hypergraph `H` and
any weight `w` negating across component-preserving single-edge insertions, summing `w` over
`𝒫 E(H)` agrees with summing `w` over `H.nbcFamily 𝒞`. -/
theorem sum_powerset_eq_sum_nbcFamily {M : Type*} [AddCommGroup M] {H : Hypergraph V}
    (hV : V(H).Finite) {r : E(H) → E(H) → Prop} [IsStrictTotalOrder E(H) r]
    {𝒞 : Set (Set (Set V))} (h𝒞 : 𝒞 ⊆ {B | H.IsBrokenCycle r B}) {w : Set (Set V) → M}
    (hw : ∀ ⦃S e⦄, S ⊆ E(H) → e ∈ E(H) → e ∉ S →
      (H.spanningSub (S ∪ {e})).componentCount = (H.spanningSub S).componentCount →
      w (S ∪ {e}) = -w S) :
    ∑ S ∈ (H.finite_edgeSet_of_finite_vertexSet hV).powerset.toFinset, w S =
      ∑ S ∈ (H.finite_nbcFamily hV 𝒞).toFinset, w S := by
  classical
  set hEfin := H.finite_edgeSet_of_finite_vertexSet hV
  set P₀ := hEfin.powerset.toFinset
  set N₀ := (H.finite_nbcFamily hV 𝒞).toFinset
  have hNP : N₀ ⊆ P₀ := fun S hS ↦
    hEfin.powerset.mem_toFinset.mpr ((H.finite_nbcFamily hV 𝒞).mem_toFinset.mp hS).1
  rw [← Finset.sum_sdiff hNP]
  suffices hzero : ∑ S ∈ P₀ \ N₀, w S = 0 by rw [hzero, zero_add]
  have h𝒞fin : 𝒞.Finite := hEfin.powerset.subset fun B hB ↦ (h𝒞 hB).subset_edgeSet
  have : Finite 𝒞 := h𝒞fin.to_subtype
  let _ : Fintype 𝒞 := Fintype.ofFinite 𝒞
  obtain ⟨_, ⟨emb⟩⟩ := Finite.exists_equiv_fin 𝒞
  let Fb (b : 𝒞) : Set (Set V) := (h𝒞 b.property).choose
  have hFb (b : 𝒞) : H.IsDeltaCycle (Fb b) := (h𝒞 b.property).choose_spec.choose
  let eb (b : 𝒞) : Set V := (h𝒞 b.property).choose_spec.choose_spec.choose
  have heb_mem (b : 𝒞) : eb b ∈ Fb b := (h𝒞 b.property).choose_spec.choose_spec.choose_spec.choose
  have heb_E (b : 𝒞) : eb b ∈ E(H) := (hFb b).subset_edgeSet (heb_mem b)
  let ebSub (b : 𝒞) : E(H) := ⟨eb b, heb_E b⟩
  have heb_max (b : 𝒞) : ∀ f (hf : f ∈ Fb b), f ≠ eb b →
      r ⟨f, (hFb b).subset_edgeSet hf⟩ (ebSub b) :=
    (h𝒞 b.property).choose_spec.choose_spec.choose_spec.choose_spec.1
  have hb_eq (b : 𝒞) : b.val = Fb b \ {eb b} :=
    (h𝒞 b.property).choose_spec.choose_spec.choose_spec.choose_spec.2
  have heb_notMem (b : 𝒞) : eb b ∉ b.val := by rw [hb_eq b]; simp
  have hb_union (b : 𝒞) : b.val ∪ {eb b} = Fb b := by
    rw [hb_eq b, Set.sdiff_union_of_subset (Set.singleton_subset_iff.mpr (heb_mem b))]
  let prec (x y : 𝒞) : Prop := r (ebSub x) (ebSub y) ∨ (ebSub x = ebSub y ∧ emb x < emb y)
  have hSTO_prec : IsStrictTotalOrder 𝒞 prec :=
    { toTrichotomous := Std.trichotomous_of_rel_or_eq_or_rel_swap fun {x y} ↦ by
        rcases trichotomous_of r (ebSub x) (ebSub y) with hlt | heq | hgt
        · exact Or.inl (Or.inl hlt)
        · rcases lt_trichotomy (emb x) (emb y) with h₁ | h₂ | h₃
          · exact Or.inl (Or.inr ⟨heq, h₁⟩)
          · exact Or.inr (Or.inl (emb.injective h₂))
          · exact Or.inr (Or.inr (Or.inr ⟨heq.symm, h₃⟩))
        · exact Or.inr (Or.inr (Or.inl hgt))
      irrefl := fun _ h ↦ h.elim (irrefl _) fun ⟨_, hlt⟩ ↦ lt_irrefl _ hlt
      trans := fun _ _ _ hxy hyz ↦ by
        rcases hxy with h₁ | ⟨he₁, hlt₁⟩ <;> rcases hyz with h₂ | ⟨he₂, hlt₂⟩
        · exact Or.inl (_root_.trans h₁ h₂)
        · exact Or.inl (he₂ ▸ h₁)
        · exact Or.inl (he₁.symm ▸ h₂)
        · exact Or.inr ⟨he₁.trans he₂, lt_trans hlt₁ hlt₂⟩ }
  set D := P₀ \ N₀
  have hmemD : ∀ {S : Set (Set V)}, S ∈ D ↔ S ⊆ E(H) ∧ ∃ b : 𝒞, b.val ⊆ S := by
    intro S; simp only [D, Finset.mem_sdiff, P₀, N₀, Set.Finite.mem_toFinset, Set.mem_powerset_iff,
      mem_nbcFamily_iff]
    exact ⟨fun ⟨hS, hn⟩ ↦ ⟨hS, by
        by_contra hall; push Not at hall; exact hn ⟨hS, fun B hB ↦ hall ⟨B, hB⟩⟩⟩,
      fun ⟨hS, b, hbS⟩ ↦ ⟨hS, fun ⟨_, hn⟩ ↦ hn b.val b.property hbS⟩⟩
  have hex_min : ∀ S, S ∈ D → ∃ m : 𝒞, m.val ⊆ S ∧ ∀ b : 𝒞, b.val ⊆ S → b ≠ m → prec m b := by
    intro S hS; obtain ⟨_, b, hbS⟩ := hmemD.mp hS
    obtain ⟨m, hm, hmin⟩ := exists_max_of_isStrictTotalOrder (Function.swap prec)
      (s := Finset.univ.filter fun x : 𝒞 ↦ x.val ⊆ S) ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b,
        hbS⟩⟩
    exact ⟨m, (Finset.mem_filter.mp hm).2, fun x hxS hxm ↦
      hmin x (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxS⟩) hxm⟩
  let bMin (S : Set (Set V)) (hS : S ∈ D) : 𝒞 := (hex_min S hS).choose
  have hbMin_sub (S : Set (Set V)) (hS : S ∈ D) : (bMin S hS).val ⊆ S :=
    (hex_min S hS).choose_spec.1
  have hbMin_min (S : Set (Set V)) (hS : S ∈ D) :
      ∀ b : 𝒞, b.val ⊆ S → b ≠ bMin S hS → prec (bMin S hS) b := (hex_min S hS).choose_spec.2
  let toggle (S : Set (Set V)) (e : Set V) : Set (Set V) := if e ∈ S then S \ {e} else S ∪ {e}
  let tau (S : Set (Set V)) (hS : S ∈ D) : Set (Set V) := toggle S (eb (bMin S hS))
  have htau_mem : ∀ S (hS : S ∈ D), tau S hS ∈ D := by
    intro S hS; have hSE : S ⊆ E(H) := (hmemD.mp hS).1; set b₀ := bMin S hS
    refine hmemD.mpr ⟨?_, b₀, ?_⟩
    · dsimp only [tau, toggle]; split_ifs
      · exact Set.sdiff_subset.trans hSE
      · exact Set.union_subset hSE (Set.singleton_subset_iff.mpr (heb_E b₀))
    · intro f hf; dsimp only [tau, toggle]; split_ifs
      · exact ⟨hbMin_sub S hS hf, fun hfe ↦ heb_notMem b₀ (hfe ▸ hf)⟩
      · exact Or.inl (hbMin_sub S hS hf)
  have hbMin_tau : ∀ S (hS : S ∈ D), bMin (tau S hS) (htau_mem S hS) = bMin S hS := by
    intro S hS; set b₀ := bMin S hS; set S' := tau S hS; set b₁ := bMin S' (htau_mem S hS)
    have hb₁S' : b₁.val ⊆ S' := hbMin_sub S' (htau_mem S hS)
    by_contra hne
    have hb₀S' : b₀.val ⊆ S' := by
      intro f hf; dsimp only [S', tau, toggle]; split_ifs
      · exact ⟨hbMin_sub S hS hf, fun hfe ↦ heb_notMem b₀ (hfe ▸ hf)⟩
      · exact Or.inl (hbMin_sub S hS hf)
    have hprec₁₀ : prec b₁ b₀ := hbMin_min S' (htau_mem S hS) b₀ hb₀S' (Ne.symm hne)
    have hnot_b₁S : ¬ b₁.val ⊆ S := fun hb₁S ↦
      hSTO_prec.irrefl b₁ (hSTO_prec.trans _ _ _ hprec₁₀ (hbMin_min S hS b₁ hb₁S hne))
    have heb₀_notS : eb b₀ ∉ S := by
      intro hin; have hS'eq : S' = S \ {eb b₀} := by simp [S', tau, toggle, b₀, hin]
      rw [hS'eq] at hb₁S'; exact hnot_b₁S (hb₁S'.trans Set.sdiff_subset)
    have hS'eq : S' = S ∪ {eb b₀} := by simp [S', tau, toggle, b₀, heb₀_notS]
    rw [hS'eq] at hb₁S'
    have heb₀_b₁ : eb b₀ ∈ b₁.val := by
      by_contra hnot; refine hnot_b₁S fun f hf ↦ ?_
      rcases hb₁S' hf with hfS | hfe
      · exact hfS
      · exact (hnot ((Set.mem_singleton_iff.mp hfe) ▸ hf)).elim
    rw [hb_eq b₁] at heb₀_b₁
    exact hSTO_prec.irrefl b₀
      (hSTO_prec.trans _ _ _ (Or.inl (heb_max b₁ (eb b₀) heb₀_b₁.1 heb₀_b₁.2)) hprec₁₀)
  refine Finset.sum_involution tau ?_ ?_ htau_mem ?_
  · intro S hS; have hSE : S ⊆ E(H) := (hmemD.mp hS).1; set b₀ := bMin S hS
    have hBpres : (H.spanningSub (b₀.val ∪ {eb b₀})).componentCount =
        (H.spanningSub b₀.val).componentCount := by
      rw [hb_union b₀, hb_eq b₀]; exact ((hFb b₀).prop.2.2 (eb b₀) (heb_mem b₀)).symm
    have hb₀_sdiff : b₀.val ⊆ S \ {eb b₀} := fun f hf ↦
      ⟨hbMin_sub S hS hf, fun hfe ↦ heb_notMem b₀ (hfe ▸ hf)⟩
    have hsdiff_pres := componentCount_spanningSub_union_singleton_eq_of_subset hV hb₀_sdiff
      (heb_E b₀) hBpres
    dsimp only [tau, toggle]; split_ifs with hin
    · have hw' := hw (Set.sdiff_subset.trans hSE) (heb_E b₀) (by simp) hsdiff_pres
      rw [Set.sdiff_union_of_subset (Set.singleton_subset_iff.mpr hin)] at hw'
      rw [hw', neg_add_cancel]
    · rw [Set.sdiff_singleton_eq_self hin] at hsdiff_pres
      rw [hw hSE (heb_E b₀) hin hsdiff_pres, add_neg_cancel]
  · intro S hS _ heq; set e₀ := eb (bMin S hS)
    change toggle S e₀ = S at heq; dsimp only [toggle] at heq; split_ifs at heq with hin
    · have hmem : e₀ ∈ S \ {e₀} := by rwa [heq]
      exact hmem.2 rfl
    · have hmem : e₀ ∈ S ∪ {e₀} := Set.mem_union_right S (Set.mem_singleton e₀)
      rw [heq] at hmem; exact hin hmem
  · intro S hS; dsimp only [tau]; rw [hbMin_tau S hS]; set e₀ := eb (bMin S hS)
    by_cases hin : e₀ ∈ S
    · have h₁ : toggle S e₀ = S \ {e₀} := by simp [toggle, hin]
      have hn : e₀ ∉ S \ {e₀} := by simp
      have h₂ : toggle (S \ {e₀}) e₀ = (S \ {e₀}) ∪ {e₀} := by simp [toggle, hn]
      rw [h₁, h₂, Set.sdiff_union_of_subset (Set.singleton_subset_iff.mpr hin)]
    · have h₁ : toggle S e₀ = S ∪ {e₀} := by simp [toggle, hin]
      have h₂ : toggle (S ∪ {e₀}) e₀ = (S ∪ {e₀}) \ {e₀} := by simp [toggle]
      rw [h₁, h₂, Set.union_sdiff_cancel_right
        (Set.disjoint_iff.mp (Set.disjoint_singleton_right.mpr hin))]

/-- **Trinks's general broken-cycle cancellation theorem (`finsum`).** -/
theorem finsum_powerset_eq_finsum_nbcFamily {M : Type*} [AddCommGroup M] {H : Hypergraph V}
    (hV : V(H).Finite) {r : E(H) → E(H) → Prop} [IsStrictTotalOrder E(H) r]
    {𝒞 : Set (Set (Set V))} (h𝒞 : 𝒞 ⊆ {B | H.IsBrokenCycle r B}) {w : Set (Set V) → M}
    (hw : ∀ ⦃S e⦄, S ⊆ E(H) → e ∈ E(H) → e ∉ S →
      (H.spanningSub (S ∪ {e})).componentCount = (H.spanningSub S).componentCount →
      w (S ∪ {e}) = -w S) :
    (∑ᶠ S ∈ 𝒫 E(H), w S) = ∑ᶠ S ∈ H.nbcFamily 𝒞, w S := by
  rw [finsum_mem_eq_finite_toFinset_sum _ (H.finite_edgeSet_of_finite_vertexSet hV).powerset,
    finsum_mem_eq_finite_toFinset_sum _ (H.finite_nbcFamily hV 𝒞),
    H.sum_powerset_eq_sum_nbcFamily hV h𝒞 hw]

private lemma forall_mem_eq_iff_vertReachable {H : Hypergraph V} {S : Set (Set V)}
    (hS : S ⊆ E(H)) {k : ℕ} (c : V(H) → Fin k) :
    (∀ e ∈ S, ∀ u v : V(H), (u : V) ∈ e → (v : V) ∈ e → c u = c v) ↔
      ∀ u v : V(H), (H.spanningSub S).VertReachable (u : V) (v : V) → c u = c v := by
  refine ⟨fun hmono u v hreach ↦ ?_, fun hreach e he u v hu hv ↦
    hreach u v (VertReachable.of_mem_edgeSet (mem_spanningSub_edgeSet_iff.mpr ⟨he, hS he⟩) hu hv)⟩
  rcases hreach with ⟨-, -, hrel⟩
  have key : ∀ {x y : V} (hx : x ∈ V(H)) (hy : y ∈ V(H)),
      Relation.ReflTransGen (H.spanningSub S).Adj x y → c ⟨x, hx⟩ = c ⟨y, hy⟩ := by
    intro x y hx hy hr
    induction hr with
    | refl => rfl
    | @tail z w _ hadj ih =>
      obtain ⟨-, e, he, hz, hw⟩ := hadj
      have hzV : z ∈ V(H) := H.mem_vertexSet_of_mem_edgeSet he.2 hz
      exact (ih hzV).trans (hmono e he.1 ⟨z, hzV⟩ ⟨w, hy⟩ hz hw)
  exact key u.property v.property hrel

private noncomputable def constOnComponentsEquiv (H : Hypergraph V) (S : Set (Set V)) (k : ℕ) :
    {c : V(H) → Fin k //
      ∀ u v : V(H), (H.spanningSub S).VertReachable (u : V) (v : V) → c u = c v} ≃
      ((H.spanningSub S).components → Fin k) where
  toFun c C :=
    let hne := (H.spanningSub S).nonempty_of_mem_components C.property
    c.val ⟨hne.choose, by
      simpa using (H.spanningSub S).subset_vertexSet_of_mem_components C.property hne.choose_spec⟩
  invFun g :=
    ⟨fun u ↦ g ⟨(H.spanningSub S).componentOf u.val,
        (H.spanningSub S).componentOf_mem_components (by simp [u.property])⟩,
      fun u v huv ↦ congrArg g (Subtype.ext
        (((H.spanningSub S).componentOf_eq_componentOf_iff (by simp [u.property])).mpr huv))⟩
  left_inv c := Subtype.ext <| funext fun u ↦ by
    dsimp only
    set C₀ : (H.spanningSub S).components :=
      ⟨(H.spanningSub S).componentOf u.val,
        (H.spanningSub S).componentOf_mem_components (by simp [u.property])⟩
    set hne := (H.spanningSub S).nonempty_of_mem_components C₀.property
    exact (c.property u ⟨hne.choose, _⟩ (mem_componentOf_iff.mp hne.choose_spec)).symm
  right_inv g := funext fun C ↦ by
    dsimp only; set hne := (H.spanningSub S).nonempty_of_mem_components C.property
    congr 1; exact Subtype.ext ((H.spanningSub S).componentOf_eq_of_mem_components C.property
      hne.choose_spec)

/-- **Powerset chromatic counting formula (`Finset.sum`).** For any hypergraph `H` with finite
vertex set `V(H)` and any `k : ℕ`, `(H.chromaticCount k : ℤ)` equals the alternating sum over all
`S ⊆ E(H)` of `(-1) ^ S.ncard * k ^ (H.spanningSub S).componentCount`. -/
theorem chromaticCount_eq_sum_powerset {H : Hypergraph V} (hV : V(H).Finite) (k : ℕ) :
    (H.chromaticCount k : ℤ) =
      ∑ S ∈ (H.finite_edgeSet_of_finite_vertexSet hV).powerset.toFinset,
        (-1 : ℤ) ^ S.ncard * (k : ℤ) ^ (H.spanningSub S).componentCount := by
  classical
  have : Finite V(H) := hV.to_subtype
  let _ : Fintype V(H) := Fintype.ofFinite V(H)
  set hEfin := H.finite_edgeSet_of_finite_vertexSet hV
  set E₀ := hEfin.toFinset
  let isMono (e : Set V) (c : V(H) → Fin k) : Prop :=
    ∀ u v : V(H), (u : V) ∈ e → (v : V) ∈ e → c u = c v
  have hprod : ∀ c : V(H) → Fin k,
      (∏ e ∈ E₀, (1 - (if isMono e c then (1 : ℤ) else 0))) =
        if ∀ e ∈ E(H), ∃ (u : V(H)) (v : V(H)), (u : V) ∈ e ∧ (v : V) ∈ e ∧ c u ≠ c v
        then 1 else 0 := by
    intro c; split_ifs with hprop
    · refine Finset.prod_eq_one fun e he ↦ ?_
      obtain ⟨u, v, hu, hv, hne⟩ := hprop e (hEfin.mem_toFinset.mp he)
      have hnm : ¬ isMono e c := fun hm ↦ hne (hm u v hu hv)
      simp [hnm]
    · push Not at hprop; obtain ⟨e, he, hm⟩ := hprop
      have hm' : isMono e c := hm
      exact Finset.prod_eq_zero (hEfin.mem_toFinset.mpr he) (by rw [ite_eq_left hm', sub_self])
  have hlhs : (H.chromaticCount k : ℤ) =
      ∑ c : V(H) → Fin k, ∏ e ∈ E₀, (1 - (if isMono e c then (1 : ℤ) else 0)) := by
    rw [Finset.sum_congr rfl fun c _ ↦ hprod c, Finset.sum_boole, chromaticCount_def,
      Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hexpand : ∀ c : V(H) → Fin k,
      (∏ e ∈ E₀, (1 - (if isMono e c then (1 : ℤ) else 0))) =
        ∑ t ∈ E₀.powerset, (-1 : ℤ) ^ #t * (if ∀ e ∈ t, isMono e c then 1 else 0) := by
    intro c; simp only [sub_eq_add_neg]; rw [Finset.prod_one_add]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    by_cases hall : ∀ e ∈ t, isMono e c
    · have hp : ∀ e ∈ t, (-(if isMono e c then (1 : ℤ) else 0)) = (-1 : ℤ) :=
        fun e he ↦ by simp [hall e he]
      rw [ite_eq_left hall, mul_one, Finset.prod_congr rfl hp, Finset.prod_const]
    · push Not at hall; obtain ⟨e, het, hnm⟩ := hall
      have hnall : ¬ ∀ e ∈ t, isMono e c := fun h ↦ hnm (h e het)
      rw [ite_eq_right hnall, mul_zero]
      exact Finset.prod_eq_zero het (by simp [hnm])
  have hinter : ∀ t ∈ E₀.powerset,
      (∑ c : V(H) → Fin k, if ∀ e ∈ t, isMono e c then (1 : ℤ) else 0) =
        (k : ℤ) ^ (H.spanningSub (t : Set (Set V))).componentCount := by
    intro t ht
    have htE : (t : Set (Set V)) ⊆ E(H) := fun e he ↦
      hEfin.mem_toFinset.mp (Finset.mem_powerset.mp ht (Finset.mem_coe.mp he))
    rw [Finset.sum_boole]; norm_cast
    have hiff : ∀ c : V(H) → Fin k, (∀ e ∈ t, isMono e c) ↔
        ∀ u v : V(H), (H.spanningSub (t : Set (Set V))).VertReachable (u : V) (v : V) →
          c u = c v := fun c ↦ forall_mem_eq_iff_vertReachable htE c
    have hcard_eq : #(Finset.univ.filter fun c : V(H) → Fin k ↦ ∀ e ∈ t, isMono e c) =
        Fintype.card {c : V(H) → Fin k //
          ∀ u v : V(H), (H.spanningSub (t : Set (Set V))).VertReachable (u : V) (v : V) →
            c u = c v} := by
      rw [Fintype.card_subtype]; congr 1; ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hiff c
    have hCfin : (H.spanningSub (t : Set (Set V))).components.Finite :=
      finite_components (by simpa using hV)
    have : Finite (H.spanningSub (t : Set (Set V))).components := hCfin.to_subtype
    let _ : Fintype (H.spanningSub (t : Set (Set V))).components := Fintype.ofFinite _
    rw [hcard_eq, Fintype.card_congr (constOnComponentsEquiv H (t : Set (Set V)) k),
      Fintype.card_fun, Fintype.card_fin, componentCount_def,
      Set.ncard_eq_toFinset_card _ hCfin, Set.Finite.toFinset_eq_toFinset, Set.toFinset_card]
  rw [hlhs, Finset.sum_congr rfl fun c _ ↦ hexpand c, Finset.sum_comm]
  have hsum_t : (∑ x ∈ E₀.powerset, ∑ y : V(H) → Fin k,
      (-1 : ℤ) ^ #x * (if ∀ e ∈ x, isMono e y then 1 else 0)) =
      ∑ t ∈ E₀.powerset, (-1 : ℤ) ^ #t *
        (k : ℤ) ^ (H.spanningSub (t : Set (Set V))).componentCount :=
    Finset.sum_congr rfl fun t ht ↦ by rw [← Finset.mul_sum, hinter t ht]
  rw [hsum_t]
  refine Finset.sum_nbij (fun t : Finset (Set V) ↦ (t : Set (Set V))) ?_ ?_ ?_ ?_
  · intro t ht; exact hEfin.powerset.mem_toFinset.mpr fun e he ↦
      hEfin.mem_toFinset.mp (Finset.mem_powerset.mp ht he)
  · exact fun _ _ _ _ h ↦ Finset.coe_injective h
  · intro S hS
    have hSE : S ⊆ E(H) := hEfin.powerset.mem_toFinset.mp hS
    have hSfin : S.Finite := hEfin.subset hSE
    exact ⟨hSfin.toFinset, Finset.mem_powerset.mpr fun e he ↦
      hEfin.mem_toFinset.mpr (hSE (hSfin.mem_toFinset.mp he)), Set.Finite.coe_toFinset hSfin⟩
  · intro t _; rw [Set.ncard_coe_finset]

/-- **Powerset chromatic counting formula (`finsum`).** -/
theorem chromaticCount_eq_finsum_powerset {H : Hypergraph V} (hV : V(H).Finite) (k : ℕ) :
    (H.chromaticCount k : ℤ) =
      ∑ᶠ S ∈ 𝒫 E(H), (-1 : ℤ) ^ S.ncard * (k : ℤ) ^ (H.spanningSub S).componentCount := by
  rw [finsum_mem_eq_finite_toFinset_sum _ (H.finite_edgeSet_of_finite_vertexSet hV).powerset,
    H.chromaticCount_eq_sum_powerset hV k]

private lemma chromaticWeight_union_singleton {H : Hypergraph V} (hV : V(H).Finite) (k : ℕ)
    {S : Set (Set V)} {e : Set V} (hS : S ⊆ E(H)) (heS : e ∉ S)
    (hcomp : (H.spanningSub (S ∪ {e})).componentCount = (H.spanningSub S).componentCount) :
    (-1 : ℤ) ^ (S ∪ {e}).ncard * (k : ℤ) ^ (H.spanningSub (S ∪ {e})).componentCount =
      -((-1 : ℤ) ^ S.ncard * (k : ℤ) ^ (H.spanningSub S).componentCount) := by
  have hSfin : S.Finite := (H.finite_edgeSet_of_finite_vertexSet hV).subset hS
  rw [Set.union_singleton, Set.ncard_insert_of_notMem heS hSfin, ← Set.union_singleton,
    hcomp, pow_succ, mul_neg_one, neg_mul]

/-- **Broken-cycle (`NBC`) chromatic counting formula (`Finset.sum`).** Relative to any strict
total order `r` on `E(H)`, `(H.chromaticCount k : ℤ)` equals the alternating sum over
`S ∈ H.nbcAll r` of `(-1) ^ S.ncard * k ^ (H.spanningSub S).componentCount`. -/
theorem chromaticCount_eq_sum_nbcAll {H : Hypergraph V} (hV : V(H).Finite)
    (r : E(H) → E(H) → Prop) [IsStrictTotalOrder E(H) r] (k : ℕ) :
    (H.chromaticCount k : ℤ) =
      ∑ S ∈ (H.finite_nbcAll hV r).toFinset,
        (-1 : ℤ) ^ S.ncard * (k : ℤ) ^ (H.spanningSub S).componentCount := by
  rw [H.chromaticCount_eq_sum_powerset hV k]
  exact H.sum_powerset_eq_sum_nbcFamily (r := r) hV Set.Subset.rfl
    fun _ _ hS _ heS hcomp ↦ chromaticWeight_union_singleton hV k hS heS hcomp

/-- **Broken-cycle (`NBC`) chromatic counting formula (`finsum`).** -/
theorem chromaticCount_eq_finsum_nbcAll {H : Hypergraph V} (hV : V(H).Finite)
    (r : E(H) → E(H) → Prop) [IsStrictTotalOrder E(H) r] (k : ℕ) :
    (H.chromaticCount k : ℤ) =
      ∑ᶠ S ∈ H.nbcAll r,
        (-1 : ℤ) ^ S.ncard * (k : ℤ) ^ (H.spanningSub S).componentCount := by
  rw [finsum_mem_eq_finite_toFinset_sum _ (H.finite_nbcAll hV r),
    H.chromaticCount_eq_sum_nbcAll hV r k]

end TrinksBrokenCycle

section NonVacuityWitnesses

private def finThreeTriangle : Hypergraph (Fin 3) where
  vertexSet := Set.univ
  edgeSet := {{0, 1}, {1, 2}, {0, 2}}
  subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _

private def finThreePath : Hypergraph (Fin 3) where
  vertexSet := Set.univ
  edgeSet := {{0, 1}, {1, 2}}
  subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _

private lemma finThreeSpanningPair_isConnected {x₁ x₂ x₃ : Fin 3}
    (hcov : ∀ x : Fin 3, x = x₁ ∨ x = x₂ ∨ x = x₃)
    (hsub : ({{x₁, x₂}, {x₂, x₃}} : Set (Set (Fin 3))) ⊆ E(finThreeTriangle)) :
    (finThreeTriangle.spanningSub {{x₁, x₂}, {x₂, x₃}}).IsConnected := by
  refine ⟨⟨x₂, Set.mem_univ x₂⟩, fun u _ v _ ↦ ?_⟩
  have he₁ : ({x₁, x₂} : Set (Fin 3)) ∈ E(finThreeTriangle.spanningSub {{x₁, x₂}, {x₂, x₃}}) :=
    mem_spanningSub_edgeSet_iff.mpr ⟨Or.inl rfl, hsub (Or.inl rfl)⟩
  have he₂ : ({x₂, x₃} : Set (Fin 3)) ∈ E(finThreeTriangle.spanningSub {{x₁, x₂}, {x₂, x₃}}) :=
    mem_spanningSub_edgeSet_iff.mpr ⟨Or.inr rfl, hsub (Or.inr rfl)⟩
  have hab := VertReachable.of_mem_edgeSet he₁ (Set.mem_insert x₁ {x₂})
    (Set.mem_insert_of_mem x₁ (Set.mem_singleton x₂))
  have hbc := VertReachable.of_mem_edgeSet he₂ (Set.mem_insert x₂ {x₃})
    (Set.mem_insert_of_mem x₂ (Set.mem_singleton x₃))
  have hbx : ∀ x : Fin 3,
      (finThreeTriangle.spanningSub {{x₁, x₂}, {x₂, x₃}}).VertReachable x₂ x := fun x ↦ by
    rcases hcov x with rfl | rfl | rfl
    · exact hab.symm
    · exact VertReachable.refl (Set.mem_univ _)
    · exact hbc
  exact (hbx u).symm.trans (hbx v)

private lemma finThreePath_isConnected : finThreePath.IsConnected := by
  have heq : finThreePath = finThreeTriangle.spanningSub {{0, 1}, {1, 2}} := by
    ext e; · rfl
    simp only [finThreePath, finThreeTriangle, mem_spanningSub_edgeSet_iff, Set.mem_insert_iff,
      Set.mem_singleton_iff]; tauto
  rw [heq]
  exact finThreeSpanningPair_isConnected (fun x ↦ by fin_cases x <;> simp)
    (fun _ h ↦ h.elim (fun he ↦ he ▸ Or.inl rfl) (fun he ↦ he ▸ Or.inr (Or.inl rfl)))

/-- Positive and negative non-vacuity witnesses on `Fin 3` for `IsConnected` and `IsDeltaCycle`:
the `2`-edge path on `Fin 3` is connected with zero $\delta$-cycles, whereas a single `2`-edge on
`Fin 3` leaves an isolated vertex and is disconnected. -/
theorem exists_isConnected_and_not_isConnected_fin_three :
    (∃ H : Hypergraph (Fin 3),
      E(H).Nonempty ∧ H.IsConnected ∧ ∀ F, ¬ H.IsDeltaCycle F) ∧
    ∃ H : Hypergraph (Fin 3), E(H).Nonempty ∧ H.HasNonemptyEdges ∧ ¬ H.IsConnected := by
  refine ⟨⟨finThreePath, ⟨{0, 1}, Or.inl rfl⟩, finThreePath_isConnected, fun F hF ↦ ?_⟩, ?_⟩
  · have hcard : ∀ e ∈ E(finThreePath), 2 ≤ e.ncard := by
      rintro e (rfl | rfl) <;> rw [Set.ncard_pair (by decide)]
    have h3 := hF.three_le_ncard (Set.toFinite _) hcard
    have hle := Set.ncard_le_ncard hF.subset_edgeSet (Set.toFinite _)
    have he2 : E(finThreePath).ncard ≤ 2 := (Set.ncard_insert_le _ _).trans (by simp)
    omega
  · let H : Hypergraph (Fin 3) :=
      { vertexSet := Set.univ, edgeSet := {{0, 1}},
        subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _ }
    refine ⟨H, ⟨{0, 1}, rfl⟩, hasNonemptyEdges_iff_empty_notMem.mpr fun h ↦
      (Set.insert_nonempty (0 : Fin 3) {1}).ne_empty h.symm, ?_⟩
    rw [isConnected_iff_componentCount_eq_one]
    have h1 : H = H.spanningSub {{0, 1}} := by ext <;> simp [H]
    have hc : H.componentCount = 2 := by
      rw [h1, H.componentCount_spanningSub_singleton (Set.toFinite _) rfl ⟨0, by simp⟩]
      have ho : H.order = 3 := by simp [order_def, H]
      rw [ho, Set.ncard_pair (by decide)]
    omega

private noncomputable def finThreeEdgeScore (s : Set (Fin 3)) : ℕ :=
  (@ite _ ((0 : Fin 3) ∈ s) (Classical.propDecidable _) 1 0) +
    (@ite _ ((1 : Fin 3) ∈ s) (Classical.propDecidable _) 2 0) +
    (@ite _ ((2 : Fin 3) ∈ s) (Classical.propDecidable _) 4 0)

private lemma finThreeEdgeScore_01 : finThreeEdgeScore {0, 1} = 3 := by simp [finThreeEdgeScore]

private lemma finThreeEdgeScore_02 : finThreeEdgeScore {0, 2} = 5 := by simp [finThreeEdgeScore]

private lemma finThreeEdgeScore_12 : finThreeEdgeScore {1, 2} = 6 := by simp [finThreeEdgeScore]

private lemma finThreeEdgeScore_injOn : Set.InjOn finThreeEdgeScore E(finThreeTriangle) := by
  rintro e₁ (rfl | rfl | rfl) e₂ (rfl | rfl | rfl) h <;>
    simp only [finThreeEdgeScore_01, finThreeEdgeScore_02, finThreeEdgeScore_12] at h <;>
    first | rfl | omega

private lemma triple_sdiff_singleton {α : Type*} {a b c : α} (hab : a ≠ b) (hac : a ≠ c) :
    ({a, b, c} : Set α) \ {a} = {b, c} := by
  ext x; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨hx, hne⟩ ↦ hx.resolve_left hne,
    fun h ↦ h.elim (fun hx ↦ ⟨Or.inr (Or.inl hx), hx ▸ hab.symm⟩)
      fun hx ↦ ⟨Or.inr (Or.inr hx), hx ▸ hac.symm⟩⟩

private lemma finThreeTriangle_ncard_le_three : E(finThreeTriangle).ncard ≤ 3 :=
  (Set.ncard_insert_le _ _).trans (Nat.add_le_add_right ((Set.ncard_insert_le _ _).trans
    (by simp)) 1)

private lemma finThreeTriangle_two_le_ncard : ∀ e ∈ E(finThreeTriangle), 2 ≤ e.ncard := by
  rintro e (rfl | rfl | rfl) <;> rw [Set.ncard_pair (by decide)]

private lemma finThreeTriangle_isDeltaCycle :
    finThreeTriangle.IsDeltaCycle E(finThreeTriangle) := by
  have hfull_conn : finThreeTriangle.componentCount = 1 := by
    rw [← isConnected_iff_componentCount_eq_one]
    refine ⟨⟨0, Set.mem_univ 0⟩, fun u _ v _ ↦ ?_⟩
    have hsub : E(finThreePath) ⊆ E(finThreeTriangle) :=
      fun _ h ↦ h.elim (fun he ↦ he ▸ Or.inl rfl) (fun he ↦ he ▸ Or.inr (Or.inl rfl))
    exact VertReachable.mono_edgeSet (H₁ := finThreePath) (H₂ := finThreeTriangle) rfl hsub
      (finThreePath_isConnected.2 (Set.mem_univ u) (Set.mem_univ v))
  have h01_12 : ({0, 1} : Set (Fin 3)) ≠ {1, 2} :=
    ne_of_mem_of_not_mem' (a := (0 : Fin 3)) (by simp) (by simp)
  have h01_02 : ({0, 1} : Set (Fin 3)) ≠ {0, 2} :=
    ne_of_mem_of_not_mem' (a := (1 : Fin 3)) (by simp) (by simp)
  have h12_02 : ({1, 2} : Set (Fin 3)) ≠ {0, 2} :=
    ne_of_mem_of_not_mem' (a := (1 : Fin 3)) (by simp) (by simp)
  have hpres : finThreeTriangle.IsComponentPreserving E(finThreeTriangle) := by
    refine ⟨Set.Subset.rfl, ⟨{0, 1}, Or.inl rfl⟩, ?_⟩
    rw [spanningSub_edgeSet_self, hfull_conn]
    rintro f (rfl | rfl | rfl)
    · have hd : E(finThreeTriangle) \ {{0, 1}} = {{1, 2}, {2, 0}} := by
        change ({{0, 1}, {1, 2}, {0, 2}} : Set (Set (Fin 3))) \ {{0, 1}} = {{1, 2}, {2, 0}}
        rw [triple_sdiff_singleton h01_12 h01_02, Set.pair_comm (0 : Fin 3) 2]
      rw [hd, ← isConnected_iff_componentCount_eq_one]
      exact finThreeSpanningPair_isConnected (fun x ↦ by fin_cases x <;> simp) (by
        rintro e (rfl | rfl)
        · exact Or.inr (Or.inl rfl)
        · rw [Set.pair_comm]; exact Or.inr (Or.inr rfl))
    · have heqE : E(finThreeTriangle) = {{1, 2}, {1, 0}, {0, 2}} := by
        ext e; simp [finThreeTriangle, Set.pair_comm (0 : Fin 3) 1]; tauto
      rw [heqE, triple_sdiff_singleton (by rw [Set.pair_comm (1 : Fin 3) 0]; exact h01_12.symm)
        h12_02, ← isConnected_iff_componentCount_eq_one]
      exact finThreeSpanningPair_isConnected (fun x ↦ by fin_cases x <;> simp) (by
        rintro e (rfl | rfl)
        · rw [Set.pair_comm]; exact Or.inl rfl
        · exact Or.inr (Or.inr rfl))
    · have heqE : E(finThreeTriangle) = {{0, 2}, {0, 1}, {1, 2}} := by
        ext e; simp [finThreeTriangle]; tauto
      rw [heqE, triple_sdiff_singleton h01_02.symm h12_02.symm,
        ← isConnected_iff_componentCount_eq_one]
      exact finThreeSpanningPair_isConnected (fun x ↦ by fin_cases x <;> simp)
        (fun _ h ↦ h.elim (fun he ↦ he ▸ Or.inl rfl) (fun he ↦ he ▸ Or.inr (Or.inl rfl)))
  obtain ⟨F₀, hsub, hF₀⟩ := hpres.exists_isDeltaCycle_subset (Set.toFinite _)
  have h3 := hF₀.three_le_ncard (Set.toFinite _) finThreeTriangle_two_le_ncard
  exact Set.eq_of_subset_of_ncard_le hsub (finThreeTriangle_ncard_le_three.trans h3)
    (Set.toFinite _) ▸ hF₀

private lemma finThreeTriangle_isProperColoring_iff {C : Type*} (c : Fin 3 → C) :
    finThreeTriangle.IsProperColoring c ↔ c 0 ≠ c 1 ∧ c 1 ≠ c 2 ∧ c 0 ≠ c 2 := by
  rw [isProperColoring_def]
  have pair_ne : ∀ {a b : Fin 3}, (∃ u ∈ ({a, b} : Set (Fin 3)), ∃ v ∈ ({a, b} : Set (Fin 3)),
      c u ≠ c v) ↔ c a ≠ c b := fun {a b} ↦ by
    refine ⟨fun ⟨u, hu, v, hv, hne⟩ ↦ ?_, fun h ↦ ⟨a, by simp, b, by simp, h⟩⟩
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
      first | exact (hne rfl).elim | exact hne | exact hne.symm
  refine ⟨fun hc ↦ ⟨pair_ne.mp (hc {0, 1} (Or.inl rfl)),
    pair_ne.mp (hc {1, 2} (Or.inr (Or.inl rfl))),
    pair_ne.mp (hc {0, 2} (Or.inr (Or.inr rfl)))⟩, ?_⟩
  rintro ⟨h01, h12, h02⟩ e (rfl | rfl | rfl)
  · exact pair_ne.mpr h01
  · exact pair_ne.mpr h12
  · exact pair_ne.mpr h02

/-- Positive and negative non-vacuity witnesses on `Fin 3` for `IsDeltaCycle`, `IsBrokenCycle`, and
`chromaticCount`: on the `2`-uniform triangle on `Fin 3`, the full edge set is a $\delta$-cycle,
`{{0, 1}, {0, 2}}` is a broken cycle while `{{0, 1}, {1, 2}}` is not, `chromaticCount 2 = 0`, and
`chromaticCount 3 = 6`. -/
theorem exists_isDeltaCycle_isBrokenCycle_chromaticCount_fin_three :
    ∃ (H : Hypergraph (Fin 3)) (r : E(H) → E(H) → Prop) (_ : IsStrictTotalOrder E(H) r),
      H.IsDeltaCycle E(H) ∧ H.IsBrokenCycle r {{0, 1}, {0, 2}} ∧
      ¬ H.IsBrokenCycle r {{0, 1}, {1, 2}} ∧ H.chromaticCount 2 = 0 ∧ H.chromaticCount 3 = 6 := by
  classical
  let r : E(finThreeTriangle) → E(finThreeTriangle) → Prop :=
    fun x y ↦ finThreeEdgeScore x.val < finThreeEdgeScore y.val
  have hSTO : IsStrictTotalOrder E(finThreeTriangle) r :=
    { toTrichotomous := Std.trichotomous_of_rel_or_eq_or_rel_swap fun {x y} ↦ by
        rcases lt_trichotomy (finThreeEdgeScore x.val) (finThreeEdgeScore y.val) with h₁ | h₂ | h₃
        · exact Or.inl h₁
        · exact Or.inr (Or.inl (Subtype.ext (finThreeEdgeScore_injOn x.property y.property h₂)))
        · exact Or.inr (Or.inr h₃)
      irrefl := fun _ ↦ lt_irrefl _
      trans := fun _ _ _ ↦ lt_trans }
  refine ⟨finThreeTriangle, r, hSTO, finThreeTriangle_isDeltaCycle, ?_, ?_, ?_, ?_⟩
  · refine ⟨E(finThreeTriangle), finThreeTriangle_isDeltaCycle, {1, 2}, Or.inr (Or.inl rfl),
      ?_, ?_⟩
    · rintro f (rfl | rfl | rfl) hne
      · change finThreeEdgeScore {0, 1} < finThreeEdgeScore {1, 2}
        rw [finThreeEdgeScore_01, finThreeEdgeScore_12]; decide
      · exact (hne rfl).elim
      · change finThreeEdgeScore {0, 2} < finThreeEdgeScore {1, 2}
        rw [finThreeEdgeScore_02, finThreeEdgeScore_12]; decide
    · have heqE : E(finThreeTriangle) = {{1, 2}, {0, 1}, {0, 2}} := by
        ext e; simp [finThreeTriangle]; tauto
      rw [heqE]
      exact (triple_sdiff_singleton
        (ne_of_mem_of_not_mem' (a := (0 : Fin 3)) (by simp) (by simp)).symm
        (ne_of_mem_of_not_mem' (a := (1 : Fin 3)) (by simp) (by simp))).symm
  · rintro ⟨F, hF, e, heF, hmax, hBeq⟩
    have h3 := hF.three_le_ncard (Set.toFinite _) finThreeTriangle_two_le_ncard
    have hFeq := Set.eq_of_subset_of_ncard_le hF.subset_edgeSet
      (finThreeTriangle_ncard_le_three.trans h3) (Set.toFinite _)
    subst hFeq
    have h12_mem : ({1, 2} : Set (Fin 3)) ∈ ({{0, 1}, {1, 2}} : Set (Set (Fin 3))) := Or.inr rfl
    rw [hBeq] at h12_mem
    have hlt : finThreeEdgeScore {1, 2} < finThreeEdgeScore e :=
      hmax {1, 2} (Or.inr (Or.inl rfl)) h12_mem.2
    rcases heF with rfl | rfl | rfl
    · rw [finThreeEdgeScore_12, finThreeEdgeScore_01] at hlt; omega
    · exact h12_mem.2 rfl
    · rw [finThreeEdgeScore_12, finThreeEdgeScore_02] at hlt; omega
  · rw [chromaticCount_eq_card_isProperColoring rfl 2, Nat.card_eq_fintype_card,
      Fintype.card_eq_zero_iff]
    refine ⟨fun ⟨c, hc⟩ ↦ ?_⟩
    obtain ⟨h01, h12, h02⟩ := (finThreeTriangle_isProperColoring_iff c).mp hc
    have hc0 := (c 0).isLt; have hc1 := (c 1).isLt; have hc2 := (c 2).isLt; omega
  · rw [chromaticCount_eq_card_isProperColoring rfl 3, Nat.card_eq_fintype_card,
      Fintype.card_subtype]
    have hfilter :
        (Finset.univ.filter fun c : Fin 3 → Fin 3 ↦ finThreeTriangle.IsProperColoring c) =
          Finset.univ.filter fun c : Fin 3 → Fin 3 ↦ c 0 ≠ c 1 ∧ c 1 ≠ c 2 ∧ c 0 ≠ c 2 := by
      ext c; simp [finThreeTriangle_isProperColoring_iff]
    rw [hfilter]; decide

/-- Positive and negative `[Nontrivial]` separation witnesses on `Fin 3` for
`Hypergraph.IsComponentPreserving`: on the `2`-uniform triangle on `Fin 3`, the full edge set is
component-preserving whereas the `2`-edge spanning path `{{0, 1}, {1, 2}}` is not. -/
theorem exists_isComponentPreserving_and_not_isComponentPreserving_fin_three :
    ∃ (H : Hypergraph (Fin 3)) (F₁ F₂ : Set (Set (Fin 3))),
      F₁.Nonempty ∧ F₂.Nonempty ∧ F₂ ⊆ E(H) ∧
      H.IsComponentPreserving F₁ ∧ ¬ H.IsComponentPreserving F₂ := by
  refine ⟨finThreeTriangle, E(finThreeTriangle), {{0, 1}, {1, 2}},
    ⟨{0, 1}, Or.inl rfl⟩, ⟨{0, 1}, Or.inl rfl⟩,
    fun _ h ↦ h.elim (fun he ↦ he ▸ Or.inl rfl) (fun he ↦ he ▸ Or.inr (Or.inl rfl)),
    finThreeTriangle_isDeltaCycle.isComponentPreserving, ?_⟩
  intro hpres
  obtain ⟨F₀, hF₀sub, hF₀⟩ := hpres.exists_isDeltaCycle_subset (Set.toFinite _)
  have h3 := hF₀.three_le_ncard (Set.toFinite _) finThreeTriangle_two_le_ncard
  have hle := Set.ncard_le_ncard hF₀sub (Set.toFinite _)
  have h2 : ({{0, 1}, {1, 2}} : Set (Set (Fin 3))).ncard ≤ 2 :=
    (Set.ncard_insert_le _ _).trans (by simp)
  omega

end NonVacuityWitnesses

end Hypergraph
