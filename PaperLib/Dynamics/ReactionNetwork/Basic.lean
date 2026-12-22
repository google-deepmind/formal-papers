module

public import PaperLib.Combinatorics.Digraph.Components
public import Mathlib.Data.Finset.Card
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.StdBasis

/-!
# Chemical Reaction Networks, Linkage Structure, and Deficiency

Reusable mathematical foundations for chemical reaction network theory (CRNT) over an arbitrary
finite species type `S`:

1. **Reaction networks and complex-space linear algebra**:
   `Dynamics.ReactionNetwork` (nonempty complexes and loopless, non-isolated reaction graphs),
   `ReactionNetwork.reactionVector`, `ReactionNetwork.stoichSubspace`, `ReactionNetwork.rank`,
   `ReactionNetwork.mapOfComplexes` ($Y$), `ReactionNetwork.incidenceMap` ($I_a$), and
   `ReactionNetwork.stoichMap` ($N = Y \circ I_a$), with `ReactionNetwork.range_stoichMap_eq`.
2. **Linkage classes and structural classes**:
   `ReactionNetwork.reactionDigraph`, `ReactionNetwork.LinkageClass` (weakly connected
   components), `ReactionNetwork.StrongLinkageClass` (strongly connected components),
   `ReactionNetwork.IsWeaklyReversible`, `ReactionNetwork.IsTMinimal`, and
   `ReactionNetwork.IsCycleTerminal`.
3. **Incidence rank, deficiency identity, and Feinberg's deficiency-zero lemma**:
   `ReactionNetwork.finrank_range_incidenceMap` ($\dim \mathrm{Im}(I_a) = n - l$),
   `ReactionNetwork.deficiency` ($\delta = n - l - s$),
   `ReactionNetwork.deficiency_eq_finrank_ker_inf_range`
   ($\delta = \dim(\ker Y \cap \mathrm{Im}(I_a))$), and
   `ReactionNetwork.stoichMap_eq_zero_iff_incidenceMap_eq_zero_of_deficiency_zero`.
4. **Embedded and non-embedded subnetworks**:
   `ReactionNetwork.embeddedSubnetwork`, `ReactionNetwork.activeSpecies`, and
   `ReactionNetwork.nonEmbeddedSubnetwork`.

## Main declarations

- `Dynamics.ReactionNetwork`, `Dynamics.ReactionNetwork.nonempty_species`,
  `Dynamics.ReactionNetwork.reactions_nonempty`
- `Dynamics.ReactionNetwork.reactantComplexes`, `Dynamics.ReactionNetwork.reactionVector`,
  `Dynamics.ReactionNetwork.stoichSubspace`, `Dynamics.ReactionNetwork.rank`
- `Dynamics.ReactionNetwork.mapOfComplexes`, `Dynamics.ReactionNetwork.incidenceMap`,
  `Dynamics.ReactionNetwork.stoichMap`, `Dynamics.ReactionNetwork.range_stoichMap_eq`
- `Dynamics.ReactionNetwork.reactionDigraph`, `Dynamics.ReactionNetwork.LinkageClass`,
  `Dynamics.ReactionNetwork.StrongLinkageClass`, `Dynamics.ReactionNetwork.IsWeaklyReversible`,
  `Dynamics.ReactionNetwork.IsTMinimal`, `Dynamics.ReactionNetwork.IsCycleTerminal`
- `Dynamics.ReactionNetwork.finrank_range_incidenceMap`, `Dynamics.ReactionNetwork.deficiency`,
  `Dynamics.ReactionNetwork.deficiency_eq_finrank_ker_inf_range`,
  `Dynamics.ReactionNetwork.stoichMap_eq_zero_iff_incidenceMap_eq_zero_of_deficiency_zero`
- `Dynamics.ReactionNetwork.embeddedSubnetwork`, `Dynamics.ReactionNetwork.activeSpecies`,
  `Dynamics.ReactionNetwork.nonEmbeddedSubnetwork`

## References

* Eduardo R. Mendoza, Dylan Antonio SJ. Talabis, Editha C. Jose, Lauro L. Fontanil, *Absolute
  Concentration Robustness in Rank-One Kinetic Systems*, arXiv:2304.03611 (2023) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Finset Function Relation
open scoped Matrix

namespace Dynamics

/-! ### 1. Chemical Reaction Networks and Complex/Reaction Cardinals -/

/-- A chemical reaction network over a species type `S`: a nonempty finite set of complexes
`y : S → ℕ` and a loopless finite set of reactions with no isolated complexes. -/
@[ext]
structure ReactionNetwork (S : Type*) where
  /-- Finite set of complexes, each a nonnegative integer vector of species multiplicities. -/
  complexes : Finset (S → ℕ)
  /-- Finite set of directed reactions `(y, y')` between complexes. -/
  reactions : Finset ((S → ℕ) × (S → ℕ))
  /-- The complex set is nonempty. -/
  complexes_nonempty : complexes.Nonempty
  /-- Every reaction connects two complexes in `complexes`. -/
  reactions_subset : ∀ r ∈ reactions, r.1 ∈ complexes ∧ r.2 ∈ complexes
  /-- No reaction is a self-loop `(y, y)`. -/
  loopless : ∀ y ∈ complexes, (y, y) ∉ reactions
  /-- Every complex occurs as reactant or product in at least one reaction. -/
  no_isolated : ∀ y ∈ complexes, ∃ y' ∈ complexes, (y, y') ∈ reactions ∨ (y', y) ∈ reactions

namespace ReactionNetwork

section Core
variable {S : Type*}

/-- Every reaction in `N` has distinct reactant and product complexes. -/
theorem ne_of_mem_reactions (N : ReactionNetwork S) {r : (S → ℕ) × (S → ℕ)}
    (hr : r ∈ N.reactions) : r.1 ≠ r.2 := by
  intro heq
  have h1 : r.1 ∈ N.complexes := (N.reactions_subset r hr).1
  have hloop : (r.1, r.1) ∈ N.reactions := by
    have : r = (r.1, r.1) := Prod.ext rfl heq.symm
    exact this ▸ hr
  exact N.loopless r.1 h1 hloop

/-- Every chemical reaction network has at least one reaction. -/
theorem reactions_nonempty (N : ReactionNetwork S) : N.reactions.Nonempty := by
  obtain ⟨y, hy⟩ := N.complexes_nonempty
  obtain ⟨y', _, hmem | hmem⟩ := N.no_isolated y hy
  · exact ⟨(y, y'), hmem⟩
  · exact ⟨(y', y), hmem⟩

/-- Every chemical reaction network over `S` forces `S` to be nonempty. -/
theorem nonempty_species (N : ReactionNetwork S) : Nonempty S := by
  obtain ⟨r, hr⟩ := N.reactions_nonempty
  have hne := N.ne_of_mem_reactions hr
  by_contra hEmpty
  have : IsEmpty S := not_nonempty_iff.mp hEmpty
  exact hne (Subsingleton.elim r.1 r.2)

/-- Number of species `m = |S|`. -/
def numSpecies [Fintype S] (_N : ReactionNetwork S) : ℕ := Fintype.card S

theorem numSpecies_def [Fintype S] (N : ReactionNetwork S) :
    N.numSpecies = Fintype.card S := rfl

@[simp, grind =]
theorem numSpecies_eq [Fintype S] (N : ReactionNetwork S) :
    N.numSpecies = Fintype.card S := rfl

theorem numSpecies_pos [Fintype S] (N : ReactionNetwork S) : 0 < N.numSpecies := by
  have : Nonempty S := N.nonempty_species
  exact Fintype.card_pos

/-- Number of complexes `n = |𝒞|`. -/
def numComplexes (N : ReactionNetwork S) : ℕ := N.complexes.card

theorem numComplexes_def (N : ReactionNetwork S) : N.numComplexes = N.complexes.card := rfl

@[simp, grind =]
theorem numComplexes_eq (N : ReactionNetwork S) : N.numComplexes = N.complexes.card := rfl

theorem numComplexes_pos (N : ReactionNetwork S) : 0 < N.numComplexes :=
  N.complexes_nonempty.card_pos

theorem two_le_numComplexes (N : ReactionNetwork S) : 2 ≤ N.numComplexes := by
  obtain ⟨r, hr⟩ := N.reactions_nonempty
  have hsub := N.reactions_subset r hr
  have hne := N.ne_of_mem_reactions hr
  exact Finset.one_lt_card.mpr ⟨r.1, hsub.1, r.2, hsub.2, hne⟩

/-- Number of reactions `ρ = |ℛ|`. -/
def numReactions (N : ReactionNetwork S) : ℕ := N.reactions.card

theorem numReactions_def (N : ReactionNetwork S) : N.numReactions = N.reactions.card := rfl

@[simp, grind =]
theorem numReactions_eq (N : ReactionNetwork S) : N.numReactions = N.reactions.card := rfl

theorem numReactions_pos (N : ReactionNetwork S) : 0 < N.numReactions :=
  N.reactions_nonempty.card_pos

/-- The finite set of reactant complexes `{y ∈ 𝒞 | ∃ y', (y, y') ∈ ℛ}`. -/
noncomputable def reactantComplexes (N : ReactionNetwork S) : Finset (S → ℕ) := by
  classical exact N.reactions.image Prod.fst

theorem reactantComplexes_def (N : ReactionNetwork S) :
    N.reactantComplexes = @Finset.image ((S → ℕ) × (S → ℕ)) (S → ℕ)
      (Classical.decEq _) Prod.fst N.reactions := rfl

@[simp, grind =]
theorem mem_reactantComplexes_iff (N : ReactionNetwork S) {y : S → ℕ} :
    y ∈ N.reactantComplexes ↔ ∃ y' : S → ℕ, (y, y') ∈ N.reactions := by
  classical
  simp only [reactantComplexes, Finset.mem_image, Prod.exists]
  constructor
  · rintro ⟨a, b, hab, rfl⟩; exact ⟨b, hab⟩
  · rintro ⟨b, hab⟩; exact ⟨y, b, hab, rfl⟩

theorem reactantComplexes_nonempty (N : ReactionNetwork S) : N.reactantComplexes.Nonempty := by
  obtain ⟨r, hr⟩ := N.reactions_nonempty
  exact ⟨r.1, (N.mem_reactantComplexes_iff).mpr ⟨r.2, hr⟩⟩

theorem reactantComplexes_subset_complexes (N : ReactionNetwork S) :
    N.reactantComplexes ⊆ N.complexes := by
  intro y hy
  obtain ⟨y', hy'⟩ := N.mem_reactantComplexes_iff.mp hy
  exact (N.reactions_subset (y, y') hy').1

/-- Number of reactant complexes `n_r = |𝒞_r|`. -/
noncomputable def numReactantComplexes (N : ReactionNetwork S) : ℕ := N.reactantComplexes.card

theorem numReactantComplexes_def (N : ReactionNetwork S) :
    N.numReactantComplexes = N.reactantComplexes.card := rfl

theorem numReactantComplexes_le_numComplexes (N : ReactionNetwork S) :
    N.numReactantComplexes ≤ N.numComplexes :=
  Finset.card_le_card N.reactantComplexes_subset_complexes

theorem numReactantComplexes_pos (N : ReactionNetwork S) : 0 < N.numReactantComplexes :=
  N.reactantComplexes_nonempty.card_pos

/-- Reaction vector `y' - y ∈ ℝ^S` associated to a reaction pair `(y, y')`. -/
def reactionVector (r : (S → ℕ) × (S → ℕ)) (s : S) : ℝ :=
  (r.2 s : ℝ) - (r.1 s : ℝ)

theorem reactionVector_def (r : (S → ℕ) × (S → ℕ)) (s : S) :
    reactionVector r s = (r.2 s : ℝ) - (r.1 s : ℝ) := rfl

@[simp, grind =]
theorem reactionVector_apply (r : (S → ℕ) × (S → ℕ)) (s : S) :
    reactionVector r s = (r.2 s : ℝ) - (r.1 s : ℝ) := rfl

/-- The stoichiometric subspace `S_N ⊆ ℝ^S` spanned by all reaction vectors. -/
def stoichSubspace (N : ReactionNetwork S) : Submodule ℝ (S → ℝ) :=
  Submodule.span ℝ (reactionVector '' (N.reactions : Set ((S → ℕ) × (S → ℕ))))

theorem stoichSubspace_def (N : ReactionNetwork S) :
    N.stoichSubspace =
      Submodule.span ℝ (reactionVector '' (N.reactions : Set ((S → ℕ) × (S → ℕ)))) := rfl

theorem reactionVector_mem_stoichSubspace (N : ReactionNetwork S) {r : (S → ℕ) × (S → ℕ)}
    (hr : r ∈ N.reactions) : reactionVector r ∈ N.stoichSubspace :=
  Submodule.subset_span ⟨r, hr, rfl⟩

/-- Stoichiometric rank `s = dim_ℝ S_N`. -/
noncomputable def rank (N : ReactionNetwork S) : ℕ := Module.finrank ℝ N.stoichSubspace

theorem rank_def (N : ReactionNetwork S) : N.rank = Module.finrank ℝ N.stoichSubspace := rfl

theorem rank_le_numSpecies [Fintype S] (N : ReactionNetwork S) : N.rank ≤ N.numSpecies := by
  simpa [rank_def, numSpecies_def, Module.finrank_pi] using
    Submodule.finrank_le (N.stoichSubspace : Submodule ℝ (S → ℝ))

end Core

/-! ### 2. Complex Map `Y`, Incidence Map `I_a`, and Stoichiometric Map `N` -/

section LinearMaps
variable {S : Type*} (N : ReactionNetwork S)

/-- Complex map `Y : ℝ^𝒞 →ₗ[ℝ] ℝ^S` sending the basis vector `e_y` to `(y s : ℝ)_s`. -/
def mapOfComplexes : (↥N.complexes → ℝ) →ₗ[ℝ] (S → ℝ) where
  toFun w s := ∑ y : ↥N.complexes, w y * (y.val s : ℝ)
  map_add' u v := by ext s; simp [add_mul, Finset.sum_add_distrib]
  map_smul' c u := by ext s; simp [mul_assoc, Finset.mul_sum]

theorem mapOfComplexes_def (w : ↥N.complexes → ℝ) (s : S) :
    N.mapOfComplexes w s = ∑ y : ↥N.complexes, w y * (y.val s : ℝ) := rfl

@[simp, grind =]
theorem mapOfComplexes_apply (w : ↥N.complexes → ℝ) (s : S) :
    N.mapOfComplexes w s = ∑ y : ↥N.complexes, w y * (y.val s : ℝ) := rfl

/-- Evaluating `mapOfComplexes` on a single complex basis vector recovers that complex. -/
theorem mapOfComplexes_single [DecidableEq ↥N.complexes] (y : ↥N.complexes) (s : S) :
    N.mapOfComplexes (Pi.single y 1) s = (y.val s : ℝ) := by
  rw [mapOfComplexes_apply, Finset.sum_eq_single y
    (fun y₁ _ hy₁ ↦ by simp [Pi.single_eq_of_ne hy₁])
    (fun hy ↦ absurd (Finset.mem_univ y) hy)]
  simp

/-- Incidence map `I_a : ℝ^ℛ →ₗ[ℝ] ℝ^𝒞` sending `e_{(y, y')}` to `e_{y'} - e_y`. -/
noncomputable def incidenceMap : (↥N.reactions → ℝ) →ₗ[ℝ] (↥N.complexes → ℝ) where
  toFun v y := by
    classical
    exact (∑ r : ↥N.reactions with r.val.2 = y.val, v r) -
      (∑ r : ↥N.reactions with r.val.1 = y.val, v r)
  map_add' u v := by
    classical
    ext y
    simp only [Pi.add_apply, Finset.sum_add_distrib]
    ring
  map_smul' c u := by
    classical
    ext y
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, RingHom.id_apply]
    ring

theorem incidenceMap_apply (v : ↥N.reactions → ℝ) (y : ↥N.complexes) :
    N.incidenceMap v y =
      (∑ r : ↥N.reactions, @ite _ (r.val.2 = y.val) (Classical.propDecidable _) (v r) 0) -
        (∑ r : ↥N.reactions, @ite _ (r.val.1 = y.val) (Classical.propDecidable _) (v r) 0) := by
  classical
  change (∑ r : ↥N.reactions with r.val.2 = y.val, v r) -
    (∑ r : ↥N.reactions with r.val.1 = y.val, v r) = _
  simp only [Finset.sum_filter]

@[simp]
theorem incidenceMap_single [DecidableEq ↥N.reactions] [DecidableEq ↥N.complexes]
    (r : ↥N.reactions) (y : ↥N.complexes) :
    N.incidenceMap (Pi.single r 1) y =
      (if (⟨r.val.2, (N.reactions_subset r.val r.property).2⟩ : ↥N.complexes) =
          y then (1 : ℝ) else 0) -
        (if (⟨r.val.1, (N.reactions_subset r.val r.property).1⟩ : ↥N.complexes) =
            y then 1 else 0) := by
  rw [incidenceMap_apply]
  congr 1
  · rw [Finset.sum_eq_single r (fun r' _ hr' ↦ by simp [Pi.single_eq_of_ne hr'])
      (fun hr ↦ absurd (Finset.mem_univ r) hr), Pi.single_eq_same]
    split_ifs with h1 h2 h2 <;> simp_all [Subtype.ext_iff]
  · rw [Finset.sum_eq_single r (fun r' _ hr' ↦ by simp [Pi.single_eq_of_ne hr'])
      (fun hr ↦ absurd (Finset.mem_univ r) hr), Pi.single_eq_same]
    split_ifs with h1 h2 h2 <;> simp_all [Subtype.ext_iff]

/-- Stoichiometric map `N = Y ∘ I_a : ℝ^ℛ →ₗ[ℝ] ℝ^S`. -/
noncomputable def stoichMap : (↥N.reactions → ℝ) →ₗ[ℝ] (S → ℝ) :=
  N.mapOfComplexes.comp N.incidenceMap

theorem stoichMap_def : N.stoichMap = N.mapOfComplexes.comp N.incidenceMap := rfl

@[simp, grind =]
theorem stoichMap_apply (v : ↥N.reactions → ℝ) (s : S) :
    N.stoichMap v s = ∑ r : ↥N.reactions, v r * reactionVector r.val s := by
  classical
  change N.mapOfComplexes (N.incidenceMap v) s = _
  rw [mapOfComplexes_apply]
  have hsum : ∀ p : ↥N.reactions → S → ℕ,
      ∑ y : ↥N.complexes, (∑ r : ↥N.reactions, if p r = y.val then v r else 0) * (y.val s : ℝ) =
        ∑ r : ↥N.reactions,
          ∑ y : ↥N.complexes, (if p r = y.val then v r * (y.val s : ℝ) else 0) := by
    intro p
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    split_ifs <;> simp
  have h1 : ∀ y : ↥N.complexes,
      N.incidenceMap v y * (y.val s : ℝ) =
        (∑ r : ↥N.reactions,
            @ite _ (r.val.2 = y.val) (Classical.propDecidable _) (v r) 0) * (y.val s : ℝ) -
          (∑ r : ↥N.reactions,
            @ite _ (r.val.1 = y.val) (Classical.propDecidable _) (v r) 0) * (y.val s : ℝ) := by
    intro y
    rw [incidenceMap_apply]
    ring
  simp_rw [h1, Finset.sum_sub_distrib, hsum]
  have hcollapse : ∀ (p : ↥N.reactions → S → ℕ)
      (hp : ∀ r : ↥N.reactions, p r ∈ N.complexes),
      ∑ r : ↥N.reactions, ∑ y : ↥N.complexes, (if p r = y.val then v r * (y.val s : ℝ) else 0) =
        ∑ r : ↥N.reactions, v r * (p r s : ℝ) := by
    intro p hp
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.sum_eq_single ⟨p r, hp r⟩
      (fun y _ hy ↦ by simp [show p r ≠ y.val from fun heq ↦ hy (Subtype.ext heq.symm)])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp
  rw [hcollapse (fun r ↦ r.val.2) (fun r ↦ (N.reactions_subset r.val r.property).2),
    hcollapse (fun r ↦ r.val.1) (fun r ↦ (N.reactions_subset r.val r.property).1),
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp only [reactionVector_apply]
  ring

@[simp]
theorem stoichMap_single [DecidableEq ↥N.reactions] (r : ↥N.reactions) :
    N.stoichMap (Pi.single r 1) = reactionVector r.val := by
  ext s
  rw [stoichMap_apply, Finset.sum_eq_single r
    (fun r₁ _ hr₁ ↦ by simp [Pi.single_eq_of_ne hr₁])
    (fun hr ↦ absurd (Finset.mem_univ r) hr)]
  simp

/-- The image of the stoichiometric map `N = Y ∘ I_a` equals the stoichiometric subspace. -/
theorem range_stoichMap_eq : LinearMap.range N.stoichMap = N.stoichSubspace := by
  classical
  apply le_antisymm
  · rintro _ ⟨v, rfl⟩
    have hv : N.stoichMap v = ∑ r : ↥N.reactions, v r • reactionVector r.val := by
      ext s; simp [stoichMap_apply, Finset.sum_apply, smul_eq_mul]
    rw [hv]
    exact Submodule.sum_mem _ fun r _ ↦
      Submodule.smul_mem _ _ (N.reactionVector_mem_stoichSubspace r.property)
  · rw [stoichSubspace_def, Submodule.span_le]
    rintro _ ⟨r, hr, rfl⟩
    exact ⟨Pi.single ⟨r, hr⟩ 1, N.stoichMap_single ⟨r, hr⟩⟩

theorem finrank_range_stoichMap : Module.finrank ℝ (LinearMap.range N.stoichMap) = N.rank := by
  rw [N.range_stoichMap_eq, rank_def]

end LinearMaps

/-! ### 3. Linkage Classes, Strong Linkage Classes, and Network Classes -/

section LinkageStructure
variable {S : Type*} (N : ReactionNetwork S)

/-- Directed graph on complexes whose edges are the reactions of `N`. -/
def reactionDigraph : Digraph ↥N.complexes where
  Adj u v := (u.val, v.val) ∈ N.reactions

theorem reactionDigraph_def :
    N.reactionDigraph = ⟨fun u v : ↥N.complexes ↦ (u.val, v.val) ∈ N.reactions⟩ := rfl

@[simp, grind =]
theorem reactionDigraph_adj (u v : ↥N.complexes) :
    N.reactionDigraph.Adj u v ↔ (u.val, v.val) ∈ N.reactions := Iff.rfl

/-- Linkage classes of `N`, realized as weakly connected components of `N.reactionDigraph`. -/
abbrev LinkageClass : Type _ := N.reactionDigraph.WCC

/-- Strongly connected components (strong linkage classes) of `N.reactionDigraph`. -/
abbrev StrongLinkageClass : Type _ := N.reactionDigraph.SCC

/-- Number of linkage classes `l`. -/
noncomputable def numLinkageClasses : ℕ := Nat.card N.LinkageClass

theorem numLinkageClasses_def : N.numLinkageClasses = Nat.card N.LinkageClass := rfl

theorem numLinkageClasses_pos : 0 < N.numLinkageClasses := by
  let _ : Finite N.LinkageClass :=
    Finite.of_surjective N.reactionDigraph.toWCC N.reactionDigraph.toWCC_surjective
  obtain ⟨y, hy⟩ := N.complexes_nonempty
  let _ : Nonempty N.LinkageClass := ⟨N.reactionDigraph.toWCC ⟨y, hy⟩⟩
  exact Nat.card_pos

/-- Number of terminal strong linkage classes `t`. -/
noncomputable def numTerminalStrongLinkageClasses : ℕ :=
  Nat.card {C : N.StrongLinkageClass // C.IsSink}

theorem numTerminalStrongLinkageClasses_def :
    N.numTerminalStrongLinkageClasses = Nat.card {C : N.StrongLinkageClass // C.IsSink} := rfl

/-- A CRN is weakly reversible if every linkage class is a strong linkage class. -/
def IsWeaklyReversible : Prop :=
  ∀ u v : ↥N.complexes, N.reactionDigraph.toWCC u = N.reactionDigraph.toWCC v →
    N.reactionDigraph.toSCC u = N.reactionDigraph.toSCC v

theorem isWeaklyReversible_def :
    N.IsWeaklyReversible =
      (∀ u v : ↥N.complexes, N.reactionDigraph.toWCC u = N.reactionDigraph.toWCC v →
        N.reactionDigraph.toSCC u = N.reactionDigraph.toSCC v) := rfl

@[simp, grind =]
theorem isWeaklyReversible_iff :
    N.IsWeaklyReversible ↔
      ∀ u v : ↥N.complexes, N.reactionDigraph.toWCC u = N.reactionDigraph.toWCC v →
        N.reactionDigraph.toSCC u = N.reactionDigraph.toSCC v := Iff.rfl

/-- Weak reversibility in terms of component carriers: every SCC equals its enclosing WCC. -/
theorem isWeaklyReversible_iff_carrier_eq :
    N.IsWeaklyReversible ↔ ∀ C : N.StrongLinkageClass, C.carrier = C.toWCC.carrier := by
  constructor
  · intro h C
    obtain ⟨u, rfl⟩ := N.reactionDigraph.toSCC_surjective C
    ext v
    simp only [Digraph.SCC.mem_carrier, Digraph.WCC.mem_carrier, Digraph.SCC.toWCC_toSCC]
    exact ⟨fun hv ↦ Digraph.toWCC_eq_of_toSCC_eq hv, fun hv ↦ h v u hv⟩
  · intro h u v huv
    have hu : u ∈ (N.reactionDigraph.toSCC v).toWCC.carrier := by
      simpa [Digraph.WCC.mem_carrier, Digraph.SCC.toWCC_toSCC] using huv
    rw [← h (N.reactionDigraph.toSCC v)] at hu
    exact hu

/-- Weak reversibility is equivalent to every reaction belonging to a directed walk back. -/
theorem isWeaklyReversible_iff_forall_adj_reachable :
    N.IsWeaklyReversible ↔
      ∀ u v : ↥N.complexes, N.reactionDigraph.Adj u v →
        ReflTransGen N.reactionDigraph.Adj v u := by
  constructor
  · intro h u v huv
    have hwcc := Digraph.toWCC_eq_of_adj huv
    exact (Digraph.toSCC_eq_iff.mp (h u v hwcc)).2
  · intro h u v huv
    have hreach : N.reactionDigraph.toSimpleGraphInclusive.Reachable u v :=
      Digraph.toWCC_eq_iff_reachable.mp huv
    have hrt : ∀ a b : ↥N.complexes,
        N.reactionDigraph.toSimpleGraphInclusive.Adj a b →
          ReflTransGen N.reactionDigraph.Adj a b ∧ ReflTransGen N.reactionDigraph.Adj b a := by
      rintro a b ⟨_, hadj | hadj⟩
      · exact ⟨.single hadj, h a b hadj⟩
      · exact ⟨h b a hadj, .single hadj⟩
    obtain ⟨w⟩ := hreach
    have hboth : ∀ {a b : ↥N.complexes} (p : N.reactionDigraph.toSimpleGraphInclusive.Walk a b),
        ReflTransGen N.reactionDigraph.Adj a b ∧ ReflTransGen N.reactionDigraph.Adj b a := by
      intro a b p
      induction p with
      | nil => exact ⟨.refl, .refl⟩
      | @cons x y z hxy _ ih =>
        obtain ⟨h1, h2⟩ := hrt x y hxy
        exact ⟨h1.trans ih.1, ih.2.trans h2⟩
    exact Digraph.toSCC_eq_iff.mpr (hboth w)

/-- A CRN is `t`-minimal if the number of terminal strong linkage classes equals the number of
linkage classes. -/
def IsTMinimal : Prop := N.numTerminalStrongLinkageClasses = N.numLinkageClasses

theorem isTMinimal_def :
    N.IsTMinimal = (N.numTerminalStrongLinkageClasses = N.numLinkageClasses) := rfl

@[simp, grind =]
theorem isTMinimal_iff :
    N.IsTMinimal ↔ N.numTerminalStrongLinkageClasses = N.numLinkageClasses := Iff.rfl

/-- A CRN is cycle-terminal if every complex is a reactant complex (`n_r = n`). -/
def IsCycleTerminal : Prop := N.numReactantComplexes = N.numComplexes

theorem isCycleTerminal_def :
    N.IsCycleTerminal = (N.numReactantComplexes = N.numComplexes) := rfl

@[simp, grind =]
theorem isCycleTerminal_iff :
    N.IsCycleTerminal ↔ N.numReactantComplexes = N.numComplexes := Iff.rfl

theorem isCycleTerminal_iff_reactantComplexes_eq :
    N.IsCycleTerminal ↔ N.reactantComplexes = N.complexes := by
  rw [isCycleTerminal_iff, numReactantComplexes, numComplexes]
  exact ⟨Finset.eq_of_subset_of_card_le N.reactantComplexes_subset_complexes ∘ le_of_eq ∘ Eq.symm,
    congrArg Finset.card⟩

/-- Every weakly reversible CRN is cycle-terminal. -/
theorem IsWeaklyReversible.isCycleTerminal {N : ReactionNetwork S} (hwr : N.IsWeaklyReversible) :
    N.IsCycleTerminal := by
  rw [isCycleTerminal_iff_reactantComplexes_eq]
  apply Finset.eq_of_subset_of_card_le N.reactantComplexes_subset_complexes
  refine Finset.card_le_card fun y hy ↦ ?_
  obtain ⟨y', hy', hadj | hadj⟩ := N.no_isolated y hy
  · exact N.mem_reactantComplexes_iff.mpr ⟨y', hadj⟩
  · have hback : ReflTransGen N.reactionDigraph.Adj ⟨y, hy⟩ ⟨y', hy'⟩ :=
      N.isWeaklyReversible_iff_forall_adj_reachable.mp hwr ⟨y', hy'⟩ ⟨y, hy⟩ hadj
    cases hback using Relation.ReflTransGen.head_induction_on with
    | refl => exact absurd rfl (N.ne_of_mem_reactions hadj)
    | head hstep _ => exact N.mem_reactantComplexes_iff.mpr ⟨_, hstep⟩

/-- Every weakly reversible CRN is `t`-minimal. -/
theorem IsWeaklyReversible.isTMinimal {N : ReactionNetwork S} (hwr : N.IsWeaklyReversible) :
    N.IsTMinimal := by
  rw [isTMinimal_iff, numTerminalStrongLinkageClasses_def, numLinkageClasses_def]
  have hsink : ∀ C : N.StrongLinkageClass, C.IsSink := by
    intro C
    rw [Digraph.SCC.isSink_iff_forall_adj]
    intro u hu v huv
    have hcar := (N.isWeaklyReversible_iff_carrier_eq.mp hwr) C
    rw [hcar] at hu ⊢
    exact Digraph.WCC.mem_carrier_of_adj_left hu huv
  let e : {C : N.StrongLinkageClass // C.IsSink} ≃ N.LinkageClass :=
    { toFun := fun C ↦ C.val.toWCC
      invFun := fun W ↦ by
        let u := Classical.choose (N.reactionDigraph.toWCC_surjective W)
        exact ⟨N.reactionDigraph.toSCC u, hsink _⟩
      left_inv := by
        rintro ⟨C, hC⟩
        apply Subtype.ext
        let u := Classical.choose (N.reactionDigraph.toWCC_surjective C.toWCC)
        have hu : N.reactionDigraph.toWCC u = C.toWCC :=
          Classical.choose_spec (N.reactionDigraph.toWCC_surjective C.toWCC)
        obtain ⟨v, rfl⟩ := N.reactionDigraph.toSCC_surjective C
        rw [Digraph.SCC.toWCC_toSCC] at hu
        exact hwr u v hu
      right_inv := by
        intro W
        simp only [Digraph.SCC.toWCC_toSCC]
        exact Classical.choose_spec (N.reactionDigraph.toWCC_surjective W) }
  exact Nat.card_congr e

end LinkageStructure

/-! ### 4. Incidence Matrix Rank, Deficiency Formula, and Deficiency Zero Lemma -/

section Deficiency
variable {S : Type*} (N : ReactionNetwork S)

private noncomputable def incidenceMatrix : Matrix ↥N.complexes ↥N.reactions ℝ :=
  Matrix.of fun y r ↦
    @ite _ (r.val.2 = y.val) (Classical.propDecidable _) (1 : ℝ) 0 -
      @ite _ (r.val.1 = y.val) (Classical.propDecidable _) 1 0

private lemma incidenceMatrix_mulVecLin_eq :
    N.incidenceMatrix.mulVecLin = N.incidenceMap := by
  classical
  apply LinearMap.ext
  intro v
  ext y
  rw [Matrix.mulVecLin_apply, Matrix.mulVec, incidenceMap_apply]
  simp only [dotProduct, incidenceMatrix, Matrix.of_apply, sub_mul, Finset.sum_sub_distrib]
  congr 1 <;> refine Finset.sum_congr rfl fun r _ ↦ by split_ifs <;> simp

private lemma incidenceMatrix_transpose_mulVecLin_apply (φ : ↥N.complexes → ℝ)
    (r : ↥N.reactions) :
    N.incidenceMatrixᵀ.mulVecLin φ r =
      φ ⟨r.val.2, (N.reactions_subset r.val r.property).2⟩ -
        φ ⟨r.val.1, (N.reactions_subset r.val r.property).1⟩ := by
  classical
  rw [Matrix.mulVecLin_apply, Matrix.mulVec]
  simp only [dotProduct, Matrix.transpose_apply, incidenceMatrix, Matrix.of_apply, sub_mul,
    Finset.sum_sub_distrib]
  have hpick : ∀ (p : S → ℕ) (hp : p ∈ N.complexes),
      ∑ y : ↥N.complexes, (if p = y.val then (1 : ℝ) else 0) * φ y = φ ⟨p, hp⟩ := by
    intro p hp
    rw [Finset.sum_eq_single ⟨p, hp⟩
      (fun y _ hy ↦ by simp [show p ≠ y.val from fun h ↦ hy (Subtype.ext h.symm)])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp
  rw [hpick r.val.2 (N.reactions_subset r.val r.property).2,
    hpick r.val.1 (N.reactions_subset r.val r.property).1]

/-- Rank-nullity identity for the complex-reaction incidence map:
`dim(Im I_a) + l = n`. -/
theorem finrank_range_incidenceMap :
    Module.finrank ℝ (LinearMap.range N.incidenceMap) + N.numLinkageClasses = N.numComplexes := by
  classical
  let M := N.incidenceMatrix
  have hM : M.mulVecLin = N.incidenceMap := N.incidenceMatrix_mulVecLin_eq
  have hrank : M.rank = Module.finrank ℝ (LinearMap.range N.incidenceMap) := by
    rw [← Matrix.finrank_range_mulVecLin, hM]
  have hker : Mᵀ.rank + Module.finrank ℝ (LinearMap.ker Mᵀ.mulVecLin) = N.numComplexes := by
    rw [← Matrix.finrank_range_mulVecLin]
    simpa [numComplexes_def, Module.finrank_pi, Fintype.card_coe] using
      LinearMap.finrank_range_add_finrank_ker Mᵀ.mulVecLin
  let _ : Finite N.LinkageClass :=
    Finite.of_surjective N.reactionDigraph.toWCC N.reactionDigraph.toWCC_surjective
  let _ : Fintype N.LinkageClass := Fintype.ofFinite _
  let equivKer : (N.LinkageClass → ℝ) ≃ₗ[ℝ] LinearMap.ker Mᵀ.mulVecLin :=
    { toFun := fun ψ ↦ ⟨fun y ↦ ψ (N.reactionDigraph.toWCC y), by
        rw [LinearMap.mem_ker]
        ext r
        change Mᵀ.mulVecLin _ r = 0
        rw [N.incidenceMatrix_transpose_mulVecLin_apply]
        have hadj : N.reactionDigraph.Adj
            ⟨r.val.1, (N.reactions_subset r.val r.property).1⟩
            ⟨r.val.2, (N.reactions_subset r.val r.property).2⟩ := r.property
        rw [Digraph.toWCC_eq_of_adj hadj, sub_self]⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun ⟨φ, hφ⟩ W ↦
        φ (Classical.choose (N.reactionDigraph.toWCC_surjective W))
      left_inv := fun ψ ↦ by
        ext W
        dsimp
        rw [Classical.choose_spec (N.reactionDigraph.toWCC_surjective W)]
      right_inv := fun ⟨φ, hφ⟩ ↦ by
        ext y
        dsimp
        let u := Classical.choose
          (N.reactionDigraph.toWCC_surjective (N.reactionDigraph.toWCC y))
        have hu : N.reactionDigraph.toWCC u = N.reactionDigraph.toWCC y :=
          Classical.choose_spec
            (N.reactionDigraph.toWCC_surjective (N.reactionDigraph.toWCC y))
        have hconst : ∀ {a b : ↥N.complexes},
            N.reactionDigraph.toSimpleGraphInclusive.Reachable a b → φ a = φ b := by
          intro a b hab
          obtain ⟨w⟩ := hab
          induction w with
          | nil => rfl
          | @cons x y' z hxy _ ih =>
            have hker_r : ∀ r : ↥N.reactions, Mᵀ.mulVecLin φ r = 0 := congrFun hφ
            rcases hxy with ⟨_, hadj | hadj⟩
            · have he := hker_r ⟨(x.val, y'.val), hadj⟩
              rw [N.incidenceMatrix_transpose_mulVecLin_apply] at he
              exact (sub_eq_zero.mp he).symm.trans ih
            · have he := hker_r ⟨(y'.val, x.val), hadj⟩
              rw [N.incidenceMatrix_transpose_mulVecLin_apply] at he
              exact (sub_eq_zero.mp he).trans ih
        exact hconst (Digraph.toWCC_eq_iff_reachable.mp hu) }
  have hdim : Module.finrank ℝ (LinearMap.ker Mᵀ.mulVecLin) = N.numLinkageClasses := by
    rw [← equivKer.finrank_eq, Module.finrank_pi, ← Nat.card_eq_fintype_card,
      numLinkageClasses_def]
  have htr : Mᵀ.rank = M.rank := Matrix.rank_transpose M
  omega

/-- Fundamental inequality `l + s ≤ n` for every chemical reaction network. -/
theorem numLinkageClasses_add_rank_le_numComplexes :
    N.numLinkageClasses + N.rank ≤ N.numComplexes := by
  have hinc := N.finrank_range_incidenceMap
  have hrange : LinearMap.range N.stoichMap =
      (LinearMap.range N.incidenceMap).map N.mapOfComplexes :=
    LinearMap.range_comp N.incidenceMap N.mapOfComplexes
  have hle : N.rank ≤ Module.finrank ℝ (LinearMap.range N.incidenceMap) := by
    rw [← N.finrank_range_stoichMap, hrange]
    exact Submodule.finrank_map_le N.mapOfComplexes (LinearMap.range N.incidenceMap)
  omega

/-- Deficiency of a CRN: `δ = n - l - s`. -/
noncomputable def deficiency : ℕ := N.numComplexes - N.numLinkageClasses - N.rank

theorem deficiency_def : N.deficiency = N.numComplexes - N.numLinkageClasses - N.rank := rfl

/-- Deficiency equals `dim(ker Y ∩ Im I_a)`. -/
theorem deficiency_eq_finrank_ker_inf_range :
    N.deficiency =
      Module.finrank ℝ ↥(LinearMap.ker N.mapOfComplexes ⊓ LinearMap.range N.incidenceMap) := by
  have hdom := LinearMap.finrank_range_add_finrank_ker
    (N.mapOfComplexes.domRestrict (LinearMap.range N.incidenceMap))
  have hrange : LinearMap.range (N.mapOfComplexes.domRestrict (LinearMap.range N.incidenceMap)) =
      LinearMap.range N.stoichMap := by
    ext x
    simp [stoichMap_def]
  have hker : Module.finrank ℝ
      (LinearMap.ker (N.mapOfComplexes.domRestrict (LinearMap.range N.incidenceMap))) =
      Module.finrank ℝ ↥(LinearMap.ker N.mapOfComplexes ⊓ LinearMap.range N.incidenceMap) := by
    let e : LinearMap.ker (N.mapOfComplexes.domRestrict (LinearMap.range N.incidenceMap)) ≃ₗ[ℝ]
        ↥(LinearMap.ker N.mapOfComplexes ⊓ LinearMap.range N.incidenceMap) :=
      { toFun := fun ⟨⟨x, hx⟩, hkx⟩ ↦ ⟨x, hkx, hx⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        invFun := fun ⟨x, hkx, hx⟩ ↦ ⟨⟨x, hx⟩, hkx⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨_, _, _⟩ ↦ rfl }
    exact e.finrank_eq
  rw [hrange, N.finrank_range_stoichMap, hker] at hdom
  have hinc := N.finrank_range_incidenceMap
  rw [deficiency_def]
  omega

/-- **Feinberg's deficiency-zero lemma**: if `δ = 0`, then `N v = 0 ↔ I_a v = 0` for every
reaction-rate vector `v : ↥N.reactions → ℝ`. -/
theorem stoichMap_eq_zero_iff_incidenceMap_eq_zero_of_deficiency_zero
    (hδ : N.deficiency = 0) (v : ↥N.reactions → ℝ) :
    N.stoichMap v = 0 ↔ N.incidenceMap v = 0 := by
  constructor
  · intro hv
    have hfin : Module.finrank ℝ
        ↥(LinearMap.ker N.mapOfComplexes ⊓ LinearMap.range N.incidenceMap) = 0 := by
      rw [← N.deficiency_eq_finrank_ker_inf_range, hδ]
    have hbot : LinearMap.ker N.mapOfComplexes ⊓ LinearMap.range N.incidenceMap = ⊥ :=
      Submodule.finrank_eq_zero.mp hfin
    have hmem : N.incidenceMap v ∈
        LinearMap.ker N.mapOfComplexes ⊓ LinearMap.range N.incidenceMap :=
      ⟨by simpa [stoichMap_def] using hv, ⟨v, rfl⟩⟩
    rwa [hbot, Submodule.mem_bot] at hmem
  · intro hv
    rw [stoichMap_def, LinearMap.comp_apply, hv, map_zero]

end Deficiency

/-! ### 5. Embedded and Non-Embedded Subnetworks -/

section Subnetworks
variable {S : Type*} (N : ReactionNetwork S)

/-- Complexes appearing as endpoints of a reaction subset `R' ⊆ N.reactions`. -/
noncomputable def subnetworkComplexes (R' : Finset ((S → ℕ) × (S → ℕ))) : Finset (S → ℕ) := by
  classical exact R'.image Prod.fst ∪ R'.image Prod.snd

@[simp]
theorem mem_subnetworkComplexes_iff {R' : Finset ((S → ℕ) × (S → ℕ))} {y : S → ℕ} :
    y ∈ subnetworkComplexes R' ↔ ∃ r ∈ R', r.1 = y ∨ r.2 = y := by
  classical
  simp only [subnetworkComplexes, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro (⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩)
    · exact ⟨r, hr, Or.inl rfl⟩
    · exact ⟨r, hr, Or.inr rfl⟩
  · rintro ⟨r, hr, rfl | rfl⟩
    · exact Or.inl ⟨r, hr, rfl⟩
    · exact Or.inr ⟨r, hr, rfl⟩

/-- Embedded subnetwork generated by a nonempty reaction subset `R' ⊆ N.reactions`, keeping the
full ambient species type `S`. -/
noncomputable def embeddedSubnetwork (R' : Finset ((S → ℕ) × (S → ℕ)))
    (hsub : R' ⊆ N.reactions) (hne : R'.Nonempty) : ReactionNetwork S where
  complexes := subnetworkComplexes R'
  reactions := R'
  complexes_nonempty := by
    obtain ⟨r, hr⟩ := hne
    exact ⟨r.1, mem_subnetworkComplexes_iff.mpr ⟨r, hr, Or.inl rfl⟩⟩
  reactions_subset := fun r hr ↦
    ⟨mem_subnetworkComplexes_iff.mpr ⟨r, hr, Or.inl rfl⟩,
     mem_subnetworkComplexes_iff.mpr ⟨r, hr, Or.inr rfl⟩⟩
  loopless := fun y _ hloop ↦
    N.loopless y (N.reactions_subset (y, y) (hsub hloop)).1 (hsub hloop)
  no_isolated := fun y hy ↦ by
    obtain ⟨r, hr, rfl | rfl⟩ := mem_subnetworkComplexes_iff.mp hy
    · exact ⟨r.2, mem_subnetworkComplexes_iff.mpr ⟨r, hr, Or.inr rfl⟩, Or.inl hr⟩
    · exact ⟨r.1, mem_subnetworkComplexes_iff.mpr ⟨r, hr, Or.inl rfl⟩, Or.inr hr⟩

@[simp]
theorem embeddedSubnetwork_reactions (R' : Finset ((S → ℕ) × (S → ℕ)))
    (hsub : R' ⊆ N.reactions) (hne : R'.Nonempty) :
    (N.embeddedSubnetwork R' hsub hne).reactions = R' := rfl

@[simp]
theorem embeddedSubnetwork_complexes (R' : Finset ((S → ℕ) × (S → ℕ)))
    (hsub : R' ⊆ N.reactions) (hne : R'.Nonempty) :
    (N.embeddedSubnetwork R' hsub hne).complexes = subnetworkComplexes R' := rfl

theorem embeddedSubnetwork_stoichSubspace_le (R' : Finset ((S → ℕ) × (S → ℕ)))
    (hsub : R' ⊆ N.reactions) (hne : R'.Nonempty) :
    (N.embeddedSubnetwork R' hsub hne).stoichSubspace ≤ N.stoichSubspace := by
  rw [stoichSubspace_def, Submodule.span_le]
  rintro _ ⟨r, hr, rfl⟩
  exact N.reactionVector_mem_stoichSubspace (hsub hr)

/-- Active species set `S' = S|_{𝒞'}` appearing with positive stoichiometry in some complex of
`R'`. -/
def activeSpeciesSet (R' : Finset ((S → ℕ) × (S → ℕ))) : Set S :=
  {s : S | ∃ y ∈ subnetworkComplexes R', 0 < y s}

@[simp]
theorem mem_activeSpeciesSet_iff {R' : Finset ((S → ℕ) × (S → ℕ))} {s : S} :
    s ∈ activeSpeciesSet R' ↔ ∃ y ∈ subnetworkComplexes R', 0 < y s := Iff.rfl

/-- Active species subtype `↥(activeSpeciesSet R')`. -/
abbrev ActiveSpecies (R' : Finset ((S → ℕ) × (S → ℕ))) : Type _ :=
  ↥(activeSpeciesSet R')

theorem activeSpeciesSet_nonempty (R' : Finset ((S → ℕ) × (S → ℕ)))
    (hsub : R' ⊆ N.reactions) (hne : R'.Nonempty) :
    (activeSpeciesSet R').Nonempty := by
  obtain ⟨r, hr⟩ := hne
  have hrne : r.1 ≠ r.2 := N.ne_of_mem_reactions (hsub hr)
  have hdiff : ∃ s : S, r.1 s ≠ r.2 s := by
    by_contra h
    push Not at h
    exact hrne (funext h)
  obtain ⟨s, hs⟩ := hdiff
  by_cases h1 : 0 < r.1 s
  · exact ⟨s, r.1, mem_subnetworkComplexes_iff.mpr ⟨r, hr, Or.inl rfl⟩, h1⟩
  · have h2 : 0 < r.2 s := by omega
    exact ⟨s, r.2, mem_subnetworkComplexes_iff.mpr ⟨r, hr, Or.inr rfl⟩, h2⟩

/-- Restrict a complex `y : S → ℕ` to the active species subtype `ActiveSpecies R'`. -/
def restrictComplex (R' : Finset ((S → ℕ) × (S → ℕ))) (y : S → ℕ) : ActiveSpecies R' → ℕ :=
  fun s ↦ y s.val

theorem restrictComplex_injOn (R' : Finset ((S → ℕ) × (S → ℕ))) :
    Set.InjOn (restrictComplex R') (subnetworkComplexes R' : Set (S → ℕ)) := by
  intro y₁ hy₁ y₂ hy₂ heq
  ext s
  by_cases hs : s ∈ activeSpeciesSet R'
  · exact congrFun heq ⟨s, hs⟩
  · have hz1 : y₁ s = 0 := by
      by_contra h
      exact hs ⟨y₁, hy₁, Nat.pos_of_ne_zero h⟩
    have hz2 : y₂ s = 0 := by
      by_contra h
      exact hs ⟨y₂, hy₂, Nat.pos_of_ne_zero h⟩
    exact hz1.trans hz2.symm

/-- Non-embedded subnetwork on the active species `ActiveSpecies R'`. -/
noncomputable def nonEmbeddedSubnetwork (R' : Finset ((S → ℕ) × (S → ℕ)))
    (hsub : R' ⊆ N.reactions) (hne : R'.Nonempty) :
    ReactionNetwork (ActiveSpecies R') where
  complexes := by
    classical exact (subnetworkComplexes R').image (restrictComplex R')
  reactions := by
    classical exact R'.image fun r ↦ (restrictComplex R' r.1, restrictComplex R' r.2)
  complexes_nonempty := by
    classical
    obtain ⟨r, hr⟩ := hne
    exact ⟨restrictComplex R' r.1, Finset.mem_image.mpr
      ⟨r.1, mem_subnetworkComplexes_iff.mpr ⟨r, hr, Or.inl rfl⟩, rfl⟩⟩
  reactions_subset := by
    classical
    rintro _ hr
    obtain ⟨r, hr', rfl⟩ := Finset.mem_image.mp hr
    exact ⟨Finset.mem_image.mpr ⟨r.1, mem_subnetworkComplexes_iff.mpr ⟨r, hr', Or.inl rfl⟩, rfl⟩,
      Finset.mem_image.mpr ⟨r.2, mem_subnetworkComplexes_iff.mpr ⟨r, hr', Or.inr rfl⟩, rfl⟩⟩
  loopless := by
    classical
    intro y _ hloop
    obtain ⟨r, hr', heq⟩ := Finset.mem_image.mp hloop
    have h12 : restrictComplex R' r.1 = restrictComplex R' r.2 := by
      calc restrictComplex R' r.1 = y := congrArg Prod.fst heq
        _ = restrictComplex R' r.2 := (congrArg Prod.snd heq).symm
    have heq12 : r.1 = r.2 := restrictComplex_injOn R'
      (mem_subnetworkComplexes_iff.mpr ⟨r, hr', Or.inl rfl⟩)
      (mem_subnetworkComplexes_iff.mpr ⟨r, hr', Or.inr rfl⟩) h12
    exact N.ne_of_mem_reactions (hsub hr') heq12
  no_isolated := by
    classical
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨r, hr, rfl | rfl⟩ := mem_subnetworkComplexes_iff.mp hx
    · exact ⟨restrictComplex R' r.2,
        Finset.mem_image.mpr ⟨r.2, mem_subnetworkComplexes_iff.mpr ⟨r, hr, Or.inr rfl⟩, rfl⟩,
        Or.inl (Finset.mem_image.mpr ⟨r, hr, rfl⟩)⟩
    · exact ⟨restrictComplex R' r.1,
        Finset.mem_image.mpr ⟨r.1, mem_subnetworkComplexes_iff.mpr ⟨r, hr, Or.inl rfl⟩, rfl⟩,
        Or.inr (Finset.mem_image.mpr ⟨r, hr, rfl⟩)⟩

@[simp]
theorem mem_nonEmbeddedSubnetwork_reactions {R' : Finset ((S → ℕ) × (S → ℕ))}
    (hsub : R' ⊆ N.reactions) (hne : R'.Nonempty)
    {p : (ActiveSpecies R' → ℕ) × (ActiveSpecies R' → ℕ)} :
    p ∈ (N.nonEmbeddedSubnetwork R' hsub hne).reactions ↔
      ∃ r ∈ R', (restrictComplex R' r.1, restrictComplex R' r.2) = p := by
  classical
  simp [nonEmbeddedSubnetwork]

end Subnetworks
end ReactionNetwork
end Dynamics
