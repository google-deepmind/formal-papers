module

public import PaperLib.Combinatorics.RandomBipartite.Basic
public import Mathlib.Analysis.Complex.Exponential

import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Fintype.Perm

/-!
# Structural Theory of the Bipartite 2-Core and Simple-to-Tuple Transfer
Combinatorial and probabilistic structure of the 2-core of $k$-left-regular bipartite graphs on
`Fin m ⊕ Fin n`, developed under standard Lean axioms.

Given a configuration `ω : SimpleGraph.KLeftRegularConfig m n k`, a pair `(E, V)` of left and
right vertex subsets is a *2-core pair* (`PaperLib.Combinatorics.RandomBipartite.IsTwoCorePair`)
if every `u ∈ E` has all its neighbors in `V` and every `v ∈ V` has at least two neighbors in `E`.
The union of all 2-core pairs defines the unique maximal 2-core
`(twoCoreLeft ω, twoCoreRight ω)`.

## Main declarations

- **Simple 2-core**: `IsTwoCorePair`, `isTwoCorePair_iff`, `instDecidableIsTwoCorePair`,
  `isTwoCorePair_empty`, `IsTwoCorePair.union`, `twoCoreLeft`, `twoCoreRight`, `twoCoreLeft_def`,
  `twoCoreRight_def`, `isTwoCorePair_twoCore`, `subset_twoCoreLeft`, `subset_twoCoreRight`,
  `twoCore_eq_of_maximal`, `twoCore_eq_iff`.
- **Peeling reduction and minimal Hall violators**: `hasLeftPerfectMatching_iff_twoCore`,
  `hasLeftPerfectMatching_of_twoCoreLeft_eq_empty`, `exists_minimal_hall_violator_twoCore`.
- **Relabeling, restriction, and exact conditional uniformity of the 2-core**:
  `IsFullTwoCore`, `isFullTwoCore_iff`, `instDecidableIsFullTwoCore`, `HasLargeMinHallViolator`,
  `hasLargeMinHallViolator_iff`, `instDecidableHasLargeMinHallViolator`, `twoCore_eq_of_replace`,
  `relabelConfig`, `mem_relabelConfig_val`, `relabelConfig_refl`, `relabelConfig_trans`,
  `isFullTwoCore_relabelConfig_iff`, `IsRelabelingInvariant`, `isRelabelingInvariant_iff`,
  `restrictConfig`, `mem_restrictConfig_val`, `restrictConfig_change_equiv`,
  `restrictConfig_iff_exists_of_relabelingInvariant`, `SatisfiesOnTwoCore`,
  `satisfiesOnTwoCore_iff`, `kLeftRegularMeasure_twoCore_eq_and_event`,
  `kLeftRegularMeasure_twoCore_eq_and_event_le`, `kLeftRegularMeasure_twoCore_event_sum_le`,
  `isRelabelingInvariant_hasLargeMinHallViolator`, `kLeftRegularMeasure_twoCore_eq_and_violator`,
  `kLeftRegularMeasure_twoCore_eq_and_violator_le`, `kLeftRegularMeasure_twoCore_violator_sum_le`.
- **Multigraph 2-core and simple-to-tuple transfer**: `tupleDeg`, `tupleDeg_def`,
  `IsTupleTwoCorePair`, `isTupleTwoCorePair_iff`, `instDecidableIsTupleTwoCorePair`,
  `isTupleTwoCorePair_empty`, `IsTupleTwoCorePair.union`, `tupleTwoCoreLeft`,
  `tupleTwoCoreRight`, `tupleTwoCoreLeft_def`, `tupleTwoCoreRight_def`,
  `isTupleTwoCorePair_twoCore`, `subset_tupleTwoCoreLeft`, `subset_tupleTwoCoreRight`,
  `toConfigOfSimple`, `toConfigOfSimple_def`, `mem_toConfigOfSimple_val`, `tupleDeg_of_simple`,
  `isTupleTwoCorePair_iff_isTwoCorePair_of_simple`, `tupleTwoCoreLeft_eq_twoCoreLeft`,
  `tupleTwoCoreRight_eq_twoCoreRight`, `kLeftRegularMeasure_le_exp_mul_tuple_prob`.

## References

- Béla Bollobás, *Random Graphs*, 2nd ed., Cambridge University Press, 2001,
  DOI `10.1017/cbo9780511814068`.
- Alan Frieze and Michał Karoński, *Introduction to Random Graphs*, Cambridge University Press,
  2015, DOI `10.1017/cbo9781316339831`.
- Michael Molloy, "Cores in random hypergraphs and Boolean formulas", *Random Structures &
  Algorithms* 27 (2005), 124–135, DOI `10.1002/rsa.20061`.
- Alan Frieze and Páll Melsted, "Maximum matchings in random bipartite graphs and the space
  utilization of Cuckoo Hash tables", *Random Structures & Algorithms* 41 (2012), 334–364,
  DOI `10.1002/rsa.20427`.
* Megha Khosla, Avishek Anand, *Revisiting the Auction Algorithm for Weighted Bipartite Perfect
  Matchings*, arXiv:2101.07155 (2021) (CC BY 4.0). -/

public section

open Finset MeasureTheory ProbabilityTheory SimpleGraph

namespace PaperLib.Combinatorics.RandomBipartite

/-! ### 1. Simple 2-core of a $k$-left-regular configuration -/

section SimpleTwoCore

/-- A pair `(E, V)` of left and right vertex subsets forms a *2-core pair* for `ω` if every
`u ∈ E` has its neighborhood contained in `V` and every `v ∈ V` has at least two neighbors
in `E`. -/
def IsTwoCorePair {m n k : ℕ} (ω : KLeftRegularConfig m n k) (E : Finset (Fin m))
    (V : Finset (Fin n)) : Prop :=
  (∀ u ∈ E, (ω u).val ⊆ V) ∧ (∀ v ∈ V, 2 ≤ (E.filter fun u ↦ v ∈ (ω u).val).card)

/-- Logical characterization of `PaperLib.Combinatorics.RandomBipartite.IsTwoCorePair`. -/
@[grind =]
theorem isTwoCorePair_iff {m n k : ℕ} (ω : KLeftRegularConfig m n k) (E : Finset (Fin m))
    (V : Finset (Fin n)) :
    IsTwoCorePair ω E V ↔
      (∀ u ∈ E, (ω u).val ⊆ V) ∧ (∀ v ∈ V, 2 ≤ (E.filter fun u ↦ v ∈ (ω u).val).card) :=
  Iff.rfl

/-- Computable decidability of `PaperLib.Combinatorics.RandomBipartite.IsTwoCorePair`. -/
instance instDecidableIsTwoCorePair {m n k : ℕ} (ω : KLeftRegularConfig m n k)
    (E : Finset (Fin m)) (V : Finset (Fin n)) : Decidable (IsTwoCorePair ω E V) :=
  inferInstanceAs
    (Decidable ((∀ u ∈ E, (ω u).val ⊆ V) ∧ (∀ v ∈ V, 2 ≤ (E.filter fun u ↦ v ∈ (ω u).val).card)))

/-- The empty pair `(∅, ∅)` is always a valid 2-core pair. -/
theorem isTwoCorePair_empty {m n k : ℕ} (ω : KLeftRegularConfig m n k) :
    IsTwoCorePair ω ∅ ∅ :=
  ⟨fun _ h ↦ (Finset.notMem_empty _ h).elim, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩

/-- The family of 2-core pairs is closed under componentwise union. -/
theorem IsTwoCorePair.union {m n k : ℕ} {ω : KLeftRegularConfig m n k}
    {E₁ E₂ : Finset (Fin m)} {V₁ V₂ : Finset (Fin n)}
    (h₁ : IsTwoCorePair ω E₁ V₁) (h₂ : IsTwoCorePair ω E₂ V₂) :
    IsTwoCorePair ω (E₁ ∪ E₂) (V₁ ∪ V₂) := by
  refine ⟨fun u hu ↦ ?_, fun v hv ↦ ?_⟩
  · rcases Finset.mem_union.mp hu with h | h
    · exact (h₁.1 u h).trans Finset.subset_union_left
    · exact (h₂.1 u h).trans Finset.subset_union_right
  · rcases Finset.mem_union.mp hv with h | h
    · exact (h₁.2 v h).trans
        (Finset.card_le_card (Finset.filter_subset_filter _ Finset.subset_union_left))
    · exact (h₂.2 v h).trans
        (Finset.card_le_card (Finset.filter_subset_filter _ Finset.subset_union_right))

/-- The left vertex set of the maximal 2-core of `ω`. -/
def twoCoreLeft {m n k : ℕ} (ω : KLeftRegularConfig m n k) : Finset (Fin m) :=
  (Finset.univ.filter fun p : Finset (Fin m) × Finset (Fin n) ↦ IsTwoCorePair ω p.1 p.2).biUnion
    Prod.fst

/-- The right vertex set of the maximal 2-core of `ω`. -/
def twoCoreRight {m n k : ℕ} (ω : KLeftRegularConfig m n k) : Finset (Fin n) :=
  (Finset.univ.filter fun p : Finset (Fin m) × Finset (Fin n) ↦ IsTwoCorePair ω p.1 p.2).biUnion
    Prod.snd

/-- Definitional unfolding of `PaperLib.Combinatorics.RandomBipartite.twoCoreLeft`. -/
theorem twoCoreLeft_def {m n k : ℕ} (ω : KLeftRegularConfig m n k) :
    twoCoreLeft ω =
      (Finset.univ.filter fun p : Finset (Fin m) × Finset (Fin n) ↦
        IsTwoCorePair ω p.1 p.2).biUnion Prod.fst := by
  unfold twoCoreLeft; rfl

/-- Definitional unfolding of `PaperLib.Combinatorics.RandomBipartite.twoCoreRight`. -/
theorem twoCoreRight_def {m n k : ℕ} (ω : KLeftRegularConfig m n k) :
    twoCoreRight ω =
      (Finset.univ.filter fun p : Finset (Fin m) × Finset (Fin n) ↦
        IsTwoCorePair ω p.1 p.2).biUnion Prod.snd := by
  unfold twoCoreRight; rfl

/-- Every 2-core pair `(E, V)` has `E ⊆ twoCoreLeft ω`. -/
theorem subset_twoCoreLeft {m n k : ℕ} {ω : KLeftRegularConfig m n k}
    {E : Finset (Fin m)} {V : Finset (Fin n)} (h : IsTwoCorePair ω E V) :
    E ⊆ twoCoreLeft ω := fun u hu ↦ by
  rw [twoCoreLeft_def, Finset.mem_biUnion]
  exact ⟨(E, V), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, hu⟩

/-- Every 2-core pair `(E, V)` has `V ⊆ twoCoreRight ω`. -/
theorem subset_twoCoreRight {m n k : ℕ} {ω : KLeftRegularConfig m n k}
    {E : Finset (Fin m)} {V : Finset (Fin n)} (h : IsTwoCorePair ω E V) :
    V ⊆ twoCoreRight ω := fun v hv ↦ by
  rw [twoCoreRight_def, Finset.mem_biUnion]
  exact ⟨(E, V), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, hv⟩

/-- The pair `(twoCoreLeft ω, twoCoreRight ω)` is itself a valid 2-core pair. -/
theorem isTwoCorePair_twoCore {m n k : ℕ} (ω : KLeftRegularConfig m n k) :
    IsTwoCorePair ω (twoCoreLeft ω) (twoCoreRight ω) := by
  refine ⟨fun u hu ↦ ?_, fun v hv ↦ ?_⟩
  · rw [twoCoreLeft_def, Finset.mem_biUnion] at hu; obtain ⟨⟨E, V⟩, hEV, huE⟩ := hu
    have hpair : IsTwoCorePair ω E V := (Finset.mem_filter.mp hEV).2
    exact (hpair.1 u huE).trans (subset_twoCoreRight hpair)
  · rw [twoCoreRight_def, Finset.mem_biUnion] at hv; obtain ⟨⟨E, V⟩, hEV, hvV⟩ := hv
    have hpair : IsTwoCorePair ω E V := (Finset.mem_filter.mp hEV).2
    exact (hpair.2 v hvV).trans
      (Finset.card_le_card (Finset.filter_subset_filter _ (subset_twoCoreLeft hpair)))

/-- A 2-core pair `(E, V)` that contains every 2-core pair coincides with
`(twoCoreLeft ω, twoCoreRight ω)`. -/
theorem twoCore_eq_of_maximal {m n k : ℕ} {ω : KLeftRegularConfig m n k}
    {E : Finset (Fin m)} {V : Finset (Fin n)} (h : IsTwoCorePair ω E V)
    (hmax : ∀ E' V', IsTwoCorePair ω E' V' → E' ⊆ E ∧ V' ⊆ V) :
    (twoCoreLeft ω, twoCoreRight ω) = (E, V) := by
  have hsub := hmax _ _ (isTwoCorePair_twoCore ω)
  exact Prod.ext (Finset.Subset.antisymm hsub.1 (subset_twoCoreLeft h))
    (Finset.Subset.antisymm hsub.2 (subset_twoCoreRight h))

/-- Characterization of `(twoCoreLeft ω, twoCoreRight ω) = (E, V)` by maximality. -/
theorem twoCore_eq_iff {m n k : ℕ} (ω : KLeftRegularConfig m n k)
    (E : Finset (Fin m)) (V : Finset (Fin n)) :
    (twoCoreLeft ω, twoCoreRight ω) = (E, V) ↔
      IsTwoCorePair ω E V ∧ ∀ E' V', IsTwoCorePair ω E' V' → E' ⊆ E ∧ V' ⊆ V :=
  ⟨fun heq ↦ by
      have hL : twoCoreLeft ω = E := congrArg Prod.fst heq
      have hR : twoCoreRight ω = V := congrArg Prod.snd heq
      subst hL; subst hR
      exact ⟨isTwoCorePair_twoCore ω, fun _ _ h' ↦ ⟨subset_twoCoreLeft h', subset_twoCoreRight h'⟩⟩,
    fun ⟨h, hmax⟩ ↦ twoCore_eq_of_maximal h hmax⟩

end SimpleTwoCore

/-! ### 2. Peeling reduction for left-perfect matchings and minimal Hall violators -/

section PeelingAndHall

private theorem exists_inj_of_hall_twoCore_aux {m n k : ℕ} (ω : KLeftRegularConfig m n k)
    (hhall : ∀ S ⊆ twoCoreLeft ω, S.card ≤ (S.biUnion fun u ↦ (ω u).val).card) :
    ∀ N : ℕ, ∀ (U : Finset (Fin m)) (W : Finset (Fin n)),
      U.card + W.card ≤ N → twoCoreLeft ω ⊆ U → twoCoreRight ω ⊆ W →
      (∀ u ∈ U, (ω u).val ⊆ W) →
      ∃ f : U → Fin n, Function.Injective f ∧ ∀ u : U, f u ∈ (ω u.val).val := by
  intro N
  induction N with
  | zero =>
    intro U W hN _ _ _
    have hU0 : U = ∅ := Finset.card_eq_zero.mp (by omega)
    exact ⟨fun u ↦ (Finset.notMem_empty u.val (hU0 ▸ u.property)).elim,
      fun u ↦ (Finset.notMem_empty u.val (hU0 ▸ u.property)).elim,
      fun u ↦ (Finset.notMem_empty u.val (hU0 ▸ u.property)).elim⟩
  | succ N ih =>
    intro U W hN hU hW hsub
    by_cases hpair : IsTwoCorePair ω U W
    · have hUeq : U = twoCoreLeft ω := Finset.Subset.antisymm (subset_twoCoreLeft hpair) hU
      have hcond : ∀ A : Finset U, A.card ≤ (A.biUnion fun u : U ↦ (ω u.val).val).card := by
        intro A
        let S : Finset (Fin m) := A.map (Function.Embedding.subtype _)
        have hSsub : S ⊆ twoCoreLeft ω := fun u hu ↦ by
          rw [← hUeq]; rcases Finset.mem_map.mp hu with ⟨x, _, rfl⟩; exact x.property
        have hSbi : S.biUnion (fun u ↦ (ω u).val) = A.biUnion (fun u : U ↦ (ω u.val).val) := by
          ext v; simp [S]
        rw [← Finset.card_map (Function.Embedding.subtype _), ← hSbi]
        exact hhall S hSsub
      exact (Finset.all_card_le_biUnion_card_iff_existsInjective' _).mp hcond
    · have hexv : ∃ v ∈ W, (U.filter fun u ↦ v ∈ (ω u).val).card < 2 := by
        by_contra hall; push Not at hall; exact hpair ⟨hsub, hall⟩
      obtain ⟨v, hvW, hvdeg⟩ := hexv
      have hv_not_core : v ∉ twoCoreRight ω := fun hvC ↦ by
        have h2 := (isTwoCorePair_twoCore ω).2 v hvC
        have hle := Finset.card_le_card (Finset.filter_subset_filter (fun u ↦ v ∈ (ω u).val) hU)
        omega
      set Nv : Finset (Fin m) := U.filter fun u ↦ v ∈ (ω u).val
      have hW' : twoCoreRight ω ⊆ W.erase v := fun w hw ↦
        Finset.mem_erase.mpr ⟨fun heq ↦ hv_not_core (heq ▸ hw), hW hw⟩
      have hWpos : 0 < W.card := Finset.card_pos.mpr ⟨v, hvW⟩
      have hWer : (W.erase v).card = W.card - 1 := Finset.card_erase_of_mem hvW
      rcases (show Nv.card = 0 ∨ Nv.card = 1 by omega) with h0 | h1
      · have hNv_emp : Nv = ∅ := Finset.card_eq_zero.mp h0
        have hsub' : ∀ u ∈ U, (ω u).val ⊆ W.erase v := fun u hu w hw ↦
          Finset.mem_erase.mpr ⟨fun heq ↦ Finset.notMem_empty u
            (hNv_emp ▸ Finset.mem_filter.mpr ⟨hu, heq ▸ hw⟩), hsub u hu hw⟩
        exact ih U (W.erase v) (by omega) hU hW' hsub'
      · obtain ⟨u₀, hu₀eq⟩ := Finset.card_eq_one.mp h1
        have hu₀_mem : u₀ ∈ Nv := hu₀eq.symm ▸ Finset.mem_singleton_self u₀
        have hu₀U : u₀ ∈ U := (Finset.mem_filter.mp hu₀_mem).1
        have hv_in_u₀ : v ∈ (ω u₀).val := (Finset.mem_filter.mp hu₀_mem).2
        have hu₀_not_core : u₀ ∉ twoCoreLeft ω := fun hu₀C ↦
          hv_not_core ((isTwoCorePair_twoCore ω).1 u₀ hu₀C hv_in_u₀)
        have hU' : twoCoreLeft ω ⊆ U.erase u₀ := fun u hu ↦
          Finset.mem_erase.mpr ⟨fun heq ↦ hu₀_not_core (heq ▸ hu), hU hu⟩
        have hsub' : ∀ u ∈ U.erase u₀, (ω u).val ⊆ W.erase v := fun u hu w hw ↦ by
          refine Finset.mem_erase.mpr ⟨?_, hsub u (Finset.mem_erase.mp hu).2 hw⟩
          rintro rfl
          have hu_in_Nv : u ∈ Nv := Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp hu).2, hw⟩
          rw [hu₀eq, Finset.mem_singleton] at hu_in_Nv
          exact (Finset.mem_erase.mp hu).1 hu_in_Nv
        have hUpos : 0 < U.card := Finset.card_pos.mpr ⟨u₀, hu₀U⟩
        have hUer : (U.erase u₀).card = U.card - 1 := Finset.card_erase_of_mem hu₀U
        obtain ⟨f', hf'_inj, hf'_mem⟩ := ih (U.erase u₀) (W.erase v) (by omega) hU' hW' hsub'
        let f : U → Fin n := fun u ↦
          if h : u.val = u₀ then v else f' ⟨u.val, Finset.mem_erase.mpr ⟨h, u.property⟩⟩
        have hf'_ne_v : ∀ x : (U.erase u₀), f' x ≠ v := fun x ↦
          (Finset.mem_erase.mp (hsub' x.val x.property (hf'_mem x))).1
        refine ⟨f, fun x y hxy ↦ ?_, fun x ↦ ?_⟩
        · dsimp only [f] at hxy
          split_ifs at hxy with hx hy hy
          · exact Subtype.ext (hx.trans hy.symm)
          · exact (hf'_ne_v ⟨y.val, Finset.mem_erase.mpr ⟨hy, y.property⟩⟩ hxy.symm).elim
          · exact (hf'_ne_v ⟨x.val, Finset.mem_erase.mpr ⟨hx, x.property⟩⟩ hxy).elim
          · exact Subtype.ext (congrArg (fun z : (U.erase u₀) ↦ z.val) (hf'_inj hxy))
        · dsimp only [f]
          split_ifs with hx
          · exact hx ▸ hv_in_u₀
          · exact hf'_mem ⟨x.val, Finset.mem_erase.mpr ⟨hx, x.property⟩⟩

/-- Peeling reduction for left-perfect matchings: `ω.toGraph` admits a left-perfect matching if
and only if Hall's condition holds on subsets of the 2-core left set `twoCoreLeft ω`. -/
theorem hasLeftPerfectMatching_iff_twoCore {m n k : ℕ}
    (ω : KLeftRegularConfig m n k) :
    ω.toGraph.HasLeftPerfectMatching ↔
      ∀ S ⊆ twoCoreLeft ω, S.card ≤ (S.biUnion fun u ↦ (ω u).val).card := by
  constructor
  · intro h S _
    exact (ω.toGraph_hasLeftPerfectMatching_iff_hall.mp h) S
  · intro hhall
    obtain ⟨f, hf_inj, hf_mem⟩ := exists_inj_of_hall_twoCore_aux ω hhall
      ((Finset.univ : Finset (Fin m)).card + (Finset.univ : Finset (Fin n)).card)
      Finset.univ Finset.univ le_rfl (Finset.subset_univ _) (Finset.subset_univ _)
      (fun _ _ ↦ Finset.subset_univ _)
    rw [ω.toGraph_hasLeftPerfectMatching_iff_exists_injective]
    exact ⟨fun u ↦ f ⟨u, Finset.mem_univ u⟩, fun _ _ h ↦ congrArg Subtype.val (hf_inj h),
      fun u ↦ hf_mem ⟨u, Finset.mem_univ u⟩⟩

/-- If the 2-core of `ω` has empty left vertex set, then `ω.toGraph` admits a left-perfect
matching. -/
theorem hasLeftPerfectMatching_of_twoCoreLeft_eq_empty {m n k : ℕ}
    (ω : KLeftRegularConfig m n k) (h : twoCoreLeft ω = ∅) :
    ω.toGraph.HasLeftPerfectMatching := by
  rw [hasLeftPerfectMatching_iff_twoCore ω, h]
  intro S hS; rw [Finset.subset_empty.mp hS]; simp

/-- Minimal Hall violator inside the 2-core: if `ω.toGraph` has no left-perfect matching, then
there exists a subset `S ⊆ twoCoreLeft ω` whose neighborhood `T` lies in `twoCoreRight ω`,
satisfies `T.card + 1 = S.card` and `k + 1 ≤ S.card`, has minimum right-degree at least `2` inside
`(S, T)`, and leaves minimum right-degree at least `2` on
`(twoCoreLeft ω \ S, twoCoreRight ω \ T)`. -/
theorem exists_minimal_hall_violator_twoCore {m n k : ℕ}
    (ω : KLeftRegularConfig m n k) (hno : ¬ ω.toGraph.HasLeftPerfectMatching) :
    ∃ S ⊆ twoCoreLeft ω,
      let T := S.biUnion fun u ↦ (ω u).val
      T ⊆ twoCoreRight ω ∧
      T.card + 1 = S.card ∧
      k + 1 ≤ S.card ∧
      (∀ v ∈ T, 2 ≤ (S.filter fun u ↦ v ∈ (ω u).val).card) ∧
      (∀ v ∈ twoCoreRight ω \ T,
        2 ≤ ((twoCoreLeft ω \ S).filter fun u ↦ v ∈ (ω u).val).card) := by
  have hex : ∃ S ⊆ twoCoreLeft ω, (S.biUnion fun u ↦ (ω u).val).card < S.card := by
    by_contra hall; push Not at hall
    exact hno ((hasLeftPerfectMatching_iff_twoCore ω).mpr hall)
  let violators : Finset (Finset (Fin m)) :=
    (twoCoreLeft ω).powerset.filter fun S ↦ (S.biUnion fun u ↦ (ω u).val).card < S.card
  have hne : violators.Nonempty := by
    obtain ⟨S, hSsub, hSlt⟩ := hex
    exact ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hSsub, hSlt⟩⟩
  obtain ⟨S, hSmem, hSmin⟩ := violators.exists_min_image Finset.card hne
  have hSsub : S ⊆ twoCoreLeft ω := Finset.mem_powerset.mp (Finset.mem_filter.mp hSmem).1
  let T : Finset (Fin n) := S.biUnion fun u ↦ (ω u).val
  have hTlt : T.card < S.card := (Finset.mem_filter.mp hSmem).2
  have hSnonempty : S.Nonempty := Finset.card_pos.mp (by omega)
  have hTsub : T ⊆ twoCoreRight ω := fun v hv ↦ by
    obtain ⟨u, huS, hvu⟩ := Finset.mem_biUnion.mp hv
    exact (isTwoCorePair_twoCore ω).1 u (hSsub huS) hvu
  have hkS : k + 1 ≤ S.card := by
    obtain ⟨u₀, hu₀⟩ := hSnonempty
    have hkT : k ≤ T.card := by
      simpa only [(ω u₀).card_eq] using
        Finset.card_le_card (Finset.subset_biUnion_of_mem (fun u ↦ (ω u).val) hu₀)
    omega
  have hnot_viol : ∀ S' ⊆ twoCoreLeft ω, S'.card < S.card →
      S'.card ≤ (S'.biUnion fun u ↦ (ω u).val).card := fun S' hS'sub hS'lt ↦ by
    by_contra hlt; push Not at hlt
    have := hSmin S' (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hS'sub, hlt⟩)
    omega
  have hTcard : T.card + 1 = S.card := by
    obtain ⟨u₀, hu₀⟩ := hSnonempty
    have hcard_er : (S.erase u₀).card = S.card - 1 := Finset.card_erase_of_mem hu₀
    have hle := hnot_viol (S.erase u₀) ((Finset.erase_subset u₀ S).trans hSsub) (by omega)
    have hbi_le : ((S.erase u₀).biUnion fun u ↦ (ω u).val).card ≤ T.card :=
      Finset.card_le_card
        (Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.erase_subset u₀ S))
    omega
  have hdegT : ∀ v ∈ T, 2 ≤ (S.filter fun u ↦ v ∈ (ω u).val).card := by
    intro v hvT
    obtain ⟨u₁, hu₁S, hvu₁⟩ := Finset.mem_biUnion.mp hvT
    have hpos : 0 < (S.filter fun u ↦ v ∈ (ω u).val).card :=
      Finset.card_pos.mpr ⟨u₁, Finset.mem_filter.mpr ⟨hu₁S, hvu₁⟩⟩
    by_contra hlt2
    have h1 : (S.filter fun u ↦ v ∈ (ω u).val).card = 1 := by omega
    obtain ⟨u₀, hu₀eq⟩ := Finset.card_eq_one.mp h1
    have hu₀S : u₀ ∈ S := (Finset.mem_filter.mp (hu₀eq.symm ▸ Finset.mem_singleton_self u₀)).1
    have hT'sub : ((S.erase u₀).biUnion fun u ↦ (ω u).val) ⊆ T.erase v := by
      intro w hw; obtain ⟨u, hu, hwu⟩ := Finset.mem_biUnion.mp hw
      have huS : u ∈ S := (Finset.mem_erase.mp hu).2
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_biUnion.mpr ⟨u, huS, hwu⟩⟩
      rintro rfl
      have hmem : u ∈ S.filter fun u' ↦ w ∈ (ω u').val := Finset.mem_filter.mpr ⟨huS, hwu⟩
      rw [hu₀eq, Finset.mem_singleton] at hmem; exact (Finset.mem_erase.mp hu).1 hmem
    have hT'le : ((S.erase u₀).biUnion fun u ↦ (ω u).val).card ≤ T.card - 1 := by
      simpa only [Finset.card_erase_of_mem hvT] using Finset.card_le_card hT'sub
    have hS'er : (S.erase u₀).card = S.card - 1 := Finset.card_erase_of_mem hu₀S
    have hge := hnot_viol (S.erase u₀) ((Finset.erase_subset u₀ S).trans hSsub) (by omega)
    have hTpos : 0 < T.card := Finset.card_pos.mpr ⟨v, hvT⟩
    omega
  have hdegRem : ∀ v ∈ twoCoreRight ω \ T,
      2 ≤ ((twoCoreLeft ω \ S).filter fun u ↦ v ∈ (ω u).val).card := by
    intro v hv
    have hfeq : ((twoCoreLeft ω \ S).filter fun u ↦ v ∈ (ω u).val) =
        ((twoCoreLeft ω).filter fun u ↦ v ∈ (ω u).val) := by
      ext u; simp only [Finset.mem_filter, Finset.mem_sdiff]
      exact ⟨fun ⟨⟨hu, _⟩, hvu⟩ ↦ ⟨hu, hvu⟩, fun ⟨hu, hvu⟩ ↦
        ⟨⟨hu, fun huS ↦ (Finset.mem_sdiff.mp hv).2 (Finset.mem_biUnion.mpr ⟨u, huS, hvu⟩)⟩, hvu⟩⟩
    rw [hfeq]; exact (isTwoCorePair_twoCore ω).2 v (Finset.mem_sdiff.mp hv).1
  exact ⟨S, hSsub, hTsub, hTcard, hkS, hdegT, hdegRem⟩

end PeelingAndHall

/-! ### 3. Relabeling, restriction, and exact conditional uniformity of the 2-core -/

section ConditionalUniformity

/-- A configuration `f : KLeftRegularConfig e v k` is a *full 2-core* if every right vertex
`j : Fin v` has degree at least `2`. -/
def IsFullTwoCore {e v k : ℕ} (f : KLeftRegularConfig e v k) : Prop :=
  ∀ j : Fin v, 2 ≤ (Finset.univ.filter fun u : Fin e ↦ j ∈ (f u).val).card

/-- Logical characterization of `PaperLib.Combinatorics.RandomBipartite.IsFullTwoCore`. -/
@[grind =]
theorem isFullTwoCore_iff {e v k : ℕ} (f : KLeftRegularConfig e v k) :
    IsFullTwoCore f ↔
      ∀ j : Fin v, 2 ≤ (Finset.univ.filter fun u : Fin e ↦ j ∈ (f u).val).card :=
  Iff.rfl

/-- Computable decidability of `PaperLib.Combinatorics.RandomBipartite.IsFullTwoCore`. -/
instance instDecidableIsFullTwoCore {e v k : ℕ} (f : KLeftRegularConfig e v k) :
    Decidable (IsFullTwoCore f) :=
  inferInstanceAs
    (Decidable (∀ j : Fin v, 2 ≤ (Finset.univ.filter fun u : Fin e ↦ j ∈ (f u).val).card))

/-- A configuration `f : KLeftRegularConfig e v k` has a minimal Hall violator of size at least
`s_min` satisfying the degree-`2` structural conditions inside and outside the violator. -/
def HasLargeMinHallViolator {e v k : ℕ} (s_min : ℕ) (f : KLeftRegularConfig e v k) : Prop :=
  ∃ S : Finset (Fin e),
    let T := S.biUnion fun u ↦ (f u).val
    s_min ≤ S.card ∧ T.card + 1 = S.card ∧
    (∀ j ∈ T, 2 ≤ (S.filter fun u ↦ j ∈ (f u).val).card) ∧
    (∀ j ∈ Finset.univ \ T, 2 ≤ ((Finset.univ \ S).filter fun u ↦ j ∈ (f u).val).card)

/-- Logical characterization of `PaperLib.Combinatorics.RandomBipartite.HasLargeMinHallViolator`. -/
@[grind =]
theorem hasLargeMinHallViolator_iff {e v k : ℕ} (s_min : ℕ) (f : KLeftRegularConfig e v k) :
    HasLargeMinHallViolator s_min f ↔
      ∃ S : Finset (Fin e),
        let T := S.biUnion fun u ↦ (f u).val
        s_min ≤ S.card ∧ T.card + 1 = S.card ∧
        (∀ j ∈ T, 2 ≤ (S.filter fun u ↦ j ∈ (f u).val).card) ∧
        (∀ j ∈ Finset.univ \ T, 2 ≤ ((Finset.univ \ S).filter fun u ↦ j ∈ (f u).val).card) :=
  Iff.rfl

/-- Computable decidability of `PaperLib.Combinatorics.RandomBipartite.HasLargeMinHallViolator`. -/
instance instDecidableHasLargeMinHallViolator {e v k : ℕ} (s_min : ℕ)
    (f : KLeftRegularConfig e v k) : Decidable (HasLargeMinHallViolator s_min f) :=
  inferInstanceAs (Decidable (∃ S : Finset (Fin e),
    let T := S.biUnion fun u ↦ (f u).val
    s_min ≤ S.card ∧ T.card + 1 = S.card ∧
    (∀ j ∈ T, 2 ≤ (S.filter fun u ↦ j ∈ (f u).val).card) ∧
    (∀ j ∈ Finset.univ \ T, 2 ≤ ((Finset.univ \ S).filter fun u ↦ j ∈ (f u).val).card)))

/-- Replacing `ω` on its 2-core left set `E₀` by any configuration whose restriction to `(E₀, V₀)`
still forms a valid 2-core pair preserves the exact 2-core `(E₀, V₀)`. -/
theorem twoCore_eq_of_replace {m n k : ℕ}
    {ω ω' : KLeftRegularConfig m n k} {E₀ : Finset (Fin m)} {V₀ : Finset (Fin n)}
    (hL : twoCoreLeft ω = E₀) (hR : twoCoreRight ω = V₀)
    (hout : ∀ u, u ∉ E₀ → ω' u = ω u) (hin : IsTwoCorePair ω' E₀ V₀) :
    twoCoreLeft ω' = E₀ ∧ twoCoreRight ω' = V₀ := by
  have hE₀sub : E₀ ⊆ twoCoreLeft ω' := subset_twoCoreLeft hin
  have hV₀sub : V₀ ⊆ twoCoreRight ω' := subset_twoCoreRight hin
  have hpair_ω : IsTwoCorePair ω E₀ V₀ := hL ▸ hR ▸ isTwoCorePair_twoCore ω
  have hpair_ω' : IsTwoCorePair ω' (twoCoreLeft ω') (twoCoreRight ω') := isTwoCorePair_twoCore ω'
  have hvalid : IsTwoCorePair ω (twoCoreLeft ω') (twoCoreRight ω') := by
    refine ⟨fun u hu ↦ ?_, fun v hv ↦ ?_⟩
    · by_cases hu₀ : u ∈ E₀
      · exact (hpair_ω.1 u hu₀).trans hV₀sub
      · rw [← hout u hu₀]; exact hpair_ω'.1 u hu
    · by_cases hv₀ : v ∈ V₀
      · exact (hpair_ω.2 v hv₀).trans
          (Finset.card_le_card (Finset.filter_subset_filter _ hE₀sub))
      · have hfilt_sub : ((twoCoreLeft ω').filter fun u ↦ v ∈ (ω' u).val) ⊆
            ((twoCoreLeft ω').filter fun u ↦ v ∈ (ω u).val) := by
          intro u hu
          have hvu' : v ∈ (ω' u).val := (Finset.mem_filter.mp hu).2
          have hu_not : u ∉ E₀ := fun hu₀ ↦ hv₀ (hin.1 u hu₀ hvu')
          exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).1, hout u hu_not ▸ hvu'⟩
        exact (hpair_ω'.2 v hv).trans (Finset.card_le_card hfilt_sub)
  exact ⟨Finset.Subset.antisymm (hL ▸ subset_twoCoreLeft hvalid) hE₀sub,
    Finset.Subset.antisymm (hR ▸ subset_twoCoreRight hvalid) hV₀sub⟩

/-- Relabel the left and right vertices of a configuration `f : KLeftRegularConfig e₁ v₁ k`
along equivalences `φE : Fin e₁ ≃ Fin e₂` and `φV : Fin v₁ ≃ Fin v₂`. -/
def relabelConfig {e₁ e₂ v₁ v₂ k : ℕ} (φE : Fin e₁ ≃ Fin e₂) (φV : Fin v₁ ≃ Fin v₂)
    (f : KLeftRegularConfig e₁ v₁ k) : KLeftRegularConfig e₂ v₂ k :=
  fun u ↦
    ⟨(f (φE.symm u)).val.map φV.toEmbedding,
     by rw [Finset.card_map, (f (φE.symm u)).card_eq]⟩

/-- Membership characterization for `relabelConfig`. -/
@[simp]
theorem mem_relabelConfig_val {e₁ e₂ v₁ v₂ k : ℕ} (φE : Fin e₁ ≃ Fin e₂)
    (φV : Fin v₁ ≃ Fin v₂) (f : KLeftRegularConfig e₁ v₁ k)
    (u : Fin e₂) (j : Fin v₂) :
    j ∈ (relabelConfig φE φV f u).val ↔ φV.symm j ∈ (f (φE.symm u)).val := by
  simp only [relabelConfig, Finset.mem_map, Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨a, ha, rfl⟩; simpa only [Equiv.symm_apply_apply] using ha
  · intro h; exact ⟨φV.symm j, h, φV.apply_symm_apply j⟩

/-- Relabeling by identity equivalences leaves a configuration unchanged. -/
@[simp]
theorem relabelConfig_refl {e v k : ℕ} (f : KLeftRegularConfig e v k) :
    relabelConfig (Equiv.refl (Fin e)) (Equiv.refl (Fin v)) f = f := by
  funext u; apply KSubset.ext; ext j
  simp only [mem_relabelConfig_val, Equiv.refl_symm, Equiv.refl_apply]

/-- Relabeling is functorial under composition of vertex equivalences. -/
theorem relabelConfig_trans {e₁ e₂ e₃ v₁ v₂ v₃ k : ℕ}
    (φE₁ : Fin e₁ ≃ Fin e₂) (φE₂ : Fin e₂ ≃ Fin e₃)
    (φV₁ : Fin v₁ ≃ Fin v₂) (φV₂ : Fin v₂ ≃ Fin v₃)
    (f : KLeftRegularConfig e₁ v₁ k) :
    relabelConfig φE₂ φV₂ (relabelConfig φE₁ φV₁ f) =
      relabelConfig (φE₁.trans φE₂) (φV₁.trans φV₂) f := by
  funext u; apply KSubset.ext; ext j
  simp only [mem_relabelConfig_val, Equiv.symm_trans_apply]

/-- Being a full 2-core is invariant under vertex relabelings. -/
theorem isFullTwoCore_relabelConfig_iff {e₁ e₂ v₁ v₂ k : ℕ}
    (φE : Fin e₁ ≃ Fin e₂) (φV : Fin v₁ ≃ Fin v₂)
    (f : KLeftRegularConfig e₁ v₁ k) :
    IsFullTwoCore (relabelConfig φE φV f) ↔ IsFullTwoCore f := by
  simp only [isFullTwoCore_iff]
  have hcard : ∀ j : Fin v₂,
      (Finset.univ.filter fun u : Fin e₂ ↦ j ∈ (relabelConfig φE φV f u).val).card =
        (Finset.univ.filter fun u : Fin e₁ ↦ φV.symm j ∈ (f u).val).card := fun j ↦
    Finset.card_bij (fun u _ ↦ φE.symm u)
      (fun u hu ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (mem_relabelConfig_val φE φV f u j).mp (Finset.mem_filter.mp hu).2⟩)
      (fun _ _ _ _ h ↦ φE.symm.injective h)
      (fun u hu ↦ ⟨φE u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [mem_relabelConfig_val, φE.symm_apply_apply]; exact (Finset.mem_filter.mp hu).2⟩,
        φE.symm_apply_apply u⟩)
  exact ⟨fun h j ↦ by simpa only [hcard (φV j), φV.symm_apply_apply] using h (φV j),
    fun h j ↦ by rw [hcard j]; exact h (φV.symm j)⟩

/-- A predicate `P` on `KLeftRegularConfig e v k` is *relabeling-invariant* if it is preserved
by all permutations of the left and right vertex sets. -/
def IsRelabelingInvariant {e v k : ℕ} (P : KLeftRegularConfig e v k → Prop) : Prop :=
  ∀ (σE : Equiv.Perm (Fin e)) (σV : Equiv.Perm (Fin v)) (f : KLeftRegularConfig e v k),
    P (relabelConfig σE σV f) ↔ P f

/-- Logical characterization of `PaperLib.Combinatorics.RandomBipartite.IsRelabelingInvariant`. -/
theorem isRelabelingInvariant_iff {e v k : ℕ} (P : KLeftRegularConfig e v k → Prop) :
    IsRelabelingInvariant P ↔
      ∀ (σE : Equiv.Perm (Fin e)) (σV : Equiv.Perm (Fin v)) (f : KLeftRegularConfig e v k),
        P (relabelConfig σE σV f) ↔ P f :=
  Iff.rfl

/-- Restrict a configuration `ω : KLeftRegularConfig m n k` to subsets `E₀ ⊆ Fin m` and
`V₀ ⊆ Fin n` indexed by `eE : E₀ ≃ Fin E₀.card` and `eV : V₀ ≃ Fin V₀.card`, assuming
every `u ∈ E₀` has all neighbors inside `V₀`. -/
def restrictConfig {m n k : ℕ} (E₀ : Finset (Fin m)) (V₀ : Finset (Fin n))
    (eE : E₀ ≃ Fin E₀.card) (eV : V₀ ≃ Fin V₀.card)
    (ω : KLeftRegularConfig m n k) (hsub : ∀ u ∈ E₀, (ω u).val ⊆ V₀) :
    KLeftRegularConfig E₀.card V₀.card k :=
  fun i ↦
    ⟨Finset.univ.filter fun j : Fin V₀.card ↦ (eV.symm j).val ∈ (ω (eE.symm i).val).val, by
      have hbij : (Finset.univ.filter fun j : Fin V₀.card ↦
          (eV.symm j).val ∈ (ω (eE.symm i).val).val).card = (ω (eE.symm i).val).val.card :=
        Finset.card_bij (fun j _ ↦ (eV.symm j).val) (fun _ hj ↦ (Finset.mem_filter.mp hj).2)
          (fun _ _ _ _ h ↦ eV.symm.injective (Subtype.ext h))
          (fun v hv ↦ ⟨eV ⟨v, hsub _ (eE.symm i).property hv⟩,
            Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, by simpa only [Equiv.symm_apply_apply] using hv⟩,
            by simp only [Equiv.symm_apply_apply]⟩)
      rw [hbij, (ω (eE.symm i).val).card_eq]⟩

/-- Membership characterization for `restrictConfig`. -/
@[simp]
theorem mem_restrictConfig_val {m n k : ℕ} (E₀ : Finset (Fin m)) (V₀ : Finset (Fin n))
    (eE : E₀ ≃ Fin E₀.card) (eV : V₀ ≃ Fin V₀.card)
    (ω : KLeftRegularConfig m n k) (hsub : ∀ u ∈ E₀, (ω u).val ⊆ V₀)
    (i : Fin E₀.card) (j : Fin V₀.card) :
    j ∈ (restrictConfig E₀ V₀ eE eV ω hsub i).val ↔
      (eV.symm j).val ∈ (ω (eE.symm i).val).val := by
  simp only [restrictConfig, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Changing the indexing equivalences in `restrictConfig` acts via `relabelConfig`. -/
theorem restrictConfig_change_equiv {m n k : ℕ} (E₀ : Finset (Fin m)) (V₀ : Finset (Fin n))
    (eE₁ eE₂ : E₀ ≃ Fin E₀.card) (eV₁ eV₂ : V₀ ≃ Fin V₀.card)
    (ω : KLeftRegularConfig m n k) (hsub : ∀ u ∈ E₀, (ω u).val ⊆ V₀) :
    restrictConfig E₀ V₀ eE₂ eV₂ ω hsub =
      relabelConfig (eE₁.symm.trans eE₂) (eV₁.symm.trans eV₂)
        (restrictConfig E₀ V₀ eE₁ eV₁ ω hsub) := by
  funext i; apply KSubset.ext; ext j
  simp only [mem_restrictConfig_val, mem_relabelConfig_val, Equiv.symm_trans_apply,
    Equiv.symm_symm, Equiv.symm_apply_apply]

/-- For a relabeling-invariant predicate `P`, satisfaction on `restrictConfig` does not depend on
the choice of indexing equivalences. -/
theorem restrictConfig_iff_exists_of_relabelingInvariant {m n k : ℕ}
    {E₀ : Finset (Fin m)} {V₀ : Finset (Fin n)}
    {P : KLeftRegularConfig E₀.card V₀.card k → Prop} (hP : IsRelabelingInvariant P)
    (eE : E₀ ≃ Fin E₀.card) (eV : V₀ ≃ Fin V₀.card)
    (ω : KLeftRegularConfig m n k) (hsub : ∀ u ∈ E₀, (ω u).val ⊆ V₀) :
    P (restrictConfig E₀ V₀ eE eV ω hsub) ↔
      ∃ (eE' : E₀ ≃ Fin E₀.card) (eV' : V₀ ≃ Fin V₀.card),
        P (restrictConfig E₀ V₀ eE' eV' ω hsub) :=
  ⟨fun h ↦ ⟨eE, eV, h⟩, fun ⟨eE', eV', h⟩ ↦ by
    rw [restrictConfig_change_equiv E₀ V₀ eE' eE eV' eV ω hsub]; exact (hP _ _ _).mpr h⟩

/-- A configuration `ω : KLeftRegularConfig m n k` *satisfies `P` on its 2-core* if for some
pair of indexing equivalences, the restricted configuration on `(twoCoreLeft ω, twoCoreRight ω)`
satisfies `P (twoCoreLeft ω).card (twoCoreRight ω).card`. -/
def SatisfiesOnTwoCore {m n k : ℕ} (P : ∀ e v : ℕ, KLeftRegularConfig e v k → Prop)
    (ω : KLeftRegularConfig m n k) : Prop :=
  ∃ (eE : twoCoreLeft ω ≃ Fin (twoCoreLeft ω).card)
    (eV : twoCoreRight ω ≃ Fin (twoCoreRight ω).card),
    P (twoCoreLeft ω).card (twoCoreRight ω).card
      (restrictConfig (twoCoreLeft ω) (twoCoreRight ω) eE eV ω
        ((isTwoCorePair_iff _ _ _).mp (isTwoCorePair_twoCore ω)).1)

/-- Logical characterization of `PaperLib.Combinatorics.RandomBipartite.SatisfiesOnTwoCore`. -/
theorem satisfiesOnTwoCore_iff {m n k : ℕ}
    (P : ∀ e v : ℕ, KLeftRegularConfig e v k → Prop) (ω : KLeftRegularConfig m n k) :
    SatisfiesOnTwoCore P ω ↔
      ∃ (eE : twoCoreLeft ω ≃ Fin (twoCoreLeft ω).card)
        (eV : twoCoreRight ω ≃ Fin (twoCoreRight ω).card),
        P (twoCoreLeft ω).card (twoCoreRight ω).card
          (restrictConfig (twoCoreLeft ω) (twoCoreRight ω) eE eV ω
            ((isTwoCorePair_iff _ _ _).mp (isTwoCorePair_twoCore ω)).1) :=
  Iff.rfl

private def embOfEquiv {α : Type*} {S : Finset α} (e : S ≃ Fin S.card) : Fin S.card ↪ α :=
  ⟨fun i ↦ (e.symm i).val, fun _ _ h ↦ e.symm.injective (Subtype.ext h)⟩

private theorem embOfEquiv_apply {α : Type*} {S : Finset α} (e : S ≃ Fin S.card) (i : Fin S.card) :
    embOfEquiv e i = (e.symm i).val := rfl

private theorem embOfEquiv_mem {α : Type*} {S : Finset α} (e : S ≃ Fin S.card) (i : Fin S.card) :
    embOfEquiv e i ∈ S := (e.symm i).property

private theorem embOfEquiv_self {α : Type*} {S : Finset α} (e : S ≃ Fin S.card) {x : α}
    (hx : x ∈ S) : embOfEquiv e (e ⟨x, hx⟩) = x := by
  simp only [embOfEquiv_apply, Equiv.symm_apply_apply]

private theorem equiv_embOfEquiv {α : Type*} {S : Finset α} (e : S ≃ Fin S.card)
    (i : Fin S.card) : e ⟨embOfEquiv e i, embOfEquiv_mem e i⟩ = i := by
  simp only [embOfEquiv_apply, Subtype.coe_eta, Equiv.apply_symm_apply]

private def glueConfig {m n k : ℕ} (E₀ : Finset (Fin m)) (V₀ : Finset (Fin n))
    (eE : E₀ ≃ Fin E₀.card) (eV : V₀ ≃ Fin V₀.card)
    (ω_out : {u : Fin m // u ∉ E₀} → KSubset n k)
    (f : KLeftRegularConfig E₀.card V₀.card k) : KLeftRegularConfig m n k :=
  fun u ↦
    if hu : u ∈ E₀ then
      ⟨(f (eE ⟨u, hu⟩)).val.map (embOfEquiv eV),
       by rw [Finset.card_map, (f (eE ⟨u, hu⟩)).card_eq]⟩
    else ω_out ⟨u, hu⟩

private theorem glueConfig_injective {m n k : ℕ} (E₀ : Finset (Fin m)) (V₀ : Finset (Fin n))
    (eE : E₀ ≃ Fin E₀.card) (eV : V₀ ≃ Fin V₀.card) :
    Function.Injective (fun p : ({u : Fin m // u ∉ E₀} → KSubset n k) ×
      KLeftRegularConfig E₀.card V₀.card k ↦ glueConfig E₀ V₀ eE eV p.1 p.2) := by
  rintro ⟨o₁, f₁⟩ ⟨o₂, f₂⟩ heq
  have ho : o₁ = o₂ := funext fun ⟨u, hu⟩ ↦ by
    simpa only [glueConfig, hu, ↓reduceDIte] using congrFun heq u
  have hf : f₁ = f₂ := funext fun i ↦ by
    have hi : embOfEquiv eE i ∈ E₀ := embOfEquiv_mem eE i
    have hval := congrArg KSubset.val (congrFun heq (embOfEquiv eE i))
    simp only [glueConfig, hi, ↓reduceDIte, equiv_embOfEquiv] at hval
    exact KSubset.ext (Finset.map_injective (embOfEquiv eV) hval)
  exact Prod.ext ho hf

private theorem glueConfig_mem_iff {m n k : ℕ} (E₀ : Finset (Fin m)) (V₀ : Finset (Fin n))
    (eE : E₀ ≃ Fin E₀.card) (eV : V₀ ≃ Fin V₀.card)
    (ω_out : {u : Fin m // u ∉ E₀} → KSubset n k)
    (f : KLeftRegularConfig E₀.card V₀.card k)
    {u : Fin m} (hu : u ∈ E₀) (v : Fin n) :
    v ∈ (glueConfig E₀ V₀ eE eV ω_out f u).val ↔
      ∃ hv : v ∈ V₀, eV ⟨v, hv⟩ ∈ (f (eE ⟨u, hu⟩)).val := by
  simp only [glueConfig, hu, ↓reduceDIte, Finset.mem_map]
  exact ⟨fun ⟨j, hj, hrv⟩ ↦ ⟨hrv ▸ embOfEquiv_mem eV j, by
      simpa only [← hrv, equiv_embOfEquiv] using hj⟩,
    fun ⟨hv, hj⟩ ↦ ⟨eV ⟨v, hv⟩, hj, embOfEquiv_self eV hv⟩⟩

private theorem glueConfig_mem_emb_iff {m n k : ℕ} (E₀ : Finset (Fin m)) (V₀ : Finset (Fin n))
    (eE : E₀ ≃ Fin E₀.card) (eV : V₀ ≃ Fin V₀.card)
    (ω_out : {u : Fin m // u ∉ E₀} → KSubset n k)
    (f : KLeftRegularConfig E₀.card V₀.card k) (i : Fin E₀.card) (j : Fin V₀.card) :
    embOfEquiv eV j ∈ (glueConfig E₀ V₀ eE eV ω_out f (embOfEquiv eE i)).val ↔ j ∈ (f i).val := by
  rw [glueConfig_mem_iff E₀ V₀ eE eV ω_out f (embOfEquiv_mem eE i) (embOfEquiv eV j)]
  exact ⟨fun ⟨_, hj⟩ ↦ by simpa only [equiv_embOfEquiv] using hj,
    fun hj ↦ ⟨embOfEquiv_mem eV j, by simpa only [equiv_embOfEquiv] using hj⟩⟩

private theorem glueConfig_isTwoCorePair_iff {m n k : ℕ} (E₀ : Finset (Fin m))
    (V₀ : Finset (Fin n)) (eE : E₀ ≃ Fin E₀.card) (eV : V₀ ≃ Fin V₀.card)
    (ω_out : {u : Fin m // u ∉ E₀} → KSubset n k)
    (f : KLeftRegularConfig E₀.card V₀.card k) :
    IsTwoCorePair (glueConfig E₀ V₀ eE eV ω_out f) E₀ V₀ ↔ IsFullTwoCore f := by
  have hsub : ∀ u ∈ E₀, (glueConfig E₀ V₀ eE eV ω_out f u).val ⊆ V₀ := fun u hu v hv ↦
    ((glueConfig_mem_iff E₀ V₀ eE eV ω_out f hu v).mp hv).1
  have hdeg : ∀ (v : Fin n) (hv : v ∈ V₀),
      (E₀.filter fun u ↦ v ∈ (glueConfig E₀ V₀ eE eV ω_out f u).val).card =
        (Finset.univ.filter fun i : Fin E₀.card ↦ eV ⟨v, hv⟩ ∈ (f i).val).card := by
    intro v hv
    refine Finset.card_bij (fun u hu ↦ eE ⟨u, (Finset.mem_filter.mp hu).1⟩) ?_ ?_ ?_
    · intro u hu
      obtain ⟨_, hj⟩ := (glueConfig_mem_iff E₀ V₀ eE eV ω_out f
        (Finset.mem_filter.mp hu).1 v).mp (Finset.mem_filter.mp hu).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
    · intro _ _ _ _ h; exact congrArg Subtype.val (eE.injective h)
    · intro i hi
      refine ⟨embOfEquiv eE i, Finset.mem_filter.mpr ⟨embOfEquiv_mem eE i, ?_⟩,
        equiv_embOfEquiv eE i⟩
      rw [← embOfEquiv_self eV hv, glueConfig_mem_emb_iff]
      exact (Finset.mem_filter.mp hi).2
  constructor
  · intro hpair j
    rw [← equiv_embOfEquiv eV j, ← hdeg (embOfEquiv eV j) (embOfEquiv_mem eV j)]
    exact hpair.2 (embOfEquiv eV j) (embOfEquiv_mem eV j)
  · intro hfull
    exact ⟨hsub, fun v hv ↦ by rw [hdeg v hv]; exact hfull (eV ⟨v, hv⟩)⟩

private theorem glueConfig_subset {m n k : ℕ} (E₀ : Finset (Fin m)) (V₀ : Finset (Fin n))
    (eE : E₀ ≃ Fin E₀.card) (eV : V₀ ≃ Fin V₀.card)
    (ω_out : {u : Fin m // u ∉ E₀} → KSubset n k)
    (f : KLeftRegularConfig E₀.card V₀.card k) :
    ∀ u ∈ E₀, (glueConfig E₀ V₀ eE eV ω_out f u).val ⊆ V₀ :=
  fun _ hu v hv ↦ ((glueConfig_mem_iff E₀ V₀ eE eV ω_out f hu v).mp hv).1

private theorem restrictConfig_glueConfig {m n k : ℕ} (E₀ : Finset (Fin m))
    (V₀ : Finset (Fin n)) (eE : E₀ ≃ Fin E₀.card) (eV : V₀ ≃ Fin V₀.card)
    (ω_out : {u : Fin m // u ∉ E₀} → KSubset n k)
    (f : KLeftRegularConfig E₀.card V₀.card k) :
    restrictConfig E₀ V₀ eE eV (glueConfig E₀ V₀ eE eV ω_out f)
      (glueConfig_subset E₀ V₀ eE eV ω_out f) = f := by
  funext i; apply KSubset.ext; ext j
  rw [mem_restrictConfig_val]
  exact glueConfig_mem_emb_iff E₀ V₀ eE eV ω_out f i j

private theorem glueConfig_restrictConfig {m n k : ℕ} (E₀ : Finset (Fin m))
    (V₀ : Finset (Fin n)) (eE : E₀ ≃ Fin E₀.card) (eV : V₀ ≃ Fin V₀.card)
    (ω : KLeftRegularConfig m n k) (hsub : ∀ u ∈ E₀, (ω u).val ⊆ V₀) :
    glueConfig E₀ V₀ eE eV (fun u ↦ ω u.val) (restrictConfig E₀ V₀ eE eV ω hsub) = ω := by
  funext u
  by_cases hu : u ∈ E₀
  · apply KSubset.ext; ext v
    rw [glueConfig_mem_iff E₀ V₀ eE eV _ _ hu v]
    exact ⟨fun ⟨_, hj⟩ ↦ by
        rw [mem_restrictConfig_val] at hj; simpa only [Equiv.symm_apply_apply] using hj,
      fun hv ↦ ⟨hsub u hu hv, by
        rw [mem_restrictConfig_val]; simpa only [Equiv.symm_apply_apply] using hv⟩⟩
  · simp only [glueConfig, hu, ↓reduceDIte]

private theorem glueConfig_event_iff {m n k : ℕ} (E₀ : Finset (Fin m)) (V₀ : Finset (Fin n))
    (eE : E₀ ≃ Fin E₀.card) (eV : V₀ ≃ Fin V₀.card)
    (ω_out : {u : Fin m // u ∉ E₀} → KSubset n k)
    (f : KLeftRegularConfig E₀.card V₀.card k)
    (P : KLeftRegularConfig E₀.card V₀.card k → Prop) (hP : IsRelabelingInvariant P) :
    (∃ (eE' : E₀ ≃ Fin E₀.card) (eV' : V₀ ≃ Fin V₀.card)
      (hsub' : ∀ u ∈ E₀, (glueConfig E₀ V₀ eE eV ω_out f u).val ⊆ V₀),
      P (restrictConfig E₀ V₀ eE' eV' (glueConfig E₀ V₀ eE eV ω_out f) hsub')) ↔ P f := by
  constructor
  · rintro ⟨eE', eV', hsub', h⟩
    have h' := (restrictConfig_iff_exists_of_relabelingInvariant hP eE eV _ hsub').mpr
      ⟨eE', eV', h⟩
    rwa [restrictConfig_glueConfig] at h'
  · intro hf
    exact ⟨eE, eV, glueConfig_subset E₀ V₀ eE eV ω_out f, by rwa [restrictConfig_glueConfig]⟩

private theorem ncard_twoCore_and_pred {m n k : ℕ}
    (E₀ : Finset (Fin m)) (V₀ : Finset (Fin n))
    (eE : E₀ ≃ Fin E₀.card) (eV : V₀ ≃ Fin V₀.card)
    (R : KLeftRegularConfig E₀.card V₀.card k → Prop) (hR : IsRelabelingInvariant R)
    [DecidablePred R] :
    ({ω : KLeftRegularConfig m n k |
      twoCoreLeft ω = E₀ ∧ twoCoreRight ω = V₀ ∧
      ∃ (eE' : E₀ ≃ Fin E₀.card) (eV' : V₀ ≃ Fin V₀.card)
        (hsub : ∀ u ∈ E₀, (ω u).val ⊆ V₀), R (restrictConfig E₀ V₀ eE' eV' ω hsub)}).ncard =
      (Finset.univ.filter fun ω_out : {u : Fin m // u ∉ E₀} → KSubset n k ↦
        ∃ f : KLeftRegularConfig E₀.card V₀.card k, IsFullTwoCore f ∧
          twoCoreLeft (glueConfig E₀ V₀ eE eV ω_out f) = E₀ ∧
          twoCoreRight (glueConfig E₀ V₀ eE eV ω_out f) = V₀).card *
      (Finset.univ.filter fun f : KLeftRegularConfig E₀.card V₀.card k ↦
        IsFullTwoCore f ∧ R f).card := by
  let B : Finset ({u : Fin m // u ∉ E₀} → KSubset n k) :=
    Finset.univ.filter fun ω_out ↦ ∃ f : KLeftRegularConfig E₀.card V₀.card k,
      IsFullTwoCore f ∧ twoCoreLeft (glueConfig E₀ V₀ eE eV ω_out f) = E₀ ∧
        twoCoreRight (glueConfig E₀ V₀ eE eV ω_out f) = V₀
  let Fgood : Finset (KLeftRegularConfig E₀.card V₀.card k) :=
    Finset.univ.filter fun f ↦ IsFullTwoCore f ∧ R f
  classical
  let emb : ({u : Fin m // u ∉ E₀} → KSubset n k) ×
      KLeftRegularConfig E₀.card V₀.card k ↪ KLeftRegularConfig m n k :=
    ⟨fun p ↦ glueConfig E₀ V₀ eE eV p.1 p.2, glueConfig_injective E₀ V₀ eE eV⟩
  have hS : ({ω : KLeftRegularConfig m n k |
      twoCoreLeft ω = E₀ ∧ twoCoreRight ω = V₀ ∧
      ∃ (eE' : E₀ ≃ Fin E₀.card) (eV' : V₀ ≃ Fin V₀.card)
        (hsub : ∀ u ∈ E₀, (ω u).val ⊆ V₀),
        R (restrictConfig E₀ V₀ eE' eV' ω hsub)}).toFinset = (B ×ˢ Fgood).map emb := by
    ext ω
    simp only [Set.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_map, Finset.mem_product,
      emb, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨hL, hR', hRω⟩
      have hpair : IsTwoCorePair ω E₀ V₀ := hL ▸ hR' ▸ isTwoCorePair_twoCore ω
      let ω_out : {u : Fin m // u ∉ E₀} → KSubset n k := fun u ↦ ω u.val
      let f : KLeftRegularConfig E₀.card V₀.card k :=
        restrictConfig E₀ V₀ eE eV ω hpair.1
      have hglue : glueConfig E₀ V₀ eE eV ω_out f = ω :=
        glueConfig_restrictConfig E₀ V₀ eE eV ω hpair.1
      have hfull : IsFullTwoCore f :=
        (glueConfig_isTwoCorePair_iff E₀ V₀ eE eV ω_out f).mp (by rw [hglue]; exact hpair)
      have hfR : R f :=
        (glueConfig_event_iff E₀ V₀ eE eV ω_out f R hR).mp (by rw [hglue]; exact hRω)
      exact ⟨(ω_out, f), ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ⟨f, hfull, by rw [hglue]; exact hL, by rw [hglue]; exact hR'⟩⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfull, hfR⟩⟩, hglue⟩
    · rintro ⟨⟨ω_out, f⟩, ⟨hB, hFgood⟩, rfl⟩
      obtain ⟨hfull, hfR⟩ := (Finset.mem_filter.mp hFgood).2
      obtain ⟨f₀, _, hL₀, hR₀⟩ := (Finset.mem_filter.mp hB).2
      obtain ⟨hL, hR'⟩ := twoCore_eq_of_replace hL₀ hR₀ (fun u hu ↦ by simp [glueConfig, hu])
        ((glueConfig_isTwoCorePair_iff E₀ V₀ eE eV ω_out f).mpr hfull)
      exact ⟨hL, hR', (glueConfig_event_iff E₀ V₀ eE eV ω_out f R hR).mpr hfR⟩
  rw [← Set.coe_toFinset {ω : KLeftRegularConfig m n k |
    twoCoreLeft ω = E₀ ∧ twoCoreRight ω = V₀ ∧
    ∃ (eE' : E₀ ≃ Fin E₀.card) (eV' : V₀ ≃ Fin V₀.card)
      (hsub : ∀ u ∈ E₀, (ω u).val ⊆ V₀), R (restrictConfig E₀ V₀ eE' eV' ω hsub)}]
  rw [Set.ncard_coe_finset, hS, Finset.card_map, Finset.card_product]

private theorem exists_factor_twoCore_and_event {m n k : ℕ}
    (E₀ : Finset (Fin m)) (V₀ : Finset (Fin n))
    (P : KLeftRegularConfig E₀.card V₀.card k → Prop) (hP : IsRelabelingInvariant P)
    [DecidablePred P] :
    ∃ b : ℕ,
      ({ω : KLeftRegularConfig m n k |
        twoCoreLeft ω = E₀ ∧ twoCoreRight ω = V₀}).ncard =
        b * (Finset.univ.filter fun f : KLeftRegularConfig E₀.card V₀.card k ↦
          IsFullTwoCore f).card ∧
      ({ω : KLeftRegularConfig m n k |
        twoCoreLeft ω = E₀ ∧ twoCoreRight ω = V₀ ∧
        ∃ (eE : E₀ ≃ Fin E₀.card) (eV : V₀ ≃ Fin V₀.card)
          (hsub : ∀ u ∈ E₀, (ω u).val ⊆ V₀),
          P (restrictConfig E₀ V₀ eE eV ω hsub)}).ncard =
        b * (Finset.univ.filter fun f : KLeftRegularConfig E₀.card V₀.card k ↦
          IsFullTwoCore f ∧ P f).card := by
  let eE : E₀ ≃ Fin E₀.card := Fintype.equivFinOfCardEq (Fintype.card_coe E₀)
  let eV : V₀ ≃ Fin V₀.card := Fintype.equivFinOfCardEq (Fintype.card_coe V₀)
  have h1 := ncard_twoCore_and_pred (k := k) E₀ V₀ eE eV (fun _ ↦ True) (fun _ _ _ ↦ Iff.rfl)
  have h2 := ncard_twoCore_and_pred (k := k) E₀ V₀ eE eV P hP
  have hset : {ω : KLeftRegularConfig m n k | twoCoreLeft ω = E₀ ∧ twoCoreRight ω = V₀} =
      {ω : KLeftRegularConfig m n k | twoCoreLeft ω = E₀ ∧ twoCoreRight ω = V₀ ∧
        ∃ (eE' : E₀ ≃ Fin E₀.card) (eV' : V₀ ≃ Fin V₀.card)
          (_ : ∀ u ∈ E₀, (ω u).val ⊆ V₀), True} := by
    ext ω; simp only [Set.mem_ofPred_eq]
    exact ⟨fun ⟨hL, hR⟩ ↦ ⟨hL, hR, eE, eV,
        hL ▸ hR ▸ ((isTwoCorePair_iff _ _ _).mp (isTwoCorePair_twoCore ω)).1, trivial⟩,
      fun ⟨hL, hR, _⟩ ↦ ⟨hL, hR⟩⟩
  have hf : (Finset.univ.filter fun f : KLeftRegularConfig E₀.card V₀.card k ↦
      IsFullTwoCore f ∧ True) =
      Finset.univ.filter fun f : KLeftRegularConfig E₀.card V₀.card k ↦ IsFullTwoCore f := by
    ext f; simp
  rw [← hset, hf] at h1
  exact ⟨_, h1, h2⟩

/-- Exact conditional uniformity of the 2-core for an arbitrary relabeling-invariant predicate
`P`: conditioned on `twoCoreLeft ω = E₀` and `twoCoreRight ω = V₀`, the restriction of `ω` to
`(E₀, V₀)` is uniformly distributed over all full 2-core configurations on
`(E₀.card, V₀.card)`. -/
theorem kLeftRegularMeasure_twoCore_eq_and_event
    {m n k : ℕ} (hkn : k ≤ n) (E₀ : Finset (Fin m)) (V₀ : Finset (Fin n))
    (P : KLeftRegularConfig E₀.card V₀.card k → Prop) (hP : IsRelabelingInvariant P)
    [DecidablePred P] :
    (kLeftRegularMeasure m n k hkn).real
      {ω | twoCoreLeft ω = E₀ ∧ twoCoreRight ω = V₀ ∧
        ∃ (eE : E₀ ≃ Fin E₀.card) (eV : V₀ ≃ Fin V₀.card)
          (hsub : ∀ u ∈ E₀, (ω u).val ⊆ V₀),
          P (restrictConfig E₀ V₀ eE eV ω hsub)} *
      ((Finset.univ.filter fun f : KLeftRegularConfig E₀.card V₀.card k ↦
        IsFullTwoCore f).card : ℝ) =
    (kLeftRegularMeasure m n k hkn).real
      {ω | twoCoreLeft ω = E₀ ∧ twoCoreRight ω = V₀} *
      ((Finset.univ.filter fun f : KLeftRegularConfig E₀.card V₀.card k ↦
        IsFullTwoCore f ∧ P f).card : ℝ) := by
  rw [kLeftRegularMeasure_real_apply_ncard, kLeftRegularMeasure_real_apply_ncard]
  obtain ⟨b, hA, hAgood⟩ := exists_factor_twoCore_and_event (k := k) E₀ V₀ P hP
  rw [hAgood, hA]
  push_cast
  ring

/-- Inequality form of exact conditional uniformity for an arbitrary relabeling-invariant
predicate `P`. -/
theorem kLeftRegularMeasure_twoCore_eq_and_event_le
    {m n k : ℕ} (hkn : k ≤ n) (E₀ : Finset (Fin m)) (V₀ : Finset (Fin n))
    (P : KLeftRegularConfig E₀.card V₀.card k → Prop) (hP : IsRelabelingInvariant P)
    [DecidablePred P] :
    (kLeftRegularMeasure m n k hkn).real
      {ω | twoCoreLeft ω = E₀ ∧ twoCoreRight ω = V₀ ∧
        ∃ (eE : E₀ ≃ Fin E₀.card) (eV : V₀ ≃ Fin V₀.card)
          (hsub : ∀ u ∈ E₀, (ω u).val ⊆ V₀),
          P (restrictConfig E₀ V₀ eE eV ω hsub)} *
      ((Finset.univ.filter fun f : KLeftRegularConfig E₀.card V₀.card k ↦
        IsFullTwoCore f).card : ℝ) ≤
    (kLeftRegularMeasure m n k hkn).real
      {ω | twoCoreLeft ω = E₀ ∧ twoCoreRight ω = V₀} *
      ((Finset.univ.filter fun f : KLeftRegularConfig E₀.card V₀.card k ↦
        IsFullTwoCore f ∧ P f).card : ℝ) :=
  le_of_eq (kLeftRegularMeasure_twoCore_eq_and_event hkn E₀ V₀ P hP)

/-- General summed conditional-uniformity bound over 2-core sizes satisfying a predicate `Q`:
if `P e v` is relabeling-invariant for all `(e, v)` and at most a `p`-fraction of full 2-core
configurations on `(e, v)` satisfy `P e v` whenever `Q e v`, then the probability that `ω` has
2-core sizes satisfying `Q` and satisfies `P` on its 2-core is at most `p`. -/
theorem kLeftRegularMeasure_twoCore_event_sum_le
    {m n k : ℕ} (hkn : k ≤ n) (Q : ℕ → ℕ → Prop)
    (P : ∀ e v : ℕ, KLeftRegularConfig e v k → Prop)
    (hP : ∀ e v : ℕ, IsRelabelingInvariant (P e v))
    [∀ e v : ℕ, DecidablePred (P e v)]
    (p : ℝ) (hp : 0 ≤ p)
    (hbound : ∀ e v : ℕ, Q e v →
      ((Finset.univ.filter fun f : KLeftRegularConfig e v k ↦
        IsFullTwoCore f ∧ P e v f).card : ℝ) ≤
      p * ((Finset.univ.filter fun f : KLeftRegularConfig e v k ↦
        IsFullTwoCore f).card : ℝ)) :
    (kLeftRegularMeasure m n k hkn).real
      {ω | Q (twoCoreLeft ω).card (twoCoreRight ω).card ∧
        SatisfiesOnTwoCore P ω} ≤ p := by
  classical
  let μ := kLeftRegularMeasure m n k hkn
  let pairs : Finset (Finset (Fin m) × Finset (Fin n)) :=
    Finset.univ.filter fun q ↦ Q q.1.card q.2.card
  let Agood : Finset (Fin m) × Finset (Fin n) → Set (KLeftRegularConfig m n k) := fun q ↦
    {ω | twoCoreLeft ω = q.1 ∧ twoCoreRight ω = q.2 ∧
      ∃ (eE : q.1 ≃ Fin q.1.card) (eV : q.2 ≃ Fin q.2.card)
        (hsub : ∀ u ∈ q.1, (ω u).val ⊆ q.2),
        P q.1.card q.2.card (restrictConfig q.1 q.2 eE eV ω hsub)}
  let A : Finset (Fin m) × Finset (Fin n) → Set (KLeftRegularConfig m n k) := fun q ↦
    {ω | twoCoreLeft ω = q.1 ∧ twoCoreRight ω = q.2}
  have hsub_ev : {ω : KLeftRegularConfig m n k |
      Q (twoCoreLeft ω).card (twoCoreRight ω).card ∧
      SatisfiesOnTwoCore P ω} ⊆ ⋃ q ∈ pairs, Agood q := fun ω ⟨hQ, eE, eV, hPω⟩ ↦
    Set.mem_biUnion (x := (twoCoreLeft ω, twoCoreRight ω))
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hQ⟩)
      ⟨rfl, rfl, eE, eV, ((isTwoCorePair_iff _ _ _).mp (isTwoCorePair_twoCore ω)).1, hPω⟩
  have hpair_le : ∀ q ∈ pairs, μ.real (Agood q) ≤ p * μ.real (A q) := by
    intro ⟨E₀, V₀⟩ hq
    have hQ : Q E₀.card V₀.card := (Finset.mem_filter.mp hq).2
    let Fc : ℕ := (Finset.univ.filter fun f : KLeftRegularConfig E₀.card V₀.card k ↦
      IsFullTwoCore f).card
    by_cases hFc : Fc = 0
    · have hAempty : Agood (E₀, V₀) = ∅ := by
        ext ω; simp only [Set.mem_empty_iff_false, iff_false]; intro hmem
        obtain ⟨b, hAcard, _⟩ := exists_factor_twoCore_and_event (k := k) E₀ V₀
          (P E₀.card V₀.card) (hP E₀.card V₀.card)
        have hpos : 0 < ({ω' : KLeftRegularConfig m n k |
            twoCoreLeft ω' = E₀ ∧ twoCoreRight ω' = V₀}).ncard :=
          (Set.ncard_pos (Set.toFinite _)).mpr ⟨ω, hmem.1, hmem.2.1⟩
        dsimp only [Fc] at hFc; rw [hAcard, hFc, mul_zero] at hpos; omega
      rw [hAempty, measureReal_empty]; exact mul_nonneg hp measureReal_nonneg
    · have hFc_pos : (0 : ℝ) < (Fc : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hFc)
      have heq := kLeftRegularMeasure_twoCore_eq_and_event hkn E₀ V₀
        (P E₀.card V₀.card) (hP E₀.card V₀.card)
      have hmul : μ.real (Agood (E₀, V₀)) * (Fc : ℝ) ≤ (p * μ.real (A (E₀, V₀))) * (Fc : ℝ) := by
        calc μ.real (Agood (E₀, V₀)) * (Fc : ℝ)
            = μ.real (A (E₀, V₀)) * ((Finset.univ.filter fun f : KLeftRegularConfig
                E₀.card V₀.card k ↦ IsFullTwoCore f ∧ P E₀.card V₀.card f).card : ℝ) := heq
          _ ≤ μ.real (A (E₀, V₀)) * (p * (Fc : ℝ)) :=
              mul_le_mul_of_nonneg_left (hbound E₀.card V₀.card hQ) measureReal_nonneg
          _ = (p * μ.real (A (E₀, V₀))) * (Fc : ℝ) := by ring
      exact le_of_mul_le_mul_right hmul hFc_pos
  have hdisj : Set.PairwiseDisjoint (pairs : Set (Finset (Fin m) × Finset (Fin n))) A := by
    intro q₁ _ q₂ _ hne
    change Disjoint (A q₁) (A q₂)
    rw [Set.disjoint_left]
    intro ω h₁ h₂
    exact hne (Prod.ext (h₁.1.symm.trans h₂.1) (h₁.2.symm.trans h₂.2))
  calc μ.real {ω | Q (twoCoreLeft ω).card (twoCoreRight ω).card ∧ SatisfiesOnTwoCore P ω}
      ≤ μ.real (⋃ q ∈ pairs, Agood q) := measureReal_mono hsub_ev (measure_ne_top μ _)
    _ ≤ ∑ q ∈ pairs, μ.real (Agood q) := measureReal_biUnion_finset_le pairs Agood
    _ ≤ ∑ q ∈ pairs, p * μ.real (A q) := Finset.sum_le_sum hpair_le
    _ = p * ∑ q ∈ pairs, μ.real (A q) := (Finset.mul_sum pairs _ p).symm
    _ = p * μ.real (⋃ q ∈ pairs, A q) := by
        rw [measureReal_biUnion_finset hdisj (fun q _ ↦ (A q).toFinite.measurableSet)]
    _ ≤ p * μ.real Set.univ :=
        mul_le_mul_of_nonneg_left (measureReal_mono (Set.subset_univ _) (measure_ne_top μ _)) hp
    _ = p := by simp [μ]

private theorem violator_iff_of_equiv {m n e v k : ℕ}
    {E₀ : Finset (Fin m)} {V₀ : Finset (Fin n)}
    (eE : E₀ ≃ Fin e) (eV : V₀ ≃ Fin v)
    (ω : KLeftRegularConfig m n k) (f : KLeftRegularConfig e v k)
    (hsub : ∀ u ∈ E₀, (ω u).val ⊆ V₀)
    (hmem : ∀ (u : E₀) (j : V₀), j.val ∈ (ω u.val).val ↔ eV j ∈ (f (eE u)).val)
    (s_min : ℕ) :
    HasLargeMinHallViolator s_min f ↔
      ∃ S ⊆ E₀, let T := S.biUnion fun u ↦ (ω u).val
        s_min ≤ S.card ∧ T.card + 1 = S.card ∧
        (∀ w ∈ T, 2 ≤ (S.filter fun u ↦ w ∈ (ω u).val).card) ∧
        (∀ w ∈ V₀ \ T, 2 ≤ ((E₀ \ S).filter fun u ↦ w ∈ (ω u).val).card) := by
  let embE : Fin e ↪ Fin m :=
    ⟨fun i ↦ (eE.symm i).val, fun _ _ h ↦ eE.symm.injective (Subtype.ext h)⟩
  let embV : Fin v ↪ Fin n :=
    ⟨fun j ↦ (eV.symm j).val, fun _ _ h ↦ eV.symm.injective (Subtype.ext h)⟩
  have hembE : ∀ i, embE i = (eE.symm i).val := fun _ ↦ rfl
  have hembV : ∀ j, embV j = (eV.symm j).val := fun _ ↦ rfl
  have hmem_emb : ∀ (i : Fin e) (j : Fin v), embV j ∈ (ω (embE i)).val ↔ j ∈ (f i).val :=
    fun i j ↦ by
      simpa only [hembE, hembV, Equiv.apply_symm_apply] using hmem (eE.symm i) (eV.symm j)
  have hT_map : ∀ Sf : Finset (Fin e),
      (Sf.map embE).biUnion (fun u ↦ (ω u).val) =
        (Sf.biUnion fun i ↦ (f i).val).map embV := fun Sf ↦ by
    ext w; simp only [Finset.mem_biUnion, Finset.mem_map]
    constructor
    · rintro ⟨u, ⟨i, hi, rfl⟩, hwu⟩
      have hw : w ∈ V₀ := hsub (embE i) (eE.symm i).property hwu
      have hj : eV ⟨w, hw⟩ ∈ (f i).val := by
        simpa only [Equiv.apply_symm_apply] using (hmem (eE.symm i) ⟨w, hw⟩).mp hwu
      exact ⟨eV ⟨w, hw⟩, ⟨i, hi, hj⟩, by simp only [hembV, Equiv.symm_apply_apply]⟩
    · rintro ⟨j, ⟨i, hi, hj⟩, rfl⟩
      exact ⟨embE i, ⟨i, hi, rfl⟩, (hmem_emb i j).mpr hj⟩
  have hdeg1 : ∀ (Sf : Finset (Fin e)) (j : Fin v),
      ((Sf.map embE).filter fun u ↦ embV j ∈ (ω u).val).card =
        (Sf.filter fun i ↦ j ∈ (f i).val).card := fun Sf j ↦
    (Finset.card_bij (fun i _ ↦ embE i)
      (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_map_of_mem _ (Finset.mem_filter.mp hi).1,
        (hmem_emb i j).mpr (Finset.mem_filter.mp hi).2⟩)
      (fun _ _ _ _ h ↦ embE.injective h)
      (fun u hu ↦ by
        obtain ⟨huM, hwu⟩ := Finset.mem_filter.mp hu
        obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp huM
        exact ⟨i, Finset.mem_filter.mpr ⟨hi, (hmem_emb i j).mp hwu⟩, rfl⟩)).symm
  have hdeg2 : ∀ (Sf : Finset (Fin e)) (j : Fin v),
      ((E₀ \ Sf.map embE).filter fun u ↦ embV j ∈ (ω u).val).card =
        ((Finset.univ \ Sf).filter fun i ↦ j ∈ (f i).val).card := fun Sf j ↦
    (Finset.card_bij (fun i _ ↦ embE i)
      (fun i hi ↦ by
        obtain ⟨hiNot, hj⟩ := Finset.mem_filter.mp hi
        refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨(eE.symm i).property, fun hmem' ↦ ?_⟩,
          (hmem_emb i j).mpr hj⟩
        obtain ⟨i', hi', heq⟩ := Finset.mem_map.mp hmem'
        exact (Finset.mem_sdiff.mp hiNot).2 (embE.injective heq ▸ hi'))
      (fun _ _ _ _ h ↦ embE.injective h)
      (fun u hu ↦ by
        obtain ⟨huS, hwu⟩ := Finset.mem_filter.mp hu
        obtain ⟨huE, huNot⟩ := Finset.mem_sdiff.mp huS
        refine ⟨eE ⟨u, huE⟩, Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
          fun hmem' ↦ huNot (Finset.mem_map.mpr ⟨eE ⟨u, huE⟩, hmem',
            by simp only [hembE, Equiv.symm_apply_apply]⟩)⟩, ?_⟩,
          by simp only [hembE, Equiv.symm_apply_apply]⟩
        exact (hmem_emb (eE ⟨u, huE⟩) j).mp
          (by simpa only [hembE, Equiv.symm_apply_apply] using hwu))).symm
  constructor
  · rintro ⟨Sf, hsmin, hTcard, hdegT, hdegRem⟩
    have hSsub : Sf.map embE ⊆ E₀ := fun u hu ↦ by
      rcases Finset.mem_map.mp hu with ⟨i, _, rfl⟩; exact (eE.symm i).property
    have hSc : (Sf.map embE).card = Sf.card := Finset.card_map _
    have hTc : ((Sf.map embE).biUnion fun u ↦ (ω u).val).card =
        (Sf.biUnion fun i ↦ (f i).val).card := by rw [hT_map Sf, Finset.card_map]
    refine ⟨Sf.map embE, hSsub, by omega, by omega, ?_, ?_⟩
    · intro w hw; rw [hT_map Sf] at hw; rcases Finset.mem_map.mp hw with ⟨j, hj, rfl⟩
      rw [hdeg1 Sf j]; exact hdegT j hj
    · intro w hw; have hwV : w ∈ V₀ := (Finset.mem_sdiff.mp hw).1
      let j : Fin v := eV ⟨w, hwV⟩
      have hwEq : embV j = w := by simp only [hembV, j, Equiv.symm_apply_apply]
      rw [← hwEq, hdeg2 Sf j]
      exact hdegRem j (Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, fun hj ↦
        (Finset.mem_sdiff.mp hw).2 (by rw [hT_map Sf, ← hwEq]; exact Finset.mem_map_of_mem _ hj)⟩)
  · rintro ⟨S, hSsub, hsmin, hTcard, hdegT, hdegRem⟩
    let Sf : Finset (Fin e) := Finset.univ.filter fun i ↦ embE i ∈ S
    have hSeq : S = Sf.map embE := by
      ext u; simp only [Sf, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun hu ↦ ⟨eE ⟨u, hSsub hu⟩, by simpa only [hembE, Equiv.symm_apply_apply] using hu,
        by simp only [hembE, Equiv.symm_apply_apply]⟩, fun ⟨i, hi, h⟩ ↦ h ▸ hi⟩
    have hSc : S.card = Sf.card := by rw [hSeq, Finset.card_map]
    have hTc : (S.biUnion fun u ↦ (ω u).val).card = (Sf.biUnion fun i ↦ (f i).val).card := by
      rw [hSeq, hT_map Sf, Finset.card_map]
    refine ⟨Sf, by omega, by omega, ?_, ?_⟩
    · intro j hj; rw [← hdeg1 Sf j, ← hSeq]
      exact hdegT (embV j) (by rw [hSeq, hT_map Sf]; exact Finset.mem_map_of_mem embV hj)
    · intro j hj; rw [← hdeg2 Sf j, ← hSeq]
      refine hdegRem (embV j) (Finset.mem_sdiff.mpr ⟨(eV.symm j).property, ?_⟩)
      rw [hSeq, hT_map Sf, Finset.mem_map']; exact (Finset.mem_sdiff.mp hj).2

/-- Having a large minimal Hall violator is invariant under vertex relabelings. -/
theorem isRelabelingInvariant_hasLargeMinHallViolator {e v k : ℕ} (s_min : ℕ) :
    IsRelabelingInvariant (fun f : KLeftRegularConfig e v k ↦ HasLargeMinHallViolator s_min f) := by
  intro σE σV f
  let eE : (Finset.univ : Finset (Fin e)) ≃ Fin e :=
    ⟨fun u ↦ σE u.val, fun i ↦ ⟨σE.symm i, Finset.mem_univ _⟩,
      fun u ↦ Subtype.ext (σE.symm_apply_apply u.val), fun i ↦ σE.apply_symm_apply i⟩
  let eV : (Finset.univ : Finset (Fin v)) ≃ Fin v :=
    ⟨fun j ↦ σV j.val, fun j ↦ ⟨σV.symm j, Finset.mem_univ _⟩,
      fun j ↦ Subtype.ext (σV.symm_apply_apply j.val), fun j ↦ σV.apply_symm_apply j⟩
  dsimp only
  rw [violator_iff_of_equiv eE eV f (relabelConfig σE σV f) (fun _ _ ↦ Finset.subset_univ _)
    (fun u j ↦ by
      simp only [eE, eV, Equiv.coe_fn_mk, mem_relabelConfig_val, Equiv.symm_apply_apply])]
  simp only [Finset.subset_univ, true_and, hasLargeMinHallViolator_iff]

private theorem restrictConfig_hasLargeMinHallViolator_iff {m n k : ℕ}
    (E₀ : Finset (Fin m)) (V₀ : Finset (Fin n))
    (eE : E₀ ≃ Fin E₀.card) (eV : V₀ ≃ Fin V₀.card)
    (ω : KLeftRegularConfig m n k) (hsub : ∀ u ∈ E₀, (ω u).val ⊆ V₀) (s_min : ℕ) :
    HasLargeMinHallViolator s_min (restrictConfig E₀ V₀ eE eV ω hsub) ↔
      ∃ S ⊆ E₀, let T := S.biUnion fun u ↦ (ω u).val
        s_min ≤ S.card ∧ T.card + 1 = S.card ∧
        (∀ v ∈ T, 2 ≤ (S.filter fun u ↦ v ∈ (ω u).val).card) ∧
        (∀ v ∈ V₀ \ T, 2 ≤ ((E₀ \ S).filter fun u ↦ v ∈ (ω u).val).card) :=
  violator_iff_of_equiv eE eV ω (restrictConfig E₀ V₀ eE eV ω hsub) hsub
    (fun u j ↦ by simp only [mem_restrictConfig_val, Equiv.symm_apply_apply]) s_min

/-- Exact conditional uniformity of the 2-core specialized to large minimal Hall violators:
conditioned on `twoCoreLeft ω = E₀` and `twoCoreRight ω = V₀`, the probability that the 2-core
admits a minimal Hall violator of size at least `s_min` matches the fraction of full 2-core
configurations on `(E₀.card, V₀.card)` satisfying `HasLargeMinHallViolator s_min`. -/
theorem kLeftRegularMeasure_twoCore_eq_and_violator
    {m n k : ℕ} (hkn : k ≤ n) (E₀ : Finset (Fin m)) (V₀ : Finset (Fin n)) (s_min : ℕ) :
    (kLeftRegularMeasure m n k hkn).real
      {ω | twoCoreLeft ω = E₀ ∧ twoCoreRight ω = V₀ ∧
        ∃ S ⊆ E₀, let T := S.biUnion fun u ↦ (ω u).val
          s_min ≤ S.card ∧ T.card + 1 = S.card ∧
          (∀ v ∈ T, 2 ≤ (S.filter fun u ↦ v ∈ (ω u).val).card) ∧
          (∀ v ∈ V₀ \ T, 2 ≤ ((E₀ \ S).filter fun u ↦ v ∈ (ω u).val).card)} *
      ((Finset.univ.filter fun f : KLeftRegularConfig E₀.card V₀.card k ↦
        IsFullTwoCore f).card : ℝ) =
    (kLeftRegularMeasure m n k hkn).real
      {ω | twoCoreLeft ω = E₀ ∧ twoCoreRight ω = V₀} *
      ((Finset.univ.filter fun f : KLeftRegularConfig E₀.card V₀.card k ↦
        IsFullTwoCore f ∧ HasLargeMinHallViolator s_min f).card : ℝ) := by
  have hset : {ω : KLeftRegularConfig m n k | twoCoreLeft ω = E₀ ∧ twoCoreRight ω = V₀ ∧
      ∃ S ⊆ E₀, let T := S.biUnion fun u ↦ (ω u).val
        s_min ≤ S.card ∧ T.card + 1 = S.card ∧
        (∀ v ∈ T, 2 ≤ (S.filter fun u ↦ v ∈ (ω u).val).card) ∧
        (∀ v ∈ V₀ \ T, 2 ≤ ((E₀ \ S).filter fun u ↦ v ∈ (ω u).val).card)} =
      {ω : KLeftRegularConfig m n k | twoCoreLeft ω = E₀ ∧ twoCoreRight ω = V₀ ∧
        ∃ (eE : E₀ ≃ Fin E₀.card) (eV : V₀ ≃ Fin V₀.card)
          (hsub : ∀ u ∈ E₀, (ω u).val ⊆ V₀),
          HasLargeMinHallViolator s_min (restrictConfig E₀ V₀ eE eV ω hsub)} := by
    ext ω; simp only [Set.mem_ofPred_eq]
    refine and_congr_right fun hL ↦ and_congr_right fun hR ↦ ⟨fun hviol ↦ ?_, ?_⟩
    · have hsub : ∀ u ∈ E₀, (ω u).val ⊆ V₀ :=
        hL ▸ hR ▸ ((isTwoCorePair_iff _ _ _).mp (isTwoCorePair_twoCore ω)).1
      let eE : E₀ ≃ Fin E₀.card := Fintype.equivFinOfCardEq (Fintype.card_coe E₀)
      let eV : V₀ ≃ Fin V₀.card := Fintype.equivFinOfCardEq (Fintype.card_coe V₀)
      exact ⟨eE, eV, hsub,
        (restrictConfig_hasLargeMinHallViolator_iff E₀ V₀ eE eV ω hsub s_min).mpr hviol⟩
    · rintro ⟨eE, eV, hsub, hviol⟩
      exact (restrictConfig_hasLargeMinHallViolator_iff E₀ V₀ eE eV ω hsub s_min).mp hviol
  rw [hset]
  exact kLeftRegularMeasure_twoCore_eq_and_event hkn E₀ V₀
    (fun f ↦ HasLargeMinHallViolator s_min f) (isRelabelingInvariant_hasLargeMinHallViolator s_min)

/-- Inequality form of exact conditional uniformity for the 2-core with a large minimal Hall
violator. -/
theorem kLeftRegularMeasure_twoCore_eq_and_violator_le
    {m n k : ℕ} (hkn : k ≤ n) (E₀ : Finset (Fin m)) (V₀ : Finset (Fin n)) (s_min : ℕ) :
    (kLeftRegularMeasure m n k hkn).real
      {ω | twoCoreLeft ω = E₀ ∧ twoCoreRight ω = V₀ ∧
        ∃ S ⊆ E₀, let T := S.biUnion fun u ↦ (ω u).val
          s_min ≤ S.card ∧ T.card + 1 = S.card ∧
          (∀ v ∈ T, 2 ≤ (S.filter fun u ↦ v ∈ (ω u).val).card) ∧
          (∀ v ∈ V₀ \ T, 2 ≤ ((E₀ \ S).filter fun u ↦ v ∈ (ω u).val).card)} *
      ((Finset.univ.filter fun f : KLeftRegularConfig E₀.card V₀.card k ↦
        IsFullTwoCore f).card : ℝ) ≤
    (kLeftRegularMeasure m n k hkn).real
      {ω | twoCoreLeft ω = E₀ ∧ twoCoreRight ω = V₀} *
      ((Finset.univ.filter fun f : KLeftRegularConfig E₀.card V₀.card k ↦
        IsFullTwoCore f ∧ HasLargeMinHallViolator s_min f).card : ℝ) :=
  le_of_eq (kLeftRegularMeasure_twoCore_eq_and_violator hkn E₀ V₀ s_min)

/-- Summed conditional-uniformity bound over 2-core sizes satisfying a predicate `Q`: if for every
`(e, v)` with `Q e v`, at most a `p`-fraction of full 2-core configurations on `(e, v)` admit a
large minimal Hall violator of size `≥ s_min`, then the probability that `ω` has 2-core sizes
satisfying `Q`, no left-perfect matching, and no Hall violator smaller than `s_min` is at most
`p`. -/
theorem kLeftRegularMeasure_twoCore_violator_sum_le
    {m n k : ℕ} (hkn : k ≤ n) (Q : ℕ → ℕ → Prop) (s_min : ℕ)
    (p : ℝ) (hp : 0 ≤ p)
    (hbound : ∀ e v : ℕ, Q e v →
      ((Finset.univ.filter fun f : KLeftRegularConfig e v k ↦
        IsFullTwoCore f ∧ HasLargeMinHallViolator s_min f).card : ℝ) ≤
      p * ((Finset.univ.filter fun f : KLeftRegularConfig e v k ↦
        IsFullTwoCore f).card : ℝ)) :
    (kLeftRegularMeasure m n k hkn).real
      {ω | Q (twoCoreLeft ω).card (twoCoreRight ω).card ∧
        ¬ ω.toGraph.HasLeftPerfectMatching ∧
        (∀ S : Finset (Fin m), (S.biUnion fun u ↦ (ω u).val).card < S.card →
          s_min ≤ S.card)} ≤ p := by
  let P : ∀ e v : ℕ, KLeftRegularConfig e v k → Prop := fun _ _ f ↦ HasLargeMinHallViolator s_min f
  have hsub : {ω : KLeftRegularConfig m n k | Q (twoCoreLeft ω).card (twoCoreRight ω).card ∧
      ¬ ω.toGraph.HasLeftPerfectMatching ∧
      (∀ S : Finset (Fin m), (S.biUnion fun u ↦ (ω u).val).card < S.card → s_min ≤ S.card)} ⊆
      {ω : KLeftRegularConfig m n k |
        Q (twoCoreLeft ω).card (twoCoreRight ω).card ∧ SatisfiesOnTwoCore P ω} := by
    intro ω ⟨hQ, hno, hsmall⟩
    obtain ⟨S, hSsub, _, hTcard, _, hdegT, hdegRem⟩ := exists_minimal_hall_violator_twoCore ω hno
    let eE : twoCoreLeft ω ≃ Fin (twoCoreLeft ω).card :=
      Fintype.equivFinOfCardEq (Fintype.card_coe (twoCoreLeft ω))
    let eV : twoCoreRight ω ≃ Fin (twoCoreRight ω).card :=
      Fintype.equivFinOfCardEq (Fintype.card_coe (twoCoreRight ω))
    exact ⟨hQ, eE, eV, (restrictConfig_hasLargeMinHallViolator_iff (twoCoreLeft ω)
      (twoCoreRight ω) eE eV ω ((isTwoCorePair_iff _ _ _).mp (isTwoCorePair_twoCore ω)).1
      s_min).mpr ⟨S, hSsub, hsmall S (by omega), hTcard, hdegT, hdegRem⟩⟩
  exact (measureReal_mono hsub (measure_ne_top (kLeftRegularMeasure m n k hkn) _)).trans
    (kLeftRegularMeasure_twoCore_event_sum_le hkn Q P
      (fun _ _ ↦ isRelabelingInvariant_hasLargeMinHallViolator s_min) p hp hbound)

end ConditionalUniformity

/-! ### 4. Multigraph 2-core and simple-to-tuple transfer -/

section TupleTwoCore

/-- The multigraph right-degree of `v : Fin n` from left vertex set `E : Finset (Fin m)` under
the ordered-tuple configuration `g : Fin m → Fin k → Fin n`. -/
def tupleDeg {m n k : ℕ} (g : Fin m → Fin k → Fin n) (E : Finset (Fin m)) (v : Fin n) : ℕ :=
  E.sum fun u ↦ (Finset.univ.filter fun r : Fin k ↦ g u r = v).card

/-- Definitional unfolding of `PaperLib.Combinatorics.RandomBipartite.tupleDeg`. -/
theorem tupleDeg_def {m n k : ℕ} (g : Fin m → Fin k → Fin n) (E : Finset (Fin m)) (v : Fin n) :
    tupleDeg g E v = E.sum fun u ↦ (Finset.univ.filter fun r : Fin k ↦ g u r = v).card := by
  unfold tupleDeg; rfl

/-- A pair `(E, V)` is a *multigraph 2-core pair* for `g : Fin m → Fin k → Fin n` if every
`u ∈ E` maps all `k` stubs into `V` and every `v ∈ V` receives at least `2` stubs from `E`. -/
def IsTupleTwoCorePair {m n k : ℕ} (g : Fin m → Fin k → Fin n) (E : Finset (Fin m))
    (V : Finset (Fin n)) : Prop :=
  (∀ u ∈ E, ∀ r : Fin k, g u r ∈ V) ∧ (∀ v ∈ V, 2 ≤ tupleDeg g E v)

/-- Logical characterization of `PaperLib.Combinatorics.RandomBipartite.IsTupleTwoCorePair`. -/
@[grind =]
theorem isTupleTwoCorePair_iff {m n k : ℕ} (g : Fin m → Fin k → Fin n) (E : Finset (Fin m))
    (V : Finset (Fin n)) :
    IsTupleTwoCorePair g E V ↔
      (∀ u ∈ E, ∀ r : Fin k, g u r ∈ V) ∧ (∀ v ∈ V, 2 ≤ tupleDeg g E v) :=
  Iff.rfl

/-- Computable decidability of `PaperLib.Combinatorics.RandomBipartite.IsTupleTwoCorePair`. -/
instance instDecidableIsTupleTwoCorePair {m n k : ℕ} (g : Fin m → Fin k → Fin n)
    (E : Finset (Fin m)) (V : Finset (Fin n)) : Decidable (IsTupleTwoCorePair g E V) :=
  inferInstanceAs
    (Decidable ((∀ u ∈ E, ∀ r : Fin k, g u r ∈ V) ∧ (∀ v ∈ V, 2 ≤ tupleDeg g E v)))

/-- The empty pair `(∅, ∅)` is always a valid multigraph 2-core pair. -/
theorem isTupleTwoCorePair_empty {m n k : ℕ} (g : Fin m → Fin k → Fin n) :
    IsTupleTwoCorePair g ∅ ∅ :=
  ⟨fun _ h _ ↦ (Finset.notMem_empty _ h).elim, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩

/-- Multigraph 2-core pairs are closed under componentwise union. -/
theorem IsTupleTwoCorePair.union {m n k : ℕ} {g : Fin m → Fin k → Fin n}
    {E₁ E₂ : Finset (Fin m)} {V₁ V₂ : Finset (Fin n)}
    (h₁ : IsTupleTwoCorePair g E₁ V₁) (h₂ : IsTupleTwoCorePair g E₂ V₂) :
    IsTupleTwoCorePair g (E₁ ∪ E₂) (V₁ ∪ V₂) := by
  refine ⟨fun u hu r ↦ ?_, fun v hv ↦ ?_⟩
  · rcases Finset.mem_union.mp hu with h | h
    · exact Finset.mem_union_left V₂ (h₁.1 u h r)
    · exact Finset.mem_union_right V₁ (h₂.1 u h r)
  · rcases Finset.mem_union.mp hv with h | h
    · exact (h₁.2 v h).trans (Finset.sum_le_sum_of_subset Finset.subset_union_left)
    · exact (h₂.2 v h).trans (Finset.sum_le_sum_of_subset Finset.subset_union_right)

/-- The left vertex set of the maximal multigraph 2-core of `g : Fin m → Fin k → Fin n`. -/
def tupleTwoCoreLeft {m n k : ℕ} (g : Fin m → Fin k → Fin n) : Finset (Fin m) :=
  (Finset.univ.filter fun p : Finset (Fin m) × Finset (Fin n) ↦
    IsTupleTwoCorePair g p.1 p.2).biUnion Prod.fst

/-- The right vertex set of the maximal multigraph 2-core of `g : Fin m → Fin k → Fin n`. -/
def tupleTwoCoreRight {m n k : ℕ} (g : Fin m → Fin k → Fin n) : Finset (Fin n) :=
  (Finset.univ.filter fun p : Finset (Fin m) × Finset (Fin n) ↦
    IsTupleTwoCorePair g p.1 p.2).biUnion Prod.snd

/-- Definitional unfolding of `PaperLib.Combinatorics.RandomBipartite.tupleTwoCoreLeft`. -/
theorem tupleTwoCoreLeft_def {m n k : ℕ} (g : Fin m → Fin k → Fin n) :
    tupleTwoCoreLeft g =
      (Finset.univ.filter fun p : Finset (Fin m) × Finset (Fin n) ↦
        IsTupleTwoCorePair g p.1 p.2).biUnion Prod.fst := by
  unfold tupleTwoCoreLeft; rfl

/-- Definitional unfolding of `PaperLib.Combinatorics.RandomBipartite.tupleTwoCoreRight`. -/
theorem tupleTwoCoreRight_def {m n k : ℕ} (g : Fin m → Fin k → Fin n) :
    tupleTwoCoreRight g =
      (Finset.univ.filter fun p : Finset (Fin m) × Finset (Fin n) ↦
        IsTupleTwoCorePair g p.1 p.2).biUnion Prod.snd := by
  unfold tupleTwoCoreRight; rfl

/-- Every multigraph 2-core pair `(E, V)` has `E ⊆ tupleTwoCoreLeft g`. -/
theorem subset_tupleTwoCoreLeft {m n k : ℕ} {g : Fin m → Fin k → Fin n}
    {E : Finset (Fin m)} {V : Finset (Fin n)} (h : IsTupleTwoCorePair g E V) :
    E ⊆ tupleTwoCoreLeft g := fun u hu ↦ by
  rw [tupleTwoCoreLeft_def, Finset.mem_biUnion]
  exact ⟨(E, V), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, hu⟩

/-- Every multigraph 2-core pair `(E, V)` has `V ⊆ tupleTwoCoreRight g`. -/
theorem subset_tupleTwoCoreRight {m n k : ℕ} {g : Fin m → Fin k → Fin n}
    {E : Finset (Fin m)} {V : Finset (Fin n)} (h : IsTupleTwoCorePair g E V) :
    V ⊆ tupleTwoCoreRight g := fun v hv ↦ by
  rw [tupleTwoCoreRight_def, Finset.mem_biUnion]
  exact ⟨(E, V), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, hv⟩

/-- The pair `(tupleTwoCoreLeft g, tupleTwoCoreRight g)` is itself a valid multigraph 2-core
pair. -/
theorem isTupleTwoCorePair_twoCore {m n k : ℕ} (g : Fin m → Fin k → Fin n) :
    IsTupleTwoCorePair g (tupleTwoCoreLeft g) (tupleTwoCoreRight g) := by
  refine ⟨fun u hu r ↦ ?_, fun v hv ↦ ?_⟩
  · rw [tupleTwoCoreLeft_def, Finset.mem_biUnion] at hu; obtain ⟨⟨E, V⟩, hEV, huE⟩ := hu
    have hpair : IsTupleTwoCorePair g E V := (Finset.mem_filter.mp hEV).2
    exact subset_tupleTwoCoreRight hpair (hpair.1 u huE r)
  · rw [tupleTwoCoreRight_def, Finset.mem_biUnion] at hv; obtain ⟨⟨E, V⟩, hEV, hvV⟩ := hv
    have hpair : IsTupleTwoCorePair g E V := (Finset.mem_filter.mp hEV).2
    exact (hpair.2 v hvV).trans (Finset.sum_le_sum_of_subset (subset_tupleTwoCoreLeft hpair))

/-- The simple $k$-left-regular configuration associated to a tuple `g : Fin m → Fin k → Fin n`
whose rows `g u` are injective. -/
def toConfigOfSimple {m n k : ℕ} (g : Fin m → Fin k → Fin n)
    (hg : ∀ u : Fin m, Function.Injective (g u)) : KLeftRegularConfig m n k :=
  fun u ↦ ⟨Finset.univ.image (g u), by
    rw [Finset.card_image_of_injective _ (hg u), Finset.card_univ, Fintype.card_fin]⟩

/-- Definitional unfolding of `PaperLib.Combinatorics.RandomBipartite.toConfigOfSimple`. -/
theorem toConfigOfSimple_def {m n k : ℕ} (g : Fin m → Fin k → Fin n)
    (hg : ∀ u : Fin m, Function.Injective (g u)) (u : Fin m) :
    (toConfigOfSimple g hg u).val = Finset.univ.image (g u) := by
  unfold toConfigOfSimple; rfl

/-- Membership in the `u`-th neighborhood of `toConfigOfSimple g hg`. -/
@[simp, grind =]
theorem mem_toConfigOfSimple_val {m n k : ℕ} (g : Fin m → Fin k → Fin n)
    (hg : ∀ u : Fin m, Function.Injective (g u)) (u : Fin m) (v : Fin n) :
    v ∈ (toConfigOfSimple g hg u).val ↔ ∃ r : Fin k, g u r = v := by
  simp [toConfigOfSimple_def]

/-- For a simple tuple `g`, the multigraph right-degree coincides with the simple right-degree in
`toConfigOfSimple g hg`. -/
theorem tupleDeg_of_simple {m n k : ℕ} (g : Fin m → Fin k → Fin n)
    (hg : ∀ u : Fin m, Function.Injective (g u)) (E : Finset (Fin m)) (v : Fin n) :
    tupleDeg g E v = (E.filter fun u ↦ v ∈ (toConfigOfSimple g hg u).val).card := by
  rw [tupleDeg_def, Finset.card_filter]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  split_ifs with hv
  · obtain ⟨r₀, hr₀⟩ := (mem_toConfigOfSimple_val g hg u v).mp hv
    have heq : (Finset.univ.filter fun r : Fin k ↦ g u r = v) = {r₀} := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h ↦ hg u (h.trans hr₀.symm), fun h ↦ h ▸ hr₀⟩
    rw [heq, Finset.card_singleton]
  · have hemp : (Finset.univ.filter fun r : Fin k ↦ g u r = v) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      exact fun r _ h ↦ hv ((mem_toConfigOfSimple_val g hg u v).mpr ⟨r, h⟩)
    rw [hemp, Finset.card_empty]

/-- For a simple tuple `g`, multigraph 2-core pairs coincide with simple 2-core pairs of
`toConfigOfSimple g hg`. -/
theorem isTupleTwoCorePair_iff_isTwoCorePair_of_simple {m n k : ℕ}
    (g : Fin m → Fin k → Fin n) (hg : ∀ u : Fin m, Function.Injective (g u))
    (E : Finset (Fin m)) (V : Finset (Fin n)) :
    IsTupleTwoCorePair g E V ↔ IsTwoCorePair (toConfigOfSimple g hg) E V := by
  simp only [isTupleTwoCorePair_iff, isTwoCorePair_iff, tupleDeg_of_simple g hg]
  refine and_congr ⟨fun h u hu v hv ↦ ?_, fun h u hu r ↦ ?_⟩ Iff.rfl
  · obtain ⟨r, rfl⟩ := (mem_toConfigOfSimple_val g hg u v).mp hv; exact h u hu r
  · exact h u hu ((mem_toConfigOfSimple_val g hg u (g u r)).mpr ⟨r, rfl⟩)

/-- For a simple tuple `g`, the multigraph 2-core left set coincides with the simple 2-core left
set of `toConfigOfSimple g hg`. -/
theorem tupleTwoCoreLeft_eq_twoCoreLeft {m n k : ℕ} (g : Fin m → Fin k → Fin n)
    (hg : ∀ u : Fin m, Function.Injective (g u)) :
    tupleTwoCoreLeft g = twoCoreLeft (toConfigOfSimple g hg) := by
  simp only [tupleTwoCoreLeft_def, twoCoreLeft_def]
  congr 1; ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and,
    isTupleTwoCorePair_iff_isTwoCorePair_of_simple g hg]

/-- For a simple tuple `g`, the multigraph 2-core right set coincides with the simple 2-core right
set of `toConfigOfSimple g hg`. -/
theorem tupleTwoCoreRight_eq_twoCoreRight {m n k : ℕ} (g : Fin m → Fin k → Fin n)
    (hg : ∀ u : Fin m, Function.Injective (g u)) :
    tupleTwoCoreRight g = twoCoreRight (toConfigOfSimple g hg) := by
  simp only [tupleTwoCoreRight_def, twoCoreRight_def]
  congr 1; ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and,
    isTupleTwoCorePair_iff_isTwoCorePair_of_simple g hg]

private theorem card_injective_image_eq {n k : ℕ} (S : KSubset n k) :
    (Finset.univ.filter fun f : Fin k → Fin n ↦
      Function.Injective f ∧ Finset.univ.image f = S.val).card = k.factorial := by
  classical
  let e₀ : Fin k ≃ S.val :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, S.card_eq])).symm
  have hbij : (Finset.univ.filter fun f : Fin k → Fin n ↦
      Function.Injective f ∧ Finset.univ.image f = S.val).card =
      Fintype.card (Equiv.Perm (Fin k)) := by
    rw [← Finset.card_univ]
    refine Finset.card_bij (fun (f : Fin k → Fin n) hf ↦ ?_) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
    · have hfinj : Function.Injective f := (Finset.mem_filter.mp hf).2.1
      have hfimg : Finset.univ.image f = S.val := (Finset.mem_filter.mp hf).2.2
      let f' : Fin k → S.val := fun r ↦
        ⟨f r, hfimg ▸ Finset.mem_image_of_mem f (Finset.mem_univ r)⟩
      exact (Equiv.ofBijective f' ((Fintype.bijective_iff_injective_and_card f').mpr
        ⟨fun _ _ h ↦ hfinj (congrArg Subtype.val h),
          by rw [Fintype.card_fin, Fintype.card_coe, S.card_eq]⟩)).trans e₀.symm
    · intro _ _ _ _ heq; funext r
      simpa only [Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.ofBijective_apply] using
        congrArg (fun σ : Equiv.Perm (Fin k) ↦ (e₀ (σ r)).val) heq
    · intro σ _
      let f : Fin k → Fin n := fun r ↦ (e₀ (σ r)).val
      have hfinj : Function.Injective f := fun _ _ h ↦ σ.injective (e₀.injective (Subtype.ext h))
      have hfimg : Finset.univ.image f = S.val := by
        ext v; simp only [Finset.mem_image, Finset.mem_univ, true_and, f]
        exact ⟨fun ⟨r, hr⟩ ↦ hr ▸ (e₀ (σ r)).property,
          fun hv ↦ ⟨σ.symm (e₀.symm ⟨v, hv⟩), by simp⟩⟩
      exact ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfinj, hfimg⟩, by ext r; simp [f]⟩
  rw [hbij, Fintype.card_perm, Fintype.card_fin]

private theorem exp_neg_two_mul_le_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp (-2 * x) ≤ 1 - x := by
  have hpoly : 1 ≤ (1 - x) * (1 + 2 * x + 2 * x ^ 2) := by
    have : (1 - x) * (1 + 2 * x + 2 * x ^ 2) - 1 = x * (1 - 2 * x ^ 2) := by ring
    nlinarith
  have htaylor : 1 + 2 * x + 2 * x ^ 2 ≤ Real.exp (2 * x) := by
    have hsum := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 2 * x by linarith) 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum
    norm_num at hsum; linarith
  have hmul : 1 ≤ (1 - x) * Real.exp (2 * x) :=
    hpoly.trans (mul_le_mul_of_nonneg_left htaylor (by linarith))
  rw [show -2 * x = -(2 * x) by ring, Real.exp_neg]
  exact (inv_le_iff_one_le_mul₀ (Real.exp_pos _)).mpr (by linarith)

/-- Simple-to-tuple counting transfer: if every simple tuple `g : Fin m → Fin k → Fin n` whose
realization `toConfigOfSimple g hg` satisfies `P` also satisfies `P_tup`, then under `k ≤ n`,
`2 * k ^ 2 ≤ n`, and `m ≤ n`, the uniform probability of `P` under `kLeftRegularMeasure` is at most
`Real.exp (2 * k ^ 2)` times the uniform tuple probability of `P_tup`. -/
theorem kLeftRegularMeasure_le_exp_mul_tuple_prob {m n k : ℕ}
    (hkn : k ≤ n) (h2k : 2 * k ^ 2 ≤ n) (hmn : m ≤ n)
    (P : KLeftRegularConfig m n k → Prop)
    (P_tup : (Fin m → Fin k → Fin n) → Prop) [DecidablePred P_tup]
    (himp : ∀ (g : Fin m → Fin k → Fin n) (hg : ∀ u : Fin m, Function.Injective (g u)),
      P (toConfigOfSimple g hg) → P_tup g) :
    (kLeftRegularMeasure m n k hkn).real {ω | P ω} ≤
      Real.exp (2 * (k : ℝ) ^ 2) *
        (((Finset.univ.filter fun g : Fin m → Fin k → Fin n ↦ P_tup g).card : ℝ) /
          ((n : ℝ) ^ (m * k))) := by
  let B : Finset (Fin m → Fin k → Fin n) := Finset.univ.filter P_tup
  change (kLeftRegularMeasure m n k hkn).real {ω | P ω} ≤
    Real.exp (2 * (k : ℝ) ^ 2) * ((B.card : ℝ) / ((n : ℝ) ^ (m * k)))
  classical
  rw [kLeftRegularMeasure_real_apply]
  let A : Finset (KLeftRegularConfig m n k) := Finset.univ.filter P
  have hAeq : ({ω : KLeftRegularConfig m n k | P ω}).toFinset = A := by ext ω; simp [A]
  rw [hAeq]
  let fiber : KLeftRegularConfig m n k → Finset (Fin m → Fin k → Fin n) := fun ω ↦
    Finset.univ.filter fun g ↦
      ∀ u : Fin m, Function.Injective (g u) ∧ Finset.univ.image (g u) = (ω u).val
  have hfiber_card : ∀ ω : KLeftRegularConfig m n k, (fiber ω).card = k.factorial ^ m := by
    intro ω
    have heq : fiber ω = Fintype.piFinset fun u : Fin m ↦ Finset.univ.filter fun f : Fin k → Fin n ↦
        Function.Injective f ∧ Finset.univ.image f = (ω u).val := by
      ext g; simp [fiber, Fintype.mem_piFinset]
    rw [heq, Fintype.card_piFinset]; simp [card_injective_image_eq]
  have hfiber_disj : Set.PairwiseDisjoint (A : Set (KLeftRegularConfig m n k)) fiber := by
    intro ω₁ _ ω₂ _ hne; change Disjoint (fiber ω₁) (fiber ω₂); rw [Finset.disjoint_left]
    intro g hg₁ hg₂; apply hne; funext u
    exact KSubset.ext (((Finset.mem_filter.mp hg₁).2 u).2.symm.trans
      ((Finset.mem_filter.mp hg₂).2 u).2)
  have hfiber_sub : A.biUnion fiber ⊆ B := by
    intro g hg; obtain ⟨ω, hωA, hgf⟩ := Finset.mem_biUnion.mp hg
    have hspec := (Finset.mem_filter.mp hgf).2
    have hinj : ∀ u : Fin m, Function.Injective (g u) := fun u ↦ (hspec u).1
    have hto : toConfigOfSimple g hinj = ω := funext fun u ↦ KSubset.ext (hspec u).2
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, himp g hinj (hto.symm ▸ (Finset.mem_filter.mp hωA).2)⟩
  have hcount_nat : A.card * k.factorial ^ m ≤ B.card := calc
    A.card * k.factorial ^ m = ∑ ω ∈ A, (fiber ω).card := by simp [hfiber_card]
    _ = (A.biUnion fiber).card := (Finset.card_biUnion hfiber_disj).symm
    _ ≤ B.card := Finset.card_le_card hfiber_sub
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · simpa using (Nat.cast_le (α := ℝ)).mpr hcount_nat
  have h2k_le_n : 2 * k ≤ n := by nlinarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hfact_pos : (0 : ℝ) < ((k.factorial : ℝ) ^ m) :=
    pow_pos (Nat.cast_pos.mpr (Nat.factorial_pos k)) m
  have hdesc_nat : (n - k) ^ k ≤ n.choose k * k.factorial := by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range]
    have hle : ∀ i ∈ Finset.range k, n - k ≤ n - i := fun i hi ↦
      Nat.sub_le_sub_left (le_of_lt (Finset.mem_range.mp hi)) n
    simpa [Finset.prod_const, Finset.card_range] using Finset.prod_le_prod hle
  have hdesc_real : ((n : ℝ) * (1 - (k : ℝ) / (n : ℝ))) ^ k ≤
      (n.choose k : ℝ) * (k.factorial : ℝ) := by
    have hrew : (n : ℝ) * (1 - (k : ℝ) / (n : ℝ)) = ((n - k : ℕ) : ℝ) := by
      rw [Nat.cast_sub hkn]; field_simp [hn_pos.ne']
    rw [hrew]; exact_mod_cast hdesc_nat
  have hx0 : 0 ≤ (k : ℝ) / (n : ℝ) := by positivity
  have hx1 : (k : ℝ) / (n : ℝ) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hn_pos (by norm_num)]
    have hcast : ((2 * k : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr h2k_le_n
    push_cast at hcast; linarith
  have h1sub : 0 ≤ 1 - (k : ℝ) / (n : ℝ) := by linarith
  have hpow_le : Real.exp (-2 * (k : ℝ) ^ 2) ≤ (1 - (k : ℝ) / (n : ℝ)) ^ (m * k) := by
    have h1 : Real.exp (-2 * (k : ℝ) ^ 2) =
        (Real.exp (-2 * ((k : ℝ) / (n : ℝ)))) ^ (n * k) := by
      rw [← Real.exp_natCast_mul]; congr 1; push_cast; field_simp [hn_pos.ne']
    exact h1.le.trans ((pow_le_pow_left₀ (Real.exp_nonneg _)
      (exp_neg_two_mul_le_one_sub hx0 hx1) (n * k)).trans
      (pow_le_pow_of_le_one h1sub (by linarith) (Nat.mul_le_mul_right k hmn)))
  have hdenom_lb : (n : ℝ) ^ (m * k) * Real.exp (-2 * (k : ℝ) ^ 2) ≤
      ((n.choose k : ℝ) * (k.factorial : ℝ)) ^ m := by
    have h1 : ((n : ℝ) * (1 - (k : ℝ) / (n : ℝ))) ^ (m * k) ≤
        ((n.choose k : ℝ) * (k.factorial : ℝ)) ^ m := by
      rw [mul_comm m k, pow_mul]
      exact pow_le_pow_left₀ (pow_nonneg (mul_nonneg hn_pos.le h1sub) k) hdesc_real m
    calc (n : ℝ) ^ (m * k) * Real.exp (-2 * (k : ℝ) ^ 2)
        ≤ (n : ℝ) ^ (m * k) * (1 - (k : ℝ) / (n : ℝ)) ^ (m * k) :=
          mul_le_mul_of_nonneg_left hpow_le (by positivity)
      _ = ((n : ℝ) * (1 - (k : ℝ) / (n : ℝ))) ^ (m * k) := (mul_pow _ _ _).symm
      _ ≤ ((n.choose k : ℝ) * (k.factorial : ℝ)) ^ m := h1
  have hcount_real : (A.card : ℝ) * (k.factorial : ℝ) ^ m ≤ (B.card : ℝ) := by
    exact_mod_cast hcount_nat
  have hdenom_pos : 0 < (n : ℝ) ^ (m * k) * Real.exp (-2 * (k : ℝ) ^ 2) := by positivity
  calc (A.card : ℝ) / ((n.choose k : ℝ) ^ m)
      = ((A.card : ℝ) * (k.factorial : ℝ) ^ m) / (((n.choose k : ℝ) * (k.factorial : ℝ)) ^ m) := by
        rw [mul_pow, mul_div_mul_right _ _ hfact_pos.ne']
    _ ≤ (B.card : ℝ) / ((n : ℝ) ^ (m * k) * Real.exp (-2 * (k : ℝ) ^ 2)) :=
        div_le_div₀ (Nat.cast_nonneg _) hcount_real hdenom_pos hdenom_lb
    _ = Real.exp (2 * (k : ℝ) ^ 2) * ((B.card : ℝ) / (n : ℝ) ^ (m * k)) := by
        rw [show -2 * (k : ℝ) ^ 2 = -(2 * (k : ℝ) ^ 2) by ring, Real.exp_neg]
        field_simp [(Real.exp_pos _).ne', (pow_pos hn_pos (m * k)).ne']

end TupleTwoCore

end PaperLib.Combinatorics.RandomBipartite
