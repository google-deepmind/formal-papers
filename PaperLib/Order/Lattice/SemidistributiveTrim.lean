/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Order.Lattice.Pentagon
public import PaperLib.Order.Lattice.Semidistributive
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Order.Cover
public import Mathlib.Order.Irreducible
public import Mathlib.Order.Minimal
public import Mathlib.Order.ModularLattice
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Irreducible Covers, Prime Pairs, Semidistributivity Criteria, and Trim Lattices

Foundational finite lattice-theoretic infrastructure for semidistributive, extremal, left modular,
and trim lattices. The semidistributivity typeclasses and pentagon carrier are factored onto the
canonical `PaperLib` definitions `Lattice.IsJoinSemidistributive`,
`Lattice.IsMeetSemidistributive`, `Lattice.IsSemidistributive`
(`PaperLib.Order.Lattice.Semidistributive`) and `PentagonN5`
(`PaperLib.Order.Lattice.IteratedOrdinalSum` and `PaperLib.Order.Lattice.Pentagon`), with
transparent compatibility aliases `Order.IsJoinSemidistributive`, `Order.IsMeetSemidistributive`,
`Order.IsSemidistributive`, and `Order.PentagonN5`:

- **Irreducible covers and neighbors**: in a finite bounded lattice, join-irreducibility
  (`SupIrred`) and meet-irreducibility (`InfIrred`) are equivalent to having a unique lower
  (`Order.supIrred_iff_existsUnique_lowerCovBy`) or upper
  (`Order.infIrred_iff_existsUnique_upperCovBy`) cover, realized canonically by
  `Order.supIrredPred` ($j_*$) and `Order.infIrredSucc` ($m^*$).
- **Prime pairs**: `Order.IsPrimePair j m` captures partitions $L = [\bot, m] \sqcup [j, \top]$,
  with uniqueness (`Order.IsPrimePair.unique_left`, `Order.IsPrimePair.unique_right`), primality
  (`Order.IsPrimePair.supPrime`, `Order.IsPrimePair.infPrime`), and Markowsky's existence
  equivalences (`Order.supPrime_iff_exists_isPrimePair`, `Order.infPrime_iff_exists_isPrimePair`).
- **Semidistributive lattices**: compatibility aliases `Order.IsJoinSemidistributive`,
  `Order.IsMeetSemidistributive`, and `Order.IsSemidistributive` for `Lattice.Is*`, duality,
  closed-interval closure (`Set.Icc`), embedding from `DistribLattice`, primality of atoms in
  meet-semidistributive lattices (`Order.IsMeetSemidistributive.supPrime_of_covBy_bot`) and
  coatoms in join-semidistributive lattices (`Order.IsJoinSemidistributive.infPrime_of_covBy_top`),
  and unique minimal/maximal representation characterizations on finite lattices
  (`Order.isJoinSemidistributive_iff_existsUnique_minimal`,
  `Order.isMeetSemidistributive_iff_existsUnique_maximal`).
- **Left modular, extremal, and trim lattices**: `Order.IsLeftModular`,
  `Order.IsLeftModularLattice`, `Order.IsExtremalLattice`, and `Order.IsTrimLattice`, order
  duality, the finite-lattice strict chain length bound by irreducible counts
  (`Order.strictMono_length_le_card_supIrred`, `Order.strictMono_length_le_card_infIrred`),
  the finite-lattice characterization `Order.isExtremalLattice_iff_exists_saturatedChain`,
  computable `Decidable` instances on finite lattices, and separating witnesses on `Bool × Bool`
  and the five-element pentagon lattice `Order.PentagonN5` (aliasing `_root_.PentagonN5`).

## Main declarations

- Irreducibles: `Order.supIrred_iff_existsUnique_lowerCovBy`,
  `Order.infIrred_iff_existsUnique_upperCovBy`,
  `Order.supIrredPred`, `Order.supIrredPred_def`, `Order.supIrredPred_covBy`,
  `Order.eq_supIrredPred_of_covBy`, `Order.le_supIrredPred_of_lt`, `Order.supIrredPred_lt`,
  `Order.supIrredPred_le`, `Order.supIrredPred_bot`, `Order.supIrredPred_ofDual`,
  `Order.supIrredPred_toDual`, `Order.infIrredSucc`, `Order.infIrredSucc_def`,
  `Order.covBy_infIrredSucc`, `Order.eq_infIrredSucc_of_covBy`, `Order.infIrredSucc_le_of_lt`,
  `Order.lt_infIrredSucc`, `Order.le_infIrredSucc`, `Order.infIrredSucc_top`,
  `Order.infIrredSucc_ofDual`, `Order.infIrredSucc_toDual`.
- Prime pairs: `Order.IsPrimePair`, `Order.isPrimePair_def`, `Order.isPrimePair_iff`,
  `Order.IsPrimePair.not_le`, `Order.IsPrimePair.le_or_le`, `Order.IsPrimePair.le_iff_not_le`,
  `Order.IsPrimePair.dual`, `Order.IsPrimePair.ofDual`, `Order.isPrimePair_toDual_iff`,
  `Order.IsPrimePair.supPrime`, `Order.IsPrimePair.infPrime`, `Order.IsPrimePair.unique_left`,
  `Order.IsPrimePair.unique_right`, `Order.supPrime_iff_exists_isPrimePair`,
  `Order.infPrime_iff_exists_isPrimePair`.
- Semidistributive: `Order.IsJoinSemidistributive`, `Order.IsJoinSemidistributive.join_inf_eq`,
  `Order.isJoinSemidistributive_def`, `Order.isJoinSemidistributive_iff`,
  `Order.IsMeetSemidistributive`, `Order.IsMeetSemidistributive.meet_sup_eq`,
  `Order.isMeetSemidistributive_def`, `Order.isMeetSemidistributive_iff`,
  `Order.IsSemidistributive`, `Order.IsSemidistributive.toIsJoinSemidistributive`,
  `Order.IsSemidistributive.toIsMeetSemidistributive`, `Order.isSemidistributive_def`,
  `Order.isSemidistributive_iff`, `Order.instIsMeetSemidistributiveOrderDual`,
  `Order.instIsJoinSemidistributiveOrderDual`, `Order.instIsSemidistributiveOrderDual`,
  `Order.IsJoinSemidistributive.dual`, `Order.IsMeetSemidistributive.dual`,
  `Order.IsSemidistributive.dual`, `Order.isJoinSemidistributive_orderDual_iff`,
  `Order.isMeetSemidistributive_orderDual_iff`, `Order.isSemidistributive_orderDual_iff`,
  `Order.IsJoinSemidistributive.Icc`, `Order.IsMeetSemidistributive.Icc`,
  `Order.IsSemidistributive.Icc`, `Order.DistribLattice.toIsSemidistributive`,
  `Order.IsMeetSemidistributive.supPrime_of_covBy_bot`,
  `Order.IsJoinSemidistributive.infPrime_of_covBy_top`,
  `Order.isJoinSemidistributive_iff_existsUnique_minimal`,
  `Order.isMeetSemidistributive_iff_existsUnique_maximal`.
- Left modular, extremal, trim: `Order.IsLeftModular`, `Order.isLeftModular_def`,
  `Order.isLeftModular_iff`, `Order.isLeftModular_bot`, `Order.isLeftModular_top`,
  `Order.IsLeftModular.dual`, `Order.IsLeftModular.ofDual`, `Order.isLeftModular_toDual_iff`,
  `IsModularLattice.isLeftModular`, `Order.IsLeftModularLattice`, `Order.isLeftModularLattice_def`,
  `Order.isLeftModularLattice_iff`, `Order.IsExtremalLattice`, `Order.isExtremalLattice_def`,
  `Order.isExtremalLattice_iff`, `Order.IsTrimLattice`, `Order.isTrimLattice_def`,
  `Order.isTrimLattice_iff`, `Order.instIsLeftModularLatticeOrderDual`,
  `Order.IsLeftModularLattice.dual`, `Order.instIsExtremalLatticeOrderDual`,
  `Order.IsExtremalLattice.dual`, `Order.instIsTrimLatticeOrderDual`, `Order.IsTrimLattice.dual`,
  `Order.strictMono_length_le_card_supIrred`, `Order.strictMono_length_le_card_infIrred`,
  `Order.saturatedChain_length_le_card_supIrred`, `Order.saturatedChain_length_le_card_infIrred`,
  `Order.isExtremalLattice_iff_exists_saturatedChain`.
- Decidability and witnesses: `Order.instDecidableIsPrimePair`, `Order.instDecidableIsLeftModular`,
  `Order.instDecidableIsJoinSemidistributive`, `Order.instDecidableIsMeetSemidistributive`,
  `Order.instDecidableIsSemidistributive`, `Order.instDecidableIsLeftModularLattice`,
  `Order.instDecidableIsExtremalLattice`, `Order.instDecidableIsTrimLattice`,
  `Order.isSemidistributive_bool_prod`, `Order.isTrimLattice_bool_prod`, `Order.PentagonN5`,
  `Order.PentagonN5.bot`, `Order.PentagonN5.a`, `Order.PentagonN5.b`, `Order.PentagonN5.c`,
  `Order.PentagonN5.top`, `Order.isTrimLattice_pentagonN5`, `Order.not_isModularLattice_pentagonN5`.

## References

- R. Freese, J. Ježek, and J. B. Nation, *Free Lattices*, AMS Mathematical Surveys and Monographs
  42 (1995), `doi:10.1090/surv/042`.
- G. Markowsky, *Primes, irreducibles and extremal lattices*, Order 9 (1992), 265–290,
  `doi:10.1007/bf00383950`.
- H. S. Gaskill and J. B. Nation, *Join-prime elements in semidistributive lattices*, Algebra
  Universalis 12 (1981), 352–359.
- L. S.-C. Liu, *Left-modular elements and edge labelings*, Ph.D. thesis, Michigan State
  University (1999); H. Thomas, *An analogue of distributivity for ungraded lattices*, Order 23
  (2006), 249–269, `doi:10.1007/s11083-006-9046-9`; H. Thomas and N. Williams, *Rowmotion in
  slow motion*, Proc. Lond. Math. Soc. 119 (2019), 1149–1178.
-/

public section

namespace Order

/-! ### Irreducible covers and neighbors -/

section IrreducibleCovers

/-- In a finite bounded lattice, `j` is join-irreducible iff it covers a unique element. -/
theorem supIrred_iff_existsUnique_lowerCovBy {L : Type*} [Lattice L] [BoundedOrder L] [Finite L]
    (j : L) : SupIrred j ↔ ∃! y : L, y ⋖ j := by
  constructor
  · intro hj
    obtain ⟨y, hy_lt, hy_max⟩ := Set.Finite.exists_maximal
      (Set.toFinite {y : L | y < j}) ⟨⊥, bot_lt_iff_ne_bot.mpr hj.ne_bot⟩
    have hy_cov : y ⋖ j := ⟨hy_lt, fun z hyz hzj => (hy_max hzj hyz.le).not_gt hyz⟩
    refine ⟨y, hy_cov, fun y' hy'_cov => ?_⟩
    have hsup_lt : y ⊔ y' < j := by
      refine lt_of_le_of_ne (sup_le hy_cov.le hy'_cov.le) fun h => ?_
      rcases hj.2 h with rfl | rfl
      · exact hy_cov.lt.ne rfl
      · exact hy'_cov.lt.ne rfl
    have hy_eq : y ⊔ y' = y := le_antisymm (hy_max hsup_lt le_sup_left) le_sup_left
    exact (hy'_cov.eq_or_eq (hy_eq ▸ le_sup_right) hy_cov.le).resolve_right hy_cov.lt.ne |>.symm
  · rintro ⟨y, hy_cov, hy_uniq⟩
    refine ⟨fun hmin => hy_cov.lt.not_ge (hmin hy_cov.le), fun b c hbc => ?_⟩
    by_contra! hne
    obtain ⟨y₁, hby₁, hy₁_lt, hy₁_max⟩ := Set.Finite.exists_le_maximal
      (Set.toFinite {z : L | z < j}) (lt_of_le_of_ne (hbc ▸ le_sup_left) hne.1)
    obtain ⟨y₂, hcy₂, hy₂_lt, hy₂_max⟩ := Set.Finite.exists_le_maximal
      (Set.toFinite {z : L | z < j}) (lt_of_le_of_ne (hbc ▸ le_sup_right) hne.2)
    have hy₁_eq : y₁ = y := hy_uniq y₁ ⟨hy₁_lt, fun z hz₁ hzj => (hy₁_max hzj hz₁.le).not_gt hz₁⟩
    have hy₂_eq : y₂ = y := hy_uniq y₂ ⟨hy₂_lt, fun z hz₂ hzj => (hy₂_max hzj hz₂.le).not_gt hz₂⟩
    exact hy_cov.lt.not_ge (hbc ▸ sup_le (hby₁.trans hy₁_eq.le) (hcy₂.trans hy₂_eq.le))

/-- In a finite bounded lattice, `m` is meet-irreducible iff it is covered by a unique element. -/
theorem infIrred_iff_existsUnique_upperCovBy {L : Type*} [Lattice L] [BoundedOrder L] [Finite L]
    (m : L) : InfIrred m ↔ ∃! y : L, m ⋖ y := by
  have h := supIrred_iff_existsUnique_lowerCovBy (OrderDual.toDual m)
  rw [supIrred_toDual] at h
  rw [h]
  refine Equiv.existsUnique_congr OrderDual.ofDual fun y => ?_
  rw [← OrderDual.toDual_ofDual y, toDual_covBy_toDual_iff]
  rfl

/-- Canonical lower neighbor $j_*$ of `j` in a finite join-semilattice with bottom. -/
@[expose] noncomputable def supIrredPred {L : Type*} [SemilatticeSup L] [OrderBot L] [Finite L]
    (j : L) : L :=
  (Set.toFinite {y : L | y < j}).toFinset.sup id

/-- Canonical upper neighbor $m^*$ of `m` in a finite meet-semilattice with top. -/
@[expose] noncomputable def infIrredSucc {L : Type*} [SemilatticeInf L] [OrderTop L] [Finite L]
    (m : L) : L :=
  (Set.toFinite {y : L | m < y}).toFinset.inf id

/-- Definitional unfolding of `Order.supIrredPred`. -/
lemma supIrredPred_def {L : Type*} [SemilatticeSup L] [OrderBot L] [Finite L] (j : L) :
    supIrredPred j = (Set.toFinite {y : L | y < j}).toFinset.sup id := rfl

/-- Definitional unfolding of `Order.infIrredSucc`. -/
lemma infIrredSucc_def {L : Type*} [SemilatticeInf L] [OrderTop L] [Finite L] (m : L) :
    infIrredSucc m = (Set.toFinite {y : L | m < y}).toFinset.inf id := rfl

/-- For every `j`, `supIrredPred j ≤ j`. -/
theorem supIrredPred_le {L : Type*} [SemilatticeSup L] [OrderBot L] [Finite L] (j : L) :
    supIrredPred j ≤ j := Finset.sup_le fun _ hy => ((Set.Finite.mem_toFinset _).1 hy).le

/-- For every `m`, `m ≤ infIrredSucc m`. -/
theorem le_infIrredSucc {L : Type*} [SemilatticeInf L] [OrderTop L] [Finite L] (m : L) :
    m ≤ infIrredSucc m := Finset.le_inf fun _ hy => ((Set.Finite.mem_toFinset _).1 hy).le

/-- Every element strictly below `j` lies below `supIrredPred j`. -/
theorem le_supIrredPred_of_lt {L : Type*} [SemilatticeSup L] [OrderBot L] [Finite L]
    {j y : L} (hy : y < j) : y ≤ supIrredPred j :=
  Finset.le_sup (f := id) ((Set.Finite.mem_toFinset _).2 hy)

/-- Every element strictly above `m` lies above `infIrredSucc m`. -/
theorem infIrredSucc_le_of_lt {L : Type*} [SemilatticeInf L] [OrderTop L] [Finite L]
    {m y : L} (hy : m < y) : infIrredSucc m ≤ y :=
  Finset.inf_le (f := id) ((Set.Finite.mem_toFinset _).2 hy)

/-- If `j` is join-irreducible in a finite bounded lattice, then `supIrredPred j ⋖ j`. -/
theorem supIrredPred_covBy {L : Type*} [Lattice L] [BoundedOrder L] [Finite L]
    {j : L} (hj : SupIrred j) : supIrredPred j ⋖ j := by
  obtain ⟨y, hy_cov, hy_uniq⟩ := (supIrred_iff_existsUnique_lowerCovBy j).1 hj
  have hle : supIrredPred j ≤ y := by
    refine Finset.sup_le fun z hz => ?_
    obtain ⟨w, hzw, hw_lt, hw_max⟩ := Set.Finite.exists_le_maximal
      (Set.toFinite {w : L | w < j}) ((Set.Finite.mem_toFinset _).1 hz)
    exact hzw.trans (hy_uniq w ⟨hw_lt, fun u hwu huj => (hw_max huj hwu.le).not_gt hwu⟩).le
  exact (le_antisymm hle (le_supIrredPred_of_lt hy_cov.lt)) ▸ hy_cov

/-- If `j` is join-irreducible in a finite bounded lattice, then `supIrredPred j < j`. -/
theorem supIrredPred_lt {L : Type*} [Lattice L] [BoundedOrder L] [Finite L]
    {j : L} (hj : SupIrred j) : supIrredPred j < j := (supIrredPred_covBy hj).lt

/-- Any lower cover of a join-irreducible `j` in a finite bounded lattice is `supIrredPred j`. -/
theorem eq_supIrredPred_of_covBy {L : Type*} [Lattice L] [BoundedOrder L] [Finite L]
    {j y : L} (hj : SupIrred j) (hy : y ⋖ j) : y = supIrredPred j :=
  ((supIrred_iff_existsUnique_lowerCovBy j).1 hj).unique hy (supIrredPred_covBy hj)

/-- At `⊥`, `supIrredPred ⊥ = ⊥`. -/
@[simp, grind =]
theorem supIrredPred_bot {L : Type*} [SemilatticeSup L] [OrderBot L] [Finite L] :
    supIrredPred (⊥ : L) = ⊥ := le_antisymm (supIrredPred_le ⊥) bot_le

/-- At `⊤`, `infIrredSucc ⊤ = ⊤`. -/
@[simp, grind =]
theorem infIrredSucc_top {L : Type*} [SemilatticeInf L] [OrderTop L] [Finite L] :
    infIrredSucc (⊤ : L) = ⊤ := le_antisymm le_top (le_infIrredSucc ⊤)

/-- Order-dual correspondence `supIrredPred (toDual m) = toDual (infIrredSucc m)`. -/
@[simp, grind =]
theorem supIrredPred_toDual {L : Type*} [SemilatticeInf L] [OrderTop L] [Finite L] (m : L) :
    supIrredPred (OrderDual.toDual m) = OrderDual.toDual (infIrredSucc m) := by
  refine le_antisymm ?_ ?_
  · exact Finset.sup_le fun y hy => infIrredSucc_le_of_lt ((Set.Finite.mem_toFinset _).1 hy)
  · change OrderDual.ofDual (supIrredPred (OrderDual.toDual m)) ≤ infIrredSucc m
    refine Finset.le_inf fun y hy => ?_
    have hy_lt : m < y := (Set.Finite.mem_toFinset _).1 hy
    exact le_supIrredPred_of_lt (L := Lᵒᵈ) hy_lt

/-- Order-dual correspondence `infIrredSucc (toDual j) = toDual (supIrredPred j)`. -/
@[simp, grind =]
theorem infIrredSucc_toDual {L : Type*} [SemilatticeSup L] [OrderBot L] [Finite L] (j : L) :
    infIrredSucc (OrderDual.toDual j) = OrderDual.toDual (supIrredPred j) := by
  refine le_antisymm ?_ ?_
  · change supIrredPred j ≤ OrderDual.ofDual (infIrredSucc (OrderDual.toDual j))
    refine Finset.sup_le fun y hy => ?_
    have hy_lt : y < j := (Set.Finite.mem_toFinset _).1 hy
    exact infIrredSucc_le_of_lt (L := Lᵒᵈ) hy_lt
  · exact Finset.le_inf fun y hy => le_supIrredPred_of_lt ((Set.Finite.mem_toFinset _).1 hy)

/-- Order-dual correspondence `supIrredPred (ofDual j) = ofDual (infIrredSucc j)`. -/
@[simp, grind =]
theorem supIrredPred_ofDual {L : Type*} [Lattice L] [BoundedOrder L] [Finite L] (j : Lᵒᵈ) :
    supIrredPred (OrderDual.ofDual j) = OrderDual.ofDual (infIrredSucc j) := by
  obtain ⟨x, rfl⟩ := OrderDual.toDual.surjective j; simp

/-- Order-dual correspondence `infIrredSucc (ofDual m) = ofDual (supIrredPred m)`. -/
@[simp, grind =]
theorem infIrredSucc_ofDual {L : Type*} [Lattice L] [BoundedOrder L] [Finite L] (m : Lᵒᵈ) :
    infIrredSucc (OrderDual.ofDual m) = OrderDual.ofDual (supIrredPred m) := by
  obtain ⟨x, rfl⟩ := OrderDual.toDual.surjective m; simp

/-- If `m` is meet-irreducible in a finite bounded lattice, then `m ⋖ infIrredSucc m`. -/
theorem covBy_infIrredSucc {L : Type*} [Lattice L] [BoundedOrder L] [Finite L]
    {m : L} (hm : InfIrred m) : m ⋖ infIrredSucc m := by
  have hcov : supIrredPred (OrderDual.toDual m) ⋖ OrderDual.toDual m := supIrredPred_covBy hm.dual
  rwa [supIrredPred_toDual, toDual_covBy_toDual_iff] at hcov

/-- If `m` is meet-irreducible in a finite bounded lattice, then `m < infIrredSucc m`. -/
theorem lt_infIrredSucc {L : Type*} [Lattice L] [BoundedOrder L] [Finite L]
    {m : L} (hm : InfIrred m) : m < infIrredSucc m := (covBy_infIrredSucc hm).lt

/-- Any upper cover of a meet-irreducible `m` in a finite bounded lattice is `infIrredSucc m`. -/
theorem eq_infIrredSucc_of_covBy {L : Type*} [Lattice L] [BoundedOrder L] [Finite L]
    {m y : L} (hm : InfIrred m) (hy : m ⋖ y) : y = infIrredSucc m :=
  ((infIrred_iff_existsUnique_upperCovBy m).1 hm).unique hy (covBy_infIrredSucc hm)

end IrreducibleCovers

/-! ### Prime pairs -/

section PrimePairs

/-- A pair `(j, m)` in a lattice `L` is a *prime pair* if `L` partitions into `[⊥, m]` and
`[j, ⊤]`: every `x : L` satisfies `(x ≤ m ∧ ¬ j ≤ x) ∨ (¬ x ≤ m ∧ j ≤ x)`. -/
@[expose] def IsPrimePair {L : Type*} [Lattice L] (j m : L) : Prop :=
  ∀ x : L, (x ≤ m ∧ ¬ j ≤ x) ∨ (¬ x ≤ m ∧ j ≤ x)

/-- Definitional unfolding of `Order.IsPrimePair`. -/
lemma isPrimePair_def {L : Type*} [Lattice L] (j m : L) :
    IsPrimePair j m = ∀ x : L, (x ≤ m ∧ ¬ j ≤ x) ∨ (¬ x ≤ m ∧ j ≤ x) := rfl

/-- Characterization of `Order.IsPrimePair`. -/
lemma isPrimePair_iff {L : Type*} [Lattice L] {j m : L} :
    IsPrimePair j m ↔ ∀ x : L, (x ≤ m ∧ ¬ j ≤ x) ∨ (¬ x ≤ m ∧ j ≤ x) := Iff.rfl

/-- In a prime pair `(j, m)`, `¬ j ≤ m`. -/
theorem IsPrimePair.not_le {L : Type*} [Lattice L] {j m : L} (h : IsPrimePair j m) : ¬ j ≤ m := by
  rcases h m with ⟨_, hjm⟩ | ⟨hmm, _⟩
  · exact hjm
  · exact absurd le_rfl hmm

/-- In a prime pair `(j, m)`, every `x : L` satisfies `x ≤ m ∨ j ≤ x`. -/
theorem IsPrimePair.le_or_le {L : Type*} [Lattice L] {j m : L} (h : IsPrimePair j m) (x : L) :
    x ≤ m ∨ j ≤ x := (h x).elim (fun hx => Or.inl hx.1) (fun hx => Or.inr hx.2)

/-- In a prime pair `(j, m)`, `x ≤ m ↔ ¬ j ≤ x`. -/
theorem IsPrimePair.le_iff_not_le {L : Type*} [Lattice L] {j m : L} (h : IsPrimePair j m)
    {x : L} : x ≤ m ↔ ¬ j ≤ x := by rcases h x with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]

/-- Order duality sends a prime pair `(j, m)` to `(toDual m, toDual j)`. -/
theorem IsPrimePair.dual {L : Type*} [Lattice L] {j m : L} (h : IsPrimePair j m) :
    IsPrimePair (OrderDual.toDual m) (OrderDual.toDual j) := fun x =>
  (h (OrderDual.ofDual x)).elim (fun ⟨a, b⟩ => Or.inr ⟨b, a⟩) (fun ⟨a, b⟩ => Or.inl ⟨b, a⟩)

/-- Recovering a prime pair from its order dual. -/
theorem IsPrimePair.ofDual {L : Type*} [Lattice L] {m j : Lᵒᵈ} (h : IsPrimePair m j) :
    IsPrimePair (OrderDual.ofDual j) (OrderDual.ofDual m) := h.dual

/-- Order-dual equivalence for `Order.IsPrimePair`. -/
theorem isPrimePair_toDual_iff {L : Type*} [Lattice L] {j m : L} :
    IsPrimePair (OrderDual.toDual m) (OrderDual.toDual j) ↔ IsPrimePair j m :=
  ⟨fun h => h.ofDual, fun h => h.dual⟩

/-- The left component of a prime pair is join-prime (`SupPrime`). -/
theorem IsPrimePair.supPrime {L : Type*} [Lattice L] {j m : L} (h : IsPrimePair j m) :
    SupPrime j := by
  refine ⟨fun hmin => h.not_le ((hmin inf_le_right).trans inf_le_left), fun b c hbc => ?_⟩
  by_contra! hnot
  exact h.not_le (hbc.trans (sup_le ((h.le_or_le b).resolve_right hnot.1)
    ((h.le_or_le c).resolve_right hnot.2)))

/-- The right component of a prime pair is meet-prime (`InfPrime`). -/
theorem IsPrimePair.infPrime {L : Type*} [Lattice L] {j m : L} (h : IsPrimePair j m) :
    InfPrime m := h.dual.supPrime.ofDual

/-- The left component of a prime pair is uniquely determined by the right component. -/
theorem IsPrimePair.unique_left {L : Type*} [Lattice L] {j₁ j₂ m : L}
    (h₁ : IsPrimePair j₁ m) (h₂ : IsPrimePair j₂ m) : j₁ = j₂ :=
  le_antisymm ((h₁.le_or_le j₂).resolve_left h₂.not_le) ((h₂.le_or_le j₁).resolve_left h₁.not_le)

/-- The right component of a prime pair is uniquely determined by the left component. -/
theorem IsPrimePair.unique_right {L : Type*} [Lattice L] {j m₁ m₂ : L}
    (h₁ : IsPrimePair j m₁) (h₂ : IsPrimePair j m₂) : m₁ = m₂ :=
  OrderDual.toDual.injective (h₁.dual.unique_left h₂.dual)

/-- In a finite bounded lattice, `j₀` is join-prime iff `∃ m₀, IsPrimePair j₀ m₀`. -/
theorem supPrime_iff_exists_isPrimePair {L : Type*} [Lattice L] [BoundedOrder L] [Finite L]
    (j₀ : L) : SupPrime j₀ ↔ ∃ m₀ : L, IsPrimePair j₀ m₀ := by
  refine ⟨fun hj₀ => ?_, fun ⟨_, hm₀⟩ => hm₀.supPrime⟩
  let m₀ : L := (Set.toFinite {x : L | ¬ j₀ ≤ x}).toFinset.sup id
  have hjm : ¬ j₀ ≤ m₀ := by
    intro h
    obtain ⟨x, hx, hjx⟩ := hj₀.le_finset_sup.1 h
    exact ((Set.Finite.mem_toFinset _).1 hx) hjx
  refine ⟨m₀, fun x => ?_⟩
  by_cases hjx : j₀ ≤ x
  · exact Or.inr ⟨fun hxm => hjm (hjx.trans hxm), hjx⟩
  · exact Or.inl ⟨Finset.le_sup (f := id) ((Set.Finite.mem_toFinset _).2 hjx), hjx⟩

/-- In a finite bounded lattice, `m₀` is meet-prime iff `∃ j₀, IsPrimePair j₀ m₀`. -/
theorem infPrime_iff_exists_isPrimePair {L : Type*} [Lattice L] [BoundedOrder L] [Finite L]
    (m₀ : L) : InfPrime m₀ ↔ ∃ j₀ : L, IsPrimePair j₀ m₀ := by
  have h := supPrime_iff_exists_isPrimePair (OrderDual.toDual m₀)
  rw [supPrime_toDual] at h
  rw [h]
  refine Equiv.exists_congr OrderDual.ofDual fun j₀ => ?_
  rw [← OrderDual.toDual_ofDual j₀, isPrimePair_toDual_iff]
  rfl

end PrimePairs

/-! ### Semidistributive lattices -/

section Semidistributive

/-- Transparent compatibility alias for `Lattice.IsJoinSemidistributive`. -/
abbrev IsJoinSemidistributive (L : Type*) [Lattice L] : Prop :=
  Lattice.IsJoinSemidistributive L

/-- Transparent compatibility alias for `Lattice.IsMeetSemidistributive`. -/
abbrev IsMeetSemidistributive (L : Type*) [Lattice L] : Prop :=
  Lattice.IsMeetSemidistributive L

/-- Transparent compatibility alias for `Lattice.IsSemidistributive`. -/
abbrev IsSemidistributive (L : Type*) [Lattice L] : Prop :=
  Lattice.IsSemidistributive L

/-- Compatibility projection for `Order.IsJoinSemidistributive`. -/
theorem IsJoinSemidistributive.join_inf_eq {L : Type*} [Lattice L]
    [h : IsJoinSemidistributive L] (x y z : L) (hxyz : x ⊔ y = x ⊔ z) :
    x ⊔ (y ⊓ z) = x ⊔ y :=
  h.sup_inf_eq_of_sup_eq hxyz

/-- Compatibility projection for `Order.IsMeetSemidistributive`. -/
theorem IsMeetSemidistributive.meet_sup_eq {L : Type*} [Lattice L]
    [h : IsMeetSemidistributive L] (x y z : L) (hxyz : x ⊓ y = x ⊓ z) :
    x ⊓ (y ⊔ z) = x ⊓ y :=
  h.inf_sup_eq_of_inf_eq hxyz

/-- Compatibility projection from `Order.IsSemidistributive` to `Order.IsJoinSemidistributive`. -/
theorem IsSemidistributive.toIsJoinSemidistributive {L : Type*} [Lattice L]
    [h : IsSemidistributive L] : IsJoinSemidistributive L :=
  Lattice.IsSemidistributive.toIsJoinSemidistributive (self := h)

/-- Compatibility projection from `Order.IsSemidistributive` to `Order.IsMeetSemidistributive`. -/
theorem IsSemidistributive.toIsMeetSemidistributive {L : Type*} [Lattice L]
    [h : IsSemidistributive L] : IsMeetSemidistributive L :=
  Lattice.IsSemidistributive.toIsMeetSemidistributive (self := h)

/-- Characterization of `Order.IsJoinSemidistributive`. -/
theorem isJoinSemidistributive_iff {L : Type*} [Lattice L] :
    IsJoinSemidistributive L ↔ ∀ x y z : L, x ⊔ y = x ⊔ z → x ⊔ (y ⊓ z) = x ⊔ y :=
  Lattice.isJoinSemidistributive_iff

/-- Definitional unfolding of `Order.IsJoinSemidistributive`. -/
lemma isJoinSemidistributive_def (L : Type*) [Lattice L] :
    IsJoinSemidistributive L = ∀ x y z : L, x ⊔ y = x ⊔ z → x ⊔ (y ⊓ z) = x ⊔ y :=
  propext isJoinSemidistributive_iff

/-- Characterization of `Order.IsMeetSemidistributive`. -/
theorem isMeetSemidistributive_iff {L : Type*} [Lattice L] :
    IsMeetSemidistributive L ↔ ∀ x y z : L, x ⊓ y = x ⊓ z → x ⊓ (y ⊔ z) = x ⊓ y :=
  Lattice.isMeetSemidistributive_iff

/-- Definitional unfolding of `Order.IsMeetSemidistributive`. -/
lemma isMeetSemidistributive_def (L : Type*) [Lattice L] :
    IsMeetSemidistributive L = ∀ x y z : L, x ⊓ y = x ⊓ z → x ⊓ (y ⊔ z) = x ⊓ y :=
  propext isMeetSemidistributive_iff

/-- Characterization of `Order.IsSemidistributive`. -/
theorem isSemidistributive_iff {L : Type*} [Lattice L] :
    IsSemidistributive L ↔ IsJoinSemidistributive L ∧ IsMeetSemidistributive L :=
  Lattice.isSemidistributive_iff

/-- Definitional unfolding of `Order.IsSemidistributive`. -/
lemma isSemidistributive_def (L : Type*) [Lattice L] :
    IsSemidistributive L = (IsJoinSemidistributive L ∧ IsMeetSemidistributive L) :=
  propext isSemidistributive_iff

/-- The order dual of a join-semidistributive lattice is meet-semidistributive. -/
theorem instIsMeetSemidistributiveOrderDual {L : Type*} [Lattice L] [IsJoinSemidistributive L] :
    IsMeetSemidistributive Lᵒᵈ :=
  inferInstance

/-- The order dual of a meet-semidistributive lattice is join-semidistributive. -/
theorem instIsJoinSemidistributiveOrderDual {L : Type*} [Lattice L] [IsMeetSemidistributive L] :
    IsJoinSemidistributive Lᵒᵈ :=
  inferInstance

/-- The order dual of a semidistributive lattice is semidistributive. -/
theorem instIsSemidistributiveOrderDual {L : Type*} [Lattice L] [IsSemidistributive L] :
    IsSemidistributive Lᵒᵈ :=
  inferInstance

/-- Dot-notation dual transfer for `Order.IsJoinSemidistributive`. -/
theorem IsJoinSemidistributive.dual {L : Type*} [Lattice L] [IsJoinSemidistributive L] :
    IsMeetSemidistributive Lᵒᵈ :=
  inferInstance

/-- Dot-notation dual transfer for `Order.IsMeetSemidistributive`. -/
theorem IsMeetSemidistributive.dual {L : Type*} [Lattice L] [IsMeetSemidistributive L] :
    IsJoinSemidistributive Lᵒᵈ :=
  inferInstance

/-- Dot-notation dual transfer for `Order.IsSemidistributive`. -/
theorem IsSemidistributive.dual {L : Type*} [Lattice L] [IsSemidistributive L] :
    IsSemidistributive Lᵒᵈ :=
  inferInstance

/-- Order-dual equivalence for join-semidistributivity. -/
theorem isJoinSemidistributive_orderDual_iff {L : Type*} [Lattice L] :
    IsJoinSemidistributive Lᵒᵈ ↔ IsMeetSemidistributive L :=
  Lattice.isJoinSemidistributive_toDual_iff

/-- Order-dual equivalence for meet-semidistributivity. -/
theorem isMeetSemidistributive_orderDual_iff {L : Type*} [Lattice L] :
    IsMeetSemidistributive Lᵒᵈ ↔ IsJoinSemidistributive L :=
  Lattice.isMeetSemidistributive_toDual_iff

/-- Order-dual equivalence for semidistributivity. -/
theorem isSemidistributive_orderDual_iff {L : Type*} [Lattice L] :
    IsSemidistributive Lᵒᵈ ↔ IsSemidistributive L :=
  Lattice.isSemidistributive_toDual_iff

/-- Closed intervals in a join-semidistributive lattice are join-semidistributive. -/
theorem IsJoinSemidistributive.Icc {L : Type*} [Lattice L] [IsJoinSemidistributive L]
    (a b : L) : IsJoinSemidistributive (Set.Icc a b) :=
  inferInstance

/-- Closed intervals in a meet-semidistributive lattice are meet-semidistributive. -/
theorem IsMeetSemidistributive.Icc {L : Type*} [Lattice L] [IsMeetSemidistributive L]
    (a b : L) : IsMeetSemidistributive (Set.Icc a b) :=
  inferInstance

/-- Closed intervals in a semidistributive lattice are semidistributive. -/
theorem IsSemidistributive.Icc {L : Type*} [Lattice L] [IsSemidistributive L]
    (a b : L) : IsSemidistributive (Set.Icc a b) :=
  inferInstance

/-- Every distributive lattice is semidistributive. -/
theorem DistribLattice.toIsSemidistributive {L : Type*} [DistribLattice L] :
    IsSemidistributive L :=
  inferInstance

/-- Every atom (`⊥ ⋖ a`) in a meet-semidistributive lattice with bottom is join-prime. -/
theorem IsMeetSemidistributive.supPrime_of_covBy_bot {L : Type*} [Lattice L] [OrderBot L]
    [IsMeetSemidistributive L] {a : L} (ha : ⊥ ⋖ a) : SupPrime a := by
  refine ⟨fun hmin => ha.lt.not_ge (hmin ha.le), fun b c hbc => ?_⟩
  by_contra! hnot
  have hab : a ⊓ b = ⊥ :=
    (ha.eq_or_eq bot_le inf_le_left).resolve_right fun h => hnot.1 (inf_eq_left.1 h)
  have hac : a ⊓ c = ⊥ :=
    (ha.eq_or_eq bot_le inf_le_left).resolve_right fun h => hnot.2 (inf_eq_left.1 h)
  have hmeet : a ⊓ (b ⊔ c) = ⊥ := by
    rw [Lattice.IsMeetSemidistributive.inf_sup_eq_of_inf_eq (hab.trans hac.symm), hab]
  rw [inf_eq_left.2 hbc] at hmeet
  exact ha.lt.ne' hmeet

/-- Every coatom (`c ⋖ ⊤`) in a join-semidistributive lattice with top is meet-prime. -/
theorem IsJoinSemidistributive.infPrime_of_covBy_top {L : Type*} [Lattice L] [OrderTop L]
    [IsJoinSemidistributive L] {c : L} (hc : c ⋖ ⊤) : InfPrime c :=
  (IsMeetSemidistributive.supPrime_of_covBy_bot (L := Lᵒᵈ) hc.toDual).ofDual

/-- A finite lattice `L` is join-semidistributive iff for every `a ≤ b`, `{w | a ⊔ w = b}`
has a unique minimal element. -/
theorem isJoinSemidistributive_iff_existsUnique_minimal {L : Type*} [Lattice L] [Finite L] :
    IsJoinSemidistributive L ↔
      ∀ a b : L, a ≤ b → ∃! w : L, Minimal (fun u : L => a ⊔ u = b) w := by
  constructor
  · intro _ a b hab
    obtain ⟨w, hw_mem, hw_min⟩ :=
      Set.Finite.exists_minimal (Set.toFinite {u : L | a ⊔ u = b}) ⟨b, sup_eq_right.2 hab⟩
    refine ⟨w, ⟨hw_mem, fun u hu huw => hw_min hu huw⟩, fun w' ⟨hw'_mem, hw'_min⟩ => ?_⟩
    have hinf : a ⊔ (w ⊓ w') = b := by
      rw [Lattice.IsJoinSemidistributive.sup_inf_eq_of_sup_eq (hw_mem.trans hw'_mem.symm), hw_mem]
    exact le_antisymm ((hw'_min hinf inf_le_right).trans inf_le_left)
      ((hw_min hinf inf_le_left).trans inf_le_right)
  · refine fun h => ⟨fun x y z hxyz => ?_⟩
    set b := x ⊔ y
    obtain ⟨w, _, hw_uniq⟩ := h x b le_sup_left
    let S : Set L := {u : L | x ⊔ u = b}
    obtain ⟨w₁, hw₁y, hw₁_mem, hw₁_min⟩ :=
      Set.Finite.exists_le_minimal (Set.toFinite S) (rfl : y ∈ S)
    obtain ⟨w₂, hw₂z, hw₂_mem, hw₂_min⟩ :=
      Set.Finite.exists_le_minimal (Set.toFinite S) (hxyz.symm : z ∈ S)
    have hw₁_eq : w₁ = w := hw_uniq w₁ ⟨hw₁_mem, fun u hu huw => hw₁_min hu huw⟩
    have hw₂_eq : w₂ = w := hw_uniq w₂ ⟨hw₂_mem, fun u hu huw => hw₂_min hu huw⟩
    exact le_antisymm (sup_le le_sup_left (inf_le_left.trans le_sup_right))
      ((hw₁_eq ▸ hw₁_mem) ▸ sup_le_sup_left (le_inf (hw₁_eq ▸ hw₁y) (hw₂_eq ▸ hw₂z)) x)

/-- A finite lattice `L` is meet-semidistributive iff for every `a ≤ b`, `{w | b ⊓ w = a}`
has a unique maximal element. -/
theorem isMeetSemidistributive_iff_existsUnique_maximal {L : Type*} [Lattice L] [Finite L] :
    IsMeetSemidistributive L ↔
      ∀ a b : L, a ≤ b → ∃! w : L, Maximal (fun u : L => b ⊓ u = a) w := by
  rw [← isJoinSemidistributive_orderDual_iff, isJoinSemidistributive_iff_existsUnique_minimal]
  constructor
  · intro h a b hab
    obtain ⟨w, hw, hw_uniq⟩ := h (OrderDual.toDual b) (OrderDual.toDual a) hab
    refine ⟨OrderDual.ofDual w, ⟨congrArg OrderDual.ofDual hw.1,
      fun u hu hwu => hw.2 (congrArg OrderDual.toDual hu) hwu⟩, fun w' hw' => ?_⟩
    exact OrderDual.toDual.injective (hw_uniq (OrderDual.toDual w')
      ⟨congrArg OrderDual.toDual hw'.1, fun u hu hwu => hw'.2 (congrArg OrderDual.ofDual hu) hwu⟩)
  · intro h a b hab
    obtain ⟨w, hw, hw_uniq⟩ := h (OrderDual.ofDual b) (OrderDual.ofDual a) hab
    refine ⟨OrderDual.toDual w, ⟨congrArg OrderDual.toDual hw.1,
      fun u hu hwu => hw.2 (congrArg OrderDual.ofDual hu) hwu⟩, fun w' hw' => ?_⟩
    exact OrderDual.ofDual.injective (hw_uniq (OrderDual.ofDual w')
      ⟨congrArg OrderDual.ofDual hw'.1, fun u hu hwu => hw'.2 (congrArg OrderDual.toDual hu) hwu⟩)

end Semidistributive

/-! ### Left modularity, extremal lattices, and trim lattices -/

section TrimLattices

/-- An element `x : L` is *left modular* if `(y ⊔ x) ⊓ z = y ⊔ (x ⊓ z)` for all `y ≤ z`. -/
@[expose] def IsLeftModular {L : Type*} [Lattice L] (x : L) : Prop :=
  ∀ y z : L, y ≤ z → (y ⊔ x) ⊓ z = y ⊔ (x ⊓ z)

/-- Definitional unfolding of `Order.IsLeftModular`. -/
lemma isLeftModular_def {L : Type*} [Lattice L] (x : L) :
    IsLeftModular x = ∀ y z : L, y ≤ z → (y ⊔ x) ⊓ z = y ⊔ (x ⊓ z) := rfl

/-- Characterization of `Order.IsLeftModular`. -/
lemma isLeftModular_iff {L : Type*} [Lattice L] {x : L} :
    IsLeftModular x ↔ ∀ y z : L, y ≤ z → (y ⊔ x) ⊓ z = y ⊔ (x ⊓ z) := Iff.rfl

/-- The bottom element `⊥` is left modular. -/
theorem isLeftModular_bot {L : Type*} [Lattice L] [OrderBot L] : IsLeftModular (⊥ : L) :=
  fun y z hyz => by simp [hyz]

/-- The top element `⊤` is left modular. -/
theorem isLeftModular_top {L : Type*} [Lattice L] [OrderTop L] : IsLeftModular (⊤ : L) :=
  fun y z hyz => by simp [hyz]

/-- Left modularity is self-dual: `IsLeftModular x → IsLeftModular (toDual x)`. -/
theorem IsLeftModular.dual {L : Type*} [Lattice L] {x : L} (hx : IsLeftModular x) :
    IsLeftModular (OrderDual.toDual x) := by
  intro y z hyz
  apply OrderDual.ofDual.injective
  change (OrderDual.ofDual y ⊓ x) ⊔ OrderDual.ofDual z =
    OrderDual.ofDual y ⊓ (x ⊔ OrderDual.ofDual z)
  rw [sup_comm (OrderDual.ofDual y ⊓ x), inf_comm (OrderDual.ofDual y) x,
    inf_comm (OrderDual.ofDual y), sup_comm x (OrderDual.ofDual z),
    hx (OrderDual.ofDual z) (OrderDual.ofDual y) hyz]

/-- Left modularity transfers back from `Lᵒᵈ` to `L`. -/
theorem IsLeftModular.ofDual {L : Type*} [Lattice L] {x : Lᵒᵈ} (hx : IsLeftModular x) :
    IsLeftModular (OrderDual.ofDual x) := hx.dual

/-- Order-dual equivalence for `Order.IsLeftModular`. -/
theorem isLeftModular_toDual_iff {L : Type*} [Lattice L] {x : L} :
    IsLeftModular (OrderDual.toDual x) ↔ IsLeftModular x := ⟨fun h => h.ofDual, fun h => h.dual⟩

/-- Every element of a modular lattice is left modular. -/
theorem _root_.IsModularLattice.isLeftModular {L : Type*} [Lattice L] [IsModularLattice L]
    (x : L) : IsLeftModular x := fun _ _ hyz => sup_inf_assoc_of_le x hyz

/-- A bounded lattice `L` is *left modular* if it admits a saturated chain from `⊥` to `⊤`
whose elements are all left modular. -/
class IsLeftModularLattice (L : Type*) [Lattice L] [BoundedOrder L] : Prop where
  /-- Existence of a maximal chain of left modular elements from `⊥` to `⊤`. -/
  exists_saturatedChain_isLeftModular :
    ∃ (n : ℕ) (c : ℕ → L),
      c 0 = ⊥ ∧ c n = ⊤ ∧ (∀ i < n, c i ⋖ c (i + 1)) ∧ ∀ i ≤ n, IsLeftModular (c i)

/-- Characterization of `Order.IsLeftModularLattice`. -/
theorem isLeftModularLattice_iff {L : Type*} [Lattice L] [BoundedOrder L] :
    IsLeftModularLattice L ↔
      ∃ (n : ℕ) (c : ℕ → L),
        c 0 = ⊥ ∧ c n = ⊤ ∧ (∀ i < n, c i ⋖ c (i + 1)) ∧ ∀ i ≤ n, IsLeftModular (c i) :=
  ⟨fun h => h.exists_saturatedChain_isLeftModular, fun h => ⟨h⟩⟩

/-- Definitional unfolding of `Order.IsLeftModularLattice`. -/
lemma isLeftModularLattice_def (L : Type*) [Lattice L] [BoundedOrder L] :
    IsLeftModularLattice L =
      (∃ (n : ℕ) (c : ℕ → L),
        c 0 = ⊥ ∧ c n = ⊤ ∧ (∀ i < n, c i ⋖ c (i + 1)) ∧ ∀ i ≤ n, IsLeftModular (c i)) :=
  propext isLeftModularLattice_iff

/-- A bounded lattice `L` is *extremal* if it admits a saturated chain from `⊥` to `⊤` of
maximum chain length `n` equal to both the join-irreducible and meet-irreducible counts. -/
class IsExtremalLattice (L : Type*) [Lattice L] [BoundedOrder L] : Prop where
  /-- Existence of a saturated chain of maximum length `n = |JoinIrr(L)| = |MeetIrr(L)|`. -/
  exists_extremal_chain :
    ∃ (n : ℕ) (c : ℕ → L),
      c 0 = ⊥ ∧ c n = ⊤ ∧ (∀ i < n, c i ⋖ c (i + 1)) ∧
        (∀ (m : ℕ) (d : Fin (m + 1) → L), StrictMono d → m ≤ n) ∧
        Nat.card {j : L // SupIrred j} = n ∧ Nat.card {m : L // InfIrred m} = n

/-- Characterization of `Order.IsExtremalLattice`. -/
theorem isExtremalLattice_iff {L : Type*} [Lattice L] [BoundedOrder L] :
    IsExtremalLattice L ↔
      ∃ (n : ℕ) (c : ℕ → L),
        c 0 = ⊥ ∧ c n = ⊤ ∧ (∀ i < n, c i ⋖ c (i + 1)) ∧
          (∀ (m : ℕ) (d : Fin (m + 1) → L), StrictMono d → m ≤ n) ∧
          Nat.card {j : L // SupIrred j} = n ∧ Nat.card {m : L // InfIrred m} = n :=
  ⟨fun h => h.exists_extremal_chain, fun h => ⟨h⟩⟩

/-- Definitional unfolding of `Order.IsExtremalLattice`. -/
lemma isExtremalLattice_def (L : Type*) [Lattice L] [BoundedOrder L] :
    IsExtremalLattice L =
      (∃ (n : ℕ) (c : ℕ → L),
        c 0 = ⊥ ∧ c n = ⊤ ∧ (∀ i < n, c i ⋖ c (i + 1)) ∧
          (∀ (m : ℕ) (d : Fin (m + 1) → L), StrictMono d → m ≤ n) ∧
          Nat.card {j : L // SupIrred j} = n ∧ Nat.card {m : L // InfIrred m} = n) :=
  propext isExtremalLattice_iff

/-- A bounded lattice `L` is *trim* if it is both extremal and left modular. -/
class IsTrimLattice (L : Type*) [Lattice L] [BoundedOrder L] : Prop extends
    IsExtremalLattice L, IsLeftModularLattice L

/-- Characterization of `Order.IsTrimLattice`. -/
theorem isTrimLattice_iff {L : Type*} [Lattice L] [BoundedOrder L] :
    IsTrimLattice L ↔ IsExtremalLattice L ∧ IsLeftModularLattice L :=
  ⟨fun h => ⟨h.toIsExtremalLattice, h.toIsLeftModularLattice⟩, fun ⟨_, _⟩ => ⟨⟩⟩

/-- Definitional unfolding of `Order.IsTrimLattice`. -/
lemma isTrimLattice_def (L : Type*) [Lattice L] [BoundedOrder L] :
    IsTrimLattice L = (IsExtremalLattice L ∧ IsLeftModularLattice L) := propext isTrimLattice_iff

private lemma rev_chain_covBy {L : Type*} [Preorder L] {n : ℕ} {c : ℕ → L}
    (hcov : ∀ i < n, c i ⋖ c (i + 1)) :
    ∀ i < n, OrderDual.toDual (c (n - i)) ⋖ OrderDual.toDual (c (n - (i + 1))) := by
  intro i hi
  rw [toDual_covBy_toDual_iff]
  have hlt : n - (i + 1) < n := by omega
  have hadd : n - (i + 1) + 1 = n - i := by omega
  rw [← hadd]
  exact hcov (n - (i + 1)) hlt

private lemma card_supIrred_orderDual {L : Type*} [Lattice L] :
    Nat.card {j : Lᵒᵈ // SupIrred j} = Nat.card {m : L // InfIrred m} :=
  Nat.card_congr ⟨fun j => ⟨OrderDual.ofDual j.val, j.property⟩, fun m => ⟨OrderDual.toDual m.val,
      m.property⟩,
    fun _ => rfl, fun _ => rfl⟩

private lemma card_infIrred_orderDual {L : Type*} [Lattice L] :
    Nat.card {m : Lᵒᵈ // InfIrred m} = Nat.card {j : L // SupIrred j} :=
  Nat.card_congr ⟨fun m => ⟨OrderDual.ofDual m.val, m.property⟩, fun j => ⟨OrderDual.toDual j.val,
      j.property⟩,
    fun _ => rfl, fun _ => rfl⟩

/-- The order dual of a left modular lattice is left modular. -/
instance instIsLeftModularLatticeOrderDual {L : Type*} [Lattice L] [BoundedOrder L]
    [IsLeftModularLattice L] : IsLeftModularLattice Lᵒᵈ where
  exists_saturatedChain_isLeftModular := by
    obtain ⟨n, c, hc0, hcn, hcov, hlm⟩ :=
      IsLeftModularLattice.exists_saturatedChain_isLeftModular (L := L)
    refine ⟨n, fun i => OrderDual.toDual (c (n - i)), ?_, ?_, rev_chain_covBy hcov, ?_⟩
    · simp [hcn]
    · simp [hc0]
    · exact fun i hi => (hlm (n - i) (Nat.sub_le n i)).dual

/-- Dot-notation dual transfer for `Order.IsLeftModularLattice`. -/
theorem IsLeftModularLattice.dual {L : Type*} [Lattice L] [BoundedOrder L]
    [IsLeftModularLattice L] : IsLeftModularLattice Lᵒᵈ := inferInstance

/-- The order dual of an extremal lattice is extremal. -/
instance instIsExtremalLatticeOrderDual {L : Type*} [Lattice L] [BoundedOrder L]
    [IsExtremalLattice L] : IsExtremalLattice Lᵒᵈ where
  exists_extremal_chain := by
    obtain ⟨n, c, hc0, hcn, hcov, hmax, hJ, hM⟩ :=
      IsExtremalLattice.exists_extremal_chain (L := L)
    refine ⟨n, fun i => OrderDual.toDual (c (n - i)), ?_, ?_, rev_chain_covBy hcov, ?_, ?_, ?_⟩
    · simp [hcn]
    · simp [hc0]
    · exact fun m d hd => hmax m (fun i => OrderDual.ofDual (d i.rev)) fun i j hij =>
        OrderDual.ofDual_lt_ofDual.2 (hd (Fin.rev_lt_rev.2 hij))
    · rw [card_supIrred_orderDual, hM]
    · rw [card_infIrred_orderDual, hJ]

/-- Dot-notation dual transfer for `Order.IsExtremalLattice`. -/
theorem IsExtremalLattice.dual {L : Type*} [Lattice L] [BoundedOrder L]
    [IsExtremalLattice L] : IsExtremalLattice Lᵒᵈ := inferInstance

/-- The order dual of a trim lattice is trim. -/
instance instIsTrimLatticeOrderDual {L : Type*} [Lattice L] [BoundedOrder L]
    [IsTrimLattice L] : IsTrimLattice Lᵒᵈ where

/-- Dot-notation dual transfer for `Order.IsTrimLattice`. -/
theorem IsTrimLattice.dual {L : Type*} [Lattice L] [BoundedOrder L]
    [IsTrimLattice L] : IsTrimLattice Lᵒᵈ := inferInstance

/-- In any finite lattice, a strict chain `d : Fin (m + 1) → L` has `m ≤ |JoinIrr(L)|`. -/
theorem strictMono_length_le_card_supIrred {L : Type*} [Lattice L] [BoundedOrder L] [Finite L]
    {m : ℕ} {d : Fin (m + 1) → L} (hd : StrictMono d) :
    m ≤ Nat.card {j : L // SupIrred j} := by
  classical
  have hex : ∀ i : Fin m, ∃ j : {j : L // SupIrred j},
      j.val ≤ d i.succ ∧ ¬ j.val ≤ d i.castSucc := by
    intro i
    obtain ⟨s, hs_sup, hs_irred⟩ := exists_supIrred_decomposition (d i.succ)
    have hnot : ∃ j ∈ s, ¬ j ≤ d i.castSucc := by
      by_contra! hle
      exact (hd (Fin.castSucc_lt_succ (i := i))).not_ge (hs_sup ▸ Finset.sup_le hle)
    obtain ⟨j, hj_mem, hj_not⟩ := hnot
    exact ⟨⟨j, hs_irred hj_mem⟩, hs_sup ▸ Finset.le_sup (f := id) hj_mem, hj_not⟩
  let f : Fin m → {j : L // SupIrred j} := fun i => (hex i).choose
  have hf_inj : Function.Injective f := by
    intro i₁ i₂ hfeq
    have hval : (f i₁).val = (f i₂).val := congrArg Subtype.val hfeq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact (hex i₂).choose_spec.2 (hval ▸ ((hex i₁).choose_spec.1.trans (hd.monotone hlt)))
    · exact (hex i₁).choose_spec.2 (hval.symm ▸ ((hex i₂).choose_spec.1.trans (hd.monotone hlt)))
  simpa using Nat.card_le_card_of_injective f hf_inj

/-- In any finite lattice, a strict chain `d : Fin (m + 1) → L` has `m ≤ |MeetIrr(L)|`. -/
theorem strictMono_length_le_card_infIrred {L : Type*} [Lattice L] [BoundedOrder L] [Finite L]
    {m : ℕ} {d : Fin (m + 1) → L} (hd : StrictMono d) :
    m ≤ Nat.card {m' : L // InfIrred m'} := by
  let d' : Fin (m + 1) → Lᵒᵈ := fun i => OrderDual.toDual (d i.rev)
  have hd' : StrictMono d' := fun i j hij =>
    OrderDual.toDual_lt_toDual.2 (hd (Fin.rev_lt_rev.2 hij))
  simpa [card_supIrred_orderDual] using strictMono_length_le_card_supIrred hd'

private lemma strictMono_of_covBy_chain {L : Type*} [Preorder L] {n : ℕ} {c : ℕ → L}
    (hcov : ∀ i < n, c i ⋖ c (i + 1)) :
    StrictMono (fun i : Fin (n + 1) => c i) := by
  have hstep : ∀ (b a : ℕ), b ≤ n → a < b → c a < c b := by
    intro b
    induction b with
    | zero => intro a _ ha; exact (Nat.not_lt_zero a ha).elim
    | succ b ih =>
      intro a hb ha
      rcases Nat.lt_succ_iff_lt_or_eq.1 ha with hab | rfl
      · exact (ih a (Nat.le_of_succ_le hb) hab).trans (hcov b hb).lt
      · exact (hcov a hb).lt
  exact fun _ j hij => hstep j _ (Nat.lt_succ_iff.1 j.isLt) hij

/-- Any saturated chain of length `n` in a finite lattice satisfies `n ≤ |JoinIrr(L)|`. -/
theorem saturatedChain_length_le_card_supIrred {L : Type*} [Lattice L] [BoundedOrder L] [Finite L]
    {n : ℕ} {c : ℕ → L} (hcov : ∀ i < n, c i ⋖ c (i + 1)) :
    n ≤ Nat.card {j : L // SupIrred j} :=
  strictMono_length_le_card_supIrred (strictMono_of_covBy_chain hcov)

/-- Any saturated chain of length `n` in a finite lattice satisfies `n ≤ |MeetIrr(L)|`. -/
theorem saturatedChain_length_le_card_infIrred {L : Type*} [Lattice L] [BoundedOrder L] [Finite L]
    {n : ℕ} {c : ℕ → L} (hcov : ∀ i < n, c i ⋖ c (i + 1)) :
    n ≤ Nat.card {m : L // InfIrred m} :=
  strictMono_length_le_card_infIrred (strictMono_of_covBy_chain hcov)

/-- A finite bounded lattice is extremal iff it admits a saturated chain from `⊥` to `⊤` of
length `n = |JoinIrr(L)| = |MeetIrr(L)|`. -/
theorem isExtremalLattice_iff_exists_saturatedChain {L : Type*} [Lattice L] [BoundedOrder L]
    [Finite L] :
    IsExtremalLattice L ↔
      ∃ (n : ℕ) (c : ℕ → L),
        c 0 = ⊥ ∧ c n = ⊤ ∧ (∀ i < n, c i ⋖ c (i + 1)) ∧
          Nat.card {j : L // SupIrred j} = n ∧ Nat.card {m : L // InfIrred m} = n := by
  refine ⟨fun ⟨⟨n, c, hc0, hcn, hcov, _, hJ, hM⟩⟩ => ⟨n, c, hc0, hcn, hcov, hJ, hM⟩, ?_⟩
  rintro ⟨n, c, hc0, hcn, hcov, hJ, hM⟩
  exact ⟨⟨n, c, hc0, hcn, hcov,
    fun m d hd => (strictMono_length_le_card_supIrred hd).trans_eq hJ, hJ, hM⟩⟩

end TrimLattices

/-! ### Decidability instances and concrete witnesses -/

section Decidable

/-- Computable `Decidable` instance for `Order.IsPrimePair` on a finite lattice. -/
instance instDecidableIsPrimePair {L : Type*} [Lattice L] [Fintype L]
    [DecidableRel (· ≤ · : L → L → Prop)] (j m : L) : Decidable (IsPrimePair j m) :=
  decidable_of_iff (∀ x : L, (x ≤ m ∧ ¬ j ≤ x) ∨ (¬ x ≤ m ∧ j ≤ x)) isPrimePair_iff.symm

/-- Computable `Decidable` instance for `Order.IsLeftModular` on a finite lattice. -/
instance instDecidableIsLeftModular {L : Type*} [Lattice L] [Fintype L] [DecidableEq L]
    [DecidableRel (· ≤ · : L → L → Prop)] (x : L) : Decidable (IsLeftModular x) :=
  decidable_of_iff (∀ y z : L, y ≤ z → (y ⊔ x) ⊓ z = y ⊔ (x ⊓ z)) isLeftModular_iff.symm

/-- Computable `Decidable` instance for `Order.IsJoinSemidistributive` on a finite lattice. -/
instance instDecidableIsJoinSemidistributive {L : Type*} [Lattice L] [Fintype L]
    [DecidableEq L] : Decidable (IsJoinSemidistributive L) :=
  decidable_of_iff (∀ x y z : L, x ⊔ y = x ⊔ z → x ⊔ (y ⊓ z) = x ⊔ y)
    isJoinSemidistributive_iff.symm

/-- Computable `Decidable` instance for `Order.IsMeetSemidistributive` on a finite lattice. -/
instance instDecidableIsMeetSemidistributive {L : Type*} [Lattice L] [Fintype L]
    [DecidableEq L] : Decidable (IsMeetSemidistributive L) :=
  decidable_of_iff (∀ x y z : L, x ⊓ y = x ⊓ z → x ⊓ (y ⊔ z) = x ⊓ y)
    isMeetSemidistributive_iff.symm

/-- Computable `Decidable` instance for `Order.IsSemidistributive` on a finite lattice. -/
instance instDecidableIsSemidistributive {L : Type*} [Lattice L] [Fintype L]
    [DecidableEq L] : Decidable (IsSemidistributive L) :=
  decidable_of_iff (IsJoinSemidistributive L ∧ IsMeetSemidistributive L)
    isSemidistributive_iff.symm

/-- Existence of a saturated chain of length `k` from `x` to `⊤`. -/
@[expose] protected def hasSatChainOfLen {L : Type*} [Preorder L] [OrderTop L]
    (k : ℕ) (x : L) : Prop :=
  Nat.rec (fun x : L => x = ⊤) (fun _ ih x => ∃ y : L, x ⋖ y ∧ ih y) k x

/-- Definitional unfolding of `Order.hasSatChainOfLen`. -/
lemma hasSatChainOfLen_def {L : Type*} [Preorder L] [OrderTop L] (k : ℕ) (x : L) :
    Order.hasSatChainOfLen k x =
      Nat.rec (fun x : L => x = ⊤) (fun _ ih x => ∃ y : L, x ⋖ y ∧ ih y) k x := rfl

/-- Base case `k = 0` for `Order.hasSatChainOfLen`. -/
@[simp, grind =] lemma hasSatChainOfLen_zero {L : Type*} [Preorder L] [OrderTop L] (x : L) :
    Order.hasSatChainOfLen 0 x ↔ x = ⊤ := Iff.rfl

/-- Step case `k + 1` for `Order.hasSatChainOfLen`. -/
@[simp, grind =] lemma hasSatChainOfLen_succ {L : Type*} [Preorder L] [OrderTop L]
    (k : ℕ) (x : L) :
    Order.hasSatChainOfLen (k + 1) x ↔ ∃ y : L, x ⋖ y ∧ Order.hasSatChainOfLen k y := Iff.rfl

/-- Equivalence between `Order.hasSatChainOfLen k x` and a saturated chain from `x` to `⊤`. -/
protected theorem hasSatChainOfLen_iff {L : Type*} [Preorder L] [OrderTop L] :
    ∀ (k : ℕ) (x : L), Order.hasSatChainOfLen k x ↔
      ∃ c : ℕ → L, c 0 = x ∧ c k = ⊤ ∧ ∀ i < k, c i ⋖ c (i + 1)
  | 0, x => ⟨fun h => ⟨fun _ => ⊤, h.symm, rfl, fun i hi => (Nat.not_lt_zero i hi).elim⟩,
      fun ⟨_, hc0, hctop, _⟩ => hc0.symm.trans hctop⟩
  | k + 1, x => by
    refine ⟨?_, ?_⟩
    · rintro ⟨y, hxy, hy⟩
      obtain ⟨c, hc0, hck, hcov⟩ := (Order.hasSatChainOfLen_iff k y).1 hy
      refine ⟨fun i => Nat.casesOn i x c, rfl, hck, fun i hi => ?_⟩
      rcases i with _ | j
      · simpa [hc0] using hxy
      · exact hcov j (Nat.succ_lt_succ_iff.1 hi)
    · rintro ⟨c, hc0, hck, hcov⟩
      exact ⟨c 1, hc0 ▸ hcov 0 (Nat.zero_lt_succ k), (Order.hasSatChainOfLen_iff k (c 1)).2
        ⟨fun i => c (i + 1), rfl, hck, fun i hi => hcov (i + 1) (Nat.succ_lt_succ hi)⟩⟩

/-- Existence of a saturated chain of left modular elements from `x` to `⊤` within `k` steps. -/
@[expose] protected def hasLeftModChain {L : Type*} [Lattice L] [OrderTop L]
    (k : ℕ) (x : L) : Prop :=
  Nat.rec (fun x : L => x = ⊤)
    (fun _ ih x => x = ⊤ ∨ ∃ y : L, x ⋖ y ∧ IsLeftModular y ∧ ih y) k x

/-- Definitional unfolding of `Order.hasLeftModChain`. -/
lemma hasLeftModChain_def {L : Type*} [Lattice L] [OrderTop L] (k : ℕ) (x : L) :
    Order.hasLeftModChain k x =
      Nat.rec (fun x : L => x = ⊤)
        (fun _ ih x => x = ⊤ ∨ ∃ y : L, x ⋖ y ∧ IsLeftModular y ∧ ih y) k x := rfl

/-- Base case `k = 0` for `Order.hasLeftModChain`. -/
@[simp, grind =] lemma hasLeftModChain_zero {L : Type*} [Lattice L] [OrderTop L] (x : L) :
    Order.hasLeftModChain 0 x ↔ x = ⊤ := Iff.rfl

/-- Step case `k + 1` for `Order.hasLeftModChain`. -/
@[simp, grind =] lemma hasLeftModChain_succ {L : Type*} [Lattice L] [OrderTop L]
    (k : ℕ) (x : L) :
    Order.hasLeftModChain (k + 1) x ↔
      x = ⊤ ∨ ∃ y : L, x ⋖ y ∧ IsLeftModular y ∧ Order.hasLeftModChain k y := Iff.rfl

private lemma exists_leftModChain_of_hasLeftModChain {L : Type*} [Lattice L] [OrderTop L] :
    ∀ (k : ℕ) (x : L), Order.hasLeftModChain k x → IsLeftModular x →
      ∃ (n : ℕ) (c : ℕ → L),
        c 0 = x ∧ c n = ⊤ ∧ (∀ i < n, c i ⋖ c (i + 1)) ∧ ∀ i ≤ n, IsLeftModular (c i)
  | 0, x, hx, hlm => ⟨0, fun _ => ⊤, hx.symm, rfl, fun i hi => (Nat.not_lt_zero i hi).elim,
      fun i hi => Nat.eq_zero_of_le_zero hi ▸ hx ▸ hlm⟩
  | k + 1, x, hx, hlm => by
    rcases hx with rfl | ⟨y, hxy, hy_lm, hy_chain⟩
    · exact ⟨0, fun _ => ⊤, rfl, rfl, fun i hi => (Nat.not_lt_zero i hi).elim,
        fun i hi => Nat.eq_zero_of_le_zero hi ▸ hlm⟩
    · obtain ⟨n, c, hc0, hcn, hcov, hclm⟩ :=
        exists_leftModChain_of_hasLeftModChain k y hy_chain hy_lm
      refine ⟨n + 1, fun i => Nat.casesOn i x c, rfl, hcn, fun i hi => ?_, fun i hi => ?_⟩
      · rcases i with _ | j
        · simpa [hc0] using hxy
        · exact hcov j (Nat.succ_lt_succ_iff.1 hi)
      · rcases i with _ | j
        · exact hlm
        · exact hclm j (Nat.succ_le_succ_iff.1 hi)

private lemma hasLeftModChain_of_exists {L : Type*} [Lattice L] [OrderTop L] :
    ∀ (k n : ℕ) (x : L) (c : ℕ → L), n ≤ k →
      c 0 = x → c n = ⊤ → (∀ i < n, c i ⋖ c (i + 1)) → (∀ i ≤ n, IsLeftModular (c i)) →
      Order.hasLeftModChain k x
  | 0, _n, _x, _c, hnk, hc0, hcn, _, _ => (Nat.eq_zero_of_le_zero hnk ▸ hc0).symm.trans hcn
  | _k + 1, 0, _x, _c, _, hc0, hcn, _, _ => Or.inl (hc0.symm.trans hcn)
  | k + 1, m + 1, _x, c, hmk, hc0, hcn, hcov, hlm =>
    Or.inr ⟨c 1, hc0 ▸ hcov 0 (Nat.zero_lt_succ m), hlm 1 (Nat.succ_le_succ (Nat.zero_le m)),
      hasLeftModChain_of_exists k m (c 1) (fun i => c (i + 1)) (Nat.succ_le_succ_iff.1 hmk)
        rfl hcn (fun i hi => hcov (i + 1) (Nat.succ_lt_succ hi))
        (fun i hi => hlm (i + 1) (Nat.succ_le_succ hi))⟩

/-- Equivalence between `Order.IsLeftModularLattice L` and `Order.hasLeftModChain` from `⊥`. -/
protected theorem isLeftModularLattice_iff_hasLeftModChain {L : Type*} [Lattice L] [BoundedOrder L]
    [Fintype L] : IsLeftModularLattice L ↔ Order.hasLeftModChain (Fintype.card L) (⊥ : L) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨n, c, hc0, hcn, hcov, hlm⟩⟩
    have hcard : n + 1 ≤ Fintype.card L := by
      simpa using Fintype.card_le_of_injective (fun i : Fin (n + 1) => c i)
        (strictMono_of_covBy_chain hcov).injective
    exact hasLeftModChain_of_exists (Fintype.card L) n ⊥ c (Nat.le_of_succ_le hcard)
      hc0 hcn hcov hlm
  · intro h
    obtain ⟨n, c, hc0, hcn, hcov, hlm⟩ :=
      exists_leftModChain_of_hasLeftModChain (Fintype.card L) ⊥ h isLeftModular_bot
    exact ⟨⟨n, c, hc0, hcn, hcov, hlm⟩⟩

/-- Computable `Decidable` instance for `Order.IsLeftModularLattice` on a finite lattice. -/
instance instDecidableIsLeftModularLattice {L : Type*} [Lattice L] [BoundedOrder L]
    [Fintype L] [DecidableEq L] [DecidableRel (· ≤ · : L → L → Prop)] :
    Decidable (IsLeftModularLattice L) :=
  have : DecidableRel (· < · : L → L → Prop) :=
    fun a b => decidable_of_iff (a ≤ b ∧ ¬ b ≤ a) lt_iff_le_not_ge.symm
  have : DecidableRel (· ⋖ · : L → L → Prop) :=
    fun a b => decidable_of_iff (a < b ∧ ∀ c : L, a < c → ¬ c < b)
      (Iff.rfl : (a < b ∧ ∀ c : L, a < c → ¬ c < b) ↔ a ⋖ b)
  let rec go : (k : ℕ) → (x : L) → Decidable (Order.hasLeftModChain k x)
    | 0, x => inferInstanceAs (Decidable (x = ⊤))
    | k + 1, x =>
      have := go k
      inferInstanceAs
        (Decidable (x = ⊤ ∨ ∃ y : L, x ⋖ y ∧ IsLeftModular y ∧ Order.hasLeftModChain k y))
  have := go (Fintype.card L) ⊥
  decidable_of_iff (Order.hasLeftModChain (Fintype.card L) (⊥ : L))
    Order.isLeftModularLattice_iff_hasLeftModChain.symm

/-- Computable `Decidable` instance for `Order.IsExtremalLattice` on a finite lattice. -/
instance instDecidableIsExtremalLattice {L : Type*} [Lattice L] [BoundedOrder L]
    [Fintype L] [DecidableEq L] [DecidableRel (· ≤ · : L → L → Prop)] :
    Decidable (IsExtremalLattice L) :=
  have : DecidableRel (· < · : L → L → Prop) :=
    fun a b => decidable_of_iff (a ≤ b ∧ ¬ b ≤ a) lt_iff_le_not_ge.symm
  have : DecidableRel (· ⋖ · : L → L → Prop) :=
    fun a b => decidable_of_iff (a < b ∧ ∀ c : L, a < c → ¬ c < b)
      (Iff.rfl : (a < b ∧ ∀ c : L, a < c → ¬ c < b) ↔ a ⋖ b)
  let decJ : DecidablePred (SupIrred : L → Prop) := fun j =>
    decidable_of_iff (j ≠ ⊥ ∧ ∀ a b : L, a ⊔ b = j → a = j ∨ b = j)
      (and_congr (by simp [isMin_iff_eq_bot]) Iff.rfl)
  let decM : DecidablePred (InfIrred : L → Prop) := fun m =>
    decidable_of_iff (m ≠ ⊤ ∧ ∀ a b : L, a ⊓ b = m → a = m ∨ b = m)
      (and_congr (by simp [isMax_iff_eq_top]) Iff.rfl)
  let rec go : (k : ℕ) → (x : L) → Decidable (Order.hasSatChainOfLen k x)
    | 0, x => inferInstanceAs (Decidable (x = ⊤))
    | k + 1, x =>
      have := go k
      inferInstanceAs (Decidable (∃ y : L, x ⋖ y ∧ Order.hasSatChainOfLen k y))
  let sJ : Finset L := @Finset.filter L SupIrred decJ Finset.univ
  let sM : Finset L := @Finset.filter L InfIrred decM Finset.univ
  have := go sJ.card ⊥
  decidable_of_iff (sJ.card = sM.card ∧ Order.hasSatChainOfLen sJ.card (⊥ : L))
    (by
      have hnJ : Nat.card {j : L // SupIrred j} = sJ.card := Nat.subtype_card sJ fun j =>
        (@Finset.mem_filter L SupIrred decJ Finset.univ j).trans (and_iff_right (Finset.mem_univ j))
      have hnM : Nat.card {m : L // InfIrred m} = sM.card := Nat.subtype_card sM fun m =>
        (@Finset.mem_filter L InfIrred decM Finset.univ m).trans (and_iff_right (Finset.mem_univ m))
      rw [isExtremalLattice_iff_exists_saturatedChain, Order.hasSatChainOfLen_iff, hnJ, hnM]
      refine ⟨fun ⟨hJM, c, hc0, hcn, hcov⟩ => ⟨sJ.card, c, hc0, hcn, hcov, rfl, hJM.symm⟩, ?_⟩
      rintro ⟨n, c, hc0, hcn, hcov, rfl, hM⟩
      exact ⟨hM.symm, c, hc0, hcn, hcov⟩)

/-- Computable `Decidable` instance for `Order.IsTrimLattice` on a finite lattice. -/
instance instDecidableIsTrimLattice {L : Type*} [Lattice L] [BoundedOrder L]
    [Fintype L] [DecidableEq L] [DecidableRel (· ≤ · : L → L → Prop)] :
    Decidable (IsTrimLattice L) :=
  decidable_of_iff (IsExtremalLattice L ∧ IsLeftModularLattice L) isTrimLattice_iff.symm

/-- The Boolean product `Bool × Bool` is semidistributive. -/
theorem isSemidistributive_bool_prod : IsSemidistributive (Bool × Bool) := inferInstance

/-- The Boolean product `Bool × Bool` is trim. -/
theorem isTrimLattice_bool_prod : IsTrimLattice (Bool × Bool) := by decide

/-- Transparent compatibility alias for `_root_.PentagonN5`. -/
abbrev PentagonN5 : Type := _root_.PentagonN5

namespace PentagonN5

/-- Bottom element `⊥` of `Order.PentagonN5`. -/
abbrev bot : Order.PentagonN5 := _root_.PentagonN5.bot

/-- Lower element `a` of the length-3 chain in `Order.PentagonN5`. -/
abbrev a : Order.PentagonN5 := _root_.PentagonN5.a

/-- Upper element `b` of the length-3 chain in `Order.PentagonN5`. -/
abbrev b : Order.PentagonN5 := _root_.PentagonN5.b

/-- Complementary element `c` in `Order.PentagonN5`. -/
abbrev c : Order.PentagonN5 := _root_.PentagonN5.c

/-- Top element `⊤` of `Order.PentagonN5`. -/
abbrev top : Order.PentagonN5 := _root_.PentagonN5.top

end PentagonN5

/-- The five-element pentagon lattice `Order.PentagonN5` is trim. -/
theorem isTrimLattice_pentagonN5 : IsTrimLattice PentagonN5 := by decide

/-- The five-element pentagon lattice `Order.PentagonN5` is not modular. -/
theorem not_isModularLattice_pentagonN5 : ¬ IsModularLattice PentagonN5 :=
  _root_.PentagonN5.not_isModularLattice

end Decidable

end Order
