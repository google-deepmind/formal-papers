module

public import PaperLib.Combinatorics.ConvexGeometry.JoinDimension
public import PaperLib.Order.Lattice.Semidistributive
public import Mathlib.Data.Set.Card
public import Mathlib.Order.ModularLattice

import Mathlib.Data.Fintype.Fin
import Mathlib.Order.Minimal
import Mathlib.Tactic.FinCases

/-!
# Lattice Structure of Convex Geometries

This module develops the lattice-theoretic structure of the closed-set lattice `c.Closeds` of a
finite convex geometry `c : ClosureOperator (Set α)`:

1. **Lower modularity criterion**: `Lattice.isLowerModularLattice_iff_inf_covBy_or_eq`,
   characterizing `IsLowerModularLattice L` by
   `a ⋖ b → a ⊓ z = b ⊓ z ∨ a ⊓ z ⋖ b ⊓ z`.
2. **Extreme points and upward covering**: `ClosureOperator.extremePoints`,
   `ClosureOperator.IsConvexGeometry.exists_insert_isClosed_of_ssubset` (via the anti-exchange
   partial order `u ≤_Z v ↔ u ∈ c (insert v Z)` on `S \ Z`),
   `ClosureOperator.IsConvexGeometry.exists_insert_eq_of_covBy`,
   `ClosureOperator.IsConvexGeometry.ncard_sdiff_eq_one_of_covBy`, and
   `ClosureOperator.IsConvexGeometry.isLowerModularLattice_closeds` (as a `theorem`).
3. **Canonical joins and join-semidistributivity**:
   `ClosureOperator.IsConvexGeometry.closure_extremePoints_eq` (via a minimal generating set),
   `ClosureOperator.IsConvexGeometry.isCanonicalJoin_extremePoints`,
   `ClosureOperator.IsConvexGeometry.isJoinSemidistributive_closeds`, and
   `ClosureOperator.IsConvexGeometry.mem_extremePoints_iff_supIrred_mem_canonicalJoin`.
4. **Generating linear orders and meet-irreducibles**:
   `Set.mem_closedSetFamily_of_mem_linearOrderLowerSetFamily`, `LinearOrder.chainClosed`,
   `ClosureOperator.Closeds.eq_iInf_chainClosed`, and
   `ClosureOperator.Closeds.infIrred_mem_linearOrder`.
5. **Non-vacuity witness**: `ClosureOperator.intervalClosureFin3` on `Fin 3`, realizing a
   convex geometry whose closed-set lattice is lower modular and join-semidistributive yet
   neither modular, upper modular, nor meet-semidistributive.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## References

* K. Adaricheva, A. Mata, S. Silberger, A. Zamojska-Dzienio, *Conjecture on Maximal Sublattices
  of Finite Semidistributive Lattices and Beyond*, arXiv:2507.22682 (2026) (source licensed
  under CC BY 4.0).
-/

public section

open Function Set

namespace Lattice

/-- A lattice `L` is lower modular (`IsLowerModularLattice L`) if and only if covering relations
are preserved or collapsed under taking meets with any element `z : L`. -/
theorem isLowerModularLattice_iff_inf_covBy_or_eq {L : Type*} [Lattice L] :
    IsLowerModularLattice L ↔ ∀ a b z : L, a ⋖ b → a ⊓ z = b ⊓ z ∨ a ⊓ z ⋖ b ⊓ z := by
  refine ⟨fun _ a b z hab ↦ ?_, fun h ↦ ⟨fun {a b} hab ↦ ?_⟩⟩
  · rcases hab.eq_or_eq le_sup_left (sup_le hab.le inf_le_left) with h1 | h2
    · left
      exact le_antisymm (inf_le_inf_right z hab.le)
        (le_inf (le_sup_right.trans_eq h1) inf_le_right)
    · right
      have hcov : a ⊓ (b ⊓ z) ⋖ b ⊓ z :=
        IsLowerModularLattice.inf_covBy_of_covBy_sup (h2.symm ▸ hab)
      rwa [← inf_assoc, inf_eq_left.mpr hab.le] at hcov
  · have hb : (a ⊔ b) ⊓ b = b := inf_of_le_right le_sup_right
    rcases h a (a ⊔ b) b hab with heq | hcov
    · rw [hb] at heq
      have hba : b ≤ a := heq ▸ inf_le_left
      have hsup : a ⊔ b = a := sup_eq_left.mpr hba
      rw [hsup] at hab
      exact absurd hab.lt (lt_irrefl a)
    · rwa [hb] at hcov

end Lattice

namespace ClosureOperator

section ExtremePoints

variable {α : Type*}

/-- The set of *extreme points* of `S : Set α` with respect to a closure operator `c`:
those `x ∈ S` such that `x ∉ c (S \ {x})`. -/
def extremePoints (c : ClosureOperator (Set α)) (S : Set α) : Set α :=
  {x ∈ S | x ∉ c (S \ {x})}

/-- Definitional equality for `ClosureOperator.extremePoints`. -/
theorem extremePoints_def (c : ClosureOperator (Set α)) (S : Set α) :
    c.extremePoints S = {x ∈ S | x ∉ c (S \ {x})} := by
  rfl

/-- Membership characterization of `ClosureOperator.extremePoints`. -/
@[simp, grind =]
theorem mem_extremePoints_iff {c : ClosureOperator (Set α)} {S : Set α} {x : α} :
    x ∈ c.extremePoints S ↔ x ∈ S ∧ x ∉ c (S \ {x}) := by
  rfl

/-- Every extreme point of `S` belongs to `S`. -/
theorem extremePoints_subset (c : ClosureOperator (Set α)) (S : Set α) :
    c.extremePoints S ⊆ S :=
  fun _ hx ↦ hx.1

/-- For a closed set `S`, `x ∈ c.extremePoints S` iff `x ∈ S` and `S \ {x}` is closed. -/
theorem mem_extremePoints_iff_isClosed_sdiff {c : ClosureOperator (Set α)} {S : Set α}
    (hS : c.IsClosed S) {x : α} :
    x ∈ c.extremePoints S ↔ x ∈ S ∧ c.IsClosed (S \ {x}) := by
  refine ⟨fun ⟨hxS, hxnot⟩ ↦ ⟨hxS, c.isClosed_iff_closure_le.mpr ?_⟩,
    fun ⟨hxS, hxcl⟩ ↦ ⟨hxS, fun hmem ↦ (hxcl.closure_eq ▸ hmem).2 rfl⟩⟩
  intro y hy
  have hyS : y ∈ S := (c.monotone sdiff_subset).trans_eq hS.closure_eq hy
  exact ⟨hyS, fun hyx ↦ hxnot (hyx ▸ hy)⟩

/-- For a closed set `S`, `c.extremePoints S` coincides with
`Set.convexityExt c.closedSetFamily S`. -/
theorem extremePoints_eq_convexityExt_of_isClosed {c : ClosureOperator (Set α)} {S : Set α}
    (hS : c.IsClosed S) :
    c.extremePoints S = Set.convexityExt c.closedSetFamily S := by
  ext x
  rw [mem_extremePoints_iff_isClosed_sdiff hS, Set.mem_convexityExt_iff,
    c.mem_closedSetFamily_iff]

/-- Unconditional hull–extreme inclusion: every extreme point of `c W` lies in `W`. -/
theorem extremePoints_closure_subset (c : ClosureOperator (Set α)) (W : Set α) :
    c.extremePoints (c W) ⊆ W := by
  intro x ⟨hxW, hxnot⟩
  by_contra hnx
  have hsub : W ⊆ c W \ {x} := subset_sdiff_singleton (c.le_closure W) hnx
  exact hxnot (c.monotone hsub hxW)

/-- In `c.Closeds`, the carrier of an arbitrary infimum `⨅ i, f i` is the set-theoretic
intersection `⋂ i, (f i : Set α)`. -/
theorem coe_iInf_closeds {ι : Type*} (c : ClosureOperator (Set α)) (f : ι → c.Closeds) :
    ((⨅ i, f i : c.Closeds) : Set α) = ⋂ i, (f i : Set α) := by
  refine subset_antisymm (subset_iInter fun i ↦ iInf_le f i) ?_
  have hcl : c.IsClosed (⋂ i, (f i : Set α)) := by
    refine c.sInf_isClosed fun S hS ↦ ?_
    rcases Set.mem_range.mp hS with ⟨i, rfl⟩
    exact (f i).property
  change (⟨⋂ i, (f i : Set α), hcl⟩ : c.Closeds) ≤ ⨅ i, f i
  exact le_iInf fun i ↦ Set.iInter_subset (fun j ↦ (f j : Set α)) i

end ExtremePoints

namespace IsConvexGeometry

variable {α : Type*}

/-- **Upward covering extension**: if `Z ⊂ S` are closed sets in a finite convex geometry `c`,
there exists `x ∈ S \ Z` such that `insert x Z` is closed. Proved using a minimal element of the
anti-exchange partial order `u ≤_Z v ↔ u ∈ c (insert v Z)` on `S \ Z`. -/
theorem exists_insert_isClosed_of_ssubset [Finite α] {c : ClosureOperator (Set α)}
    (hc : c.IsConvexGeometry) {Z S : Set α} (hZ : c.IsClosed Z) (hS : c.IsClosed S)
    (hZS : Z ⊂ S) :
    ∃ x ∈ S \ Z, c.IsClosed (insert x Z) := by
  let T := {u : α // u ∈ S \ Z}
  let po : PartialOrder T :=
    { le := fun u v ↦ u.val ∈ c (insert v.val Z)
      lt := fun u v ↦ u.val ∈ c (insert v.val Z) ∧ v.val ∉ c (insert u.val Z)
      le_refl := fun u ↦ c.le_closure _ (mem_insert u.val Z)
      le_trans := fun _ v w huv hvw ↦
        c.closure_min (insert_subset hvw ((subset_insert w.val Z).trans (c.le_closure _)))
          (c.isClosed_closure _) huv
      lt_iff_le_not_ge := fun _ _ ↦ Iff.rfl
      le_antisymm := fun u v huv hvu ↦ Subtype.ext <| by
        by_contra hne
        exact hc.antiExchange hZ u.property.2 v.property.2 hne huv hvu }
  let _ : PartialOrder T := po
  obtain ⟨x₀, hx₀⟩ := exists_of_ssubset hZS
  obtain ⟨⟨x, hxSZ⟩, hxmin⟩ :=
    exists_minimal_of_wellFoundedLT (fun _ : T ↦ True) ⟨⟨x₀, hx₀⟩, trivial⟩
  refine ⟨x, hxSZ, c.isClosed_iff_closure_le.mpr fun y hy ↦ ?_⟩
  have hyS : y ∈ S := c.closure_min (insert_subset hxSZ.1 hZS.subset) hS hy
  by_cases hyZ : y ∈ Z
  · exact mem_insert_of_mem x hyZ
  · have hle : (⟨y, hyS, hyZ⟩ : T) ≤ ⟨x, hxSZ⟩ := hy
    have hyx : y = x := congrArg Subtype.val (hxmin.eq_of_le trivial hle)
    rw [hyx]
    exact mem_insert x Z

/-- If `A ⋖ B` in `c.Closeds` for a finite convex geometry `c`, then `B` is obtained from `A` by
inserting a single element `x ∈ B \ A`. -/
theorem exists_insert_eq_of_covBy [Finite α] {c : ClosureOperator (Set α)}
    (hc : c.IsConvexGeometry) {A B : c.Closeds} (hAB : A ⋖ B) :
    ∃ x ∉ (A : Set α), x ∈ (B : Set α) ∧ (B : Set α) = insert x (A : Set α) := by
  obtain ⟨x, hxBA, hxcl⟩ := hc.exists_insert_isClosed_of_ssubset A.property B.property hAB.lt
  let C : c.Closeds := ⟨insert x (A : Set α), hxcl⟩
  have hAC : A < C := lt_of_le_not_ge (subset_insert x A.val) fun hle ↦
    hxBA.2 (hle (mem_insert x A.val))
  have hCB : C ≤ B := insert_subset hxBA.1 hAB.le
  have hEq : C = B := hCB.eq_or_lt.resolve_right (hAB.2 hAC)
  exact ⟨x, hxBA.2, hxBA.1, (congrArg Subtype.val hEq).symm⟩

/-- Every covering pair `A ⋖ B` in `c.Closeds` has `((B : Set α) \ (A : Set α)).ncard = 1`. -/
theorem ncard_sdiff_eq_one_of_covBy [Finite α] {c : ClosureOperator (Set α)}
    (hc : c.IsConvexGeometry) {A B : c.Closeds} (hAB : A ⋖ B) :
    ((B : Set α) \ (A : Set α)).ncard = 1 := by
  obtain ⟨x, hxA, _, hBA⟩ := hc.exists_insert_eq_of_covBy hAB
  have hdiff : insert x (A : Set α) \ (A : Set α) = {x} := by
    ext y
    simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff]
    exact ⟨fun ⟨h1, h2⟩ ↦ h1.resolve_right h2, fun h ↦ ⟨Or.inl h, h ▸ hxA⟩⟩
  rw [hBA, hdiff, Set.ncard_singleton]

/-- The lattice `c.Closeds` of closed sets of any finite convex geometry `c` is lower modular. -/
theorem isLowerModularLattice_closeds [Finite α] {c : ClosureOperator (Set α)}
    (hc : c.IsConvexGeometry) : IsLowerModularLattice c.Closeds := by
  rw [Lattice.isLowerModularLattice_iff_inf_covBy_or_eq]
  intro A B Z hAB
  obtain ⟨x, hxA, _, hBA⟩ := hc.exists_insert_eq_of_covBy hAB
  by_cases hxZ : x ∈ (Z : Set α)
  · right
    have hinf_eq : ((B ⊓ Z : c.Closeds) : Set α) = insert x ((A ⊓ Z : c.Closeds) : Set α) := by
      simp only [coe_inf_closeds, hBA]
      ext y
      simp only [mem_inter_iff, mem_insert_iff]
      exact ⟨fun ⟨hy, hyZ⟩ ↦ hy.elim (fun hyx ↦ Or.inl hyx) (fun hyA ↦ Or.inr ⟨hyA, hyZ⟩),
        fun hy ↦ hy.elim (fun hyx ↦ ⟨Or.inl hyx, hyx ▸ hxZ⟩)
          (fun ⟨hyA, hyZ⟩ ↦ ⟨Or.inr hyA, hyZ⟩)⟩
    have hlt : A ⊓ Z < B ⊓ Z := by
      refine lt_of_le_of_ne (inf_le_inf_right Z hAB.le) fun heq ↦ ?_
      have hxAZ : x ∈ ((A ⊓ Z : c.Closeds) : Set α) := by
        rw [heq, hinf_eq]
        exact mem_insert x _
      exact hxA hxAZ.1
    refine ⟨hlt, fun C hAC hCB ↦ hCB.not_ge ?_⟩
    have hAC_ss : (A ⊓ Z : c.Closeds).val ⊂ C.val :=
      ssubset_iff_subset_ne.mpr ⟨hAC.le, Subtype.coe_ne_coe.mpr hAC.ne⟩
    obtain ⟨y, hyC, hyAZ⟩ := exists_of_ssubset hAC_ss
    have hyBZ : y ∈ ((B ⊓ Z : c.Closeds) : Set α) := hCB.le hyC
    rw [hinf_eq, mem_insert_iff] at hyBZ
    rcases hyBZ with rfl | hyAZ'
    · intro z hzBZ
      rw [hinf_eq, mem_insert_iff] at hzBZ
      exact hzBZ.elim (fun hzx ↦ hzx ▸ hyC) (fun hzAZ ↦ hAC.le hzAZ)
    · exact (hyAZ hyAZ').elim
  · left
    apply Subtype.ext
    simp only [coe_inf_closeds, hBA]
    ext y
    simp only [mem_inter_iff, mem_insert_iff]
    exact ⟨fun ⟨hyA, hyZ⟩ ↦ ⟨Or.inr hyA, hyZ⟩,
      fun ⟨hy, hyZ⟩ ↦ ⟨hy.resolve_left fun hyx ↦ hxZ (hyx ▸ hyZ), hyZ⟩⟩

/-- **Krein–Milman reconstruction**: every closed set `A` of a finite convex geometry `c` is the
closure of its extreme points: `c (c.extremePoints A) = A`. Proved via a minimal generating subset
`Y ⊆ A` with `c Y = A`. -/
theorem closure_extremePoints_eq [Finite α] {c : ClosureOperator (Set α)}
    (hc : c.IsConvexGeometry) {A : Set α} (hA : c.IsClosed A) :
    c (c.extremePoints A) = A := by
  classical
  let 𝒢 : Set (Set α) := {Y : Set α | Y ⊆ A ∧ c Y = A}
  obtain ⟨Y, ⟨hYA, hcY⟩, hYmin⟩ :=
    exists_minimal_of_wellFoundedLT (· ∈ 𝒢) ⟨A, Subset.rfl, hA.closure_eq⟩
  have hY_sub : Y ⊆ c.extremePoints A := by
    intro y hyY
    have hyA : y ∈ A := hYA hyY
    have hynotB : y ∉ c (Y \ {y}) := by
      intro hyB
      have hsub : Y ⊆ c (Y \ {y}) := fun z hz ↦
        if hzy : z = y then hzy ▸ hyB else c.le_closure _ ⟨hz, hzy⟩
      have hc_eq : c (Y \ {y}) = A :=
        le_antisymm ((c.monotone (sdiff_subset.trans hYA)).trans_eq hA.closure_eq)
          (hcY ▸ c.closure_min hsub (c.isClosed_closure _))
      have heq : Y ⊆ Y \ {y} := hYmin ⟨sdiff_subset.trans hYA, hc_eq⟩ sdiff_subset
      exact (heq hyY).2 rfl
    let B := c (Y \ {y})
    have hB_cl : c.IsClosed B := c.isClosed_closure _
    have hBA : B ⊆ A := (c.monotone (sdiff_subset.trans hYA)).trans_eq hA.closure_eq
    let ℱ : Set (Set α) := {Z : Set α | c.IsClosed Z ∧ B ⊆ Z ∧ Z ⊆ A ∧ y ∉ Z}
    obtain ⟨Z, ⟨hZ_cl, hBZ, hZA, hyZ⟩, hZmax⟩ :=
      exists_maximal_of_wellFoundedGT (· ∈ ℱ) ⟨B, hB_cl, Subset.rfl, hBA, hynotB⟩
    have hZS : Z ⊂ A := ssubset_iff_subset_ne.mpr ⟨hZA, fun heq ↦ hyZ (heq ▸ hyA)⟩
    obtain ⟨x, hxAZ, hx_cl⟩ := hc.exists_insert_isClosed_of_ssubset hZ_cl hA hZS
    have hxy : x = y := by
      by_contra hne
      have hx_mem : insert x Z ∈ ℱ :=
        ⟨hx_cl, hBZ.trans (subset_insert x Z), insert_subset hxAZ.1 hZA,
          fun hmem ↦ (mem_insert_iff.mp hmem).elim (fun hyx ↦ hne hyx.symm) hyZ⟩
      exact hxAZ.2 ((hZmax hx_mem (subset_insert x Z)) (mem_insert x Z))
    subst hxy
    have hY_ins : Y ⊆ insert x Z := by
      intro z hz
      by_cases hzx : z = x
      · exact hzx ▸ mem_insert x Z
      · exact mem_insert_of_mem x (hBZ (c.le_closure _ ⟨hz, hzx⟩))
    have hins_eq : insert x Z = A :=
      le_antisymm (insert_subset hxAZ.1 hZA) (hcY ▸ c.closure_min hY_ins hx_cl)
    have hdiff_eq : A \ {x} = Z := by
      rw [← hins_eq, insert_sdiff_self_of_notMem hyZ]
    refine ⟨hyA, fun hmem ↦ ?_⟩
    rw [hdiff_eq, hZ_cl.closure_eq] at hmem
    exact hyZ hmem
  refine le_antisymm ((c.monotone (c.extremePoints_subset A)).trans_eq hA.closure_eq) ?_
  calc
    A = c Y := hcY.symm
    _ ⊆ c (c.extremePoints A) := c.monotone hY_sub

/-- A subset `W ⊆ A` of a closed set `A` in a finite convex geometry generates `A` (`c W = A`) if
and only if `c.extremePoints A ⊆ W`. -/
theorem closure_eq_iff_extremePoints_subset [Finite α] {c : ClosureOperator (Set α)}
    (hc : c.IsConvexGeometry) {A W : Set α} (hA : c.IsClosed A) (hWA : W ⊆ A) :
    c W = A ↔ c.extremePoints A ⊆ W := by
  refine ⟨fun hEq ↦ hEq ▸ c.extremePoints_closure_subset W, fun hsub ↦ ?_⟩
  exact le_antisymm ((c.monotone hWA).trans_eq hA.closure_eq)
    ((hc.closure_extremePoints_eq hA).symm ▸ c.monotone hsub)

/-- For every non-bottom closed set `A : c.Closeds` of a finite convex geometry `c`, the singleton
closures `{c.toCloseds {x} | x ∈ c.extremePoints A.1}` form a canonical join decomposition of `A`
in `c.Closeds`. -/
theorem isCanonicalJoin_extremePoints [Finite α] {c : ClosureOperator (Set α)}
    [DecidableEq c.Closeds] (hc : c.IsConvexGeometry) {A : c.Closeds} (hA : A ≠ ⊥) :
    Lattice.IsCanonicalJoin A
      ((c.extremePoints A.val).toFinite.toFinset.image (fun x ↦ c.toCloseds {x})) := by
  let E : Finset α := (c.extremePoints A.val).toFinite.toFinset
  let J : Finset c.Closeds := E.image (fun x ↦ c.toCloseds {x})
  have hE_ne : E.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hExt : c.extremePoints A.val = ∅ := by
      ext x
      have hx := Finset.notMem_empty x
      rw [← hemp] at hx
      simpa [E] using hx
    have hA_eq : (A : Set α) = ∅ := by
      rw [← hc.closure_extremePoints_eq A.property, hExt, hc.closure_empty]
    exact hA (Subtype.ext (hA_eq.trans hc.closure_empty.symm))
  have hJ_ne : J.Nonempty := hE_ne.image _
  have hJ_sup : J.sup' hJ_ne _root_.id = A := by
    refine le_antisymm (Finset.sup'_le hJ_ne _root_.id fun S hS ↦ ?_) ?_
    · obtain ⟨x, hxE, rfl⟩ := Finset.mem_image.mp hS
      have hxA : x ∈ (A : Set α) :=
        (c.extremePoints_subset A.val) ((Set.Finite.mem_toFinset _).mp hxE)
      exact c.closure_min (singleton_subset_iff.mpr hxA) A.property
    · have hsub : c.extremePoints A.val ⊆ ((J.sup' hJ_ne _root_.id : c.Closeds) : Set α) := by
        intro x hx
        have hxJ : c.toCloseds {x} ∈ J :=
          Finset.mem_image_of_mem _ ((Set.Finite.mem_toFinset _).mpr hx)
        exact (Finset.le_sup' _root_.id hxJ) (c.le_closure {x} (mem_singleton x))
      exact (hc.closure_extremePoints_eq A.property).symm.trans_subset
        (c.closure_min hsub (J.sup' hJ_ne _root_.id).property)
  have hJ_anti : IsAntichain (· ≤ ·) (J : Set c.Closeds) := by
    intro S₁ hS₁ S₂ hS₂ hne hle
    obtain ⟨x, hxE, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hS₁)
    obtain ⟨y, hyE, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hS₂)
    have hxy : x ≠ y := fun heq ↦ hne (heq ▸ rfl)
    have hx_ex : x ∈ c.extremePoints A.val := (Set.Finite.mem_toFinset _).mp hxE
    have hyA : y ∈ (A : Set α) :=
      (c.extremePoints_subset A.val) ((Set.Finite.mem_toFinset _).mp hyE)
    have hx_in_y : x ∈ c {y} := (c.toCloseds_singleton_le_iff).mp hle
    have hy_sub : ({y} : Set α) ⊆ A.val \ {x} := singleton_subset_iff.mpr ⟨hyA, hxy.symm⟩
    exact hx_ex.2 (c.monotone hy_sub hx_in_y)
  refine ⟨hJ_ne, hJ_sup, hJ_anti, fun B hB hBsup S hS ↦ ?_⟩
  obtain ⟨x, hxE, rfl⟩ := Finset.mem_image.mp hS
  have hx_ex : x ∈ c.extremePoints A.val := (Set.Finite.mem_toFinset _).mp hxE
  have hx_cl : c.IsClosed (A.val \ {x}) :=
      ((c.mem_extremePoints_iff_isClosed_sdiff A.property).mp hx_ex).2
  let K : c.Closeds := ⟨A.val \ {x}, hx_cl⟩
  by_contra! hnot
  have hBK : ∀ b ∈ B, b ≤ K := fun b hb z hz ↦
    ⟨(hBsup ▸ Finset.le_sup' _root_.id hb) hz, fun hzx ↦ hnot b hb (c.closure_min
      (singleton_subset_iff.mpr (hzx ▸ hz)) b.property)⟩
  have hAK : A ≤ K := hBsup ▸ Finset.sup'_le hB _root_.id hBK
  exact (hAK hx_ex.1).2 rfl

/-- **Join-semidistributivity of convex-geometry lattices**: `c.Closeds` is join-semidistributive
(`SD_∨`) for every finite convex geometry `c`. -/
theorem isJoinSemidistributive_closeds [Finite α] {c : ClosureOperator (Set α)}
    (hc : c.IsConvexGeometry) : Lattice.IsJoinSemidistributive c.Closeds := by
  classical
  refine Lattice.IsJoinSemidistributive.of_forall_exists_isCanonicalJoin fun A ↦ ?_
  by_cases hA : A = ⊥
  · subst hA
    refine ⟨{⊥}, ⟨⊥, Finset.mem_singleton_self ⊥⟩, by simp, by simp, fun B hB _ p hp ↦ ?_⟩
    obtain ⟨b, hb⟩ := hB
    exact ⟨b, hb, (Finset.mem_singleton.mp hp) ▸ bot_le⟩
  · exact ⟨_, hc.isCanonicalJoin_extremePoints hA⟩

/-- Characterization of extreme points via canonical join decompositions: if `J` is a canonical
join decomposition of `A : c.Closeds`, then `c.toCloseds {x} ∈ J ↔ x ∈ c.extremePoints A.1`. -/
theorem mem_extremePoints_iff_supIrred_mem_canonicalJoin [Finite α]
    {c : ClosureOperator (Set α)} (hc : c.IsConvexGeometry)
    {A : c.Closeds} {J : Finset c.Closeds} (hJ : Lattice.IsCanonicalJoin A J) (x : α) :
    c.toCloseds {x} ∈ J ↔ x ∈ c.extremePoints A.val := by
  classical
  by_cases hA : A = ⊥
  · subst hA
    constructor
    · intro hxJ
      obtain ⟨hJne, hJsup, -, -⟩ := hJ
      have hle : c.toCloseds {x} ≤ ⊥ := hJsup ▸ Finset.le_sup' _root_.id hxJ
      have hx_mem : x ∈ ((⊥ : c.Closeds) : Set α) :=
        hle (c.le_closure {x} (mem_singleton x))
      rw [coe_bot_closeds, Set.bot_eq_empty, hc.closure_empty] at hx_mem
      exact (notMem_empty x hx_mem).elim
    · intro hx_ex
      have hx_mem : x ∈ ((⊥ : c.Closeds) : Set α) := (c.extremePoints_subset _) hx_ex
      rw [coe_bot_closeds, Set.bot_eq_empty, hc.closure_empty] at hx_mem
      exact (notMem_empty x hx_mem).elim
  · have hEq : J = (c.extremePoints A.val).toFinite.toFinset.image (fun y ↦ c.toCloseds {y}) :=
      hJ.unique (hc.isCanonicalJoin_extremePoints hA)
    rw [hEq, Finset.mem_image]
    refine ⟨fun ⟨y, hy, hyx⟩ ↦ ?_, fun hx ↦
      ⟨x, (Set.Finite.mem_toFinset _).mpr hx, rfl⟩⟩
    rw [hc.toCloseds_singleton_injective hyx] at hy
    exact (Set.Finite.mem_toFinset _).mp hy

end IsConvexGeometry

end ClosureOperator

/-! ### Generating Linear Orders, `chainClosed`, and Meet-Irreducibles -/

namespace Set

/-- If `c` is realized as the intersection of lower-set closures of a family of linear orders
`L : ι → LinearOrder α`, then every lower set in `L i` is `c`-closed. -/
theorem linearOrderLowerSetFamily_subset_closedSetFamily {α ι : Type*}
    {c : ClosureOperator (Set α)} {L : ι → LinearOrder α}
    (hL : ∀ Y : Set α, c Y = ⋂ i, {x : α | ∃ y ∈ Y, @LE.le α (L i).toLE x y}) (i : ι) :
    Set.linearOrderLowerSetFamily (L i) ⊆ c.closedSetFamily := by
  intro S hS
  rw [ClosureOperator.mem_closedSetFamily_iff, c.isClosed_iff_closure_le]
  intro x hx
  rw [hL S, mem_iInter] at hx
  obtain ⟨y, hyS, hxy⟩ := hx i
  exact hS hyS hxy

/-- Membership form of `Set.linearOrderLowerSetFamily_subset_closedSetFamily`. -/
theorem mem_closedSetFamily_of_mem_linearOrderLowerSetFamily {α ι : Type*}
    {c : ClosureOperator (Set α)} {L : ι → LinearOrder α}
    (hL : ∀ Y : Set α, c Y = ⋂ i, {x : α | ∃ y ∈ Y, @LE.le α (L i).toLE x y})
    {i : ι} {S : Set α} (hS : S ∈ Set.linearOrderLowerSetFamily (L i)) :
    S ∈ c.closedSetFamily :=
  linearOrderLowerSetFamily_subset_closedSetFamily hL i hS

end Set

namespace LinearOrder

section ChainClosed

variable {α : Type*}

/-- Given a linear order `l : LinearOrder α` whose lower sets are all `c`-closed, `l.chainClosed
c hl Y` is the closed set `{x : α | ∃ y ∈ Y, x ≤_l y}` in `c.Closeds`. -/
def chainClosed (l : LinearOrder α) (c : ClosureOperator (Set α))
    (hl : Set.linearOrderLowerSetFamily l ⊆ c.closedSetFamily) (Y : Set α) : c.Closeds :=
  ⟨{x : α | ∃ y ∈ Y, @LE.le α l.toLE x y},
    c.mem_closedSetFamily_iff.mp <| hl fun _ _ ⟨y, hy, hxy⟩ hzx ↦
      ⟨y, hy, @le_trans α l.toPreorder _ _ y hzx hxy⟩⟩

/-- Definitional equality for `LinearOrder.chainClosed`. -/
theorem chainClosed_def (l : LinearOrder α) (c : ClosureOperator (Set α))
    (hl : Set.linearOrderLowerSetFamily l ⊆ c.closedSetFamily) (Y : Set α) :
    l.chainClosed c hl Y =
      ⟨{x : α | ∃ y ∈ Y, @LE.le α l.toLE x y},
        c.mem_closedSetFamily_iff.mp <| hl fun _ _ ⟨y, hy, hxy⟩ hzx ↦
          ⟨y, hy, @le_trans α l.toPreorder _ _ y hzx hxy⟩⟩ := by
  rfl

/-- Carrier set of `LinearOrder.chainClosed`. -/
@[simp, grind =]
theorem coe_chainClosed (l : LinearOrder α) (c : ClosureOperator (Set α))
    (hl : Set.linearOrderLowerSetFamily l ⊆ c.closedSetFamily) (Y : Set α) :
    ((l.chainClosed c hl Y : c.Closeds) : Set α) = {x : α | ∃ y ∈ Y, @LE.le α l.toLE x y} := by
  rfl

/-- Membership characterization of `LinearOrder.chainClosed`. -/
@[grind =]
theorem mem_chainClosed_iff (l : LinearOrder α) (c : ClosureOperator (Set α))
    (hl : Set.linearOrderLowerSetFamily l ⊆ c.closedSetFamily) (Y : Set α) (x : α) :
    x ∈ ((l.chainClosed c hl Y : c.Closeds) : Set α) ↔ ∃ y ∈ Y, @LE.le α l.toLE x y := by
  rfl

/-- `Y` is contained in `l.chainClosed c hl Y`. -/
theorem subset_chainClosed (l : LinearOrder α) (c : ClosureOperator (Set α))
    (hl : Set.linearOrderLowerSetFamily l ⊆ c.closedSetFamily) (Y : Set α) :
    Y ⊆ ((l.chainClosed c hl Y : c.Closeds) : Set α) :=
  fun y hy ↦ ⟨y, hy, @le_refl α l.toPreorder y⟩

/-- `c.toCloseds Y ≤ l.chainClosed c hl Y`. -/
theorem toCloseds_le_chainClosed (l : LinearOrder α) (c : ClosureOperator (Set α))
    (hl : Set.linearOrderLowerSetFamily l ⊆ c.closedSetFamily) (Y : Set α) :
    c.toCloseds Y ≤ l.chainClosed c hl Y :=
  c.closure_min (l.subset_chainClosed c hl Y) (l.chainClosed c hl Y).property

/-- Every closed set `A : c.Closeds` satisfies `A ≤ l.chainClosed c hl A.1`. -/
theorem le_chainClosed (l : LinearOrder α) (c : ClosureOperator (Set α))
    (hl : Set.linearOrderLowerSetFamily l ⊆ c.closedSetFamily) (A : c.Closeds) :
    A ≤ l.chainClosed c hl A.val :=
  l.subset_chainClosed c hl A.val

/-- Monotonicity of `LinearOrder.chainClosed`. -/
theorem chainClosed_mono (l : LinearOrder α) (c : ClosureOperator (Set α))
    (hl : Set.linearOrderLowerSetFamily l ⊆ c.closedSetFamily) :
    Monotone (l.chainClosed c hl) :=
  fun _ _ hYZ _ ⟨y, hy, hxy⟩ ↦ ⟨y, hYZ hy, hxy⟩

/-- The carrier of `l.chainClosed c hl Y` belongs to `Set.linearOrderLowerSetFamily l`. -/
theorem mem_linearOrderLowerSetFamily_chainClosed (l : LinearOrder α)
    (c : ClosureOperator (Set α)) (hl : Set.linearOrderLowerSetFamily l ⊆ c.closedSetFamily)
    (Y : Set α) :
    ((l.chainClosed c hl Y : c.Closeds) : Set α) ∈ Set.linearOrderLowerSetFamily l :=
  fun _ _ ⟨y, hy, hxy⟩ hzx ↦ ⟨y, hy, @le_trans α l.toPreorder _ _ y hzx hxy⟩

/-- If the carrier of `A : c.Closeds` is already an `l`-lower set, then
`l.chainClosed c hl A.1 = A`. -/
theorem chainClosed_eq_self_of_mem (l : LinearOrder α) (c : ClosureOperator (Set α))
    (hl : Set.linearOrderLowerSetFamily l ⊆ c.closedSetFamily) {A : c.Closeds}
    (hA : (A : Set α) ∈ Set.linearOrderLowerSetFamily l) :
    l.chainClosed c hl A.val = A :=
  le_antisymm (fun _ ⟨_, hyA, hxy⟩ ↦ hA hyA hxy) (l.le_chainClosed c hl A)

end ChainClosed

end LinearOrder

namespace ClosureOperator.Closeds

/-- In any realization of `c` as an intersection of linear-order lower-set closures `L : ι →
LinearOrder α`, every closed set `A : c.Closeds` decomposes as `⋂ i, (L i).chainClosed c (hl i)
A.1` at the set level. -/
theorem coe_iInf_chainClosed {α ι : Type*} {c : ClosureOperator (Set α)}
    {L : ι → LinearOrder α}
    (hL : ∀ Y : Set α, c Y = ⋂ i, {x : α | ∃ y ∈ Y, @LE.le α (L i).toLE x y})
    (A : c.Closeds) :
    (A : Set α) = ⋂ i, ((L i).chainClosed c
      (Set.linearOrderLowerSetFamily_subset_closedSetFamily hL i) A.val : Set α) := by
  calc
    (A : Set α) = c A.val := A.property.closure_eq.symm
    _ = ⋂ i, {x : α | ∃ y ∈ A.val, @LE.le α (L i).toLE x y} := hL A.val
    _ = ⋂ i, ((L i).chainClosed c
        (Set.linearOrderLowerSetFamily_subset_closedSetFamily hL i) A.val : Set α) := by
      simp [LinearOrder.coe_chainClosed]

/-- In any realization of `c` as an intersection of linear-order lower-set closures `L : ι →
LinearOrder α`, every closed set `A : c.Closeds` equals the lattice infimum
`⨅ i, (L i).chainClosed c (hl i) A.1`. -/
theorem eq_iInf_chainClosed {α ι : Type*} {c : ClosureOperator (Set α)}
    {L : ι → LinearOrder α}
    (hL : ∀ Y : Set α, c Y = ⋂ i, {x : α | ∃ y ∈ Y, @LE.le α (L i).toLE x y})
    (A : c.Closeds) :
    A = ⨅ i : ι, (L i).chainClosed c
      (Set.linearOrderLowerSetFamily_subset_closedSetFamily hL i) A.val := by
  apply Subtype.ext
  rw [ClosureOperator.coe_iInf_closeds]
  exact coe_iInf_chainClosed hL A

/-- **Meet-irreducible chain theorem**: if `c` is realized as the intersection of lower-set
closures of finitely many linear orders `L : ι → LinearOrder α`, then every meet-irreducible
closed set `M : c.Closeds` belongs to `Set.linearOrderLowerSetFamily (L i)` for some `i : ι`. -/
theorem infIrred_mem_linearOrder {α ι : Type*} [Finite ι] {c : ClosureOperator (Set α)}
    {L : ι → LinearOrder α}
    (hL : ∀ Y : Set α, c Y = ⋂ i, {x : α | ∃ y ∈ Y, @LE.le α (L i).toLE x y})
    {M : c.Closeds} (hM : InfIrred M) :
    ∃ i : ι, (M : Set α) ∈ Set.linearOrderLowerSetFamily (L i) := by
  cases nonempty_fintype ι
  let hl i := Set.linearOrderLowerSetFamily_subset_closedSetFamily hL i
  have hfin : Finset.univ.inf (fun i ↦ (L i).chainClosed c (hl i) M.val) = M := by
    rw [Finset.inf_univ_eq_iInf]
    exact (eq_iInf_chainClosed hL M).symm
  obtain ⟨i, _, hi⟩ := hM.finset_inf_eq hfin
  exact ⟨i, hi ▸ (L i).mem_linearOrderLowerSetFamily_chainClosed c (hl i) M.val⟩

end ClosureOperator.Closeds

/-! ### Non-Vacuity and Sharpness Witness: Interval Convexity on `Fin 3` -/

namespace ClosureOperator

/-- Two linear orders on `Fin 3`: the standard order `0 < 1 < 2` and its reverse `2 < 1 < 0`. -/
@[instance_reducible]
def chainPairFin3 : Fin 2 → LinearOrder (Fin 3)
  | 0 => inferInstance
  | 1 => LinearOrder.lift' (OrderDual.toDual : Fin 3 → (Fin 3)ᵒᵈ) OrderDual.toDual.injective

/-- Definitional unfolding of `chainPairFin3`. -/
theorem chainPairFin3_def :
    chainPairFin3 = fun i : Fin 2 ↦ match i with
      | 0 => (inferInstance : LinearOrder (Fin 3))
      | 1 =>
        LinearOrder.lift' (OrderDual.toDual : Fin 3 → (Fin 3)ᵒᵈ)
          OrderDual.toDual.injective := by
  rfl

@[simp, grind =]
theorem chainPairFin3_zero : chainPairFin3 0 = (inferInstance : LinearOrder (Fin 3)) := by
  rfl

@[simp, grind =]
theorem chainPairFin3_one :
    chainPairFin3 1 =
      LinearOrder.lift' (OrderDual.toDual : Fin 3 → (Fin 3)ᵒᵈ) OrderDual.toDual.injective := by
  rfl

/-- The interval-hull closure operator on `Fin 3`, sending `Y` to `{x | ∃ a b ∈ Y, a ≤ x ≤ b}`.
-/
def intervalClosureFin3 : ClosureOperator (Set (Fin 3)) :=
  ClosureOperator.mk₂
    (fun Y ↦ {x : Fin 3 | (∃ y ∈ Y, x ≤ y) ∧ (∃ z ∈ Y, z ≤ x)})
    (fun _ x hx ↦ ⟨⟨x, hx, le_rfl⟩, ⟨x, hx, le_rfl⟩⟩)
    (fun _ _ hsub _ ⟨⟨y, hy, hxy⟩, ⟨z, hz, hzx⟩⟩ ↦ by
      obtain ⟨⟨y', hy', hyy'⟩, -⟩ := hsub hy
      obtain ⟨-, ⟨z', hz', hz'z⟩⟩ := hsub hz
      exact ⟨⟨y', hy', hxy.trans hyy'⟩, ⟨z', hz', hz'z.trans hzx⟩⟩)

/-- Definitional unfolding of `intervalClosureFin3`. -/
theorem intervalClosureFin3_apply (Y : Set (Fin 3)) :
    intervalClosureFin3 Y = {x : Fin 3 | (∃ y ∈ Y, x ≤ y) ∧ (∃ z ∈ Y, z ≤ x)} := by
  rfl

@[simp, grind =]
theorem mem_intervalClosureFin3_iff (Y : Set (Fin 3)) (x : Fin 3) :
    x ∈ intervalClosureFin3 Y ↔ (∃ y ∈ Y, x ≤ y) ∧ (∃ z ∈ Y, z ≤ x) := by
  rfl

/-- Closedness criterion for `intervalClosureFin3`: `S` is closed iff it is order-convex. -/
theorem isClosed_intervalClosureFin3_iff (S : Set (Fin 3)) :
    intervalClosureFin3.IsClosed S ↔
      ∀ ⦃a b x : Fin 3⦄, a ∈ S → b ∈ S → a ≤ x → x ≤ b → x ∈ S := by
  rw [intervalClosureFin3.isClosed_iff_closure_le]
  refine ⟨fun h a b x ha hb hax hxb ↦ h ⟨⟨b, hb, hxb⟩, ⟨a, ha, hax⟩⟩, ?_⟩
  rintro h x ⟨⟨b, hb, hxb⟩, ⟨a, ha, hax⟩⟩
  exact h ha hb hax hxb

/-- `intervalClosureFin3` is realized as the intersection of the lower-set closures of
`chainPairFin3 0` and `chainPairFin3 1`. -/
theorem intervalClosureFin3_eq_iInter (Y : Set (Fin 3)) :
    intervalClosureFin3 Y =
      ⋂ i : Fin 2, {x : Fin 3 | ∃ y ∈ Y, @LE.le (Fin 3) (chainPairFin3 i).toLE x y} := by
  ext x
  simp only [mem_intervalClosureFin3_iff, mem_iInter, Fin.forall_fin_two, mem_ofPred_eq]
  rfl

/-- `intervalClosureFin3` is a convex geometry on `Fin 3`. -/
theorem isConvexGeometry_intervalClosureFin3 : intervalClosureFin3.IsConvexGeometry := by
  rw [isConvexGeometry_iff_isConvexGeometryFamily]
  have hdim : intervalClosureFin3.HasConvexDimAtMost 2 :=
    (hasConvexDimAtMost_iff_exists_linearOrder intervalClosureFin3).mpr
      ⟨chainPairFin3, intervalClosureFin3_eq_iInter⟩
  rcases hdim with ⟨M, hM, hEq⟩
  rw [hEq]
  exact Set.IsConvexGeometryFamily.closureJoinFam fun i ↦ (hM i).1

/-- Every singleton `{k}` is closed under `intervalClosureFin3`. -/
theorem isClosed_singleton_intervalClosureFin3 (k : Fin 3) :
    intervalClosureFin3.IsClosed ({k} : Set (Fin 3)) :=
  (isClosed_intervalClosureFin3_iff _).mpr fun _ _ _ ha hb hax hxb ↦ by
    rw [mem_singleton_iff] at ha hb ⊢
    subst ha hb
    exact le_antisymm hxb hax

/-- `intervalClosureFin3.Closeds` is lower modular. -/
theorem isLowerModularLattice_intervalClosureFin3 :
    IsLowerModularLattice intervalClosureFin3.Closeds :=
  isConvexGeometry_intervalClosureFin3.isLowerModularLattice_closeds

/-- `intervalClosureFin3.Closeds` is join-semidistributive (`SD_∨`). -/
theorem isJoinSemidistributive_intervalClosureFin3 :
    Lattice.IsJoinSemidistributive intervalClosureFin3.Closeds :=
  isConvexGeometry_intervalClosureFin3.isJoinSemidistributive_closeds

/-- The extreme points of `Set.univ` under `intervalClosureFin3` are `{0, 2}`. -/
theorem extremePoints_univ_intervalClosureFin3 :
    intervalClosureFin3.extremePoints Set.univ = {0, 2} := by
  ext x
  fin_cases x <;> simp only [mem_extremePoints_iff, mem_univ, true_and,
    mem_intervalClosureFin3_iff, mem_insert_iff, mem_singleton_iff]
  · refine ⟨fun _ ↦ Or.inl rfl, fun _ ⟨_, z, hz, hle⟩ ↦ ?_⟩
    fin_cases z <;> simp_all
  · refine ⟨fun h ↦ False.elim (h ⟨⟨2, by simp, by decide⟩, ⟨0, by simp, by decide⟩⟩),
      fun h ↦ by rcases h with h | h <;> cases h⟩
  · refine ⟨fun _ ↦ Or.inr rfl, fun _ ⟨⟨y, hy, hle⟩, _⟩ ↦ ?_⟩
    fin_cases y <;> simp_all

/-- `intervalClosureFin3.Closeds` is not meet-semidistributive (`SD_∧`), witnessed by
`{1} ⊓ {0} = ⊥ = {1} ⊓ {2}` while `{1} ⊓ ({0} ⊔ {2}) = {1} ≠ ⊥`. -/
theorem not_isMeetSemidistributive_intervalClosureFin3 :
    ¬ Lattice.IsMeetSemidistributive intervalClosureFin3.Closeds := by
  intro hsd
  let s0 : intervalClosureFin3.Closeds := ⟨{0}, isClosed_singleton_intervalClosureFin3 0⟩
  let s1 : intervalClosureFin3.Closeds := ⟨{1}, isClosed_singleton_intervalClosureFin3 1⟩
  let s2 : intervalClosureFin3.Closeds := ⟨{2}, isClosed_singleton_intervalClosureFin3 2⟩
  have h01 : s1 ⊓ s0 = ⊥ := Subtype.ext (by
    ext x; fin_cases x <;> simp [s0, s1, coe_inf_closeds, coe_bot_closeds])
  have h12 : s1 ⊓ s2 = ⊥ := Subtype.ext (by
    ext x; fin_cases x <;> simp [s1, s2, coe_inf_closeds, coe_bot_closeds])
  have hsup : s0 ⊔ s2 = ⊤ := Subtype.ext (by
    ext x; fin_cases x <;> simp [s0, s2, coe_sup_closeds, coe_top_closeds])
  have heq := hsd.inf_sup_eq_of_inf_eq (h01.trans h12.symm)
  rw [hsup, inf_top_eq, h01] at heq
  have h1_in : (1 : Fin 3) ∈ (s1 : Set (Fin 3)) := rfl
  rw [heq, coe_bot_closeds] at h1_in
  simp at h1_in

/-- `intervalClosureFin3.Closeds` is neither upper modular nor modular: `{0}` covers `⊥ = {0} ⊓
{2}`, yet `{0} ⊔ {2} = ⊤` does not cover `{2}` (since `{2} < {1, 2} < ⊤`). -/
theorem not_isUpperModularLattice_intervalClosureFin3 :
    ¬ IsUpperModularLattice intervalClosureFin3.Closeds := by
  intro hum
  have hcl12 : intervalClosureFin3.IsClosed ({1, 2} : Set (Fin 3)) :=
    (isClosed_intervalClosureFin3_iff _).mpr fun a b x ha hb hax hxb ↦ by
      fin_cases a <;> fin_cases b <;> fin_cases x <;> simp_all
  let s0 : intervalClosureFin3.Closeds := ⟨{0}, isClosed_singleton_intervalClosureFin3 0⟩
  let s2 : intervalClosureFin3.Closeds := ⟨{2}, isClosed_singleton_intervalClosureFin3 2⟩
  let s12 : intervalClosureFin3.Closeds := ⟨{1, 2}, hcl12⟩
  have hinf : s0 ⊓ s2 = ⊥ := Subtype.ext (by
    ext x; fin_cases x <;> simp [s0, s2, coe_inf_closeds, coe_bot_closeds])
  have hcov0 : s0 ⊓ s2 ⋖ s0 := by
    rw [hinf]
    refine ⟨lt_of_le_of_ne bot_le fun h ↦ ?_, fun c hbc hc0 ↦ hc0.not_ge ?_⟩
    · have : (0 : Fin 3) ∈ ((⊥ : intervalClosureFin3.Closeds) : Set (Fin 3)) := h ▸ rfl
      simp at this
    · obtain ⟨x, hx⟩ : (c : Set (Fin 3)).Nonempty := ne_empty_iff_nonempty.mp fun hemp ↦
        hbc.ne (Subtype.ext (by
          simp [hemp, coe_bot_closeds, isConvexGeometry_intervalClosureFin3.closure_empty]))
      intro y hy
      have hx0 : x = 0 := hc0.le hx
      have hy0 : y = 0 := hy
      exact hy0 ▸ hx0 ▸ hx
  have hcov2 : s2 ⋖ s0 ⊔ s2 := IsUpperModularLattice.covBy_sup_of_inf_covBy hcov0
  have hsup : s0 ⊔ s2 = ⊤ := Subtype.ext (by
    ext x; fin_cases x <;> simp [s0, s2, coe_sup_closeds, coe_top_closeds])
  have hs2_lt : s2 < s12 := lt_of_le_not_ge (fun _ h ↦ Or.inr h) fun hle ↦ by
    have : (1 : Fin 3) ∈ (s2 : Set (Fin 3)) := hle (by simp [s12])
    simp [s2] at this
  have hs12_lt : s12 < ⊤ := lt_of_le_not_ge le_top fun hle ↦ by
    have : (0 : Fin 3) ∈ (s12 : Set (Fin 3)) := hle (mem_univ 0)
    simp [s12] at this
  exact hcov2.2 hs2_lt (hsup ▸ hs12_lt)

/-- `intervalClosureFin3.Closeds` is not modular (`IsModularLattice`). -/
theorem not_isModularLattice_intervalClosureFin3 :
    ¬ IsModularLattice intervalClosureFin3.Closeds := fun _ ↦
  not_isUpperModularLattice_intervalClosureFin3 inferInstance

/-- Explicit meet-irreducible witness for `ClosureOperator.Closeds.infIrred_mem_linearOrder`:
`{0, 1}` is a coatom (hence meet-irreducible) in `intervalClosureFin3.Closeds` and is a lower set
in `chainPairFin3 0`. -/
theorem infIrred_pair_intervalClosureFin3 :
    let hcl : intervalClosureFin3.IsClosed ({0, 1} : Set (Fin 3)) :=
      (isClosed_intervalClosureFin3_iff _).mpr fun a b x ha hb hax hxb ↦ by
        fin_cases a <;> fin_cases b <;> fin_cases x <;> simp_all
    InfIrred (⟨{0, 1}, hcl⟩ : intervalClosureFin3.Closeds) ∧
      ∃ i : Fin 2, ({0, 1} : Set (Fin 3)) ∈ Set.linearOrderLowerSetFamily (chainPairFin3 i) := by
  intro hcl
  let s01 : intervalClosureFin3.Closeds := ⟨{0, 1}, hcl⟩
  have hcoatom : IsCoatom s01 := by
    refine ⟨fun heq ↦ ?_, fun B hB ↦ le_antisymm le_top fun x _ ↦ ?_⟩
    · have : (2 : Fin 3) ∈ (s01 : Set (Fin 3)) := heq ▸ mem_univ 2
      simp [s01] at this
    · have h0B : (0 : Fin 3) ∈ (B : Set (Fin 3)) := hB.le (by simp [s01])
      obtain ⟨y, hyB, hynot⟩ :=
        exists_of_ssubset (ssubset_iff_subset_ne.mpr ⟨hB.le, Subtype.coe_ne_coe.mpr hB.ne⟩)
      have hy2 : y = 2 := by fin_cases y <;> simp_all [s01]
      have h2B : (2 : Fin 3) ∈ (B : Set (Fin 3)) := hy2 ▸ hyB
      exact (isClosed_intervalClosureFin3_iff _).mp B.property h0B h2B (Fin.zero_le x)
        (Fin.le_last x)
  exact ⟨hcoatom.infIrred, Closeds.infIrred_mem_linearOrder intervalClosureFin3_eq_iInter
    hcoatom.infIrred⟩

end ClosureOperator
