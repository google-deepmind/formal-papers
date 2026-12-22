module

public import PaperLib.Algebra.VectorLattice.OrderCauchy
public import PaperLib.Analysis.BanachLattice.LocallySolid.Sublattice
public import PaperLib.Order.Lattice.MacNeilleCompletion

import Mathlib.Tactic.Linarith

/-!
# Dedekind Completion of Archimedean Real Vector Lattices

This module constructs the Dedekind completion `VectorLattice.DedekindCompletion E` of an
Archimedean real vector lattice `E` as the conditionally complete real vector lattice of proper
Dedekind-MacNeille cuts `A : DedekindCut E` with both `A.left.Nonempty` and `A.right.Nonempty`,
together with the canonical linear vector-lattice embedding `VectorLattice.DedekindCompletion.of`.

## Main declarations

- `VectorLattice.DedekindCompletion`: structure of proper Dedekind cuts of `E`, equipped with
  `ConditionallyCompleteLattice`, `AddCommGroup`, `IsOrderedAddMonoid`, `Module ℝ`,
  `PosSMulMono ℝ`, `IsArchimedeanLatticeGroup`, and `PaperLib.VectorLattice.IsDedekindComplete`
  instances.
- `VectorLattice.DedekindCompletion.of`: canonical linear vector-lattice embedding
  `E →ₗ[ℝ] DedekindCompletion E` given by `DedekindCut.principal`.
- `VectorLattice.DedekindCompletion.of_isLatticeHom`,
  `VectorLattice.DedekindCompletion.of_injective`,
  `VectorLattice.DedekindCompletion.of_le_iff`: embedding and lattice-homomorphism properties.
- `VectorLattice.DedekindCompletion.exists_of_ge`, `VectorLattice.DedekindCompletion.exists_of_le`,
  `VectorLattice.DedekindCompletion.isOrderDense_range_of`,
  `VectorLattice.DedekindCompletion.isLUB_of_left`,
  `VectorLattice.DedekindCompletion.isGLB_of_right`: majorizing and order-density properties.
- `VectorLattice.DedekindCompletion.of_isRegularHom`,
  `VectorLattice.DedekindCompletion.of_isLUB_iff`,
  `VectorLattice.DedekindCompletion.of_isGLB_iff`,
  `VectorLattice.DedekindCompletion.tendstoDown_of_iff`: preservation and reflection of arbitrary
  suprema, infima, and downward infimum convergence.
- `VectorLattice.DedekindCompletion.realOrderIso`,
  `VectorLattice.DedekindCompletion.realLinearEquiv`: canonical order and `ℝ`-linear isomorphisms
  `DedekindCompletion ℝ ≃o ℝ` and `DedekindCompletion ℝ ≃ₗ[ℝ] ℝ`.

## References

- H. M. MacNeille, *Partially Ordered Sets*, Trans. Amer. Math. Soc. **42** (1937), 416–460,
  `doi:10.1090/s0002-9947-1937-1501929-x`.
- F. Papangelou, *Order convergence and topological completion of commutative lattice-groups*,
  Math. Ann. **155** (1964), 81–107, `doi:10.1007/bf01344076`.
- C. D. Aliprantis and O. Burkinshaw, *Locally Solid Riesz Spaces with Applications to Economics*,
  2nd ed., Math. Surveys Monogr. **105**, Amer. Math. Soc., 2003, `doi:10.1090/surv/105`.
* Abdullah Aydın, *Statistically unbounded p-convergence in lattice-normed Riesz spaces*,
  arXiv:2204.12321 (2022) (source licensed under CC BY 4.0).
-/

public section

open Set

namespace VectorLattice

open PaperLib.VectorLattice

universe u

/-- A proper Dedekind cut of a preordered type `E`, having nonempty lower and upper cut sets. -/
@[ext]
structure DedekindCompletion (E : Type u) [Preorder E] where
  /-- Underlying Dedekind-MacNeille cut. -/
  cut : DedekindCut E
  /-- The lower cut set is nonempty. -/
  left_nonempty : cut.left.Nonempty
  /-- The upper cut set is nonempty. -/
  right_nonempty : cut.right.Nonempty

namespace DedekindCompletion

section PartialOrder

variable {E : Type u} [PartialOrder E]

instance instPartialOrder : PartialOrder (DedekindCompletion E) :=
  PartialOrder.lift DedekindCompletion.cut (fun _ _ h ↦ DedekindCompletion.ext h)

/-- Order comparison on `DedekindCompletion E` reduces to comparison of underlying cuts. -/
@[simp, grind =]
lemma le_iff_cut_le {A B : DedekindCompletion E} : A ≤ B ↔ A.cut ≤ B.cut := Iff.rfl

/-- Strict order comparison on `DedekindCompletion E` reduces to strict comparison of cuts. -/
@[simp, grind =]
lemma lt_iff_cut_lt {A B : DedekindCompletion E} : A < B ↔ A.cut < B.cut := Iff.rfl

/-- Canonical principal-cut embedding of `E` into `DedekindCompletion E`. -/
@[expose] def principalCut (x : E) : DedekindCompletion E where
  cut := DedekindCut.principal x
  left_nonempty := ⟨x, le_rfl⟩
  right_nonempty := ⟨x, le_rfl⟩

/-- Definitional unfolding of `DedekindCompletion.principalCut`. -/
lemma principalCut_def (x : E) :
    principalCut x = ⟨DedekindCut.principal x, ⟨x, le_rfl⟩, ⟨x, le_rfl⟩⟩ := rfl

/-- Underlying cut of `principalCut x`. -/
@[simp, grind =]
lemma cut_principalCut (x : E) : (principalCut x).cut = DedekindCut.principal x := rfl

/-- `principalCut` is an order embedding. -/
lemma principalCut_le_iff {x y : E} : principalCut x ≤ principalCut y ↔ x ≤ y :=
  DedekindCut.principal_le_principal

/-- `principalCut` is injective. -/
theorem principalCut_injective : Function.Injective (principalCut (E := E)) := fun _ _ h ↦
  DedekindCut.principal_inj.mp (congrArg DedekindCompletion.cut h)

/-- Every element of `DedekindCompletion E` is bounded above by `principalCut x` for some `x`. -/
theorem exists_principalCut_ge (A : DedekindCompletion E) : ∃ x : E, A ≤ principalCut x := by
  obtain ⟨x, hx⟩ := A.right_nonempty
  exact ⟨x, DedekindCut.le_principal_iff.mpr hx⟩

/-- Every element of `DedekindCompletion E` is bounded below by `principalCut x` for some `x`. -/
theorem exists_principalCut_le (A : DedekindCompletion E) : ∃ x : E, principalCut x ≤ A := by
  obtain ⟨x, hx⟩ := A.left_nonempty
  exact ⟨x, DedekindCut.principal_le_iff.mpr hx⟩

/-- Every `A : DedekindCompletion E` is the least upper bound of
`{principalCut a | a ∈ A.cut.left}`. -/
theorem isLUB_principalCut_left (A : DedekindCompletion E) :
    IsLUB (principalCut '' A.cut.left) A := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨a, ha, rfl⟩
    exact DedekindCut.principal_le_iff.mpr ha
  · intro B hB
    rw [le_iff_cut_le, ← DedekindCut.left_subset_left_iff]
    intro a ha
    exact DedekindCut.principal_le_iff.mp (hB ⟨a, ha, rfl⟩)

/-- Every `A : DedekindCompletion E` is the greatest lower bound of
`{principalCut b | b ∈ A.cut.right}`. -/
theorem isGLB_principalCut_right (A : DedekindCompletion E) :
    IsGLB (principalCut '' A.cut.right) A := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨b, hb, rfl⟩
    exact DedekindCut.le_principal_iff.mpr hb
  · intro B hB
    rw [le_iff_cut_le, ← DedekindCut.right_subset_right_iff]
    intro b hb
    exact DedekindCut.le_principal_iff.mp (hB ⟨b, hb, rfl⟩)

end PartialOrder

section Lattice

variable {E : Type u} [Lattice E]

/-- Raw Dedekind-MacNeille supremum of cuts in `DedekindCompletion E`. -/
@[expose] noncomputable def rawSup (S : Set (DedekindCompletion E)) : DedekindCut E :=
  ⨆ A ∈ S, A.cut

/-- Raw Dedekind-MacNeille infimum of cuts in `DedekindCompletion E`. -/
@[expose] noncomputable def rawInf (S : Set (DedekindCompletion E)) : DedekindCut E :=
  ⨅ A ∈ S, A.cut

/-- Nonemptiness of the lower cut of `rawSup S` for nonempty `S`. -/
lemma rawSup_left_nonempty {S : Set (DedekindCompletion E)} (hne : S.Nonempty) :
    (rawSup S).left.Nonempty := by
  obtain ⟨A₀, hA₀⟩ := hne
  have hle : A₀.cut ≤ rawSup S := le_iSup₂_of_le A₀ hA₀ le_rfl
  exact A₀.left_nonempty.mono (DedekindCut.left_subset_left_iff.mpr hle)

/-- Nonemptiness of the upper cut of `rawSup S` when `S` is bounded above. -/
lemma rawSup_right_nonempty {S : Set (DedekindCompletion E)} (hbdd : BddAbove S) :
    (rawSup S).right.Nonempty := by
  obtain ⟨U, hU⟩ := hbdd
  have hle : rawSup S ≤ U.cut := iSup₂_le fun A hA ↦ hU hA
  exact U.right_nonempty.mono (DedekindCut.right_subset_right_iff.mpr hle)

/-- Nonemptiness of the lower cut of `rawInf S` when `S` is bounded below. -/
lemma rawInf_left_nonempty {S : Set (DedekindCompletion E)} (hbdd : BddBelow S) :
    (rawInf S).left.Nonempty := by
  obtain ⟨L, hL⟩ := hbdd
  have hle : L.cut ≤ rawInf S := le_iInf₂ fun A hA ↦ hL hA
  exact L.left_nonempty.mono (DedekindCut.left_subset_left_iff.mpr hle)

/-- Nonemptiness of the upper cut of `rawInf S` for nonempty `S`. -/
lemma rawInf_right_nonempty {S : Set (DedekindCompletion E)} (hne : S.Nonempty) :
    (rawInf S).right.Nonempty := by
  obtain ⟨A₀, hA₀⟩ := hne
  have hle : rawInf S ≤ A₀.cut := iInf₂_le_of_le A₀ hA₀ le_rfl
  exact A₀.right_nonempty.mono (DedekindCut.right_subset_right_iff.mpr hle)

/-- Nonemptiness of the upper cut of `A.cut ⊔ B.cut`. -/
lemma sup_right_nonempty (A B : DedekindCompletion E) :
    (A.cut ⊔ B.cut).right.Nonempty := by
  obtain ⟨a, ha⟩ := A.right_nonempty
  obtain ⟨b, hb⟩ := B.right_nonempty
  refine ⟨a ⊔ b, ?_⟩
  have hle : A.cut ⊔ B.cut ≤ DedekindCut.principal (a ⊔ b) :=
    sup_le ((DedekindCut.le_principal_iff.mpr ha).trans
        (DedekindCut.principal_le_principal.mpr le_sup_left))
      ((DedekindCut.le_principal_iff.mpr hb).trans
        (DedekindCut.principal_le_principal.mpr le_sup_right))
  exact DedekindCut.le_principal_iff.mp hle

/-- Nonemptiness of the lower cut of `A.cut ⊓ B.cut`. -/
lemma inf_left_nonempty (A B : DedekindCompletion E) :
    (A.cut ⊓ B.cut).left.Nonempty := by
  obtain ⟨a, ha⟩ := A.left_nonempty
  obtain ⟨b, hb⟩ := B.left_nonempty
  refine ⟨a ⊓ b, ?_⟩
  have hle : DedekindCut.principal (a ⊓ b) ≤ A.cut ⊓ B.cut :=
    le_inf ((DedekindCut.principal_le_principal.mpr inf_le_left).trans
        (DedekindCut.principal_le_iff.mpr ha))
      ((DedekindCut.principal_le_principal.mpr inf_le_right).trans
        (DedekindCut.principal_le_iff.mpr hb))
  exact DedekindCut.principal_le_iff.mp hle

variable [Nonempty E] in
noncomputable instance instConditionallyCompleteLattice :
    ConditionallyCompleteLattice (DedekindCompletion E) where
  sup A B :=
    { cut := A.cut ⊔ B.cut
      left_nonempty := A.left_nonempty.mono (DedekindCut.left_subset_left_iff.mpr le_sup_left)
      right_nonempty := sup_right_nonempty A B }
  le_sup_left _ _ := le_sup_left (α := DedekindCut E)
  le_sup_right _ _ := le_sup_right (α := DedekindCut E)
  sup_le _ _ _ hAC hBC := sup_le (α := DedekindCut E) hAC hBC
  inf A B :=
    { cut := A.cut ⊓ B.cut
      left_nonempty := inf_left_nonempty A B
      right_nonempty := A.right_nonempty.mono (DedekindCut.right_subset_right_iff.mpr inf_le_left) }
  inf_le_left _ _ := inf_le_left (α := DedekindCut E)
  inf_le_right _ _ := inf_le_right (α := DedekindCut E)
  le_inf _ _ _ hCA hCB := le_inf (α := DedekindCut E) hCA hCB
  sSup S := by
    classical
    exact if h : (rawSup S).left.Nonempty ∧ (rawSup S).right.Nonempty then
      { cut := rawSup S
        left_nonempty := h.1
        right_nonempty := h.2 }
    else principalCut (Classical.arbitrary E)
  sInf S := by
    classical
    exact if h : (rawInf S).left.Nonempty ∧ (rawInf S).right.Nonempty then
      { cut := rawInf S
        left_nonempty := h.1
        right_nonempty := h.2 }
    else principalCut (Classical.arbitrary E)
  isLUB_sSup_of_isLUB S a ha := by
    have hcut : rawSup S = a.cut := by
      refine le_antisymm (iSup₂_le fun A hA ↦ ha.1 hA) ?_
      rw [← DedekindCut.right_subset_right_iff]
      intro x hx
      rw [← DedekindCut.le_principal_iff] at hx ⊢
      have hle : a ≤ principalCut x :=
        ha.2 fun A hA ↦ le_iff_cut_le.mpr ((le_iSup₂_of_le A hA le_rfl).trans hx)
      exact hle
    have h : (rawSup S).left.Nonempty ∧ (rawSup S).right.Nonempty :=
      ⟨hcut ▸ a.left_nonempty, hcut ▸ a.right_nonempty⟩
    convert ha using 1
    rw [dite_eq_left h]
    exact DedekindCompletion.ext hcut
  isGLB_sInf_of_isGLB S a ha := by
    have hcut : rawInf S = a.cut := by
      refine le_antisymm ?_ (le_iInf₂ fun A hA ↦ ha.1 hA)
      rw [← DedekindCut.left_subset_left_iff]
      intro x hx
      rw [← DedekindCut.principal_le_iff] at hx ⊢
      have hle : principalCut x ≤ a :=
        ha.2 fun A hA ↦ le_iff_cut_le.mpr (hx.trans (iInf₂_le_of_le A hA le_rfl))
      exact hle
    have h : (rawInf S).left.Nonempty ∧ (rawInf S).right.Nonempty :=
      ⟨hcut ▸ a.left_nonempty, hcut ▸ a.right_nonempty⟩
    convert ha using 1
    rw [dite_eq_left h]
    exact DedekindCompletion.ext hcut
  exists_isLUB_of_nonempty_bddAbove S hne hbdd :=
    ⟨{ cut := rawSup S
       left_nonempty := rawSup_left_nonempty hne
       right_nonempty := rawSup_right_nonempty hbdd },
      fun A hAS ↦ le_iff_cut_le.mpr (le_iSup₂_of_le A hAS le_rfl),
      fun _ hSU ↦ le_iff_cut_le.mpr (iSup₂_le fun A hA ↦ hSU hA)⟩
  exists_isGLB_of_nonempty_bddBelow S hne hbdd :=
    ⟨{ cut := rawInf S
       left_nonempty := rawInf_left_nonempty hbdd
       right_nonempty := rawInf_right_nonempty hne },
      fun A hAS ↦ le_iff_cut_le.mpr (iInf₂_le_of_le A hAS le_rfl),
      fun _ hSL ↦ le_iff_cut_le.mpr (le_iInf₂ fun A hA ↦ hSL hA)⟩

section NonemptyLattice

variable [Nonempty E]

/-- Underlying cut of `A ⊔ B` in `DedekindCompletion E`. -/
@[simp, grind =]
lemma cut_sup (A B : DedekindCompletion E) : (A ⊔ B).cut = A.cut ⊔ B.cut := rfl

/-- Underlying cut of `A ⊓ B` in `DedekindCompletion E`. -/
@[simp, grind =]
lemma cut_inf (A B : DedekindCompletion E) : (A ⊓ B).cut = A.cut ⊓ B.cut := rfl

/-- `principalCut` preserves binary suprema. -/
@[simp, grind =]
theorem principalCut_sup (x y : E) :
    principalCut (x ⊔ y) = principalCut x ⊔ principalCut y :=
  DedekindCompletion.ext (DedekindCut.principal_sup x y)

/-- `principalCut` preserves binary infima. -/
@[simp, grind =]
theorem principalCut_inf (x y : E) :
    principalCut (x ⊓ y) = principalCut x ⊓ principalCut y :=
  DedekindCompletion.ext (DedekindCut.principal_inf x y)

instance instIsDedekindComplete :
    PaperLib.VectorLattice.IsDedekindComplete (DedekindCompletion E) :=
  inferInstance

end NonemptyLattice

end Lattice

section ArchimedeanVectorLattice

variable {E : Type u} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
  [Module ℝ E] [PosSMulMono ℝ E] [IsArchimedeanLatticeGroup E]

omit [Module ℝ E] [PosSMulMono ℝ E] in
/-- In an Archimedean real vector lattice, `0` is the greatest lower bound of `{b - a}` as `a`
ranges over `A.cut.left` and `b` ranges over `A.cut.right`. -/
theorem isGLB_sub_right_left (A : DedekindCompletion E) :
    IsGLB {d : E | ∃ a ∈ A.cut.left, ∃ b ∈ A.cut.right, d = b - a} 0 := by
  refine ⟨?_, fun w hw ↦ ?_⟩
  · rintro _ ⟨a, ha, b, hb, rfl⟩
    have hb' : b ∈ upperBounds A.cut.left := A.cut.upperBounds_left ▸ hb
    exact sub_nonneg.mpr (hb' ha)
  · obtain ⟨a₀, ha₀⟩ := A.left_nonempty
    obtain ⟨b₀, hb₀⟩ := A.right_nonempty
    have hwp : ∀ a ∈ A.cut.left, ∀ b ∈ A.cut.right, w⁺ ≤ b - a := fun a ha b hb ↦ by
      have hb' : b ∈ upperBounds A.cut.left := A.cut.upperBounds_left ▸ hb
      exact sup_le (hw ⟨a, ha, b, hb, rfl⟩) (sub_nonneg.mpr (hb' ha))
    have hstep : ∀ n : ℕ, a₀ + n • w⁺ ∈ A.cut.left := by
      intro n
      induction n with
      | zero => simpa using ha₀
      | succ k ih =>
        rw [← A.cut.lowerBounds_right]
        intro b hb
        have hle := hwp (a₀ + k • w⁺) ih b hb
        have heq : a₀ + (k + 1) • w⁺ = (a₀ + k • w⁺) + w⁺ := by
          rw [succ_nsmul, add_assoc]
        rw [heq]
        exact add_le_of_le_sub_left hle
    have hnsmul : ∀ n : ℕ, n • w⁺ ≤ b₀ - a₀ := fun n ↦ by
      have hle : a₀ + n • w⁺ ≤ b₀ := by
        have hb₀' : b₀ ∈ upperBounds A.cut.left := A.cut.upperBounds_left ▸ hb₀
        exact hb₀' (hstep n)
      exact le_sub_left_of_add_le hle
    have hwp0 : w⁺ = 0 :=
      IsArchimedeanLatticeGroup.eq_zero_of_forall_nsmul_le (posPart_nonneg w)
        (sub_nonneg.mpr ((A.cut.upperBounds_left ▸ hb₀) ha₀)) hnsmul
    exact (le_posPart w).trans_eq hwp0

/-- Cut negation `-A = (-A^+, -A^-)` on `DedekindCompletion E`. -/
@[expose] def negCut (A : DedekindCompletion E) : DedekindCompletion E where
  cut :=
    { extent := Neg.neg '' A.cut.right
      intent := Neg.neg '' A.cut.left
      upperPolar_extent := by
        ext x
        change x ∈ upperBounds (Neg.neg '' A.cut.right) ↔ x ∈ Neg.neg '' A.cut.left
        simp only [mem_upperBounds, mem_image, forall_exists_index, and_imp,
          forall_apply_eq_imp_iff₂]
        constructor
        · intro hx
          refine ⟨-x, ?_, neg_neg x⟩
          rw [← A.cut.lowerBounds_right]
          intro b hb
          exact neg_le.mp (hx b hb)
        · rintro ⟨a, ha, rfl⟩ b hb
          have hb' : b ∈ upperBounds A.cut.left := A.cut.upperBounds_left ▸ hb
          exact neg_le_neg (hb' ha)
      lowerPolar_intent := by
        ext x
        change x ∈ lowerBounds (Neg.neg '' A.cut.left) ↔ x ∈ Neg.neg '' A.cut.right
        simp only [mem_lowerBounds, mem_image, forall_exists_index, and_imp,
          forall_apply_eq_imp_iff₂]
        constructor
        · intro hx
          refine ⟨-x, ?_, neg_neg x⟩
          rw [← A.cut.upperBounds_left]
          intro a ha
          exact le_neg.mp (hx a ha)
        · rintro ⟨b, hb, rfl⟩ a ha
          have hb' : b ∈ upperBounds A.cut.left := A.cut.upperBounds_left ▸ hb
          exact neg_le_neg (hb' ha) }
  left_nonempty := A.right_nonempty.image _
  right_nonempty := A.left_nonempty.image _

/-- Cut addition `A + B = cl(A^- + B^-)` on `DedekindCompletion E`. -/
@[expose] def addCut (A B : DedekindCompletion E) : DedekindCompletion E :=
  let L : Set E := Set.image2 (· + ·) A.cut.left B.cut.left
  { cut := (DedekindCut.normalCutOrderIso E).symm
      ⟨Order.dmClosure E L, Order.isNormalCut_dmClosure L⟩
    left_nonempty := (A.left_nonempty.image2 B.left_nonempty).mono (Order.subset_dmClosure L)
    right_nonempty := by
      obtain ⟨a, ha⟩ := A.right_nonempty
      obtain ⟨b, hb⟩ := B.right_nonempty
      refine ⟨a + b, ?_⟩
      rw [DedekindCut.right_normalCutOrderIso_symm_apply, Order.upperBounds_dmClosure]
      rintro _ ⟨x, hx, y, hy, rfl⟩
      have ha' : a ∈ upperBounds A.cut.left := A.cut.upperBounds_left ▸ ha
      have hb' : b ∈ upperBounds B.cut.left := B.cut.upperBounds_left ▸ hb
      exact add_le_add (ha' hx) (hb' hy) }

omit [Module ℝ E] [PosSMulMono ℝ E] [IsArchimedeanLatticeGroup E] in
private lemma left_addCut (A B : DedekindCompletion E) :
    (addCut A B).cut.left = Order.dmClosure E (Set.image2 (· + ·) A.cut.left B.cut.left) := rfl

omit [Module ℝ E] [PosSMulMono ℝ E] [IsArchimedeanLatticeGroup E] in
private lemma right_addCut (A B : DedekindCompletion E) :
    (addCut A B).cut.right = upperBounds (Set.image2 (· + ·) A.cut.left B.cut.left) :=
  (DedekindCut.right_normalCutOrderIso_symm_apply _).trans (Order.upperBounds_dmClosure _)

omit [Module ℝ E] [PosSMulMono ℝ E] [IsArchimedeanLatticeGroup E] in
private lemma upperBounds_image2_add_dmClosure_left (S T : Set E) :
    upperBounds (Set.image2 (· + ·) (Order.dmClosure E S) T) =
      upperBounds (Set.image2 (· + ·) S T) := by
  refine Set.Subset.antisymm
    (upperBounds_mono_set (Set.image2_subset_right (Order.subset_dmClosure S))) ?_
  intro u hu
  rintro _ ⟨x, hx, t, ht, rfl⟩
  have hsub : u - t ∈ upperBounds S := fun s hs ↦
    le_sub_iff_add_le.mpr (hu ⟨s, hs, t, ht, rfl⟩)
  exact add_le_of_le_sub_right (hx hsub)

omit [Module ℝ E] [PosSMulMono ℝ E] [IsArchimedeanLatticeGroup E] in
private lemma upperBounds_image2_add_dmClosure_right (S T : Set E) :
    upperBounds (Set.image2 (· + ·) S (Order.dmClosure E T)) =
      upperBounds (Set.image2 (· + ·) S T) := by
  refine Set.Subset.antisymm
    (upperBounds_mono_set (Set.image2_subset_left (Order.subset_dmClosure T))) ?_
  intro u hu
  rintro _ ⟨s, hs, y, hy, rfl⟩
  have hsub : u - s ∈ upperBounds T := fun t ht ↦
    le_sub_iff_add_le'.mpr (hu ⟨s, hs, t, ht, rfl⟩)
  exact add_le_of_le_sub_left (hy hsub)

noncomputable instance instZero : Zero (DedekindCompletion E) where
  zero := principalCut 0

noncomputable instance instAdd : Add (DedekindCompletion E) where
  add := addCut

omit [Module ℝ E] [PosSMulMono ℝ E] [IsArchimedeanLatticeGroup E] in
private lemma left_add (A B : DedekindCompletion E) :
    (A + B).cut.left = Order.dmClosure E (Set.image2 (· + ·) A.cut.left B.cut.left) := rfl

omit [Module ℝ E] [PosSMulMono ℝ E] [IsArchimedeanLatticeGroup E] in
private lemma right_add (A B : DedekindCompletion E) :
    (A + B).cut.right = upperBounds (Set.image2 (· + ·) A.cut.left B.cut.left) :=
  (DedekindCut.right_normalCutOrderIso_symm_apply _).trans (Order.upperBounds_dmClosure _)

noncomputable instance instNeg : Neg (DedekindCompletion E) where
  neg := negCut

noncomputable instance instAddCommGroup : AddCommGroup (DedekindCompletion E) where
  add_assoc A B C := by
    apply DedekindCompletion.ext
    apply DedekindCut.ext'
    rw [right_add, right_add, left_add, left_add,
      upperBounds_image2_add_dmClosure_left, upperBounds_image2_add_dmClosure_right]
    ext u
    simp only [mem_upperBounds]
    constructor
    · rintro h _ ⟨a, ha, _, ⟨b, hb, c, hc, rfl⟩, rfl⟩
      simpa only [add_assoc] using
        h _ (Set.mem_image2_of_mem (f := (· + ·)) (Set.mem_image2_of_mem (f := (· + ·)) ha hb) hc)
    · rintro h _ ⟨_, ⟨a, ha, b, hb, rfl⟩, c, hc, rfl⟩
      simpa only [add_assoc] using
        h _ (Set.mem_image2_of_mem (f := (· + ·)) ha (Set.mem_image2_of_mem (f := (· + ·)) hb hc))
  zero_add A := by
    apply DedekindCompletion.ext
    apply DedekindCut.ext
    rw [left_add]
    refine Set.Subset.antisymm ?_
      (fun a ha ↦ Order.subset_dmClosure _ ⟨0, le_rfl, a, ha, zero_add a⟩)
    have hsub : Set.image2 (· + ·) (principalCut (0 : E)).cut.left A.cut.left ⊆ A.cut.left := by
      rintro _ ⟨z, hz, a, ha, rfl⟩
      exact A.cut.isLowerSet_left (add_le_of_nonpos_left hz) ha
    exact (Order.dmClosure_mono hsub).trans_eq A.cut.isNormalCut_left
  add_zero A := by
    apply DedekindCompletion.ext
    apply DedekindCut.ext
    rw [left_add]
    refine Set.Subset.antisymm ?_
      (fun a ha ↦ Order.subset_dmClosure _ ⟨a, ha, 0, le_rfl, add_zero a⟩)
    have hsub : Set.image2 (· + ·) A.cut.left (principalCut (0 : E)).cut.left ⊆ A.cut.left := by
      rintro _ ⟨a, ha, z, hz, rfl⟩
      exact A.cut.isLowerSet_left (add_le_of_nonpos_right hz) ha
    exact (Order.dmClosure_mono hsub).trans_eq A.cut.isNormalCut_left
  add_comm A B := by
    apply DedekindCompletion.ext
    apply DedekindCut.ext
    rw [left_add, left_add]
    congr 1
    ext x
    simp only [mem_image2]
    exact ⟨fun ⟨a, ha, b, hb, h⟩ ↦ ⟨b, hb, a, ha, add_comm b a ▸ h⟩,
      fun ⟨b, hb, a, ha, h⟩ ↦ ⟨a, ha, b, hb, add_comm a b ▸ h⟩⟩
  neg_add_cancel A := by
    apply DedekindCompletion.ext
    apply DedekindCut.ext'
    rw [right_add]
    change upperBounds (Set.image2 (· + ·) (-A).cut.left A.cut.left) =
      (principalCut 0).cut.right
    rw [cut_principalCut, DedekindCut.right_principal]
    ext u
    simp only [mem_Ici, mem_upperBounds]
    constructor
    · intro hu
      have hle : -u ≤ 0 := (isGLB_sub_right_left A).2 fun _ ⟨a, ha, b, hb, hEq⟩ ↦ by
        have hba : -b + a ≤ u :=
          hu _ (Set.mem_image2_of_mem (f := (· + ·)) (Set.mem_image_of_mem Neg.neg hb) ha)
        rw [hEq, neg_le]
        calc -(b - a) = -b + a := by abel
          _ ≤ u := hba
      exact neg_nonpos.mp hle
    · rintro hu _ ⟨_, ⟨b, hb, rfl⟩, a, ha, rfl⟩
      have hb' : b ∈ upperBounds A.cut.left := A.cut.upperBounds_left ▸ hb
      exact (neg_add_nonpos_iff.mpr (hb' ha)).trans hu
  nsmul := nsmulRec
  zsmul := zsmulRec
  zsmul_neg' _ _ := rfl

omit [IsOrderedAddMonoid E] [Module ℝ E] [PosSMulMono ℝ E] [IsArchimedeanLatticeGroup E] in
/-- `0` in `DedekindCompletion E` is `principalCut 0`. -/
@[simp, grind =]
lemma zero_eq_principalCut : (0 : DedekindCompletion E) = principalCut 0 := rfl

instance instIsOrderedAddMonoid : IsOrderedAddMonoid (DedekindCompletion E) where
  add_le_add_left A B hAB C := by
    change (A + C).cut.left ⊆ (B + C).cut.left
    rw [left_add, left_add]
    exact Order.dmClosure_mono (Set.image2_subset_right hAB)

/-- Positive real scalar multiplication `r • A = (r A^-, r A^+)` on `DedekindCompletion E`. -/
@[expose] def posSMul (r : ℝ) (hr : 0 < r) (A : DedekindCompletion E) :
    DedekindCompletion E where
  cut :=
    { extent := (r • ·) '' A.cut.left
      intent := (r • ·) '' A.cut.right
      upperPolar_extent := by
        ext x
        change x ∈ upperBounds ((r • ·) '' A.cut.left) ↔ x ∈ (r • ·) '' A.cut.right
        simp only [mem_upperBounds, mem_image, forall_exists_index, and_imp,
          forall_apply_eq_imp_iff₂]
        constructor
        · intro hx
          refine ⟨r⁻¹ • x, ?_, smul_inv_smul₀ hr.ne' x⟩
          rw [← A.cut.upperBounds_left]
          intro a ha
          exact (le_inv_smul_iff_of_pos hr).mpr (hx a ha)
        · rintro ⟨b, hb, rfl⟩ a ha
          have hb' : b ∈ upperBounds A.cut.left := A.cut.upperBounds_left ▸ hb
          exact smul_le_smul_of_nonneg_left (hb' ha) hr.le
      lowerPolar_intent := by
        ext x
        change x ∈ lowerBounds ((r • ·) '' A.cut.right) ↔ x ∈ (r • ·) '' A.cut.left
        simp only [mem_lowerBounds, mem_image, forall_exists_index, and_imp,
          forall_apply_eq_imp_iff₂]
        constructor
        · intro hx
          refine ⟨r⁻¹ • x, ?_, smul_inv_smul₀ hr.ne' x⟩
          rw [← A.cut.lowerBounds_right]
          intro b hb
          exact (inv_smul_le_iff_of_pos hr).mpr (hx b hb)
        · rintro ⟨a, ha, rfl⟩ b hb
          have hb' : b ∈ upperBounds A.cut.left := A.cut.upperBounds_left ▸ hb
          exact smul_le_smul_of_nonneg_left (hb' ha) hr.le }
  left_nonempty := A.left_nonempty.image _
  right_nonempty := A.right_nonempty.image _

omit [IsOrderedAddMonoid E] [IsArchimedeanLatticeGroup E] in
private lemma posSMul_mono_left {r : ℝ} (hr : 0 < r) {A B : DedekindCompletion E} (hAB : A ≤ B) :
    posSMul r hr A ≤ posSMul r hr B := by
  change (posSMul r hr A).cut.left ⊆ (posSMul r hr B).cut.left
  exact Set.image_mono hAB

omit [IsOrderedAddMonoid E] [IsArchimedeanLatticeGroup E] in
private lemma posSMul_principalCut {r : ℝ} (hr : 0 < r) (x : E) :
    posSMul r hr (principalCut x) = principalCut (r • x) := by
  apply DedekindCompletion.ext
  apply DedekindCut.ext
  ext y
  change y ∈ (r • ·) '' Set.Iic x ↔ y ≤ r • x
  simp only [mem_image, mem_Iic]
  exact ⟨fun ⟨a, ha, h⟩ ↦ h ▸ smul_le_smul_of_nonneg_left ha hr.le,
    fun hy ↦ ⟨r⁻¹ • y, (inv_smul_le_iff_of_pos hr).mpr hy, smul_inv_smul₀ hr.ne' y⟩⟩

omit [IsArchimedeanLatticeGroup E] in
private lemma posSMul_add {r : ℝ} (hr : 0 < r) (A B : DedekindCompletion E) :
    posSMul r hr (A + B) = posSMul r hr A + posSMul r hr B := by
  apply DedekindCompletion.ext
  apply DedekindCut.ext'
  ext u
  change u ∈ (r • ·) '' (A + B).cut.right ↔ u ∈ (posSMul r hr A + posSMul r hr B).cut.right
  rw [right_add, right_add]
  simp only [posSMul, mem_upperBounds, mem_image]
  constructor
  · rintro ⟨w, hw, rfl⟩ _ ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    dsimp only
    rw [← smul_add]
    exact smul_le_smul_of_nonneg_left (hw _ (Set.mem_image2_of_mem (f := (· + ·)) ha hb)) hr.le
  · intro hu
    refine ⟨r⁻¹ • u, ?_, smul_inv_smul₀ hr.ne' u⟩
    rintro _ ⟨a, ha, b, hb, rfl⟩
    refine (le_inv_smul_iff_of_pos hr).mpr ?_
    rw [smul_add]
    exact hu _ (Set.mem_image2_of_mem (f := (· + ·)) (Set.mem_image_of_mem (r • ·) ha)
      (Set.mem_image_of_mem (r • ·) hb))

omit [IsOrderedAddMonoid E] [IsArchimedeanLatticeGroup E] in
private lemma posSMul_posSMul {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (A : DedekindCompletion E) :
    posSMul r hr (posSMul s hs A) = posSMul (r * s) (mul_pos hr hs) A := by
  apply DedekindCompletion.ext
  apply DedekindCut.ext
  ext y
  change (∃ b ∈ (s • ·) '' A.cut.left, r • b = y) ↔ ∃ a ∈ A.cut.left, (r * s) • a = y
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨a, ha, mul_smul r s a⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨s • a, ⟨a, ha, rfl⟩, (mul_smul r s a).symm⟩

omit [IsArchimedeanLatticeGroup E] in
private lemma posSMul_add_smul {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (A : DedekindCompletion E) :
    posSMul (r + s) (add_pos hr hs) A = posSMul r hr A + posSMul s hs A := by
  apply DedekindCompletion.ext
  apply DedekindCut.ext'
  rw [right_add]
  ext u
  change u ∈ ((r + s) • ·) '' A.cut.right ↔
    u ∈ upperBounds (Set.image2 (· + ·) ((r • ·) '' A.cut.left) ((s • ·) '' A.cut.left))
  simp only [mem_upperBounds, mem_image]
  constructor
  · rintro ⟨w, hw, rfl⟩ _ ⟨_, ⟨a₁, ha₁, rfl⟩, _, ⟨a₂, ha₂, rfl⟩, rfl⟩
    have ha : a₁ ⊔ a₂ ∈ A.cut.left := by
      have hcut : DedekindCut.principal (a₁ ⊔ a₂) ≤ A.cut := by
        rw [DedekindCut.principal_sup]
        exact sup_le (DedekindCut.principal_le_iff.mpr ha₁) (DedekindCut.principal_le_iff.mpr ha₂)
      exact DedekindCut.principal_le_iff.mp hcut
    have hw' : w ∈ upperBounds A.cut.left := A.cut.upperBounds_left ▸ hw
    calc r • a₁ + s • a₂
        ≤ r • (a₁ ⊔ a₂) + s • (a₁ ⊔ a₂) :=
          add_le_add (smul_le_smul_of_nonneg_left le_sup_left hr.le)
            (smul_le_smul_of_nonneg_left le_sup_right hs.le)
      _ = (r + s) • (a₁ ⊔ a₂) := (add_smul r s _).symm
      _ ≤ (r + s) • w := smul_le_smul_of_nonneg_left (hw' ha) (add_pos hr hs).le
  · intro hu
    refine ⟨(r + s)⁻¹ • u, ?_, smul_inv_smul₀ (add_pos hr hs).ne' u⟩
    rw [← A.cut.upperBounds_left]
    intro a ha
    refine (le_inv_smul_iff_of_pos (add_pos hr hs)).mpr ?_
    rw [add_smul]
    exact hu _ (Set.mem_image2_of_mem (f := (· + ·)) (Set.mem_image_of_mem (r • ·) ha)
      (Set.mem_image_of_mem (s • ·) ha))

/-- Real scalar multiplication on `DedekindCompletion E`. -/
@[expose] noncomputable def smulCut (r : ℝ) (A : DedekindCompletion E) :
    DedekindCompletion E := by
  classical
  exact if hr : 0 < r then posSMul r hr A
    else if hr' : r < 0 then -(posSMul (-r) (neg_pos.mpr hr') A)
    else 0

omit [IsArchimedeanLatticeGroup E] in
private lemma smulCut_of_pos {r : ℝ} (hr : 0 < r) (A : DedekindCompletion E) :
    smulCut r A = posSMul r hr A := by
  classical
  simp [smulCut, hr]

omit [IsArchimedeanLatticeGroup E] in
private lemma smulCut_of_neg {r : ℝ} (hr : r < 0) (A : DedekindCompletion E) :
    smulCut r A = -(posSMul (-r) (neg_pos.mpr hr) A) := by
  classical
  simp [smulCut, hr, not_lt.mpr hr.le]

omit [IsArchimedeanLatticeGroup E] in
/-- Scalar multiplication by `0` on `DedekindCompletion E` is `0`. -/
lemma smulCut_zero (A : DedekindCompletion E) : smulCut 0 A = 0 := by
  classical
  simp [smulCut]

private lemma smulCut_neg_left (r : ℝ) (A : DedekindCompletion E) :
    smulCut (-r) A = -smulCut r A := by
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · have hnr : 0 < -r := neg_pos.mpr hr
    rw [smulCut_of_pos hnr, smulCut_of_neg hr, neg_neg]
  · rw [neg_zero, smulCut_zero, neg_zero]
  · have hnr : -r < 0 := neg_lt_zero.mpr hr
    rw [smulCut_of_neg hnr, smulCut_of_pos hr]
    congr 1
    apply DedekindCompletion.ext
    apply DedekindCut.ext
    simp [posSMul]

/-- Scalar multiplication distributes over cut addition. -/
lemma smulCut_add_right (r : ℝ) (A B : DedekindCompletion E) :
    smulCut r (A + B) = smulCut r A + smulCut r B := by
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · rw [smulCut_of_neg hr, smulCut_of_neg hr, smulCut_of_neg hr,
      posSMul_add (neg_pos.mpr hr), neg_add]
  · simp [smulCut_zero]
  · rw [smulCut_of_pos hr, smulCut_of_pos hr, smulCut_of_pos hr, posSMul_add hr]

private lemma smulCut_zero_right (r : ℝ) : smulCut r (0 : DedekindCompletion E) = 0 := by
  have h0 := smulCut_add_right r (0 : DedekindCompletion E) 0
  rw [add_zero] at h0
  calc smulCut r (0 : DedekindCompletion E)
      = smulCut r 0 + smulCut r 0 - smulCut r 0 := (add_sub_cancel_right _ _).symm
    _ = smulCut r 0 - smulCut r 0 := by rw [← h0]
    _ = 0 := sub_self _

/-- Addition of scalars distributes over `smulCut`. -/
lemma smulCut_add_left (r s : ℝ) (A : DedekindCompletion E) :
    smulCut (r + s) A = smulCut r A + smulCut s A := by
  have hpos : ∀ {a b : ℝ}, 0 < a → 0 < b → smulCut (a + b) A = smulCut a A + smulCut b A :=
    fun ha hb ↦ by
      rw [smulCut_of_pos (add_pos ha hb), smulCut_of_pos ha, smulCut_of_pos hb,
        posSMul_add_smul ha hb]
  have hsub : ∀ {a b : ℝ}, 0 < a → 0 < b → smulCut (a - b) A = smulCut a A - smulCut b A := by
    intro a b ha hb
    rcases lt_trichotomy a b with hab | hab | hab
    · have h1 : a - b = -(b - a) := by abel
      have hba : 0 < b - a := sub_pos.mpr hab
      have h2 : smulCut b A = smulCut (b - a) A + smulCut a A := by
        simpa [sub_add_cancel] using hpos hba ha
      rw [h1, smulCut_neg_left]
      have h3 : smulCut (b - a) A + (smulCut a A - smulCut b A) = 0 := by
        calc smulCut (b - a) A + (smulCut a A - smulCut b A)
            = (smulCut (b - a) A + smulCut a A) - smulCut b A := (add_sub_assoc _ _ _).symm
          _ = smulCut b A - smulCut b A := by rw [← h2]
          _ = 0 := sub_self _
      exact neg_eq_iff_add_eq_zero.mpr h3
    · subst hab
      simp [smulCut_zero]
    · have hab' : 0 < a - b := sub_pos.mpr hab
      have h2 : smulCut a A = smulCut (a - b) A + smulCut b A := by
        simpa [sub_add_cancel] using hpos hab' hb
      exact eq_sub_of_add_eq h2.symm
  rcases lt_trichotomy r 0 with hr | rfl | hr <;> rcases lt_trichotomy s 0 with hs | rfl | hs
  · have h1 : -(r + s) = (-r) + (-s) := by abel
    rw [← neg_neg (r + s), h1, smulCut_neg_left, hpos (neg_pos.mpr hr) (neg_pos.mpr hs),
      smulCut_neg_left, smulCut_neg_left, neg_add, neg_neg, neg_neg]
  · simp [smulCut_zero]
  · rw [show r + s = s - (-r) by abel, hsub hs (neg_pos.mpr hr), smulCut_neg_left]
    abel
  · simp [smulCut_zero]
  · simp [smulCut_zero]
  · simp [smulCut_zero]
  · rw [show r + s = r - (-s) by abel, hsub hr (neg_pos.mpr hs), smulCut_neg_left]
    abel
  · simp [smulCut_zero]
  · exact hpos hr hs

private lemma posSMul_neg_right {t : ℝ} (ht : 0 < t) (B : DedekindCompletion E) :
    posSMul t ht (-B) = -posSMul t ht B := by
  have h0 : posSMul t ht B + posSMul t ht (-B) = 0 := by
    rw [← posSMul_add ht, add_neg_cancel, ← smulCut_of_pos ht, smulCut_zero_right]
  exact eq_neg_of_add_eq_zero_right h0

/-- Associativity of real scalar multiplication `smulCut`. -/
lemma smulCut_mul (r s : ℝ) (A : DedekindCompletion E) :
    smulCut (r * s) A = smulCut r (smulCut s A) := by
  rcases lt_trichotomy r 0 with hr | rfl | hr <;> rcases lt_trichotomy s 0 with hs | rfl | hs
  · have h1 : r * s = (-r) * (-s) := by ring
    rw [h1, smulCut_of_pos (mul_pos (neg_pos.mpr hr) (neg_pos.mpr hs)),
      smulCut_of_neg hr, smulCut_of_neg hs, posSMul_neg_right, posSMul_posSMul, neg_neg]
  · rw [mul_zero, smulCut_zero, smulCut_zero_right]
  · have h1 : r * s = -((-r) * s) := by ring
    rw [h1, smulCut_neg_left, smulCut_of_pos (mul_pos (neg_pos.mpr hr) hs),
      smulCut_of_neg hr, smulCut_of_pos hs, posSMul_posSMul]
  · simp [smulCut_zero]
  · simp [smulCut_zero]
  · simp [smulCut_zero]
  · have h1 : r * s = -(r * (-s)) := by ring
    rw [h1, smulCut_neg_left, smulCut_of_pos (mul_pos hr (neg_pos.mpr hs)),
      smulCut_of_pos hr, smulCut_of_neg hs, posSMul_neg_right, posSMul_posSMul]
  · rw [mul_zero, smulCut_zero, smulCut_zero_right]
  · rw [smulCut_of_pos (mul_pos hr hs), smulCut_of_pos hr, smulCut_of_pos hs, posSMul_posSMul]

noncomputable instance instModuleReal : Module ℝ (DedekindCompletion E) where
  smul := smulCut
  one_smul A := by
    change smulCut 1 A = A
    rw [smulCut_of_pos zero_lt_one]
    apply DedekindCompletion.ext
    apply DedekindCut.ext
    ext y
    simp [posSMul]
  mul_smul r s A := smulCut_mul r s A
  smul_zero r := by
    change smulCut r 0 = 0
    rcases lt_trichotomy r 0 with hr | rfl | hr
    · rw [smulCut_of_neg hr, zero_eq_principalCut, posSMul_principalCut, smul_zero,
        ← zero_eq_principalCut, neg_zero]
    · exact smulCut_zero 0
    · rw [smulCut_of_pos hr, zero_eq_principalCut, posSMul_principalCut, smul_zero]
  smul_add := smulCut_add_right
  add_smul := smulCut_add_left
  zero_smul := smulCut_zero

instance instPosSMulMonoReal : PosSMulMono ℝ (DedekindCompletion E) where
  smul_le_smul_of_nonneg_left r hr A B hAB := by
    rcases eq_or_lt_of_le hr with rfl | hr'
    · simp
    · change smulCut r A ≤ smulCut r B
      rw [smulCut_of_pos hr', smulCut_of_pos hr']
      exact posSMul_mono_left hr' hAB

/-- Canonical linear vector-lattice embedding of `E` into `DedekindCompletion E`. -/
@[expose] noncomputable def of : E →ₗ[ℝ] DedekindCompletion E where
  toFun := principalCut
  map_add' x y := by
    apply DedekindCompletion.ext
    apply DedekindCut.ext
    rw [left_add]
    ext z
    simp only [cut_principalCut, DedekindCut.left_principal, mem_Iic, Order.mem_dmClosure_iff,
      mem_upperBounds, mem_image2, forall_exists_index, and_imp]
    refine ⟨fun hz u hu ↦ hz.trans (hu _ x le_rfl y le_rfl rfl), fun hz ↦ hz (x + y) ?_⟩
    rintro _ a ha b hb rfl
    exact add_le_add ha hb
  map_smul' r x := by
    dsimp only [RingHom.id_apply]
    change principalCut (r • x) = smulCut r (principalCut x)
    rcases lt_trichotomy r 0 with hr | rfl | hr
    · rw [smulCut_of_neg hr, posSMul_principalCut]
      apply DedekindCompletion.ext
      apply DedekindCut.ext
      ext y
      change y ∈ Set.Iic (r • x) ↔ y ∈ Neg.neg '' Set.Ici ((-r) • x)
      simp only [mem_Iic, mem_image, mem_Ici, neg_smul]
      exact ⟨fun hy ↦ ⟨-y, le_neg.mp (hy.trans_eq (neg_neg (r • x)).symm), neg_neg y⟩,
        fun ⟨b, hb, h⟩ ↦ h ▸ neg_le.mp hb⟩
    · simp [smulCut_zero]
    · rw [smulCut_of_pos hr, posSMul_principalCut]

/-- Evaluation of `DedekindCompletion.of`. -/
@[simp, grind =]
lemma of_apply (x : E) : (of : E →ₗ[ℝ] DedekindCompletion E) x = principalCut x := rfl

/-- `DedekindCompletion.of` is injective. -/
theorem of_injective : Function.Injective (of : E →ₗ[ℝ] DedekindCompletion E) :=
  principalCut_injective

/-- `DedekindCompletion.of` reflects and preserves order. -/
theorem of_le_iff {x y : E} :
    (of : E →ₗ[ℝ] DedekindCompletion E) x ≤ of y ↔ x ≤ y := principalCut_le_iff

/-- `DedekindCompletion.of` is a vector lattice homomorphism. -/
theorem of_isLatticeHom :
    PaperLib.VectorLattice.IsLatticeHom (of : E →ₗ[ℝ] DedekindCompletion E) :=
  fun x y ↦ principalCut_sup x y

/-- `DedekindCompletion.of` preserves binary suprema. -/
theorem of_sup (x y : E) :
    (of : E →ₗ[ℝ] DedekindCompletion E) (x ⊔ y) = of x ⊔ of y := principalCut_sup x y

/-- `DedekindCompletion.of` preserves binary infima. -/
theorem of_inf (x y : E) :
    (of : E →ₗ[ℝ] DedekindCompletion E) (x ⊓ y) = of x ⊓ of y := principalCut_inf x y

/-- `DedekindCompletion.of` preserves moduli. -/
theorem of_abs (x : E) :
    (of : E →ₗ[ℝ] DedekindCompletion E) |x| = |of x| := by
  change (of : E →ₗ[ℝ] DedekindCompletion E) (x ⊔ -x) = of x ⊔ -of x
  rw [of_sup, map_neg]

/-- `DedekindCompletion.of` is majorizing in `DedekindCompletion E`. -/
theorem exists_of_ge (A : DedekindCompletion E) :
    ∃ x : E, A ≤ (of : E →ₗ[ℝ] DedekindCompletion E) x :=
  exists_principalCut_ge A

/-- Every element of `DedekindCompletion E` is bounded below by `of x` for some `x : E`. -/
theorem exists_of_le (A : DedekindCompletion E) :
    ∃ x : E, (of : E →ₗ[ℝ] DedekindCompletion E) x ≤ A :=
  exists_principalCut_le A

/-- Every nonnegative element of `DedekindCompletion E` is bounded above by `of u` for some
`u ≥ 0` in `E`. -/
theorem exists_nonneg_of_ge {A : DedekindCompletion E} (hA : 0 ≤ A) :
    ∃ u : E, 0 ≤ u ∧ A ≤ (of : E →ₗ[ℝ] DedekindCompletion E) u := by
  obtain ⟨u, hu⟩ := exists_of_ge A
  have hu0 : (of : E →ₗ[ℝ] DedekindCompletion E) 0 ≤ of u := hA.trans hu
  exact ⟨u, of_le_iff.mp hu0, hu⟩

/-- The range of `DedekindCompletion.of` is order dense in `DedekindCompletion E`. -/
theorem isOrderDense_range_of :
    PaperLib.VectorLattice.IsOrderDense (LinearMap.range (of : E →ₗ[ℝ] DedekindCompletion E)) := by
  intro A hA
  have h0A : (0 : E) ∈ A.cut.left := by
    have hle : DedekindCut.principal (0 : E) ≤ A.cut := hA.le
    exact DedekindCut.principal_le_iff.mp hle
  have hne : ∃ a ∈ A.cut.left, ¬ a ≤ (0 : E) := by
    by_contra hall
    push Not at hall
    have hle0 : A ≤ 0 := DedekindCut.left_subset_left_iff.mp fun a ha ↦ hall a ha
    exact not_lt_of_ge hle0 hA
  obtain ⟨a, ha, ha0⟩ := hne
  have hap_mem : a⁺ ∈ A.cut.left := by
    have hcut : DedekindCut.principal a⁺ ≤ A.cut := by
      rw [posPart_def, DedekindCut.principal_sup]
      exact sup_le (DedekindCut.principal_le_iff.mpr ha) hA.le
    exact DedekindCut.principal_le_iff.mp hcut
  have hap_pos : (0 : E) < a⁺ :=
    lt_of_le_of_ne (posPart_nonneg a) fun h ↦ ha0 (posPart_eq_zero.mp h.symm)
  exact ⟨of a⁺, ⟨a⁺, rfl⟩,
    (lt_iff_lt_of_le_iff_le' of_le_iff of_le_iff).mpr hap_pos,
    DedekindCut.principal_le_iff.mpr hap_mem⟩

/-- `DedekindCompletion.of` is a regular linear lattice homomorphism: it preserves all existing
suprema and infima in `E`. -/
theorem of_isRegularHom :
    PaperLib.VectorLattice.IsRegularHom (of : E →ₗ[ℝ] DedekindCompletion E) := by
  intro S a _ hS
  refine ⟨?_, ?_⟩
  · rintro _ ⟨s, hs, rfl⟩
    exact of_le_iff.mpr (hS.1 hs)
  · intro B hB
    rw [of_apply, principalCut_def, le_iff_cut_le, DedekindCut.principal_le_iff,
      ← B.cut.lowerBounds_right]
    intro b hb
    have hb' : b ∈ upperBounds B.cut.left := B.cut.upperBounds_left ▸ hb
    refine hS.2 fun s hs ↦ hb' ?_
    have hsb : (of : E →ₗ[ℝ] DedekindCompletion E) s ≤ B := hB ⟨s, hs, rfl⟩
    exact DedekindCut.principal_le_iff.mp hsb

/-- `DedekindCompletion.of` preserves and reflects all existing `IsLUB` relations. -/
theorem of_isLUB_iff {S : Set E} {a : E} (hne : S.Nonempty) :
    IsLUB ((of : E →ₗ[ℝ] DedekindCompletion E) '' S) (of a) ↔ IsLUB S a := by
  refine ⟨fun h ↦ ⟨fun s hs ↦ of_le_iff.mp (h.1 ⟨s, hs, rfl⟩), fun w hw ↦ of_le_iff.mp ?_⟩,
    fun h ↦ of_isRegularHom hne h⟩
  refine h.2 ?_
  rintro _ ⟨s, hs, rfl⟩
  exact of_le_iff.mpr (hw hs)

/-- `DedekindCompletion.of` preserves and reflects all existing `IsGLB` relations. -/
theorem of_isGLB_iff {S : Set E} {a : E} (hne : S.Nonempty) :
    IsGLB ((of : E →ₗ[ℝ] DedekindCompletion E) '' S) (of a) ↔ IsGLB S a := by
  refine ⟨fun h ↦ ⟨fun s hs ↦ of_le_iff.mp (h.1 ⟨s, hs, rfl⟩), fun w hw ↦ of_le_iff.mp ?_⟩,
    fun h ↦ (of_isRegularHom.isGLB hne h)⟩
  refine h.2 ?_
  rintro _ ⟨s, hs, rfl⟩
  exact of_le_iff.mpr (hw hs)

/-- Downward infimum convergence to `0` in `E` is equivalent to downward infimum convergence to `0`
of `of ∘ q` in `DedekindCompletion E`. -/
theorem tendstoDown_of_iff {ι : Type*} [Preorder ι] [Nonempty ι] {q : ι → E} :
    PaperLib.VectorLattice.TendstoDown ((of : E →ₗ[ℝ] DedekindCompletion E) ∘ q) 0 ↔
      PaperLib.VectorLattice.TendstoDown q 0 := by
  have hanti : Antitone ((of : E →ₗ[ℝ] DedekindCompletion E) ∘ q) ↔ Antitone q :=
    ⟨fun h i j hij ↦ of_le_iff.mp (h hij), fun h i j hij ↦ of_le_iff.mpr (h hij)⟩
  have hrange : Set.range ((of : E →ₗ[ℝ] DedekindCompletion E) ∘ q) =
      (of : E →ₗ[ℝ] DedekindCompletion E) '' Set.range q := Set.range_comp _ q
  rw [tendstoDown_iff, tendstoDown_iff, hanti, hrange,
    ← map_zero (of : E →ₗ[ℝ] DedekindCompletion E),
    of_isGLB_iff (Set.range_nonempty q)]

instance instIsArchimedeanLatticeGroup : IsArchimedeanLatticeGroup (DedekindCompletion E) := by
  rw [isArchimedeanLatticeGroup_iff]
  intro A B hA hB hb
  obtain ⟨u, hu⟩ := exists_of_ge B
  apply DedekindCompletion.ext
  apply DedekindCut.ext
  refine Set.Subset.antisymm (fun a ha ↦ ?_) ?_
  · rw [zero_eq_principalCut, cut_principalCut, DedekindCut.left_principal, mem_Iic]
    have hap_mem : a⁺ ∈ A.cut.left := by
      have hcut : DedekindCut.principal a⁺ ≤ A.cut := by
        rw [posPart_def, DedekindCut.principal_sup]
        exact sup_le (DedekindCut.principal_le_iff.mpr ha) hA
      exact DedekindCut.principal_le_iff.mp hcut
    have hnsmul : ∀ n : ℕ, n • a⁺ ≤ u := fun n ↦ by
      have hle : (of : E →ₗ[ℝ] DedekindCompletion E) (n • a⁺) ≤ of u := by
        rw [map_nsmul (of : E →ₗ[ℝ] DedekindCompletion E)]
        exact (nsmul_le_nsmul_right (M := DedekindCompletion E)
          (DedekindCut.principal_le_iff.mpr hap_mem) n).trans ((hb n).trans hu)
      exact of_le_iff.mp hle
    have hap0 : a⁺ = 0 :=
      IsArchimedeanLatticeGroup.eq_zero_of_forall_nsmul_le (posPart_nonneg a)
        (of_le_iff.mp (hB.trans hu)) hnsmul
    exact (le_posPart a).trans_eq hap0
  · exact DedekindCut.left_subset_left_iff.mpr hA

/-- Positive witness: `DedekindCompletion ℚ` is Dedekind complete (whereas `ℚ` is not). -/
theorem isDedekindComplete_rat :
    PaperLib.VectorLattice.IsDedekindComplete (DedekindCompletion ℚ) :=
  instIsDedekindComplete

end ArchimedeanVectorLattice

section RealWitness

private lemma eq_of_sSup_real (A : DedekindCompletion ℝ) : A = of (sSup A.cut.left) := by
  obtain ⟨a, ha⟩ := A.left_nonempty
  obtain ⟨b, hb⟩ := A.right_nonempty
  have hbdd : BddAbove A.cut.left := ⟨b, fun x hx ↦ (A.cut.upperBounds_left ▸ hb) hx⟩
  have hlub : IsLUB A.cut.left (sSup A.cut.left) := isLUB_csSup ⟨a, ha⟩ hbdd
  apply DedekindCompletion.ext
  apply DedekindCut.ext
  ext x
  rw [of_apply, cut_principalCut, DedekindCut.left_principal, Set.mem_Iic]
  refine ⟨fun hx ↦ hlub.1 hx, fun hx ↦ ?_⟩
  rw [← A.cut.lowerBounds_right]
  intro y hy
  exact hx.trans (hlub.2 fun z hz ↦ (A.cut.upperBounds_left ▸ hy) hz)

/-- Canonical order isomorphism `DedekindCompletion ℝ ≃o ℝ`. -/
@[expose] noncomputable def realOrderIso : DedekindCompletion ℝ ≃o ℝ where
  toFun A := sSup A.cut.left
  invFun x := of x
  left_inv A := by exact (eq_of_sSup_real A).symm
  right_inv x := by
    change sSup (of x).cut.left = x
    rw [of_apply, cut_principalCut, DedekindCut.left_principal]
    exact csSup_Iic
  map_rel_iff' {A B} := by
    change sSup A.cut.left ≤ sSup B.cut.left ↔ A ≤ B
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rw [eq_of_sSup_real A, eq_of_sSup_real B, of_le_iff]
      exact h
    · obtain ⟨b, hb⟩ := B.right_nonempty
      exact csSup_le A.left_nonempty fun x hx ↦
        le_csSup ⟨b, fun z hz ↦ (B.cut.upperBounds_left ▸ hb) hz⟩
          ((DedekindCut.left_subset_left_iff.mpr h) hx)

/-- Evaluation formula for `DedekindCompletion.realOrderIso`. -/
@[simp, grind =]
lemma realOrderIso_apply (A : DedekindCompletion ℝ) : realOrderIso A = sSup A.cut.left := rfl

/-- Evaluation formula for `DedekindCompletion.realOrderIso.symm`. -/
@[simp, grind =]
lemma realOrderIso_symm_apply (x : ℝ) : realOrderIso.symm x = of x := rfl

/-- Canonical `ℝ`-linear equivalence `DedekindCompletion ℝ ≃ₗ[ℝ] ℝ`. -/
@[expose] noncomputable def realLinearEquiv : DedekindCompletion ℝ ≃ₗ[ℝ] ℝ where
  toFun := realOrderIso
  invFun := of
  left_inv A := by
    change of (realOrderIso A) = A
    exact (eq_of_sSup_real A).symm
  right_inv x := realOrderIso.apply_symm_apply x
  map_add' A B := by
    have hA : A = of (realOrderIso A) := eq_of_sSup_real A
    have hB : B = of (realOrderIso B) := eq_of_sSup_real B
    conv_lhs => rw [hA, hB, ← map_add]
    exact realOrderIso.apply_symm_apply (realOrderIso A + realOrderIso B)
  map_smul' r A := by
    have hA : A = of (realOrderIso A) := eq_of_sSup_real A
    conv_lhs => rw [hA, ← map_smul]
    exact realOrderIso.apply_symm_apply (r • realOrderIso A)

/-- Evaluation formula for `DedekindCompletion.realLinearEquiv`. -/
@[simp, grind =]
lemma realLinearEquiv_apply (A : DedekindCompletion ℝ) : realLinearEquiv A = sSup A.cut.left := rfl

/-- Evaluation formula for `DedekindCompletion.realLinearEquiv.symm`. -/
@[simp, grind =]
lemma realLinearEquiv_symm_apply (x : ℝ) : realLinearEquiv.symm x = of x := rfl

end RealWitness

end DedekindCompletion

end VectorLattice
