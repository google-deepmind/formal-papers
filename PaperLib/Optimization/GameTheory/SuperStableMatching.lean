module

public import PaperLib.Combinatorics.Digraph.Acyclic
public import PaperLib.Optimization.GameTheory.StableMatching

import Mathlib.Order.Extension.Linear
import Mathlib.Tactic

/-!
# Partial Preference Rankings, Super-Stable Matchings, and Spieker's Intersection Theorem

This module develops Irving's super-stability theory for two-sided one-to-one matching markets with
incomplete / tied preferences represented directly on canonical acyclic digraph families
`(Pu : U → Digraph A)` and `(Pa : A → Digraph U)` (`GameTheory.IsPartialRank`), together with
Spieker's characterization of super-stable matchings as the intersection of stable matchings across
all compatible strict linear extensions:

1. **Partial preference rankings and compatibility**: `GameTheory.IsPartialRank` requires every
   agent's preference digraph to be acyclic (`Digraph.IsAcyclic`), inducing strict partial orders
   `GameTheory.userStrictPref` and `GameTheory.armStrictPref` via `Relation.TransGen`.
   `GameTheory.strictToDigraph` embeds strict linear orders as acyclic preference digraphs.
   `GameTheory.IsCompatible`, `GameTheory.IsCompatibleFullRank`, and
   `GameTheory.compatibleFullRanks` formalize non-contradictory refinements and compatible full
   linear extensions, proved nonempty on arbitrary types via Szpilrajn's extension theorem
   (`GameTheory.nonempty_compatibleFullRanks`).
2. **Weak blocking pairs and super-stability**: `GameTheory.IsWeakBlockingPair` and
   `GameTheory.IsSuperStableMatching` (`GameTheory.superStableMatchings`) formalize Irving's
   super-stability condition (no pair `(i, j)` outside `M` where neither side strictly prefers its
   current partner over the other).
3. **Spieker's intersection theorem and admissible partial rankings**:
   `GameTheory.superStableMatchings_eq_iInter_compatibleFullRanks` proves on arbitrary `U A : Type*`
   that `superStableMatchings Pu Pa = ⋂ F ∈ compatibleFullRanks Pu Pa, stableMatchings F.1 F.2`.
   `GameTheory.IsAdmissiblePartialRank` and `GameTheory.admissiblePartialRanks` formalize admissible
   partial rankings for true strict rankings `(Fu, Fa)`, with sound inclusion
   `GameTheory.superStableMatchings_subset_stableMatchings_of_mem_admissible`.
4. **Benchmarks**: `Fin 2` witnesses demonstrating both empty and nonempty super-stable matching
   sets (`GameTheory.exists_fin_two_superStable_nonempty_and_empty`).

## Main declarations

- `GameTheory.IsPartialRank`, `GameTheory.strictToDigraph`, `GameTheory.userStrictPref`,
  `GameTheory.armStrictPref`.
- `GameTheory.IsCompatible`, `GameTheory.IsCompatibleFullRank`, `GameTheory.compatibleFullRanks`,
  `GameTheory.isCompatibleFullRank_iff`, `GameTheory.nonempty_compatibleFullRanks`,
  `GameTheory.compatibleFullRanks_anti`.
- `GameTheory.userWeaklyPrefers`, `GameTheory.armWeaklyPrefers`, `GameTheory.IsWeakBlockingPair`,
  `GameTheory.IsSuperStableMatching`, `GameTheory.superStableMatchings`,
  `GameTheory.superStableMatchings_strictToDigraph`.
- `GameTheory.superStableMatchings_eq_iInter_compatibleFullRanks`,
  `GameTheory.superStableMatchings_mono`, `GameTheory.IsAdmissiblePartialRank`,
  `GameTheory.admissiblePartialRanks`,
  `GameTheory.superStableMatchings_subset_stableMatchings_of_mem_compatibleFullRanks`,
  `GameTheory.superStableMatchings_subset_stableMatchings_of_mem_admissible`,
  `GameTheory.strictToDigraph_mem_admissible`,
  `GameTheory.exists_fin_two_superStable_nonempty_and_empty`.

## References

* Soumya Basu, *Competing Bandits in Matching Markets via Super Stability*, arXiv:2506.15926
  (2026) (source licensed under CC BY 4.0).
-/

public section

open Relation

namespace GameTheory

section PartialRanks

variable {U A : Type*}

/-- A pair of preference digraph families `(Pu : U → Digraph A, Pa : A → Digraph U)` forms a valid
partial ranking if every user's digraph and every arm's digraph is acyclic. -/
def IsPartialRank (Pu : U → Digraph A) (Pa : A → Digraph U) : Prop :=
  (∀ i : U, (Pu i).IsAcyclic) ∧ ∀ j : A, (Pa j).IsAcyclic

theorem isPartialRank_def (Pu : U → Digraph A) (Pa : A → Digraph U) :
    IsPartialRank Pu Pa = ((∀ i : U, (Pu i).IsAcyclic) ∧ ∀ j : A, (Pa j).IsAcyclic) := by rfl

theorem isPartialRank_iff {Pu : U → Digraph A} {Pa : A → Digraph U} :
    IsPartialRank Pu Pa ↔ (∀ i : U, (Pu i).IsAcyclic) ∧ ∀ j : A, (Pa j).IsAcyclic := by rfl

theorem isPartialRank_bot : IsPartialRank (⊥ : U → Digraph A) (⊥ : A → Digraph U) :=
  ⟨fun _ ↦ Digraph.isAcyclic_bot, fun _ ↦ Digraph.isAcyclic_bot⟩

/-- Embeds a family of strict linear orders `F : ι → LinearOrder α` as acyclic preference digraphs
whose arcs `(x, y)` record strict preference `y < x`. -/
def strictToDigraph {ι α : Type*} (F : ι → LinearOrder α) (k : ι) : Digraph α :=
  ⟨fun x y ↦ @LT.lt α (F k).toLT y x⟩

theorem strictToDigraph_def {ι α : Type*} (F : ι → LinearOrder α) (k : ι) :
    strictToDigraph F k = ⟨fun x y ↦ @LT.lt α (F k).toLT y x⟩ := by rfl

@[simp]
theorem strictToDigraph_adj {ι α : Type*} (F : ι → LinearOrder α) (k : ι) (x y : α) :
    (strictToDigraph F k).Adj x y ↔ @LT.lt α (F k).toLT y x := by rfl

theorem isAcyclic_strictToDigraph {ι α : Type*} (F : ι → LinearOrder α) (k : ι) :
    (strictToDigraph F k).IsAcyclic := by
  unfold strictToDigraph
  intro x hxx
  let l := F k
  have htrans : ∀ {a b : α},
      TransGen (fun u v ↦ @LT.lt α l.toLT v u) a b → @LT.lt α l.toLT b a := by
    intro a b h
    induction h with
    | single h => exact h
    | tail _ h ih => exact lt_trans h ih
  exact lt_irrefl x (htrans hxx)

theorem isPartialRank_strictToDigraph (Fu : U → LinearOrder A) (Fa : A → LinearOrder U) :
    IsPartialRank (strictToDigraph Fu) (strictToDigraph Fa) :=
  ⟨isAcyclic_strictToDigraph Fu, isAcyclic_strictToDigraph Fa⟩

/-- User `i` strictly prefers `j` over `j'` under `Pu` if there is a nonempty directed walk from
`j` to `j'` in `Pu i`. -/
def userStrictPref (Pu : U → Digraph A) (i : U) (j j' : A) : Prop :=
  TransGen (Pu i).Adj j j'

theorem userStrictPref_def (Pu : U → Digraph A) (i : U) (j j' : A) :
    userStrictPref Pu i j j' = TransGen (Pu i).Adj j j' := by rfl

@[simp]
theorem userStrictPref_bot (i : U) (j j' : A) :
    ¬ userStrictPref (⊥ : U → Digraph A) i j j' := by
  unfold userStrictPref
  intro h
  obtain ⟨_, hadj, -⟩ := TransGen.head'_iff.mp h
  exact hadj

@[simp]
theorem userStrictPref_strictToDigraph (Fu : U → LinearOrder A) (i : U) (j j' : A) :
    userStrictPref (strictToDigraph Fu) i j j' ↔ @LT.lt A (Fu i).toLT j' j := by
  unfold userStrictPref strictToDigraph
  let l := Fu i
  constructor
  · intro h
    induction h with
    | single h => exact h
    | tail _ h ih => exact lt_trans h ih
  · exact fun h ↦ TransGen.single h

/-- Arm `j` strictly prefers `i` over `i'` under `Pa` if there is a nonempty directed walk from
`i` to `i'` in `Pa j`. -/
def armStrictPref (Pa : A → Digraph U) (j : A) (i i' : U) : Prop :=
  TransGen (Pa j).Adj i i'

theorem armStrictPref_def (Pa : A → Digraph U) (j : A) (i i' : U) :
    armStrictPref Pa j i i' = TransGen (Pa j).Adj i i' := by rfl

@[simp]
theorem armStrictPref_bot (j : A) (i i' : U) :
    ¬ armStrictPref (⊥ : A → Digraph U) j i i' := by
  unfold armStrictPref
  intro h
  obtain ⟨_, hadj, -⟩ := TransGen.head'_iff.mp h
  exact hadj

@[simp]
theorem armStrictPref_strictToDigraph (Fa : A → LinearOrder U) (j : A) (i i' : U) :
    armStrictPref (strictToDigraph Fa) j i i' ↔ @LT.lt U (Fa j).toLT i' i := by
  unfold armStrictPref strictToDigraph
  let l := Fa j
  constructor
  · intro h
    induction h with
    | single h => exact h
    | tail _ h ih => exact lt_trans h ih
  · exact fun h ↦ TransGen.single h

/-- Partial ranking `(Pu', Pa')` is compatible with `(Pu, Pa)` if no strict preference in
`(Pu', Pa')` reverses a strict preference in `(Pu, Pa)`. -/
def IsCompatible (Pu' : U → Digraph A) (Pa' : A → Digraph U)
    (Pu : U → Digraph A) (Pa : A → Digraph U) : Prop :=
  (∀ (i : U) (j j' : A), userStrictPref Pu' i j j' → ¬ userStrictPref Pu i j' j) ∧
    ∀ (j : A) (i i' : U), armStrictPref Pa' j i i' → ¬ armStrictPref Pa j i' i

theorem isCompatible_def (Pu' : U → Digraph A) (Pa' : A → Digraph U)
    (Pu : U → Digraph A) (Pa : A → Digraph U) :
    IsCompatible Pu' Pa' Pu Pa =
      ((∀ (i : U) (j j' : A), userStrictPref Pu' i j j' → ¬ userStrictPref Pu i j' j) ∧
        ∀ (j : A) (i i' : U), armStrictPref Pa' j i i' → ¬ armStrictPref Pa j i' i) := by rfl

theorem isCompatible_iff {Pu' : U → Digraph A} {Pa' : A → Digraph U}
    {Pu : U → Digraph A} {Pa : A → Digraph U} :
    IsCompatible Pu' Pa' Pu Pa ↔
      (∀ (i : U) (j j' : A), userStrictPref Pu' i j j' → ¬ userStrictPref Pu i j' j) ∧
        ∀ (j : A) (i i' : U), armStrictPref Pa' j i i' → ¬ armStrictPref Pa j i' i := by rfl

/-- Strict ranking `(Fu, Fa)` is a compatible full rank for `(Pu, Pa)` if its embedded digraph
ranking is compatible with `(Pu, Pa)`. -/
def IsCompatibleFullRank (Fu : U → LinearOrder A) (Fa : A → LinearOrder U)
    (Pu : U → Digraph A) (Pa : A → Digraph U) : Prop :=
  IsCompatible (strictToDigraph Fu) (strictToDigraph Fa) Pu Pa

theorem isCompatibleFullRank_def (Fu : U → LinearOrder A) (Fa : A → LinearOrder U)
    (Pu : U → Digraph A) (Pa : A → Digraph U) :
    IsCompatibleFullRank Fu Fa Pu Pa =
      IsCompatible (strictToDigraph Fu) (strictToDigraph Fa) Pu Pa := by rfl

/-- For any acyclic partial ranking `(Pu, Pa)`, a strict ranking `(Fu, Fa)` is compatible with
`(Pu, Pa)` if and only if `(Fu, Fa)` linearly extends every strict preference in `(Pu, Pa)`. -/
theorem isCompatibleFullRank_iff {Fu : U → LinearOrder A} {Fa : A → LinearOrder U}
    {Pu : U → Digraph A} {Pa : A → Digraph U} (hP : IsPartialRank Pu Pa) :
    IsCompatibleFullRank Fu Fa Pu Pa ↔
      (∀ (i : U) (j j' : A), userStrictPref Pu i j j' → @LT.lt A (Fu i).toLT j' j) ∧
        ∀ (j : A) (i i' : U), armStrictPref Pa j i i' → @LT.lt U (Fa j).toLT i' i := by
  simp only [isCompatibleFullRank_def, isCompatible_iff, userStrictPref_strictToDigraph,
    armStrictPref_strictToDigraph]
  refine ⟨fun ⟨hu, ha⟩ ↦ ⟨fun i j j' hp ↦ ?_, fun j i i' hp ↦ ?_⟩,
    fun ⟨hu, ha⟩ ↦ ⟨fun i j j' hf hp ↦ ?_, fun j i i' hf hp ↦ ?_⟩⟩
  · let l := Fu i
    have hne : j ≠ j' := (hP.1 i).ne_of_transGen hp
    rcases @lt_trichotomy A l j' j with hlt | heq | hgt
    · exact hlt
    · exact absurd heq.symm hne
    · exact absurd hp (hu i j' j hgt)
  · let l := Fa j
    have hne : i ≠ i' := (hP.2 j).ne_of_transGen hp
    rcases @lt_trichotomy U l i' i with hlt | heq | hgt
    · exact hlt
    · exact absurd heq.symm hne
    · exact absurd hp (ha j i' i hgt)
  · let l := Fu i
    exact @lt_asymm A l.toPreorder _ _ hf (hu i j' j hp)
  · let l := Fa j
    exact @lt_asymm U l.toPreorder _ _ hf (ha j i' i hp)

/-- The set of all strict full rankings `(Fu, Fa)` compatible with `(Pu, Pa)`. -/
def compatibleFullRanks (Pu : U → Digraph A) (Pa : A → Digraph U) :
    Set ((U → LinearOrder A) × (A → LinearOrder U)) :=
  {F | IsCompatibleFullRank F.1 F.2 Pu Pa}

theorem compatibleFullRanks_def (Pu : U → Digraph A) (Pa : A → Digraph U) :
    compatibleFullRanks Pu Pa = {F | IsCompatibleFullRank F.1 F.2 Pu Pa} := by rfl

@[simp]
theorem mem_compatibleFullRanks_iff {F : (U → LinearOrder A) × (A → LinearOrder U)}
    {Pu : U → Digraph A} {Pa : A → Digraph U} :
    F ∈ compatibleFullRanks Pu Pa ↔ IsCompatibleFullRank F.1 F.2 Pu Pa := by rfl

@[simp]
theorem compatibleFullRanks_bot :
    compatibleFullRanks (⊥ : U → Digraph A) (⊥ : A → Digraph U) = Set.univ := by
  ext F
  simp [isCompatibleFullRank_def, isCompatible_iff]

@[simp]
theorem compatibleFullRanks_strictToDigraph (Fu : U → LinearOrder A) (Fa : A → LinearOrder U) :
    compatibleFullRanks (strictToDigraph Fu) (strictToDigraph Fa) = {(Fu, Fa)} := by
  ext ⟨Fu', Fa'⟩
  rw [mem_compatibleFullRanks_iff,
    isCompatibleFullRank_iff (isPartialRank_strictToDigraph Fu Fa), Set.mem_singleton_iff,
    Prod.mk.injEq]
  simp only [userStrictPref_strictToDigraph, armStrictPref_strictToDigraph]
  refine ⟨fun ⟨hu, ha⟩ ↦ ⟨funext fun i ↦ ?_, funext fun j ↦ ?_⟩,
    fun ⟨h₁, h₂⟩ ↦ by subst h₁; subst h₂; exact ⟨fun _ _ _ h ↦ h, fun _ _ _ h ↦ h⟩⟩
  · refine LinearOrder.ext_lt fun a b ↦ ⟨fun hab ↦ ?_, fun hab ↦ hu i b a hab⟩
    let l := Fu i
    let l' := Fu' i
    rcases @lt_trichotomy A l a b with hlt | rfl | hgt
    · exact hlt
    · exact absurd hab (@lt_irrefl A l'.toPreorder a)
    · exact absurd (@lt_asymm A l'.toPreorder a b hab (hu i a b hgt)) False.elim
  · refine LinearOrder.ext_lt fun a b ↦ ⟨fun hab ↦ ?_, fun hab ↦ ha j b a hab⟩
    let l := Fa j
    let l' := Fa' j
    rcases @lt_trichotomy U l a b with hlt | rfl | hgt
    · exact hlt
    · exact absurd hab (@lt_irrefl U l'.toPreorder a)
    · exact absurd (@lt_asymm U l'.toPreorder a b hab (ha j a b hgt)) False.elim

/-- Adding arcs to a partial ranking shrinks the set of compatible full rankings. -/
theorem compatibleFullRanks_anti {Pu₁ Pu₂ : U → Digraph A} {Pa₁ Pa₂ : A → Digraph U}
    (hu : Pu₁ ≤ Pu₂) (ha : Pa₁ ≤ Pa₂) :
    compatibleFullRanks Pu₂ Pa₂ ⊆ compatibleFullRanks Pu₁ Pa₁ := by
  intro F hF
  simp only [mem_compatibleFullRanks_iff, isCompatibleFullRank_def, isCompatible_iff,
    userStrictPref_def, armStrictPref_def] at hF ⊢
  exact ⟨fun i j j' hf hp ↦ hF.1 i j j' hf (TransGen.mono (hu i) j' j hp),
    fun j i i' hf hp ↦ hF.2 j i i' hf (TransGen.mono (ha j) i' i hp)⟩

@[instance_reducible]
private noncomputable def linearOrderOfIsLinearOrder {V : Type*} (s : V → V → Prop)
    (hs : IsLinearOrder V s) : LinearOrder V :=
  let po : PartialOrder V :=
    { le := s
      lt := fun a b ↦ s a b ∧ ¬ s b a
      le_refl := hs.refl
      le_trans := fun _ _ _ ↦ hs.trans _ _ _
      le_antisymm := fun _ _ ↦ hs.antisymm _ _
      lt_iff_le_not_ge := fun _ _ ↦ .rfl }
  { po with
    le_total := hs.total
    toDecidableLE := Classical.decRel s }

private theorem exists_linearOrder_extending_acyclic {V : Type*} {D : Digraph V}
    (hD : D.IsAcyclic) :
    ∃ l : LinearOrder V, ∀ x y : V, TransGen D.Adj x y → @LT.lt V l.toLT y x := by
  let r : V → V → Prop := ReflTransGen D.reverse.Adj
  have hr : IsPartialOrder V r := hD.reverse.isPartialOrder_reflTransGen
  obtain ⟨s, hs, hrs⟩ := @extend_partialOrder V r hr
  let l := linearOrderOfIsLinearOrder s hs
  refine ⟨l, fun x y hxy ↦ ?_⟩
  have hyx_rev : TransGen D.reverse.Adj y x := Digraph.transGen_reverse_iff.mpr hxy
  have hrs_yx : s y x := hrs y x hyx_rev.to_reflTransGen
  have hne : y ≠ x := (hD.ne_of_transGen hxy).symm
  exact ⟨hrs_yx, fun hxy_s ↦ hne (hs.antisymm y x hrs_yx hxy_s)⟩

private theorem exists_linearOrder_separating_acyclic {V : Type*} {D : Digraph V}
    (hD : D.IsAcyclic) {a b : V} (hab_ne : a ≠ b) (hnot : ¬ TransGen D.Adj a b) :
    ∃ l : LinearOrder V,
      (∀ x y : V, TransGen D.Adj x y → @LT.lt V l.toLT y x) ∧ @LT.lt V l.toLT a b := by
  let r : V → V → Prop := ReflTransGen D.reverse.Adj
  have hr : IsPartialOrder V r := hD.reverse.isPartialOrder_reflTransGen
  have hnot_rba : ¬ r b a := by
    intro hba
    have hab_rt : ReflTransGen D.Adj a b := Digraph.reflTransGen_reverse_iff.mp hba
    rcases reflTransGen_iff_eq_or_transGen.mp hab_rt with rfl | htr
    · exact hab_ne rfl
    · exact hnot htr
  let r' : V → V → Prop := fun x y ↦ r x y ∨ (r x a ∧ r b y)
  have hr' : IsPartialOrder V r' :=
    { refl := fun x ↦ Or.inl (hr.refl x)
      trans := fun x y z hxy hyz ↦ by
        rcases hxy with hxy | ⟨hxa, hby⟩ <;> rcases hyz with hyz | ⟨hya, hbz⟩
        · exact Or.inl (hr.trans x y z hxy hyz)
        · exact Or.inr ⟨hr.trans x y a hxy hya, hbz⟩
        · exact Or.inr ⟨hxa, hr.trans b y z hby hyz⟩
        · exact Or.inr ⟨hxa, hbz⟩
      antisymm := fun x y hxy hyx ↦ by
        rcases hxy with hxy | ⟨hxa, hby⟩ <;> rcases hyx with hyx | ⟨hya, hbx⟩
        · exact hr.antisymm x y hxy hyx
        · exact False.elim (hnot_rba (hr.trans b x a hbx (hr.trans x y a hxy hya)))
        · exact False.elim (hnot_rba (hr.trans b y a hby (hr.trans y x a hyx hxa)))
        · exact False.elim (hnot_rba (hr.trans b y a hby hya)) }
  obtain ⟨s, hs, hrs⟩ := @extend_partialOrder V r' hr'
  let l := linearOrderOfIsLinearOrder s hs
  refine ⟨l, fun x y hxy ↦ ?_, ?_⟩
  · have hyx_rev : TransGen D.reverse.Adj y x := Digraph.transGen_reverse_iff.mpr hxy
    have hrs_yx : s y x := hrs y x (Or.inl hyx_rev.to_reflTransGen)
    have hne : y ≠ x := (hD.ne_of_transGen hxy).symm
    exact ⟨hrs_yx, fun hxy_s ↦ hne (hs.antisymm y x hrs_yx hxy_s)⟩
  · have hrs_ab : s a b := hrs a b (Or.inr ⟨hr.refl a, hr.refl b⟩)
    exact ⟨hrs_ab, fun hba_s ↦ hab_ne (hs.antisymm a b hrs_ab hba_s)⟩

/-- Every acyclic partial ranking `(Pu, Pa)` admits at least one compatible strict full ranking. -/
theorem nonempty_compatibleFullRanks {Pu : U → Digraph A} {Pa : A → Digraph U}
    (hP : IsPartialRank Pu Pa) :
    (compatibleFullRanks Pu Pa).Nonempty := by
  choose lu hlu using fun i ↦ exists_linearOrder_extending_acyclic (hP.1 i)
  choose la hla using fun j ↦ exists_linearOrder_extending_acyclic (hP.2 j)
  exact ⟨(lu, la), (isCompatibleFullRank_iff hP).mpr ⟨hlu, hla⟩⟩

end PartialRanks

section SuperStability

variable {U A : Type*}

/-- User `i` weakly prefers (prefers or is indifferent/incomparable to) arm `j` over `M i` under
`Pu` if `M i ≠ some j` and `M i` does not strictly dominate `j` in `Pu`. -/
def userWeaklyPrefers (Pu : U → Digraph A) (M : U ≃. A) (i : U) (j : A) : Prop :=
  M i ≠ some j ∧ ∀ j₀ : A, M i = some j₀ → ¬ userStrictPref Pu i j₀ j

theorem userWeaklyPrefers_def (Pu : U → Digraph A) (M : U ≃. A) (i : U) (j : A) :
    userWeaklyPrefers Pu M i j =
      (M i ≠ some j ∧ ∀ j₀ : A, M i = some j₀ → ¬ userStrictPref Pu i j₀ j) := by rfl

theorem userWeaklyPrefers_iff {Pu : U → Digraph A} {M : U ≃. A} {i : U} {j : A} :
    userWeaklyPrefers Pu M i j ↔
      M i ≠ some j ∧ ∀ j₀ : A, M i = some j₀ → ¬ userStrictPref Pu i j₀ j := by rfl

/-- Arm `j` weakly prefers (prefers or is indifferent/incomparable to) user `i` over `M.symm j`
under `Pa` if `M.symm j ≠ some i` and `M.symm j` does not strictly dominate `i` in `Pa`. -/
def armWeaklyPrefers (Pa : A → Digraph U) (M : U ≃. A) (j : A) (i : U) : Prop :=
  M.symm j ≠ some i ∧ ∀ i₀ : U, M.symm j = some i₀ → ¬ armStrictPref Pa j i₀ i

theorem armWeaklyPrefers_def (Pa : A → Digraph U) (M : U ≃. A) (j : A) (i : U) :
    armWeaklyPrefers Pa M j i =
      (M.symm j ≠ some i ∧ ∀ i₀ : U, M.symm j = some i₀ → ¬ armStrictPref Pa j i₀ i) := by rfl

theorem armWeaklyPrefers_iff {Pa : A → Digraph U} {M : U ≃. A} {j : A} {i : U} :
    armWeaklyPrefers Pa M j i ↔
      M.symm j ≠ some i ∧ ∀ i₀ : U, M.symm j = some i₀ → ¬ armStrictPref Pa j i₀ i := by rfl

/-- Pair `(i, j)` weakly blocks matching `M` under `(Pu, Pa)` if `i` weakly prefers `j` over `M i`
and `j` weakly prefers `i` over `M.symm j`. -/
def IsWeakBlockingPair (Pu : U → Digraph A) (Pa : A → Digraph U) (M : U ≃. A)
    (i : U) (j : A) : Prop :=
  userWeaklyPrefers Pu M i j ∧ armWeaklyPrefers Pa M j i

theorem isWeakBlockingPair_def (Pu : U → Digraph A) (Pa : A → Digraph U) (M : U ≃. A)
    (i : U) (j : A) :
    IsWeakBlockingPair Pu Pa M i j =
      (userWeaklyPrefers Pu M i j ∧ armWeaklyPrefers Pa M j i) := by rfl

@[simp, grind =]
theorem isWeakBlockingPair_iff {Pu : U → Digraph A} {Pa : A → Digraph U} {M : U ≃. A}
    {i : U} {j : A} :
    IsWeakBlockingPair Pu Pa M i j ↔
      userWeaklyPrefers Pu M i j ∧ armWeaklyPrefers Pa M j i := by rfl

/-- A matching `M : U ≃. A` is super-stable under `(Pu, Pa)` (Irving 1994) if it admits no weak
blocking pair. -/
def IsSuperStableMatching (Pu : U → Digraph A) (Pa : A → Digraph U) (M : U ≃. A) : Prop :=
  ∀ (i : U) (j : A), ¬ IsWeakBlockingPair Pu Pa M i j

theorem isSuperStableMatching_def (Pu : U → Digraph A) (Pa : A → Digraph U) (M : U ≃. A) :
    IsSuperStableMatching Pu Pa M = ∀ (i : U) (j : A), ¬ IsWeakBlockingPair Pu Pa M i j := by rfl

theorem isSuperStableMatching_iff {Pu : U → Digraph A} {Pa : A → Digraph U} {M : U ≃. A} :
    IsSuperStableMatching Pu Pa M ↔ ∀ (i : U) (j : A), ¬ IsWeakBlockingPair Pu Pa M i j := by rfl

/-- The set of all super-stable matchings under `(Pu, Pa)`. -/
def superStableMatchings (Pu : U → Digraph A) (Pa : A → Digraph U) : Set (U ≃. A) :=
  {M | IsSuperStableMatching Pu Pa M}

theorem superStableMatchings_def (Pu : U → Digraph A) (Pa : A → Digraph U) :
    superStableMatchings Pu Pa = {M | IsSuperStableMatching Pu Pa M} := by rfl

@[simp]
theorem mem_superStableMatchings_iff {Pu : U → Digraph A} {Pa : A → Digraph U} {M : U ≃. A} :
    M ∈ superStableMatchings Pu Pa ↔ IsSuperStableMatching Pu Pa M := by rfl

/-- **Spieker's intersection theorem (1995)**: for any acyclic partial ranking `(Pu, Pa)`, the set
of super-stable matchings equals the intersection of the stable matching sets over all compatible
strict rankings `(Fu, Fa) ∈ compatibleFullRanks Pu Pa`. -/
theorem superStableMatchings_eq_iInter_compatibleFullRanks {Pu : U → Digraph A}
    {Pa : A → Digraph U} (hP : IsPartialRank Pu Pa) :
    superStableMatchings Pu Pa = ⋂ F ∈ compatibleFullRanks Pu Pa, stableMatchings F.1 F.2 := by
  classical
  ext M
  simp only [mem_superStableMatchings_iff, isSuperStableMatching_iff, isWeakBlockingPair_iff,
    userWeaklyPrefers_iff, armWeaklyPrefers_iff, Set.mem_iInter, mem_compatibleFullRanks_iff,
    mem_stableMatchings_iff, isStableMatching_iff]
  constructor
  · intro hss F hF i j hblk
    have hne_u : M i ≠ some j := hblk.ne_some
    have hne_a : M.symm j ≠ some i := fun hs ↦ hne_u (M.mem_iff_mem.mp hs)
    rcases isBlockingPair_iff.mp hblk with ⟨hu, ha⟩
    rw [isCompatibleFullRank_iff hP] at hF
    refine hss i j ⟨⟨hne_u, fun j₀ hj₀ hp ↦ ?_⟩, ⟨hne_a, fun i₀ hi₀ hp ↦ ?_⟩⟩
    · let l := F.1 i
      exact @lt_asymm A l.toPreorder _ _ (userStrictlyPrefers_iff.mp hu j₀ hj₀) (hF.1 i j₀ j hp)
    · let l := F.2 j
      exact @lt_asymm U l.toPreorder _ _ (armStrictlyPrefers_iff.mp ha i₀ hi₀) (hF.2 j i₀ i hp)
  · intro hall i j ⟨⟨hne_u, hu_weak⟩, ⟨hne_a, ha_weak⟩⟩
    obtain ⟨lu_base, hlu_base⟩ :
        ∃ lu_base : U → LinearOrder A,
          ∀ u x y, userStrictPref Pu u x y → @LT.lt A (lu_base u).toLT y x := by
      choose f hf using fun u ↦ exists_linearOrder_extending_acyclic (hP.1 u)
      exact ⟨f, hf⟩
    obtain ⟨la_base, hla_base⟩ :
        ∃ la_base : A → LinearOrder U,
          ∀ a x y, armStrictPref Pa a x y → @LT.lt U (la_base a).toLT y x := by
      choose f hf using fun a ↦ exists_linearOrder_extending_acyclic (hP.2 a)
      exact ⟨f, hf⟩
    have hu_sep : ∃ l_i : LinearOrder A,
        (∀ x y, userStrictPref Pu i x y → @LT.lt A l_i.toLT y x) ∧
          ∀ j₀ : A, M i = some j₀ → @LT.lt A l_i.toLT j₀ j := by
      rcases hm : M i with _ | j₀
      · exact ⟨lu_base i, hlu_base i, fun _ h ↦ by cases h⟩
      · have hj₀_ne : j₀ ≠ j := fun heq ↦ hne_u (heq ▸ hm)
        obtain ⟨l_i, hl_ext, hl_lt⟩ :=
          exists_linearOrder_separating_acyclic (hP.1 i) hj₀_ne (hu_weak j₀ hm)
        exact ⟨l_i, hl_ext, fun j₁ hj₁ ↦ Option.some.inj hj₁ ▸ hl_lt⟩
    have ha_sep : ∃ l_j : LinearOrder U,
        (∀ x y, armStrictPref Pa j x y → @LT.lt U l_j.toLT y x) ∧
          ∀ i₀ : U, M.symm j = some i₀ → @LT.lt U l_j.toLT i₀ i := by
      rcases hm : M.symm j with _ | i₀
      · exact ⟨la_base j, hla_base j, fun _ h ↦ by cases h⟩
      · have hi₀_ne : i₀ ≠ i := fun heq ↦ hne_a (heq ▸ hm)
        obtain ⟨l_j, hl_ext, hl_lt⟩ :=
          exists_linearOrder_separating_acyclic (hP.2 j) hi₀_ne (ha_weak i₀ hm)
        exact ⟨l_j, hl_ext, fun i₁ hi₁ ↦ Option.some.inj hi₁ ▸ hl_lt⟩
    obtain ⟨l_i, hl_i_ext, hl_i_lt⟩ := hu_sep
    obtain ⟨l_j, hl_j_ext, hl_j_lt⟩ := ha_sep
    let Fu : U → LinearOrder A := Function.update lu_base i l_i
    let Fa : A → LinearOrder U := Function.update la_base j l_j
    have hFu_self : Fu i = l_i := Function.update_self i l_i lu_base
    have hFa_self : Fa j = l_j := Function.update_self j l_j la_base
    have hF_compat : IsCompatibleFullRank Fu Fa Pu Pa := by
      rw [isCompatibleFullRank_iff hP]
      refine ⟨fun u x y hp ↦ ?_, fun a x y hp ↦ ?_⟩
      · by_cases hu_eq : u = i
        · subst hu_eq
          rw [hFu_self]
          exact hl_i_ext x y hp
        · have hFu : Fu u = lu_base u := Function.update_of_ne hu_eq l_i lu_base
          rw [hFu]
          exact hlu_base u x y hp
      · by_cases ha_eq : a = j
        · subst ha_eq
          rw [hFa_self]
          exact hl_j_ext x y hp
        · have hFa : Fa a = la_base a := Function.update_of_ne ha_eq l_j la_base
          rw [hFa]
          exact hla_base a x y hp
    have hblock : IsBlockingPair Fu Fa M i j := by
      rw [isBlockingPair_iff]
      refine ⟨userStrictlyPrefers_iff.mpr fun j₀ hj₀ ↦ ?_,
        armStrictlyPrefers_iff.mpr fun i₀ hi₀ ↦ ?_⟩
      · rw [hFu_self]
        exact hl_i_lt j₀ hj₀
      · rw [hFa_self]
        exact hl_j_lt i₀ hi₀
    exact hall (Fu, Fa) hF_compat i j hblock

@[simp]
theorem superStableMatchings_strictToDigraph (Fu : U → LinearOrder A) (Fa : A → LinearOrder U) :
    superStableMatchings (strictToDigraph Fu) (strictToDigraph Fa) = stableMatchings Fu Fa := by
  rw [superStableMatchings_eq_iInter_compatibleFullRanks (isPartialRank_strictToDigraph Fu Fa),
    compatibleFullRanks_strictToDigraph]
  simp

/-- Refining a partial ranking (adding arcs) enlarges its set of super-stable matchings. -/
theorem superStableMatchings_mono {Pu₁ Pu₂ : U → Digraph A} {Pa₁ Pa₂ : A → Digraph U}
    (hu : Pu₁ ≤ Pu₂) (ha : Pa₁ ≤ Pa₂) :
    superStableMatchings Pu₁ Pa₁ ⊆ superStableMatchings Pu₂ Pa₂ := by
  intro M hM
  simp only [mem_superStableMatchings_iff, isSuperStableMatching_iff, isWeakBlockingPair_iff,
    userWeaklyPrefers_iff, armWeaklyPrefers_iff, userStrictPref_def, armStrictPref_def] at hM ⊢
  intro i j ⟨⟨hne_u, hu_w⟩, ⟨hne_a, ha_w⟩⟩
  refine hM i j ⟨⟨hne_u, fun j₀ hj₀ hp ↦ hu_w j₀ hj₀ (TransGen.mono (hu i) j₀ j hp)⟩,
    ⟨hne_a, fun i₀ hi₀ hp ↦ ha_w i₀ hi₀ (TransGen.mono (ha j) i₀ i hp)⟩⟩

/-- Partial ranking `(Pu, Pa)` is admissible for strict ranking `(Fu, Fa)` if `(Pu, Pa)` is an
acyclic partial ranking compatible with `(Fu, Fa)` whose super-stable matching set is nonempty. -/
def IsAdmissiblePartialRank (Fu : U → LinearOrder A) (Fa : A → LinearOrder U)
    (Pu : U → Digraph A) (Pa : A → Digraph U) : Prop :=
  IsPartialRank Pu Pa ∧ (Fu, Fa) ∈ compatibleFullRanks Pu Pa ∧
    (superStableMatchings Pu Pa).Nonempty

theorem isAdmissiblePartialRank_def (Fu : U → LinearOrder A) (Fa : A → LinearOrder U)
    (Pu : U → Digraph A) (Pa : A → Digraph U) :
    IsAdmissiblePartialRank Fu Fa Pu Pa =
      (IsPartialRank Pu Pa ∧ (Fu, Fa) ∈ compatibleFullRanks Pu Pa ∧
        (superStableMatchings Pu Pa).Nonempty) := by rfl

@[simp, grind =]
theorem isAdmissiblePartialRank_iff {Fu : U → LinearOrder A} {Fa : A → LinearOrder U}
    {Pu : U → Digraph A} {Pa : A → Digraph U} :
    IsAdmissiblePartialRank Fu Fa Pu Pa ↔
      IsPartialRank Pu Pa ∧ (Fu, Fa) ∈ compatibleFullRanks Pu Pa ∧
        (superStableMatchings Pu Pa).Nonempty := by rfl

/-- The set of all partial rankings `(Pu, Pa)` admissible for strict ranking `(Fu, Fa)`. -/
def admissiblePartialRanks (Fu : U → LinearOrder A) (Fa : A → LinearOrder U) :
    Set ((U → Digraph A) × (A → Digraph U)) :=
  {P | IsAdmissiblePartialRank Fu Fa P.1 P.2}

theorem admissiblePartialRanks_def (Fu : U → LinearOrder A) (Fa : A → LinearOrder U) :
    admissiblePartialRanks Fu Fa = {P | IsAdmissiblePartialRank Fu Fa P.1 P.2} := by rfl

@[simp]
theorem mem_admissiblePartialRanks_iff {Fu : U → LinearOrder A} {Fa : A → LinearOrder U}
    {P : (U → Digraph A) × (A → Digraph U)} :
    P ∈ admissiblePartialRanks Fu Fa ↔ IsAdmissiblePartialRank Fu Fa P.1 P.2 := by rfl

/-- Every super-stable matching of an acyclic partial ranking `(Pu, Pa)` is a stable matching
under any compatible strict ranking `(Fu, Fa) ∈ compatibleFullRanks Pu Pa`. -/
theorem superStableMatchings_subset_stableMatchings_of_mem_compatibleFullRanks
    {Fu : U → LinearOrder A} {Fa : A → LinearOrder U}
    {Pu : U → Digraph A} {Pa : A → Digraph U}
    (hP : IsPartialRank Pu Pa) (hcompat : (Fu, Fa) ∈ compatibleFullRanks Pu Pa) :
    superStableMatchings Pu Pa ⊆ stableMatchings Fu Fa := by
  intro M hM
  rw [superStableMatchings_eq_iInter_compatibleFullRanks hP] at hM
  exact Set.mem_iInter₂.mp hM (Fu, Fa) hcompat

/-- Every super-stable matching of an admissible partial ranking `P ∈ admissiblePartialRanks Fu Fa`
is a stable matching under the true strict ranking `(Fu, Fa)`. -/
theorem superStableMatchings_subset_stableMatchings_of_mem_admissible
    {Fu : U → LinearOrder A} {Fa : A → LinearOrder U}
    {P : (U → Digraph A) × (A → Digraph U)} (hP : P ∈ admissiblePartialRanks Fu Fa) :
    superStableMatchings P.1 P.2 ⊆ stableMatchings Fu Fa := by
  rcases (isAdmissiblePartialRank_iff.mp (mem_admissiblePartialRanks_iff.mp hP)) with
    ⟨hacyc, hcompat, -⟩
  exact superStableMatchings_subset_stableMatchings_of_mem_compatibleFullRanks hacyc hcompat

/-- For finite `U` and `A`, `(strictToDigraph Fu, strictToDigraph Fa)` always belongs to
`admissiblePartialRanks Fu Fa`. -/
theorem strictToDigraph_mem_admissible [Finite U] [Finite A]
    (Fu : U → LinearOrder A) (Fa : A → LinearOrder U) :
    (strictToDigraph Fu, strictToDigraph Fa) ∈ admissiblePartialRanks Fu Fa := by
  rw [mem_admissiblePartialRanks_iff, isAdmissiblePartialRank_iff,
    compatibleFullRanks_strictToDigraph, superStableMatchings_strictToDigraph]
  exact ⟨isPartialRank_strictToDigraph Fu Fa, Set.mem_singleton _, nonempty_stableMatchings Fu Fa⟩

end SuperStability

section Benchmark

/-- On `Fin 2`, the empty partial ranking `(⊥, ⊥)` has no super-stable matchings
(`superStableMatchings ⊥ ⊥ = ∅`), whereas a nontrivial incomplete ranking (with one tied agent and
three strict agents) admits a super-stable matching. -/
theorem exists_fin_two_superStable_nonempty_and_empty :
    superStableMatchings (⊥ : Fin 2 → Digraph (Fin 2)) (⊥ : Fin 2 → Digraph (Fin 2)) = ∅ ∧
      ∃ (Pu : Fin 2 → Digraph (Fin 2)) (Pa : Fin 2 → Digraph (Fin 2)),
        IsPartialRank Pu Pa ∧ Pu 0 = ⊥ ∧ (superStableMatchings Pu Pa).Nonempty := by
  refine ⟨?_, ?_⟩
  · rw [Set.eq_empty_iff_forall_notMem]
    intro M hM
    rw [superStableMatchings_eq_iInter_compatibleFullRanks isPartialRank_bot,
      compatibleFullRanks_bot] at hM
    let stdOrder : LinearOrder (Fin 2) := inferInstance
    let revOrder : LinearOrder (Fin 2) := LinearOrder.lift' (Equiv.swap (0 : Fin 2) 1)
      (Equiv.injective _)
    have hrev_lt : ∀ a b : Fin 2, @LT.lt (Fin 2) revOrder.toLT a b ↔
        Equiv.swap (0 : Fin 2) 1 a < Equiv.swap (0 : Fin 2) 1 b := fun _ _ ↦ .rfl
    let Fu₁ : Fin 2 → LinearOrder (Fin 2) := fun _ ↦ stdOrder
    let Fu₂ : Fin 2 → LinearOrder (Fin 2) := fun _ ↦ revOrder
    let Fa : Fin 2 → LinearOrder (Fin 2) := fun _ ↦ stdOrder
    have h₁ : IsStableMatching Fu₁ Fa M :=
      mem_stableMatchings_iff.mp (Set.mem_iInter₂.mp hM (Fu₁, Fa) (Set.mem_univ _))
    have h₂ : IsStableMatching Fu₂ Fa M :=
      mem_stableMatchings_iff.mp (Set.mem_iInter₂.mp hM (Fu₂, Fa) (Set.mem_univ _))
    have hm1 : M 1 = some 1 := by
      by_contra hne
      refine isStableMatching_iff.mp h₁ 1 1 (isBlockingPair_iff.mpr
        ⟨userStrictlyPrefers_iff.mpr fun j₀ hj₀ ↦ ?_,
          armStrictlyPrefers_iff.mpr fun i₀ hi₀ ↦ ?_⟩)
      · have : j₀ ≠ 1 := fun heq ↦ hne (heq ▸ hj₀)
        fin_cases j₀
        · decide
        · contradiction
      · have : i₀ ≠ 1 := fun heq ↦ hne (M.mem_iff_mem.mp (heq ▸ hi₀))
        fin_cases i₀
        · decide
        · contradiction
    have hm2 : M 1 = some 0 := by
      by_contra hne
      refine isStableMatching_iff.mp h₂ 1 0 (isBlockingPair_iff.mpr
        ⟨userStrictlyPrefers_iff.mpr fun j₀ hj₀ ↦ ?_,
          armStrictlyPrefers_iff.mpr fun i₀ hi₀ ↦ ?_⟩)
      · have : j₀ ≠ 0 := fun heq ↦ hne (heq ▸ hj₀)
        fin_cases j₀
        · contradiction
        · change @LT.lt (Fin 2) revOrder.toLT 1 0
          rw [hrev_lt]
          decide
      · have : i₀ ≠ 1 := fun heq ↦ hne (M.mem_iff_mem.mp (heq ▸ hi₀))
        fin_cases i₀
        · decide
        · contradiction
    exact absurd (hm1.symm.trans hm2) (by decide)
  · let D₀₁ : Digraph (Fin 2) := ⟨fun x y ↦ x = 0 ∧ y = 1⟩
    let D₁₀ : Digraph (Fin 2) := ⟨fun x y ↦ x = 1 ∧ y = 0⟩
    have hacyc₀₁ : D₀₁.IsAcyclic := by
      intro v hv
      have himp : ∀ {a b : Fin 2}, TransGen D₀₁.Adj a b → a = 0 ∧ b = 1 := by
        intro a b h
        induction h with
        | single h => exact h
        | tail _ h ih => exact absurd (ih.2.symm.trans h.1) (by decide)
      exact absurd ((himp hv).1.symm.trans (himp hv).2) (by decide)
    have hacyc₁₀ : D₁₀.IsAcyclic := by
      intro v hv
      have himp : ∀ {a b : Fin 2}, TransGen D₁₀.Adj a b → a = 1 ∧ b = 0 := by
        intro a b h
        induction h with
        | single h => exact h
        | tail _ h ih => exact absurd (ih.2.symm.trans h.1) (by decide)
      exact absurd ((himp hv).1.symm.trans (himp hv).2) (by decide)
    let Pu : Fin 2 → Digraph (Fin 2) := fun i ↦ if i = 0 then ⊥ else D₀₁
    let Pa : Fin 2 → Digraph (Fin 2) := fun j ↦ if j = 0 then D₁₀ else D₀₁
    have hP : IsPartialRank Pu Pa :=
      ⟨fun i ↦ by fin_cases i <;> simp [Pu, hacyc₀₁],
        fun j ↦ by fin_cases j <;> simp [Pa, hacyc₁₀, hacyc₀₁]⟩
    refine ⟨Pu, Pa, hP, rfl, ⟨(Equiv.swap (0 : Fin 2) 1).toPEquiv, ?_⟩⟩
    rw [mem_superStableMatchings_iff, isSuperStableMatching_iff]
    intro i j hwk
    rcases isWeakBlockingPair_iff.mp hwk with ⟨hu_w', ha_w'⟩
    rcases userWeaklyPrefers_iff.mp hu_w' with ⟨hne_u, hu_w⟩
    rcases armWeaklyPrefers_iff.mp ha_w' with ⟨_, ha_w⟩
    fin_cases i <;> fin_cases j
    · exact ha_w 1 (by decide) (TransGen.single ⟨rfl, rfl⟩)
    · exact hne_u (by decide)
    · exact hne_u (by decide)
    · exact hu_w 0 (by decide) (TransGen.single ⟨rfl, rfl⟩)

end Benchmark

end GameTheory
