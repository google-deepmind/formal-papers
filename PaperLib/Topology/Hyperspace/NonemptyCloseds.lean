module

public import PaperLib.Topology.Hyperspace.Chabauty
public import PaperLib.Topology.Hyperspace.Vietoris
public import Mathlib.Topology.Instances.Rat

import Mathlib.Topology.Algebra.Order.Archimedean

/-!
# Nonempty Closed Hyperspaces in the Vietoris and Fell Topologies

This module develops the hyperspace `TopologicalSpace.NonemptyCloseds X` ($\mathrm{CL}(X)$) of
nonempty closed subsets of a topological space $X$ together with its canonical Vietoris and Fell
subspace types `TopologicalSpace.NonemptyCloseds.VietorisSubspace Δ` and
`TopologicalSpace.NonemptyCloseds.FellSubspace Δ` for any subfamily $\Delta \subseteq
\mathrm{CL}(X)$.

## Main declarations

- `TopologicalSpace.NonemptyCloseds`: nonempty closed subsets of $X$, with `SetLike`,
  `PartialOrder`, `SemilatticeSup`, `CanLift`, `toCloseds`, `toChabautyCloseds`, `singleton`
  (over `T1Space`), `nonempty`, `isClosed`, and `isOpen_compl`.
- `TopologicalSpace.NonemptyCloseds.upper`, `TopologicalSpace.NonemptyCloseds.lower`,
  `TopologicalSpace.NonemptyCloseds.vietorisBasic`, `TopologicalSpace.NonemptyCloseds.fellBasic`:
  hit, miss, basic Vietoris, and basic Fell families on `NonemptyCloseds X`.
- `TopologicalSpace.NonemptyCloseds.compacts`, `TopologicalSpace.NonemptyCloseds.finites`,
  `TopologicalSpace.NonemptyCloseds.convSeqs`: the standard subfamilies $\mathbb{K}(X)$,
  $\mathbb{F}(X)$, and $\mathbb{CS}(X)$ of $\mathrm{CL}(X)$, with inclusions
  $\mathbb{F}(X) \subseteq \mathbb{CS}(X) \subseteq \mathbb{K}(X) \subseteq \mathrm{CL}(X)$ and
  closure under singletons and finite unions.
- `TopologicalSpace.NonemptyCloseds.VietorisSubspace`,
  `TopologicalSpace.NonemptyCloseds.FellSubspace`: genuine subspace types carrying the induced
  Vietoris and Chabauty--Fell topologies, with `basicOpen` families, topological basis theorems
  `VietorisSubspace.isTopologicalBasis_basicOpen` and `FellSubspace.isTopologicalBasis_basicOpen`,
  and the Hausdorff homeomorphism `VietorisSubspace.compactsHomeomorphNonemptyCompacts`.

## References

* Javier Casas-de la Rosa, *Variations of star selection principles on Hyperspaces*,
  arXiv:2301.11534 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter Function Set Topology

namespace TopologicalSpace

/-! ### Nonempty closed subsets `CL(X)` -/

/-- The hyperspace $\mathrm{CL}(X)$ of all nonempty closed subsets of a topological space $X$. -/
structure NonemptyCloseds (X : Type*) [TopologicalSpace X] extends Closeds X where
  /-- The underlying closed subset is nonempty. -/
  nonempty' : carrier.Nonempty

namespace NonemptyCloseds

section CarrierOrder

variable {X : Type*} [TopologicalSpace X]

/-- `SetLike` instance identifying each element of `NonemptyCloseds X` with its closed carrier. -/
instance instSetLike : SetLike (NonemptyCloseds X) X where
  coe A := A.carrier
  coe_injective A B h := by
    cases A with | mk A' _ =>
    cases B with | mk B' _ =>
    congr
    exact SetLike.coe_injective h

/-- Partial order on `NonemptyCloseds X` by subset inclusion. -/
instance instPartialOrder : PartialOrder (NonemptyCloseds X) :=
  PartialOrder.ofSetLike (NonemptyCloseds X)

/-- `CanLift` instance lifting nonempty closed subsets of $X$ into `NonemptyCloseds X`. -/
instance instCanLift : CanLift (Set X) (NonemptyCloseds X) (↑) (fun s ↦ IsClosed s ∧ s.Nonempty)
    where
  prf s hs := ⟨⟨⟨s, hs.1⟩, hs.2⟩, rfl⟩

@[ext]
protected theorem ext {A B : NonemptyCloseds X} (h : (A : Set X) = B) : A = B :=
  SetLike.ext' h

@[simp, grind =]
theorem coe_toCloseds (A : NonemptyCloseds X) : (A.toCloseds : Set X) = A := rfl

@[simp, grind =]
theorem coe_mk (C : Closeds X) (hC : (C : Set X).Nonempty) :
    ((⟨C, hC⟩ : NonemptyCloseds X) : Set X) = C := rfl

@[simp, grind =]
theorem mem_mk {C : Closeds X} {hC : (C : Set X).Nonempty} {x : X} :
    x ∈ (⟨C, hC⟩ : NonemptyCloseds X) ↔ x ∈ C := Iff.rfl

/-- Every element of `NonemptyCloseds X` is a closed subset of $X$. -/
theorem isClosed (A : NonemptyCloseds X) : IsClosed (A : Set X) := A.isClosed'

/-- Every element of `NonemptyCloseds X` is nonempty. -/
theorem nonempty (A : NonemptyCloseds X) : (A : Set X).Nonempty := A.nonempty'

/-- Every element of `NonemptyCloseds X` has open complement. -/
theorem isOpen_compl (A : NonemptyCloseds X) : IsOpen (A : Set X)ᶜ := A.isClosed.isOpen_compl

/-- Every element of `NonemptyCloseds X` is unequal to `∅`. -/
theorem coe_ne_empty (A : NonemptyCloseds X) : (A : Set X) ≠ ∅ := A.nonempty.ne_empty

/-- Every element of `NonemptyCloseds X` has proper complement (`≠ Set.univ`). -/
theorem compl_coe_ne_univ (A : NonemptyCloseds X) : (A : Set X)ᶜ ≠ Set.univ := fun h ↦ by
  have hempty : (A : Set X) = ∅ := by
    rw [← compl_compl (A : Set X), h, compl_univ]
  exact A.coe_ne_empty hempty

/-- `NonemptyCloseds.toCloseds` is injective. -/
theorem toCloseds_injective : Injective (toCloseds : NonemptyCloseds X → Closeds X) :=
  fun _ _ h ↦ NonemptyCloseds.ext (congr_arg (SetLike.coe : Closeds X → Set X) h)

/-- Canonical inclusion `NonemptyCloseds X → ChabautyCloseds X`. -/
@[expose]
def toChabautyCloseds (A : NonemptyCloseds X) : ChabautyCloseds X := ⟨A.toCloseds⟩

/-- Definitional unfolding of `NonemptyCloseds.toChabautyCloseds`. -/
theorem toChabautyCloseds_def (A : NonemptyCloseds X) :
    A.toChabautyCloseds = ⟨A.toCloseds⟩ := rfl

@[simp, grind =]
theorem coe_toChabautyCloseds (A : NonemptyCloseds X) :
    (A.toChabautyCloseds : Set X) = A := rfl

/-- `NonemptyCloseds.toChabautyCloseds` is injective. -/
theorem toChabautyCloseds_injective :
    Injective (toChabautyCloseds : NonemptyCloseds X → ChabautyCloseds X) :=
  fun _ _ h ↦ NonemptyCloseds.ext (congr_arg (SetLike.coe : ChabautyCloseds X → Set X) h)

/-- Join-semilattice structure on `NonemptyCloseds X` given by binary union. -/
instance instSemilatticeSup : SemilatticeSup (NonemptyCloseds X) where
  sup A B := ⟨A.toCloseds ⊔ B.toCloseds, A.nonempty.mono subset_union_left⟩
  le_sup_left A B := subset_union_left (s := (A : Set X)) (t := (B : Set X))
  le_sup_right A B := subset_union_right (s := (A : Set X)) (t := (B : Set X))
  sup_le _ _ _ hA hB := union_subset hA hB

@[simp, grind =]
theorem coe_sup (A B : NonemptyCloseds X) :
    ((A ⊔ B : NonemptyCloseds X) : Set X) = (A : Set X) ∪ B := rfl

/-- Top element `Set.univ` of `NonemptyCloseds X` when $X$ is nonempty. -/
instance instOrderTop [Nonempty X] : OrderTop (NonemptyCloseds X) where
  top := ⟨⊤, univ_nonempty⟩
  le_top _ := subset_univ _

@[simp, grind =]
theorem coe_top [Nonempty X] : ((⊤ : NonemptyCloseds X) : Set X) = Set.univ := rfl

/-- Default element `⊤` of `NonemptyCloseds X` when $X$ is nonempty. -/
instance instInhabited [Nonempty X] : Inhabited (NonemptyCloseds X) := ⟨⊤⟩

/-- Closed singleton `{x}` in `NonemptyCloseds X` over a $T_1$ space. -/
@[expose]
def singleton [T1Space X] (x : X) : NonemptyCloseds X :=
  ⟨{x}, singleton_nonempty x⟩

/-- Definitional unfolding of `NonemptyCloseds.singleton`. -/
theorem singleton_def [T1Space X] (x : X) :
    singleton x = ⟨({x} : Closeds X), singleton_nonempty x⟩ := rfl

@[simp, grind =]
theorem coe_singleton [T1Space X] (x : X) : ((singleton x : NonemptyCloseds X) : Set X) = {x} :=
  rfl

@[simp, grind =]
theorem mem_singleton [T1Space X] {x y : X} : y ∈ singleton x ↔ y = x := Iff.rfl

/-- `NonemptyCloseds.singleton` is injective on every $T_1$ space. -/
theorem singleton_injective [T1Space X] : Injective (singleton : X → NonemptyCloseds X) :=
  fun _ _ h ↦ Set.singleton_injective (congr_arg SetLike.coe h)

/-- Lift a nonempty finite subset `F ⊆ X` to `NonemptyCloseds X` over a $T_1$ space. -/
@[expose]
def ofFinite [T1Space X] {F : Set X} (hF : F.Finite) (hne : F.Nonempty) : NonemptyCloseds X :=
  ⟨⟨F, hF.isClosed⟩, hne⟩

/-- Definitional unfolding of `NonemptyCloseds.ofFinite`. -/
theorem ofFinite_def [T1Space X] {F : Set X} (hF : F.Finite) (hne : F.Nonempty) :
    ofFinite hF hne = ⟨⟨F, hF.isClosed⟩, hne⟩ := rfl

@[simp, grind =]
theorem coe_ofFinite [T1Space X] {F : Set X} (hF : F.Finite) (hne : F.Nonempty) :
    (ofFinite hF hne : Set X) = F := rfl

/-- Lift a nonempty compact subset `K : NonemptyCompacts X` to `NonemptyCloseds X` over a
Hausdorff space. -/
@[expose]
def ofNonemptyCompacts [T2Space X] (K : NonemptyCompacts X) : NonemptyCloseds X :=
  ⟨⟨(K : Set X), K.isCompact.isClosed⟩, K.nonempty⟩

/-- Definitional unfolding of `NonemptyCloseds.ofNonemptyCompacts`. -/
theorem ofNonemptyCompacts_def [T2Space X] (K : NonemptyCompacts X) :
    ofNonemptyCompacts K = ⟨⟨(K : Set X), K.isCompact.isClosed⟩, K.nonempty⟩ := rfl

@[simp, grind =]
theorem coe_ofNonemptyCompacts [T2Space X] (K : NonemptyCompacts X) :
    (ofNonemptyCompacts K : Set X) = K := rfl

/-- `NonemptyCloseds.ofNonemptyCompacts` is injective over every Hausdorff space. -/
theorem ofNonemptyCompacts_injective [T2Space X] :
    Injective (ofNonemptyCompacts : NonemptyCompacts X → NonemptyCloseds X) :=
  fun _ _ h ↦ SetLike.coe_injective (congr_arg (SetLike.coe : NonemptyCloseds X → Set X) h)

end CarrierOrder

/-! ### Hit, miss, basic Vietoris, and basic Fell families on `CL(X)` -/

section BasicFamilies

variable {X : Type*} [TopologicalSpace X] {n : ℕ}

/-- Upper Vietoris family $U^+ = \{A \in \mathrm{CL}(X) \mid A \subseteq U\}$. -/
@[expose]
def upper (U : Set X) : Set (NonemptyCloseds X) :=
  SetLike.coe ⁻¹' Set.vietorisUpper U

/-- Definitional unfolding of `NonemptyCloseds.upper`. -/
theorem upper_def (U : Set X) :
    upper U = (SetLike.coe : NonemptyCloseds X → Set X) ⁻¹' Set.vietorisUpper U := rfl

@[simp, grind =]
theorem mem_upper_iff {U : Set X} {A : NonemptyCloseds X} :
    A ∈ upper U ↔ (A : Set X) ⊆ U := Iff.rfl

/-- Lower (hit) Vietoris family $U^- = \{A \in \mathrm{CL}(X) \mid (A \cap U).\mathrm{Nonempty}\}$.
-/
@[expose]
def lower (U : Set X) : Set (NonemptyCloseds X) :=
  SetLike.coe ⁻¹' Set.vietorisLower U

/-- Definitional unfolding of `NonemptyCloseds.lower`. -/
theorem lower_def (U : Set X) :
    lower U = (SetLike.coe : NonemptyCloseds X → Set X) ⁻¹' Set.vietorisLower U := rfl

@[simp, grind =]
theorem mem_lower_iff {U : Set X} {A : NonemptyCloseds X} :
    A ∈ lower U ↔ ((A : Set X) ∩ U).Nonempty := Iff.rfl

/-- Basic Vietoris family $\langle V_1, \dots, V_n \rangle = (\bigcup_i V_i)^+ \cap \bigcap_i V_i^-$
on `NonemptyCloseds X`. -/
@[expose]
def vietorisBasic (V : Fin n → Set X) : Set (NonemptyCloseds X) :=
  upper (⋃ i, V i) ∩ ⋂ i, lower (V i)

/-- Definitional unfolding of `NonemptyCloseds.vietorisBasic`. -/
theorem vietorisBasic_def (V : Fin n → Set X) :
    vietorisBasic V = upper (⋃ i, V i) ∩ ⋂ i, lower (V i) := rfl

@[simp, grind =]
theorem mem_vietorisBasic_iff {V : Fin n → Set X} {A : NonemptyCloseds X} :
    A ∈ vietorisBasic V ↔ (A : Set X) ⊆ (⋃ i, V i) ∧ ∀ i, ((A : Set X) ∩ V i).Nonempty := by
  simp only [vietorisBasic_def, mem_inter_iff, mem_upper_iff, mem_iInter, mem_lower_iff]

/-- Preimage identity relating `NonemptyCloseds.vietorisBasic` to `Set.vietorisBasic`. -/
@[simp, grind =]
theorem preimage_coe_vietorisBasic (V : Fin n → Set X) :
    (SetLike.coe : NonemptyCloseds X → Set X) ⁻¹' Set.vietorisBasic V = vietorisBasic V := by
  ext A
  simp

/-- Complement-side characterization of membership in `vietorisBasic V`:
$A \in \langle V_1, \dots, V_n \rangle \iff \bigcap_i V_i^c \subseteq A^c \land
\forall i,\, V_i \not\subseteq A^c$. -/
theorem mem_vietorisBasic_iff_compl {V : Fin n → Set X} {A : NonemptyCloseds X} :
    A ∈ vietorisBasic V ↔
      (⋂ i, (V i)ᶜ) ⊆ (A : Set X)ᶜ ∧ ∀ i, ¬ V i ⊆ (A : Set X)ᶜ := by
  rw [mem_vietorisBasic_iff, ← compl_iUnion, compl_subset_compl]
  refine and_congr_right fun _ ↦ forall_congr' fun i ↦ ?_
  rw [Set.not_subset]
  constructor
  · rintro ⟨x, hxA, hxV⟩
    exact ⟨x, hxV, fun hx ↦ hx hxA⟩
  · rintro ⟨x, hxV, hxA⟩
    exact ⟨x, not_not.mp hxA, hxV⟩

/-- Basic Fell family $\mathcal{F}(K; V_1, \dots, V_n) = (\bigcap_i V_i^-) \cap (K^c)^+$ on
`NonemptyCloseds X`. -/
@[expose]
def fellBasic (K : Set X) (V : Fin n → Set X) : Set (NonemptyCloseds X) :=
  (⋂ i, lower (V i)) ∩ upper Kᶜ

/-- Definitional unfolding of `NonemptyCloseds.fellBasic`. -/
theorem fellBasic_def (K : Set X) (V : Fin n → Set X) :
    fellBasic K V = (⋂ i, lower (V i)) ∩ upper Kᶜ := rfl

@[simp, grind =]
theorem mem_fellBasic_iff {K : Set X} {V : Fin n → Set X} {A : NonemptyCloseds X} :
    A ∈ fellBasic K V ↔ (∀ i, ((A : Set X) ∩ V i).Nonempty) ∧ (A : Set X) ⊆ Kᶜ := by
  simp only [fellBasic_def, mem_inter_iff, mem_iInter, mem_lower_iff, mem_upper_iff]

/-- Preimage identity relating `NonemptyCloseds.fellBasic` to `ChabautyCloseds.chabautyBasic`. -/
@[simp, grind =]
theorem preimage_toChabautyCloseds_chabautyBasic (K : Set X) (V : Fin n → Set X) :
    toChabautyCloseds ⁻¹' ChabautyCloseds.chabautyBasic K V = fellBasic K V := by
  ext A
  simp only [mem_preimage, ChabautyCloseds.mem_chabautyBasic, coe_toChabautyCloseds,
    mem_fellBasic_iff, subset_compl_iff_disjoint_right, and_comm]

/-- Complement-side characterization of membership in `fellBasic K V`:
$A \in \mathcal{F}(K; V_1, \dots, V_n) \iff K \subseteq A^c \land \forall i,\, V_i \not\subseteq
A^c$. -/
theorem mem_fellBasic_iff_compl {K : Set X} {V : Fin n → Set X} {A : NonemptyCloseds X} :
    A ∈ fellBasic K V ↔ K ⊆ (A : Set X)ᶜ ∧ ∀ i, ¬ V i ⊆ (A : Set X)ᶜ := by
  rw [mem_fellBasic_iff, subset_compl_comm, and_comm]
  refine and_congr_right fun _ ↦ forall_congr' fun i ↦ ?_
  rw [Set.not_subset]
  constructor
  · rintro ⟨x, hxA, hxV⟩
    exact ⟨x, hxV, fun hx ↦ hx hxA⟩
  · rintro ⟨x, hxV, hxA⟩
    exact ⟨x, not_not.mp hxA, hxV⟩

end BasicFamilies

/-! ### Standard hyperspace subfamilies `CL(X)`, `𝕂(X)`, `𝔽(X)`, `ℂ𝕊(X)` -/

section StandardSubfamilies

section Defs

variable (X : Type*) [TopologicalSpace X]

/-- The compact subfamily $\mathbb{K}(X) = \{A \in \mathrm{CL}(X) \mid A \text{ is compact}\}$. -/
@[expose]
def compacts : Set (NonemptyCloseds X) := {A | IsCompact (A : Set X)}

/-- Definitional unfolding of `NonemptyCloseds.compacts`. -/
theorem compacts_def : compacts X = {A : NonemptyCloseds X | IsCompact (A : Set X)} := rfl

/-- The finite subfamily $\mathbb{F}(X) = \{A \in \mathrm{CL}(X) \mid A \text{ is finite}\}$. -/
@[expose]
def finites : Set (NonemptyCloseds X) := {A | (A : Set X).Finite}

/-- Definitional unfolding of `NonemptyCloseds.finites`. -/
theorem finites_def : finites X = {A : NonemptyCloseds X | (A : Set X).Finite} := rfl

/-- The convergent-sequence subfamily $\mathbb{CS}(X)$ of nonempty closed subsets of the form
$\{a\} \cup \{x_n : n \in \mathbb{N}\}$ for a sequence $x_n \to a$ in $X$. -/
@[expose]
def convSeqs : Set (NonemptyCloseds X) :=
  {A | ∃ (x : ℕ → X) (a : X), Tendsto x atTop (𝓝 a) ∧ (A : Set X) = insert a (Set.range x)}

/-- Definitional unfolding of `NonemptyCloseds.convSeqs`. -/
theorem convSeqs_def :
    convSeqs X =
      {A : NonemptyCloseds X |
        ∃ (x : ℕ → X) (a : X), Tendsto x atTop (𝓝 a) ∧ (A : Set X) = insert a (Set.range x)} :=
  rfl

/-- Every nonempty finite closed subset is realized by an eventually constant convergent sequence:
$\mathbb{F}(X) \subseteq \mathbb{CS}(X)$. -/
theorem finites_subset_convSeqs : finites X ⊆ convSeqs X := by
  classical
  intro A hAfin
  have hAne := A.nonempty
  obtain ⟨s, hs⟩ := hAfin.exists_finset_coe
  have hsne : s.Nonempty := by
    rw [← Finset.coe_nonempty, hs]
    exact hAne
  let l := s.toList
  have hlne : l ≠ [] := by
    intro hnil
    obtain ⟨a, ha⟩ := hsne
    have : a ∈ l := Finset.mem_toList.mpr ha
    rw [hnil] at this
    exact List.not_mem_nil this
  let a : X := l.getLast hlne
  let x : ℕ → X := fun n ↦ if h : n < l.length then l[n] else a
  refine ⟨x, a, ?_, ?_⟩
  · refine tendsto_atTop_of_eventually_const (i₀ := l.length) fun n hn ↦ ?_
    simp [x, Nat.not_lt.mpr hn]
  · ext y
    rw [← hs, Finset.mem_coe, ← Finset.mem_toList, mem_insert_iff, mem_range]
    constructor
    · intro hy
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hy
      exact Or.inr ⟨i, dite_eq_left_of_eq_true (eq_true hi)⟩
    · rintro (rfl | ⟨n, rfl⟩)
      · exact List.getLast_mem hlne
      · by_cases hn : n < l.length
        · have hxEq : x n = l[n] := by simp [x, hn]
          rw [hxEq]
          exact List.getElem_mem hn
        · have hxEq : x n = a := by simp [x, hn]
          rw [hxEq]
          exact List.getLast_mem hlne

/-- Every convergent-sequence closed subset is compact:
$\mathbb{CS}(X) \subseteq \mathbb{K}(X)$. -/
theorem convSeqs_subset_compacts : convSeqs X ⊆ compacts X := by
  rintro A ⟨x, a, hx, hA⟩
  change IsCompact (A : Set X)
  rw [hA]
  exact hx.isCompact_insert_range

/-- Every finite closed subset is compact: $\mathbb{F}(X) \subseteq \mathbb{K}(X)$. -/
theorem finites_subset_compacts : finites X ⊆ compacts X :=
  (finites_subset_convSeqs X).trans (convSeqs_subset_compacts X)

end Defs

section Lemmas

variable {X : Type*} [TopologicalSpace X]

@[simp, grind =]
theorem mem_compacts_iff {A : NonemptyCloseds X} :
    A ∈ compacts X ↔ IsCompact (A : Set X) := Iff.rfl

@[simp, grind =]
theorem mem_finites_iff {A : NonemptyCloseds X} :
    A ∈ finites X ↔ (A : Set X).Finite := Iff.rfl

@[simp, grind =]
theorem mem_convSeqs_iff {A : NonemptyCloseds X} :
    A ∈ convSeqs X ↔
      ∃ (x : ℕ → X) (a : X), Tendsto x atTop (𝓝 a) ∧ (A : Set X) = insert a (Set.range x) :=
  Iff.rfl

/-- Every subfamily $\Delta \subseteq \mathrm{CL}(X)$ over a $T_1$ space containing all singletons
and closed under binary unions contains all nonempty finite closed subsets $\mathbb{F}(X)$. -/
theorem finites_subset_of_singleton_sup [T1Space X] {Δ : Set (NonemptyCloseds X)}
    (hsing : ∀ x : X, singleton x ∈ Δ) (hsup : ∀ A ∈ Δ, ∀ B ∈ Δ, A ⊔ B ∈ Δ) :
    finites X ⊆ Δ := by
  classical
  intro A hAfin
  obtain ⟨s, hs⟩ := hAfin.exists_finset_coe
  have hsne : s.Nonempty := by
    rw [← Finset.coe_nonempty, hs]
    exact A.nonempty
  suffices h : ∀ (t : Finset X) (ht : t.Nonempty),
      ofFinite t.finite_toSet (Finset.coe_nonempty.mpr ht) ∈ Δ by
    have hEq : A = ofFinite s.finite_toSet (Finset.coe_nonempty.mpr hsne) := by
      ext x
      simp [hs]
    rw [hEq]
    exact h s hsne
  intro t ht
  induction ht using Finset.Nonempty.cons_induction with
  | singleton x =>
    have hEq : ofFinite ({x} : Finset X).finite_toSet
        (Finset.coe_nonempty.mpr (Finset.singleton_nonempty x)) = singleton x := by
      ext y
      simp
    rw [hEq]
    exact hsing x
  | cons x t hx ht ih =>
    have hEq : ofFinite (Finset.cons x t hx).finite_toSet
        (Finset.coe_nonempty.mpr (Finset.cons_nonempty hx)) =
        singleton x ⊔ ofFinite t.finite_toSet (Finset.coe_nonempty.mpr ht) := by
      ext y
      simp
    rw [hEq]
    exact hsup _ (hsing x) _ ih

/-- Singletons belong to `finites X` (and hence to `convSeqs X`, `compacts X`, and `Set.univ`). -/
theorem singleton_mem_finites [T1Space X] (x : X) : singleton x ∈ finites X :=
  finite_singleton x

/-- `finites X` is closed under binary unions. -/
theorem sup_mem_finites {A B : NonemptyCloseds X}
    (hA : A ∈ finites X) (hB : B ∈ finites X) : A ⊔ B ∈ finites X :=
  hA.union hB

/-- `compacts X` is closed under binary unions. -/
theorem sup_mem_compacts {A B : NonemptyCloseds X}
    (hA : A ∈ compacts X) (hB : B ∈ compacts X) : A ⊔ B ∈ compacts X :=
  hA.union hB

/-- Over a $T_1$ space, every singleton belongs to `convSeqs X`. -/
theorem singleton_mem_convSeqs [T1Space X] (x : X) : singleton x ∈ convSeqs X :=
  finites_subset_convSeqs X (singleton_mem_finites x)

/-- Over a $T_1$ space, every singleton belongs to `compacts X`. -/
theorem singleton_mem_compacts [T1Space X] (x : X) : singleton x ∈ compacts X :=
  finites_subset_compacts X (singleton_mem_finites x)

end Lemmas

end StandardSubfamilies

/-! ### Vietoris subspace `(Δ, V)` -/

/-- The Vietoris subspace $(\Delta, \mathbf{V})$ of a subfamily $\Delta \subseteq \mathrm{CL}(X)$,
carrying the subspace topology induced from `TopologicalSpace.vietoris X` on `Set X`. -/
@[ext]
structure VietorisSubspace {X : Type*} [TopologicalSpace X] (Δ : Set (NonemptyCloseds X)) where
  /-- The underlying nonempty closed subset of $X$. -/
  val : NonemptyCloseds X
  /-- Membership of `val` in $\Delta$. -/
  property : val ∈ Δ

namespace VietorisSubspace

section TopologyAndBasis

variable {X : Type*} [TopologicalSpace X] {Δ : Set (NonemptyCloseds X)}

/-- `SetLike` instance identifying each point of `VietorisSubspace Δ` with its closed carrier in
$X$. -/
instance instSetLike : SetLike (VietorisSubspace Δ) X where
  coe A := (A.val : Set X)
  coe_injective _ _ h := VietorisSubspace.ext (SetLike.coe_injective h)

@[simp, grind =]
theorem coe_val (A : VietorisSubspace Δ) : (A.val : Set X) = A := rfl

@[simp, grind =]
theorem coe_mk (A : NonemptyCloseds X) (hA : A ∈ Δ) :
    ((⟨A, hA⟩ : VietorisSubspace Δ) : Set X) = A := rfl

/-- The Vietoris topology on `VietorisSubspace Δ`, induced from `TopologicalSpace.vietoris X` via
the carrier inclusion `A ↦ (A : Set X)`. -/
instance instTopologicalSpace : TopologicalSpace (VietorisSubspace Δ) :=
  TopologicalSpace.induced (fun A : VietorisSubspace Δ ↦ (A : Set X))
    (TopologicalSpace.vietoris X)

/-- Basic Vietoris open set $\langle V_1, \dots, V_n \rangle \cap \Delta$ in `VietorisSubspace Δ`.
-/
@[expose]
def basicOpen {n : ℕ} (V : Fin n → Set X) : Set (VietorisSubspace Δ) :=
  {A | A.val ∈ vietorisBasic V}

/-- Definitional unfolding of `VietorisSubspace.basicOpen`. -/
theorem basicOpen_def {n : ℕ} (V : Fin n → Set X) :
    basicOpen (Δ := Δ) V = {A : VietorisSubspace Δ | A.val ∈ vietorisBasic V} := rfl

@[simp, grind =]
theorem mem_basicOpen_iff {n : ℕ} {V : Fin n → Set X} {A : VietorisSubspace Δ} :
    A ∈ basicOpen V ↔ (A : Set X) ⊆ (⋃ i, V i) ∧ ∀ i, ((A : Set X) ∩ V i).Nonempty := by
  simp only [basicOpen_def, mem_ofPred_eq, mem_vietorisBasic_iff, coe_val]

/-- Complement-side characterization of membership in `VietorisSubspace.basicOpen V`. -/
theorem mem_basicOpen_iff_compl {n : ℕ} {V : Fin n → Set X} {A : VietorisSubspace Δ} :
    A ∈ basicOpen V ↔
      (⋂ i, (V i)ᶜ) ⊆ (A : Set X)ᶜ ∧ ∀ i, ¬ V i ⊆ (A : Set X)ᶜ :=
  mem_vietorisBasic_iff_compl

/-- Every `basicOpen V` with each `V i` open in $X$ is open in `VietorisSubspace Δ`. -/
theorem isOpen_basicOpen {n : ℕ} {V : Fin n → Set X} (hV : ∀ i, IsOpen (V i)) :
    IsOpen (basicOpen (Δ := Δ) V) := by
  let _ : TopologicalSpace (Set X) := TopologicalSpace.vietoris X
  have hopen : IsOpen (Set.vietorisBasic V) := by
    rw [Set.vietorisBasic_def]
    refine IsOpen.inter ?_ ?_
    · exact (isOpen_iUnion hV).powerset_vietoris
    · exact isOpen_iInter_of_finite fun i ↦ vietoris.isOpen_inter_nonempty_of_isOpen (hV i)
  rw [isOpen_induced_iff]
  exact ⟨Set.vietorisBasic V, hopen, by ext A; simp⟩

variable (Δ) in
/-- The `Fin`-indexed nonempty-tuple (`1 ≤ n`) Vietoris basis on `VietorisSubspace Δ`. -/
@[expose]
def basicOpenBasis : Set (Set (VietorisSubspace Δ)) :=
  {B | ∃ (n : ℕ) (V : Fin (n + 1) → Set X), (∀ i, IsOpen (V i)) ∧ B = basicOpen V}

variable (Δ) in
/-- Definitional unfolding of `VietorisSubspace.basicOpenBasis`. -/
theorem basicOpenBasis_def :
    basicOpenBasis Δ =
      {B | ∃ (n : ℕ) (V : Fin (n + 1) → Set X), (∀ i, IsOpen (V i)) ∧ B = basicOpen V} := rfl

/-- Membership characterization for `VietorisSubspace.basicOpenBasis`. -/
@[grind =]
theorem mem_basicOpenBasis_iff {B : Set (VietorisSubspace Δ)} :
    B ∈ basicOpenBasis Δ ↔
      ∃ (n : ℕ) (V : Fin (n + 1) → Set X), (∀ i, IsOpen (V i)) ∧ B = basicOpen V := Iff.rfl

/-- The sets `basicOpen V` with `V : Fin (n + 1) → Set X` open form a topological basis for
`VietorisSubspace Δ`. -/
theorem isTopologicalBasis_basicOpen : IsTopologicalBasis (basicOpenBasis Δ) := by
  let _ : TopologicalSpace (Set X) := TopologicalSpace.vietoris X
  have hind := vietoris.isTopologicalBasis (α := X).induced
    (fun A : VietorisSubspace Δ ↦ (A : Set X))
  refine isTopologicalBasis_of_isOpen_of_nhds
    (fun _ ⟨_, _, hV, hB⟩ ↦ hB ▸ isOpen_basicOpen hV) fun A W hAW hW ↦ ?_
  obtain ⟨_, ⟨_, ⟨u, ⟨hu_fin, hu_open⟩, rfl⟩, rfl⟩, hAu, huW⟩ :=
    hind.exists_subset_of_mem_open hAW hW
  obtain ⟨k, f, -, rfl⟩ := hu_fin.fin_param
  rcases k with _ | n
  · exfalso
    have hsub : (A : Set X) ⊆ ∅ := by simpa [sUnion_range] using hAu.1
    exact A.val.coe_ne_empty (subset_empty_iff.mp hsub)
  · refine ⟨basicOpen f,
      ⟨n, f, fun i ↦ hu_open (f i) (mem_range_self i), rfl⟩, ?_, fun B hB ↦ ?_⟩
    · exact mem_basicOpen_iff.mpr
        ⟨by simpa [sUnion_range] using hAu.1, fun i ↦ hAu.2 (f i) (mem_range_self i)⟩
    · rw [mem_basicOpen_iff] at hB
      exact huW ⟨by simpa [sUnion_range] using hB.1, fun _ ⟨i, hfi⟩ ↦ hfi ▸ hB.2 i⟩

/-- Canonical homeomorphism between $(\mathbb{K}(X), \mathbf{V})$ and Mathlib's
`NonemptyCompacts X` over any Hausdorff space $X$. -/
@[expose]
def compactsHomeomorphNonemptyCompacts [T2Space X] :
    VietorisSubspace (compacts X) ≃ₜ NonemptyCompacts X where
  toFun A := ⟨⟨(A : Set X), A.property⟩, A.val.nonempty⟩
  invFun K := ⟨ofNonemptyCompacts K, K.isCompact⟩
  left_inv _ := VietorisSubspace.ext rfl
  right_inv _ := by
    ext x
    rfl
  continuous_toFun := by
    let _ : TopologicalSpace (Set X) := TopologicalSpace.vietoris X
    have h1 : IsInducing (SetLike.coe : NonemptyCompacts X → Set X) :=
      Compacts.isEmbedding_coe.isInducing.comp NonemptyCompacts.isEmbedding_toCompacts.isInducing
    rw [h1.continuous_iff]
    exact continuous_induced_dom
  continuous_invFun := by
    let _ : TopologicalSpace (Set X) := TopologicalSpace.vietoris X
    rw [continuous_induced_rng]
    exact Compacts.isEmbedding_coe.continuous.comp
      NonemptyCompacts.isEmbedding_toCompacts.continuous

@[simp, grind =]
theorem coe_compactsHomeomorphNonemptyCompacts [T2Space X]
    (A : VietorisSubspace (compacts X)) :
    ((compactsHomeomorphNonemptyCompacts A : NonemptyCompacts X) : Set X) = A := rfl

@[simp, grind =]
theorem coe_compactsHomeomorphNonemptyCompacts_symm [T2Space X] (K : NonemptyCompacts X) :
    ((compactsHomeomorphNonemptyCompacts.symm K : VietorisSubspace (compacts X)) : Set X) = K :=
  rfl

end TopologyAndBasis

end VietorisSubspace

/-! ### Fell subspace `(Δ, F)` -/

/-- The Fell subspace $(\Delta, \mathbf{F})$ of a subfamily $\Delta \subseteq \mathrm{CL}(X)$,
carrying the subspace topology induced from `ChabautyCloseds X`. -/
@[ext]
structure FellSubspace {X : Type*} [TopologicalSpace X] (Δ : Set (NonemptyCloseds X)) where
  /-- The underlying nonempty closed subset of $X$. -/
  val : NonemptyCloseds X
  /-- Membership of `val` in $\Delta$. -/
  property : val ∈ Δ

namespace FellSubspace

section TopologyAndBasis

variable {X : Type*} [TopologicalSpace X] {Δ : Set (NonemptyCloseds X)}

/-- `SetLike` instance identifying each point of `FellSubspace Δ` with its closed carrier in $X$. -/
instance instSetLike : SetLike (FellSubspace Δ) X where
  coe A := (A.val : Set X)
  coe_injective _ _ h := FellSubspace.ext (SetLike.coe_injective h)

@[simp, grind =]
theorem coe_val (A : FellSubspace Δ) : (A.val : Set X) = A := rfl

@[simp, grind =]
theorem coe_mk (A : NonemptyCloseds X) (hA : A ∈ Δ) :
    ((⟨A, hA⟩ : FellSubspace Δ) : Set X) = A := rfl

/-- The Fell topology on `FellSubspace Δ`, induced from `ChabautyCloseds X` via
`A ↦ A.val.toChabautyCloseds`. -/
instance instTopologicalSpace : TopologicalSpace (FellSubspace Δ) :=
  TopologicalSpace.induced (fun A : FellSubspace Δ ↦ A.val.toChabautyCloseds) inferInstance

/-- Basic Fell open set $\mathcal{F}(K; V_1, \dots, V_n) \cap \Delta$ in `FellSubspace Δ`. -/
@[expose]
def basicOpen (K : Set X) {n : ℕ} (V : Fin n → Set X) : Set (FellSubspace Δ) :=
  {A | A.val ∈ fellBasic K V}

/-- Definitional unfolding of `FellSubspace.basicOpen`. -/
theorem basicOpen_def (K : Set X) {n : ℕ} (V : Fin n → Set X) :
    basicOpen (Δ := Δ) K V = {A : FellSubspace Δ | A.val ∈ fellBasic K V} := rfl

@[simp, grind =]
theorem mem_basicOpen_iff {K : Set X} {n : ℕ} {V : Fin n → Set X} {A : FellSubspace Δ} :
    A ∈ basicOpen K V ↔ (∀ i, ((A : Set X) ∩ V i).Nonempty) ∧ (A : Set X) ⊆ Kᶜ := by
  simp only [basicOpen_def, mem_ofPred_eq, mem_fellBasic_iff, coe_val]

/-- Complement-side characterization of membership in `FellSubspace.basicOpen K V`. -/
theorem mem_basicOpen_iff_compl {K : Set X} {n : ℕ} {V : Fin n → Set X} {A : FellSubspace Δ} :
    A ∈ basicOpen K V ↔ K ⊆ (A : Set X)ᶜ ∧ ∀ i, ¬ V i ⊆ (A : Set X)ᶜ :=
  mem_fellBasic_iff_compl

/-- Every `FellSubspace.basicOpen K V` with `K` compact and each `V i` open is open in
`FellSubspace Δ`. -/
theorem isOpen_basicOpen {K : Set X} (hK : IsCompact K) {n : ℕ} {V : Fin n → Set X}
    (hV : ∀ i, IsOpen (V i)) : IsOpen (basicOpen (Δ := Δ) K V) := by
  rw [isOpen_induced_iff]
  refine ⟨ChabautyCloseds.chabautyBasic K V,
    ChabautyCloseds.isOpen_chabautyBasic hK hV, ?_⟩
  ext A
  simp only [mem_preimage, ChabautyCloseds.mem_chabautyBasic, coe_toChabautyCloseds,
    mem_basicOpen_iff, coe_val, subset_compl_iff_disjoint_right, and_comm]

variable (Δ) in
/-- The `Fin`-indexed nonempty-tuple (`1 ≤ n`, non-degenerate `V_i ∩ Kᶜ ≠ ∅`) Fell basis on
`FellSubspace Δ`. -/
@[expose]
def basicOpenBasis : Set (Set (FellSubspace Δ)) :=
  {B | ∃ (K : Set X) (n : ℕ) (V : Fin (n + 1) → Set X),
    IsCompact K ∧ (∀ i, IsOpen (V i)) ∧ (∀ i, (V i ∩ Kᶜ).Nonempty) ∧ B = basicOpen K V}

variable (Δ) in
/-- Definitional unfolding of `FellSubspace.basicOpenBasis`. -/
theorem basicOpenBasis_def :
    basicOpenBasis Δ =
      {B | ∃ (K : Set X) (n : ℕ) (V : Fin (n + 1) → Set X),
        IsCompact K ∧ (∀ i, IsOpen (V i)) ∧ (∀ i, (V i ∩ Kᶜ).Nonempty) ∧ B = basicOpen K V} :=
  rfl

/-- Membership characterization for `FellSubspace.basicOpenBasis`. -/
@[grind =]
theorem mem_basicOpenBasis_iff {B : Set (FellSubspace Δ)} :
    B ∈ basicOpenBasis Δ ↔
      ∃ (K : Set X) (n : ℕ) (V : Fin (n + 1) → Set X),
        IsCompact K ∧ (∀ i, IsOpen (V i)) ∧ (∀ i, (V i ∩ Kᶜ).Nonempty) ∧ B = basicOpen K V :=
  Iff.rfl

/-- The sets `FellSubspace.basicOpen K V` with `K` compact, `V : Fin (n + 1) → Set X` open, and
`(V i ∩ Kᶜ).Nonempty` for every `i` form a topological basis for `FellSubspace Δ`. -/
theorem isTopologicalBasis_basicOpen : IsTopologicalBasis (basicOpenBasis Δ) := by
  have hind := ChabautyCloseds.isTopologicalBasis_chabautyBasic (Y := X).induced
    (fun A : FellSubspace Δ ↦ A.val.toChabautyCloseds)
  refine isTopologicalBasis_of_isOpen_of_nhds
    (fun _ ⟨_, _, _, hK, hV, _, hB⟩ ↦ hB ▸ isOpen_basicOpen hK hV) fun A W hAW hW ↦ ?_
  obtain ⟨_, ⟨_, ⟨K, k, V, hK, hV, rfl⟩, rfl⟩, hAKV, hKVW⟩ :=
    hind.exists_subset_of_mem_open hAW hW
  rw [mem_preimage, ChabautyCloseds.mem_chabautyBasic] at hAKV
  have hA_disj : Disjoint (A : Set X) K := hAKV.1
  have hA_sub : (A : Set X) ⊆ Kᶜ := subset_compl_iff_disjoint_right.mpr hA_disj
  have hA_hit : ∀ i, ((A : Set X) ∩ V i).Nonempty := hAKV.2
  rcases k with _ | n
  · refine ⟨basicOpen K (fun _ : Fin 1 ↦ Set.univ),
      ⟨K, 0, fun _ ↦ Set.univ, hK, fun _ ↦ isOpen_univ, ?_, rfl⟩, ?_, ?_⟩
    · intro _
      obtain ⟨x, hxA⟩ := A.val.nonempty
      exact ⟨x, mem_univ x, hA_sub hxA⟩
    · rw [mem_basicOpen_iff]
      exact ⟨fun _ ↦ by simpa only [inter_univ, ← coe_val] using A.val.nonempty, hA_sub⟩
    · intro B hB
      rw [mem_basicOpen_iff] at hB
      exact hKVW (ChabautyCloseds.mem_chabautyBasic.mpr
        ⟨subset_compl_iff_disjoint_right.mp hB.2, fun i ↦ i.elim0⟩)
  · refine ⟨basicOpen K V,
      ⟨K, n, V, hK, hV, fun i ↦ ?_, rfl⟩,
      mem_basicOpen_iff.mpr ⟨hA_hit, hA_sub⟩,
      fun B hB ↦ hKVW (ChabautyCloseds.mem_chabautyBasic.mpr
        ⟨subset_compl_iff_disjoint_right.mp (mem_basicOpen_iff.mp hB).2,
          (mem_basicOpen_iff.mp hB).1⟩)⟩
    obtain ⟨x, hxA, hxV⟩ := hA_hit i
    exact ⟨x, hxV, hA_sub hxA⟩

end TopologyAndBasis

end FellSubspace

/-! ### Concrete witnesses on `ℚ` -/

section Witnesses

private lemma tendsto_one_div_add_rat :
    Tendsto (fun n : ℕ ↦ (1 : ℚ) / (n + 1 : ℕ)) atTop (𝓝 (0 : ℚ)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Rat.dist_eq, Rat.cast_zero, sub_zero, Rat.cast_div, Rat.cast_one, Rat.cast_natCast,
    abs_of_pos (by positivity : (0 : ℝ) < 1 / (n + 1 : ℕ))]
  have hpos : (0 : ℝ) < (n + 1 : ℕ) := by positivity
  have hlt : 1 / ε < (n + 1 : ℕ) := hN.trans_le (by exact_mod_cast Nat.le_succ_of_le hn)
  rwa [div_lt_iff₀ hpos, mul_comm, ← div_lt_iff₀ hε]

/-- Positive witness: `NonemptyCloseds.finites ℚ` is strictly contained in
`NonemptyCloseds.convSeqs ℚ` (the convergent sequence $\{0\} \cup \{1/(n+1)\}$ is compact and
infinite). -/
theorem exists_mem_convSeqs_not_mem_finites_rat :
    ∃ A : NonemptyCloseds ℚ, A ∈ convSeqs ℚ ∧ A ∉ finites ℚ := by
  let x : ℕ → ℚ := fun n ↦ (1 : ℚ) / (n + 1 : ℕ)
  have hx : Tendsto x atTop (𝓝 (0 : ℚ)) := tendsto_one_div_add_rat
  have hcomp : IsCompact (insert (0 : ℚ) (Set.range x)) := hx.isCompact_insert_range
  let A : NonemptyCloseds ℚ := ⟨⟨insert 0 (Set.range x), hcomp.isClosed⟩, ⟨0, mem_insert _ _⟩⟩
  refine ⟨A, ⟨x, 0, hx, rfl⟩, fun hfin ↦ ?_⟩
  have hinf : (Set.range x).Infinite := Set.infinite_range_of_injective fun m n hmn ↦ by
    have hEq : (m + 1 : ℚ) = (n + 1 : ℚ) := by
      have := congr_arg Inv.inv hmn
      simpa [x, one_div] using this
    exact_mod_cast add_right_cancel hEq
  exact hinf (hfin.subset (subset_insert _ _))

/-- Sharpness witness: on `ℚ`, `NonemptyCloseds.convSeqs ℚ` is not closed under binary union
(the union of $\{0\} \cup \{1/(n+2)\}$ and $\{2\} \cup \{2 + 1/(n+2)\}$ has two distinct
non-isolated limit points). -/
theorem exists_convSeqs_sup_not_mem_convSeqs_rat :
    ∃ A ∈ convSeqs ℚ, ∃ B ∈ convSeqs ℚ, A ⊔ B ∉ convSeqs ℚ := by
  let x : ℕ → ℚ := fun n ↦ (1 : ℚ) / (n + 2 : ℕ)
  let y : ℕ → ℚ := fun n ↦ 2 + (1 : ℚ) / (n + 2 : ℕ)
  have hx : Tendsto x atTop (𝓝 (0 : ℚ)) :=
    tendsto_one_div_add_rat.comp (tendsto_add_atTop_nat 1)
  have hy : Tendsto y atTop (𝓝 (2 : ℚ)) := by
    have h := hx.const_add (2 : ℚ)
    simpa only [add_zero] using h
  let A : NonemptyCloseds ℚ :=
    ⟨⟨insert 0 (Set.range x), hx.isCompact_insert_range.isClosed⟩, ⟨0, mem_insert _ _⟩⟩
  let B : NonemptyCloseds ℚ :=
    ⟨⟨insert 2 (Set.range y), hy.isCompact_insert_range.isClosed⟩, ⟨2, mem_insert _ _⟩⟩
  refine ⟨A, ⟨x, 0, hx, rfl⟩, B, ⟨y, 2, hy, rfl⟩, ?_⟩
  rintro ⟨z, c, hz, hEq⟩
  have h_either : c ≠ 0 ∨ c ≠ 2 := by
    by_cases hc : c = 0
    · right; norm_num [hc]
    · left; exact hc
  have hinf_nhds : ∀ (p : ℚ) (u : ℕ → ℚ), Tendsto u atTop (𝓝 p) →
      Injective u → (∀ n, u n ∈ (A ⊔ B : NonemptyCloseds ℚ)) → c ≠ p → False := by
    intro p u hu hu_inj hu_mem hcp
    obtain ⟨U, V, hUo, hVo, hcU, hpV, hUV⟩ := t2_separation hcp
    have hz_ev : ∀ᶠ k in atTop, z k ∈ U := hz.eventually (hUo.mem_nhds hcU)
    have hu_ev : ∀ᶠ n in atTop, u n ∈ V := hu.eventually (hVo.mem_nhds hpV)
    obtain ⟨K, hK⟩ := eventually_atTop.mp hz_ev
    obtain ⟨N, hN⟩ := eventually_atTop.mp hu_ev
    have hsub : u '' Set.Ici N ⊆ insert c (z '' Set.Iio K) := by
      rintro q ⟨n, hn, rfl⟩
      have hqmem : u n ∈ insert c (Set.range z) := by
        rw [← hEq]
        exact hu_mem n
      rcases mem_insert_iff.mp hqmem with hqc | ⟨k, hkz⟩
      · exact mem_insert_of_mem _ (by
          exfalso
          exact hUV.notMem_of_mem_left (hqc ▸ hcU) (hN n hn))
      · by_cases hk : k < K
        · exact mem_insert_of_mem _ ⟨k, hk, hkz⟩
        · exfalso
          exact hUV.notMem_of_mem_left (hkz ▸ hK k (Nat.le_of_not_lt hk)) (hN n hn)
    have hfin : (u '' Set.Ici N).Finite :=
      ((Set.finite_Iio K).image z).insert c |>.subset hsub
    have hIci_inf : (Set.Ici N).Infinite :=
      Set.infinite_of_injective_forall_mem (fun a b h ↦ add_left_cancel h)
        (fun k : ℕ ↦ Nat.le_add_right N k)
    have hinf : (u '' Set.Ici N).Infinite := hIci_inf.image (hu_inj.injOn)
    exact hinf hfin
  have hx_inj : Injective x := fun m n hmn ↦ by
    have hEq' : (m + 2 : ℚ) = (n + 2 : ℚ) := by
      have := congr_arg Inv.inv hmn
      simpa [x, one_div] using this
    exact_mod_cast add_right_cancel hEq'
  have hy_inj : Injective y := fun m n hmn ↦ hx_inj (add_left_cancel hmn)
  rcases h_either with hc0 | hc2
  · exact hinf_nhds 0 x hx hx_inj (fun n ↦ Or.inl (mem_insert_of_mem _ ⟨n, rfl⟩)) hc0
  · exact hinf_nhds 2 y hy hy_inj (fun n ↦ Or.inr (mem_insert_of_mem _ ⟨n, rfl⟩)) hc2

end Witnesses

end NonemptyCloseds

end TopologicalSpace
