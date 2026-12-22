module

public import PaperLib.Topology.Sets.Constructible
public import Mathlib.Order.Interval.Set.OrdConnected
public import Mathlib.Topology.AlexandrovDiscrete
public import Mathlib.Topology.LocallyClosed
public import Mathlib.Topology.Order.UpperLowerSetTopology
public import Mathlib.Topology.Separation.Basic

/-!
# Alexandroff Upper-Set Topology, Specialization Order, and Order-Convex Local Closedness

This module develops Engelking's mouth characterization of locally closed subsets, topological
operators and $T_0$ specialization order duality for Mathlib's Alexandroff upper-set topology
(`Topology.upperSet` and `specializationOrder`), and the equivalence between local closedness and
order-convexity (`Set.OrdConnected`) in `Topology.upperSet` under standard Lean axioms:

1. **Mouth of a subset**: `TopologicalSpace.mouth` ($\overline{A} \setminus A$), its complement
   relation `(mouth A)ᶜ = coborder A`, and closure/frontier decompositions.
2. **Engelking's characterizations of locally closed subsets**: equivalence of `IsLocallyClosed A`
   with closedness of `mouth A` (`TopologicalSpace.isLocallyClosed_iff_isClosed_mouth`),
   obtained from `Topology.isClosedDiff_iff_isLocallyClosed` and
   `Topology.isClosedDiff_iff_isClosed_closure_sdiff` in `PaperLib.Topology.Sets.Constructible`,
   representation as an intersection of an open set and a closed set
   (`TopologicalSpace.isLocallyClosed_iff_exists_inter_isOpen_isClosed`), and closure under set
   differences and finite intersections (`TopologicalSpace.IsLocallyClosed.sdiff_isClosed`,
   `TopologicalSpace.IsLocallyClosed.sdiff_isOpen`, `TopologicalSpace.IsLocallyClosed.sInter`,
   `TopologicalSpace.IsLocallyClosed.biInter`).
3. **Alexandroff upper-set topology and specialization order**: $T_0$ separation
   (`TopologicalSpace.t0Space_upperSet`) and explicit closure, interior, frontier, and mouth
   formulas (`TopologicalSpace.closure_upperSet`, `TopologicalSpace.interior_upperSet`,
   `TopologicalSpace.frontier_upperSet`, `TopologicalSpace.mouth_upperSet`) for
   `Topology.upperSet`, closure characterization of `specializationOrder`
   (`TopologicalSpace.specializationOrder_le_iff`), and mutual inverse correspondence on
   Alexandrov-discrete and finite $T_0$ spaces (`TopologicalSpace.specializationOrder_upperSet`,
   `TopologicalSpace.upperSet_specializationOrder_of_alexandrovDiscrete`,
   `TopologicalSpace.upperSet_specializationOrder`).
4. **Alexandroff local closedness and order-convexity**: equivalence between local closedness in
   `Topology.upperSet P` and `Set.OrdConnected`
   (`TopologicalSpace.isLocallyClosed_upperSet_iff_ordConnected`), the height-$\le 1$ corollary
   (`TopologicalSpace.isLocallyClosed_upperSet_of_height_le_one`), and finite chain witnesses on
   `Fin 2` and `Fin 3`.

## Main declarations

- `TopologicalSpace.mouth`, `TopologicalSpace.compl_mouth_eq_coborder`,
  `TopologicalSpace.isClosed_iff_mouth_eq_empty`: the mouth $\overline{A} \setminus A$ of a
  subset and its relation to `coborder`.
- `TopologicalSpace.isLocallyClosed_iff_isClosed_mouth`,
  `TopologicalSpace.isLocallyClosed_iff_exists_inter_isOpen_isClosed`,
  `TopologicalSpace.IsLocallyClosed.sInter`, `TopologicalSpace.IsLocallyClosed.biInter`:
  Engelking's mouth characterization and finite intersection stability of locally closed sets.
- `TopologicalSpace.t0Space_upperSet`, `TopologicalSpace.closure_upperSet`,
  `TopologicalSpace.interior_upperSet`, `TopologicalSpace.frontier_upperSet`,
  `TopologicalSpace.mouth_upperSet`: $T_0$ separation and topological operators for
  `Topology.upperSet`.
- `TopologicalSpace.specializationOrder_le_iff`, `TopologicalSpace.specializationOrder_upperSet`,
  `TopologicalSpace.upperSet_specializationOrder_of_alexandrovDiscrete`,
  `TopologicalSpace.upperSet_specializationOrder`: specialization order characterization and
  Alexandroff–Birkhoff duality on Alexandrov-discrete and finite $T_0$ spaces.
- `TopologicalSpace.isLocallyClosed_upperSet_iff_ordConnected`,
  `TopologicalSpace.isLocallyClosed_upperSet_of_height_le_one`: equivalence between Alexandroff
  local closedness and order-convexity, and the height-$\le 1$ corollary.

## References

* Donald Woukeng, *Persistent homology of Morse decomposition in Markov chains based on
  combinatorial multivector fields*, arXiv:2503.22308 (2025) (source licensed under CC BY 4.0).
-/

public section

open Set Topology

namespace TopologicalSpace

/-! ### Mouth of a subset -/

section Mouth

variable {X : Type*} [TopologicalSpace X] {A : Set X}

/-- The **mouth** of a subset $A \subseteq X$ in a topological space is the set difference
$\overline{A} \setminus A$ of limit points outside $A$. -/
def mouth (A : Set X) : Set X :=
  closure A \ A

/-- Unfolding characterization of `TopologicalSpace.mouth`. -/
@[grind =]
theorem mouth_def (A : Set X) : mouth A = closure A \ A := by rfl

/-- Membership characterization of `TopologicalSpace.mouth`. -/
theorem mem_mouth_iff {x : X} : x ∈ mouth A ↔ x ∈ closure A ∧ x ∉ A := by rfl

/-- The mouth of $A$ is contained in the topological closure of $A$. -/
theorem mouth_subset_closure (A : Set X) : mouth A ⊆ closure A :=
  sdiff_subset

/-- The mouth of $A$ is disjoint from $A$. -/
theorem mouth_disjoint (A : Set X) : Disjoint (mouth A) A :=
  disjoint_sdiff_self_left

/-- The intersection of `mouth A` with $A$ is empty. -/
@[simp]
theorem mouth_inter_self (A : Set X) : mouth A ∩ A = ∅ :=
  (mouth_disjoint A).inter_eq

/-- The topological closure of $A$ decomposes as the disjoint union $A \cup (\overline{A} \setminus
A)$. -/
theorem closure_eq_union_mouth (A : Set X) : closure A = A ∪ mouth A :=
  (union_sdiff_cancel subset_closure).symm

/-- A subset $A \subseteq X$ is closed if and only if its mouth is empty. -/
theorem isClosed_iff_mouth_eq_empty : IsClosed A ↔ mouth A = ∅ := by
  rw [← closure_subset_iff_isClosed, mouth_def, sdiff_eq_empty]

/-- The mouth of the empty set is empty. -/
@[simp]
theorem mouth_empty : mouth (∅ : Set X) = ∅ :=
  isClosed_iff_mouth_eq_empty.mp isClosed_empty

/-- The mouth of `Set.univ` is empty. -/
@[simp]
theorem mouth_univ : mouth (univ : Set X) = ∅ :=
  isClosed_iff_mouth_eq_empty.mp isClosed_univ

/-- The complement of the mouth of $A$ is the coborder $(\overline{A} \setminus A)^c$. -/
@[simp]
theorem compl_mouth_eq_coborder (A : Set X) : (mouth A)ᶜ = coborder A := by rfl

/-- The mouth of $A$ is the complement of the coborder of $A$. -/
theorem mouth_eq_compl_coborder (A : Set X) : mouth A = (coborder A)ᶜ :=
  (compl_compl (mouth A)).symm

/-- The mouth of $A$ is contained in the topological frontier of $A$. -/
theorem mouth_subset_frontier (A : Set X) : mouth A ⊆ frontier A := by
  rw [mouth_def, frontier]
  exact sdiff_subset_sdiff_right interior_subset

/-- The topological frontier of $A$ decomposes as $\mathrm{mouth}(A) \cup \mathrm{mouth}(A^c)$. -/
theorem frontier_eq_mouth_union_mouth_compl (A : Set X) :
    frontier A = mouth A ∪ mouth Aᶜ := by
  ext x
  simp only [frontier_eq_closure_inter_closure, mouth_def, mem_inter_iff, mem_union, mem_sdiff,
    mem_compl_iff]
  refine ⟨fun ⟨hc, hcc⟩ ↦ ?_, fun h ↦ ?_⟩
  · by_cases hx : x ∈ A
    · exact Or.inr ⟨hcc, not_not.mpr hx⟩
    · exact Or.inl ⟨hc, hx⟩
  · rcases h with ⟨hc, hx⟩ | ⟨hcc, hx⟩
    · exact ⟨hc, subset_closure hx⟩
    · exact ⟨subset_closure (not_not.mp hx), hcc⟩

end Mouth

/-! ### Engelking's characterizations of locally closed subsets -/

section Engelking

variable {X : Type*} [TopologicalSpace X] {A F U : Set X}

/-- Engelking's characterization of locally closed sets: a subset $A \subseteq X$ is locally closed
if and only if its mouth $\overline{A} \setminus A$ is closed in $X$. -/
theorem isLocallyClosed_iff_isClosed_mouth : IsLocallyClosed A ↔ IsClosed (mouth A) := by
  rw [← Topology.isClosedDiff_iff_isLocallyClosed,
    Topology.isClosedDiff_iff_isClosed_closure_sdiff, mouth_def]

/-- Unfolding characterization of `IsLocallyClosed`: a subset $A \subseteq X$ is locally closed if
and only if $A = U \cap F$ for an open set $U \subseteq X$ and a closed set $F \subseteq X$. -/
theorem isLocallyClosed_iff_exists_inter_isOpen_isClosed :
    IsLocallyClosed A ↔ ∃ U F, IsOpen U ∧ IsClosed F ∧ A = U ∩ F := by
  simp only [IsLocallyClosed]

/-- The set difference of a locally closed subset and a closed subset is locally closed. -/
theorem IsLocallyClosed.sdiff_isClosed (hA : IsLocallyClosed A) (hF : IsClosed F) :
    IsLocallyClosed (A \ F) := by
  rw [sdiff_eq]
  exact hA.inter hF.isOpen_compl.isLocallyClosed

/-- The set difference of a locally closed subset and an open subset is locally closed. -/
theorem IsLocallyClosed.sdiff_isOpen (hA : IsLocallyClosed A) (hU : IsOpen U) :
    IsLocallyClosed (A \ U) := by
  rw [sdiff_eq]
  exact hA.inter hU.isClosed_compl.isLocallyClosed

/-- The intersection of a finite family of locally closed subsets is locally closed. -/
theorem IsLocallyClosed.sInter {𝒮 : Set (Set X)} (hfin : 𝒮.Finite)
    (h𝒮 : ∀ A ∈ 𝒮, IsLocallyClosed A) : IsLocallyClosed (⋂₀ 𝒮) := by
  induction 𝒮, hfin using Set.Finite.induction_on with
  | empty =>
    rw [sInter_empty]
    exact isOpen_univ.isLocallyClosed
  | @insert A₀ 𝒯 _ _ ih =>
    rw [sInter_insert]
    exact (h𝒮 A₀ (mem_insert A₀ 𝒯)).inter (ih fun A hA ↦ h𝒮 A (mem_insert_of_mem A₀ hA))

/-- The indexed intersection over a finite set of locally closed subsets is locally closed. -/
theorem IsLocallyClosed.biInter {ι : Type*} {s : Set ι} (hs : s.Finite) {A : ι → Set X}
    (hA : ∀ i ∈ s, IsLocallyClosed (A i)) : IsLocallyClosed (⋂ i ∈ s, A i) := by
  induction s, hs using Set.Finite.induction_on with
  | empty =>
    simp only [mem_empty_iff_false, iInter_of_empty, iInter_univ]
    exact isOpen_univ.isLocallyClosed
  | @insert i₀ t _ _ ih =>
    rw [biInter_insert]
    exact (hA i₀ (mem_insert i₀ t)).inter (ih fun i hi ↦ hA i (mem_insert_of_mem i₀ hi))

end Engelking

/-! ### Alexandroff upper-set topology and specialization partial order -/

section Alexandroff

/-- The Alexandroff upper-set topology (`Topology.upperSet P`) on any partial order is $T_0$. -/
theorem t0Space_upperSet (P : Type*) [PartialOrder P] :
    @T0Space P (Topology.upperSet P) := by
  let _ : TopologicalSpace P := Topology.upperSet P
  refine ⟨fun x y hxy ↦ le_antisymm ?_ ?_⟩
  · exact Topology.IsUpperSet.specializes_iff_le.mp hxy.symm.specializes
  · exact Topology.IsUpperSet.specializes_iff_le.mp hxy.specializes

/-- Explicit formula for topological closure in `Topology.upperSet P`:
$\overline{A} = \{x \in P \mid \exists a \in A,\, x \le a\}$. -/
theorem closure_upperSet (P : Type*) [Preorder P] (A : Set P) :
    @closure P (Topology.upperSet P) A = {x | ∃ a ∈ A, x ≤ a} := by
  let _ : TopologicalSpace P := Topology.upperSet P
  rw [Topology.IsUpperSet.closure_eq_lowerClosure]
  ext x
  exact mem_lowerClosure

/-- Explicit formula for topological interior in `Topology.upperSet P`:
$\mathrm{int}(A) = \{x \in P \mid \forall y \in P,\, x \le y \to y \in A\}$. -/
theorem interior_upperSet (P : Type*) [Preorder P] (A : Set P) :
    @interior P (Topology.upperSet P) A = {x | ∀ y, x ≤ y → y ∈ A} := by
  let _ : TopologicalSpace P := Topology.upperSet P
  rw [interior_eq_compl_closure_compl, closure_upperSet]
  ext x
  simp only [mem_compl_iff, mem_ofPred_eq, not_exists, not_and]
  exact ⟨fun h y hxy ↦ not_not.mp fun hy ↦ h y hy hxy, fun h y hy hxy ↦ hy (h y hxy)⟩

/-- Explicit formula for topological frontier in `Topology.upperSet P`:
$\partial A = \{x \in P \mid (\exists a \in A,\, x \le a) \wedge
(\exists b \in A^c,\, x \le b)\}$. -/
theorem frontier_upperSet (P : Type*) [Preorder P] (A : Set P) :
    @frontier P (Topology.upperSet P) A =
      {x | (∃ a ∈ A, x ≤ a) ∧ (∃ b ∈ Aᶜ, x ≤ b)} := by
  let _ : TopologicalSpace P := Topology.upperSet P
  rw [frontier_eq_closure_inter_closure, closure_upperSet, closure_upperSet]
  rfl

/-- Explicit formula for the mouth of $A$ in `Topology.upperSet P`:
$\overline{A} \setminus A = \{x \in P \mid (\exists a \in A,\, x \le a) \wedge x \notin A\}$. -/
theorem mouth_upperSet (P : Type*) [Preorder P] (A : Set P) :
    @mouth P (Topology.upperSet P) A = {x | (∃ a ∈ A, x ≤ a) ∧ x ∉ A} := by
  let _ : TopologicalSpace P := Topology.upperSet P
  rw [mouth_def, closure_upperSet]
  rfl

/-- Characterization of the order relation in `specializationOrder X`:
$x \le y \iff x \in \overline{\{y\}}$. -/
theorem specializationOrder_le_iff {X : Type*} [TopologicalSpace X] [T0Space X] {x y : X} :
    (specializationOrder X).le x y ↔ x ∈ closure ({y} : Set X) :=
  specializes_iff_mem_closure

/-- Taking `specializationOrder` of `Topology.upperSet P` on a partial order $P$ recovers the
original partial order on $P$. -/
theorem specializationOrder_upperSet (P : Type*) [PartialOrder P] :
    @specializationOrder P (Topology.upperSet P) (t0Space_upperSet P) = ‹PartialOrder P› := by
  let _ : TopologicalSpace P := Topology.upperSet P
  let _ : T0Space P := t0Space_upperSet P
  refine PartialOrder.ext fun x y ↦ ?_
  rw [specializationOrder_le_iff, Topology.IsUpperSet.closure_singleton, mem_Iic]

/-- On any Alexandrov-discrete $T_0$ topological space $X$, `Topology.upperSet` of
`specializationOrder X` coincides with the original topology on $X$. -/
theorem upperSet_specializationOrder_of_alexandrovDiscrete
    (X : Type*) [t : TopologicalSpace X] [AlexandrovDiscrete X] [T0Space X] :
    @Topology.upperSet X (@specializationOrder X t _).toPreorder = t := by
  ext U
  change @IsUpperSet X (@specializationOrder X t _).toLE U ↔ IsOpen[t] U
  refine ⟨fun hU ↦ ?_, fun hU x y hxy hxU ↦ ?_⟩
  · rw [← isClosed_compl_iff, ← closure_subset_iff_isClosed]
    have hunion : Uᶜ = ⋃ y ∈ Uᶜ, ({y} : Set X) := (biUnion_of_singleton Uᶜ).symm
    rw [hunion, ← sUnion_image, closure_sUnion]
    intro x hx
    simp only [mem_iUnion, mem_image, exists_prop, exists_exists_and_eq_and] at hx
    obtain ⟨y, hy, hxy⟩ := hx
    exact mem_sUnion.mpr
      ⟨{x}, mem_image_of_mem _ (fun hxU ↦ hy (hU (specializationOrder_le_iff.mpr hxy) hxU)),
        mem_singleton x⟩
  · exact (specializes_iff_mem_closure.mpr (specializationOrder_le_iff.mp hxy)).mem_open hU hxU

/-- Mutual inverse correspondence on finite $T_0$ spaces: equipping a finite $T_0$ space $X$ with
`Topology.upperSet` of `specializationOrder X` recovers the original topology on $X$. -/
theorem upperSet_specializationOrder
    (X : Type*) [t : TopologicalSpace X] [Finite X] [T0Space X] :
    @Topology.upperSet X (@specializationOrder X t _).toPreorder = t :=
  upperSet_specializationOrder_of_alexandrovDiscrete X

end Alexandroff

/-! ### Order-convexity characterization of Alexandroff locally closed sets -/

section OrdConnected

/-- A subset $A \subseteq P$ of a preorder is locally closed in `Topology.upperSet P` if and only
if $A$ is order-convex (`Set.OrdConnected`). -/
theorem isLocallyClosed_upperSet_iff_ordConnected
    {P : Type*} [Preorder P] {A : Set P} :
    @IsLocallyClosed P (Topology.upperSet P) A ↔ A.OrdConnected := by
  let _ : TopologicalSpace P := Topology.upperSet P
  rw [isLocallyClosed_iff_isClosed_mouth, Topology.IsUpperSet.isClosed_iff_isLower,
    mouth_upperSet]
  refine ⟨fun hlow ↦ ⟨fun x hx y hy z ⟨hxz, hzy⟩ ↦ ?_⟩,
    fun hord x y hxy ⟨⟨a, ha, hya⟩, hyA⟩ ↦ ?_⟩
  · by_contra hzA
    have hz_mouth : z ∈ {w : P | (∃ a ∈ A, w ≤ a) ∧ w ∉ A} := ⟨⟨y, hy, hzy⟩, hzA⟩
    exact (hlow hxz hz_mouth).2 hx
  · refine ⟨⟨a, ha, hxy.trans hya⟩, fun hxA ↦ hyA ?_⟩
    exact hord.out hxA ha ⟨hxy, hya⟩

/-- In a preorder $P$ of height at most $1$ (no proper 3-chains $x < y < z$), every subset
$A \subseteq P$ is locally closed in `Topology.upperSet P`. -/
theorem isLocallyClosed_upperSet_of_height_le_one
    {P : Type*} [Preorder P] (hP : ∀ x y z : P, x ≤ y → y ≤ z → x = y ∨ y = z)
    (A : Set P) :
    @IsLocallyClosed P (Topology.upperSet P) A := by
  rw [isLocallyClosed_upperSet_iff_ordConnected]
  refine ⟨fun x hx y hy z ⟨hxz, hzy⟩ ↦ ?_⟩
  rcases hP x z y hxz hzy with rfl | rfl
  · exact hx
  · exact hy

/-- Non-vacuity witness on `Fin 3`: the upper interval $\{1, 2\} \subseteq \mathrm{Fin}\,3$ is
order-connected and hence locally closed in `Topology.upperSet (Fin 3)`. -/
theorem isLocallyClosed_upperSet_fin3_Ici_one :
    @IsLocallyClosed (Fin 3) (Topology.upperSet (Fin 3)) (Ici (1 : Fin 3)) :=
  isLocallyClosed_upperSet_iff_ordConnected.mpr ordConnected_Ici

/-- Non-tautology witness on `Fin 3`: the non-convex endpoint set $\{0, 2\} \subseteq
\mathrm{Fin}\,3$ fails `Set.OrdConnected` (since $1 \in [0, 2] \setminus \{0, 2\}$) and hence is
not locally closed in `Topology.upperSet (Fin 3)`. -/
theorem not_isLocallyClosed_upperSet_fin3_endpoints :
    ¬ @IsLocallyClosed (Fin 3) (Topology.upperSet (Fin 3)) ({0, 2} : Set (Fin 3)) := by
  rw [isLocallyClosed_upperSet_iff_ordConnected]
  intro hord
  have h1 : (1 : Fin 3) ∈ Icc (0 : Fin 3) 2 := ⟨by decide, by decide⟩
  have hmem := hord.out (by simp : (0 : Fin 3) ∈ ({0, 2} : Set (Fin 3)))
    (by simp : (2 : Fin 3) ∈ ({0, 2} : Set (Fin 3))) h1
  simp at hmem

/-- Height-$\le 1$ witness on `Fin 2`: every subset of `Fin 2` is locally closed in
`Topology.upperSet (Fin 2)`. -/
theorem isLocallyClosed_upperSet_fin2 (A : Set (Fin 2)) :
    @IsLocallyClosed (Fin 2) (Topology.upperSet (Fin 2)) A :=
  isLocallyClosed_upperSet_of_height_le_one (by decide) A

end OrdConnected

end TopologicalSpace
