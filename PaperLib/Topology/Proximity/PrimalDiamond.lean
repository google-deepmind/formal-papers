module

public import PaperLib.Topology.Sets.IdealTopology.LocalFunction
public import PaperLib.Topology.Proximity.Primal

/-!
# Primal–Ideal Duality, Primal Local Function Calculus, and Basis of $\tau^\diamond$

This module extends `PaperLib.Topology.Proximity.Primal` with subset-complementation duality
between `Primal X` and `Order.Ideal (Set X)`, point- and set-avoiding primal constructors,
the diamond operator (`Primal.localFun`) calculus and bridge to
`PaperLib.TopologicalSpace.localFunction`,
and the canonical topological basis of the induced primal topology `Primal.topology`:

1. **Lattice coercions and primal–ideal duality**: carrier coercions for `⊥`, `⊤`, and `P₁ ⊔ P₂`,
   and the order isomorphism `Primal.orderIsoIdealOp : Primal X ≃o (Order.Ideal (Set X))ᵒᵈ`
   sending `P` to `{S : Set X | Sᶜ ∉ P}` with inverse `{A : Set X | Aᶜ ∉ I}`.
2. **Point-avoiding and set-avoiding primals**: `Primal.avoidPoint x` (`{A | x ∉ A}`) and
   `Primal.avoidSet S` (`{A | ¬ S ⊆ A}`), together with dual-ideal identifications for
   `Primal.infiniteCompl` and `Primal.uncountableCompl`.
3. **Primal local function (`Primal.localFun`) calculus**: De Morgan union characterization,
   bridge `Primal.localFun_eq_localFunction` to
   `PaperLib.TopologicalSpace.localFunction P.toIdeal`, ambient
   closedness, open-intersection rule (`Primal.inter_localFun_subset_of_isOpen`), set-difference
   identity (`Primal.localFun_sdiff_eq`), and primal-complement invariance
   (`Primal.localFun_union_of_compl_notMem`, `Primal.localFun_sdiff_of_compl_notMem`).
4. **Primal closure, primal topology basis, and strict-iteration witness**: Kuratowski lemmas for
   `Primal.closure`, bridge `Primal.topology_eq_idealTopology` to
   `PaperLib.TopologicalSpace.idealTopology`,
   neighborhood openness criterion (`Primal.isOpen_topology_iff_forall_exists_isOpen`), canonical
   basis $\{T \cap P' \mid T \text{ open},\, P' \notin P\}$ (`Primal.isTopologicalBasis_topology`),
   and strict diamond sub-idempotence on $\mathbb{R}$ (`Primal.exists_localFun_strict_idem_real`).

## Main declarations

- `Primal.coe_bot`, `Primal.coe_top`, `Primal.coe_top_eq_sdiff`, `Primal.coe_sup`: carrier
  coercion lemmas for lattice operations on `Primal X`.
- `Primal.toIdeal`, `Primal.toIdeal_def`, `Primal.mem_toIdeal_iff`, `Primal.ofIdeal`,
  `Primal.ofIdeal_def`, `Primal.mem_ofIdeal_iff`, `Primal.ofIdeal_toIdeal`,
  `Primal.toIdeal_ofIdeal`, `Primal.toIdeal_le_toIdeal_iff`, `Primal.orderIsoIdealOp`,
  `Primal.orderIsoIdealOp_apply`, `Primal.orderIsoIdealOp_symm_apply`, `Primal.toIdeal_bot`,
  `Primal.toIdeal_top`, `Primal.toIdeal_proper`: subset-complementation duality with
  `Order.Ideal (Set X)`.
- `Primal.toIdeal_infiniteCompl`, `Primal.toIdeal_uncountableCompl`, `Primal.avoidPoint`,
  `Primal.avoidPoint_def`, `Primal.mem_avoidPoint_iff`, `Primal.avoidSet`, `Primal.avoidSet_def`,
  `Primal.mem_avoidSet_iff`, `Primal.avoidSet_empty`, `Primal.empty_mem_avoidSet_iff`,
  `Primal.avoidSet_singleton`: dual-ideal evaluations and avoiding primal constructors.
- `Primal.mem_localFun_iff_compl_union`, `Primal.localFun_eq_localFunction`,
  `Primal.localFun_mono_primal`, `Primal.isClosed_localFun`, `Primal.closure_localFun_eq`,
  `Primal.localFun_subset_closure`, `Primal.localFun_subset_of_isClosed`,
  `Primal.inter_localFun_subset_of_isOpen`, `Primal.compl_mem_of_localFun_nonempty`,
  `Primal.localFun_sdiff_eq`, `Primal.localFun_union_of_compl_notMem`,
  `Primal.localFun_sdiff_of_compl_notMem`, `Primal.localFun_bot`, `Primal.localFun_top`:
  primal local function calculus.
- `Primal.closure_eq_localClosure`, `Primal.closure_empty`, `Primal.closure_univ`,
  `Primal.closure_mono`, `Primal.closure_union`, `Primal.closure_idem`,
  `Primal.isOpen_topology_iff_localFun_compl_subset`, `Primal.topology_eq_idealTopology`,
  `Primal.isOpen_topology_iff_forall_exists_isOpen`, `Primal.isOpen_topology_of_notMem`,
  `Primal.topology_bot`, `Primal.topology_top`, `Primal.isTopologicalBasis_topology`,
  `Primal.exists_localFun_strict_idem_real`: primal closure, topology basis, and separation witness.

## References

* Murad Özkoç, Büşra Köstel, *On the Topology $\tau_R^{\diamond}$ of Primal Topological Spaces*,
  arXiv:2402.08572 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set

namespace Primal

section LatticeCoe

variable {X : Type*}

/-- Coercion of the bottom primal `⊥` is the empty collection `∅`. -/
@[simp] lemma coe_bot : ((⊥ : Primal X) : Set (Set X)) = ∅ := rfl

/-- Coercion of the top primal `⊤` is `{A : Set X | A ≠ Set.univ}`. -/
@[simp] lemma coe_top : ((⊤ : Primal X) : Set (Set X)) = {A : Set X | A ≠ Set.univ} := rfl

/-- Set-difference presentation of the carrier of `⊤ : Primal X`. -/
lemma coe_top_eq_sdiff : ((⊤ : Primal X) : Set (Set X)) = Set.univ \ {Set.univ} := by
  ext A
  simp

/-- Coercion of the binary join `P₁ ⊔ P₂` is the union of the underlying families. -/
@[simp] lemma coe_sup (P₁ P₂ : Primal X) :
    ((P₁ ⊔ P₂ : Primal X) : Set (Set X)) = (P₁ : Set (Set X)) ∪ P₂ := rfl

end LatticeCoe

section IdealDuality

variable {X : Type*}

/-- The set ideal $\mathcal{I}(P) = \{S \subseteq X \mid S^c \notin P\}$ dual to `P : Primal X`. -/
def toIdeal (P : Primal X) : Order.Ideal (Set X) where
  toLowerSet := ⟨{S : Set X | Sᶜ ∉ P}, fun _ _ hBA hA ↦
    P.notMem_of_subset hA (compl_subset_compl.mpr hBA)⟩
  nonempty' := ⟨∅, by simp⟩
  directed' A hA B hB := ⟨A ∪ B, by
    change (A ∪ B)ᶜ ∉ P
    rw [compl_union]
    exact P.inter_notMem hA hB, subset_union_left, subset_union_right⟩

/-- Underlying set family of `Primal.toIdeal`. -/
lemma toIdeal_def (P : Primal X) : (P.toIdeal : Set (Set X)) = {S : Set X | Sᶜ ∉ P} := rfl

/-- Membership in `P.toIdeal` means `Sᶜ ∉ P`. -/
@[simp, grind =] lemma mem_toIdeal_iff {P : Primal X} {S : Set X} : S ∈ P.toIdeal ↔ Sᶜ ∉ P :=
  Iff.rfl

/-- The primal $\mathcal{P}(\mathcal{I}) = \{A \subseteq X \mid A^c \notin \mathcal{I}\}$ dual to
`I : Order.Ideal (Set X)`. -/
def ofIdeal (I : Order.Ideal (Set X)) : Primal X where
  carrier := {A : Set X | Aᶜ ∉ I}
  univ_notMem' h := h (by simpa using I.bot_mem)
  mem_of_subset' _ _ hA hBA hB := hA (I.lower (compl_subset_compl.mpr hBA) hB)
  mem_or_mem_of_inter' A B hAB := by
    by_contra hnot
    rcases not_or.mp hnot with ⟨hA, hB⟩
    exact hAB (by simpa only [compl_inter] using I.sup_mem (not_not.mp hA) (not_not.mp hB))

/-- Underlying set family of `Primal.ofIdeal`. -/
lemma ofIdeal_def (I : Order.Ideal (Set X)) : (ofIdeal I : Set (Set X)) = {A : Set X | Aᶜ ∉ I} :=
  rfl

/-- Membership in `Primal.ofIdeal I` means `Aᶜ ∉ I`. -/
@[simp, grind =] lemma mem_ofIdeal_iff {I : Order.Ideal (Set X)} {A : Set X} :
    A ∈ ofIdeal I ↔ Aᶜ ∉ I := Iff.rfl

/-- Composing `Primal.toIdeal` followed by `Primal.ofIdeal` recovers the original primal. -/
@[simp] lemma ofIdeal_toIdeal (P : Primal X) : ofIdeal P.toIdeal = P := by
  ext A
  simp

/-- Composing `Primal.ofIdeal` followed by `Primal.toIdeal` recovers the original ideal. -/
@[simp] lemma toIdeal_ofIdeal (I : Order.Ideal (Set X)) : (ofIdeal I).toIdeal = I := by
  ext S
  simp

/-- Subset-complementation duality reverses inclusion between primals and set ideals. -/
@[simp] lemma toIdeal_le_toIdeal_iff {P Q : Primal X} : Q.toIdeal ≤ P.toIdeal ↔ P ≤ Q := by
  refine ⟨fun h A hAP ↦ by_contra fun hAQ ↦ ?_, fun h _ hSQ hSP ↦ hSQ (h hSP)⟩
  have hAcQ : Aᶜ ∈ Q.toIdeal := by rwa [mem_toIdeal_iff, compl_compl]
  have hAcP : Aᶜ ∈ P.toIdeal := h hAcQ
  rw [mem_toIdeal_iff, compl_compl] at hAcP
  exact hAcP hAP

variable (X) in
/-- Canonical order isomorphism `Primal X ≃o (Order.Ideal (Set X))ᵒᵈ` sending `P` to its dual set
ideal `P.toIdeal = {S : Set X | Sᶜ ∉ P}`. -/
def orderIsoIdealOp : Primal X ≃o (Order.Ideal (Set X))ᵒᵈ where
  toFun P := OrderDual.toDual P.toIdeal
  invFun I := ofIdeal (OrderDual.ofDual I)
  left_inv := ofIdeal_toIdeal
  right_inv I := congrArg OrderDual.toDual (toIdeal_ofIdeal (OrderDual.ofDual I))
  map_rel_iff' := toIdeal_le_toIdeal_iff

/-- Forward evaluation of `Primal.orderIsoIdealOp`. -/
@[simp] lemma orderIsoIdealOp_apply (P : Primal X) :
    orderIsoIdealOp X P = OrderDual.toDual P.toIdeal := rfl

/-- Inverse evaluation of `Primal.orderIsoIdealOp`. -/
@[simp] lemma orderIsoIdealOp_symm_apply (I : (Order.Ideal (Set X))ᵒᵈ) :
    (orderIsoIdealOp X).symm I = ofIdeal (OrderDual.ofDual I) := rfl

/-- The dual ideal of the bottom primal `⊥` is the top ideal `⊤`. -/
@[simp] lemma toIdeal_bot : (⊥ : Primal X).toIdeal = ⊤ := by
  ext S
  simp

/-- The dual ideal of the top primal `⊤` is the bottom ideal `⊥`. -/
@[simp] lemma toIdeal_top : (⊤ : Primal X).toIdeal = ⊥ := by
  ext S
  simp only [SetLike.mem_coe, mem_toIdeal_iff, mem_top, not_not, compl_univ_iff,
    ← Order.Ideal.principal_bot, Order.Ideal.mem_principal, bot_eq_empty, subset_empty_iff]

/-- The dual ideal of `Primal.proper X` is the bottom ideal `⊥`. -/
@[simp] lemma toIdeal_proper : (proper X).toIdeal = ⊥ := toIdeal_top

end IdealDuality

section AvoidingPrimals

variable {X : Type*}

/-- The dual ideal of `Primal.infiniteCompl X` is `PaperLib.Order.Ideal.finite X`. -/
@[simp] lemma toIdeal_infiniteCompl :
    (infiniteCompl X).toIdeal = PaperLib.Order.Ideal.finite X := by
  ext S
  simp

/-- The dual ideal of `Primal.uncountableCompl X` is `PaperLib.Order.Ideal.countable X`. -/
@[simp] lemma toIdeal_uncountableCompl :
    (uncountableCompl X).toIdeal = PaperLib.Order.Ideal.countable X := by
  ext S
  simp

/-- The **point-avoiding primal** $\{A \subseteq X \mid x \notin A\}$ associated to $x \in X$. -/
def avoidPoint (x : X) : Primal X where
  carrier := {A : Set X | x ∉ A}
  univ_notMem' h := h (mem_univ x)
  mem_of_subset' _ _ hA hBA hxB := hA (hBA hxB)
  mem_or_mem_of_inter' _ _ hAB := by
    by_contra hnot
    rcases not_or.mp hnot with ⟨hA, hB⟩
    exact hAB ⟨not_not.mp hA, not_not.mp hB⟩

/-- Definitional unfolding of `Primal.avoidPoint`. -/
lemma avoidPoint_def (x : X) : (avoidPoint x : Set (Set X)) = {A : Set X | x ∉ A} := rfl

/-- Membership in `Primal.avoidPoint x` means $x \notin A$. -/
@[simp, grind =] lemma mem_avoidPoint_iff {x : X} {A : Set X} : A ∈ avoidPoint x ↔ x ∉ A := Iff.rfl

/-- The **set-avoiding primal** $\{A \subseteq X \mid S \nsubseteq A\}$ of subsets not containing
$S \subseteq X$. -/
def avoidSet (S : Set X) : Primal X where
  carrier := {A : Set X | ¬ S ⊆ A}
  univ_notMem' h := h (subset_univ S)
  mem_of_subset' _ _ hA hBA hSB := hA (hSB.trans hBA)
  mem_or_mem_of_inter' _ _ hAB := by
    rw [mem_ofPred_eq, subset_inter_iff, not_and_or] at hAB
    exact hAB

/-- Definitional unfolding of `Primal.avoidSet`. -/
lemma avoidSet_def (S : Set X) : (avoidSet S : Set (Set X)) = {A : Set X | ¬ S ⊆ A} := rfl

/-- Membership in `Primal.avoidSet S` means $S \nsubseteq A$. -/
@[simp, grind =] lemma mem_avoidSet_iff {S : Set X} {A : Set X} : A ∈ avoidSet S ↔ ¬ S ⊆ A :=
  Iff.rfl

/-- Avoiding the empty set gives the bottom primal `⊥`. -/
@[simp] lemma avoidSet_empty : avoidSet (∅ : Set X) = ⊥ := by
  ext A
  simp

/-- The empty set belongs to `Primal.avoidSet S` if and only if `S` is nonempty. -/
lemma empty_mem_avoidSet_iff {S : Set X} : ∅ ∈ avoidSet S ↔ S.Nonempty := by
  rw [mem_avoidSet_iff, subset_empty_iff]
  exact Set.ne_empty_iff_nonempty

/-- For a singleton `{x}`, `Primal.avoidSet {x}` coincides with `Primal.avoidPoint x`. -/
@[simp] lemma avoidSet_singleton (x : X) : avoidSet ({x} : Set X) = avoidPoint x := by
  ext A
  simp

end AvoidingPrimals

section DiamondCalculus

variable {X : Type*} [TopologicalSpace X]

/-- De Morgan union characterization: $x \in A^\diamond(P)$ iff $A^c \cup U^c \in P$ for every open
neighborhood $U$ of $x$. -/
lemma mem_localFun_iff_compl_union {P : Primal X} {A : Set X} {x : X} :
    x ∈ P.localFun A ↔ ∀ U : Set X, IsOpen U → x ∈ U → Aᶜ ∪ Uᶜ ∈ P := by
  simp only [mem_localFun_iff, compl_inter, union_comm]

/-- Dual-ideal bridge: `P.localFun A` coincides with
`PaperLib.TopologicalSpace.localFunction P.toIdeal A`. -/
theorem localFun_eq_localFunction (P : Primal X) (A : Set X) :
    P.localFun A = PaperLib.TopologicalSpace.localFunction P.toIdeal A := by
  ext x
  simp only [mem_localFun_iff, PaperLib.TopologicalSpace.mem_localFunction_iff, mem_toIdeal_iff,
    inter_comm, not_not]

/-- Monotonicity of `Primal.localFun` in the primal argument. -/
lemma localFun_mono_primal {P Q : Primal X} (hPQ : P ≤ Q) (A : Set X) :
    P.localFun A ⊆ Q.localFun A :=
  fun _ hx U hU hxU ↦ hPQ (hx U hU hxU)

/-- For every primal `P` and subset $A \subseteq X$, `P.localFun A` is closed in the ambient
topology. -/
theorem isClosed_localFun (P : Primal X) (A : Set X) : IsClosed (P.localFun A) := by
  rw [localFun_eq_localFunction]
  exact PaperLib.TopologicalSpace.isClosed_localFunction P.toIdeal A

/-- Ambient topological closure of `P.localFun A` equals `P.localFun A`. -/
@[simp] lemma closure_localFun_eq (P : Primal X) (A : Set X) :
    _root_.closure (P.localFun A) = P.localFun A :=
  (P.isClosed_localFun A).closure_eq

/-- For every primal `P` and subset $A \subseteq X$, $A^\diamond(P) \subseteq \overline{A}$. -/
lemma localFun_subset_closure (P : Primal X) (A : Set X) :
    P.localFun A ⊆ _root_.closure A := by
  rw [localFun_eq_localFunction]
  exact PaperLib.TopologicalSpace.localFunction_subset_closure P.toIdeal A

/-- If $A \subseteq X$ is closed in the ambient topology, then $A^\diamond(P) \subseteq A$. -/
lemma localFun_subset_of_isClosed (P : Primal X) {A : Set X} (hA : IsClosed A) :
    P.localFun A ⊆ A :=
  (P.localFun_subset_closure A).trans_eq hA.closure_eq

/-- Open-intersection rule: if $U$ is open, then $U \cap B^\diamond(P) \subseteq (U \cap
B)^\diamond(P)$. -/
theorem inter_localFun_subset_of_isOpen (P : Primal X) {U : Set X} (hU : IsOpen U) (B : Set X) :
    U ∩ P.localFun B ⊆ P.localFun (U ∩ B) := by
  rintro x ⟨hxU, hxB⟩ V hV hxV
  have hmem := hxB (V ∩ U) (hV.inter hU) ⟨hxV, hxU⟩
  rwa [inter_assoc] at hmem

/-- If $A^\diamond(P)$ is nonempty, then $A^c \in P$. -/
lemma compl_mem_of_localFun_nonempty {P : Primal X} {A : Set X} (h : (P.localFun A).Nonempty) :
    Aᶜ ∈ P := by
  rcases h with ⟨x, hx⟩
  simpa using hx Set.univ isOpen_univ (mem_univ x)

/-- Set-difference identity: $A^\diamond(P) \setminus B^\diamond(P) = (A \setminus B)^\diamond(P)
\setminus B^\diamond(P)$. -/
theorem localFun_sdiff_eq (P : Primal X) (A B : Set X) :
    P.localFun A \ P.localFun B = P.localFun (A \ B) \ P.localFun B := by
  refine Subset.antisymm ?_ fun _ hx ↦ ⟨P.localFun_mono sdiff_subset hx.1, hx.2⟩
  intro x ⟨hxA, hxB⟩
  have hmem : x ∈ P.localFun ((A \ B) ∪ B) :=
    P.localFun_mono (subset_sdiff_union A B) hxA
  rw [localFun_union] at hmem
  exact ⟨hmem.resolve_right hxB, hxB⟩

/-- Primal-complement union invariance: if $B^c \notin P$, then $(A \cup B)^\diamond(P) =
A^\diamond(P)$. -/
theorem localFun_union_of_compl_notMem (P : Primal X) (A : Set X) {B : Set X} (hB : Bᶜ ∉ P) :
    P.localFun (A ∪ B) = P.localFun A := by
  rw [localFun_union, P.localFun_eq_empty_of_compl_notMem hB, union_empty]

/-- Primal-complement difference invariance: if $B^c \notin P$, then $(A \setminus B)^\diamond(P) =
A^\diamond(P)$. -/
theorem localFun_sdiff_of_compl_notMem (P : Primal X) (A : Set X) {B : Set X} (hB : Bᶜ ∉ P) :
    P.localFun (A \ B) = P.localFun A := by
  have h := P.localFun_sdiff_eq A B
  rwa [P.localFun_eq_empty_of_compl_notMem hB, sdiff_empty, sdiff_empty, eq_comm] at h

/-- For the bottom primal `⊥`, the primal local function is identically empty. -/
@[simp] lemma localFun_bot (A : Set X) : (⊥ : Primal X).localFun A = ∅ :=
  localFun_eq_empty_of_compl_notMem (notMem_bot Aᶜ)

/-- For the top primal `⊤`, the primal local function coincides with ambient closure. -/
@[simp] lemma localFun_top (A : Set X) : (⊤ : Primal X).localFun A = _root_.closure A :=
  localFun_proper_eq_closure A

/-- Dual-ideal bridge: `P.closure A` coincides with
`PaperLib.TopologicalSpace.localClosure P.toIdeal A`. -/
theorem closure_eq_localClosure (P : Primal X) (A : Set X) :
    P.closure A = PaperLib.TopologicalSpace.localClosure P.toIdeal A := by
  rw [closure_def, PaperLib.TopologicalSpace.localClosure_def, localFun_eq_localFunction]

/-- Groundedness of the primal closure: $\mathrm{cl}^*(\emptyset) = \emptyset$. -/
@[simp] lemma closure_empty (P : Primal X) : P.closure ∅ = ∅ :=
  P.isKuratowskiClosureOp_closure.empty

/-- Preservation of `Set.univ` under primal closure: $\mathrm{cl}^*(X) = X$. -/
@[simp] lemma closure_univ (P : Primal X) : P.closure Set.univ = Set.univ :=
  P.isKuratowskiClosureOp_closure.isCechClosureOp.univ

/-- Monotonicity of `Primal.closure` under subset inclusion. -/
lemma closure_mono (P : Primal X) : Monotone P.closure := P.isKuratowskiClosureOp_closure.mono

/-- Finite-union additivity of `Primal.closure`. -/
@[simp] lemma closure_union (P : Primal X) (A B : Set X) :
    P.closure (A ∪ B) = P.closure A ∪ P.closure B :=
  P.isKuratowskiClosureOp_closure.union A B

/-- Idempotence of `Primal.closure`. -/
@[simp] lemma closure_idem (P : Primal X) (A : Set X) : P.closure (P.closure A) = P.closure A :=
  P.isKuratowskiClosureOp_closure.idempotent A

/-- A subset $U \subseteq X$ is open in `P.topology` iff $(U^c)^\diamond(P) \subseteq U^c$. -/
lemma isOpen_topology_iff_localFun_compl_subset (P : Primal X) (U : Set X) :
    @IsOpen X P.topology U ↔ P.localFun Uᶜ ⊆ Uᶜ := by
  rw [isOpen_topology_iff, closure_def]
  exact ⟨fun h ↦ subset_union_right.trans h.subset,
    fun h ↦ Subset.antisymm (union_subset Subset.rfl h) subset_union_left⟩

/-- Dual-ideal bridge: `P.topology` coincides with
`PaperLib.TopologicalSpace.idealTopology P.toIdeal`. -/
theorem topology_eq_idealTopology (P : Primal X) :
    P.topology = PaperLib.TopologicalSpace.idealTopology P.toIdeal := by
  rw [TopologicalSpace.ext_iff]
  intro s
  rw [isOpen_topology_iff_localFun_compl_subset,
    PaperLib.TopologicalSpace.isOpen_idealTopology_iff, localFun_eq_localFunction]

/-- Neighborhood characterization of openness in `P.topology`: $A$ is open iff every $x \in A$
admits an ambient open neighborhood $U$ with $U^c \cup A \notin P$. -/
theorem isOpen_topology_iff_forall_exists_isOpen (P : Primal X) (A : Set X) :
    @IsOpen X P.topology A ↔
      ∀ x ∈ A, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ Uᶜ ∪ A ∉ P := by
  rw [isOpen_topology_iff_localFun_compl_subset]
  constructor
  · intro h x hxA
    have hx : x ∉ P.localFun Aᶜ := fun hmem ↦ h hmem hxA
    simp only [mem_localFun_iff_compl_union, compl_compl, not_forall, exists_prop] at hx
    rcases hx with ⟨U, hU, hxU, hnot⟩
    exact ⟨U, hU, hxU, by rwa [union_comm]⟩
  · intro h x hx hxA
    rcases h x hxA with ⟨U, hU, hxU, hnot⟩
    have hmem := (mem_localFun_iff_compl_union.mp hx) U hU hxU
    rw [compl_compl, union_comm] at hmem
    exact hnot hmem

/-- Every subset $A \notin P$ is open in `P.topology`. -/
theorem isOpen_topology_of_notMem (P : Primal X) {A : Set X} (hA : A ∉ P) :
    @IsOpen X P.topology A := by
  rw [isOpen_topology_iff_localFun_compl_subset,
    P.localFun_eq_empty_of_compl_notMem (by simpa only [compl_compl] using hA)]
  exact empty_subset _

/-- For the bottom primal `⊥`, `Primal.topology` is the discrete topology `⊥`. -/
@[simp] theorem topology_bot : (⊥ : Primal X).topology = ⊥ := by
  rw [topology_eq_idealTopology, toIdeal_bot, PaperLib.TopologicalSpace.idealTopology_top]

/-- For the top primal `⊤`, `Primal.topology` recovers the ambient topology on $X$. -/
@[simp] theorem topology_top : (⊤ : Primal X).topology = ‹TopologicalSpace X› :=
  topology_proper_eq

/-- The collection $\{T \cap P' \mid T \text{ open},\, P' \notin P\}$ is a topological basis for
`P.topology`. -/
theorem isTopologicalBasis_topology (P : Primal X) :
    @TopologicalSpace.IsTopologicalBasis X P.topology
      {B : Set X | ∃ T P', IsOpen T ∧ P' ∉ P ∧ B = T ∩ P'} := by
  refine @TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds X P.topology _ ?_ ?_
  · rintro _ ⟨T, P', hT, hP', rfl⟩
    exact @IsOpen.inter X P.topology T P'
      (P.isOpen_topology_of_isOpen hT) (P.isOpen_topology_of_notMem hP')
  · intro x A hxA hA
    rcases (P.isOpen_topology_iff_forall_exists_isOpen A).mp hA x hxA with ⟨U, hU, hxU, hUA⟩
    refine ⟨U ∩ (Uᶜ ∪ A), ⟨U, Uᶜ ∪ A, hU, hUA, rfl⟩, ⟨hxU, Or.inr hxA⟩, ?_⟩
    rintro y ⟨hyU, hyUc | hyA⟩
    · exact False.elim (hyUc hyU)
    · exact hyA

end DiamondCalculus

section Witnesses

/-- On Euclidean $\mathbb{R}$ equipped with `Primal.infiniteCompl ℝ`, the sequence set
$A = \{(n + 1)^{-1} \mid n \in \mathbb{N}\}$ satisfies $(A^\diamond)^\diamond \subsetneq
A^\diamond$. -/
theorem exists_localFun_strict_idem_real :
    ∃ (P : Primal ℝ) (A : Set ℝ), P.localFun (P.localFun A) ⊂ P.localFun A := by
  let P : Primal ℝ := infiniteCompl ℝ
  let f : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  let A : Set ℝ := Set.range f
  have h0_mem : (0 : ℝ) ∈ P.localFun A := by
    rw [localFun_eq_localFunction, toIdeal_infiniteCompl,
      PaperLib.TopologicalSpace.mem_localFunction_iff]
    intro U hU h0U hfin
    rw [PaperLib.Order.Ideal.mem_finite] at hfin
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU 0 h0U
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    have hf_inj : Function.Injective f := fun m n hmn ↦ by
      have h1 : (m : ℝ) + 1 = (n : ℝ) + 1 := inv_injective hmn
      exact_mod_cast add_right_cancel h1
    have hsub : f '' Ici N ⊆ A ∩ U := by
      rintro y ⟨n, hn, rfl⟩
      refine ⟨⟨n, rfl⟩, hball ?_⟩
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
      have hle : ((N : ℝ) + 1) ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hn 1
      calc
        ((n : ℝ) + 1)⁻¹ ≤ ((N : ℝ) + 1)⁻¹ := inv_anti₀ (by positivity) hle
        _ = 1 / ((N : ℝ) + 1) := (one_div _).symm
        _ < ε := hN
    have hinf : (Ici N).Infinite := infinite_iff_exists_gt.mpr fun m ↦
      ⟨max m N + 1, le_trans (le_max_right _ _) (Nat.le_succ _),
        Nat.lt_succ_of_le (le_max_left _ _)⟩
    exact (hinf.image hf_inj.injOn).not_finite (hfin.subset hsub)
  have hsub_zero : P.localFun A ⊆ ({0} : Set ℝ) := by
    rw [localFun_eq_localFunction, toIdeal_infiniteCompl]
    intro x hx
    by_contra hx0
    have hr : 0 < |x| / 2 := half_pos (abs_pos.mpr hx0)
    have hfin : A ∩ Metric.ball x (|x| / 2) ∈ PaperLib.Order.Ideal.finite ℝ := by
      rw [PaperLib.Order.Ideal.mem_finite]
      obtain ⟨M, hM⟩ := exists_nat_gt (2 / |x|)
      have hsub : A ∩ Metric.ball x (|x| / 2) ⊆ f '' (Finset.range M : Set ℕ) := by
        rintro y ⟨⟨n, rfl⟩, hy⟩
        refine ⟨n, Finset.mem_coe.mpr (Finset.mem_range.mpr ?_), rfl⟩
        rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm] at hy
        have hpos_fn : 0 < f n := by positivity
        have htri : |x| - f n ≤ |x - f n| := by
          simpa [abs_of_pos hpos_fn] using abs_sub_abs_le_abs_sub x (f n)
        have hgt : |x| / 2 < f n := by linarith
        have hlt_inv : (n : ℝ) + 1 < (|x| / 2)⁻¹ := (lt_inv_comm₀ hr (by positivity)).mp hgt
        have hinv_eq : (|x| / 2)⁻¹ = 2 / |x| := by ring
        have hlt_M : (n : ℝ) < M := by linarith
        exact_mod_cast hlt_M
      exact ((Finset.finite_toSet (Finset.range M)).image f).subset hsub
    exact (PaperLib.TopologicalSpace.mem_localFunction_iff.mp hx)
      (Metric.ball x (|x| / 2)) Metric.isOpen_ball (Metric.mem_ball_self hr) hfin
  have heq : P.localFun A = {0} :=
    Subset.antisymm hsub_zero (singleton_subset_iff.mpr h0_mem)
  refine ⟨P, A, ?_⟩
  have h0_empty : P.localFun ({0} : Set ℝ) = ∅ := by
    apply P.localFun_eq_empty_of_compl_notMem
    rw [mem_infiniteCompl_iff, compl_compl]
    exact not_infinite.mpr (finite_singleton (0 : ℝ))
  rw [heq, h0_empty]
  exact ⟨empty_subset {0}, fun h ↦ absurd (h (mem_singleton 0)) (notMem_empty 0)⟩

end Witnesses

end Primal
