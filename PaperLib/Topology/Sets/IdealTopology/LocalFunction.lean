module

public import PaperLib.Topology.Sets.CechClosure
public import Mathlib.Analysis.Real.Cardinality
public import Mathlib.Data.Set.Countable
public import Mathlib.Order.Ideal

import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Topology.Instances.Irrational

/-!
# Ideals of Subsets, Local Functions, and Ideal Topologies

This module develops set-theoretic ideals (`Order.Ideal (Set X)`), the countable and finite ideals
(`PaperLib.Order.Ideal.countable`, `PaperLib.Order.Ideal.finite`),
Kuratowski–Vaidyanathaswamy–Janković–Hamlett local functions
(`PaperLib.TopologicalSpace.localFunction`), the induced Kuratowski local closure operator
(`PaperLib.TopologicalSpace.localClosure`), and the ideal topology
`PaperLib.TopologicalSpace.idealTopology` ($\tau^*(\mathcal{I})$) built directly on
`TopologicalSpace.cechClosureTopology`:

1. **Countable and finite ideals (`countable`, `finite`)**: defines the ideals of countable and
   finite subsets of an arbitrary type $X$ and characterizes properness of
   `PaperLib.Order.Ideal.countable X` by uncountability of $X$.
2. **Local function (`localFunction`)**: defines
   $A^*_{(\tau, \mathcal{I})} = \{x \in X \mid \forall U \in \tau(x),\, A \cap U \notin
   \mathcal{I}\}$ and proves monotonicity, ideal antitonicity, $\tau$-closedness, inclusion in
   $\overline{A}$, $(A^*)^* \subseteq A^*$, finite-union additivity, ideal invariance
   $(A \cup K)^* = A^* = (A \setminus K)^*$, principal-ideal evaluation
   $A^*_{(\tau, \mathcal{I}_S)} = \overline{A \setminus S}$, and extremal evaluations at $\bot$
   and $\top$.
3. **Local closure and ideal topology (`localClosure`, `idealTopology`)**: proves that
   $\mathrm{Cl}^*(A) = A \cup A^*$ is a Kuratowski closure operator
   (`PaperLib.TopologicalSpace.isKuratowskiClosureOp_localClosure`), constructs
   $\tau^*(\mathcal{I})$ via `cechClosureTopology`, characterizes open/closed sets and closure in
   $\tau^*(\mathcal{I})$, proves refinement $\tau^*(\mathcal{I}) \le \tau$ ($\tau \subseteq
   \tau^*(\mathcal{I})$), ideal antitonicity, and $\{U \setminus K\}$ neighborhood openness.
4. **Non-vacuity and separation witnesses**: exhibits $\mathbb{R} \setminus \mathbb{Q} \in
   \tau^*(\mathrm{Count}) \setminus \tau_{\mathrm{Eucl}}$ and $\{0\} \notin \tau^*(\mathrm{Count})$
   on Euclidean $\mathbb{R}$, as well as the finite-ideal witness $A^* \neq (A^*)^*$ on
   $\{(n + 1)^{-1} \mid n \in \mathbb{N}\} \subseteq \mathbb{R}$.

## Main declarations

- `PaperLib.Order.Ideal.countable`, `PaperLib.Order.Ideal.countable_def`,
  `PaperLib.Order.Ideal.mem_countable`, `PaperLib.Order.Ideal.finite`,
  `PaperLib.Order.Ideal.finite_def`, `PaperLib.Order.Ideal.mem_finite`,
  `PaperLib.Order.Ideal.isProper_countable_iff`, `PaperLib.Order.Ideal.countable_eq_top_iff`.
- `PaperLib.TopologicalSpace.localFunction`, `PaperLib.TopologicalSpace.localFunction_def`,
  `PaperLib.TopologicalSpace.mem_localFunction_iff`,
  `PaperLib.TopologicalSpace.localFunction_mono`,
  `PaperLib.TopologicalSpace.localFunction_antitone_ideal`,
  `PaperLib.TopologicalSpace.localFunction_empty`,
  `PaperLib.TopologicalSpace.isClosed_localFunction`,
  `PaperLib.TopologicalSpace.closure_localFunction_eq`,
  `PaperLib.TopologicalSpace.localFunction_subset_closure`,
  `PaperLib.TopologicalSpace.localFunction_localFunction_subset`,
  `PaperLib.TopologicalSpace.localFunction_union`,
  `PaperLib.TopologicalSpace.localFunction_union_of_mem`,
  `PaperLib.TopologicalSpace.localFunction_sdiff_of_mem`,
  `PaperLib.TopologicalSpace.localFunction_mem_eq_empty`,
  `PaperLib.TopologicalSpace.localFunction_principal`,
  `PaperLib.TopologicalSpace.localFunction_bot`,
  `PaperLib.TopologicalSpace.localFunction_top`.
- `PaperLib.TopologicalSpace.localClosure`, `PaperLib.TopologicalSpace.localClosure_def`,
  `PaperLib.TopologicalSpace.mem_localClosure_iff`,
  `PaperLib.TopologicalSpace.isKuratowskiClosureOp_localClosure`,
  `PaperLib.TopologicalSpace.idealTopology`, `PaperLib.TopologicalSpace.idealTopology_def`,
  `PaperLib.TopologicalSpace.isOpen_idealTopology_iff`,
  `PaperLib.TopologicalSpace.isClosed_idealTopology_iff`,
  `PaperLib.TopologicalSpace.closure_idealTopology_eq`,
  `PaperLib.TopologicalSpace.idealTopology_le`,
  `PaperLib.TopologicalSpace.IsOpen.isOpen_idealTopology`,
  `PaperLib.TopologicalSpace.idealTopology_antitone`,
  `PaperLib.TopologicalSpace.idealTopology_bot`,
  `PaperLib.TopologicalSpace.idealTopology_top`.
- `PaperLib.TopologicalSpace.isOpen_idealTopology_countable_compl_rat_real`,
  `PaperLib.TopologicalSpace.not_isOpen_compl_rat_real`,
  `PaperLib.TopologicalSpace.not_isOpen_idealTopology_countable_singleton_zero_real`,
  `PaperLib.TopologicalSpace.idealTopology_countable_lt_real`,
  `PaperLib.TopologicalSpace.exists_nontrivial_localFunction_strict_idem`.

## References

- K. Kuratowski, *Topology. Vol. I*, Academic Press, New York, 1966.
- R. Vaidyanathaswamy, *The localisation theory in set-topology*, Proc. Indian Acad. Sci.
  Sect. A **20** (1944), 51–61, `doi:10.1007/bf03048958`.
- D. Janković and T. R. Hamlett, *New Topologies from Old via Ideals*, Amer. Math. Monthly
  **97** (1990), no. 4, 295–310, `doi:10.2307/2324512`.
* Aleksandar Pavlović, *Relations between several topologies obtained by the ideal of countable
  sets*, arXiv:2412.20624 (2024) (source licensed under CC BY 4.0).
-/

public section

open Set

namespace PaperLib

namespace Order.Ideal

section CountableAndFiniteIdeals

variable {X : Type*}

/-- The ideal `PaperLib.Order.Ideal.countable X` consisting of all countable subsets of `X`. -/
def countable (X : Type*) : _root_.Order.Ideal (Set X) where
  toLowerSet := ⟨{A : Set X | A.Countable}, fun _ _ hBA hA ↦ hA.mono hBA⟩
  nonempty' := ⟨∅, Set.countable_empty⟩
  directed' _ hA _ hB := ⟨_ ∪ _, hA.union hB, Set.subset_union_left, Set.subset_union_right⟩

/-- Definitional equality unfolding `PaperLib.Order.Ideal.countable`. -/
lemma countable_def (X : Type*) :
    (countable X : Set (Set X)) = {A : Set X | A.Countable} := by
  rfl

/-- Membership characterization for `PaperLib.Order.Ideal.countable`. -/
@[simp, grind =]
lemma mem_countable {A : Set X} : A ∈ countable X ↔ A.Countable :=
  Iff.rfl

/-- The ideal `PaperLib.Order.Ideal.finite X` consisting of all finite subsets of `X`. -/
def finite (X : Type*) : _root_.Order.Ideal (Set X) where
  toLowerSet := ⟨{A : Set X | A.Finite}, fun _ _ hBA hA ↦ hA.subset hBA⟩
  nonempty' := ⟨∅, Set.finite_empty⟩
  directed' _ hA _ hB := ⟨_ ∪ _, hA.union hB, Set.subset_union_left, Set.subset_union_right⟩

/-- Definitional equality unfolding `PaperLib.Order.Ideal.finite`. -/
lemma finite_def (X : Type*) :
    (finite X : Set (Set X)) = {A : Set X | A.Finite} := by
  rfl

/-- Membership characterization for `PaperLib.Order.Ideal.finite`. -/
@[simp, grind =]
lemma mem_finite {A : Set X} : A ∈ finite X ↔ A.Finite :=
  Iff.rfl

/-- The countable ideal on `X` is proper if and only if `X` is uncountable. -/
theorem isProper_countable_iff : (countable X).IsProper ↔ Uncountable X := by
  rw [_root_.Order.Ideal.isProper_iff_top_notMem, Set.top_eq_univ, mem_countable,
    Set.countable_univ_iff, not_countable_iff]

/-- The countable ideal on `X` equals `⊤` if and only if `X` is countable. -/
theorem countable_eq_top_iff : countable X = ⊤ ↔ Countable X := by
  rw [← not_iff_not, ← ne_eq, ← _root_.Order.Ideal.isProper_iff_ne_top,
    isProper_countable_iff, not_countable_iff]

end CountableAndFiniteIdeals

end Order.Ideal

namespace TopologicalSpace

section LocalFunction

variable {X : Type*} [_root_.TopologicalSpace X]

/-- The Kuratowski–Vaidyanathaswamy **local function** $A^*_{(\tau, \mathcal{I})}$ of a subset
$A \subseteq X$ with respect to an ideal $\mathcal{I}$ on $X$: the set of points $x \in X$ such that
$A \cap U \notin \mathcal{I}$ for every open neighborhood $U$ of $x$. -/
def localFunction (I : _root_.Order.Ideal (Set X)) (A : Set X) : Set X :=
  {x : X | ∀ U : Set X, IsOpen U → x ∈ U → A ∩ U ∉ I}

/-- Definitional equality unfolding `PaperLib.TopologicalSpace.localFunction`. -/
lemma localFunction_def (I : _root_.Order.Ideal (Set X)) (A : Set X) :
    localFunction I A = {x : X | ∀ U : Set X, IsOpen U → x ∈ U → A ∩ U ∉ I} := by
  rfl

/-- Membership characterization of `PaperLib.TopologicalSpace.localFunction`. -/
@[grind =]
lemma mem_localFunction_iff {I : _root_.Order.Ideal (Set X)} {A : Set X} {x : X} :
    x ∈ localFunction I A ↔ ∀ U : Set X, IsOpen U → x ∈ U → A ∩ U ∉ I :=
  Iff.rfl

/-- Negated membership characterization of `PaperLib.TopologicalSpace.localFunction`. -/
lemma notMem_localFunction_iff {I : _root_.Order.Ideal (Set X)} {A : Set X} {x : X} :
    x ∉ localFunction I A ↔ ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ A ∩ U ∈ I := by
  simp only [mem_localFunction_iff, not_forall, not_not, exists_prop]

/-- The local function of the empty set is empty for every ideal $\mathcal{I}$. -/
@[simp]
theorem localFunction_empty (I : _root_.Order.Ideal (Set X)) :
    localFunction I (∅ : Set X) = ∅ := by
  ext x
  simp only [mem_localFunction_iff, Set.empty_inter, Set.mem_empty_iff_false, iff_false,
    not_forall, not_not]
  exact ⟨Set.univ, isOpen_univ, trivial, by simpa using I.bot_mem⟩

/-- Monotonicity of `PaperLib.TopologicalSpace.localFunction` in the subset argument. -/
theorem localFunction_mono (I : _root_.Order.Ideal (Set X)) {A B : Set X} (hAB : A ⊆ B) :
    localFunction I A ⊆ localFunction I B := by
  intro x hx U hU hxU hBUI
  exact hx U hU hxU (I.lower (Set.inter_subset_inter_left U hAB) hBUI)

/-- Antitonicity of `PaperLib.TopologicalSpace.localFunction` in the ideal argument: enlarging the
ideal shrinks the local function. -/
theorem localFunction_antitone_ideal {I J : _root_.Order.Ideal (Set X)} (hIJ : I ≤ J)
    (A : Set X) : localFunction J A ⊆ localFunction I A :=
  fun _ hx U hU hxU hAUI ↦ hx U hU hxU (hIJ hAUI)

/-- For every ideal $\mathcal{I}$ and subset $A \subseteq X$, `localFunction I A` is closed. -/
theorem isClosed_localFunction (I : _root_.Order.Ideal (Set X)) (A : Set X) :
    IsClosed (localFunction I A) := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro x hx
  rcases notMem_localFunction_iff.mp hx with ⟨U, hU, hxU, hAU⟩
  exact ⟨U, fun y hyU hyLF ↦ hyLF U hU hyU hAU, hU, hxU⟩

/-- The closure of `localFunction I A` equals `localFunction I A`. -/
@[simp]
theorem closure_localFunction_eq (I : _root_.Order.Ideal (Set X)) (A : Set X) :
    closure (localFunction I A) = localFunction I A :=
  (isClosed_localFunction I A).closure_eq

/-- For every ideal $\mathcal{I}$ and subset $A \subseteq X$, $A^*_{(\tau, \mathcal{I})} \subseteq
\overline{A}$. -/
theorem localFunction_subset_closure (I : _root_.Order.Ideal (Set X)) (A : Set X) :
    localFunction I A ⊆ closure A := by
  intro x hx
  rw [mem_closure_iff]
  intro U hU hxU
  by_contra h_empty
  rw [Set.not_nonempty_iff_eq_empty, Set.inter_comm] at h_empty
  have hmem : A ∩ U ∈ I := by
    rw [h_empty]
    exact I.bot_mem
  exact hx U hU hxU hmem

/-- Idempotence-direction inclusion $(A^*)^* \subseteq A^*$ for
`PaperLib.TopologicalSpace.localFunction`. -/
theorem localFunction_localFunction_subset (I : _root_.Order.Ideal (Set X)) (A : Set X) :
    localFunction I (localFunction I A) ⊆ localFunction I A :=
  (localFunction_subset_closure I (localFunction I A)).trans_eq (closure_localFunction_eq I A)

/-- Finite-union additivity of the local function: $(A \cup B)^* = A^* \cup B^*$. -/
@[simp]
theorem localFunction_union (I : _root_.Order.Ideal (Set X)) (A B : Set X) :
    localFunction I (A ∪ B) = localFunction I A ∪ localFunction I B := by
  refine Set.Subset.antisymm ?_
    (Set.union_subset (localFunction_mono I Set.subset_union_left)
      (localFunction_mono I Set.subset_union_right))
  intro x hx
  by_contra hnot
  rw [Set.mem_union, not_or] at hnot
  rcases notMem_localFunction_iff.mp hnot.1 with ⟨U, hU, hxU, hAU⟩
  rcases notMem_localFunction_iff.mp hnot.2 with ⟨V, hV, hxV, hBV⟩
  have hW : ((A ∪ B) ∩ (U ∩ V)) ∈ I := by
    have hsub : (A ∪ B) ∩ (U ∩ V) ⊆ (A ∩ U) ∪ (B ∩ V) := by
      rintro y ⟨hyA | hyB, hyU, hyV⟩
      · exact Or.inl ⟨hyA, hyU⟩
      · exact Or.inr ⟨hyB, hyV⟩
    exact I.lower hsub (I.sup_mem hAU hBV)
  exact hx (U ∩ V) (hU.inter hV) ⟨hxU, hxV⟩ hW

/-- Intersection upper bound $(A \cap B)^* \subseteq A^* \cap B^*$. -/
theorem localFunction_inter_subset (I : _root_.Order.Ideal (Set X)) (A B : Set X) :
    localFunction I (A ∩ B) ⊆ localFunction I A ∩ localFunction I B :=
  Set.subset_inter (localFunction_mono I Set.inter_subset_left)
    (localFunction_mono I Set.inter_subset_right)

/-- Difference lower bound $A^* \setminus B^* \subseteq (A \setminus B)^*$. -/
theorem localFunction_sdiff_subset (I : _root_.Order.Ideal (Set X)) (A B : Set X) :
    localFunction I A \ localFunction I B ⊆ localFunction I (A \ B) := by
  intro x ⟨hxA, hxB⟩
  have hsub : A ⊆ (A \ B) ∪ B := Set.subset_sdiff_union A B
  have hmem : x ∈ localFunction I ((A \ B) ∪ B) := localFunction_mono I hsub hxA
  rw [localFunction_union] at hmem
  exact hmem.resolve_right hxB

/-- Every set $K \in \mathcal{I}$ has empty local function: $K^* = \emptyset$. -/
theorem localFunction_mem_eq_empty {I : _root_.Order.Ideal (Set X)} {K : Set X} (hK : K ∈ I) :
    localFunction I K = ∅ := by
  ext x
  simp only [mem_localFunction_iff, Set.mem_empty_iff_false, iff_false, not_forall, not_not]
  exact ⟨Set.univ, isOpen_univ, trivial, I.lower Set.inter_subset_left hK⟩

/-- Adding an ideal member leaves the local function unchanged: $(A \cup K)^* = A^*$. -/
theorem localFunction_union_of_mem {I : _root_.Order.Ideal (Set X)} (A : Set X) {K : Set X}
    (hK : K ∈ I) : localFunction I (A ∪ K) = localFunction I A := by
  rw [localFunction_union, localFunction_mem_eq_empty hK, Set.union_empty]

/-- Subtracting an ideal member leaves the local function unchanged: $(A \setminus K)^* = A^*$. -/
theorem localFunction_sdiff_of_mem {I : _root_.Order.Ideal (Set X)} (A : Set X) {K : Set X}
    (hK : K ∈ I) : localFunction I (A \ K) = localFunction I A := by
  refine Set.Subset.antisymm (localFunction_mono I Set.sdiff_subset) ?_
  calc
    localFunction I A ⊆ localFunction I ((A \ K) ∪ K) :=
      localFunction_mono I (Set.subset_sdiff_union A K)
    _ = localFunction I (A \ K) := localFunction_union_of_mem (A \ K) hK

/-- For any principal ideal $\mathcal{I}_S$,
$A^*_{(\tau, \mathcal{I}_S)} = \overline{A \setminus S}$. -/
theorem localFunction_principal (S A : Set X) :
    localFunction (_root_.Order.Ideal.principal S) A = closure (A \ S) := by
  ext x
  simp only [mem_localFunction_iff, _root_.Order.Ideal.mem_principal, mem_closure_iff]
  constructor
  · intro hx U hU hxU
    by_contra h_empty
    rw [Set.not_nonempty_iff_eq_empty] at h_empty
    refine hx U hU hxU fun y hy ↦ ?_
    by_contra hyS
    exact Set.eq_empty_iff_forall_notMem.mp h_empty y ⟨hy.2, hy.1, hyS⟩
  · intro hx U hU hxU hsub
    obtain ⟨y, hyU, hyA, hyS⟩ := hx U hU hxU
    exact hyS (hsub ⟨hyA, hyU⟩)

/-- For the bottom ideal $\bot = \{\emptyset\}$, `localFunction ⊥ A = closure A`. -/
@[simp]
theorem localFunction_bot (A : Set X) :
    localFunction (⊥ : _root_.Order.Ideal (Set X)) A = closure A := by
  rw [← _root_.Order.Ideal.principal_bot, Set.bot_eq_empty, localFunction_principal,
    Set.sdiff_empty]

/-- For the top ideal $\top = \mathcal{P}(X)$, `localFunction ⊤ A = ∅`. -/
@[simp]
theorem localFunction_top (A : Set X) :
    localFunction (⊤ : _root_.Order.Ideal (Set X)) A = ∅ :=
  localFunction_mem_eq_empty trivial

end LocalFunction

section IdealTopology

variable {X : Type*} [t : _root_.TopologicalSpace X]

/-- The **local closure operator** $\mathrm{Cl}^*_{(\tau, \mathcal{I})}(A) := A \cup
A^*_{(\tau, \mathcal{I})}$ on an ideal topological space. -/
def localClosure (I : _root_.Order.Ideal (Set X)) (A : Set X) : Set X :=
  A ∪ localFunction I A

/-- Definitional equality unfolding `PaperLib.TopologicalSpace.localClosure`. -/
lemma localClosure_def (I : _root_.Order.Ideal (Set X)) (A : Set X) :
    localClosure I A = A ∪ localFunction I A := by
  rfl

/-- Membership characterization of `PaperLib.TopologicalSpace.localClosure`. -/
@[simp, grind =]
lemma mem_localClosure_iff {I : _root_.Order.Ideal (Set X)} {A : Set X} {x : X} :
    x ∈ localClosure I A ↔ x ∈ A ∨ x ∈ localFunction I A :=
  Iff.rfl

/-- The local closure operator `PaperLib.TopologicalSpace.localClosure I` is a Kuratowski closure
operator on `X`. -/
theorem isKuratowskiClosureOp_localClosure (I : _root_.Order.Ideal (Set X)) :
    _root_.TopologicalSpace.IsKuratowskiClosureOp (localClosure I) := by
  refine ⟨⟨?_, fun A ↦ Set.subset_union_left, fun A B ↦ ?_⟩, fun A ↦ ?_⟩
  · simp [localClosure]
  · ext x
    simp only [localClosure, localFunction_union, Set.mem_union]
    tauto
  · refine Set.Subset.antisymm ?_ Set.subset_union_left
    simp only [localClosure, localFunction_union, Set.union_subset_iff]
    refine ⟨⟨Set.subset_union_left, Set.subset_union_right⟩,
      Set.subset_union_right, (localFunction_localFunction_subset I A).trans Set.subset_union_right⟩

/-- The **ideal topology** $\tau^*(\mathcal{I})$ on an ideal topological space $(X, \tau,
\mathcal{I})$, generated by the Kuratowski closure operator `localClosure I`. -/
@[instance_reducible]
def idealTopology (I : _root_.Order.Ideal (Set X)) : _root_.TopologicalSpace X :=
  _root_.TopologicalSpace.cechClosureTopology (localClosure I)
    (isKuratowskiClosureOp_localClosure I).isCechClosureOp

/-- Definitional equality unfolding `PaperLib.TopologicalSpace.idealTopology`. -/
lemma idealTopology_def (I : _root_.Order.Ideal (Set X)) :
    idealTopology I =
      _root_.TopologicalSpace.cechClosureTopology (localClosure I)
        (isKuratowskiClosureOp_localClosure I).isCechClosureOp := by
  rfl

/-- A subset $U \subseteq X$ is open in `idealTopology I` if and only if
$(X \setminus U)^* \subseteq X \setminus U$. -/
theorem isOpen_idealTopology_iff {I : _root_.Order.Ideal (Set X)} {U : Set X} :
    @IsOpen X (idealTopology I) U ↔ localFunction I Uᶜ ⊆ Uᶜ := by
  rw [idealTopology, _root_.TopologicalSpace.isOpen_cechClosureTopology_iff, localClosure_def]
  exact ⟨fun h ↦ Set.subset_union_right.trans h.subset,
    fun h ↦ Set.Subset.antisymm (Set.union_subset Set.Subset.rfl h) Set.subset_union_left⟩

/-- A subset $F \subseteq X$ is closed in `idealTopology I` if and only if
$F^* \subseteq F$. -/
theorem isClosed_idealTopology_iff {I : _root_.Order.Ideal (Set X)} {F : Set X} :
    @IsClosed X (idealTopology I) F ↔ localFunction I F ⊆ F := by
  let _ : _root_.TopologicalSpace X := idealTopology I
  rw [← isOpen_compl_iff, @isOpen_idealTopology_iff X t I Fᶜ, compl_compl]

/-- Topological closure in `idealTopology I` coincides with `localClosure I`. -/
theorem closure_idealTopology_eq (I : _root_.Order.Ideal (Set X)) (A : Set X) :
    @closure X (idealTopology I) A = localClosure I A :=
  _root_.TopologicalSpace.closure_cechClosureTopology_eq (isKuratowskiClosureOp_localClosure I) A

/-- Every set of the form $U \setminus K$ with $U$ open in $\tau$ and $K \in \mathcal{I}$ is open
in `idealTopology I`. -/
theorem isOpen_idealTopology_sdiff_of_mem {I : _root_.Order.Ideal (Set X)} {U K : Set X}
    (hU : IsOpen U) (hK : K ∈ I) : @IsOpen X (idealTopology I) (U \ K) := by
  rw [isOpen_idealTopology_iff, Set.sdiff_eq, Set.compl_inter, compl_compl,
    localFunction_union_of_mem Uᶜ hK]
  exact (localFunction_subset_closure I Uᶜ).trans
    ((isClosed_compl_iff.mpr hU).closure_eq.le.trans Set.subset_union_left)

/-- The ideal topology $\tau^*(\mathcal{I})$ is finer than $\tau$ (`idealTopology I ≤ t`, i.e.
every $\tau$-open set is $\tau^*(\mathcal{I})$-open). -/
theorem idealTopology_le (I : _root_.Order.Ideal (Set X)) : idealTopology I ≤ t := by
  intro U hU
  simpa using isOpen_idealTopology_sdiff_of_mem hU I.bot_mem

/-- Every $\tau$-open subset of $X$ is open in `idealTopology I`. -/
theorem IsOpen.isOpen_idealTopology {I : _root_.Order.Ideal (Set X)} {U : Set X} (hU : IsOpen U) :
    @IsOpen X (idealTopology I) U :=
  idealTopology_le I U hU

/-- Monotonicity of ideal topology refinement: if $\mathcal{I} \subseteq \mathcal{J}$, then
every $\tau^*(\mathcal{I})$-open set is $\tau^*(\mathcal{J})$-open (`idealTopology J ≤
idealTopology I`). -/
theorem idealTopology_antitone {I J : _root_.Order.Ideal (Set X)} (hIJ : I ≤ J) :
    idealTopology J ≤ idealTopology I :=
  _root_.TopologicalSpace.cechClosureTopology_mono _ _ fun _ ↦
    Set.union_subset_union_right _ (localFunction_antitone_ideal hIJ _)

/-- Every member $K \in \mathcal{I}$ is closed in `idealTopology I`. -/
theorem isClosed_idealTopology_of_mem {I : _root_.Order.Ideal (Set X)} {K : Set X} (hK : K ∈ I) :
    @IsClosed X (idealTopology I) K := by
  rw [isClosed_idealTopology_iff, localFunction_mem_eq_empty hK]
  exact Set.empty_subset K

/-- For the bottom ideal $\bot = \{\emptyset\}$, `idealTopology ⊥` coincides with the original
topology. -/
@[simp]
theorem idealTopology_bot : idealTopology (⊥ : _root_.Order.Ideal (Set X)) = t := by
  refine le_antisymm (idealTopology_le ⊥) fun U hU ↦ ?_
  rw [isOpen_idealTopology_iff] at hU
  rw [← isClosed_compl_iff, ← closure_eq_iff_isClosed]
  exact Set.Subset.antisymm (by rwa [← localFunction_bot]) subset_closure

/-- For the top ideal $\top = \mathcal{P}(X)$, `idealTopology ⊤` is the discrete topology `⊥`. -/
@[simp]
theorem idealTopology_top : idealTopology (⊤ : _root_.Order.Ideal (Set X)) = ⊥ := by
  rw [eq_bot_iff]
  intro U _
  rw [isOpen_idealTopology_iff, localFunction_top]
  exact Set.empty_subset _

end IdealTopology

section Witnesses

/-- In Euclidean $\mathbb{R}$ equipped with the countable ideal `PaperLib.Order.Ideal.countable ℝ`,
the irrational set $(\mathrm{range}(\mathbb{Q} \to \mathbb{R}))^c$ is open in
`idealTopology (Order.Ideal.countable ℝ)`. -/
theorem isOpen_idealTopology_countable_compl_rat_real :
    @IsOpen ℝ (idealTopology (Order.Ideal.countable ℝ))
      (Set.range ((↑) : ℚ → ℝ))ᶜ := by
  have h := isOpen_idealTopology_sdiff_of_mem isOpen_univ
    (Order.Ideal.mem_countable.mpr (Set.countable_range ((↑) : ℚ → ℝ)))
  rwa [← Set.compl_eq_univ_sdiff] at h

/-- The complement of the rationals in $\mathbb{R}$ is not open in the Euclidean topology. -/
theorem not_isOpen_compl_rat_real : ¬ IsOpen ((Set.range ((↑) : ℚ → ℝ))ᶜ) := by
  intro hopen
  obtain ⟨x, hx, _⟩ := exists_irrational_btwn (show (0 : ℝ) < 1 by norm_num)
  have hd : Dense (Set.range ((↑) : ℚ → ℝ)) := Rat.denseRange_cast
  obtain ⟨y, hyU, hyQ⟩ := hd.inter_open_nonempty _ hopen ⟨x, hx⟩
  exact hyU hyQ

/-- On $\mathbb{R}$, `idealTopology (Order.Ideal.countable ℝ)` is strictly finer than the
Euclidean topology. -/
theorem idealTopology_countable_lt_real :
    idealTopology (Order.Ideal.countable ℝ) < (inferInstance : _root_.TopologicalSpace ℝ) := by
  refine lt_of_le_of_ne (idealTopology_le _) fun heq ↦ not_isOpen_compl_rat_real ?_
  have hopen := isOpen_idealTopology_countable_compl_rat_real
  rw [heq] at hopen
  exact hopen

/-- In Euclidean $\mathbb{R}$ with `PaperLib.Order.Ideal.countable ℝ`, the singleton $\{0\}$ is not
open in `idealTopology (Order.Ideal.countable ℝ)`. -/
theorem not_isOpen_idealTopology_countable_singleton_zero_real :
    ¬ @IsOpen ℝ (idealTopology (Order.Ideal.countable ℝ)) ({0} : Set ℝ) := by
  intro hopen
  rw [isOpen_idealTopology_iff] at hopen
  have hmem : (0 : ℝ) ∈ localFunction (Order.Ideal.countable ℝ) ({0} : Set ℝ)ᶜ := by
    intro U hU hxU hcount
    rw [Order.Ideal.mem_countable] at hcount
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU 0 hxU
    have hsub : Set.Ioo (0 : ℝ) ε ⊆ ({0} : Set ℝ)ᶜ ∩ U := by
      intro y hy
      refine ⟨ne_of_gt hy.1, hball ?_⟩
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hy.1]
      exact hy.2
    have hIoo_count : (Set.Ioo (0 : ℝ) ε).Countable := hcount.mono hsub
    exact (Cardinal.Real.Ioo_countable_iff.mp hIoo_count).not_gt hε
  exact hopen hmem rfl

/-- In Euclidean $\mathbb{R}$ with the finite ideal `PaperLib.Order.Ideal.finite ℝ`, the set
$\{(n + 1)^{-1} \mid n \in \mathbb{N}\}$ satisfies $(A^*)^* = \emptyset \subsetneq \{0\} = A^*$. -/
theorem exists_nontrivial_localFunction_strict_idem :
    ∃ (X : Type) (_ : Nontrivial X) (_ : _root_.TopologicalSpace X)
      (I : _root_.Order.Ideal (Set X)) (A : Set X),
      localFunction I (localFunction I A) ⊂ localFunction I A := by
  let I : _root_.Order.Ideal (Set ℝ) := Order.Ideal.finite ℝ
  let f : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  let A : Set ℝ := Set.range f
  have h0_mem : (0 : ℝ) ∈ localFunction I A := by
    intro U hU h0U hfin
    rw [Order.Ideal.mem_finite] at hfin
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU 0 h0U
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    have hf_inj : Function.Injective f := fun m n hmn ↦ by
      have h1 : (m : ℝ) + 1 = (n : ℝ) + 1 := inv_injective hmn
      exact_mod_cast add_right_cancel h1
    have hsub : f '' Set.Ici N ⊆ A ∩ U := by
      rintro y ⟨n, hn, rfl⟩
      refine ⟨⟨n, rfl⟩, hball ?_⟩
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
      have hle : ((N : ℝ) + 1) ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hn 1
      calc
        ((n : ℝ) + 1)⁻¹ ≤ ((N : ℝ) + 1)⁻¹ := inv_anti₀ (by positivity) hle
        _ = 1 / ((N : ℝ) + 1) := (one_div _).symm
        _ < ε := hN
    have hinf : (Set.Ici N).Infinite := Set.infinite_iff_exists_gt.mpr fun m ↦
      ⟨max m N + 1, le_trans (le_max_right _ _) (Nat.le_succ _),
        Nat.lt_succ_of_le (le_max_left _ _)⟩
    exact (hinf.image hf_inj.injOn).not_finite (hfin.subset hsub)
  have hsub_zero : localFunction I A ⊆ ({0} : Set ℝ) := by
    intro x hx
    by_contra hx0
    rcases lt_or_gt_of_ne hx0 with hneg | hpos
    · have hIio : A ∩ Set.Iio 0 ∈ I := by
        rw [Order.Ideal.mem_finite]
        have hem : A ∩ Set.Iio 0 = ∅ := by
          ext y
          simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_empty_iff_false, iff_false, not_and]
          rintro ⟨n, rfl⟩ hy
          have hnonneg : (0 : ℝ) ≤ f n := by positivity
          linarith
        rw [hem]
        exact Set.finite_empty
      exact hx (Set.Iio 0) isOpen_Iio hneg hIio
    · have hIoi : A ∩ Set.Ioi (x / 2) ∈ I := by
        rw [Order.Ideal.mem_finite]
        obtain ⟨M, hM⟩ := exists_nat_gt (2 / x)
        have hsub : A ∩ Set.Ioi (x / 2) ⊆ f '' (Finset.range M : Set ℕ) := by
          rintro y ⟨⟨n, rfl⟩, hy⟩
          refine ⟨n, Finset.mem_coe.mpr (Finset.mem_range.mpr ?_), rfl⟩
          have hpos_x2 : 0 < x / 2 := half_pos hpos
          have hlt_inv : (n : ℝ) + 1 < (x / 2)⁻¹ :=
            (lt_inv_comm₀ hpos_x2 (by positivity)).mp hy
          have hinv_eq : (x / 2)⁻¹ = 2 / x := by ring
          have hlt_M : (n : ℝ) < M := by linarith
          exact_mod_cast hlt_M
        exact ((Finset.finite_toSet (Finset.range M)).image f).subset hsub
      exact hx (Set.Ioi (x / 2)) isOpen_Ioi (half_lt_self hpos) hIoi
  have heq : localFunction I A = {0} :=
    Set.Subset.antisymm hsub_zero (Set.singleton_subset_iff.mpr h0_mem)
  refine ⟨ℝ, inferInstance, inferInstance, I, A, ?_⟩
  rw [heq, localFunction_mem_eq_empty (Order.Ideal.mem_finite.mpr (Set.finite_singleton (0 : ℝ)))]
  exact ⟨Set.empty_subset {0}, fun h ↦ absurd (h (Set.mem_singleton 0)) (Set.notMem_empty 0)⟩

end Witnesses

end TopologicalSpace

end PaperLib
