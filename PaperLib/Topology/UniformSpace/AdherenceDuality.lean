module

public import PaperLib.Topology.Sets.CechClosure
public import PaperLib.Topology.UniformSpace.LimitModification

/-!
# Filter Grills, Convergence Adherence, and Čech Closure Duality

This module develops Choquet filter grills (`Filter.grill`), adherence
(`FilterConvergence.adherence`), closed sets (`FilterConvergence.IsClosed`), induced closure
(`FilterConvergence.closure`), and the topological modification
(`FilterConvergence.topologicalModification`) of filter limit operators, connects them to
`TopologicalSpace.IsCechClosureOp`, `TopologicalSpace.IsKuratowskiClosureOp`, and
`TopologicalSpace.cechClosureTopology`, establishes the canonical equivalence
`FilterConvergence.pretopologicalSpaceEquivCechClosureOp` between pretopological convergence
operators and Čech closure operators, proves the equivalence of convergence-continuity and
adherence-continuity, and formalizes Dolecki–Mynard's non-idempotent pretopological adherence
witness on `Fin 3`.

## Main declarations

- `Filter.grill`, `Filter.mem_grill_iff_compl_notMem`, `Filter.mem_grill_iff_inf_principal_neBot`,
  `Filter.union_mem_grill_iff`: Choquet filter grill and complement, principal-infimum, and
  binary-union characterizations.
- `FilterConvergence.adherence`, `FilterConvergence.IsClosed`, `FilterConvergence.closure`,
  `FilterConvergence.topologicalModification`,
  `FilterConvergence.isClosed_cechClosureTopology_adherence_iff`,
  `FilterConvergence.topologicalLimit_cechClosureTopology_adherence`: induced adherence and closure
  operators, topological modification, and bridges to `TopologicalSpace.cechClosureTopology`.
- `FilterConvergence.IsAdherenceOp`, `FilterConvergence.IsContinuousAdherence`,
  `FilterConvergence.adherenceLimit`, `FilterConvergence.pretopologicalSpaceEquivCechClosureOp`,
  `FilterConvergence.isContinuousAdherence_adherence_iff`,
  `FilterConvergence.isContinuous_adherenceLimit_iff`: adherence operators, equivalence between
  pretopological spaces and `TopologicalSpace.IsCechClosureOp`, and equivalence of
  convergence-continuity and adherence-continuity.
- `FilterConvergence.directedStepAdherence`, `FilterConvergence.directedStepLimit`,
  `FilterConvergence.adherence_idem_ne_directedStepLimit`,
  `FilterConvergence.not_isKuratowskiClosureOp_adherence_directedStepLimit`: Dolecki–Mynard's
  directed-step Čech closure operator on `Fin 3` with non-idempotent pretopological adherence.
-/

@[expose] public section

section AdherenceDuality

open Filter Topology

variable {X Y : Type*}

/-- Choquet grill $\mathcal{F}^\#$ (`Filter.grill`) of a filter $\mathcal{F}$ on $X$:
$A \in \mathcal{F}^\# \iff \forall S \in \mathcal{F},\ (S \cap A).\mathrm{Nonempty}$. -/
def _root_.Filter.grill (F : Filter X) : Set (Set X) :=
  {A : Set X | ∀ S ∈ F, (S ∩ A).Nonempty}

/-- Definitional unfolding of `Filter.grill`. -/
lemma _root_.Filter.grill_def (F : Filter X) :
    F.grill = {A : Set X | ∀ S ∈ F, (S ∩ A).Nonempty} :=
  rfl

/-- Membership characterization for `Filter.grill`. -/
@[grind =]
lemma _root_.Filter.mem_grill_iff {F : Filter X} {A : Set X} :
    A ∈ F.grill ↔ ∀ S ∈ F, (S ∩ A).Nonempty :=
  Iff.rfl

/-- Upward set-inclusion closure of the filter grill $\mathcal{F}^\#$. -/
lemma _root_.Filter.grill_mono_set {F : Filter X} {A B : Set X}
    (hAB : A ⊆ B) (hA : A ∈ F.grill) : B ∈ F.grill :=
  fun S hS ↦ (hA S hS).mono (Set.inter_subset_inter_right S hAB)

/-- Antitonicity of the grill operator with respect to the filter refinement order:
if $\mathcal{F} \le \mathcal{G}$, then $\mathcal{F}^\# \subseteq \mathcal{G}^\#$. -/
lemma _root_.Filter.grill_mono_filter {F G : Filter X} (hFG : F ≤ G) :
    F.grill ⊆ G.grill :=
  fun _ hA S hS ↦ hA S (hFG hS)

/-- Complement characterization of the filter grill:
$A \in \mathcal{F}^\# \iff A^c \notin \mathcal{F}$. -/
lemma _root_.Filter.mem_grill_iff_compl_notMem {F : Filter X} {A : Set X} :
    A ∈ F.grill ↔ Aᶜ ∉ F := by
  refine ⟨fun h hAc ↦ ?_, fun h S hS ↦ by_contra fun hEmpty ↦ h (Filter.mem_of_superset hS
    fun x hxS hxA ↦ hEmpty ⟨x, hxS, hxA⟩)⟩
  rcases h Aᶜ hAc with ⟨x, hxAc, hxA⟩
  exact hxAc hxA

/-- Principal-infimum characterization of the filter grill:
$A \in \mathcal{F}^\# \iff (\mathcal{F} \sqcap \mathcal{P}(A)).\mathrm{NeBot}$. -/
lemma _root_.Filter.mem_grill_iff_inf_principal_neBot {F : Filter X} {A : Set X} :
    A ∈ F.grill ↔ (F ⊓ 𝓟 A).NeBot :=
  Filter.inf_principal_neBot_iff.symm

/-- Binary union primality of the filter grill:
$U \cup V \in \mathcal{F}^\# \iff U \in \mathcal{F}^\# \lor V \in \mathcal{F}^\#$. -/
lemma _root_.Filter.union_mem_grill_iff {F : Filter X} {U V : Set X} :
    U ∪ V ∈ F.grill ↔ U ∈ F.grill ∨ V ∈ F.grill := by
  simp only [Filter.mem_grill_iff_compl_notMem, Set.compl_union, Filter.inter_mem_iff, not_and_or]

namespace FilterConvergence

/-- Adherence operator $\mathrm{adh}_L$ (`FilterConvergence.adherence`) induced by a filter limit
operator $L$ on $X$. -/
def adherence (L : Filter X → Set X) (A : Set X) : Set X :=
  {x : X | ∃ F : Filter X, A ∈ F.grill ∧ x ∈ L F}

/-- Definitional unfolding of `FilterConvergence.adherence`. -/
lemma adherence_def (L : Filter X → Set X) (A : Set X) :
    adherence L A = {x : X | ∃ F : Filter X, A ∈ F.grill ∧ x ∈ L F} :=
  rfl

/-- Membership characterization for `FilterConvergence.adherence`. -/
@[grind =]
lemma mem_adherence_iff {L : Filter X → Set X} {A : Set X} {x : X} :
    x ∈ adherence L A ↔ ∃ F : Filter X, A ∈ F.grill ∧ x ∈ L F :=
  Iff.rfl

/-- A subset $A \subseteq X$ is closed under $L$ (`FilterConvergence.IsClosed`) if
$A \in \mathcal{F}^\# \implies L(\mathcal{F}) \subseteq A$ for every filter $\mathcal{F}$ on $X$. -/
def IsClosed (L : Filter X → Set X) (A : Set X) : Prop :=
  ∀ ⦃F : Filter X⦄, A ∈ F.grill → L F ⊆ A

/-- Unfolding characterization of `FilterConvergence.IsClosed`. -/
@[grind =]
lemma isClosed_iff {L : Filter X → Set X} {A : Set X} :
    IsClosed L A ↔ ∀ ⦃F : Filter X⦄, A ∈ F.grill → L F ⊆ A :=
  Iff.rfl

/-- A subset $A \subseteq X$ is closed under $L$ if and only if $\mathrm{adh}_L(A) \subseteq A$. -/
lemma isClosed_iff_adherence_subset {L : Filter X → Set X} {A : Set X} :
    IsClosed L A ↔ adherence L A ⊆ A :=
  ⟨fun h _ ⟨_, hAF, hx⟩ ↦ h hAF hx, fun h _ hAF _ hx ↦ h ⟨_, hAF, hx⟩⟩

/-- Arbitrary intersections of $L$-closed subsets are $L$-closed. -/
lemma isClosed_sInter {L : Filter X → Set X} {𝒮 : Set (Set X)}
    (h𝒮 : ∀ B ∈ 𝒮, IsClosed L B) : IsClosed L (⋂₀ 𝒮) :=
  fun _ hF _ hx ↦ Set.mem_sInter.mpr fun B hB ↦
    h𝒮 B hB (Filter.grill_mono_set (Set.sInter_subset_of_mem hB) hF) hx

/-- Induced closure operator $\mathrm{cl}_L$ (`FilterConvergence.closure`) of a filter limit
operator $L$ on $X$. -/
def closure (L : Filter X → Set X) (A : Set X) : Set X :=
  ⋂₀ {B : Set X | IsClosed L B ∧ A ⊆ B}

/-- Definitional unfolding of `FilterConvergence.closure`. -/
lemma closure_def (L : Filter X → Set X) (A : Set X) :
    closure L A = ⋂₀ {B : Set X | IsClosed L B ∧ A ⊆ B} :=
  rfl

/-- Membership characterization for `FilterConvergence.closure`. -/
@[grind =]
lemma mem_closure_iff {L : Filter X → Set X} {A : Set X} {x : X} :
    x ∈ closure L A ↔ ∀ B : Set X, IsClosed L B → A ⊆ B → x ∈ B := by
  simp [closure]

/-- Every subset $A \subseteq X$ is contained in `FilterConvergence.closure` of $A$. -/
lemma subset_closure (L : Filter X → Set X) (A : Set X) : A ⊆ closure L A :=
  fun _ hx ↦ mem_closure_iff.mpr fun _ _ hAB ↦ hAB hx

/-- For every subset $A \subseteq X$, `FilterConvergence.closure` of $A$ is closed under $L$. -/
lemma isClosed_closure (L : Filter X → Set X) (A : Set X) :
    IsClosed L (closure L A) :=
  isClosed_sInter fun _ hB ↦ hB.1

/-- Minimality of `FilterConvergence.closure` among $L$-closed supersets of $A$. -/
lemma closure_minimal {L : Filter X → Set X} {A B : Set X}
    (hB : IsClosed L B) (hAB : A ⊆ B) : closure L A ⊆ B :=
  Set.sInter_subset_of_mem ⟨hB, hAB⟩

/-- Idempotence of the induced closure operator `FilterConvergence.closure`. -/
@[simp, grind =]
lemma closure_idem (L : Filter X → Set X) (A : Set X) :
    closure L (closure L A) = closure L A :=
  Set.Subset.antisymm (closure_minimal (isClosed_closure L A) Set.Subset.rfl)
    (subset_closure L (closure L A))

/-- Topological modification $M_{\mathrm{top}}(L)$ (`FilterConvergence.topologicalModification`) of
a filter limit operator $L$ on $X$. -/
def topologicalModification (L : Filter X → Set X) (F : Filter X) : Set X :=
  {x : X | ∀ A : Set X, A ∈ F.grill → IsClosed L A → x ∈ A}

/-- Definitional unfolding of `FilterConvergence.topologicalModification`. -/
lemma topologicalModification_def (L : Filter X → Set X) (F : Filter X) :
    topologicalModification L F = {x : X | ∀ A : Set X, A ∈ F.grill → IsClosed L A → x ∈ A} :=
  rfl

/-- Membership characterization for `FilterConvergence.topologicalModification`. -/
@[grind =]
lemma mem_topologicalModification_iff {L : Filter X → Set X} {F : Filter X} {x : X} :
    x ∈ topologicalModification L F ↔ ∀ A : Set X, A ∈ F.grill → IsClosed L A → x ∈ A :=
  Iff.rfl

/-- Every filter limit operator $L$ is finer than `FilterConvergence.topologicalModification` of
$L$. -/
lemma isFiner_topologicalModification (L : Filter X → Set X) :
    IsFiner L (topologicalModification L) :=
  fun _ _ hx _ hAF hAclosed ↦ hAclosed hAF hx

/-- Closed subsets under `FilterConvergence.topologicalModification` coincide with closed subsets
under $L$. -/
lemma isClosed_topologicalModification_iff {L : Filter X → Set X} {A : Set X} :
    IsClosed (topologicalModification L) A ↔ IsClosed L A :=
  ⟨fun h F hAF _ hx ↦ h hAF (isFiner_topologicalModification L F hx),
    fun h _ hAF _ hx ↦ hx A hAF h⟩

/-- A set operator $\alpha : \mathcal{P}(X) \to \mathcal{P}(X)$ is an *adherence operator*
(`FilterConvergence.IsAdherenceOp`) if $\alpha(\emptyset) = \emptyset$ and
$\alpha(U \cup V) = \alpha(U) \cup \alpha(V)$ for all $U, V \subseteq X$. -/
def IsAdherenceOp (α : Set X → Set X) : Prop :=
  α ∅ = ∅ ∧ ∀ U V : Set X, α (U ∪ V) = α U ∪ α V

/-- Unfolding characterization of `FilterConvergence.IsAdherenceOp`. -/
@[grind =]
lemma isAdherenceOp_iff {α : Set X → Set X} :
    IsAdherenceOp α ↔ α ∅ = ∅ ∧ ∀ U V : Set X, α (U ∪ V) = α U ∪ α V :=
  Iff.rfl

/-- Every adherence operator on $\mathcal{P}(X)$ is monotone under set inclusion. -/
lemma IsAdherenceOp.monotone {α : Set X → Set X} (hα : IsAdherenceOp α) : Monotone α :=
  fun U V hUV ↦ by
    have hadh : α U ∪ α V = α V := by
      rw [← hα.2 U V, Set.union_eq_self_of_subset_left hUV]
    exact Set.subset_union_left.trans hadh.subset

/-- A set operator $\alpha$ on $X$ is a Čech closure operator
(`TopologicalSpace.IsCechClosureOp`) if and only if it is an adherence operator
(`FilterConvergence.IsAdherenceOp`) satisfying $U \subseteq \alpha(U)$ for every
$U \subseteq X$. -/
lemma isCechClosureOp_iff_isAdherenceOp_and_subset {α : Set X → Set X} :
    TopologicalSpace.IsCechClosureOp α ↔ IsAdherenceOp α ∧ ∀ U : Set X, U ⊆ α U := by
  rw [TopologicalSpace.isCechClosureOp_iff, isAdherenceOp_iff]
  tauto

/-- Given set operators $\alpha_X$ on $X$ and $\alpha_Y$ on $Y$, a map $f : X \to Y$ is
*adherence-continuous* (`FilterConvergence.IsContinuousAdherence`) if
$f(\alpha_X(S)) \subseteq \alpha_Y(f(S))$ for every $S \subseteq X$. -/
def IsContinuousAdherence (α_X : Set X → Set X) (α_Y : Set Y → Set Y) (f : X → Y) : Prop :=
  ∀ S : Set X, f '' α_X S ⊆ α_Y (f '' S)

/-- Unfolding characterization of `FilterConvergence.IsContinuousAdherence`. -/
@[grind =]
lemma isContinuousAdherence_iff {α_X : Set X → Set X} {α_Y : Set Y → Set Y} {f : X → Y} :
    IsContinuousAdherence α_X α_Y f ↔ ∀ S : Set X, f '' α_X S ⊆ α_Y (f '' S) :=
  Iff.rfl

/-- The identity map is adherence-continuous for any set operator $\alpha$. -/
lemma isContinuousAdherence_id (α : Set X → Set X) : IsContinuousAdherence α α id :=
  fun S ↦ by simp

/-- Composition of adherence-continuous maps when the target set operator is monotone. -/
lemma IsContinuousAdherence.comp {Z : Type*} {α_X : Set X → Set X} {α_Y : Set Y → Set Y}
    {α_Z : Set Z → Set Z} (hZ : Monotone α_Z) {g : Y → Z} {f : X → Y}
    (hg : IsContinuousAdherence α_Y α_Z g) (hf : IsContinuousAdherence α_X α_Y f) :
    IsContinuousAdherence α_X α_Z (g ∘ f) :=
  fun S ↦ by
    rw [Set.image_comp, Set.image_comp]
    exact (Set.image_mono (hf S)).trans ((hg (f '' S)).trans (hZ Set.Subset.rfl))

/-- Filter limit operator $L_\alpha$ (`FilterConvergence.adherenceLimit`) associated to a set
operator $\alpha : \mathcal{P}(X) \to \mathcal{P}(X)$. -/
def adherenceLimit (α : Set X → Set X) (F : Filter X) : Set X :=
  {x : X | ∀ S ∈ F.grill, x ∈ α S}

/-- Definitional unfolding of `FilterConvergence.adherenceLimit`. -/
lemma adherenceLimit_def (α : Set X → Set X) (F : Filter X) :
    adherenceLimit α F = {x : X | ∀ S ∈ F.grill, x ∈ α S} :=
  rfl

/-- Membership characterization for `FilterConvergence.adherenceLimit`. -/
@[grind =]
lemma mem_adherenceLimit_iff {α : Set X → Set X} {F : Filter X} {x : X} :
    x ∈ adherenceLimit α F ↔ ∀ S ∈ F.grill, x ∈ α S :=
  Iff.rfl

/-- For any filter limit operator $L$ on $X$, `FilterConvergence.adherence` of $L$ is an adherence
operator. -/
theorem isAdherenceOp_adherence (L : Filter X → Set X) : IsAdherenceOp (adherence L) := by
  refine ⟨Set.eq_empty_of_forall_notMem fun _ ⟨F, hbot, _⟩ ↦ ?_,
    fun U V ↦ Set.Subset.antisymm ?_ ?_⟩
  · rcases hbot Set.univ Filter.univ_mem with ⟨_, _, hy⟩
    exact hy
  · rintro x ⟨F, hUV, hx⟩
    exact (Filter.union_mem_grill_iff.mp hUV).imp (fun hU ↦ ⟨F, hU, hx⟩) (fun hV ↦ ⟨F, hV, hx⟩)
  · rintro x (⟨F, hU, hx⟩ | ⟨F, hV, hx⟩)
    exacts [⟨F, Filter.grill_mono_set Set.subset_union_left hU, hx⟩,
      ⟨F, Filter.grill_mono_set Set.subset_union_right hV, hx⟩]

/-- For a preconvergence $L$, $U \subseteq \mathrm{adh}_L(U)$ for all $U \subseteq X$ if and only
if $L$ is centered. -/
theorem forall_subset_adherence_iff_isCentered {L : Filter X → Set X} (hL : IsPreconvergence L) :
    (∀ U : Set X, U ⊆ adherence L U) ↔ IsCentered L := by
  refine ⟨fun h x ↦ ?_, fun h U x hxU ↦ ⟨pure x, fun S hS ↦ ⟨x, hS, hxU⟩, h x⟩⟩
  rcases h {x} rfl with ⟨F, hxF, hxlim⟩
  refine hL (fun S hS ↦ ?_) hxlim
  rcases hxF S hS with ⟨y, hyS, hyx⟩
  exact Set.mem_singleton_iff.mp hyx ▸ hyS

/-- For any Kent convergence structure $L$ on $X$, `FilterConvergence.adherence` of $L$ is a Čech
closure operator (`TopologicalSpace.IsCechClosureOp`). -/
theorem isCechClosureOp_adherence {L : Filter X → Set X} (hL : IsKentSpace L) :
    TopologicalSpace.IsCechClosureOp (adherence L) :=
  isCechClosureOp_iff_isAdherenceOp_and_subset.mpr
    ⟨isAdherenceOp_adherence L, (forall_subset_adherence_iff_isCentered hL.1).mpr hL.2⟩

/-- For a Kent convergence structure $L$ on $X$, the closed sets of
`TopologicalSpace.cechClosureTopology` for `FilterConvergence.adherence` coincide with
`FilterConvergence.IsClosed`. -/
theorem isClosed_cechClosureTopology_adherence_iff {L : Filter X → Set X} (hL : IsKentSpace L)
    {A : Set X} :
    @_root_.IsClosed X
      (TopologicalSpace.cechClosureTopology (adherence L) (isCechClosureOp_adherence hL)) A ↔
      IsClosed L A := by
  rw [TopologicalSpace.isClosed_cechClosureTopology_iff_subset, isClosed_iff_adherence_subset]

/-- For a Kent convergence structure $L$ on $X$, `FilterConvergence.topologicalLimit` of
`TopologicalSpace.cechClosureTopology` for `FilterConvergence.adherence` equals
`FilterConvergence.topologicalModification` of $L$. -/
theorem topologicalLimit_cechClosureTopology_adherence {L : Filter X → Set X}
    (hL : IsKentSpace L) :
    @topologicalLimit X
      (TopologicalSpace.cechClosureTopology (adherence L) (isCechClosureOp_adherence hL)) =
      topologicalModification L := by
  let _ : TopologicalSpace X :=
    TopologicalSpace.cechClosureTopology (adherence L) (isCechClosureOp_adherence hL)
  ext F x
  rw [mem_topologicalLimit_iff_opens, mem_topologicalModification_iff]
  refine ⟨fun h A hAF hAclosed ↦ by_contra fun hxA ↦ ?_,
    fun h U hU hxU ↦ by_contra fun hUF ↦ ?_⟩
  · have hOpen : IsOpen Aᶜ :=
      isOpen_compl_iff.mpr ((isClosed_cechClosureTopology_adherence_iff hL).mpr hAclosed)
    exact Filter.mem_grill_iff_compl_notMem.mp hAF (h Aᶜ hOpen hxA)
  · have hClosed : IsClosed L Uᶜ :=
      (isClosed_cechClosureTopology_adherence_iff hL).mp hU.isClosed_compl
    have hGrill : Uᶜ ∈ F.grill := Filter.mem_grill_iff_compl_notMem.mpr (by simpa using hUF)
    exact h Uᶜ hGrill hClosed hxU

private lemma isPretopologicalSpace_adherenceLimit_of_subset {α : Set X → Set X}
    (hsub : ∀ U : Set X, U ⊆ α U) : IsPretopologicalSpace (adherenceLimit α) := by
  refine ⟨⟨fun F G hFG x hx S hS ↦ hx S (Filter.grill_mono_filter hFG hS), fun x S hS ↦ ?_⟩,
    fun Φ x hx S hS ↦ ?_⟩
  · rcases hS {x} rfl with ⟨y, hyx, hyS⟩
    exact hsub S (Set.mem_singleton_iff.mp hyx ▸ hyS)
  · by_cases hmem : ∃ F ∈ Φ, S ∈ F.grill
    · rcases hmem with ⟨F, hF, hSF⟩
      exact Set.mem_iInter₂.mp hx F hF S hSF
    · push Not at hmem
      exact False.elim (Filter.mem_grill_iff_compl_notMem.mp hS
        (Filter.mem_sSup.mpr fun F hF ↦ by_contra fun hnot ↦
          hmem F hF (Filter.mem_grill_iff_compl_notMem.mpr hnot)))

/-- For any Čech closure operator $\alpha$ on $X$, `FilterConvergence.adherenceLimit` of $\alpha$
is a pretopological space. -/
theorem isPretopologicalSpace_adherenceLimit {α : Set X → Set X}
    (hα : TopologicalSpace.IsCechClosureOp α) :
    IsPretopologicalSpace (adherenceLimit α) :=
  isPretopologicalSpace_adherenceLimit_of_subset hα.subset

/-- For any Čech closure operator $\alpha$ on $X$, the adherence of
`FilterConvergence.adherenceLimit` of $\alpha$ recovers $\alpha$. -/
theorem adherence_adherenceLimit {α : Set X → Set X} (hα : TopologicalSpace.IsCechClosureOp α) :
    adherence (adherenceLimit α) = α := by
  ext U x
  simp only [mem_adherence_iff, mem_adherenceLimit_iff]
  refine ⟨fun ⟨F, hUF, hx⟩ ↦ hx U hUF, fun hx ↦ ?_⟩
  let F : Filter X :=
    { sets := {S : Set X | x ∉ α (U ∩ Sᶜ)}
      univ_sets := by simp [hα.empty]
      sets_of_superset := fun {S T} hS hST hxT ↦
        hS (hα.mono (Set.inter_subset_inter_right U (Set.compl_subset_compl.mpr hST)) hxT)
      inter_sets := fun {S T} hS hT hxST ↦ by
        rw [Set.compl_inter, Set.inter_union_distrib_left, hα.union] at hxST
        exact hxST.elim hS hT }
  have hUc : Uᶜ ∉ F := fun hUcF ↦ hUcF (by simpa using hx)
  refine ⟨F, Filter.mem_grill_iff_compl_notMem.mpr hUc, fun V hVF ↦ ?_⟩
  have hnot : ¬ x ∉ α (U ∩ Vᶜᶜ) := Filter.mem_grill_iff_compl_notMem.mp hVF
  have hVF' : x ∈ α (U ∩ V) := by simpa using not_not.mp hnot
  exact hα.mono Set.inter_subset_right hVF'

/-- For any pretopological convergence operator $L$ on $X$,
`FilterConvergence.adherenceLimit` of `FilterConvergence.adherence` recovers $L$. -/
theorem adherenceLimit_adherence {L : Filter X → Set X} (hL : IsPretopologicalSpace L) :
    adherenceLimit (adherence L) = L := by
  ext F x
  simp only [mem_adherenceLimit_iff, mem_adherence_iff]
  refine ⟨fun hx ↦ hL.mem_iff_le_nhds.mpr fun B hB ↦ by_contra fun hnot ↦ ?_,
    fun hx S hSF ↦ ⟨F, hSF, hx⟩⟩
  rcases hx Bᶜ (Filter.mem_grill_iff_compl_notMem.mpr (by simpa using hnot)) with ⟨G, hBcG, hxG⟩
  exact Filter.mem_grill_iff_compl_notMem.mp hBcG (by simpa using mem_nhds_iff.mp hB G hxG)

/-- Canonical equivalence between pretopological convergence operators on $X$ and Čech closure
operators (`TopologicalSpace.IsCechClosureOp`) on $X$. -/
def pretopologicalSpaceEquivCechClosureOp (X : Type*) :
    {L : Filter X → Set X // IsPretopologicalSpace L} ≃
      {α : Set X → Set X // TopologicalSpace.IsCechClosureOp α} where
  toFun L := ⟨adherence L.val, isCechClosureOp_adherence L.property.1⟩
  invFun α := ⟨adherenceLimit α.val, isPretopologicalSpace_adherenceLimit α.property⟩
  left_inv L := Subtype.ext (adherenceLimit_adherence L.property)
  right_inv α := Subtype.ext (adherence_adherenceLimit α.property)

/-- Definitional unfolding of `FilterConvergence.pretopologicalSpaceEquivCechClosureOp`. -/
lemma pretopologicalSpaceEquivCechClosureOp_def (X : Type*) :
    ⇑(pretopologicalSpaceEquivCechClosureOp X) =
      fun L ↦ ⟨adherence L.val, isCechClosureOp_adherence L.property.1⟩ :=
  rfl

/-- Forward evaluation of `FilterConvergence.pretopologicalSpaceEquivCechClosureOp` as a subtype. -/
lemma pretopologicalSpaceEquivCechClosureOp_apply
    (L : {L : Filter X → Set X // IsPretopologicalSpace L}) :
    pretopologicalSpaceEquivCechClosureOp X L =
        ⟨adherence L.val, isCechClosureOp_adherence L.property.1⟩ :=
  rfl

/-- Inverse evaluation of `FilterConvergence.pretopologicalSpaceEquivCechClosureOp` as a subtype. -/
lemma pretopologicalSpaceEquivCechClosureOp_symm_apply
    (α : {α : Set X → Set X // TopologicalSpace.IsCechClosureOp α}) :
    (pretopologicalSpaceEquivCechClosureOp X).symm α =
      ⟨adherenceLimit α.val, isPretopologicalSpace_adherenceLimit α.property⟩ :=
  rfl

/-- Forward evaluation of `FilterConvergence.pretopologicalSpaceEquivCechClosureOp`. -/
@[simp, grind =]
lemma coe_pretopologicalSpaceEquivCechClosureOp_apply
    (L : {L : Filter X → Set X // IsPretopologicalSpace L}) :
    (pretopologicalSpaceEquivCechClosureOp X L : Set X → Set X) = adherence L.val :=
  rfl

/-- Inverse evaluation of `FilterConvergence.pretopologicalSpaceEquivCechClosureOp`. -/
@[simp, grind =]
lemma coe_pretopologicalSpaceEquivCechClosureOp_symm_apply
    (α : {α : Set X → Set X // TopologicalSpace.IsCechClosureOp α}) :
    ((pretopologicalSpaceEquivCechClosureOp X).symm α : Filter X → Set X) =
      adherenceLimit α.val :=
  rfl

/-- Every convergence-continuous map induces an adherence-continuous map on adherence operators. -/
lemma IsContinuous.isContinuousAdherence {L_X : Filter X → Set X} {L_Y : Filter Y → Set Y}
    {f : X → Y} (hf : IsContinuous L_X L_Y f) :
    IsContinuousAdherence (adherence L_X) (adherence L_Y) f := by
  rintro S _ ⟨x, ⟨F, hSF, hx⟩, rfl⟩
  refine ⟨Filter.map f F, fun B hB ↦ ?_, hf hx⟩
  rcases hSF (f ⁻¹' B) hB with ⟨z, hzB, hzS⟩
  exact ⟨f z, hzB, z, hzS, rfl⟩

/-- When $L_Y$ is pretopological, $f : X \to Y$ is convergence-continuous if and only if it is
adherence-continuous between `FilterConvergence.adherence` of $L_X$ and $L_Y$. -/
theorem isContinuousAdherence_adherence_iff {L_X : Filter X → Set X} {L_Y : Filter Y → Set Y}
    (hY : IsPretopologicalSpace L_Y) {f : X → Y} :
    IsContinuousAdherence (adherence L_X) (adherence L_Y) f ↔ IsContinuous L_X L_Y f := by
  refine ⟨fun hf F x hx ↦ ?_, fun hf ↦ hf.isContinuousAdherence⟩
  rw [← adherenceLimit_adherence hY, mem_adherenceLimit_iff]
  intro B hB
  have hpre : f ⁻¹' B ∈ F.grill :=
    Filter.mem_grill_iff_compl_notMem.mpr (by simpa using Filter.mem_grill_iff_compl_notMem.mp hB)
  exact (isAdherenceOp_adherence L_Y).monotone
    (Set.image_preimage_subset f B) (hf (f ⁻¹' B) ⟨x, ⟨F, hpre, hx⟩, rfl⟩)

/-- For Čech closure operators $\alpha_X, \alpha_Y$, $f : X \to Y$ is convergence-continuous
between `FilterConvergence.adherenceLimit` of $\alpha_X$ and $\alpha_Y$ if and only if it is
adherence-continuous. -/
theorem isContinuous_adherenceLimit_iff {α_X : Set X → Set X} {α_Y : Set Y → Set Y}
    (hX : TopologicalSpace.IsCechClosureOp α_X) (hY : TopologicalSpace.IsCechClosureOp α_Y)
    {f : X → Y} :
    IsContinuous (adherenceLimit α_X) (adherenceLimit α_Y) f ↔
      IsContinuousAdherence α_X α_Y f := by
  rw [← isContinuousAdherence_adherence_iff (isPretopologicalSpace_adherenceLimit hY),
    adherence_adherenceLimit hX, adherence_adherenceLimit hY]

/-- Directed-step Čech closure operator on `Fin 3` sending $S$ to
$S \cup \{y \mid (0 \in S \land y = 1) \lor (1 \in S \land y = 2)\}$ in the sense of
Dolecki–Mynard. -/
def directedStepAdherence (S : Set (Fin 3)) : Set (Fin 3) :=
  S ∪ {y : Fin 3 | (0 ∈ S ∧ y = 1) ∨ (1 ∈ S ∧ y = 2)}

/-- Definitional unfolding of `FilterConvergence.directedStepAdherence`. -/
lemma directedStepAdherence_def (S : Set (Fin 3)) :
    directedStepAdherence S = S ∪ {y : Fin 3 | (0 ∈ S ∧ y = 1) ∨ (1 ∈ S ∧ y = 2)} :=
  rfl

/-- Membership characterization for `FilterConvergence.directedStepAdherence`. -/
@[grind =]
lemma mem_directedStepAdherence_iff {S : Set (Fin 3)} {y : Fin 3} :
    y ∈ directedStepAdherence S ↔ y ∈ S ∨ (0 ∈ S ∧ y = 1) ∨ (1 ∈ S ∧ y = 2) :=
  Iff.rfl

/-- `FilterConvergence.directedStepAdherence` on `Fin 3` is a Čech closure operator. -/
theorem isCechClosureOp_directedStepAdherence :
    TopologicalSpace.IsCechClosureOp directedStepAdherence := by
  rw [TopologicalSpace.isCechClosureOp_iff]
  refine ⟨by ext y; simp [mem_directedStepAdherence_iff], fun _ _ hx ↦ Or.inl hx,
    fun U V ↦ Set.ext fun y ↦ ?_⟩
  simp only [mem_directedStepAdherence_iff, Set.mem_union]
  tauto

/-- Pretopological convergence operator on `Fin 3` associated to
`FilterConvergence.directedStepAdherence`. -/
def directedStepLimit : Filter (Fin 3) → Set (Fin 3) :=
  adherenceLimit directedStepAdherence

/-- Definitional unfolding of `FilterConvergence.directedStepLimit`. -/
lemma directedStepLimit_def : directedStepLimit = adherenceLimit directedStepAdherence :=
  rfl

/-- Membership characterization for `FilterConvergence.directedStepLimit`. -/
@[grind =]
lemma mem_directedStepLimit_iff {F : Filter (Fin 3)} {x : Fin 3} :
    x ∈ directedStepLimit F ↔
      ∀ S ∈ F.grill, x ∈ S ∨ (0 ∈ S ∧ x = 1) ∨ (1 ∈ S ∧ x = 2) :=
  Iff.rfl

/-- `FilterConvergence.directedStepLimit` on `Fin 3` is a pretopological convergence space. -/
theorem isPretopologicalSpace_directedStepLimit : IsPretopologicalSpace directedStepLimit :=
  isPretopologicalSpace_adherenceLimit isCechClosureOp_directedStepAdherence

/-- Adherence of `FilterConvergence.directedStepLimit` equals
`FilterConvergence.directedStepAdherence`. -/
lemma adherence_directedStepLimit : adherence directedStepLimit = directedStepAdherence :=
  adherence_adherenceLimit isCechClosureOp_directedStepAdherence

/-- Under `FilterConvergence.directedStepLimit` on `Fin 3`, $\mathrm{adh}(\{0\}) = \{0, 1\}$. -/
lemma adherence_singleton_zero_directedStepLimit :
    adherence directedStepLimit ({0} : Set (Fin 3)) = {0, 1} := by
  rw [adherence_directedStepLimit]
  ext y
  simp only [mem_directedStepAdherence_iff, Set.mem_singleton_iff, Set.mem_insert_iff]
  revert y
  decide

/-- Under `FilterConvergence.directedStepLimit` on `Fin 3`,
$\mathrm{adh}(\mathrm{adh}(\{0\})) = \{0, 1, 2\} = \mathrm{Set.univ}$. -/
lemma adherence_adherence_singleton_zero_directedStepLimit :
    adherence directedStepLimit (adherence directedStepLimit ({0} : Set (Fin 3))) = Set.univ := by
  rw [adherence_singleton_zero_directedStepLimit, adherence_directedStepLimit]
  ext y
  simp only [mem_directedStepAdherence_iff, Set.mem_singleton_iff, Set.mem_insert_iff,
    Set.mem_univ, iff_true]
  revert y
  decide

/-- Adherence of the pretopological space `FilterConvergence.directedStepLimit` on `Fin 3` is not
idempotent on $\{0\}$. -/
theorem adherence_idem_ne_directedStepLimit :
    adherence directedStepLimit (adherence directedStepLimit ({0} : Set (Fin 3))) ≠
      adherence directedStepLimit ({0} : Set (Fin 3)) := by
  rw [adherence_adherence_singleton_zero_directedStepLimit,
    adherence_singleton_zero_directedStepLimit]
  intro h
  have h2 : (2 : Fin 3) ∈ ({0, 1} : Set (Fin 3)) := h ▸ Set.mem_univ 2
  revert h2
  decide

/-- Adherence of `FilterConvergence.directedStepLimit` is not a Kuratowski closure operator
(`TopologicalSpace.IsKuratowskiClosureOp`). -/
theorem not_isKuratowskiClosureOp_adherence_directedStepLimit :
    ¬ TopologicalSpace.IsKuratowskiClosureOp (adherence directedStepLimit) :=
  fun h ↦ adherence_idem_ne_directedStepLimit (h.idempotent {0})

end FilterConvergence

end AdherenceDuality

section AdherenceDualityWitnesses

namespace FilterConvergence

/-- Non-vacuity witness: `FilterConvergence.IsClosed` is both satisfiable by a proper subset and
refutable on `Fin 3`. -/
theorem exists_nontrivial_isClosed_and_not :
    ∃ (X : Type) (_ : Nontrivial X) (L : Filter X → Set X) (A B : Set X),
      A ≠ Set.univ ∧ A.Nonempty ∧ IsClosed L A ∧ ¬ IsClosed L B := by
  refine ⟨Fin 3, inferInstance, directedStepLimit, {1, 2}, {0}, ?_, ⟨1, by simp⟩, ?_, ?_⟩
  · intro h
    have h0 : (0 : Fin 3) ∈ ({1, 2} : Set (Fin 3)) := h ▸ Set.mem_univ 0
    revert h0
    decide
  · rw [isClosed_iff_adherence_subset, adherence_directedStepLimit]
    rintro x ((rfl | rfl) | ⟨h0, rfl⟩ | ⟨_, rfl⟩) <;> simp_all
  · rw [isClosed_iff_adherence_subset, adherence_singleton_zero_directedStepLimit]
    intro h
    have h1 : (1 : Fin 3) ∈ ({0} : Set (Fin 3)) := h (by simp)
    revert h1
    decide

/-- Non-vacuity witness: `FilterConvergence.IsAdherenceOp` is both satisfiable and refutable on a
nontrivial carrier. -/
theorem exists_nontrivial_isAdherenceOp_and_not :
    ∃ (X : Type) (_ : Nontrivial X) (α₁ α₂ : Set X → Set X),
      IsAdherenceOp α₁ ∧ ¬ IsAdherenceOp α₂ :=
  ⟨Fin 3, inferInstance, directedStepAdherence, insert 0,
    (isCechClosureOp_iff_isAdherenceOp_and_subset.mp isCechClosureOp_directedStepAdherence).1,
    fun h ↦ (Set.insert_nonempty _ _).ne_empty h.1⟩

/-- Non-vacuity witness: `FilterConvergence.IsContinuousAdherence` holds for a non-identity affine
map and fails for a step map on $\mathbb{R}$. -/
theorem exists_nontrivial_isContinuousAdherence_and_not :
    ∃ (X : Type) (_ : Nontrivial X) (α : Set X → Set X) (f g : X → X),
      f ≠ id ∧ IsContinuousAdherence α α f ∧ ¬ IsContinuousAdherence α α g := by
  refine ⟨ℝ, inferInstance, adherence (topologicalLimit ℝ), fun x ↦ 2 * x + 1,
    fun x ↦ if x = 0 then 1 else 0, ?_, ?_, ?_⟩
  · intro h
    have h0 := congrFun h 0
    norm_num at h0
  · refine IsContinuous.isContinuousAdherence ?_
    let _ : PaperLib.ConvergenceSpace ℝ := PaperLib.ConvergenceSpace.ofTopologicalSpace ℝ
    rw [← limitOp_ofTopologicalSpace ℝ, isContinuous_limitOp_iff]
    exact PaperLib.ConvergenceSpace.isInitialMap_affine_real.isContinuous
  · rw [isContinuousAdherence_adherence_iff isPretopologicalSpace_topologicalLimit]
    let _ : PaperLib.ConvergenceSpace ℝ := PaperLib.ConvergenceSpace.ofTopologicalSpace ℝ
    rw [← limitOp_ofTopologicalSpace ℝ, isContinuous_limitOp_iff]
    exact PaperLib.ConvergenceSpace.not_isContinuous_ite_eq_zero_real

end FilterConvergence

end AdherenceDualityWitnesses
