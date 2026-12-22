module

public import PaperLib.Topology.Baire.PiCompatible
public import PaperLib.Topology.Sets.IdealTopology.LocalFunction

/-!
# Admissibility and Idempotence of Ideal-Generated Topologies

Building on `PaperLib.Topology.Sets.IdealTopology.LocalFunction` and
`PaperLib.Topology.Baire.PiCompatible`, this module establishes the local open-neighborhood
characterization and idempotence $(\tau^*(\mathcal{I}))^*(\mathcal{I}) = \tau^*(\mathcal{I})$ of
ideal-generated topologies, characterizes when $\tau^*(\mathcal{I})$ is an admissible extension of
$\tau$ on a space without isolated points ($\mathcal{I} \subseteq \mathcal{I}_n(\tau)$), and
identifies $\tau^*(\mathcal{I}_n(\tau))$ with Njåstad's $\alpha$-topology.

## Main declarations

- `TopologicalSpace.isOpen_idealTopology_iff_forall_mem`,
  `TopologicalSpace.idealTopology_idealTopology`:
  pointwise open-neighborhood characterization and idempotence of $\tau^*(\mathcal{I})$.
- `TopologicalSpace.nowhereDenseIdeal`, `TopologicalSpace.mem_nowhereDenseIdeal_iff`,
  `TopologicalSpace.isAdmissibleExtension_idealTopology_iff_le_nowhereDenseIdeal`:
  the ideal $\mathcal{I}_n(\tau)$ of nowhere dense sets and the admissibility criterion on spaces
  without isolated points.
- `TopologicalSpace.localFunction_nowhereDenseIdeal`,
  `TopologicalSpace.localClosure_nowhereDenseIdeal`,
  `TopologicalSpace.isOpen_idealTopology_nowhereDenseIdeal_iff`:
  identification of $A^*(\mathcal{I}_n(\tau), \tau)$ with
  $\overline{\mathrm{Int}(\overline{A})}$ and of $\tau^*(\mathcal{I}_n(\tau))$ with Njåstad's
  $\alpha$-topology.

## References

* Vitalij A. Chatyrko, *On $\pi$-compatible topologies and their special cases*,
  arXiv:2308.12799 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter Set Topology

namespace TopologicalSpace

open PaperLib.TopologicalSpace

section Idempotence

variable {X : Type*} [TopologicalSpace X]

omit [TopologicalSpace X] in
private lemma ideal_union_mem {I : Order.Ideal (Set X)} {A B : Set X} (hA : A ∈ I) (hB : B ∈ I) :
    A ∪ B ∈ I := by
  obtain ⟨C, hC, hAC, hBC⟩ := I.directed A hA B hB
  exact I.lower (union_subset hAC hBC) hC

/-- Open sets in $\tau^*(\mathcal{I})$ are precisely the sets $O$ such that every $x \in O$ admits
a $\tau$-open neighborhood $U$ and $J \in \mathcal{I}$ with $U \setminus J \subseteq O$. -/
theorem isOpen_idealTopology_iff_forall_mem {I : Order.Ideal (Set X)} {O : Set X} :
    @IsOpen X (idealTopology I) O ↔
      ∀ x ∈ O, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∃ J ∈ I, U \ J ⊆ O := by
  rw [isOpen_idealTopology_iff]
  constructor
  · intro hcl x hxO
    have hx_not_loc : x ∉ localFunction I Oᶜ := fun hloc ↦ hcl hloc hxO
    rw [notMem_localFunction_iff] at hx_not_loc
    obtain ⟨U, hU, hxU, hmem⟩ := hx_not_loc
    refine ⟨U, hU, hxU, Oᶜ ∩ U, hmem, ?_⟩
    intro y hy
    by_contra hyO
    exact hy.2 ⟨hyO, hy.1⟩
  · intro h x hxloc
    by_contra hxO
    rw [notMem_compl_iff] at hxO
    obtain ⟨U, hU, hxU, J, hJ, hsub⟩ := h x hxO
    have hOcU : Oᶜ ∩ U ⊆ J := by
      intro y hy
      by_contra hyJ
      exact hy.1 (hsub ⟨hy.2, hyJ⟩)
    exact (mem_localFunction_iff.mp hxloc) U hU hxU (I.lower hOcU hJ)

/-- Re-applying the ideal topology construction with the same ideal $\mathcal{I}$ stabilizes:
$(\tau^*(\mathcal{I}))^*(\mathcal{I}) = \tau^*(\mathcal{I})$. -/
theorem idealTopology_idealTopology (I : Order.Ideal (Set X)) :
    @idealTopology X (idealTopology I) I = idealTopology I := by
  apply le_antisymm
  · exact @idealTopology_le X (idealTopology I) I
  · intro O hO
    rw [@isOpen_idealTopology_iff_forall_mem X (idealTopology I)] at hO
    rw [isOpen_idealTopology_iff_forall_mem]
    intro x hxO
    obtain ⟨V, hV, hxV, J₁, hJ₁, hV_sub⟩ := hO x hxO
    rw [isOpen_idealTopology_iff_forall_mem] at hV
    obtain ⟨U, hU, hxU, J₂, hJ₂, hU_sub⟩ := hV x hxV
    refine ⟨U, hU, hxU, J₁ ∪ J₂, ideal_union_mem hJ₁ hJ₂, ?_⟩
    intro y hy
    have hyV : y ∈ V := hU_sub ⟨hy.1, fun hyJ₂ ↦ hy.2 (Or.inr hyJ₂)⟩
    exact hV_sub ⟨hyV, fun hyJ₁ ↦ hy.2 (Or.inl hyJ₁)⟩

end Idempotence

section NowhereDenseIdeal

variable {X : Type*} [TopologicalSpace X]

/-- The ideal $\mathcal{I}_n(\tau)$ of all nowhere dense subsets of $(X, \tau)$. -/
def nowhereDenseIdeal : Order.Ideal (Set X) where
  carrier := {s : Set X | IsNowhereDense s}
  lower' _ _ hts hs := hs.mono hts
  nonempty' := ⟨∅, isNowhereDense_empty⟩
  directed' s hs t ht := ⟨s ∪ t, hs.union ht, subset_union_left, subset_union_right⟩

@[simp]
lemma mem_nowhereDenseIdeal_iff {s : Set X} : s ∈ nowhereDenseIdeal ↔ IsNowhereDense s :=
  Iff.rfl

/-- On a topological space $(X, \tau)$ without isolated points, $\tau^*(\mathcal{I})$ is an
admissible extension of $\tau$ if and only if $\mathcal{I} \subseteq \mathcal{I}_n(\tau)$. -/
theorem isAdmissibleExtension_idealTopology_iff_le_nowhereDenseIdeal
    (hnoiso : ∀ x : X, ¬IsOpen ({x} : Set X)) (I : Order.Ideal (Set X)) :
    IsAdmissibleExtension (idealTopology I) ‹TopologicalSpace X› ↔ I ≤ nowhereDenseIdeal := by
  rw [isAdmissibleExtension_iff]
  refine ⟨fun ⟨_, hpinet⟩ A hA ↦ ?_, fun hle ↦ ⟨idealTopology_le I, ?_⟩⟩
  · rw [mem_nowhereDenseIdeal_iff, IsNowhereDense, eq_empty_iff_forall_notMem]
    intro x hx
    set W := interior (closure A)
    have hW_open : IsOpen W := isOpen_interior
    have hA_cl : @IsClosed X (idealTopology I) A := isClosed_idealTopology_of_mem hA
    have hWA_open : IsOpen[idealTopology I] (W \ A) :=
      @IsOpen.inter X (idealTopology I) W Aᶜ (idealTopology_le I W hW_open)
        (@IsClosed.isOpen_compl X (idealTopology I) A hA_cl)
    have hWA_ne : (W \ A).Nonempty := by
      by_contra hWA_emp
      rw [not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hWA_emp
      have hx_not_iso : ¬IsOpen ({x} : Set X) := hnoiso x
      have hxW : x ∈ W := hx
      have h_ne_sing : W ≠ {x} := fun heq ↦ hx_not_iso (heq ▸ hW_open)
      obtain ⟨y, hyW, hyx⟩ : ∃ y ∈ W, y ≠ x := by
        by_contra hall
        push Not at hall
        apply h_ne_sing
        ext z
        simp only [mem_singleton_iff]
        exact ⟨fun hz ↦ hall z hz, fun hz ↦ hz ▸ hxW⟩
      have hA_sdiff_cl : @IsClosed X (idealTopology I) (A \ {y}) :=
        isClosed_idealTopology_of_mem (I.lower Set.sdiff_subset hA)
      have h_sing_y_open : IsOpen[idealTopology I] ({y} : Set X) := by
        have heq : ({y} : Set X) = W \ (A \ {y}) := by
          ext z
          simp only [mem_singleton_iff, Set.mem_sdiff]
          constructor
          · rintro rfl
            exact ⟨hyW, fun h ↦ h.2 rfl⟩
          · rintro ⟨hzW, hz⟩
            by_contra hzy
            exact hz ⟨hWA_emp hzW, hzy⟩
        rw [heq]
        exact @IsOpen.inter X (idealTopology I) W (A \ {y})ᶜ (idealTopology_le I W hW_open)
          (@IsClosed.isOpen_compl X (idealTopology I) (A \ {y}) hA_sdiff_cl)
      have h_sing_y_ne : ({y} : Set X).Nonempty := ⟨y, rfl⟩
      obtain ⟨V, hV, hVne, hVy⟩ := hpinet {y} h_sing_y_open h_sing_y_ne
      obtain ⟨w, hwV⟩ := hVne
      have hwy : w = y := hVy hwV
      have hV_eq : V = {y} := Subset.antisymm hVy (singleton_subset_iff.mpr (hwy ▸ hwV))
      exact hnoiso y (hV_eq ▸ hV)
    obtain ⟨V, hV, hVne, hVsub⟩ := hpinet (W \ A) hWA_open hWA_ne
    obtain ⟨z, hzV⟩ := hVne
    have hzW : z ∈ W := (hVsub hzV).1
    have hz_clA : z ∈ closure A := interior_subset hzW
    rw [mem_closure_iff] at hz_clA
    obtain ⟨w, hwV, hwA⟩ := hz_clA V hV hzV
    exact (hVsub hwV).2 hwA
  · intro O hO hOne
    obtain ⟨x, hxO⟩ := hOne
    rw [isOpen_idealTopology_iff_forall_mem] at hO
    obtain ⟨U, hU, hxU, J, hJ, hUJ⟩ := hO x hxO
    have hJ_nwd : IsNowhereDense J := hle hJ
    have hU_not_sub : ¬(U ⊆ closure J) := by
      intro hsub
      have hx_int : x ∈ interior (closure J) := interior_maximal hsub hU hxU
      rw [IsNowhereDense] at hJ_nwd
      rw [hJ_nwd] at hx_int
      exact hx_int
    rw [not_subset] at hU_not_sub
    obtain ⟨y, hyU, hy_clJ⟩ := hU_not_sub
    refine ⟨U \ closure J, hU.sdiff isClosed_closure, ⟨y, hyU, hy_clJ⟩, ?_⟩
    intro z hz
    exact hUJ ⟨hz.1, fun hzJ ↦ hz.2 (subset_closure hzJ)⟩

/-- The local function with respect to the ideal of nowhere dense sets is
$A^*(\mathcal{I}_n(\tau), \tau) = \overline{\mathrm{Int}(\overline{A})}$. -/
theorem localFunction_nowhereDenseIdeal (A : Set X) :
    localFunction nowhereDenseIdeal A = closure (interior (closure A)) := by
  ext x
  rw [mem_localFunction_iff, mem_closure_iff]
  constructor
  · intro hx U hU hxU
    have h_not_nwd : ¬IsNowhereDense (A ∩ U) := hx U hU hxU
    rw [IsNowhereDense] at h_not_nwd
    obtain ⟨y, hy⟩ := ne_empty_iff_nonempty.mp h_not_nwd
    have hy_cl_AU : y ∈ closure (A ∩ U) := interior_subset hy
    rw [mem_closure_iff] at hy_cl_AU
    obtain ⟨z, hz_int, hz_AU⟩ := hy_cl_AU _ isOpen_interior hy
    exact ⟨z, hz_AU.2, interior_mono (closure_mono inter_subset_left) hz_int⟩
  · intro hx U hU hxU h_nwd
    obtain ⟨y, hyU, hy_int⟩ := hx U hU hxU
    have h_sub : interior (closure A) ∩ U ⊆ closure (A ∩ U) := by
      intro z hz
      rw [mem_closure_iff]
      intro W hW hzW
      have hz_clA : z ∈ closure A := interior_subset hz.1
      rw [mem_closure_iff] at hz_clA
      obtain ⟨w, hw_WU, hwA⟩ := hz_clA (W ∩ U) (hW.inter hU) ⟨hzW, hz.2⟩
      exact ⟨w, hw_WU.1, hwA, hw_WU.2⟩
    have hy_int2 : y ∈ interior (closure (A ∩ U)) :=
      interior_maximal h_sub (isOpen_interior.inter hU) ⟨hy_int, hyU⟩
    rw [mem_nowhereDenseIdeal_iff, IsNowhereDense] at h_nwd
    rw [h_nwd] at hy_int2
    exact hy_int2

/-- The local closure operator for the ideal of nowhere dense sets is
$\mathrm{Cl}^*(A) = A \cup \overline{\mathrm{Int}(\overline{A})}$. -/
theorem localClosure_nowhereDenseIdeal (A : Set X) :
    localClosure nowhereDenseIdeal A = A ∪ closure (interior (closure A)) := by
  rw [localClosure_def, localFunction_nowhereDenseIdeal]

/-- The topology $\tau^*(\mathcal{I}_n(\tau))$ coincides with Njåstad's $\alpha$-topology: a
subset $U \subseteq X$ is open in $\tau^*(\mathcal{I}_n(\tau))$ if and only if
$U \subseteq \mathrm{Int}(\overline{\mathrm{Int}(U)})$. -/
theorem isOpen_idealTopology_nowhereDenseIdeal_iff (U : Set X) :
    @IsOpen X (idealTopology nowhereDenseIdeal) U ↔ U ⊆ interior (closure (interior U)) := by
  rw [isOpen_idealTopology_iff, localFunction_nowhereDenseIdeal]
  rw [closure_compl, interior_compl, closure_compl, compl_subset_compl]

end NowhereDenseIdeal

end TopologicalSpace
