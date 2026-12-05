module

public import PaperLib.Topology.Compactness.FeeblyCompact

import PaperLib.Topology.Baire.BanachCategory

/-!
# Pseudocomplete Spaces, Oxtoby's Product Theorem, and Complete Uniformities

This module develops Oxtoby's theory of pseudocomplete topological spaces
(`TopologicalSpace.IsPseudocompleteSpace`), locally countable $\pi$-bases
(`TopologicalSpace.IsLocallyCountablePiBase`), Oxtoby's Baire category theorem for pseudocomplete
spaces, subspace permanence for open and dense $G_\delta$ subsets under local countable compactness,
pseudocompleteness of completely pseudometrizable spaces, locally compact regular spaces, regular
feebly compact and countably compact spaces, and completely regular pseudocompact spaces, Oxtoby's
arbitrary Cartesian product theorem via tail-extendable $\pi$-base sequences, pseudocompleteness of
complete uniform spaces with countably generated or totally bounded uniformities, and
domain-authentic positive and negative witnesses on $\mathbb{R}$, $[0, 1]$,
$\mathbb{R} \to \mathbb{R}$, $\mathbb{Q}$, and `CofiniteTopology ℕ`.

## Main declarations

- `TopologicalSpace.IsLocallyCountablePiBase`, `TopologicalSpace.isLocallyCountablePiBase_def`,
  `TopologicalSpace.isLocallyCountablePiBase_iff`,
  `TopologicalSpace.IsLocallyCountablePiBase.isPiBase`,
  `TopologicalSpace.IsLocallyCountablePiBase.countable_subset`,
  `TopologicalSpace.IsPiBase.isLocallyCountablePiBase`,
  `Homeomorph.isLocallyCountablePiBase_image`,
  `Homeomorph.isLocallyCountablePiBase_image_iff`: locally countable $\pi$-bases and homeomorphism
  invariance.
- `TopologicalSpace.IsPseudocompleteSpace`, `TopologicalSpace.isPseudocompleteSpace_iff`,
  `TopologicalSpace.IsPseudocompleteSpace.isQuasiregular`,
  `TopologicalSpace.instIsPseudocompleteSpaceOfIsEmpty`,
  `Homeomorph.isPseudocompleteSpace`, `Homeomorph.isPseudocompleteSpace_iff`: pseudocomplete
  spaces, empty-space instance, and homeomorphism invariance.
- `TopologicalSpace.IsPseudocompleteSpace.toBaireSpace`: Oxtoby's Baire theorem for pseudocomplete
  spaces.
- `TopologicalSpace.IsQuasiregularSpace.of_dense`, `IsOpen.isQuasiregularSpace`,
  `IsOpen.isPseudocompleteSpace`,
  `TopologicalSpace.IsPseudocompleteSpace.of_isGδ_of_dense_of_countablyCompact`: quasiregularity and
  pseudocompleteness of open and dense $G_\delta$ subspaces.
- `TopologicalSpace.IsPseudocompleteSpace.of_completelyPseudoMetrizable`,
  `TopologicalSpace.IsPseudocompleteSpace.of_regularSpace_locallyCompactSpace`,
  `TopologicalSpace.IsPseudocompleteSpace.of_regularSpace_feeblyCompactSpace`,
  `TopologicalSpace.IsPseudocompleteSpace.of_regularSpace_countablyCompactSpace`,
  `BaireSpace.of_regularSpace_countablyCompactSpace`,
  `TopologicalSpace.IsPseudocompleteSpace.of_completelyRegularSpace_isPseudocompact`,
  `BaireSpace.of_completelyRegularSpace_isPseudocompact`: fundamental classes of pseudocomplete
  spaces and Baire corollaries.
- `TopologicalSpace.IsQuasiregularSpace.pi`, `TopologicalSpace.exists_tail_pseudocomplete_piBase`,
  `TopologicalSpace.IsPseudocompleteSpace.pi`, `TopologicalSpace.instIsPseudocompleteSpacePi`,
  `baireSpace_pi_of_isPseudocompleteSpace`, `baireSpace_pi_of_completelyPseudoMetrizable`:
  Oxtoby's arbitrary Cartesian product theorem and Baire product corollaries.
- `UniformSpace.isPiBase_open_entourage_ball_diam`,
  `UniformSpace.IsPseudocompleteSpace.of_completeSpace_isCountablyGenerated`,
  `UniformSpace.baireSpace_of_completeSpace_isCountablyGenerated`,
  `UniformSpace.IsPseudocompleteSpace.of_completeSpace_totallyBounded`,
  `UniformSpace.baireSpace_of_completeSpace_totallyBounded`: complete uniform space criteria.
- `TopologicalSpace.isLocallyCountablePiBase_countableBasis_sdiff_empty_real`,
  `TopologicalSpace.not_isLocallyCountablePiBase_empty_real`,
  `TopologicalSpace.isPseudocompleteSpace_real`,
  `TopologicalSpace.isPseudocompleteSpace_unitInterval`,
  `TopologicalSpace.isPseudocompleteSpace_real_fun_real`, `baireSpace_real_fun_real`,
  `TopologicalSpace.not_isPseudocompleteSpace_rat`,
  `TopologicalSpace.not_isPseudocompleteSpace_cofiniteNat`: positive and negative witnesses.
-/

@[expose] public section

open Filter Set Topology

namespace TopologicalSpace

section LocallyCountablePiBase

variable {X : Type*} [TopologicalSpace X]

/-- A family $\mathcal{B}$ of subsets of a topological space $X$ is a *locally countable
$\pi$-base* if it is a $\pi$-base for $X$ and for every $U \in \mathcal{B}$ the subfamily
$\{V \in \mathcal{B} \mid V \subseteq U\}$ is countable. -/
def IsLocallyCountablePiBase (B : Set (Set X)) : Prop :=
  IsPiBase B ∧ ∀ U ∈ B, {V ∈ B | V ⊆ U}.Countable

/-- Definitional unfolding of `TopologicalSpace.IsLocallyCountablePiBase`. -/
lemma isLocallyCountablePiBase_def (B : Set (Set X)) :
    IsLocallyCountablePiBase B = (IsPiBase B ∧ ∀ U ∈ B, {V ∈ B | V ⊆ U}.Countable) :=
  rfl

/-- Logical characterization of `TopologicalSpace.IsLocallyCountablePiBase`. -/
@[simp, grind =]
lemma isLocallyCountablePiBase_iff {B : Set (Set X)} :
    IsLocallyCountablePiBase B ↔ IsPiBase B ∧ ∀ U ∈ B, {V ∈ B | V ⊆ U}.Countable :=
  Iff.rfl

/-- Every locally countable $\pi$-base is in particular a $\pi$-base. -/
lemma IsLocallyCountablePiBase.isPiBase {B : Set (Set X)} (hB : IsLocallyCountablePiBase B) :
    IsPiBase B :=
  hB.1

/-- In a locally countable $\pi$-base $\mathcal{B}$, every member $U \in \mathcal{B}$ contains
only countably many members of $\mathcal{B}$. -/
lemma IsLocallyCountablePiBase.countable_subset {B : Set (Set X)}
    (hB : IsLocallyCountablePiBase B) {U : Set X} (hU : U ∈ B) :
    {V ∈ B | V ⊆ U}.Countable :=
  hB.2 U hU

/-- Every countable $\pi$-base of a topological space is locally countable. -/
theorem IsPiBase.isLocallyCountablePiBase {B : Set (Set X)} (hB : IsPiBase B)
    (hBcount : B.Countable) : IsLocallyCountablePiBase B :=
  ⟨hB, fun _ _ ↦ hBcount.mono fun _ hV ↦ hV.1⟩

end LocallyCountablePiBase

end TopologicalSpace

namespace Homeomorph

open _root_.Set TopologicalSpace

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Direct image under a homeomorphism $e : X \simeq_t Y$ maps a locally countable $\pi$-base of
$X$ to a locally countable $\pi$-base of $Y$. -/
theorem isLocallyCountablePiBase_image (e : X ≃ₜ Y) {B : Set (Set X)}
    (hB : IsLocallyCountablePiBase B) :
    IsLocallyCountablePiBase ((Set.image e) '' B) := by
  refine ⟨e.isPiBase_image hB.isPiBase, ?_⟩
  rintro _ ⟨U, hU, rfl⟩
  have hsub : {W ∈ (Set.image e) '' B | W ⊆ e '' U} =
      (Set.image e) '' {V ∈ B | V ⊆ U} := by
    ext W
    simp only [mem_ofPred_eq, mem_image]
    constructor
    · rintro ⟨⟨V, hVB, rfl⟩, hVU⟩
      exact ⟨V, ⟨hVB, (Set.image_subset_image_iff e.injective).mp hVU⟩, rfl⟩
    · rintro ⟨V, ⟨hVB, hVU⟩, rfl⟩
      exact ⟨⟨V, hVB, rfl⟩, (Set.image_subset_image_iff e.injective).mpr hVU⟩
  rw [hsub]
  exact (hB.countable_subset hU).image _

/-- Under a homeomorphism $e : X \simeq_t Y$, the direct image of $\mathcal{B}$ is a locally
countable $\pi$-base in $Y$ if and only if $\mathcal{B}$ is a locally countable $\pi$-base in
$X$. -/
lemma isLocallyCountablePiBase_image_iff (e : X ≃ₜ Y) {B : Set (Set X)} :
    IsLocallyCountablePiBase ((Set.image e) '' B) ↔ IsLocallyCountablePiBase B := by
  refine ⟨fun h ↦ ?_, e.isLocallyCountablePiBase_image⟩
  have himg : (Set.image e.symm) '' ((Set.image e) '' B) = B := by
    rw [← image_comp, (by ext s; simp : (Set.image e.symm ∘ Set.image e) = id), image_id]
  exact himg ▸ e.symm.isLocallyCountablePiBase_image h

end Homeomorph

namespace TopologicalSpace

section PseudocompleteDefs

/-- A topological space $X$ is *pseudocomplete* (Oxtoby, 1961) if $X$ is quasiregular and admits a
sequence $(\mathcal{B}_n)_{n \in \mathbb{N}}$ of $\pi$-bases for $X$ such that every sequence
$(U_n)_{n \in \mathbb{N}}$ satisfying $U_n \in \mathcal{B}_n$ and
$\overline{U_{n+1}} \subseteq U_n$ for all $n \in \mathbb{N}$ has nonempty intersection. -/
class IsPseudocompleteSpace (X : Type*) [TopologicalSpace X] : Prop where
  /-- The space $X$ is quasiregular. -/
  isQuasiregularSpace : IsQuasiregularSpace X
  /-- There exists a sequence of $\pi$-bases for $X$ whose closure-nested chains have nonempty
  intersection. -/
  exists_piBase_seq :
    ∃ B : ℕ → Set (Set X), (∀ n, IsPiBase (B n)) ∧
      ∀ U : ℕ → Set X, (∀ n, U n ∈ B n) → (∀ n, closure (U (n + 1)) ⊆ U n) →
        (⋂ n, U n).Nonempty

/-- Unfolding characterization of `TopologicalSpace.IsPseudocompleteSpace`. -/
@[simp, grind =]
theorem isPseudocompleteSpace_iff {X : Type*} [TopologicalSpace X] :
    IsPseudocompleteSpace X ↔
      IsQuasiregularSpace X ∧
        ∃ B : ℕ → Set (Set X), (∀ n, IsPiBase (B n)) ∧
          ∀ U : ℕ → Set X, (∀ n, U n ∈ B n) → (∀ n, closure (U (n + 1)) ⊆ U n) →
            (⋂ n, U n).Nonempty :=
  ⟨fun h ↦ ⟨h.isQuasiregularSpace, h.exists_piBase_seq⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

variable {X : Type*} [TopologicalSpace X]

/-- Every pseudocomplete topological space is quasiregular. -/
theorem IsPseudocompleteSpace.isQuasiregular [IsPseudocompleteSpace X] :
    IsQuasiregularSpace X :=
  IsPseudocompleteSpace.isQuasiregularSpace

/-- Every empty topological space is vacuously pseudocomplete. -/
instance instIsPseudocompleteSpaceOfIsEmpty [IsEmpty X] : IsPseudocompleteSpace X where
  isQuasiregularSpace _ _ hUne := IsEmpty.elim ‹_› hUne.some
  exists_piBase_seq :=
    ⟨fun _ ↦ ∅, fun _ ↦ ⟨fun _ h ↦ False.elim h, fun _ _ hVne ↦ IsEmpty.elim ‹_› hVne.some⟩,
      fun _ hU _ ↦ False.elim (hU 0)⟩

end PseudocompleteDefs

end TopologicalSpace

namespace Homeomorph

open _root_.Set TopologicalSpace

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Transfer of `TopologicalSpace.IsPseudocompleteSpace` along a homeomorphism
$e : X \simeq_t Y$. -/
theorem isPseudocompleteSpace (e : X ≃ₜ Y) [IsPseudocompleteSpace X] :
    IsPseudocompleteSpace Y := by
  refine ⟨e.isQuasiregularSpace_iff.mp IsPseudocompleteSpace.isQuasiregular, ?_⟩
  obtain ⟨B, hBpi, hBnest⟩ := IsPseudocompleteSpace.exists_piBase_seq (X := X)
  refine ⟨fun n ↦ (Set.image e) '' (B n), fun n ↦ e.isPiBase_image (hBpi n), ?_⟩
  intro V hVmem hVnest
  choose U hUB hUV using fun n ↦ hVmem n
  have hUnest : ∀ n, closure (U (n + 1)) ⊆ U n := fun n x hx ↦ by
    have hxV : e x ∈ closure (V (n + 1)) := by
      rw [← hUV (n + 1), ← e.image_closure]
      exact mem_image_of_mem e hx
    have hxVn : e x ∈ V n := hVnest n hxV
    rw [← hUV n] at hxVn
    exact (e.injective.mem_set_image).mp hxVn
  obtain ⟨x, hxU⟩ := hBnest U hUB hUnest
  exact ⟨e x, mem_iInter.mpr fun n ↦ hUV n ▸ mem_image_of_mem e (mem_iInter.mp hxU n)⟩

/-- Homeomorphism invariance of `TopologicalSpace.IsPseudocompleteSpace`. -/
theorem isPseudocompleteSpace_iff (e : X ≃ₜ Y) :
    IsPseudocompleteSpace X ↔ IsPseudocompleteSpace Y :=
  ⟨fun _ ↦ e.isPseudocompleteSpace, fun _ ↦ e.symm.isPseudocompleteSpace⟩

end Homeomorph

namespace TopologicalSpace

section OxtobyBaire

/-- **Oxtoby's Baire theorem**: every pseudocomplete topological space is a Baire space. -/
instance (priority := 100) IsPseudocompleteSpace.toBaireSpace {X : Type*} [TopologicalSpace X]
    [IsPseudocompleteSpace X] : BaireSpace X := by
  classical
  refine ⟨fun f hf_open hf_dense ↦ dense_iff_inter_open.mpr fun W hWo hWne ↦ ?_⟩
  have hqr : IsQuasiregularSpace X := IsPseudocompleteSpace.isQuasiregular
  obtain ⟨B, hBpi, hBnest⟩ := IsPseudocompleteSpace.exists_piBase_seq (X := X)
  obtain ⟨U₀, hU₀_mem, hU₀_sub⟩ := (hBpi 0).exists_subset (hWo.inter (hf_open 0))
    ((hf_dense 0).inter_open_nonempty W hWo hWne)
  have hstep : ∀ (n : ℕ) (S : Set X), S ∈ B n → S ⊆ f n →
      ∃ S' : Set X, S' ∈ B (n + 1) ∧ S' ⊆ f (n + 1) ∧ closure S' ⊆ S := by
    intro n S hSB hSf
    obtain ⟨V, hVo, hVne, hVcl⟩ := hqr (S ∩ f (n + 1)) (((hBpi n).isOpen hSB).inter (hf_open _))
      ((hf_dense (n + 1)).inter_open_nonempty S ((hBpi n).isOpen hSB) ((hBpi n).nonempty hSB))
    obtain ⟨S', hS'B, hS'V⟩ := (hBpi (n + 1)).exists_subset hVo hVne
    have hS'cl : closure S' ⊆ S ∩ f (n + 1) := (closure_mono hS'V).trans hVcl
    exact ⟨S', hS'B, subset_closure.trans (hS'cl.trans inter_subset_right),
      hS'cl.trans inter_subset_left⟩
  let Usub : ∀ n : ℕ, {S : Set X // S ∈ B n ∧ S ⊆ f n} :=
    Nat.rec (motive := fun n ↦ {S : Set X // S ∈ B n ∧ S ⊆ f n})
      ⟨U₀, hU₀_mem, hU₀_sub.trans inter_subset_right⟩
      fun n prev ↦
        ⟨(hstep n prev.1 prev.2.1 prev.2.2).choose,
          (hstep n prev.1 prev.2.1 prev.2.2).choose_spec.1,
          (hstep n prev.1 prev.2.1 prev.2.2).choose_spec.2.1⟩
  let U : ℕ → Set X := fun n ↦ (Usub n).1
  have hUnest : ∀ n, closure (U (n + 1)) ⊆ U n :=
    fun n ↦ (hstep n (Usub n).1 (Usub n).2.1 (Usub n).2.2).choose_spec.2.2
  obtain ⟨x, hxU⟩ := hBnest U (fun n ↦ (Usub n).2.1) hUnest
  exact ⟨x, hU₀_sub (mem_iInter.mp hxU 0) |>.1,
    mem_iInter.mpr fun n ↦ (Usub n).2.2 (mem_iInter.mp hxU n)⟩

end OxtobyBaire

section SubspacesAndGDelta

variable {X : Type*} [TopologicalSpace X]

/-- Every dense subspace of a quasiregular topological space is quasiregular. -/
theorem IsQuasiregularSpace.of_dense (hX : IsQuasiregularSpace X) {s : Set X} (hs : Dense s) :
    IsQuasiregularSpace s := by
  intro U hUo hUne
  obtain ⟨W, hWo, hWU⟩ := isOpen_induced_iff.mp hUo
  have hWne : W.Nonempty := let ⟨x, hxU⟩ := hUne; ⟨x.1, (Set.ext_iff.mp hWU x).mpr hxU⟩
  obtain ⟨V, hVo, hVne, hVcl⟩ := hX W hWo hWne
  obtain ⟨y, hyV, hys⟩ := hs.inter_open_nonempty V hVo hVne
  refine ⟨Subtype.val ⁻¹' V, hVo.preimage continuous_subtype_val, ⟨⟨y, hys⟩, hyV⟩, ?_⟩
  exact (continuous_subtype_val.closure_preimage_subset V).trans
    (hWU ▸ preimage_mono hVcl)

/-- Every open subset of a quasiregular topological space is quasiregular in the subspace
topology. -/
theorem _root_.IsOpen.isQuasiregularSpace {s : Set X} (hs : IsOpen s)
    (hX : IsQuasiregularSpace X) : IsQuasiregularSpace s := by
  intro U hUo ⟨x, hxU⟩
  obtain ⟨V, hVo, ⟨y, hyV⟩, hVcl⟩ :=
    hX (Subtype.val '' U) (hs.isOpenMap_subtype_val U hUo) ⟨x.1, x, hxU, rfl⟩
  have hVs : V ⊆ s := (subset_closure.trans hVcl).trans (Subtype.coe_image_subset s U)
  refine ⟨Subtype.val ⁻¹' V, hVo.preimage continuous_subtype_val, ⟨⟨y, hVs hyV⟩, hyV⟩, ?_⟩
  have hpre : Subtype.val ⁻¹' (Subtype.val '' U) = U :=
    preimage_image_eq U Subtype.val_injective
  exact (continuous_subtype_val.closure_preimage_subset V).trans
    (hpre ▸ preimage_mono hVcl)

/-- Every open subset of a pseudocomplete topological space is pseudocomplete in the subspace
topology. -/
theorem _root_.IsOpen.isPseudocompleteSpace [IsPseudocompleteSpace X] {s : Set X}
    (hs : IsOpen s) : IsPseudocompleteSpace s := by
  classical
  have hqr : IsQuasiregularSpace X := IsPseudocompleteSpace.isQuasiregular
  refine ⟨hs.isQuasiregularSpace hqr, ?_⟩
  obtain ⟨B, hBpi, hBnest⟩ := IsPseudocompleteSpace.exists_piBase_seq (X := X)
  let Bs : ℕ → Set (Set s) := fun n ↦
    {U : Set s | ∃ V ∈ B n, closure V ⊆ s ∧ U = Subtype.val ⁻¹' V}
  refine ⟨Bs, fun n ↦ ⟨?_, ?_⟩, ?_⟩
  · rintro U ⟨V, hVB, hVcl, rfl⟩
    refine ⟨((hBpi n).isOpen hVB).preimage continuous_subtype_val, ?_⟩
    obtain ⟨x, hxV⟩ := (hBpi n).nonempty hVB
    exact ⟨⟨x, hVcl (subset_closure hxV)⟩, hxV⟩
  · intro W hWo ⟨x, hxW⟩
    obtain ⟨O, hOo, hVcl⟩ :=
      hqr (Subtype.val '' W) (hs.isOpenMap_subtype_val W hWo) ⟨x.1, x, hxW, rfl⟩
    obtain ⟨V, hVB, hVO⟩ := (hBpi n).exists_subset hOo hVcl.1
    have hVclW : closure V ⊆ Subtype.val '' W := (closure_mono hVO).trans hVcl.2
    refine ⟨Subtype.val ⁻¹' V,
      ⟨V, hVB, hVclW.trans (Subtype.coe_image_subset s W), rfl⟩, ?_⟩
    exact (preimage_mono (subset_closure.trans hVclW)).trans
      (preimage_image_eq W Subtype.val_injective).le
  · intro U hU hUnest
    choose V hVB hVcl hUV using hU
    have hVnest : ∀ n, closure (V (n + 1)) ⊆ V n := fun n y hy ↦ by
      have hy_s : y ∈ s := hVcl (n + 1) hy
      have himg : Subtype.val '' U (n + 1) = V (n + 1) := by
        rw [hUV (n + 1), Subtype.image_preimage_coe]
        exact inter_eq_right.mpr (subset_closure.trans (hVcl (n + 1)))
      have hy_cls : (⟨y, hy_s⟩ : s) ∈ closure (U (n + 1)) := by
        rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image, himg]
        exact hy
      have hy_Un : (⟨y, hy_s⟩ : s) ∈ U n := hUnest n hy_cls
      rwa [hUV n] at hy_Un
    obtain ⟨y, hy⟩ := hBnest V hVB hVnest
    have hy0 : y ∈ V 0 := mem_iInter.mp hy 0
    refine ⟨⟨y, hVcl 0 (subset_closure hy0)⟩, mem_iInter.mpr fun n ↦ ?_⟩
    rw [hUV n]
    exact mem_iInter.mp hy n

/-- **Oxtoby's dense $G_\delta$ theorem**: if $Y$ is quasiregular and admits a $\pi$-base
$\mathcal{B}$ whose members have countably compact closure in $Y$, then every dense $G_\delta$
subset $s \subseteq Y$ is pseudocomplete in the subspace topology. -/
theorem IsPseudocompleteSpace.of_isGδ_of_dense_of_countablyCompact {Y : Type*}
    [TopologicalSpace Y] (hY : IsQuasiregularSpace Y) {B : Set (Set Y)} (hB : IsPiBase B)
    (hBcc : ∀ V ∈ B, IsCountablyCompact (closure V)) {s : Set Y} (hs_dense : Dense s)
    (hs_gdelta : IsGδ s) : IsPseudocompleteSpace s := by
  classical
  refine ⟨hY.of_dense hs_dense, ?_⟩
  obtain ⟨G, hGo, hs_eq⟩ := hs_gdelta.eq_iInter_nat
  let Bn : ℕ → Set (Set s) := fun n ↦
    {U : Set s | ∃ V ∈ B, closure V ⊆ G n ∧ U = Subtype.val ⁻¹' V}
  refine ⟨Bn, fun n ↦ ⟨?_, ?_⟩, ?_⟩
  · rintro U ⟨V, hVB, -, rfl⟩
    refine ⟨(hB.isOpen hVB).preimage continuous_subtype_val, ?_⟩
    obtain ⟨y, hyV, hys⟩ := hs_dense.inter_open_nonempty V (hB.isOpen hVB) (hB.nonempty hVB)
    exact ⟨⟨y, hys⟩, hyV⟩
  · intro W hWo ⟨x, hxW⟩
    obtain ⟨O, hOo, hOW⟩ := isOpen_induced_iff.mp hWo
    have hxO : x.1 ∈ O := (Set.ext_iff.mp hOW x).mpr hxW
    have hxG : x.1 ∈ G n := mem_iInter.mp (hs_eq ▸ x.2) n
    obtain ⟨W₀, hW₀o, hW₀ne, hW₀cl⟩ := hY (O ∩ G n) (hOo.inter (hGo n)) ⟨x.1, hxO, hxG⟩
    obtain ⟨V, hVB, hVW₀⟩ := hB.exists_subset hW₀o hW₀ne
    have hVcl : closure V ⊆ O ∩ G n := (closure_mono hVW₀).trans hW₀cl
    refine ⟨Subtype.val ⁻¹' V, ⟨V, hVB, hVcl.trans inter_subset_right, rfl⟩, ?_⟩
    exact hOW ▸ preimage_mono (subset_closure.trans (hVcl.trans inter_subset_left))
  · intro U hU hUnest
    choose V hVB hVG hUV using hU
    have hcl_eq : ∀ n, closure (V n ∩ s) = closure (V n) := fun n ↦
      (closure_mono inter_subset_left).antisymm
        (closure_minimal (hs_dense.open_subset_closure_inter (hB.isOpen (hVB n)))
          isClosed_closure)
    have hVstep : ∀ n, closure (V (n + 1)) ⊆ closure (V n) := fun n ↦ by
      rw [← hcl_eq (n + 1), ← hcl_eq n]
      refine closure_mono ?_
      have hsub : Subtype.val '' U (n + 1) ⊆ Subtype.val '' U n :=
        image_mono (subset_closure.trans (hUnest n))
      rw [hUV (n + 1), hUV n, Subtype.image_preimage_coe, Subtype.image_preimage_coe,
        inter_comm s, inter_comm s] at hsub
      exact hsub
    have hVle0 : ∀ n, closure (V n) ⊆ closure (V 0) :=
      fun n ↦ Nat.rec Subset.rfl (fun k ih ↦ (hVstep k).trans ih) n
    let E : Set Y := closure (V 0)
    let F : ℕ → Set E := fun n ↦ ((↑) : E → Y) ⁻¹' closure (V n)
    have hFne : ∀ n, (F n).Nonempty := fun n ↦ by
      obtain ⟨z, hz⟩ := (hB.nonempty (hVB n)).closure
      exact ⟨⟨z, hVle0 n hz⟩, hz⟩
    obtain ⟨⟨y, hyE⟩, hyF⟩ :=
      (isCountablyCompact_iff_nested_closed_iInter_nonempty.mp (hBcc (V 0) (hVB 0)))
        F hFne (fun _ ↦ isClosed_closure.preimage continuous_subtype_val)
        (fun n _ hx ↦ hVstep n hx)
    have hy_mem : ∀ n, y ∈ closure (V n) := fun n ↦ mem_iInter.mp hyF n
    have hys : y ∈ s := hs_eq.symm ▸ mem_iInter.mpr fun n ↦ hVG n (hy_mem n)
    refine ⟨⟨y, hys⟩, mem_iInter.mpr fun n ↦ ?_⟩
    have hy_clU : (⟨y, hys⟩ : s) ∈ closure (U (n + 1)) := by
      rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image]
      have himg : Subtype.val '' U (n + 1) = V (n + 1) ∩ s := by
        rw [hUV (n + 1), Subtype.image_preimage_coe, inter_comm]
      rw [himg, hcl_eq (n + 1)]
      exact hy_mem (n + 1)
    exact hUnest n hy_clU

end SubspacesAndGDelta

section FundamentalClasses

/-- Every completely pseudometrizable topological space is pseudocomplete. -/
theorem IsPseudocompleteSpace.of_completelyPseudoMetrizable {X : Type*} [TopologicalSpace X]
    [IsCompletelyPseudoMetrizableSpace X] : IsPseudocompleteSpace X := by
  classical
  let _ := upgradeIsCompletelyPseudoMetrizable X
  refine ⟨IsQuasiregularSpace.of_regularSpace, ?_⟩
  let B : ℕ → Set (Set X) := fun n ↦
    {S : Set X | ∃ (x : X) (r : ℝ), 0 < r ∧ r < 1 / ((n : ℝ) + 1) ∧ S = Metric.ball x r}
  refine ⟨B, fun n ↦ ⟨?_, ?_⟩, ?_⟩
  · rintro _ ⟨x, r, hr, -, rfl⟩
    exact ⟨Metric.isOpen_ball, ⟨x, Metric.mem_ball_self hr⟩⟩
  · intro V hVo ⟨x, hxV⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hVo x hxV
    set r : ℝ := min (ε / 2) (1 / (2 * ((n : ℝ) + 1)))
    have hr_pos : 0 < r := lt_min (half_pos hε) (by positivity)
    have hr_lt : r < 1 / ((n : ℝ) + 1) := by
      refine (min_le_right _ _).trans_lt ?_
      have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      exact div_lt_div_of_pos_left one_pos hn (by linarith)
    exact ⟨Metric.ball x r, ⟨x, r, hr_pos, hr_lt, rfl⟩,
      (Metric.ball_subset_ball ((min_le_left _ _).trans_lt (half_lt_self hε)).le).trans hball⟩
  · intro U hU hUnest
    choose x r hr_pos hr_lt hUr using hU
    have hU_mono : ∀ ⦃n m⦄, n ≤ m → U m ⊆ U n := fun n m hnm ↦ by
      induction hnm with
      | refl => exact Subset.rfl
      | step _ ih => exact (subset_closure.trans (hUnest _)).trans ih
    have hx_cauchy : CauchySeq x := Metric.cauchySeq_iff.mpr fun ε hε ↦ by
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt (half_pos hε)
      refine ⟨N, fun m hm k hk ↦ ?_⟩
      have hxm : dist (x m) (x N) < r N := by
        have hmem : x m ∈ U N := hU_mono hm (hUr m ▸ Metric.mem_ball_self (hr_pos m))
        rwa [hUr N, Metric.mem_ball] at hmem
      have hxk : dist (x k) (x N) < r N := by
        have hmem : x k ∈ U N := hU_mono hk (hUr k ▸ Metric.mem_ball_self (hr_pos k))
        rwa [hUr N, Metric.mem_ball] at hmem
      calc
        dist (x m) (x k) ≤ dist (x m) (x N) + dist (x N) (x k) := dist_triangle _ _ _
        _ = dist (x m) (x N) + dist (x k) (x N) := by rw [dist_comm (x N) (x k)]
        _ < r N + r N := add_lt_add hxm hxk
        _ < 1 / ((N : ℝ) + 1) + 1 / ((N : ℝ) + 1) := add_lt_add (hr_lt N) (hr_lt N)
        _ < ε := by linarith
    obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hx_cauchy
    refine ⟨z, mem_iInter.mpr fun n ↦ hUnest n ?_⟩
    refine isClosed_closure.mem_of_tendsto hz <|
      (eventually_ge_atTop (n + 1)).mono fun m hm ↦ subset_closure ?_
    exact hU_mono hm (hUr m ▸ Metric.mem_ball_self (hr_pos m))

/-- Every locally compact regular topological space is pseudocomplete. -/
theorem IsPseudocompleteSpace.of_regularSpace_locallyCompactSpace {X : Type*}
    [TopologicalSpace X] [RegularSpace X] [LocallyCompactSpace X] :
    IsPseudocompleteSpace X := by
  refine ⟨IsQuasiregularSpace.of_regularSpace, ?_⟩
  let B : Set (Set X) := {U : Set X | IsOpen U ∧ U.Nonempty ∧ IsCompact (closure U)}
  refine ⟨fun _ ↦ B, fun _ ↦ ⟨fun _ hU ↦ ⟨hU.1, hU.2.1⟩, fun V hVo ⟨x, hxV⟩ ↦ ?_⟩, ?_⟩
  · obtain ⟨U, hUo, hxU, hUV, hUc⟩ := exists_open_between_and_isCompact_closure
      isCompact_singleton hVo (singleton_subset_iff.mpr hxV)
    exact ⟨U, ⟨hUo, ⟨x, hxU rfl⟩, hUc⟩, subset_closure.trans hUV⟩
  · intro U hU hUnest
    obtain ⟨z, hz⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (fun n ↦ closure (U n)) (fun n ↦ (hUnest n).trans subset_closure)
      (fun n ↦ (hU n).2.1.closure) (hU 0).2.2 (fun _ ↦ isClosed_closure)
    exact ⟨z, mem_iInter.mpr fun n ↦ hUnest n (mem_iInter.mp hz (n + 1))⟩

/-- Every regular feebly compact topological space is pseudocomplete. -/
theorem IsPseudocompleteSpace.of_regularSpace_feeblyCompactSpace {X : Type*}
    [TopologicalSpace X] [RegularSpace X] [FeeblyCompactSpace X] :
    IsPseudocompleteSpace X := by
  refine ⟨IsQuasiregularSpace.of_regularSpace,
    ⟨fun _ ↦ {U : Set X | IsOpen U ∧ U.Nonempty},
      fun _ ↦ isPiBase_setOf_isOpen_and_nonempty, fun U hU hUnest ↦ ?_⟩⟩
  have hanti : Antitone U := antitone_nat_of_succ_le fun n ↦ subset_closure.trans (hUnest n)
  obtain ⟨z, hz⟩ := feeblyCompactSpace_iff_antitone_open_closure_nonempty.mp inferInstance U
    (fun n ↦ (hU n).1) (fun n ↦ (hU n).2) hanti
  exact ⟨z, mem_iInter.mpr fun n ↦ hUnest n (mem_iInter.mp hz (n + 1))⟩

/-- Every regular countably compact topological space is pseudocomplete. -/
theorem IsPseudocompleteSpace.of_regularSpace_countablyCompactSpace {X : Type*}
    [TopologicalSpace X] [RegularSpace X] [CountablyCompactSpace X] :
    IsPseudocompleteSpace X :=
  IsPseudocompleteSpace.of_regularSpace_feeblyCompactSpace

/-- Every regular countably compact topological space is a Baire space. -/
theorem _root_.BaireSpace.of_regularSpace_countablyCompactSpace {X : Type*}
    [TopologicalSpace X] [RegularSpace X] [CountablyCompactSpace X] : BaireSpace X :=
  have := IsPseudocompleteSpace.of_regularSpace_countablyCompactSpace (X := X)
  IsPseudocompleteSpace.toBaireSpace

/-- Every completely regular pseudocompact topological space is pseudocomplete. -/
theorem IsPseudocompleteSpace.of_completelyRegularSpace_isPseudocompact {X : Type*}
    [TopologicalSpace X] [CompletelyRegularSpace X] [IsPseudocompact X] :
    IsPseudocompleteSpace X :=
  have := FeeblyCompactSpace.of_isPseudocompact (X := X)
  IsPseudocompleteSpace.of_regularSpace_feeblyCompactSpace

/-- Every completely regular pseudocompact topological space is a Baire space. -/
theorem _root_.BaireSpace.of_completelyRegularSpace_isPseudocompact {X : Type*}
    [TopologicalSpace X] [CompletelyRegularSpace X] [IsPseudocompact X] : BaireSpace X :=
  have := IsPseudocompleteSpace.of_completelyRegularSpace_isPseudocompact (X := X)
  IsPseudocompleteSpace.toBaireSpace

end FundamentalClasses

section Products

/-- An arbitrary Cartesian product of quasiregular topological spaces is quasiregular. -/
theorem IsQuasiregularSpace.pi {ι : Type*} {X : ι → Type*}
    [∀ i, TopologicalSpace (X i)] (hX : ∀ i, IsQuasiregularSpace (X i)) :
    IsQuasiregularSpace (∀ i, X i) := by
  classical
  intro W hWo ⟨x, hxW⟩
  obtain ⟨F, U, hU, hUW⟩ := isOpen_pi_iff.mp hWo x hxW
  choose V_raw hVo hVne hVcl using fun (i : ι) (hi : i ∈ F) ↦
    hX i (U i) (hU i hi).1 ⟨x i, (hU i hi).2⟩
  let V : ∀ i, Set (X i) := fun i ↦ if hi : i ∈ F then V_raw i hi else Set.univ
  have hVo' : ∀ i ∈ F, IsOpen (V i) := fun i hi ↦ by simpa [V, hi] using hVo i hi
  have hVne' : ∀ i, (V i).Nonempty := fun i ↦ by
    by_cases hi : i ∈ F
    · simpa [V, hi] using hVne i hi
    · simpa [V, hi] using ⟨x i, trivial⟩
  choose y hy using hVne'
  refine ⟨(F : Set ι).pi V, isOpen_set_pi F.finite_toSet hVo', ⟨y, fun i _ ↦ hy i⟩, ?_⟩
  rw [closure_pi_set]
  refine (Set.pi_mono fun i hi ↦ ?_).trans hUW
  have hiF : i ∈ F := hi
  have hVi : V i = V_raw i hiF := by simp [V, hiF]
  rw [hVi]
  exact hVcl i hiF

/-- Every pseudocomplete space $Y$ admits a sequence $(\mathcal{C}_n)_{n \in \mathbb{N}}$ of
$\pi$-bases such that for every starting index $m_0 \in \mathbb{N}$, any closure-nested tail
sequence $(U_n)_{n \ge m_0}$ with $U_n \in \mathcal{C}_n$ has nonempty intersection. -/
theorem exists_tail_pseudocomplete_piBase {Y : Type*} [TopologicalSpace Y]
    [IsPseudocompleteSpace Y] :
    ∃ C : ℕ → Set (Set Y), (∀ n, IsPiBase (C n)) ∧
      ∀ (m₀ : ℕ) (U : ℕ → Set Y),
        (∀ n ≥ m₀, U n ∈ C n) → (∀ n ≥ m₀, closure (U (n + 1)) ⊆ U n) →
          (⋂ n ≥ m₀, U n).Nonempty := by
  have hqr : IsQuasiregularSpace Y := IsPseudocompleteSpace.isQuasiregular
  obtain ⟨B, hBpi, hBnest⟩ := IsPseudocompleteSpace.exists_piBase_seq (X := Y)
  let C : ℕ → Set (Set Y) := fun n ↦
    Nat.rec (B 0) (fun k prev ↦ {V ∈ B (k + 1) | ∃ U ∈ prev, closure V ⊆ U}) n
  have hC_sub : ∀ n, C n ⊆ B n := fun n ↦ by
    cases n with
    | zero => exact Subset.rfl
    | succ k => exact fun _ h ↦ h.1
  have hCpi : ∀ n, IsPiBase (C n) := fun n ↦ by
    induction n with
    | zero => exact hBpi 0
    | succ k ih =>
      refine ⟨fun V hV ↦ ⟨(hBpi (k + 1)).isOpen hV.1, (hBpi (k + 1)).nonempty hV.1⟩, ?_⟩
      intro W hWo hWne
      obtain ⟨U, hUC, hUW⟩ := ih.exists_subset hWo hWne
      obtain ⟨O, hOo, hOne, hOcl⟩ := hqr U (ih.isOpen hUC) (ih.nonempty hUC)
      obtain ⟨V, hVB, hVO⟩ := (hBpi (k + 1)).exists_subset hOo hOne
      have hVclU : closure V ⊆ U := (closure_mono hVO).trans hOcl
      exact ⟨V, ⟨hVB, U, hUC, hVclU⟩, hVO.trans (subset_closure.trans (hOcl.trans hUW))⟩
  have hext : ∀ (m₀ : ℕ) (U : ℕ → Set Y),
      (∀ n ≥ m₀, U n ∈ C n) → (∀ n ≥ m₀, closure (U (n + 1)) ⊆ U n) →
        ∃ V : ℕ → Set Y,
          (∀ n, V n ∈ B n) ∧ (∀ n, closure (V (n + 1)) ⊆ V n) ∧ ∀ n ≥ m₀, V n = U n := by
    intro m₀
    induction m₀ with
    | zero =>
      intro U hUC hUnest
      exact ⟨U, fun n ↦ hC_sub n (hUC n (Nat.zero_le n)),
        fun n ↦ hUnest n (Nat.zero_le n), fun _ _ ↦ rfl⟩
    | succ k ih =>
      intro U hUC hUnest
      obtain ⟨U₀, hU₀C, hU₀cl⟩ := (hUC (k + 1) (le_refl _)).2
      let U' : ℕ → Set Y := fun n ↦ if n = k then U₀ else U n
      have hU'C : ∀ n ≥ k, U' n ∈ C n := fun n hn ↦ by
        rcases eq_or_lt_of_le hn with rfl | hgt
        · simpa [U'] using hU₀C
        · simpa [U', Nat.ne_of_gt hgt] using hUC n hgt
      have hU'nest : ∀ n ≥ k, closure (U' (n + 1)) ⊆ U' n := fun n hn ↦ by
        have hne1 : n + 1 ≠ k := by omega
        rcases eq_or_lt_of_le hn with rfl | hgt
        · simpa [U', hne1] using hU₀cl
        · simpa [U', Nat.ne_of_gt hgt, hne1] using hUnest n hgt
      obtain ⟨V, hVB, hVnest, hVU'⟩ := ih U' hU'C hU'nest
      exact ⟨V, hVB, hVnest, fun n hn ↦ by
        have hne : n ≠ k := Nat.ne_of_gt hn
        simpa [U', hne] using hVU' n (Nat.le_of_succ_le hn)⟩
  refine ⟨C, hCpi, fun m₀ U hUC hUnest ↦ ?_⟩
  obtain ⟨V, hVB, hVnest, hVU⟩ := hext m₀ U hUC hUnest
  obtain ⟨y, hy⟩ := hBnest V hVB hVnest
  exact ⟨y, mem_iInter₂.mpr fun n hn ↦ hVU n hn ▸ mem_iInter.mp hy n⟩

/-- **Oxtoby's product theorem**: an arbitrary Cartesian product of pseudocomplete topological
spaces is pseudocomplete. -/
theorem IsPseudocompleteSpace.pi {ι : Type*} {X : ι → Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, IsPseudocompleteSpace (X i)] :
    IsPseudocompleteSpace (∀ i, X i) := by
  classical
  by_cases hEmpty : IsEmpty (∀ i, X i)
  · infer_instance
  · have hNe : ∀ i, Nonempty (X i) := fun i ↦
      ⟨(not_isEmpty_iff.mp hEmpty).some i⟩
    have hqr : IsQuasiregularSpace (∀ i, X i) :=
      IsQuasiregularSpace.pi fun i ↦ IsPseudocompleteSpace.isQuasiregular
    choose C hCpi hCtail using fun i ↦ exists_tail_pseudocomplete_piBase (Y := X i)
    let BProd : ℕ → Set (Set (∀ i, X i)) := fun n ↦
      {S : Set (∀ i, X i) | ∃ (f : ∀ i, Set (X i)) (F : Finset ι),
        (∀ i ∈ F, f i ∈ C i n) ∧ (∀ i ∉ F, f i = Set.univ) ∧ S = Set.univ.pi f}
    refine ⟨hqr, BProd, fun n ↦ ⟨?_, ?_⟩, ?_⟩
    · rintro _ ⟨f, F, hfF, hf_univ, rfl⟩
      have heq : Set.univ.pi f = (F : Set ι).pi f := by
        ext x
        simp only [Set.mem_pi, mem_univ, true_implies, Finset.mem_coe]
        exact ⟨fun h i _ ↦ h i, fun h i ↦ if hi : i ∈ F then h i hi else (hf_univ i hi).symm ▸ ⟨⟩⟩
      have hopen : IsOpen (Set.univ.pi f) := by
        rw [heq]
        exact isOpen_set_pi F.finite_toSet fun i hi ↦ (hCpi i n).isOpen (hfF i hi)
      have hne_i : ∀ i, (f i).Nonempty := fun i ↦ by
        by_cases hi : i ∈ F
        · exact (hCpi i n).nonempty (hfF i hi)
        · rw [hf_univ i hi]; exact Set.univ_nonempty
      choose x hx using hne_i
      exact ⟨hopen, ⟨x, fun i _ ↦ hx i⟩⟩
    · intro W hWo ⟨x, hxW⟩
      obtain ⟨F, U, hU, hUW⟩ := isOpen_pi_iff.mp hWo x hxW
      choose g hgC hgU using fun (i : ι) (hi : i ∈ F) ↦
        (hCpi i n).exists_subset (hU i hi).1 ⟨x i, (hU i hi).2⟩
      let f : ∀ i, Set (X i) := fun i ↦ if hi : i ∈ F then g i hi else Set.univ
      refine ⟨Set.univ.pi f, ⟨f, F, fun i hi ↦ by simpa [f, hi] using hgC i hi,
        fun i hi ↦ by simp [f, hi], rfl⟩, ?_⟩
      have hsub : Set.univ.pi f ⊆ (F : Set ι).pi U := fun z hz i hi ↦ by
        have hzi : z i ∈ f i := hz i (mem_univ i)
        have hiF : i ∈ F := hi
        have hfi : f i = g i hiF := by simp [f, hiF]
        rw [hfi] at hzi
        exact hgU i hiF hzi
      exact hsub.trans hUW
    · intro U hU hUnest
      choose f F hfF hfuniv hUeq using hU
      have hfn_ne : ∀ n i, (f n i).Nonempty := fun n i ↦ by
        by_cases hi : i ∈ F n
        · exact (hCpi i n).nonempty (hfF n i hi)
        · rw [hfuniv n i hi]; exact Set.univ_nonempty
      have hf_nest : ∀ n i, closure (f (n + 1) i) ⊆ f n i := fun n i ↦ by
        have hpi_sub : Set.univ.pi (fun j ↦ closure (f (n + 1) j)) ⊆ Set.univ.pi (f n) := by
          rw [← closure_pi_set, ← hUeq (n + 1), ← hUeq n]
          exact hUnest n
        rcases univ_pi_subset_univ_pi_iff.mp hpi_sub with hsub | ⟨j, hj_empty⟩
        · exact hsub i
        · exact False.elim ((hfn_ne (n + 1) j).closure.ne_empty hj_empty)
      have hy_ex : ∀ i, ∃ y : X i, ∀ n, y ∈ f n i := fun i ↦ by
        have hf_anti : ∀ ⦃a b⦄, a ≤ b → f b i ⊆ f a i := fun a b hab ↦ by
          induction hab with
          | refl => exact Subset.rfl
          | step _ ih => exact (subset_closure.trans (hf_nest _ i)).trans ih
        by_cases hall : ∀ n, f n i = Set.univ
        · exact ⟨(hNe i).some, fun n ↦ by rw [hall n]; exact trivial⟩
        · push Not at hall
          obtain ⟨m₀, hm₀⟩ := hall
          have hmem_tail : ∀ n ≥ m₀, f n i ≠ Set.univ ∧ f n i ∈ C i n := by
            intro n hn
            induction n, hn using Nat.le_induction with
            | base =>
              have hiF : i ∈ F m₀ := by_contra fun hi ↦ hm₀ (hfuniv m₀ i hi)
              exact ⟨hm₀, hfF m₀ i hiF⟩
            | succ k hk ih =>
              have hne : f (k + 1) i ≠ Set.univ := fun heq ↦
                ih.1 (eq_univ_of_univ_subset (heq ▸ hf_anti (Nat.le_succ k)))
              have hiF : i ∈ F (k + 1) := by_contra fun hi ↦ hne (hfuniv (k + 1) i hi)
              exact ⟨hne, hfF (k + 1) i hiF⟩
          obtain ⟨y, hy⟩ := hCtail i m₀ (fun n ↦ f n i)
            (fun n hn ↦ (hmem_tail n hn).2) (fun n _ ↦ hf_nest n i)
          refine ⟨y, fun n ↦ ?_⟩
          rcases le_or_gt m₀ n with hle | hlt
          · exact mem_iInter₂.mp hy n hle
          · exact hf_anti hlt.le (mem_iInter₂.mp hy m₀ le_rfl)
      choose y hy using hy_ex
      exact ⟨y, mem_iInter.mpr fun n ↦ hUeq n ▸ fun i _ ↦ hy i n⟩

/-- An arbitrary Cartesian product of pseudocomplete topological spaces is pseudocomplete. -/
instance instIsPseudocompleteSpacePi {ι : Type*} {X : ι → Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, IsPseudocompleteSpace (X i)] :
    IsPseudocompleteSpace (∀ i, X i) :=
  IsPseudocompleteSpace.pi

/-- An arbitrary Cartesian product of pseudocomplete spaces is a Baire space. -/
theorem _root_.baireSpace_pi_of_isPseudocompleteSpace {ι : Type*} {X : ι → Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, IsPseudocompleteSpace (X i)] :
    BaireSpace (∀ i, X i) :=
  IsPseudocompleteSpace.toBaireSpace

/-- An arbitrary Cartesian product of completely pseudometrizable spaces is a Baire space. -/
theorem _root_.baireSpace_pi_of_completelyPseudoMetrizable {ι : Type*} {X : ι → Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, IsCompletelyPseudoMetrizableSpace (X i)] :
    BaireSpace (∀ i, X i) :=
  have : ∀ i, IsPseudocompleteSpace (X i) := fun _ ↦
    IsPseudocompleteSpace.of_completelyPseudoMetrizable
  baireSpace_pi_of_isPseudocompleteSpace

end Products

end TopologicalSpace

namespace UniformSpace

open TopologicalSpace
open scoped Uniformity SetRel

/-- In a uniform space $X$, for any entourage $W \in \mathcal{U}_X$, the family of open entourage
balls $V[x]$ whose self-product $V[x] \times V[x]$ lies inside $W$ forms a $\pi$-base for $X$. -/
theorem isPiBase_open_entourage_ball_diam {X : Type*} [UniformSpace X] {W : SetRel X X}
    (hW : W ∈ 𝓤 X) :
    IsPiBase
      {S : Set X | ∃ (x : X) (V : SetRel X X),
        V ∈ 𝓤 X ∧ IsOpen V ∧ (SetRel.ball V x) ×ˢ (SetRel.ball V x) ⊆ W ∧
          S = SetRel.ball V x} := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨x, V, hV, hVo, -, rfl⟩
    exact ⟨isOpen_ball x hVo, ⟨x, refl_mem_uniformity hV⟩⟩
  · intro O hOo ⟨x, hxO⟩
    obtain ⟨U, hU, -, hUO⟩ := isOpen_iff_isOpen_ball_subset.mp hOo x hxO
    obtain ⟨V, hV, hVo, hVsym, hVcomp⟩ := comp_open_symm_mem_uniformity_sets (inter_mem hW hU)
    have hVVW : (SetRel.ball V x) ×ˢ (SetRel.ball V x) ⊆ W := by
      rintro ⟨y, z⟩ ⟨hy, hz⟩
      exact (hVcomp (SetRel.prodMk_mem_comp hy (SetRel.symm V hz))).1
    have hVO : SetRel.ball V x ⊆ O := fun y hy ↦ by
      have hyU : (y, x) ∈ U :=
        (hVcomp (SetRel.prodMk_mem_comp hy (refl_mem_uniformity hV))).2
      exact hUO hyU
    exact ⟨SetRel.ball V x, ⟨x, V, hV, hVo, hVVW, rfl⟩, hVO⟩

/-- Every complete uniform space with a countably generated uniformity filter is pseudocomplete. -/
theorem IsPseudocompleteSpace.of_completeSpace_isCountablyGenerated {X : Type*} [UniformSpace X]
    [CompleteSpace X] [Filter.IsCountablyGenerated (𝓤 X)] : IsPseudocompleteSpace X := by
  refine ⟨IsQuasiregularSpace.of_regularSpace, ?_⟩
  obtain ⟨W, _, hWbasis⟩ := (𝓤 X).exists_antitone_seq
  let B : ℕ → Set (Set X) := fun n ↦
    {S : Set X | ∃ (x : X) (V : SetRel X X),
      V ∈ 𝓤 X ∧ IsOpen V ∧ (SetRel.ball V x) ×ˢ (SetRel.ball V x) ⊆ W n ∧
        S = SetRel.ball V x}
  refine ⟨B, fun n ↦ isPiBase_open_entourage_ball_diam (hWbasis.2 ⟨n, Subset.rfl⟩), ?_⟩
  intro U hU hUnest
  choose x V hV hVo hUW hUeq using hU
  have hU_mono : ∀ ⦃n m⦄, n ≤ m → U m ⊆ U n := fun n m hnm ↦ by
    induction hnm with
    | refl => exact Subset.rfl
    | step _ ih => exact (subset_closure.trans (hUnest _)).trans ih
  have hx_mem : ∀ n, x n ∈ U n := fun n ↦ by
    rw [hUeq n]
    exact refl_mem_uniformity (hV n)
  have hx_cauchy : CauchySeq x :=
    cauchySeq_of_controlled W (fun s hs ↦ hWbasis.1 hs) fun N m k hm hk ↦ by
      have hxm : x m ∈ U N := hU_mono hm (hx_mem m)
      have hxk : x k ∈ U N := hU_mono hk (hx_mem k)
      rw [hUeq N] at hxm hxk
      exact hUW N ⟨hxm, hxk⟩
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hx_cauchy
  refine ⟨z, mem_iInter.mpr fun n ↦ hUnest n ?_⟩
  refine isClosed_closure.mem_of_tendsto hz <|
    (eventually_ge_atTop (n + 1)).mono fun m hm ↦ subset_closure ?_
  exact hU_mono hm (hx_mem m)

/-- Every complete uniform space with a countably generated uniformity filter is a Baire space. -/
theorem baireSpace_of_completeSpace_isCountablyGenerated {X : Type*} [UniformSpace X]
    [CompleteSpace X] [Filter.IsCountablyGenerated (𝓤 X)] : BaireSpace X :=
  have := IsPseudocompleteSpace.of_completeSpace_isCountablyGenerated (X := X)
  IsPseudocompleteSpace.toBaireSpace

/-- Every complete totally bounded uniform space is pseudocomplete. -/
theorem IsPseudocompleteSpace.of_completeSpace_totallyBounded {X : Type*} [UniformSpace X]
    [CompleteSpace X] (htb : TotallyBounded (Set.univ : Set X)) : IsPseudocompleteSpace X :=
  have : CompactSpace X := ⟨htb.isCompact_of_isClosed isClosed_univ⟩
  IsPseudocompleteSpace.of_regularSpace_locallyCompactSpace

/-- Every complete totally bounded uniform space is a Baire space. -/
theorem baireSpace_of_completeSpace_totallyBounded {X : Type*} [UniformSpace X]
    [CompleteSpace X] (htb : TotallyBounded (Set.univ : Set X)) : BaireSpace X :=
  have := IsPseudocompleteSpace.of_completeSpace_totallyBounded htb
  IsPseudocompleteSpace.toBaireSpace

end UniformSpace

namespace TopologicalSpace

section Witnesses

/-- Non-vacuity witness for `TopologicalSpace.IsLocallyCountablePiBase`: removing $\emptyset$ from
a countable topological basis of $\mathbb{R}$ gives a locally countable $\pi$-base. -/
theorem isLocallyCountablePiBase_countableBasis_sdiff_empty_real :
    IsLocallyCountablePiBase (countableBasis ℝ \ {∅}) :=
  (isBasis_countableBasis ℝ).isPiBase_sdiff_empty.isLocallyCountablePiBase
    ((countable_countableBasis ℝ).mono Set.sdiff_subset)

/-- Non-tautology witness for `TopologicalSpace.IsLocallyCountablePiBase`: the empty family is
not a locally countable $\pi$-base on $\mathbb{R}$. -/
theorem not_isLocallyCountablePiBase_empty_real :
    ¬ IsLocallyCountablePiBase (∅ : Set (Set ℝ)) :=
  fun h ↦ not_isPiBase_empty_real h.isPiBase

/-- Positive witness: the Euclidean real line $\mathbb{R}$ is pseudocomplete. -/
theorem isPseudocompleteSpace_real : IsPseudocompleteSpace ℝ :=
  IsPseudocompleteSpace.of_completelyPseudoMetrizable

/-- Positive witness: the compact unit interval `unitInterval` is pseudocomplete. -/
theorem isPseudocompleteSpace_unitInterval : IsPseudocompleteSpace unitInterval :=
  IsPseudocompleteSpace.of_regularSpace_locallyCompactSpace

/-- Positive witness: the uncountable product space $\mathbb{R} \to \mathbb{R}$ is
pseudocomplete. -/
theorem isPseudocompleteSpace_real_fun_real : IsPseudocompleteSpace (ℝ → ℝ) :=
  have : IsPseudocompleteSpace ℝ := isPseudocompleteSpace_real
  IsPseudocompleteSpace.pi

/-- Positive witness: the uncountable product space $\mathbb{R} \to \mathbb{R}$ is a Baire
space. -/
theorem _root_.baireSpace_real_fun_real : BaireSpace (ℝ → ℝ) :=
  have : IsPseudocompleteSpace ℝ := isPseudocompleteSpace_real
  baireSpace_pi_of_isPseudocompleteSpace

/-- Negative witness: the rational space $\mathbb{Q}$ is not pseudocomplete because it is not a
Baire space. -/
theorem not_isPseudocompleteSpace_rat : ¬ IsPseudocompleteSpace ℚ := fun _ ↦
  not_baireSpace_rat IsPseudocompleteSpace.toBaireSpace

/-- Negative witness: `CofiniteTopology ℕ` is not pseudocomplete because it is not
quasiregular. -/
theorem not_isPseudocompleteSpace_cofiniteNat :
    ¬ IsPseudocompleteSpace (CofiniteTopology ℕ) := fun _ ↦
  not_isQuasiregularSpace_cofiniteNat IsPseudocompleteSpace.isQuasiregular

end Witnesses

end TopologicalSpace
