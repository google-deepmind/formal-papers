module

public import Mathlib.Topology.UnitInterval

import TauCeti.Topology.Continuum

/-!
# Continua, the Šura-Bura Theorem, Monotone Surjections, and Topological Rigidity

This module develops foundational results in continuum theory and point-set connectedness:
continua, subcontinua, and cut-points (reusing `TauCeti.isConnected_iInter_of_directed` for
downward-directed intersections of continua); the Šura-Bura clopen separation theorem on compact
Hausdorff spaces; Whyburn monotone maps, monotone surjections, closed monotone surjections, and
descent of `SecondCountableTopology` along closed continuous surjections with compact fibers; and
characterizations and witnesses for topologically rigid spaces.

## Main declarations

- `IsContinuum`, `IsSubcontinuum`, `Set.IsCutPoint`, `IsContinuum.image`, `IsSubcontinuum.image`,
  `IsContinuum.of_closure`, `isContinuum_iInter_of_directed`,
  `IsConnected.subset_or_subset_of_separated`, `IsConnected.union_of_separated_compl`,
  `IsContinuum.union_of_separated_compl`, `Set.isCutPoint_univ_unitInterval_iff`.
- `exists_isClopen_bipartition_of_saturated_isClosed`,
  `exists_isClopen_bipartition_of_connectedComponent_ne`.
- `HasPreconnectedFibers`, `IsMonotoneSurjection`, `IsClosedMonotoneSurjection`,
  `isPreconnected_preimage_of_isClosedMap`, `isConnected_preimage_of_isMonotoneSurjection`,
  `IsMonotoneSurjection.comp_of_isClosedMap`, `IsClosedMonotoneSurjection.comp`,
  `IsMonotoneSurjection.comp_of_compact_t2`, `secondCountableTopology_of_isClosedMap_surjective`.
- `IsTopologicallyRigid`, `isTopologicallyRigid_iff_subsingleton`,
  `isTopologicallyRigid_iff_forall_apply_eq`, `isTopologicallyRigid_tfae`,
  `Homeomorph.isTopologicallyRigid_iff`,
  `isTopologicallyRigid_prop`, `not_isTopologicallyRigid_discrete_bool`.
-/

public section

namespace TopologicalSpace

section Continua

open Set

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A subset `K` of `X` is a *continuum* if `K` is nonempty, compact, and connected. -/
@[expose] def IsContinuum (K : Set X) : Prop := K.Nonempty ∧ IsCompact K ∧ IsConnected K

lemma isContinuum_def (K : Set X) :
    IsContinuum K = (K.Nonempty ∧ IsCompact K ∧ IsConnected K) := rfl

@[simp, grind =]
lemma isContinuum_iff {K : Set X} :
    IsContinuum K ↔ K.Nonempty ∧ IsCompact K ∧ IsConnected K := Iff.rfl

/-- Every continuum `K ⊆ X` is nonempty. -/
lemma IsContinuum.nonempty {K : Set X} (hK : IsContinuum K) : K.Nonempty := hK.1

/-- Every continuum `K ⊆ X` is compact. -/
lemma IsContinuum.isCompact {K : Set X} (hK : IsContinuum K) : IsCompact K := hK.2.1

/-- Every continuum `K ⊆ X` is connected. -/
lemma IsContinuum.isConnected {K : Set X} (hK : IsContinuum K) : IsConnected K := hK.2.2

/-- Every continuum `K ⊆ X` is preconnected. -/
lemma IsContinuum.isPreconnected {K : Set X} (hK : IsContinuum K) : IsPreconnected K :=
  hK.isConnected.isPreconnected

/-- In a Hausdorff space `X`, every continuum `K ⊆ X` is closed. -/
lemma IsContinuum.isClosed [T2Space X] {K : Set X} (hK : IsContinuum K) : IsClosed K :=
  hK.isCompact.isClosed

/-- In a compact connected topological space `X`, `Set.univ` is a continuum. -/
lemma isContinuum_univ [CompactSpace X] [ConnectedSpace X] : IsContinuum (univ : Set X) :=
  ⟨univ_nonempty, isCompact_univ, isConnected_univ⟩

/-- The image of a continuum `K ⊆ X` under a map continuous on `K` is a continuum. -/
theorem IsContinuum.image {K : Set X} (hK : IsContinuum K) {f : X → Y} (hf : ContinuousOn f K) :
    IsContinuum (f '' K) :=
  ⟨hK.nonempty.image f, hK.isCompact.image_of_continuousOn hf, hK.isConnected.image f hf⟩

/-- `K` is a *subcontinuum* of `L` if `K ⊆ L` and both `K` and `L` are continua in `X`. -/
@[expose] def IsSubcontinuum (K L : Set X) : Prop := K ⊆ L ∧ IsContinuum K ∧ IsContinuum L

lemma isSubcontinuum_def (K L : Set X) :
    IsSubcontinuum K L = (K ⊆ L ∧ IsContinuum K ∧ IsContinuum L) := rfl

@[simp, grind =]
lemma isSubcontinuum_iff {K L : Set X} :
    IsSubcontinuum K L ↔ K ⊆ L ∧ IsContinuum K ∧ IsContinuum L := Iff.rfl

/-- If `K` is a subcontinuum of `L`, then `K ⊆ L`. -/
lemma IsSubcontinuum.subset {K L : Set X} (hKL : IsSubcontinuum K L) : K ⊆ L := hKL.1

/-- If `K` is a subcontinuum of `L`, then `K` is a continuum. -/
lemma IsSubcontinuum.left {K L : Set X} (hKL : IsSubcontinuum K L) : IsContinuum K := hKL.2.1

/-- If `K` is a subcontinuum of `L`, then `L` is a continuum. -/
lemma IsSubcontinuum.right {K L : Set X} (hKL : IsSubcontinuum K L) : IsContinuum L := hKL.2.2

/-- Every continuum `K ⊆ X` is a subcontinuum of itself. -/
lemma IsContinuum.isSubcontinuum_self {K : Set X} (hK : IsContinuum K) : IsSubcontinuum K K :=
  ⟨Subset.rfl, hK, hK⟩

/-- Transitivity of `TopologicalSpace.IsSubcontinuum`. -/
lemma IsSubcontinuum.trans {K L M : Set X} (hKL : IsSubcontinuum K L) (hLM : IsSubcontinuum L M) :
    IsSubcontinuum K M := ⟨hKL.subset.trans hLM.subset, hKL.left, hLM.right⟩

/-- Continuous images preserve subcontinua (`IsSubcontinuum`). -/
theorem IsSubcontinuum.image {K L : Set X} (hKL : IsSubcontinuum K L) {f : X → Y}
    (hf : ContinuousOn f L) : IsSubcontinuum (f '' K) (f '' L) :=
  ⟨image_mono hKL.subset, hKL.left.image (hf.mono hKL.subset), hKL.right.image hf⟩

/-- In a compact space `X`, the closure of a connected subset `C` is a continuum. -/
theorem IsContinuum.of_closure [CompactSpace X] {C : Set X} (hC : IsConnected C) :
    IsContinuum (closure C) :=
  ⟨hC.nonempty.closure, isClosed_closure.isCompact, hC.closure⟩

/-- In a Hausdorff space `X`, the intersection of a nonempty family of continua directed by
reverse inclusion is a continuum. -/
theorem isContinuum_iInter_of_directed [T2Space X] {ι : Type*} [Nonempty ι]
    {C : ι → Set X} (hC : ∀ i, IsContinuum (C i)) (hdir : Directed (· ⊇ ·) C) :
    IsContinuum (⋂ i, C i) := by
  have hconn : IsConnected (⋂ i, C i) :=
    TauCeti.isConnected_iInter_of_directed hdir (fun i ↦ (hC i).nonempty)
      (fun i ↦ (hC i).isCompact) (fun i ↦ (hC i).isPreconnected)
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  exact ⟨hconn.nonempty, (hC i₀).isCompact.of_isClosed_subset
    (isClosed_iInter fun i ↦ (hC i).isClosed) (iInter_subset C i₀), hconn⟩

/-- Pairwise intersection form of `TopologicalSpace.isContinuum_iInter_of_directed`. -/
theorem isContinuum_iInter_of_forall_exists_subset_inter [T2Space X] {ι : Type*} [Nonempty ι]
    {C : ι → Set X} (hC : ∀ i, IsContinuum (C i)) (hdir : ∀ i j, ∃ k, C k ⊆ C i ∩ C j) :
    IsContinuum (⋂ i, C i) :=
  isContinuum_iInter_of_directed hC fun i j ↦ let ⟨k, hk⟩ := hdir i j; ⟨k, subset_inter_iff.mp hk⟩

/-- A connected set contained in the union of two separated sets lies entirely in one of them. -/
theorem _root_.IsConnected.subset_or_subset_of_separated {C A₁ A₂ : Set X}
    (hC : IsConnected C) (h₁₂ : Disjoint (closure A₁) A₂) (h₂₁ : Disjoint A₁ (closure A₂))
    (hsub : C ⊆ A₁ ∪ A₂) : C ⊆ A₁ ∨ C ⊆ A₂ := by
  let U : Set X := (closure A₂)ᶜ
  let V : Set X := (closure A₁)ᶜ
  have hUo : IsOpen U := isClosed_closure.isOpen_compl
  have hVo : IsOpen V := isClosed_closure.isOpen_compl
  have hC_UV : C ⊆ U ∪ V := by
    intro z hzC
    rcases hsub hzC with hz1 | hz2
    · exact Or.inl fun hz_cl2 ↦ Set.disjoint_left.mp h₂₁ hz1 hz_cl2
    · exact Or.inr fun hz_cl1 ↦ Set.disjoint_left.mp h₁₂ hz_cl1 hz2
  by_cases hCU : (C ∩ U).Nonempty
  · by_cases hCV : (C ∩ V).Nonempty
    · exfalso
      obtain ⟨z, hzC, hzU, hzV⟩ := hC.isPreconnected U V hUo hVo hC_UV hCU hCV
      rcases hsub hzC with hz1 | hz2
      · exact hzV (subset_closure hz1)
      · exact hzU (subset_closure hz2)
    · left
      rw [not_nonempty_iff_eq_empty] at hCV
      intro z hzC
      rcases hsub hzC with hz1 | hz2
      · exact hz1
      · exact False.elim (Set.eq_empty_iff_forall_notMem.mp hCV z
          ⟨hzC, fun hz_cl1 ↦ Set.disjoint_left.mp h₁₂ hz_cl1 hz2⟩)
  · right
    rw [not_nonempty_iff_eq_empty] at hCU
    intro z hzC
    rcases hsub hzC with hz1 | hz2
    · exact False.elim (Set.eq_empty_iff_forall_notMem.mp hCU z
        ⟨hzC, fun hz_cl2 ↦ Set.disjoint_left.mp h₂₁ hz1 hz_cl2⟩)
    · exact hz2

/-- **Nadler Proposition 6.3 (connectedness)**: if `S` is connected, `C ⊆ S` is connected, and
`S \ C = A ∪ B` where `A` and `B` are separated in `X`
(`Disjoint (closure A) B` and `Disjoint A (closure B)`), then `C ∪ A` is connected. -/
theorem _root_.IsConnected.union_of_separated_compl {S C A B : Set X}
    (hS : IsConnected S) (hC : IsConnected C) (hCS : C ⊆ S) (hsdiff : S \ C = A ∪ B)
    (hAB : Disjoint (closure A) B) (hBA : Disjoint A (closure B)) : IsConnected (C ∪ A) := by
  refine ⟨hC.nonempty.mono subset_union_left, ?_⟩
  intro U V hUo hVo hsub hneU hneV
  have hCA_sub : C ∪ A ⊆ S := union_subset hCS fun x hxA ↦ (hsdiff ▸ Or.inl hxA : x ∈ S \ C).1
  by_contra hdisj_CA
  rw [not_nonempty_iff_eq_empty] at hdisj_CA
  have hC_sub_UV : C ⊆ U ∪ V := subset_union_left.trans hsub
  have hC_disj : Disjoint (C ∩ U) (C ∩ V) := Set.disjoint_left.mpr fun x ⟨hxC, hxU⟩ ⟨_, hxV⟩ ↦
    Set.eq_empty_iff_forall_notMem.mp hdisj_CA x ⟨Or.inl hxC, hxU, hxV⟩
  have hCU_or_CV : C ⊆ U ∨ C ⊆ V := by
    by_cases hCU_ne : (C ∩ U).Nonempty
    · left
      intro x hxC
      rcases hC_sub_UV hxC with hxU | hxV
      · exact hxU
      · exfalso
        obtain ⟨y, hyC, hyU, hyV⟩ :=
          hC.isPreconnected U V hUo hVo hC_sub_UV hCU_ne ⟨x, hxC, hxV⟩
        exact Set.disjoint_left.mp hC_disj ⟨hyC, hyU⟩ ⟨hyC, hyV⟩
    · right
      rw [not_nonempty_iff_eq_empty] at hCU_ne
      intro x hxC
      rcases hC_sub_UV hxC with hxU | hxV
      · exact False.elim (Set.eq_empty_iff_forall_notMem.mp hCU_ne x ⟨hxC, hxU⟩)
      · exact hxV
  rcases hCU_or_CV with hCU_only | hCV_only
  · let U' : Set X := U ∪ (closure A)ᶜ
    let V' : Set X := V ∩ (closure B)ᶜ
    have hUo' : IsOpen U' := hUo.union isClosed_closure.isOpen_compl
    have hVo' : IsOpen V' := hVo.inter isClosed_closure.isOpen_compl
    have hS_sub : S ⊆ U' ∪ V' := by
      intro x hxS
      by_cases hxC : x ∈ C
      · exact Or.inl (Or.inl (hCU_only hxC))
      · rcases (hsdiff ▸ ⟨hxS, hxC⟩ : x ∈ A ∪ B) with hxA | hxB
        · rcases hsub (Or.inr hxA) with hxU | hxV
          · exact Or.inl (Or.inl hxU)
          · exact Or.inr ⟨hxV, fun hx_clB ↦ Set.disjoint_left.mp hBA hxA hx_clB⟩
        · exact Or.inl (Or.inr fun hx_clA ↦ Set.disjoint_left.mp hAB hx_clA hxB)
    have hSU' : (S ∩ U').Nonempty := by
      obtain ⟨c₀, hc₀⟩ := hC.nonempty
      exact ⟨c₀, hCS hc₀, Or.inl (hCU_only hc₀)⟩
    have hSV' : (S ∩ V').Nonempty := by
      obtain ⟨a₀, ha₀CA, ha₀V⟩ := hneV
      have ha₀A : a₀ ∈ A := by
        rcases ha₀CA with ha₀C | ha₀A
        · exact False.elim (Set.eq_empty_iff_forall_notMem.mp hdisj_CA a₀
            ⟨Or.inl ha₀C, hCU_only ha₀C, ha₀V⟩)
        · exact ha₀A
      exact ⟨a₀, hCA_sub ha₀CA, ha₀V, fun ha₀_clB ↦ Set.disjoint_left.mp hBA ha₀A ha₀_clB⟩
    obtain ⟨z, hzS, hzU', hzV'⟩ := hS.isPreconnected U' V' hUo' hVo' hS_sub hSU' hSV'
    rcases hzV' with ⟨hzV, hznB⟩
    have hz_notB : z ∉ B := fun hzB ↦ hznB (subset_closure hzB)
    have hzCA : z ∈ C ∪ A := by
      by_cases hzC : z ∈ C
      · exact Or.inl hzC
      · rcases (hsdiff ▸ ⟨hzS, hzC⟩ : z ∈ A ∪ B) with hzA | hzB
        · exact Or.inr hzA
        · exact False.elim (hz_notB hzB)
    rcases hzU' with hzU | hznA
    · exact Set.eq_empty_iff_forall_notMem.mp hdisj_CA z ⟨hzCA, hzU, hzV⟩
    · rcases hzCA with hzC | hzA
      · exact Set.eq_empty_iff_forall_notMem.mp hdisj_CA z ⟨Or.inl hzC, hCU_only hzC, hzV⟩
      · exact hznA (subset_closure hzA)
  · let U' : Set X := U ∩ (closure B)ᶜ
    let V' : Set X := V ∪ (closure A)ᶜ
    have hUo' : IsOpen U' := hUo.inter isClosed_closure.isOpen_compl
    have hVo' : IsOpen V' := hVo.union isClosed_closure.isOpen_compl
    have hS_sub : S ⊆ U' ∪ V' := by
      intro x hxS
      by_cases hxC : x ∈ C
      · exact Or.inr (Or.inl (hCV_only hxC))
      · rcases (hsdiff ▸ ⟨hxS, hxC⟩ : x ∈ A ∪ B) with hxA | hxB
        · rcases hsub (Or.inr hxA) with hxU | hxV
          · exact Or.inl ⟨hxU, fun hx_clB ↦ Set.disjoint_left.mp hBA hxA hx_clB⟩
          · exact Or.inr (Or.inl hxV)
        · exact Or.inr (Or.inr fun hx_clA ↦ Set.disjoint_left.mp hAB hx_clA hxB)
    have hSU' : (S ∩ U').Nonempty := by
      obtain ⟨a₀, ha₀CA, ha₀U⟩ := hneU
      have ha₀A : a₀ ∈ A := by
        rcases ha₀CA with ha₀C | ha₀A
        · exact False.elim (Set.eq_empty_iff_forall_notMem.mp hdisj_CA a₀
            ⟨Or.inl ha₀C, ha₀U, hCV_only ha₀C⟩)
        · exact ha₀A
      exact ⟨a₀, hCA_sub ha₀CA, ha₀U, fun ha₀_clB ↦ Set.disjoint_left.mp hBA ha₀A ha₀_clB⟩
    have hSV' : (S ∩ V').Nonempty := by
      obtain ⟨c₀, hc₀⟩ := hC.nonempty
      exact ⟨c₀, hCS hc₀, Or.inl (hCV_only hc₀)⟩
    obtain ⟨z, hzS, hzU', hzV'⟩ := hS.isPreconnected U' V' hUo' hVo' hS_sub hSU' hSV'
    rcases hzU' with ⟨hzU, hznB⟩
    have hz_notB : z ∉ B := fun hzB ↦ hznB (subset_closure hzB)
    have hzCA : z ∈ C ∪ A := by
      by_cases hzC : z ∈ C
      · exact Or.inl hzC
      · rcases (hsdiff ▸ ⟨hzS, hzC⟩ : z ∈ A ∪ B) with hzA | hzB
        · exact Or.inr hzA
        · exact False.elim (hz_notB hzB)
    rcases hzV' with hzV | hznA
    · exact Set.eq_empty_iff_forall_notMem.mp hdisj_CA z ⟨hzCA, hzU, hzV⟩
    · rcases hzCA with hzC | hzA
      · exact Set.eq_empty_iff_forall_notMem.mp hdisj_CA z ⟨Or.inl hzC, hzU, hCV_only hzC⟩
      · exact hznA (subset_closure hzA)

/-- Symmetric form of Nadler Proposition 6.3 for the second separated piece `B`. -/
theorem _root_.IsConnected.union_of_separated_compl_right {S C A B : Set X}
    (hS : IsConnected S) (hC : IsConnected C) (hCS : C ⊆ S) (hsdiff : S \ C = A ∪ B)
    (hAB : Disjoint (closure A) B) (hBA : Disjoint A (closure B)) : IsConnected (C ∪ B) :=
  hS.union_of_separated_compl hC hCS (hsdiff.trans (union_comm A B)) hBA.symm hAB.symm

/-- **Nadler Proposition 6.3 (subcontinua)**: in a Hausdorff space, if `S` is a continuum, `C ⊆ S`
is a subcontinuum, and `S \ C = A ∪ B` with `A` and `B` separated, then `C ∪ A` is a
subcontinuum of `S`. -/
theorem IsContinuum.union_of_separated_compl [T2Space X] {S C A B : Set X}
    (hS : IsContinuum S) (hC : IsContinuum C) (hCS : C ⊆ S) (hsdiff : S \ C = A ∪ B)
    (hAB : Disjoint (closure A) B) (hBA : Disjoint A (closure B)) : IsContinuum (C ∪ A) := by
  have hconn : IsConnected (C ∪ A) :=
    hS.isConnected.union_of_separated_compl hC.isConnected hCS hsdiff hAB hBA
  have hCA_eq : C ∪ A = S ∩ (C ∪ closure A) := by
    ext x
    simp only [mem_union, mem_inter_iff]
    constructor
    · rintro (hxC | hxA)
      · exact ⟨hCS hxC, Or.inl hxC⟩
      · exact ⟨(hsdiff ▸ Or.inl hxA : x ∈ S \ C).1, Or.inr (subset_closure hxA)⟩
    · rintro ⟨hxS, hxC | hx_clA⟩
      · exact Or.inl hxC
      · by_cases hxC : x ∈ C
        · exact Or.inl hxC
        · rcases (hsdiff ▸ ⟨hxS, hxC⟩ : x ∈ A ∪ B) with hxA | hxB
          · exact Or.inr hxA
          · exact False.elim (Set.disjoint_left.mp hAB hx_clA hxB)
  have hcl : IsClosed (C ∪ A) := by
    rw [hCA_eq]
    exact hS.isCompact.isClosed.inter (hC.isCompact.isClosed.union isClosed_closure)
  exact isContinuum_iff.mpr
    ⟨hconn.nonempty, hS.isCompact.of_isClosed_subset hcl (hCA_eq ▸ inter_subset_left), hconn⟩

/-- Symmetric form of Nadler Proposition 6.3 (subcontinua) for the second separated piece `B`. -/
theorem IsContinuum.union_of_separated_compl_right [T2Space X] {S C A B : Set X}
    (hS : IsContinuum S) (hC : IsContinuum C) (hCS : C ⊆ S) (hsdiff : S \ C = A ∪ B)
    (hAB : Disjoint (closure A) B) (hBA : Disjoint A (closure B)) : IsContinuum (C ∪ B) :=
  hS.union_of_separated_compl hC hCS (hsdiff.trans (union_comm A B)) hBA.symm hAB.symm

/-- Clopen separation of disjoint closed sets `A₀, B₀` in a compact Hausdorff space `X` when `A₀`
is saturated with respect to connected components. -/
theorem exists_isClopen_bipartition_of_saturated_isClosed [CompactSpace X] [T2Space X]
    {A₀ B₀ : Set X} (hA₀ : IsClosed A₀) (hB₀ : IsClosed B₀) (hdisj : Disjoint A₀ B₀)
    (hsat : ∀ x ∈ A₀, connectedComponent x ⊆ A₀) :
    ∃ K_A K_B : Set X,
      IsClopen K_A ∧ IsClopen K_B ∧ Disjoint K_A K_B ∧ K_A ∪ K_B = univ ∧
        A₀ ⊆ K_A ∧ B₀ ⊆ K_B := by
  have hpoint : ∀ x ∈ A₀, ∃ U : Set X, IsClopen U ∧ x ∈ U ∧ Disjoint U B₀ := by
    intro x hx
    have hcx_disj : Disjoint B₀ (connectedComponent x) := hdisj.symm.mono_right (hsat x hx)
    rw [connectedComponent_eq_iInter_isClopen x] at hcx_disj
    obtain ⟨fin_x, hfin_x⟩ := hB₀.isCompact.elim_finite_subfamily_closed
      (fun s : { s : Set X // IsClopen s ∧ x ∈ s } ↦ s.val) (fun s ↦ s.property.1.isClosed) hcx_disj
    exact ⟨⋂ s ∈ fin_x, s.val, isClopen_biInter_finset fun s _ ↦ s.property.1,
      mem_iInter₂.mpr fun s _ ↦ s.property.2, hfin_x.symm⟩
  choose! U hU_clopen hxU hU_disj using hpoint
  obtain ⟨t, ht_sub, ht_fin, ht_cov⟩ := hA₀.isCompact.elim_finite_subcover_image
    (fun x hx ↦ (hU_clopen x hx).isOpen) (fun x hx ↦ mem_iUnion₂_of_mem hx (hxU x hx))
  let K_A : Set X := ⋃ x ∈ t, U x
  have hK_A : IsClopen K_A := ht_fin.isClopen_biUnion fun x hx ↦ hU_clopen x (ht_sub hx)
  have hK_A_disj : Disjoint K_A B₀ :=
    disjoint_iUnion₂_left.mpr fun x hx ↦ hU_disj x (ht_sub hx)
  exact ⟨K_A, K_Aᶜ, hK_A, hK_A.compl, disjoint_compl_right, union_compl_self K_A, ht_cov,
    hK_A_disj.subset_compl_left⟩

/-- The Šura-Bura clopen separation theorem for distinct connected components. -/
theorem exists_isClopen_bipartition_of_connectedComponent_ne [CompactSpace X] [T2Space X]
    {x y : X} (hne : connectedComponent x ≠ connectedComponent y) :
    ∃ A B : Set X,
      IsClopen A ∧ IsClopen B ∧ Disjoint A B ∧ A ∪ B = univ ∧
        connectedComponent x ⊆ A ∧ connectedComponent y ⊆ B :=
  exists_isClopen_bipartition_of_saturated_isClosed isClosed_connectedComponent
    isClosed_connectedComponent (connectedComponent_disjoint hne)
    fun _ hz ↦ by rw [connectedComponent_eq hz]

end Continua

section MonotoneSurjections

open Set

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- A map `f : X → Y` between topological spaces has *preconnected fibers* (monotone in Whyburn's
sense) if `f` is continuous and every point fiber `f ⁻¹' {y}` is preconnected. -/
@[expose] def HasPreconnectedFibers (f : X → Y) : Prop :=
  Continuous f ∧ ∀ y : Y, IsPreconnected (f ⁻¹' {y})

lemma hasPreconnectedFibers_def (f : X → Y) :
    HasPreconnectedFibers f = (Continuous f ∧ ∀ y : Y, IsPreconnected (f ⁻¹' {y})) := rfl

@[simp, grind =]
lemma hasPreconnectedFibers_iff {f : X → Y} :
    HasPreconnectedFibers f ↔ Continuous f ∧ ∀ y : Y, IsPreconnected (f ⁻¹' {y}) := Iff.rfl

/-- A map `v : X → Y` has preconnected fibers if and only if `v` is continuous and for every `y`
in `Set.range v`, the point fiber `v ⁻¹' {y}` is connected. -/
theorem hasPreconnectedFibers_iff_range {v : X → Y} :
    HasPreconnectedFibers v ↔ Continuous v ∧ ∀ y ∈ range v, IsConnected (v ⁻¹' {y}) := by
  rw [hasPreconnectedFibers_iff]
  refine and_congr_right fun _ ↦ ⟨fun h y ⟨x, hx⟩ ↦ ⟨⟨x, hx⟩, h y⟩, fun h y ↦ ?_⟩
  by_cases hy : y ∈ range v
  · exact (h y hy).isPreconnected
  · exact (eq_empty_iff_forall_notMem.mpr fun x hx ↦ hy ⟨x, hx⟩ : v ⁻¹' {y} = ∅) ▸
      isPreconnected_empty

/-- A map `f : X → Y` between topological spaces is a *monotone surjection* if `f` is continuous,
surjective, and every point fiber `f ⁻¹' {y}` is connected. -/
@[expose] def IsMonotoneSurjection (f : X → Y) : Prop :=
  Continuous f ∧ Function.Surjective f ∧ ∀ y : Y, IsConnected (f ⁻¹' {y})

lemma isMonotoneSurjection_def (f : X → Y) :
    IsMonotoneSurjection f =
      (Continuous f ∧ Function.Surjective f ∧ ∀ y : Y, IsConnected (f ⁻¹' {y})) := rfl

@[simp, grind =]
lemma isMonotoneSurjection_iff {f : X → Y} :
    IsMonotoneSurjection f ↔
      Continuous f ∧ Function.Surjective f ∧ ∀ y : Y, IsConnected (f ⁻¹' {y}) := Iff.rfl

/-- Every monotone surjection `f : X → Y` is continuous. -/
lemma IsMonotoneSurjection.continuous {f : X → Y} (hf : IsMonotoneSurjection f) : Continuous f :=
  hf.1

/-- Every monotone surjection `f : X → Y` is surjective. -/
lemma IsMonotoneSurjection.surjective {f : X → Y} (hf : IsMonotoneSurjection f) :
    Function.Surjective f := hf.2.1

/-- Every point fiber `f ⁻¹' {y}` of a monotone surjection `f : X → Y` is connected. -/
lemma IsMonotoneSurjection.isConnected_preimage_singleton {f : X → Y}
    (hf : IsMonotoneSurjection f) (y : Y) : IsConnected (f ⁻¹' {y}) := hf.2.2 y

/-- Every monotone surjection `f : X → Y` has preconnected fibers. -/
lemma IsMonotoneSurjection.hasPreconnectedFibers {f : X → Y} (hf : IsMonotoneSurjection f) :
    HasPreconnectedFibers f :=
  ⟨hf.continuous, fun y ↦ (hf.isConnected_preimage_singleton y).isPreconnected⟩

/-- A map `f : X → Y` is a monotone surjection if and only if `f` is surjective and has
preconnected fibers. -/
theorem isMonotoneSurjection_iff_surjective_and_hasPreconnectedFibers {f : X → Y} :
    IsMonotoneSurjection f ↔ Function.Surjective f ∧ HasPreconnectedFibers f :=
  ⟨fun hf ↦ ⟨hf.surjective, hf.hasPreconnectedFibers⟩, fun ⟨hsurj, hcont, hpre⟩ ↦
    ⟨hcont, hsurj, fun y ↦ ⟨let ⟨x, hx⟩ := hsurj y; ⟨x, hx⟩, hpre y⟩⟩⟩

/-- A map `v : X → Y` is a monotone surjection if and only if `v` is continuous and every point
fiber `v ⁻¹' {y}` is connected. -/
theorem isMonotoneSurjection_iff_forall_isConnected {v : X → Y} :
    IsMonotoneSurjection v ↔ Continuous v ∧ ∀ y : Y, IsConnected (v ⁻¹' {y}) := by
  rw [isMonotoneSurjection_iff]
  exact ⟨fun ⟨hc, _, hf⟩ ↦ ⟨hc, hf⟩, fun ⟨hc, hf⟩ ↦ ⟨hc, fun y ↦ (hf y).nonempty, hf⟩⟩

/-- A map `f : X → Y` between topological spaces is a *closed monotone surjection* if `f` is both
a monotone surjection and a closed map. -/
@[expose] def IsClosedMonotoneSurjection (f : X → Y) : Prop :=
  IsMonotoneSurjection f ∧ IsClosedMap f

lemma isClosedMonotoneSurjection_def (f : X → Y) :
    IsClosedMonotoneSurjection f = (IsMonotoneSurjection f ∧ IsClosedMap f) := rfl

@[simp, grind =]
lemma isClosedMonotoneSurjection_iff {f : X → Y} :
    IsClosedMonotoneSurjection f ↔ IsMonotoneSurjection f ∧ IsClosedMap f := Iff.rfl

/-- Every closed monotone surjection `f : X → Y` is a monotone surjection. -/
lemma IsClosedMonotoneSurjection.isMonotoneSurjection {f : X → Y}
    (hf : IsClosedMonotoneSurjection f) : IsMonotoneSurjection f := hf.1

/-- Every closed monotone surjection `f : X → Y` is a closed map. -/
lemma IsClosedMonotoneSurjection.isClosedMap {f : X → Y}
    (hf : IsClosedMonotoneSurjection f) : IsClosedMap f := hf.2

/-- The identity map on any topological space is a monotone surjection. -/
theorem isMonotoneSurjection_id : IsMonotoneSurjection (@id X) :=
  ⟨continuous_id, Function.surjective_id, fun _ ↦ isConnected_singleton⟩

/-- The identity map on any topological space is a closed monotone surjection. -/
theorem isClosedMonotoneSurjection_id : IsClosedMonotoneSurjection (@id X) :=
  ⟨isMonotoneSurjection_id, IsClosedMap.id⟩

/-- If `Y` is a connected topological space, the first projection `X × Y → X` is a monotone
surjection. -/
theorem isMonotoneSurjection_fst [ConnectedSpace Y] :
    IsMonotoneSurjection (Prod.fst : X × Y → X) := by
  refine ⟨continuous_fst, Prod.fst_surjective, fun x ↦ ?_⟩
  have heq : (Prod.fst : X × Y → X) ⁻¹' {x} = (fun y : Y ↦ (x, y)) '' univ := by
    ext ⟨a, b⟩; simp [eq_comm]
  rw [heq]
  exact isConnected_univ.image _ (continuous_const.prodMk continuous_id).continuousOn

/-- If `f : X → Y` is a closed monotone surjection, then for every preconnected subset `C ⊆ Y`,
the preimage `f ⁻¹' C ⊆ X` is preconnected. -/
theorem isPreconnected_preimage_of_isClosedMap {f : X → Y} (hf : IsMonotoneSurjection f)
    (hclosed : IsClosedMap f) {C : Set Y} (hC : IsPreconnected C) : IsPreconnected (f ⁻¹' C) := by
  intro U V hU hV hsub hCU hCV
  by_contra hdisj_ne
  have hdisj : f ⁻¹' C ∩ (U ∩ V) = ∅ := not_nonempty_iff_eq_empty.mp hdisj_ne
  let U_Y : Set Y := (f '' Uᶜ)ᶜ
  let V_Y : Set Y := (f '' Vᶜ)ᶜ
  have hmem_UY : ∀ y : Y, y ∈ U_Y ↔ f ⁻¹' {y} ⊆ U := fun y ↦ by
    simp only [U_Y, mem_compl_iff, mem_image, not_exists, not_and]
    exact ⟨fun h x hx ↦ by_contra fun hxU ↦ h x hxU hx, fun h x hxU hxy ↦ hxU (h hxy)⟩
  have hmem_VY : ∀ y : Y, y ∈ V_Y ↔ f ⁻¹' {y} ⊆ V := fun y ↦ by
    simp only [V_Y, mem_compl_iff, mem_image, not_exists, not_and]
    exact ⟨fun h x hx ↦ by_contra fun hxV ↦ h x hxV hx, fun h x hxV hxy ↦ hxV (h hxy)⟩
  have hC_cov : C ⊆ U_Y ∪ V_Y := fun y hyC ↦ by
    have hfib_sub : f ⁻¹' {y} ⊆ U ∪ V :=
      (preimage_mono (singleton_subset_iff.mpr hyC)).trans hsub
    have hfib_disj : f ⁻¹' {y} ∩ (U ∩ V) = ∅ :=
      eq_empty_of_subset (inter_subset_inter_left _ (preimage_mono (singleton_subset_iff.mpr hyC)))
        hdisj
    have hpre_y := (hf.isConnected_preimage_singleton y).isPreconnected
    exact (isPreconnected_iff_subset_of_disjoint.mp hpre_y U V hU hV hfib_sub hfib_disj).imp
      (hmem_UY y).mpr (hmem_VY y).mpr
  have hC_UY : (C ∩ U_Y).Nonempty :=
    let ⟨x₁, hx₁C, hx₁U⟩ := hCU
    ⟨f x₁, hx₁C, (hC_cov hx₁C).resolve_right fun h₁ ↦
      hdisj_ne ⟨x₁, hx₁C, hx₁U, (hmem_VY (f x₁)).mp h₁ rfl⟩⟩
  have hC_VY : (C ∩ V_Y).Nonempty :=
    let ⟨x₂, hx₂C, hx₂V⟩ := hCV
    ⟨f x₂, hx₂C, (hC_cov hx₂C).resolve_left fun h₂ ↦
      hdisj_ne ⟨x₂, hx₂C, (hmem_UY (f x₂)).mp h₂ rfl, hx₂V⟩⟩
  obtain ⟨y₀, hy₀C, hy₀U, hy₀V⟩ := hC U_Y V_Y (hclosed Uᶜ hU.isClosed_compl).isOpen_compl
    (hclosed Vᶜ hV.isClosed_compl).isOpen_compl hC_cov hC_UY hC_VY
  obtain ⟨x₀, rfl⟩ := hf.surjective y₀
  exact hdisj_ne ⟨x₀, hy₀C, (hmem_UY (f x₀)).mp hy₀U rfl, (hmem_VY (f x₀)).mp hy₀V rfl⟩

/-- Closed monotone surjections pull connected subsets back to connected subsets. -/
theorem isConnected_preimage_of_isMonotoneSurjection {f : X → Y} (hf : IsMonotoneSurjection f)
    (hclosed : IsClosedMap f) {C : Set Y} (hC : IsConnected C) : IsConnected (f ⁻¹' C) := by
  rcases hC.nonempty with ⟨y, hy⟩
  obtain ⟨x, rfl⟩ := hf.surjective y
  exact ⟨⟨x, hy⟩, isPreconnected_preimage_of_isClosedMap hf hclosed hC.isPreconnected⟩

/-- If `f : X → Y` is a closed monotone surjection and `g : Y → Z` is a monotone surjection, then
`g ∘ f : X → Z` is a monotone surjection. -/
theorem IsMonotoneSurjection.comp_of_isClosedMap {f : X → Y} {g : Y → Z}
    (hg : IsMonotoneSurjection g) (hf : IsMonotoneSurjection f) (hf_closed : IsClosedMap f) :
    IsMonotoneSurjection (g ∘ f) := by
  refine ⟨hg.continuous.comp hf.continuous, hg.surjective.comp hf.surjective, fun z ↦ ?_⟩
  rw [preimage_comp]
  exact isConnected_preimage_of_isMonotoneSurjection hf hf_closed
    (hg.isConnected_preimage_singleton z)

/-- Composition of closed monotone surjections is a closed monotone surjection. -/
theorem IsClosedMonotoneSurjection.comp {f : X → Y} {g : Y → Z}
    (hg : IsClosedMonotoneSurjection g) (hf : IsClosedMonotoneSurjection f) :
    IsClosedMonotoneSurjection (g ∘ f) :=
  ⟨hg.isMonotoneSurjection.comp_of_isClosedMap hf.isMonotoneSurjection hf.isClosedMap,
    hg.isClosedMap.comp hf.isClosedMap⟩

/-- Every monotone surjection from a compact space to a Hausdorff space is closed. -/
theorem IsMonotoneSurjection.isClosedMonotoneSurjection_of_compact_t2 [CompactSpace X] [T2Space Y]
    {f : X → Y} (hf : IsMonotoneSurjection f) : IsClosedMonotoneSurjection f :=
  ⟨hf, hf.continuous.isClosedMap⟩

/-- If `X` is compact and `Y` is Hausdorff, the composition `g ∘ f` of monotone surjections
`f : X → Y` and `g : Y → Z` is a monotone surjection. -/
theorem IsMonotoneSurjection.comp_of_compact_t2 [CompactSpace X] [T2Space Y]
    {f : X → Y} {g : Y → Z} (hg : IsMonotoneSurjection g) (hf : IsMonotoneSurjection f) :
    IsMonotoneSurjection (g ∘ f) :=
  hg.comp_of_isClosedMap hf hf.isClosedMonotoneSurjection_of_compact_t2.isClosedMap

/-- If `X` is compact and `Y` and `Z` are Hausdorff, the composition `g ∘ f` of monotone
surjections `f : X → Y` and `g : Y → Z` is a closed monotone surjection. -/
theorem IsMonotoneSurjection.isClosedMonotoneSurjection_comp_of_compact_t2
    [CompactSpace X] [T2Space Y] [T2Space Z] {f : X → Y} {g : Y → Z}
    (hg : IsMonotoneSurjection g) (hf : IsMonotoneSurjection f) :
    IsClosedMonotoneSurjection (g ∘ f) :=
  (hg.comp_of_compact_t2 hf).isClosedMonotoneSurjection_of_compact_t2

/-- Second-countability descends along closed continuous surjections with compact fibers. -/
theorem secondCountableTopology_of_isClosedMap_surjective [SecondCountableTopology X] {q : X → Z}
    (hq_cont : Continuous q) (hq_cl : IsClosedMap q) (hq_surj : Function.Surjective q)
    (hfib : ∀ z : Z, IsCompact (q ⁻¹' {z})) : SecondCountableTopology Z := by
  let B : Set (Set X) := countableBasis X
  have hB_count : B.Countable := countable_countableBasis X
  have hB_basis : IsTopologicalBasis B := isBasis_countableBasis X
  let Ufam : Set (Set X) := (fun s : Finset B ↦ ⋃ b ∈ s, (b : Set X)) '' univ
  have hU_count : Ufam.Countable := by
    have : Countable B := hB_count.to_subtype
    exact (countable_univ (α := Finset B)).image _
  let Vfam : Set (Set Z) := (fun U : Set X ↦ (q '' Uᶜ)ᶜ) '' Ufam
  have hV_open : ∀ V ∈ Vfam, IsOpen V := by
    rintro _ ⟨U, ⟨s, -, rfl⟩, rfl⟩
    exact (hq_cl _ (isOpen_biUnion fun b _ ↦
      hB_basis.isOpen b.property).isClosed_compl).isOpen_compl
  have hV_basis : IsTopologicalBasis Vfam := by
    refine IsTopologicalBasis.of_hasBasis_nhds fun z ↦ ⟨fun W ↦ ⟨fun hW ↦ ?_, ?_⟩⟩
    · obtain ⟨W₀, hW₀_sub, hW₀_open, hzW₀⟩ := mem_nhds_iff.mp hW
      have hfib_sub : q ⁻¹' {z} ⊆ q ⁻¹' W₀ := preimage_mono (singleton_subset_iff.mpr hzW₀)
      have hcov : ∀ x : q ⁻¹' {z}, ∃ b : B, x.val ∈ (b : Set X) ∧ (b : Set X) ⊆ q ⁻¹' W₀ := fun x ↦
        let ⟨b, hbB, hxb, hbW⟩ :=
          hB_basis.exists_subset_of_mem_open (hfib_sub x.property) (hW₀_open.preimage hq_cont)
        ⟨⟨b, hbB⟩, hxb, hbW⟩
      choose b_of hx_b hb_sub using hcov
      obtain ⟨t, ht_cov⟩ := (hfib z).elim_finite_subcover (fun x : q ⁻¹' {z} ↦ (b_of x : Set X))
        (fun x ↦ hB_basis.isOpen (b_of x).property) fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, hx_b ⟨x,
          hx⟩⟩
      classical
      let s : Finset B := t.image b_of
      let U : Set X := ⋃ b ∈ s, (b : Set X)
      have hfib_U : q ⁻¹' {z} ⊆ U := ht_cov.trans fun x hx ↦ by
        rcases mem_iUnion₂.mp hx with ⟨y, hy, hxy⟩
        exact mem_iUnion₂.mpr ⟨b_of y, Finset.mem_image_of_mem b_of hy, hxy⟩
      have hU_pre : U ⊆ q ⁻¹' W₀ := iUnion₂_subset fun b hb ↦ by
        obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hb; exact hb_sub y
      refine ⟨(q '' Uᶜ)ᶜ, ⟨⟨U, ⟨s, mem_univ s, rfl⟩, rfl⟩, fun ⟨x, hxU, hqx⟩ ↦ hxU (hfib_U hqx)⟩,
        Subset.trans (fun z' hz' ↦ ?_) hW₀_sub⟩
      obtain ⟨x', rfl⟩ := hq_surj z'
      exact hU_pre (by_contra fun hx'U ↦ hz' (mem_image_of_mem q hx'U))
    · rintro ⟨V, ⟨hV_mem, hzV⟩, hVW⟩
      exact Filter.mem_of_superset ((hV_open V hV_mem).mem_nhds hzV) hVW
  exact hV_basis.secondCountableTopology (hU_count.image _)

end MonotoneSurjections

section TopologicalRigidity

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

variable (X) in
/-- A topological space `X` is *topologically rigid* if every self-homeomorphism `h : X ≃ₜ X`
equals the identity homeomorphism `Homeomorph.refl X`. -/
@[expose] def IsTopologicallyRigid : Prop := ∀ h : X ≃ₜ X, h = Homeomorph.refl X

variable (X) in
lemma isTopologicallyRigid_def :
    IsTopologicallyRigid X = (∀ h : X ≃ₜ X, h = Homeomorph.refl X) := rfl

@[simp, grind =]
lemma isTopologicallyRigid_iff :
    IsTopologicallyRigid X ↔ ∀ h : X ≃ₜ X, h = Homeomorph.refl X := Iff.rfl

/-- A topological space `X` is topologically rigid if and only if `X ≃ₜ X` is a subsingleton. -/
theorem isTopologicallyRigid_iff_subsingleton :
    IsTopologicallyRigid X ↔ Subsingleton (X ≃ₜ X) :=
  ⟨fun hX ↦ ⟨fun h₁ h₂ ↦ (hX h₁).trans (hX h₂).symm⟩,
    fun _ h ↦ Subsingleton.elim h (Homeomorph.refl X)⟩

/-- Pointwise fixed-point characterization of `TopologicalSpace.IsTopologicallyRigid`. -/
theorem isTopologicallyRigid_iff_forall_apply_eq :
    IsTopologicallyRigid X ↔ ∀ (h : X ≃ₜ X) (x : X), h x = x := by
  simp [isTopologicallyRigid_iff, DFunLike.ext_iff]

variable (X) in
/-- Three-way equivalence (`List.TFAE`) for topological rigidity of a space `X`. -/
theorem isTopologicallyRigid_tfae :
    [IsTopologicallyRigid X, Subsingleton (X ≃ₜ X), ∀ (h : X ≃ₜ X) (x : X), h x = x].TFAE := by
  tfae_have 1 ↔ 2 := isTopologicallyRigid_iff_subsingleton
  tfae_have 1 ↔ 3 := isTopologicallyRigid_iff_forall_apply_eq
  tfae_finish

/-- The two-point Sierpiński space `Prop` is topologically rigid. -/
theorem isTopologicallyRigid_prop : IsTopologicallyRigid Prop := by
  rw [isTopologicallyRigid_iff_forall_apply_eq]
  intro h p
  have hT : h True = True := by
    by_cases hh : h True
    · exact eq_true hh
    · have hnhds := h.map_nhds_eq True
      rw [nhds_true, Filter.map_pure, eq_false hh, nhds_false] at hnhds
      have hmem : ({False} : Set Prop) ∈ (⊤ : Filter Prop) := hnhds ▸ Filter.mem_pure.mpr rfl
      simp at hmem
  by_cases hp : p
  · rwa [eq_true hp]
  · rw [eq_false hp]
    by_cases hh : h False
    · exact False.elim ((h.injective ((eq_true hh).trans hT.symm)) ▸ trivial)
    · exact eq_false hh

/-- The two-point discrete space `Bool` is not topologically rigid. -/
theorem not_isTopologicallyRigid_discrete_bool : ¬ IsTopologicallyRigid Bool := by
  rw [isTopologicallyRigid_iff_forall_apply_eq]
  push Not
  exact ⟨⟨Equiv.swap true false, continuous_of_discreteTopology,
    continuous_of_discreteTopology⟩, true, by simp⟩

end TopologicalRigidity

section Witnesses

open Set

/-- Every nonempty closed interval `[a, b] ⊆ ℝ` (`a ≤ b`) is a continuum. -/
theorem isContinuum_Icc_real {a b : ℝ} (hab : a ≤ b) : IsContinuum (Icc a b) :=
  ⟨nonempty_Icc.mpr hab, isCompact_Icc, isConnected_Icc hab⟩

/-- The two-point subset `{0, 1} ⊆ ℝ` is not a continuum. -/
theorem not_isContinuum_pair_zero_one_real : ¬ IsContinuum ({0, 1} : Set ℝ) := by
  intro h
  obtain ⟨x, hx01, hx1, hx0⟩ := h.isPreconnected (Iio 1) (Ioi 0) isOpen_Iio isOpen_Ioi
    (by rintro x (rfl | rfl) <;> simp) ⟨0, Or.inl rfl, zero_lt_one⟩ ⟨1, Or.inr rfl, zero_lt_one⟩
  rcases hx01 with rfl | rfl
  · exact lt_irrefl (0 : ℝ) hx0
  · exact lt_irrefl (1 : ℝ) hx1

/-- Non-vacuity witness for proper subcontinua (`K ≠ L` with `IsSubcontinuum K L`) on `ℝ`. -/
theorem exists_ne_and_isSubcontinuum_real :
    ∃ K L : Set ℝ, K ≠ L ∧ IsSubcontinuum K L := by
  refine ⟨Icc 0 1, Icc 0 2, fun h ↦ ?_, Icc_subset_Icc_right (by norm_num),
    isContinuum_Icc_real zero_le_one, isContinuum_Icc_real (by norm_num)⟩
  have h2 : (2 : ℝ) ∈ Icc 0 1 := h.symm ▸ ⟨by norm_num, le_rfl⟩; linarith [h2.2]

/-- Non-tautology witness for `TopologicalSpace.IsSubcontinuum` on `ℝ`. -/
theorem not_isSubcontinuum_pair_Icc_real : ¬ IsSubcontinuum ({0, 1} : Set ℝ) (Icc 0 1) :=
  fun h ↦ not_isContinuum_pair_zero_one_real h.left

/-- Non-vacuity witness for non-injective maps onto `ℝ` with preconnected fibers. -/
theorem exists_hasPreconnectedFibers_real :
    ∃ f : ℝ × unitInterval → ℝ, ¬ Function.Injective f ∧ HasPreconnectedFibers f :=
  ⟨Prod.fst, fun h ↦ zero_ne_one (congr_arg Prod.snd (h (a₁ := (0, 0)) (a₂ := (0, 1)) rfl)),
    isMonotoneSurjection_fst.hasPreconnectedFibers⟩

/-- The squaring map `x ↦ x ^ 2` on `ℝ` does not have preconnected fibers. -/
theorem not_hasPreconnectedFibers_sq_real : ¬ HasPreconnectedFibers (fun x : ℝ ↦ x ^ 2) := by
  intro h
  obtain ⟨z, -, hlt, hgt⟩ := h.2 1 (Iio 0) (Ioi 0) isOpen_Iio isOpen_Ioi
    (fun x (hx : x ^ 2 = 1) ↦ lt_or_gt_of_ne fun hx0 ↦ by norm_num [hx0] at hx)
    ⟨-1, by norm_num, by norm_num⟩ ⟨1, by norm_num, zero_lt_one⟩
  exact lt_asymm hlt hgt

/-- Non-vacuity witness for non-injective monotone surjections onto `ℝ`. -/
theorem exists_isMonotoneSurjection_real :
    ∃ f : ℝ × unitInterval → ℝ, ¬ Function.Injective f ∧ IsMonotoneSurjection f :=
  ⟨Prod.fst, fun h ↦ zero_ne_one (congr_arg Prod.snd (h (a₁ := (0, 0)) (a₂ := (0, 1)) rfl)),
    isMonotoneSurjection_fst⟩

/-- Constant maps on `ℝ` fail to be monotone surjections. -/
theorem not_isMonotoneSurjection_const_real (c : ℝ) : ¬ IsMonotoneSurjection (fun _ : ℝ ↦ c) := by
  intro h; obtain ⟨_, hx⟩ := h.surjective (c + 1); linarith

/-- Non-vacuity witness for `IsClosedMonotoneSurjection` on `ℝ`. -/
theorem exists_isClosedMonotoneSurjection_real : ∃ f : ℝ → ℝ, IsClosedMonotoneSurjection f :=
  ⟨id, isClosedMonotoneSurjection_id⟩

/-- Constant maps on `ℝ` fail to be closed monotone surjections. -/
theorem not_isClosedMonotoneSurjection_const_real (c : ℝ) :
    ¬ IsClosedMonotoneSurjection (fun _ : ℝ ↦ c) :=
  fun h ↦ not_isMonotoneSurjection_const_real c h.isMonotoneSurjection

/-- Non-vacuity witness for `IsTopologicallyRigid` on a `[Nontrivial]` space. -/
theorem exists_isTopologicallyRigid_nontrivial :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : Nontrivial X), IsTopologicallyRigid X :=
  ⟨Prop, inferInstance, ⟨⟨True, False, fun h ↦ h ▸ trivial⟩⟩, isTopologicallyRigid_prop⟩

/-- Non-tautology witness for `IsTopologicallyRigid` on a `[Nontrivial]` space. -/
theorem exists_not_isTopologicallyRigid_nontrivial :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : Nontrivial X), ¬ IsTopologicallyRigid X :=
  ⟨Bool, inferInstance, inferInstance, not_isTopologicallyRigid_discrete_bool⟩

end Witnesses

end TopologicalSpace

namespace Set

section CutPoints

variable {X : Type*} [TopologicalSpace X]

/-- A point `x ∈ X` is a *cut-point* of `S ⊆ X` if `x ∈ S`, `S` is connected, and the punctured
subset `S \ {x}` is not preconnected. -/
@[expose] def IsCutPoint (S : Set X) (x : X) : Prop :=
  x ∈ S ∧ IsConnected S ∧ ¬ IsPreconnected (S \ {x})

lemma isCutPoint_def (S : Set X) (x : X) :
    S.IsCutPoint x = (x ∈ S ∧ IsConnected S ∧ ¬ IsPreconnected (S \ {x})) := rfl

@[simp, grind =]
lemma isCutPoint_iff {S : Set X} {x : X} :
    S.IsCutPoint x ↔ x ∈ S ∧ IsConnected S ∧ ¬ IsPreconnected (S \ {x}) := Iff.rfl

/-- A point `t ∈ [0, 1]` (`unitInterval`) is a cut-point of `[0, 1]` if and only if `t ∈ (0, 1)`. -/
theorem isCutPoint_univ_unitInterval_iff (t : unitInterval) :
    (univ : Set unitInterval).IsCutPoint t ↔ t ∈ Ioo (0 : unitInterval) 1 := by
  refine ⟨fun h ↦ by_contra fun ht ↦ ?_, fun ht ↦ ⟨mem_univ t, isConnected_univ, fun hconn ↦ ?_⟩⟩
  · simp only [mem_Ioo, not_and_or, not_lt] at ht
    rcases ht with ht0 | ht1
    · obtain rfl : t = 0 := le_antisymm ht0 unitInterval.nonneg'
      have heq : (univ : Set unitInterval) \ {0} = Ioc 0 1 := by
        ext x
        simp only [mem_sdiff, mem_univ, mem_singleton_iff, true_and, mem_Ioc,
          unitInterval.le_one', and_true]
        exact ⟨fun hx ↦ lt_of_le_of_ne unitInterval.nonneg' (Ne.symm hx), ne_of_gt⟩
      exact h.2.2 (heq ▸ isPreconnected_Ioc)
    · obtain rfl : t = 1 := le_antisymm unitInterval.le_one' ht1
      have heq : (univ : Set unitInterval) \ {1} = Ico 0 1 := by
        ext x
        simp only [mem_sdiff, mem_univ, mem_singleton_iff, true_and, mem_Ico,
          unitInterval.nonneg', true_and]
        exact ⟨fun hx ↦ lt_of_le_of_ne unitInterval.le_one' hx, ne_of_lt⟩
      exact h.2.2 (heq ▸ isPreconnected_Ico)
  · obtain ⟨z, -, hzIio, hzIoi⟩ := hconn (Iio t) (Ioi t) isOpen_Iio isOpen_Ioi
      (fun _ hx ↦ lt_or_gt_of_ne (α := unitInterval) hx.2)
      ⟨0, ⟨mem_univ 0, ne_of_lt ht.1⟩, ht.1⟩ ⟨1, ⟨mem_univ 1, ne_of_gt ht.2⟩, ht.2⟩
    exact lt_asymm hzIio hzIoi

/-- Every interior point `x ∈ (a, b)` of `[a, b] ⊆ ℝ` is a cut-point of `[a, b]`. -/
theorem isCutPoint_Icc_real {a b x : ℝ} (hax : a < x) (hxb : x < b) :
    (Icc a b).IsCutPoint x := by
  have hab : a ≤ b := (hax.trans hxb).le
  refine ⟨⟨hax.le, hxb.le⟩, isConnected_Icc hab, fun hconn ↦ ?_⟩
  obtain ⟨z, -, hzIio, hzIoi⟩ := hconn (Iio x) (Ioi x) isOpen_Iio isOpen_Ioi
    (fun _ hy ↦ lt_or_gt_of_ne hy.2)
    ⟨a, ⟨⟨le_rfl, hab⟩, hax.ne⟩, hax⟩ ⟨b, ⟨⟨hab, le_rfl⟩, hxb.ne'⟩, hxb⟩
  exact lt_asymm hzIio hzIoi

/-- The left endpoint `a` of a closed interval `[a, b] ⊆ ℝ` is never a cut-point of `[a, b]`. -/
theorem not_isCutPoint_Icc_left_real (a b : ℝ) : ¬ (Icc a b).IsCutPoint a := by
  intro h
  have heq : Icc a b \ {a} = Ioc a b := by
    ext y
    simp only [mem_sdiff, mem_Icc, mem_singleton_iff, mem_Ioc]
    exact ⟨fun ⟨⟨hay, hyb⟩, hne⟩ ↦ ⟨lt_of_le_of_ne hay (Ne.symm hne), hyb⟩,
      fun ⟨hay, hyb⟩ ↦ ⟨⟨hay.le, hyb⟩, ne_of_gt hay⟩⟩
  exact h.2.2 (heq ▸ isPreconnected_Ioc)

end CutPoints

end Set

namespace Homeomorph

/-- Homeomorphisms preserve and reflect `TopologicalSpace.IsTopologicallyRigid`. -/
theorem isTopologicallyRigid_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) :
    TopologicalSpace.IsTopologicallyRigid X ↔ TopologicalSpace.IsTopologicallyRigid Y := by
  rw [TopologicalSpace.isTopologicallyRigid_iff_forall_apply_eq,
    TopologicalSpace.isTopologicallyRigid_iff_forall_apply_eq]
  refine ⟨fun hX h y ↦ e.symm.injective ?_, fun hY h x ↦ e.injective ?_⟩
  · simpa using hX ((e.trans h).trans e.symm) (e.symm y)
  · simpa using hY ((e.symm.trans h).trans e) (e x)

end Homeomorph
