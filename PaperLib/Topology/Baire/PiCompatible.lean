module

public import PaperLib.Topology.Separation.Semiregular
public import Mathlib.SetTheory.Cardinal.Basic
public import Mathlib.Topology.Baire.BaireMeasurable
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Bases
import Mathlib.Topology.Constructions

/-!
# $\pi$-Compatible Topologies and Admissible Extensions

This module develops the theory of $\pi$-networks between topologies, $\pi$-compatible topologies,
and admissible extensions of topologies on an arbitrary type $X$. Two topologies $\tau$ and $\sigma$
on $X$ are $\pi$-compatible when each forms a $\pi$-network for the other; $\sigma$ is an
admissible extension of $\tau$ when $\sigma \le \tau$ (every $\tau$-open set is $\sigma$-open) and
$\tau$ is a $\pi$-network for $\sigma$.

## Main declarations

- `TopologicalSpace.IsPiNetwork`, `TopologicalSpace.PiCompatible`,
  `TopologicalSpace.equivalence_piCompatible`:
  $\pi$-network relation and the equivalence relation of $\pi$-compatibility on
  `TopologicalSpace X`.
- `TopologicalSpace.IsAdmissibleExtension`, `TopologicalSpace.IsAdmissibleExtension.piCompatible`,
  `TopologicalSpace.IsAdmissibleExtension.of_le`,
  `TopologicalSpace.IsAdmissibleExtension.mono_right`:
  admissible extensions and their order-theoretic permanence properties.
- `TopologicalSpace.density`, `TopologicalSpace.PiCompatible.dense_iff`,
  `TopologicalSpace.PiCompatible.density_eq`:
  topological density and its invariance under $\pi$-compatibility.
- `TopologicalSpace.PiCompatible.isNowhereDense_iff`,
  `TopologicalSpace.PiCompatible.isMeagre_iff`,
  `TopologicalSpace.PiCompatible.exists_isOpen_union_isNowhereDense`,
  `TopologicalSpace.PiCompatible.baireMeasurableSet_iff`,
  `TopologicalSpace.PiCompatible.baireSpace_iff`,
  `TopologicalSpace.PiCompatible.exists_isGδ_subset_closure`:
  invariance of nowhere dense sets, meagre sets, sets with the Baire property, Baire spaces, and
  common $G_\delta$ $\pi$-networks under $\pi$-compatibility.
- `TopologicalSpace.PiCompatible.pi`, `TopologicalSpace.PiCompatible.baireSpace_pi_iff`:
  stability of $\pi$-compatibility, density, and the Baire property under arbitrary and finite
  products.
- `TopologicalSpace.IsAdmissibleExtension.exists_isOpen_subset_closure`,
  `TopologicalSpace.IsAdmissibleExtension.t0Space`,
  `TopologicalSpace.IsAdmissibleExtension.t1Space`,
  `TopologicalSpace.IsAdmissibleExtension.t2Space`,
  `TopologicalSpace.IsAdmissibleExtension.isFunctionallyHausdorff`:
  semi-openness of admissible extensions and preservation of $T_0$, $T_1$, $T_2$, and functional
  Hausdorffness.

## References

* Vitalij A. Chatyrko, *On $\pi$-compatible topologies and their special cases*,
  arXiv:2308.12799 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter Set Topology

universe u v

namespace TopologicalSpace

section Definitions

variable {X : Type*}

/-- A topology `τ` on `X` is a *$\pi$-network* for a topology `σ` on `X` if every nonempty
`σ`-open set contains a nonempty `τ`-open set. -/
@[expose] def IsPiNetwork (τ σ : TopologicalSpace X) : Prop :=
  ∀ O : Set X, IsOpen[σ] O → O.Nonempty → ∃ V : Set X, IsOpen[τ] V ∧ V.Nonempty ∧ V ⊆ O

lemma isPiNetwork_def (τ σ : TopologicalSpace X) :
    IsPiNetwork τ σ =
      (∀ O : Set X, IsOpen[σ] O → O.Nonempty → ∃ V : Set X, IsOpen[τ] V ∧ V.Nonempty ∧ V ⊆ O) :=
  rfl

lemma isPiNetwork_iff {τ σ : TopologicalSpace X} :
    IsPiNetwork τ σ ↔
      ∀ O : Set X, IsOpen[σ] O → O.Nonempty → ∃ V : Set X, IsOpen[τ] V ∧ V.Nonempty ∧ V ⊆ O :=
  Iff.rfl

@[simp]
lemma isPiNetwork_self (τ : TopologicalSpace X) : IsPiNetwork τ τ :=
  fun O hO hne ↦ ⟨O, hO, hne, Subset.rfl⟩

lemma IsPiNetwork.trans {τ₁ τ₂ τ₃ : TopologicalSpace X}
    (h₁₂ : IsPiNetwork τ₁ τ₂) (h₂₃ : IsPiNetwork τ₂ τ₃) : IsPiNetwork τ₁ τ₃ := by
  intro O hO hne
  obtain ⟨U, hU, hUne, hUO⟩ := h₂₃ O hO hne
  obtain ⟨V, hV, hVne, hVU⟩ := h₁₂ U hU hUne
  exact ⟨V, hV, hVne, hVU.trans hUO⟩

lemma IsPiNetwork.of_le {τ σ : TopologicalSpace X} (hle : τ ≤ σ) : IsPiNetwork τ σ :=
  fun O hO hne ↦ ⟨O, hle O hO, hne, Subset.rfl⟩

/-- Two topologies `τ` and `σ` on `X` are *$\pi$-compatible* if each is a $\pi$-network for the
other. -/
@[expose] def PiCompatible (τ σ : TopologicalSpace X) : Prop :=
  IsPiNetwork τ σ ∧ IsPiNetwork σ τ

lemma piCompatible_def (τ σ : TopologicalSpace X) :
    PiCompatible τ σ = (IsPiNetwork τ σ ∧ IsPiNetwork σ τ) :=
  rfl

lemma piCompatible_iff {τ σ : TopologicalSpace X} :
    PiCompatible τ σ ↔ IsPiNetwork τ σ ∧ IsPiNetwork σ τ :=
  Iff.rfl

@[simp]
lemma piCompatible_self (τ : TopologicalSpace X) : PiCompatible τ τ :=
  ⟨isPiNetwork_self τ, isPiNetwork_self τ⟩

lemma PiCompatible.symm {τ σ : TopologicalSpace X} (h : PiCompatible τ σ) : PiCompatible σ τ :=
  ⟨h.2, h.1⟩

lemma PiCompatible.trans {τ₁ τ₂ τ₃ : TopologicalSpace X}
    (h₁₂ : PiCompatible τ₁ τ₂) (h₂₃ : PiCompatible τ₂ τ₃) : PiCompatible τ₁ τ₃ :=
  ⟨h₁₂.1.trans h₂₃.1, h₂₃.2.trans h₁₂.2⟩

/-- $\pi$-compatibility is an equivalence relation on topologies on `X`. -/
theorem equivalence_piCompatible : Equivalence (PiCompatible (X := X)) where
  refl := piCompatible_self
  symm := PiCompatible.symm
  trans := PiCompatible.trans

/-- A topology `σ` on `X` is an *admissible extension* of a topology `τ` on `X` if `σ` is finer
than `τ` (`σ ≤ τ`, so every `τ`-open set is `σ`-open) and `τ` is a $\pi$-network for `σ`. -/
@[expose] def IsAdmissibleExtension (σ τ : TopologicalSpace X) : Prop :=
  σ ≤ τ ∧ IsPiNetwork τ σ

lemma isAdmissibleExtension_def (σ τ : TopologicalSpace X) :
    IsAdmissibleExtension σ τ = (σ ≤ τ ∧ IsPiNetwork τ σ) :=
  rfl

lemma isAdmissibleExtension_iff {σ τ : TopologicalSpace X} :
    IsAdmissibleExtension σ τ ↔ σ ≤ τ ∧ IsPiNetwork τ σ :=
  Iff.rfl

@[simp]
lemma isAdmissibleExtension_self (τ : TopologicalSpace X) : IsAdmissibleExtension τ τ :=
  ⟨le_rfl, isPiNetwork_self τ⟩

lemma IsAdmissibleExtension.le {σ τ : TopologicalSpace X} (h : IsAdmissibleExtension σ τ) :
    σ ≤ τ :=
  h.1

lemma IsAdmissibleExtension.isPiNetwork {σ τ : TopologicalSpace X}
    (h : IsAdmissibleExtension σ τ) : IsPiNetwork τ σ :=
  h.2

/-- Every admissible extension `σ` of `τ` is $\pi$-compatible with `τ`. -/
theorem IsAdmissibleExtension.piCompatible {σ τ : TopologicalSpace X}
    (h : IsAdmissibleExtension σ τ) : PiCompatible τ σ :=
  ⟨h.2, IsPiNetwork.of_le h.1⟩

theorem IsAdmissibleExtension.trans {ν σ τ : TopologicalSpace X}
    (hνσ : IsAdmissibleExtension ν σ) (hστ : IsAdmissibleExtension σ τ) :
    IsAdmissibleExtension ν τ :=
  ⟨hνσ.1.trans hστ.1, hστ.2.trans hνσ.2⟩

/-- If `σ` and `ν` are admissible extensions of `τ` with `ν ≤ σ` (so `ν` is finer than `σ`),
then `ν` is an admissible extension of `σ`. -/
theorem IsAdmissibleExtension.of_le {τ σ ν : TopologicalSpace X}
    (hνσ : ν ≤ σ) (hσ : IsAdmissibleExtension σ τ) (hν : IsAdmissibleExtension ν τ) :
    IsAdmissibleExtension ν σ :=
  ⟨hνσ, IsPiNetwork.trans (τ₂ := τ) (IsPiNetwork.of_le hσ.1) hν.2⟩

/-- Any intermediate topology between `τ` and an admissible extension `ν` of `τ` is also an
admissible extension of `τ`. -/
theorem IsAdmissibleExtension.mono_right {τ σ ν : TopologicalSpace X}
    (hνσ : ν ≤ σ) (hστ : σ ≤ τ) (hν : IsAdmissibleExtension ν τ) :
    IsAdmissibleExtension σ τ :=
  ⟨hστ, IsPiNetwork.trans (τ₂ := ν) hν.2 (IsPiNetwork.of_le hνσ)⟩

/-- Two admissible extensions `σ` and `ν` of a common topology `τ` are $\pi$-compatible and have
meet `σ ⊔ ν` finer than `τ`. -/
theorem IsAdmissibleExtension.piCompatible_of_common {τ σ ν : TopologicalSpace X}
    (hσ : IsAdmissibleExtension σ τ) (hν : IsAdmissibleExtension ν τ) :
    PiCompatible ν σ ∧ σ ⊔ ν ≤ τ :=
  ⟨PiCompatible.trans (τ₂ := τ) hν.piCompatible.symm hσ.piCompatible, sup_le hσ.1 hν.1⟩

/-- The topological density $d(X)$ of a topological space $X$: the least cardinality of a dense
subset of $X$. -/
@[expose] noncomputable def density (X : Type u) [TopologicalSpace X] : Cardinal.{u} :=
  sInf {c : Cardinal.{u} | ∃ s : Set X, Dense s ∧ Cardinal.mk s = c}

lemma density_def (X : Type u) [TopologicalSpace X] :
    density X = sInf {c : Cardinal.{u} | ∃ s : Set X, Dense s ∧ Cardinal.mk s = c} :=
  rfl

lemma density_le_of_dense {X : Type u} [TopologicalSpace X] {s : Set X} (hs : Dense s) :
    density X ≤ Cardinal.mk s :=
  csInf_le (OrderBot.bddBelow _) ⟨s, hs, rfl⟩

lemma exists_dense_cardinal_eq_density (X : Type u) [TopologicalSpace X] :
    ∃ s : Set X, Dense s ∧ Cardinal.mk s = density X :=
  csInf_mem (⟨Cardinal.mk (Set.univ : Set X), Set.univ, dense_univ, rfl⟩ :
    {c : Cardinal.{u} | ∃ s : Set X, Dense s ∧ Cardinal.mk s = c}.Nonempty)

end Definitions

section PiCompatibleTheorems

variable {X : Type*}

private lemma piCompatible_isNowhereDense_imp {τ σ : TopologicalSpace X}
    (h : PiCompatible τ σ) {s : Set X} (hs : @IsNowhereDense X τ s) :
    @IsNowhereDense X σ s := by
  change @interior X τ (@closure X τ s) = ∅ at hs
  change @interior X σ (@closure X σ s) = ∅
  rw [eq_empty_iff_forall_notMem] at hs ⊢
  intro x hx
  have hopen_int : IsOpen[σ] (@interior X σ (@closure X σ s)) :=
    @isOpen_interior X σ (@closure X σ s)
  obtain ⟨V, hV, hVne, hVsub⟩ := h.1 _ hopen_int ⟨x, hx⟩
  have hV_cl : V ⊆ @closure X τ s := by
    intro y hy
    rw [@mem_closure_iff X τ]
    intro U hU hyU
    obtain ⟨W, hW, hWne, hWsub⟩ := h.2 (V ∩ U) (@IsOpen.inter X τ V U hV hU) ⟨y, hy, hyU⟩
    have hW_cl : W ⊆ @closure X σ s :=
      hWsub.trans (inter_subset_left.trans (hVsub.trans (@interior_subset X σ _)))
    obtain ⟨z, hzW⟩ := hWne
    have hz_cl : z ∈ @closure X σ s := hW_cl hzW
    rw [@mem_closure_iff X σ] at hz_cl
    obtain ⟨w, hwW, hws⟩ := hz_cl W hW hzW
    exact ⟨w, (hWsub hwW).2, hws⟩
  obtain ⟨y, hyV⟩ := hVne
  exact hs y ((@interior_maximal X τ (@closure X τ s) V hV_cl hV) hyV)

/-- $\pi$-compatible topologies have the exact same family of nowhere dense sets. -/
theorem PiCompatible.isNowhereDense_iff {τ σ : TopologicalSpace X} (h : PiCompatible τ σ)
    {s : Set X} : @IsNowhereDense X τ s ↔ @IsNowhereDense X σ s :=
  ⟨piCompatible_isNowhereDense_imp h, piCompatible_isNowhereDense_imp h.symm⟩

/-- $\pi$-compatible topologies have the exact same family of meagre sets. -/
theorem PiCompatible.isMeagre_iff {τ σ : TopologicalSpace X} (h : PiCompatible τ σ)
    {s : Set X} : @IsMeagre X τ s ↔ @IsMeagre X σ s := by
  simp only [@isMeagre_iff_countable_union_isNowhereDense X τ,
    @isMeagre_iff_countable_union_isNowhereDense X σ, h.isNowhereDense_iff]

/-- If `τ` and `σ` are $\pi$-compatible topologies on `X` and `O` is a nonempty `τ`-open set,
then `Oσ = interior[σ] O` is nonempty and `O \ closure[σ] Oσ` is nowhere dense. -/
theorem PiCompatible.isNowhereDense_sdiff_closure_interior {τ σ : TopologicalSpace X}
    (h : PiCompatible τ σ) {O : Set X} (hO : IsOpen[τ] O) (hne : O.Nonempty) :
    (@interior X σ O).Nonempty ∧
      @IsNowhereDense X σ (O \ @closure X σ (@interior X σ O)) := by
  set Oσ := @interior X σ O
  have hOσ_ne : Oσ.Nonempty := by
    obtain ⟨V, hV, hVne, hVO⟩ := h.2 O hO hne
    obtain ⟨x, hxV⟩ := hVne
    exact ⟨x, (@interior_maximal X σ O V hVO hV) hxV⟩
  refine ⟨hOσ_ne, ?_⟩
  set A := O \ @closure X σ Oσ
  change @interior X σ (@closure X σ A) = ∅
  by_contra hA_ne
  have hW_ne : (@interior X σ (@closure X σ A)).Nonempty :=
    ne_empty_iff_nonempty.mp hA_ne
  set Wσ := @interior X σ (@closure X σ A)
  have hWσ_open : IsOpen[σ] Wσ := @isOpen_interior X σ (@closure X σ A)
  obtain ⟨Tτ, hTτ, hTτ_ne, hTτ_sub⟩ := h.1 Wσ hWσ_open hW_ne
  have hWσ_disj : Disjoint Wσ Oσ := by
    rw [disjoint_left]
    intro x hxW hxO
    have hx_clA : x ∈ @closure X σ A := (@interior_subset X σ _) hxW
    rw [@mem_closure_iff X σ] at hx_clA
    obtain ⟨y, hyO, hyA⟩ := hx_clA Oσ (@isOpen_interior X σ O) hxO
    exact hyA.2 ((@subset_closure X σ _) hyO)
  by_cases h_inter : (Tτ ∩ O).Nonempty
  · obtain ⟨Pσ, hPσ, hPσ_ne, hPσ_sub⟩ :=
      h.2 (Tτ ∩ O) (@IsOpen.inter X τ Tτ O hTτ hO) h_inter
    obtain ⟨x, hxP⟩ := hPσ_ne
    have hxOσ : x ∈ Oσ :=
      (@interior_maximal X σ O Pσ (hPσ_sub.trans inter_subset_right) hPσ) hxP
    have hxWσ : x ∈ Wσ := hTτ_sub (hPσ_sub hxP).1
    exact disjoint_left.mp hWσ_disj hxWσ hxOσ
  · rw [not_nonempty_iff_eq_empty] at h_inter
    obtain ⟨Qσ, hQσ, hQσ_ne, hQσ_sub⟩ := h.2 Tτ hTτ hTτ_ne
    obtain ⟨x, hxQ⟩ := hQσ_ne
    have hxWσ : x ∈ Wσ := hTτ_sub (hQσ_sub hxQ)
    have hx_clA : x ∈ @closure X σ A := (@interior_subset X σ _) hxWσ
    rw [@mem_closure_iff X σ] at hx_clA
    obtain ⟨y, hyQ, hyA⟩ := hx_clA Qσ hQσ hxQ
    have : y ∈ Tτ ∩ O := ⟨hQσ_sub hyQ, hyA.1⟩
    rw [h_inter] at this
    exact this

/-- For $\pi$-compatible topologies `τ` and `σ`, every nonempty `τ`-open set decomposes as the
union of a nonempty `σ`-open set and a set that is nowhere dense in both `τ` and `σ`. -/
theorem PiCompatible.exists_isOpen_union_isNowhereDense {τ σ : TopologicalSpace X}
    (h : PiCompatible τ σ) {O : Set X} (hO : IsOpen[τ] O) (hne : O.Nonempty) :
    ∃ V A : Set X, IsOpen[σ] V ∧ V.Nonempty ∧ @IsNowhereDense X σ A ∧ @IsNowhereDense X τ A ∧
      O = V ∪ A := by
  obtain ⟨hOσ_ne, hA₂⟩ := h.isNowhereDense_sdiff_closure_interior hO hne
  set Oσ := @interior X σ O
  set A₁ := (@closure X σ Oσ \ Oσ) ∩ O
  set A₂ := O \ @closure X σ Oσ
  have hA₁_nwd : @IsNowhereDense X σ A₁ := by
    have hfr : @IsNowhereDense X σ (@closure X σ Oσ \ Oσ) := by
      change @interior X σ (@closure X σ (@closure X σ Oσ \ Oσ)) = ∅
      have hclosed : IsClosed[σ] (@closure X σ Oσ \ Oσ) :=
        (@IsClosed.sdiff X (@closure X σ Oσ) Oσ σ (@isClosed_closure X σ _)
          (@isOpen_interior X σ O))
      rw [hclosed.closure_eq, eq_empty_iff_forall_notMem]
      intro x hx
      have hx_int : x ∈ @interior X σ (@closure X σ Oσ) :=
        (@interior_mono X σ (@closure X σ Oσ \ Oσ) (@closure X σ Oσ) Set.sdiff_subset) hx
      have hx_cl : x ∈ @closure X σ Oσ := (@interior_subset X σ _) hx_int
      rw [@mem_closure_iff X σ] at hx_cl
      obtain ⟨y, hy_int, hy_Oσ⟩ := hx_cl _ (@isOpen_interior X σ (@closure X σ Oσ \ Oσ)) hx
      have hy_mem : y ∈ @closure X σ Oσ \ Oσ := (@interior_subset X σ _) hy_int
      exact hy_mem.2 hy_Oσ
    exact @IsNowhereDense.mono X σ _ _ inter_subset_left hfr
  refine ⟨Oσ, A₁ ∪ A₂, @isOpen_interior X σ O, hOσ_ne,
    @IsNowhereDense.union X σ _ _ hA₁_nwd hA₂,
    h.isNowhereDense_iff.mpr (@IsNowhereDense.union X σ _ _ hA₁_nwd hA₂), ?_⟩
  ext x
  simp only [Oσ, A₁, A₂, mem_union, mem_inter_iff, Set.mem_sdiff]
  constructor
  · intro hxO
    by_cases hxOσ : x ∈ @interior X σ O
    · exact Or.inl hxOσ
    · by_cases hxcl : x ∈ @closure X σ (@interior X σ O)
      · exact Or.inr (Or.inl ⟨⟨hxcl, hxOσ⟩, hxO⟩)
      · exact Or.inr (Or.inr ⟨hxO, hxcl⟩)
  · rintro (hxOσ | ⟨_, hxO⟩ | ⟨hxO, _⟩)
    · exact (@interior_subset X σ _) hxOσ
    · exact hxO
    · exact hxO

/-- $\pi$-compatible topologies have the exact same family of sets possessing the Baire
property. -/
theorem PiCompatible.baireMeasurableSet_iff {τ σ : TopologicalSpace X} (h : PiCompatible τ σ)
    {B : Set X} : @BaireMeasurableSet X τ B ↔ @BaireMeasurableSet X σ B := by
  suffices imp : ∀ {τ₁ τ₂ : TopologicalSpace X}, PiCompatible τ₁ τ₂ →
      @BaireMeasurableSet X τ₁ B → @BaireMeasurableSet X τ₂ B from
    ⟨imp h, imp h.symm⟩
  intro τ₁ τ₂ h₁₂ hB
  rw [@BaireMeasurableSet.iff_residualEq_isOpen X τ₁] at hB
  obtain ⟨O, hO, hBO⟩ := hB
  have hsymm_meagre : @IsMeagre X τ₁ ((O \ B) ∪ (B \ O)) := by
    have hBO' : {x | x ∈ B ↔ x ∈ O} ∈ @residual X τ₁ := Filter.eventuallyEqSet_iff.mp hBO
    have hcompl : {x | x ∈ B ↔ x ∈ O}ᶜ = (O \ B) ∪ (B \ O) := by
      ext x
      simp only [mem_compl_iff, Set.mem_ofPred_eq, mem_union, Set.mem_sdiff]
      tauto
    change ((O \ B) ∪ (B \ O))ᶜ ∈ @residual X τ₁
    rwa [← hcompl, compl_compl]
  have hM₁ : @IsMeagre X τ₂ (O \ B) :=
    (h₁₂.isMeagre_iff).mp (@IsMeagre.mono X τ₁ _ _ subset_union_left hsymm_meagre)
  have hN₁ : @IsMeagre X τ₂ (B \ O) :=
    (h₁₂.isMeagre_iff).mp (@IsMeagre.mono X τ₁ _ _ subset_union_right hsymm_meagre)
  by_cases hOne : O.Nonempty
  · obtain ⟨V, A, hV, _, hA₂, _, hOVA⟩ := h₁₂.exists_isOpen_union_isNowhereDense hO hOne
    have hV_bm : @BaireMeasurableSet X τ₂ V := @IsOpen.baireMeasurableSet X τ₂ V hV
    have hA_bm : @BaireMeasurableSet X τ₂ A :=
      @IsMeagre.baireMeasurableSet X τ₂ A (@IsNowhereDense.isMeagre X τ₂ A hA₂)
    have hO_bm : @BaireMeasurableSet X τ₂ O := hOVA ▸ hV_bm.union hA_bm
    have hM_bm : @BaireMeasurableSet X τ₂ (O \ B) :=
      @IsMeagre.baireMeasurableSet X τ₂ (O \ B) hM₁
    have hN_bm : @BaireMeasurableSet X τ₂ (B \ O) :=
      @IsMeagre.baireMeasurableSet X τ₂ (B \ O) hN₁
    have hBeq : B = (O \ (O \ B)) ∪ (B \ O) := by
      ext x
      simp only [mem_union, Set.mem_sdiff]
      tauto
    rw [hBeq]
    exact (hO_bm.diff hM_bm).union hN_bm
  · rw [not_nonempty_iff_eq_empty] at hOne
    subst hOne
    have hBeq : B = B \ ∅ := by simp
    rw [hBeq]
    exact @IsMeagre.baireMeasurableSet X τ₂ (B \ ∅) hN₁

private lemma baireSpace_imp_of_piCompatible {τ σ : TopologicalSpace X}
    (h : PiCompatible τ σ) (hBaire : @BaireSpace X τ) : @BaireSpace X σ := by
  rw [@baireSpace_iff_interior_iUnion_eq_empty X σ]
  intro Y _ hY_nwd_σ
  have hY_nwd_τ : ∀ n, @IsNowhereDense X τ (Y n) := fun n ↦
    (h.isNowhereDense_iff).mpr (hY_nwd_σ n)
  have h_union_meagre_τ : @IsMeagre X τ (⋃ n, Y n) :=
    @isMeagre_iUnion X ℕ τ _ _ fun n ↦ @IsNowhereDense.isMeagre X τ _ (hY_nwd_τ n)
  rw [eq_empty_iff_forall_notMem]
  intro x hx
  have hU_open : IsOpen[σ] (@interior X σ (⋃ n, Y n)) := @isOpen_interior X σ (⋃ n, Y n)
  obtain ⟨V, hV, hVne, hVU⟩ := h.1 _ hU_open ⟨x, hx⟩
  have hV_meagre_τ : @IsMeagre X τ V :=
    @IsMeagre.mono X τ _ _ (hVU.trans (@interior_subset X σ _)) h_union_meagre_τ
  exact @not_isMeagre_of_isOpen X τ hBaire _ hV hVne hV_meagre_τ

/-- $\pi$-compatible topologies preserve the Baire space property in both directions. -/
theorem PiCompatible.baireSpace_iff {τ σ : TopologicalSpace X} (h : PiCompatible τ σ) :
    @BaireSpace X τ ↔ @BaireSpace X σ :=
  ⟨baireSpace_imp_of_piCompatible h, baireSpace_imp_of_piCompatible h.symm⟩

/-- If `τ` and `σ` are $\pi$-compatible topologies on `X` and `(X, τ)` is a Baire space, then
every nonempty `τ`-open set `O` contains a nonempty set `B` that is $G_\delta$ in both `τ` and
`σ` and dense in `O` with respect to `τ`. -/
theorem PiCompatible.exists_isGδ_subset_closure {τ σ : TopologicalSpace X}
    (h : PiCompatible τ σ) (hBaire : @BaireSpace X τ) {O : Set X} (hO : IsOpen[τ] O)
    (hne : O.Nonempty) :
    ∃ B : Set X, B.Nonempty ∧ @IsGδ X τ B ∧ @IsGδ X σ B ∧ B ⊆ O ∧ O ⊆ @closure X τ B := by
  have step_τ_σ : ∀ U : Set X, IsOpen[τ] U → U.Nonempty →
      ∃ V : Set X, IsOpen[σ] V ∧ V.Nonempty ∧ V ⊆ U ∧ @IsNowhereDense X τ (U \ V) := by
    intro U hU hUne
    obtain ⟨V, A, hV, hVne, _, hAτ, hUVA⟩ := h.exists_isOpen_union_isNowhereDense hU hUne
    refine ⟨V, hV, hVne, ?_, ?_⟩
    · rw [hUVA]
      exact subset_union_left
    · refine @IsNowhereDense.mono X τ _ _ ?_ hAτ
      rw [hUVA]
      intro x hx
      rcases hx.1 with hxV | hxA
      · exact False.elim (hx.2 hxV)
      · exact hxA
  have step_σ_τ : ∀ V : Set X, IsOpen[σ] V → V.Nonempty →
      ∃ U : Set X, IsOpen[τ] U ∧ U.Nonempty ∧ U ⊆ V ∧ @IsNowhereDense X τ (V \ U) := by
    intro V hV hVne
    obtain ⟨U, A, hU, hUne, hAτ, _, hVUA⟩ := h.symm.exists_isOpen_union_isNowhereDense hV hVne
    refine ⟨U, hU, hUne, ?_, ?_⟩
    · rw [hVUA]
      exact subset_union_left
    · refine @IsNowhereDense.mono X τ _ _ ?_ hAτ
      rw [hVUA]
      intro x hx
      rcases hx.1 with hxU | hxA
      · exact False.elim (hx.2 hxU)
      · exact hxA
  let P : ℕ → Σ' (U : Set X) (V : Set X),
      IsOpen[τ] U ∧ U.Nonempty ∧ IsOpen[σ] V ∧ V.Nonempty ∧ V ⊆ U ∧
        @IsNowhereDense X τ (U \ V) :=
    Nat.rec
      (by
        let V₁ := Classical.choose (step_τ_σ O hO hne)
        have hV₁ := Classical.choose_spec (step_τ_σ O hO hne)
        exact ⟨O, V₁, hO, hne, hV₁.1, hV₁.2.1, hV₁.2.2.1, hV₁.2.2.2⟩)
      (fun _ prev ↦ by
        obtain ⟨_, Vn, _, _, hVn_open, hVn_ne, _, _⟩ := prev
        let U_next := Classical.choose (step_σ_τ Vn hVn_open hVn_ne)
        have hU_next := Classical.choose_spec (step_σ_τ Vn hVn_open hVn_ne)
        let V_next := Classical.choose (step_τ_σ U_next hU_next.1 hU_next.2.1)
        have hV_next := Classical.choose_spec (step_τ_σ U_next hU_next.1 hU_next.2.1)
        exact ⟨U_next, V_next, hU_next.1, hU_next.2.1, hV_next.1, hV_next.2.1,
          hV_next.2.2.1, hV_next.2.2.2⟩)
  let U : ℕ → Set X := fun n ↦ (P n).1
  let V : ℕ → Set X := fun n ↦ (P n).2.1
  have hU_open : ∀ n, IsOpen[τ] (U n) := fun n ↦ (P n).2.2.1
  have hV_open : ∀ n, IsOpen[σ] (V n) := fun n ↦ (P n).2.2.2.2.1
  have hVU : ∀ n, V n ⊆ U n := fun n ↦ (P n).2.2.2.2.2.2.1
  have hUV_succ : ∀ n, U (n + 1) ⊆ V n := fun n ↦
    (Classical.choose_spec (step_σ_τ (V n) (hV_open n) (P n).2.2.2.2.2.1)).2.2.1
  have hU_zero : U 0 = O := rfl
  have h_eq_inter : (⋂ n, U n) = ⋂ n, V n := by
    apply Subset.antisymm
    · intro x hx
      rw [mem_iInter] at hx ⊢
      intro n
      exact hUV_succ n (hx (n + 1))
    · intro x hx
      rw [mem_iInter] at hx ⊢
      intro n
      exact hVU n (hx n)
  have hU_diff_meagre : ∀ n, @IsMeagre X τ (O \ U n) := by
    intro n
    induction n with
    | zero =>
      rw [hU_zero, Set.sdiff_self]
      exact @IsMeagre.empty X τ
    | succ k ih =>
      have hsub : O \ U (k + 1) ⊆ (O \ U k) ∪ (U k \ V k) ∪ (V k \ U (k + 1)) := by
        intro x hx
        by_cases hxk : x ∈ U k
        · by_cases hvk : x ∈ V k
          · exact Or.inr ⟨hvk, hx.2⟩
          · exact Or.inl (Or.inr ⟨hxk, hvk⟩)
        · exact Or.inl (Or.inl ⟨hx.1, hxk⟩)
      have h1 : @IsMeagre X τ (U k \ V k) :=
        @IsNowhereDense.isMeagre X τ _ (P k).2.2.2.2.2.2.2
      have h2 : @IsMeagre X τ (V k \ U (k + 1)) :=
        @IsNowhereDense.isMeagre X τ _
          (Classical.choose_spec (step_σ_τ (V k) (hV_open k) (P k).2.2.2.2.2.1)).2.2.2
      exact @IsMeagre.mono X τ _ _ hsub
        (@IsMeagre.union X τ _ _ (@IsMeagre.union X τ _ _ ih h1) h2)
  have hO_diff_inter_meagre : @IsMeagre X τ (O \ ⋂ n, U n) := by
    have heq : O \ ⋂ n, U n = ⋃ n, (O \ U n) := by
      ext x
      simp only [Set.mem_sdiff, mem_iInter, mem_iUnion]
      push Not
      tauto
    rw [heq]
    exact @isMeagre_iUnion X ℕ τ _ _ hU_diff_meagre
  set B := ⋂ n, U n
  have hB_sub_O : B ⊆ O := by
    rw [← hU_zero]
    exact iInter_subset U 0
  have hO_cl_B : O ⊆ @closure X τ B := by
    intro x hxO
    rw [@mem_closure_iff X τ]
    intro W hW hxW
    have hWO_open : IsOpen[τ] (W ∩ O) := @IsOpen.inter X τ W O hW hO
    have hWO_ne : (W ∩ O).Nonempty := ⟨x, hxW, hxO⟩
    by_contra hdisj
    rw [not_nonempty_iff_eq_empty] at hdisj
    have hWO_sub : W ∩ O ⊆ O \ B := by
      intro y hy
      refine ⟨hy.2, fun hyB ↦ ?_⟩
      have : y ∈ W ∩ B := ⟨hy.1, hyB⟩
      rw [hdisj] at this
      exact this
    have hWO_meagre : @IsMeagre X τ (W ∩ O) :=
      @IsMeagre.mono X τ _ _ hWO_sub hO_diff_inter_meagre
    exact @not_isMeagre_of_isOpen X τ hBaire _ hWO_open hWO_ne hWO_meagre
  have hB_ne : B.Nonempty := by
    obtain ⟨x, hxO⟩ := hne
    have hx_cl : x ∈ @closure X τ B := hO_cl_B hxO
    rw [@mem_closure_iff X τ] at hx_cl
    obtain ⟨y, _, hyB⟩ := hx_cl Set.univ (@isOpen_univ X τ) trivial
    exact ⟨y, hyB⟩
  refine ⟨B, hB_ne, @IsGδ.iInter_of_isOpen X ℕ τ _ _ hU_open, ?_, hB_sub_O, hO_cl_B⟩
  rw [h_eq_inter]
  exact @IsGδ.iInter_of_isOpen X ℕ σ _ _ hV_open

/-- If `τ` and `σ` are $\pi$-compatible topologies on `X`, then a subset of `X` is dense in
`(X, τ)` if and only if it is dense in `(X, σ)`. -/
theorem PiCompatible.dense_iff {τ σ : TopologicalSpace X} (h : PiCompatible τ σ) {A : Set X} :
    @Dense X τ A ↔ @Dense X σ A := by
  suffices imp : ∀ {τ₁ τ₂ : TopologicalSpace X}, PiCompatible τ₁ τ₂ →
      @Dense X τ₁ A → @Dense X τ₂ A from
    ⟨imp h, imp h.symm⟩
  intro τ₁ τ₂ h₁₂ hA
  rw [@dense_iff_inter_open X τ₂]
  intro U hU hUne
  obtain ⟨V, hV, hVne, hVU⟩ := h₁₂.1 U hU hUne
  obtain ⟨x, hxV, hxA⟩ := (@dense_iff_inter_open X τ₁ A).mp hA V hV hVne
  exact ⟨x, hVU hxV, hxA⟩

/-- $\pi$-compatible topologies on a type have equal topological density. -/
theorem PiCompatible.density_eq {X : Type u} {τ σ : TopologicalSpace X} (h : PiCompatible τ σ) :
    @density X τ = @density X σ := by
  simp only [density_def, h.dense_iff]

/-- Arbitrary products of families of $\pi$-compatible topologies are $\pi$-compatible. -/
theorem PiCompatible.pi {ι : Type*} {X : ι → Type*} {τ σ : ∀ i, TopologicalSpace (X i)}
    (h : ∀ i, PiCompatible (τ i) (σ i)) :
    PiCompatible (@Pi.topologicalSpace ι X τ) (@Pi.topologicalSpace ι X σ) := by
  suffices imp : ∀ (τ' σ' : ∀ i, TopologicalSpace (X i)),
      (∀ i, IsPiNetwork (τ' i) (σ' i)) →
      IsPiNetwork (@Pi.topologicalSpace ι X τ') (@Pi.topologicalSpace ι X σ') from
    ⟨imp τ σ fun i ↦ (h i).1, imp σ τ fun i ↦ (h i).2⟩
  intro τ' σ' h' O hO hne
  obtain ⟨x, hxO⟩ := hne
  rw [@isOpen_pi_iff ι X σ'] at hO
  obtain ⟨I, u, hu_mem, hu_sub⟩ := hO x hxO
  have h_choice : ∀ i : I, ∃ v : Set (X i), IsOpen[τ' i] v ∧ v.Nonempty ∧ v ⊆ u i :=
    fun i ↦ h' i (u i) (hu_mem i i.property).1 ⟨x i, (hu_mem i i.property).2⟩
  choose v hv_open hv_ne hv_sub using h_choice
  classical
  let w : ∀ i, Set (X i) := fun i ↦ if hi : i ∈ I then v ⟨i, hi⟩ else Set.univ
  refine ⟨Set.pi (↑I) w, ?_, ?_, ?_⟩
  · refine @isOpen_set_pi ι X τ' I w I.finite_toSet fun i hi ↦ ?_
    have hi' : i ∈ I := Finset.mem_coe.mp hi
    dsimp only [w]
    rw [dite_eq_left hi']
    exact hv_open ⟨i, hi'⟩
  · have h_nonempty : ∀ i, (w i).Nonempty := fun i ↦ by
      dsimp only [w]
      split_ifs with hi
      · exact hv_ne ⟨i, hi⟩
      · exact ⟨x i, trivial⟩
    choose y hy using h_nonempty
    exact ⟨y, fun i _ ↦ hy i⟩
  · intro z hz
    apply hu_sub
    intro i hi
    have hi' : i ∈ I := Finset.mem_coe.mp hi
    have hzi : z i ∈ w i := hz i hi
    dsimp only [w] at hzi
    rw [dite_eq_left hi'] at hzi
    exact hv_sub ⟨i, hi'⟩ hzi

/-- Product spaces built from $\pi$-compatible factor topologies have equal topological
density. -/
theorem PiCompatible.density_pi_eq {ι : Type u} {X : ι → Type v}
    {τ σ : ∀ i, TopologicalSpace (X i)} (h : ∀ i, PiCompatible (τ i) (σ i)) :
    @density (∀ i, X i) (@Pi.topologicalSpace ι X τ) =
      @density (∀ i, X i) (@Pi.topologicalSpace ι X σ) :=
  (PiCompatible.pi h).density_eq

/-- Product spaces built from $\pi$-compatible factor topologies are simultaneously Baire or
non-Baire. -/
theorem PiCompatible.baireSpace_pi_iff {ι : Type*} {X : ι → Type*}
    {τ σ : ∀ i, TopologicalSpace (X i)} (h : ∀ i, PiCompatible (τ i) (σ i)) :
    @BaireSpace (∀ i, X i) (@Pi.topologicalSpace ι X τ) ↔
      @BaireSpace (∀ i, X i) (@Pi.topologicalSpace ι X σ) :=
  (PiCompatible.pi h).baireSpace_iff

end PiCompatibleTheorems

section AdmissibleExtensionTheorems

variable {X : Type*}

/-- If `σ` is an admissible extension of `τ`, then every nonempty `σ`-open set `O` is semi-open
in `(X, τ)`: there exists a nonempty `τ`-open set `V` with `V ⊆ O ⊆ closure[τ] V`. -/
theorem IsAdmissibleExtension.exists_isOpen_subset_closure {σ τ : TopologicalSpace X}
    (h : IsAdmissibleExtension σ τ) {O : Set X} (hO : IsOpen[σ] O) (hne : O.Nonempty) :
    ∃ V : Set X, IsOpen[τ] V ∧ V.Nonempty ∧ V ⊆ O ∧ O ⊆ @closure X τ V := by
  set V := @interior X τ O
  have hVne : V.Nonempty := by
    obtain ⟨U, hU, hUne, hUO⟩ := h.2 O hO hne
    obtain ⟨x, hxU⟩ := hUne
    exact ⟨x, (@interior_maximal X τ O U hUO hU) hxU⟩
  refine ⟨V, @isOpen_interior X τ O, hVne, @interior_subset X τ _, ?_⟩
  intro x hxO
  by_contra hx_cl
  set W := O \ @closure X τ V
  have hW_open : IsOpen[σ] W :=
    @IsOpen.inter X σ O (@closure X τ V)ᶜ hO
      (h.1 _ (@IsClosed.isOpen_compl X τ (@closure X τ V) (@isClosed_closure X τ _)))
  have hW_ne : W.Nonempty := ⟨x, hxO, hx_cl⟩
  obtain ⟨U, hU, hUne, hUW⟩ := h.2 W hW_open hW_ne
  obtain ⟨y, hyU⟩ := hUne
  have hyW : y ∈ W := hUW hyU
  have hyV : y ∈ V := (@interior_maximal X τ O U (hUW.trans Set.sdiff_subset) hU) hyU
  exact hyW.2 ((@subset_closure X τ _) hyV)

/-- Every admissible extension of a $T_0$ space is $T_0$. -/
theorem IsAdmissibleExtension.t0Space {σ τ : TopologicalSpace X}
    (h : IsAdmissibleExtension σ τ) (hT0 : @T0Space X τ) : @T0Space X σ := by
  rw [@t0Space_iff_inseparable X σ]
  intro x y hxy
  apply (@t0Space_iff_inseparable X τ).mp hT0
  rw [@inseparable_iff_forall_isOpen X τ]
  intro U hU
  exact ((@inseparable_iff_forall_isOpen X σ x y).mp hxy) U (h.1 U hU)

/-- Every admissible extension of a $T_1$ space is $T_1$. -/
theorem IsAdmissibleExtension.t1Space {σ τ : TopologicalSpace X}
    (h : IsAdmissibleExtension σ τ) (hT1 : @T1Space X τ) : @T1Space X σ := by
  rw [@t1Space_iff_exists_open X σ]
  intro x y hxy
  obtain ⟨U, hU, hxU, hyU⟩ := (@t1Space_iff_exists_open X τ).mp hT1 hxy
  exact ⟨U, h.1 U hU, hxU, hyU⟩

/-- Every admissible extension of a Hausdorff ($T_2$) space is Hausdorff. -/
theorem IsAdmissibleExtension.t2Space {σ τ : TopologicalSpace X}
    (h : IsAdmissibleExtension σ τ) (hT2 : @T2Space X τ) : @T2Space X σ := by
  rw [@t2Space_iff_disjoint_nhds X σ]
  intro x y hxy
  obtain ⟨U, V, hU, hV, hxU, hyV, hdisj⟩ := @t2_separation X τ hT2 x y hxy
  exact disjoint_of_disjoint_of_mem hdisj
    (@IsOpen.mem_nhds X σ x U (h.1 U hU) hxU)
    (@IsOpen.mem_nhds X σ y V (h.1 V hV) hyV)

/-- Every admissible extension of a functionally Hausdorff space is functionally Hausdorff. -/
theorem IsAdmissibleExtension.isFunctionallyHausdorff {σ τ : TopologicalSpace X}
    (h : IsAdmissibleExtension σ τ) (hFH : @IsFunctionallyHausdorff X τ) :
    @IsFunctionallyHausdorff X σ := by
  rw [@isFunctionallyHausdorff_iff_exists_continuous_Icc X σ]
  intro x y hxy
  obtain ⟨f, hfxy⟩ := (@isFunctionallyHausdorff_iff_exists_continuous_Icc X τ).mp hFH hxy
  have hf_cont : @Continuous X (Set.Icc (0 : ℝ) 1) σ inferInstance f := by
    rw [@continuous_def X (Set.Icc (0 : ℝ) 1) σ inferInstance]
    intro U hU
    exact h.1 _
      (@Continuous.isOpen_preimage X (Set.Icc (0 : ℝ) 1) τ inferInstance f f.continuous U hU)
  exact ⟨@ContinuousMap.mk X (Set.Icc (0 : ℝ) 1) σ inferInstance f hf_cont, hfxy⟩

end AdmissibleExtensionTheorems

end TopologicalSpace
