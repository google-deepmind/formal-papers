module

public import PaperLib.Order.BooleanAlgebra.SigmaComplete

/-!
# Ambient Monotone Classes and Halmos's Theorem in General Boolean Algebras

This module develops ambient $\sigma$-complete Boolean subalgebras
(`BooleanAlgebra.IsSigmaCompleteSubalgebra`), ambient monotone classes
(`BooleanAlgebra.IsMonotoneClass`), ambient monotone closures (`BooleanAlgebra.monotoneClosure`),
Halmos's monotone class theorem in arbitrary Boolean algebras without assuming ambient
$\sigma$-completeness (`BooleanAlgebra.monotoneClosureSubalgebra`,
`BooleanAlgebra.isSigmaCompleteSubalgebra_monotoneClosureSubalgebra`,
`BooleanAlgebra.isLeast_monotoneClosureSubalgebra`), its specialization to $\sigma$-complete
Boolean algebras (`BooleanAlgebra.sigmaClosure`,
`BooleanAlgebra.coe_sigmaClosure_eq_monotoneClosure`), and concrete positive and sharpness
witnesses separating intrinsic from ambient $\sigma$-completeness via free ultrafilters on
`Set (Option ℕ)` and non-$\sigma$-complete ambient algebras via `BooleanAlgebra.FiniteCofiniteNat`.

## Main declarations

- `BooleanAlgebra.IsSigmaCompleteSubalgebra`, `BooleanAlgebra.isSigmaCompleteSubalgebra_iff`,
  `BooleanAlgebra.isSigmaCompleteSubalgebra_iff_forall_seq`,
  `BooleanAlgebra.isSigmaCompleteSubalgebra_iff_forall_isGLB`,
  `BooleanAlgebra.isSigmaCompleteSubalgebra_iff_forall_seq_isGLB`: ambient $\sigma$-completeness
  for a `BooleanSubalgebra B`, with sequential and De Morgan dual characterizations.
- `BooleanAlgebra.IsSigmaCompleteSubalgebra.isSigmaComplete`,
  `BooleanAlgebra.IsSigmaCompleteSubalgebra.isLUB_coe_cSup`,
  `BooleanAlgebra.IsSigmaCompleteSubalgebra.coe_cSup_eq_coe_cSup`,
  `BooleanAlgebra.isSigmaCompleteSubalgebra_of_finite`,
  `BooleanAlgebra.isSigmaCompleteSubalgebra_bot`,
  `BooleanAlgebra.isSigmaCompleteSubalgebra_top_iff`: intrinsic $\sigma$-completeness inheritance,
  unambiguous countable suprema across subalgebras, and finite / extremal criteria.
- `BooleanAlgebra.IsMonotoneClass`, `BooleanAlgebra.isMonotoneClass_iff`,
  `BooleanAlgebra.isMonotoneClass_sInter`, `BooleanAlgebra.isMonotoneClass_iInter`,
  `BooleanAlgebra.isMonotoneClass_compl_image_iff`, `BooleanAlgebra.isMonotoneClass_univ_iff`:
  ambient monotone classes, intersection and complement closure, and `Set.univ` criterion.
- `BooleanAlgebra.IsMonotoneClass.of_isSigmaCompleteSubalgebra`,
  `BooleanAlgebra.isSigmaCompleteSubalgebra_of_isMonotoneClass`,
  `BooleanAlgebra.isSigmaCompleteSubalgebra_iff_isMonotoneClass`,
  `BooleanAlgebra.isSigmaCompleteSubalgebra_iff_lub_of_monotone`: equivalence between ambient
  monotone classes and ambient $\sigma$-complete subalgebras for Boolean subalgebras.
- `BooleanAlgebra.monotoneClosure`, `BooleanAlgebra.isMonotoneClass_monotoneClosure`,
  `BooleanAlgebra.sdiff_mem_monotoneClosure`, `BooleanAlgebra.sup_mem_monotoneClosure`,
  `BooleanAlgebra.compl_mem_monotoneClosure`, `BooleanAlgebra.inf_mem_monotoneClosure`,
  `BooleanAlgebra.monotoneClosureSubalgebra`,
  `BooleanAlgebra.isSigmaCompleteSubalgebra_monotoneClosureSubalgebra`,
  `BooleanAlgebra.monotoneClosureSubalgebra_le_of_isSigmaCompleteSubalgebra`,
  `BooleanAlgebra.isLeast_monotoneClosureSubalgebra`: ambient monotone closure and Halmos's theorem
  in general Boolean algebras.
- `BooleanAlgebra.sigmaClosure`, `BooleanAlgebra.coe_sigmaClosure_eq_monotoneClosure`,
  `BooleanAlgebra.sigmaClosure_subset_of_isMonotoneClass`: generated $\sigma$-subalgebra and
  monotone closure equality in $\sigma$-complete Boolean algebras.
- `BooleanAlgebra.finiteCofiniteSubalgebra`, `BooleanAlgebra.ultrafilterOptionSubalgebra`,
  `BooleanAlgebra.monotoneClosure_finiteCofiniteSubalgebra_eq_univ`,
  `BooleanAlgebra.ultrafilterOptionSubalgebraOrderIso`,
  `BooleanAlgebra.hyperfilterOptionSubalgebra`,
  `BooleanAlgebra.not_isSigmaCompleteSubalgebra_hyperfilterOptionSubalgebra`,
  `BooleanAlgebra.coe_cSup_hyperfilterOptionSubalgebra_ne_cSup`,
  `BooleanAlgebra.not_isMonotoneClass_univ_finiteCofiniteNat`,
  `BooleanAlgebra.exists_nontrivial_monotoneClass_finiteCofiniteNat`: domain & sharpness witnesses.

## References

* Jonathan M. Keith, Greg Markowsky, *Binary sequences with a Ces\`aro limit*, arXiv:2107.01020
  (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace BooleanAlgebra

/-! ### Ambient $\sigma$-complete Boolean subalgebras -/

/-- A Boolean subalgebra `S` of a Boolean algebra `B` is an **ambient $\sigma$-complete
subalgebra** (`BooleanAlgebra.IsSigmaCompleteSubalgebra S`) if every countable subset `C ⊆ S`
admits an element `a ∈ S` that is the least upper bound of `C` in the ambient Boolean algebra
`B`. -/
structure IsSigmaCompleteSubalgebra {B : Type*} [BooleanAlgebra B]
    (S : BooleanSubalgebra B) : Prop where
  /-- Every countable subset contained in `S` admits an ambient least upper bound in `B` belonging
  to `S`. -/
  exists_isLUB_of_countable : ∀ C : Set B, C ⊆ S → C.Countable → ∃ a ∈ S, IsLUB C a

section AmbientSigmaCompleteSubalgebra
variable {B : Type*} [BooleanAlgebra B]

/-- Definitional characterization of `BooleanAlgebra.IsSigmaCompleteSubalgebra`. -/
@[simp, grind =] theorem isSigmaCompleteSubalgebra_iff {S : BooleanSubalgebra B} :
    IsSigmaCompleteSubalgebra S ↔ ∀ C : Set B, C ⊆ S → C.Countable → ∃ a ∈ S, IsLUB C a :=
  ⟨fun h ↦ h.exists_isLUB_of_countable, fun h ↦ ⟨h⟩⟩

/-- Sequential characterization of `BooleanAlgebra.IsSigmaCompleteSubalgebra`: `S` is an ambient
$\sigma$-complete subalgebra of `B` if and only if every sequence in `S` has a least upper bound in
`B` belonging to `S`. -/
theorem isSigmaCompleteSubalgebra_iff_forall_seq {S : BooleanSubalgebra B} :
    IsSigmaCompleteSubalgebra S ↔
      ∀ f : ℕ → B, (∀ n, f n ∈ S) → ∃ a ∈ S, IsLUB (Set.range f) a := by
  rw [isSigmaCompleteSubalgebra_iff]
  refine ⟨fun h f hf ↦ h (Set.range f) (Set.range_subset_iff.mpr hf) (Set.countable_range f),
    fun h C hCS hC ↦ ?_⟩
  rcases C.eq_empty_or_nonempty with rfl | hne
  · exact ⟨⊥, S.bot_mem, isLUB_empty_iff.mpr isBot_bot⟩
  · obtain ⟨f, rfl⟩ := hC.exists_eq_range hne; exact h f fun n ↦ hCS (Set.mem_range_self n)

/-- De Morgan dual countable infimum property: in an ambient $\sigma$-complete subalgebra `S` of
`B`, every countable subset `C ⊆ S` admits a greatest lower bound in `B` belonging to `S`. -/
theorem IsSigmaCompleteSubalgebra.exists_isGLB_of_countable {S : BooleanSubalgebra B}
    (hS : IsSigmaCompleteSubalgebra S) {C : Set B} (hCS : C ⊆ S) (hC : C.Countable) :
    ∃ a ∈ S, IsGLB C a := by
  have hcompl : Compl.compl '' C ⊆ S := by rintro _ ⟨x, hx, rfl⟩; exact S.compl_mem (hCS hx)
  obtain ⟨b, hbS, hb⟩ := hS.exists_isLUB_of_countable (Compl.compl '' C) hcompl (hC.image _)
  exact ⟨bᶜ, S.compl_mem hbS, isLUB_compl_image_iff.mp hb⟩

/-- De Morgan dual characterization of `BooleanAlgebra.IsSigmaCompleteSubalgebra` via countable
greatest lower bounds in `B`. -/
theorem isSigmaCompleteSubalgebra_iff_forall_isGLB {S : BooleanSubalgebra B} :
    IsSigmaCompleteSubalgebra S ↔ ∀ C : Set B, C ⊆ S → C.Countable → ∃ a ∈ S, IsGLB C a := by
  refine ⟨fun hS _ hCS hC ↦ hS.exists_isGLB_of_countable hCS hC, fun h ↦ ⟨fun C hCS hC ↦ ?_⟩⟩
  have hcompl : Compl.compl '' C ⊆ S := by rintro _ ⟨x, hx, rfl⟩; exact S.compl_mem (hCS hx)
  obtain ⟨b, hbS, hb⟩ := h (Compl.compl '' C) hcompl (hC.image _)
  exact ⟨bᶜ, S.compl_mem hbS, isGLB_compl_image_iff.mp hb⟩

/-- Dual sequential characterization of `BooleanAlgebra.IsSigmaCompleteSubalgebra` via sequence
greatest lower bounds in `B`. -/
theorem isSigmaCompleteSubalgebra_iff_forall_seq_isGLB {S : BooleanSubalgebra B} :
    IsSigmaCompleteSubalgebra S ↔
      ∀ f : ℕ → B, (∀ n, f n ∈ S) → ∃ a ∈ S, IsGLB (Set.range f) a := by
  rw [isSigmaCompleteSubalgebra_iff_forall_isGLB]
  refine ⟨fun h f hf ↦ h (Set.range f) (Set.range_subset_iff.mpr hf) (Set.countable_range f),
    fun h C hCS hC ↦ ?_⟩
  rcases C.eq_empty_or_nonempty with rfl | hne
  · exact ⟨⊤, S.top_mem, isGLB_empty_iff.mpr isTop_top⟩
  · obtain ⟨f, rfl⟩ := hC.exists_eq_range hne; exact h f fun n ↦ hCS (Set.mem_range_self n)

/-- Every ambient $\sigma$-complete subalgebra `S` of `B` is intrinsically $\sigma$-complete in its
induced Boolean algebra structure, without assuming `IsSigmaComplete B`. -/
theorem IsSigmaCompleteSubalgebra.isSigmaComplete {S : BooleanSubalgebra B}
    (hS : IsSigmaCompleteSubalgebra S) : IsSigmaComplete S where
  exists_isLUB_of_countable C hC := by
    have hsub : Subtype.val '' C ⊆ (S : Set B) := by rintro _ ⟨u, _, rfl⟩; exact u.property
    obtain ⟨a, haS, ha⟩ := hS.exists_isLUB_of_countable (Subtype.val '' C) hsub (hC.image _)
    exact ⟨⟨a, haS⟩, IsLUB.of_image Subtype.coe_le_coe ha⟩

/-- In an ambient $\sigma$-complete subalgebra `S`, the coercion of the intrinsic countable
supremum `cSup f` is the least upper bound of `Set.range (fun i ↦ (f i : B))` in `B`. -/
theorem IsSigmaCompleteSubalgebra.isLUB_coe_cSup {S : BooleanSubalgebra B} [IsSigmaComplete S]
    (hS : IsSigmaCompleteSubalgebra S) {ι : Type*} [Countable ι] (f : ι → S) :
    IsLUB (Set.range (fun i ↦ (f i : B))) ((cSup f : S) : B) := by
  have hsub : Set.range (fun i ↦ (f i : B)) ⊆ (S : Set B) :=
    Set.range_subset_iff.mpr fun i ↦ (f i).property
  obtain ⟨a, haS, ha⟩ :=
    hS.exists_isLUB_of_countable _ hsub (Set.countable_range (fun i ↦ (f i : B)))
  have himg : Subtype.val '' Set.range f = Set.range (fun i ↦ (f i : B)) :=
    (Set.range_comp Subtype.val f).symm
  have heq : cSup f = (⟨a, haS⟩ : S) :=
    IsLUB.cSup_eq (IsLUB.of_image Subtype.coe_le_coe (himg ▸ ha))
  simpa only [heq] using ha

/-- Unambiguity of countable suprema across distinct ambient $\sigma$-complete subalgebras: for any
two ambient $\sigma$-complete subalgebras `S₁, S₂` of `B` and any countably indexed family in
`S₁ ∩ S₂`, the intrinsic countable suprema computed in `S₁` and in `S₂` agree in `B`. -/
theorem IsSigmaCompleteSubalgebra.coe_cSup_eq_coe_cSup {S₁ S₂ : BooleanSubalgebra B}
    [IsSigmaComplete S₁] [IsSigmaComplete S₂] (h₁ : IsSigmaCompleteSubalgebra S₁)
    (h₂ : IsSigmaCompleteSubalgebra S₂) {ι : Type*} [Countable ι] (f : ι → B)
    (hf₁ : ∀ i, f i ∈ S₁) (hf₂ : ∀ i, f i ∈ S₂) :
    ((cSup (fun i ↦ (⟨f i, hf₁ i⟩ : S₁)) : S₁) : B) =
      ((cSup (fun i ↦ (⟨f i, hf₂ i⟩ : S₂)) : S₂) : B) :=
  (h₁.isLUB_coe_cSup (fun i ↦ ⟨f i, hf₁ i⟩)).unique
    (h₂.isLUB_coe_cSup (fun i ↦ ⟨f i, hf₂ i⟩))

/-- Every finite Boolean subalgebra of an arbitrary Boolean algebra `B` is an ambient
$\sigma$-complete subalgebra of `B`. -/
theorem isSigmaCompleteSubalgebra_of_finite (S : BooleanSubalgebra B) [Finite S] :
    IsSigmaCompleteSubalgebra S where
  exists_isLUB_of_countable C hCS _ := by
    have hCfin : C.Finite := (Set.toFinite (S : Set B)).subset hCS
    let F : Finset B := hCfin.toFinset
    have hFmem : ∀ s : Finset B, (↑s : Set B) ⊆ S → s.sup id ∈ S := fun s ↦ by
      classical
      induction s using Finset.induction with
      | empty => intro _; simpa only [Finset.sup_empty] using S.bot_mem
      | insert x s _ ih =>
        intro hs; rw [Finset.sup_insert]
        exact S.sup_mem (hs (Finset.mem_coe.mpr (Finset.mem_insert_self x s)))
          (ih (Set.Subset.trans (Finset.coe_subset.mpr (Finset.subset_insert x s)) hs))
    refine ⟨F.sup id, hFmem F (by simpa only [Set.Finite.coe_toFinset, F] using hCS),
      ⟨fun x hx ↦ Finset.le_sup (f := id) (hCfin.mem_toFinset.mpr hx),
        fun u hu ↦ Finset.sup_le fun x hx ↦ hu (hCfin.mem_toFinset.mp hx)⟩⟩

/-- The bottom Boolean subalgebra `{⊥, ⊤}` is an ambient $\sigma$-complete subalgebra in every
Boolean algebra `B`. -/
theorem isSigmaCompleteSubalgebra_bot : IsSigmaCompleteSubalgebra (⊥ : BooleanSubalgebra B) where
  exists_isLUB_of_countable C hCS _ := by
    by_cases htop : (⊤ : B) ∈ C
    · exact ⟨⊤, BooleanSubalgebra.top_mem, ⟨fun x _ ↦ OrderTop.le_top x, fun _ hu ↦ hu htop⟩⟩
    · refine ⟨⊥, BooleanSubalgebra.bot_mem, ⟨fun x hx ↦ ?_, fun _ _ ↦ _root_.bot_le⟩⟩
      rcases hCS hx with rfl | rfl
      · exact le_rfl
      · exact (htop hx).elim

/-- The top Boolean subalgebra `⊤` of `B` is an ambient $\sigma$-complete subalgebra if and only if
`B` is $\sigma$-complete. -/
theorem isSigmaCompleteSubalgebra_top_iff :
    IsSigmaCompleteSubalgebra (⊤ : BooleanSubalgebra B) ↔ IsSigmaComplete B := by
  rw [isSigmaCompleteSubalgebra_iff, isSigmaComplete_iff]
  exact ⟨fun h C hC ↦ let ⟨a, _, ha⟩ := h C (Set.subset_univ C) hC; ⟨a, ha⟩,
    fun h C _ hC ↦ let ⟨a, ha⟩ := h C hC; ⟨a, BooleanSubalgebra.mem_top, ha⟩⟩

/-- Binary intersection of two ambient $\sigma$-complete subalgebras is an ambient
$\sigma$-complete subalgebra. -/
theorem IsSigmaCompleteSubalgebra.inf {S T : BooleanSubalgebra B}
    (hS : IsSigmaCompleteSubalgebra S) (hT : IsSigmaCompleteSubalgebra T) :
    IsSigmaCompleteSubalgebra (S ⊓ T) where
  exists_isLUB_of_countable C hC hcnt := by
    obtain ⟨a, haS, ha⟩ := hS.exists_isLUB_of_countable C (hC.trans Set.inter_subset_left) hcnt
    obtain ⟨b, hbT, hb⟩ := hT.exists_isLUB_of_countable C (hC.trans Set.inter_subset_right) hcnt
    exact ⟨a, ⟨haS, ha.unique hb ▸ hbT⟩, ha⟩

/-- Any nonempty intersection `sInf F` of ambient $\sigma$-complete subalgebras of `B` is an
ambient $\sigma$-complete subalgebra of `B`. -/
theorem isSigmaCompleteSubalgebra_sInf {F : Set (BooleanSubalgebra B)} (hF : F.Nonempty)
    (h : ∀ S ∈ F, IsSigmaCompleteSubalgebra S) : IsSigmaCompleteSubalgebra (sInf F) where
  exists_isLUB_of_countable C hC hcnt := by
    obtain ⟨S₀, hS₀⟩ := hF
    have hsub : ∀ S ∈ F, C ⊆ (S : Set B) := fun S hSF x hx ↦
      BooleanSubalgebra.mem_sInf.mp (hC hx) S hSF
    obtain ⟨a, _, ha⟩ := (h S₀ hS₀).exists_isLUB_of_countable C (hsub S₀ hS₀) hcnt
    refine ⟨a, BooleanSubalgebra.mem_sInf.mpr fun S hSF ↦ ?_, ha⟩
    obtain ⟨b, hbS, hb⟩ := (h S hSF).exists_isLUB_of_countable C (hsub S hSF) hcnt
    exact ha.unique hb ▸ hbS
end AmbientSigmaCompleteSubalgebra

/-! ### Ambient monotone classes and equivalence on subalgebras -/

/-- A subset `M` of a Boolean algebra `B` is an **ambient monotone class**
(`BooleanAlgebra.IsMonotoneClass M`) if every monotone sequence in `M` admits a least upper bound
in `B` belonging to `M`, and every antitone sequence in `M` admits a greatest lower bound in `B`
belonging to `M`. -/
structure IsMonotoneClass {B : Type*} [BooleanAlgebra B] (M : Set B) : Prop where
  /-- Every monotone sequence in `M` admits an ambient least upper bound in `B` belonging to `M`. -/
  lub_of_monotone : ∀ f : ℕ → B, (∀ n, f n ∈ M) → Monotone f → ∃ s ∈ M, IsLUB (Set.range f) s
  /-- Every antitone sequence in `M` admits an ambient greatest lower bound in `B` belonging to
  `M`. -/
  glb_of_antitone : ∀ f : ℕ → B, (∀ n, f n ∈ M) → Antitone f → ∃ s ∈ M, IsGLB (Set.range f) s

section AmbientMonotoneClass
variable {B : Type*} [BooleanAlgebra B]

/-- Definitional characterization of `BooleanAlgebra.IsMonotoneClass`. -/
@[simp, grind =] theorem isMonotoneClass_iff {M : Set B} :
    IsMonotoneClass M ↔
      (∀ f : ℕ → B, (∀ n, f n ∈ M) → Monotone f → ∃ s ∈ M, IsLUB (Set.range f) s) ∧
      (∀ f : ℕ → B, (∀ n, f n ∈ M) → Antitone f → ∃ s ∈ M, IsGLB (Set.range f) s) :=
  ⟨fun h ↦ ⟨h.lub_of_monotone, h.glb_of_antitone⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- The empty subset of `B` is vacuously an ambient monotone class. -/
theorem isMonotoneClass_empty : IsMonotoneClass (∅ : Set B) where
  lub_of_monotone _ hf _ := (hf 0).elim
  glb_of_antitone _ hf _ := (hf 0).elim

/-- Every singleton `{a}` in `B` is an ambient monotone class. -/
theorem isMonotoneClass_singleton (a : B) : IsMonotoneClass ({a} : Set B) where
  lub_of_monotone f hf _ := ⟨a, Set.mem_singleton a,
    ⟨by rintro _ ⟨n, rfl⟩; exact (Set.mem_singleton_iff.mp (hf n)).le,
      fun _ hu ↦ Set.mem_singleton_iff.mp (hf 0) ▸ hu (Set.mem_range_self 0)⟩⟩
  glb_of_antitone f hf _ := ⟨a, Set.mem_singleton a,
    ⟨by rintro _ ⟨n, rfl⟩; exact (Set.mem_singleton_iff.mp (hf n)).ge,
      fun _ hl ↦ Set.mem_singleton_iff.mp (hf 0) ▸ hl (Set.mem_range_self 0)⟩⟩

/-- Binary intersection of two ambient monotone classes in `B` is an ambient monotone class. -/
theorem IsMonotoneClass.inter {M₁ M₂ : Set B} (h₁ : IsMonotoneClass M₁)
    (h₂ : IsMonotoneClass M₂) : IsMonotoneClass (M₁ ∩ M₂) where
  lub_of_monotone f hf hmono := by
    obtain ⟨s₁, hs₁, hl₁⟩ := h₁.lub_of_monotone f (fun n ↦ (hf n).1) hmono
    obtain ⟨s₂, hs₂, hl₂⟩ := h₂.lub_of_monotone f (fun n ↦ (hf n).2) hmono
    exact ⟨s₁, ⟨hs₁, hl₁.unique hl₂ ▸ hs₂⟩, hl₁⟩
  glb_of_antitone f hf hanti := by
    obtain ⟨s₁, hs₁, hl₁⟩ := h₁.glb_of_antitone f (fun n ↦ (hf n).1) hanti
    obtain ⟨s₂, hs₂, hl₂⟩ := h₂.glb_of_antitone f (fun n ↦ (hf n).2) hanti
    exact ⟨s₁, ⟨hs₁, hl₁.unique hl₂ ▸ hs₂⟩, hl₁⟩

/-- Arbitrary intersection `⋂₀ F` of a nonempty family `F` of ambient monotone classes in `B` is
an ambient monotone class in `B`. -/
theorem isMonotoneClass_sInter {F : Set (Set B)} (hF : F.Nonempty)
    (h : ∀ K ∈ F, IsMonotoneClass K) : IsMonotoneClass (⋂₀ F) where
  lub_of_monotone f hf hmono := by
    obtain ⟨K₀, hK₀⟩ := hF
    obtain ⟨s, _, hs⟩ := (h K₀ hK₀).lub_of_monotone f (fun n ↦ hf n K₀ hK₀) hmono
    refine ⟨s, fun K hK ↦ ?_, hs⟩
    obtain ⟨s', hs', hs'lub⟩ := (h K hK).lub_of_monotone f (fun n ↦ hf n K hK) hmono
    exact hs.unique hs'lub ▸ hs'
  glb_of_antitone f hf hanti := by
    obtain ⟨K₀, hK₀⟩ := hF
    obtain ⟨s, _, hs⟩ := (h K₀ hK₀).glb_of_antitone f (fun n ↦ hf n K₀ hK₀) hanti
    refine ⟨s, fun K hK ↦ ?_, hs⟩
    obtain ⟨s', hs', hs'glb⟩ := (h K hK).glb_of_antitone f (fun n ↦ hf n K hK) hanti
    exact hs.unique hs'glb ▸ hs'

/-- Indexed intersection `⋂ i, F i` over a nonempty index type of ambient monotone classes in `B`
is an ambient monotone class in `B`. -/
theorem isMonotoneClass_iInter {ι : Sort*} [Nonempty ι] {F : ι → Set B}
    (h : ∀ i, IsMonotoneClass (F i)) : IsMonotoneClass (⋂ i, F i) := by
  rw [← Set.sInter_range]
  exact isMonotoneClass_sInter (Set.range_nonempty F) (by rintro _ ⟨i, rfl⟩; exact h i)

/-- Complementation preserves ambient monotone classes. -/
theorem IsMonotoneClass.compl_image {M : Set B} (hM : IsMonotoneClass M) :
    IsMonotoneClass (Compl.compl '' M) where
  lub_of_monotone f hf hmono := by
    have hmem : ∀ n, (f n)ᶜ ∈ M := fun n ↦ by
      obtain ⟨y, hy, hyf⟩ := hf n; simpa only [← hyf, compl_compl] using hy
    obtain ⟨t, htM, ht⟩ :=
      hM.glb_of_antitone (fun n ↦ (f n)ᶜ) hmem fun _ _ hmn ↦ compl_le_compl (hmono hmn)
    have hrng : Set.range (fun n ↦ (f n)ᶜ) = Compl.compl '' Set.range f :=
      Set.range_comp Compl.compl f
    exact ⟨tᶜ, Set.mem_image_of_mem Compl.compl htM, isGLB_compl_image_iff.mp (hrng ▸ ht)⟩
  glb_of_antitone f hf hanti := by
    have hmem : ∀ n, (f n)ᶜ ∈ M := fun n ↦ by
      obtain ⟨y, hy, hyf⟩ := hf n; simpa only [← hyf, compl_compl] using hy
    obtain ⟨t, htM, ht⟩ :=
      hM.lub_of_monotone (fun n ↦ (f n)ᶜ) hmem fun _ _ hmn ↦ compl_le_compl (hanti hmn)
    have hrng : Set.range (fun n ↦ (f n)ᶜ) = Compl.compl '' Set.range f :=
      Set.range_comp Compl.compl f
    exact ⟨tᶜ, Set.mem_image_of_mem Compl.compl htM, isLUB_compl_image_iff.mp (hrng ▸ ht)⟩

/-- Complementation reflects and preserves ambient monotone classes. -/
@[grind =] theorem isMonotoneClass_compl_image_iff {M : Set B} :
    IsMonotoneClass (Compl.compl '' M) ↔ IsMonotoneClass M := by
  refine ⟨fun h ↦ ?_, IsMonotoneClass.compl_image⟩
  have hc := h.compl_image; rw [Set.image_image] at hc
  simpa only [compl_compl, Set.image_id'] using hc

/-- A complement-closed subset `M ⊆ B` is an ambient monotone class as soon as every monotone
sequence in `M` admits an ambient least upper bound in `B` belonging to `M`. -/
theorem isMonotoneClass_of_compl_closed_of_lub {M : Set B} (hc : ∀ x ∈ M, xᶜ ∈ M)
    (hlub : ∀ f : ℕ → B, (∀ n, f n ∈ M) → Monotone f → ∃ s ∈ M, IsLUB (Set.range f) s) :
    IsMonotoneClass M where
  lub_of_monotone := hlub
  glb_of_antitone f hf hanti := by
    obtain ⟨s, hsM, hs⟩ :=
      hlub (fun n ↦ (f n)ᶜ) (fun n ↦ hc (f n) (hf n)) (fun _ _ hmn ↦ compl_le_compl (hanti hmn))
    have hrng : Set.range (fun n ↦ (f n)ᶜ) = Compl.compl '' Set.range f :=
      Set.range_comp Compl.compl f
    exact ⟨sᶜ, hc s hsM, isLUB_compl_image_iff.mp (hrng ▸ hs)⟩

private lemma isLUB_orderIso_image' {A C : Type*} [BooleanAlgebra A] [BooleanAlgebra C]
    (e : A ≃o C) {S : Set A} {a : A} (h : IsLUB S a) : IsLUB (e '' S) (e a) :=
  ⟨fun _ ⟨_, hx, hx_eq⟩ ↦ hx_eq ▸ e.monotone (h.1 hx), fun _ hb ↦ e.le_symm_apply.mp
    (h.2 fun _ hx ↦ e.le_symm_apply.mpr (hb (Set.mem_image_of_mem e hx)))⟩

private lemma isMonotoneClass_orderIso_image {A C : Type*} [BooleanAlgebra A] [BooleanAlgebra C]
    (e : A ≃o C) {N : Set A} (hN : IsMonotoneClass N) : IsMonotoneClass (e '' N) where
  lub_of_monotone f hf hmono := by
    have hmem : ∀ n, e.symm (f n) ∈ N := fun n ↦ by
      obtain ⟨x, hx, hxe⟩ := hf n; simpa only [← hxe, OrderIso.symm_apply_apply] using hx
    obtain ⟨s, hsN, hs⟩ := hN.lub_of_monotone _ hmem fun _ _ h ↦ e.symm.monotone (hmono h)
    have hrng : e '' Set.range (fun n ↦ e.symm (f n)) = Set.range f := by
      rw [← Set.range_comp]; exact congrArg Set.range (funext fun n ↦ e.apply_symm_apply (f n))
    exact ⟨e s, Set.mem_image_of_mem e hsN, hrng ▸ isLUB_orderIso_image' e hs⟩
  glb_of_antitone f hf hanti := by
    have hmem : ∀ n, e.symm (f n) ∈ N := fun n ↦ by
      obtain ⟨x, hx, hxe⟩ := hf n; simpa only [← hxe, OrderIso.symm_apply_apply] using hx
    obtain ⟨s, hsN, hs⟩ := hN.glb_of_antitone _ hmem fun _ _ h ↦ e.symm.monotone (hanti h)
    have hrng : e '' Set.range (fun n ↦ e.symm (f n)) = Set.range f := by
      rw [← Set.range_comp]; exact congrArg Set.range (funext fun n ↦ e.apply_symm_apply (f n))
    exact ⟨e s, Set.mem_image_of_mem e hsN, hrng ▸
      ⟨fun _ ⟨_, hx, hx_eq⟩ ↦ hx_eq ▸ e.monotone (hs.1 hx), fun _ hb ↦ e.symm_apply_le.mp
        (hs.2 fun _ hx ↦ e.symm_apply_le.mpr (hb (Set.mem_image_of_mem e hx)))⟩⟩

/-- Order isomorphisms preserve and reflect ambient monotone classes. -/
theorem isMonotoneClass_orderIso_image_iff {A : Type*} [BooleanAlgebra A] (e : A ≃o B)
    {M : Set A} : IsMonotoneClass (e '' M) ↔ IsMonotoneClass M := by
  refine ⟨fun h ↦ ?_, isMonotoneClass_orderIso_image e⟩
  have hsymm := isMonotoneClass_orderIso_image e.symm h
  rwa [← Set.image_comp, show ⇑e.symm ∘ ⇑e = id from funext e.symm_apply_apply,
    Set.image_id] at hsymm

/-- Every ambient $\sigma$-complete subalgebra `S` of `B` has carrier `(S : Set B)` forming an
ambient monotone class in `B`. -/
theorem IsMonotoneClass.of_isSigmaCompleteSubalgebra {S : BooleanSubalgebra B}
    (hS : IsSigmaCompleteSubalgebra S) : IsMonotoneClass (S : Set B) where
  lub_of_monotone f hf _ := isSigmaCompleteSubalgebra_iff_forall_seq.mp hS f hf
  glb_of_antitone f hf _ := isSigmaCompleteSubalgebra_iff_forall_seq_isGLB.mp hS f hf

/-- **Halmos's subalgebra lemma**: a Boolean subalgebra `S` of `B` whose carrier is an ambient
monotone class in `B` is an ambient $\sigma$-complete subalgebra of `B`. -/
theorem isSigmaCompleteSubalgebra_of_isMonotoneClass {S : BooleanSubalgebra B}
    (hM : IsMonotoneClass (S : Set B)) : IsSigmaCompleteSubalgebra S := by
  rw [isSigmaCompleteSubalgebra_iff_forall_seq]
  intro f hf
  let g : ℕ → B := fun n ↦ (Finset.range (n + 1)).sup f
  have hg_mem : ∀ n, g n ∈ S := fun n ↦ by
    induction n with
    | zero => simpa only [g, Nat.zero_add, Finset.range_one, Finset.sup_singleton] using hf 0
    | succ k ih =>
      change (Finset.range (k + 1 + 1)).sup f ∈ S
      rw [Finset.range_add_one, Finset.sup_insert]; exact S.sup_mem (hf (k + 1)) ih
  have hg_mono : Monotone g := fun _ _ hmn ↦
    Finset.sup_mono (Finset.range_mono (Nat.add_le_add_right hmn 1))
  obtain ⟨s, hsS, hs⟩ := hM.lub_of_monotone g hg_mem hg_mono
  refine ⟨s, hsS, ⟨?_, fun u hu ↦ hs.2 ?_⟩⟩
  · rintro _ ⟨n, rfl⟩
    exact (Finset.le_sup (f := f) (Finset.mem_range.mpr (Nat.lt_succ_self n))).trans
      (hs.1 (Set.mem_range_self n))
  · rintro _ ⟨n, rfl⟩; exact Finset.sup_le fun k _ ↦ hu (Set.mem_range_self k)

/-- A Boolean subalgebra `S` of `B` is an ambient $\sigma$-complete subalgebra if and only if its
carrier `(S : Set B)` is an ambient monotone class in `B`. -/
theorem isSigmaCompleteSubalgebra_iff_isMonotoneClass {S : BooleanSubalgebra B} :
    IsSigmaCompleteSubalgebra S ↔ IsMonotoneClass (S : Set B) :=
  ⟨IsMonotoneClass.of_isSigmaCompleteSubalgebra, isSigmaCompleteSubalgebra_of_isMonotoneClass⟩

/-- Because a Boolean subalgebra `S` is closed under complements, `S` is an ambient
$\sigma$-complete subalgebra if and only if every monotone sequence in `S` admits an ambient least
upper bound in `B` belonging to `S`. -/
theorem isSigmaCompleteSubalgebra_iff_lub_of_monotone {S : BooleanSubalgebra B} :
    IsSigmaCompleteSubalgebra S ↔
      ∀ f : ℕ → B, (∀ n, f n ∈ S) → Monotone f → ∃ s ∈ S, IsLUB (Set.range f) s := by
  rw [isSigmaCompleteSubalgebra_iff_isMonotoneClass]
  exact ⟨fun h ↦ h.lub_of_monotone,
    isMonotoneClass_of_compl_closed_of_lub fun _ hx ↦ S.compl_mem hx⟩

/-- Order isomorphisms preserve and reflect ambient $\sigma$-complete subalgebras. -/
theorem isSigmaCompleteSubalgebra_map_orderIso_iff {A : Type*} [BooleanAlgebra A] (e : A ≃o B)
    {S : BooleanSubalgebra A} :
    IsSigmaCompleteSubalgebra (S.map e.toBoundedLatticeHom) ↔
      IsSigmaCompleteSubalgebra S := by
  rw [isSigmaCompleteSubalgebra_iff_isMonotoneClass,
    isSigmaCompleteSubalgebra_iff_isMonotoneClass, BooleanSubalgebra.coe_map]
  exact isMonotoneClass_orderIso_image_iff e

/-- The full carrier `Set.univ : Set B` is an ambient monotone class in `B` if and only if `B` is
$\sigma$-complete. -/
theorem isMonotoneClass_univ_iff : IsMonotoneClass (Set.univ : Set B) ↔ IsSigmaComplete B := by
  rw [← BooleanSubalgebra.coe_top, ← isSigmaCompleteSubalgebra_iff_isMonotoneClass,
    isSigmaCompleteSubalgebra_top_iff]
end AmbientMonotoneClass

/-! ### Bridges in $\sigma$-complete ambient Boolean algebras -/

section SigmaCompleteAmbient
variable {B : Type*} [BooleanAlgebra B] [IsSigmaComplete B]

/-- In a $\sigma$-complete Boolean algebra `B`, `Set.univ` is an ambient monotone class. -/
theorem isMonotoneClass_univ_of_isSigmaComplete : IsMonotoneClass (Set.univ : Set B) :=
  isMonotoneClass_univ_iff.mpr inferInstance

/-- In a $\sigma$-complete Boolean algebra `B`, every intersection `⋂₀ F` of ambient monotone
classes (including `F = ∅`) is an ambient monotone class. -/
theorem isMonotoneClass_sInter_of_isSigmaComplete {F : Set (Set B)}
    (h : ∀ K ∈ F, IsMonotoneClass K) : IsMonotoneClass (⋂₀ F) := by
  rcases F.eq_empty_or_nonempty with rfl | hne
  · simpa only [Set.sInter_empty] using isMonotoneClass_univ_of_isSigmaComplete
  · exact isMonotoneClass_sInter hne h

/-- In a $\sigma$-complete Boolean algebra `B`, every indexed intersection `⋂ i, F i` of ambient
monotone classes is an ambient monotone class. -/
theorem isMonotoneClass_iInter_of_isSigmaComplete {ι : Sort*} {F : ι → Set B}
    (h : ∀ i, IsMonotoneClass (F i)) : IsMonotoneClass (⋂ i, F i) := by
  rw [← Set.sInter_range]
  exact isMonotoneClass_sInter_of_isSigmaComplete (by rintro _ ⟨i, rfl⟩; exact h i)

/-- In a $\sigma$-complete Boolean algebra `B`, every intersection `sInf F` of ambient
$\sigma$-complete subalgebras (including `F = ∅`) is an ambient $\sigma$-complete subalgebra. -/
theorem isSigmaCompleteSubalgebra_sInf_of_isSigmaComplete {F : Set (BooleanSubalgebra B)}
    (h : ∀ S ∈ F, IsSigmaCompleteSubalgebra S) : IsSigmaCompleteSubalgebra (sInf F) := by
  rcases F.eq_empty_or_nonempty with rfl | hne
  · simpa only [sInf_empty] using isSigmaCompleteSubalgebra_top_iff.mpr inferInstance
  · exact isSigmaCompleteSubalgebra_sInf hne h

/-- An ambient $\sigma$-complete subalgebra `S` in a $\sigma$-complete Boolean algebra `B` is
closed under `cSup`. -/
theorem IsSigmaCompleteSubalgebra.cSup_mem {S : BooleanSubalgebra B}
    (hS : IsSigmaCompleteSubalgebra S) {ι : Type*} [Countable ι] {f : ι → B}
    (hf : ∀ i, f i ∈ S) : cSup f ∈ S := by
  obtain ⟨a, haS, ha⟩ := hS.exists_isLUB_of_countable (Set.range f)
    (Set.range_subset_iff.mpr hf) (Set.countable_range f)
  exact IsLUB.cSup_eq ha ▸ haS

/-- An ambient $\sigma$-complete subalgebra `S` in a $\sigma$-complete Boolean algebra `B` is
closed under `cInf`. -/
theorem IsSigmaCompleteSubalgebra.cInf_mem {S : BooleanSubalgebra B}
    (hS : IsSigmaCompleteSubalgebra S) {ι : Type*} [Countable ι] {f : ι → B}
    (hf : ∀ i, f i ∈ S) : cInf f ∈ S := by
  rw [cInf_def]; exact S.compl_mem (hS.cSup_mem fun i ↦ S.compl_mem (hf i))

/-- Coercion of `cSup` from an ambient $\sigma$-complete subalgebra `S` agrees with `cSup` in the
$\sigma$-complete ambient algebra `B`. -/
theorem IsSigmaCompleteSubalgebra.coe_cSup {S : BooleanSubalgebra B} [IsSigmaComplete S]
    (hS : IsSigmaCompleteSubalgebra S) {ι : Type*} [Countable ι] (f : ι → S) :
    ((cSup f : S) : B) = cSup (fun i ↦ (f i : B)) :=
  (IsLUB.cSup_eq (hS.isLUB_coe_cSup f)).symm

/-- In a $\sigma$-complete Boolean algebra `B`, a Boolean subalgebra `S` is an ambient
$\sigma$-complete subalgebra if and only if `S` is closed under countable suprema `cSup` of
sequences. -/
theorem isSigmaCompleteSubalgebra_iff_cSup_mem {S : BooleanSubalgebra B} :
    IsSigmaCompleteSubalgebra S ↔ ∀ f : ℕ → B, (∀ n, f n ∈ S) → cSup f ∈ S := by
  rw [isSigmaCompleteSubalgebra_iff_forall_seq]
  exact ⟨fun h f hf ↦ let ⟨a, haS, ha⟩ := h f hf; IsLUB.cSup_eq ha ▸ haS,
    fun h f hf ↦ ⟨cSup f, h f hf, isLUB_range_cSup f⟩⟩

/-- In a $\sigma$-complete Boolean algebra `B`, a subset `M` is an ambient monotone class if and
only if `M` is closed under `cSup` of monotone sequences and `cInf` of antitone sequences. -/
theorem isMonotoneClass_iff_cSup_cInf_mem {M : Set B} :
    IsMonotoneClass M ↔
      (∀ f : ℕ → B, (∀ n, f n ∈ M) → Monotone f → cSup f ∈ M) ∧
      (∀ f : ℕ → B, (∀ n, f n ∈ M) → Antitone f → cInf f ∈ M) := by
  rw [isMonotoneClass_iff]
  refine ⟨fun ⟨hlub, hglb⟩ ↦ ⟨fun f hf hm ↦ ?_, fun f hf ha ↦ ?_⟩,
    fun ⟨hlub, hglb⟩ ↦ ⟨fun f hf hm ↦ ⟨cSup f, hlub f hf hm, isLUB_range_cSup f⟩,
      fun f hf ha ↦ ⟨cInf f, hglb f hf ha, isGLB_range_cInf f⟩⟩⟩
  · obtain ⟨s, hsM, hs⟩ := hlub f hf hm; exact IsLUB.cSup_eq hs ▸ hsM
  · obtain ⟨s, hsM, hs⟩ := hglb f hf ha; exact IsGLB.cInf_eq hs ▸ hsM
end SigmaCompleteAmbient

/-! ### Ambient monotone closure and Halmos's theorem in general Boolean algebras -/

/-- The **ambient monotone closure** `BooleanAlgebra.monotoneClosure A₀` of `A₀ : Set B` is the
intersection of all ambient monotone classes in `B` containing `A₀`. -/
def monotoneClosure {B : Type*} [BooleanAlgebra B] (A₀ : Set B) : Set B :=
  ⋂₀ {K : Set B | A₀ ⊆ K ∧ IsMonotoneClass K}

section MonotoneClosureAndTheorem
variable {B : Type*} [BooleanAlgebra B]
/-- Definitional unfolding of `BooleanAlgebra.monotoneClosure`. -/
theorem monotoneClosure_def (A₀ : Set B) :
    monotoneClosure A₀ = ⋂₀ {K : Set B | A₀ ⊆ K ∧ IsMonotoneClass K} := rfl

/-- Membership criterion for `BooleanAlgebra.monotoneClosure`. -/
theorem mem_monotoneClosure {A₀ : Set B} {x : B} :
    x ∈ monotoneClosure A₀ ↔ ∀ K : Set B, A₀ ⊆ K → IsMonotoneClass K → x ∈ K := by
  simp only [monotoneClosure_def, Set.mem_sInter]
  exact ⟨fun h K hAK hK ↦ h K ⟨hAK, hK⟩, fun h K ⟨hAK, hK⟩ ↦ h K hAK hK⟩

@[simp] theorem subset_monotoneClosure (A₀ : Set B) : A₀ ⊆ monotoneClosure A₀ :=
  fun _ hx ↦ mem_monotoneClosure.mpr fun _ hAK _ ↦ hAK hx

/-- Any ambient monotone class `K` containing `A₀` contains `monotoneClosure A₀`. -/
theorem monotoneClosure_subset_of_isMonotoneClass {A₀ K : Set B} (hK : IsMonotoneClass K)
    (hAK : A₀ ⊆ K) : monotoneClosure A₀ ⊆ K := fun _ hx ↦ mem_monotoneClosure.mp hx K hAK hK

/-- Monotonicity of `BooleanAlgebra.monotoneClosure` with respect to subset inclusion. -/
theorem monotoneClosure_mono {A₁ A₂ : Set B} (h : A₁ ⊆ A₂) :
    monotoneClosure A₁ ⊆ monotoneClosure A₂ :=
  fun _ hx ↦ mem_monotoneClosure.mpr fun K hA₂K hK ↦ mem_monotoneClosure.mp hx K (h.trans hA₂K) hK

/-- Whenever `A₀` lies in an ambient monotone class `M`, `monotoneClosure A₀` is an ambient
monotone class in `B`. -/
theorem isMonotoneClass_monotoneClosure {A₀ M : Set B} (hM : IsMonotoneClass M) (hAM : A₀ ⊆ M) :
    IsMonotoneClass (monotoneClosure A₀) := isMonotoneClass_sInter ⟨M, hAM, hM⟩ fun _ hK ↦ hK.2

/-- Fixed-point property: `monotoneClosure M = M` for every ambient monotone class `M`. -/
theorem monotoneClosure_eq_self {M : Set B} (hM : IsMonotoneClass M) : monotoneClosure M = M :=
  Set.Subset.antisymm (monotoneClosure_subset_of_isMonotoneClass hM Set.Subset.rfl)
    (subset_monotoneClosure M)

/-- Idempotence of `monotoneClosure` whenever `A₀` lies in an ambient monotone class `M`. -/
theorem monotoneClosure_idem {A₀ M : Set B} (hM : IsMonotoneClass M) (hAM : A₀ ⊆ M) :
    monotoneClosure (monotoneClosure A₀) = monotoneClosure A₀ :=
  monotoneClosure_eq_self (isMonotoneClass_monotoneClosure hM hAM)

@[simp] theorem monotoneClosure_empty : monotoneClosure (∅ : Set B) = ∅ :=
  monotoneClosure_eq_self isMonotoneClass_empty

private def halmosKernel (σ : Set B) (q : B) : Set B := {p : B | p \ q ∈ σ ∧ q \ p ∈ σ ∧ q ⊔ p ∈ σ}

private lemma halmosKernel_symm {σ : Set B} {p q : B} :
    p ∈ halmosKernel σ q ↔ q ∈ halmosKernel σ p := by
  change (p \ q ∈ σ ∧ q \ p ∈ σ ∧ q ⊔ p ∈ σ) ↔ (q \ p ∈ σ ∧ p \ q ∈ σ ∧ p ⊔ q ∈ σ)
  rw [sup_comm, and_left_comm]

private lemma sdiff_sdiff_self_eq_inf (q p : B) : q \ (q \ p) = q ⊓ p := by
  rw [sdiff_eq, sdiff_eq, compl_inf, compl_compl, inf_sup_left, inf_compl_eq_bot, bot_sup_eq]

private lemma decomp_via_double_sdiff (q p : B) : (q \ (q \ p)) ⊔ (p \ q) = p := by
  rw [sdiff_sdiff_self_eq_inf, inf_comm, sdiff_eq, sup_inf_inf_compl]

private lemma sdiff_self_of_sdiff_sup {q a : B} (b : B) (ha : a ≤ qᶜ) : ((q \ b) ⊔ a) \ q = a := by
  rw [sup_sdiff, sdiff_eq_bot_iff.mpr sdiff_le, bot_sup_eq, sdiff_eq, inf_eq_left.mpr ha]

private lemma self_sdiff_of_sdiff_sup {q a b : B} (ha : a ≤ qᶜ) (hb : b ≤ q) :
    q \ ((q \ b) ⊔ a) = b := by
  have hba : b ≤ aᶜ := le_compl_comm.mp (ha.trans (compl_le_compl hb))
  rw [sdiff_sup, sdiff_sdiff_self_eq_inf, inf_eq_right.mpr hb, sdiff_eq]
  exact inf_eq_left.mpr (le_inf hb hba)

private lemma sup_of_sdiff_sup (q a b : B) : q ⊔ ((q \ b) ⊔ a) = q ⊔ a := by
  rw [← sup_assoc, sup_eq_left.mpr sdiff_le]

private lemma isMonotoneClass_halmosKernel {σ : Set B} (hσ : IsMonotoneClass σ) (q : B) :
    IsMonotoneClass (halmosKernel σ q) where
  lub_of_monotone p hp hmono := by
    obtain ⟨a, ha_mem, ha_lub⟩ := hσ.lub_of_monotone (fun k ↦ p k \ q) (fun k ↦ (hp k).1)
      (fun _ _ h ↦ sdiff_le_sdiff_right (hmono h))
    obtain ⟨b, hb_mem, hb_glb⟩ := hσ.glb_of_antitone (fun k ↦ q \ p k) (fun k ↦ (hp k).2.1)
      (fun _ _ h ↦ sdiff_le_sdiff_left (hmono h))
    obtain ⟨w, hw_mem, hw_lub⟩ := hσ.lub_of_monotone (fun k ↦ q ⊔ p k) (fun k ↦ (hp k).2.2)
      (fun _ _ h ↦ sup_le_sup_left (hmono h) q)
    have ha_le : a ≤ qᶜ := ha_lub.2 (by
      rintro _ ⟨k, rfl⟩; change p k \ q ≤ qᶜ; rw [sdiff_eq]; exact inf_le_right)
    have hb_le : b ≤ q := (hb_glb.1 (Set.mem_range_self 0)).trans sdiff_le
    have hqa_lub : IsLUB (Set.range (fun k ↦ q ⊔ p k)) (q ⊔ a) := by
      refine ⟨?_, fun u hu ↦ ?_⟩
      · rintro _ ⟨k, rfl⟩; change q ⊔ p k ≤ q ⊔ a; rw [← sup_sdiff_self_right]
        exact sup_le_sup_left (ha_lub.1 (Set.mem_range_self k)) q
      · exact sup_le (le_sup_left.trans (hu (Set.mem_range_self 0))) (ha_lub.2 (by
          rintro _ ⟨k, rfl⟩
          exact (sdiff_le.trans le_sup_right).trans (hu (Set.mem_range_self k))))
    have hqa_mem : q ⊔ a ∈ σ := hqa_lub.unique hw_lub ▸ hw_mem
    let s : B := (q \ b) ⊔ a
    have hs_mem : s ∈ halmosKernel σ q :=
      ⟨(sdiff_self_of_sdiff_sup b ha_le).symm ▸ ha_mem,
        (self_sdiff_of_sdiff_sup ha_le hb_le).symm ▸ hb_mem,
        (sup_of_sdiff_sup q a b).symm ▸ hqa_mem⟩
    refine ⟨s, hs_mem, ⟨?_, fun u hu ↦ ?_⟩⟩
    · rintro _ ⟨k, rfl⟩; rw [← decomp_via_double_sdiff q (p k)]
      exact sup_le_sup (sdiff_le_sdiff_left (hb_glb.1 (Set.mem_range_self k)))
        (ha_lub.1 (Set.mem_range_self k))
    · have hau : a ≤ u := ha_lub.2 (by
        rintro _ ⟨k, rfl⟩; exact sdiff_le.trans (hu (Set.mem_range_self k)))
      have hqu_b : q \ u ≤ b := hb_glb.2 (by
        rintro _ ⟨k, rfl⟩; exact sdiff_le_sdiff_left (hu (Set.mem_range_self k)))
      exact sup_le ((sdiff_le_sdiff_left hqu_b).trans
        ((sdiff_sdiff_self_eq_inf q u).trans_le inf_le_right)) hau
  glb_of_antitone p hp hanti := by
    obtain ⟨a, ha_mem, ha_glb⟩ := hσ.glb_of_antitone (fun k ↦ p k \ q) (fun k ↦ (hp k).1)
      (fun _ _ h ↦ sdiff_le_sdiff_right (hanti h))
    obtain ⟨b, hb_mem, hb_lub⟩ := hσ.lub_of_monotone (fun k ↦ q \ p k) (fun k ↦ (hp k).2.1)
      (fun _ _ h ↦ sdiff_le_sdiff_left (hanti h))
    obtain ⟨w, hw_mem, hw_glb⟩ := hσ.glb_of_antitone (fun k ↦ q ⊔ p k) (fun k ↦ (hp k).2.2)
      (fun _ _ h ↦ sup_le_sup_left (hanti h) q)
    have ha_le : a ≤ qᶜ := (ha_glb.1 (Set.mem_range_self 0)).trans
      (by rw [sdiff_eq]; exact inf_le_right)
    have hb_le : b ≤ q := hb_lub.2 (by rintro _ ⟨k, rfl⟩; exact sdiff_le)
    have hqa_glb : IsGLB (Set.range (fun k ↦ q ⊔ p k)) (q ⊔ a) := by
      have hdist := isGLB_sup_of_isGLB q ha_glb
      have hrng : (q ⊔ ·) '' Set.range (fun k ↦ p k \ q) = Set.range (fun k ↦ q ⊔ p k) := by
        rw [← Set.range_comp]
        exact congrArg Set.range (funext fun k ↦ sup_sdiff_self_right q (p k))
      exact hrng ▸ hdist
    have hqa_mem : q ⊔ a ∈ σ := hqa_glb.unique hw_glb ▸ hw_mem
    let t : B := (q \ b) ⊔ a
    have ht_mem : t ∈ halmosKernel σ q :=
      ⟨(sdiff_self_of_sdiff_sup b ha_le).symm ▸ ha_mem,
        (self_sdiff_of_sdiff_sup ha_le hb_le).symm ▸ hb_mem,
        (sup_of_sdiff_sup q a b).symm ▸ hqa_mem⟩
    refine ⟨t, ht_mem, ⟨?_, fun l hl ↦ ?_⟩⟩
    · rintro _ ⟨k, rfl⟩
      exact sup_le ((sdiff_le_sdiff_left (hb_lub.1 (Set.mem_range_self k))).trans
        ((sdiff_sdiff_self_eq_inf q (p k)).trans_le inf_le_right))
        ((ha_glb.1 (Set.mem_range_self k)).trans sdiff_le)
    · rw [← decomp_via_double_sdiff q l]
      exact sup_le_sup (sdiff_le_sdiff_left (hb_lub.2 (by
        rintro _ ⟨k, rfl⟩; exact sdiff_le_sdiff_left (hl (Set.mem_range_self k)))))
        (ha_glb.2 (by rintro _ ⟨k, rfl⟩; exact sdiff_le_sdiff_right (hl (Set.mem_range_self k))))

private lemma monotoneClosure_subalgebra_kernel_mem {M : Set B} (hM : IsMonotoneClass M)
    (A₀ : BooleanSubalgebra B) (hA : (A₀ : Set B) ⊆ M) {p q : B}
    (hp : p ∈ monotoneClosure (A₀ : Set B)) (hq : q ∈ monotoneClosure (A₀ : Set B)) :
    q ∈ halmosKernel (monotoneClosure (A₀ : Set B)) p := by
  have hσ : IsMonotoneClass (monotoneClosure (A₀ : Set B)) := isMonotoneClass_monotoneClosure hM hA
  have h₁ : ∀ r ∈ A₀, monotoneClosure (A₀ : Set B) ⊆
      halmosKernel (monotoneClosure (A₀ : Set B)) r := fun r hr ↦
    monotoneClosure_subset_of_isMonotoneClass (isMonotoneClass_halmosKernel hσ r) fun x hx ↦
      ⟨subset_monotoneClosure _ (A₀.sdiff_mem hx hr),
        subset_monotoneClosure _ (A₀.sdiff_mem hr hx), subset_monotoneClosure _ (A₀.sup_mem hr hx)⟩
  exact monotoneClosure_subset_of_isMonotoneClass (isMonotoneClass_halmosKernel hσ p)
    (fun r hr ↦ halmosKernel_symm.mp (h₁ r hr hp)) hq

/-- If `A₀` lies in an ambient monotone class `M`, `monotoneClosure A₀` is `\ `-closed. -/
theorem sdiff_mem_monotoneClosure {M : Set B} (hM : IsMonotoneClass M) (A₀ : BooleanSubalgebra B)
    (hA : (A₀ : Set B) ⊆ M) {p q : B} (hp : p ∈ monotoneClosure (A₀ : Set B))
    (hq : q ∈ monotoneClosure (A₀ : Set B)) : p \ q ∈ monotoneClosure (A₀ : Set B) :=
  (monotoneClosure_subalgebra_kernel_mem hM A₀ hA hq hp).1

/-- If `A₀` lies in an ambient monotone class `M`, `monotoneClosure A₀` is `⊔`-closed. -/
theorem sup_mem_monotoneClosure {M : Set B} (hM : IsMonotoneClass M) (A₀ : BooleanSubalgebra B)
    (hA : (A₀ : Set B) ⊆ M) {p q : B} (hp : p ∈ monotoneClosure (A₀ : Set B))
    (hq : q ∈ monotoneClosure (A₀ : Set B)) : p ⊔ q ∈ monotoneClosure (A₀ : Set B) :=
  (monotoneClosure_subalgebra_kernel_mem hM A₀ hA hp hq).2.2

/-- If `A₀` lies in an ambient monotone class `M`, `monotoneClosure A₀` is complement-closed. -/
theorem compl_mem_monotoneClosure {M : Set B} (hM : IsMonotoneClass M) (A₀ : BooleanSubalgebra B)
    (hA : (A₀ : Set B) ⊆ M) {p : B} (hp : p ∈ monotoneClosure (A₀ : Set B)) :
    pᶜ ∈ monotoneClosure (A₀ : Set B) := by
  have htp : ⊤ \ p = pᶜ := by rw [sdiff_eq, top_inf_eq]
  exact htp ▸ sdiff_mem_monotoneClosure hM A₀ hA (subset_monotoneClosure _ A₀.top_mem) hp

/-- If `A₀` lies in an ambient monotone class `M`, `monotoneClosure A₀` is `⊓`-closed. -/
theorem inf_mem_monotoneClosure {M : Set B} (hM : IsMonotoneClass M) (A₀ : BooleanSubalgebra B)
    (hA : (A₀ : Set B) ⊆ M) {p q : B} (hp : p ∈ monotoneClosure (A₀ : Set B))
    (hq : q ∈ monotoneClosure (A₀ : Set B)) : p ⊓ q ∈ monotoneClosure (A₀ : Set B) := by
  have hc := compl_mem_monotoneClosure hM A₀ hA (sup_mem_monotoneClosure hM A₀ hA
    (compl_mem_monotoneClosure hM A₀ hA hp) (compl_mem_monotoneClosure hM A₀ hA hq))
  simpa only [compl_sup, compl_compl] using hc

/-- **Boolean subalgebra structure on the ambient monotone closure**: if `A₀ : BooleanSubalgebra B`
lies in an ambient monotone class `M`, `monotoneClosure A₀` is a `BooleanSubalgebra B`. -/
def monotoneClosureSubalgebra {M : Set B} (hM : IsMonotoneClass M) (A₀ : BooleanSubalgebra B)
    (hA : (A₀ : Set B) ⊆ M) : BooleanSubalgebra B where
  carrier := monotoneClosure (A₀ : Set B)
  supClosed' _ hp _ hq := sup_mem_monotoneClosure hM A₀ hA hp hq
  infClosed' _ hp _ hq := inf_mem_monotoneClosure hM A₀ hA hp hq
  compl_mem' hx := compl_mem_monotoneClosure hM A₀ hA hx
  bot_mem' := subset_monotoneClosure _ A₀.bot_mem

/-- Definitional carrier identity for `BooleanAlgebra.monotoneClosureSubalgebra`. -/
theorem monotoneClosureSubalgebra_def {M : Set B} (hM : IsMonotoneClass M)
    (A₀ : BooleanSubalgebra B) (hA : (A₀ : Set B) ⊆ M) :
    ((monotoneClosureSubalgebra hM A₀ hA : BooleanSubalgebra B) : Set B) =
      monotoneClosure (A₀ : Set B) := rfl

@[simp, norm_cast, grind =] theorem coe_monotoneClosureSubalgebra {M : Set B}
    (hM : IsMonotoneClass M) (A₀ : BooleanSubalgebra B) (hA : (A₀ : Set B) ⊆ M) :
    ((monotoneClosureSubalgebra hM A₀ hA : BooleanSubalgebra B) : Set B) =
      monotoneClosure (A₀ : Set B) := rfl

@[simp, grind =] theorem mem_monotoneClosureSubalgebra {M : Set B} (hM : IsMonotoneClass M)
    (A₀ : BooleanSubalgebra B) (hA : (A₀ : Set B) ⊆ M) {x : B} :
    x ∈ monotoneClosureSubalgebra hM A₀ hA ↔ x ∈ monotoneClosure (A₀ : Set B) := Iff.rfl

/-- `A₀` is contained in `monotoneClosureSubalgebra hM A₀ hA`. -/
theorem le_monotoneClosureSubalgebra {M : Set B} (hM : IsMonotoneClass M)
    (A₀ : BooleanSubalgebra B) (hA : (A₀ : Set B) ⊆ M) :
    A₀ ≤ monotoneClosureSubalgebra hM A₀ hA := subset_monotoneClosure (A₀ : Set B)

/-- `monotoneClosureSubalgebra hM A₀ hA` is contained in the bounding monotone class `M`. -/
theorem monotoneClosureSubalgebra_subset {M : Set B} (hM : IsMonotoneClass M)
    (A₀ : BooleanSubalgebra B) (hA : (A₀ : Set B) ⊆ M) :
    ((monotoneClosureSubalgebra hM A₀ hA : BooleanSubalgebra B) : Set B) ⊆ M :=
  monotoneClosure_subset_of_isMonotoneClass hM hA

/-- **Monotone Class Theorem (ambient completeness)**: `monotoneClosureSubalgebra hM A₀ hA` is an
ambient $\sigma$-complete subalgebra of `B`. -/
theorem isSigmaCompleteSubalgebra_monotoneClosureSubalgebra {M : Set B} (hM : IsMonotoneClass M)
    (A₀ : BooleanSubalgebra B) (hA : (A₀ : Set B) ⊆ M) :
    IsSigmaCompleteSubalgebra (monotoneClosureSubalgebra hM A₀ hA) :=
  isSigmaCompleteSubalgebra_of_isMonotoneClass (isMonotoneClass_monotoneClosure hM hA)

/-- **Monotone Class Theorem (minimality)**: `monotoneClosureSubalgebra` lies below every ambient
$\sigma$-complete subalgebra `T` containing `A₀`. -/
theorem monotoneClosureSubalgebra_le_of_isSigmaCompleteSubalgebra {M : Set B}
    (hM : IsMonotoneClass M) (A₀ : BooleanSubalgebra B) (hA : (A₀ : Set B) ⊆ M)
    {T : BooleanSubalgebra B} (hT : IsSigmaCompleteSubalgebra T) (hAT : A₀ ≤ T) :
    monotoneClosureSubalgebra hM A₀ hA ≤ T :=
  monotoneClosure_subset_of_isMonotoneClass (IsMonotoneClass.of_isSigmaCompleteSubalgebra hT) hAT

/-- Inclusion characterization of `monotoneClosureSubalgebra` against any ambient $\sigma$-complete
subalgebra `T`. -/
theorem monotoneClosureSubalgebra_le_iff {M : Set B} (hM : IsMonotoneClass M)
    (A₀ : BooleanSubalgebra B) (hA : (A₀ : Set B) ⊆ M) {T : BooleanSubalgebra B}
    (hT : IsSigmaCompleteSubalgebra T) : monotoneClosureSubalgebra hM A₀ hA ≤ T ↔ A₀ ≤ T :=
  ⟨(le_monotoneClosureSubalgebra hM A₀ hA).trans,
    monotoneClosureSubalgebra_le_of_isSigmaCompleteSubalgebra hM A₀ hA hT⟩

/-- **Monotone Class Theorem for General Boolean Algebras**: `monotoneClosureSubalgebra hM A₀ hA`
is the least ambient $\sigma$-complete subalgebra of `B` containing `A₀`. -/
theorem isLeast_monotoneClosureSubalgebra {M : Set B} (hM : IsMonotoneClass M)
    (A₀ : BooleanSubalgebra B) (hA : (A₀ : Set B) ⊆ M) :
    IsLeast {T : BooleanSubalgebra B | A₀ ≤ T ∧ IsSigmaCompleteSubalgebra T}
      (monotoneClosureSubalgebra hM A₀ hA) :=
  ⟨⟨le_monotoneClosureSubalgebra hM A₀ hA,
      isSigmaCompleteSubalgebra_monotoneClosureSubalgebra hM A₀ hA⟩,
    fun _ hT ↦ monotoneClosureSubalgebra_le_of_isSigmaCompleteSubalgebra hM A₀ hA hT.2 hT.1⟩
end MonotoneClosureAndTheorem

/-! ### Generated $\sigma$-subalgebras and specialization to $\sigma$-complete algebras -/

/-- The **generated $\sigma$-subalgebra** `BooleanAlgebra.sigmaClosure A₀` of `A₀ : Set B` is the
infimum of all ambient $\sigma$-complete subalgebras of `B` containing `A₀`. -/
def sigmaClosure {B : Type*} [BooleanAlgebra B] (A₀ : Set B) : BooleanSubalgebra B :=
  sInf {T : BooleanSubalgebra B | A₀ ⊆ T ∧ IsSigmaCompleteSubalgebra T}

section SigmaClosureDefs
variable {B : Type*} [BooleanAlgebra B]
/-- Definitional unfolding of `BooleanAlgebra.sigmaClosure`. -/
theorem sigmaClosure_def (A₀ : Set B) :
    sigmaClosure A₀ = sInf {T : BooleanSubalgebra B | A₀ ⊆ T ∧ IsSigmaCompleteSubalgebra T} := rfl

/-- Membership criterion for `BooleanAlgebra.sigmaClosure`. -/
theorem mem_sigmaClosure {A₀ : Set B} {x : B} : x ∈ sigmaClosure A₀ ↔
    ∀ T : BooleanSubalgebra B, A₀ ⊆ T → IsSigmaCompleteSubalgebra T → x ∈ T := by
  rw [sigmaClosure_def, BooleanSubalgebra.mem_sInf]
  exact ⟨fun h T hAT hT ↦ h T ⟨hAT, hT⟩, fun h T ⟨hAT, hT⟩ ↦ h T hAT hT⟩

@[simp] theorem subset_sigmaClosure (A₀ : Set B) : A₀ ⊆ sigmaClosure A₀ :=
  fun _ hx ↦ mem_sigmaClosure.mpr fun _ hAT _ ↦ hAT hx

/-- Universal minimality of `sigmaClosure A₀` among ambient $\sigma$-complete subalgebras. -/
theorem sigmaClosure_le_of_isSigmaCompleteSubalgebra {A₀ : Set B} {T : BooleanSubalgebra B}
    (hT : IsSigmaCompleteSubalgebra T) (hAT : A₀ ⊆ T) : sigmaClosure A₀ ≤ T := sInf_le ⟨hAT, hT⟩

/-- Inclusion criterion of `sigmaClosure A₀` against any ambient $\sigma$-complete subalgebra. -/
theorem sigmaClosure_le_iff {A₀ : Set B} {T : BooleanSubalgebra B}
    (hT : IsSigmaCompleteSubalgebra T) : sigmaClosure A₀ ≤ T ↔ A₀ ⊆ T :=
  ⟨(subset_sigmaClosure A₀).trans, sigmaClosure_le_of_isSigmaCompleteSubalgebra hT⟩

/-- Monotonicity of `sigmaClosure` with respect to subset inclusion. -/
theorem sigmaClosure_mono {A₁ A₂ : Set B} (h : A₁ ⊆ A₂) : sigmaClosure A₁ ≤ sigmaClosure A₂ :=
  sInf_le_sInf fun _ ⟨hA₂T, hT⟩ ↦ ⟨h.trans hA₂T, hT⟩
end SigmaClosureDefs

section SigmaClosureComplete
variable {B : Type*} [BooleanAlgebra B] [IsSigmaComplete B]
/-- In a $\sigma$-complete Boolean algebra `B`, `monotoneClosure A₀` is an ambient monotone class
for every subset `A₀ : Set B`. -/
theorem isMonotoneClass_monotoneClosure_of_isSigmaComplete (A₀ : Set B) :
    IsMonotoneClass (monotoneClosure A₀) :=
  isMonotoneClass_monotoneClosure isMonotoneClass_univ_of_isSigmaComplete (Set.subset_univ A₀)

/-- In a $\sigma$-complete Boolean algebra `B`, `sigmaClosure A₀` is an ambient $\sigma$-complete
subalgebra of `B`. -/
theorem isSigmaCompleteSubalgebra_sigmaClosure (A₀ : Set B) :
    IsSigmaCompleteSubalgebra (sigmaClosure A₀) :=
  isSigmaCompleteSubalgebra_sInf_of_isSigmaComplete fun _ hT ↦ hT.2

/-- In a $\sigma$-complete Boolean algebra `B`, `sigmaClosure A₀` of a Boolean subalgebra `A₀`
coincides with `monotoneClosureSubalgebra`. -/
theorem sigmaClosure_coe_eq_monotoneClosureSubalgebra (A₀ : BooleanSubalgebra B) :
    sigmaClosure (A₀ : Set B) = monotoneClosureSubalgebra isMonotoneClass_univ_of_isSigmaComplete
      A₀ (Set.subset_univ (A₀ : Set B)) :=
  le_antisymm (sigmaClosure_le_of_isSigmaCompleteSubalgebra
      (isSigmaCompleteSubalgebra_monotoneClosureSubalgebra _ A₀ _)
      (le_monotoneClosureSubalgebra _ A₀ _))
    (monotoneClosureSubalgebra_le_of_isSigmaCompleteSubalgebra _ A₀ _
      (isSigmaCompleteSubalgebra_sigmaClosure (A₀ : Set B)) (subset_sigmaClosure (A₀ : Set B)))

/-- **Halmos's Monotone Class Theorem in $\sigma$-complete Boolean algebras**: for every Boolean
subalgebra `A₀`, `(sigmaClosure A₀ : Set B) = monotoneClosure A₀`. -/
theorem coe_sigmaClosure_eq_monotoneClosure (A₀ : BooleanSubalgebra B) :
    ((sigmaClosure (A₀ : Set B) : BooleanSubalgebra B) : Set B) = monotoneClosure (A₀ : Set B) := by
  rw [sigmaClosure_coe_eq_monotoneClosureSubalgebra, coe_monotoneClosureSubalgebra]

/-- Every ambient monotone class `M` containing a Boolean subalgebra `A₀` of a $\sigma$-complete
Boolean algebra `B` contains `sigmaClosure (A₀ : Set B)`. -/
theorem sigmaClosure_subset_of_isMonotoneClass (A₀ : BooleanSubalgebra B) {M : Set B}
    (hM : IsMonotoneClass M) (hAM : (A₀ : Set B) ⊆ M) :
    ((sigmaClosure (A₀ : Set B) : BooleanSubalgebra B) : Set B) ⊆ M :=
  coe_sigmaClosure_eq_monotoneClosure A₀ ▸ monotoneClosure_subset_of_isMonotoneClass hM hAM
end SigmaClosureComplete

/-! ### Domain witnesses and sharpness counterexamples -/

section Witnesses
/-- The finite–cofinite subsets of `ℕ` packaged as a `BooleanSubalgebra` of `Set ℕ`. -/
def finiteCofiniteSubalgebra : BooleanSubalgebra (Set ℕ) where
  carrier := {S : Set ℕ | S.Finite ∨ Sᶜ.Finite}
  supClosed' A hA B hB := (FiniteCofiniteNat.mk A hA ⊔ FiniteCofiniteNat.mk B hB).property
  infClosed' A hA B hB := (FiniteCofiniteNat.mk A hA ⊓ FiniteCofiniteNat.mk B hB).property
  compl_mem' {A} hA := (FiniteCofiniteNat.mk A hA)ᶜ.property
  bot_mem' := (⊥ : FiniteCofiniteNat).property

@[simp, grind =] theorem mem_finiteCofiniteSubalgebra {S : Set ℕ} :
    S ∈ finiteCofiniteSubalgebra ↔ S.Finite ∨ Sᶜ.Finite := Iff.rfl

/-- Positive witness on `Set ℕ`: `monotoneClosure finiteCofiniteSubalgebra = Set.univ` (`⊤`). -/
theorem monotoneClosure_finiteCofiniteSubalgebra_eq_univ :
    monotoneClosure (finiteCofiniteSubalgebra : Set (Set ℕ)) = Set.univ := by
  refine Set.eq_univ_iff_forall.mpr fun X ↦ ?_
  let f : ℕ → Set ℕ := fun n ↦ X ∩ Set.Iic n
  have hf_mem : ∀ n, f n ∈ monotoneClosure (finiteCofiniteSubalgebra : Set (Set ℕ)) := fun n ↦
    subset_monotoneClosure _ (Or.inl ((Set.finite_Iic n).subset Set.inter_subset_right))
  have hf_mono : Monotone f := fun _ _ hmn ↦
    Set.inter_subset_inter_right X (Set.Iic_subset_Iic.mpr hmn)
  have hf_lub : IsLUB (Set.range f) X := ⟨by rintro _ ⟨n, rfl⟩; exact Set.inter_subset_left,
    fun _ hU x hx ↦ hU (Set.mem_range_self x) ⟨hx, Set.mem_Iic.mpr le_rfl⟩⟩
  obtain ⟨S, hS_mem, hS_lub⟩ := (isMonotoneClass_monotoneClosure_of_isSigmaComplete
    (finiteCofiniteSubalgebra : Set (Set ℕ))).lub_of_monotone f hf_mem hf_mono
  exact hf_lub.unique hS_lub ▸ hS_mem

/-- Generated $\sigma$-subalgebra witness: `sigmaClosure finiteCofiniteSubalgebra = ⊤`. -/
theorem sigmaClosure_finiteCofiniteSubalgebra_eq_top :
    sigmaClosure (finiteCofiniteSubalgebra : Set (Set ℕ)) = ⊤ := by
  rw [← SetLike.coe_set_eq, coe_sigmaClosure_eq_monotoneClosure,
    monotoneClosure_finiteCofiniteSubalgebra_eq_univ, BooleanSubalgebra.coe_top]

/-- For any ultrafilter `U` on `α`, the Boolean subalgebra of `Set (Option α)` consisting of
subsets `A` that contain the adjoined point `none` if and only if `{a : α | some a ∈ A} ∈ U`. -/
def ultrafilterOptionSubalgebra {α : Type*} (U : Ultrafilter α) :
    BooleanSubalgebra (Set (Option α)) where
  carrier := {A : Set (Option α) | none ∈ A ↔ {a : α | some a ∈ A} ∈ U}
  supClosed' A hA B hB := by
    have hA' : none ∈ A ↔ {a : α | some a ∈ A} ∈ U := hA
    have hB' : none ∈ B ↔ {a : α | some a ∈ B} ∈ U := hB
    change none ∈ A ∪ B ↔ ({a : α | some a ∈ A} ∪ {a : α | some a ∈ B}) ∈ U
    rw [Set.mem_union, hA', hB', Ultrafilter.union_mem_iff]
  infClosed' A hA B hB := by
    have hA' : none ∈ A ↔ {a : α | some a ∈ A} ∈ U := hA
    have hB' : none ∈ B ↔ {a : α | some a ∈ B} ∈ U := hB
    change none ∈ A ∩ B ↔ ({a : α | some a ∈ A} ∩ {a : α | some a ∈ B}) ∈ U
    rw [Set.mem_inter_iff, hA', hB']; exact Filter.inter_mem_iff.symm
  compl_mem' {A} hA := by
    have hA' : none ∈ A ↔ {a : α | some a ∈ A} ∈ U := hA
    change none ∈ Aᶜ ↔ {a : α | some a ∈ A}ᶜ ∈ U
    rw [Set.mem_compl_iff, hA', Ultrafilter.compl_mem_iff_notMem]
  bot_mem' := ⟨False.elim, fun h ↦ U.empty_notMem h⟩

@[simp, grind =]
theorem mem_ultrafilterOptionSubalgebra {α : Type*} {U : Ultrafilter α} {A : Set (Option α)} :
    A ∈ ultrafilterOptionSubalgebra U ↔ (none ∈ A ↔ {a : α | some a ∈ A} ∈ U) := Iff.rfl

/-- Constructive order isomorphism `ultrafilterOptionSubalgebra U ≃o Set α` restricting each
member `A` to `{a : α | some a ∈ A}`. -/
def ultrafilterOptionSubalgebraOrderIso {α : Type*} (U : Ultrafilter α) :
    ultrafilterOptionSubalgebra U ≃o Set α where
  toFun A := {a : α | some a ∈ (A : Set (Option α))}
  invFun S := ⟨{x : Option α | Option.casesOn x (S ∈ U) (· ∈ S)},
    mem_ultrafilterOptionSubalgebra.mpr Iff.rfl⟩
  left_inv A := Subtype.ext <| Set.ext fun x ↦ by
    cases x with | none => exact
        (mem_ultrafilterOptionSubalgebra.mp A.property).symm | some _ => rfl
  right_inv _ := Set.ext fun _ ↦ Iff.rfl
  map_rel_iff' {A B} := by
    refine ⟨fun h x hx ↦ ?_, fun h _ ha ↦ h ha⟩
    cases x with
    | none =>
      exact (mem_ultrafilterOptionSubalgebra.mp B.property).mpr
        (Filter.mem_of_superset ((mem_ultrafilterOptionSubalgebra.mp A.property).mp hx) h)
    | some _ => exact h hx

@[simp, grind =] theorem ultrafilterOptionSubalgebraOrderIso_apply {α : Type*} (U : Ultrafilter α)
    (A : ultrafilterOptionSubalgebra U) :
    ultrafilterOptionSubalgebraOrderIso U A = {a : α | some a ∈ (A : Set (Option α))} := rfl

@[simp, grind =] theorem coe_ultrafilterOptionSubalgebraOrderIso_symm_apply {α : Type*}
    (U : Ultrafilter α) (S : Set α) :
    (((ultrafilterOptionSubalgebraOrderIso U).symm S : ultrafilterOptionSubalgebra U) :
      Set (Option α)) = {x : Option α | Option.casesOn x (S ∈ U) (· ∈ S)} := rfl

/-- Every `ultrafilterOptionSubalgebra U` is intrinsically $\sigma$-complete via `Set α`. -/
instance instIsSigmaCompleteUltrafilterOptionSubalgebra {α : Type*} (U : Ultrafilter α) :
    IsSigmaComplete (ultrafilterOptionSubalgebra U) :=
  (ultrafilterOptionSubalgebraOrderIso U).symm.isSigmaComplete

/-- Nonprincipal ultrafilter subalgebra of `Set (Option ℕ)` built from `Filter.hyperfilter ℕ`,
providing the sharpness witness separating intrinsic from ambient $\sigma$-completeness. -/
noncomputable def hyperfilterOptionSubalgebra : BooleanSubalgebra (Set (Option ℕ)) :=
  ultrafilterOptionSubalgebra (Filter.hyperfilter ℕ)

/-- Definitional unfolding of `BooleanAlgebra.hyperfilterOptionSubalgebra`. -/
theorem hyperfilterOptionSubalgebra_def :
    hyperfilterOptionSubalgebra = ultrafilterOptionSubalgebra (Filter.hyperfilter ℕ) := rfl

/-- `hyperfilterOptionSubalgebra` is intrinsically $\sigma$-complete as a Boolean algebra. -/
instance instIsSigmaCompleteHyperfilterOptionSubalgebra :
    IsSigmaComplete hyperfilterOptionSubalgebra :=
  inferInstanceAs (IsSigmaComplete (ultrafilterOptionSubalgebra (Filter.hyperfilter ℕ)))

/-- Every singleton `{some k}` (`k : ℕ`) belongs to `hyperfilterOptionSubalgebra`. -/
theorem singleton_some_mem_hyperfilterOptionSubalgebra (k : ℕ) :
    ({some k} : Set (Option ℕ)) ∈ hyperfilterOptionSubalgebra := by
  rw [hyperfilterOptionSubalgebra_def, mem_ultrafilterOptionSubalgebra]
  have hfin : ({a : ℕ | (some a : Option ℕ) ∈ ({some k} : Set (Option ℕ))}).Finite :=
    (Set.finite_singleton k).subset fun _ ha ↦
      Set.mem_singleton_iff.mpr (Option.some.inj (Set.mem_singleton_iff.mp ha))
  exact ⟨fun h ↦ absurd (Set.mem_singleton_iff.mp h).symm (Option.some_ne_none k),
    fun h ↦ (hfin.notMem_hyperfilter h).elim⟩

/-- **Sharpness counterexample (intrinsic vs ambient $\sigma$-completeness)**:
`hyperfilterOptionSubalgebra` is intrinsically $\sigma$-complete, yet is NOT an ambient
$\sigma$-complete subalgebra of `Set (Option ℕ)`. -/
theorem not_isSigmaCompleteSubalgebra_hyperfilterOptionSubalgebra :
    ¬ IsSigmaCompleteSubalgebra hyperfilterOptionSubalgebra := by
  intro hS
  obtain ⟨A, hA_mem, hA_lub⟩ := isSigmaCompleteSubalgebra_iff_forall_seq.mp hS
    (fun k ↦ {some k}) singleton_some_mem_hyperfilterOptionSubalgebra
  have hall : {n : ℕ | some n ∈ A} = Set.univ := Set.eq_univ_iff_forall.mpr fun k ↦
    hA_lub.1 (Set.mem_range_self k) (Set.mem_singleton _)
  rw [hyperfilterOptionSubalgebra_def, mem_ultrafilterOptionSubalgebra, hall] at hA_mem
  have hsub : A ⊆ Set.range Option.some :=
    hA_lub.2 (by rintro _ ⟨k, rfl⟩; exact Set.singleton_subset_iff.mpr ⟨k, rfl⟩)
  obtain ⟨k, hk⟩ := hsub (hA_mem.mpr Filter.univ_mem)
  exact absurd hk (Option.some_ne_none k)

/-- `hyperfilterOptionSubalgebra` is not an ambient monotone class in `Set (Option ℕ)`. -/
theorem not_isMonotoneClass_hyperfilterOptionSubalgebra :
    ¬ IsMonotoneClass (hyperfilterOptionSubalgebra : Set (Set (Option ℕ))) := fun hM ↦
  not_isSigmaCompleteSubalgebra_hyperfilterOptionSubalgebra
    (isSigmaCompleteSubalgebra_of_isMonotoneClass hM)

/-- Explicit discrepancy between intrinsic and ambient countable suprema: for `k ↦ {some k}`, its
intrinsic countable supremum in `hyperfilterOptionSubalgebra` has carrier `Set.univ`, whereas its
ambient countable supremum in `Set (Option ℕ)` does not. -/
theorem coe_cSup_hyperfilterOptionSubalgebra_ne_cSup :
    ((cSup (fun k : ℕ ↦
        (⟨{some k}, singleton_some_mem_hyperfilterOptionSubalgebra k⟩ :
          hyperfilterOptionSubalgebra)) : hyperfilterOptionSubalgebra) : Set (Option ℕ)) ≠
      cSup (fun k : ℕ ↦ ({some k} : Set (Option ℕ))) := by
  let g : ℕ → hyperfilterOptionSubalgebra :=
    fun k ↦ ⟨{some k}, singleton_some_mem_hyperfilterOptionSubalgebra k⟩
  have hcoe_univ : ((cSup g : hyperfilterOptionSubalgebra) : Set (Option ℕ)) = Set.univ := by
    have hall : ∀ k : ℕ, some k ∈ ((cSup g : hyperfilterOptionSubalgebra) : Set (Option ℕ)) :=
      fun k ↦ le_cSup g k (Set.mem_singleton _)
    have hall' : {n : ℕ | some n ∈ ((cSup g : hyperfilterOptionSubalgebra) : Set (Option ℕ))} =
        Set.univ := Set.eq_univ_iff_forall.mpr hall
    have hm : ((cSup g : hyperfilterOptionSubalgebra) : Set (Option ℕ)) ∈
        ultrafilterOptionSubalgebra (Filter.hyperfilter ℕ) := (cSup g).property
    rw [mem_ultrafilterOptionSubalgebra, hall'] at hm
    refine Set.eq_univ_iff_forall.mpr fun x ↦ ?_
    cases x with | none => exact hm.mpr Filter.univ_mem | some k => exact hall k
  have hamb_le : cSup (fun k : ℕ ↦ ({some k} : Set (Option ℕ))) ⊆ Set.range Option.some :=
    cSup_le fun k ↦ Set.singleton_subset_iff.mpr ⟨k, rfl⟩
  intro heq
  obtain ⟨k, hk⟩ := hamb_le (heq ▸ hcoe_univ ▸ Set.mem_univ none)
  exact absurd hk (Option.some_ne_none k)

/-- **Sharpness witness on `FiniteCofiniteNat`**: `Set.univ` is NOT an ambient monotone class in
`FiniteCofiniteNat` (so ambient-$\sigma$-completeness monotone class theorems do not apply). -/
theorem not_isMonotoneClass_univ_finiteCofiniteNat :
    ¬ IsMonotoneClass (Set.univ : Set FiniteCofiniteNat) :=
  mt isMonotoneClass_univ_iff.mp not_isSigmaComplete_finiteCofiniteNat

/-- Even though `FiniteCofiniteNat` is not $\sigma$-complete, it contains a 4-element Boolean
subalgebra strictly larger than `⊥` whose carrier is an ambient monotone class in
`FiniteCofiniteNat`. -/
theorem exists_nontrivial_monotoneClass_finiteCofiniteNat :
    ∃ S : BooleanSubalgebra FiniteCofiniteNat,
      ⊥ < S ∧ IsSigmaCompleteSubalgebra S ∧ IsMonotoneClass (S : Set FiniteCofiniteNat) := by
  let a : FiniteCofiniteNat := FiniteCofiniteNat.singleton 0
  let S : BooleanSubalgebra FiniteCofiniteNat :=
    { carrier := {⊥, a, aᶜ, ⊤}
      supClosed' := by rintro x (rfl | rfl | rfl | rfl) y (rfl | rfl | rfl | rfl) <;> simp
      infClosed' := by rintro x (rfl | rfl | rfl | rfl) y (rfl | rfl | rfl | rfl) <;> simp
      compl_mem' := by rintro x (rfl | rfl | rfl | rfl) <;> simp
      bot_mem' := by simp }
  have _ : Finite S := Set.Finite.to_subtype (s := (S : Set FiniteCofiniteNat))
    (Set.Finite.insert ⊥ (Set.Finite.insert a (Set.Finite.insert aᶜ (Set.finite_singleton ⊤))))
  have hsc : IsSigmaCompleteSubalgebra S := isSigmaCompleteSubalgebra_of_finite S
  have ha_ne_bot : a ≠ ⊥ := (FiniteCofiniteNat.isAtom_singleton 0).ne_bot
  have ha_ne_top : a ≠ ⊤ := fun h ↦
    Nat.one_ne_zero (FiniteCofiniteNat.mem_singleton.mp (h ▸ Set.mem_univ 1 : 1 ∈ (a : Set ℕ)))
  have haS : a ∈ S := Or.inr (Or.inl rfl)
  refine ⟨S, lt_of_le_of_ne (_root_.bot_le : (⊥ : BooleanSubalgebra FiniteCofiniteNat) ≤ S)
    fun heq ↦ (BooleanSubalgebra.mem_bot.mp (heq ▸ haS)).elim ha_ne_bot ha_ne_top,
    hsc, IsMonotoneClass.of_isSigmaCompleteSubalgebra hsc⟩
end Witnesses
end BooleanAlgebra
