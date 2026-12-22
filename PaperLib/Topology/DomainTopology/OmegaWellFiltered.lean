module

public import PaperLib.Topology.DomainTopology.HSober
public import PaperLib.Topology.DomainTopology.OpenWellFiltered

/-!
# Countable Compactly Filtered Sets, $\mathrm{KF}_\omega$-Sobriety, Rudin Spaces, and Tapered Sets

This module develops countable compactly filtered sets (`TopologicalSpace.IsKFOmegaSet`),
the $\mathrm{KF}_\omega$-set characterization of $\omega$-well-filtered spaces
(`TopologicalSpace.IsOmegaWellFilteredSpace`, imported from
`PaperLib.Topology.DomainTopology.OpenWellFiltered`), the $R$-subset systems
`SubsetSelection.kf` and `SubsetSelection.kfOmega`, Rudin spaces (`TopologicalSpace.IsRudinSpace`),
tapered sets (`TopologicalSpace.IsTapered`) and their equivalence with $\mathcal{D}$-determinedness,
second-countable collapse theorems, and countability of standard $H$-completions.

## Main declarations

- `TopologicalSpace.IsKFOmegaSet`,
  `TopologicalSpace.isOmegaWellFilteredSpace_iff_forall_isKFOmegaSet`: countable compactly filtered
  sets and their generic-point characterization of $\omega$-well-filtered spaces.
- `TopologicalSpace.SubsetSelection.kf`, `TopologicalSpace.SubsetSelection.kfOmega`,
  `TopologicalSpace.IsRudinSpace`, `TopologicalSpace.IsTapered`,
  `TopologicalSpace.isTapered_iff_isHDetermined_directed`: subset systems, Rudin spaces, and
  tapered sets.
- `TopologicalSpace.isKFOmegaSet_of_isIrreducible_of_secondCountableTopology`,
  `TopologicalSpace.isRudinSpace_of_secondCountableTopology`,
  `TopologicalSpace.SubsetSelection.Completion.secondCountableTopology`,
  `TopologicalSpace.SubsetSelection.Completion.firstCountableTopology_kfOmega`: second-countable
  collapse and countability of completions.

## References

* Hualin Miao, Xiaodong Jia, Ao Shen, Qingguo Li, *$\omega$-well-filtered spaces, revisited*,
  arXiv:2409.01551 (2024) (source licensed under CC0 1.0).
-/

@[expose] public section

open Filter Function Set Topology

universe u

namespace TopologicalSpace

/-! ### 1. Countable Compactly Filtered Sets (`IsKFOmegaSet`) -/

private lemma exists_antitone_cofinal_of_countable_filtered {X : Type*} {ℱ : Set (Set X)}
    (hcnt : ℱ.Countable) (hℱ : IsFilteredFamily ℱ) :
    ∃ K : ℕ → Set X, Antitone K ∧ (∀ n, K n ∈ ℱ) ∧ ∀ F ∈ ℱ, ∃ n, K n ⊆ F := by
  obtain ⟨e, he⟩ := hcnt.exists_eq_range hℱ.nonempty
  have hemem : ∀ n, e n ∈ ℱ := fun n ↦ he ▸ mem_range_self n
  have hstep : ∀ (n : ℕ) (S : {F : Set X // F ∈ ℱ}),
      {T : {F : Set X // F ∈ ℱ} // T.val ⊆ S.val ∧ T.val ⊆ e (n + 1)} := fun n S ↦
    let hex := hℱ.directedOn S.val S.property (e (n + 1)) (hemem (n + 1))
    ⟨⟨hex.choose, hex.choose_spec.1⟩, hex.choose_spec.2⟩
  let seq : ℕ → {F : Set X // F ∈ ℱ} := Nat.rec ⟨e 0, hemem 0⟩ fun n prev ↦ (hstep n prev).val
  refine ⟨fun n ↦ (seq n).val, antitone_nat_of_succ_le fun n ↦ (hstep n (seq n)).property.1,
    fun n ↦ (seq n).property, fun F hF ↦ ?_⟩
  obtain ⟨n, rfl⟩ := he ▸ hF
  cases n with | zero => exact ⟨0, Subset.rfl⟩ | succ m => exact ⟨m +
      1, (hstep m (seq m)).property.2⟩

private lemma isFilteredFamily_range_of_antitone {X : Type*} {K : ℕ → Set X} (hK : Antitone K) :
    IsFilteredFamily (Set.range K) :=
  ⟨⟨K 0, mem_range_self 0⟩, by
    rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
    exact ⟨K (max m n), mem_range_self _, hK (le_max_left m n), hK (le_max_right m n)⟩⟩

section KFOmegaSet

variable {X : Type*} [TopologicalSpace X]

/-- A subset $A \subseteq X$ is a *countable compactly filtered set* ($\mathrm{KF}_\omega$-set) if
it is nonempty and there exists a countable filtered family $\mathcal{F}$ of compact saturated
subsets of $X$ such that $\overline{A} \in m(\mathcal{F})$. -/
def IsKFOmegaSet (A : Set X) : Prop :=
  A.Nonempty ∧ ∃ ℱ : Set (Set X),
    ℱ.Countable ∧ IsFilteredFamily ℱ ∧ (∀ K ∈ ℱ, IsCompactSaturated K) ∧
      closure A ∈ minimalHitCloseds ℱ

/-- Unfolding equivalence for `TopologicalSpace.IsKFOmegaSet`. -/
@[simp, grind =]
theorem isKFOmegaSet_iff {A : Set X} :
    IsKFOmegaSet A ↔ A.Nonempty ∧ ∃ ℱ : Set (Set X),
      ℱ.Countable ∧ IsFilteredFamily ℱ ∧ (∀ K ∈ ℱ, IsCompactSaturated K) ∧
        closure A ∈ minimalHitCloseds ℱ := Iff.rfl

/-- Every $\mathrm{KF}_\omega$-set is nonempty. -/
theorem IsKFOmegaSet.nonempty {A : Set X} (hA : IsKFOmegaSet A) : A.Nonempty := hA.1

/-- Every $\mathrm{KF}_\omega$-set is a $\mathrm{KF}$-set. -/
theorem IsKFOmegaSet.isKFSet {A : Set X} (hA : IsKFOmegaSet A) : IsKFSet A :=
  let ⟨hne, ℱ, _, hℱ, hK, hAcl⟩ := hA; ⟨hne, ℱ, hℱ, hK, hAcl⟩

/-- Every $\mathrm{KF}_\omega$-set is irreducible. -/
theorem IsKFOmegaSet.isIrreducible {A : Set X} (hA : IsKFOmegaSet A) : IsIrreducible A :=
  hA.isKFSet.isIrreducible

/-- The closure of a $\mathrm{KF}_\omega$-set is a $\mathrm{KF}_\omega$-set. -/
theorem IsKFOmegaSet.closure {A : Set X} (hA : IsKFOmegaSet A) : IsKFOmegaSet (closure A) :=
  let ⟨hAne, ℱ, hcnt, hℱ, hK, hAcl⟩ := hA
  ⟨hAne.closure, ℱ, hcnt, hℱ, hK, by simpa [closure_closure] using hAcl⟩

/-- Every singleton subset is a $\mathrm{KF}_\omega$-set. -/
theorem isKFOmegaSet_singleton (x : X) : IsKFOmegaSet ({x} : Set X) := by
  refine ⟨singleton_nonempty x, {nhdsKer ({x} : Set X)}, countable_singleton _,
    ⟨singleton_nonempty _, fun _ ha _ hb ↦ ⟨nhdsKer {x}, mem_singleton _,
      (mem_singleton_iff.mp ha) ▸ Subset.rfl, (mem_singleton_iff.mp hb) ▸ Subset.rfl⟩⟩,
    fun _ hK ↦ (mem_singleton_iff.mp hK) ▸ isCompactSaturated_nhdsKer_singleton x,
    ⟨isClosed_closure, fun _ hK ↦ (mem_singleton_iff.mp hK) ▸
      ⟨x, subset_closure (mem_singleton x), subset_nhdsKer (mem_singleton x)⟩⟩,
    fun D hD _ ↦ ?_⟩
  obtain ⟨y, hyD, hyker⟩ := hD.2 (nhdsKer {x}) (mem_singleton _)
  exact closure_minimal (singleton_subset_iff.mpr
    (hD.1.stableUnderSpecialization (mem_nhdsKer_singleton.mp hyker) hyD)) hD.1

/-- The image of a $\mathrm{KF}_\omega$-set under a continuous map is a $\mathrm{KF}_\omega$-set. -/
theorem IsKFOmegaSet.image {Y : Type*} [TopologicalSpace Y] {f : X → Y} (hf : Continuous f)
    {A : Set X} (hA : IsKFOmegaSet A) : IsKFOmegaSet (f '' A) := by
  obtain ⟨hAne, ℱ, hcnt, hℱ, hK, hAcl⟩ := hA
  let φ : Set X → Set Y := fun K ↦ nhdsKer (f '' (K ∩ _root_.closure A))
  refine ⟨hAne.image f, φ '' ℱ, hcnt.image φ,
    hℱ.image_of_monotone (fun _ _ h ↦ nhdsKer_mono (image_mono (inter_subset_inter_left _ h))),
    by rintro L ⟨K, hKmem, rfl⟩
       exact ((hK K hKmem).isCompact.inter_right isClosed_closure |>.image hf
         ).isCompactSaturated_nhdsKer,
    ⟨isClosed_closure, by
      rintro L ⟨K, hKmem, rfl⟩
      obtain ⟨x, hxcl, hxK⟩ := hAcl.prop.2 K hKmem
      exact ⟨f x, image_closure_subset_closure_image hf ⟨x, hxcl, rfl⟩,
        subset_nhdsKer ⟨x, ⟨hxK, hxcl⟩, rfl⟩⟩⟩,
    fun B hB _ ↦ ?_⟩
  have hhit : _root_.closure A ∩ f ⁻¹' B ∈ hitCloseds ℱ := by
    refine ⟨isClosed_closure.inter (hB.1.preimage hf), fun K hKmem ↦ ?_⟩
    obtain ⟨y, hyB, hyker⟩ := hB.2 (φ K) ⟨K, hKmem, rfl⟩
    obtain ⟨_, ⟨x, ⟨hxK, hxcl⟩, rfl⟩, hyfx⟩ := mem_nhdsKer_iff_specializes.mp hyker
    exact ⟨x, ⟨hxcl, hB.1.stableUnderSpecialization hyfx hyB⟩, hxK⟩
  have heq : _root_.closure A ∩ f ⁻¹' B = _root_.closure A :=
    hAcl.eq_of_subset hhit inter_subset_left
  exact closure_minimal
    (by rintro y ⟨x, hxA, rfl⟩; exact (heq.symm.subset (subset_closure hxA)).2) hB.1

/-- Descending-sequence characterization of `TopologicalSpace.IsKFOmegaSet`. -/
theorem isKFOmegaSet_iff_exists_antitone {A : Set X} :
    IsKFOmegaSet A ↔ A.Nonempty ∧ ∃ K : ℕ → Set X,
      Antitone K ∧ (∀ n, IsCompactSaturated (K n)) ∧
        closure A ∈ minimalHitCloseds (Set.range K) := by
  refine ⟨fun ⟨hAne, ℱ, hcnt, hℱ, hKsat, hAcl⟩ ↦ ?_,
    fun ⟨hAne, K, hKant, hKsat, hAcl⟩ ↦ ⟨hAne, Set.range K, countable_range K,
      isFilteredFamily_range_of_antitone hKant, by rintro S ⟨n, rfl⟩; exact hKsat n, hAcl⟩⟩
  obtain ⟨K, hKant, hKmem, hcof⟩ := exists_antitone_cofinal_of_countable_filtered hcnt hℱ
  have hhit_eq : hitCloseds (Set.range K) = hitCloseds ℱ := by
    ext C
    refine ⟨fun hC ↦ ⟨hC.1, fun F hF ↦ ?_⟩,
      fun hC ↦ ⟨hC.1, by rintro S ⟨n, rfl⟩; exact hC.2 _ (hKmem n)⟩⟩
    obtain ⟨n, hn⟩ := hcof F hF
    exact (hC.2 (K n) (mem_range_self n)).mono (inter_subset_inter_right C hn)
  have hmin_eq : minimalHitCloseds (Set.range K) = minimalHitCloseds ℱ := by
    simp only [minimalHitCloseds_def, hhit_eq]
  exact ⟨hAne, K, hKant, fun n ↦ hKsat (K n) (hKmem n), hmin_eq.symm ▸ hAcl⟩

end KFOmegaSet

/-! ### 2. $\mathrm{KF}_\omega$-Set Characterization of $\omega$-Well-Filtered Spaces -/

section OmegaWellFilteredSpace

variable {X : Type*} [TopologicalSpace X]

/-- Every well-filtered space is $\omega$-well-filtered. -/
theorem IsOmegaWellFilteredSpace.of_isWellFilteredSpace [IsWellFilteredSpace X] :
    IsOmegaWellFilteredSpace X :=
  IsWellFilteredSpace.isOmegaWellFilteredSpace

/-- Every quasi-sober space is $\omega$-well-filtered. -/
theorem IsOmegaWellFilteredSpace.of_quasiSober [QuasiSober X] : IsOmegaWellFilteredSpace X :=
  have : IsWellFilteredSpace X := IsWellFilteredSpace.of_quasiSober
  IsOmegaWellFilteredSpace.of_isWellFilteredSpace

/-- **$\mathrm{KF}_\omega$-set characterization of $\omega$-well-filteredness**: a topological
space $X$ is $\omega$-well-filtered if and only if the closure of every $\mathrm{KF}_\omega$-set in
$X$ has a generic point. -/
theorem isOmegaWellFilteredSpace_iff_forall_isKFOmegaSet :
    IsOmegaWellFilteredSpace X ↔
      ∀ ⦃A : Set X⦄, IsKFOmegaSet A → ∃ x : X, IsGenericPoint x (closure A) := by
  refine ⟨fun hOWF A ⟨_, ℱ, hcnt, hℱ, hK, hAcl⟩ ↦ ?_,
    fun hKFO ↦ ⟨fun ℱ hℱ hcnt hK U hU hsub ↦ ?_⟩⟩
  · have hnot : ¬ (⋂₀ ℱ ⊆ (closure A)ᶜ) := fun hsub ↦ by
      obtain ⟨K, hKmem, hKU⟩ := hOWF.exists_subset_of_sInter_subset hℱ hcnt hK
        isClosed_closure.isOpen_compl hsub
      obtain ⟨x, hxcl, hxK⟩ := hAcl.prop.2 K hKmem
      exact hKU hxK hxcl
    obtain ⟨x, hxℱ, hxcl⟩ := not_subset.mp hnot
    rw [mem_compl_iff, not_not] at hxcl
    have hxsub : closure ({x} : Set X) ⊆ closure A :=
      closure_minimal (singleton_subset_iff.mpr hxcl) isClosed_closure
    have hhit : closure ({x} : Set X) ∈ hitCloseds ℱ :=
      ⟨isClosed_closure, fun K hKmem ↦ ⟨x, subset_closure (mem_singleton x), hxℱ K hKmem⟩⟩
    exact ⟨x, Subset.antisymm hxsub (hAcl.eq_of_subset hhit hxsub).symm.subset⟩
  · by_contra! hnot
    have hUchit : Uᶜ ∈ hitCloseds ℱ := ⟨hU.isClosed_compl, fun K hKmem ↦ by
      rw [Set.inter_comm]; exact inter_compl_nonempty_iff.mpr (hnot K hKmem)⟩
    obtain ⟨A, hAmin, hAUc⟩ :=
      exists_minimalHitCloseds_subset (fun K hKmem ↦ (hK K hKmem).isCompact) hUchit
    obtain ⟨K₀, hK₀⟩ := hℱ.nonempty
    have hAcl : IsClosed A := isClosed_of_mem_minimalHitCloseds hAmin
    obtain ⟨x, hx⟩ := hKFO
      ⟨(hAmin.prop.2 K₀ hK₀).mono inter_subset_left, ℱ, hcnt, hℱ, hK, hAcl.closure_eq.symm ▸ hAmin⟩
    have hxclA : closure {x} = A := hx.def.trans hAcl.closure_eq
    exact hAUc (hxclA ▸ subset_closure (mem_singleton x)) <| hsub fun K hKmem ↦ by
      obtain ⟨y, hyA, hyK⟩ := hAmin.prop.2 K hKmem
      exact (hK K hKmem).stableUnderGeneralization
        (specializes_iff_mem_closure.mpr (hxclA ▸ hyA)) hyK

end OmegaWellFilteredSpace

/-! ### 3. Subset Systems `kf` and `kfOmega`, Rudin Spaces, and Tapered Sets -/

namespace SubsetSelection

/-- The subset system $\mathcal{KF}$ selecting all $\mathrm{KF}$-sets in each $T_0$ space. -/
def kf : SubsetSelection.{u} where
  sets X _ _ := {A : Set X | IsKFSet A}
  singleton_mem x := (isKFOmegaSet_singleton x).isKFSet
  image_mem hf _ hA := hA.image hf

@[simp, grind =]
lemma mem_kf_sets_iff {X : Type u} [TopologicalSpace X] [T0Space X] {A : Set X} :
    A ∈ kf.sets X ↔ IsKFSet A := Iff.rfl

/-- $\mathcal{KF}$ is an $R$-subset system. -/
theorem isIrreducible_kf : kf.{u}.IsIrreducible := fun _ _ _ _ hA ↦ hA.isIrreducible

/-- For any $T_0$ space $X$, $\mathcal{KF}$-sobriety coincides with well-filteredness. -/
theorem isHSober_kf_iff_isWellFilteredSpace {X : Type u} [TopologicalSpace X] [T0Space X] :
    kf.IsHSober X ↔ IsWellFilteredSpace X :=
  isWellFilteredSpace_iff_forall_isKFSet.symm

/-- The subset system $\mathcal{KF}_\omega$ selecting all $\mathrm{KF}_\omega$-sets in each
$T_0$ space. -/
def kfOmega : SubsetSelection.{u} where
  sets X _ _ := {A : Set X | IsKFOmegaSet A}
  singleton_mem x := isKFOmegaSet_singleton x
  image_mem hf _ hA := hA.image hf

@[simp, grind =]
lemma mem_kfOmega_sets_iff {X : Type u} [TopologicalSpace X] [T0Space X] {A : Set X} :
    A ∈ kfOmega.sets X ↔ IsKFOmegaSet A := Iff.rfl

/-- $\mathcal{KF}_\omega$ is an $R$-subset system. -/
theorem isIrreducible_kfOmega : kfOmega.{u}.IsIrreducible := fun _ _ _ _ hA ↦ hA.isIrreducible

/-- For any $T_0$ space $X$, $\mathcal{KF}_\omega$-sobriety coincides with
$\omega$-well-filteredness. -/
theorem isHSober_kfOmega_iff_isOmegaWellFilteredSpace {X : Type u} [TopologicalSpace X]
    [T0Space X] : kfOmega.IsHSober X ↔ IsOmegaWellFilteredSpace X :=
  isOmegaWellFilteredSpace_iff_forall_isKFOmegaSet.symm

/-- For any $T_0$ space $X$, $\mathcal{D}$-sobriety coincides with being a $d$-space. -/
theorem isHSober_directed_iff_isDSpace {X : Type u} [TopologicalSpace X] [T0Space X] :
    directed.IsHSober X ↔ IsDSpace X := (isDSpace_iff X).symm

/-- Every $\mathrm{KF}_\omega$-set is a $\mathrm{KF}$-set
($\mathcal{KF}_\omega \le \mathcal{KF}$). -/
theorem kfOmega_le_kf : kfOmega.{u} ≤ kf.{u} := fun _ _ _ _ hA ↦ hA.isKFSet

/-- Every directed set is a $\mathrm{KF}$-set ($\mathcal{D} \le \mathcal{KF}$). -/
theorem directed_le_kf : directed.{u} ≤ kf.{u} := fun _ _ _ _ hA ↦ IsDirectedSet.isKFSet hA

/-- Every $\mathrm{KF}$-set is irreducible ($\mathcal{KF} \le \mathcal{R}$). -/
theorem kf_le_irreducible : kf.{u} ≤ irreducible.{u} := fun _ _ _ _ hA ↦ hA.isIrreducible

/-- Monotonicity of $H$-determinedness in the subset system $H$: if $H_1 \le H_2$, then every
$H_2$-sober space is $H_1$-sober, so every $H_1$-determined subset is $H_2$-determined. -/
theorem IsHDetermined.mono {H₁ H₂ : SubsetSelection.{u}} (h : H₁ ≤ H₂) {X : Type u}
    [TopologicalSpace X] {A : Set X} (hA : H₁.IsHDetermined A) : H₂.IsHDetermined A :=
  fun Y _ _ hY f hf ↦ hA Y (hY.mono h) f hf

end SubsetSelection

section RudinSpace

/-- A topological space $X$ is a *Rudin space* if every irreducible closed subset of $X$ is a
$\mathrm{KF}$-set. -/
def IsRudinSpace (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ ⦃A : Set X⦄, IsIrreducible A → IsClosed A → IsKFSet A

/-- Unfolding equivalence for `TopologicalSpace.IsRudinSpace`. -/
@[simp, grind =]
theorem isRudinSpace_iff (X : Type*) [TopologicalSpace X] :
    IsRudinSpace X ↔ ∀ ⦃A : Set X⦄, IsIrreducible A → IsClosed A → IsKFSet A := Iff.rfl

/-- A topological space $X$ is a Rudin space if and only if every irreducible subset (not
necessarily closed) is a $\mathrm{KF}$-set. -/
theorem isRudinSpace_iff_forall_isIrreducible (X : Type*) [TopologicalSpace X] :
    IsRudinSpace X ↔ ∀ ⦃A : Set X⦄, IsIrreducible A → IsKFSet A :=
  ⟨fun hR _ hA ↦ isKFSet_closure_iff.mp (hR hA.closure isClosed_closure), fun h _ hA _ ↦ h hA⟩

end RudinSpace

section Tapered

/-- A subset $A$ of a topological space $X$ is *tapered* if for every $T_0$ $d$-space $Y$ (in the
same universe) and every continuous map $f : X \to Y$, the image $f(A)$ has a least upper bound in
the specialization order of $Y$. -/
def IsTapered {X : Type u} [TopologicalSpace X] (A : Set X) : Prop :=
  ∀ (Y : Type u) [TopologicalSpace Y] [T0Space Y] [IsDSpace Y] (f : X → Y),
    Continuous f → ∃ y : Y, IsLUB (Specialization.toEquiv '' (f '' A)) (Specialization.toEquiv y)

/-- Unfolding equivalence for `TopologicalSpace.IsTapered`. -/
@[simp, grind =]
theorem isTapered_iff {X : Type u} [TopologicalSpace X] {A : Set X} :
    IsTapered A ↔ ∀ (Y : Type u) [TopologicalSpace Y] [T0Space Y] [IsDSpace Y] (f : X → Y),
      Continuous f →
        ∃ y : Y, IsLUB (Specialization.toEquiv '' (f '' A)) (Specialization.toEquiv y) := Iff.rfl

/-- Every singleton subset is tapered. -/
theorem isTapered_singleton {X : Type u} [TopologicalSpace X] (x : X) :
    IsTapered ({x} : Set X) := fun _ _ _ _ f _ ↦
  ⟨f x, by rw [Set.image_singleton, Set.image_singleton]; exact isLUB_singleton⟩

/-! #### Closed-gluing $d$-space construction for `isTapered_iff_isHDetermined_directed` -/

private def gluedSetoid {Y : Type u} (C : Set Y) : Setoid (Y × Bool) where
  r p q := p = q ∨ (p.1 = q.1 ∧ p.1 ∈ C)
  iseqv :=
    { refl := fun _ ↦ Or.inl rfl
      symm := by rintro p q (h | ⟨h1, h2⟩); exacts [Or.inl h.symm, Or.inr ⟨h1.symm, h1 ▸ h2⟩]
      trans := by
        rintro p q r (hpq | ⟨h12, hC1⟩) (hqr | ⟨h23, hC2⟩)
        · exact Or.inl (hpq.trans hqr)
        · exact Or.inr ⟨(congrArg Prod.fst hpq).trans h23, (congrArg Prod.fst hpq) ▸ hC2⟩
        · exact Or.inr ⟨h12.trans (congrArg Prod.fst hqr), hC1⟩
        · exact Or.inr ⟨h12.trans h23, hC1⟩ }

private abbrev GluedSpace {Y : Type u} (C : Set Y) := Quotient (gluedSetoid C)

@[instance_reducible]
private def gluedTop {Y : Type u} [TopologicalSpace Y] (C : Set Y) :
    TopologicalSpace (GluedSpace C) :=
  inferInstanceAs (TopologicalSpace (Quotient (gluedSetoid C)))

private def gluedMk {Y : Type u} (C : Set Y) (b : Bool) (y : Y) : GluedSpace C :=
  Quotient.mk (gluedSetoid C) (y, b)

private def gluedProj {Y : Type u} {C : Set Y} : GluedSpace C → Y :=
  Quotient.lift Prod.fst fun _ _ h ↦ h.elim (congrArg Prod.fst) And.left

private lemma gluedMk_eq_iff {Y : Type u} {C : Set Y} {y₁ y₂ : Y} {b₁ b₂ : Bool} :
    gluedMk C b₁ y₁ = gluedMk C b₂ y₂ ↔ (y₁ = y₂ ∧ (b₁ = b₂ ∨ y₁ ∈ C)) := by
  change Quotient.mk (gluedSetoid C) (y₁, b₁) = Quotient.mk (gluedSetoid C) (y₂, b₂) ↔ _
  rw [Quotient.eq]; change (y₁, b₁) = (y₂, b₂) ∨ (y₁ = y₂ ∧ y₁ ∈ C) ↔ _
  exact ⟨fun h ↦ h.elim (fun h ↦ ⟨congrArg Prod.fst h, Or.inl (congrArg Prod.snd h)⟩)
    fun ⟨h1, hC⟩ ↦ ⟨h1, Or.inr hC⟩,
    fun ⟨hy, hb⟩ ↦ hy ▸ hb.elim (fun hb ↦ hb ▸ Or.inl rfl) fun hC ↦ Or.inr ⟨rfl, hC⟩⟩

private lemma isOpen_glued_iff {Y : Type u} [TopologicalSpace Y] {C : Set Y}
    {W : Set (GluedSpace C)} :
    @IsOpen (GluedSpace C) (gluedTop C) W ↔
      IsOpen (gluedMk C false ⁻¹' W) ∧ IsOpen (gluedMk C true ⁻¹' W) := by
  change IsOpen (Quotient.mk (gluedSetoid C) ⁻¹' W) ↔ _
  refine ⟨fun hW ↦ ⟨hW.preimage (continuous_id.prodMk continuous_const),
    hW.preimage (continuous_id.prodMk continuous_const)⟩, fun ⟨hF, hT⟩ ↦ ?_⟩
  rw [isOpen_prod_iff]
  rintro y b hyb
  cases b with
  | false => exact ⟨gluedMk C false ⁻¹' W, {false}, hF, isOpen_discrete _, hyb, rfl,
      fun p hp ↦ by rcases p with ⟨y', b'⟩; cases hp.2; exact hp.1⟩
  | true => exact ⟨gluedMk C true ⁻¹' W, {true}, hT, isOpen_discrete _, hyb, rfl,
      fun p hp ↦ by rcases p with ⟨y', b'⟩; cases hp.2; exact hp.1⟩

private lemma glued_specializes_iff {Y : Type u} [TopologicalSpace Y] {C : Set Y}
    (hC : IsClosed C) {y₁ y₂ : Y} {b₁ b₂ : Bool} :
    @Specializes (GluedSpace C) (gluedTop C) (gluedMk C b₁ y₁) (gluedMk C b₂ y₂) ↔
      y₁ ⤳ y₂ ∧ (y₂ ∈ C ∨ b₁ = b₂) := by
  let _ : TopologicalSpace (GluedSpace C) := gluedTop C
  have hsheet : @IsOpen (GluedSpace C) (gluedTop C) (gluedMk C b₂ '' Cᶜ) := by
    rw [isOpen_glued_iff]
    have hs : ∀ b' : Bool, gluedMk C b' ⁻¹' (gluedMk C b₂ '' Cᶜ) =
        if b' = b₂ then Cᶜ else ∅ := fun b' ↦ by
      ext y; simp only [mem_preimage, mem_image, gluedMk_eq_iff]
      by_cases hbb : b' = b₂
      · subst hbb; simp only [↓reduceIte, mem_compl_iff]
        exact ⟨fun ⟨_, hy', h1, _⟩ ↦ h1 ▸ hy', fun hy ↦ ⟨y, hy, rfl, Or.inl trivial⟩⟩
      · simp only [hbb, ↓reduceIte, mem_empty_iff_false, iff_false, not_exists, not_and]
        rintro _ hy' _ h2; exact h2.elim (fun h2 ↦ hbb h2.symm) hy'
    rw [hs false, hs true]; cases b₂ <;> simp [hC.isOpen_compl]
  have hproj : Continuous (gluedProj (C := C)) := continuous_coinduced_dom.mpr continuous_fst
  refine ⟨fun hsp ↦ ⟨hsp.map hproj, ?_⟩,
    fun ⟨hy, hcond⟩ ↦ specializes_iff_forall_open.mpr fun W hW h2 ↦ ?_⟩
  · by_cases hy₂C : y₂ ∈ C
    · exact Or.inl hy₂C
    · obtain ⟨y', hy'C, heq⟩ := hsp.mem_open hsheet ⟨y₂, hy₂C, rfl⟩
      exact (gluedMk_eq_iff.mp heq).2.elim (fun hb ↦ Or.inr hb.symm) fun h ↦ False.elim (hy'C h)
  · have hW' := isOpen_glued_iff.mp hW
    have hopen_b1 : IsOpen (gluedMk C b₁ ⁻¹' W) := by cases b₁ <;> [exact hW'.1; exact hW'.2]
    rcases hcond with hy₂C | rfl
    · have heq : gluedMk C b₁ y₂ = gluedMk C b₂ y₂ := gluedMk_eq_iff.mpr ⟨rfl, Or.inr hy₂C⟩
      exact hy.mem_open hopen_b1 (heq ▸ h2 : gluedMk C b₁ y₂ ∈ W)
    · exact hy.mem_open hopen_b1 h2

private lemma t0Space_glued {Y : Type u} [TopologicalSpace Y] [T0Space Y] {C : Set Y}
    (hC : IsClosed C) : @T0Space (GluedSpace C) (gluedTop C) := by
  let _ : TopologicalSpace (GluedSpace C) := gluedTop C
  refine ⟨fun p q hpq ↦ Quotient.inductionOn₂ p q (fun ⟨y₁, b₁⟩ ⟨y₂, b₂⟩ h ↦ ?_) hpq⟩
  have h12 := (glued_specializes_iff hC).mp h.specializes
  have h21 := (glued_specializes_iff hC).mp h.symm.specializes
  have hy : y₁ = y₂ := (h12.1.antisymm h21.1).eq
  subst hy
  exact gluedMk_eq_iff.mpr ⟨rfl, h12.2.elim Or.inr Or.inl⟩

private lemma isDSpace_glued {Y : Type u} [TopologicalSpace Y] [IsDSpace Y]
    {C : Set Y} (hC : IsClosed C) : @IsDSpace (GluedSpace C) (gluedTop C) := by
  let _ : TopologicalSpace (GluedSpace C) := gluedTop C
  refine ⟨fun D hD ↦ ?_⟩
  have hproj : Continuous (gluedProj (C := C)) := continuous_coinduced_dom.mpr continuous_fst
  obtain ⟨y₀, hy₀⟩ := (hD.image hproj).exists_isGenericPoint_closure
  by_cases hy₀C : y₀ ∈ C
  · refine ⟨gluedMk C false y₀, Subset.antisymm ?_ ?_⟩
    · refine closure_minimal (singleton_subset_iff.mpr (mem_closure_iff.mpr fun W hW hy₀W ↦ ?_))
        isClosed_closure
      have hW' := isOpen_glued_iff.mp hW
      have hU : IsOpen (gluedMk C false ⁻¹' W ∩ gluedMk C true ⁻¹' W) := hW'.1.inter hW'.2
      have heq : gluedMk C true y₀ = gluedMk C false y₀ := gluedMk_eq_iff.mpr ⟨rfl, Or.inr hy₀C⟩
      obtain ⟨_, ⟨z, hzD, rfl⟩, hzU⟩ := (closure_inter_open_nonempty_iff hU).mp
        ((hy₀.mem_open_set_iff hU).mp ⟨hy₀W, (heq.symm ▸ hy₀W : gluedMk C true y₀ ∈ W)⟩)
      exact ⟨z, Quotient.inductionOn z (fun ⟨_, b⟩ hyU ↦ by cases b; exacts [hyU.1, hyU.2]) hzU,
        hzD⟩
    · refine closure_minimal (fun z hzD ↦ Quotient.inductionOn z (fun ⟨y, b⟩ hz ↦ ?_) hzD)
        isClosed_closure
      have hspY : y₀ ⤳ y := hy₀.specializes (subset_closure ⟨gluedMk C b y, hz, rfl⟩)
      exact specializes_iff_mem_closure.mp ((glued_specializes_iff hC).mpr
        ⟨hspY, Or.inl (hC.stableUnderSpecialization hspY hy₀C)⟩)
  · obtain ⟨_, ⟨z₀, hz₀D, rfl⟩, hz₀Cc⟩ := (closure_inter_open_nonempty_iff hC.isOpen_compl).mp
      ((hy₀.mem_open_set_iff hC.isOpen_compl).mp hy₀C)
    obtain ⟨⟨y₁, b₀⟩, rfl⟩ := Quotient.exists_rep z₀
    have hy₁Cc : y₁ ∉ C := hz₀Cc
    have hD_sheet : ∀ z ∈ D, ∃ y : Y, z = gluedMk C b₀ y ∧ y₀ ⤳ y := fun z hzD ↦ by
      refine Quotient.inductionOn z (fun ⟨y, b⟩ hz ↦ ?_) hzD
      have hspY : y₀ ⤳ y := hy₀.specializes (subset_closure ⟨gluedMk C b y, hz, rfl⟩)
      obtain ⟨w, _, hwz₀, hwz⟩ := hD.directedOn (gluedMk C b₀ y₁) hz₀D (gluedMk C b y) hz
      obtain ⟨⟨_, bw⟩, rfl⟩ := Quotient.exists_rep w
      have hb_w : bw = b₀ :=
        ((glued_specializes_iff hC).mp hwz₀).2.elim (fun h ↦ False.elim (hy₁Cc h)) id
      rcases ((glued_specializes_iff hC).mp hwz).2 with hyinC | hbw2
      · exact ⟨y, gluedMk_eq_iff.mpr ⟨rfl, Or.inr hyinC⟩, hspY⟩
      · exact ⟨y, by rw [hb_w] at hbw2; subst hbw2; rfl, hspY⟩
    refine ⟨gluedMk C b₀ y₀, Subset.antisymm ?_ ?_⟩
    · refine closure_minimal (singleton_subset_iff.mpr (mem_closure_iff.mpr fun W hW hy₀W ↦ ?_))
        isClosed_closure
      have hW' := isOpen_glued_iff.mp hW
      have hUb0 : IsOpen (gluedMk C b₀ ⁻¹' W) := by cases b₀ <;> [exact hW'.1; exact hW'.2]
      obtain ⟨_, ⟨z, hzD, rfl⟩, hzW⟩ :=
        (closure_inter_open_nonempty_iff hUb0).mp ((hy₀.mem_open_set_iff hUb0).mp hy₀W)
      obtain ⟨y, rfl, _⟩ := hD_sheet z hzD
      exact ⟨gluedMk C b₀ y, hzW, hzD⟩
    · refine closure_minimal (fun z hzD ↦ ?_) isClosed_closure
      obtain ⟨y, rfl, hspY⟩ := hD_sheet z hzD
      exact specializes_iff_mem_closure.mp ((glued_specializes_iff hC).mpr ⟨hspY, Or.inr rfl⟩)

/-- A subset $A$ of a topological space $X$ is tapered if and only if $A$ is
$\mathcal{D}$-determined (every continuous image $f(A)$ into a $T_0$ $d$-space $Y$ has a generic
point for its closure $\overline{f(A)}$). -/
theorem isTapered_iff_isHDetermined_directed {X : Type u} [TopologicalSpace X] {A : Set X} :
    IsTapered A ↔ SubsetSelection.directed.IsHDetermined A := by
  constructor
  · intro htap Y _ _ hY f hf
    have : IsDSpace Y := SubsetSelection.isHSober_directed_iff_isDSpace.mp hY
    let C : Set Y := closure (f '' A)
    have hC : IsClosed C := isClosed_closure
    let _ : TopologicalSpace (GluedSpace C) := gluedTop C
    have _ : T0Space (GluedSpace C) := t0Space_glued hC
    have _ : IsDSpace (GluedSpace C) := isDSpace_glued hC
    let g : X → GluedSpace C := gluedMk C false ∘ f
    obtain ⟨z, hz⟩ := htap (GluedSpace C) g
      ((continuous_quotient_mk'.comp (continuous_id.prodMk continuous_const)).comp hf)
    obtain ⟨⟨y', b'⟩, rfl⟩ := Quotient.exists_rep z
    have hy'C : y' ∈ C := by
      by_contra hy'notC
      have hlt : ∀ b : Bool, Specialization.toEquiv (gluedMk C b y') ∈
          upperBounds (Specialization.toEquiv '' (g '' A)) := by
        rintro b _ ⟨_, ⟨a, haA, rfl⟩, rfl⟩
        have hsp_fa : gluedMk C b' y' ⤳ gluedMk C false (f a) :=
          hz.1 ⟨gluedMk C false (f a), ⟨a, haA, rfl⟩, rfl⟩
        exact (glued_specializes_iff hC).mpr
          ⟨((glued_specializes_iff hC).mp hsp_fa).1, Or.inl (subset_closure ⟨a, haA, rfl⟩)⟩
      rcases ((glued_specializes_iff hC).mp (hz.2 (hlt (!b')))).2 with h | hb
      · exact hy'notC h
      · cases b' <;> exact Bool.noConfusion hb
    refine ⟨y', Subset.antisymm (closure_minimal (singleton_subset_iff.mpr hy'C) hC)
      (closure_minimal ?_ isClosed_closure)⟩
    rintro _ ⟨a, haA, rfl⟩
    have hsp_fa : gluedMk C b' y' ⤳ gluedMk C false (f a) :=
      hz.1 ⟨gluedMk C false (f a), ⟨a, haA, rfl⟩, rfl⟩
    exact specializes_iff_mem_closure.mp ((glued_specializes_iff hC).mp hsp_fa).1
  · intro hdet Y tY hT0 hDS f hf
    have hsob : SubsetSelection.directed.IsHSober Y :=
      (@SubsetSelection.isHSober_directed_iff_isDSpace Y tY hT0).mpr hDS
    obtain ⟨y, hy⟩ := @hdet Y tY hT0 hsob f hf
    refine ⟨y, ?_, fun u hu ↦ ?_⟩
    · rintro z ⟨_, ⟨a, haA, rfl⟩, rfl⟩
      exact hy.specializes (subset_closure ⟨a, haA, rfl⟩)
    · have hcl_sub : closure (f '' A) ⊆ closure ({u} : Set Y) :=
        closure_minimal (by
          rintro z ⟨a, haA, rfl⟩
          exact specializes_iff_mem_closure.mp
            (Specialization.toEquiv_le_toEquiv.mp (hu ⟨f a, ⟨a, haA, rfl⟩, rfl⟩)))
          isClosed_closure
      exact specializes_iff_mem_closure.mpr (hcl_sub (hy.def ▸ hy.mem))

end Tapered

/-! ### 4. Second-Countable Collapse and Countability of Completions -/

section SecondCountable

variable {X : Type*} [TopologicalSpace X]

/-- In a second-countable topological space, every irreducible subset is a
$\mathrm{KF}_\omega$-set. -/
theorem isKFOmegaSet_of_isIrreducible_of_secondCountableTopology [SecondCountableTopology X]
    {A : Set X} (hA : IsIrreducible A) : IsKFOmegaSet A := by
  classical
  obtain ⟨ℬ, hℬcnt, _, hℬbas⟩ := exists_countable_basis X
  let ℬA : Set (Set X) := {U ∈ ℬ | (A ∩ U).Nonempty}
  have hℬAne : ℬA.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hA.nonempty
    obtain ⟨U, hUℬ, hx₀U, _⟩ := hℬbas.mem_nhds_iff.mp (isOpen_univ.mem_nhds (mem_univ x₀))
    exact ⟨U, hUℬ, x₀, hx₀, hx₀U⟩
  obtain ⟨U, hUrange⟩ := (hℬcnt.mono (fun _ (h : _ ∈ ℬA) ↦ h.1)).exists_eq_range hℬAne
  have hUmem : ∀ n, U n ∈ ℬA := fun n ↦ hUrange ▸ mem_range_self n
  have hfin_inter : ∀ n : ℕ, (A ∩ ⋂ i ≤ n, U i).Nonempty := fun n ↦ by
    induction n with
    | zero => simpa using (hUmem 0).2
    | succ n ih =>
      have hopen_prev : IsOpen (⋂ i ≤ n, U i) := by
        rw [show (⋂ i ≤ n, U i) = ⋂ i ∈ Finset.range (n + 1), U i by ext; simp]
        exact isOpen_biInter_finset fun i _ ↦ hℬbas.isOpen (hUmem i).1
      obtain ⟨x, hxA, hxprev, hxnext⟩ :=
        hA.isPreirreducible _ _ hopen_prev (hℬbas.isOpen (hUmem (n + 1)).1) ih (hUmem (n + 1)).2
      exact ⟨x, hxA, mem_iInter₂.mpr fun i hi ↦ (Nat.le_or_eq_of_le_succ hi).elim
        ((mem_iInter₂.mp hxprev) i) fun h ↦ h ▸ hxnext⟩
  choose x hxA hxU using hfin_inter
  let T : ℕ → Set X := fun n ↦ {y : X | ∃ m ≥ n, y = x m}
  have hT_compact : ∀ n : ℕ, IsCompact (T n) := fun n ↦ by
    refine isCompact_of_finite_subcover fun V hVopen hVcov ↦ ?_
    obtain ⟨i₀, hi₀⟩ := mem_iUnion.mp (hVcov ⟨n, le_rfl, rfl⟩)
    obtain ⟨W, hWℬ, hxW, hWV⟩ := hℬbas.mem_nhds_iff.mp ((hVopen i₀).mem_nhds hi₀)
    obtain ⟨N, hUN⟩ : W ∈ Set.range U := hUrange ▸ ⟨hWℬ, x n, hxA n, hxW⟩
    have hF_fin : ({y : X | ∃ m ∈ Finset.range N, y = x m}).Finite :=
      ((Finset.range N).finite_toSet.image x).subset <| by rintro y ⟨m, hm, rfl⟩; exact ⟨m, hm, rfl⟩
    obtain ⟨t, ht⟩ := (hF_fin.subset inter_subset_right).isCompact.elim_finite_subcover
      V hVopen (inter_subset_left.trans hVcov)
    refine ⟨insert i₀ t, fun y ⟨m, hmn, hy⟩ ↦ ?_⟩
    subst hy
    by_cases hmN : m < N
    · exact (biUnion_mono (Finset.subset_insert i₀ t) fun _ _ ↦ Subset.rfl)
        (ht ⟨⟨m, hmn, rfl⟩, m, Finset.mem_range.mpr hmN, rfl⟩)
    · exact mem_biUnion (Finset.mem_insert_self i₀ t)
        (hWV (hUN ▸ (mem_iInter₂.mp (hxU m)) N (Nat.le_of_not_lt hmN)))
  let K : ℕ → Set X := fun n ↦ nhdsKer (T n)
  rw [isKFOmegaSet_iff_exists_antitone]
  refine ⟨hA.nonempty, K, fun m n hmn ↦ nhdsKer_mono fun y ⟨k, hkn, hy⟩ ↦ ⟨k, hmn.trans hkn, hy⟩,
    fun n ↦ (hT_compact n).isCompactSaturated_nhdsKer,
    ⟨isClosed_closure, by
      rintro S ⟨n, rfl⟩
      exact ⟨x n, subset_closure (hxA n), subset_nhdsKer ⟨n, le_rfl, rfl⟩⟩⟩,
    fun D hD _ ↦ closure_minimal (fun a haA ↦ by_contra fun haD ↦ ?_) hD.1⟩
  obtain ⟨W, hWℬ, haW, hWD⟩ := hℬbas.mem_nhds_iff.mp (hD.1.isOpen_compl.mem_nhds haD)
  obtain ⟨N, hUN⟩ : W ∈ Set.range U := hUrange ▸ ⟨hWℬ, a, haA, haW⟩
  obtain ⟨y, hyD, hyKN⟩ := hD.2 (K N) (mem_range_self N)
  obtain ⟨_, ⟨m, hmN, rfl⟩, hyxm⟩ := mem_nhdsKer_iff_specializes.mp hyKN
  exact hWD (hyxm.mem_open (hℬbas.isOpen hWℬ) (hUN ▸ (mem_iInter₂.mp (hxU m)) N hmN)) hyD

end SecondCountable

namespace SubsetSelection.Completion

/-- For any $R$-subset system $H$ and any second-countable $T_0$ space $X$, the standard
$H$-completion `H.Completion X` is second-countable. -/
theorem secondCountableTopology {H : SubsetSelection.{u}} (hH : H.IsIrreducible) {X : Type u}
    [TopologicalSpace X] [T0Space X] [SecondCountableTopology X] :
    SecondCountableTopology (H.Completion X) := by
  obtain ⟨ℬ, hℬcnt, _, hℬbas⟩ := exists_countable_basis X
  refine ⟨⟨diamond H '' ℬ, hℬcnt.image _, le_antisymm ?_ ?_⟩⟩
  · rw [le_generateFrom_iff_subset_isOpen]
    rintro _ ⟨U, hU, rfl⟩
    exact isOpen_diamond (hℬbas.isOpen hU)
  · intro S hS
    obtain ⟨U, hU, rfl⟩ := (isOpen_iff_exists_isOpen hH).mp hS
    have hD_eq : diamond H U = ⋃ B ∈ {B ∈ ℬ | B ⊆ U}, diamond H B := by
      ext A
      simp only [mem_diamond_iff, mem_iUnion, mem_ofPred_eq, exists_prop, Set.Nonempty,
        mem_inter_iff]
      exact ⟨fun ⟨x, hxA, hxU⟩ ↦
        let ⟨B, hBℬ, hxB, hBU⟩ := hℬbas.mem_nhds_iff.mp (hU.mem_nhds hxU)
        ⟨B, ⟨hBℬ, hBU⟩, x, hxA, hxB⟩,
        fun ⟨B, ⟨_, hBU⟩, x, hxA, hxB⟩ ↦ ⟨x, hxA, hBU hxB⟩⟩
    rw [hD_eq]
    let _ : TopologicalSpace (H.Completion X) := generateFrom (diamond H '' ℬ)
    exact isOpen_biUnion fun B hB ↦ isOpen_generateFrom_of_mem ⟨B, hB.1, rfl⟩

/-- **First countability of the $\omega$-well-filtered reflection**: for every first-countable
$T_0$ space $X$, the standard $\mathcal{KF}_\omega$-completion
`SubsetSelection.kfOmega.Completion X` ($X^{\omega-w}$) is first-countable. -/
theorem firstCountableTopology_kfOmega {X : Type u} [TopologicalSpace X] [T0Space X]
    [FirstCountableTopology X] : FirstCountableTopology (kfOmega.Completion X) := by
  classical
  let Z := kfOmega.Completion X
  have hZ_hsob : kfOmega.IsHSober Z := isHSober_completion kfOmega isIrreducible_kfOmega X
  let Y : Set Z := {A : Z | (𝓝 A).IsCountablyGenerated}
  have hunit_mem : ∀ x : X, unit kfOmega x ∈ Y := fun x ↦ by
    change (𝓝 (unit kfOmega x)).IsCountablyGenerated
    obtain ⟨B, hBprop, hBbas⟩ := (nhds_basis_opens x).exists_antitone_subbasis
    refine (Filter.HasBasis.isCountablyGenerated (ι := ℕ) (p := fun _ ↦ True)
      (s := fun n ↦ diamond kfOmega (B n)) ⟨fun s ↦ ?_⟩)
    simp only [true_and]
    refine ⟨fun hs ↦ ?_, fun ⟨n, hn⟩ ↦ mem_of_superset ((isOpen_diamond (hBprop n).2).mem_nhds
      ⟨x, subset_closure (mem_singleton x), (hBprop n).1⟩) hn⟩
    obtain ⟨S, hSs, hSopen, hxS⟩ := mem_nhds_iff.mp hs
    obtain ⟨U, hUopen, rfl⟩ := (isOpen_iff_exists_isOpen isIrreducible_kfOmega).mp hSopen
    obtain ⟨n, -, hBnU⟩ :=
      hBbas.toHasBasis.mem_iff.mp (hUopen.mem_nhds (preimage_unit_diamond hUopen ▸ hxS))
    exact ⟨n, Subset.trans (by rintro A ⟨a, haA, haBn⟩; exact ⟨a, haA, hBnU haBn⟩) hSs⟩
  have hY_owf : IsOmegaWellFilteredSpace Y := by
    rw [isOmegaWellFilteredSpace_iff_forall_isKFOmegaSet]
    intro 𝒜 h𝒜
    obtain ⟨A, hA⟩ := hZ_hsob (h𝒜.image continuous_subtypeVal)
    have hA_in_Y : A ∈ Y := by
      change (𝓝 A).IsCountablyGenerated
      obtain ⟨_, K, hKant, _, hAcl⟩ := isKFOmegaSet_iff_exists_antitone.mp h𝒜
      choose x hxcl hxK using fun n : ℕ ↦ hAcl.prop.2 (K n) (mem_range_self n)
      have hx_sp : ∀ n : ℕ, A ⤳ (x n).val := fun n ↦ specializes_iff_mem_closure.mpr <|
        (hA.def ▸ image_closure_subset_closure_image continuous_subtypeVal) ⟨x n, hxcl n, rfl⟩
      choose B hBprop hBbas using fun n : ℕ ↦
        (@nhds_basis_opens Z _ (x n).val).exists_antitone_subbasis (h := (x n).property)
      have h_event : ∀ U : Set Z, IsOpen U → A ∈ U → ∃ N : ℕ, ∀ n ≥ N, (x n).val ∈ U := by
        intro U hU hAU; by_contra! hnot
        have hhit : closure 𝒜 ∩ (Subtype.val ⁻¹' U)ᶜ ∈ hitCloseds (Set.range K) := by
          refine ⟨isClosed_closure.inter (hU.preimage continuous_subtypeVal).isClosed_compl, ?_⟩
          rintro _ ⟨N, rfl⟩; obtain ⟨n, hNn, hnU⟩ := hnot N
          exact ⟨x n, ⟨hxcl n, hnU⟩, hKant hNn (hxK n)⟩
        have heq : closure 𝒜 ∩ (Subtype.val ⁻¹' U)ᶜ = closure 𝒜 :=
          hAcl.eq_of_subset hhit inter_subset_left
        have h𝒜sub : Subtype.val '' 𝒜 ⊆ Uᶜ := by
          rintro z ⟨y, hy𝒜, rfl⟩
          exact (heq.symm.subset (subset_closure hy𝒜)).2
        exact (closure_minimal h𝒜sub hU.isClosed_compl) (hA.def ▸ hA.mem) hAU
      refine (Filter.HasBasis.isCountablyGenerated (ι := ℕ × ℕ) (p := fun _ ↦ True)
        (s := fun p ↦ B p.1 p.2) ⟨fun s ↦ ?_⟩)
      simp only [true_and, Prod.exists]
      refine ⟨fun hs ↦ ?_, fun ⟨n, m, hWs⟩ ↦ mem_of_superset
        ((hBprop n m).2.mem_nhds ((hx_sp n).mem_open (hBprop n m).2 (hBprop n m).1)) hWs⟩
      obtain ⟨U, hUs, hUopen, hAU⟩ := mem_nhds_iff.mp hs
      obtain ⟨N, hN⟩ := h_event U hUopen hAU
      obtain ⟨m, -, hmU⟩ := (hBbas N).toHasBasis.mem_iff.mp (hUopen.mem_nhds (hN N le_rfl))
      exact ⟨N, m, hmU.trans hUs⟩
    refine ⟨⟨A, hA_in_Y⟩, ?_⟩
    rw [isGenericPoint_def, Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image,
      Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image, Set.image_singleton, hA.def]
  have hY_hsob : kfOmega.IsHSober Y := isHSober_kfOmega_iff_isOmegaWellFilteredSpace.mpr hY_owf
  let uY : X → Y := fun x ↦ ⟨unit kfOmega x, hunit_mem x⟩
  let g : Z → Y := lift hY_hsob uY ((continuous_unit kfOmega).subtype_mk hunit_mem)
  have hcomp_id : Subtype.val ∘ g = id :=
    (eq_lift_of_comp_unit isIrreducible_kfOmega hZ_hsob (continuous_unit kfOmega)
      (continuous_subtypeVal.comp (continuous_lift hY_hsob uY _))
      (fun x ↦ congrArg Subtype.val (lift_unit hY_hsob uY _ x))).trans
      (eq_lift_of_comp_unit isIrreducible_kfOmega hZ_hsob (continuous_unit kfOmega)
        continuous_id (fun _ ↦ rfl)).symm
  refine ⟨fun A ↦ ?_⟩
  have hAg : (g A).val = A := congrFun hcomp_id A
  exact hAg ▸ (g A).property

end SubsetSelection.Completion

end TopologicalSpace
