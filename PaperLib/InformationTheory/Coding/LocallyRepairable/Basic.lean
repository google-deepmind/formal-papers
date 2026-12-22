module

public import PaperLib.InformationTheory.Coding.LocallyRepairable.GoodPolynomial

/-!
# Locally Repairable Codes, Singleton-Type Bounds, Block Partitions, and Tamo–Barg Optimality

This module develops the combinatorial and algebraic theory of locally repairable codes (LRCs)
over finite alphabets and arbitrary fields: `r`-recovering sets `IsRecoveringSet`, all-symbol
locality `HasLocality`, extended recovering sets `IsExtendedRecoveringSet`, recoverable coordinate
closure `recoverableClosure` and constant-prefix complement restriction, nonlinear `IsLRC` /
`IsOptimalLRC` and arbitrary-field linear `IsLinearLRC` / `IsOptimalLinearLRC` predicates, the
universal rate and Singleton-type minimum distance bounds, dual-codeword support symmetry and
repair-independent subsets for linear LRCs, the combinatorial block-partition theorem for optimal
nonlinear `(n, M * r, r)`-LRCs (`2 ≤ M`), MDS codes as optimal `(n, k, k)`-LRCs, optimal LRC
attainment for weighted Tamo–Barg evaluation codes, and concrete `ZMod 7` witnesses.

## Main declarations

* `InformationTheory.IsRecoveringSet`, `InformationTheory.HasLocality`,
  `InformationTheory.IsExtendedRecoveringSet`: `r`-recovering sets, recovery-function
  characterization, all-symbol locality `r`, and extended recovering sets.
* `InformationTheory.recoverableClosure`, `InformationTheory.subset_recoverableClosure`,
  `InformationTheory.mem_recoverableClosure_of_isRecoveringSet`,
  `InformationTheory.injOn_restrict_compl_recoverableClosure`,
  `InformationTheory.natCard_image_restrict_compl_recoverableClosure`,
  `InformationTheory.hammingMinDist_image_restrict_compl_recoverableClosure`,
  `InformationTheory.HasLocality.image_restrict_compl_recoverableClosure`: recoverable coordinate
  closure and bijectivity, distance preservation, and locality preservation under constant-prefix
  restriction.
* `InformationTheory.nat_ceil_rat_div_eq`, `InformationTheory.IsLRC`,
  `InformationTheory.IsOptimalLRC`, `InformationTheory.IsLinearLRC`,
  `InformationTheory.IsOptimalLinearLRC`, `InformationTheory.isLRC_coe_linearCode_iff`,
  `InformationTheory.isOptimalLRC_coe_linearCode_iff`: rational-ceiling arithmetic bridge and
  nonlinear / linear LRC and optimal LRC predicates.
* `InformationTheory.HasLocality.mul_succ_le_card_mul`, `InformationTheory.HasLocality.rate_le`,
  `InformationTheory.HasLocality.add_ceil_div_le_card`,
  `InformationTheory.HasLocality.hammingMinDist_le`,
  `InformationTheory.HasLocality.mul_succ_le_card_mul_of_linearCode`,
  `InformationTheory.HasLocality.rate_le_of_linearCode`,
  `InformationTheory.HasLocality.add_ceil_div_le_card_of_linearCode`,
  `InformationTheory.HasLocality.hammingMinDist_le_of_linearCode`: universal rate and Singleton-type
  minimum distance bounds in both nonlinear and arbitrary-field linear settings.
* `InformationTheory.IsRecoveringSet.exists_mem_euclideanDual_erase_isRecoveringSet`,
  `InformationTheory.HasLocality.exists_subset_disjoint_recoveringSet_of_linearCode`: dual-codeword
  support symmetry and repair-independent subsets of size `⌈#A / (r + 1)⌉₊` for linear codes.
* `InformationTheory.HasLocality.card_recoveringSet_eq_of_hammingMinDist_eq_mul`,
  `InformationTheory.HasLocality.disjoint_insert_recoveringSet_of_hammingMinDist_eq_mul`,
  `InformationTheory.HasLocality.insert_recoveringSet_eq_of_mem_of_hammingMinDist_eq_mul`,
  `InformationTheory.HasLocality.add_one_dvd_card_of_hammingMinDist_eq_mul`,
  `InformationTheory.IsOptimalLRC.exists_subset_disjoint_recoveringSet_of_mul`: combinatorial
  block-partition and repair-independent subset theorems for optimal nonlinear `(n, M * r, r)`-LRCs
  (`2 ≤ M`).
* `InformationTheory.isOptimalLRC_of_hammingMinDist_eq_mds`,
  `InformationTheory.isOptimalLinearLRC_of_isMDS`,
  `InformationTheory.hasLocality_tamoBargCode`, `InformationTheory.hammingMinDist_tamoBargCode`,
  `InformationTheory.isOptimalLinearLRC_tamoBargCode`,
  `InformationTheory.isOptimalLRC_tamoBargCode`,
  `InformationTheory.isOptimalLinearLRC_tamoBargCode_zmod_seven`,
  `InformationTheory.not_hasLocality_singleParityCheckCode_fin_four`: MDS optimality, Tamo–Barg
  optimal LRC attainment, and concrete positive and negative / sharpness witnesses.

## References

* Xiangliang Kong, *Locally repairable convertible codes with optimal access costs*,
  arXiv:2308.06802 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Polynomial TauCeti

namespace InformationTheory

/-! ### Recovering sets, all-symbol locality, and extended recovering sets -/

section Locality

/-- A finite coordinate set `I : Finset ι` is an **`r`-recovering set** for coordinate `i : ι` in a
code `C : Set (ι → α)` if `i ∉ I`, `I.card ≤ r`, and any two codewords in `C` agreeing on `I`
also agree at `i`. -/
def IsRecoveringSet {ι α : Type*} (C : Set (ι → α)) (r : ℕ) (i : ι) (I : Finset ι) : Prop :=
  i ∉ I ∧ I.card ≤ r ∧ ∀ c₁ ∈ C, ∀ c₂ ∈ C, (∀ j ∈ I, c₁ j = c₂ j) → c₁ i = c₂ i

/-- Defining conjunction for `IsRecoveringSet`. -/
theorem isRecoveringSet_def {ι α : Type*} (C : Set (ι → α)) (r : ℕ) (i : ι) (I : Finset ι) :
    IsRecoveringSet C r i I ↔
      i ∉ I ∧ I.card ≤ r ∧ ∀ c₁ ∈ C, ∀ c₂ ∈ C, (∀ j ∈ I, c₁ j = c₂ j) → c₁ i = c₂ i := Iff.rfl

@[simp, grind =]
theorem isRecoveringSet_iff {ι α : Type*} {C : Set (ι → α)} {r : ℕ} {i : ι} {I : Finset ι} :
    IsRecoveringSet C r i I ↔
      i ∉ I ∧ I.card ≤ r ∧ ∀ c₁ ∈ C, ∀ c₂ ∈ C, (∀ j ∈ I, c₁ j = c₂ j) → c₁ i = c₂ i := Iff.rfl

/-- Over a nonempty alphabet `α`, `IsRecoveringSet C r i I` is equivalent to `i ∉ I`, `I.card ≤ r`,
and the existence of a recovery function `φ : (I → α) → α` reconstructing `c i` from `c|_I` for all
`c ∈ C`. -/
theorem isRecoveringSet_iff_exists_recoveryFun {ι α : Type*} [Nonempty α]
    {C : Set (ι → α)} {r : ℕ} {i : ι} {I : Finset ι} :
    IsRecoveringSet C r i I ↔
      i ∉ I ∧ I.card ≤ r ∧ ∃ φ : (I → α) → α, ∀ c ∈ C, c i = φ (fun j ↦ c j.val) := by
  classical
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun hdet ↦ ?_, ?_⟩
  · let a₀ : α := Classical.arbitrary α
    refine ⟨fun u ↦ if h : ∃ c ∈ C, (fun j : I ↦ c j.val) =
        u then h.choose i else a₀, fun c hc ↦ ?_⟩
    have hex : ∃ c' ∈ C, (fun j : I ↦ c' j.val) = fun j : I ↦ c j.val := ⟨c, hc, rfl⟩
    simp only [hex, ↓reduceDIte]
    obtain ⟨hc', heq⟩ := hex.choose_spec
    exact hdet c hc hex.choose hc' fun j hj ↦ (congrFun heq ⟨j, hj⟩).symm
  · rintro ⟨φ, hφ⟩ c₁ hc₁ c₂ hc₂ heq
    rw [hφ c₁ hc₁, hφ c₂ hc₂]; exact congrArg φ (funext fun j ↦ heq j.val j.property)

namespace IsRecoveringSet

/-- The target coordinate `i` never belongs to an `r`-recovering set `I` for `i`. -/
theorem notMem {ι α : Type*} {C : Set (ι → α)} {r : ℕ} {i : ι} {I : Finset ι}
    (h : IsRecoveringSet C r i I) : i ∉ I := h.1

/-- An `r`-recovering set has cardinality at most `r`. -/
theorem card_le {ι α : Type*} {C : Set (ι → α)} {r : ℕ} {i : ι} {I : Finset ι}
    (h : IsRecoveringSet C r i I) : I.card ≤ r := h.2.1

/-- Codewords in `C` agreeing on an `r`-recovering set `I` for `i` agree at `i`. -/
theorem eq_of_eq_on {ι α : Type*} {C : Set (ι → α)} {r : ℕ} {i : ι} {I : Finset ι}
    (h : IsRecoveringSet C r i I) {c₁ c₂ : ι → α} (hc₁ : c₁ ∈ C) (hc₂ : c₂ ∈ C)
    (heq : ∀ j ∈ I, c₁ j = c₂ j) : c₁ i = c₂ i := h.2.2 c₁ hc₁ c₂ hc₂ heq

/-- Enlarging the locality bound `r ≤ r'` preserves `IsRecoveringSet`. -/
theorem mono_right {ι α : Type*} {C : Set (ι → α)} {r r' : ℕ} {i : ι} {I : Finset ι}
    (h : IsRecoveringSet C r i I) (hr : r ≤ r') : IsRecoveringSet C r' i I :=
  ⟨h.1, h.2.1.trans hr, h.2.2⟩

/-- Passing to a subcode `C' ⊆ C` preserves `IsRecoveringSet`. -/
theorem anti_left {ι α : Type*} {C C' : Set (ι → α)} {r : ℕ} {i : ι} {I : Finset ι}
    (h : IsRecoveringSet C r i I) (hsub : C' ⊆ C) : IsRecoveringSet C' r i I :=
  ⟨h.1, h.2.1, fun c₁ hc₁ c₂ hc₂ heq ↦ h.2.2 c₁ (hsub hc₁) c₂ (hsub hc₂) heq⟩

/-- Transporting a code along coordinate and alphabet equivalences preserves `IsRecoveringSet`. -/
theorem map_equiv {ι ι' α α' : Type*} {C : Set (ι → α)} {r : ℕ} {i : ι} {I : Finset ι}
    (h : IsRecoveringSet C r i I) (eι : ι ≃ ι') (eα : α ≃ α') :
    IsRecoveringSet (Equiv.arrowCongr eι eα '' C) r (eι i) (I.map eι.toEmbedding) := by
  refine ⟨by simp [h.notMem], by simpa using h.card_le, ?_⟩
  rintro _ ⟨c₁, hc₁, rfl⟩ _ ⟨c₂, hc₂, rfl⟩ heq
  simp only [Equiv.arrowCongr_apply, Function.comp_apply, Equiv.symm_apply_apply,
    EmbeddingLike.apply_eq_iff_eq]
  refine h.eq_of_eq_on hc₁ hc₂ fun j hj ↦ ?_
  simpa only [Equiv.arrowCongr_apply, Function.comp_apply, Equiv.symm_apply_apply,
    EmbeddingLike.apply_eq_iff_eq] using heq (eι j) (Finset.mem_map.mpr ⟨j, hj, rfl⟩)

end IsRecoveringSet

/-- Equivalence transfer characterization for `IsRecoveringSet` along `Equiv.arrowCongr`. -/
theorem isRecoveringSet_arrowCongr_iff {ι ι' α α' : Type*} {C : Set (ι → α)} {r : ℕ}
    {i : ι} {I : Finset ι} (eι : ι ≃ ι') (eα : α ≃ α') :
    IsRecoveringSet (Equiv.arrowCongr eι eα '' C) r (eι i) (I.map eι.toEmbedding) ↔
      IsRecoveringSet C r i I := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map_equiv eι eα⟩
  have h' := h.map_equiv eι.symm eα.symm
  have himg : Equiv.arrowCongr eι.symm eα.symm '' (Equiv.arrowCongr eι eα '' C) = C := by
    rw [← Equiv.arrowCongr_symm]; exact (Equiv.arrowCongr eι eα).symm_image_image C
  have hmap : (I.map eι.toEmbedding).map eι.symm.toEmbedding = I := by ext j; simp
  simpa only [himg, hmap, Equiv.symm_apply_apply] using h'

/-- A code `C : Set (ι → α)` has **(all-symbol) locality `r`** if every coordinate `i : ι` admits at
least one finite `r`-recovering set `I : Finset ι` in `C`. -/
def HasLocality {ι α : Type*} (C : Set (ι → α)) (r : ℕ) : Prop :=
  ∀ i : ι, ∃ I : Finset ι, IsRecoveringSet C r i I

/-- Defining universal quantifier for `HasLocality`. -/
theorem hasLocality_def {ι α : Type*} (C : Set (ι → α)) (r : ℕ) :
    HasLocality C r ↔ ∀ i : ι, ∃ I : Finset ι, IsRecoveringSet C r i I := Iff.rfl

namespace HasLocality

/-- Monotonicity of `HasLocality` in the locality parameter `r ≤ r'`. -/
theorem mono {ι α : Type*} {C : Set (ι → α)} {r r' : ℕ} (h : HasLocality C r) (hr : r ≤ r') :
    HasLocality C r' := fun i ↦ let ⟨I, hI⟩ := h i; ⟨I, hI.mono_right hr⟩

/-- Passing to a subcode `C' ⊆ C` preserves `HasLocality`. -/
theorem anti_set {ι α : Type*} {C C' : Set (ι → α)} {r : ℕ} (h : HasLocality C r)
    (hsub : C' ⊆ C) : HasLocality C' r := fun i ↦ let ⟨I, hI⟩ := h i; ⟨I, hI.anti_left hsub⟩

/-- Transporting a code along coordinate and alphabet equivalences preserves `HasLocality`. -/
theorem map_equiv {ι ι' α α' : Type*} {C : Set (ι → α)} {r : ℕ} (h : HasLocality C r)
    (eι : ι ≃ ι') (eα : α ≃ α') : HasLocality (Equiv.arrowCongr eι eα '' C) r := fun i' ↦
  let ⟨I, hI⟩ := h (eι.symm i')
  ⟨I.map eι.toEmbedding, by simpa only [Equiv.apply_symm_apply] using hI.map_equiv eι eα⟩

end HasLocality

@[simp]
theorem hasLocality_arrowCongr_iff {ι ι' α α' : Type*} {C : Set (ι → α)} {r : ℕ}
    (eι : ι ≃ ι') (eα : α ≃ α') :
    HasLocality (Equiv.arrowCongr eι eα '' C) r ↔ HasLocality C r := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map_equiv eι eα⟩
  have h' := h.map_equiv eι.symm eα.symm
  have himg : Equiv.arrowCongr eι.symm eα.symm '' (Equiv.arrowCongr eι eα '' C) = C := by
    rw [← Equiv.arrowCongr_symm]; exact (Equiv.arrowCongr eι eα).symm_image_image C
  rwa [himg] at h'

/-- A finite coordinate set `R : Finset ι` is an **extended `r`-recovering set** for `i : ι` in `C`
if `i ∈ R` and `R.erase i` is an `r`-recovering set for `i` in `C`. -/
def IsExtendedRecoveringSet {ι α : Type*} [DecidableEq ι] (C : Set (ι → α)) (r : ℕ) (i : ι)
    (R : Finset ι) : Prop := i ∈ R ∧ IsRecoveringSet C r i (R.erase i)

/-- Defining conjunction for `IsExtendedRecoveringSet`. -/
theorem isExtendedRecoveringSet_def {ι α : Type*} [DecidableEq ι] (C : Set (ι → α)) (r : ℕ)
    (i : ι) (R : Finset ι) :
    IsExtendedRecoveringSet C r i R ↔ i ∈ R ∧ IsRecoveringSet C r i (R.erase i) := Iff.rfl

@[simp, grind =]
theorem isExtendedRecoveringSet_iff {ι α : Type*} [DecidableEq ι] {C : Set (ι → α)} {r : ℕ}
    {i : ι} {R : Finset ι} :
    IsExtendedRecoveringSet C r i R ↔ i ∈ R ∧ IsRecoveringSet C r i (R.erase i) := Iff.rfl

namespace IsExtendedRecoveringSet

/-- The target coordinate `i` belongs to any extended `r`-recovering set `R` for `i`. -/
theorem mem {ι α : Type*} [DecidableEq ι] {C : Set (ι → α)} {r : ℕ} {i : ι} {R : Finset ι}
    (h : IsExtendedRecoveringSet C r i R) : i ∈ R := h.1

/-- Erasing `i` from an extended `r`-recovering set `R` yields an `r`-recovering set for `i`. -/
theorem isRecoveringSet_erase {ι α : Type*} [DecidableEq ι] {C : Set (ι → α)} {r : ℕ} {i : ι}
    {R : Finset ι} (h : IsExtendedRecoveringSet C r i R) : IsRecoveringSet C r i (R.erase i) := h.2

/-- Every extended `r`-recovering set has cardinality at most `r + 1`. -/
theorem card_le_succ {ι α : Type*} [DecidableEq ι] {C : Set (ι → α)} {r : ℕ} {i : ι}
    {R : Finset ι} (h : IsExtendedRecoveringSet C r i R) : R.card ≤ r + 1 := by
  have herase := h.2.card_le; have hcard := Finset.card_erase_add_one h.1; omega

end IsExtendedRecoveringSet

end Locality

/-! ### Recoverable coordinate closure and constant-prefix restriction -/

section RecoverableClosure

/-- The **recoverable coordinate closure** `recoverableClosure C S₀` of `S₀ : Set ι` with respect
to `C : Set (ι → α)` is the set of coordinates uniquely determined on `C` by restriction to `S₀`. -/
def recoverableClosure {ι α : Type*} (C : Set (ι → α)) (S₀ : Set ι) : Set ι :=
  {i : ι | ∀ c₁ ∈ C, ∀ c₂ ∈ C, (∀ j ∈ S₀, c₁ j = c₂ j) → c₁ i = c₂ i}

/-- Explicit set-builder formula for `recoverableClosure`. -/
theorem recoverableClosure_def {ι α : Type*} (C : Set (ι → α)) (S₀ : Set ι) :
    recoverableClosure C S₀ =
      {i : ι | ∀ c₁ ∈ C, ∀ c₂ ∈ C, (∀ j ∈ S₀, c₁ j = c₂ j) → c₁ i = c₂ i} := (rfl)

@[simp, grind =]
theorem mem_recoverableClosure {ι α : Type*} {C : Set (ι → α)} {S₀ : Set ι} {i : ι} :
    i ∈ recoverableClosure C S₀ ↔
      ∀ c₁ ∈ C, ∀ c₂ ∈ C, (∀ j ∈ S₀, c₁ j = c₂ j) → c₁ i = c₂ i := Iff.rfl

/-- Every coordinate in `S₀` belongs to `recoverableClosure C S₀`. -/
theorem subset_recoverableClosure {ι α : Type*} (C : Set (ι → α)) (S₀ : Set ι) :
    S₀ ⊆ recoverableClosure C S₀ := fun i hi _ _ _ _ heq ↦ heq i hi

/-- Monotonicity of `recoverableClosure` in the seed set `S₀`. -/
theorem recoverableClosure_mono {ι α : Type*} {C : Set (ι → α)} {S₀ S₁ : Set ι} (h : S₀ ⊆ S₁) :
    recoverableClosure C S₀ ⊆ recoverableClosure C S₁ :=
  fun _ hi c₁ hc₁ c₂ hc₂ heq ↦ hi c₁ hc₁ c₂ hc₂ fun j hj ↦ heq j (h hj)

@[simp]
theorem recoverableClosure_idem {ι α : Type*} (C : Set (ι → α)) (S₀ : Set ι) :
    recoverableClosure C (recoverableClosure C S₀) = recoverableClosure C S₀ :=
  Set.Subset.antisymm
    (fun _ hi c₁ hc₁ c₂ hc₂ heq ↦ hi c₁ hc₁ c₂ hc₂ fun _ hj ↦ hj c₁ hc₁ c₂ hc₂ heq)
    (subset_recoverableClosure C _)

/-- **Repair propagation into `recoverableClosure`**: if `IsRecoveringSet C r i I` and
`(I : Set ι) ⊆ recoverableClosure C S₀`, then `i ∈ recoverableClosure C S₀`. -/
theorem mem_recoverableClosure_of_isRecoveringSet {ι α : Type*} {C : Set (ι → α)} {S₀ : Set ι}
    {r : ℕ} {i : ι} {I : Finset ι} (hI : IsRecoveringSet C r i I)
    (hsub : (I : Set ι) ⊆ recoverableClosure C S₀) : i ∈ recoverableClosure C S₀ :=
  fun _ hc₁ _ hc₂ heq ↦ hI.eq_of_eq_on hc₁ hc₂ fun _ hj ↦ hsub hj _ hc₁ _ hc₂ heq

/-- If `C` is constant on `S₀`, then `C` is constant on `recoverableClosure C S₀`. -/
theorem eq_on_recoverableClosure_of_eq_on {ι α : Type*} {C : Set (ι → α)} {S₀ : Set ι}
    (hconst : ∀ c₁ ∈ C, ∀ c₂ ∈ C, ∀ j ∈ S₀, c₁ j = c₂ j) {c₁ c₂ : ι → α}
    (hc₁ : c₁ ∈ C) (hc₂ : c₂ ∈ C) {i : ι} (hi : i ∈ recoverableClosure C S₀) : c₁ i = c₂ i :=
  hi c₁ hc₁ c₂ hc₂ (hconst c₁ hc₁ c₂ hc₂)

/-- When `C` is constant on `S₀`, restricting codewords to `(recoverableClosure C S₀)ᶜ` is
injective on `C`. -/
theorem injOn_restrict_compl_recoverableClosure {ι α : Type*} {C : Set (ι → α)} {S₀ : Set ι}
    (hconst : ∀ c₁ ∈ C, ∀ c₂ ∈ C, ∀ j ∈ S₀, c₁ j = c₂ j) :
    Set.InjOn (recoverableClosure C S₀)ᶜ.domRestrict C := by
  intro c₁ hc₁ c₂ hc₂ heq; ext i
  by_cases hi : i ∈ recoverableClosure C S₀
  · exact eq_on_recoverableClosure_of_eq_on hconst hc₁ hc₂ hi
  · exact congrFun heq ⟨i, hi⟩

/-- When `C` is constant on `S₀`, restricting `C` to `(recoverableClosure C S₀)ᶜ` preserves
`Nat.card`. -/
theorem natCard_image_restrict_compl_recoverableClosure {ι α : Type*} {C : Set (ι → α)}
    {S₀ : Set ι} (hconst : ∀ c₁ ∈ C, ∀ c₂ ∈ C, ∀ j ∈ S₀, c₁ j = c₂ j) :
    Nat.card ((recoverableClosure C S₀)ᶜ.domRestrict '' C) = Nat.card C :=
  Nat.card_image_of_injOn (injOn_restrict_compl_recoverableClosure hconst)

/-- When `C` is constant on `S₀`, restricting codewords to `(recoverableClosure C S₀)ᶜ` preserves
pairwise Hamming distances on `C`. -/
theorem hammingDist_restrict_compl_recoverableClosure {ι α : Type*} [Fintype ι] [DecidableEq α]
    {C : Set (ι → α)} {S₀ : Set ι}
    (hconst : ∀ c₁ ∈ C, ∀ c₂ ∈ C, ∀ j ∈ S₀, c₁ j = c₂ j)
    [DecidablePred (· ∈ recoverableClosure C S₀)] {c₁ c₂ : ι → α}
    (hc₁ : c₁ ∈ C) (hc₂ : c₂ ∈ C) :
    hammingDist ((recoverableClosure C S₀)ᶜ.domRestrict c₁)
      ((recoverableClosure C S₀)ᶜ.domRestrict c₂) = hammingDist c₁ c₂ := by
  classical
  let N := recoverableClosure C S₀
  rw [hammingDist, hammingDist]
  refine Finset.card_bij (fun j _ ↦ j.val) (fun j hj ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun i hi ↦ ?_)
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ j.val, (Finset.mem_filter.mp hj).2⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have hiN : i ∈ Nᶜ := fun hmem ↦ hi (eq_on_recoverableClosure_of_eq_on hconst hc₁ hc₂ hmem)
    exact ⟨⟨i, hiN⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩

/-- When `C` is constant on `S₀`, restricting `C` to `(recoverableClosure C S₀)ᶜ` preserves
`Set.hammingMinDist`. -/
theorem hammingMinDist_image_restrict_compl_recoverableClosure {ι α : Type*} [Fintype ι]
    [DecidableEq α] {C : Set (ι → α)} {S₀ : Set ι}
    (hconst : ∀ c₁ ∈ C, ∀ c₂ ∈ C, ∀ j ∈ S₀, c₁ j = c₂ j)
    [DecidablePred (· ∈ recoverableClosure C S₀)] :
    ((recoverableClosure C S₀)ᶜ.domRestrict '' C).hammingMinDist = C.hammingMinDist :=
  Set.hammingMinDist_image _ fun _ hc₁ _ hc₂ _ ↦
    hammingDist_restrict_compl_recoverableClosure hconst hc₁ hc₂

/-- When `C` is constant on `S₀`, restricting `C` to `(recoverableClosure C S₀)ᶜ` preserves
`HasLocality` for every `r : ℕ`. -/
theorem HasLocality.image_restrict_compl_recoverableClosure {ι α : Type*} {C : Set (ι → α)}
    {S₀ : Set ι} {r : ℕ} (hloc : HasLocality C r)
    (hconst : ∀ c₁ ∈ C, ∀ c₂ ∈ C, ∀ j ∈ S₀, c₁ j = c₂ j) :
    HasLocality ((recoverableClosure C S₀)ᶜ.domRestrict '' C) r := by
  classical
  let N := recoverableClosure C S₀
  intro i; obtain ⟨I, hI⟩ := hloc i.val
  have hcard_sub : (I.subtype (· ∈ Nᶜ)).card ≤ I.card :=
    Finset.card_le_card_of_injOn Subtype.val (fun _ hx ↦ Finset.mem_subtype.mp hx)
      (fun _ _ _ _ h ↦ Subtype.ext h)
  refine ⟨I.subtype (· ∈ Nᶜ), by simp [hI.notMem], hcard_sub.trans hI.card_le, ?_⟩
  rintro _ ⟨c₁, hc₁, rfl⟩ _ ⟨c₂, hc₂, rfl⟩ heq
  refine hI.eq_of_eq_on hc₁ hc₂ fun j hj ↦ ?_
  by_cases hjN : j ∈ N
  · exact eq_on_recoverableClosure_of_eq_on hconst hc₁ hc₂ hjN
  · exact heq ⟨j, hjN⟩ (Finset.mem_subtype.mpr hj)

end RecoverableClosure

/-! ### Ceiling arithmetic and LRC / optimal LRC predicates -/

section LRCPredicates

/-- For `1 ≤ r`, the rational ceiling `⌈(k : ℚ) / r⌉₊` equals `(k + r - 1) / r`. -/
theorem nat_ceil_rat_div_eq {k r : ℕ} (hr : 1 ≤ r) : ⌈(k : ℚ) / r⌉₊ = (k + r - 1) / r := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [Nat.div_eq_of_lt (show r - 1 < r by omega)]
  · have hr_pos : (0 : ℚ) < r := by positivity
    have hq_eq : (k + r - 1) / r = (k - 1) / r + 1 := by
      have hadd : k + r - 1 = (k - 1) + 1 * r := by omega
      rw [hadd, Nat.add_mul_div_right _ _ (by omega)]
    rw [hq_eq, Nat.ceil_eq_iff (Nat.succ_ne_zero _)]
    have hdiv : ((k - 1) / r) * r + (k - 1) % r = k - 1 := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod (k - 1) r
    have hmod : (k - 1) % r < r := Nat.mod_lt _ (by omega)
    constructor
    · rw [Nat.succ_sub_one, lt_div_iff₀ hr_pos]
      exact_mod_cast (show ((k - 1) / r) * r < k by omega)
    · rw [div_le_iff₀ hr_pos]
      have hmul : ((k - 1) / r + 1) * r = ((k - 1) / r) * r + r := Nat.add_one_mul _ _
      exact_mod_cast (show k ≤ ((k - 1) / r + 1) * r by omega)

private lemma nat_ceil_mul_div_cancel_right {M r : ℕ} (hr : 1 ≤ r) :
    ⌈((M * r : ℕ) : ℚ) / r⌉₊ = M := by
  have hr0 : (r : ℚ) ≠ 0 := by positivity
  push_cast; rw [mul_div_cancel_right₀ _ hr0, Nat.ceil_natCast]

/-- A finite-alphabet code `C : Set (ι → α)` is an **`(n, k, r)`-locally repairable code**
(`IsLRC`, where `n = Fintype.card ι`) if `1 ≤ r ≤ k ≤ Fintype.card ι`,
`Nat.card C = (Fintype.card α) ^ k`, and `HasLocality C r`. -/
def IsLRC {ι α : Type*} [Fintype ι] [Fintype α] (C : Set (ι → α)) (k r : ℕ) : Prop :=
  1 ≤ r ∧ r ≤ k ∧ k ≤ Fintype.card ι ∧ Nat.card C = (Fintype.card α) ^ k ∧ HasLocality C r

/-- Defining conjunction for `IsLRC`. -/
theorem isLRC_def {ι α : Type*} [Fintype ι] [Fintype α] (C : Set (ι → α)) (k r : ℕ) :
    IsLRC C k r ↔
      1 ≤ r ∧ r ≤ k ∧ k ≤ Fintype.card ι ∧ Nat.card C = (Fintype.card α) ^ k ∧ HasLocality C r :=
  Iff.rfl

@[grind =]
theorem isLRC_iff {ι α : Type*} [Fintype ι] [Fintype α] {C : Set (ι → α)} {k r : ℕ} :
    IsLRC C k r ↔
      1 ≤ r ∧ r ≤ k ∧ k ≤ Fintype.card ι ∧ Nat.card C = (Fintype.card α) ^ k ∧ HasLocality C r :=
  Iff.rfl

/-- A finite-alphabet code `C : Set (ι → α)` is an **optimal `(n, k, r)`-LRC** (`IsOptimalLRC`) if
`IsLRC C k r` holds and `C.hammingMinDist = Fintype.card ι - k - ⌈(k : ℚ) / r⌉₊ + 2`. -/
def IsOptimalLRC {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α] (C : Set (ι → α))
    (k r : ℕ) : Prop :=
  IsLRC C k r ∧ C.hammingMinDist = Fintype.card ι - k - ⌈(k : ℚ) / r⌉₊ + 2

/-- Defining conjunction for `IsOptimalLRC`. -/
theorem isOptimalLRC_def {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α]
    (C : Set (ι → α)) (k r : ℕ) :
    IsOptimalLRC C k r ↔
      IsLRC C k r ∧ C.hammingMinDist = Fintype.card ι - k - ⌈(k : ℚ) / r⌉₊ + 2 := Iff.rfl

@[grind =]
theorem isOptimalLRC_iff {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α]
    {C : Set (ι → α)} {k r : ℕ} :
    IsOptimalLRC C k r ↔
      IsLRC C k r ∧ C.hammingMinDist = Fintype.card ι - k - ⌈(k : ℚ) / r⌉₊ + 2 := Iff.rfl

/-- Over an arbitrary field `F`, a linear code `C : LinearCode F ι` is a **linear `[n, k, r]`-LRC**
(`IsLinearLRC`, where `n = Fintype.card ι`) if `1 ≤ r ≤ k ≤ Fintype.card ι`,
`Module.finrank F C = k`, and `HasLocality (C : Set (ι → F)) r`. -/
def IsLinearLRC {F ι : Type*} [Field F] [Fintype ι] (C : LinearCode F ι) (k r : ℕ) : Prop :=
  1 ≤ r ∧ r ≤ k ∧ k ≤ Fintype.card ι ∧ Module.finrank F C = k ∧ HasLocality (C : Set (ι → F)) r

/-- Defining conjunction for `IsLinearLRC`. -/
theorem isLinearLRC_def {F ι : Type*} [Field F] [Fintype ι] (C : LinearCode F ι) (k r : ℕ) :
    IsLinearLRC C k r ↔ 1 ≤ r ∧ r ≤ k ∧ k ≤ Fintype.card ι ∧ Module.finrank F C = k ∧
      HasLocality (C : Set (ι → F)) r := Iff.rfl

@[grind =]
theorem isLinearLRC_iff {F ι : Type*} [Field F] [Fintype ι] {C : LinearCode F ι} {k r : ℕ} :
    IsLinearLRC C k r ↔ 1 ≤ r ∧ r ≤ k ∧ k ≤ Fintype.card ι ∧ Module.finrank F C = k ∧
      HasLocality (C : Set (ι → F)) r := Iff.rfl

/-- Over an arbitrary field `F`, `C : LinearCode F ι` is an **optimal linear `[n, k, r]`-LRC**
(`IsOptimalLinearLRC`) if `IsLinearLRC C k r` holds and
`(C : Set (ι → F)).hammingMinDist = Fintype.card ι - k - ⌈(k : ℚ) / r⌉₊ + 2`. -/
def IsOptimalLinearLRC {F ι : Type*} [Field F] [DecidableEq F] [Fintype ι] (C : LinearCode F ι)
    (k r : ℕ) : Prop :=
  IsLinearLRC C k r ∧ (C : Set (ι → F)).hammingMinDist = Fintype.card ι - k - ⌈(k : ℚ) / r⌉₊ + 2

/-- Defining conjunction for `IsOptimalLinearLRC`. -/
theorem isOptimalLinearLRC_def {F ι : Type*} [Field F] [DecidableEq F] [Fintype ι]
    (C : LinearCode F ι) (k r : ℕ) :
    IsOptimalLinearLRC C k r ↔ IsLinearLRC C k r ∧
      (C : Set (ι → F)).hammingMinDist = Fintype.card ι - k - ⌈(k : ℚ) / r⌉₊ + 2 := Iff.rfl

@[grind =]
theorem isOptimalLinearLRC_iff {F ι : Type*} [Field F] [DecidableEq F] [Fintype ι]
    {C : LinearCode F ι} {k r : ℕ} :
    IsOptimalLinearLRC C k r ↔ IsLinearLRC C k r ∧
      (C : Set (ι → F)).hammingMinDist = Fintype.card ι - k - ⌈(k : ℚ) / r⌉₊ + 2 := Iff.rfl

@[simp, grind =]
theorem isLRC_coe_linearCode_iff {F ι : Type*} [Field F] [Fintype F] [Fintype ι]
    {C : LinearCode F ι} {k r : ℕ} :
    IsLRC (C : Set (ι → F)) k r ↔ IsLinearLRC C k r := by
  classical
  rw [isLRC_def, isLinearLRC_def]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_left fun _ ↦ ?_
  have hcard : Nat.card (C : Set (ι → F)) = (Fintype.card F) ^ Module.finrank F C := by
    change Nat.card C = (Fintype.card F) ^ Module.finrank F C
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := F) (V := C)]
  rw [hcard, Nat.pow_right_inj Fintype.one_lt_card]

@[simp, grind =]
theorem isOptimalLRC_coe_linearCode_iff {F ι : Type*} [Field F] [DecidableEq F] [Fintype F]
    [Fintype ι] {C : LinearCode F ι} {k r : ℕ} :
    IsOptimalLRC (C : Set (ι → F)) k r ↔ IsOptimalLinearLRC C k r := by
  rw [isOptimalLRC_def, isOptimalLinearLRC_def, isLRC_coe_linearCode_iff]

end LRCPredicates

/-! ### Universal rate and Singleton-type minimum distance bounds -/

section SingletonTypeBounds

private lemma exists_notMem_of_ne_univ {ι : Type*} [Fintype ι] {S : Finset ι}
    (hS : S ≠ Finset.univ) : ∃ v : ι, v ∉ S := by
  by_contra hall
  push Not at hall
  exact hS (Finset.eq_univ_iff_forall.mpr hall)

private structure IsRepairShell {ι α : Type*} (C : Set (ι → α)) (S U : Finset ι)
    (j : ℕ) : Prop where
  subset : U ⊆ S
  card_eq : S.card = U.card + j
  eq_on_of_eq_on : ∀ c₁ ∈ C, ∀ c₂ ∈ C, (∀ u ∈ U, c₁ u = c₂ u) → ∀ s ∈ S, c₁ s = c₂ s

private lemma isRepairShell_empty {ι α : Type*} (C : Set (ι → α)) : IsRepairShell C ∅ ∅ 0 :=
  ⟨Finset.Subset.refl _, rfl, fun _ _ _ _ _ _ hs ↦ absurd hs (Finset.notMem_empty _)⟩

private lemma IsRepairShell.step {ι α : Type*} [DecidableEq ι] {C : Set (ι → α)}
    {S U : Finset ι} {j r : ℕ} (hshell : IsRepairShell C S U j) {v : ι} (hv : v ∉ S)
    {I : Finset ι} (hI : IsRecoveringSet C r v I) :
    IsRepairShell C (insert v (S ∪ I)) (U ∪ (I \ S)) (j + 1) ∧
      (U ∪ (I \ S)).card = U.card + (I \ S).card ∧ S.card < (insert v (S ∪ I)).card := by
  have hdisj_U : Disjoint U (I \ S) :=
    Finset.disjoint_left.mpr fun _ hxU hxI ↦ (Finset.mem_sdiff.mp hxI).2 (hshell.subset hxU)
  have hcard_U' : (U ∪ (I \ S)).card = U.card + (I \ S).card :=
    Finset.card_union_of_disjoint hdisj_U
  have hcard_SI : (S ∪ I).card = S.card + (I \ S).card := by
    rw [← Finset.union_sdiff_self_eq_union, Finset.card_union_of_disjoint Finset.disjoint_sdiff]
  have hv_not_SI : v ∉ S ∪ I := by simp [hv, hI.notMem]
  have hcard_ins : (insert v (S ∪ I)).card = S.card + (I \ S).card + 1 := by
    rw [Finset.card_insert_of_notMem hv_not_SI, hcard_SI]
  have hcard_S' : (insert v (S ∪ I)).card = (U ∪ (I \ S)).card + (j + 1) := by
    rw [hcard_ins, hshell.card_eq, hcard_U']; omega
  refine ⟨⟨?_, hcard_S', ?_⟩, hcard_U', by omega⟩
  · intro x hx; rcases Finset.mem_union.mp hx with hxU | hxI
    · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (hshell.subset hxU))
    · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_sdiff.mp hxI).1)
  · intro c₁ hc₁ c₂ hc₂ heq s hs
    have heq_S : ∀ x ∈ S, c₁ x = c₂ x :=
      hshell.eq_on_of_eq_on c₁ hc₁ c₂ hc₂ fun u hu ↦ heq u (Finset.mem_union_left _ hu)
    have heq_I : ∀ x ∈ I, c₁ x = c₂ x := fun x hxI ↦ by
      by_cases hxS : x ∈ S
      · exact heq_S x hxS
      · exact heq x (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hxI, hxS⟩))
    rcases Finset.mem_insert.mp hs with rfl | hs'
    · exact hI.eq_of_eq_on hc₁ hc₂ heq_I
    · rcases Finset.mem_union.mp hs' with hsS | hsI
      · exact heq_S s hsS
      · exact heq_I s hsI

private lemma IsRepairShell.pad {ι α : Type*} [DecidableEq ι] {C : Set (ι → α)}
    {S U P : Finset ι} {j : ℕ} (hshell : IsRepairShell C S U j) (hdisj : Disjoint S P) :
    IsRepairShell C (S ∪ P) (U ∪ P) j ∧ (U ∪ P).card = U.card + P.card := by
  have hcard_U : (U ∪ P).card = U.card + P.card :=
    Finset.card_union_of_disjoint (Disjoint.mono_left hshell.subset hdisj)
  refine ⟨⟨Finset.union_subset_union_left hshell.subset, ?_, ?_⟩, hcard_U⟩
  · rw [Finset.card_union_of_disjoint hdisj, hcard_U, hshell.card_eq]; omega
  · intro c₁ hc₁ c₂ hc₂ heq s hs
    rcases Finset.mem_union.mp hs with hsS | hsP
    · exact hshell.eq_on_of_eq_on c₁ hc₁ c₂ hc₂
        (fun u hu ↦ heq u (Finset.mem_union_left _ hu)) s hsS
    · exact heq s (Finset.mem_union_right _ hsP)

private lemma exists_full_repairShell {ι α : Type*} [Fintype ι]
    {C : Set (ι → α)} {r : ℕ} (hloc : HasLocality C r) :
    ∀ n : ℕ, ∀ {S U : Finset ι} {j : ℕ}, Fintype.card ι - S.card ≤ n →
      IsRepairShell C S U j →
      ∃ t : ℕ, ∃ Uf : Finset ι, IsRepairShell C Finset.univ Uf (j + t) ∧ Uf.card ≤ U.card + t * r
  | 0, S, U, _, hrem, hshell => by
      have hS := Finset.eq_univ_of_card S (le_antisymm (Finset.card_le_univ S) (by omega))
      subst hS; exact ⟨0, U, by simpa using hshell, by simp⟩
  | n + 1, S, U, j, hrem, hshell => by
      classical
      by_cases hS : S = Finset.univ
      · subst hS; exact ⟨0, U, by simpa using hshell, by simp⟩
      · obtain ⟨v, hv⟩ := exists_notMem_of_ne_univ hS
        obtain ⟨I, hI⟩ := hloc v
        obtain ⟨hshell', hU', hlt⟩ := hshell.step hv hI
        have hI_le : (I \ S).card ≤ r := (Finset.card_le_card Finset.sdiff_subset).trans hI.card_le
        obtain ⟨t', Uf, hUf, hUf_card⟩ := exists_full_repairShell hloc n (by omega) hshell'
        have hj_eq : j + (t' + 1) = j + 1 + t' := by omega
        refine ⟨t' + 1, Uf, hj_eq ▸ hUf, ?_⟩
        calc Uf.card ≤ U.card + (I \ S).card + t' * r := by rwa [← hU']
          _ ≤ U.card + r + t' * r := by omega
          _ = U.card + (t' + 1) * r := by ring

private lemma exists_threshold_repairShell {ι α : Type*} [Fintype ι]
    {C : Set (ι → α)} {k r : ℕ} (hloc : HasLocality C r)
    (hfull : ∀ Uf L, IsRepairShell C Finset.univ Uf L → k ≤ Uf.card) :
    ∀ n : ℕ, ∀ {S₀ U₀ : Finset ι} {j₀ : ℕ}, Fintype.card ι - S₀.card ≤ n →
      IsRepairShell C S₀ U₀ j₀ → U₀.card < k →
      ∃ d : ℕ, ∃ Sm Um : Finset ι, IsRepairShell C Sm Um (j₀ + d) ∧ Um.card < k ∧
        k ≤ U₀.card + (d + 1) * r ∧ k + j₀ + d + 1 ≤ Fintype.card ι
  | 0, S₀, U₀, j₀, hrem, hshell, hlt => by
      have hS := Finset.eq_univ_of_card S₀ (le_antisymm (Finset.card_le_univ S₀) (by omega))
      subst hS; exact absurd (hfull U₀ j₀ hshell) (not_le_of_gt hlt)
  | n + 1, S₀, U₀, j₀, hrem, hshell, hlt => by
      classical
      have hS₀ : S₀ ≠ Finset.univ := fun h ↦ by
        subst h; exact not_le_of_gt hlt (hfull U₀ j₀ hshell)
      obtain ⟨v, hv⟩ := exists_notMem_of_ne_univ hS₀
      obtain ⟨I, hI⟩ := hloc v
      obtain ⟨hshell₁, hU₁, hS_lt⟩ := hshell.step hv hI
      have hI_le : (I \ S₀).card ≤ r := (Finset.card_le_card Finset.sdiff_subset).trans hI.card_le
      by_cases hkU₁ : k ≤ (U₀ ∪ (I \ S₀)).card
      · obtain ⟨t, Uf, hUf, -⟩ :=
          exists_full_repairShell hloc (Fintype.card ι) (Nat.sub_le _ _) hshell₁
        have hkUf : k ≤ Uf.card := hfull Uf (j₀ + 1 + t) hUf
        have huniv : Fintype.card ι = Uf.card + (j₀ + 1 + t) := by simpa using hUf.card_eq
        exact ⟨0, S₀, U₀, by simpa using hshell, hlt, by omega, by omega⟩
      · push Not at hkU₁
        obtain ⟨d', Sm, Um, hSm, hUm_lt, hk_step, hcard_le⟩ :=
          exists_threshold_repairShell hloc hfull n (by omega) hshell₁ hkU₁
        have hj_eq : j₀ + (d' + 1) = j₀ + 1 + d' := by omega
        refine ⟨d' + 1, Sm, Um, hj_eq ▸ hSm, hUm_lt, ?_, by omega⟩
        calc k ≤ (U₀ ∪ (I \ S₀)).card + (d' + 1) * r := hk_step
          _ ≤ (U₀.card + r) + (d' + 1) * r := by omega
          _ = U₀.card + (d' + 2) * r := by ring

private lemma hammingMinDist_le_sub_of_exists_ne_eq_on {ι α : Type*} [Fintype ι] [DecidableEq α]
    {C : Set (ι → α)} {S : Finset ι} {c₁ c₂ : ι → α}
    (hc₁ : c₁ ∈ C) (hc₂ : c₂ ∈ C) (hne : c₁ ≠ c₂) (heq : ∀ s ∈ S, c₁ s = c₂ s) :
    C.hammingMinDist ≤ Fintype.card ι - S.card := by
  classical
  have hsub : (Finset.univ.filter fun i ↦ c₁ i ≠ c₂ i) ⊆ Finset.univ \ S := fun i hi ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff] at hi ⊢
    exact fun hiS ↦ hi (heq i hiS)
  calc C.hammingMinDist ≤ hammingDist c₁ c₂ := Set.hammingMinDist_le hc₁ hc₂ hne
    _ ≤ (Finset.univ \ S).card := Finset.card_le_card hsub
    _ = Fintype.card ι - S.card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ]

private lemma full_repairShell_card_ge_nonlinear {ι α : Type*} [Fintype ι] [Fintype α]
    [Nontrivial α] {C : Set (ι → α)} {k : ℕ} (hcard : Nat.card C = (Fintype.card α) ^ k)
    {Uf : Finset ι} {L : ℕ} (hshell : IsRepairShell C Finset.univ Uf L) : k ≤ Uf.card := by
  classical
  have hinj : Function.Injective (fun c : C ↦ fun u : ↥Uf ↦ c.val u.val) := fun c₁ c₂ heq ↦
    Subtype.ext <| funext fun i ↦ hshell.eq_on_of_eq_on c₁.val c₁.property c₂.val c₂.property
      (fun u hu ↦ congrFun heq ⟨u, hu⟩) i (Finset.mem_univ i)
  have hle : Nat.card C ≤ Nat.card (↥Uf → α) := Nat.card_le_card_of_injective _ hinj
  rw [hcard, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_coe] at hle
  exact (Nat.pow_le_pow_iff_right Fintype.one_lt_card).mp hle

private lemma hammingMinDist_le_sub_of_repairShell_nonlinear {ι α : Type*} [Fintype ι]
    [Fintype α] [DecidableEq α] [Nontrivial α] {C : Set (ι → α)} {k m : ℕ}
    (hk : 1 ≤ k) (hcard : Nat.card C = (Fintype.card α) ^ k) {Sm Um : Finset ι}
    (hshell : IsRepairShell C Sm Um m) (hUm : Um.card < k) (hn : k + m ≤ Fintype.card ι) :
    C.hammingMinDist ≤ Fintype.card ι - (k - 1 + m) := by
  classical
  have hsdiff : k - 1 - Um.card ≤ (Finset.univ \ Sm).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ Sm), Finset.card_univ, hshell.card_eq]
    omega
  obtain ⟨P, hP_sub, hP_card⟩ := Finset.exists_subset_card_eq hsdiff
  have hdisj : Disjoint Sm P :=
    Finset.disjoint_left.mpr fun _ hxS hxP ↦ (Finset.mem_sdiff.mp (hP_sub hxP)).2 hxS
  obtain ⟨hpad, hUpad_card⟩ := hshell.pad hdisj
  have hUpad_eq : (Um ∪ P).card = k - 1 := by omega
  have hSpad_eq : (Sm ∪ P).card = k - 1 + m := by rw [hpad.card_eq, hUpad_eq]
  have : Finite C :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero _ Fintype.card_ne_zero)
  let _ := Fintype.ofFinite C
  have hlt_card : Fintype.card (↥(Um ∪ P) → α) < Fintype.card C := by
    rw [Fintype.card_fun, Fintype.card_coe, hUpad_eq, ← Nat.card_eq_fintype_card (α := C), hcard]
    exact Nat.pow_lt_pow_right Fintype.one_lt_card (by omega)
  obtain ⟨c₁, c₂, hne, heq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun c : C ↦ fun u : ↥(Um ∪ P) ↦ c.val u.val) hlt_card
  rw [← hSpad_eq]
  exact hammingMinDist_le_sub_of_exists_ne_eq_on c₁.property c₂.property (fun h ↦ hne
      (Subtype.ext h))
    (hpad.eq_on_of_eq_on c₁.val c₁.property c₂.val c₂.property fun u hu ↦ congrFun heq ⟨u, hu⟩)

private lemma full_repairShell_card_ge_linear {F ι : Type*} [Field F] [Fintype ι]
    {C : LinearCode F ι} {k : ℕ} (hdim : Module.finrank F C = k)
    {Uf : Finset ι} {L : ℕ} (hshell : IsRepairShell (C : Set (ι → F)) Finset.univ Uf L) :
    k ≤ Uf.card := by
  let proj : C →ₗ[F] (↥Uf → F) :=
    { toFun := fun c u ↦ c.val u.val, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hinj : Function.Injective proj := by
    rw [injective_iff_map_eq_zero]; intro c hc0
    exact Subtype.ext <| funext fun i ↦ hshell.eq_on_of_eq_on c.val c.property 0 C.zero_mem
      (fun u hu ↦ congrFun hc0 ⟨u, hu⟩) i (Finset.mem_univ i)
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  rwa [hdim, Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at hle

private lemma hammingMinDist_le_sub_of_repairShell_linear {F ι : Type*} [Field F] [DecidableEq F]
    [Fintype ι] {C : LinearCode F ι} {k m : ℕ}
    (hk : 1 ≤ k) (hdim : Module.finrank F C = k) {Sm Um : Finset ι}
    (hshell : IsRepairShell (C : Set (ι → F)) Sm Um m) (hUm : Um.card < k)
    (hn : k + m ≤ Fintype.card ι) :
    (C : Set (ι → F)).hammingMinDist ≤ Fintype.card ι - (k - 1 + m) := by
  classical
  have hsdiff : k - 1 - Um.card ≤ (Finset.univ \ Sm).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ Sm), Finset.card_univ, hshell.card_eq]
    omega
  obtain ⟨P, hP_sub, hP_card⟩ := Finset.exists_subset_card_eq hsdiff
  have hdisj : Disjoint Sm P :=
    Finset.disjoint_left.mpr fun _ hxS hxP ↦ (Finset.mem_sdiff.mp (hP_sub hxP)).2 hxS
  obtain ⟨hpad, hUpad_card⟩ := hshell.pad hdisj
  have hUpad_eq : (Um ∪ P).card = k - 1 := by omega
  have hSpad_eq : (Sm ∪ P).card = k - 1 + m := by rw [hpad.card_eq, hUpad_eq]
  let proj : C →ₗ[F] (↥(Um ∪ P) → F) :=
    { toFun := fun c u ↦ c.val u.val, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hrn := LinearMap.finrank_range_add_finrank_ker proj
  have hrange_le : Module.finrank F (LinearMap.range proj) ≤ k - 1 := by
    have hle := Submodule.finrank_le (LinearMap.range proj)
    rwa [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, hUpad_eq] at hle
  have hker_ne : LinearMap.ker proj ≠ ⊥ := fun hbot ↦ by
    rw [hbot, finrank_bot] at hrn; omega
  obtain ⟨c, hc_ker, hc0⟩ := (LinearMap.ker proj).exists_mem_ne_zero_of_ne_bot hker_ne
  rw [← hSpad_eq]
  exact hammingMinDist_le_sub_of_exists_ne_eq_on c.property C.zero_mem (fun h ↦ hc0 (Subtype.ext h))
    (hpad.eq_on_of_eq_on c.val c.property 0 C.zero_mem fun u hu ↦
      congrFun (LinearMap.mem_ker.mp hc_ker) ⟨u, hu⟩)

private lemma ceil_div_le_of_le_mul {k L r : ℕ} (hr : 1 ≤ r) (hle : k ≤ L * r) :
    ⌈(k : ℚ) / r⌉₊ ≤ L := by
  have hr_pos : (0 : ℚ) < r := by positivity
  rw [Nat.ceil_le, div_le_iff₀ hr_pos]; exact_mod_cast hle

/-- **Nonlinear LRC product rate bound**: if `C : Set (ι → α)` over a nontrivial finite alphabet
has locality `r` and cardinality `(Fintype.card α) ^ k`, then `k * (r + 1) ≤ Fintype.card ι * r`. -/
theorem HasLocality.mul_succ_le_card_mul {ι α : Type*} [Fintype ι] [Fintype α] [Nontrivial α]
    {C : Set (ι → α)} {k r : ℕ} (hloc : HasLocality C r)
    (hcard : Nat.card C = (Fintype.card α) ^ k) :
    k * (r + 1) ≤ Fintype.card ι * r := by
  obtain ⟨L, Uf, hUf, hUf_le⟩ :=
    exists_full_repairShell hloc (Fintype.card ι) le_rfl (isRepairShell_empty C)
  simp only [zero_add, Finset.card_empty] at hUf hUf_le
  have hkUf : k ≤ Uf.card := full_repairShell_card_ge_nonlinear hcard hUf
  have huniv : Fintype.card ι = Uf.card + L := by simpa using hUf.card_eq
  nlinarith

/-- **Nonlinear LRC non-truncation coordinate bound**: if `C : Set (ι → α)` over a nontrivial
finite alphabet has locality `r ≥ 1` and cardinality `(Fintype.card α) ^ k`, then
`k + ⌈(k : ℚ) / r⌉₊ ≤ Fintype.card ι`. -/
theorem HasLocality.add_ceil_div_le_card {ι α : Type*} [Fintype ι] [Fintype α] [Nontrivial α]
    {C : Set (ι → α)} {k r : ℕ} (hloc : HasLocality C r) (hr : 1 ≤ r)
    (hcard : Nat.card C = (Fintype.card α) ^ k) :
    k + ⌈(k : ℚ) / r⌉₊ ≤ Fintype.card ι := by
  obtain ⟨L, Uf, hUf, hUf_le⟩ :=
    exists_full_repairShell hloc (Fintype.card ι) le_rfl (isRepairShell_empty C)
  simp only [zero_add, Finset.card_empty] at hUf hUf_le
  have hkUf : k ≤ Uf.card := full_repairShell_card_ge_nonlinear hcard hUf
  have hceil : ⌈(k : ℚ) / r⌉₊ ≤ L := ceil_div_le_of_le_mul hr (hkUf.trans hUf_le)
  have huniv : Fintype.card ι = Uf.card + L := by simpa using hUf.card_eq
  omega

/-- **Nonlinear LRC rational rate bound**: if `C : Set (ι → α)` over a nontrivial finite alphabet
has locality `r ≥ 1` and cardinality `(Fintype.card α) ^ k` with `1 ≤ k`, then
`(k : ℚ) / Fintype.card ι ≤ (r : ℚ) / (r + 1)`. -/
theorem HasLocality.rate_le {ι α : Type*} [Fintype ι] [Fintype α] [Nontrivial α]
    {C : Set (ι → α)} {k r : ℕ} (hloc : HasLocality C r) (hk : 1 ≤ k) (hr : 1 ≤ r)
    (hcard : Nat.card C = (Fintype.card α) ^ k) :
    (k : ℚ) / Fintype.card ι ≤ (r : ℚ) / (r + 1) := by
  have hn_ge := hloc.add_ceil_div_le_card hr hcard
  have hn_pos : (0 : ℚ) < Fintype.card ι := by exact_mod_cast (show 0 < Fintype.card ι by omega)
  rw [div_le_div_iff₀ hn_pos (by positivity), mul_comm (r : ℚ)]
  exact_mod_cast hloc.mul_succ_le_card_mul hcard

/-- **Nonlinear Singleton-type minimum distance bound for locally repairable codes**: if
`C : Set (ι → α)` over a nontrivial finite alphabet has locality `r ≥ 1` and cardinality
`(Fintype.card α) ^ k` with `1 ≤ k`, then
`C.hammingMinDist ≤ Fintype.card ι - k - ⌈(k : ℚ) / r⌉₊ + 2`. -/
theorem HasLocality.hammingMinDist_le {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α]
    [Nontrivial α] {C : Set (ι → α)} {k r : ℕ} (hloc : HasLocality C r) (hk : 1 ≤ k)
    (hr : 1 ≤ r) (hcard : Nat.card C = (Fintype.card α) ^ k) :
    C.hammingMinDist ≤ Fintype.card ι - k - ⌈(k : ℚ) / r⌉₊ + 2 := by
  obtain ⟨m, Sm, Um, hSm, hUm_lt, hk_step, hn_le⟩ :=
    exists_threshold_repairShell hloc (fun _ _ ↦ full_repairShell_card_ge_nonlinear hcard)
      (Fintype.card ι) le_rfl (isRepairShell_empty C) (by simp; omega)
  simp only [zero_add, Finset.card_empty] at hSm hk_step hn_le
  have hceil : ⌈(k : ℚ) / r⌉₊ ≤ m + 1 := ceil_div_le_of_le_mul hr hk_step
  have hd := hammingMinDist_le_sub_of_repairShell_nonlinear hk hcard hSm hUm_lt (by omega)
  omega

/-- **Linear LRC product rate bound** over an arbitrary field `F`: if `C : LinearCode F ι` has
locality `r` and `Module.finrank F C = k`, then `k * (r + 1) ≤ Fintype.card ι * r`. -/
theorem HasLocality.mul_succ_le_card_mul_of_linearCode {F ι : Type*} [Field F] [Fintype ι]
    {C : LinearCode F ι} {k r : ℕ} (hloc : HasLocality (C : Set (ι → F)) r)
    (hdim : Module.finrank F C = k) :
    k * (r + 1) ≤ Fintype.card ι * r := by
  obtain ⟨L, Uf, hUf, hUf_le⟩ :=
    exists_full_repairShell hloc (Fintype.card ι) le_rfl (isRepairShell_empty (C : Set (ι → F)))
  simp only [zero_add, Finset.card_empty] at hUf hUf_le
  have hkUf : k ≤ Uf.card := full_repairShell_card_ge_linear hdim hUf
  have huniv : Fintype.card ι = Uf.card + L := by simpa using hUf.card_eq
  nlinarith

/-- **Linear LRC non-truncation coordinate bound** over an arbitrary field `F`: if
`C : LinearCode F ι` has locality `r ≥ 1` and `Module.finrank F C = k`, then
`k + ⌈(k : ℚ) / r⌉₊ ≤ Fintype.card ι`. -/
theorem HasLocality.add_ceil_div_le_card_of_linearCode {F ι : Type*} [Field F] [Fintype ι]
    {C : LinearCode F ι} {k r : ℕ} (hloc : HasLocality (C : Set (ι → F)) r)
    (hr : 1 ≤ r) (hdim : Module.finrank F C = k) :
    k + ⌈(k : ℚ) / r⌉₊ ≤ Fintype.card ι := by
  obtain ⟨L, Uf, hUf, hUf_le⟩ :=
    exists_full_repairShell hloc (Fintype.card ι) le_rfl (isRepairShell_empty (C : Set (ι → F)))
  simp only [zero_add, Finset.card_empty] at hUf hUf_le
  have hkUf : k ≤ Uf.card := full_repairShell_card_ge_linear hdim hUf
  have hceil : ⌈(k : ℚ) / r⌉₊ ≤ L := ceil_div_le_of_le_mul hr (hkUf.trans hUf_le)
  have huniv : Fintype.card ι = Uf.card + L := by simpa using hUf.card_eq
  omega

/-- **Linear LRC rational rate bound** over an arbitrary field `F`: if `C : LinearCode F ι` has
locality `r ≥ 1` and `Module.finrank F C = k` with `1 ≤ k`, then
`(k : ℚ) / Fintype.card ι ≤ (r : ℚ) / (r + 1)`. -/
theorem HasLocality.rate_le_of_linearCode {F ι : Type*} [Field F] [Fintype ι]
    {C : LinearCode F ι} {k r : ℕ} (hloc : HasLocality (C : Set (ι → F)) r) (hk : 1 ≤ k)
    (hr : 1 ≤ r) (hdim : Module.finrank F C = k) :
    (k : ℚ) / Fintype.card ι ≤ (r : ℚ) / (r + 1) := by
  have hn_ge := hloc.add_ceil_div_le_card_of_linearCode hr hdim
  have hn_pos : (0 : ℚ) < Fintype.card ι := by exact_mod_cast (show 0 < Fintype.card ι by omega)
  rw [div_le_div_iff₀ hn_pos (by positivity), mul_comm (r : ℚ)]
  exact_mod_cast hloc.mul_succ_le_card_mul_of_linearCode hdim

/-- **Linear Singleton-type minimum distance bound** over an arbitrary field `F`: if
`C : LinearCode F ι` has locality `r ≥ 1` and `Module.finrank F C = k` with `1 ≤ k`, then
`(C : Set (ι → F)).hammingMinDist ≤ Fintype.card ι - k - ⌈(k : ℚ) / r⌉₊ + 2`. -/
theorem HasLocality.hammingMinDist_le_of_linearCode {F ι : Type*} [Field F] [DecidableEq F]
    [Fintype ι] {C : LinearCode F ι} {k r : ℕ} (hloc : HasLocality (C : Set (ι → F)) r)
    (hk : 1 ≤ k) (hr : 1 ≤ r) (hdim : Module.finrank F C = k) :
    (C : Set (ι → F)).hammingMinDist ≤ Fintype.card ι - k - ⌈(k : ℚ) / r⌉₊ + 2 := by
  obtain ⟨m, Sm, Um, hSm, hUm_lt, hk_step, hn_le⟩ :=
    exists_threshold_repairShell hloc (fun _ _ ↦ full_repairShell_card_ge_linear hdim)
      (Fintype.card ι) le_rfl (isRepairShell_empty (C : Set (ι → F))) (by simp; omega)
  simp only [zero_add, Finset.card_empty] at hSm hk_step hn_le
  have hceil : ⌈(k : ℚ) / r⌉₊ ≤ m + 1 := ceil_div_le_of_le_mul hr hk_step
  have hd := hammingMinDist_le_sub_of_repairShell_linear hk hdim hSm hUm_lt (by omega)
  omega

namespace IsLRC

/-- Rate bound `(k : ℚ) / Fintype.card ι ≤ (r : ℚ) / (r + 1)` for an `(n, k, r)`-LRC over a
nontrivial alphabet. -/
theorem rate_le {ι α : Type*} [Fintype ι] [Fintype α] [Nontrivial α] {C : Set (ι → α)}
    {k r : ℕ} (h : IsLRC C k r) : (k : ℚ) / Fintype.card ι ≤ (r : ℚ) / (r + 1) :=
  h.2.2.2.2.rate_le (h.1.trans h.2.1) h.1 h.2.2.2.1

/-- Non-truncation bound `k + ⌈(k : ℚ) / r⌉₊ ≤ Fintype.card ι` for an `(n, k, r)`-LRC over a
nontrivial alphabet. -/
theorem add_ceil_div_le_card {ι α : Type*} [Fintype ι] [Fintype α] [Nontrivial α]
    {C : Set (ι → α)} {k r : ℕ} (h : IsLRC C k r) : k + ⌈(k : ℚ) / r⌉₊ ≤ Fintype.card ι :=
  h.2.2.2.2.add_ceil_div_le_card h.1 h.2.2.2.1

/-- Singleton-type minimum distance bound for an `(n, k, r)`-LRC over a nontrivial alphabet. -/
theorem hammingMinDist_le {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α] [Nontrivial α]
    {C : Set (ι → α)} {k r : ℕ} (h : IsLRC C k r) :
    C.hammingMinDist ≤ Fintype.card ι - k - ⌈(k : ℚ) / r⌉₊ + 2 :=
  h.2.2.2.2.hammingMinDist_le (h.1.trans h.2.1) h.1 h.2.2.2.1

end IsLRC

namespace IsLinearLRC

/-- Rate bound `(k : ℚ) / Fintype.card ι ≤ (r : ℚ) / (r + 1)` for a linear `[n, k, r]`-LRC. -/
theorem rate_le {F ι : Type*} [Field F] [Fintype ι] {C : LinearCode F ι} {k r : ℕ}
    (h : IsLinearLRC C k r) : (k : ℚ) / Fintype.card ι ≤ (r : ℚ) / (r + 1) :=
  h.2.2.2.2.rate_le_of_linearCode (h.1.trans h.2.1) h.1 h.2.2.2.1

/-- Non-truncation bound `k + ⌈(k : ℚ) / r⌉₊ ≤ Fintype.card ι` for a linear `[n, k, r]`-LRC. -/
theorem add_ceil_div_le_card {F ι : Type*} [Field F] [Fintype ι] {C : LinearCode F ι} {k r : ℕ}
    (h : IsLinearLRC C k r) : k + ⌈(k : ℚ) / r⌉₊ ≤ Fintype.card ι :=
  h.2.2.2.2.add_ceil_div_le_card_of_linearCode h.1 h.2.2.2.1

/-- Singleton-type minimum distance bound for a linear `[n, k, r]`-LRC. -/
theorem hammingMinDist_le {F ι : Type*} [Field F] [DecidableEq F] [Fintype ι]
    {C : LinearCode F ι} {k r : ℕ} (h : IsLinearLRC C k r) :
    (C : Set (ι → F)).hammingMinDist ≤ Fintype.card ι - k - ⌈(k : ℚ) / r⌉₊ + 2 :=
  h.2.2.2.2.hammingMinDist_le_of_linearCode (h.1.trans h.2.1) h.1 h.2.2.2.1

end IsLinearLRC

end SingletonTypeBounds

/-! ### Dual-support symmetry, repair-independent subsets, and optimal block partitions -/

section RepairIndependentSubsets

private lemma exists_subset_disjoint_recoveringSet_of_symmetric_cover {ι α : Type*}
    {C : Set (ι → α)} {r : ℕ} {A : Finset ι}
    (hcov : ∀ a ∈ A, ∃ R : Finset ι,
      a ∈ R ∧ R.card ≤ r + 1 ∧ ∀ x ∈ R, ∃ I ⊆ R, x ∉ I ∧ IsRecoveringSet C r x I) :
    ∃ A' ⊆ A, A'.card = ⌈(A.card : ℚ) / (r + 1)⌉₊ ∧
      ∀ i ∈ A', ∃ I : Finset ι, IsRecoveringSet C r i I ∧ Disjoint I A' := by
  classical
  let R : ι → Finset ι := fun a ↦ if ha : a ∈ A then (hcov a ha).choose else ∅
  have hR_mem : ∀ a ∈ A, a ∈ R a := fun a ha ↦ by
    simpa only [R, ha, ↓reduceDIte] using (hcov a ha).choose_spec.1
  have hR_card : ∀ a ∈ A, (R a).card ≤ r + 1 := fun a ha ↦ by
    simpa only [R, ha, ↓reduceDIte] using (hcov a ha).choose_spec.2.1
  have hR_rec : ∀ a ∈ A, ∀ x ∈ R a, ∃ I ⊆ R a, x ∉ I ∧ IsRecoveringSet C r x I := fun a ha ↦ by
    simpa only [R, ha, ↓reduceDIte] using (hcov a ha).choose_spec.2.2
  let Scov : Finset (Finset ι) := A.powerset.filter fun T ↦ A ⊆ T.biUnion R
  have hA_cov : A ∈ Scov := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.Subset.refl A),
      fun a ha ↦ Finset.mem_biUnion.mpr ⟨a, ha, hR_mem a ha⟩⟩
  obtain ⟨T, hT_mem, hT_min⟩ := Finset.exists_min_image Scov Finset.card ⟨A, hA_cov⟩
  obtain ⟨hT_pow, hT_cov⟩ := Finset.mem_filter.mp hT_mem
  have hT_sub : T ⊆ A := Finset.mem_powerset.mp hT_pow
  have hex_priv : ∀ t : T, ∃ p ∈ A, p ∉ (T.erase t.val).biUnion R := fun t ↦ by
    refine Finset.not_subset.mp fun hsub_er ↦ ?_
    have her_mem : T.erase t.val ∈ Scov := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr ((Finset.erase_subset t.val T).trans hT_sub), hsub_er⟩
    exact not_lt_of_ge (hT_min _ her_mem) (Finset.card_erase_lt_of_mem t.property)
  let priv : T → ι := fun t ↦ (hex_priv t).choose
  have hpriv_A : ∀ t : T, priv t ∈ A := fun t ↦ (hex_priv t).choose_spec.1
  have hpriv_not : ∀ t : T, ∀ t' ∈ T.erase t.val, priv t ∉ R t' := fun t t' ht' hmem ↦
    (hex_priv t).choose_spec.2 (Finset.mem_biUnion.mpr ⟨t', ht', hmem⟩)
  have hpriv_R : ∀ t : T, priv t ∈ R t.val := fun t ↦ by
    obtain ⟨t', ht', hpR⟩ := Finset.mem_biUnion.mp (hT_cov (hpriv_A t))
    by_cases heq : t' = t.val
    · rwa [← heq]
    · exact absurd hpR (hpriv_not t t' (Finset.mem_erase.mpr ⟨heq, ht'⟩))
  have hpriv_inj : Function.Injective priv := fun t₁ t₂ heq ↦ by
    by_contra hne
    exact hpriv_not t₂ t₁.val
      (Finset.mem_erase.mpr ⟨fun h ↦ hne (Subtype.ext h), t₁.property⟩) (heq ▸ hpriv_R t₁)
  let Amax : Finset ι := Finset.univ.image priv
  have hAmax_card : Amax.card = T.card := by
    rw [Finset.card_image_of_injective _ hpriv_inj, Finset.card_univ, Fintype.card_coe]
  have hAmax_sub : Amax ⊆ A := fun x hx ↦
    let ⟨t, _, htx⟩ := Finset.mem_image.mp hx; htx ▸ hpriv_A t
  have hA_le_mul : A.card ≤ Amax.card * (r + 1) :=
    calc A.card ≤ (T.biUnion R).card := Finset.card_le_card hT_cov
      _ ≤ ∑ t ∈ T, (R t).card := Finset.card_biUnion_le
      _ ≤ ∑ _t ∈ T, (r + 1) := Finset.sum_le_sum fun t ht ↦ hR_card t (hT_sub ht)
      _ = Amax.card * (r + 1) := by simp [hAmax_card]
  have hceil_le : ⌈(A.card : ℚ) / (r + 1)⌉₊ ≤ Amax.card := by
    rw [Nat.ceil_le, div_le_iff₀ (by positivity)]; exact_mod_cast hA_le_mul
  obtain ⟨A', hA'_sub, hA'_card⟩ := Finset.exists_subset_card_eq hceil_le
  refine ⟨A', hA'_sub.trans hAmax_sub, hA'_card, fun i hi ↦ ?_⟩
  obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp (hA'_sub hi)
  obtain ⟨I, hI_sub, hI_not, hI_rec⟩ := hR_rec t.val (hT_sub t.property) (priv t) (hpriv_R t)
  refine ⟨I, hI_rec, Finset.disjoint_left.mpr fun z hzI hzA' ↦ ?_⟩
  obtain ⟨t', -, rfl⟩ := Finset.mem_image.mp (hA'_sub hzA')
  by_cases hteq : t' = t
  · exact hI_not (hteq ▸ hzI)
  · exact hpriv_not t' t.val
      (Finset.mem_erase.mpr ⟨fun h ↦ hteq (Subtype.ext h.symm), t.property⟩) (hI_sub hzI)

private lemma exists_linear_symmetric_block {F ι : Type*} [Field F] [DecidableEq ι]
    {C : LinearCode F ι} {r : ℕ} {i : ι} {I : Finset ι}
    (hI : IsRecoveringSet (C : Set (ι → F)) r i I) :
    ∃ R : Finset ι, ∃ h : ι → F, (∀ u, u ∈ R ↔ h u ≠ 0) ∧
      (∀ c ∈ C, ∑ u ∈ insert i I, c u * h u = 0) ∧
      i ∈ R ∧ R ⊆ insert i I ∧ R.card ≤ r + 1 ∧
      ∀ x ∈ R, IsRecoveringSet (C : Set (ι → F)) r x (R.erase x) := by
  classical
  let ρ : C →ₗ[F] (↥I → F) :=
    { toFun := fun c j ↦ c.val j.val, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let π : C →ₗ[F] F :=
    { toFun := fun c ↦ c.val i, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hker : LinearMap.ker ρ ≤ LinearMap.ker π := fun c hc ↦ LinearMap.mem_ker.mpr <|
    hI.eq_of_eq_on c.property C.zero_mem fun j hj ↦ congrFun (LinearMap.mem_ker.mp hc) ⟨j, hj⟩
  let φ₀ : LinearMap.range ρ →ₗ[F] F :=
    ((LinearMap.ker ρ).liftQ π hker).comp ρ.quotKerEquivRange.symm.toLinearMap
  obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl (LinearMap.range ρ)
  let φ : (↥I → F) →ₗ[F] F := φ₀.comp (Submodule.projectionOnto (LinearMap.range ρ) Q hQ)
  have hφ_apply : ∀ c : C, φ (ρ c) = c.val i := fun c ↦ by
    have hproj : Submodule.projectionOnto (LinearMap.range ρ) Q hQ (ρ c) = ρ.rangeRestrict c :=
      Submodule.projectionOnto_apply_left hQ (ρ.rangeRestrict c)
    have hsymm : ρ.quotKerEquivRange.symm (ρ.rangeRestrict c) = Submodule.Quotient.mk c := by
      apply ρ.quotKerEquivRange.injective
      rw [LinearEquiv.apply_symm_apply]
      exact Subtype.ext (ρ.quotKerEquivRange_apply_mk c).symm
    simp only [φ, φ₀, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hproj, hsymm,
      Submodule.liftQ_apply, π, LinearMap.coe_mk, AddHom.coe_mk]
  have hsum_I : ∀ c : C, c.val i = ∑ j : ↥I, c.val j.val * φ (Pi.single j 1) := fun c ↦ by
    have hdec : ρ c = ∑ j : ↥I, c.val j.val • Pi.single j (1 : F) := by
      ext k; simp [ρ, Finset.sum_apply, Pi.single_apply]
    rw [← hφ_apply c, hdec, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, smul_eq_mul]
  let h : ι → F := fun u ↦
    if u = i then -1 else if hu : u ∈ I then φ (Pi.single ⟨u, hu⟩ 1) else 0
  have hh_out : ∀ u, u ∉ insert i I → h u = 0 := fun u hu ↦ by
    have hui : u ≠ i := fun heq ↦ hu (heq ▸ Finset.mem_insert_self i I)
    have huI : u ∉ I := fun hm ↦ hu (Finset.mem_insert_of_mem hm)
    simp [h, hui, huI]
  have hh_sum : ∀ c ∈ C, ∑ u ∈ insert i I, c u * h u = 0 := fun c hc ↦ by
    rw [Finset.sum_insert hI.notMem]
    have hi_term : c i * h i = -c i := by simp [h]
    have hI_term : (∑ u ∈ I, c u * h u) = c i := by
      rw [← Finset.sum_attach I]
      refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans (hsum_I ⟨c, hc⟩).symm
      have hji : j.val ≠ i := fun heq ↦ hI.notMem (heq ▸ j.property)
      simp [h, hji, j.property]
    rw [hi_term, hI_term, neg_add_cancel]
  let R : Finset ι := (insert i I).filter fun u ↦ h u ≠ 0
  have hR_iff : ∀ u, u ∈ R ↔ h u ≠ 0 := fun u ↦ by
    simp only [R, Finset.mem_filter]
    exact ⟨fun H ↦ H.2, fun hne ↦ ⟨by_contra fun hu ↦ hne (hh_out u hu), hne⟩⟩
  have hiR : i ∈ R := (hR_iff i).mpr (by simp [h])
  have hR_sub : R ⊆ insert i I := Finset.filter_subset _ _
  have hR_card : R.card ≤ r + 1 := (Finset.card_le_card hR_sub).trans
    ((Finset.card_insert_of_notMem hI.notMem).trans_le (Nat.add_le_add_right hI.card_le 1))
  refine ⟨R, h, hR_iff, hh_sum, hiR, hR_sub, hR_card, fun x hxR ↦ ?_⟩
  have her_card : (R.erase x).card ≤ r := by have := Finset.card_erase_add_one hxR; omega
  refine ⟨Finset.notMem_erase x R, her_card, fun c₁ hc₁ c₂ hc₂ heq ↦ ?_⟩
  have horth := hh_sum (c₁ - c₂) (C.sub_mem hc₁ hc₂)
  have hsingle : (∑ u ∈ insert i I, (c₁ - c₂) u * h u) = (c₁ x - c₂ x) * h x := by
    refine Finset.sum_eq_single x (fun u _ hux ↦ ?_)
      (fun hx_not ↦ absurd (hR_sub hxR) hx_not)
    by_cases huR : u ∈ R
    · rw [Pi.sub_apply, heq u (Finset.mem_erase.mpr ⟨hux, huR⟩), sub_self, zero_mul]
    · rw [not_not.mp (mt (hR_iff u).mpr huR), mul_zero]
  rw [hsingle] at horth
  exact sub_eq_zero.mp ((mul_eq_zero.mp horth).resolve_right ((hR_iff x).mp hxR))

/-- **Dual-codeword support symmetry for linear recovering sets**: if `I` is an `r`-recovering set
for coordinate `i` in `C : LinearCode F ι`, there exist `R : Finset ι` and `h ∈ C.euclideanDual`
with support `R` satisfying `i ∈ R`, `R ⊆ insert i I`, `R.card ≤ r + 1`, and for every `x ∈ R`,
`R.erase x` is an `r`-recovering set for `x` in `C`. -/
theorem IsRecoveringSet.exists_mem_euclideanDual_erase_isRecoveringSet {F ι : Type*} [Field F]
    [Fintype ι] [DecidableEq ι] {C : LinearCode F ι} {r : ℕ} {i : ι} {I : Finset ι}
    (hI : IsRecoveringSet (C : Set (ι → F)) r i I) :
    ∃ R : Finset ι, ∃ h ∈ C.euclideanDual, (∀ u, u ∈ R ↔ h u ≠ 0) ∧
      i ∈ R ∧ R ⊆ insert i I ∧ R.card ≤ r + 1 ∧
      ∀ x ∈ R, IsRecoveringSet (C : Set (ι → F)) r x (R.erase x) := by
  obtain ⟨R, h, hR_iff, hh_sum, hiR, hR_sub, hR_card, hR_rec⟩ := exists_linear_symmetric_block hI
  have hh_dual : h ∈ C.euclideanDual := Submodule.mem_euclideanDual.mpr fun c hc ↦ by
    rw [dotProduct, ← Finset.sum_subset (Finset.subset_univ (insert i I))
      (fun u _ hu ↦ by rw [not_not.mp (mt (hR_iff u).mpr (fun huR ↦ hu (hR_sub huR))), mul_zero]),
      hh_sum c hc]
  exact ⟨R, h, hh_dual, hR_iff, hiR, hR_sub, hR_card, hR_rec⟩

/-- **Repair-independent subsets for linear codes with locality `r`**: for any `C : LinearCode F ι`
with locality `r` and any `A : Finset ι`, there exists `A' ⊆ A` of cardinality
`⌈(A.card : ℚ) / (r + 1)⌉₊` such that every `i ∈ A'` admits an `r`-recovering set `I` in `C`
disjoint from `A'`. -/
theorem HasLocality.exists_subset_disjoint_recoveringSet_of_linearCode {F ι : Type*} [Field F]
    {C : LinearCode F ι} {r : ℕ} (hloc : HasLocality (C : Set (ι → F)) r) (A : Finset ι) :
    ∃ A' ⊆ A, A'.card = ⌈(A.card : ℚ) / (r + 1)⌉₊ ∧
      ∀ i ∈ A', ∃ I : Finset ι, IsRecoveringSet (C : Set (ι → F)) r i I ∧ Disjoint I A' := by
  classical
  refine exists_subset_disjoint_recoveringSet_of_symmetric_cover fun a _ ↦ ?_
  obtain ⟨I, hI⟩ := hloc a
  obtain ⟨R, -, -, -, haR, -, hR_card, hR_rec⟩ := exists_linear_symmetric_block hI
  exact ⟨R, haR, hR_card, fun x hxR ↦
    ⟨R.erase x, Finset.erase_subset x R, Finset.notMem_erase x R, hR_rec x hxR⟩⟩

/-- **Full-size recovering sets for optimal nonlinear `(n, M * r, r)`-LRCs (`2 ≤ M`)**: every
`r`-recovering set `I` of every coordinate `x : ι` has exact cardinality `r`. -/
theorem HasLocality.card_recoveringSet_eq_of_hammingMinDist_eq_mul {ι α : Type*} [Fintype ι]
    [Fintype α] [DecidableEq α] [Nontrivial α] {C : Set (ι → α)} {M r : ℕ}
    (hloc : HasLocality C r) (hM : 2 ≤ M) (hr : 1 ≤ r)
    (hcard : Nat.card C = (Fintype.card α) ^ (M * r))
    (hdist : C.hammingMinDist = Fintype.card ι - M * (r + 1) + 2)
    {x : ι} {I : Finset ι} (hI : IsRecoveringSet C r x I) : I.card = r := by
  classical
  refine le_antisymm hI.card_le ?_
  by_contra hlt
  have hMr_pos : 1 ≤ M * r := Nat.mul_pos (by omega) hr
  have hrm : 1 * r ≤ M * r := Nat.mul_le_mul_right r (by omega)
  have hI_lt_Mr : I.card < M * r := by omega
  obtain ⟨hshell₁, -, -⟩ := (isRepairShell_empty C).step (Finset.notMem_empty x) hI
  have hS₁ : insert x (∅ ∪ I) = insert x I := by simp
  have hU₁ : ∅ ∪ (I \ ∅) = I := by simp
  rw [hS₁, hU₁] at hshell₁
  obtain ⟨d, Sm, Um, hSm, hUm_lt, hk_step, hn_le⟩ :=
    exists_threshold_repairShell hloc (fun _ _ ↦ full_repairShell_card_ge_nonlinear hcard)
      (Fintype.card ι) (by omega) hshell₁ hI_lt_Mr
  have hring : r + (d + 1) * r = (d + 2) * r := by ring
  have hM_le : M ≤ 1 + d := by
    have hlt_idx : M < d + 2 :=
      Nat.lt_of_mul_lt_mul_right (show M * r < (d + 2) * r by omega)
    omega
  have hd_ub := hammingMinDist_le_sub_of_repairShell_nonlinear hMr_pos hcard hSm hUm_lt (by omega)
  have hmul_Mr : M * (r + 1) = M * r + M := by ring
  omega

/-- **Extended-block disjointness for optimal nonlinear `(n, M * r, r)`-LRCs (`2 ≤ M`)**: if
`I_x` recovers `x`, `z ∉ insert x I_x`, and `I_z` recovers `z`, then `insert z I_z` and
`insert x I_x` are disjoint. -/
theorem HasLocality.disjoint_insert_recoveringSet_of_hammingMinDist_eq_mul {ι α : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α] [Nontrivial α] {C : Set (ι → α)}
    {M r : ℕ} (hloc : HasLocality C r) (hM : 2 ≤ M) (hr : 1 ≤ r)
    (hcard : Nat.card C = (Fintype.card α) ^ (M * r))
    (hdist : C.hammingMinDist = Fintype.card ι - M * (r + 1) + 2)
    {x z : ι} {Ix Iz : Finset ι} (hIx : IsRecoveringSet C r x Ix)
    (hIz : IsRecoveringSet C r z Iz) (hz : z ∉ insert x Ix) :
    Disjoint (insert z Iz) (insert x Ix) := by
  have hIx_card := hloc.card_recoveringSet_eq_of_hammingMinDist_eq_mul hM hr hcard hdist hIx
  have hIz_card := hloc.card_recoveringSet_eq_of_hammingMinDist_eq_mul hM hr hcard hdist hIz
  rw [Finset.disjoint_insert_left]; refine ⟨hz, ?_⟩
  by_contra hnot_disj
  obtain ⟨w, hwIz, hwS₁⟩ := Finset.not_disjoint_iff.mp hnot_disj
  have hsdiff_lt : (Iz \ insert x Ix).card < r := by
    rw [← hIz_card]
    exact Finset.card_lt_card
      ⟨Finset.sdiff_subset, fun hsub ↦ (Finset.mem_sdiff.mp (hsub hwIz)).2 hwS₁⟩
  have hMr_pos : 1 ≤ M * r := Nat.mul_pos (by omega) hr
  have h2r : 2 * r ≤ M * r := Nat.mul_le_mul_right r hM
  obtain ⟨hshell₁, -, -⟩ := (isRepairShell_empty C).step (Finset.notMem_empty x) hIx
  have hS₁ : insert x (∅ ∪ Ix) = insert x Ix := by simp
  have hU₁ : ∅ ∪ (Ix \ ∅) = Ix := by simp
  rw [hS₁, hU₁] at hshell₁
  obtain ⟨hshell₂, hU₂_card, -⟩ := hshell₁.step hz hIz
  obtain ⟨d, Sm, Um, hSm, hUm_lt, hk_step, hn_le⟩ :=
    exists_threshold_repairShell hloc (fun _ _ ↦ full_repairShell_card_ge_nonlinear hcard)
      (Fintype.card ι) (by omega) hshell₂ (by omega)
  have hring : 2 * r + (d + 1) * r = (d + 3) * r := by ring
  have hM_le : M ≤ 2 + d := by
    have hlt_idx : M < d + 3 :=
      Nat.lt_of_mul_lt_mul_right (show M * r < (d + 3) * r by omega)
    omega
  have hd_ub := hammingMinDist_le_sub_of_repairShell_nonlinear hMr_pos hcard hSm hUm_lt (by omega)
  have hmul_Mr : M * (r + 1) = M * r + M := by ring
  omega

/-- **Block-partition identity for optimal nonlinear `(n, M * r, r)`-LRCs (`2 ≤ M`)**: if `I_x`
recovers `x`, `I_y` recovers `y`, and `y ∈ insert x I_x`, then `insert y I_y = insert x I_x`. -/
theorem HasLocality.insert_recoveringSet_eq_of_mem_of_hammingMinDist_eq_mul {ι α : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α] [Nontrivial α] {C : Set (ι → α)}
    {M r : ℕ} (hloc : HasLocality C r) (hM : 2 ≤ M) (hr : 1 ≤ r)
    (hcard : Nat.card C = (Fintype.card α) ^ (M * r))
    (hdist : C.hammingMinDist = Fintype.card ι - M * (r + 1) + 2)
    {x y : ι} {Ix Iy : Finset ι} (hIx : IsRecoveringSet C r x Ix)
    (hIy : IsRecoveringSet C r y Iy) (hy : y ∈ insert x Ix) :
    insert y Iy = insert x Ix := by
  have hcard_x : (insert x Ix).card = r + 1 := by
    rw [Finset.card_insert_of_notMem hIx.notMem,
      hloc.card_recoveringSet_eq_of_hammingMinDist_eq_mul hM hr hcard hdist hIx]
  have hcard_y : (insert y Iy).card = r + 1 := by
    rw [Finset.card_insert_of_notMem hIy.notMem,
      hloc.card_recoveringSet_eq_of_hammingMinDist_eq_mul hM hr hcard hdist hIy]
  refine (Finset.eq_of_subset_of_card_le ?_ (by rw [hcard_x, hcard_y])).symm
  intro u hu_x; by_contra hu_not_y
  obtain ⟨Iu, hIu⟩ := hloc u
  have hdisj_uy := hloc.disjoint_insert_recoveringSet_of_hammingMinDist_eq_mul hM hr hcard hdist
    hIy hIu hu_not_y
  by_cases hx_y : x ∈ insert y Iy
  · have hdisj_xu := hloc.disjoint_insert_recoveringSet_of_hammingMinDist_eq_mul hM hr hcard hdist
      hIu hIx (Finset.disjoint_right.mp hdisj_uy hx_y)
    exact Finset.disjoint_left.mp hdisj_xu hu_x (Finset.mem_insert_self u Iu)
  · have hdisj_xy := hloc.disjoint_insert_recoveringSet_of_hammingMinDist_eq_mul hM hr hcard hdist
      hIy hIx hx_y
    exact Finset.disjoint_left.mp hdisj_xy hy (Finset.mem_insert_self y Iy)

/-- **Uniqueness of `r`-recovering sets** in an optimal nonlinear `(n, M * r, r)`-LRC (`2 ≤ M`). -/
theorem HasLocality.recoveringSet_unique_of_hammingMinDist_eq_mul {ι α : Type*} [Fintype ι]
    [Fintype α] [DecidableEq α] [Nontrivial α] {C : Set (ι → α)} {M r : ℕ}
    (hloc : HasLocality C r) (hM : 2 ≤ M) (hr : 1 ≤ r)
    (hcard : Nat.card C = (Fintype.card α) ^ (M * r))
    (hdist : C.hammingMinDist = Fintype.card ι - M * (r + 1) + 2)
    {x : ι} {I₁ I₂ : Finset ι} (hI₁ : IsRecoveringSet C r x I₁)
    (hI₂ : IsRecoveringSet C r x I₂) : I₁ = I₂ := by
  classical
  have hins := hloc.insert_recoveringSet_eq_of_mem_of_hammingMinDist_eq_mul hM hr hcard hdist
    hI₁ hI₂ (Finset.mem_insert_self x I₁)
  simpa only [Finset.erase_insert hI₁.notMem, Finset.erase_insert hI₂.notMem] using
    (congrArg (fun S ↦ S.erase x) hins).symm

/-- **Intra-block repair symmetry** for optimal nonlinear `(n, M * r, r)`-LRCs (`2 ≤ M`): if `I_x`
recovers `x` and `y ∈ insert x I_x`, then `(insert x I_x).erase y` recovers `y`. -/
theorem HasLocality.isRecoveringSet_insert_erase_of_hammingMinDist_eq_mul {ι α : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α] [Nontrivial α] {C : Set (ι → α)}
    {M r : ℕ} (hloc : HasLocality C r) (hM : 2 ≤ M) (hr : 1 ≤ r)
    (hcard : Nat.card C = (Fintype.card α) ^ (M * r))
    (hdist : C.hammingMinDist = Fintype.card ι - M * (r + 1) + 2)
    {x y : ι} {Ix : Finset ι} (hIx : IsRecoveringSet C r x Ix) (hy : y ∈ insert x Ix) :
    IsRecoveringSet C r y ((insert x Ix).erase y) := by
  obtain ⟨Iy, hIy⟩ := hloc y
  rw [← hloc.insert_recoveringSet_eq_of_mem_of_hammingMinDist_eq_mul hM hr hcard hdist hIx hIy hy,
    Finset.erase_insert hIy.notMem]
  exact hIy

/-- **Block-length divisibility `(r + 1) ∣ Fintype.card ι`** for optimal nonlinear
`(n, M * r, r)`-LRCs with `2 ≤ M`. -/
theorem HasLocality.add_one_dvd_card_of_hammingMinDist_eq_mul {ι α : Type*} [Fintype ι]
    [Fintype α] [DecidableEq α] [Nontrivial α] {C : Set (ι → α)} {M r : ℕ}
    (hloc : HasLocality C r) (hM : 2 ≤ M) (hr : 1 ≤ r)
    (hcard : Nat.card C = (Fintype.card α) ^ (M * r))
    (hdist : C.hammingMinDist = Fintype.card ι - M * (r + 1) + 2) :
    (r + 1) ∣ Fintype.card ι := by
  classical
  let R : ι → Finset ι := fun x ↦ insert x (hloc x).choose
  have hR_spec : ∀ x : ι, IsRecoveringSet C r x (hloc x).choose := fun x ↦ (hloc x).choose_spec
  have hR_card : ∀ x : ι, (R x).card = r + 1 := fun x ↦ by
    rw [Finset.card_insert_of_notMem (hR_spec x).notMem,
      hloc.card_recoveringSet_eq_of_hammingMinDist_eq_mul hM hr hcard hdist (hR_spec x)]
  have hR_eq : ∀ x y : ι, y ∈ R x → R y = R x := fun x y hy ↦
    hloc.insert_recoveringSet_eq_of_mem_of_hammingMinDist_eq_mul hM hr hcard hdist
      (hR_spec x) (hR_spec y) hy
  let blocks : Finset (Finset ι) := Finset.univ.image R
  have hpdisj : (blocks : Set (Finset ι)).PairwiseDisjoint id := fun B₁ hB₁ B₂ hB₂ hne ↦ by
    obtain ⟨x₁, -, rfl⟩ := Finset.mem_image.mp hB₁
    obtain ⟨x₂, -, rfl⟩ := Finset.mem_image.mp hB₂
    exact Finset.disjoint_left.mpr fun y hy₁ hy₂ ↦ hne (by rw [← hR_eq x₁ y hy₁, ← hR_eq x₂ y hy₂])
  have hbiU : blocks.biUnion id = Finset.univ := by
    ext x; simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
    exact ⟨R x, Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩, Finset.mem_insert_self x _⟩
  refine ⟨blocks.card, ?_⟩
  calc Fintype.card ι = (blocks.biUnion id).card := by rw [hbiU, Finset.card_univ]
    _ = ∑ B ∈ blocks, B.card := Finset.card_biUnion hpdisj
    _ = ∑ _B ∈ blocks, (r + 1) := Finset.sum_congr rfl fun B hB ↦ by
        obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hB; exact hR_card x
    _ = (r + 1) * blocks.card := by simp [Nat.mul_comm]

/-- **Repair-independent subsets for optimal nonlinear `(n, M * r, r)`-LRCs (`2 ≤ M`)**: every
`A : Finset ι` contains a subset `A' ⊆ A` of cardinality `⌈(A.card : ℚ) / (r + 1)⌉₊` such that
every `i ∈ A'` admits an `r`-recovering set disjoint from `A'`. -/
theorem HasLocality.exists_subset_disjoint_recoveringSet_of_hammingMinDist_eq_mul {ι α : Type*}
    [Fintype ι] [Fintype α] [DecidableEq α] [Nontrivial α] {C : Set (ι → α)}
    {M r : ℕ} (hloc : HasLocality C r) (hM : 2 ≤ M) (hr : 1 ≤ r)
    (hcard : Nat.card C = (Fintype.card α) ^ (M * r))
    (hdist : C.hammingMinDist = Fintype.card ι - M * (r + 1) + 2) (A : Finset ι) :
    ∃ A' ⊆ A, A'.card = ⌈(A.card : ℚ) / (r + 1)⌉₊ ∧
      ∀ i ∈ A', ∃ I : Finset ι, IsRecoveringSet C r i I ∧ Disjoint I A' := by
  classical
  refine exists_subset_disjoint_recoveringSet_of_symmetric_cover fun a _ ↦ ?_
  obtain ⟨Ia, hIa⟩ := hloc a
  have hcard_R : (insert a Ia).card ≤ r + 1 := by
    rw [Finset.card_insert_of_notMem hIa.notMem]; exact Nat.add_le_add_right hIa.card_le 1
  exact ⟨insert a Ia, Finset.mem_insert_self a Ia, hcard_R, fun x hx ↦
    ⟨(insert a Ia).erase x, Finset.erase_subset _ _, Finset.notMem_erase _ _,
      hloc.isRecoveringSet_insert_erase_of_hammingMinDist_eq_mul hM hr hcard hdist hIa hx⟩⟩

/-- **`IsOptimalLRC` repair-independent subset theorem for `k = M * r` (`2 ≤ M`)**. -/
theorem IsOptimalLRC.exists_subset_disjoint_recoveringSet_of_mul {ι α : Type*} [Fintype ι]
    [Fintype α] [DecidableEq α] [Nontrivial α] {C : Set (ι → α)} {M r : ℕ}
    (hopt : IsOptimalLRC C (M * r) r) (hM : 2 ≤ M) (A : Finset ι) :
    ∃ A' ⊆ A, A'.card = ⌈(A.card : ℚ) / (r + 1)⌉₊ ∧
      ∀ i ∈ A', ∃ I : Finset ι, IsRecoveringSet C r i I ∧ Disjoint I A' := by
  obtain ⟨⟨hr, -, -, hcard, hloc⟩, hdist⟩ := hopt
  rw [nat_ceil_mul_div_cancel_right hr] at hdist
  have hdist' : C.hammingMinDist = Fintype.card ι - M * (r + 1) + 2 := by
    have hmul : M * (r + 1) = M * r + M := by ring
    rw [hmul, ← Nat.sub_sub]; exact hdist
  exact hloc.exists_subset_disjoint_recoveringSet_of_hammingMinDist_eq_mul hM hr hcard hdist' A

end RepairIndependentSubsets

/-! ### MDS codes and Tamo–Barg evaluation codes as optimal LRCs -/

section MDSAndTamoBargOptimality

private lemma hasLocality_of_hammingMinDist_eq_mds {ι α : Type*} [Fintype ι] [DecidableEq α]
    {C : Set (ι → α)} {k : ℕ} (hkn : k < Fintype.card ι)
    (hdist : C.hammingMinDist = Fintype.card ι - k + 1) : HasLocality C k := by
  classical
  intro i
  have her_card : k ≤ (Finset.univ.erase i).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]; omega
  obtain ⟨I, hI_sub, hI_card⟩ := Finset.exists_subset_card_eq her_card
  have hi_not : i ∉ I := fun hm ↦ (Finset.mem_erase.mp (hI_sub hm)).1 rfl
  refine ⟨I, hi_not, hI_card.le, fun c₁ hc₁ c₂ hc₂ heq ↦ ?_⟩
  have hcompl_lt : ((I : Set ι)ᶜ).ncard < C.hammingMinDist := by
    have hsum := Set.ncard_add_ncard_compl (I : Set ι)
    rw [Nat.card_eq_fintype_card, Set.ncard_coe_finset, hI_card] at hsum; omega
  have hc_eq : (⟨c₁, hc₁⟩ : C) = ⟨c₂, hc₂⟩ :=
    Set.injective_restrict_of_ncard_compl_lt_hammingMinDist hcompl_lt
        (funext fun j ↦ heq j.val j.property)
  exact congrFun (congrArg Subtype.val hc_eq) i

/-- Every nonlinear code `C : Set (ι → α)` over a finite alphabet with `1 ≤ k < #ι`,
`Nat.card C = (#α) ^ k`, and `C.hammingMinDist = #ι - k + 1` is an optimal `(n, k, k)`-LRC. -/
theorem isOptimalLRC_of_hammingMinDist_eq_mds {ι α : Type*} [Fintype ι] [Fintype α]
    [DecidableEq α] {C : Set (ι → α)} {k : ℕ} (hk : 1 ≤ k) (hkn : k < Fintype.card ι)
    (hcard : Nat.card C = (Fintype.card α) ^ k)
    (hdist : C.hammingMinDist = Fintype.card ι - k + 1) : IsOptimalLRC C k k := by
  have hceil : ⌈(k : ℚ) / k⌉₊ = 1 := by
    have hk0 : (k : ℚ) ≠ 0 := by positivity
    rw [div_self hk0, Nat.ceil_one]
  refine ⟨⟨hk, le_rfl, hkn.le, hcard, hasLocality_of_hammingMinDist_eq_mds hkn hdist⟩, ?_⟩
  rw [hceil, hdist]; omega

/-- Every proper nonzero MDS linear code (`1 ≤ Module.finrank F C < Fintype.card ι`) over an
arbitrary field `F` is an optimal linear `[n, k, k]`-LRC (`k = Module.finrank F C`). -/
theorem isOptimalLinearLRC_of_isMDS {F ι : Type*} [Field F] [DecidableEq F] [Fintype ι]
    {C : LinearCode F ι} (h : IsMDS C) (hk : 1 ≤ Module.finrank F C)
    (hkn : Module.finrank F C < Fintype.card ι) :
    IsOptimalLinearLRC C (Module.finrank F C) (Module.finrank F C) := by
  have hceil : ⌈(Module.finrank F C : ℚ) / Module.finrank F C⌉₊ = 1 := by
    have hk0 : (Module.finrank F C : ℚ) ≠ 0 := by positivity
    rw [div_self hk0, Nat.ceil_one]
  refine ⟨⟨hk, le_rfl, hkn.le, rfl,
    hasLocality_of_hammingMinDist_eq_mds hkn h.hammingMinDist_eq⟩, ?_⟩
  rw [hceil, h.hammingMinDist_eq]; omega

/-- **All-symbol locality `r` of Tamo–Barg evaluation codes**: if `g` is a good polynomial of
locality `r` on `B : Fin m → Finset F` and `α : ι → F` is injective into `⋃ t, B t` with
`Fintype.card ι = m * (r + 1)`, then `tamoBargCode α v g k r` has locality `r` for every `k`. -/
theorem hasLocality_tamoBargCode {F ι : Type*} [Field F] [Fintype ι] {m k r : ℕ}
    {B : Fin m → Finset F} {g : F[X]} (hg : IsGoodPoly B r g) {α : ι → F}
    (hα : Function.Injective α) (hcov : ∀ idx : ι, ∃ t : Fin m, α idx ∈ B t)
    (hcard : Fintype.card ι = m * (r + 1)) (v : ι → Fˣ) :
    HasLocality (tamoBargCode α v g k r : Set (ι → F)) r := by
  classical
  let U : Finset F := Finset.univ.biUnion B
  have hU_card : U.card = m * (r + 1) := by
    rw [Finset.card_biUnion (fun _ _ _ _ hij ↦ hg.pairwiseDisjoint hij)]; simp [hg.card_block]
  have himg_sub : Finset.univ.image α ⊆ U := fun x hx ↦ by
    obtain ⟨idx, -, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨t, ht⟩ := hcov idx; exact Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ t, ht⟩
  have himg_eq : Finset.univ.image α = U := Finset.eq_of_subset_of_card_le himg_sub
    (by rw [Finset.card_image_of_injective _ hα, Finset.card_univ, hcard, hU_card])
  intro idx₀; obtain ⟨t₀, ht₀⟩ := hcov idx₀
  let I : Finset ι := (Finset.univ.erase idx₀).filter fun j ↦ α j ∈ B t₀
  have hbij : Set.BijOn α (I : Set ι) (↑((B t₀).erase (α idx₀)) : Set F) := by
    refine ⟨fun j hj ↦ ?_, hα.injOn, fun b hb ↦ ?_⟩
    · simp only [I, Finset.mem_coe, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ,
        and_true] at hj
      exact Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hα.ne hj.1, hj.2⟩)
    · obtain ⟨hb_ne, hb_mem⟩ := Finset.mem_erase.mp (Finset.mem_coe.mp hb)
      have hb_U : b ∈ U := Finset.mem_biUnion.mpr ⟨t₀, Finset.mem_univ t₀, hb_mem⟩
      rw [← himg_eq] at hb_U; obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hb_U
      exact ⟨j, Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_erase.mpr ⟨fun heq ↦ hb_ne (congrArg α heq), Finset.mem_univ j⟩, hb_mem⟩), rfl⟩
  have hI_card : I.card = r := by
    have hcard_eq : I.card = ((B t₀).erase (α idx₀)).card :=
      Finset.card_bij (fun j _ ↦ α j) (fun _ hj ↦ hbij.mapsTo hj)
        (fun _ h₁ _ h₂ ↦ hbij.injOn h₁ h₂)
        (fun b hb ↦ let ⟨j, hj, hjb⟩ := hbij.surjOn hb; ⟨j, hj, hjb⟩)
    rw [hcard_eq, Finset.card_erase_of_mem ht₀, hg.card_block t₀, Nat.add_sub_cancel]
  exact ⟨I, by simp [I], hI_card.le, fun _ hc₁ _ hc₂ heq ↦
    tamoBargCode_eq_of_bijOn_erase (hg.const_on_block t₀) (hg.card_block t₀) ht₀ hbij hc₁ hc₂ heq⟩

/-- **Exact minimum Hamming distance of Tamo–Barg evaluation codes**: when `1 ≤ k ≤ m`, `1 ≤ r`,
`g` is a good polynomial of locality `r` on `B : Fin m → Finset F`, and `α : ι → F` is injective
into `⋃ t, B t` with `Fintype.card ι = m * (r + 1)`,
`(tamoBargCode α v g k r : Set (ι → F)).hammingMinDist = Fintype.card ι - k * (r + 1) + 2`. -/
theorem hammingMinDist_tamoBargCode {F ι : Type*} [Field F] [DecidableEq F] [Fintype ι]
    {m k r : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r) (hkm : k ≤ m) {B : Fin m → Finset F} {g : F[X]}
    (hg : IsGoodPoly B r g) {α : ι → F} (hα : Function.Injective α)
    (hcov : ∀ idx : ι, ∃ t : Fin m, α idx ∈ B t) (hcard : Fintype.card ι = m * (r + 1))
    (v : ι → Fˣ) :
    (tamoBargCode α v g k r : Set (ι → F)).hammingMinDist = Fintype.card ι - k * (r + 1) + 2 := by
  have hn : k * (r + 1) ≤ Fintype.card ι := hcard ▸ Nat.mul_le_mul_right (r + 1) hkm
  apply le_antisymm
  · have hloc := hasLocality_tamoBargCode (k := k) hg hα hcov hcard v
    have hub := hloc.hammingMinDist_le_of_linearCode
      (Nat.mul_pos hk hr) hr (finrank_tamoBargCode hα v hg.natDegree_eq hn)
    rw [nat_ceil_mul_div_cancel_right hr] at hub
    have hmul : k * (r + 1) = k * r + k := by ring
    rw [hmul, ← Nat.sub_sub]; exact hub
  · exact card_sub_le_hammingMinDist_tamoBargCode hα v hk hr hg.natDegree_eq hn

/-- **Optimal linear LRC property of Tamo–Barg evaluation codes**: under the hypotheses of
`hammingMinDist_tamoBargCode`, `tamoBargCode α v g k r` is an optimal linear `[n, k * r, r]`-LRC. -/
theorem isOptimalLinearLRC_tamoBargCode {F ι : Type*} [Field F] [DecidableEq F] [Fintype ι]
    {m k r : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r) (hkm : k ≤ m) {B : Fin m → Finset F} {g : F[X]}
    (hg : IsGoodPoly B r g) {α : ι → F} (hα : Function.Injective α)
    (hcov : ∀ idx : ι, ∃ t : Fin m, α idx ∈ B t) (hcard : Fintype.card ι = m * (r + 1))
    (v : ι → Fˣ) : IsOptimalLinearLRC (tamoBargCode α v g k r) (k * r) r := by
  have hn : k * (r + 1) ≤ Fintype.card ι := hcard ▸ Nat.mul_le_mul_right (r + 1) hkm
  have hr_le_kr : r ≤ k * r := by simpa using Nat.mul_le_mul_right r hk
  refine ⟨⟨hr, hr_le_kr, by nlinarith, finrank_tamoBargCode hα v hg.natDegree_eq hn,
    hasLocality_tamoBargCode (k := k) hg hα hcov hcard v⟩, ?_⟩
  rw [hammingMinDist_tamoBargCode hk hr hkm hg hα hcov hcard v, nat_ceil_mul_div_cancel_right hr]
  have hmul : k * (r + 1) = k * r + k := by ring
  rw [hmul, ← Nat.sub_sub]

/-- **Optimal `(n, k * r, r)`-LRC property of Tamo–Barg evaluation codes** over a finite field. -/
theorem isOptimalLRC_tamoBargCode {F ι : Type*} [Field F] [DecidableEq F] [Fintype F]
    [Fintype ι] {m k r : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r) (hkm : k ≤ m)
    {B : Fin m → Finset F} {g : F[X]} (hg : IsGoodPoly B r g) {α : ι → F}
    (hα : Function.Injective α) (hcov : ∀ idx : ι, ∃ t : Fin m, α idx ∈ B t)
    (hcard : Fintype.card ι = m * (r + 1)) (v : ι → Fˣ) :
    IsOptimalLRC (tamoBargCode α v g k r : Set (ι → F)) (k * r) r :=
  isOptimalLRC_coe_linearCode_iff.mpr (isOptimalLinearLRC_tamoBargCode hk hr hkm hg hα hcov hcard v)

end MDSAndTamoBargOptimality

/-! ### Concrete witnesses and hypothesis sharpness over arbitrary fields and `ZMod 7` -/

section ConcreteWitnesses

/-- Over any field `F`, `singleParityCheckCode F (Fin 4)` is an optimal linear `[4, 3, 3]`-LRC. -/
theorem isOptimalLinearLRC_singleParityCheckCode_fin_four {F : Type*} [Field F] [DecidableEq F] :
    IsOptimalLinearLRC (singleParityCheckCode F (Fin 4)) 3 3 := by
  have hmds : IsMDS (singleParityCheckCode F (Fin 4)) := isMDS_singleParityCheckCode (by simp)
  have hdim : Module.finrank F (singleParityCheckCode F (Fin 4)) = 3 := by
    rw [finrank_singleParityCheckCode, Fintype.card_fin]
  have hopt :=
    isOptimalLinearLRC_of_isMDS hmds (by omega) (by rw [hdim, Fintype.card_fin]; omega)
  rwa [hdim] at hopt

/-- Sharpness of the LRC rate bound: over any field `F`, `singleParityCheckCode F (Fin 4)` has
dimension `3` and locality `3`, and does **not** have locality `2` (`3 * 3 > 4 * 2`). -/
theorem not_hasLocality_singleParityCheckCode_fin_four {F : Type*} [Field F] :
    ¬ HasLocality (singleParityCheckCode F (Fin 4) : Set (Fin 4 → F)) 2 := fun hloc ↦ by
  have hdim : Module.finrank F (singleParityCheckCode F (Fin 4)) = 3 := by
    rw [finrank_singleParityCheckCode, Fintype.card_fin]
  have hrate := hloc.mul_succ_le_card_mul_of_linearCode hdim
  rw [Fintype.card_fin] at hrate; omega

/-- Local primality fact for `7` used in the concrete `ZMod 7` optimal-LRC witnesses. -/
local instance instFactPrimeSevenBasic : Fact (Nat.Prime 7) := ⟨by decide⟩

private lemma mem_zmodSevenGoodBlock_of_unit (u : (ZMod 7)ˣ) :
    ∃ t : Fin 2, (u : ZMod 7) ∈ zmodSevenGoodBlock t := by
  suffices ∀ x : ZMod 7, x ≠ 0 →
      x ∈ ({1, 2, 4} : Finset (ZMod 7)) ∨ x ∈ ({3, 6, 5} : Finset (ZMod 7)) by
    rcases this (u : ZMod 7) (Units.ne_zero u) with h0 | h1
    · exact ⟨0, by rwa [zmodSevenGoodBlock_def]⟩
    · exact ⟨1, by rwa [zmodSevenGoodBlock_def]⟩
  decide

/-- **Non-MDS optimal linear `[6, 4, 2]`-LRC witness over `ZMod 7`**: the unweighted Tamo–Barg code
on `(ZMod 7)ˣ` with `g(X) = X ^ 3` (`k = 2`, `r = 2`) is an optimal linear `[6, 4, 2]`-LRC. -/
theorem isOptimalLinearLRC_tamoBargCode_zmod_seven :
    IsOptimalLinearLRC
      (tamoBargCode (Units.val : (ZMod 7)ˣ → ZMod 7) 1 (Polynomial.X ^ 3) 2 2) 4 2 :=
  isOptimalLinearLRC_tamoBargCode (m := 2) (k := 2) (r := 2) (by omega) (by omega) le_rfl
    isGoodPoly_X_pow_three_zmod_seven Units.val_injective mem_zmodSevenGoodBlock_of_unit
    (by decide) 1

/-- Finite-alphabet `IsOptimalLRC` version of `isOptimalLinearLRC_tamoBargCode_zmod_seven`. -/
theorem isOptimalLRC_tamoBargCode_zmod_seven :
    IsOptimalLRC
      (tamoBargCode (Units.val : (ZMod 7)ˣ → ZMod 7) 1 (Polynomial.X ^ 3) 2 2 :
        Set ((ZMod 7)ˣ → ZMod 7)) 4 2 :=
  isOptimalLRC_coe_linearCode_iff.mpr isOptimalLinearLRC_tamoBargCode_zmod_seven

/-- The `[6, 4, 2]_7` unweighted Tamo–Barg code on `(ZMod 7)ˣ` has exact minimum distance `2`. -/
theorem hammingMinDist_tamoBargCode_zmod_seven :
    (tamoBargCode (Units.val : (ZMod 7)ˣ → ZMod 7) 1 (Polynomial.X ^ 3) 2 2 :
      Set ((ZMod 7)ˣ → ZMod 7)).hammingMinDist = 2 := by
  have h := hammingMinDist_tamoBargCode (m := 2) (k := 2) (r := 2) (by omega) (by omega) le_rfl
    isGoodPoly_X_pow_three_zmod_seven Units.val_injective mem_zmodSevenGoodBlock_of_unit
    (by decide) (1 : (ZMod 7)ˣ → (ZMod 7)ˣ)
  have hcard : Fintype.card (ZMod 7)ˣ = 6 := by decide
  rwa [hcard] at h

/-- Over `ZMod 7`, `singleParityCheckCode (ZMod 7) (Fin 4)` has locality `3` and not `2`. -/
theorem hasLocality_three_and_not_two_singleParityCheckCode_zmod_seven :
    HasLocality (singleParityCheckCode (ZMod 7) (Fin 4) : Set (Fin 4 → ZMod 7)) 3 ∧
      ¬ HasLocality (singleParityCheckCode (ZMod 7) (Fin 4) : Set (Fin 4 → ZMod 7)) 2 :=
  ⟨isOptimalLinearLRC_singleParityCheckCode_fin_four.1.2.2.2.2,
    not_hasLocality_singleParityCheckCode_fin_four⟩

/-- **Sharpness of `2 ≤ M` in the block-partition theorem**: the `[5, 3, 3]_7` Reed–Solomon code on
`Fin 5` is an optimal `(5, 1 * 3, 3)`-LRC (`M = 1`, `r = 3`), yet `4` does not divide `5`. -/
theorem exists_isOptimalLRC_one_mul_and_not_add_one_dvd_card :
    ∃ C : Set (Fin 5 → ZMod 7), IsOptimalLRC C (1 * 3) 3 ∧ ¬ (3 + 1) ∣ Fintype.card (Fin 5) := by
  let α : Fin 5 → ZMod 7 := fun i ↦ (i.val : ZMod 7)
  have hα : Function.Injective α := by decide
  have hmds : IsMDS (reedSolomonCode α 3) := isMDS_reedSolomonCode hα (by simp) (by simp)
  have hdim : Module.finrank (ZMod 7) (reedSolomonCode α 3) = 3 :=
    finrank_reedSolomonCode hα (by simp)
  have hopt_lin : IsOptimalLinearLRC (reedSolomonCode α 3) 3 3 := by
    have h :=
      isOptimalLinearLRC_of_isMDS hmds (by omega) (by rw [hdim, Fintype.card_fin]; omega)
    rwa [hdim] at h
  refine ⟨(reedSolomonCode α 3 : Set (Fin 5 → ZMod 7)), ?_, by decide⟩
  simpa only [one_mul] using isOptimalLRC_coe_linearCode_iff.mpr hopt_lin

end ConcreteWitnesses

end InformationTheory
