module

public import PaperLib.SetTheory.BanachBiorthogonalConsistency.DeltaSystem

/-!
# Uncountable Fiber Dichotomy and Finite-Support Root-Agreement Extraction

This module develops uncountable fiber-section extraction and simultaneous finite-support coordinate
root-agreement extraction (building on Shanin's uncountable sunflower lemma from
`PaperLib.SetTheory.BanachBiorthogonalConsistency.DeltaSystem`) used in chain-condition and
Knaster-poset proofs in forcing:

1. **Uncountable fiber dichotomy and injective section extraction**:
   for any uncountable set `S : Set α` and map `f : α → β`, either some fiber `S ∩ f ⁻¹' {b}` over
   `b ∈ f '' S` is uncountable or the image `f '' S` is uncountable
   (`Set.exists_uncountable_fiber_or_uncountable_image`). When every fiber `S ∩ f ⁻¹' {b}` is
   countable, choosing a section over `f '' S` produces an uncountable subset `T ⊆ S` on which `f`
   is injective (`Set.exists_uncountable_injOn_of_countable_fibers`).
2. **Root-agreement extraction for finite-support countable coordinates**:
   given an uncountable index set `S : Set ι`, finite supports `supp : ι → Set α`, and coordinate
   assignments `val : ι → ∀ a, β a` into countable types `β a` whose `(supp, restriction)` fibers
   in `S` are countable (in particular, when elements of `S` are determined by their support and
   values on that support), there exist a finite core `r : Set α` and an uncountable subset
   `T ⊆ S` such that any two distinct `i, j ∈ T` satisfy `supp i ∩ supp j = r` and agree on `r`
   (`Forcing.exists_uncountable_sunflower_agree_on_core`,
   `Forcing.exists_uncountable_sunflower_agree_on_core_of_ext`).
3. **Concrete `[Nontrivial]` witnesses**:
   on `Set (ℕ → Bool)`, the family `{{f} | f : ℕ → Bool}` of singletons over Cantor space is an
   uncountable pairwise disjoint sunflower with core `∅`, whereas on `Set ℕ` the strictly
   increasing chain `{Set.Iio n | n : ℕ}` of finite initial segments is infinite and fails to be a
   sunflower.

## Main declarations

- `Set.exists_uncountable_fiber_or_uncountable_image`: uncountable fiber vs. uncountable image
  dichotomy for maps on uncountable sets.
- `Set.exists_uncountable_injOn_of_countable_fibers`: extraction of an uncountable subset on which
  a countable-fiber map is injective.
- `Forcing.exists_uncountable_sunflower_agree_on_core`,
  `Forcing.exists_uncountable_sunflower_agree_on_core_of_ext`: simultaneous finite-support
  sunflower and root-value agreement extraction over countable coordinate types.
- `Set.not_countable_range_singleton_cantor`, `Set.isSunflowerWithCore_range_singleton_cantor`,
  `Set.exists_nontrivial_uncountable_isSunflowerWithCore_cantor`,
  `Set.infinite_range_Iio_nat`, `Set.not_isSunflower_range_Iio_nat`,
  `Set.exists_nontrivial_infinite_finite_not_isSunflower_nat`: concrete `[Nontrivial]` positive and
  negative infinite set-family witnesses.
-/

@[expose] public section

namespace Set

section UncountableFibers

variable {α β : Type*}

/-- **Uncountable Fiber-or-Image Dichotomy**: for any uncountable set `S : Set α` and any function
`f : α → β`, either there exists `b ∈ f '' S` whose restricted fiber `S ∩ f ⁻¹' {b}` is
uncountable, or the image `f '' S` is uncountable. -/
theorem exists_uncountable_fiber_or_uncountable_image {S : Set α} (hS : ¬ S.Countable)
    (f : α → β) :
    (∃ b ∈ f '' S, ¬ (S ∩ f ⁻¹' {b}).Countable) ∨ ¬ (f '' S).Countable := by
  by_contra! h
  obtain ⟨hfib, himg⟩ := h
  have hcov : S = ⋃ b ∈ f '' S, (S ∩ f ⁻¹' {b}) := by
    ext x
    simp only [mem_iUnion, mem_image, mem_inter_iff, mem_preimage, mem_singleton_iff]
    exact ⟨fun hx ↦ ⟨f x, ⟨x, hx, rfl⟩, hx, rfl⟩, fun ⟨_, _, hx, _⟩ ↦ hx⟩
  rw [hcov] at hS
  exact hS (himg.biUnion hfib)

/-- **Uncountable Injective Section Extraction**: if `S : Set α` is uncountable and every fiber
`S ∩ f ⁻¹' {b}` over `b ∈ f '' S` is countable, then `S` contains an uncountable subset `T ⊆ S` on
which `f` is injective. -/
theorem exists_uncountable_injOn_of_countable_fibers {S : Set α} (hS : ¬ S.Countable)
    {f : α → β} (hfib : ∀ b ∈ f '' S, (S ∩ f ⁻¹' {b}).Countable) :
    ∃ T ⊆ S, ¬ T.Countable ∧ T.InjOn f := by
  have himg : ¬ (f '' S).Countable := by
    rcases exists_uncountable_fiber_or_uncountable_image hS f with ⟨b, hb, hbf⟩ | himg
    · exact absurd (hfib b hb) hbf
    · exact himg
  have hmem : ∀ y : f '' S, ∃ x ∈ S, f x = y.val := fun y ↦ y.property
  choose σ hσS hσf using hmem
  let T : Set α := range σ
  have hT_sub : T ⊆ S := by
    rintro _ ⟨y, rfl⟩
    exact hσS y
  have hT_img : f '' S ⊆ f '' T := by
    intro b hb
    exact ⟨σ ⟨b, hb⟩, ⟨⟨b, hb⟩, rfl⟩, hσf ⟨b, hb⟩⟩
  have hT_uncount : ¬ T.Countable := fun hTc ↦ himg ((hTc.image f).mono hT_img)
  have hT_inj : T.InjOn f := by
    rintro _ ⟨y₁, rfl⟩ _ ⟨y₂, rfl⟩ hfeq
    have hy : y₁ = y₂ := Subtype.ext ((hσf y₁).symm.trans (hfeq.trans (hσf y₂)))
    exact congrArg σ hy
  exact ⟨T, hT_sub, hT_uncount, hT_inj⟩

end UncountableFibers

end Set

namespace Forcing

section RootAgreement

variable {ι α : Type*} {β : α → Type*} [∀ a, Countable (β a)]

/-- **Finite-Support Root-Agreement Extraction**: let `S : Set ι` be uncountable, `supp : ι → Set α`
assign a finite support to each `i ∈ S`, and `val : ι → ∀ a, β a` assign values in countable
coordinate types `β a` such that for each finite `F : Set α` and restriction `g : ∀ x : F, β x.1`,
only countably many `i ∈ S` have support `F` and agree with `g` on `F`. Then there exist a finite
core `r : Set α` and an uncountable subset `T ⊆ S` such that any two distinct `i, j ∈ T` satisfy
`supp i ∩ supp j = r` and `val i a = val j a` for every `a ∈ r`. -/
theorem exists_uncountable_sunflower_agree_on_core {S : Set ι} (hS : ¬ S.Countable)
    {supp : ι → Set α} (hfin : ∀ i ∈ S, (supp i).Finite) (val : ι → ∀ a, β a)
    (hfib : ∀ F : Set α, F.Finite → ∀ g : ∀ x : F, β x.val,
      {i ∈ S | supp i = F ∧ ∀ x : F, val i x.val = g x}.Countable) :
    ∃ r : Set α, r.Finite ∧ ∃ T ⊆ S, ¬ T.Countable ∧
      ∀ ⦃i⦄, i ∈ T → ∀ ⦃j⦄, j ∈ T → i ≠ j →
        supp i ∩ supp j = r ∧ ∀ a ∈ r, val i a = val j a := by
  have hsupp_fib : ∀ F ∈ supp '' S, (S ∩ supp ⁻¹' {F}).Countable := by
    rintro F ⟨i₀, hi₀, rfl⟩
    let F₀ : Set α := supp i₀
    have hF₀ : F₀.Finite := hfin i₀ hi₀
    have hF₀_sub : Finite F₀ := hF₀.to_subtype
    have hcov : S ∩ supp ⁻¹' {F₀} ⊆
        ⋃ g : (∀ x : F₀, β x.val), {i ∈ S | supp i = F₀ ∧ ∀ x : F₀, val i x.val = g x} := by
      rintro i ⟨hiS, hisupp : supp i = F₀⟩
      exact Set.mem_iUnion.mpr ⟨fun x ↦ val i x.val, hiS, hisupp, fun _ ↦ rfl⟩
    exact (Set.countable_iUnion (hfib F₀ hF₀)).mono hcov
  obtain ⟨S₁, hS₁_sub, hS₁_uncount, hS₁_inj⟩ :=
    Set.exists_uncountable_injOn_of_countable_fibers hS hsupp_fib
  have hℱ_uncount : ¬ (supp '' S₁).Countable := fun hcnt ↦
    hS₁_uncount (Set.countable_of_injective_of_countable_image hS₁_inj hcnt)
  have hℱ_fin : ∀ A ∈ supp '' S₁, A.Finite := by
    rintro _ ⟨i, hi, rfl⟩
    exact hfin i (hS₁_sub hi)
  obtain ⟨r, 𝒮, hr_fin, h𝒮_sub, h𝒮_uncount, h𝒮_sun⟩ :=
    Set.exists_uncountable_isSunflowerWithCore_of_finite hℱ_uncount hℱ_fin
  let S₂ : Set ι := {i ∈ S₁ | supp i ∈ 𝒮}
  have h𝒮_cov : 𝒮 ⊆ supp '' S₂ := by
    intro A hA
    obtain ⟨i, hiS₁, rfl⟩ := h𝒮_sub hA
    exact ⟨i, ⟨hiS₁, hA⟩, rfl⟩
  have hS₂_uncount : ¬ S₂.Countable := fun hcnt ↦
    h𝒮_uncount ((hcnt.image supp).mono h𝒮_cov)
  have hr_sub : Finite r := hr_fin.to_subtype
  let res : ι → ∀ x : r, β x.val := fun i x ↦ val i x.val
  rcases Set.exists_uncountable_fiber_or_uncountable_image hS₂_uncount res with
    ⟨g, -, hg_uncount⟩ | hres_uncount
  · refine ⟨r, hr_fin, S₂ ∩ res ⁻¹' {g}, fun i hi ↦ hS₁_sub hi.1.1, hg_uncount, ?_⟩
    intro i hi j hj hij
    have hiS₂ : i ∈ S₂ := hi.1
    have hjS₂ : j ∈ S₂ := hj.1
    have hsupp_ne : supp i ≠ supp j := fun heq ↦ hij (hS₁_inj hiS₂.1 hjS₂.1 heq)
    have hcap : supp i ∩ supp j = r :=
      PaperLib.Sunflower.isSunflowerWithCore_iff.mp h𝒮_sun hiS₂.2 hjS₂.2 hsupp_ne
    refine ⟨hcap, fun a ha ↦ ?_⟩
    have hgi : res i = g := hi.2
    have hgj : res j = g := hj.2
    exact congrFun (hgi.trans hgj.symm) ⟨a, ha⟩
  · exact absurd (Set.to_countable _) hres_uncount

/-- **Extensional Finite-Support Root-Agreement Extraction**: specialization of
`Forcing.exists_uncountable_sunflower_agree_on_core` when elements of `S` are uniquely determined by
their finite support `supp i` together with the values `val i a` for `a ∈ supp i` (so every
`(supp, restriction)` fiber in `S` is a subsingleton). -/
theorem exists_uncountable_sunflower_agree_on_core_of_ext {S : Set ι} (hS : ¬ S.Countable)
    {supp : ι → Set α} (hfin : ∀ i ∈ S, (supp i).Finite) (val : ι → ∀ a, β a)
    (hext : ∀ ⦃i⦄, i ∈ S → ∀ ⦃j⦄, j ∈ S →
      (supp i = supp j ∧ ∀ a ∈ supp i, val i a = val j a) → i = j) :
    ∃ r : Set α, r.Finite ∧ ∃ T ⊆ S, ¬ T.Countable ∧
      ∀ ⦃i⦄, i ∈ T → ∀ ⦃j⦄, j ∈ T → i ≠ j →
        supp i ∩ supp j = r ∧ ∀ a ∈ r, val i a = val j a := by
  refine exists_uncountable_sunflower_agree_on_core hS hfin val fun F _ g ↦ ?_
  refine Set.Subsingleton.countable fun i hi j hj ↦ hext hi.1 hj.1 ⟨hi.2.1.trans hj.2.1.symm, ?_⟩
  intro a ha
  have haF : a ∈ F := hi.2.1 ▸ ha
  exact (hi.2.2 ⟨a, haF⟩).trans (hj.2.2 ⟨a, haF⟩).symm

end RootAgreement

end Forcing

section Witnesses

/-- The family `{{f} | f : ℕ → Bool}` of singleton subsets of Cantor space `ℕ → Bool` is
uncountable. -/
theorem Set.not_countable_range_singleton_cantor :
    ¬ (Set.range fun f : ℕ → Bool ↦ ({f} : Set (ℕ → Bool))).Countable := by
  classical
  intro hcnt
  have hinj : Function.Injective fun g : Set ℕ ↦ ({fun n ↦ decide (n ∈ g)} : Set (ℕ → Bool)) := by
    intro g₁ g₂ h
    have hf : (fun n ↦ decide (n ∈ g₁)) = fun n ↦ decide (n ∈ g₂) := Set.singleton_injective h
    ext n
    simpa [decide_eq_decide] using congrFun hf n
  have hsub :
      (Set.range fun g : Set ℕ ↦ ({fun n ↦ decide (n ∈ g)} : Set (ℕ → Bool))) ⊆
        Set.range fun f : ℕ → Bool ↦ ({f} : Set (ℕ → Bool)) := by
    rintro _ ⟨g, rfl⟩
    exact ⟨fun n ↦ decide (n ∈ g), rfl⟩
  have hcnt_set : Countable (Set ℕ) := by
    have hcnt_rng := hcnt.mono hsub
    rw [← Set.countable_coe_iff] at hcnt_rng
    exact (Set.rangeFactorization_injective.mpr hinj).countable
  obtain ⟨e, he⟩ := exists_injective_nat (Set ℕ)
  exact Function.cantor_injective e he

/-- The family `{{f} | f : ℕ → Bool}` of singleton subsets of Cantor space is a pairwise disjoint
sunflower with core `∅`. -/
theorem Set.isSunflowerWithCore_range_singleton_cantor :
    PaperLib.Sunflower.IsSunflowerWithCore (∅ : Set (ℕ → Bool))
      (Set.range fun f : ℕ → Bool ↦ ({f} : Set (ℕ → Bool))) := by
  rw [PaperLib.Sunflower.isSunflowerWithCore_iff]
  rintro _ ⟨f, rfl⟩ _ ⟨g, rfl⟩ hne
  have hfg : f ≠ g := fun h ↦ hne (congrArg singleton h)
  change ({f} : Set (ℕ → Bool)) ∩ {g} = ∅
  exact Set.singleton_inter_eq_empty.mpr (by simpa using hfg)

/-- Non-vacuity witness on the `[Nontrivial]` carrier `Set (ℕ → Bool)`: `{{f} | f : ℕ → Bool}` is
an uncountable family of finite sets forming a sunflower with core `∅`. -/
theorem Set.exists_nontrivial_uncountable_isSunflowerWithCore_cantor :
    ∃ 𝒮 : Set (Set (ℕ → Bool)),
      Nontrivial (Set (ℕ → Bool)) ∧
        (∀ A ∈ 𝒮, A.Finite) ∧ ¬ 𝒮.Countable ∧ PaperLib.Sunflower.IsSunflowerWithCore ∅ 𝒮 := by
  refine ⟨Set.range fun f : ℕ → Bool ↦ ({f} : Set (ℕ → Bool)),
    ⟨∅, Set.univ, Set.empty_ne_univ⟩, ?_, Set.not_countable_range_singleton_cantor,
    Set.isSunflowerWithCore_range_singleton_cantor⟩
  rintro _ ⟨f, rfl⟩
  exact Set.finite_singleton f

/-- The chain `{Set.Iio n | n : ℕ}` of finite initial segments of `ℕ` is infinite. -/
theorem Set.infinite_range_Iio_nat :
    (Set.range fun n : ℕ ↦ Set.Iio n).Infinite := by
  refine Set.infinite_range_of_injective fun m n hmn ↦ ?_
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have hm : m ∈ Set.Iio m := hmn ▸ Set.mem_Iio.mpr hlt
    exact lt_irrefl m (Set.mem_Iio.mp hm)
  · have hn : n ∈ Set.Iio n := hmn.symm ▸ Set.mem_Iio.mpr hlt
    exact lt_irrefl n (Set.mem_Iio.mp hn)

/-- Negative witness on `Set ℕ`: the infinite strictly increasing chain `{Set.Iio n | n : ℕ}` of
finite subsets of `ℕ` is *not* a sunflower (`Iio 0 ∩ Iio 1 = ∅` whereas `Iio 1 ∩ Iio 2 = {0}`). -/
theorem Set.not_isSunflower_range_Iio_nat :
    ¬ PaperLib.Sunflower.IsSunflower (Set.range fun n : ℕ ↦ Set.Iio n) := by
  rw [PaperLib.Sunflower.isSunflower_iff]
  rintro ⟨c, hc⟩
  have h01 : Set.Iio 0 ≠ Set.Iio 1 := by
    intro h
    have hmem : (0 : ℕ) ∈ Set.Iio 0 := h.symm ▸ Set.mem_Iio.mpr Nat.zero_lt_one
    exact Nat.not_lt_zero 0 (Set.mem_Iio.mp hmem)
  have h12 : Set.Iio 1 ≠ Set.Iio 2 := by
    intro h
    have hmem : (1 : ℕ) ∈ Set.Iio 1 := h.symm ▸ Set.mem_Iio.mpr (Nat.lt_succ_self 1)
    exact lt_irrefl 1 (Set.mem_Iio.mp hmem)
  have hc0 : Set.Iio 0 ∩ Set.Iio 1 = c := hc ⟨0, rfl⟩ ⟨1, rfl⟩ h01
  have hc1 : Set.Iio 1 ∩ Set.Iio 2 = c := hc ⟨1, rfl⟩ ⟨2, rfl⟩ h12
  have heq : Set.Iio 0 ∩ Set.Iio 1 = Set.Iio 1 ∩ Set.Iio 2 := hc0.trans hc1.symm
  have hmem : (0 : ℕ) ∈ Set.Iio 0 ∩ Set.Iio 1 :=
    heq.symm ▸ ⟨Set.mem_Iio.mpr Nat.zero_lt_one, Set.mem_Iio.mpr (by decide)⟩
  exact Nat.not_lt_zero 0 (Set.mem_Iio.mp hmem.1)

/-- Non-tautology witness on the `[Nontrivial]` carrier `Set ℕ`: there exists an infinite
(countable) family of finite subsets of `ℕ` failing `PaperLib.Sunflower.IsSunflower`, showing that
uncountability in Shanin's sunflower lemma cannot be weakened to mere infinitude. -/
theorem Set.exists_nontrivial_infinite_finite_not_isSunflower_nat :
    ∃ ℱ : Set (Set ℕ),
      Nontrivial (Set ℕ) ∧ ℱ.Infinite ∧ (∀ A ∈ ℱ, A.Finite) ∧
        ¬ PaperLib.Sunflower.IsSunflower ℱ := by
  refine ⟨Set.range fun n : ℕ ↦ Set.Iio n, ⟨∅, Set.univ, Set.empty_ne_univ⟩,
    Set.infinite_range_Iio_nat, ?_, Set.not_isSunflower_range_Iio_nat⟩
  rintro _ ⟨n, rfl⟩
  exact Set.finite_lt_nat n

end Witnesses

end
