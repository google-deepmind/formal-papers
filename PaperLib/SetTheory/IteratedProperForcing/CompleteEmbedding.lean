module

public import PaperLib.SetTheory.Forcing.ChainCondition

/-!
# Complete Embeddings, Reducts, Dense Embeddings, and Boolean Adjointness

Factorizations and transfinite iterations of forcing notions are governed by Kunen's notion of a
complete embedding `i : P → Q` between forcing preorders `(P, ≤)` and `(Q, ≤)` in which `q ≤ p`
signifies that `q` is a stronger condition extending `p`. We formalize `Forcing.IsReduct`,
`Forcing.IsCompleteEmbedding` (with choice projection
`Forcing.IsCompleteEmbedding.reduct`), `Forcing.IsDenseEmbedding`, and complete Boolean algebra
homomorphism constructors and injectivity criteria on Mathlib's canonical `CompleteLatticeHom A B`
(`CompleteLatticeHom.ofMapSSupCompl`); prove `Forcing.IsDense.exists_maxAntichain_subset` and the
predensity and maximal forcing antichain `List.TFAE` characterization
(`Forcing.isCompleteEmbedding_tfae`), categorical permanence, dense/complete embeddings into
`RO(P)⁺` and `SeparativeQuotient P`, generic `Order.PFilter` pullbacks along compatibility decision
sets (`Forcing.compatDecisionSet`, `Forcing.IsCompleteEmbedding.comapPFilter`), descent of
`HasChainCondition` and `HasCCC`, and bidirectional adjointness between complete embeddings and
injective complete Boolean homomorphisms (`CompleteLatticeHom.proj`, `CompleteLatticeHom.toNonzero`,
`Forcing.IsCompleteEmbedding.regularOpenHom`, `Forcing.IsDenseEmbedding.regularOpenOrderIso`),
together with nontrivial separating witnesses on `Forcing.BinaryTreeCond` and `Set Bool`.

## Main declarations

- `CompleteLatticeHom.ofMapSSupCompl`, `CompleteLatticeHom.injective_iff_map_eq_bot`,
  `CompleteLatticeHom.proj`, `CompleteLatticeHom.toNonzero`: De Morgan constructor, kernel
  injectivity criterion, Boolean projection, and nonzero poset map for complete Boolean algebra
  homomorphisms (`CompleteLatticeHom`).
- `Forcing.IsReduct`, `Forcing.IsCompleteEmbedding`, `Forcing.IsCompleteEmbedding.reduct`,
  `Forcing.IsDenseEmbedding`: reducts, complete embeddings, choice reducts, and dense embeddings.
- `Forcing.IsDense.exists_maxAntichain_subset`, `Forcing.isCompleteEmbedding_tfae`,
  `Forcing.isCompleteEmbedding_iff_isPredense_image`,
  `Forcing.isCompleteEmbedding_iff_isMaxAntichain_image`: maximal antichain extraction inside dense
  sets and predensity / maximal antichain `TFAE`.
- `Forcing.IsDenseEmbedding.id`, `Forcing.IsDenseEmbedding.comp`,
  `Forcing.isDenseEmbedding_of_orderIso`, `Forcing.IsDenseEmbedding.isCompleteEmbedding`,
  `Forcing.IsCompleteEmbedding.id`, `Forcing.IsCompleteEmbedding.comp`,
  `Forcing.isDenseEmbedding_toNonzeroRegularOpen`,
  `Forcing.isCompleteEmbedding_toNonzeroRegularOpen`,
  `Forcing.isDenseEmbedding_toSeparativeQuotient`: permanence and canonical dense embeddings.
- `Forcing.compatDecisionSet`, `Forcing.isLowerSet_compatDecisionSet`,
  `Forcing.isDense_compatDecisionSet`, `Forcing.IsCompleteEmbedding.comapPFilter`,
  `Forcing.IsCompleteEmbedding.comapPFilterOfDense`,
  `Forcing.IsCompleteEmbedding.isGeneric_comapPFilter`,
  `Forcing.IsCompleteEmbedding.hasChainCondition`, `Forcing.IsCompleteEmbedding.hasCCC`: generic
  filter pullback and chain condition descent.
- `CompleteLatticeHom.isLeast_proj`, `CompleteLatticeHom.isReduct_toNonzero_proj`,
  `CompleteLatticeHom.isCompleteEmbedding_toNonzero`,
  `Forcing.IsCompleteEmbedding.regularOpenHom`,
  `Forcing.IsCompleteEmbedding.injective_regularOpenHom`,
  `Forcing.IsDenseEmbedding.regularOpenHom_toRegularOpen`,
  `Forcing.IsDenseEmbedding.regularOpenOrderIso`: complete Boolean adjointness and isomorphism.
- `Forcing.inlTopBinaryTreeCond`, `Forcing.isCompleteEmbedding_inlTopBinaryTreeCond`,
  `Forcing.not_isDenseEmbedding_inlTopBinaryTreeCond`, `Forcing.diagBinaryTreeCond`,
  `Forcing.not_isCompleteEmbedding_diagBinaryTreeCond`: nontrivial separating witnesses.

## References

* Vera Fischer, Corey Bacal Switzer, *Cohen Preservation and Independence*, arXiv:2208.09854
  (2022) (source licensed under CC BY 4.0).
-/
@[expose] public section
open Function
open scoped Cardinal
universe u

/-! ### Complete Boolean algebra homomorphisms -/

namespace CompleteLatticeHom

section CompleteBooleanAlgebra

variable {A B : Type*} [CompleteBooleanAlgebra A] [CompleteBooleanAlgebra B]
/-- Smart constructor building `CompleteLatticeHom A B` between complete Boolean algebras from a
map preserving arbitrary suprema `sSup` and Boolean complements `ᶜ`, deriving `map_sInf` by De
Morgan duality. -/
def ofMapSSupCompl (f : A → B) (h_sSup : ∀ s : Set A, f (sSup s) = sSup (f '' s))
    (h_compl : ∀ a : A, f aᶜ = (f a)ᶜ) : CompleteLatticeHom A B where
  toFun := f
  map_sSup' := h_sSup
  map_sInf' s := by
    have hA : (sSup (Compl.compl '' s))ᶜ = sInf s := by
      rw [compl_sSup', Set.image_image]; simp only [compl_compl, Set.image_id']
    have hB : (sSup (Compl.compl '' (f '' s)))ᶜ = sInf (f '' s) := by
      rw [compl_sSup', Set.image_image]; simp only [compl_compl, Set.image_id']
    rw [← hA, h_compl, h_sSup, ← hB, Set.image_image, Set.image_image]
    congr 2; exact Set.image_congr fun a _ ↦ h_compl a

theorem ofMapSSupCompl_def (f : A → B) (h_sSup : ∀ s : Set A, f (sSup s) = sSup (f '' s))
    (h_compl : ∀ a : A, f aᶜ = (f a)ᶜ) : ⇑(ofMapSSupCompl f h_sSup h_compl) = f := rfl

@[simp, grind =] theorem ofMapSSupCompl_apply (f : A → B)
    (h_sSup : ∀ s : Set A, f (sSup s) = sSup (f '' s)) (h_compl : ∀ a : A, f aᶜ = (f a)ᶜ)
    (a : A) : ofMapSSupCompl f h_sSup h_compl a = f a := rfl

/-- A `CompleteLatticeHom` between complete Boolean algebras is injective if and only if its kernel
`{a : A | φ a = ⊥}` is `{⊥}`. -/
theorem injective_iff_map_eq_bot {φ : CompleteLatticeHom A B} :
    Injective φ ↔ ∀ ⦃a : A⦄, φ a = ⊥ → a = ⊥ := by
  refine ⟨fun hinj a ha ↦ hinj (ha.trans (map_bot φ).symm), fun h a₁ a₂ heq ↦ ?_⟩
  have h1 : φ (a₁ \ a₂) = ⊥ := by rw [map_sdiff, heq, sdiff_self]
  have h2 : φ (a₂ \ a₁) = ⊥ := by rw [map_sdiff, heq, sdiff_self]
  exact le_antisymm (sdiff_eq_bot_iff.mp (h h1)) (sdiff_eq_bot_iff.mp (h h2))

/-- An injective complete Boolean algebra homomorphism reflects order (`φ a₁ ≤ φ a₂ ↔ a₁ ≤ a₂`). -/
theorem map_le_map_iff_of_injective {φ : CompleteLatticeHom A B} (hφ : Injective φ) {a₁ a₂ : A} :
    φ a₁ ≤ φ a₂ ↔ a₁ ≤ a₂ := by
  refine ⟨fun hle ↦ sdiff_eq_bot_iff.mp ?_, fun hle ↦ OrderHomClass.mono φ hle⟩
  refine injective_iff_map_eq_bot.mp hφ ?_
  rw [map_sdiff, sdiff_eq_bot_iff]; exact hle

/-- An injective complete Boolean algebra homomorphism maps nonzero elements to nonzero elements. -/
theorem map_ne_bot_iff_of_injective {φ : CompleteLatticeHom A B} (hφ : Injective φ) {a : A} :
    φ a ≠ ⊥ ↔ a ≠ ⊥ :=
  not_congr ⟨fun h ↦ injective_iff_map_eq_bot.mp hφ h, fun h ↦ h ▸ map_bot φ⟩

end CompleteBooleanAlgebra

end CompleteLatticeHom

/-! ### Reducts, complete embeddings, and dense embeddings -/

namespace Forcing

section Defs

variable {P Q : Type*} [Preorder P] [Preorder Q]
/-- Given `i : P → Q` and `q : Q`, `p₀ : P` is an **`i`-reduct** (projection) of `q` if every
strengthening `p' ≤ p₀` in `P` has image `i p'` compatible with `q` in `Q`. -/
def IsReduct (i : P → Q) (q : Q) (p₀ : P) : Prop := ∀ p' ≤ p₀, Compat (i p') q

theorem isReduct_def (i : P → Q) (q : Q) (p₀ : P) :
    IsReduct i q p₀ = ∀ p' ≤ p₀, Compat (i p') q := rfl

@[simp, grind =] theorem isReduct_iff {i : P → Q} {q : Q} {p₀ : P} :
    IsReduct i q p₀ ↔ ∀ p' ≤ p₀, Compat (i p') q := Iff.rfl

/-- Any strengthening `p₁ ≤ p₀` of an `i`-reduct `p₀` of `q` is again an `i`-reduct of `q`. -/
theorem IsReduct.of_le_reduct {i : P → Q} {q : Q} {p₀ p₁ : P} (h : IsReduct i q p₀)
    (hle : p₁ ≤ p₀) : IsReduct i q p₁ := fun p' hp' ↦ h p' (hp'.trans hle)

/-- Weakening `q ≤ q'` in `Q` preserves any `i`-reduct `p₀` of `q`. -/
theorem IsReduct.of_le_target {i : P → Q} {q q' : Q} {p₀ : P} (h : IsReduct i q p₀)
    (hle : q ≤ q') : IsReduct i q' p₀ := fun p' hp' ↦ (h p' hp').of_le_right hle

/-- Every `i`-reduct `p₀` of `q` has image `i p₀` compatible with `q`. -/
theorem IsReduct.compat_self {i : P → Q} {q : Q} {p₀ : P} (h : IsReduct i q p₀) :
    Compat (i p₀) q := h p₀ le_rfl

/-- If `i` is monotone and `i p₀ ≤ q`, then `p₀` is an `i`-reduct of `q`. -/
theorem isReduct_of_le {i : P → Q} (hi : Monotone i) {q : Q} {p₀ : P} (hle : i p₀ ≤ q) :
    IsReduct i q p₀ := fun _ hp' ↦ compat_of_le_right ((hi hp').trans hle)

/-- A map `i : P → Q` between forcing preorders is a **complete embedding** if `i` is monotone,
reflects compatibility, and admits an `i`-reduct in `P` for every condition `q : Q`. -/
def IsCompleteEmbedding (i : P → Q) : Prop :=
  Monotone i ∧ (∀ ⦃p₁ p₂ : P⦄, Compat (i p₁) (i p₂) → Compat p₁ p₂) ∧
    ∀ q : Q, ∃ p₀ : P, IsReduct i q p₀

theorem isCompleteEmbedding_def (i : P → Q) :
    IsCompleteEmbedding i = (Monotone i ∧ (∀ ⦃p₁ p₂ : P⦄, Compat (i p₁) (i p₂) → Compat p₁ p₂) ∧
      ∀ q : Q, ∃ p₀ : P, IsReduct i q p₀) := rfl

@[simp, grind =] theorem isCompleteEmbedding_iff {i : P → Q} :
    IsCompleteEmbedding i ↔ Monotone i ∧ (∀ ⦃p₁ p₂ : P⦄, Compat (i p₁) (i p₂) → Compat p₁ p₂) ∧
      ∀ q : Q, ∃ p₀ : P, IsReduct i q p₀ := Iff.rfl

/-- Monotonicity of a complete embedding. -/
theorem IsCompleteEmbedding.mono {i : P → Q} (hi : IsCompleteEmbedding i) : Monotone i := hi.1

/-- Compatibility reflection for a complete embedding. -/
theorem IsCompleteEmbedding.compat_of_compat {i : P → Q} (hi : IsCompleteEmbedding i)
    {p₁ p₂ : P} (h : Compat (i p₁) (i p₂)) : Compat p₁ p₂ := hi.2.1 h

/-- Compatibility preservation and reflection for any monotone compatibility-reflecting map. -/
theorem compat_image_iff_of_mono_of_reflect {i : P → Q} (hmono : Monotone i)
    (hrefl : ∀ ⦃p₁ p₂ : P⦄, Compat (i p₁) (i p₂) → Compat p₁ p₂) {p₁ p₂ : P} :
    Compat (i p₁) (i p₂) ↔ Compat p₁ p₂ :=
  ⟨fun h ↦ hrefl h, fun h ↦
    let ⟨r, hr₁, hr₂⟩ := Forcing.compat_iff.mp h
    Forcing.compat_iff.mpr ⟨i r, hmono hr₁, hmono hr₂⟩⟩

/-- A complete embedding both preserves and reflects compatibility of conditions. -/
theorem IsCompleteEmbedding.compat_iff {i : P → Q} (hi : IsCompleteEmbedding i) {p₁ p₂ : P} :
    Compat (i p₁) (i p₂) ↔ Compat p₁ p₂ :=
  compat_image_iff_of_mono_of_reflect hi.mono hi.2.1

/-- Existence of an `i`-reduct in `P` for every condition `q : Q` under `IsCompleteEmbedding i`. -/
theorem IsCompleteEmbedding.exists_isReduct {i : P → Q} (hi : IsCompleteEmbedding i) (q : Q) :
    ∃ p₀ : P, IsReduct i q p₀ := hi.2.2 q

/-- Chosen `i`-reduct in `P` of a condition `q : Q` for a complete embedding `i : P → Q`. -/
noncomputable def IsCompleteEmbedding.reduct {i : P → Q} (hi : IsCompleteEmbedding i) (q : Q) : P :=
  Classical.choose (hi.exists_isReduct q)

/-- The chosen reduct `hi.reduct q` satisfies `IsReduct i q (hi.reduct q)`. -/
theorem IsCompleteEmbedding.reduct_spec {i : P → Q} (hi : IsCompleteEmbedding i) (q : Q) :
    IsReduct i q (hi.reduct q) := Classical.choose_spec (hi.exists_isReduct q)

/-- Every strengthening `p' ≤ hi.reduct q` has image `i p'` compatible with `q`. -/
theorem IsCompleteEmbedding.compat_of_le_reduct {i : P → Q} (hi : IsCompleteEmbedding i)
    {q : Q} {p' : P} (hp' : p' ≤ hi.reduct q) : Compat (i p') q := hi.reduct_spec q p' hp'

/-- A map `i : P → Q` between forcing preorders is a **dense embedding** if `i` is monotone,
reflects compatibility, and has dense range `Set.range i` in `Q`. -/
def IsDenseEmbedding (i : P → Q) : Prop :=
  Monotone i ∧ (∀ ⦃p₁ p₂ : P⦄, Compat (i p₁) (i p₂) → Compat p₁ p₂) ∧ IsDense (Set.range i)

theorem isDenseEmbedding_def (i : P → Q) :
    IsDenseEmbedding i = (Monotone i ∧ (∀ ⦃p₁ p₂ : P⦄, Compat (i p₁) (i p₂) → Compat p₁ p₂) ∧
      IsDense (Set.range i)) := rfl

@[simp, grind =] theorem isDenseEmbedding_iff {i : P → Q} :
    IsDenseEmbedding i ↔ Monotone i ∧ (∀ ⦃p₁ p₂ : P⦄, Compat (i p₁) (i p₂) → Compat p₁ p₂) ∧
      IsDense (Set.range i) := Iff.rfl

/-- Monotonicity of a dense embedding. -/
theorem IsDenseEmbedding.mono {i : P → Q} (hi : IsDenseEmbedding i) : Monotone i := hi.1

/-- Compatibility reflection for a dense embedding. -/
theorem IsDenseEmbedding.compat_of_compat {i : P → Q} (hi : IsDenseEmbedding i)
    {p₁ p₂ : P} (h : Compat (i p₁) (i p₂)) : Compat p₁ p₂ := hi.2.1 h

/-- Compatibility preservation and reflection for a dense embedding. -/
theorem IsDenseEmbedding.compat_iff {i : P → Q} (hi : IsDenseEmbedding i) {p₁ p₂ : P} :
    Compat (i p₁) (i p₂) ↔ Compat p₁ p₂ :=
  compat_image_iff_of_mono_of_reflect hi.mono hi.2.1

/-- Density of `Set.range i` in `Q` for a dense embedding `i : P → Q`. -/
theorem IsDenseEmbedding.isDense_range {i : P → Q} (hi : IsDenseEmbedding i) :
    IsDense (Set.range i) := hi.2.2

/-- For a dense embedding `i : P → Q` and any `q : Q`, there exists `p : P` with `i p ≤ q`. -/
theorem IsDenseEmbedding.exists_le {i : P → Q} (hi : IsDenseEmbedding i) (q : Q) :
    ∃ p : P, i p ≤ q :=
  let ⟨_, hq', ⟨p, hp⟩⟩ := isDense_iff.mp hi.isDense_range q; ⟨p, hp ▸ hq'⟩

end Defs

/-! ### Predensity and maximal forcing antichain `List.TFAE` characterizations -/

section Characterizations

variable {P Q : Type*} [Preorder P] [Preorder Q]
/-- Any map `i : P → Q` reflecting `Forcing.Compat` is injective on every forcing antichain `A ⊆ P`
and maps `A` to a forcing antichain `i '' A` in `Q`. -/
theorem isAntichain_image_of_compat_reflect {i : P → Q}
    (hrefl : ∀ ⦃p₁ p₂ : P⦄, Compat (i p₁) (i p₂) → Compat p₁ p₂)
    {A : Set P} (hA : IsAntichain Compat A) :
    A.InjOn i ∧ IsAntichain Compat (i '' A) := by
  refine ⟨fun a₁ ha₁ a₂ ha₂ heq ↦ ?_, hA.image i fun {_ _} h ↦ hrefl h⟩
  by_contra hne
  exact isAntichain_compat_iff.mp hA ha₁ ha₂ hne (hrefl (heq ▸ Compat.refl (i a₁)))

/-- Every complete embedding preserves predense subsets (`IsPredense S → IsPredense (i '' S)`). -/
theorem IsCompleteEmbedding.isPredense_image {i : P → Q} (hi : IsCompleteEmbedding i)
    {S : Set P} (hS : IsPredense S) : IsPredense (i '' S) := by
  rw [isPredense_iff]; intro q
  obtain ⟨p₀, hp₀⟩ := hi.exists_isReduct q
  obtain ⟨s, hsS, hcompat⟩ := isPredense_iff.mp hS p₀
  obtain ⟨p', hp'₀, hp's⟩ := Forcing.compat_iff.mp hcompat
  exact ⟨i s, Set.mem_image_of_mem i hsS, ((hp₀ p' hp'₀).of_le_left (hi.mono hp's)).symm⟩

/-- Every complete embedding maps maximal forcing antichains injectively onto maximal forcing
antichains. -/
theorem IsCompleteEmbedding.isMaxAntichain_image {i : P → Q} (hi : IsCompleteEmbedding i)
    {A : Set P} (hA : IsMaxAntichain Compat A) :
    A.InjOn i ∧ IsMaxAntichain Compat (i '' A) := by
  obtain ⟨hanti, hpre⟩ := isMaxAntichain_compat_iff.mp hA
  obtain ⟨hinj, hanti_img⟩ := isAntichain_image_of_compat_reflect hi.2.1 hanti
  exact ⟨hinj, isMaxAntichain_compat_iff.mpr ⟨hanti_img, hi.isPredense_image hpre⟩⟩

/-- Every dense subset `D ⊆ P` of a forcing preorder contains a maximal forcing antichain
`A ⊆ D`. -/
theorem IsDense.exists_maxAntichain_subset {D : Set P} (hD : IsDense D) :
    ∃ A : Set P, A ⊆ D ∧ IsMaxAntichain Compat A := by
  let 𝒜 : Set (Set P) := {B : Set P | B ⊆ D ∧ IsAntichain Compat B}
  obtain ⟨A, -, hA_max⟩ := zorn_subset_nonempty 𝒜 (fun c hc hchain ⟨_, _⟩ ↦ by
    refine ⟨⋃₀ c, ⟨fun x ⟨B, hBc, hxB⟩ ↦ (hc hBc).1 hxB, ?_⟩,
      fun B hB ↦ Set.subset_sUnion_of_mem hB⟩
    rw [isAntichain_compat_iff]
    rintro x ⟨Bx, hBx, hx⟩ y ⟨By, hBy, hy⟩ hxy
    obtain rfl | hne := eq_or_ne Bx By
    · exact isAntichain_compat_iff.mp (hc hBx).2 hx hy hxy
    · rcases hchain hBx hBy hne with hsub | hsub
      · exact isAntichain_compat_iff.mp (hc hBy).2 (hsub hx) hy hxy
      · exact isAntichain_compat_iff.mp (hc hBx).2 hx (hsub hy) hxy)
    ∅ ⟨Set.empty_subset _, IsAntichain.empty⟩
  refine ⟨A, hA_max.prop.1, isMaxAntichain_compat_iff.mpr ⟨hA_max.prop.2,
    isPredense_iff.mpr fun p ↦ ?_⟩⟩
  obtain ⟨r, hrp, hrD⟩ := isDense_iff.mp hD p
  by_cases hrA : r ∈ A
  · exact ⟨r, hrA, compat_of_le_left hrp⟩
  · by_contra! hnc
    have hins : insert r A ∈ 𝒜 :=
      ⟨Set.insert_subset hrD hA_max.prop.1,
        hA_max.prop.2.insert_of_symm fun a ha _ hra ↦ hnc a ha (hra.of_le_left hrp)⟩
    exact hrA (hA_max.le_of_ge hins (Set.subset_insert r A) (Set.mem_insert r A))

/-- **Three-Way `List.TFAE` Characterization of Complete Embeddings**: for a monotone map
`i : P → Q` reflecting compatibility, `IsCompleteEmbedding i`, preservation of predense subsets, and
injective preservation of maximal forcing antichains are equivalent. -/
theorem isCompleteEmbedding_tfae {i : P → Q} (hmono : Monotone i)
    (hrefl : ∀ ⦃p₁ p₂ : P⦄, Compat (i p₁) (i p₂) → Compat p₁ p₂) :
    List.TFAE
      [IsCompleteEmbedding i,
       ∀ ⦃S : Set P⦄, IsPredense S → IsPredense (i '' S),
       ∀ ⦃A : Set P⦄, IsMaxAntichain Compat A → A.InjOn i ∧ IsMaxAntichain Compat (i '' A)] := by
  tfae_have 1 → 2 := fun hi _ hS ↦ hi.isPredense_image hS
  tfae_have 2 → 3 := fun hpre A hA ↦ by
    obtain ⟨hanti, hpreA⟩ := isMaxAntichain_compat_iff.mp hA
    obtain ⟨hinj, hanti_img⟩ := isAntichain_image_of_compat_reflect hrefl hanti
    exact ⟨hinj, isMaxAntichain_compat_iff.mpr ⟨hanti_img, hpre hpreA⟩⟩
  tfae_have 3 → 1 := fun hmax ↦ by
    refine ⟨hmono, hrefl, fun q ↦ ?_⟩
    by_contra! hno
    let D : Set P := {r : P | ¬ Compat (i r) q}
    have hD_dense : IsDense D := isDense_iff.mpr fun p ↦ by
      have hnr : ¬ IsReduct i q p := hno p
      rw [isReduct_iff] at hnr; push Not at hnr; exact hnr
    obtain ⟨A, hAD, hA_maxAnti⟩ := hD_dense.exists_maxAntichain_subset
    obtain ⟨_, ⟨a, haA, rfl⟩, hqa⟩ :=
      isPredense_iff.mp (isMaxAntichain_compat_iff.mp (hmax hA_maxAnti).2).2 q
    exact hAD haA hqa.symm
  tfae_finish

/-- Predense-image characterization of `Forcing.IsCompleteEmbedding` for monotone
compatibility-reflecting maps. -/
theorem isCompleteEmbedding_iff_isPredense_image {i : P → Q} (hmono : Monotone i)
    (hrefl : ∀ ⦃p₁ p₂ : P⦄, Compat (i p₁) (i p₂) → Compat p₁ p₂) :
    IsCompleteEmbedding i ↔ ∀ ⦃S : Set P⦄, IsPredense S → IsPredense (i '' S) :=
  (isCompleteEmbedding_tfae hmono hrefl).out 1 2

/-- Maximal-antichain characterization of `Forcing.IsCompleteEmbedding` for monotone
compatibility-reflecting maps. -/
theorem isCompleteEmbedding_iff_isMaxAntichain_image {i : P → Q} (hmono : Monotone i)
    (hrefl : ∀ ⦃p₁ p₂ : P⦄, Compat (i p₁) (i p₂) → Compat p₁ p₂) :
    IsCompleteEmbedding i ↔
      ∀ ⦃A : Set P⦄, IsMaxAntichain Compat A → A.InjOn i ∧ IsMaxAntichain Compat (i '' A) :=
  (isCompleteEmbedding_tfae hmono hrefl).out 1 3

/-- Equivalence between preservation of predense sets and preservation of maximal forcing antichains
for monotone compatibility-reflecting maps. -/
theorem forall_isPredense_image_iff_forall_isMaxAntichain_image {i : P → Q} (hmono : Monotone i)
    (hrefl : ∀ ⦃p₁ p₂ : P⦄, Compat (i p₁) (i p₂) → Compat p₁ p₂) :
    (∀ ⦃S : Set P⦄, IsPredense S → IsPredense (i '' S)) ↔
      ∀ ⦃A : Set P⦄, IsMaxAntichain Compat A → A.InjOn i ∧ IsMaxAntichain Compat (i '' A) :=
  (isCompleteEmbedding_tfae hmono hrefl).out 2 3

end Characterizations

/-! ### Categorical permanence and canonical regular open / separative dense embeddings -/

section Permanence

variable {P Q R : Type*} [Preorder P] [Preorder Q] [Preorder R]
variable (P) in
/-- The identity map on any forcing preorder `P` is a dense embedding. -/
protected theorem IsDenseEmbedding.id : IsDenseEmbedding (_root_.id : P → P) :=
  ⟨monotone_id, fun _ _ h ↦ h, by rw [Set.range_id]; exact isDense_univ⟩

/-- Every dense embedding `i : P → Q` is a complete embedding: any `p₀ : P` with `i p₀ ≤ q` serves
as an `i`-reduct of `q`. -/
theorem IsDenseEmbedding.isCompleteEmbedding {i : P → Q} (hi : IsDenseEmbedding i) :
    IsCompleteEmbedding i :=
  ⟨hi.mono, hi.2.1, fun q ↦ let ⟨p₀, hp₀⟩ := hi.exists_le q; ⟨p₀, isReduct_of_le hi.mono hp₀⟩⟩

/-- Composition of two dense embeddings is a dense embedding. -/
theorem IsDenseEmbedding.comp {j : Q → R} {i : P → Q} (hj : IsDenseEmbedding j)
    (hi : IsDenseEmbedding i) : IsDenseEmbedding (j ∘ i) := by
  refine ⟨hj.mono.comp hi.mono, fun _ _ h ↦ hi.compat_of_compat (hj.compat_of_compat h),
    isDense_iff.mpr fun r ↦ ?_⟩
  obtain ⟨q, hqr⟩ := hj.exists_le r
  obtain ⟨p, hpq⟩ := hi.exists_le q
  exact ⟨j (i p), (hj.mono hpq).trans hqr, Set.mem_range_self p⟩

/-- Every order isomorphism `e : P ≃o Q` between forcing preorders is a dense embedding. -/
theorem isDenseEmbedding_of_orderIso (e : P ≃o Q) : IsDenseEmbedding e :=
  ⟨e.monotone, fun _ _ h ↦
    let ⟨z, hz₁, hz₂⟩ := compat_iff.mp h
    compat_iff.mpr ⟨e.symm z,
      e.map_rel_iff'.mp ((e.apply_symm_apply z).le.trans hz₁),
      e.map_rel_iff'.mp ((e.apply_symm_apply z).le.trans hz₂)⟩,
    isDense_iff.mpr fun q ↦ ⟨q, le_rfl, e.symm q, e.apply_symm_apply q⟩⟩

variable (P) in
/-- The identity map on any forcing preorder `P` is a complete embedding. -/
protected theorem IsCompleteEmbedding.id : IsCompleteEmbedding (_root_.id : P → P) :=
  (IsDenseEmbedding.id P).isCompleteEmbedding

/-- Composition of two complete embeddings is a complete embedding. -/
theorem IsCompleteEmbedding.comp {j : Q → R} {i : P → Q} (hj : IsCompleteEmbedding j)
    (hi : IsCompleteEmbedding i) : IsCompleteEmbedding (j ∘ i) := by
  rw [isCompleteEmbedding_iff_isPredense_image (hj.mono.comp hi.mono)
    fun _ _ h ↦ hi.compat_of_compat (hj.compat_of_compat h)]
  intro S hS; rw [Set.image_comp]; exact hj.isPredense_image (hi.isPredense_image hS)

/-- **Canonical Regular Open Dense Embedding**: for every forcing preorder `P`, the map
`toNonzeroRegularOpen : P → NonzeroRegularOpen P` into `RO(P)⁺` is a dense embedding. -/
theorem isDenseEmbedding_toNonzeroRegularOpen :
    IsDenseEmbedding (toNonzeroRegularOpen (P := P)) :=
  ⟨toNonzeroRegularOpen_mono, fun _ _ h ↦ compat_toNonzeroRegularOpen_iff.mp h,
    isDense_iff.mpr fun u ↦
      let ⟨p, hp⟩ := exists_toNonzeroRegularOpen_le u
      ⟨toNonzeroRegularOpen p, hp, Set.mem_range_self p⟩⟩

/-- For every forcing preorder `P`, `toNonzeroRegularOpen : P → NonzeroRegularOpen P` is a complete
embedding. -/
theorem isCompleteEmbedding_toNonzeroRegularOpen :
    IsCompleteEmbedding (toNonzeroRegularOpen (P := P)) :=
  isDenseEmbedding_toNonzeroRegularOpen.isCompleteEmbedding

/-- The canonical quotient map `toSeparativeQuotient : P → SeparativeQuotient P` is a dense
embedding. -/
theorem isDenseEmbedding_toSeparativeQuotient :
    IsDenseEmbedding (toSeparativeQuotient (P := P)) :=
  ⟨toSeparativeQuotient_mono, fun _ _ h ↦ compat_toSeparativeQuotient_iff.mp h,
    isDense_iff.mpr fun u ↦
      let ⟨p, hp⟩ := toSeparativeQuotient_surjective u
      ⟨toSeparativeQuotient p, hp.le, Set.mem_range_self p⟩⟩

/-- The canonical quotient map `toSeparativeQuotient : P → SeparativeQuotient P` is a complete
embedding. -/
theorem isCompleteEmbedding_toSeparativeQuotient :
    IsCompleteEmbedding (toSeparativeQuotient (P := P)) :=
  isDenseEmbedding_toSeparativeQuotient.isCompleteEmbedding

end Permanence

/-! ### Generic filter pullback and chain condition descent -/

section FilterPullback

variable {P Q : Type*} [Preorder P] [Preorder Q]
/-- The **compatibility decision set** `D_{p₁, p₂}` of conditions `r : P` that either strengthen
both `p₁` and `p₂` or are incompatible with `p₁` or `p₂`. -/
def compatDecisionSet (p₁ p₂ : P) : Set P :=
  {r : P | (r ≤ p₁ ∧ r ≤ p₂) ∨ ¬ Compat r p₁ ∨ ¬ Compat r p₂}

theorem compatDecisionSet_def (p₁ p₂ : P) :
    compatDecisionSet p₁ p₂ = {r : P | (r ≤ p₁ ∧ r ≤ p₂) ∨ ¬ Compat r p₁ ∨ ¬ Compat r p₂} := rfl

@[simp, grind =] theorem mem_compatDecisionSet_iff {p₁ p₂ r : P} :
    r ∈ compatDecisionSet p₁ p₂ ↔ (r ≤ p₁ ∧ r ≤ p₂) ∨ ¬ Compat r p₁ ∨ ¬ Compat r p₂ := Iff.rfl

/-- Every compatibility decision set `compatDecisionSet p₁ p₂` is a lower (open) set in `P`. -/
theorem isLowerSet_compatDecisionSet (p₁ p₂ : P) :
    IsLowerSet (compatDecisionSet p₁ p₂) := fun _ _ hrs hr ↦ by
  rcases mem_compatDecisionSet_iff.mp hr with ⟨hr₁, hr₂⟩ | hnc₁ | hnc₂
  · exact mem_compatDecisionSet_iff.mpr (Or.inl ⟨hrs.trans hr₁, hrs.trans hr₂⟩)
  · exact mem_compatDecisionSet_iff.mpr (Or.inr (Or.inl fun hc ↦ hnc₁ (hc.of_le_left hrs)))
  · exact mem_compatDecisionSet_iff.mpr (Or.inr (Or.inr fun hc ↦ hnc₂ (hc.of_le_left hrs)))

/-- Every compatibility decision set `compatDecisionSet p₁ p₂` is dense in `P`. -/
theorem isDense_compatDecisionSet (p₁ p₂ : P) :
    IsDense (compatDecisionSet p₁ p₂) := isDense_iff.mpr fun p ↦ by
  by_cases hp₁ : Compat p p₁
  · obtain ⟨r₁, hr₁p, hr₁p₁⟩ := Forcing.compat_iff.mp hp₁
    by_cases hr₁₂ : Compat r₁ p₂
    · obtain ⟨r₂, hr₂r₁, hr₂p₂⟩ := Forcing.compat_iff.mp hr₁₂
      exact ⟨r₂, hr₂r₁.trans hr₁p,
        mem_compatDecisionSet_iff.mpr (Or.inl ⟨hr₂r₁.trans hr₁p₁, hr₂p₂⟩)⟩
    · exact ⟨r₁, hr₁p, mem_compatDecisionSet_iff.mpr (Or.inr (Or.inr hr₁₂))⟩
  · exact ⟨p, le_rfl, mem_compatDecisionSet_iff.mpr (Or.inr (Or.inl hp₁))⟩

/-- If `D ⊆ P` is dense and `i : P → Q` is a complete embedding, `(lowerClosure (i '' D) : Set Q)`
is dense in `Q`. -/
theorem IsCompleteEmbedding.isDense_lowerClosure_image {i : P → Q} (hi : IsCompleteEmbedding i)
    {D : Set P} (hD : IsDense D) : IsDense (lowerClosure (i '' D) : Set Q) :=
  isPredense_iff_isDense_lowerClosure.mp (hi.isPredense_image hD.isPredense)

/-- **Filter Pullback along a Complete Embedding**: given `hi : IsCompleteEmbedding i` and
`H : Order.PFilter Q` meeting `lowerClosure (i '' Set.univ)` and every
`lowerClosure (i '' compatDecisionSet p₁ p₂)`, `i ⁻¹' H` forms an `Order.PFilter P`. -/
def IsCompleteEmbedding.comapPFilter {i : P → Q} (hi : IsCompleteEmbedding i) (H : Order.PFilter Q)
    (huniv : ((lowerClosure (i '' (Set.univ : Set P)) : Set Q) ∩ (H : Set Q)).Nonempty)
    (hdec : ∀ p₁ p₂ : P,
      ((lowerClosure (i '' compatDecisionSet p₁ p₂) : Set Q) ∩ (H : Set Q)).Nonempty) :
    Order.PFilter P :=
  (Order.IsPFilter.of_def (F := i ⁻¹' (H : Set Q))
    (by
      obtain ⟨_, ⟨p₀, -, rfl⟩, hp₀H⟩ := Order.PFilter.nonempty_inter_lowerClosure_iff.mp huniv
      exact ⟨p₀, hp₀H⟩)
    (fun p₁ hp₁H p₂ hp₂H ↦ by
      obtain ⟨_, ⟨r, hrD, rfl⟩, hrH⟩ :=
        Order.PFilter.nonempty_inter_lowerClosure_iff.mp (hdec p₁ p₂)
      rcases mem_compatDecisionSet_iff.mp hrD with ⟨hr₁, hr₂⟩ | hnc₁ | hnc₂
      · exact ⟨r, hrH, hr₁, hr₂⟩
      · exact False.elim (hnc₁ (hi.compat_of_compat (H.compat hrH hp₁H)))
      · exact False.elim (hnc₂ (hi.compat_of_compat (H.compat hrH hp₂H))))
    (fun hle hp₁ ↦ H.mem_of_le (hi.mono hle) hp₁)).toPFilter

theorem IsCompleteEmbedding.coe_comapPFilter {i : P → Q} (hi : IsCompleteEmbedding i)
    (H : Order.PFilter Q)
    (huniv : ((lowerClosure (i '' (Set.univ : Set P)) : Set Q) ∩ (H : Set Q)).Nonempty)
    (hdec : ∀ p₁ p₂ : P,
      ((lowerClosure (i '' compatDecisionSet p₁ p₂) : Set Q) ∩ (H : Set Q)).Nonempty) :
    (hi.comapPFilter H huniv hdec : Set P) = i ⁻¹' (H : Set Q) := rfl

@[simp, grind =] theorem IsCompleteEmbedding.mem_comapPFilter_iff {i : P → Q}
    (hi : IsCompleteEmbedding i) {H : Order.PFilter Q}
    {huniv : ((lowerClosure (i '' (Set.univ : Set P)) : Set Q) ∩ (H : Set Q)).Nonempty}
    {hdec : ∀ p₁ p₂ : P,
      ((lowerClosure (i '' compatDecisionSet p₁ p₂) : Set Q) ∩ (H : Set Q)).Nonempty} {p : P} :
    p ∈ hi.comapPFilter H huniv hdec ↔ i p ∈ H := Iff.rfl

/-- **Genericity of `comapPFilter`**: whenever `H` meets `lowerClosure (i '' D)` for every `D ∈ 𝒟`,
`hi.comapPFilter H huniv hdec` is `𝒟`-generic on `P`. -/
theorem IsCompleteEmbedding.isGeneric_comapPFilter {i : P → Q} (hi : IsCompleteEmbedding i)
    {H : Order.PFilter Q}
    {huniv : ((lowerClosure (i '' (Set.univ : Set P)) : Set Q) ∩ (H : Set Q)).Nonempty}
    {hdec : ∀ p₁ p₂ : P,
      ((lowerClosure (i '' compatDecisionSet p₁ p₂) : Set Q) ∩ (H : Set Q)).Nonempty}
    {𝒟 : Set (Set P)}
    (hmeet : ∀ D ∈ 𝒟, ((lowerClosure (i '' D) : Set Q) ∩ (H : Set Q)).Nonempty) :
    (hi.comapPFilter H huniv hdec).IsGeneric 𝒟 :=
  Order.PFilter.isGeneric_iff.mpr fun D hD ↦ by
    obtain ⟨_, ⟨d, hdD, rfl⟩, hdH⟩ := Order.PFilter.nonempty_inter_lowerClosure_iff.mp (hmeet D hD)
    exact ⟨d, hdD, hdH⟩

/-- Specialization of `comapPFilter` when `H` meets `lowerClosure (i '' D)` for every dense `D ⊆ P`
(which implies `Nonempty P` via `D = Set.univ`). -/
def IsCompleteEmbedding.comapPFilterOfDense {i : P → Q} (hi : IsCompleteEmbedding i)
    (H : Order.PFilter Q)
    (hdense : ∀ ⦃D : Set P⦄, IsDense D →
      ((lowerClosure (i '' D) : Set Q) ∩ (H : Set Q)).Nonempty) : Order.PFilter P :=
  hi.comapPFilter H (hdense isDense_univ) fun p₁ p₂ ↦ hdense (isDense_compatDecisionSet p₁ p₂)

@[simp, grind =] theorem IsCompleteEmbedding.mem_comapPFilterOfDense_iff {i : P → Q}
    (hi : IsCompleteEmbedding i) {H : Order.PFilter Q}
    {hdense : ∀ ⦃D : Set P⦄, IsDense D →
      ((lowerClosure (i '' D) : Set Q) ∩ (H : Set Q)).Nonempty} {p : P} :
    p ∈ hi.comapPFilterOfDense H hdense ↔ i p ∈ H := Iff.rfl

/-- If `H` meets `lowerClosure (i '' D)` for every dense `D ⊆ P`, `hi.comapPFilterOfDense H hdense`
is `𝒟`-generic for every family `𝒟` of dense subsets of `P`. -/
theorem IsCompleteEmbedding.isGeneric_comapPFilterOfDense {i : P → Q} (hi : IsCompleteEmbedding i)
    {H : Order.PFilter Q}
    (hdense : ∀ ⦃D : Set P⦄, IsDense D →
      ((lowerClosure (i '' D) : Set Q) ∩ (H : Set Q)).Nonempty)
    {𝒟 : Set (Set P)} (h𝒟 : ∀ D ∈ 𝒟, IsDense D) :
    (hi.comapPFilterOfDense H hdense).IsGeneric 𝒟 :=
  hi.isGeneric_comapPFilter fun D hD ↦ hdense (h𝒟 D hD)

/-- **Descent of `HasCCC` along Complete Embeddings**. -/
theorem IsCompleteEmbedding.hasCCC {i : P → Q} (hi : IsCompleteEmbedding i) [HasCCC Q] :
    HasCCC P where
  countable_of_isAntichain A hA := by
    obtain ⟨hinj, hanti⟩ := isAntichain_image_of_compat_reflect hi.2.1 hA
    exact Set.countable_of_injective_of_countable_image hinj (HasCCC.countable hanti)

end FilterPullback

section ChainConditionDescent

/-- **Descent of `HasChainCondition` along Complete Embeddings**. -/
theorem IsCompleteEmbedding.hasChainCondition {P Q : Type u} [Preorder P] [Preorder Q]
    {κ : Cardinal.{u}} {i : P → Q} (hi : IsCompleteEmbedding i) [HasChainCondition Q κ] :
    HasChainCondition P κ where
  card_lt_of_isAntichain A hA := by
    obtain ⟨hinj, hanti⟩ := isAntichain_image_of_compat_reflect hi.2.1 hA
    rw [← Cardinal.mk_image_eq_of_injOn i A hinj]; exact HasChainCondition.card_lt hanti

end ChainConditionDescent

end Forcing

/-! ### Complete Boolean homomorphism correspondence: `φ⁺` and Boolean projections -/

namespace CompleteLatticeHom

section ToCompleteEmbedding

variable {A B : Type*} [CompleteBooleanAlgebra A] [CompleteBooleanAlgebra B]
/-- Compatibility in `{a : A // a ≠ ⊥}` holds if and only if `x.1 ⊓ y.1 ≠ ⊥`. -/
theorem compat_subtype_ne_bot_iff {x y : {a : A // a ≠ ⊥}} :
    Forcing.Compat x y ↔ x.val ⊓ y.val ≠ ⊥ := by
  rw [Forcing.compat_iff]
  refine ⟨fun ⟨z, hzx, hzy⟩ hbot ↦ z.property (le_bot_iff.mp ((le_inf (Subtype.coe_le_coe.mpr hzx)
      (Subtype.coe_le_coe.mpr hzy)).trans_eq hbot)),
    fun hne ↦ ⟨⟨x.val ⊓ y.val, hne⟩, Subtype.coe_le_coe.mp inf_le_left,
      Subtype.coe_le_coe.mp inf_le_right⟩⟩

/-- The **canonical Boolean projection** `φ.proj b = sInf {a : A | b ≤ φ a}` associated with a
complete Boolean algebra homomorphism `φ : CompleteLatticeHom A B`. -/
def proj (φ : CompleteLatticeHom A B) (b : B) : A := sInf {a : A | b ≤ φ a}

theorem proj_def (φ : CompleteLatticeHom A B) (b : B) : φ.proj b = sInf {a : A | b ≤ φ a} := rfl

/-- Because `φ` preserves arbitrary infima, `b ≤ φ (φ.proj b)` for every `b : B`. -/
theorem le_apply_proj (φ : CompleteLatticeHom A B) (b : B) : b ≤ φ (φ.proj b) := by
  rw [proj_def, map_sInf]; refine le_sInf ?_; rintro _ ⟨a, ha, rfl⟩; exact ha

/-- Galois-adjunction property of `φ.proj`: `φ.proj b ≤ a ↔ b ≤ φ a`. -/
@[simp, grind =] theorem proj_le_iff (φ : CompleteLatticeHom A B) {b : B} {a : A} :
    φ.proj b ≤ a ↔ b ≤ φ a :=
  ⟨fun h ↦ (φ.le_apply_proj b).trans (OrderHomClass.mono φ h), fun h ↦ sInf_le h⟩

/-- `φ.proj` forms the left adjoint of a `GaloisConnection` with `φ`. -/
theorem gc_proj (φ : CompleteLatticeHom A B) : GaloisConnection φ.proj φ := fun _ _ ↦ φ.proj_le_iff

/-- For every `b : B`, `φ.proj b` is the least element of `{a : A | b ≤ φ a}`. -/
theorem isLeast_proj (φ : CompleteLatticeHom A B) (b : B) :
    IsLeast {a : A | b ≤ φ a} (φ.proj b) := ⟨φ.le_apply_proj b, fun _ ha ↦ sInf_le ha⟩

/-- Whenever `b ≠ ⊥`, the canonical Boolean projection `φ.proj b` is nonzero (`φ.proj b ≠ ⊥`). -/
theorem proj_ne_bot (φ : CompleteLatticeHom A B) {b : B} (hb : b ≠ ⊥) : φ.proj b ≠ ⊥ := by
  intro hbot
  have h := φ.le_apply_proj b; rw [hbot, map_bot] at h
  exact hb (le_bot_iff.mp h)

/-- Restriction `φ⁺ : {a : A // a ≠ ⊥} → {b : B // b ≠ ⊥}` of an injective complete Boolean algebra
homomorphism `φ : CompleteLatticeHom A B` to nonzero elements. -/
def toNonzero (φ : CompleteLatticeHom A B) (hφ : Injective φ)
    (a : {a : A // a ≠ ⊥}) : {b : B // b ≠ ⊥} :=
  ⟨φ a.val, (map_ne_bot_iff_of_injective hφ).mpr a.property⟩

theorem toNonzero_def (φ : CompleteLatticeHom A B) (hφ : Injective φ) (a : {a : A // a ≠ ⊥}) :
    φ.toNonzero hφ a = ⟨φ a.val, (map_ne_bot_iff_of_injective hφ).mpr a.property⟩ := rfl

@[simp, grind =] theorem coe_toNonzero_apply (φ : CompleteLatticeHom A B) (hφ : Injective φ)
    (a : {a : A // a ≠ ⊥}) : (φ.toNonzero hφ a : B) = φ a.val := rfl

/-- In any nontrivial complete Boolean algebra `A`, `{a : A // a ≠ ⊥}` is nonempty (`⊤ ≠ ⊥`). -/
instance instNonemptySubtypeNeBot [Nontrivial A] : Nonempty {a : A // a ≠ ⊥} := ⟨⟨⊤, top_ne_bot⟩⟩

/-- For any injective `φ : CompleteLatticeHom A B` and `b : {b : B // b ≠ ⊥}`, the nonzero element
`⟨φ.proj b.1, φ.proj_ne_bot b.2⟩` is a `(φ.toNonzero hφ)`-reduct of `b`. -/
theorem isReduct_toNonzero_proj (φ : CompleteLatticeHom A B) (hφ : Injective φ)
    (b : {b : B // b ≠ ⊥}) :
    Forcing.IsReduct (φ.toNonzero hφ) b ⟨φ.proj b.val, φ.proj_ne_bot b.property⟩ := by
  rw [Forcing.isReduct_iff]; intro a' ha'
  rw [compat_subtype_ne_bot_iff, coe_toNonzero_apply]; intro hdisj
  have hle_compl : b.val ≤ φ a'.valᶜ := by
    rw [map_compl, le_compl_iff_disjoint_left, disjoint_iff]; exact hdisj
  have ha'_le_bot : a'.val ≤ ⊥ :=
    (le_inf le_rfl ((Subtype.coe_le_coe.mpr ha').trans (φ.proj_le_iff.mpr hle_compl))).trans_eq
      inf_compl_eq_bot
  exact a'.property (le_bot_iff.mp ha'_le_bot)

/-- **Complete Embedding of Nonzero Boolean Algebras**: every injective complete Boolean algebra
homomorphism `φ : CompleteLatticeHom A B` (in particular on `[Nontrivial A] [Nontrivial B]`, where
both `{a : A // a ≠ ⊥}` and `{b : B // b ≠ ⊥}` are nonempty) restricts to a complete embedding
`φ.toNonzero hφ : {a : A // a ≠ ⊥} → {b : B // b ≠ ⊥}`. -/
theorem isCompleteEmbedding_toNonzero (φ : CompleteLatticeHom A B) (hφ : Injective φ) :
    Forcing.IsCompleteEmbedding (φ.toNonzero hφ) := by
  refine ⟨fun _ _ hxy ↦ OrderHomClass.mono φ hxy, fun x y hcompat ↦ ?_,
    fun b ↦ ⟨⟨φ.proj b.val, φ.proj_ne_bot b.property⟩, φ.isReduct_toNonzero_proj hφ b⟩⟩
  rw [compat_subtype_ne_bot_iff] at hcompat ⊢
  rwa [coe_toNonzero_apply, coe_toNonzero_apply, ← map_inf,
    map_ne_bot_iff_of_injective hφ] at hcompat

end ToCompleteEmbedding

end CompleteLatticeHom

/-! ### Induced complete Boolean homomorphism `RO(P) → RO(Q)` of a complete embedding -/

namespace Forcing

section RegularOpenHom

variable {P Q : Type*} [Preorder P] [Preorder Q]
private lemma isPredense_cut_of_mem_regularOpen (u : RegularOpenAlgebra P) {p : P}
    (hp : p ∈ (u : LowerSet P)) {D : Set P}
    (hD : ∀ r ∈ (u : LowerSet P), ∃ d ≤ r, d ∈ D) :
    IsPredense ({r : P | r ≤ p ∧ r ∈ D} ∪ {r : P | ¬ Compat r p}) :=
  isPredense_iff.mpr fun x ↦ by
    by_cases hxp : Compat x p
    · obtain ⟨z, hzx, hzp⟩ := Forcing.compat_iff.mp hxp
      obtain ⟨d, hdz, hdD⟩ := hD z ((u : LowerSet P).lower' hzp hp)
      exact ⟨d, Or.inl ⟨hdz.trans hzp, hdD⟩, compat_of_le_left (hdz.trans hzx)⟩
    · exact ⟨x, Or.inr hxp, Compat.refl x⟩

private lemma toRegularOpen_image_le_biSup_of_dense {i : P → Q} (hi : IsCompleteEmbedding i)
    (u : RegularOpenAlgebra P) {p : P} (hp : p ∈ (u : LowerSet P)) {D : Set P}
    (hD : ∀ r ∈ (u : LowerSet P), ∃ d ≤ r, d ∈ D) :
    toRegularOpen (i p) ≤ ⨆ d ∈ D, toRegularOpen (i d) := by
  let v : RegularOpenAlgebra Q := ⨆ d ∈ D, toRegularOpen (i d)
  change toRegularOpen (i p) ≤ v
  have hpreQ := hi.isPredense_image (isPredense_cut_of_mem_regularOpen u hp hD)
  rw [toRegularOpen_le_iff_mem]
  refine LowerSet.isRegular_iff.mp v.prop (i p) (isDenseBelow_iff.mpr fun q hqp ↦ ?_)
  obtain ⟨_, ⟨r, ⟨_, hrD⟩ | hnc, rfl⟩, hqr⟩ := isPredense_iff.mp hpreQ q
  · obtain ⟨w, hwq, hwr⟩ := Forcing.compat_iff.mp hqr
    exact ⟨w, hwq, toRegularOpen_le_iff_mem.mp
      ((toRegularOpen.monotone hwr).trans (le_biSup (fun d ↦ toRegularOpen (i d)) hrD))⟩
  · exact False.elim (hnc (hi.compat_of_compat (hqr.of_le_left hqp).symm))

private lemma regularOpenRaw_sSup {i : P → Q} (hi : IsCompleteEmbedding i)
    (S : Set (RegularOpenAlgebra P)) :
    (⨆ p ∈ ((sSup S : RegularOpenAlgebra P) : Set P), toRegularOpen (i p)) =
      sSup ((fun u : RegularOpenAlgebra P ↦ ⨆ p ∈ (u : Set P), toRegularOpen (i p)) '' S) := by
  refine le_antisymm (iSup₂_le fun p hp ↦ ?_) ?_
  · let D : Set P := ⋃ u ∈ S, ((u : LowerSet P) : Set P)
    have hD : ∀ r ∈ ((sSup S : RegularOpenAlgebra P) : LowerSet P), ∃ d ≤ r, d ∈ D := fun r hr ↦ by
      rw [Heyting.Regular.coe_sSup, LowerSet.mem_compl_compl_iff, isDenseBelow_iff] at hr
      obtain ⟨d, hdr, hd_mem⟩ := hr r le_rfl
      obtain ⟨_, ⟨u, huS, rfl⟩, hdu⟩ := LowerSet.mem_sSup_iff.mp hd_mem
      exact ⟨d, hdr, Set.mem_iUnion₂.mpr ⟨u, huS, hdu⟩⟩
    refine (toRegularOpen_image_le_biSup_of_dense hi (sSup S) hp hD).trans
      (iSup₂_le fun d hdD ↦ ?_)
    obtain ⟨u, huS, hdu⟩ := Set.mem_iUnion₂.mp hdD
    exact (le_biSup (fun x ↦ toRegularOpen (i x)) hdu).trans
      (le_sSup (Set.mem_image_of_mem
        (fun w : RegularOpenAlgebra P ↦ ⨆ x ∈ (w : Set P), toRegularOpen (i x)) huS))
  · rw [sSup_le_iff]; rintro _ ⟨u, huS, rfl⟩
    exact iSup₂_le fun p hpu ↦
      le_biSup (fun x ↦ toRegularOpen (i x)) ((Heyting.Regular.coe_le_coe.mpr (le_sSup huS)) hpu)

private lemma regularOpenRaw_compl {i : P → Q} (hi : IsCompleteEmbedding i)
    (u : RegularOpenAlgebra P) :
    (⨆ p ∈ ((uᶜ : RegularOpenAlgebra P) : Set P), toRegularOpen (i p)) =
      (⨆ p ∈ (u : Set P), toRegularOpen (i p))ᶜ := by
  let f : RegularOpenAlgebra P → RegularOpenAlgebra Q :=
    fun w ↦ ⨆ p ∈ (w : Set P), toRegularOpen (i p)
  change f uᶜ = (f u)ᶜ
  have hle : f uᶜ ≤ (f u)ᶜ := by
    refine iSup₂_le fun p hpc ↦ ?_
    rw [le_compl_iff_disjoint_left, ← le_compl_iff_disjoint_right]
    refine iSup₂_le fun p' hpu ↦ ?_
    rw [le_compl_iff_disjoint_right, disjoint_toRegularOpen_iff]
    intro hcompat
    obtain ⟨r, hrp', hrp⟩ := Forcing.compat_iff.mp (hi.compat_of_compat hcompat)
    exact (LowerSet.mem_compl.mp hpc) r hrp ((u : LowerSet P).lower' hrp' hpu)
  have hsup_top : f uᶜ ⊔ f u = ⊤ := by
    have htop_P : (⊤ : RegularOpenAlgebra P) = sSup ({uᶜ, u} : Set (RegularOpenAlgebra P)) := by
      rw [sSup_pair, compl_sup_eq_top]
    have htop_Q : f ⊤ = ⊤ := by
      have hsup := biSup_toRegularOpen_eq_top_iff_isPredense.mpr
        (hi.isPredense_image isPredense_univ)
      change (⨆ p ∈ ((⊤ : RegularOpenAlgebra P) : Set P), toRegularOpen (i p)) = ⊤
      rw [← sSup_image, Heyting.Regular.coe_top, LowerSet.coe_top]
      rw [← sSup_image, Set.image_image] at hsup; exact hsup
    calc
      f uᶜ ⊔ f u = sSup (f '' ({uᶜ, u} : Set (RegularOpenAlgebra P))) := by
        rw [Set.image_pair, sSup_pair]
      _ = f (sSup ({uᶜ, u} : Set (RegularOpenAlgebra P))) := (regularOpenRaw_sSup hi _).symm
      _ = f ⊤ := by rw [← htop_P]
      _ = ⊤ := htop_Q
  refine le_antisymm hle ?_
  calc
    (f u)ᶜ = (f u)ᶜ ⊓ ⊤ := (inf_top_eq _).symm
    _ = (f u)ᶜ ⊓ (f uᶜ ⊔ f u) := by rw [hsup_top]
    _ = ((f u)ᶜ ⊓ f uᶜ) ⊔ ((f u)ᶜ ⊓ f u) := inf_sup_left _ _ _
    _ ≤ f uᶜ ⊔ ⊥ := sup_le_sup inf_le_right compl_inf_eq_bot.le
    _ = f uᶜ := sup_bot_eq _

/-- **Induced Complete Boolean Algebra Homomorphism**: every complete embedding `i : P → Q` induces
`hi.regularOpenHom : CompleteLatticeHom (RegularOpenAlgebra P) (RegularOpenAlgebra Q)` sending
`u : RegularOpenAlgebra P` to `⨆ p ∈ ((u : LowerSet P) : Set P), toRegularOpen (i p)`. -/
def IsCompleteEmbedding.regularOpenHom {i : P → Q} (hi : IsCompleteEmbedding i) :
    CompleteLatticeHom (RegularOpenAlgebra P) (RegularOpenAlgebra Q) :=
  CompleteLatticeHom.ofMapSSupCompl
    (fun u ↦ ⨆ p ∈ ((u : LowerSet P) : Set P), toRegularOpen (i p))
    (by exact regularOpenRaw_sSup hi)
    (by exact regularOpenRaw_compl hi)

@[simp, grind =] theorem IsCompleteEmbedding.regularOpenHom_apply {i : P → Q}
    (hi : IsCompleteEmbedding i) (u : RegularOpenAlgebra P) :
    hi.regularOpenHom u = ⨆ p ∈ ((u : LowerSet P) : Set P), toRegularOpen (i p) := rfl

/-- For every complete embedding `i : P → Q` and `p : P`,
`toRegularOpen (i p) ≤ hi.regularOpenHom (toRegularOpen p)`. -/
theorem IsCompleteEmbedding.toRegularOpen_le_regularOpenHom {i : P → Q}
    (hi : IsCompleteEmbedding i) (p : P) :
    toRegularOpen (i p) ≤ hi.regularOpenHom (toRegularOpen p) :=
  le_biSup (fun x ↦ toRegularOpen (i x)) (self_mem_toRegularOpen p)

/-- The complete Boolean algebra homomorphism `hi.regularOpenHom` induced by any complete embedding
`i : P → Q` is injective. -/
theorem IsCompleteEmbedding.injective_regularOpenHom {i : P → Q} (hi : IsCompleteEmbedding i) :
    Injective hi.regularOpenHom := by
  rw [CompleteLatticeHom.injective_iff_map_eq_bot]
  intro u hu; by_contra hne
  obtain ⟨p, hp⟩ := exists_toRegularOpen_le hne
  have hbot : toRegularOpen (i p) ≤ ⊥ :=
    ((hi.toRegularOpen_le_regularOpenHom p).trans
      (OrderHomClass.mono hi.regularOpenHom hp)).trans_eq hu
  exact toRegularOpen_ne_bot (i p) (le_bot_iff.mp hbot)

/-- Order reflection for `hi.regularOpenHom`:
`hi.regularOpenHom u₁ ≤ hi.regularOpenHom u₂ ↔ u₁ ≤ u₂`. -/
theorem IsCompleteEmbedding.regularOpenHom_le_iff {i : P → Q} (hi : IsCompleteEmbedding i)
    {u₁ u₂ : RegularOpenAlgebra P} :
    hi.regularOpenHom u₁ ≤ hi.regularOpenHom u₂ ↔ u₁ ≤ u₂ :=
  CompleteLatticeHom.map_le_map_iff_of_injective hi.injective_regularOpenHom

/-- When `hd : IsDenseEmbedding i`, the induced complete Boolean homomorphism commutes with
`toRegularOpen`: `hd.isCompleteEmbedding.regularOpenHom (toRegularOpen p) = toRegularOpen (i p)`. -/
theorem IsDenseEmbedding.regularOpenHom_toRegularOpen {i : P → Q} (hd : IsDenseEmbedding i)
    (p : P) :
    hd.isCompleteEmbedding.regularOpenHom (toRegularOpen p) = toRegularOpen (i p) := by
  refine le_antisymm (iSup₂_le fun p' hp' ↦ toRegularOpen_le_iff.mpr fun q hqp' ↦ ?_)
    (hd.isCompleteEmbedding.toRegularOpen_le_regularOpenHom p)
  obtain ⟨r, hrq⟩ := hd.exists_le q
  obtain ⟨w, hwr, hwp'⟩ := Forcing.compat_iff.mp
    (hd.compat_of_compat (compat_of_le_right (hrq.trans hqp')))
  obtain ⟨z, hzw, hzp⟩ := Forcing.compat_iff.mp (mem_toRegularOpen_iff.mp hp' w hwp')
  exact ⟨i z, (hd.mono (hzw.trans hwr)).trans hrq, hd.mono hzp⟩

/-- Explicit inverse map `RegularOpenAlgebra Q → RegularOpenAlgebra P` along `i : P → Q`, sending
`v` to `⨆ p ∈ {p : P | toRegularOpen (i p) ≤ v}, toRegularOpen p`. -/
def regularOpenPullback (i : P → Q) (v : RegularOpenAlgebra Q) : RegularOpenAlgebra P :=
  ⨆ p ∈ {p : P | toRegularOpen (i p) ≤ v}, toRegularOpen p

@[simp, grind =] theorem regularOpenPullback_apply (i : P → Q) (v : RegularOpenAlgebra Q) :
    regularOpenPullback i v = ⨆ p ∈ {p : P | toRegularOpen (i p) ≤ v}, toRegularOpen p := rfl

private lemma regularOpenHom_regularOpenPullback {i : P → Q} (hd : IsDenseEmbedding i)
    (v : RegularOpenAlgebra Q) :
    hd.isCompleteEmbedding.regularOpenHom (regularOpenPullback i v) = v := by
  have heq : hd.isCompleteEmbedding.regularOpenHom (regularOpenPullback i v) =
      ⨆ p ∈ {p : P | toRegularOpen (i p) ≤ v}, toRegularOpen (i p) := by
    rw [regularOpenPullback_apply, ← sSup_image,
      map_sSup hd.isCompleteEmbedding.regularOpenHom, Set.image_image]
    simp_rw [hd.regularOpenHom_toRegularOpen]; exact sSup_image
  rw [heq]
  refine le_antisymm (iSup₂_le fun p hp ↦ hp) ?_
  conv_lhs => rw [eq_biSup_toRegularOpen v]
  refine iSup₂_le fun q hqv ↦ toRegularOpen_le_iff_mem.mpr ?_
  refine LowerSet.isRegular_iff.mp
    (⨆ p ∈ {p : P | toRegularOpen (i p) ≤ v}, toRegularOpen (i p)).prop q
    (isDenseBelow_iff.mpr fun q' hq'q ↦ ?_)
  obtain ⟨r, hrq'⟩ := hd.exists_le q'
  have hrv : toRegularOpen (i r) ≤ v :=
    (toRegularOpen.monotone (hrq'.trans hq'q)).trans (toRegularOpen_le_iff_mem.mpr hqv)
  exact ⟨i r, hrq', toRegularOpen_le_iff_mem.mp (le_biSup (fun p ↦ toRegularOpen (i p)) hrv)⟩

private lemma regularOpenPullback_regularOpenHom {i : P → Q} (hd : IsDenseEmbedding i)
    (u : RegularOpenAlgebra P) :
    regularOpenPullback i (hd.isCompleteEmbedding.regularOpenHom u) = u :=
  hd.isCompleteEmbedding.injective_regularOpenHom (regularOpenHom_regularOpenPullback hd _)

/-- **Boolean Completion Isomorphism of a Dense Embedding**: every dense embedding `i : P → Q`
induces a canonical order isomorphism (complete Boolean algebra isomorphism)
`hd.regularOpenOrderIso : RegularOpenAlgebra P ≃o RegularOpenAlgebra Q` agreeing with
`hd.isCompleteEmbedding.regularOpenHom` and sending `toRegularOpen p` to `toRegularOpen (i p)`. -/
def IsDenseEmbedding.regularOpenOrderIso {i : P → Q} (hd : IsDenseEmbedding i) :
    RegularOpenAlgebra P ≃o RegularOpenAlgebra Q where
  toFun := hd.isCompleteEmbedding.regularOpenHom
  invFun := regularOpenPullback i
  left_inv := by exact regularOpenPullback_regularOpenHom hd
  right_inv := by exact regularOpenHom_regularOpenPullback hd
  map_rel_iff' := by exact hd.isCompleteEmbedding.regularOpenHom_le_iff

@[simp, grind =] theorem IsDenseEmbedding.regularOpenOrderIso_apply {i : P → Q}
    (hd : IsDenseEmbedding i) (u : RegularOpenAlgebra P) :
    hd.regularOpenOrderIso u = hd.isCompleteEmbedding.regularOpenHom u := rfl

@[simp, grind =] theorem IsDenseEmbedding.regularOpenOrderIso_symm_apply {i : P → Q}
    (hd : IsDenseEmbedding i) (v : RegularOpenAlgebra Q) :
    hd.regularOpenOrderIso.symm v = regularOpenPullback i v := rfl

/-- Evaluation of `IsDenseEmbedding.regularOpenOrderIso` on `toRegularOpen p`. -/
theorem IsDenseEmbedding.regularOpenOrderIso_toRegularOpen {i : P → Q} (hd : IsDenseEmbedding i)
    (p : P) : hd.regularOpenOrderIso (toRegularOpen p) = toRegularOpen (i p) :=
  hd.regularOpenHom_toRegularOpen p

/-- The regular open isomorphism induced by the identity dense embedding is `OrderIso.refl`. -/
@[simp] theorem regularOpenOrderIso_id :
    (IsDenseEmbedding.id P).regularOpenOrderIso = OrderIso.refl (RegularOpenAlgebra P) := by
  ext u; exact (eq_biSup_toRegularOpen u).symm

/-- Functoriality of `IsDenseEmbedding.regularOpenOrderIso` under composition of dense
embeddings. -/
theorem IsDenseEmbedding.regularOpenOrderIso_comp {R : Type*} [Preorder R]
    {j : Q → R} {i : P → Q} (hj : IsDenseEmbedding j) (hi : IsDenseEmbedding i) :
    (hj.comp hi).regularOpenOrderIso = hi.regularOpenOrderIso.trans hj.regularOpenOrderIso := by
  ext u
  rw [OrderIso.trans_apply, regularOpenOrderIso_apply, regularOpenOrderIso_apply,
    regularOpenOrderIso_apply, hi.isCompleteEmbedding.regularOpenHom_apply,
    (hj.comp hi).isCompleteEmbedding.regularOpenHom_apply, ← sSup_image, ← sSup_image,
    map_sSup hj.isCompleteEmbedding.regularOpenHom, Set.image_image]
  simp_rw [hj.regularOpenHom_toRegularOpen]; rfl

end RegularOpenHom

/-! ### Concrete `[Nontrivial]` witnesses on `BinaryTreeCond` and `Set Bool` -/

section Witnesses

/-- Nontriviality of the product forcing poset `BinaryTreeCond × BinaryTreeCond`. -/
theorem nontrivial_prod_binaryTreeCond :
    Nontrivial (BinaryTreeCond × BinaryTreeCond) := inferInstance

/-- First-coordinate embedding `p ↦ (p, ⊤)` of `BinaryTreeCond` into
`BinaryTreeCond × BinaryTreeCond`. -/
def inlTopBinaryTreeCond (p : BinaryTreeCond) : BinaryTreeCond × BinaryTreeCond := (p, ⊤)

@[simp, grind =] theorem inlTopBinaryTreeCond_apply (p : BinaryTreeCond) :
    inlTopBinaryTreeCond p = (p, ⊤) := rfl

/-- For every `(p, q) : BinaryTreeCond × BinaryTreeCond`, its first coordinate `p` is an explicit
`inlTopBinaryTreeCond`-reduct of `(p, q)`. -/
theorem isReduct_inlTopBinaryTreeCond (x : BinaryTreeCond × BinaryTreeCond) :
    IsReduct inlTopBinaryTreeCond x x.1 :=
  isReduct_iff.mpr fun _ hp' ↦
    compat_prod_iff.mpr ⟨compat_of_le_right hp', compat_of_le_left le_top⟩

/-- Positive `[Nontrivial]` complete embedding witness: `inlTopBinaryTreeCond : p ↦ (p, ⊤)` is a
complete embedding of `BinaryTreeCond` into `BinaryTreeCond × BinaryTreeCond`. -/
theorem isCompleteEmbedding_inlTopBinaryTreeCond :
    IsCompleteEmbedding inlTopBinaryTreeCond :=
  ⟨fun _ _ h ↦ ⟨h, le_rfl⟩, fun _ _ h ↦ (compat_prod_iff.mp h).1,
    fun x ↦ ⟨x.1, isReduct_inlTopBinaryTreeCond x⟩⟩

/-- Separating witness (`IsCompleteEmbedding` without `IsDenseEmbedding`):
`inlTopBinaryTreeCond : p ↦ (p, ⊤)` is **not** a dense embedding into
`BinaryTreeCond × BinaryTreeCond`, because no `(p, ⊤)` strengthens `(⊤, ⟨[false]⟩)`. -/
theorem not_isDenseEmbedding_inlTopBinaryTreeCond :
    ¬ IsDenseEmbedding inlTopBinaryTreeCond := by
  intro hd
  obtain ⟨_, hp⟩ := hd.exists_le (⊤, ⟨[false]⟩)
  have hsnd : (⊤ : BinaryTreeCond) ≤ ⟨[false]⟩ := hp.2
  rw [binaryTreeCond_le_iff] at hsnd; simp at hsnd

/-- Combined separating theorem on `[Nontrivial]` `BinaryTreeCond`: `inlTopBinaryTreeCond` is a
complete embedding that is not a dense embedding. -/
theorem isCompleteEmbedding_and_not_isDenseEmbedding_inlTopBinaryTreeCond :
    IsCompleteEmbedding inlTopBinaryTreeCond ∧ ¬ IsDenseEmbedding inlTopBinaryTreeCond :=
  ⟨isCompleteEmbedding_inlTopBinaryTreeCond, not_isDenseEmbedding_inlTopBinaryTreeCond⟩

/-- Diagonal embedding `p ↦ (p, p)` of `BinaryTreeCond` into `BinaryTreeCond × BinaryTreeCond`. -/
def diagBinaryTreeCond (p : BinaryTreeCond) : BinaryTreeCond × BinaryTreeCond := (p, p)

@[simp, grind =] theorem diagBinaryTreeCond_apply (p : BinaryTreeCond) :
    diagBinaryTreeCond p = (p, p) := rfl

/-- The diagonal map `diagBinaryTreeCond` is monotone. -/
theorem diagBinaryTreeCond_mono : Monotone diagBinaryTreeCond := fun _ _ h ↦ ⟨h, h⟩

/-- The diagonal map `diagBinaryTreeCond` reflects compatibility. -/
theorem compat_of_compat_diagBinaryTreeCond {p₁ p₂ : BinaryTreeCond}
    (h : Compat (diagBinaryTreeCond p₁) (diagBinaryTreeCond p₂)) : Compat p₁ p₂ :=
  (compat_prod_iff.mp h).1

/-- Negative `[Nontrivial]` witness: `diagBinaryTreeCond : p ↦ (p, p)` is monotone and reflects
compatibility, yet is **not** a complete embedding because `(⟨[false]⟩, ⟨[true]⟩)` admits no
`diagBinaryTreeCond`-reduct. -/
theorem not_isCompleteEmbedding_diagBinaryTreeCond :
    ¬ IsCompleteEmbedding diagBinaryTreeCond := by
  intro hi
  obtain ⟨p₀, hp₀⟩ := hi.exists_isReduct (⟨[false]⟩, ⟨[true]⟩)
  rw [isReduct_iff] at hp₀
  cases hval : p₀.val with
  | nil =>
    have hc := hp₀ ⟨[false]⟩ (by rw [binaryTreeCond_le_iff, hval]; exact List.nil_prefix)
    have hc₂ : Compat (⟨[false]⟩ : BinaryTreeCond) ⟨[true]⟩ := (compat_prod_iff.mp hc).2
    rw [compat_binaryTreeCond_iff] at hc₂; simp at hc₂
  | cons b xs =>
    have hc := hp₀ p₀ le_rfl
    cases b
    · have hc₂ : Compat p₀ ⟨[true]⟩ := (compat_prod_iff.mp hc).2
      rw [compat_binaryTreeCond_iff, hval] at hc₂; simp at hc₂
    · have hc₁ : Compat p₀ ⟨[false]⟩ := (compat_prod_iff.mp hc).1
      rw [compat_binaryTreeCond_iff, hval] at hc₁; simp at hc₁

/-- Non-vacuity witness for `CompleteLatticeHom` on `[Nontrivial]` `Set Bool`:
`CompleteLatticeHom.setPreimage Prod.fst` from `Set Bool` to `Set (Bool × Bool)` is injective and
induces a complete embedding on nonzero subsets. -/
theorem injective_and_isCompleteEmbedding_setPreimage_fst_bool :
    Injective (CompleteLatticeHom.setPreimage (Prod.fst : Bool × Bool → Bool)) ∧
      IsCompleteEmbedding
        ((CompleteLatticeHom.setPreimage (Prod.fst : Bool × Bool → Bool)).toNonzero
          (fun _ _ h ↦ Set.ext fun b ↦ by simpa using Set.ext_iff.mp h (b, true))) := by
  have hinj : Injective (CompleteLatticeHom.setPreimage (Prod.fst : Bool × Bool → Bool)) :=
    fun _ _ h ↦ Set.ext fun b ↦ by simpa using Set.ext_iff.mp h (b, true)
  exact ⟨hinj, CompleteLatticeHom.isCompleteEmbedding_toNonzero _ hinj⟩

end Witnesses

end Forcing
