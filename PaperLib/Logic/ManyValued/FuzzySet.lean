module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.UnitInterval

/-!
# Lattice-Valued Fuzzy Sets, Topological Alpha-Cuts, and Extension Principles

This module develops lattice-valued $L$-fuzzy sets over preorders, complete lattices, and complete
linear orders, together with real-valued membership functions, topological $\alpha$-cuts,
non-interactivity, and Fullér's and Zadeh's extension principles on topological spaces and real
modules:

1. **$L$-fuzzy sets and lattice extension** (`FuzzySet.LFuzzySet`): pointwise complete lattice
   structure via image `sSup`/`sInf`, weak and strict $\alpha$-cuts, crisp-support level sets, the
   Negoita–Ralescu resolution identity, and strict-cut preservation under Zadeh's pushforward.
2. **Real-valued fuzzy sets and topological $\alpha$-cuts** (`FuzzySet`): unit-interval bounds,
   guarded supremum normalization, Zadeh fuzzy convexity and superlevel convexity, topological
   $\alpha$-cuts closing the crisp support at nonpositive levels, and `FuzzySet.tentMembership`.
3. **Non-interactivity and Fullér's extension principle**: equivalence of membership and
   $\alpha$-cut non-interactivity, coincidence of Fullér's and Zadeh's extensions, commutation of
   topological $\alpha$-cuts with continuous maps under zero-cut compactness, and sharpness via
   `FuzzySet.asymptoticMembership`.

## Main declarations

- `FuzzySet.LFuzzySet`, `FuzzySet.LFuzzySet.weakCut`, `FuzzySet.LFuzzySet.strictCut`,
  `FuzzySet.LFuzzySet.levelSet`, `FuzzySet.LFuzzySet.map`,
  `FuzzySet.LFuzzySet.eq_iSup_levelSet_weakCut`, `FuzzySet.LFuzzySet.strictCut_map_eq_image`.
- `FuzzySet.IsUnitIntervalValued`, `FuzzySet.IsNormalizedMembership`, `FuzzySet.IsConvexFuzzySet`,
  `FuzzySet.IsPositiveFuzzySet`, `FuzzySet.IsNegativeFuzzySet`, `FuzzySet.fuzzySupport`,
  `FuzzySet.alphaCut`, `FuzzySet.tentMembership`.
- `FuzzySet.IsNonInteractiveMembership`, `FuzzySet.IsNonInteractiveAlphaCut`,
  `FuzzySet.extensionMembership`, `FuzzySet.zadehExtensionMembership`,
  `FuzzySet.alphaCut_extensionMembership_eq_image_of_isClosed_superlevel`,
  `FuzzySet.alphaCut_extensionMembership_eq_image`, `FuzzySet.asymptoticMembership`.

## References

* Zadeh, L. A. (1965), "Fuzzy sets", Information and Control 8(3): 338–353 (and Zadeh 1975,
  Information Sciences 8: 199–249) — foundational fuzzy sets, fuzzy convexity, and extension
  principle missing from ## References and JSONL metadata.
* Goguen, J. A. (1967), "L-fuzzy sets", J. Math. Anal. Appl. 18(1): 145–174 — lattice-valued
  L-fuzzy sets referenced only informally in JSONL notes.
* Negoita, C. V. & Ralescu, D. A. (1975), Applications of Fuzzy Sets to Systems Analysis,
  Birkhäuser — Negoita–Ralescu resolution identity cited by name only without bibliographic
  entry.
* Nguyen, H. T. (1978), "A note on the extension principle for fuzzy sets", J. Math. Anal. Appl.
  64(2): 369–380 (and Fullér & Keresztfalvi 1990/1992 on non-interactive fuzzy extension) —
  α-cut commutation and Fullér extension principle missing full citations.
* Joseph Dongho, *Category of fuzzy hyper BCK-algebras*, arXiv:1101.2471 (2011) (source licensed
  under CC BY 3.0).
-/

@[expose] public section

namespace FuzzySet

/-- An $L$-fuzzy set on a universe `X` with truth-degree type `L`, represented by its membership
grade function `memGrade : X → L`. -/
@[ext]
structure LFuzzySet (L X : Type*) where
  /-- The underlying membership grade function `X → L`. -/
  memGrade : X → L

namespace LFuzzySet

variable {L X Y Z : Type*}

/-- Coercion of an $L$-fuzzy set `μ : LFuzzySet L X` to its membership function `X → L`. -/
instance instCoeFun : CoeFun (LFuzzySet L X) (fun _ ↦ X → L) where coe := memGrade

/-- Evaluating a constructed `LFuzzySet.mk f` at `x` yields `f x`. -/
@[simp] lemma mk_apply (f : X → L) (x : X) : (LFuzzySet.mk f : LFuzzySet L X) x = f x := rfl

/-- Pointwise complete lattice structure on `LFuzzySet L X` when `L` is a complete lattice. -/
instance instCompleteLattice [CompleteLattice L] : CompleteLattice (LFuzzySet L X) where
  le μ₁ μ₂ := ∀ x, μ₁ x ≤ μ₂ x
  le_refl μ x := le_refl (μ x)
  le_trans _ _ _ h₁₂ h₂₃ x := (h₁₂ x).trans (h₂₃ x)
  le_antisymm _ _ h₁₂ h₂₁ := LFuzzySet.ext (funext fun x ↦ le_antisymm (h₁₂ x) (h₂₁ x))
  sup μ₁ μ₂ := ⟨fun x ↦ μ₁ x ⊔ μ₂ x⟩
  le_sup_left _ _ _ := le_sup_left
  le_sup_right _ _ _ := le_sup_right
  sup_le _ _ _ h₁ h₂ x := sup_le (h₁ x) (h₂ x)
  inf μ₁ μ₂ := ⟨fun x ↦ μ₁ x ⊓ μ₂ x⟩
  inf_le_left _ _ _ := inf_le_left
  inf_le_right _ _ _ := inf_le_right
  le_inf _ _ _ h₁ h₂ x := le_inf (h₁ x) (h₂ x)
  sSup S := ⟨fun x ↦ sSup ((fun μ : LFuzzySet L X ↦ μ x) '' S)⟩
  isLUB_sSup S := ⟨fun μ hμ x ↦ le_sSup ⟨μ, hμ, rfl⟩,
    fun _ h x ↦ sSup_le fun _ ⟨ν, hν, hνx⟩ ↦ hνx ▸ h hν x⟩
  sInf S := ⟨fun x ↦ sInf ((fun μ : LFuzzySet L X ↦ μ x) '' S)⟩
  isGLB_sInf S := ⟨fun μ hμ x ↦ sInf_le ⟨μ, hμ, rfl⟩,
    fun _ h x ↦ le_sInf fun _ ⟨ν, hν, hνx⟩ ↦ hνx ▸ h hν x⟩
  top := ⟨fun _ ↦ ⊤⟩
  le_top _ _ := le_top
  bot := ⟨fun _ ↦ ⊥⟩
  bot_le _ _ := bot_le

/-- When `X` is nonempty and `L` is nontrivial, the space `LFuzzySet L X` is nontrivial. -/
instance instNontrivial [Nonempty X] [Nontrivial L] : Nontrivial (LFuzzySet L X) :=
  let ⟨x₀⟩ := ‹Nonempty X›
  let ⟨l₁, l₂, hne⟩ := exists_pair_ne L
  ⟨⟨fun _ ↦ l₁⟩, ⟨fun _ ↦ l₂⟩, fun h ↦ hne (congr_arg (fun μ : LFuzzySet L X ↦ μ x₀) h)⟩

/-- Pointwise order characterization on `LFuzzySet L X`. -/
@[simp, grind =] lemma le_iff [CompleteLattice L] {μ₁ μ₂ : LFuzzySet L X} :
    μ₁ ≤ μ₂ ↔ ∀ x, μ₁ x ≤ μ₂ x := Iff.rfl

/-- Pointwise evaluation of the bottom $L$-fuzzy set `⊥`. -/
@[simp, grind =] lemma bot_apply [CompleteLattice L] (x : X) : (⊥ : LFuzzySet L X) x = ⊥ := rfl

/-- Pointwise evaluation of the top $L$-fuzzy set `⊤`. -/
@[simp, grind =] lemma top_apply [CompleteLattice L] (x : X) : (⊤ : LFuzzySet L X) x = ⊤ := rfl

/-- Pointwise evaluation of the binary join `μ₁ ⊔ μ₂` in `LFuzzySet L X`. -/
@[simp, grind =] lemma sup_apply [CompleteLattice L] (μ₁ μ₂ : LFuzzySet L X) (x : X) :
    (μ₁ ⊔ μ₂) x = μ₁ x ⊔ μ₂ x := rfl

/-- Pointwise evaluation of the binary meet `μ₁ ⊓ μ₂` in `LFuzzySet L X`. -/
@[simp, grind =] lemma inf_apply [CompleteLattice L] (μ₁ μ₂ : LFuzzySet L X) (x : X) :
    (μ₁ ⊓ μ₂) x = μ₁ x ⊓ μ₂ x := rfl

/-- Pointwise evaluation of `sSup S` in `LFuzzySet L X`. -/
@[simp, grind =] lemma sSup_apply [CompleteLattice L] (S : Set (LFuzzySet L X)) (x : X) :
    (sSup S) x = sSup ((fun μ : LFuzzySet L X ↦ μ x) '' S) := rfl

/-- Pointwise evaluation of `sInf S` in `LFuzzySet L X`. -/
@[simp, grind =] lemma sInf_apply [CompleteLattice L] (S : Set (LFuzzySet L X)) (x : X) :
    (sInf S) x = sInf ((fun μ : LFuzzySet L X ↦ μ x) '' S) := rfl

/-- Pointwise evaluation of an indexed supremum `⨆ i, μ i` in `LFuzzySet L X`. -/
@[simp, grind =] lemma iSup_apply {ι : Sort*} [CompleteLattice L] (μ : ι → LFuzzySet L X) (x : X) :
    (⨆ i, μ i) x = ⨆ i, μ i x := by rw [iSup, sSup_apply, ← Set.range_comp]; rfl

/-- Pointwise evaluation of an indexed infimum `⨅ i, μ i` in `LFuzzySet L X`. -/
@[simp, grind =] lemma iInf_apply {ι : Sort*} [CompleteLattice L] (μ : ι → LFuzzySet L X) (x : X) :
    (⨅ i, μ i) x = ⨅ i, μ i x := by rw [iInf, sInf_apply, ← Set.range_comp]; rfl

/-- The weak $\alpha$-cut `{x : X | l ≤ μ x}` of an $L$-fuzzy set `μ` at threshold `l : L`. -/
def weakCut [LE L] (μ : LFuzzySet L X) (l : L) : Set X := {x : X | l ≤ μ x}

/-- Definitional unfolding of `LFuzzySet.weakCut`. -/
lemma weakCut_def [LE L] (μ : LFuzzySet L X) (l : L) : μ.weakCut l = {x : X | l ≤ μ x} := rfl

/-- Membership characterization for `LFuzzySet.weakCut`. -/
@[simp, grind =] lemma mem_weakCut_iff [LE L] {μ : LFuzzySet L X} {l : L} {x : X} :
    x ∈ μ.weakCut l ↔ l ≤ μ x := Iff.rfl

/-- The strict $\alpha$-cut `{x : X | l < μ x}` of an $L$-fuzzy set `μ` at threshold `l : L`. -/
def strictCut [LT L] (μ : LFuzzySet L X) (l : L) : Set X := {x : X | l < μ x}

/-- Definitional unfolding of `LFuzzySet.strictCut`. -/
lemma strictCut_def [LT L] (μ : LFuzzySet L X) (l : L) : μ.strictCut l = {x : X | l < μ x} := rfl

/-- Membership characterization for `LFuzzySet.strictCut`. -/
@[simp, grind =] lemma mem_strictCut_iff [LT L] {μ : LFuzzySet L X} {l : L} {x : X} :
    x ∈ μ.strictCut l ↔ l < μ x := Iff.rfl

/-- The weak $\alpha$-cuts of an $L$-fuzzy set over a preorder `L` are antitone in `l`. -/
theorem weakCut_antitone [Preorder L] (μ : LFuzzySet L X) : Antitone μ.weakCut :=
  fun _ _ hle _ hx ↦ hle.trans hx

/-- The strict $\alpha$-cuts of an $L$-fuzzy set over a preorder `L` are antitone in `l`. -/
theorem strictCut_antitone [Preorder L] (μ : LFuzzySet L X) : Antitone μ.strictCut :=
  fun _ _ hle _ hx ↦ hle.trans_lt hx

/-- Over a preorder `L`, every strict $\alpha$-cut is contained in the weak $\alpha$-cut at the
same threshold. -/
theorem strictCut_subset_weakCut [Preorder L] (μ : LFuzzySet L X) (l : L) :
    μ.strictCut l ⊆ μ.weakCut l := fun _ hx ↦ hx.le

/-- At the bottom element `⊥`, the weak $\alpha$-cut of any $L$-fuzzy set is `Set.univ`. -/
@[simp, grind =] theorem weakCut_bot [LE L] [OrderBot L] (μ : LFuzzySet L X) :
    μ.weakCut ⊥ = Set.univ := Set.eq_univ_of_forall fun _ ↦ bot_le

/-- At the top element `⊤`, the strict $\alpha$-cut of any $L$-fuzzy set is `∅`. -/
@[simp, grind =] theorem strictCut_top [Preorder L] [OrderTop L] (μ : LFuzzySet L X) :
    μ.strictCut ⊤ = ∅ := Set.eq_empty_of_forall_notMem fun _ hx ↦ not_top_lt hx

/-- Over a complete lattice `L`, the weak $\alpha$-cut of an indexed infimum of $L$-fuzzy sets is
the intersection of their weak $\alpha$-cuts. -/
theorem weakCut_iInf {ι : Sort*} [CompleteLattice L] (μ : ι → LFuzzySet L X) (l : L) :
    (⨅ i, μ i).weakCut l = ⋂ i, (μ i).weakCut l := by ext x; simp [le_iInf_iff]

/-- Over a complete linear order `L`, the strict $\alpha$-cut of an indexed supremum of $L$-fuzzy
sets is the union of their strict $\alpha$-cuts. -/
theorem strictCut_iSup {ι : Sort*} [CompleteLinearOrder L] (μ : ι → LFuzzySet L X) (l : L) :
    (⨆ i, μ i).strictCut l = ⋃ i, (μ i).strictCut l := by ext x; simp [lt_iSup_iff]

/-- The level $L$-fuzzy set associated to a threshold `l : L` and a crisp subset `s : Set X`,
taking value `sSup {l' : L | x ∈ s ∧ l' = l}` (which equals `l` on `s` and `⊥` outside `s`). -/
def levelSet [CompleteLattice L] (l : L) (s : Set X) : LFuzzySet L X where
  memGrade x := sSup {l' : L | x ∈ s ∧ l' = l}

/-- Definitional unfolding of `LFuzzySet.levelSet`. -/
lemma levelSet_def [CompleteLattice L] (l : L) (s : Set X) :
    levelSet l s = ⟨fun x ↦ sSup {l' : L | x ∈ s ∧ l' = l}⟩ := rfl

/-- Evaluation of `LFuzzySet.levelSet l s` at `x`. -/
@[simp, grind =] lemma levelSet_apply [CompleteLattice L] (l : L) (s : Set X) (x : X) :
    levelSet l s x = sSup {l' : L | x ∈ s ∧ l' = l} := rfl

/-- On points `x ∈ s`, `levelSet l s` evaluates to `l`. -/
lemma levelSet_apply_of_mem [CompleteLattice L] (l : L) {s : Set X} {x : X} (hx : x ∈ s) :
    levelSet l s x = l := by simp [hx]

/-- On points `x ∉ s`, `levelSet l s` evaluates to `⊥`. -/
lemma levelSet_apply_of_notMem [CompleteLattice L] (l : L) {s : Set X} {x : X} (hx : x ∉ s) :
    levelSet l s x = ⊥ := by simp [hx]

/-- Pointwise Negoita–Ralescu resolution identity: every $L$-fuzzy set `μ` over a complete lattice
`L` satisfies `μ x = sSup {l : L | x ∈ μ.weakCut l}` for all `x : X`. -/
theorem eq_sSup_mem_weakCut [CompleteLattice L] (μ : LFuzzySet L X) (x : X) :
    μ x = sSup {l : L | x ∈ μ.weakCut l} :=
  le_antisymm (le_sSup (le_refl (μ x))) (sSup_le fun _ hl ↦ hl)

/-- Lattice Negoita–Ralescu decomposition theorem: every $L$-fuzzy set `μ` over a complete lattice
`L` is the supremum of the level $L$-fuzzy sets of its weak $\alpha$-cuts. -/
theorem eq_iSup_levelSet_weakCut [CompleteLattice L] (μ : LFuzzySet L X) :
    μ = ⨆ l : L, levelSet l (μ.weakCut l) := by
  ext x; rw [iSup_apply]
  refine le_antisymm (le_iSup_of_le (μ x) (levelSet_apply_of_mem (μ x) (le_refl _)).symm.le)
    (iSup_le fun l ↦ ?_)
  by_cases hx : x ∈ μ.weakCut l
  · rw [levelSet_apply_of_mem l hx]; exact hx
  · rw [levelSet_apply_of_notMem l hx]; exact bot_le

/-- Two $L$-fuzzy sets over a complete lattice `L` are equal if and only if all of their weak
$\alpha$-cuts coincide. -/
theorem ext_weakCut_iff [CompleteLattice L] {μ₁ μ₂ : LFuzzySet L X} :
    μ₁ = μ₂ ↔ ∀ l : L, μ₁.weakCut l = μ₂.weakCut l :=
  ⟨fun h _ ↦ h ▸ rfl, fun h ↦ by
    rw [eq_iSup_levelSet_weakCut μ₁, eq_iSup_levelSet_weakCut μ₂]; simp only [h]⟩

/-- Zadeh's lattice extension principle: pushforward of an $L$-fuzzy set `μ : LFuzzySet L X` along
`f : X → Y`, defined by `(μ.map f) y = sSup (μ '' (f ⁻¹' {y}))`. -/
def map [CompleteLattice L] (f : X → Y) (μ : LFuzzySet L X) : LFuzzySet L Y where
  memGrade y := sSup (μ '' (f ⁻¹' {y}))

/-- Definitional unfolding of `LFuzzySet.map`. -/
lemma map_def [CompleteLattice L] (f : X → Y) (μ : LFuzzySet L X) :
    μ.map f = ⟨fun y ↦ sSup (μ '' (f ⁻¹' {y}))⟩ := rfl

/-- Pointwise evaluation of Zadeh's lattice pushforward `μ.map f`. -/
@[simp, grind =] lemma map_apply [CompleteLattice L] (f : X → Y) (μ : LFuzzySet L X) (y : Y) :
    μ.map f y = sSup (μ '' (f ⁻¹' {y})) := rfl

/-- Over any complete linear order `L`, Zadeh's lattice extension principle commutes with strict
$\alpha$-cuts: `(μ.map f).strictCut l = f '' (μ.strictCut l)`. -/
theorem strictCut_map_eq_image [CompleteLinearOrder L] (f : X → Y) (μ : LFuzzySet L X) (l : L) :
    (μ.map f).strictCut l = f '' (μ.strictCut l) := by
  ext y
  simp only [mem_strictCut_iff, map_apply, lt_sSup_iff, Set.mem_image, Set.mem_preimage,
    Set.mem_singleton_iff]
  exact ⟨fun ⟨_, ⟨x, hfx, rfl⟩, hl⟩ ↦ ⟨x, hl, hfx⟩, fun ⟨x, hl, hfx⟩ ↦ ⟨μ x, ⟨x, hfx, rfl⟩, hl⟩⟩

/-- Forward inclusion of weak $\alpha$-cuts under Zadeh's lattice extension principle:
`f '' (μ.weakCut l) ⊆ (μ.map f).weakCut l`. -/
theorem image_weakCut_subset_weakCut_map [CompleteLattice L] (f : X → Y) (μ : LFuzzySet L X)
    (l : L) : f '' (μ.weakCut l) ⊆ (μ.map f).weakCut l := by
  rintro _ ⟨x, hx, rfl⟩; exact hx.trans (le_sSup ⟨x, rfl, rfl⟩)

/-- Identity law for Zadeh's lattice extension principle: `μ.map id = μ`. -/
@[simp, grind =] theorem map_id [CompleteLattice L] (μ : LFuzzySet L X) : μ.map id = μ := by
  ext x; simp [map_apply]

/-- Composition law for Zadeh's lattice extension principle:
`(μ.map f).map g = μ.map (g ∘ f)`. -/
theorem map_comp [CompleteLattice L] (f : X → Y) (g : Y → Z) (μ : LFuzzySet L X) :
    (μ.map f).map g = μ.map (g ∘ f) := by
  ext z; simp only [map_apply]
  refine le_antisymm (sSup_le ?_) (sSup_le ?_)
  · rintro _ ⟨y, hy, rfl⟩
    rw [map_apply]; apply sSup_le
    rintro _ ⟨x, hx, rfl⟩
    exact le_sSup ⟨x, (congr_arg g hx).trans hy, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩
    have h1 : μ x ≤ μ.map f (f x) := by rw [map_apply]; exact le_sSup ⟨x, rfl, rfl⟩
    exact h1.trans (le_sSup ⟨f x, hx, rfl⟩)

end LFuzzySet

section RealFuzzyMembership

variable {α E : Type*}

/-- A membership function `μ : α → ℝ` is unit-interval-valued on a crisp domain `Z : Set α` if
`0 ≤ μ z ≤ 1` for every `z ∈ Z`. -/
class IsUnitIntervalValued (μ : α → ℝ) (Z : Set α) : Prop where
  /-- Every point of `Z` has membership grade in `[0, 1]`. -/
  mem_Icc : ∀ ⦃z : α⦄, z ∈ Z → 0 ≤ μ z ∧ μ z ≤ 1

/-- Definitional unfolding of `IsUnitIntervalValued`. -/
@[simp, grind =] lemma isUnitIntervalValued_iff {μ : α → ℝ} {Z : Set α} :
    IsUnitIntervalValued μ Z ↔ ∀ z ∈ Z, 0 ≤ μ z ∧ μ z ≤ 1 :=
  ⟨fun h _ hz ↦ h.mem_Icc hz, fun h ↦ ⟨h⟩⟩

/-- Every unit-interval-valued membership function is non-negative on `Z`. -/
lemma IsUnitIntervalValued.nonneg {μ : α → ℝ} {Z : Set α} (h : IsUnitIntervalValued μ Z) {z : α}
    (hz : z ∈ Z) : 0 ≤ μ z := (h.mem_Icc hz).1

/-- Every unit-interval-valued membership function is bounded above by `1` on `Z`. -/
lemma IsUnitIntervalValued.le_one {μ : α → ℝ} {Z : Set α} (h : IsUnitIntervalValued μ Z) {z : α}
    (hz : z ∈ Z) : μ z ≤ 1 := (h.mem_Icc hz).2

/-- The image of `Z` under a unit-interval-valued membership function is bounded above. -/
lemma IsUnitIntervalValued.bddAbove_image {μ : α → ℝ} {Z : Set α} (h : IsUnitIntervalValued μ Z) :
    BddAbove (μ '' Z) := ⟨1, by rintro _ ⟨z, hz, rfl⟩; exact h.le_one hz⟩

/-- Canonical instance witnessing `IsUnitIntervalValued` for any `unitInterval`-valued map
`D : α → unitInterval` composed with `Subtype.val` on any crisp domain `Z : Set α`. -/
instance instIsUnitIntervalValuedValComp (D : α → unitInterval) (Z : Set α) :
    IsUnitIntervalValued (fun z ↦ (D z : ℝ)) Z := ⟨fun z _ ↦ ⟨(D z).property.1, (D z).property.2⟩⟩

/-- Non-vacuity witness: there exists a unit-interval-valued membership function on `ℝ`. -/
lemma exists_isUnitIntervalValued :
    ∃ (μ : ℝ → ℝ) (Z : Set ℝ), IsUnitIntervalValued μ Z :=
  ⟨fun _ ↦ 1 / 2, Set.univ, ⟨fun _ _ ↦ by norm_num⟩⟩

/-- Non-tautology witness: there exists a real-valued map that is not unit-interval-valued. -/
lemma exists_not_isUnitIntervalValued :
    ∃ (μ : ℝ → ℝ) (Z : Set ℝ), ¬ IsUnitIntervalValued μ Z :=
  ⟨fun _ ↦ 2, Set.univ, fun h ↦ by linarith [h.le_one (Set.mem_univ (0 : ℝ))]⟩

/-- A membership function `μ : α → ℝ` is normalized on a crisp domain `Z : Set α` if `Z` is
nonempty, `μ '' Z` is bounded above in `ℝ`, and `sSup (μ '' Z) = 1`. -/
def IsNormalizedMembership (μ : α → ℝ) (Z : Set α) : Prop :=
  Z.Nonempty ∧ BddAbove (μ '' Z) ∧ sSup (μ '' Z) = 1

/-- Definitional unfolding of `IsNormalizedMembership`. -/
@[simp, grind =] lemma isNormalizedMembership_iff {μ : α → ℝ} {Z : Set α} :
    IsNormalizedMembership μ Z ↔ Z.Nonempty ∧ BddAbove (μ '' Z) ∧ sSup (μ '' Z) = 1 := Iff.rfl

/-- Non-vacuity witness: there exists a normalized membership function on `ℝ`. -/
lemma exists_isNormalizedMembership :
    ∃ (μ : ℝ → ℝ) (Z : Set ℝ), IsNormalizedMembership μ Z :=
  ⟨fun _ ↦ 1, Set.univ, Set.univ_nonempty, ⟨1, fun _ ⟨_, _, h⟩ ↦ h.symm.le⟩, by simp⟩

/-- Non-tautology witness: there exists a membership function on `ℝ` that is not normalized. -/
lemma exists_not_isNormalizedMembership :
    ∃ (μ : ℝ → ℝ) (Z : Set ℝ), ¬ IsNormalizedMembership μ Z :=
  ⟨fun _ ↦ 0, Set.univ, fun ⟨_, _, h⟩ ↦ by simp at h⟩

/-- A membership function `μ : E → ℝ` on a real module `E` defines a convex fuzzy set on
`Z : Set E` if `min (μ x) (μ y) ≤ μ (t • x + (1 - t) • y)` for all `x, y ∈ Z` and `t ∈ [0, 1]`. -/
def IsConvexFuzzySet [AddCommMonoid E] [Module ℝ E] (μ : E → ℝ) (Z : Set E) : Prop :=
  ∀ ⦃x⦄, x ∈ Z → ∀ ⦃y⦄, y ∈ Z → ∀ ⦃t : ℝ⦄, 0 ≤ t → t ≤ 1 →
    min (μ x) (μ y) ≤ μ (t • x + (1 - t) • y)

/-- Definitional unfolding of `IsConvexFuzzySet`. -/
@[simp, grind =] lemma isConvexFuzzySet_iff [AddCommMonoid E] [Module ℝ E]
    {μ : E → ℝ} {Z : Set E} :
    IsConvexFuzzySet μ Z ↔ ∀ ⦃x⦄, x ∈ Z → ∀ ⦃y⦄, y ∈ Z → ∀ ⦃t : ℝ⦄, 0 ≤ t → t ≤ 1 →
      min (μ x) (μ y) ≤ μ (t • x + (1 - t) • y) := Iff.rfl

/-- On a convex domain `Z`, a membership function `μ` defines a convex fuzzy set if and only if
every superlevel set `{z : E | z ∈ Z ∧ a ≤ μ z}` is convex. -/
theorem isConvexFuzzySet_iff_forall_convex_superlevel [AddCommMonoid E] [Module ℝ E]
    {μ : E → ℝ} {Z : Set E} (hZ : Convex ℝ Z) :
    IsConvexFuzzySet μ Z ↔ ∀ a : ℝ, Convex ℝ {z : E | z ∈ Z ∧ a ≤ μ z} := by
  refine ⟨fun hμ a x hx y hy u v hu hv huv ↦ ⟨hZ hx.1 hy.1 hu hv huv, ?_⟩,
    fun h x hx y hy t ht0 ht1 ↦ (h (min (μ x) (μ y)) ⟨hx, min_le_left _ _⟩ ⟨hy, min_le_right _ _⟩
      ht0 (sub_nonneg.mpr ht1) (add_sub_cancel _ _)).2⟩
  have hv_eq : v = 1 - u := by linarith
  exact hv_eq ▸ (le_min hx.2 hy.2).trans (hμ hx.1 hy.1 hu (by linarith))

/-- Non-vacuity witness: there exists a convex fuzzy set on `ℝ`. -/
lemma exists_isConvexFuzzySet :
    ∃ (μ : ℝ → ℝ) (Z : Set ℝ), IsConvexFuzzySet μ Z :=
  ⟨fun _ ↦ 1, Set.univ, fun _ _ _ _ _ _ _ ↦ by simp⟩

/-- Non-tautology witness: there exists a membership function on `ℝ` failing fuzzy convexity. -/
lemma exists_not_isConvexFuzzySet :
    ∃ (μ : ℝ → ℝ) (Z : Set ℝ), ¬ IsConvexFuzzySet μ Z :=
  ⟨abs, Set.univ, fun h ↦ by
    have h0 := h (Set.mem_univ (-1 : ℝ)) (Set.mem_univ (1 : ℝ))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
    norm_num at h0⟩

/-- A membership function `μ : α → ℝ` on a preordered type with zero is positive on `Z : Set α` if
`μ z = 0` for all `z ∈ Z` with `z < 0`. -/
def IsPositiveFuzzySet [Zero α] [Preorder α] (μ : α → ℝ) (Z : Set α) : Prop :=
  ∀ z ∈ Z, z < 0 → μ z = 0

/-- Definitional unfolding of `IsPositiveFuzzySet`. -/
@[simp, grind =] lemma isPositiveFuzzySet_iff [Zero α] [Preorder α] {μ : α → ℝ} {Z : Set α} :
    IsPositiveFuzzySet μ Z ↔ ∀ z ∈ Z, z < 0 → μ z = 0 := Iff.rfl

/-- Non-vacuity witness: there exists a positive fuzzy set on `ℝ`. -/
lemma exists_isPositiveFuzzySet :
    ∃ (μ : ℝ → ℝ) (Z : Set ℝ), IsPositiveFuzzySet μ Z :=
  ⟨fun z ↦ max 0 z, Set.univ, fun _ _ hz ↦ max_eq_left hz.le⟩

/-- Non-tautology witness: there exists a membership function on `ℝ` that is not positive. -/
lemma exists_not_isPositiveFuzzySet :
    ∃ (μ : ℝ → ℝ) (Z : Set ℝ), ¬ IsPositiveFuzzySet μ Z :=
  ⟨fun _ ↦ 1, Set.univ, fun h ↦ one_ne_zero (h (-1) (Set.mem_univ _) (by norm_num))⟩

/-- A membership function `μ : α → ℝ` on a preordered type with zero is negative on `Z : Set α` if
`μ z = 0` for all `z ∈ Z` with `0 < z`. -/
def IsNegativeFuzzySet [Zero α] [Preorder α] (μ : α → ℝ) (Z : Set α) : Prop :=
  ∀ z ∈ Z, 0 < z → μ z = 0

/-- Definitional unfolding of `IsNegativeFuzzySet`. -/
@[simp, grind =] lemma isNegativeFuzzySet_iff [Zero α] [Preorder α] {μ : α → ℝ} {Z : Set α} :
    IsNegativeFuzzySet μ Z ↔ ∀ z ∈ Z, 0 < z → μ z = 0 := Iff.rfl

/-- Non-vacuity witness: there exists a negative fuzzy set on `ℝ`. -/
lemma exists_isNegativeFuzzySet :
    ∃ (μ : ℝ → ℝ) (Z : Set ℝ), IsNegativeFuzzySet μ Z :=
  ⟨fun z ↦ max 0 (-z), Set.univ, fun _ _ hz ↦ max_eq_left (neg_nonpos.mpr hz.le)⟩

/-- Non-tautology witness: there exists a membership function on `ℝ` that is not negative. -/
lemma exists_not_isNegativeFuzzySet :
    ∃ (μ : ℝ → ℝ) (Z : Set ℝ), ¬ IsNegativeFuzzySet μ Z :=
  ⟨fun _ ↦ 1, Set.univ, fun h ↦ one_ne_zero (h 1 (Set.mem_univ _) zero_lt_one)⟩

/-- The crisp support `{z : α | z ∈ Z ∧ 0 < μ z}` of `μ : α → ℝ` on `Z : Set α`. -/
def fuzzySupport (μ : α → ℝ) (Z : Set α) : Set α := {z : α | z ∈ Z ∧ 0 < μ z}

/-- Definitional unfolding of `fuzzySupport`. -/
lemma fuzzySupport_def (μ : α → ℝ) (Z : Set α) :
    fuzzySupport μ Z = {z : α | z ∈ Z ∧ 0 < μ z} := rfl

/-- Membership characterization for `fuzzySupport`. -/
@[simp, grind =] lemma mem_fuzzySupport {μ : α → ℝ} {Z : Set α} {z : α} :
    z ∈ fuzzySupport μ Z ↔ z ∈ Z ∧ 0 < μ z := Iff.rfl

/-- The crisp support of `μ` on `Z` is a subset of `Z`. -/
lemma fuzzySupport_subset (μ : α → ℝ) (Z : Set α) : fuzzySupport μ Z ⊆ Z := fun _ hz ↦ hz.1

end RealFuzzyMembership

section TopologicalAlphaCuts

variable {α E : Type*} [TopologicalSpace α]

/-- The topological $\alpha$-cut of `(μ, Z)` at level `a : ℝ`: `{z : α | z ∈ Z ∧ a ≤ μ z}` when
`0 < a`, and `closure (fuzzySupport μ Z)` when `a ≤ 0`. -/
noncomputable def alphaCut (μ : α → ℝ) (Z : Set α) (a : ℝ) : Set α :=
  by classical exact if 0 < a then {z : α | z ∈ Z ∧ a ≤ μ z} else closure (fuzzySupport μ Z)

/-- Formula for `alphaCut μ Z a` at a strictly positive threshold `0 < a`. -/
lemma alphaCut_of_pos {μ : α → ℝ} {Z : Set α} {a : ℝ} (ha : 0 < a) :
    alphaCut μ Z a = {z : α | z ∈ Z ∧ a ≤ μ z} := by simp [alphaCut, ha]

/-- Formula for `alphaCut μ Z a` at a nonpositive threshold `a ≤ 0`. -/
lemma alphaCut_of_nonpos {μ : α → ℝ} {Z : Set α} {a : ℝ} (ha : a ≤ 0) :
    alphaCut μ Z a = closure (fuzzySupport μ Z) := by simp [alphaCut, not_lt.mpr ha]

/-- Membership characterization for `alphaCut μ Z a` when `0 < a`. -/
@[simp, grind =] lemma mem_alphaCut_of_pos {μ : α → ℝ} {Z : Set α} {a : ℝ} (ha : 0 < a) {z : α} :
    z ∈ alphaCut μ Z a ↔ z ∈ Z ∧ a ≤ μ z := by rw [alphaCut_of_pos ha, Set.mem_ofPred_eq]

/-- The zero-level topological $\alpha$-cut equals `closure (fuzzySupport μ Z)`. -/
@[simp, grind =] lemma alphaCut_zero (μ : α → ℝ) (Z : Set α) :
    alphaCut μ Z 0 = closure (fuzzySupport μ Z) := alphaCut_of_nonpos le_rfl

/-- The crisp support is contained in the zero-level topological $\alpha$-cut. -/
lemma fuzzySupport_subset_alphaCut_zero (μ : α → ℝ) (Z : Set α) :
    fuzzySupport μ Z ⊆ alphaCut μ Z 0 := by rw [alphaCut_zero]; exact subset_closure

/-- Antitonicity of topological $\alpha$-cuts: if `a₂ ≤ a₁`, then
`alphaCut μ Z a₁ ⊆ alphaCut μ Z a₂`. -/
theorem alphaCut_antitone (μ : α → ℝ) (Z : Set α) : Antitone (alphaCut μ Z) := by
  intro a₂ a₁ ha
  by_cases ha₂ : 0 < a₂
  · rw [alphaCut_of_pos (ha₂.trans_le ha), alphaCut_of_pos ha₂]
    exact fun _ hz ↦ ⟨hz.1, ha.trans hz.2⟩
  · rw [alphaCut_of_nonpos (not_lt.mp ha₂)]
    by_cases ha₁ : 0 < a₁
    · rw [alphaCut_of_pos ha₁]; exact fun _ hz ↦ subset_closure ⟨hz.1, ha₁.trans_le hz.2⟩
    · rw [alphaCut_of_nonpos (not_lt.mp ha₁)]

/-- When `Z` is closed, every topological $\alpha$-cut `alphaCut μ Z a` is contained in `Z`. -/
lemma alphaCut_subset_domain {μ : α → ℝ} {Z : Set α} (hZ : IsClosed Z) (a : ℝ) :
    alphaCut μ Z a ⊆ Z := by
  by_cases ha : 0 < a
  · rw [alphaCut_of_pos ha]; exact fun _ hz ↦ hz.1
  · rw [alphaCut_of_nonpos (not_lt.mp ha)]
    exact hZ.closure_subset_iff.mpr (fuzzySupport_subset μ Z)

/-- If every positive superlevel set `{z : α | z ∈ Z ∧ c ≤ μ z}` (`0 < c`) is closed, then every
topological $\alpha$-cut `alphaCut μ Z a` is closed. -/
theorem isClosed_alphaCut_of_isClosed_superlevel {μ : α → ℝ} {Z : Set α}
    (hclosed : ∀ c : ℝ, 0 < c → IsClosed {z : α | z ∈ Z ∧ c ≤ μ z}) (a : ℝ) :
    IsClosed (alphaCut μ Z a) := by
  by_cases ha : 0 < a
  · rw [alphaCut_of_pos ha]; exact hclosed a ha
  · rw [alphaCut_of_nonpos (not_lt.mp ha)]; exact isClosed_closure

/-- If `Z` is closed and `μ` is continuous on `Z`, then every topological $\alpha$-cut is closed. -/
theorem isClosed_alphaCut {μ : α → ℝ} {Z : Set α} (hZ : IsClosed Z) (hμ : ContinuousOn μ Z)
    (a : ℝ) : IsClosed (alphaCut μ Z a) :=
  isClosed_alphaCut_of_isClosed_superlevel
    (fun _ _ ↦ hμ.preimage_isClosed_of_isClosed hZ isClosed_Ici) a

/-- In a topological real module with continuous addition and scalar multiplication, if `Z` is
convex and `μ` defines a convex fuzzy set on `Z`, then every `alphaCut μ Z a` is convex. -/
theorem convex_alphaCut [AddCommMonoid E] [Module ℝ E] [TopologicalSpace E]
    [ContinuousAdd E] [ContinuousConstSMul ℝ E]
    {μ : E → ℝ} {Z : Set E} (hZ : Convex ℝ Z) (hμ : IsConvexFuzzySet μ Z) (a : ℝ) :
    Convex ℝ (alphaCut μ Z a) := by
  by_cases ha : 0 < a
  · rw [alphaCut_of_pos ha]; exact (isConvexFuzzySet_iff_forall_convex_superlevel hZ).mp hμ a
  · rw [alphaCut_of_nonpos (not_lt.mp ha)]
    have hsupp : Convex ℝ (fuzzySupport μ Z) := fun x hx y hy u v hu hv huv ↦ by
      refine ⟨hZ hx.1 hy.1 hu hv huv, ?_⟩
      have hv_eq : v = 1 - u := by linarith
      exact hv_eq ▸ (lt_min hx.2 hy.2).trans_le (hμ hx.1 hy.1 hu (by linarith))
    intro x hx y hy u v hu hv huv
    let f : E → E → E := fun x' y' ↦ u • x' + v • y'
    have hf : Continuous (Function.uncurry f) :=
      (continuous_fst.const_smul u).add (continuous_snd.const_smul v)
    change f x y ∈ closure (fuzzySupport μ Z)
    exact map_mem_closure₂ hf hx hy fun _ hx' _ hy' ↦ hsupp hx' hy' hu hv huv

/-- The symmetric tent membership function on `ℝ`, `tentMembership z = max 0 (1 - |z|)`. -/
def tentMembership (z : ℝ) : ℝ := max 0 (1 - |z|)

/-- Evaluation formula for `tentMembership`. -/
@[simp, grind =] lemma tentMembership_apply (z : ℝ) : tentMembership z = max 0 (1 - |z|) := rfl

private lemma tentMembership_ge_iff {a z : ℝ} (ha0 : 0 < a) :
    a ≤ tentMembership z ↔ z ∈ Set.Icc (a - 1) (1 - a) := by
  rw [tentMembership_apply, le_max_iff, Set.mem_Icc, or_iff_right (not_le.mpr ha0), le_sub_comm,
    abs_le]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, h2⟩⟩

/-- The symmetric tent membership function `tentMembership` is continuous on `ℝ`. -/
theorem continuous_tentMembership : Continuous tentMembership :=
  continuous_const.max (continuous_const.sub continuous_abs)

/-- The symmetric tent membership function `tentMembership` is unit-interval-valued on `ℝ`. -/
theorem isUnitIntervalValued_tentMembership : IsUnitIntervalValued tentMembership Set.univ :=
  ⟨fun z _ ↦ ⟨le_max_left 0 _, max_le zero_le_one (sub_le_self 1 (abs_nonneg z))⟩⟩

/-- The symmetric tent membership function `tentMembership` is normalized on `ℝ`. -/
theorem isNormalizedMembership_tentMembership : IsNormalizedMembership tentMembership Set.univ := by
  refine ⟨Set.univ_nonempty, isUnitIntervalValued_tentMembership.bddAbove_image,
    le_antisymm (csSup_le (Set.univ_nonempty.image _) fun _ ⟨z, hz, h⟩ ↦
      h ▸ isUnitIntervalValued_tentMembership.le_one hz) ?_⟩
  have h0 : tentMembership 0 = 1 := by simp
  exact h0 ▸ le_csSup isUnitIntervalValued_tentMembership.bddAbove_image ⟨0, Set.mem_univ 0, rfl⟩

/-- The symmetric tent function defines a convex fuzzy set on `ℝ`. -/
theorem isConvexFuzzySet_tentMembership : IsConvexFuzzySet tentMembership Set.univ := by
  rw [isConvexFuzzySet_iff_forall_convex_superlevel convex_univ]; intro a
  by_cases ha0 : 0 < a
  · have h_eq : {z : ℝ | z ∈ (Set.univ : Set ℝ) ∧ a ≤ tentMembership z} =
        Set.Icc (a - 1) (1 - a) := by
      ext z; simp only [Set.mem_ofPred_eq, Set.mem_univ, true_and, tentMembership_ge_iff ha0]
    rw [h_eq]; exact convex_Icc (a - 1) (1 - a)
  · have h_eq : {z : ℝ | z ∈ (Set.univ : Set ℝ) ∧ a ≤ tentMembership z} = Set.univ := by
      ext z; simp only [Set.mem_ofPred_eq, Set.mem_univ, true_and, iff_true, tentMembership_apply]
      exact (not_lt.mp ha0).trans (le_max_left 0 (1 - |z|))
    rw [h_eq]; exact convex_univ

/-- Fuzzy convexity does not imply function convexity: `tentMembership` is not convex on `ℝ`. -/
theorem not_convexOn_tentMembership : ¬ ConvexOn ℝ Set.univ tentMembership := fun hconv ↦ by
  have h := hconv.2 (Set.mem_univ (-1 : ℝ)) (Set.mem_univ (1 : ℝ))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  norm_num [tentMembership_apply] at h

/-- For `0 ≤ a`, `alphaCut tentMembership Set.univ a = Set.Icc (a - 1) (1 - a)`. -/
theorem alphaCut_tentMembership_eq_Icc {a : ℝ} (ha0 : 0 ≤ a) :
    alphaCut tentMembership Set.univ a = Set.Icc (a - 1) (1 - a) := by
  by_cases ha : 0 < a
  · rw [alphaCut_of_pos ha]; ext z
    simp only [Set.mem_ofPred_eq, Set.mem_univ, true_and, tentMembership_ge_iff ha]
  · obtain rfl : a = 0 := le_antisymm (not_lt.mp ha) ha0
    have hsupp : fuzzySupport tentMembership Set.univ = Set.Ioo (-1 : ℝ) 1 := by
      ext z; simp [sub_pos, abs_lt]
    rw [alphaCut_zero, hsupp, closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)]; norm_num

end TopologicalAlphaCuts

section NonInteractivity

variable {ι : Type*} {α : ι → Type*}

/-- Non-interactivity in the membership sense: `μJoint z` equals the minimum of the marginals
`μ i (z i)` for all `z` in `Set.pi Set.univ Z`. -/
def IsNonInteractiveMembership [Fintype ι] [Nonempty ι] (μJoint : (∀ i, α i) → ℝ)
    (μ : ∀ i, α i → ℝ) (Z : ∀ i, Set (α i)) : Prop :=
  ∀ z ∈ Set.pi Set.univ Z,
    μJoint z = Finset.univ.inf' Finset.univ_nonempty (fun i ↦ μ i (z i))

/-- Definitional unfolding of `IsNonInteractiveMembership`. -/
@[simp, grind =] lemma isNonInteractiveMembership_iff [Fintype ι] [Nonempty ι]
    {μJoint : (∀ i, α i) → ℝ} {μ : ∀ i, α i → ℝ} {Z : ∀ i, Set (α i)} :
    IsNonInteractiveMembership μJoint μ Z ↔
      ∀ z ∈ Set.pi Set.univ Z,
        μJoint z = Finset.univ.inf' Finset.univ_nonempty (fun i ↦ μ i (z i)) := Iff.rfl

/-- Non-interactivity in the $\alpha$-cut sense: for every `a ∈ [0, 1]`, the `a`-cut of `μJoint`
on `Set.pi Set.univ Z` equals `Set.pi Set.univ (fun i ↦ alphaCut (μ i) (Z i) a)`. -/
def IsNonInteractiveAlphaCut [∀ i, TopologicalSpace (α i)]
    (μJoint : (∀ i, α i) → ℝ) (μ : ∀ i, α i → ℝ) (Z : ∀ i, Set (α i)) : Prop :=
  ∀ a : ℝ, 0 ≤ a → a ≤ 1 →
    alphaCut μJoint (Set.pi Set.univ Z) a = Set.pi Set.univ (fun i ↦ alphaCut (μ i) (Z i) a)

/-- Definitional unfolding of `IsNonInteractiveAlphaCut`. -/
@[simp, grind =] lemma isNonInteractiveAlphaCut_iff [∀ i, TopologicalSpace (α i)]
    {μJoint : (∀ i, α i) → ℝ} {μ : ∀ i, α i → ℝ} {Z : ∀ i, Set (α i)} :
    IsNonInteractiveAlphaCut μJoint μ Z ↔
      ∀ a : ℝ, 0 ≤ a → a ≤ 1 →
        alphaCut μJoint (Set.pi Set.univ Z) a =
          Set.pi Set.univ (fun i ↦ alphaCut (μ i) (Z i) a) := Iff.rfl

/-- Equivalence of membership non-interactivity and $\alpha$-cut non-interactivity for
unit-interval-valued fuzzy sets over a finite nonempty index type. -/
theorem isNonInteractiveMembership_iff_isNonInteractiveAlphaCut [Fintype ι] [Nonempty ι]
    [∀ i, TopologicalSpace (α i)] {μJoint : (∀ i, α i) → ℝ} {μ : ∀ i, α i → ℝ}
    {Z : ∀ i, Set (α i)} (hvalidJoint : IsUnitIntervalValued μJoint (Set.pi Set.univ Z))
    (hvalid : ∀ i, IsUnitIntervalValued (μ i) (Z i)) :
    IsNonInteractiveMembership μJoint μ Z ↔ IsNonInteractiveAlphaCut μJoint μ Z := by
  constructor
  · rintro h a ha0 -
    by_cases ha : 0 < a
    · ext z
      simp only [mem_alphaCut_of_pos ha, Set.mem_pi, Set.mem_univ, forall_true_left]
      refine ⟨fun ⟨hz, hle⟩ i ↦ ⟨hz i, ?_⟩, fun hz ↦ ⟨fun i ↦ (hz i).1, ?_⟩⟩
      · rw [h z (fun j _ ↦ hz j), Finset.le_inf'_iff] at hle; exact hle i (Finset.mem_univ i)
      · rw [h z (fun j _ ↦ (hz j).1), Finset.le_inf'_iff]; exact fun i _ ↦ (hz i).2
    · obtain rfl : a = 0 := le_antisymm (not_lt.mp ha) ha0
      simp only [alphaCut_zero]
      have hsupp : fuzzySupport μJoint (Set.pi Set.univ Z) =
          Set.pi Set.univ (fun i ↦ fuzzySupport (μ i) (Z i)) := by
        ext z; simp only [mem_fuzzySupport, Set.mem_pi, Set.mem_univ, forall_true_left]
        refine ⟨fun ⟨hz, hpos⟩ i ↦ ⟨hz i, ?_⟩, fun hz ↦ ⟨fun i ↦ (hz i).1, ?_⟩⟩
        · rw [h z (fun j _ ↦ hz j), Finset.lt_inf'_iff] at hpos; exact hpos i (Finset.mem_univ i)
        · rw [h z (fun j _ ↦ (hz j).1), Finset.lt_inf'_iff]; exact fun i _ ↦ (hz i).2
      rw [hsupp, closure_pi_set]
  · intro h z hz
    let m := Finset.univ.inf' Finset.univ_nonempty (fun i ↦ μ i (z i))
    have hm0 : 0 ≤ m := (Finset.le_inf'_iff Finset.univ_nonempty _).mpr fun i _ ↦
      (hvalid i).nonneg (hz i (Set.mem_univ i))
    have hm1 : m ≤ 1 := by
      obtain ⟨i₀, hi₀⟩ := Finset.univ_nonempty (α := ι)
      exact (Finset.inf'_le _ hi₀).trans ((hvalid i₀).le_one (hz i₀ (Set.mem_univ i₀)))
    apply le_antisymm
    · by_cases hpos : 0 < μJoint z
      · have hz_mem : z ∈ alphaCut μJoint (Set.pi Set.univ Z) (μJoint z) :=
          (mem_alphaCut_of_pos hpos).mpr ⟨hz, le_rfl⟩
        rw [h (μJoint z) (hvalidJoint.nonneg hz) (hvalidJoint.le_one hz)] at hz_mem
        exact (Finset.le_inf'_iff _ _).mpr fun i _ ↦
          ((mem_alphaCut_of_pos hpos).mp (hz_mem i (Set.mem_univ i))).2
      · linarith
    · by_cases hpos : 0 < m
      · have hz_mem : z ∈ Set.pi Set.univ (fun i ↦ alphaCut (μ i) (Z i) m) := fun i _ ↦
          (mem_alphaCut_of_pos hpos).mpr
            ⟨hz i (Set.mem_univ i), Finset.inf'_le _ (Finset.mem_univ i)⟩
        rw [← h m hm0 hm1] at hz_mem; exact ((mem_alphaCut_of_pos hpos).mp hz_mem).2
      · linarith [hvalidJoint.nonneg hz]

/-- Non-vacuity witness: there exists a joint membership satisfying `IsNonInteractiveMembership`. -/
lemma exists_isNonInteractiveMembership :
    ∃ (μJoint : (Fin 2 → ℝ) → ℝ) (μ : Fin 2 → ℝ → ℝ) (Z : Fin 2 → Set ℝ),
      IsNonInteractiveMembership μJoint μ Z :=
  ⟨fun _ ↦ 1, fun _ _ ↦ 1, fun _ ↦ Set.univ, fun _ _ ↦ by simp⟩

/-- Non-tautology witness: there exists a joint membership failing `IsNonInteractiveMembership`. -/
lemma exists_not_isNonInteractiveMembership :
    ∃ (μJoint : (Fin 2 → ℝ) → ℝ) (μ : Fin 2 → ℝ → ℝ) (Z : Fin 2 → Set ℝ),
      ¬ IsNonInteractiveMembership μJoint μ Z :=
  ⟨fun _ ↦ 0, fun _ _ ↦ 1, fun _ ↦ Set.univ,
    fun h ↦ by have h0 := h (fun _ ↦ 0) (by simp); simp at h0⟩

/-- Non-vacuity witness: there exists a joint membership satisfying `IsNonInteractiveAlphaCut`. -/
lemma exists_isNonInteractiveAlphaCut :
    ∃ (μJoint : (Fin 2 → ℝ) → ℝ) (μ : Fin 2 → ℝ → ℝ) (Z : Fin 2 → Set ℝ),
      IsNonInteractiveAlphaCut μJoint μ Z :=
  ⟨fun _ ↦ 1, fun _ _ ↦ 1, fun _ ↦ Set.univ,
    (isNonInteractiveMembership_iff_isNonInteractiveAlphaCut
      ⟨fun _ _ ↦ by norm_num⟩ (fun _ ↦ ⟨fun _ _ ↦ by norm_num⟩)).mp fun _ _ ↦ by simp⟩

/-- Non-tautology witness: there exists a joint membership failing `IsNonInteractiveAlphaCut`. -/
lemma exists_not_isNonInteractiveAlphaCut :
    ∃ (μJoint : (Fin 2 → ℝ) → ℝ) (μ : Fin 2 → ℝ → ℝ) (Z : Fin 2 → Set ℝ),
      ¬ IsNonInteractiveAlphaCut μJoint μ Z :=
  ⟨fun _ ↦ 0, fun _ _ ↦ 1, fun _ ↦ Set.univ, fun h ↦ by
    have hm := (isNonInteractiveMembership_iff_isNonInteractiveAlphaCut
      ⟨fun _ _ ↦ by norm_num⟩ (fun _ ↦ ⟨fun _ _ ↦ by norm_num⟩)).mpr h (fun _ ↦ 0) (by simp)
    simp at hm⟩

end NonInteractivity

section FullerExtensionPrinciple

variable {α β : Type*}

/-- Fullér's generalized extension principle: the output membership function on `β` induced by an
input membership `μ : α → ℝ` on crisp domain `Z : Set α` along `g : α → β`. -/
noncomputable def extensionMembership (μ : α → ℝ) (Z : Set α) (g : α → β) (w : β) : ℝ :=
  by classical exact if (Z ∩ g ⁻¹' {w}).Nonempty then sSup (μ '' (Z ∩ g ⁻¹' {w})) else 0

/-- Evaluation of `extensionMembership` when the fiber `Z ∩ g ⁻¹' {w}` is nonempty. -/
lemma extensionMembership_of_nonempty {μ : α → ℝ} {Z : Set α} {g : α → β} {w : β}
    (hne : (Z ∩ g ⁻¹' {w}).Nonempty) :
    extensionMembership μ Z g w = sSup (μ '' (Z ∩ g ⁻¹' {w})) := by simp [extensionMembership, hne]

/-- Evaluation of `extensionMembership` when the fiber `Z ∩ g ⁻¹' {w}` is empty. -/
lemma extensionMembership_of_not_nonempty {μ : α → ℝ} {Z : Set α} {g : α → β} {w : β}
    (hne : ¬ (Z ∩ g ⁻¹' {w}).Nonempty) :
    extensionMembership μ Z g w = 0 := by simp [extensionMembership, hne]

/-- Zadeh's sup-min extension principle for a finite nonempty family of marginals
`μ : ∀ i, α i → ℝ` on `Z : ∀ i, Set (α i)` along `g : (∀ i, α i) → β`. -/
noncomputable def zadehExtensionMembership {ι : Type*} [Fintype ι] [Nonempty ι] {α : ι → Type*}
    (μ : ∀ i, α i → ℝ) (Z : ∀ i, Set (α i)) (g : (∀ i, α i) → β) (w : β) : ℝ :=
  extensionMembership
    (fun z ↦ Finset.univ.inf' Finset.univ_nonempty (fun i ↦ μ i (z i))) (Set.pi Set.univ Z) g w

/-- Evaluation formula for `zadehExtensionMembership`. -/
@[simp, grind =] lemma zadehExtensionMembership_apply
    {ι : Type*} [Fintype ι] [Nonempty ι] {α : ι → Type*}
    (μ : ∀ i, α i → ℝ) (Z : ∀ i, Set (α i)) (g : (∀ i, α i) → β) (w : β) :
    zadehExtensionMembership μ Z g w = extensionMembership
      (fun z ↦ Finset.univ.inf' Finset.univ_nonempty (fun i ↦ μ i (z i)))
      (Set.pi Set.univ Z) g w := rfl

/-- When `μJoint` is non-interactive with marginals `μ`, Fullér's generalized extension principle
coincides with Zadeh's sup-min extension principle. -/
theorem extensionMembership_eq_zadehExtensionMembership
    {ι : Type*} [Fintype ι] [Nonempty ι] {α : ι → Type*}
    {μJoint : (∀ i, α i) → ℝ} {μ : ∀ i, α i → ℝ} {Z : ∀ i, Set (α i)}
    (h : IsNonInteractiveMembership μJoint μ Z) (g : (∀ i, α i) → β) (w : β) :
    extensionMembership μJoint (Set.pi Set.univ Z) g w = zadehExtensionMembership μ Z g w := by
  rw [zadehExtensionMembership_apply]
  by_cases hne : (Set.pi Set.univ Z ∩ g ⁻¹' {w}).Nonempty
  · rw [extensionMembership_of_nonempty hne, extensionMembership_of_nonempty hne]
    congr 1; ext y; simp only [Set.mem_image, Set.mem_inter_iff]
    exact ⟨fun ⟨z, ⟨hzZ, hzg⟩, hzy⟩ ↦ ⟨z, ⟨hzZ, hzg⟩, by rw [← h z hzZ, hzy]⟩,
      fun ⟨z, ⟨hzZ, hzg⟩, hzy⟩ ↦ ⟨z, ⟨hzZ, hzg⟩, by rw [h z hzZ, hzy]⟩⟩
  · rw [extensionMembership_of_not_nonempty hne, extensionMembership_of_not_nonempty hne]

private lemma bddAbove_image_inter_preimage {μ : α → ℝ} {Z : Set α}
    (hvalid : IsUnitIntervalValued μ Z) (g : α → β) (w : β) : BddAbove (μ '' (Z ∩ g ⁻¹' {w})) :=
  hvalid.bddAbove_image.mono (Set.image_mono Set.inter_subset_left)

private lemma le_extensionMembership_apply {μ : α → ℝ} {Z : Set α}
    (hvalid : IsUnitIntervalValued μ Z) (g : α → β) {z : α} (hz : z ∈ Z) :
    μ z ≤ extensionMembership μ Z g (g z) := by
  have hmem : z ∈ Z ∩ g ⁻¹' {g z} := ⟨hz, rfl⟩
  rw [extensionMembership_of_nonempty ⟨z, hmem⟩]
  exact le_csSup (bddAbove_image_inter_preimage hvalid g (g z)) ⟨z, hmem, rfl⟩

private lemma fuzzySupport_extensionMembership_eq_image_fuzzySupport
    {μ : α → ℝ} {Z : Set α} (hvalid : IsUnitIntervalValued μ Z) (g : α → β) :
    fuzzySupport (extensionMembership μ Z g) Set.univ = g '' fuzzySupport μ Z := by
  ext w; simp only [mem_fuzzySupport, Set.mem_univ, true_and, Set.mem_image]
  constructor
  · intro hwpos
    by_cases hne : (Z ∩ g ⁻¹' {w}).Nonempty
    · rw [extensionMembership_of_nonempty hne] at hwpos
      obtain ⟨_, ⟨z, ⟨hzZ, hzg⟩, rfl⟩, hypos⟩ := exists_lt_of_lt_csSup (hne.image μ) hwpos
      exact ⟨z, ⟨hzZ, hypos⟩, hzg⟩
    · rw [extensionMembership_of_not_nonempty hne] at hwpos; exact (lt_irrefl 0 hwpos).elim
  · rintro ⟨z, ⟨hzZ, hzpos⟩, rfl⟩
    exact hzpos.trans_le (le_extensionMembership_apply hvalid g hzZ)

variable [TopologicalSpace α] [TopologicalSpace β]

/-- Fullér's generalized extension principle representation theorem for a unit-interval-valued
membership `μ` with closed positive superlevel sets on a closed domain `Z` with compact zero-cut,
and a map `g` continuous on `Z` into a Hausdorff space `β`: for every `0 ≤ a`,
`alphaCut (extensionMembership μ Z g) Set.univ a = g '' alphaCut μ Z a`. -/
theorem alphaCut_extensionMembership_eq_image_of_isClosed_superlevel [T2Space β]
    {μ : α → ℝ} {Z : Set α} (hZ_closed : IsClosed Z) (hZ0_compact : IsCompact (alphaCut μ Z 0))
    (hvalid : IsUnitIntervalValued μ Z)
    (hμClosed : ∀ c : ℝ, 0 < c → IsClosed {z : α | z ∈ Z ∧ c ≤ μ z})
    {g : α → β} (hg : ContinuousOn g Z) {a : ℝ} (ha0 : 0 ≤ a) :
    alphaCut (extensionMembership μ Z g) Set.univ a = g '' alphaCut μ Z a := by
  apply Set.Subset.antisymm
  · by_cases ha : 0 < a
    · intro w hw
      rcases (mem_alphaCut_of_pos ha).mp hw with ⟨_, hwa⟩
      have hwpos : 0 < extensionMembership μ Z g w := ha.trans_le hwa
      by_cases hne : (Z ∩ g ⁻¹' {w}).Nonempty
      · rw [extensionMembership_of_nonempty hne] at hwa
        let K := Z ∩ g ⁻¹' {w}
        have hK_closed : IsClosed K :=
          hg.preimage_isClosed_of_isClosed hZ_closed isClosed_singleton
        let ι := Set.Ioo (0 : ℝ) a
        let F : ι → Set α := fun c ↦ K ∩ alphaCut μ Z c.val
        have hF_closed : ∀ c : ι, IsClosed (F c) := fun c ↦
          hK_closed.inter (isClosed_alphaCut_of_isClosed_superlevel hμClosed c.val)
        have hF_compact : ∀ c : ι, IsCompact (F c) := fun c ↦
          hZ0_compact.of_isClosed_subset (hF_closed c) fun z hz ↦
            alphaCut_antitone μ Z (le_of_lt c.property.1) hz.2
        have hF_nonempty : ∀ c : ι, (F c).Nonempty := fun c ↦ by
          obtain ⟨_, ⟨z, hzK, rfl⟩, hcz⟩ :=
            (lt_csSup_iff (bddAbove_image_inter_preimage hvalid g w) (hne.image μ)).mp
              (c.property.2.trans_le hwa)
          exact ⟨z, hzK, (mem_alphaCut_of_pos c.property.1).mpr ⟨hzK.1, le_of_lt hcz⟩⟩
        have hF_dir : Directed (· ⊇ ·) F := fun c₁ c₂ ↦
          ⟨⟨max c₁.val c₂.val, lt_max_of_lt_left c₁.property.1, max_lt c₁.property.2 c₂.property.2⟩,
            fun _ hz ↦ ⟨hz.1, alphaCut_antitone μ Z (le_max_left _ _) hz.2⟩,
            fun _ hz ↦ ⟨hz.1, alphaCut_antitone μ Z (le_max_right _ _) hz.2⟩⟩
        obtain ⟨z₀, hz₀⟩ :=
          @IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed _ _ _
            ⟨⟨a / 2, by linarith, by linarith⟩⟩ F hF_dir hF_nonempty hF_compact hF_closed
        rw [Set.mem_iInter] at hz₀
        have hz₀K : z₀ ∈ K := (hz₀ ⟨a / 2, by linarith, by linarith⟩).1
        refine ⟨z₀, (mem_alphaCut_of_pos ha).mpr ⟨hz₀K.1, ?_⟩, hz₀K.2⟩
        by_contra hlt
        have hμ_nn : 0 ≤ μ z₀ := hvalid.nonneg hz₀K.1
        have hc0 : 0 < (μ z₀ + a) / 2 := by linarith [not_le.mp hlt]
        have hca : (μ z₀ + a) / 2 < a := by linarith [not_le.mp hlt]
        have hc_le := ((mem_alphaCut_of_pos hc0).mp (hz₀ ⟨(μ z₀ + a) / 2, hc0, hca⟩).2).2
        linarith
      · rw [extensionMembership_of_not_nonempty hne] at hwpos; exact (lt_irrefl 0 hwpos).elim
    · obtain rfl : a = 0 := le_antisymm (not_lt.mp ha) ha0
      rw [alphaCut_zero, fuzzySupport_extensionMembership_eq_image_fuzzySupport hvalid g]
      exact (hZ0_compact.image_of_continuousOn
        (hg.mono (alphaCut_subset_domain hZ_closed 0))).isClosed.closure_subset_iff.mpr
          (Set.image_mono (fuzzySupport_subset_alphaCut_zero μ Z))
  · by_cases ha : 0 < a
    · rw [alphaCut_of_pos ha, alphaCut_of_pos ha]
      rintro _ ⟨z, ⟨hzZ, hza⟩, rfl⟩
      exact ⟨Set.mem_univ _, hza.trans (le_extensionMembership_apply hvalid g hzZ)⟩
    · rw [alphaCut_of_nonpos (not_lt.mp ha), alphaCut_of_nonpos (not_lt.mp ha),
        fuzzySupport_extensionMembership_eq_image_fuzzySupport hvalid g]
      exact (hg.mono (hZ_closed.closure_subset_iff.mpr (fuzzySupport_subset μ Z))).image_closure

/-- Fullér's generalized extension principle representation theorem for a unit-interval-valued
membership `μ` and map `g` into a Hausdorff space `β`, both continuous on a closed domain `Z` with
compact zero-cut: for every `0 ≤ a`,
`alphaCut (extensionMembership μ Z g) Set.univ a = g '' alphaCut μ Z a`. -/
theorem alphaCut_extensionMembership_eq_image [T2Space β]
    {μ : α → ℝ} {Z : Set α} (hZ_closed : IsClosed Z) (hZ0_compact : IsCompact (alphaCut μ Z 0))
    (hvalid : IsUnitIntervalValued μ Z) (hμ : ContinuousOn μ Z)
    {g : α → β} (hg : ContinuousOn g Z) {a : ℝ} (ha0 : 0 ≤ a) :
    alphaCut (extensionMembership μ Z g) Set.univ a = g '' alphaCut μ Z a :=
  alphaCut_extensionMembership_eq_image_of_isClosed_superlevel
    hZ_closed hZ0_compact hvalid
    (fun c hc ↦ by rw [← alphaCut_of_pos hc]; exact isClosed_alphaCut hZ_closed hμ c) hg ha0

/-- The continuous asymptotic membership function on `ℝ`,
`asymptoticMembership z = max 0 z / (1 + max 0 z)`, whose zero-cut `[0, ∞)` is non-compact. -/
noncomputable def asymptoticMembership (z : ℝ) : ℝ := max 0 z / (1 + max 0 z)

/-- Evaluation formula for `asymptoticMembership`. -/
@[simp, grind =] lemma asymptoticMembership_apply (z : ℝ) :
    asymptoticMembership z = max 0 z / (1 + max 0 z) := rfl

private lemma asymptoticMembership_lt_one (z : ℝ) : asymptoticMembership z < 1 := by
  rw [asymptoticMembership_apply]
  exact (div_lt_one (by linarith [le_max_left (0 : ℝ) z])).mpr (by linarith)

/-- The asymptotic membership function `asymptoticMembership` is continuous on `ℝ`. -/
theorem continuous_asymptoticMembership : Continuous asymptoticMembership :=
  (continuous_const.max continuous_id).div
    (continuous_const.add (continuous_const.max continuous_id))
    fun z ↦ by linarith [le_max_left (0 : ℝ) z]

/-- The asymptotic membership function `asymptoticMembership` is unit-interval-valued on `ℝ`. -/
theorem isUnitIntervalValued_asymptoticMembership :
    IsUnitIntervalValued asymptoticMembership Set.univ :=
  ⟨fun z _ ↦ ⟨div_nonneg (le_max_left 0 z) (by linarith [le_max_left (0 : ℝ) z]),
    (asymptoticMembership_lt_one z).le⟩⟩

/-- The asymptotic membership function `asymptoticMembership` is normalized on `ℝ`. -/
theorem isNormalizedMembership_asymptoticMembership :
    IsNormalizedMembership asymptoticMembership Set.univ := by
  refine ⟨Set.univ_nonempty, isUnitIntervalValued_asymptoticMembership.bddAbove_image,
    le_antisymm (csSup_le (Set.univ_nonempty.image _) fun _ ⟨z, hz, h⟩ ↦
      h ▸ isUnitIntervalValued_asymptoticMembership.le_one hz) (le_of_forall_lt fun c hc ↦ ?_)⟩
  by_cases hc0 : c < 0
  · have h0 : asymptoticMembership 0 = 0 := by simp
    exact hc0.trans_le (h0 ▸ le_csSup isUnitIntervalValued_asymptoticMembership.bddAbove_image
      ⟨0, Set.mem_univ 0, rfl⟩)
  · have hc0' : 0 ≤ c := not_lt.mp hc0
    have h1c : 0 < 1 - c := sub_pos.mpr hc
    let z := c / (1 - c) + 1
    have hz_pos : 0 < z := by positivity
    have hlt : c < asymptoticMembership z := by
      rw [asymptoticMembership_apply, max_eq_right hz_pos.le, lt_div_iff₀ (by linarith)]
      nlinarith [div_mul_cancel₀ c (ne_of_gt h1c)]
    exact hlt.trans_le (le_csSup isUnitIntervalValued_asymptoticMembership.bddAbove_image
      ⟨z, Set.mem_univ z, rfl⟩)

/-- The asymptotic membership function `asymptoticMembership` defines a convex fuzzy set on `ℝ`. -/
theorem isConvexFuzzySet_asymptoticMembership :
    IsConvexFuzzySet asymptoticMembership Set.univ := by
  have hmono : Monotone asymptoticMembership := fun x y hxy ↦ by
    have ha : 0 ≤ max (0 : ℝ) x := le_max_left 0 x
    have hab : max (0 : ℝ) x ≤ max (0 : ℝ) y := max_le_max_left 0 hxy
    rw [asymptoticMembership_apply, asymptoticMembership_apply,
      div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  intro x _ y _ t ht0 ht1
  rw [← hmono.map_min]
  exact hmono (by simp only [smul_eq_mul]; nlinarith [min_le_left x y, min_le_right x y])

/-- Without compactness of `alphaCut μ Z 0`, the $\alpha$-cut representation theorem for
`extensionMembership` fails at `a = 1` for `asymptoticMembership` and `g = 0`. -/
theorem alphaCut_extensionMembership_ne_image_asymptoticMembership :
    alphaCut (extensionMembership asymptoticMembership Set.univ (Function.const ℝ (0 : ℝ)))
        Set.univ 1 ≠
      (Function.const ℝ (0 : ℝ)) '' alphaCut asymptoticMembership Set.univ 1 := by
  have hcut1 : alphaCut asymptoticMembership Set.univ 1 = ∅ := by
    rw [alphaCut_of_pos one_pos]; ext z
    simp only [Set.mem_ofPred_eq, Set.mem_univ, true_and, Set.mem_empty_iff_false, iff_false]
    exact not_le.mpr (asymptoticMembership_lt_one z)
  rw [hcut1, Set.image_empty]; intro h_empty
  have h0_mem : (0 : ℝ) ∈
      alphaCut (extensionMembership asymptoticMembership Set.univ (Function.const ℝ (0 : ℝ)))
        Set.univ 1 := by
    rw [mem_alphaCut_of_pos one_pos]; refine ⟨Set.mem_univ 0, ?_⟩
    have h_eq : (Set.univ : Set ℝ) ∩ (Function.const ℝ (0 : ℝ)) ⁻¹' {0} = Set.univ := by ext; simp
    have hne : ((Set.univ : Set ℝ) ∩ (Function.const ℝ (0 : ℝ)) ⁻¹' {0}).Nonempty := by
      rw [h_eq]; exact Set.univ_nonempty
    rw [extensionMembership_of_nonempty hne, h_eq,
      isNormalizedMembership_asymptoticMembership.2.2]
  rw [h_empty] at h0_mem; exact h0_mem

end FullerExtensionPrinciple

end FuzzySet
