module

public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Bi-Lipschitz Mappings, Closure Extensions, and Derivative Criteria

Quantitative metric geometry studies properties of extended pseudometric and metric spaces
preserved under controlled two-sided multiplicative distortion of distances. While `LipschitzWith`
and `LipschitzOnWith` bound expansion from above and `AntilipschitzWith` bounds global compression
from below, subset-localized antilipschitz maps and bi-Lipschitz maps combine lower and upper
distortion bounds both globally and on arbitrary subsets.

This module introduces `AntilipschitzOnWith`, `BiLipschitzWith`, and `BiLipschitzOnWith` on
extended pseudometric spaces (`PseudoEMetricSpace`), develops their compositional, pseudometric,
and topological-embedding calculus, proves lossless preservation of antilipschitz, Lipschitz, and
bi-Lipschitz constants across topological closures together with Hausdorff extension uniqueness,
and establishes a mean-value derivative criterion and nontrivial witnesses on `ℝ`.

## Main declarations

- `AntilipschitzOnWith`: subset-localized `K`-antilipschitz predicate on extended pseudometric
  spaces (`edist x y ≤ K * edist (f x) (f y)` for `x, y ∈ s`).
- `BiLipschitzWith`: global `(K₁, K₂)`-bi-Lipschitz predicate combining `AntilipschitzWith K₁ f`
  and `LipschitzWith K₂ f`.
- `BiLipschitzOnWith`: subset-localized `(K₁, K₂)`-bi-Lipschitz predicate combining
  `AntilipschitzOnWith K₁ f s` and `LipschitzOnWith K₂ f s`.
- `antilipschitzOnWith_iff_le_mul_nndist`, `antilipschitzOnWith_iff_le_mul_dist`,
  `biLipschitzWith_iff_dist`, `biLipschitzOnWith_iff_dist`: finite-distance characterizations on
  `PseudoMetricSpace`.
- `Set.Subsingleton.antilipschitzOnWith`, `Set.Subsingleton.biLipschitzOnWith`,
  `AntilipschitzOnWith.mono`, `AntilipschitzOnWith.mono_const`, `BiLipschitzWith.mono`,
  `BiLipschitzOnWith.mono`, `BiLipschitzOnWith.mono_consts`: subsingleton and monotonicity rules.
- `BiLipschitzWith.id`, `BiLipschitzOnWith.id`, `Isometry.antilipschitzOnWith`,
  `Isometry.biLipschitzWith`, `Isometry.biLipschitzOnWith`, `AntilipschitzOnWith.comp`,
  `BiLipschitzWith.comp`, `BiLipschitzOnWith.comp`: identity, isometries, and composition.
- `AntilipschitzOnWith.injOn`, `BiLipschitzOnWith.injOn`, `BiLipschitzWith.injective`,
  `BiLipschitzWith.isUniformInducing`, `BiLipschitzWith.isEmbedding`, `Equiv.biLipschitzWith_symm`:
  injectivity on separated spaces, uniform inducing and topological embedding properties, and
  inverse symmetry for bijections.
- `AntilipschitzOnWith.congr`, `BiLipschitzOnWith.congr`, `AntilipschitzOnWith.closure`,
  `BiLipschitzOnWith.closure`, `BiLipschitzOnWith.closure_of_eqOn`,
  `BiLipschitzOnWith.closure_and_eqOn`: congruence under `Set.EqOn`, preservation of quantitative
  bounds across `closure s`, and uniqueness of continuous bi-Lipschitz closure extensions.
- `biLipschitzWith_of_deriv_bounds`, `strictMono_and_biLipschitzWith_of_deriv_bounds`,
  `biLipschitzWith_of_nnreal_deriv_bounds`: mean-value derivative criteria on `ℝ`.
- `biLipschitzWith_mul_two_real`, `not_isometry_mul_two_real`, `not_biLipschitzWith_sq_real`,
  `biLipschitzOnWith_sq_Icc_one_two`, `not_biLipschitzOnWith_sq_Icc_neg_one_one`: nontrivial
  positive and negative witnesses on `ℝ`.
-/

@[expose] public section

open Function Set
open scoped NNReal ENNReal Topology

/-! ### Definitions and Basic Simp API -/

section Defs

variable {α β : Type*} [PseudoEMetricSpace α] [PseudoEMetricSpace β]

/-- A map `f : α → β` between extended pseudometric spaces is `K`-antilipschitz on a subset `s`
(`K : ℝ≥0`) if `edist x y ≤ K * edist (f x) (f y)` for all `x, y ∈ s`. -/
def AntilipschitzOnWith (K : ℝ≥0) (f : α → β) (s : Set α) : Prop :=
  ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → edist x y ≤ K * edist (f x) (f y)

/-- A map `f : α → β` between extended pseudometric spaces is `(K₁, K₂)`-bi-Lipschitz
(`K₁ K₂ : ℝ≥0`) if it is globally `K₁`-antilipschitz and `K₂`-Lipschitz. -/
def BiLipschitzWith (K₁ K₂ : ℝ≥0) (f : α → β) : Prop :=
  AntilipschitzWith K₁ f ∧ LipschitzWith K₂ f

/-- A map `f : α → β` between extended pseudometric spaces is `(K₁, K₂)`-bi-Lipschitz on a subset
`s` (`K₁ K₂ : ℝ≥0`) if it is both `K₁`-antilipschitz on `s` and `K₂`-Lipschitz on `s`. -/
def BiLipschitzOnWith (K₁ K₂ : ℝ≥0) (f : α → β) (s : Set α) : Prop :=
  AntilipschitzOnWith K₁ f s ∧ LipschitzOnWith K₂ f s

section BasicAPI

variable {K K₁ K₂ : ℝ≥0} {f : α → β} {s : Set α}

/-- Definitional unfolding of `AntilipschitzOnWith`. -/
theorem antilipschitzOnWith_def :
    AntilipschitzOnWith K f s =
      (∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → edist x y ≤ K * edist (f x) (f y)) :=
  rfl

/-- Pairwise extended-distance characterization of `AntilipschitzOnWith`. -/
@[grind =]
theorem antilipschitzOnWith_iff :
    AntilipschitzOnWith K f s ↔
      ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → edist x y ≤ K * edist (f x) (f y) :=
  Iff.rfl

/-- Definitional unfolding of `BiLipschitzWith`. -/
theorem biLipschitzWith_def :
    BiLipschitzWith K₁ K₂ f = (AntilipschitzWith K₁ f ∧ LipschitzWith K₂ f) :=
  rfl

/-- Conjunction characterization of `BiLipschitzWith`. -/
@[simp, grind =]
theorem biLipschitzWith_iff :
    BiLipschitzWith K₁ K₂ f ↔ AntilipschitzWith K₁ f ∧ LipschitzWith K₂ f :=
  Iff.rfl

/-- Definitional unfolding of `BiLipschitzOnWith`. -/
theorem biLipschitzOnWith_def :
    BiLipschitzOnWith K₁ K₂ f s = (AntilipschitzOnWith K₁ f s ∧ LipschitzOnWith K₂ f s) :=
  rfl

/-- Conjunction characterization of `BiLipschitzOnWith`. -/
@[grind =]
theorem biLipschitzOnWith_iff :
    BiLipschitzOnWith K₁ K₂ f s ↔ AntilipschitzOnWith K₁ f s ∧ LipschitzOnWith K₂ f s :=
  Iff.rfl

/-- Every map is `K`-antilipschitz on the empty set. -/
@[simp, grind .]
theorem antilipschitzOnWith_empty (K : ℝ≥0) (f : α → β) : AntilipschitzOnWith K f ∅ :=
  fun _ ↦ False.elim

/-- Every map is `(K₁, K₂)`-bi-Lipschitz on the empty set. -/
@[simp, grind .]
theorem biLipschitzOnWith_empty (K₁ K₂ : ℝ≥0) (f : α → β) : BiLipschitzOnWith K₁ K₂ f ∅ :=
  ⟨antilipschitzOnWith_empty K₁ f, lipschitzOnWith_empty K₂ f⟩

/-- A map is `K`-antilipschitz on `Set.univ` if and only if it is globally `K`-antilipschitz. -/
@[simp, grind =]
theorem antilipschitzOnWith_univ : AntilipschitzOnWith K f univ ↔ AntilipschitzWith K f := by
  simp [AntilipschitzOnWith, AntilipschitzWith]

/-- A map is `(K₁, K₂)`-bi-Lipschitz on `Set.univ` if and only if it is globally
`(K₁, K₂)`-bi-Lipschitz. -/
@[simp, grind =]
theorem biLipschitzOnWith_univ : BiLipschitzOnWith K₁ K₂ f univ ↔ BiLipschitzWith K₁ K₂ f := by
  simp [BiLipschitzOnWith]

/-- A globally `K`-antilipschitz map is `K`-antilipschitz on every subset. -/
protected theorem AntilipschitzWith.antilipschitzOnWith (hf : AntilipschitzWith K f) :
    AntilipschitzOnWith K f s :=
  fun x _ y _ ↦ hf x y

/-- Characterization of `AntilipschitzOnWith` via subtype domain restriction `Set.domRestrict`. -/
theorem antilipschitzOnWith_iff_restrict :
    AntilipschitzOnWith K f s ↔ AntilipschitzWith K (s.domRestrict f) := by
  simp [AntilipschitzOnWith, AntilipschitzWith]

/-- Characterization of `BiLipschitzOnWith` via subtype domain restriction `Set.domRestrict`. -/
theorem biLipschitzOnWith_iff_restrict :
    BiLipschitzOnWith K₁ K₂ f s ↔ BiLipschitzWith K₁ K₂ (s.domRestrict f) := by
  rw [biLipschitzOnWith_iff, biLipschitzWith_iff, antilipschitzOnWith_iff_restrict,
    lipschitzOnWith_iff_restrict]

/-- Extracts the `AntilipschitzWith K₁ f` component of `BiLipschitzWith K₁ K₂ f`. -/
theorem BiLipschitzWith.antilipschitzWith (hf : BiLipschitzWith K₁ K₂ f) :
    AntilipschitzWith K₁ f :=
  hf.1

/-- Extracts the `LipschitzWith K₂ f` component of `BiLipschitzWith K₁ K₂ f`. -/
theorem BiLipschitzWith.lipschitzWith (hf : BiLipschitzWith K₁ K₂ f) :
    LipschitzWith K₂ f :=
  hf.2

/-- A globally `(K₁, K₂)`-bi-Lipschitz map is `(K₁, K₂)`-bi-Lipschitz on every subset. -/
protected theorem BiLipschitzWith.biLipschitzOnWith (hf : BiLipschitzWith K₁ K₂ f) :
    BiLipschitzOnWith K₁ K₂ f s :=
  ⟨hf.1.antilipschitzOnWith, hf.2.lipschitzOnWith⟩

/-- Extracts the `AntilipschitzOnWith K₁ f s` component of `BiLipschitzOnWith K₁ K₂ f s`. -/
theorem BiLipschitzOnWith.antilipschitzOnWith (hf : BiLipschitzOnWith K₁ K₂ f s) :
    AntilipschitzOnWith K₁ f s :=
  hf.1

/-- Extracts the `LipschitzOnWith K₂ f s` component of `BiLipschitzOnWith K₁ K₂ f s`. -/
theorem BiLipschitzOnWith.lipschitzOnWith (hf : BiLipschitzOnWith K₁ K₂ f s) :
    LipschitzOnWith K₂ f s :=
  hf.2

end BasicAPI

/-! ### Subsingleton Sets, Monotonicity, Identity, Isometries, and Composition -/

section Calculus

variable {K K' K₁ K₂ K₁' K₂' : ℝ≥0} {f : α → β} {s t : Set α}

/-- Every map is `K`-antilipschitz on a subsingleton subset. -/
theorem Set.Subsingleton.antilipschitzOnWith (hs : s.Subsingleton) (K : ℝ≥0) (f : α → β) :
    AntilipschitzOnWith K f s :=
  fun _ hx _ hy ↦ by simp [hs hx hy]

/-- Every map is `(K₁, K₂)`-bi-Lipschitz on a subsingleton subset. -/
theorem Set.Subsingleton.biLipschitzOnWith (hs : s.Subsingleton) (K₁ K₂ : ℝ≥0) (f : α → β) :
    BiLipschitzOnWith K₁ K₂ f s :=
  ⟨hs.antilipschitzOnWith K₁ f, fun _ hx _ hy ↦ by simp [hs hx hy]⟩

/-- Subset monotonicity of `AntilipschitzOnWith`. -/
@[gcongr]
theorem AntilipschitzOnWith.mono (hf : AntilipschitzOnWith K f t) (h : s ⊆ t) :
    AntilipschitzOnWith K f s :=
  fun _ hx _ hy ↦ hf (h hx) (h hy)

/-- Constant monotonicity of `AntilipschitzOnWith`: increasing `K` preserves the bound. -/
theorem AntilipschitzOnWith.mono_const (hf : AntilipschitzOnWith K f s) (hK : K ≤ K') :
    AntilipschitzOnWith K' f s :=
  fun _ hx _ hy ↦ (hf hx hy).trans (mul_left_mono (ENNReal.coe_le_coe.mpr hK))

/-- Constant monotonicity of `BiLipschitzWith`: increasing either distortion constant preserves the
bi-Lipschitz property. -/
theorem BiLipschitzWith.mono (hf : BiLipschitzWith K₁ K₂ f) (h₁ : K₁ ≤ K₁') (h₂ : K₂ ≤ K₂') :
    BiLipschitzWith K₁' K₂' f :=
  ⟨fun x y ↦ (hf.1 x y).trans (mul_left_mono (ENNReal.coe_le_coe.mpr h₁)), hf.2.weaken h₂⟩

/-- Subset monotonicity of `BiLipschitzOnWith`. -/
@[gcongr]
theorem BiLipschitzOnWith.mono (hf : BiLipschitzOnWith K₁ K₂ f t) (h : s ⊆ t) :
    BiLipschitzOnWith K₁ K₂ f s :=
  ⟨hf.1.mono h, hf.2.mono h⟩

/-- Constant monotonicity of `BiLipschitzOnWith`: increasing either distortion constant preserves
the subset bi-Lipschitz property. -/
theorem BiLipschitzOnWith.mono_consts (hf : BiLipschitzOnWith K₁ K₂ f s) (h₁ : K₁ ≤ K₁')
    (h₂ : K₂ ≤ K₂') : BiLipschitzOnWith K₁' K₂' f s :=
  ⟨hf.1.mono_const h₁, hf.2.weaken h₂⟩

/-- The identity map on an extended pseudometric space is `(1, 1)`-bi-Lipschitz. -/
protected theorem BiLipschitzWith.id : BiLipschitzWith 1 1 (id : α → α) :=
  ⟨AntilipschitzWith.id, LipschitzWith.id⟩

/-- The identity map on an extended pseudometric space is `(1, 1)`-bi-Lipschitz on every subset. -/
protected theorem BiLipschitzOnWith.id : BiLipschitzOnWith 1 1 (id : α → α) s :=
  BiLipschitzWith.id.biLipschitzOnWith

/-- Every isometry between extended pseudometric spaces is `1`-antilipschitz on any subset. -/
theorem Isometry.antilipschitzOnWith (hf : Isometry f) : AntilipschitzOnWith 1 f s :=
  hf.antilipschitzWith.antilipschitzOnWith

/-- Every isometry between extended pseudometric spaces is globally `(1, 1)`-bi-Lipschitz. -/
theorem Isometry.biLipschitzWith (hf : Isometry f) : BiLipschitzWith 1 1 f :=
  ⟨hf.antilipschitzWith, hf.lipschitzWith⟩

/-- Every isometry between extended pseudometric spaces is `(1, 1)`-bi-Lipschitz on any subset. -/
theorem Isometry.biLipschitzOnWith (hf : Isometry f) : BiLipschitzOnWith 1 1 f s :=
  hf.biLipschitzWith.biLipschitzOnWith

/-- Composition of subset-localized antilipschitz maps: if `f` maps `s` into `u`, `f` is
`K`-antilipschitz on `s`, and `g` is `L`-antilipschitz on `u`, then `g ∘ f` is
`(K * L)`-antilipschitz on `s`. -/
protected theorem AntilipschitzOnWith.comp {γ : Type*} [PseudoEMetricSpace γ] {L : ℝ≥0}
    {g : β → γ} {u : Set β} (hg : AntilipschitzOnWith L g u) (hf : AntilipschitzOnWith K f s)
    (hmaps : MapsTo f s u) : AntilipschitzOnWith (K * L) (g ∘ f) s :=
  fun _ hx _ hy ↦
    calc
      edist _ _ ≤ K * edist (f _) (f _) := hf hx hy
      _ ≤ K * (L * edist (g (f _)) (g (f _))) := mul_right_mono (hg (hmaps hx) (hmaps hy))
      _ = ↑(K * L) * edist ((g ∘ f) _) ((g ∘ f) _) := by
        rw [ENNReal.coe_mul, mul_assoc]
        rfl

/-- Composition of globally bi-Lipschitz maps: if `f : α → β` is `(K₁, K₂)`-bi-Lipschitz and
`g : β → γ` is `(L₁, L₂)`-bi-Lipschitz, then `g ∘ f` is `(K₁ * L₁, L₂ * K₂)`-bi-Lipschitz. -/
protected theorem BiLipschitzWith.comp {γ : Type*} [PseudoEMetricSpace γ] {L₁ L₂ : ℝ≥0}
    {g : β → γ} (hg : BiLipschitzWith L₁ L₂ g) (hf : BiLipschitzWith K₁ K₂ f) :
    BiLipschitzWith (K₁ * L₁) (L₂ * K₂) (g ∘ f) :=
  ⟨hg.1.comp hf.1, hg.2.comp hf.2⟩

/-- Composition of subset-localized bi-Lipschitz maps: if `f` maps `s` into `u`, `f` is
`(K₁, K₂)`-bi-Lipschitz on `s`, and `g` is `(L₁, L₂)`-bi-Lipschitz on `u`, then `g ∘ f` is
`(K₁ * L₁, L₂ * K₂)`-bi-Lipschitz on `s`. -/
protected theorem BiLipschitzOnWith.comp {γ : Type*} [PseudoEMetricSpace γ] {L₁ L₂ : ℝ≥0}
    {g : β → γ} {u : Set β} (hg : BiLipschitzOnWith L₁ L₂ g u)
    (hf : BiLipschitzOnWith K₁ K₂ f s) (hmaps : MapsTo f s u) :
    BiLipschitzOnWith (K₁ * L₁) (L₂ * K₂) (g ∘ f) s :=
  ⟨hg.1.comp hf.1 hmaps, hg.2.comp hf.2 hmaps⟩

/-- Every globally bi-Lipschitz map between extended pseudometric spaces is uniformly continuous. -/
protected theorem BiLipschitzWith.uniformContinuous (hf : BiLipschitzWith K₁ K₂ f) :
    UniformContinuous f :=
  hf.2.uniformContinuous

/-- Every globally bi-Lipschitz map between extended pseudometric spaces is continuous. -/
protected theorem BiLipschitzWith.continuous (hf : BiLipschitzWith K₁ K₂ f) : Continuous f :=
  hf.2.continuous

/-- Every subset-localized bi-Lipschitz map between extended pseudometric spaces is uniformly
continuous on that subset. -/
protected theorem BiLipschitzOnWith.uniformContinuousOn (hf : BiLipschitzOnWith K₁ K₂ f s) :
    UniformContinuousOn f s :=
  hf.2.uniformContinuousOn

/-- Every subset-localized bi-Lipschitz map between extended pseudometric spaces is continuous on
that subset. -/
protected theorem BiLipschitzOnWith.continuousOn (hf : BiLipschitzOnWith K₁ K₂ f s) :
    ContinuousOn f s :=
  hf.2.continuousOn

/-- Every globally bi-Lipschitz map between extended pseudometric spaces is uniformly inducing. -/
theorem BiLipschitzWith.isUniformInducing (hf : BiLipschitzWith K₁ K₂ f) :
    IsUniformInducing f :=
  hf.1.isUniformInducing hf.2.uniformContinuous

/-- Inverse symmetry for bi-Lipschitz equivalences: if `e : α ≃ β` is `(K₁, K₂)`-bi-Lipschitz,
then `e.symm : β ≃ α` is `(K₂, K₁)`-bi-Lipschitz. -/
theorem Equiv.biLipschitzWith_symm {e : α ≃ β} (he : BiLipschitzWith K₁ K₂ e) :
    BiLipschitzWith K₂ K₁ e.symm :=
  ⟨he.2.to_rightInverse e.rightInverse_symm, he.1.to_rightInverse e.rightInverse_symm⟩

/-- An equivalence `e : α ≃ β` has `(K₂, K₁)`-bi-Lipschitz inverse if and only if `e` is
`(K₁, K₂)`-bi-Lipschitz. -/
theorem Equiv.biLipschitzWith_symm_iff {e : α ≃ β} :
    BiLipschitzWith K₂ K₁ e.symm ↔ BiLipschitzWith K₁ K₂ e :=
  ⟨fun h ↦ e.symm_symm ▸ e.symm.biLipschitzWith_symm h, e.biLipschitzWith_symm⟩

end Calculus

end Defs

/-! ### Pseudometric Distance Characterizations -/

section PseudoMetricSpace

variable {α β : Type*} [PseudoMetricSpace α] [PseudoMetricSpace β]
variable {K K₁ K₂ : ℝ≥0} {f : α → β} {s : Set α}

/-- On pseudometric spaces, `AntilipschitzOnWith K f s` is equivalent to the `nndist` inequality
`nndist x y ≤ K * nndist (f x) (f y)` for all `x, y ∈ s`. -/
theorem antilipschitzOnWith_iff_le_mul_nndist :
    AntilipschitzOnWith K f s ↔
      ∀ x ∈ s, ∀ y ∈ s, nnDist x y ≤ K * nnDist (f x) (f y) := by
  simp only [AntilipschitzOnWith, eDist_nnDist]
  norm_cast

/-- On pseudometric spaces, `AntilipschitzOnWith K f s` is equivalent to the `dist` inequality
`dist x y ≤ K * dist (f x) (f y)` for all `x, y ∈ s`. -/
theorem antilipschitzOnWith_iff_le_mul_dist :
    AntilipschitzOnWith K f s ↔
      ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ K * dist (f x) (f y) := by
  simp only [antilipschitzOnWith_iff_le_mul_nndist, dist_nnDist]
  norm_cast

/-- Pointwise `dist` lower bound extracted from `AntilipschitzOnWith`. -/
theorem AntilipschitzOnWith.le_mul_dist (hf : AntilipschitzOnWith K f s) {x y : α}
    (hx : x ∈ s) (hy : y ∈ s) : dist x y ≤ K * dist (f x) (f y) :=
  antilipschitzOnWith_iff_le_mul_dist.mp hf x hx y hy

/-- Constructor for `AntilipschitzOnWith` from a pointwise `dist` inequality on `s`. -/
theorem AntilipschitzOnWith.of_le_mul_dist
    (h : ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ K * dist (f x) (f y)) : AntilipschitzOnWith K f s :=
  antilipschitzOnWith_iff_le_mul_dist.mpr h

/-- On pseudometric spaces, `BiLipschitzWith K₁ K₂ f` is equivalent to the two-sided `dist` bounds
`dist x y ≤ K₁ * dist (f x) (f y)` and `dist (f x) (f y) ≤ K₂ * dist x y` for all `x, y`. -/
theorem biLipschitzWith_iff_dist :
    BiLipschitzWith K₁ K₂ f ↔
      ∀ x y, dist x y ≤ K₁ * dist (f x) (f y) ∧ dist (f x) (f y) ≤ K₂ * dist x y := by
  rw [biLipschitzWith_iff, antilipschitzWith_iff_le_mul_dist, lipschitzWith_iff_dist_le_mul]
  exact ⟨fun h x y ↦ ⟨h.1 x y, h.2 x y⟩, fun h ↦ ⟨fun x y ↦ (h x y).1, fun x y ↦ (h x y).2⟩⟩

/-- On pseudometric spaces, `BiLipschitzOnWith K₁ K₂ f s` is equivalent to the two-sided `dist`
bounds `dist x y ≤ K₁ * dist (f x) (f y)` and `dist (f x) (f y) ≤ K₂ * dist x y` for all
`x, y ∈ s`. -/
theorem biLipschitzOnWith_iff_dist :
    BiLipschitzOnWith K₁ K₂ f s ↔
      ∀ x ∈ s, ∀ y ∈ s,
        dist x y ≤ K₁ * dist (f x) (f y) ∧ dist (f x) (f y) ≤ K₂ * dist x y := by
  rw [biLipschitzOnWith_iff, antilipschitzOnWith_iff_le_mul_dist, lipschitzOnWith_iff_dist_le_mul]
  exact ⟨fun h x hx y hy ↦ ⟨h.1 x hx y hy, h.2 x hx y hy⟩,
    fun h ↦ ⟨fun x hx y hy ↦ (h x hx y hy).1, fun x hx y hy ↦ (h x hx y hy).2⟩⟩

end PseudoMetricSpace

/-! ### Injectivity and Topological Embeddings on Separated Spaces -/

section EMetricSpace

variable {α β : Type*} [EMetricSpace α] [PseudoEMetricSpace β]
variable {K K₁ K₂ : ℝ≥0} {f : α → β} {s : Set α}

/-- Any map from an extended metric space that is `K`-antilipschitz on `s` (for any `K : ℝ≥0`,
including `K = 0`) is injective on `s`. -/
theorem AntilipschitzOnWith.injOn (hf : AntilipschitzOnWith K f s) : s.InjOn f :=
  fun _ hx _ hy hxy ↦ by simpa only [hxy, edist_self, mul_zero, edist_le_zero] using hf hx hy

/-- Any map from an extended metric space that is `(K₁, K₂)`-bi-Lipschitz on `s` is injective on
`s`. -/
theorem BiLipschitzOnWith.injOn (hf : BiLipschitzOnWith K₁ K₂ f s) : s.InjOn f :=
  hf.1.injOn

/-- Any globally `(K₁, K₂)`-bi-Lipschitz map from an extended metric space is injective. -/
protected theorem BiLipschitzWith.injective (hf : BiLipschitzWith K₁ K₂ f) : Injective f :=
  hf.1.injective

/-- Any globally `(K₁, K₂)`-bi-Lipschitz map from an extended metric space is a uniform
embedding. -/
theorem BiLipschitzWith.isUniformEmbedding (hf : BiLipschitzWith K₁ K₂ f) :
    IsUniformEmbedding f :=
  hf.1.isUniformEmbedding hf.2.uniformContinuous

/-- Any globally `(K₁, K₂)`-bi-Lipschitz map from an extended metric space is a topological
embedding. -/
theorem BiLipschitzWith.isEmbedding (hf : BiLipschitzWith K₁ K₂ f) : Topology.IsEmbedding f :=
  hf.1.isEmbedding hf.2.continuous

end EMetricSpace

/-! ### Closure Extensions and Hausdorff Uniqueness -/

section ClosureExtension

variable {α β : Type*} [PseudoEMetricSpace α] [PseudoEMetricSpace β]
variable {K K₁ K₂ : ℝ≥0} {f g h : α → β} {s : Set α}

/-- Subset congruence of `AntilipschitzOnWith`: if `f` is `K`-antilipschitz on `s` and `f` agrees
with `g` on `s`, then `g` is `K`-antilipschitz on `s`. -/
theorem AntilipschitzOnWith.congr (hf : AntilipschitzOnWith K f s) (heq : s.EqOn f g) :
    AntilipschitzOnWith K g s :=
  fun _ hx _ hy ↦ by simpa only [heq hx, heq hy] using hf hx hy

/-- Subset congruence of `BiLipschitzOnWith`: if `f` is `(K₁, K₂)`-bi-Lipschitz on `s` and `f`
agrees with `g` on `s`, then `g` is `(K₁, K₂)`-bi-Lipschitz on `s`. -/
theorem BiLipschitzOnWith.congr (hf : BiLipschitzOnWith K₁ K₂ f s) (heq : s.EqOn f g) :
    BiLipschitzOnWith K₁ K₂ g s :=
  ⟨hf.1.congr heq, fun _ hx _ hy ↦ by simpa only [heq hx, heq hy] using hf.2 hx hy⟩

/-- If `f : α → β` between extended pseudometric spaces is `K`-antilipschitz on `s` and continuous
on `closure s`, then `f` is `K`-antilipschitz on `closure s` with the same constant `K`. -/
protected theorem AntilipschitzOnWith.closure (hf : AntilipschitzOnWith K f s)
    (hcont : ContinuousOn f (closure s)) : AntilipschitzOnWith K f (closure s) := by
  have hmul : Continuous fun r : ℝ≥0∞ ↦ (K : ℝ≥0∞) * r :=
    ENNReal.continuous_const_mul ENNReal.coe_ne_top
  refine fun x hx ↦ le_on_closure (fun y hy ↦ le_on_closure (fun x hx ↦ hf hx hy) ?_ ?_ hx) ?_ ?_
  all_goals fun_prop

/-- If `f : α → β` between extended pseudometric spaces is `(K₁, K₂)`-bi-Lipschitz on `s` and
continuous on `closure s`, then `f` is `(K₁, K₂)`-bi-Lipschitz on `closure s` with the same
constants. -/
protected theorem BiLipschitzOnWith.closure (hf : BiLipschitzOnWith K₁ K₂ f s)
    (hcont : ContinuousOn f (closure s)) : BiLipschitzOnWith K₁ K₂ f (closure s) :=
  ⟨hf.1.closure hcont, hf.2.closure hcont⟩

/-- If `h : α → β` between extended pseudometric spaces is `(K₁, K₂)`-bi-Lipschitz on `s` and
`g : α → β` is continuous on `closure s` and agrees with `h` on `s`, then `g` is
`(K₁, K₂)`-bi-Lipschitz on `closure s`. -/
theorem BiLipschitzOnWith.closure_of_eqOn (hh : BiLipschitzOnWith K₁ K₂ h s)
    (hg : ContinuousOn g (closure s)) (heq : s.EqOn h g) :
    BiLipschitzOnWith K₁ K₂ g (closure s) :=
  (hh.congr heq).closure hg

/-- Equivalence between `AntilipschitzOnWith` on `closure s` and on `s` for maps continuous on
`closure s`. -/
theorem antilipschitzOnWith_closure_iff (hcont : ContinuousOn f (closure s)) :
    AntilipschitzOnWith K f (closure s) ↔ AntilipschitzOnWith K f s :=
  ⟨fun hf ↦ hf.mono subset_closure, fun hf ↦ hf.closure hcont⟩

/-- Equivalence between `BiLipschitzOnWith` on `closure s` and on `s` for maps continuous on
`closure s`. -/
theorem biLipschitzOnWith_closure_iff (hcont : ContinuousOn f (closure s)) :
    BiLipschitzOnWith K₁ K₂ f (closure s) ↔ BiLipschitzOnWith K₁ K₂ f s :=
  ⟨fun hf ↦ hf.mono subset_closure, fun hf ↦ hf.closure hcont⟩

end ClosureExtension

section HausdorffClosure

variable {α β : Type*} [PseudoEMetricSpace α] [EMetricSpace β]
variable {K₁ K₂ : ℝ≥0} {h g₁ g₂ : α → β} {s : Set α}

/-- If `h : α → β` into an extended metric space is `(K₁, K₂)`-bi-Lipschitz on `s`, and `g₁, g₂`
are both continuous on `closure s` and agree with `h` on `s`, then both `g₁` and `g₂` are
`(K₁, K₂)`-bi-Lipschitz on `closure s` and agree with each other on `closure s`. -/
theorem BiLipschitzOnWith.closure_and_eqOn (hh : BiLipschitzOnWith K₁ K₂ h s)
    (hg₁ : ContinuousOn g₁ (closure s)) (hg₂ : ContinuousOn g₂ (closure s))
    (heq₁ : s.EqOn h g₁) (heq₂ : s.EqOn h g₂) :
    BiLipschitzOnWith K₁ K₂ g₁ (closure s) ∧
      BiLipschitzOnWith K₁ K₂ g₂ (closure s) ∧
      (closure s).EqOn g₁ g₂ :=
  ⟨hh.closure_of_eqOn hg₁ heq₁, hh.closure_of_eqOn hg₂ heq₂,
    (heq₁.symm.trans heq₂).of_subset_closure hg₁ hg₂ subset_closure Subset.rfl⟩

end HausdorffClosure

/-! ### Mean-Value Derivative Criterion and Nontrivial Witnesses on `ℝ` -/

section RealDeriv

/-- Mean-value derivative criterion on `ℝ`: if `f : ℝ → ℝ` is differentiable everywhere and
satisfies `0 < m ≤ deriv f x ≤ M` for all `x : ℝ`, then `f` is
`(Real.toNNReal m⁻¹, Real.toNNReal M)`-bi-Lipschitz. -/
theorem biLipschitzWith_of_deriv_bounds {f : ℝ → ℝ} (hf : Differentiable ℝ f) {m M : ℝ}
    (hm : 0 < m) (hlo : ∀ x, m ≤ deriv f x) (hhi : ∀ x, deriv f x ≤ M) :
    BiLipschitzWith (Real.toNNReal m⁻¹) (Real.toNNReal M) f := by
  have hstep : ∀ ⦃x y : ℝ⦄, x ≤ y →
      dist x y ≤ (Real.toNNReal m⁻¹ : ℝ) * dist (f x) (f y) ∧
        dist (f x) (f y) ≤ (Real.toNNReal M : ℝ) * dist x y := by
    intro x y hxy
    have hdx : 0 ≤ y - x := sub_nonneg.mpr hxy
    have hlow : m * (y - x) ≤ f y - f x := mul_sub_le_image_sub_of_le_deriv hf hlo hxy
    have hhigh : f y - f x ≤ M * (y - x) := image_sub_le_mul_sub_of_deriv_le hf hhi hxy
    have hdf : 0 ≤ f y - f x := (mul_nonneg hm.le hdx).trans hlow
    have hM_nonneg : 0 ≤ M := hm.le.trans ((hlo 0).trans (hhi 0))
    have hdist_xy : dist x y = y - x := by rw [dist_comm, Real.dist_eq, abs_of_nonneg hdx]
    have hdist_f : dist (f x) (f y) = f y - f x := by
      rw [dist_comm, Real.dist_eq, abs_of_nonneg hdf]
    rw [hdist_xy, hdist_f, Real.coe_toNNReal _ (inv_nonneg.mpr hm.le),
      Real.coe_toNNReal _ hM_nonneg]
    refine ⟨?_, hhigh⟩
    exact (le_inv_mul_iff₀ hm).mpr hlow
  refine biLipschitzWith_iff_dist.mpr fun x y ↦ ?_
  rcases le_total x y with hxy | hyx
  · exact hstep hxy
  · obtain ⟨h₁, h₂⟩ := hstep hyx
    rw [dist_comm y x, dist_comm (f y) (f x)] at h₁ h₂
    exact ⟨h₁, h₂⟩

/-- Combined strict-monotonicity and bi-Lipschitz derivative criterion on `ℝ`: if `f : ℝ → ℝ` is
differentiable everywhere and satisfies `0 < m ≤ deriv f x ≤ M` for all `x : ℝ`, then `f` is both
strictly increasing and `(Real.toNNReal m⁻¹, Real.toNNReal M)`-bi-Lipschitz. -/
theorem strictMono_and_biLipschitzWith_of_deriv_bounds {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    {m M : ℝ} (hm : 0 < m) (hlo : ∀ x, m ≤ deriv f x) (hhi : ∀ x, deriv f x ≤ M) :
    StrictMono f ∧ BiLipschitzWith (Real.toNNReal m⁻¹) (Real.toNNReal M) f :=
  ⟨strictMono_of_deriv_pos fun x ↦ hm.trans_le (hlo x),
    biLipschitzWith_of_deriv_bounds hf hm hlo hhi⟩

/-- `ℝ≥0`-constant form of the mean-value bi-Lipschitz derivative criterion on `ℝ`: if `f : ℝ → ℝ`
is differentiable everywhere and `0 < m` (`m M : ℝ≥0`) with `(m : ℝ) ≤ deriv f x ≤ (M : ℝ)` for
all `x : ℝ`, then `f` is `(m⁻¹, M)`-bi-Lipschitz. -/
theorem biLipschitzWith_of_nnreal_deriv_bounds {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    {m M : ℝ≥0} (hm : 0 < m) (hlo : ∀ x, (m : ℝ) ≤ deriv f x)
    (hhi : ∀ x, deriv f x ≤ (M : ℝ)) : BiLipschitzWith m⁻¹ M f := by
  have h := biLipschitzWith_of_deriv_bounds hf (NNReal.coe_pos.mpr hm) hlo hhi
  simpa only [← NNReal.coe_inv, Real.toNNReal_coe] using h

/-- Positive global witness on `ℝ`: the dilation `x ↦ 2 * x` is `(2⁻¹, 2)`-bi-Lipschitz. -/
theorem biLipschitzWith_mul_two_real : BiLipschitzWith 2⁻¹ 2 (fun x : ℝ ↦ 2 * x) := by
  have hdiff : Differentiable ℝ (fun x : ℝ ↦ 2 * x) := differentiable_id.const_mul 2
  have hderiv : ∀ x : ℝ, deriv (fun y : ℝ ↦ 2 * y) x = 2 := fun x ↦ by
    simpa only [id_eq, mul_one] using ((hasDerivAt_id x).const_mul (2 : ℝ)).deriv
  exact biLipschitzWith_of_nnreal_deriv_bounds hdiff (by norm_num : (0 : ℝ≥0) < 2)
    (fun x ↦ by simp [hderiv x]) (fun x ↦ by simp [hderiv x])

/-- Negative witness separating `BiLipschitzWith` from `Isometry` on `ℝ`: the dilation `x ↦ 2 * x`
is not an isometry. -/
theorem not_isometry_mul_two_real : ¬ Isometry (fun x : ℝ ↦ 2 * x) := by
  intro h
  have h10 : dist ((2 : ℝ) * 1) ((2 : ℝ) * 0) = dist (1 : ℝ) 0 := h.dist_eq 1 0
  norm_num [Real.dist_eq] at h10

/-- Negative global witness on `ℝ`: the squaring map `x ↦ x ^ 2` is not `(K₁, K₂)`-bi-Lipschitz
for any constants `K₁, K₂ : ℝ≥0`. -/
theorem not_biLipschitzWith_sq_real (K₁ K₂ : ℝ≥0) :
    ¬ BiLipschitzWith K₁ K₂ (fun x : ℝ ↦ x ^ 2) := by
  intro h
  have heq : (-1 : ℝ) = 1 := h.injective (by norm_num)
  norm_num at heq

/-- Positive subset-localized witness on `ℝ`: although `x ↦ x ^ 2` is not globally bi-Lipschitz on
`ℝ`, it is `(2⁻¹, 4)`-bi-Lipschitz on `Set.Icc 1 2`. -/
theorem biLipschitzOnWith_sq_Icc_one_two :
    BiLipschitzOnWith 2⁻¹ 4 (fun x : ℝ ↦ x ^ 2) (Icc (1 : ℝ) 2) := by
  refine biLipschitzOnWith_iff_dist.mpr fun x hx y hy ↦ ?_
  have hsum_lo : (2 : ℝ) ≤ x + y := by linarith [hx.1, hy.1]
  have hsum_hi : x + y ≤ 4 := by linarith [hx.2, hy.2]
  have hsum_pos : 0 ≤ x + y := by linarith
  have hsq : dist (x ^ 2) (y ^ 2) = (x + y) * dist x y := by
    calc
      dist (x ^ 2) (y ^ 2) = |(x + y) * (x - y)| := by
        rw [Real.dist_eq]
        ring_nf
      _ = |x + y| * |x - y| := abs_mul (x + y) (x - y)
      _ = (x + y) * dist x y := by rw [abs_of_nonneg hsum_pos, Real.dist_eq]
  rw [hsq]
  have hd : 0 ≤ dist x y := dist_nonneg
  constructor
  · rw [NNReal.coe_inv, NNReal.coe_ofNat]
    nlinarith
  · rw [NNReal.coe_ofNat]
    nlinarith

/-- Negative subset-localized witness on `ℝ`: `x ↦ x ^ 2` is not `K`-antilipschitz on
`Set.Icc (-1) 1` for any `K : ℝ≥0`. -/
theorem not_antilipschitzOnWith_sq_Icc_neg_one_one (K : ℝ≥0) :
    ¬ AntilipschitzOnWith K (fun x : ℝ ↦ x ^ 2) (Icc (-1 : ℝ) 1) := by
  intro h
  have hm1 : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have hp1 : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have heq : (-1 : ℝ) = 1 := h.injOn hm1 hp1 (by norm_num)
  norm_num at heq

/-- Negative subset-localized witness on `ℝ`: `x ↦ x ^ 2` is not `(K₁, K₂)`-bi-Lipschitz on
`Set.Icc (-1) 1` for any `K₁, K₂ : ℝ≥0`. -/
theorem not_biLipschitzOnWith_sq_Icc_neg_one_one (K₁ K₂ : ℝ≥0) :
    ¬ BiLipschitzOnWith K₁ K₂ (fun x : ℝ ↦ x ^ 2) (Icc (-1 : ℝ) 1) :=
  fun h ↦ not_antilipschitzOnWith_sq_Icc_neg_one_one K₁ h.antilipschitzOnWith

end RealDeriv

end
