module

public import PaperLib.Combinatorics.Hypergraph.Defs

import Mathlib.Order.Interval.Set.OrdConnectedLinear

/-!
# Constrained Hypergraph Colorings, Chromatic Spectra, and Spectrum Gaps

This module develops Bujtás–Tuza `(α, β)`-constrained vertex colorings, classical
`(2, r)`-colorings, non-monochromatic non-rainbow `(2, r - 1)`-colorings, fixed-palette
`k`-`(α, β)`-colorings and `k`-colorability, `(α, β)`-chromatic spectra, lower and upper
`(α, β)`-chromatic numbers, and spectrum gaps for set-based undirected hypergraphs (`Hypergraph V`).

On `r`-uniform hypergraphs we establish the equivalence between proper vertex colorings and
`(2, r)`-constrained classical colorings, as well as the characterization of `(2, r - 1)`-colorings
as proper colorings injective on no hyperedge. For hypergraphs with finite vertex set `V(H)` we
prove that the `(α, β)`-spectrum is bounded by `H.order` and finite, attains its lower and upper
chromatic numbers whenever nonempty, and satisfies the three-way equivalence between absence of
spectrum gaps, order-connectivity in `ℕ`, and equality with the discrete interval
`Set.Icc (H.lowerChromatic α β) (H.upperChromatic α β)`. Finally, we construct an explicit
`6`-vertex, `8`-hyperedge hypergraph realizing a broken `(2, 2)`-spectrum (`2, 4 ∈ Spec` and
`3 ∉ Spec`), alongside `[Nontrivial]` gap-free and non-rainbow separation witnesses on `Fin 3`.

## Main declarations

- `Hypergraph.IsConstrainedColoring`, `Hypergraph.IsClassicalColoring`,
  `Hypergraph.IsNonMonoNonRainbowColoring`: `(α, β)`-constrained vertex colorings, `(2, r)`
  classical colorings, and `(2, r - 1)` non-monochromatic non-rainbow colorings.
- `Hypergraph.IsKConstrainedColoring`, `Hypergraph.IsKConstrainedColorable`: `k`-color
  `(α, β)`-constrained colorings (via `Set.encard`) and `k`-`(α, β)`-colorability into `ℕ`
  (equivalently `Set.Iio k` or `Fin k` for `1 ≤ k`).
- `Hypergraph.colorSpectrum`, `Hypergraph.lowerChromatic`, `Hypergraph.upperChromatic`,
  `Hypergraph.HasSpectrumGap`: feasible color-count spectrum, extremal `(α, β)`-chromatic numbers,
  and non-convex spectrum gaps.
- `Hypergraph.IsUniform.isProperColoring_iff_isConstrainedColoring`,
  `Hypergraph.IsUniform.isProperColoring_iff_isClassicalColoring`,
  `Hypergraph.IsUniform.isNonMonoNonRainbowColoring_iff`: uniform proper and non-rainbow coloring
  characterizations.
- `Hypergraph.colorSpectrum_subset_Iic`, `Hypergraph.finite_colorSpectrum`,
  `Hypergraph.lowerChromatic_mem_colorSpectrum`, `Hypergraph.upperChromatic_mem_colorSpectrum`,
  `Hypergraph.lowerChromatic_le_upperChromatic`, `Hypergraph.upperChromatic_le_order`,
  `Hypergraph.not_hasSpectrumGap_iff_ordConnected`,
  `Hypergraph.not_hasSpectrumGap_iff_colorSpectrum_eq_Icc`, `Hypergraph.tfae_not_hasSpectrumGap`:
  finiteness, extremal attainment, and order-connectivity interval equivalence for spectra.
- `Hypergraph.brokenSpectrumHypergraph`,
  `Hypergraph.two_mem_colorSpectrum_brokenSpectrumHypergraph`,
  `Hypergraph.four_mem_colorSpectrum_brokenSpectrumHypergraph`,
  `Hypergraph.three_notMem_colorSpectrum_brokenSpectrumHypergraph`,
  `Hypergraph.hasSpectrumGap_brokenSpectrumHypergraph`: explicit `6`-vertex broken `(2, 2)`-spectrum
  realization with a gap at `k = 3`.
-/

@[expose] public section

namespace Hypergraph

section ConstrainedColorings

variable {V : Type*}

/-- A vertex map `c : V → C` is an *`(α, β)`-constrained coloring* of `H` if for every hyperedge
`e ∈ E(H)`, the color image `c '' e` is finite and its natural cardinality lies between `α` and
`β`. -/
def IsConstrainedColoring {C : Type*} (H : Hypergraph V) (α β : ℕ) (c : V → C) : Prop :=
  ∀ e ∈ E(H), (c '' e).Finite ∧ α ≤ (c '' e).ncard ∧ (c '' e).ncard ≤ β

/-- Definitional unfolding of `Hypergraph.IsConstrainedColoring`. -/
lemma isConstrainedColoring_def {C : Type*} (H : Hypergraph V) (α β : ℕ) (c : V → C) :
    H.IsConstrainedColoring α β c ↔
      ∀ e ∈ E(H), (c '' e).Finite ∧ α ≤ (c '' e).ncard ∧ (c '' e).ncard ≤ β := Iff.rfl

/-- Every vertex map `c` is vacuously an `(α, β)`-constrained coloring of the empty hypergraph
`⊥`. -/
@[simp]
theorem bot_isConstrainedColoring {C : Type*} (α β : ℕ) (c : V → C) :
    (⊥ : Hypergraph V).IsConstrainedColoring α β c :=
  fun _ he ↦ False.elim (by simp at he)

/-- Every vertex map `c` is vacuously an `(α, β)`-constrained coloring of `trivialOn s`. -/
@[simp]
theorem trivialOn_isConstrainedColoring {C : Type*} (s : Set V) (α β : ℕ) (c : V → C) :
    (trivialOn s).IsConstrainedColoring α β c :=
  fun _ he ↦ False.elim (by simp at he)

/-- Characterization of `Hypergraph.IsConstrainedColoring` via per-hyperedge color-image bounds. -/
@[grind =]
theorem isConstrainedColoring_iff {C : Type*} {H : Hypergraph V} {α β : ℕ} {c : V → C} :
    H.IsConstrainedColoring α β c ↔
      ∀ e ∈ E(H), (c '' e).Finite ∧ α ≤ (c '' e).ncard ∧ (c '' e).ncard ≤ β := Iff.rfl

/-- Under an `(α, β)`-constrained coloring `c`, every hyperedge image `c '' e` (`e ∈ E(H)`) is
finite. -/
theorem IsConstrainedColoring.finite_image {C : Type*} {H : Hypergraph V} {α β : ℕ} {c : V → C}
    (hc : H.IsConstrainedColoring α β c) {e : Set V} (he : e ∈ E(H)) : (c '' e).Finite :=
  (hc e he).1

/-- Under an `(α, β)`-constrained coloring `c`, every hyperedge `e ∈ E(H)` receives at least `α`
distinct colors. -/
theorem IsConstrainedColoring.le_ncard_image {C : Type*} {H : Hypergraph V} {α β : ℕ} {c : V → C}
    (hc : H.IsConstrainedColoring α β c) {e : Set V} (he : e ∈ E(H)) : α ≤ (c '' e).ncard :=
  (hc e he).2.1

/-- Under an `(α, β)`-constrained coloring `c`, every hyperedge `e ∈ E(H)` receives at most `β`
distinct colors. -/
theorem IsConstrainedColoring.ncard_image_le {C : Type*} {H : Hypergraph V} {α β : ℕ} {c : V → C}
    (hc : H.IsConstrainedColoring α β c) {e : Set V} (he : e ∈ E(H)) : (c '' e).ncard ≤ β :=
  (hc e he).2.2

/-- Relaxing the lower bound (`α' ≤ α`) and upper bound (`β ≤ β'`) preserves
`(α, β)`-constrained colorings. -/
theorem IsConstrainedColoring.mono {C : Type*} {H : Hypergraph V} {α α' β β' : ℕ} {c : V → C}
    (hc : H.IsConstrainedColoring α β c) (hα : α' ≤ α) (hβ : β ≤ β') :
    H.IsConstrainedColoring α' β' c :=
  fun e he ↦ ⟨(hc e he).1, hα.trans (hc e he).2.1, (hc e he).2.2.trans hβ⟩

/-- Two maps agreeing on `V(H)` have identical `(α, β)`-constrained coloring status on `H`. -/
theorem IsConstrainedColoring.congr {C : Type*} {H : Hypergraph V} {α β : ℕ} {c₁ c₂ : V → C}
    (hc : H.IsConstrainedColoring α β c₁) (heq : Set.EqOn c₁ c₂ V(H)) :
    H.IsConstrainedColoring α β c₂ := by
  intro e he
  have himg : c₁ '' e = c₂ '' e :=
    Set.EqOn.image_eq (heq.mono (H.subset_vertexSet_of_mem_edgeSet he))
  rw [← himg]
  exact hc e he

/-- Composing a coloring `c` with a palette map `f` that is injective on `c '' V(H)` preserves
`(α, β)`-constrained colorings. -/
theorem IsConstrainedColoring.comp_of_injOn {C C' : Type*} {H : Hypergraph V} {α β : ℕ}
    {c : V → C} {f : C → C'} (hc : H.IsConstrainedColoring α β c)
    (hf : Set.InjOn f (c '' V(H))) : H.IsConstrainedColoring α β (f ∘ c) := by
  intro e he
  have hinj : Set.InjOn f (c '' e) :=
    hf.mono (Set.image_mono (H.subset_vertexSet_of_mem_edgeSet he))
  rw [Set.image_comp, hinj.ncard_image]
  exact ⟨(hc e he).1.image f, (hc e he).2.1, (hc e he).2.2⟩

/-- A *classical coloring* at rank parameter `r` is a `(2, r)`-constrained coloring; on an
`r`-uniform hypergraph this coincides with a proper (non-monochromatic) vertex coloring. -/
def IsClassicalColoring {C : Type*} (H : Hypergraph V) (r : ℕ) (c : V → C) : Prop :=
  H.IsConstrainedColoring 2 r c

/-- Definitional unfolding of `Hypergraph.IsClassicalColoring`. -/
lemma isClassicalColoring_def {C : Type*} (H : Hypergraph V) (r : ℕ) (c : V → C) :
    H.IsClassicalColoring r c ↔ H.IsConstrainedColoring 2 r c := Iff.rfl

/-- Equivalence between `Hypergraph.IsClassicalColoring` and `(2, r)`-constrained colorings. -/
@[simp, grind =]
theorem isClassicalColoring_iff {C : Type*} {H : Hypergraph V} {r : ℕ} {c : V → C} :
    H.IsClassicalColoring r c ↔ H.IsConstrainedColoring 2 r c := Iff.rfl

/-- A *non-monochromatic non-rainbow coloring* at rank parameter `r` is a `(2, r - 1)`-constrained
coloring. For `2 ≤ r` on an `r`-uniform hypergraph, `r - 1` is the sharp non-rainbow upper bound
forbidding both monochromatic (`1`-color) and rainbow (`r`-color) hyperedges (with non-empty
feasible color counts when `3 ≤ r`; for `r ≤ 1`, `ℕ` truncating subtraction yields `r - 1 = 0 < 2`,
so no nonempty hyperedge can satisfy the bound). -/
def IsNonMonoNonRainbowColoring {C : Type*} (H : Hypergraph V) (r : ℕ) (c : V → C) : Prop :=
  H.IsConstrainedColoring 2 (r - 1) c

/-- Definitional unfolding of `Hypergraph.IsNonMonoNonRainbowColoring`. -/
lemma isNonMonoNonRainbowColoring_def {C : Type*} (H : Hypergraph V) (r : ℕ) (c : V → C) :
    H.IsNonMonoNonRainbowColoring r c ↔ H.IsConstrainedColoring 2 (r - 1) c := Iff.rfl

/-- Equivalence between `Hypergraph.IsNonMonoNonRainbowColoring` and
`(2, r - 1)`-constrained colorings. -/
@[simp, grind =]
theorem isNonMonoNonRainbowColoring_iff {C : Type*} {H : Hypergraph V} {r : ℕ} {c : V → C} :
    H.IsNonMonoNonRainbowColoring r c ↔ H.IsConstrainedColoring 2 (r - 1) c := Iff.rfl

/-- Every non-monochromatic non-rainbow coloring at rank parameter `r` is a classical
`(2, r)`-coloring. -/
theorem IsNonMonoNonRainbowColoring.isClassicalColoring {C : Type*} {H : Hypergraph V} {r : ℕ}
    {c : V → C} (hc : H.IsNonMonoNonRainbowColoring r c) : H.IsClassicalColoring r c :=
  hc.mono le_rfl (Nat.sub_le r 1)

/-- A map `c : V → C` is a *`k`-`(α, β)`-constrained coloring* of `H` if `c` is an
`(α, β)`-constrained coloring whose vertex-set image `c '' V(H)` has extended cardinality `k` in
`ℕ∞`. -/
def IsKConstrainedColoring {C : Type*} (H : Hypergraph V) (α β k : ℕ) (c : V → C) : Prop :=
  H.IsConstrainedColoring α β c ∧ (c '' V(H)).encard = (k : ℕ∞)

/-- Definitional unfolding of `Hypergraph.IsKConstrainedColoring`. -/
lemma isKConstrainedColoring_def {C : Type*} (H : Hypergraph V) (α β k : ℕ) (c : V → C) :
    H.IsKConstrainedColoring α β k c ↔
      H.IsConstrainedColoring α β c ∧ (c '' V(H)).encard = (k : ℕ∞) := Iff.rfl

/-- Characterization of `IsKConstrainedColoring` via finiteness and `Set.ncard` of `c '' V(H)`. -/
theorem isKConstrainedColoring_iff_finite_ncard {C : Type*} {H : Hypergraph V} {α β k : ℕ}
    {c : V → C} :
    H.IsKConstrainedColoring α β k c ↔
      H.IsConstrainedColoring α β c ∧ (c '' V(H)).Finite ∧ (c '' V(H)).ncard = k := by
  rw [isKConstrainedColoring_def]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun ⟨hfin, hnc⟩ ↦ ?_⟩
  · exact ⟨Set.finite_of_encard_eq_coe h, by rw [Set.ncard_def, h, ENat.toNat_natCast]⟩
  · rw [← hfin.cast_ncard_eq, hnc]

/-- Composing a `k`-`(α, β)`-coloring `c` with a palette map `f` injective on `c '' V(H)` yields a
`k`-`(α, β)`-coloring. -/
theorem IsKConstrainedColoring.comp_of_injOn {C C' : Type*} {H : Hypergraph V} {α β k : ℕ}
    {c : V → C} {f : C → C'} (hc : H.IsKConstrainedColoring α β k c)
    (hf : Set.InjOn f (c '' V(H))) : H.IsKConstrainedColoring α β k (f ∘ c) :=
  ⟨hc.1.comp_of_injOn hf, by rw [Set.image_comp, hf.encard_image, hc.2]⟩

/-- A hypergraph `H` is *`k`-`(α, β)`-colorable* if it admits a `k`-`(α, β)`-constrained coloring
into `ℕ`. -/
def IsKConstrainedColorable (H : Hypergraph V) (α β k : ℕ) : Prop :=
  ∃ c : V → ℕ, H.IsKConstrainedColoring α β k c

/-- Definitional unfolding of `Hypergraph.IsKConstrainedColorable`. -/
lemma isKConstrainedColorable_def (H : Hypergraph V) (α β k : ℕ) :
    H.IsKConstrainedColorable α β k ↔ ∃ c : V → ℕ, H.IsKConstrainedColoring α β k c := Iff.rfl

/-- Unconditional normalized-palette characterization: `H` is `k`-`(α, β)`-colorable if and only if
it admits an `(α, β)`-constrained coloring `c : V → ℕ` whose vertex-set image is `Set.Iio k`. -/
theorem isKConstrainedColorable_iff_image_eq_Iio {H : Hypergraph V} {α β k : ℕ} :
    H.IsKConstrainedColorable α β k ↔
      ∃ c : V → ℕ, c '' V(H) = Set.Iio k ∧ H.IsConstrainedColoring α β c := by
  constructor
  · rintro ⟨c, hc⟩
    have hfin : (c '' V(H)).Finite := Set.finite_of_encard_eq_coe hc.2
    have henc : (c '' V(H)).encard = (Set.Iio k).encard := by
      rw [hc.2]
      exact (Set.Nat.encard_range k).symm
    obtain ⟨f, hbij⟩ := hfin.exists_bijOn_of_encard_eq henc
    exact ⟨f ∘ c, by rw [Set.image_comp, hbij.image_eq], hc.1.comp_of_injOn hbij.injOn⟩
  · rintro ⟨c, himg, hc⟩
    exact ⟨c, hc, by rw [himg]; exact Set.Nat.encard_range k⟩

/-- Finite-palette characterization for `1 ≤ k`: `H` is `k`-`(α, β)`-colorable if and only if it
admits a `k`-`(α, β)`-constrained coloring into `Fin k`. -/
theorem isKConstrainedColorable_iff_fin {H : Hypergraph V} {α β k : ℕ} (hk : 1 ≤ k) :
    H.IsKConstrainedColorable α β k ↔
      ∃ c : V → Fin k, H.IsKConstrainedColoring α β k c := by
  constructor
  · intro hcol
    obtain ⟨c, himg, hc⟩ := isKConstrainedColorable_iff_image_eq_Iio.mp hcol
    let toFin : ℕ → Fin k := fun n ↦ ⟨n % k, Nat.mod_lt n hk⟩
    have hinj : Set.InjOn toFin (c '' V(H)) := by
      rw [himg]
      intro a ha b hb hab
      have hmod : a % k = b % k := congrArg Fin.val hab
      rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hmod
    have hkc : H.IsKConstrainedColoring α β k c :=
      ⟨hc, by rw [himg]; exact Set.Nat.encard_range k⟩
    exact ⟨toFin ∘ c, hkc.comp_of_injOn hinj⟩
  · rintro ⟨c, hc⟩
    exact ⟨Fin.val ∘ c, hc.comp_of_injOn Fin.val_injective.injOn⟩

/-- The *`(α, β)`-spectrum* of `H`: the set of natural numbers `k` for which `H` is
`k`-`(α, β)`-colorable. -/
def colorSpectrum (H : Hypergraph V) (α β : ℕ) : Set ℕ :=
  {k : ℕ | H.IsKConstrainedColorable α β k}

/-- Definitional unfolding of `Hypergraph.colorSpectrum`. -/
lemma colorSpectrum_def (H : Hypergraph V) (α β : ℕ) :
    H.colorSpectrum α β = {k : ℕ | H.IsKConstrainedColorable α β k} := rfl

/-- Membership characterization for `H.colorSpectrum α β`. -/
@[simp, grind =]
theorem mem_colorSpectrum_iff {H : Hypergraph V} {α β k : ℕ} :
    k ∈ H.colorSpectrum α β ↔ H.IsKConstrainedColorable α β k := Iff.rfl

/-- The *lower `(α, β)`-chromatic number* `H.lowerChromatic α β` of `H`: the infimum
`sInf (H.colorSpectrum α β)` in `ℕ` (`0` when `H.colorSpectrum α β` is empty). -/
noncomputable def lowerChromatic (H : Hypergraph V) (α β : ℕ) : ℕ :=
  sInf (H.colorSpectrum α β)

/-- Definitional unfolding of `Hypergraph.lowerChromatic`. -/
lemma lowerChromatic_def (H : Hypergraph V) (α β : ℕ) :
    H.lowerChromatic α β = sInf (H.colorSpectrum α β) := rfl

/-- The *upper `(α, β)`-chromatic number* `H.upperChromatic α β` of `H`: the supremum
`sSup (H.colorSpectrum α β)` in `ℕ` (`0` when `H.colorSpectrum α β` is empty or unbounded
above). -/
noncomputable def upperChromatic (H : Hypergraph V) (α β : ℕ) : ℕ :=
  sSup (H.colorSpectrum α β)

/-- Definitional unfolding of `Hypergraph.upperChromatic`. -/
lemma upperChromatic_def (H : Hypergraph V) (α β : ℕ) :
    H.upperChromatic α β = sSup (H.colorSpectrum α β) := rfl

/-- A hypergraph `H` *has an `(α, β)`-spectrum gap* if there exist `k₁ < k₂ < k₃` in `ℕ` with
`k₁, k₃ ∈ H.colorSpectrum α β` and `k₂ ∉ H.colorSpectrum α β`. -/
def HasSpectrumGap (H : Hypergraph V) (α β : ℕ) : Prop :=
  ∃ k₁ k₂ k₃ : ℕ, k₁ < k₂ ∧ k₂ < k₃ ∧
    k₁ ∈ H.colorSpectrum α β ∧ k₂ ∉ H.colorSpectrum α β ∧ k₃ ∈ H.colorSpectrum α β

/-- Definitional unfolding of `Hypergraph.HasSpectrumGap`. -/
lemma hasSpectrumGap_def (H : Hypergraph V) (α β : ℕ) :
    H.HasSpectrumGap α β ↔ ∃ k₁ k₂ k₃ : ℕ, k₁ < k₂ ∧ k₂ < k₃ ∧
      k₁ ∈ H.colorSpectrum α β ∧ k₂ ∉ H.colorSpectrum α β ∧ k₃ ∈ H.colorSpectrum α β := Iff.rfl

end ConstrainedColorings

section UniformAndSpectrumTheory

variable {V : Type*}

/-- On an `r`-uniform hypergraph, a vertex map `c : V → C` is a proper vertex coloring if and only
if `c` is a `(2, r)`-constrained coloring. -/
theorem IsUniform.isProperColoring_iff_isConstrainedColoring {C : Type*} {H : Hypergraph V}
    {r : ℕ} (hu : H.IsUniform r) (c : V → C) :
    H.IsProperColoring c ↔ H.IsConstrainedColoring 2 r c := by
  rw [isProperColoring_def, isConstrainedColoring_def]
  refine forall₂_congr fun e he ↦ ?_
  have hef : e.Finite := hu.finite_of_mem he
  have hcf : (c '' e).Finite := hef.image c
  have hle : (c '' e).ncard ≤ r := (Set.ncard_image_le hef).trans_eq (hu.ncard_eq he)
  constructor
  · rintro ⟨u, hue, v, hve, hne⟩
    refine ⟨hcf, ?_, hle⟩
    exact (Set.one_lt_ncard hcf).mpr ⟨c u, ⟨u, hue, rfl⟩, c v, ⟨v, hve, rfl⟩, hne⟩
  · rintro ⟨-, h2, -⟩
    obtain ⟨_, ⟨u, hue, rfl⟩, _, ⟨v, hve, rfl⟩, hne⟩ := (Set.one_lt_ncard hcf).mp h2
    exact ⟨u, hue, v, hve, hne⟩

/-- On an `r`-uniform hypergraph, a vertex map `c : V → C` is a proper vertex coloring if and only
if `c` is a classical `(2, r)`-coloring. -/
theorem IsUniform.isProperColoring_iff_isClassicalColoring {C : Type*} {H : Hypergraph V}
    {r : ℕ} (hu : H.IsUniform r) (c : V → C) :
    H.IsProperColoring c ↔ H.IsClassicalColoring r c :=
  hu.isProperColoring_iff_isConstrainedColoring c

/-- On an `r`-uniform hypergraph, `c` is a non-monochromatic non-rainbow coloring (`(2, r - 1)`)
if and only if `c` is a proper vertex coloring that is not injective on any hyperedge. -/
theorem IsUniform.isNonMonoNonRainbowColoring_iff {C : Type*} {H : Hypergraph V} {r : ℕ}
    (hu : H.IsUniform r) (c : V → C) :
    H.IsNonMonoNonRainbowColoring r c ↔
      H.IsProperColoring c ∧ ∀ e ∈ E(H), ¬ Set.InjOn c e := by
  rw [isNonMonoNonRainbowColoring_def, hu.isProperColoring_iff_isConstrainedColoring,
    isConstrainedColoring_def, isConstrainedColoring_def]
  refine ⟨fun h ↦ ⟨fun e he ↦ ?_, fun e he hinj ↦ ?_⟩, fun ⟨hp, hnr⟩ e he ↦ ?_⟩
  · exact ⟨(h e he).1, (h e he).2.1, (h e he).2.2.trans (Nat.sub_le r 1)⟩
  · have h2 := (h e he).2.1
    have hlt := (h e he).2.2
    rw [hinj.ncard_image, hu.ncard_eq he] at h2 hlt
    omega
  · obtain ⟨hcf, h2, hle⟩ := hp e he
    refine ⟨hcf, h2, ?_⟩
    have hne : (c '' e).ncard ≠ r := by
      intro heq
      rw [← hu.ncard_eq he, Set.ncard_image_iff (hu.finite_of_mem he)] at heq
      exact hnr e he heq
    omega

/-- When `V(H)` is finite, every feasible color count in `H.colorSpectrum α β` is at most
`H.order`. -/
theorem colorSpectrum_subset_Iic {H : Hypergraph V} {α β : ℕ} (hV : V(H).Finite) :
    H.colorSpectrum α β ⊆ Set.Iic H.order := by
  rintro k ⟨c, hc⟩
  obtain ⟨-, -, hnc⟩ := isKConstrainedColoring_iff_finite_ncard.mp hc
  rw [Set.mem_Iic, order_def, ← hnc]
  exact Set.ncard_image_le hV

/-- When `V(H)` is finite, `H.colorSpectrum α β` is finite. -/
theorem finite_colorSpectrum {H : Hypergraph V} {α β : ℕ} (hV : V(H).Finite) :
    (H.colorSpectrum α β).Finite :=
  (Set.finite_Iic H.order).subset (H.colorSpectrum_subset_Iic hV)

/-- Whenever `H.colorSpectrum α β` is nonempty, `H.lowerChromatic α β` belongs to
`H.colorSpectrum α β`. -/
theorem lowerChromatic_mem_colorSpectrum {H : Hypergraph V} {α β : ℕ}
    (hne : (H.colorSpectrum α β).Nonempty) :
    H.lowerChromatic α β ∈ H.colorSpectrum α β :=
  Nat.sInf_mem hne

/-- `H.lowerChromatic α β` is a lower bound for every `k ∈ H.colorSpectrum α β`. -/
theorem lowerChromatic_le {H : Hypergraph V} {α β k : ℕ} (hk : k ∈ H.colorSpectrum α β) :
    H.lowerChromatic α β ≤ k :=
  Nat.sInf_le hk

/-- When `V(H)` is finite and `H.colorSpectrum α β` is nonempty, `H.upperChromatic α β` belongs to
`H.colorSpectrum α β`. -/
theorem upperChromatic_mem_colorSpectrum {H : Hypergraph V} {α β : ℕ} (hV : V(H).Finite)
    (hne : (H.colorSpectrum α β).Nonempty) :
    H.upperChromatic α β ∈ H.colorSpectrum α β :=
  hne.csSup_mem (H.finite_colorSpectrum hV)

/-- When `V(H)` is finite, every `k ∈ H.colorSpectrum α β` is at most `H.upperChromatic α β`. -/
theorem le_upperChromatic {H : Hypergraph V} {α β k : ℕ} (hV : V(H).Finite)
    (hk : k ∈ H.colorSpectrum α β) :
    k ≤ H.upperChromatic α β :=
  le_csSup (H.finite_colorSpectrum hV).bddAbove hk

/-- When `V(H)` is finite and `H.colorSpectrum α β` is nonempty,
`H.lowerChromatic α β ≤ H.upperChromatic α β`. -/
theorem lowerChromatic_le_upperChromatic {H : Hypergraph V} {α β : ℕ} (hV : V(H).Finite)
    (hne : (H.colorSpectrum α β).Nonempty) :
    H.lowerChromatic α β ≤ H.upperChromatic α β :=
  H.lowerChromatic_le (H.upperChromatic_mem_colorSpectrum hV hne)

/-- When `V(H)` is finite, `H.upperChromatic α β ≤ H.order`. -/
theorem upperChromatic_le_order {H : Hypergraph V} {α β : ℕ} (hV : V(H).Finite) :
    H.upperChromatic α β ≤ H.order := by
  rcases (H.colorSpectrum α β).eq_empty_or_nonempty with hemp | hne
  · rw [upperChromatic_def, hemp, sSup_empty]
    exact Nat.zero_le _
  · exact H.colorSpectrum_subset_Iic hV (H.upperChromatic_mem_colorSpectrum hV hne)

/-- Absence of an `(α, β)`-spectrum gap is unconditionally equivalent to order-connectivity of
`H.colorSpectrum α β` in `ℕ`. -/
theorem not_hasSpectrumGap_iff_ordConnected (H : Hypergraph V) (α β : ℕ) :
    ¬ H.HasSpectrumGap α β ↔ (H.colorSpectrum α β).OrdConnected := by
  rw [hasSpectrumGap_def, Set.ordConnected_def]
  constructor
  · intro hng k₁ hk₁ k₃ hk₃ k₂ hk₂
    rcases eq_or_lt_of_le hk₂.1 with rfl | hlt₁
    · exact hk₁
    · rcases eq_or_lt_of_le hk₂.2 with rfl | hlt₂
      · exact hk₃
      · by_contra hk₂S
        exact hng ⟨k₁, k₂, k₃, hlt₁, hlt₂, hk₁, hk₂S, hk₃⟩
  · rintro hord ⟨k₁, k₂, k₃, hlt₁, hlt₂, hk₁, hk₂, hk₃⟩
    exact hk₂ (hord hk₁ hk₃ ⟨hlt₁.le, hlt₂.le⟩)

/-- When `V(H)` is finite and `H.colorSpectrum α β` is nonempty, `H` has no `(α, β)`-spectrum gap
if and only if `H.colorSpectrum α β = Set.Icc (H.lowerChromatic α β) (H.upperChromatic α β)`. -/
theorem not_hasSpectrumGap_iff_colorSpectrum_eq_Icc {H : Hypergraph V} {α β : ℕ}
    (hV : V(H).Finite) (hne : (H.colorSpectrum α β).Nonempty) :
    ¬ H.HasSpectrumGap α β ↔
      H.colorSpectrum α β = Set.Icc (H.lowerChromatic α β) (H.upperChromatic α β) := by
  rw [H.not_hasSpectrumGap_iff_ordConnected α β, lowerChromatic_def, upperChromatic_def]
  exact hne.ordConnected_iff_of_bdd (OrderBot.bddBelow _) (H.finite_colorSpectrum hV).bddAbove

/-- **Order-connectivity and interval equivalence for gap-free chromatic spectra.** When `V(H)` is
finite and `H.colorSpectrum α β` is nonempty, the following are equivalent:
1. `¬ H.HasSpectrumGap α β`;
2. `(H.colorSpectrum α β).OrdConnected`;
3. `H.colorSpectrum α β = Set.Icc (H.lowerChromatic α β) (H.upperChromatic α β)`. -/
theorem tfae_not_hasSpectrumGap {H : Hypergraph V} {α β : ℕ} (hV : V(H).Finite)
    (hne : (H.colorSpectrum α β).Nonempty) :
    List.TFAE
      [¬ H.HasSpectrumGap α β,
       (H.colorSpectrum α β).OrdConnected,
       H.colorSpectrum α β = Set.Icc (H.lowerChromatic α β) (H.upperChromatic α β)] := by
  tfae_have 1 ↔ 2 := H.not_hasSpectrumGap_iff_ordConnected α β
  tfae_have 1 ↔ 3 := H.not_hasSpectrumGap_iff_colorSpectrum_eq_Icc hV hne
  tfae_finish

end UniformAndSpectrumTheory

section BrokenSpectrumAndWitnesses

/-- Explicit `6`-vertex, `8`-hyperedge hypergraph `W` on `Fin 6` realizing a broken `(2, 2)`-color
spectrum (`2, 4 ∈ W.colorSpectrum 2 2` and `3 ∉ W.colorSpectrum 2 2`). -/
def brokenSpectrumHypergraph : Hypergraph (Fin 6) where
  vertexSet := Set.univ
  edgeSet :=
    {{0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {0, 1, 4}, {2, 3, 4}, {0, 1, 5}, {2, 3, 5}, {4, 5}}
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

/-- Definitional unfolding of `Hypergraph.brokenSpectrumHypergraph`. -/
lemma brokenSpectrumHypergraph_def :
    brokenSpectrumHypergraph =
      { vertexSet := Set.univ
        edgeSet :=
          {{0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {0, 1, 4}, {2, 3, 4}, {0, 1, 5}, {2, 3, 5}, {4, 5}}
        subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _ } := rfl

/-- The vertex set of `brokenSpectrumHypergraph` is `Set.univ`. -/
@[simp]
theorem brokenSpectrumHypergraph_vertexSet : V(brokenSpectrumHypergraph) = Set.univ := rfl

/-- The hyperedge set of `brokenSpectrumHypergraph`. -/
theorem brokenSpectrumHypergraph_edgeSet :
    E(brokenSpectrumHypergraph) =
      {{0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {0, 1, 4}, {2, 3, 4}, {0, 1, 5}, {2, 3, 5}, {4, 5}} := rfl

/-- The order of `brokenSpectrumHypergraph` is `6`. -/
@[simp]
theorem brokenSpectrumHypergraph_order : brokenSpectrumHypergraph.order = 6 := by
  rw [order_def, brokenSpectrumHypergraph_vertexSet, Set.ncard_univ, Nat.card_fin]

private lemma ncard_image_triple_eq_two {V C : Type*} {c : V → C} {x y z : V}
    (h : (c x = c y ∧ c x ≠ c z) ∨ (c x ≠ c y ∧ (c z = c x ∨ c z = c y))) :
    (c '' ({x, y, z} : Set V)).ncard = 2 := by
  rw [Set.image_insert_eq, Set.image_pair]
  rcases h with ⟨hxy, hxz⟩ | ⟨hxy, hzx | hzy⟩
  · rw [← hxy, Set.insert_idem, Set.ncard_pair hxz]
  · rw [hzx, Set.insert_comm, Set.pair_eq_singleton, Set.ncard_pair hxy.symm]
  · rw [hzy, Set.pair_eq_singleton, Set.ncard_pair hxy]

private lemma triple_constrained_two_two {V C : Type*} {c : V → C} {x y z : V}
    (h : (c x = c y ∧ c x ≠ c z) ∨ (c x ≠ c y ∧ (c z = c x ∨ c z = c y))) :
    (c '' ({x, y, z} : Set V)).Finite ∧
      2 ≤ (c '' ({x, y, z} : Set V)).ncard ∧ (c '' ({x, y, z} : Set V)).ncard ≤ 2 := by
  have hnc := ncard_image_triple_eq_two h
  exact ⟨(((Set.finite_singleton z).insert y).insert x).image c, by omega, by omega⟩

private lemma ne_of_eq_of_ncard_image_triple_eq_two {V C : Type*} {c : V → C} {x y z : V}
    (hcard : (c '' ({x, y, z} : Set V)).ncard = 2) (hxy : c x = c y) : c z ≠ c x := by
  intro hzx
  rw [Set.image_insert_eq, Set.image_pair, ← hxy, hzx, Set.pair_eq_singleton,
    Set.pair_eq_singleton, Set.ncard_singleton] at hcard
  omega

private lemma eq_or_eq_of_ne_of_ncard_image_triple_eq_two {V C : Type*} {c : V → C} {x y z : V}
    (hcard : (c '' ({x, y, z} : Set V)).ncard = 2) (hxy : c x ≠ c y) :
    c z = c x ∨ c z = c y := by
  by_contra hnot
  push Not at hnot
  obtain ⟨hzx, hzy⟩ := hnot
  have hmem : c x ∉ ({c y, c z} : Set C) := by
    simp [hxy, hzx.symm]
  rw [Set.image_insert_eq, Set.image_pair, Set.ncard_insert_of_notMem hmem,
    Set.ncard_pair hzy.symm] at hcard
  omega

/-- The parity `2`-coloring `i ↦ i.val % 2` witnesses
`2 ∈ brokenSpectrumHypergraph.colorSpectrum 2 2`. -/
theorem two_mem_colorSpectrum_brokenSpectrumHypergraph :
    2 ∈ brokenSpectrumHypergraph.colorSpectrum 2 2 := by
  rw [mem_colorSpectrum_iff, isKConstrainedColorable_iff_image_eq_Iio]
  let c : Fin 6 → ℕ := fun i ↦ i.val % 2
  refine ⟨c, ?_, ?_⟩
  · ext n
    simp only [brokenSpectrumHypergraph_vertexSet, Set.image_univ, Set.mem_range, Set.mem_Iio]
    refine ⟨?_, fun hn ↦ ?_⟩
    · rintro ⟨i, rfl⟩
      exact Nat.mod_lt _ (by decide)
    · match n with
      | 0 => exact ⟨0, rfl⟩
      | 1 => exact ⟨1, rfl⟩
  · rw [isConstrainedColoring_def, brokenSpectrumHypergraph_edgeSet]
    rintro e (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact triple_constrained_two_two (by decide)
    · exact triple_constrained_two_two (by decide)
    · exact triple_constrained_two_two (by decide)
    · exact triple_constrained_two_two (by decide)
    · exact triple_constrained_two_two (by decide)
    · exact triple_constrained_two_two (by decide)
    · exact triple_constrained_two_two (by decide)
    · refine ⟨Set.toFinite _, ?_⟩
      have hpair : (c '' ({4, 5} : Set (Fin 6))).ncard = 2 := by
        rw [Set.image_pair]
        exact Set.ncard_pair (by decide)
      omega

/-- The `4`-coloring sending `{0, 1} ↦ 0`, `{2, 3} ↦ 1`, `4 ↦ 2`, `5 ↦ 3` witnesses
`4 ∈ brokenSpectrumHypergraph.colorSpectrum 2 2`. -/
theorem four_mem_colorSpectrum_brokenSpectrumHypergraph :
    4 ∈ brokenSpectrumHypergraph.colorSpectrum 2 2 := by
  rw [mem_colorSpectrum_iff, isKConstrainedColorable_iff_image_eq_Iio]
  let c : Fin 6 → ℕ := fun
    | 0 | 1 => 0
    | 2 | 3 => 1
    | 4 => 2
    | 5 => 3
  refine ⟨c, ?_, ?_⟩
  · ext n
    simp only [brokenSpectrumHypergraph_vertexSet, Set.image_univ, Set.mem_range, Set.mem_Iio]
    refine ⟨?_, fun hn ↦ ?_⟩
    · rintro ⟨i, rfl⟩
      fin_cases i <;> decide
    · match n with
      | 0 => exact ⟨0, rfl⟩
      | 1 => exact ⟨2, rfl⟩
      | 2 => exact ⟨4, rfl⟩
      | 3 => exact ⟨5, rfl⟩
  · rw [isConstrainedColoring_def, brokenSpectrumHypergraph_edgeSet]
    rintro e (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact triple_constrained_two_two (by decide)
    · exact triple_constrained_two_two (by decide)
    · exact triple_constrained_two_two (by decide)
    · exact triple_constrained_two_two (by decide)
    · exact triple_constrained_two_two (by decide)
    · exact triple_constrained_two_two (by decide)
    · exact triple_constrained_two_two (by decide)
    · refine ⟨Set.toFinite _, ?_⟩
      have hpair : (c '' ({4, 5} : Set (Fin 6))).ncard = 2 := by
        rw [Set.image_pair]
        exact Set.ncard_pair (by decide)
      omega

/-- `brokenSpectrumHypergraph` admits no `3`-`(2, 2)`-coloring:
`3 ∉ brokenSpectrumHypergraph.colorSpectrum 2 2`. -/
theorem three_notMem_colorSpectrum_brokenSpectrumHypergraph :
    3 ∉ brokenSpectrumHypergraph.colorSpectrum 2 2 := by
  rintro ⟨c, hc⟩
  obtain ⟨hcon, -, htot⟩ := isKConstrainedColoring_iff_finite_ncard.mp hc
  rw [brokenSpectrumHypergraph_vertexSet] at htot
  have hedge : ∀ e ∈ E(brokenSpectrumHypergraph), (c '' e).ncard = 2 := fun e he ↦
    le_antisymm (hcon e he).2.2 (hcon e he).2.1
  have h012 : (c '' ({0, 1, 2} : Set (Fin 6))).ncard = 2 := hedge _ (Or.inl rfl)
  have h013 : (c '' ({0, 1, 3} : Set (Fin 6))).ncard = 2 := hedge _ (Or.inr (Or.inl rfl))
  have h023 : (c '' ({0, 2, 3} : Set (Fin 6))).ncard = 2 := hedge _ (Or.inr (Or.inr (Or.inl rfl)))
  have h014 : (c '' ({0, 1, 4} : Set (Fin 6))).ncard = 2 :=
    hedge _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  have h234 : (c '' ({2, 3, 4} : Set (Fin 6))).ncard = 2 :=
    hedge _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  have h015 : (c '' ({0, 1, 5} : Set (Fin 6))).ncard = 2 :=
    hedge _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
  have h235 : (c '' ({2, 3, 5} : Set (Fin 6))).ncard = 2 :=
    hedge _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
  have h45_card : (c '' ({4, 5} : Set (Fin 6))).ncard = 2 :=
    hedge _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))
  have h45 : c 4 ≠ c 5 := by
    rw [Set.image_pair, Set.ncard_pair_eq_two_iff] at h45_card
    exact h45_card
  by_cases h01 : c 0 = c 1
  · have h20 : c 2 ≠ c 0 := ne_of_eq_of_ncard_image_triple_eq_two h012 h01
    have h30 : c 3 ≠ c 0 := ne_of_eq_of_ncard_image_triple_eq_two h013 h01
    have h40 : c 4 ≠ c 0 := ne_of_eq_of_ncard_image_triple_eq_two h014 h01
    have h50 : c 5 ≠ c 0 := ne_of_eq_of_ncard_image_triple_eq_two h015 h01
    have h23 : c 2 = c 3 := by
      rcases eq_or_eq_of_ne_of_ncard_image_triple_eq_two h023 h20.symm with h | h
      · exact (h30 h).elim
      · exact h.symm
    have h42 : c 4 ≠ c 2 := ne_of_eq_of_ncard_image_triple_eq_two h234 h23
    have h52 : c 5 ≠ c 2 := ne_of_eq_of_ncard_image_triple_eq_two h235 h23
    have h3lt : 3 < (c '' (Set.univ : Set (Fin 6))).ncard :=
      (Set.three_lt_ncard_iff (Set.toFinite _)).mpr
        ⟨c 0, c 2, c 4, c 5, ⟨0, trivial, rfl⟩, ⟨2, trivial, rfl⟩, ⟨4, trivial, rfl⟩,
          ⟨5, trivial, rfl⟩, h20.symm, h40.symm, h50.symm, h42.symm, h52.symm, h45⟩
    omega
  · have hsub : c '' (Set.univ : Set (Fin 6)) ⊆ {c 0, c 1} := by
      rintro _ ⟨i, -, rfl⟩
      fin_cases i
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact eq_or_eq_of_ne_of_ncard_image_triple_eq_two h012 h01
      · exact eq_or_eq_of_ne_of_ncard_image_triple_eq_two h013 h01
      · exact eq_or_eq_of_ne_of_ncard_image_triple_eq_two h014 h01
      · exact eq_or_eq_of_ne_of_ncard_image_triple_eq_two h015 h01
    have hle2 : (c '' (Set.univ : Set (Fin 6))).ncard ≤ 2 :=
      (Set.ncard_le_ncard hsub).trans_eq (Set.ncard_pair h01)
    omega

/-- `brokenSpectrumHypergraph` has a `(2, 2)`-spectrum gap (witnessed at `2 < 3 < 4`). -/
theorem hasSpectrumGap_brokenSpectrumHypergraph :
    brokenSpectrumHypergraph.HasSpectrumGap 2 2 :=
  ⟨2, 3, 4, by decide, by decide,
    two_mem_colorSpectrum_brokenSpectrumHypergraph,
    three_notMem_colorSpectrum_brokenSpectrumHypergraph,
    four_mem_colorSpectrum_brokenSpectrumHypergraph⟩

/-- Negative `[Nontrivial]` witness on `Fin 3` for `HasSpectrumGap`: the single-edge `3`-uniform
hypergraph `{{0, 1, 2}}` on `Fin 3` has nonempty `(2, 2)`-spectrum `{2}` and therefore no
`(2, 2)`-spectrum gap. -/
theorem exists_nonempty_colorSpectrum_not_hasSpectrumGap :
    ∃ H : Hypergraph (Fin 3),
      E(H).Nonempty ∧ (H.colorSpectrum 2 2).Nonempty ∧ ¬ H.HasSpectrumGap 2 2 := by
  let H : Hypergraph (Fin 3) :=
    { vertexSet := Set.univ
      edgeSet := {{0, 1, 2}}
      subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _ }
  have h2 : 2 ∈ H.colorSpectrum 2 2 := by
    rw [mem_colorSpectrum_iff, isKConstrainedColorable_iff_image_eq_Iio]
    let c : Fin 3 → ℕ := fun | 0 | 1 => 0 | 2 => 1
    refine ⟨c, ?_, ?_⟩
    · ext n
      simp only [H, Set.image_univ, Set.mem_range, Set.mem_Iio]
      refine ⟨fun ⟨i, hi⟩ ↦ by subst hi; fin_cases i <;> decide, fun hn ↦ ?_⟩
      match n with
      | 0 => exact ⟨0, rfl⟩
      | 1 => exact ⟨2, rfl⟩
    · rw [isConstrainedColoring_def]
      rintro e rfl
      exact triple_constrained_two_two (by decide)
  have hsub : H.colorSpectrum 2 2 ⊆ {2} := by
    rintro k ⟨c, hc⟩
    obtain ⟨hcon, -, hnc⟩ := isKConstrainedColoring_iff_finite_ncard.mp hc
    have huniv : (Set.univ : Set (Fin 3)) = {0, 1, 2} := by
      ext i
      fin_cases i <;> simp
    have he2 : (c '' ({0, 1, 2} : Set (Fin 3))).ncard = 2 :=
      le_antisymm (hcon {0, 1, 2} rfl).2.2 (hcon {0, 1, 2} rfl).2.1
    rw [Set.mem_singleton_iff, ← hnc]
    simpa [H, huniv] using he2
  refine ⟨H, ⟨{0, 1, 2}, rfl⟩, ⟨2, h2⟩, ?_⟩
  rw [H.not_hasSpectrumGap_iff_ordConnected 2 2]
  have heq : H.colorSpectrum 2 2 = {2} := Set.Subset.antisymm hsub (Set.singleton_subset_iff.mpr h2)
  rw [heq]
  exact Set.ordConnected_singleton

/-- `[Nontrivial]` separation witness on `Fin 3` between `IsNonMonoNonRainbowColoring 3`,
`IsClassicalColoring 3`, and monochromatic colorings on the single `3`-edge `{{0, 1, 2}}`. -/
theorem exists_isNonMonoNonRainbow_and_not_isClassical_fin_three :
    ∃ (H : Hypergraph (Fin 3)) (c₁ c₂ c₃ : Fin 3 → ℕ),
      H.IsUniform 3 ∧
      H.IsNonMonoNonRainbowColoring 3 c₁ ∧
      H.IsClassicalColoring 3 c₂ ∧ ¬ H.IsNonMonoNonRainbowColoring 3 c₂ ∧
      ¬ H.IsClassicalColoring 3 c₃ := by
  let H : Hypergraph (Fin 3) :=
    { vertexSet := Set.univ
      edgeSet := {{0, 1, 2}}
      subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _ }
  let c₁ : Fin 3 → ℕ := fun | 0 | 1 => 0 | 2 => 1
  let c₂ : Fin 3 → ℕ := fun i ↦ i.val
  let c₃ : Fin 3 → ℕ := fun _ ↦ 0
  have hu : H.IsUniform 3 := by
    rw [isUniform_def]
    rintro e rfl
    refine ⟨Set.toFinite _, ?_⟩
    rw [Set.ncard_insert_of_notMem (by simp), Set.ncard_pair (by decide)]
  refine ⟨H, c₁, c₂, c₃, hu, ?_, ?_, ?_, ?_⟩
  · rw [isNonMonoNonRainbowColoring_def, isConstrainedColoring_def]
    rintro e rfl
    exact triple_constrained_two_two (by decide)
  · rw [← hu.isProperColoring_iff_isClassicalColoring, isProperColoring_def]
    rintro e rfl
    exact ⟨0, by simp, 1, by simp, by decide⟩
  · rw [hu.isNonMonoNonRainbowColoring_iff]
    rintro ⟨-, hnr⟩
    apply hnr {0, 1, 2} rfl
    intro x _ y _ hxy
    exact Fin.ext hxy
  · rw [← hu.isProperColoring_iff_isClassicalColoring, isProperColoring_def]
    intro hp
    obtain ⟨_, _, _, _, hne⟩ := hp {0, 1, 2} rfl
    exact hne rfl

/-- Positive and negative `[Nontrivial]` separation witnesses on `Fin 3` for
`IsConstrainedColoring`, `IsKConstrainedColoring`, and `IsKConstrainedColorable` on the single
`3`-edge `{{0, 1, 2}}`. -/
theorem exists_isConstrainedColoring_and_isKConstrainedColorable_fin_three :
    ∃ (H : Hypergraph (Fin 3)) (c₁ c₂ : Fin 3 → ℕ),
      H.IsUniform 3 ∧
      H.IsConstrainedColoring 2 2 c₁ ∧ ¬ H.IsConstrainedColoring 2 2 c₂ ∧
      H.IsKConstrainedColoring 2 2 2 c₁ ∧ ¬ H.IsKConstrainedColoring 2 2 2 c₂ ∧
      H.IsKConstrainedColorable 2 2 2 ∧ ¬ H.IsKConstrainedColorable 2 2 3 := by
  let H : Hypergraph (Fin 3) :=
    { vertexSet := Set.univ
      edgeSet := {{0, 1, 2}}
      subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _ }
  let c₁ : Fin 3 → ℕ := fun | 0 | 1 => 0 | 2 => 1
  let c₂ : Fin 3 → ℕ := fun _ ↦ 0
  have huniv : (Set.univ : Set (Fin 3)) = {0, 1, 2} := by
    ext i
    fin_cases i <;> simp
  have hu : H.IsUniform 3 := by
    rw [isUniform_def]
    rintro e rfl
    refine ⟨Set.toFinite _, ?_⟩
    rw [Set.ncard_insert_of_notMem (by simp), Set.ncard_pair (by decide)]
  have hc₁ : H.IsConstrainedColoring 2 2 c₁ := by
    rw [isConstrainedColoring_def]
    rintro e rfl
    exact triple_constrained_two_two (by decide)
  have hc₂ : ¬ H.IsConstrainedColoring 2 2 c₂ := by
    intro hc
    have h2 : 2 ≤ (c₂ '' ({0, 1, 2} : Set (Fin 3))).ncard := (hc {0, 1, 2} rfl).2.1
    have himg : c₂ '' ({0, 1, 2} : Set (Fin 3)) = {0} := by
      ext n
      simp [c₂]
    rw [himg, Set.ncard_singleton] at h2
    omega
  have hkc₁ : H.IsKConstrainedColoring 2 2 2 c₁ := by
    rw [isKConstrainedColoring_iff_finite_ncard]
    refine ⟨hc₁, Set.toFinite _, ?_⟩
    change (c₁ '' (Set.univ : Set (Fin 3))).ncard = 2
    rw [huniv]
    exact ncard_image_triple_eq_two (by decide)
  refine ⟨H, c₁, c₂, hu, hc₁, hc₂, hkc₁, fun h ↦ hc₂ h.1, ⟨c₁, hkc₁⟩, ?_⟩
  rintro ⟨c, hc⟩
  obtain ⟨hcon, -, hnc⟩ := isKConstrainedColoring_iff_finite_ncard.mp hc
  have he2 : (c '' ({0, 1, 2} : Set (Fin 3))).ncard = 2 :=
    le_antisymm (hcon {0, 1, 2} rfl).2.2 (hcon {0, 1, 2} rfl).2.1
  change (c '' (Set.univ : Set (Fin 3))).ncard = 3 at hnc
  rw [huniv, he2] at hnc
  omega

end BrokenSpectrumAndWitnesses

end Hypergraph
