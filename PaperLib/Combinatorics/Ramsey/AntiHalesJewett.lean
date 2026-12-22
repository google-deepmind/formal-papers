module

public import PaperLib.Combinatorics.Ramsey.VanDerWaerden
public import Mathlib.Data.Fintype.Pi

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Rainbow Combinatorial Lines and Anti-Hales--Jewett Numbers

This module develops reusable anti-Ramsey infrastructure for combinatorial lines in
hypercubes `Fin n → Fin k` (and general product spaces `ι → α`):

1. **Rainbow combinatorial lines, rainbow-free colorings, and minimal colorings**: We define
   rainbow combinatorial lines (`Combinatorics.Line.IsRainbow`), rainbow-free colorings
   (`Combinatorics.IsRainbowFree`), and minimal colorings with a unique dominant repeated color
   (`Combinatorics.IsMinimalColoring`), establishing injectivity, palette-map, equivalence, and
   uniqueness APIs (`Combinatorics.Line.apply_injective`, `Combinatorics.IsRainbowFree.of_comp`,
   `Combinatorics.IsMinimalColoring.dominant_unique`).
2. **Coordinate-layer slicing, pillar lines, and coordinate permutations**: On `Fin (n + 1) → α`, we
   construct layer-embedded lines (`Combinatorics.Line.insertNth`), coordinate-varying pillar lines
   (`Combinatorics.Line.pillar`), the layer-spanning coordinate lemma
   (`Combinatorics.Line.exists_apply_coord_eq_of_ne`), rainbow-free layer slicing
   (`Combinatorics.IsRainbowFree.sliceLayer`), and coordinate reindexing
   (`Combinatorics.Line.reindexCoord`).
3. **Exact anti-Hales--Jewett numbers, dimension monotonicity, and benchmarks**: We define the exact
   `r`-color anti-Hales--Jewett property (`Combinatorics.IsAntiHalesJewett`) and the
   anti-Hales--Jewett number (`Combinatorics.antiHalesJewett`), prove `{1, ..., k}`
   (`Nat.finEquivIccOne`) and color-image cardinality characterizations, color monotonicity,
   existence and threshold bounds (`1 ≤ k → 1 ≤ n → k ≤ antiHalesJewett k n ≤ k ^ n`), exact
   single-letter and `1`-dimensional values (`antiHalesJewett 1 n = 1`, `antiHalesJewett k 1 = k`),
   Hales--Jewett dimension monotonicity (`Combinatorics.Line.exists_fin_mono_line_ge`), and
   benchmark witnesses on `[3]^1` and `[2]^2`.

## Main declarations

- `Combinatorics.Line.IsRainbow`, `Combinatorics.Line.apply_injective`,
  `Combinatorics.IsRainbowFree`, `Combinatorics.IsMinimalColoring`,
  `Combinatorics.IsMinimalColoring.dominant_unique`: rainbow lines, rainbow-free colorings, and
  minimal colorings with unique dominant color.
- `Combinatorics.Line.insertNth`, `Combinatorics.Line.pillar`,
  `Combinatorics.Line.exists_apply_coord_eq_of_ne`, `Combinatorics.IsRainbowFree.sliceLayer`,
  `Combinatorics.Line.reindexCoord`: coordinate-layer slicing, pillar lines, and coordinate
  permutations.
- `Combinatorics.IsAntiHalesJewett`, `Combinatorics.antiHalesJewett`,
  `Combinatorics.isAntiHalesJewett_iff_iccOne`,
  `Combinatorics.isAntiHalesJewett_iff_forall_range_card`,
  `Combinatorics.IsAntiHalesJewett.mono_colors`, `Combinatorics.antiHalesJewett_le_iff`,
  `Combinatorics.lt_antiHalesJewett_iff`, `Combinatorics.antiHalesJewett_le_pow`,
  `Combinatorics.antiHalesJewett_one_left`, `Combinatorics.antiHalesJewett_one_right`,
  `Combinatorics.le_antiHalesJewett`, `Combinatorics.Line.exists_fin_mono_line_ge`: exact
  anti-Hales--Jewett numbers, bounds, exact edge values, Hales--Jewett dimension monotonicity, and
  `[3]^1` / `[2]^2` benchmark witnesses.

## References

* Michael Zheng, *Rainbow Combinatorial Lines in Hypercubes*, arXiv:2410.12192 (2024) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace Combinatorics

/-! ### 1. Rainbow combinatorial lines, rainbow-free colorings, and minimal colorings -/

namespace Line

section Rainbow

variable {α α' ι κ κ' : Type*}

/-- Every combinatorial line `l : Line α ι` acts injectively as a map `α → ι → α`, since it has
at least one wildcard coordinate `i` with `l x i = x`. -/
theorem apply_injective (l : Line α ι) : Function.Injective (l : α → ι → α) := by
  intro x₁ x₂ h
  obtain ⟨i, hi⟩ := l.proper
  have hcoord : l x₁ i = l x₂ i := congrFun h i
  rwa [l.apply_none x₁ i hi, l.apply_none x₂ i hi] at hcoord

/-- A combinatorial line `l : Line α ι` is *rainbow* under a coloring `C : (ι → α) → κ` if `C`
assigns pairwise distinct colors to the points `l x` (`x : α`). -/
def IsRainbow (C : (ι → α) → κ) (l : Line α ι) : Prop :=
  Function.Injective (fun x : α ↦ C (l x))

/-- Definitional equality for `Combinatorics.Line.IsRainbow`. -/
theorem isRainbow_def (C : (ι → α) → κ) (l : Line α ι) :
    l.IsRainbow C = Function.Injective (fun x : α ↦ C (l x)) := rfl

/-- Unfolding equivalence for `Combinatorics.Line.IsRainbow`. -/
@[simp, grind =] theorem isRainbow_iff {C : (ι → α) → κ} {l : Line α ι} :
    l.IsRainbow C ↔ Function.Injective (fun x : α ↦ C (l x)) := Iff.rfl

/-- Negation characterization of `Combinatorics.Line.IsRainbow`. -/
theorem not_isRainbow_iff {C : (ι → α) → κ} {l : Line α ι} :
    ¬ l.IsRainbow C ↔ ∃ x₁ x₂ : α, C (l x₁) = C (l x₂) ∧ x₁ ≠ x₂ := by
  rw [isRainbow_iff, Function.Injective]
  push Not
  rfl

/-- Under an injective coloring `C : (ι → α) → κ`, every combinatorial line is rainbow. -/
theorem IsRainbow.of_injective {C : (ι → α) → κ} (hC : Function.Injective C) (l : Line α ι) :
    l.IsRainbow C :=
  hC.comp l.apply_injective

/-- Pushforward of `Combinatorics.Line.IsRainbow` along an injective palette map `f : κ → κ'`. -/
theorem IsRainbow.map_color_injective {C : (ι → α) → κ} {l : Line α ι} (f : κ → κ')
    (hf : Function.Injective f) (hl : l.IsRainbow C) : l.IsRainbow (f ∘ C) :=
  hf.comp hl

/-- Pullback of `Combinatorics.Line.IsRainbow` along any palette map `f : κ → κ'`. -/
theorem IsRainbow.of_comp {C : (ι → α) → κ} {l : Line α ι} (f : κ → κ')
    (hl : l.IsRainbow (f ∘ C)) : l.IsRainbow C :=
  fun _ _ h ↦ hl (congrArg f h)

/-- Equivalence invariance of `Combinatorics.Line.IsRainbow` under reindexing the palette. -/
theorem isRainbow_comp_equiv (e : κ ≃ κ') {C : (ι → α) → κ} {l : Line α ι} :
    l.IsRainbow (e ∘ C) ↔ l.IsRainbow C :=
  ⟨fun h ↦ h.of_comp e, fun h ↦ h.map_color_injective e e.injective⟩

/-- Invariance of `Combinatorics.Line.IsRainbow` under composition with an injective palette map.
-/
theorem isRainbow_comp_injective_iff {C : (ι → α) → κ} {l : Line α ι} {f : κ → κ'}
    (hf : Function.Injective f) : l.IsRainbow (f ∘ C) ↔ l.IsRainbow C :=
  ⟨fun h ↦ h.of_comp f, fun h ↦ h.map_color_injective f hf⟩

/-- A rainbow line over a finite alphabet `α` into a finite palette `κ` forces
`Fintype.card α ≤ Fintype.card κ`. -/
theorem IsRainbow.le_card [Fintype α] [Fintype κ] {C : (ι → α) → κ} {l : Line α ι}
    (hl : l.IsRainbow C) : Fintype.card α ≤ Fintype.card κ :=
  Fintype.card_le_of_injective _ hl

/-- No line is rainbow when `Fintype.card κ < Fintype.card α`. -/
theorem not_isRainbow_of_card_lt [Fintype α] [Fintype κ] (h : Fintype.card κ < Fintype.card α)
    (C : (ι → α) → κ) (l : Line α ι) : ¬ l.IsRainbow C := fun hl ↦
  Nat.not_le_of_lt h hl.le_card

/-- Reindexing the alphabet by an equivalence `e : α ≃ α'` preserves `Line.IsRainbow` via
`Line.map e`. -/
theorem isRainbow_map_equiv (e : α ≃ α') {C : (ι → α') → κ} {l : Line α ι} :
    (l.map e).IsRainbow C ↔ l.IsRainbow (fun v ↦ C (e ∘ v)) := by
  refine ⟨fun h x₁ x₂ heq ↦ e.injective (h ?_), fun h y₁ y₂ heq ↦ ?_⟩
  · change C ((l.map e) (e x₁)) = C ((l.map e) (e x₂))
    simpa [Line.map_apply] using heq
  · dsimp only at heq
    rw [← e.apply_symm_apply y₁, ← e.apply_symm_apply y₂, Line.map_apply, Line.map_apply] at heq
    exact e.symm.injective (h heq)

end Rainbow

end Line

section RainbowFreeAndMinimal

variable {α α' ι κ κ' V V' : Type*}

/-- A coloring `C : (ι → α) → κ` is *rainbow-free* if it admits no rainbow combinatorial line in
`ι → α`. -/
def IsRainbowFree (C : (ι → α) → κ) : Prop :=
  ∀ l : Line α ι, ¬ l.IsRainbow C

/-- Definitional equality for `Combinatorics.IsRainbowFree`. -/
theorem isRainbowFree_def (C : (ι → α) → κ) :
    IsRainbowFree C = ∀ l : Line α ι, ¬ l.IsRainbow C := rfl

/-- Unfolding equivalence for `Combinatorics.IsRainbowFree`. -/
@[simp, grind =] theorem isRainbowFree_iff {C : (ι → α) → κ} :
    IsRainbowFree C ↔ ∀ l : Line α ι, ¬ l.IsRainbow C := Iff.rfl

/-- Negation characterization of `Combinatorics.IsRainbowFree`. -/
theorem not_isRainbowFree_iff {C : (ι → α) → κ} :
    ¬ IsRainbowFree C ↔ ∃ l : Line α ι, l.IsRainbow C := by
  rw [isRainbowFree_iff]
  push Not
  rfl

/-- Merging colors along any palette map `f : κ → κ'` preserves `Combinatorics.IsRainbowFree`. -/
theorem IsRainbowFree.map_color {C : (ι → α) → κ} (f : κ → κ') (hC : IsRainbowFree C) :
    IsRainbowFree (f ∘ C) :=
  fun l hl ↦ hC l (hl.of_comp f)

/-- Pulling back `Combinatorics.IsRainbowFree` along an injective palette map `f : κ → κ'`. -/
theorem IsRainbowFree.of_comp {C : (ι → α) → κ} {f : κ → κ'} (hf : Function.Injective f)
    (hC : IsRainbowFree (f ∘ C)) : IsRainbowFree C :=
  fun l hl ↦ hC l (hl.map_color_injective f hf)

/-- Invariance of `Combinatorics.IsRainbowFree` under composition with an injective palette map. -/
theorem isRainbowFree_comp_injective_iff {C : (ι → α) → κ} {f : κ → κ'}
    (hf : Function.Injective f) : IsRainbowFree (f ∘ C) ↔ IsRainbowFree C :=
  ⟨fun h ↦ h.of_comp hf, fun h ↦ h.map_color f⟩

/-- Equivalence invariance of `Combinatorics.IsRainbowFree` under reindexing the palette. -/
theorem isRainbowFree_comp_equiv (e : κ ≃ κ') {C : (ι → α) → κ} :
    IsRainbowFree (e ∘ C) ↔ IsRainbowFree C :=
  isRainbowFree_comp_injective_iff e.injective

/-- Every constant coloring over a nontrivial alphabet `α` is rainbow-free. -/
theorem isRainbowFree_const [Nontrivial α] (c : κ) :
    IsRainbowFree (fun _ : ι → α ↦ c) := by
  intro l hl
  obtain ⟨x₁, x₂, hne⟩ := exists_pair_ne α
  exact hne (hl rfl)

/-- Any coloring into fewer colors than the alphabet size is rainbow-free. -/
theorem isRainbowFree_of_card_lt [Fintype α] [Fintype κ] (h : Fintype.card κ < Fintype.card α)
    (C : (ι → α) → κ) : IsRainbowFree C :=
  fun l ↦ Line.not_isRainbow_of_card_lt h C l

/-- Over a nonempty coordinate index type `ι`, no injective coloring is rainbow-free (witnessed by
`Combinatorics.Line.diagonal`). -/
theorem not_isRainbowFree_of_injective [Nonempty ι] {C : (ι → α) → κ}
    (hC : Function.Injective C) : ¬ IsRainbowFree C :=
  not_isRainbowFree_iff.mpr ⟨Line.diagonal α ι, Line.IsRainbow.of_injective hC _⟩

/-- Reindexing the alphabet by an equivalence `e : α ≃ α'` preserves
`Combinatorics.IsRainbowFree`. -/
theorem isRainbowFree_comp_piCongrRight (e : α ≃ α') {C : (ι → α') → κ} :
    IsRainbowFree (fun v : ι → α ↦ C (e ∘ v)) ↔ IsRainbowFree C := by
  have heq : (fun v : ι → α' ↦ C (e ∘ (e.symm ∘ v))) = C :=
    funext fun v ↦ congrArg C (funext fun i ↦ e.apply_symm_apply (v i))
  refine ⟨fun h l hl ↦ h (l.map e.symm) ?_, fun h l hl ↦ h (l.map e) ?_⟩
  · rw [Line.isRainbow_map_equiv e.symm, heq]
    exact hl
  · exact (Line.isRainbow_map_equiv e).mpr hl

/-- A coloring `C : V → κ` is *minimal* if there exists a dominant color `dom : κ` occurring at
least twice on `V` while every color `c ≠ dom` occurs at most once. -/
def IsMinimalColoring (C : V → κ) : Prop :=
  ∃ dom : κ,
    (∀ c : κ, c ≠ dom → ∀ v₁ v₂ : V, C v₁ = c → C v₂ = c → v₁ = v₂) ∧
    ∃ v₁ v₂ : V, v₁ ≠ v₂ ∧ C v₁ = dom ∧ C v₂ = dom

/-- Definitional equality for `Combinatorics.IsMinimalColoring`. -/
theorem isMinimalColoring_def (C : V → κ) :
    IsMinimalColoring C =
      (∃ dom : κ,
        (∀ c : κ, c ≠ dom → ∀ v₁ v₂ : V, C v₁ = c → C v₂ = c → v₁ = v₂) ∧
        ∃ v₁ v₂ : V, v₁ ≠ v₂ ∧ C v₁ = dom ∧ C v₂ = dom) := rfl

/-- Unfolding equivalence for `Combinatorics.IsMinimalColoring`. -/
@[simp, grind =] theorem isMinimalColoring_iff {C : V → κ} :
    IsMinimalColoring C ↔
      ∃ dom : κ,
        (∀ c : κ, c ≠ dom → ∀ v₁ v₂ : V, C v₁ = c → C v₂ = c → v₁ = v₂) ∧
        ∃ v₁ v₂ : V, v₁ ≠ v₂ ∧ C v₁ = dom ∧ C v₂ = dom := Iff.rfl

/-- Uniqueness of the dominant color in a minimal coloring: if every color `c ≠ d₁` is injective on
its fiber and `d₂` is repeated, then `d₁ = d₂`. -/
theorem IsMinimalColoring.dominant_unique {C : V → κ} {d₁ d₂ : κ}
    (h₁ : ∀ c : κ, c ≠ d₁ → ∀ v₁ v₂ : V, C v₁ = c → C v₂ = c → v₁ = v₂)
    (h₂ : ∃ v₁ v₂ : V, v₁ ≠ v₂ ∧ C v₁ = d₂ ∧ C v₂ = d₂) : d₁ = d₂ := by
  by_contra hne
  obtain ⟨v₁, v₂, hv, hv₁, hv₂⟩ := h₂
  exact hv (h₁ d₂ (Ne.symm hne) v₁ v₂ hv₁ hv₂)

/-- Every minimal coloring possesses a unique dominant color. -/
theorem IsMinimalColoring.existsUnique_dominant {C : V → κ} (hC : IsMinimalColoring C) :
    ∃! dom : κ,
      (∀ c : κ, c ≠ dom → ∀ v₁ v₂ : V, C v₁ = c → C v₂ = c → v₁ = v₂) ∧
      ∃ v₁ v₂ : V, v₁ ≠ v₂ ∧ C v₁ = dom ∧ C v₂ = dom := by
  obtain ⟨d, hd₁, hd₂⟩ := hC
  exact ⟨d, ⟨hd₁, hd₂⟩, fun d' ⟨hd'₁, _⟩ ↦ dominant_unique hd'₁ hd₂⟩

/-- Invariance of `Combinatorics.IsMinimalColoring` under post-composition with an injective map. -/
theorem isMinimalColoring_comp_injective_iff {C : V → κ} {f : κ → κ'}
    (hf : Function.Injective f) : IsMinimalColoring (f ∘ C) ↔ IsMinimalColoring C := by
  refine ⟨fun ⟨dom', huniq, v₁, v₂, hne, hv₁, hv₂⟩ ↦ ?_,
    fun ⟨dom, huniq, v₁, v₂, hne, hv₁, hv₂⟩ ↦ ?_⟩
  · refine ⟨C v₁, fun c hc x₁ x₂ hx₁ hx₂ ↦ ?_, v₁, v₂, hne, rfl, ?_⟩
    · have hfc : f c ≠ dom' := fun hfc ↦ hc (hf (hfc.trans hv₁.symm))
      exact huniq (f c) hfc x₁ x₂ (congrArg f hx₁) (congrArg f hx₂)
    · exact hf (hv₂.trans hv₁.symm)
  · refine ⟨f dom, fun c' hc' x₁ x₂ hx₁ hx₂ ↦ ?_, v₁, v₂, hne,
      congrArg f hv₁, congrArg f hv₂⟩
    have hcx : C x₁ = C x₂ := hf (hx₁.trans hx₂.symm)
    have hne_dom : C x₁ ≠ dom := fun h ↦ hc' (hx₁.symm.trans (congrArg f h))
    exact huniq (C x₁) hne_dom x₁ x₂ rfl hcx.symm

/-- Equivalence invariance of `Combinatorics.IsMinimalColoring` under reindexing the palette. -/
theorem isMinimalColoring_comp_equiv (e : κ ≃ κ') {C : V → κ} :
    IsMinimalColoring (e ∘ C) ↔ IsMinimalColoring C :=
  isMinimalColoring_comp_injective_iff e.injective

/-- Equivalence invariance of `Combinatorics.IsMinimalColoring` under reindexing the domain. -/
theorem isMinimalColoring_comp_equiv_left (e : V' ≃ V) {C : V → κ} :
    IsMinimalColoring (C ∘ e) ↔ IsMinimalColoring C := by
  refine ⟨fun ⟨dom, huniq, v₁, v₂, hne, hv₁, hv₂⟩ ↦ ?_,
    fun ⟨dom, huniq, v₁, v₂, hne, hv₁, hv₂⟩ ↦ ?_⟩
  · refine ⟨dom, fun c hc x₁ x₂ hx₁ hx₂ ↦ ?_, e v₁, e v₂, e.injective.ne hne, hv₁, hv₂⟩
    have := huniq c hc (e.symm x₁) (e.symm x₂) (by simpa using hx₁) (by simpa using hx₂)
    exact e.symm.injective this
  · refine ⟨dom, fun c hc x₁ x₂ hx₁ hx₂ ↦ e.injective (huniq c hc (e x₁) (e x₂) hx₁ hx₂),
      e.symm v₁, e.symm v₂, e.symm.injective.ne hne, by simpa using hv₁, by simpa using hv₂⟩

end RainbowFreeAndMinimal

/-! ### 2. Coordinate-layer slicing, pillar lines, and coordinate permutations -/

namespace Line

section CoordinateLayers

variable {α ι ι' κ : Type*}

/-- Embed a combinatorial line `l : Line α (Fin n)` into the `i`-th slice of coordinate `t` in
`Fin (n + 1) → α`. -/
def insertNth {n : ℕ} (t : Fin (n + 1)) (i : α) (l : Line α (Fin n)) :
    Line α (Fin (n + 1)) where
  idxFun := Fin.insertNth t (some i) l.idxFun
  proper :=
    let ⟨j, hj⟩ := l.proper
    ⟨t.succAbove j, by simp [hj]⟩

/-- Evaluating `Combinatorics.Line.insertNth t i l` at `x : α` yields `Fin.insertNth t i (l x)`. -/
@[simp] theorem insertNth_apply {n : ℕ} (t : Fin (n + 1)) (i : α) (l : Line α (Fin n))
    (x : α) : l.insertNth t i x = Fin.insertNth t i (l x) := by
  ext k
  cases k using Fin.succAboveCases t with
  | x => simp [insertNth]
  | p j => simp [insertNth]

/-- `l.insertNth t i` is rainbow under `C` if and only if `l` is rainbow on the `i`-th `t`-layer
of `C`. -/
theorem isRainbow_insertNth {n : ℕ} (t : Fin (n + 1)) (i : α) (l : Line α (Fin n))
    (C : (Fin (n + 1) → α) → κ) :
    (l.insertNth t i).IsRainbow C ↔ l.IsRainbow (fun v : Fin n → α ↦ C (Fin.insertNth t i v)) := by
  simp [isRainbow_iff, insertNth_apply]

/-- The pillar combinatorial line through `v : Fin n → α` along coordinate `t : Fin (n + 1)`,
varying at `t` and constant equal to `v` at all other coordinates. -/
def pillar {n : ℕ} (t : Fin (n + 1)) (v : Fin n → α) : Line α (Fin (n + 1)) where
  idxFun := Fin.insertNth t none (some ∘ v)
  proper := ⟨t, by simp⟩

/-- Evaluating `Combinatorics.Line.pillar t v` at `x : α` yields `Fin.insertNth t x v`. -/
@[simp] theorem pillar_apply {n : ℕ} (t : Fin (n + 1)) (v : Fin n → α) (x : α) :
    pillar t v x = Fin.insertNth t x v := by
  ext k
  cases k using Fin.succAboveCases t with
  | x => simp [pillar]
  | p j => simp [pillar]

/-- Characterization of rainbow pillar lines. -/
theorem isRainbow_pillar {n : ℕ} (t : Fin (n + 1)) (v : Fin n → α)
    (C : (Fin (n + 1) → α) → κ) :
    (pillar t v).IsRainbow C ↔ Function.Injective (fun x : α ↦ C (Fin.insertNth t x v)) := by
  simp [isRainbow_iff, pillar_apply]

/-- If a combinatorial line `l : Line α ι` takes two distinct values at coordinate `t`, then `t` is
a wildcard coordinate of `l`. -/
theorem idxFun_eq_none_of_apply_coord_ne {l : Line α ι} {t : ι} {x₁ x₂ : α}
    (hne : l x₁ t ≠ l x₂ t) : l.idxFun t = none := by
  cases ht : l.idxFun t with
  | none => rfl
  | some a =>
    exfalso
    apply hne
    simp [Line.coe_apply, ht]

/-- If a combinatorial line `l : Line α ι` takes two distinct values at coordinate `t`, then
`l h t = h` for every `h : α`. -/
theorem apply_coord_eq_of_ne {l : Line α ι} {t : ι} {x₁ x₂ : α}
    (hne : l x₁ t ≠ l x₂ t) (h : α) : l h t = h :=
  l.apply_none h t (idxFun_eq_none_of_apply_coord_ne hne)

/-- If a combinatorial line `l : Line α (Fin (n + 1))` meets two distinct `t`-layers
(`(l x₁) t ≠ (l x₂) t`), then `l.idxFun t = none` and every point `l h` (`h : α`) lies in the
`h`-th `t`-layer as `Fin.insertNth t h (Fin.removeNth t (l h))` (in particular `(l h) t = h`). -/
theorem exists_apply_coord_eq_of_ne {n : ℕ} (l : Line α (Fin (n + 1))) {t : Fin (n + 1)}
    {x₁ x₂ : α} (hne : l x₁ t ≠ l x₂ t) :
    l.idxFun t = none ∧ ∀ h : α, l h = Fin.insertNth t h (Fin.removeNth t (l h)) := by
  have ht : l.idxFun t = none := idxFun_eq_none_of_apply_coord_ne hne
  refine ⟨ht, fun h ↦ ?_⟩
  have hcoord : l h t = h := l.apply_none h t ht
  have hself := Fin.insertNth_self_removeNth t (l h)
  rw [hcoord] at hself
  exact hself.symm

/-- Reindex the coordinate type of a combinatorial line along an equivalence `e : ι ≃ ι'`. -/
def reindexCoord (e : ι ≃ ι') (l : Line α ι) : Line α ι' where
  idxFun := l.idxFun ∘ e.symm
  proper :=
    let ⟨i, hi⟩ := l.proper
    ⟨e i, by simp [hi]⟩

/-- Evaluating `Combinatorics.Line.reindexCoord e l` at `x : α` yields `l x ∘ e.symm`. -/
@[simp] theorem reindexCoord_apply (e : ι ≃ ι') (l : Line α ι) (x : α) :
    l.reindexCoord e x = l x ∘ e.symm := rfl

/-- Reindexing by `Equiv.refl ι` fixes every line. -/
@[simp] theorem reindexCoord_refl (l : Line α ι) :
    l.reindexCoord (Equiv.refl ι) = l := rfl

/-- Composition law for `Combinatorics.Line.reindexCoord`. -/
theorem reindexCoord_comp {ι'' : Type*} (e₁ : ι ≃ ι') (e₂ : ι' ≃ ι'') (l : Line α ι) :
    (l.reindexCoord e₁).reindexCoord e₂ = l.reindexCoord (e₁.trans e₂) := rfl

/-- Canceling `Combinatorics.Line.reindexCoord` with its inverse equivalence. -/
@[simp] theorem reindexCoord_symm_apply (e : ι ≃ ι') (l : Line α ι) :
    (l.reindexCoord e).reindexCoord e.symm = l := by
  ext i
  simp [reindexCoord]

/-- Canceling `Combinatorics.Line.reindexCoord` with `e` on the outside and `e.symm` inside. -/
@[simp] theorem reindexCoord_apply_symm (e : ι ≃ ι') (l : Line α ι') :
    (l.reindexCoord e.symm).reindexCoord e = l := by
  ext i
  simp [reindexCoord]

/-- Equivalence between `Line α ι` and `Line α ι'` induced by a coordinate equivalence `e : ι ≃ ι'`.
-/
def reindexCoordEquiv (α : Type*) {ι ι' : Type*} (e : ι ≃ ι') : Line α ι ≃ Line α ι' where
  toFun := reindexCoord e
  invFun := reindexCoord e.symm
  left_inv := reindexCoord_symm_apply e
  right_inv := reindexCoord_apply_symm e

@[simp] theorem reindexCoordEquiv_apply (e : ι ≃ ι') (l : Line α ι) :
    reindexCoordEquiv α e l = l.reindexCoord e := rfl

@[simp] theorem reindexCoordEquiv_symm_apply (e : ι ≃ ι') (l : Line α ι') :
    (reindexCoordEquiv α e).symm l = l.reindexCoord e.symm := rfl

/-- Rainbow lines are preserved under coordinate reindexing along `Equiv.piCongrLeft`. -/
theorem isRainbow_comp_piCongrLeft (e : ι ≃ ι') (C : (ι' → α) → κ) (l : Line α ι) :
    l.IsRainbow (C ∘ Equiv.piCongrLeft (fun _ : ι' ↦ α) e) ↔ (l.reindexCoord e).IsRainbow C := by
  have heq : ∀ x : α, Equiv.piCongrLeft (fun _ : ι' ↦ α) e (l x) = l.reindexCoord e x := by
    intro x
    ext j
    conv_lhs => rw [← e.apply_symm_apply j]
    rw [Equiv.piCongrLeft_apply_apply]
    rfl
  simp [isRainbow_iff, heq]

end CoordinateLayers

end Line

section SliceAndReindex

variable {α ι ι' κ : Type*}

/-- Every `t`-layer slice `v ↦ C (Fin.insertNth t i v)` of a rainbow-free coloring
`C : (Fin (n + 1) → α) → κ` is rainbow-free on `Fin n → α`. -/
theorem IsRainbowFree.sliceLayer {n : ℕ} {C : (Fin (n + 1) → α) → κ} (hC : IsRainbowFree C)
    (t : Fin (n + 1)) (i : α) :
    IsRainbowFree (fun v : Fin n → α ↦ C (Fin.insertNth t i v)) := by
  intro l hl
  exact hC (l.insertNth t i) ((Line.isRainbow_insertNth t i l C).mpr hl)

/-- Rainbow-free colorings are invariant under coordinate reindexing along `Equiv.piCongrLeft`. -/
theorem isRainbowFree_comp_piCongrLeft (e : ι ≃ ι') (C : (ι' → α) → κ) :
    IsRainbowFree (C ∘ Equiv.piCongrLeft (fun _ : ι' ↦ α) e) ↔ IsRainbowFree C := by
  refine ⟨fun h l' hl' ↦ h (l'.reindexCoord e.symm) ?_, fun h l hl ↦ h (l.reindexCoord e) ?_⟩
  · rw [← Line.reindexCoord_apply_symm e l'] at hl'
    exact (Line.isRainbow_comp_piCongrLeft e C (l'.reindexCoord e.symm)).mpr hl'
  · exact (Line.isRainbow_comp_piCongrLeft e C l).mp hl

end SliceAndReindex

/-! ### 3. Exact anti-Hales--Jewett predicate, numbers, bounds, and witnesses -/

section AntiHalesJewett

/-- `IsAntiHalesJewett k n r` holds if every surjective `r`-coloring `C : (Fin n → Fin k) → Fin r`
admits a rainbow combinatorial line. -/
def IsAntiHalesJewett (k n r : ℕ) : Prop :=
  ∀ C : (Fin n → Fin k) → Fin r, Function.Surjective C →
    ∃ l : Line (Fin k) (Fin n), l.IsRainbow C

/-- Definitional equality for `Combinatorics.IsAntiHalesJewett`. -/
theorem isAntiHalesJewett_def (k n r : ℕ) :
    IsAntiHalesJewett k n r =
      ∀ C : (Fin n → Fin k) → Fin r, Function.Surjective C →
        ∃ l : Line (Fin k) (Fin n), l.IsRainbow C := rfl

/-- Unfolding equivalence for `Combinatorics.IsAntiHalesJewett`. -/
@[simp, grind =] theorem isAntiHalesJewett_iff {k n r : ℕ} :
    IsAntiHalesJewett k n r ↔
      ∀ C : (Fin n → Fin k) → Fin r, Function.Surjective C →
        ∃ l : Line (Fin k) (Fin n), l.IsRainbow C := Iff.rfl

/-- Negation characterization of `Combinatorics.IsAntiHalesJewett`. -/
theorem not_isAntiHalesJewett_iff {k n r : ℕ} :
    ¬ IsAntiHalesJewett k n r ↔
      ∃ C : (Fin n → Fin k) → Fin r, Function.Surjective C ∧ IsRainbowFree C := by
  rw [isAntiHalesJewett_iff]
  push Not
  rfl

/-- Equivalent formulation of `Combinatorics.IsAntiHalesJewett` on `{1, ..., k}^n` via
`Nat.finEquivIccOne k` (generalizing `1 ≤ k` to include `k = 0`). -/
theorem isAntiHalesJewett_iff_iccOne {k n r : ℕ} :
    IsAntiHalesJewett k n r ↔
      ∀ C : (Fin n → {x : ℕ // 1 ≤ x ∧ x ≤ k}) → Fin r, Function.Surjective C →
        ∃ l : Line {x : ℕ // 1 ≤ x ∧ x ≤ k} (Fin n), l.IsRainbow C := by
  let e : (Fin n → Fin k) ≃ (Fin n → {x : ℕ // 1 ≤ x ∧ x ≤ k}) :=
    Equiv.piCongrRight (fun _ ↦ Nat.finEquivIccOne k)
  refine ⟨fun h C hC ↦ ?_, fun h C hC ↦ ?_⟩
  · obtain ⟨l, hl⟩ := h (C ∘ e) (hC.comp e.surjective)
    exact ⟨l.map (Nat.finEquivIccOne k),
      (Line.isRainbow_map_equiv (Nat.finEquivIccOne k)).mpr hl⟩
  · obtain ⟨l, hl⟩ := h (C ∘ e.symm) (hC.comp e.symm.surjective)
    have heq :
        (fun v : Fin n → Fin k ↦ C (e.symm (Nat.finEquivIccOne k ∘ v))) = C :=
      funext fun v ↦ congrArg C (e.symm_apply_apply v)
    refine ⟨l.map (Nat.finEquivIccOne k).symm, ?_⟩
    rw [Line.isRainbow_map_equiv (Nat.finEquivIccOne k).symm]
    simpa [Function.comp_def] using heq ▸ hl

/-- Every `IsAntiHalesJewett k n r` hypothesis forces a rainbow line for any coloring
`C : (Fin n → Fin k) → κ` whose image has cardinality `r`. -/
theorem IsAntiHalesJewett.exists_isRainbow_of_range_card {k n r : ℕ} {κ : Type*} [DecidableEq κ]
    (h : IsAntiHalesJewett k n r) {C : (Fin n → Fin k) → κ}
    (hcard : (Finset.univ.image C).card = r) :
    ∃ l : Line (Fin k) (Fin n), l.IsRainbow C := by
  let img : Finset κ := Finset.univ.image C
  let equiv : img ≃ Fin r := Fintype.equivFinOfCardEq (by simpa [img] using hcard)
  let C' : (Fin n → Fin k) → Fin r :=
    fun v ↦ equiv ⟨C v, Finset.mem_image_of_mem C (Finset.mem_univ v)⟩
  have hsurj : Function.Surjective C' := by
    intro y
    obtain ⟨v, _, hv⟩ := Finset.mem_image.mp (equiv.symm y).property
    refine ⟨v, ?_⟩
    have hsub : (⟨C v, Finset.mem_image_of_mem C (Finset.mem_univ v)⟩ : img) = equiv.symm y :=
      Subtype.ext hv
    simp [C', hsub]
  obtain ⟨l, hl⟩ := h C' hsurj
  refine ⟨l, fun x₁ x₂ heq ↦ hl ?_⟩
  simp [C', heq]

/-- Universe-polymorphic characterization of `Combinatorics.IsAntiHalesJewett` via arbitrary-palette
colorings whose color image has cardinality `r`. -/
theorem isAntiHalesJewett_iff_forall_range_card.{u} {k n r : ℕ} :
    IsAntiHalesJewett k n r ↔
      ∀ {κ : Type u} [DecidableEq κ] (C : (Fin n → Fin k) → κ),
        (Finset.univ.image C).card = r → ∃ l : Line (Fin k) (Fin n), l.IsRainbow C := by
  refine ⟨fun h _ _ C hcard ↦ h.exists_isRainbow_of_range_card hcard, fun h C hC ↦ ?_⟩
  have himg : Finset.univ.image (ULift.up.{u} ∘ C) = Finset.univ := by
    refine Finset.eq_univ_of_forall fun ⟨y⟩ ↦ ?_
    obtain ⟨v, hv⟩ := hC y
    exact Finset.mem_image.mpr ⟨v, Finset.mem_univ v, by simp [hv]⟩
  obtain ⟨l, hl⟩ := h (ULift.up.{u} ∘ C) (by simp [himg])
  exact ⟨l, hl.of_comp ULift.up⟩

/-- Upward monotonicity of `Combinatorics.IsAntiHalesJewett` in the number of colors for
`1 ≤ r ≤ r'`. -/
theorem IsAntiHalesJewett.mono_colors {k n r r' : ℕ} (hr : 1 ≤ r) (hrr' : r ≤ r')
    (h : IsAntiHalesJewett k n r) : IsAntiHalesJewett k n r' := by
  intro C hC
  let q : Fin r' → Fin r := fun y ↦ if hy : y.val < r then ⟨y.val, hy⟩ else ⟨0, hr⟩
  have hq : Function.Surjective q := fun y ↦
    ⟨⟨y.val, lt_of_lt_of_le y.isLt hrr'⟩, by simp [q]⟩
  obtain ⟨l, hl⟩ := h (q ∘ C) (hq.comp hC)
  exact ⟨l, hl.of_comp q⟩

/-- Every surjective `k ^ n`-coloring of `Fin n → Fin k` (`1 ≤ n`) is injective and therefore
admits a rainbow combinatorial line (generalizing `1 ≤ k` to include `k = 0`). -/
theorem isAntiHalesJewett_pow {k n : ℕ} (hn : 1 ≤ n) : IsAntiHalesJewett k n (k ^ n) := by
  intro C hC
  have hinj : Function.Injective C := by
    apply (Fintype.bijective_iff_surjective_and_card C).mpr ⟨hC, ?_⟩ |>.1
    simp
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact not_isRainbowFree_iff.mp (not_isRainbowFree_of_injective hinj)

/-- When `k ^ n < r`, no surjective coloring `(Fin n → Fin k) → Fin r` exists, so
`Combinatorics.IsAntiHalesJewett k n r` holds vacuously. -/
theorem isAntiHalesJewett_of_pow_lt {k n r : ℕ} (hr : k ^ n < r) : IsAntiHalesJewett k n r := by
  intro C hC
  have hle : r ≤ k ^ n := by
    simpa [Fintype.card_fun] using Fintype.card_le_of_surjective C hC
  omega

/-- The *anti-Hales--Jewett number* `ah(k, n)`, defined as the least `r ≥ 1` such that every
surjective `r`-coloring of `Fin n → Fin k` admits a rainbow combinatorial line. -/
noncomputable def antiHalesJewett (k n : ℕ) : ℕ :=
  sInf {r : ℕ | 1 ≤ r ∧ IsAntiHalesJewett k n r}

/-- Definitional equality for `Combinatorics.antiHalesJewett`. -/
theorem antiHalesJewett_def (k n : ℕ) :
    antiHalesJewett k n = sInf {r : ℕ | 1 ≤ r ∧ IsAntiHalesJewett k n r} := rfl

/-- Nonemptiness of the set of positive `r` satisfying `Combinatorics.IsAntiHalesJewett k n r`. -/
theorem nonempty_setOf_isAntiHalesJewett (k n : ℕ) :
    {r : ℕ | 1 ≤ r ∧ IsAntiHalesJewett k n r}.Nonempty :=
  ⟨k ^ n + 1, Nat.succ_pos _, isAntiHalesJewett_of_pow_lt (Nat.lt_succ_self _)⟩

/-- Lower bound `1 ≤ Combinatorics.antiHalesJewett k n` (generalizing `1 ≤ k, 1 ≤ n`). -/
theorem one_le_antiHalesJewett (k n : ℕ) : 1 ≤ antiHalesJewett k n :=
  (Nat.sInf_mem (nonempty_setOf_isAntiHalesJewett k n)).1

/-- Attainment of `Combinatorics.antiHalesJewett`: `IsAntiHalesJewett k n (antiHalesJewett k n)`
holds for all `k, n : ℕ` (generalizing `1 ≤ k, 1 ≤ n`). -/
theorem isAntiHalesJewett_antiHalesJewett (k n : ℕ) :
    IsAntiHalesJewett k n (antiHalesJewett k n) :=
  (Nat.sInf_mem (nonempty_setOf_isAntiHalesJewett k n)).2

/-- Every `r ≥ 1` satisfying `Combinatorics.IsAntiHalesJewett k n r` upper-bounds
`Combinatorics.antiHalesJewett k n`. -/
theorem antiHalesJewett_le {k n r : ℕ} (hr : 1 ≤ r) (h : IsAntiHalesJewett k n r) :
    antiHalesJewett k n ≤ r :=
  Nat.sInf_le ⟨hr, h⟩

/-- Threshold equivalence for `Combinatorics.antiHalesJewett` whenever `1 ≤ r` (generalizing
`1 ≤ k, 1 ≤ n`). -/
@[simp, grind =] theorem antiHalesJewett_le_iff {k n r : ℕ} (hr : 1 ≤ r) :
    antiHalesJewett k n ≤ r ↔ IsAntiHalesJewett k n r :=
  ⟨fun h ↦ (isAntiHalesJewett_antiHalesJewett k n).mono_colors (one_le_antiHalesJewett k n) h,
    antiHalesJewett_le hr⟩

/-- Strict lower-bound characterization for `Combinatorics.antiHalesJewett` whenever `1 ≤ r`
(generalizing `1 ≤ k, 1 ≤ n`). -/
theorem lt_antiHalesJewett_iff {k n r : ℕ} (hr : 1 ≤ r) :
    r < antiHalesJewett k n ↔ ¬ IsAntiHalesJewett k n r := by
  rw [← not_le, antiHalesJewett_le_iff hr]

/-- Universal upper bound `Combinatorics.antiHalesJewett k n ≤ k ^ n` whenever `1 ≤ k` and `1 ≤ n`.
-/
theorem antiHalesJewett_le_pow {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    antiHalesJewett k n ≤ k ^ n :=
  antiHalesJewett_le (Nat.one_le_pow n k hk) (isAntiHalesJewett_pow hn)

/-- Exact pinning lemma: an upper bound `antiHalesJewett k n ≤ r + 1` together with a rainbow-free
surjective `r`-coloring (`1 ≤ r`) forces `antiHalesJewett k n = r + 1`. -/
theorem antiHalesJewett_eq_of_le_of_not_isAntiHalesJewett {k n r : ℕ} (hr : 1 ≤ r)
    (hle : antiHalesJewett k n ≤ r + 1) (hnot : ¬ IsAntiHalesJewett k n r) :
    antiHalesJewett k n = r + 1 := by
  have hlt : r < antiHalesJewett k n := (lt_antiHalesJewett_iff hr).mpr hnot
  omega

/-- Exact evaluation `ah(1, n) = 1` for every `1 ≤ n`. -/
theorem antiHalesJewett_one_left {n : ℕ} (hn : 1 ≤ n) : antiHalesJewett 1 n = 1 := by
  have hle : antiHalesJewett 1 n ≤ 1 := by simpa using antiHalesJewett_le_pow le_rfl hn
  have hge : 1 ≤ antiHalesJewett 1 n := one_le_antiHalesJewett 1 n
  omega

/-- Exact evaluation `ah(k, 1) = k` for every `1 ≤ k`. -/
theorem antiHalesJewett_one_right {k : ℕ} (hk : 1 ≤ k) : antiHalesJewett k 1 = k := by
  apply le_antisymm
  · simpa using antiHalesJewett_le_pow hk le_rfl
  · rcases eq_or_lt_of_le hk with rfl | hk2
    · exact one_le_antiHalesJewett 1 1
    · suffices hnot : ¬ IsAntiHalesJewett k 1 (k - 1) from
        by have hlt := (lt_antiHalesJewett_iff (by omega : 1 ≤ k - 1)).mpr hnot; omega
      rw [not_isAntiHalesJewett_iff]
      let f : Fin k → Fin (k - 1) := fun i ↦ ⟨min i.val (k - 2), by omega⟩
      refine ⟨fun v ↦ f (v 0), fun y ↦ ⟨fun _ ↦ ⟨y.val, by omega⟩, ?_⟩, fun l hl ↦ ?_⟩
      · ext; simp [f, show y.val ≤ k - 2 by omega]
      · have h0 : l.idxFun 0 = none := by
          obtain ⟨j, hj⟩ := l.proper
          rwa [Subsingleton.elim j 0] at hj
        have h12 : (⟨k - 2, by omega⟩ : Fin k) ≠ ⟨k - 1, by omega⟩ :=
          Fin.ne_of_val_ne (by dsimp; omega)
        exact h12 (hl (by simp [f, h0]; omega))

/-- Universal lower bound `k ≤ Combinatorics.antiHalesJewett k n` whenever `1 ≤ n` (generalizing
`1 ≤ k` to include `k = 0`). -/
theorem le_antiHalesJewett {k n : ℕ} (hn : 1 ≤ n) : k ≤ antiHalesJewett k n := by
  rcases Nat.lt_trichotomy k 1 with hk0 | rfl | hk2
  · obtain rfl : k = 0 := by omega
    exact Nat.zero_le _
  · exact one_le_antiHalesJewett 1 n
  · suffices hnot : ¬ IsAntiHalesJewett k n (k - 1) from
      by have hlt := (lt_antiHalesJewett_iff (by omega : 1 ≤ k - 1)).mpr hnot; omega
    rw [not_isAntiHalesJewett_iff]
    let f : Fin k → Fin (k - 1) := fun i ↦ ⟨min i.val (k - 2), by omega⟩
    let i₀ : Fin n := ⟨0, hn⟩
    refine ⟨fun v ↦ f (v i₀), fun y ↦ ⟨fun _ ↦ ⟨y.val, by omega⟩, ?_⟩, fun l hl ↦ ?_⟩
    · ext; simp [f, show y.val ≤ k - 2 by omega]
    · cases hi : l.idxFun i₀ with
      | some a =>
        have h01 : (⟨0, by omega⟩ : Fin k) ≠ ⟨1, by omega⟩ :=
          Fin.ne_of_val_ne (by dsimp; omega)
        exact h01 (hl (by simp [hi]))
      | none =>
        have h12 : (⟨k - 2, by omega⟩ : Fin k) ≠ ⟨k - 1, by omega⟩ :=
          Fin.ne_of_val_ne (by dsimp; omega)
        exact h12 (hl (by simp [f, hi]; omega))

end AntiHalesJewett

/-! ### 4. Hales--Jewett dimension monotonicity and small-hypercube benchmarks -/

namespace Line

/-- Monotonicity of the Hales--Jewett threshold in the dimension `N`: for `1 ≤ k` and any `r : ℕ`,
there exists `N₀ : ℕ` such that for all `N ≥ N₀`, every `r`-coloring of `Fin N → Fin k` admits a
monochromatic combinatorial line. -/
theorem exists_fin_mono_line_ge (k r : ℕ) (hk : 1 ≤ k) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ C : (Fin N → Fin k) → Fin r,
      ∃ l : Line (Fin k) (Fin N), l.IsMono C := by
  obtain ⟨N₀, hN₀⟩ := exists_fin_mono_line (Fin k) (Fin r)
  refine ⟨N₀, fun N hN C ↦ ?_⟩
  let a₀ : Fin k := ⟨0, hk⟩
  let extend : (Fin N₀ → Fin k) → (Fin N → Fin k) :=
    fun v i ↦ if hi : i.val < N₀ then v ⟨i.val, hi⟩ else a₀
  obtain ⟨l₀, c, hc⟩ := hN₀ (C ∘ extend)
  let l : Line (Fin k) (Fin N) :=
    { idxFun := fun i ↦ if hi : i.val < N₀ then l₀.idxFun ⟨i.val, hi⟩ else some a₀
      proper :=
        let ⟨j, hj⟩ := l₀.proper
        ⟨Fin.castLE hN j, by simp [hj]⟩ }
  refine ⟨l, c, fun x ↦ ?_⟩
  have hlx : l x = extend (l₀ x) := by
    ext i
    by_cases hi : i.val < N₀ <;> simp [l, extend, hi]
  simpa [hlx] using hc x

end Line

section Benchmarks

private lemma fin2_eq_zero_or_one (x : Fin 2) : x = 0 ∨ x = 1 := by
  rcases x with ⟨_ | _ | n, hn⟩
  · exact Or.inl rfl
  · exact Or.inr rfl
  · omega

private lemma isRainbow_of_apply_ne_fin2 {κ : Type*} {C : (Fin 2 → Fin 2) → κ}
    (l : Line (Fin 2) (Fin 2)) (hne : C (l 0) ≠ C (l 1)) : l.IsRainbow C := by
  intro x₁ x₂ heq
  rcases fin2_eq_zero_or_one x₁ with rfl | rfl <;>
    rcases fin2_eq_zero_or_one x₂ with rfl | rfl
  · rfl
  · exact absurd heq hne
  · exact absurd heq.symm hne
  · rfl

/-- Negative benchmark on `[3]^1`: `2` colors do not guarantee a rainbow line in `[3]^1`. -/
theorem not_isAntiHalesJewett_three_one_two : ¬ IsAntiHalesJewett 3 1 2 := by
  rw [not_isAntiHalesJewett_iff]
  let C : (Fin 1 → Fin 3) → Fin 2 := fun v ↦ if (v 0).val = 0 then 0 else 1
  refine ⟨C, ?_, fun l hl ↦ ?_⟩
  · rintro ⟨_ | _ | m, hm⟩
    · exact ⟨fun _ ↦ 0, by simp [C]⟩
    · exact ⟨fun _ ↦ 1, by simp [C]⟩
    · omega
  · have h0 : l.idxFun 0 = none := by
      obtain ⟨j, hj⟩ := l.proper
      rwa [Subsingleton.elim j 0] at hj
    have h12 : (1 : Fin 3) ≠ 2 := by decide
    exact h12 (hl (by simp [C, h0]))

/-- Positive benchmark on `[3]^1`: `3` colors guarantee a rainbow line in `[3]^1`. -/
theorem isAntiHalesJewett_three_one_three : IsAntiHalesJewett 3 1 3 := by
  simpa using isAntiHalesJewett_pow (k := 3) (n := 1) le_rfl

/-- Negative benchmark on `[2]^2`: `1` color does not guarantee a rainbow line in `[2]^2`. -/
theorem not_isAntiHalesJewett_two_two_one : ¬ IsAntiHalesJewett 2 2 1 := by
  rw [not_isAntiHalesJewett_iff]
  refine ⟨fun _ ↦ 0, fun y ↦ ⟨fun _ ↦ 0, Subsingleton.elim _ y⟩, isRainbowFree_const 0⟩

/-- Positive benchmark on `[2]^2`: `2` colors guarantee a rainbow line in `[2]^2`. -/
theorem isAntiHalesJewett_two_two_two : IsAntiHalesJewett 2 2 2 := by
  intro C hC
  let v00 : Fin 2 → Fin 2 := fun _ ↦ 0
  let flip : Fin 2 := if C v00 = 0 then 1 else 0
  obtain ⟨w, hw⟩ := hC flip
  have hne : C w ≠ C v00 := by
    rw [hw]
    by_cases h0 : C v00 = 0
    · simp [flip, h0]
    · have h1 : C v00 = 1 := by omega
      simp [flip, h1]
  rcases fin2_eq_zero_or_one (w 0) with hw0 | hw0 <;>
    rcases fin2_eq_zero_or_one (w 1) with hw1 | hw1
  · exfalso
    apply hne
    congr 1
    ext i
    rcases fin2_eq_zero_or_one i with rfl | rfl <;> simp [v00, hw0, hw1]
  · let l : Line (Fin 2) (Fin 2) := ⟨fun i ↦ if i = 0 then some 0 else none, ⟨1, rfl⟩⟩
    have hl0 : l 0 = v00 := by
      ext i; rcases fin2_eq_zero_or_one i with rfl | rfl <;> rfl
    have hl1 : l 1 = w := by
      ext i; rcases fin2_eq_zero_or_one i with rfl | rfl <;> simp [l, hw0, hw1]
    exact ⟨l, isRainbow_of_apply_ne_fin2 l (by simpa [hl0, hl1] using hne.symm)⟩
  · let l : Line (Fin 2) (Fin 2) := ⟨fun i ↦ if i = 1 then some 0 else none, ⟨0, rfl⟩⟩
    have hl0 : l 0 = v00 := by
      ext i; rcases fin2_eq_zero_or_one i with rfl | rfl <;> rfl
    have hl1 : l 1 = w := by
      ext i; rcases fin2_eq_zero_or_one i with rfl | rfl <;> simp [l, hw0, hw1]
    exact ⟨l, isRainbow_of_apply_ne_fin2 l (by simpa [hl0, hl1] using hne.symm)⟩
  · let l : Line (Fin 2) (Fin 2) := Line.diagonal (Fin 2) (Fin 2)
    have hl0 : l 0 = v00 := Line.diagonal_apply 0
    have hl1 : l 1 = w := by
      ext i
      rw [show l 1 = fun _ ↦ (1 : Fin 2) from Line.diagonal_apply 1]
      rcases fin2_eq_zero_or_one i with rfl | rfl <;> simp [hw0, hw1]
    exact ⟨l, isRainbow_of_apply_ne_fin2 l (by simpa [hl0, hl1] using hne.symm)⟩

/-- Exact evaluation `ah(2, 2) = 2`. -/
theorem antiHalesJewett_two_two : antiHalesJewett 2 2 = 2 :=
  antiHalesJewett_eq_of_le_of_not_isAntiHalesJewett le_rfl
    ((antiHalesJewett_le_iff (by omega)).mpr isAntiHalesJewett_two_two_two)
    not_isAntiHalesJewett_two_two_one

end Benchmarks

end Combinatorics
