/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.EReal.Operations

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Order.Zorn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# General Abstract Convexity, Support Maximality, and Zorn Regularity

Coordinate-free foundations for abstract $\mathcal{H}$-convexity and $\mathcal{G}$-concavity of
extended-real functions `f : X → EReal`:

1. **Extended-real domain, properness, epigraph, and hypograph**: `Convex.effectiveDomain`,
   `Convex.IsProper`, `Convex.epigraph`, and `Convex.hypograph`, order-equivalence via epigraph
   and hypograph inclusions valid for all `f, g : X → EReal`, and hypograph/epigraph convexity
   duality on real modules (`Convex.convex_hypograph_iff_convex_epigraph_neg`,
   `Convex.convex_hypograph_coe_iff`, `Convex.convex_epigraph_coe_iff`).
2. **General abstract $\mathcal{H}$-convexity and $\mathcal{G}$-concavity**: `Convex.lowerSupport`,
   `Convex.maxLowerSupport`, `Convex.IsAbstractConvex`, `Convex.IsRegularlyAbstractConvex`,
   `Convex.supportAt`, `Convex.maxSupportAt`, `Convex.IsAbstractSubdiffAt`, together with symmetric
   upper notions (`Convex.upperSupport`, `Convex.minUpperSupport`, `Convex.IsAbstractConcave`,
   `Convex.IsRegularlyAbstractConcave`, `Convex.superSupportAt`, `Convex.minSuperSupportAt`,
   `Convex.IsAbstractSuperdiffAt`) and negation duality (`G = Neg.neg '' H`).
3. **Zorn regularity and maximal concave minorants**:
   `Convex.exists_maxLowerSupport_of_chain_bddAbove` and
   `Convex.isRegularlyAbstractConvex_of_chain_bddAbove`, applied to `Convex.concaveERealSet`
   to show every proper function `f : X → EReal` with `∀ x, f x ≠ ⊤` is regularly
   `concaveERealSet X`-convex with nonempty maximal support at every point of `effectiveDomain f`.
4. **Rational-slope separation witnesses**: `Convex.rationalSlopeLinearSet` (showing
   `x ↦ √2 * |x|` is regularly abstract convex with no maximal support at any `x ≠ 0`) and
   `Convex.rationalSlopeAbsSet` (showing `x ↦ √2 * |x|` is abstract convex yet has empty
   `maxLowerSupport` and is not regularly abstract convex).

## Main declarations

* `Convex.effectiveDomain`, `Convex.IsProper`, `Convex.epigraph`, `Convex.hypograph`,
  `Convex.le_iff_epigraph_subset`, `Convex.le_iff_hypograph_subset`,
  `Convex.convex_hypograph_iff_convex_epigraph_neg`, `Convex.convex_hypograph_coe_iff`.
* `Convex.lowerSupport`, `Convex.maxLowerSupport`, `Convex.IsAbstractConvex`,
  `Convex.IsRegularlyAbstractConvex`, `Convex.supportAt`, `Convex.maxSupportAt`,
  `Convex.IsAbstractSubdiffAt`.
* `Convex.upperSupport`, `Convex.minUpperSupport`, `Convex.IsAbstractConcave`,
  `Convex.IsRegularlyAbstractConcave`, `Convex.superSupportAt`, `Convex.minSuperSupportAt`,
  `Convex.IsAbstractSuperdiffAt`.
* `Convex.upperSupport_neg_image`, `Convex.minUpperSupport_neg_image`,
  `Convex.isAbstractConcave_neg_image_iff`, `Convex.isRegularlyAbstractConcave_neg_image_iff`,
  `Convex.superSupportAt_neg_image`, `Convex.minSuperSupportAt_neg_image`,
  `Convex.isAbstractSuperdiffAt_neg_image_iff`.
* `Convex.exists_maxLowerSupport_of_chain_bddAbove`,
  `Convex.isRegularlyAbstractConvex_of_chain_bddAbove`, `Convex.concaveERealSet`,
  `Convex.exists_maxLowerSupport_concaveERealSet`,
  `Convex.isRegularlyAbstractConvex_concaveERealSet`,
  `Convex.nonempty_maxSupportAt_concaveERealSet`.
* `Convex.rationalSlopeLinearSet`, `Convex.isAbstractConvex_rationalSlopeLinearSet_sqrt_two_abs`,
  `Convex.isRegularlyAbstractConvex_rationalSlopeLinearSet_sqrt_two_abs`,
  `Convex.supportAt_rationalSlopeLinearSet_sqrt_two_abs_eq_empty`,
  `Convex.rationalSlopeAbsSet`, `Convex.isAbstractConvex_rationalSlopeAbsSet_sqrt_two_abs`,
  `Convex.maxLowerSupport_rationalSlopeAbsSet_sqrt_two_abs_eq_empty`,
  `Convex.not_isRegularlyAbstractConvex_rationalSlopeAbsSet_sqrt_two_abs`.

## References

* Valentin V. Gorokhovik, *Regularly abstract convex functions with respect to the set of
  Lipschitz continuous concave functions*, arXiv:2208.01541 (2022) (source licensed under CC BY
  4.0).
-/

@[expose] public section

noncomputable section

open Set

namespace Convex

/-! ### 1. Extended-Real Domain, Properness, Epigraph, and Hypograph -/

section DomainAndGraphs

variable {X : Type*}

/-- The finiteness domain `{x | f x ≠ ⊥ ∧ f x ≠ ⊤}` of an extended-real function
`f : X → EReal`. -/
def effectiveDomain (f : X → EReal) : Set X := {x | f x ≠ ⊥ ∧ f x ≠ ⊤}

/-- Definitional expansion of `Convex.effectiveDomain`. -/
theorem effectiveDomain_def (f : X → EReal) :
    effectiveDomain f = {x | f x ≠ ⊥ ∧ f x ≠ ⊤} := rfl

@[simp, grind =]
theorem mem_effectiveDomain_iff {f : X → EReal} {x : X} :
    x ∈ effectiveDomain f ↔ f x ≠ ⊥ ∧ f x ≠ ⊤ := Iff.rfl

/-- Every real-valued function coerced to `EReal` has full finiteness domain `Set.univ`. -/
@[simp]
theorem effectiveDomain_coe (f : X → ℝ) :
    effectiveDomain (fun x ↦ (f x : EReal)) = Set.univ := by
  ext x; simp

/-- Negation preserves the finiteness domain `effectiveDomain`. -/
@[simp]
theorem effectiveDomain_neg (f : X → EReal) : effectiveDomain (-f) = effectiveDomain f := by
  ext x
  simp only [mem_effectiveDomain_iff, Pi.neg_apply, ne_eq, EReal.neg_eq_bot_iff,
    EReal.neg_eq_top_iff, and_comm]

/-- The finiteness domain of `f + g` is the intersection `effectiveDomain f ∩ effectiveDomain g`,
unconditionally for all `f, g : X → EReal`. -/
@[simp]
theorem effectiveDomain_add (f g : X → EReal) :
    effectiveDomain (f + g) = effectiveDomain f ∩ effectiveDomain g := by
  ext x
  simp only [mem_effectiveDomain_iff, Pi.add_apply, mem_inter_iff]
  constructor
  · rintro ⟨hbot, htop⟩
    rw [EReal.add_ne_bot_iff] at hbot
    rw [EReal.add_ne_top_iff_ne_top₂ hbot.1 hbot.2] at htop
    exact ⟨⟨hbot.1, htop.1⟩, ⟨hbot.2, htop.2⟩⟩
  · rintro ⟨⟨hfb, hft⟩, ⟨hgb, hgt⟩⟩
    exact ⟨EReal.add_ne_bot_iff.2 ⟨hfb, hgb⟩, EReal.add_ne_top hft hgt⟩

/-- Scaling by a nonzero real number preserves `effectiveDomain`. -/
theorem effectiveDomain_smul {c : ℝ} (hc : c ≠ 0) (f : X → EReal) :
    effectiveDomain (fun x ↦ (c : EReal) * f x) = effectiveDomain f := by
  ext x
  simp only [mem_effectiveDomain_iff]
  cases hfx : f x with
  | bot =>
    rcases lt_or_gt_of_ne hc with hc' | hc'
    · simp [EReal.coe_mul_bot_of_neg hc']
    · simp [EReal.coe_mul_bot_of_pos hc']
  | coe r => simp [← EReal.coe_mul]
  | top =>
    rcases lt_or_gt_of_ne hc with hc' | hc'
    · simp [EReal.coe_mul_top_of_neg hc']
    · simp [EReal.coe_mul_top_of_pos hc']

/-- An extended-real function `f : X → EReal` is proper (in the symmetric finite-point sense) if
its finiteness domain `effectiveDomain f` is nonempty. -/
def IsProper (f : X → EReal) : Prop := (effectiveDomain f).Nonempty

/-- Definitional expansion of `Convex.IsProper`. -/
theorem isProper_def (f : X → EReal) : IsProper f ↔ (effectiveDomain f).Nonempty := Iff.rfl

/-- Explicit existential characterization of `Convex.IsProper`. -/
theorem isProper_iff (f : X → EReal) : IsProper f ↔ ∃ x, f x ≠ ⊥ ∧ f x ≠ ⊤ := Iff.rfl

/-- Every real-valued function on a nonempty type, coerced to `EReal`, is proper. -/
theorem isProper_coe [Nonempty X] (f : X → ℝ) : IsProper (fun x ↦ (f x : EReal)) := by
  rw [isProper_def, effectiveDomain_coe]
  exact Set.univ_nonempty

/-- Negation preserves properness of `f : X → EReal`. -/
theorem IsProper.neg {f : X → EReal} (hf : IsProper f) : IsProper (-f) := by
  rwa [isProper_def, effectiveDomain_neg]

/-- Negation equivalence for `Convex.IsProper`. -/
@[simp]
theorem isProper_neg_iff (f : X → EReal) : IsProper (-f) ↔ IsProper f := by
  rw [isProper_def, effectiveDomain_neg, isProper_def]

/-- The real epigraph `{(x, r) : X × ℝ | f x ≤ r}` of `f : X → EReal`. -/
def epigraph (f : X → EReal) : Set (X × ℝ) := {p | f p.1 ≤ (p.2 : EReal)}

/-- Definitional expansion of `Convex.epigraph`. -/
theorem epigraph_def (f : X → EReal) : epigraph f = {p | f p.1 ≤ (p.2 : EReal)} := rfl

@[simp, grind =]
theorem mem_epigraph_iff {f : X → EReal} {p : X × ℝ} :
    p ∈ epigraph f ↔ f p.1 ≤ (p.2 : EReal) := Iff.rfl

/-- The real hypograph `{(x, r) : X × ℝ | r ≤ f x}` of `f : X → EReal`. -/
def hypograph (f : X → EReal) : Set (X × ℝ) := {p | (p.2 : EReal) ≤ f p.1}

/-- Definitional expansion of `Convex.hypograph`. -/
theorem hypograph_def (f : X → EReal) : hypograph f = {p | (p.2 : EReal) ≤ f p.1} := rfl

@[simp, grind =]
theorem mem_hypograph_iff {f : X → EReal} {p : X × ℝ} :
    p ∈ hypograph f ↔ (p.2 : EReal) ≤ f p.1 := Iff.rfl

/-- Pointwise order `f ≤ g` is equivalent to reverse epigraph inclusion `epigraph g ⊆ epigraph f`
for all `f, g : X → EReal`. -/
theorem le_iff_epigraph_subset (f g : X → EReal) : f ≤ g ↔ epigraph g ⊆ epigraph f := by
  refine ⟨fun h p hp ↦ (h p.1).trans hp, fun h x ↦ ?_⟩
  cases hgx : g x with
  | top => exact le_top
  | coe r => exact h ((mem_epigraph_iff (p := (x, r))).2 hgx.le)
  | bot =>
    rw [le_bot_iff, EReal.eq_bot_iff_forall_lt]
    intro r
    have hr : (x, r - 1) ∈ epigraph g := by rw [mem_epigraph_iff, hgx]; exact bot_le
    exact (h hr).trans_lt (EReal.coe_lt_coe_iff.2 (sub_one_lt r))

/-- Pointwise order `f ≤ g` is equivalent to hypograph inclusion `hypograph f ⊆ hypograph g`
for all `f, g : X → EReal`. -/
theorem le_iff_hypograph_subset (f g : X → EReal) : f ≤ g ↔ hypograph f ⊆ hypograph g := by
  refine ⟨fun h p hp ↦ hp.trans (h p.1), fun h x ↦ ?_⟩
  cases hfx : f x with
  | bot => exact bot_le
  | coe r => exact h ((mem_hypograph_iff (p := (x, r))).2 hfx.ge)
  | top =>
    rw [top_le_iff, EReal.eq_top_iff_forall_lt]
    intro r
    have hr : (x, r + 1) ∈ hypograph f := by rw [mem_hypograph_iff, hfx]; exact le_top
    exact (EReal.coe_lt_coe_iff.2 (lt_add_one r)).trans_le (h hr)

end DomainAndGraphs

section EpigraphHypographConvexity

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- Convexity of the hypograph of `f` is equivalent to convexity of the epigraph of `-f`. -/
theorem convex_hypograph_iff_convex_epigraph_neg (f : E → EReal) :
    Convex ℝ (hypograph f) ↔ Convex ℝ (epigraph (-f)) := by
  have hmem (p : E × ℝ) : p ∈ epigraph (-f) ↔ (p.1, -p.2) ∈ hypograph f := by
    simp only [mem_epigraph_iff, mem_hypograph_iff, Pi.neg_apply, EReal.coe_neg]
    exact EReal.neg_le
  have hmem' (p : E × ℝ) : p ∈ hypograph f ↔ (p.1, -p.2) ∈ epigraph (-f) := by
    simp only [mem_epigraph_iff, mem_hypograph_iff, Pi.neg_apply, EReal.coe_neg]
    exact EReal.neg_le_neg_iff.symm
  constructor
  · intro h p hp q hq a b ha hb hab
    rw [hmem] at hp hq ⊢
    convert h hp hq ha hb hab using 1
    ext <;> simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    ring
  · intro h p hp q hq a b ha hb hab
    rw [hmem'] at hp hq ⊢
    convert h hp hq ha hb hab using 1
    ext <;> simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    ring

/-- Convexity of the epigraph of `f` is equivalent to convexity of the hypograph of `-f`. -/
theorem convex_epigraph_iff_convex_hypograph_neg (f : E → EReal) :
    Convex ℝ (epigraph f) ↔ Convex ℝ (hypograph (-f)) := by
  simpa using (convex_hypograph_iff_convex_epigraph_neg (-f)).symm

/-- For a real-valued function `h : E → ℝ`, convexity of the extended-real hypograph of `h` is
equivalent to global concavity `ConcaveOn ℝ Set.univ h`. -/
theorem convex_hypograph_coe_iff (h : E → ℝ) :
    Convex ℝ (hypograph (fun x ↦ (h x : EReal))) ↔ ConcaveOn ℝ Set.univ h := by
  rw [concaveOn_iff_convex_hypograph]
  have heq : hypograph (fun x ↦ (h x : EReal)) = {p : E × ℝ | p.1 ∈ Set.univ ∧ p.2 ≤ h p.1} := by
    ext p; simp
  rw [heq]

/-- For a real-valued function `h : E → ℝ`, convexity of the extended-real epigraph of `h` is
equivalent to global convexity `ConvexOn ℝ Set.univ h`. -/
theorem convex_epigraph_coe_iff (h : E → ℝ) :
    Convex ℝ (epigraph (fun x ↦ (h x : EReal))) ↔ ConvexOn ℝ Set.univ h := by
  rw [convexOn_iff_convex_epigraph]
  have heq : epigraph (fun x ↦ (h x : EReal)) = {p : E × ℝ | p.1 ∈ Set.univ ∧ h p.1 ≤ p.2} := by
    ext p; simp
  rw [heq]

end EpigraphHypographConvexity

/-! ### 2. General Abstract `H`-Convexity and `G`-Concavity -/

section AbstractConvexity

variable {X : Type*}

/-- The set of `H`-minorants (lower supports) of `f` in `H`. -/
def lowerSupport (H : Set (X → EReal)) (f : X → EReal) : Set (X → EReal) := {h ∈ H | h ≤ f}

/-- Definitional expansion of `Convex.lowerSupport`. -/
theorem lowerSupport_def (H : Set (X → EReal)) (f : X → EReal) :
    lowerSupport H f = {h ∈ H | h ≤ f} := rfl

@[simp, grind =]
theorem mem_lowerSupport_iff {H : Set (X → EReal)} {f h : X → EReal} :
    h ∈ lowerSupport H f ↔ h ∈ H ∧ h ≤ f := Iff.rfl

/-- Every element of `lowerSupport H f` lies in `H`. -/
theorem lowerSupport_subset (H : Set (X → EReal)) (f : X → EReal) : lowerSupport H f ⊆ H :=
  fun _ hh ↦ hh.1

/-- The set of pointwise maximal `H`-minorants of `f`. -/
def maxLowerSupport (H : Set (X → EReal)) (f : X → EReal) : Set (X → EReal) :=
  {h ∈ lowerSupport H f | ∀ h' ∈ lowerSupport H f, h ≤ h' → h' = h}

/-- Definitional expansion of `Convex.maxLowerSupport`. -/
theorem maxLowerSupport_def (H : Set (X → EReal)) (f : X → EReal) :
    maxLowerSupport H f = {h ∈ lowerSupport H f | ∀ h' ∈ lowerSupport H f, h ≤ h' → h' = h} := rfl

@[simp, grind =]
theorem mem_maxLowerSupport_iff {H : Set (X → EReal)} {f h : X → EReal} :
    h ∈ maxLowerSupport H f ↔ h ∈ lowerSupport H f ∧ ∀ h' ∈ lowerSupport H f, h ≤ h' → h' = h :=
  Iff.rfl

/-- Every maximal lower support belongs to `lowerSupport H f`. -/
theorem maxLowerSupport_subset (H : Set (X → EReal)) (f : X → EReal) :
    maxLowerSupport H f ⊆ lowerSupport H f := fun _ hh ↦ hh.1

/-- `f` is abstractly `H`-convex if it has at least one `H`-minorant and equals the pointwise
supremum of its `H`-minorants. -/
def IsAbstractConvex (H : Set (X → EReal)) (f : X → EReal) : Prop :=
  (lowerSupport H f).Nonempty ∧ ∀ x, f x = ⨆ h ∈ lowerSupport H f, h x

/-- Definitional expansion of `Convex.IsAbstractConvex`. -/
theorem isAbstractConvex_def (H : Set (X → EReal)) (f : X → EReal) :
    IsAbstractConvex H f ↔ (lowerSupport H f).Nonempty ∧ ∀ x, f x = ⨆ h ∈ lowerSupport H f, h x :=
  Iff.rfl

/-- Characterization of `Convex.IsAbstractConvex`. -/
theorem isAbstractConvex_iff (H : Set (X → EReal)) (f : X → EReal) :
    IsAbstractConvex H f ↔ (lowerSupport H f).Nonempty ∧ ∀ x, f x = ⨆ h ∈ lowerSupport H f, h x :=
  Iff.rfl

/-- `f` is abstractly `H`-convex if and only if `f` is the pointwise supremum of some nonempty
subset `S ⊆ H`. -/
theorem isAbstractConvex_iff_exists_subset (H : Set (X → EReal)) (f : X → EReal) :
    IsAbstractConvex H f ↔ ∃ S ⊆ H, S.Nonempty ∧ ∀ x, f x = ⨆ h ∈ S, h x := by
  constructor
  · intro hf
    exact ⟨lowerSupport H f, lowerSupport_subset H f, hf.1, hf.2⟩
  · rintro ⟨S, hSH, hSne, hf⟩
    have hSsub : S ⊆ lowerSupport H f := fun h hhS ↦
      ⟨hSH hhS, fun x ↦ (hf x).symm ▸ le_biSup (fun g : X → EReal ↦ g x) hhS⟩
    refine ⟨hSne.mono hSsub, fun x ↦ le_antisymm ?_ ?_⟩
    · rw [hf x]
      exact iSup₂_le fun h hhS ↦ le_biSup (fun g : X → EReal ↦ g x) (hSsub hhS)
    · exact iSup₂_le fun h hh ↦ hh.2 x

/-- Every elementary function `h ∈ H` is abstractly `H`-convex. -/
theorem IsAbstractConvex.of_mem {H : Set (X → EReal)} {h : X → EReal} (hh : h ∈ H) :
    IsAbstractConvex H h := by
  refine ⟨⟨h, hh, le_rfl⟩, fun x ↦ le_antisymm ?_ ?_⟩
  · exact le_biSup (fun g : X → EReal ↦ g x) ⟨hh, le_rfl⟩
  · exact iSup₂_le fun g hg ↦ hg.2 x

/-- `f` is regularly abstractly `H`-convex if it has at least one maximal `H`-minorant and equals
the pointwise supremum of its maximal `H`-minorants. -/
def IsRegularlyAbstractConvex (H : Set (X → EReal)) (f : X → EReal) : Prop :=
  (maxLowerSupport H f).Nonempty ∧ ∀ x, f x = ⨆ h ∈ maxLowerSupport H f, h x

/-- Definitional expansion of `Convex.IsRegularlyAbstractConvex`. -/
theorem isRegularlyAbstractConvex_def (H : Set (X → EReal)) (f : X → EReal) :
    IsRegularlyAbstractConvex H f ↔
      (maxLowerSupport H f).Nonempty ∧ ∀ x, f x = ⨆ h ∈ maxLowerSupport H f, h x := Iff.rfl

/-- Characterization of `Convex.IsRegularlyAbstractConvex`. -/
theorem isRegularlyAbstractConvex_iff (H : Set (X → EReal)) (f : X → EReal) :
    IsRegularlyAbstractConvex H f ↔
      (maxLowerSupport H f).Nonempty ∧ ∀ x, f x = ⨆ h ∈ maxLowerSupport H f, h x := Iff.rfl

/-- Every regularly abstractly `H`-convex function is abstractly `H`-convex. -/
theorem IsRegularlyAbstractConvex.isAbstractConvex {H : Set (X → EReal)} {f : X → EReal}
    (hf : IsRegularlyAbstractConvex H f) : IsAbstractConvex H f :=
  (isAbstractConvex_iff_exists_subset H f).2
    ⟨maxLowerSupport H f, (maxLowerSupport_subset H f).trans (lowerSupport_subset H f), hf.1, hf.2⟩

/-- If `f` is abstractly `H`-convex and every `H`-minorant is dominated by a maximal `H`-minorant,
then `f` is regularly abstractly `H`-convex. -/
theorem isRegularlyAbstractConvex_of_forall_le_max {H : Set (X → EReal)} {f : X → EReal}
    (hf : IsAbstractConvex H f)
    (hdom : ∀ h ∈ lowerSupport H f, ∃ hBar ∈ maxLowerSupport H f, h ≤ hBar) :
    IsRegularlyAbstractConvex H f := by
  obtain ⟨h₀, hh₀⟩ := hf.1
  obtain ⟨hBar₀, hhBar₀, _⟩ := hdom h₀ hh₀
  refine ⟨⟨hBar₀, hhBar₀⟩, fun x ↦ le_antisymm ?_ ?_⟩
  · rw [hf.2 x]
    refine iSup₂_le fun h hh ↦ ?_
    obtain ⟨hBar, hhBar, hle⟩ := hdom h hh
    exact (hle x).trans (le_biSup (fun g : X → EReal ↦ g x) hhBar)
  · exact iSup₂_le fun hBar hhBar ↦ hhBar.1.2 x

/-- The set of `H`-supports of `f` at `x`: `H`-minorants `h ≤ f` attaining equality `h x = f x`
with `x ∈ effectiveDomain f`. -/
def supportAt (H : Set (X → EReal)) (f : X → EReal) (x : X) : Set (X → EReal) :=
  {h ∈ lowerSupport H f | x ∈ effectiveDomain f ∧ h x = f x}

/-- Definitional expansion of `Convex.supportAt`. -/
theorem supportAt_def (H : Set (X → EReal)) (f : X → EReal) (x : X) :
    supportAt H f x = {h ∈ lowerSupport H f | x ∈ effectiveDomain f ∧ h x = f x} := rfl

@[simp, grind =]
theorem mem_supportAt_iff {H : Set (X → EReal)} {f : X → EReal} {x : X} {h : X → EReal} :
    h ∈ supportAt H f x ↔ h ∈ lowerSupport H f ∧ x ∈ effectiveDomain f ∧ h x = f x := Iff.rfl

/-- Every support of `f` at `x` is a lower support of `f`. -/
theorem supportAt_subset_lowerSupport (H : Set (X → EReal)) (f : X → EReal) (x : X) :
    supportAt H f x ⊆ lowerSupport H f := fun _ hh ↦ hh.1

/-- Off the finiteness domain `effectiveDomain f`, `supportAt H f x` is empty. -/
theorem supportAt_eq_empty_of_notMem (H : Set (X → EReal)) (f : X → EReal) {x : X}
    (hx : x ∉ effectiveDomain f) : supportAt H f x = ∅ :=
  eq_empty_of_forall_notMem fun _ hh ↦ hx hh.2.1

/-- At `x ∈ effectiveDomain f`, `supportAt H f x` is nonempty if and only if `f x` is the greatest
value attained by `{h x | h ∈ lowerSupport H f}`. -/
theorem supportAt_nonempty_iff_isGreatest (H : Set (X → EReal)) (f : X → EReal) {x : X}
    (hx : x ∈ effectiveDomain f) :
    (supportAt H f x).Nonempty ↔ IsGreatest ((fun h : X → EReal ↦ h x) '' lowerSupport H f) (f x) :=
  by
  constructor
  · rintro ⟨h, hh⟩
    exact ⟨⟨h, hh.1, hh.2.2⟩, by rintro _ ⟨g, hg, rfl⟩; exact hg.2 x⟩
  · rintro ⟨⟨h, hh, hval⟩, _⟩
    exact ⟨h, hh, hx, hval⟩

/-- The set of maximal `H`-supports of `f` at `x`: `maxLowerSupport H f ∩ supportAt H f x`. -/
def maxSupportAt (H : Set (X → EReal)) (f : X → EReal) (x : X) : Set (X → EReal) :=
  maxLowerSupport H f ∩ supportAt H f x

/-- Definitional expansion of `Convex.maxSupportAt`. -/
theorem maxSupportAt_def (H : Set (X → EReal)) (f : X → EReal) (x : X) :
    maxSupportAt H f x = maxLowerSupport H f ∩ supportAt H f x := rfl

@[simp, grind =]
theorem mem_maxSupportAt_iff {H : Set (X → EReal)} {f : X → EReal} {x : X} {h : X → EReal} :
    h ∈ maxSupportAt H f x ↔ h ∈ maxLowerSupport H f ∧ h ∈ supportAt H f x := Iff.rfl

/-- An `H`-support of `f` at `x` is globally maximal among `H`-minorants of `f` if and only if
it is maximal within `supportAt H f x`. -/
theorem maxSupportAt_eq_max_in_supportAt (H : Set (X → EReal)) (f : X → EReal) (x : X) :
    maxSupportAt H f x = {h ∈ supportAt H f x | ∀ h' ∈ supportAt H f x, h ≤ h' → h' = h} := by
  ext h
  simp only [mem_maxSupportAt_iff, mem_maxLowerSupport_iff, mem_supportAt_iff, mem_ofPred_eq]
  constructor
  · rintro ⟨⟨_, hmax⟩, hsup⟩
    exact ⟨hsup, fun h' hh' hle ↦ hmax h' hh'.1 hle⟩
  · rintro ⟨⟨hl, hx, heq⟩, hmax⟩
    refine ⟨⟨hl, fun h' hh' hle ↦ hmax h' ⟨hh', hx, ?_⟩ hle⟩, ⟨hl, hx, heq⟩⟩
    exact le_antisymm (hh'.2 x) (heq ▸ hle x)

/-- `f` is abstractly `H`-subdifferentiable at `x` if `x ∈ effectiveDomain f` and `supportAt H f x`
is nonempty. -/
def IsAbstractSubdiffAt (H : Set (X → EReal)) (f : X → EReal) (x : X) : Prop :=
  x ∈ effectiveDomain f ∧ (supportAt H f x).Nonempty

/-- Definitional expansion of `Convex.IsAbstractSubdiffAt`. -/
theorem isAbstractSubdiffAt_def (H : Set (X → EReal)) (f : X → EReal) (x : X) :
    IsAbstractSubdiffAt H f x ↔ x ∈ effectiveDomain f ∧ (supportAt H f x).Nonempty := Iff.rfl

@[simp, grind =]
theorem isAbstractSubdiffAt_iff (H : Set (X → EReal)) (f : X → EReal) (x : X) :
    IsAbstractSubdiffAt H f x ↔ x ∈ effectiveDomain f ∧ (supportAt H f x).Nonempty := Iff.rfl

/-! ### 3. Symmetric Upper Notions (`G`-Concavity) and Negation Duality -/

/-- The set of `G`-majorants (upper supports) of `f` in `G`. -/
def upperSupport (G : Set (X → EReal)) (f : X → EReal) : Set (X → EReal) := {g ∈ G | f ≤ g}

/-- Definitional expansion of `Convex.upperSupport`. -/
theorem upperSupport_def (G : Set (X → EReal)) (f : X → EReal) :
    upperSupport G f = {g ∈ G | f ≤ g} := rfl

@[simp, grind =]
theorem mem_upperSupport_iff {G : Set (X → EReal)} {f g : X → EReal} :
    g ∈ upperSupport G f ↔ g ∈ G ∧ f ≤ g := Iff.rfl

/-- Every element of `upperSupport G f` lies in `G`. -/
theorem upperSupport_subset (G : Set (X → EReal)) (f : X → EReal) : upperSupport G f ⊆ G :=
  fun _ hg ↦ hg.1

/-- The set of pointwise minimal `G`-majorants of `f`. -/
def minUpperSupport (G : Set (X → EReal)) (f : X → EReal) : Set (X → EReal) :=
  {g ∈ upperSupport G f | ∀ g' ∈ upperSupport G f, g' ≤ g → g' = g}

/-- Definitional expansion of `Convex.minUpperSupport`. -/
theorem minUpperSupport_def (G : Set (X → EReal)) (f : X → EReal) :
    minUpperSupport G f = {g ∈ upperSupport G f | ∀ g' ∈ upperSupport G f, g' ≤ g → g' = g} := rfl

@[simp, grind =]
theorem mem_minUpperSupport_iff {G : Set (X → EReal)} {f g : X → EReal} :
    g ∈ minUpperSupport G f ↔ g ∈ upperSupport G f ∧ ∀ g' ∈ upperSupport G f, g' ≤ g → g' = g :=
  Iff.rfl

/-- Every minimal upper support belongs to `upperSupport G f`. -/
theorem minUpperSupport_subset (G : Set (X → EReal)) (f : X → EReal) :
    minUpperSupport G f ⊆ upperSupport G f := fun _ hg ↦ hg.1

/-- `f` is abstractly `G`-concave if it has at least one `G`-majorant and equals the pointwise
infimum of its `G`-majorants. -/
def IsAbstractConcave (G : Set (X → EReal)) (f : X → EReal) : Prop :=
  (upperSupport G f).Nonempty ∧ ∀ x, f x = ⨅ g ∈ upperSupport G f, g x

/-- Definitional expansion of `Convex.IsAbstractConcave`. -/
theorem isAbstractConcave_def (G : Set (X → EReal)) (f : X → EReal) :
    IsAbstractConcave G f ↔ (upperSupport G f).Nonempty ∧ ∀ x, f x = ⨅ g ∈ upperSupport G f, g x :=
  Iff.rfl

/-- Characterization of `Convex.IsAbstractConcave`. -/
theorem isAbstractConcave_iff (G : Set (X → EReal)) (f : X → EReal) :
    IsAbstractConcave G f ↔ (upperSupport G f).Nonempty ∧ ∀ x, f x = ⨅ g ∈ upperSupport G f, g x :=
  Iff.rfl

/-- `f` is abstractly `G`-concave if and only if `f` is the pointwise infimum of some nonempty
subset `S ⊆ G`. -/
theorem isAbstractConcave_iff_exists_subset (G : Set (X → EReal)) (f : X → EReal) :
    IsAbstractConcave G f ↔ ∃ S ⊆ G, S.Nonempty ∧ ∀ x, f x = ⨅ g ∈ S, g x := by
  constructor
  · intro hf
    exact ⟨upperSupport G f, upperSupport_subset G f, hf.1, hf.2⟩
  · rintro ⟨S, hSG, hSne, hf⟩
    have hSsub : S ⊆ upperSupport G f := fun g hgS ↦
      ⟨hSG hgS, fun x ↦ (hf x).symm ▸ biInf_le (fun k : X → EReal ↦ k x) hgS⟩
    refine ⟨hSne.mono hSsub, fun x ↦ le_antisymm ?_ ?_⟩
    · exact le_iInf₂ fun g hg ↦ hg.2 x
    · rw [hf x]
      exact le_iInf₂ fun g hgS ↦ biInf_le (fun k : X → EReal ↦ k x) (hSsub hgS)

/-- Every elementary function `g ∈ G` is abstractly `G`-concave. -/
theorem IsAbstractConcave.of_mem {G : Set (X → EReal)} {g : X → EReal} (hg : g ∈ G) :
    IsAbstractConcave G g := by
  refine ⟨⟨g, hg, le_rfl⟩, fun x ↦ le_antisymm ?_ ?_⟩
  · exact le_iInf₂ fun k hk ↦ hk.2 x
  · exact biInf_le (fun k : X → EReal ↦ k x) ⟨hg, le_rfl⟩

/-- `f` is regularly abstractly `G`-concave if it has at least one minimal `G`-majorant and equals
the pointwise infimum of its minimal `G`-majorants. -/
def IsRegularlyAbstractConcave (G : Set (X → EReal)) (f : X → EReal) : Prop :=
  (minUpperSupport G f).Nonempty ∧ ∀ x, f x = ⨅ g ∈ minUpperSupport G f, g x

/-- Definitional expansion of `Convex.IsRegularlyAbstractConcave`. -/
theorem isRegularlyAbstractConcave_def (G : Set (X → EReal)) (f : X → EReal) :
    IsRegularlyAbstractConcave G f ↔
      (minUpperSupport G f).Nonempty ∧ ∀ x, f x = ⨅ g ∈ minUpperSupport G f, g x := Iff.rfl

/-- Characterization of `Convex.IsRegularlyAbstractConcave`. -/
theorem isRegularlyAbstractConcave_iff (G : Set (X → EReal)) (f : X → EReal) :
    IsRegularlyAbstractConcave G f ↔
      (minUpperSupport G f).Nonempty ∧ ∀ x, f x = ⨅ g ∈ minUpperSupport G f, g x := Iff.rfl

/-- Every regularly abstractly `G`-concave function is abstractly `G`-concave. -/
theorem IsRegularlyAbstractConcave.isAbstractConcave {G : Set (X → EReal)} {f : X → EReal}
    (hf : IsRegularlyAbstractConcave G f) : IsAbstractConcave G f :=
  (isAbstractConcave_iff_exists_subset G f).2
    ⟨minUpperSupport G f, (minUpperSupport_subset G f).trans (upperSupport_subset G f), hf.1, hf.2⟩

/-- If `f` is abstractly `G`-concave and every `G`-majorant dominates a minimal `G`-majorant,
then `f` is regularly abstractly `G`-concave. -/
theorem isRegularlyAbstractConcave_of_forall_min_le {G : Set (X → EReal)} {f : X → EReal}
    (hf : IsAbstractConcave G f)
    (hdom : ∀ g ∈ upperSupport G f, ∃ gBar ∈ minUpperSupport G f, gBar ≤ g) :
    IsRegularlyAbstractConcave G f := by
  obtain ⟨g₀, hg₀⟩ := hf.1
  obtain ⟨gBar₀, hgBar₀, _⟩ := hdom g₀ hg₀
  refine ⟨⟨gBar₀, hgBar₀⟩, fun x ↦ le_antisymm ?_ ?_⟩
  · exact le_iInf₂ fun gBar hgBar ↦ hgBar.1.2 x
  · rw [hf.2 x]
    refine le_iInf₂ fun g hg ↦ ?_
    obtain ⟨gBar, hgBar, hle⟩ := hdom g hg
    exact (biInf_le (fun k : X → EReal ↦ k x) hgBar).trans (hle x)

/-- The set of `G`-supersupports of `f` at `x`: `G`-majorants `f ≤ g` attaining equality
`g x = f x` with `x ∈ effectiveDomain f`. -/
def superSupportAt (G : Set (X → EReal)) (f : X → EReal) (x : X) : Set (X → EReal) :=
  {g ∈ upperSupport G f | x ∈ effectiveDomain f ∧ g x = f x}

/-- Definitional expansion of `Convex.superSupportAt`. -/
theorem superSupportAt_def (G : Set (X → EReal)) (f : X → EReal) (x : X) :
    superSupportAt G f x = {g ∈ upperSupport G f | x ∈ effectiveDomain f ∧ g x = f x} := rfl

@[simp, grind =]
theorem mem_superSupportAt_iff {G : Set (X → EReal)} {f : X → EReal} {x : X} {g : X → EReal} :
    g ∈ superSupportAt G f x ↔ g ∈ upperSupport G f ∧ x ∈ effectiveDomain f ∧ g x = f x := Iff.rfl

/-- Every supersupport of `f` at `x` is an upper support of `f`. -/
theorem superSupportAt_subset_upperSupport (G : Set (X → EReal)) (f : X → EReal) (x : X) :
    superSupportAt G f x ⊆ upperSupport G f := fun _ hg ↦ hg.1

/-- Off the finiteness domain `effectiveDomain f`, `superSupportAt G f x` is empty. -/
theorem superSupportAt_eq_empty_of_notMem (G : Set (X → EReal)) (f : X → EReal) {x : X}
    (hx : x ∉ effectiveDomain f) : superSupportAt G f x = ∅ :=
  eq_empty_of_forall_notMem fun _ hg ↦ hx hg.2.1

/-- At `x ∈ effectiveDomain f`, `superSupportAt G f x` is nonempty if and only if `f x` is the
least value attained by `{g x | g ∈ upperSupport G f}`. -/
theorem superSupportAt_nonempty_iff_isLeast (G : Set (X → EReal)) (f : X → EReal) {x : X}
    (hx : x ∈ effectiveDomain f) :
    (superSupportAt G f x).Nonempty ↔
      IsLeast ((fun g : X → EReal ↦ g x) '' upperSupport G f) (f x) := by
  constructor
  · rintro ⟨g, hg⟩
    exact ⟨⟨g, hg.1, hg.2.2⟩, by rintro _ ⟨k, hk, rfl⟩; exact hk.2 x⟩
  · rintro ⟨⟨g, hg, gval⟩, _⟩
    exact ⟨g, hg, hx, gval⟩

/-- The set of minimal `G`-supersupports of `f` at `x`:
`minUpperSupport G f ∩ superSupportAt G f x`. -/
def minSuperSupportAt (G : Set (X → EReal)) (f : X → EReal) (x : X) : Set (X → EReal) :=
  minUpperSupport G f ∩ superSupportAt G f x

/-- Definitional expansion of `Convex.minSuperSupportAt`. -/
theorem minSuperSupportAt_def (G : Set (X → EReal)) (f : X → EReal) (x : X) :
    minSuperSupportAt G f x = minUpperSupport G f ∩ superSupportAt G f x := rfl

@[simp, grind =]
theorem mem_minSuperSupportAt_iff {G : Set (X → EReal)} {f : X → EReal} {x : X} {g : X → EReal} :
    g ∈ minSuperSupportAt G f x ↔ g ∈ minUpperSupport G f ∧ g ∈ superSupportAt G f x := Iff.rfl

/-- A `G`-supersupport of `f` at `x` is globally minimal among `G`-majorants of `f` if and only
if it is minimal within `superSupportAt G f x`. -/
theorem minSuperSupportAt_eq_min_in_superSupportAt (G : Set (X → EReal)) (f : X → EReal) (x : X) :
    minSuperSupportAt G f x =
      {g ∈ superSupportAt G f x | ∀ g' ∈ superSupportAt G f x, g' ≤ g → g' = g} := by
  ext g
  simp only [mem_minSuperSupportAt_iff, mem_minUpperSupport_iff, mem_superSupportAt_iff,
    mem_ofPred_eq]
  constructor
  · rintro ⟨⟨_, hmin⟩, hsup⟩
    exact ⟨hsup, fun g' hg' hle ↦ hmin g' hg'.1 hle⟩
  · rintro ⟨⟨hu, hx, heq⟩, hmin⟩
    refine ⟨⟨hu, fun g' hg' hle ↦ hmin g' ⟨hg', hx, ?_⟩ hle⟩, ⟨hu, hx, heq⟩⟩
    exact le_antisymm (heq ▸ hle x) (hg'.2 x)

/-- `f` is abstractly `G`-superdifferentiable at `x` if `x ∈ effectiveDomain f` and
`superSupportAt G f x` is nonempty. -/
def IsAbstractSuperdiffAt (G : Set (X → EReal)) (f : X → EReal) (x : X) : Prop :=
  x ∈ effectiveDomain f ∧ (superSupportAt G f x).Nonempty

/-- Definitional expansion of `Convex.IsAbstractSuperdiffAt`. -/
theorem isAbstractSuperdiffAt_def (G : Set (X → EReal)) (f : X → EReal) (x : X) :
    IsAbstractSuperdiffAt G f x ↔ x ∈ effectiveDomain f ∧ (superSupportAt G f x).Nonempty := Iff.rfl

@[simp, grind =]
theorem isAbstractSuperdiffAt_iff (G : Set (X → EReal)) (f : X → EReal) (x : X) :
    IsAbstractSuperdiffAt G f x ↔ x ∈ effectiveDomain f ∧ (superSupportAt G f x).Nonempty := Iff.rfl

/-! #### Negation Duality -/

private lemma neg_le_neg_fun_iff {a b : X → EReal} : -a ≤ -b ↔ b ≤ a :=
  ⟨fun h x ↦ EReal.neg_le_neg_iff.1 (h x), fun h x ↦ EReal.neg_le_neg_iff.2 (h x)⟩

private lemma le_neg_fun_iff {a b : X → EReal} : a ≤ -b ↔ b ≤ -a :=
  ⟨fun h x ↦ EReal.le_neg.1 (h x), fun h x ↦ EReal.le_neg.2 (h x)⟩

private lemma iInf_neg_eq_neg_iSup {S : Set (X → EReal)} (x : X) :
    (⨅ h ∈ S, (-h) x) = -(⨆ h ∈ S, h x) := by
  refine le_antisymm ?_ ?_
  · rw [EReal.le_neg]
    exact iSup₂_le fun h hh ↦ EReal.le_neg.1 (biInf_le (fun g : X → EReal ↦ (-g) x) hh)
  · exact le_iInf₂ fun h hh ↦ EReal.neg_le_neg_iff.2 (le_biSup (fun g : X → EReal ↦ g x) hh)

/-- Upper supports in `Neg.neg '' H` are precisely negations of lower supports of `-f` in `H`. -/
theorem upperSupport_neg_image (H : Set (X → EReal)) (f : X → EReal) :
    upperSupport (Neg.neg '' H) f = Neg.neg '' lowerSupport H (-f) := by
  ext g
  simp only [mem_upperSupport_iff, mem_image, mem_lowerSupport_iff]
  constructor
  · rintro ⟨⟨h, hhH, rfl⟩, hle⟩
    exact ⟨h, ⟨hhH, le_neg_fun_iff.1 hle⟩, rfl⟩
  · rintro ⟨h, ⟨hhH, hle⟩, rfl⟩
    exact ⟨⟨h, hhH, rfl⟩, le_neg_fun_iff.2 hle⟩

/-- Minimal upper supports in `Neg.neg '' H` are negations of maximal lower supports of `-f`. -/
theorem minUpperSupport_neg_image (H : Set (X → EReal)) (f : X → EReal) :
    minUpperSupport (Neg.neg '' H) f = Neg.neg '' maxLowerSupport H (-f) := by
  ext g
  rw [mem_minUpperSupport_iff, upperSupport_neg_image]
  simp only [mem_image, mem_maxLowerSupport_iff]
  constructor
  · rintro ⟨⟨h, hh, rfl⟩, hmin⟩
    refine ⟨h, ⟨hh, fun h' hh' hle ↦ ?_⟩, rfl⟩
    exact neg_injective (hmin (-h') ⟨h', hh', rfl⟩ (neg_le_neg_fun_iff.2 hle))
  · rintro ⟨h, ⟨hh, hmax⟩, rfl⟩
    refine ⟨⟨h, hh, rfl⟩, ?_⟩
    rintro _ ⟨h', hh', rfl⟩ hle
    rw [hmax h' hh' (neg_le_neg_fun_iff.1 hle)]

/-- Abstract `(Neg.neg '' H)`-concavity of `f` is equivalent to abstract `H`-convexity of `-f`. -/
theorem isAbstractConcave_neg_image_iff (H : Set (X → EReal)) (f : X → EReal) :
    IsAbstractConcave (Neg.neg '' H) f ↔ IsAbstractConvex H (-f) := by
  rw [isAbstractConcave_iff, isAbstractConvex_iff, upperSupport_neg_image, image_nonempty]
  refine and_congr_right fun _ ↦ forall_congr' fun x ↦ ?_
  rw [iInf_image, iInf_neg_eq_neg_iSup, Pi.neg_apply]
  exact ⟨fun h ↦ by rw [h, neg_neg], fun h ↦ by rw [← h, neg_neg]⟩

/-- Regular abstract `(Neg.neg '' H)`-concavity of `f` is equivalent to regular abstract
`H`-convexity of `-f`. -/
theorem isRegularlyAbstractConcave_neg_image_iff (H : Set (X → EReal)) (f : X → EReal) :
    IsRegularlyAbstractConcave (Neg.neg '' H) f ↔ IsRegularlyAbstractConvex H (-f) := by
  rw [isRegularlyAbstractConcave_iff, isRegularlyAbstractConvex_iff, minUpperSupport_neg_image,
    image_nonempty]
  refine and_congr_right fun _ ↦ forall_congr' fun x ↦ ?_
  rw [iInf_image, iInf_neg_eq_neg_iSup, Pi.neg_apply]
  exact ⟨fun h ↦ by rw [h, neg_neg], fun h ↦ by rw [← h, neg_neg]⟩

/-- Supersupports in `Neg.neg '' H` at `x` are negations of supports of `-f` in `H` at `x`. -/
theorem superSupportAt_neg_image (H : Set (X → EReal)) (f : X → EReal) (x : X) :
    superSupportAt (Neg.neg '' H) f x = Neg.neg '' supportAt H (-f) x := by
  ext g
  rw [mem_superSupportAt_iff, upperSupport_neg_image]
  simp only [mem_image, mem_supportAt_iff, effectiveDomain_neg]
  constructor
  · rintro ⟨⟨h, hh, rfl⟩, hx, hval⟩
    exact ⟨h, ⟨hh, hx, neg_eq_iff_eq_neg.1 hval⟩, rfl⟩
  · rintro ⟨h, ⟨hh, hx, hval⟩, rfl⟩
    exact ⟨⟨h, hh, rfl⟩, hx, neg_eq_iff_eq_neg.2 hval⟩

/-- Minimal supersupports in `Neg.neg '' H` at `x` are negations of maximal supports of `-f`. -/
theorem minSuperSupportAt_neg_image (H : Set (X → EReal)) (f : X → EReal) (x : X) :
    minSuperSupportAt (Neg.neg '' H) f x = Neg.neg '' maxSupportAt H (-f) x := by
  ext g
  rw [mem_minSuperSupportAt_iff, minUpperSupport_neg_image, superSupportAt_neg_image]
  simp only [mem_image, mem_maxSupportAt_iff]
  constructor
  · rintro ⟨⟨h₁, hhmax, h1eq⟩, ⟨h₂, hhsup, h2eq⟩⟩
    have heq : h₁ = h₂ := neg_injective (h1eq.trans h2eq.symm)
    subst heq
    exact ⟨h₁, ⟨hhmax, hhsup⟩, h1eq⟩
  · rintro ⟨h, ⟨hhmax, hhsup⟩, rfl⟩
    exact ⟨⟨h, hhmax, rfl⟩, ⟨h, hhsup, rfl⟩⟩

/-- Abstract `(Neg.neg '' H)`-superdifferentiability of `f` at `x` is equivalent to abstract
`H`-subdifferentiability of `-f` at `x`. -/
theorem isAbstractSuperdiffAt_neg_image_iff (H : Set (X → EReal)) (f : X → EReal) (x : X) :
    IsAbstractSuperdiffAt (Neg.neg '' H) f x ↔ IsAbstractSubdiffAt H (-f) x := by
  rw [isAbstractSuperdiffAt_iff, isAbstractSubdiffAt_iff, superSupportAt_neg_image,
    image_nonempty, effectiveDomain_neg]

/-- Self-symmetric negation specialization of `upperSupport_neg_image`. -/
theorem upperSupport_eq_neg_image_of_neg_eq {H : Set (X → EReal)} (hH : Neg.neg '' H = H)
    (f : X → EReal) : upperSupport H f = Neg.neg '' lowerSupport H (-f) := by
  conv_lhs => rw [← hH]
  exact upperSupport_neg_image H f

/-- Self-symmetric negation specialization of `isAbstractConcave_neg_image_iff`. -/
theorem isAbstractConcave_iff_isAbstractConvex_neg {H : Set (X → EReal)} (hH : Neg.neg '' H = H)
    (f : X → EReal) : IsAbstractConcave H f ↔ IsAbstractConvex H (-f) := by
  conv_lhs => rw [← hH]
  exact isAbstractConcave_neg_image_iff H f

/-- Self-symmetric negation specialization of `isRegularlyAbstractConcave_neg_image_iff`. -/
theorem isRegularlyAbstractConcave_iff_isRegularlyAbstractConvex_neg {H : Set (X → EReal)}
    (hH : Neg.neg '' H = H) (f : X → EReal) :
    IsRegularlyAbstractConcave H f ↔ IsRegularlyAbstractConvex H (-f) := by
  conv_lhs => rw [← hH]
  exact isRegularlyAbstractConcave_neg_image_iff H f

/-- Self-symmetric negation specialization of `isAbstractSuperdiffAt_neg_image_iff`. -/
theorem isAbstractSuperdiffAt_iff_isAbstractSubdiffAt_neg {H : Set (X → EReal)}
    (hH : Neg.neg '' H = H) (f : X → EReal) (x : X) :
    IsAbstractSuperdiffAt H f x ↔ IsAbstractSubdiffAt H (-f) x := by
  conv_lhs => rw [← hH]
  exact isAbstractSuperdiffAt_neg_image_iff H f x

end AbstractConvexity

/-! ### 4. Zorn Regularity Criterion and Maximal Concave Minorants -/

section ZornAndConcaveMinorants

variable {X : Type*}

/-- **Zorn criterion for maximal minorants**: if every nonempty chain in `lowerSupport H f` has an
upper bound in `lowerSupport H f`, then every `h ∈ lowerSupport H f` is dominated by some
`hBar ∈ maxLowerSupport H f`. -/
theorem exists_maxLowerSupport_of_chain_bddAbove {H : Set (X → EReal)} {f : X → EReal}
    (hchain : ∀ C ⊆ lowerSupport H f, IsChain (· ≤ ·) C → C.Nonempty →
      ∃ ub ∈ lowerSupport H f, ∀ g ∈ C, g ≤ ub)
    {h : X → EReal} (hh : h ∈ lowerSupport H f) :
    ∃ hBar ∈ maxLowerSupport H f, h ≤ hBar := by
  let S : Set (X → EReal) := {k ∈ lowerSupport H f | h ≤ k}
  have hzorn : ∃ hBar, Maximal (· ∈ S) hBar := by
    refine zorn_le₀ S fun C hCS hC ↦ ?_
    rcases C.eq_empty_or_nonempty with rfl | hCne
    · exact ⟨h, ⟨hh, le_rfl⟩, fun _ hz ↦ hz.elim⟩
    · obtain ⟨ub, hub_mem, hub⟩ := hchain C (fun k hk ↦ (hCS hk).1) hC hCne
      obtain ⟨k₀, hk₀⟩ := hCne
      exact ⟨ub, ⟨hub_mem, (hCS hk₀).2.trans (hub k₀ hk₀)⟩, hub⟩
  obtain ⟨hBar, ⟨hBar_mem, hh_le⟩, hmax⟩ := hzorn
  refine ⟨hBar, ⟨hBar_mem, fun h' hh' hle ↦ ?_⟩, hh_le⟩
  exact le_antisymm (hmax ⟨hh', hh_le.trans hle⟩ hle) hle

/-- **Zorn regularity criterion**: an abstractly `H`-convex function whose nonempty lower-support
chains have upper bounds in `lowerSupport H f` is regularly abstractly `H`-convex. -/
theorem isRegularlyAbstractConvex_of_chain_bddAbove {H : Set (X → EReal)} {f : X → EReal}
    (hf : IsAbstractConvex H f)
    (hchain : ∀ C ⊆ lowerSupport H f, IsChain (· ≤ ·) C → C.Nonempty →
      ∃ ub ∈ lowerSupport H f, ∀ g ∈ C, g ≤ ub) :
    IsRegularlyAbstractConvex H f :=
  isRegularlyAbstractConvex_of_forall_le_max hf
    fun _ hh ↦ exists_maxLowerSupport_of_chain_bddAbove hchain hh

/-- The family of proper concave functions `h : X → EReal` never taking the value `⊤`. -/
def concaveERealSet (X : Type*) [AddCommGroup X] [Module ℝ X] : Set (X → EReal) :=
  {h | IsProper h ∧ (∀ x, h x ≠ ⊤) ∧ Convex ℝ (hypograph h)}

/-- Definitional expansion of `Convex.concaveERealSet`. -/
theorem concaveERealSet_def (X : Type*) [AddCommGroup X] [Module ℝ X] :
    concaveERealSet X = {h | IsProper h ∧ (∀ x, h x ≠ ⊤) ∧ Convex ℝ (hypograph h)} := rfl

@[simp, grind =]
theorem mem_concaveERealSet_iff {X : Type*} [AddCommGroup X] [Module ℝ X] {h : X → EReal} :
    h ∈ concaveERealSet X ↔ IsProper h ∧ (∀ x, h x ≠ ⊤) ∧ Convex ℝ (hypograph h) := Iff.rfl

/-- The family of proper convex functions `g : X → EReal` never taking the value `⊥`. -/
def convexERealSet (X : Type*) [AddCommGroup X] [Module ℝ X] : Set (X → EReal) :=
  Neg.neg '' concaveERealSet X

/-- Definitional expansion of `Convex.convexERealSet`. -/
theorem convexERealSet_def (X : Type*) [AddCommGroup X] [Module ℝ X] :
    convexERealSet X = Neg.neg '' concaveERealSet X := rfl

@[simp, grind =]
theorem mem_convexERealSet_iff {X : Type*} [AddCommGroup X] [Module ℝ X] {g : X → EReal} :
    g ∈ convexERealSet X ↔ IsProper g ∧ (∀ x, g x ≠ ⊥) ∧ Convex ℝ (epigraph g) := by
  simp only [convexERealSet_def, mem_image, mem_concaveERealSet_iff]
  constructor
  · rintro ⟨h, ⟨hprop, htop, hhypo⟩, rfl⟩
    refine ⟨hprop.neg, fun x ↦ ?_, (convex_hypograph_iff_convex_epigraph_neg h).1 hhypo⟩
    simpa [EReal.neg_eq_bot_iff] using htop x
  · rintro ⟨hprop, hbot, hepi⟩
    refine ⟨-g, ⟨hprop.neg, fun x ↦ ?_, (convex_epigraph_iff_convex_hypograph_neg g).1 hepi⟩,
      neg_neg g⟩
    simpa [EReal.neg_eq_top_iff] using hbot x

private def concaveSpike {X : Type*} (x₀ : X) (r : ℝ) (y : X) : EReal :=
  have := Classical.propDecidable (y = x₀)
  if y = x₀ then (r : EReal) else ⊥

private lemma concaveSpike_self {X : Type*} (x₀ : X) (r : ℝ) :
    concaveSpike x₀ r x₀ = (r : EReal) := by
  classical simp [concaveSpike]

private lemma concaveSpike_of_ne {X : Type*} {x₀ y : X} (r : ℝ) (hy : y ≠ x₀) :
    concaveSpike x₀ r y = ⊥ := by
  classical simp [concaveSpike, hy]

private lemma concaveSpike_mem_concaveERealSet {X : Type*} [AddCommGroup X] [Module ℝ X]
    (x₀ : X) (r : ℝ) : concaveSpike x₀ r ∈ concaveERealSet X := by
  classical
  refine ⟨⟨x₀, by simp [concaveSpike]⟩, fun y ↦ ?_, ?_⟩
  · by_cases hy : y = x₀
    · simp [concaveSpike, hy]
    · simp [concaveSpike, hy]
  · have hhypo : hypograph (concaveSpike x₀ r) = ({x₀} : Set X) ×ˢ Set.Iic r := by
      ext ⟨y, s⟩
      simp only [mem_hypograph_iff, Set.mem_prod, Set.mem_singleton_iff, Set.mem_Iic]
      by_cases hy : y = x₀
      · subst hy; simp [concaveSpike_self]
      · simp [concaveSpike_of_ne r hy, hy]
    rw [hhypo]
    exact (convex_singleton x₀).prod (convex_Iic r)

private lemma concaveERealSet_chain_bddAbove {X : Type*} [AddCommGroup X] [Module ℝ X]
    {f : X → EReal} (htop : ∀ x, f x ≠ ⊤) :
    ∀ C ⊆ lowerSupport (concaveERealSet X) f, IsChain (· ≤ ·) C → C.Nonempty →
      ∃ ub ∈ lowerSupport (concaveERealSet X) f, ∀ g ∈ C, g ≤ ub := by
  intro C hCsub hCchain hCne
  let ub : X → EReal := fun x ↦ ⨆ h ∈ C, h x
  have hub_le_f : ub ≤ f := fun x ↦ iSup₂_le fun h hhC ↦ (hCsub hhC).2 x
  have hub_ne_top : ∀ x, ub x ≠ ⊤ := fun x htop_eq ↦ htop x (top_le_iff.1 (htop_eq ▸ hub_le_f x))
  have hub_proper : IsProper ub := by
    obtain ⟨h₀, hh₀C⟩ := hCne
    obtain ⟨x₀, hx₀b, _⟩ := (hCsub hh₀C).1.1
    refine ⟨x₀, fun hbot ↦ hx₀b ?_, hub_ne_top x₀⟩
    exact le_bot_iff.1 (hbot ▸ le_biSup (fun h : X → EReal ↦ h x₀) hh₀C)
  have hub_hypo : Convex ℝ (hypograph ub) := by
    intro ⟨x, r⟩ hx ⟨y, s⟩ hy a b ha hb hab
    rw [mem_hypograph_iff] at hx hy ⊢
    dsimp only at hx hy ⊢
    by_contra! hlt
    obtain ⟨r', hxr', hlt'⟩ := EReal.exists_between_coe_real hlt
    set δ : ℝ := a * r + b * s - r'
    have hδ : 0 < δ := by
      have : r' < a * r + b * s := EReal.coe_lt_coe_iff.1 hlt'
      dsimp only [δ]
      linarith
    have hrx : ((r - δ : ℝ) : EReal) < ⨆ h ∈ C, h x :=
      (EReal.coe_lt_coe_iff.2 (sub_lt_self r hδ)).trans_le hx
    have hsy : ((s - δ : ℝ) : EReal) < ⨆ h ∈ C, h y :=
      (EReal.coe_lt_coe_iff.2 (sub_lt_self s hδ)).trans_le hy
    obtain ⟨h₁, hh₁C, hh₁⟩ := lt_biSup_iff.1 hrx
    obtain ⟨h₂, hh₂C, hh₂⟩ := lt_biSup_iff.1 hsy
    obtain ⟨h, hhC, h₁h, h₂h⟩ : ∃ h ∈ C, h₁ ≤ h ∧ h₂ ≤ h := by
      rcases hCchain.total hh₁C hh₂C with hle | hle
      · exact ⟨h₂, hh₂C, hle, le_rfl⟩
      · exact ⟨h₁, hh₁C, le_rfl, hle⟩
    have hp₁ : (x, r - δ) ∈ hypograph h :=
      mem_hypograph_iff.2 (hh₁.le.trans (h₁h x))
    have hp₂ : (y, s - δ) ∈ hypograph h :=
      mem_hypograph_iff.2 (hh₂.le.trans (h₂h y))
    have hconv := (hCsub hhC).1.2.2 hp₁ hp₂ ha hb hab
    rw [mem_hypograph_iff] at hconv
    have hr'_eq : a * (r - δ) + b * (s - δ) = r' := by
      dsimp only [δ]
      nlinarith
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, hr'_eq] at hconv
    have hcomb : (r' : EReal) ≤ ub (a • x + b • y) :=
      hconv.trans (le_biSup (fun g : X → EReal ↦ g (a • x + b • y)) hhC)
    exact (hxr'.trans_le hcomb).false
  refine ⟨ub, ⟨⟨hub_proper, hub_ne_top, hub_hypo⟩, hub_le_f⟩, fun g hgC x ↦ ?_⟩
  exact le_biSup (fun h : X → EReal ↦ h x) hgC

/-- Every proper concave-minorant candidate `h ≤ f` for a proper function `f : X → EReal` with
`∀ x, f x ≠ ⊤` is dominated by a maximal element of `lowerSupport (concaveERealSet X) f`. -/
theorem exists_maxLowerSupport_concaveERealSet {X : Type*} [AddCommGroup X] [Module ℝ X]
    {f : X → EReal} (htop : ∀ x, f x ≠ ⊤) {h : X → EReal}
    (hh : h ∈ lowerSupport (concaveERealSet X) f) :
    ∃ hBar ∈ maxLowerSupport (concaveERealSet X) f, h ≤ hBar :=
  exists_maxLowerSupport_of_chain_bddAbove (concaveERealSet_chain_bddAbove htop) hh

/-- Every proper function `f : X → EReal` with `∀ x, f x ≠ ⊤` is regularly abstractly convex
with respect to `concaveERealSet X`. -/
theorem isRegularlyAbstractConvex_concaveERealSet {X : Type*} [AddCommGroup X] [Module ℝ X]
    {f : X → EReal} (hprop : IsProper f) (htop : ∀ x, f x ≠ ⊤) :
    IsRegularlyAbstractConvex (concaveERealSet X) f := by
  have habs : IsAbstractConvex (concaveERealSet X) f := by
    obtain ⟨x₀, hx₀b, hx₀t⟩ := hprop
    have hsp₀ : concaveSpike x₀ (f x₀).toReal ∈ lowerSupport (concaveERealSet X) f := by
      refine ⟨concaveSpike_mem_concaveERealSet x₀ _, fun y ↦ ?_⟩
      by_cases hy : y = x₀
      · subst hy; rw [concaveSpike_self, EReal.coe_toReal hx₀t hx₀b]
      · rw [concaveSpike_of_ne _ hy]; exact bot_le
    refine ⟨⟨_, hsp₀⟩, fun x ↦ le_antisymm ?_ (iSup₂_le fun h hh ↦ hh.2 x)⟩
    cases hfx : f x with
    | top => exact absurd hfx (htop x)
    | bot => exact bot_le
    | coe r =>
      have hspx : concaveSpike x r ∈ lowerSupport (concaveERealSet X) f := by
        refine ⟨concaveSpike_mem_concaveERealSet x r, fun y ↦ ?_⟩
        by_cases hy : y = x
        · subst hy; rw [concaveSpike_self, hfx]
        · rw [concaveSpike_of_ne r hy]; exact bot_le
      calc
        (r : EReal) = concaveSpike x r x := (concaveSpike_self x r).symm
        _ ≤ ⨆ h ∈ lowerSupport (concaveERealSet X) f, h x :=
          le_biSup (fun h : X → EReal ↦ h x) hspx
  exact isRegularlyAbstractConvex_of_chain_bddAbove habs (concaveERealSet_chain_bddAbove htop)

/-- Every proper function `f : X → EReal` with `∀ x, f x ≠ ⊤` admits a maximal concave minorant
supporting `f` at each point `x ∈ effectiveDomain f`. -/
theorem nonempty_maxSupportAt_concaveERealSet {X : Type*} [AddCommGroup X] [Module ℝ X]
    {f : X → EReal} (htop : ∀ x, f x ≠ ⊤) {x : X} (hx : x ∈ effectiveDomain f) :
    (maxSupportAt (concaveERealSet X) f x).Nonempty := by
  have hsp : concaveSpike x (f x).toReal ∈ lowerSupport (concaveERealSet X) f := by
    refine ⟨concaveSpike_mem_concaveERealSet x _, fun y ↦ ?_⟩
    by_cases hy : y = x
    · subst hy; rw [concaveSpike_self, EReal.coe_toReal hx.2 hx.1]
    · rw [concaveSpike_of_ne _ hy]; exact bot_le
  obtain ⟨hBar, hhBar, hle⟩ := exists_maxLowerSupport_concaveERealSet htop hsp
  refine ⟨hBar, hhBar, hhBar.1, hx, le_antisymm (hhBar.1.2 x) ?_⟩
  simpa only [concaveSpike_self, EReal.coe_toReal hx.2 hx.1] using hle x

end ZornAndConcaveMinorants

/-! ### 5. Rational-Slope Separation Witnesses -/

section RationalSlopeWitnesses

/-- The family of rational-slope linear functions `x ↦ (q : ℝ) * x` on `ℝ` valued in `EReal`. -/
def rationalSlopeLinearSet : Set (ℝ → EReal) :=
  {fun x : ℝ ↦ (((q : ℝ) * x : ℝ) : EReal) | q : ℚ}

/-- Definitional expansion of `Convex.rationalSlopeLinearSet`. -/
theorem rationalSlopeLinearSet_def :
    rationalSlopeLinearSet = {fun x : ℝ ↦ (((q : ℝ) * x : ℝ) : EReal) | q : ℚ} := rfl

@[simp, grind =]
theorem mem_rationalSlopeLinearSet_iff {h : ℝ → EReal} :
    h ∈ rationalSlopeLinearSet ↔ ∃ q : ℚ, h = fun x : ℝ ↦ (((q : ℝ) * x : ℝ) : EReal) := by
  simp only [rationalSlopeLinearSet_def, mem_ofPred_eq, eq_comm]

private lemma rat_mul_le_sqrt_two_abs_iff (q : ℚ) :
    (fun x : ℝ ↦ (((q : ℝ) * x : ℝ) : EReal)) ≤ (fun x ↦ ((Real.sqrt 2 * |x| : ℝ) : EReal)) ↔
      |(q : ℝ)| ≤ Real.sqrt 2 := by
  constructor
  · intro h
    have h1 : (q : ℝ) ≤ Real.sqrt 2 := by
      simpa only [mul_one, abs_one, EReal.coe_le_coe_iff] using h 1
    have hm1 : -(q : ℝ) ≤ Real.sqrt 2 := by
      simpa only [mul_neg, mul_one, abs_neg, abs_one, EReal.coe_le_coe_iff] using h (-1)
    exact abs_le.2 ⟨by linarith, h1⟩
  · intro hq x
    rw [EReal.coe_le_coe_iff]
    exact (le_abs_self ((q : ℝ) * x)).trans
      ((abs_mul (q : ℝ) x).le.trans (mul_le_mul_of_nonneg_right hq (abs_nonneg x)))

/-- The function `x ↦ √2 * |x|` is abstractly convex with respect to `rationalSlopeLinearSet`. -/
theorem isAbstractConvex_rationalSlopeLinearSet_sqrt_two_abs :
    IsAbstractConvex rationalSlopeLinearSet (fun x ↦ ((Real.sqrt 2 * |x| : ℝ) : EReal)) := by
  let f : ℝ → EReal := fun x ↦ ((Real.sqrt 2 * |x| : ℝ) : EReal)
  have hzero : (fun x : ℝ ↦ ((((0 : ℚ) : ℝ) * x : ℝ) : EReal)) ∈
      lowerSupport rationalSlopeLinearSet f := by
    refine ⟨⟨0, rfl⟩, fun x ↦ ?_⟩
    rw [EReal.coe_le_coe_iff, Rat.cast_zero, zero_mul]
    positivity
  refine ⟨⟨_, hzero⟩, fun x ↦ le_antisymm ?_ (iSup₂_le fun h hh ↦ hh.2 x)⟩
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · refine EReal.ge_of_forall_gt_iff_ge.1 fun t ht ↦ ?_
    have ht' : t < Real.sqrt 2 * |x| := EReal.coe_lt_coe_iff.1 ht
    have hnx : 0 < -x := neg_pos.2 hx
    rw [abs_of_neg hx] at ht'
    have hdiv : max 0 (t / (-x)) < Real.sqrt 2 :=
      max_lt (Real.sqrt_pos.2 zero_lt_two) ((div_lt_iff₀ hnx).2 (by linarith))
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hdiv
    have hq0 : 0 < (q : ℝ) := (le_max_left 0 _).trans_lt hq1
    have hmem : (fun y : ℝ ↦ ((((-q : ℚ) : ℝ) * y : ℝ) : EReal)) ∈
        lowerSupport rationalSlopeLinearSet f := by
      refine ⟨⟨-q, rfl⟩, (rat_mul_le_sqrt_two_abs_iff (-q)).2 ?_⟩
      simpa only [Rat.cast_neg, abs_neg, abs_of_pos hq0] using hq2.le
    have hval : t < ((-q : ℚ) : ℝ) * x := by
      rw [Rat.cast_neg, neg_mul, ← mul_neg]
      exact (div_lt_iff₀ hnx).1 ((le_max_right 0 _).trans_lt hq1)
    exact (EReal.coe_lt_coe_iff.2 hval).le.trans
      (le_biSup (fun h : ℝ → EReal ↦ h x) hmem)
  · simp only [abs_zero, mul_zero, EReal.coe_zero]
    exact le_of_eq_of_le (by simp) (le_biSup (fun h : ℝ → EReal ↦ h 0) hzero)
  · refine EReal.ge_of_forall_gt_iff_ge.1 fun t ht ↦ ?_
    have ht' : t < Real.sqrt 2 * |x| := EReal.coe_lt_coe_iff.1 ht
    rw [abs_of_pos hx] at ht'
    have hdiv : max 0 (t / x) < Real.sqrt 2 :=
      max_lt (Real.sqrt_pos.2 zero_lt_two) ((div_lt_iff₀ hx).2 (by linarith))
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hdiv
    have hq0 : 0 < (q : ℝ) := (le_max_left 0 _).trans_lt hq1
    have hmem : (fun y : ℝ ↦ (((q : ℝ) * y : ℝ) : EReal)) ∈
        lowerSupport rationalSlopeLinearSet f := by
      refine ⟨⟨q, rfl⟩, (rat_mul_le_sqrt_two_abs_iff q).2 ?_⟩
      simpa only [abs_of_pos hq0] using hq2.le
    have hval : t < (q : ℝ) * x := (div_lt_iff₀ hx).1 ((le_max_right 0 _).trans_lt hq1)
    exact (EReal.coe_lt_coe_iff.2 hval).le.trans
      (le_biSup (fun h : ℝ → EReal ↦ h x) hmem)

/-- Because distinct linear functions on `ℝ` are pointwise incomparable, every element of
`lowerSupport rationalSlopeLinearSet f` is already maximal, so `x ↦ √2 * |x|` is regularly
abstractly `rationalSlopeLinearSet`-convex. -/
theorem isRegularlyAbstractConvex_rationalSlopeLinearSet_sqrt_two_abs :
    IsRegularlyAbstractConvex rationalSlopeLinearSet
      (fun x ↦ ((Real.sqrt 2 * |x| : ℝ) : EReal)) := by
  refine isRegularlyAbstractConvex_of_forall_le_max
    isAbstractConvex_rationalSlopeLinearSet_sqrt_two_abs fun h hh ↦ ⟨h, ⟨hh, ?_⟩, le_rfl⟩
  rintro h' hh' hle
  obtain ⟨q, rfl⟩ := mem_rationalSlopeLinearSet_iff.1 hh.1
  obtain ⟨q', rfl⟩ := mem_rationalSlopeLinearSet_iff.1 hh'.1
  have h1 : (q : ℝ) ≤ (q' : ℝ) := by simpa using hle 1
  have hm1 : -(q : ℝ) ≤ -(q' : ℝ) := by simpa using hle (-1)
  have hqq' : (q' : ℝ) = (q : ℝ) := by linarith
  ext x; simp [hqq']

/-- At every `x ≠ 0`, `x ↦ √2 * |x|` has empty `supportAt` in `rationalSlopeLinearSet` because
`√2` is irrational. -/
theorem supportAt_rationalSlopeLinearSet_sqrt_two_abs_eq_empty {x : ℝ} (hx : x ≠ 0) :
    supportAt rationalSlopeLinearSet (fun y ↦ ((Real.sqrt 2 * |y| : ℝ) : EReal)) x = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  rintro h ⟨hh, _, hval⟩
  obtain ⟨q, rfl⟩ := mem_rationalSlopeLinearSet_iff.1 hh.1
  have heq : (q : ℝ) * x = Real.sqrt 2 * |x| := EReal.coe_eq_coe_iff.1 hval
  have habs : |(q : ℝ)| * |x| = Real.sqrt 2 * |x| := by
    calc
      |(q : ℝ)| * |x| = |(q : ℝ) * x| := (abs_mul _ _).symm
      _ = |Real.sqrt 2 * (|x|)| := by rw [heq]
      _ = Real.sqrt 2 * |x| := abs_of_nonneg (by positivity)
  have hsqrt : ((|q| : ℚ) : ℝ) = Real.sqrt 2 := by
    rw [Rat.cast_abs]
    exact mul_right_cancel₀ (abs_ne_zero.2 hx) habs
  exact irrational_sqrt_two ⟨|q|, hsqrt⟩

/-- The family of rational-slope symmetric sublinear functions `x ↦ (q : ℝ) * |x|` on `ℝ`
valued in `EReal`. -/
def rationalSlopeAbsSet : Set (ℝ → EReal) :=
  {fun x : ℝ ↦ (((q : ℝ) * |x| : ℝ) : EReal) | q : ℚ}

/-- Definitional expansion of `Convex.rationalSlopeAbsSet`. -/
theorem rationalSlopeAbsSet_def :
    rationalSlopeAbsSet = {fun x : ℝ ↦ (((q : ℝ) * |x| : ℝ) : EReal) | q : ℚ} := rfl

@[simp, grind =]
theorem mem_rationalSlopeAbsSet_iff {h : ℝ → EReal} :
    h ∈ rationalSlopeAbsSet ↔ ∃ q : ℚ, h = fun x : ℝ ↦ (((q : ℝ) * |x| : ℝ) : EReal) := by
  simp only [rationalSlopeAbsSet_def, mem_ofPred_eq, eq_comm]

private lemma rat_mul_abs_le_sqrt_two_abs_iff (q : ℚ) :
    (fun x : ℝ ↦ (((q : ℝ) * |x| : ℝ) : EReal)) ≤
      (fun x ↦ ((Real.sqrt 2 * |x| : ℝ) : EReal)) ↔ (q : ℝ) ≤ Real.sqrt 2 := by
  constructor
  · intro h
    simpa only [abs_one, mul_one, EReal.coe_le_coe_iff] using h 1
  · intro hq x
    exact EReal.coe_le_coe_iff.2 (mul_le_mul_of_nonneg_right hq (abs_nonneg x))

/-- The function `x ↦ √2 * |x|` is abstractly convex with respect to `rationalSlopeAbsSet`. -/
theorem isAbstractConvex_rationalSlopeAbsSet_sqrt_two_abs :
    IsAbstractConvex rationalSlopeAbsSet (fun x ↦ ((Real.sqrt 2 * |x| : ℝ) : EReal)) := by
  let f : ℝ → EReal := fun x ↦ ((Real.sqrt 2 * |x| : ℝ) : EReal)
  have hzero : (fun x : ℝ ↦ ((((0 : ℚ) : ℝ) * |x| : ℝ) : EReal)) ∈
      lowerSupport rationalSlopeAbsSet f := by
    refine ⟨⟨0, rfl⟩, (rat_mul_abs_le_sqrt_two_abs_iff 0).2 ?_⟩
    simp only [Rat.cast_zero]
    positivity
  refine ⟨⟨_, hzero⟩, fun x ↦ le_antisymm ?_ (iSup₂_le fun h hh ↦ hh.2 x)⟩
  by_cases hx : x = 0
  · subst hx
    simp only [abs_zero, mul_zero, EReal.coe_zero]
    exact le_of_eq_of_le (by simp) (le_biSup (fun h : ℝ → EReal ↦ h 0) hzero)
  · refine EReal.ge_of_forall_gt_iff_ge.1 fun t ht ↦ ?_
    have hax : 0 < |x| := abs_pos.2 hx
    have hdiv : t / |x| < Real.sqrt 2 := (div_lt_iff₀ hax).2 (EReal.coe_lt_coe_iff.1 ht)
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hdiv
    have hmem : (fun y : ℝ ↦ (((q : ℝ) * |y| : ℝ) : EReal)) ∈
        lowerSupport rationalSlopeAbsSet f :=
      ⟨⟨q, rfl⟩, (rat_mul_abs_le_sqrt_two_abs_iff q).2 hq2.le⟩
    have hval : t < (q : ℝ) * |x| := (div_lt_iff₀ hax).1 hq1
    exact (EReal.coe_lt_coe_iff.2 hval).le.trans
      (le_biSup (fun h : ℝ → EReal ↦ h x) hmem)

/-- Every `rationalSlopeAbsSet`-minorant of `x ↦ √2 * |x|` is strictly improved by raising the
rational slope toward `√2`, so `maxLowerSupport` is empty. -/
theorem maxLowerSupport_rationalSlopeAbsSet_sqrt_two_abs_eq_empty :
    maxLowerSupport rationalSlopeAbsSet (fun x ↦ ((Real.sqrt 2 * |x| : ℝ) : EReal)) = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  rintro h ⟨hh, hmax⟩
  obtain ⟨q, rfl⟩ := mem_rationalSlopeAbsSet_iff.1 hh.1
  have hle : (q : ℝ) ≤ Real.sqrt 2 := (rat_mul_abs_le_sqrt_two_abs_iff q).1 hh.2
  have hlt : (q : ℝ) < Real.sqrt 2 := lt_of_le_of_ne hle fun hne ↦ irrational_sqrt_two ⟨q, hne⟩
  obtain ⟨q', hq1, hq2⟩ := exists_rat_btwn hlt
  have hmem' : (fun x : ℝ ↦ (((q' : ℝ) * |x| : ℝ) : EReal)) ∈
      lowerSupport rationalSlopeAbsSet (fun x ↦ ((Real.sqrt 2 * |x| : ℝ) : EReal)) :=
    ⟨⟨q', rfl⟩, (rat_mul_abs_le_sqrt_two_abs_iff q').2 hq2.le⟩
  have hle' : (fun x : ℝ ↦ (((q : ℝ) * |x| : ℝ) : EReal)) ≤
      (fun x : ℝ ↦ (((q' : ℝ) * |x| : ℝ) : EReal)) := fun x ↦
    EReal.coe_le_coe_iff.2 (mul_le_mul_of_nonneg_right hq1.le (abs_nonneg x))
  have heq := congrFun (hmax _ hmem' hle') 1
  simp only [abs_one, mul_one, EReal.coe_eq_coe_iff] at heq
  linarith

/-- Consequently, `x ↦ √2 * |x|` is abstractly `rationalSlopeAbsSet`-convex yet **not** regularly
abstractly `rationalSlopeAbsSet`-convex. -/
theorem not_isRegularlyAbstractConvex_rationalSlopeAbsSet_sqrt_two_abs :
    ¬ IsRegularlyAbstractConvex rationalSlopeAbsSet
      (fun x ↦ ((Real.sqrt 2 * |x| : ℝ) : EReal)) := by
  intro hreg
  have hne := hreg.1
  rw [maxLowerSupport_rationalSlopeAbsSet_sqrt_two_abs_eq_empty] at hne
  exact Set.not_nonempty_empty hne

end RationalSlopeWitnesses

end Convex

end
