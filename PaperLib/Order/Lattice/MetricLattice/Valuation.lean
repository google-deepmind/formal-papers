/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Order.Lattice.MetricLattice.Basic
public import Mathlib.Order.ModularLattice

import Mathlib.Tactic.Linarith

/-!
# Valuations, Difference Valuations, and Lower-Set Chain Characterization

This module develops lattice valuations (`PaperLib.Order.IsValuation`), Birkhoff valuation metrics
(`PaperLib.Order.valuationDist`), difference valuations (`PaperLib.Order.IsDiffValuation`), and the
lower-set chain characterization of `d`-irreducibility for positive valuation metrics on
distributive lattices:

1. **Lattice valuations and Birkhoff valuation metrics**: `PaperLib.Order.IsValuation`,
   `PaperLib.Order.valuationDist`, pseudometric construction on arbitrary lattices with an isotone
   valuation (`PaperLib.Order.IsValuation.pseudoMetricSpace`), automatic modularity and separation
   when the valuation is strictly monotone (`PaperLib.Order.IsValuation.isModularLattice`,
   `PaperLib.Order.IsValuation.metricSpace`), and the basepoint identity
   `PaperLib.Order.eq_add_valuationDist_bot`.
2. **Difference valuations**: `PaperLib.Order.IsDiffValuation`, isotonicity
   (`PaperLib.Order.IsDiffValuation.IsIsotone`),
   repaired positivity (`PaperLib.Order.IsDiffValuation.IsPositive`, strengthening isotonicity with
   separation), cut-law calculus (`le_eq_zero`, `sup_left_eq`, `inf_right_eq`, `triangle`), and
   exact correspondence with valuations on distributive lattices
   (`PaperLib.Order.IsValuation.diffOfValuation_isDiffValuation`,
   `PaperLib.Order.IsDiffValuation.toValuation`).
3. **Characterization of `d`-irreducibility for valuation metrics**: lower-set reduction on
   distributive and completely distributive lattices
   (`PaperLib.Order.IsValuation.isDistIrredOn_iff_forall_Iio`,
   `PaperLib.Order.IsValuation.isCompleteDistIrredOn_iff_forall_Iio`, including the `min =` identity
   on `Set.Iio p`) and the chain equivalence
   (`PaperLib.Order.IsValuation.isDistIrredOn_iff_isChain_Iio`): `p` is `d_v`-irreducible if and
   only if `Set.Iio p` is a chain.

## Main declarations

- `PaperLib.Order.IsValuation`, `PaperLib.Order.valuationDist`,
  `PaperLib.Order.IsValuation.pseudoMetricSpace`, `PaperLib.Order.IsValuation.isModularLattice`,
  `PaperLib.Order.IsValuation.metricSpace`, `PaperLib.Order.valuationDist_eq_zero_iff_strictMono`,
  `PaperLib.Order.eq_add_valuationDist_bot`, `PaperLib.Order.IsValuation.of_linearOrder`.
- `PaperLib.Order.IsDiffValuation`, `PaperLib.Order.IsDiffValuation.IsIsotone`,
  `PaperLib.Order.IsDiffValuation.IsPositive`, `PaperLib.Order.diffOfValuation`,
  `PaperLib.Order.IsValuation.diffOfValuation_isDiffValuation`,
  `PaperLib.Order.IsDiffValuation.toValuation`, `PaperLib.Order.diffOfValuation_isIsotone_iff`,
  `PaperLib.Order.diffOfValuation_isPositive_iff`.
- `PaperLib.Order.IsValuation.isDistIrredOn_iff_forall_Iio`,
  `PaperLib.Order.IsValuation.isCompleteDistIrredOn_iff_forall_Iio`,
  `PaperLib.Order.IsValuation.isDistIrredOn_iff_isChain_Iio`.

## References

- Garrett Birkhoff, *Lattice Theory*, AMS Colloquium Publications, vol. 25, American Mathematical
  Society, 1940, `doi:10.1090/coll/025`.
- Valery Glivenko, "Géométrie des systèmes de choses normées", *Amer. J. Math.* **58** (1936),
  799–828, `doi:10.2307/2371251`.
- John von Neumann, "Continuous Geometry", *Proc. Nat. Acad. Sci.* **22** (1936), 92–100,
  `doi:10.1073/pnas.22.2.92`.
- George Grätzer, *Lattice Theory: Foundation*, Springer, Basel, 2011,
  `doi:10.1007/978-3-0348-0018-1`, ISBN `978-3-0348-0018-1`.
* Andreas Lochmann, *Irreducible Elements in Metric Lattices*, arXiv:1005.5155 (2010) (source
  licensed under CC BY 3.0).
-/

public section

open Set

namespace PaperLib

namespace Order

/-! ### Lattice valuations and Birkhoff valuation metrics -/

section Valuations

variable {α : Type*}

/-- A real-valued function `v : α → ℝ` on a lattice `α` is a valuation if it satisfies the
modular identity `v f + v g = v (f ⊓ g) + v (f ⊔ g)` for all `f, g : α`. -/
@[expose]
def IsValuation [Lattice α] (v : α → ℝ) : Prop :=
  ∀ f g : α, v f + v g = v (f ⊓ g) + v (f ⊔ g)

/-- Definitional unfolding of `PaperLib.Order.IsValuation`. -/
lemma isValuation_def [Lattice α] (v : α → ℝ) :
    IsValuation v = ∀ f g : α, v f + v g = v (f ⊓ g) + v (f ⊔ g) := rfl

/-- Characterization of `PaperLib.Order.IsValuation`. -/
lemma isValuation_iff [Lattice α] {v : α → ℝ} :
    IsValuation v ↔ ∀ f g : α, v f + v g = v (f ⊓ g) + v (f ⊔ g) := Iff.rfl

/-- On any linearly ordered set, every function `v : α → ℝ` is a valuation. -/
theorem IsValuation.of_linearOrder [LinearOrder α] (v : α → ℝ) : IsValuation v := by
  intro f g
  rcases le_total f g with hfg | hgf
  · simp [inf_eq_left.mpr hfg, sup_eq_right.mpr hfg]
  · simp [inf_eq_right.mpr hgf, sup_eq_left.mpr hgf, add_comm]

/-- A constant function on any lattice is a valuation. -/
theorem isValuation_const [Lattice α] (c : ℝ) : IsValuation (fun _ : α ↦ c) :=
  fun _ _ ↦ rfl

/-- The pointwise sum of two valuations is a valuation. -/
theorem IsValuation.add [Lattice α] {v₁ v₂ : α → ℝ}
    (h₁ : IsValuation v₁) (h₂ : IsValuation v₂) :
    IsValuation (fun x ↦ v₁ x + v₂ x) := fun f g ↦ by
  dsimp only
  linarith [h₁ f g, h₂ f g]

/-- Scalar multiplication preserves `PaperLib.Order.IsValuation`. -/
theorem IsValuation.smul [Lattice α] {v : α → ℝ} (c : ℝ) (hv : IsValuation v) :
    IsValuation (fun x ↦ c * v x) := fun f g ↦ by
  dsimp only
  calc c * v f + c * v g
    _ = c * (v f + v g) := by ring
    _ = c * (v (f ⊓ g) + v (f ⊔ g)) := by rw [hv f g]
    _ = c * v (f ⊓ g) + c * v (f ⊔ g) := by ring

/-- Precomposition of a valuation by a lattice homomorphism is a valuation. -/
theorem IsValuation.comp_latticeHom {β : Type*} [Lattice α] [Lattice β]
    {v : β → ℝ} (hv : IsValuation v) (φ : LatticeHom α β) :
    IsValuation (v ∘ φ) := fun f g ↦ by
  simpa only [Function.comp_apply, map_inf, map_sup] using hv (φ f) (φ g)

variable [Lattice α]

/-- The Birkhoff distance function `d_v(f, g) = v(f ⊔ g) - v(f ⊓ g)` associated to
`v : α → ℝ`. -/
@[expose]
def valuationDist (v : α → ℝ) (f g : α) : ℝ :=
  v (f ⊔ g) - v (f ⊓ g)

/-- Definitional unfolding of `PaperLib.Order.valuationDist`. -/
lemma valuationDist_def (v : α → ℝ) (f g : α) :
    valuationDist v f g = v (f ⊔ g) - v (f ⊓ g) := rfl

@[simp, grind =]
lemma valuationDist_self (v : α → ℝ) (f : α) : valuationDist v f f = 0 := by
  simp [valuationDist_def]

lemma valuationDist_comm (v : α → ℝ) (f g : α) :
    valuationDist v f g = valuationDist v g f := by
  simp [valuationDist_def, sup_comm, inf_comm]

lemma valuationDist_nonneg {v : α → ℝ} (hm : Monotone v) (f g : α) :
    0 ≤ valuationDist v f g :=
  sub_nonneg.mpr (hm inf_le_sup)

lemma valuationDist_of_le {v : α → ℝ} {f g : α} (h : f ≤ g) :
    valuationDist v f g = v g - v f := by
  rw [valuationDist_def, sup_eq_right.mpr h, inf_eq_left.mpr h]

/-- Basepoint formula `v f = v ⊥ + d_v(f, ⊥)` for a lattice with bottom. -/
theorem eq_add_valuationDist_bot [OrderBot α] (v : α → ℝ) (f : α) :
    v f = v ⊥ + valuationDist v f ⊥ := by
  rw [valuationDist_def, sup_bot_eq, inf_bot_eq]
  ring

/-- On any lattice, a monotone valuation satisfies the triangle inequality for
`PaperLib.Order.valuationDist`. -/
theorem IsValuation.valuationDist_triangle {v : α → ℝ} (hv : IsValuation v)
    (hm : Monotone v) (x y z : α) :
    valuationDist v x z ≤ valuationDist v x y + valuationDist v y z := by
  have hsup_le : v (x ⊔ z) ≤ v (x ⊔ y ⊔ z) :=
    hm (sup_le (le_sup_left.trans le_sup_left) le_sup_right)
  have hinf_ge : v (x ⊓ y ⊓ z) ≤ v (x ⊓ z) :=
    hm (le_inf (inf_le_left.trans inf_le_left) inf_le_right)
  have hval_sup := hv (x ⊔ y) (y ⊔ z)
  have hsup_eq : (x ⊔ y) ⊔ (y ⊔ z) = x ⊔ y ⊔ z := by ac_rfl
  rw [hsup_eq] at hval_sup
  have hv_sup : v (x ⊔ y ⊔ z) ≤ v (x ⊔ y) + v (y ⊔ z) - v y := by
    linarith [hm (le_inf le_sup_right le_sup_left : y ≤ (x ⊔ y) ⊓ (y ⊔ z))]
  have hval_inf := hv (x ⊓ y) (y ⊓ z)
  have hinf_eq : (x ⊓ y) ⊓ (y ⊓ z) = x ⊓ y ⊓ z := by ac_rfl
  rw [hinf_eq] at hval_inf
  have hv_inf : v (x ⊓ y) + v (y ⊓ z) - v y ≤ v (x ⊓ y ⊓ z) := by
    linarith [hm (sup_le inf_le_right inf_le_left : (x ⊓ y) ⊔ (y ⊓ z) ≤ y)]
  rw [valuationDist_def, valuationDist_def, valuationDist_def]
  linarith

/-- Any monotone valuation on a lattice induces a `PseudoMetricSpace` via
`PaperLib.Order.valuationDist`. -/
@[expose, instance_reducible]
noncomputable def IsValuation.pseudoMetricSpace {v : α → ℝ} (hv : IsValuation v)
    (hm : Monotone v) : PseudoMetricSpace α where
  dist := valuationDist v
  dist_self := valuationDist_self v
  dist_comm := valuationDist_comm v
  dist_triangle := hv.valuationDist_triangle hm
  edist_dist x y := (ENNReal.coe_nnreal_eq _).symm

/-- Any strictly monotone valuation on a lattice forces the lattice to be modular. -/
theorem IsValuation.isModularLattice {v : α → ℝ} (hv : IsValuation v)
    (hs : StrictMono v) : IsModularLattice α where
  sup_inf_le_assoc_of_le {x} y {z} hxz := by
    have hle : x ⊔ y ⊓ z ≤ (x ⊔ y) ⊓ z :=
      le_inf (sup_le le_sup_left (inf_le_left.trans le_sup_right)) (sup_le hxz inf_le_right)
    have hv1 : v ((x ⊔ y) ⊓ z) = v (x ⊔ y) + v z - v (y ⊔ z) := by
      have hsup : (x ⊔ y) ⊔ z = y ⊔ z := by
        rw [sup_assoc, sup_comm y z, ← sup_assoc, sup_eq_right.mpr hxz, sup_comm]
      have h1 := hv (x ⊔ y) z
      rw [hsup] at h1
      linarith
    have hv2 : v (x ⊔ y ⊓ z) = v x + v (y ⊓ z) - v (x ⊓ y) := by
      have hinf : x ⊓ (y ⊓ z) = x ⊓ y := by
        rw [← inf_assoc, inf_comm x y, inf_assoc, inf_eq_left.mpr hxz, inf_comm]
      have h2 := hv x (y ⊓ z)
      rw [hinf] at h2
      linarith
    have heq : v (x ⊔ y ⊓ z) = v ((x ⊔ y) ⊓ z) := by
      linarith [hv x y, hv y z]
    by_contra hnot
    exact (hs (lt_of_le_not_ge hle hnot)).ne heq

/-- `valuationDist v f g = 0 ↔ f = g` holds for all `f, g` iff `v` is strictly monotone. -/
theorem valuationDist_eq_zero_iff_strictMono {v : α → ℝ} (hm : Monotone v) :
    (∀ f g : α, valuationDist v f g = 0 → f = g) ↔ StrictMono v := by
  refine ⟨fun hsep f g hfg ↦ ?_, fun hs f g h0 ↦ ?_⟩
  · refine lt_of_le_of_ne (hm hfg.le) fun heq ↦ hfg.ne (hsep f g ?_)
    rw [valuationDist_of_le hfg.le, heq, sub_self]
  · rw [valuationDist_def] at h0
    have hinf_sup : f ⊓ g = f ⊔ g := by
      by_contra hne
      have hlt : f ⊓ g < f ⊔ g := lt_of_le_of_ne inf_le_sup hne
      linarith [hs hlt]
    exact le_antisymm ((le_sup_left.trans_eq hinf_sup.symm).trans inf_le_right)
      ((le_sup_right.trans_eq hinf_sup.symm).trans inf_le_left)

/-- A strictly monotone valuation on a lattice induces a `MetricSpace` via
`PaperLib.Order.valuationDist`. -/
@[expose, instance_reducible]
noncomputable def IsValuation.metricSpace {v : α → ℝ} (hv : IsValuation v)
    (hs : StrictMono v) : MetricSpace α :=
  { hv.pseudoMetricSpace hs.monotone with
    eq_of_dist_eq_zero := fun {f g} h ↦ by
      change valuationDist v f g = 0 at h
      exact (valuationDist_eq_zero_iff_strictMono hs.monotone).mpr hs f g h }

end Valuations

/-! ### Difference valuations -/

section DiffValuations

variable {α : Type*}

/-- A real-valued function `w : α → α → ℝ` on a lattice `α` is a *difference valuation* if it
satisfies the cut law `w f g = w f (g ⊔ h) + w (f ⊓ h) g` for all `f, g, h : α`. -/
@[expose]
def IsDiffValuation [Lattice α] (w : α → α → ℝ) : Prop :=
  ∀ f g h : α, w f g = w f (g ⊔ h) + w (f ⊓ h) g

/-- Definitional unfolding of `PaperLib.Order.IsDiffValuation`. -/
lemma isDiffValuation_def [Lattice α] (w : α → α → ℝ) :
    IsDiffValuation w = ∀ f g h : α, w f g = w f (g ⊔ h) + w (f ⊓ h) g := rfl

/-- Characterization of `PaperLib.Order.IsDiffValuation`. -/
lemma isDiffValuation_iff [Lattice α] {w : α → α → ℝ} :
    IsDiffValuation w ↔ ∀ f g h : α, w f g = w f (g ⊔ h) + w (f ⊓ h) g := Iff.rfl

/-- A difference valuation is *isotone* if all its values are nonnegative. -/
@[expose]
def IsDiffValuation.IsIsotone (w : α → α → ℝ) : Prop :=
  ∀ f g : α, 0 ≤ w f g

/-- A difference valuation is *positive* if it is isotone and `w f g = 0 → f ≤ g`. -/
@[expose]
def IsDiffValuation.IsPositive [LE α] (w : α → α → ℝ) : Prop :=
  IsDiffValuation.IsIsotone w ∧ ∀ f g : α, w f g = 0 → f ≤ g

/-- Definitional unfolding of `PaperLib.Order.IsDiffValuation.IsIsotone`. -/
lemma isDiffValuation_isIsotone_def (w : α → α → ℝ) :
    IsDiffValuation.IsIsotone w = ∀ f g : α, 0 ≤ w f g := rfl

/-- Definitional unfolding of `PaperLib.Order.IsDiffValuation.IsPositive`. -/
lemma isDiffValuation_isPositive_def [LE α] (w : α → α → ℝ) :
    IsDiffValuation.IsPositive w =
      (IsDiffValuation.IsIsotone w ∧ ∀ f g : α, w f g = 0 → f ≤ g) := rfl

/-- The difference function `w(f, g) = v f - v (f ⊓ g)` induced by `v : α → ℝ`. -/
@[expose]
def diffOfValuation [Lattice α] (v : α → ℝ) (f g : α) : ℝ :=
  v f - v (f ⊓ g)

/-- Definitional unfolding of `PaperLib.Order.diffOfValuation`. -/
lemma diffOfValuation_def [Lattice α] (v : α → ℝ) (f g : α) :
    diffOfValuation v f g = v f - v (f ⊓ g) := rfl

/-- Symmetric distance `w f g + w g f` associated to a difference valuation `w`. -/
@[expose]
def diffValuationDist (w : α → α → ℝ) (f g : α) : ℝ :=
  w f g + w g f

/-- Definitional unfolding of `PaperLib.Order.diffValuationDist`. -/
lemma diffValuationDist_def (w : α → α → ℝ) (f g : α) :
    diffValuationDist w f g = w f g + w g f := rfl

section DiffProps

variable [Lattice α]

/-- Any difference valuation vanishes whenever `f ≤ g`. -/
theorem IsDiffValuation.le_eq_zero {w : α → α → ℝ} (hw : IsDiffValuation w)
    {f g : α} (hfg : f ≤ g) : w f g = 0 := by
  have hcut := hw f g f
  rw [inf_idem, sup_eq_left.mpr hfg] at hcut
  linarith

lemma IsDiffValuation.self {w : α → α → ℝ} (hw : IsDiffValuation w) (f : α) :
    w f f = 0 :=
  hw.le_eq_zero le_rfl

/-- Cut-law simplification `w (f ⊔ g) g = w f g`. -/
theorem IsDiffValuation.sup_left_eq {w : α → α → ℝ} (hw : IsDiffValuation w) (f g : α) :
    w (f ⊔ g) g = w f g := by
  have hcut := hw (f ⊔ g) g f
  have h1 : g ⊔ f = f ⊔ g := sup_comm g f
  have h2 : (f ⊔ g) ⊓ f = f := inf_eq_right.mpr le_sup_left
  rw [h1, hw.le_eq_zero le_rfl, zero_add, h2] at hcut
  exact hcut

/-- Cut-law simplification `w f (f ⊓ g) = w f g`. -/
theorem IsDiffValuation.inf_right_eq {w : α → α → ℝ} (hw : IsDiffValuation w) (f g : α) :
    w f (f ⊓ g) = w f g := by
  have hcut := hw f (f ⊓ g) g
  have h1 : (f ⊓ g) ⊔ g = g := sup_eq_right.mpr inf_le_right
  have h2 : f ⊓ g ≤ f ⊓ g := le_rfl
  rw [h1, hw.le_eq_zero h2, add_zero] at hcut
  exact hcut

/-- Monotonicity of an isotone difference valuation in its first argument. -/
theorem IsDiffValuation.le_left {w : α → α → ℝ} (hw : IsDiffValuation w)
    (hiso : IsDiffValuation.IsIsotone w) {f₁ f₂ : α} (h : f₁ ≤ f₂) (g : α) :
    w f₁ g ≤ w f₂ g := by
  have hcut := hw f₂ g f₁
  rw [inf_eq_right.mpr h] at hcut
  linarith [hiso f₂ (g ⊔ f₁)]

/-- Antitonicity of an isotone difference valuation in its second argument. -/
theorem IsDiffValuation.le_right {w : α → α → ℝ} (hw : IsDiffValuation w)
    (hiso : IsDiffValuation.IsIsotone w) (f : α) {g₁ g₂ : α} (h : g₁ ≤ g₂) :
    w f g₂ ≤ w f g₁ := by
  have hcut := hw f g₁ g₂
  rw [sup_eq_right.mpr h] at hcut
  linarith [hiso (f ⊓ g₂) g₁]

/-- Triangle inequality `w f h ≤ w f g + w g h` for an isotone difference valuation. -/
theorem IsDiffValuation.triangle {w : α → α → ℝ} (hw : IsDiffValuation w)
    (hiso : IsDiffValuation.IsIsotone w) (f g h : α) :
    w f h ≤ w f g + w g h := by
  have hcut := hw f h g
  have h1 : w f (h ⊔ g) ≤ w f g := hw.le_right hiso f le_sup_right
  have h2 : w (f ⊓ g) h ≤ w g h := hw.le_left hiso inf_le_right h
  linarith

/-- Any isotone difference valuation on a lattice induces a `PseudoMetricSpace`. -/
@[expose, instance_reducible]
noncomputable def IsDiffValuation.pseudoMetricSpace {w : α → α → ℝ}
    (hw : IsDiffValuation w) (hiso : IsDiffValuation.IsIsotone w) : PseudoMetricSpace α where
  dist := diffValuationDist w
  dist_self f := by simp [diffValuationDist_def, hw.self]
  dist_comm f g := by simp [diffValuationDist_def, add_comm]
  dist_triangle x y z := by
    simp only [diffValuationDist_def]
    linarith [hw.triangle hiso x y z, hw.triangle hiso z y x]
  edist_dist x y := (ENNReal.coe_nnreal_eq _).symm

/-- `diffValuationDist w` separates points iff `w` is positive (given isotonicity). -/
theorem IsDiffValuation.diffValuationDist_eq_zero_iff_isPositive {w : α → α → ℝ}
    (hw : IsDiffValuation w) (hiso : IsDiffValuation.IsIsotone w) :
    (∀ f g : α, diffValuationDist w f g = 0 → f = g) ↔ IsDiffValuation.IsPositive w := by
  refine ⟨fun hsep ↦ ⟨hiso, fun f g hw0 ↦ ?_⟩, fun ⟨_, hpos⟩ f g h0 ↦ ?_⟩
  · have hfg : diffValuationDist w f (f ⊓ g) = 0 := by
      rw [diffValuationDist_def, hw.inf_right_eq, hw0, hw.le_eq_zero inf_le_left, add_zero]
    exact (hsep f (f ⊓ g) hfg).le.trans inf_le_right
  · rw [diffValuationDist_def] at h0
    have hwfg : w f g = 0 := by linarith [hiso f g, hiso g f]
    have hwgf : w g f = 0 := by linarith [hiso f g, hiso g f]
    exact le_antisymm (hpos f g hwfg) (hpos g f hwgf)

/-- A positive difference valuation on a lattice induces a `MetricSpace`. -/
@[expose, instance_reducible]
noncomputable def IsDiffValuation.metricSpace {w : α → α → ℝ}
    (hw : IsDiffValuation w) (hpos : IsDiffValuation.IsPositive w) : MetricSpace α :=
  { hw.pseudoMetricSpace hpos.1 with
    eq_of_dist_eq_zero := fun {f g} h ↦ by
      change diffValuationDist w f g = 0 at h
      exact (hw.diffValuationDist_eq_zero_iff_isPositive hpos.1).mpr hpos f g h }

/-- On any lattice, `valuationDist v` equals `diffValuationDist (diffOfValuation v)` for a
valuation `v`. -/
theorem IsValuation.valuationDist_eq_diffValuationDist {v : α → ℝ} (hv : IsValuation v)
    (f g : α) :
    valuationDist v f g = diffValuationDist (diffOfValuation v) f g := by
  rw [valuationDist_def, diffValuationDist_def, diffOfValuation_def, diffOfValuation_def,
    inf_comm g f]
  linarith [hv f g]

end DiffProps

section DistribCorrespondence

variable [DistribLattice α]

/-- On a distributive lattice, `diffOfValuation v` is a difference valuation whenever `v` is a
valuation. -/
theorem IsValuation.diffOfValuation_isDiffValuation {v : α → ℝ} (hv : IsValuation v) :
    IsDiffValuation (diffOfValuation v) := by
  intro f g h
  rw [diffOfValuation_def, diffOfValuation_def, diffOfValuation_def, inf_sup_left]
  have hmod := hv (f ⊓ g) (f ⊓ h)
  have hinf : (f ⊓ g) ⊓ (f ⊓ h) = f ⊓ h ⊓ g := by ac_rfl
  rw [hinf] at hmod
  linarith

/-- On a distributive lattice, `diffOfValuation v` is isotone iff `v` is monotone. -/
theorem diffOfValuation_isIsotone_iff (v : α → ℝ) :
    IsDiffValuation.IsIsotone (diffOfValuation v) ↔ Monotone v := by
  refine ⟨fun h f g hfg ↦ ?_, fun hm f g ↦ ?_⟩
  · have h' := h g f
    rw [diffOfValuation_def, inf_comm g f, inf_eq_left.mpr hfg] at h'
    linarith
  · rw [diffOfValuation_def]
    exact sub_nonneg.mpr (hm inf_le_left)

/-- On a distributive lattice, `diffOfValuation v` is positive iff `v` is strictly monotone. -/
theorem diffOfValuation_isPositive_iff (v : α → ℝ) :
    IsDiffValuation.IsPositive (diffOfValuation v) ↔ StrictMono v := by
  refine ⟨fun ⟨hiso, hsep⟩ f g hfg ↦ ?_,
    fun hs ↦ ⟨(diffOfValuation_isIsotone_iff v).mpr hs.monotone, fun f g h0 ↦ ?_⟩⟩
  · have hm := (diffOfValuation_isIsotone_iff v).mp hiso
    refine lt_of_le_of_ne (hm hfg.le) fun heq ↦ hfg.not_ge (hsep g f ?_)
    rw [diffOfValuation_def, inf_comm g f, inf_eq_left.mpr hfg.le, heq, sub_self]
  · rw [diffOfValuation_def, sub_eq_zero] at h0
    by_contra hnot
    have hlt : f ⊓ g < f := lt_of_le_of_ne inf_le_left fun heq ↦ hnot (heq ▸ inf_le_right)
    exact (hs hlt).ne h0.symm

/-- A difference valuation `w` on a distributive lattice with bottom recovers a valuation
`v f = w f ⊥ + c`. -/
theorem IsDiffValuation.toValuation [OrderBot α] {w : α → α → ℝ} (hw : IsDiffValuation w)
    (c : ℝ) :
    IsValuation (fun f ↦ w f ⊥ + c) := by
  intro f g
  have h1 := hw f ⊥ g
  rw [bot_sup_eq] at h1
  have h2 := hw (f ⊔ g) ⊥ g
  rw [bot_sup_eq, hw.sup_left_eq, inf_eq_right.mpr le_sup_right] at h2
  dsimp only
  linarith

/-- On a distributive lattice with bottom, `diffOfValuation (fun f ↦ w f ⊥ + c) = w`. -/
theorem IsDiffValuation.diffOfValuation_toValuation [OrderBot α] {w : α → α → ℝ}
    (hw : IsDiffValuation w) (c : ℝ) :
    diffOfValuation (fun f ↦ w f ⊥ + c) = w := by
  ext f g
  rw [diffOfValuation_def]
  have hcut := hw f ⊥ g
  rw [bot_sup_eq] at hcut
  linarith

/-- Any valuation `v` on a distributive lattice with bottom sharing `diffOfValuation v = w`
satisfies `v f = w f ⊥ + v ⊥`. -/
theorem IsDiffValuation.eq_add_bot_of_diffOfValuation_eq [OrderBot α] {w : α → α → ℝ}
    {v : α → ℝ} (hvw : diffOfValuation v = w) (f : α) :
    v f = w f ⊥ + v ⊥ := by
  have h := congrFun (congrFun hvw f) ⊥
  rw [diffOfValuation_def, inf_bot_eq] at h
  linarith

end DistribCorrespondence

end DiffValuations

/-! ### Characterization of `d`-irreducibility for valuation metrics -/

section ChainCharacterization

variable {α : Type*}

/-- Lower-set reduction for valuation metrics on a distributive lattice:
`p` is `d_v`-irreducible iff `min (d_v p f) (d_v p g) ≤ d_v p (f ⊔ g)` holds for all
`f, g < p`, in which case equality holds on `Set.Iio p`. -/
theorem IsValuation.isDistIrredOn_iff_forall_Iio [DistribLattice α] {v : α → ℝ}
    (hv : IsValuation v) (hm : Monotone v) (p : α) :
    Metric.IsDistIrredOn (valuationDist v) p ↔
      ∀ f < p, ∀ g < p,
        min (valuationDist v p f) (valuationDist v p g) ≤ valuationDist v p (f ⊔ g) := by
  refine ⟨fun hp f _ g _ ↦ hp f g, fun h f g ↦ ?_⟩
  by_cases hpf : p ≤ f
  · have hle : valuationDist v p f ≤ valuationDist v p (f ⊔ g) := by
      rw [valuationDist_of_le hpf, valuationDist_of_le (hpf.trans le_sup_left)]
      exact sub_le_sub_right (hm le_sup_left) _
    exact (min_le_left _ _).trans hle
  · by_cases hpg : p ≤ g
    · have hle : valuationDist v p g ≤ valuationDist v p (f ⊔ g) := by
        rw [valuationDist_of_le hpg, valuationDist_of_le (hpg.trans le_sup_right)]
        exact sub_le_sub_right (hm le_sup_right) _
      exact (min_le_right _ _).trans hle
    · have hfp_lt : f ⊓ p < p :=
        lt_of_le_of_ne inf_le_right fun heq ↦ hpf (heq.symm.trans_le inf_le_left)
      have hgp_lt : g ⊓ p < p :=
        lt_of_le_of_ne inf_le_right fun heq ↦ hpg (heq.symm.trans_le inf_le_left)
      have hdown := h (f ⊓ p) hfp_lt (g ⊓ p) hgp_lt
      have hw := hv.diffOfValuation_isDiffValuation
      have hiso := (diffOfValuation_isIsotone_iff v).mpr hm
      set w := diffOfValuation v
      have hd_eq : ∀ x : α, valuationDist v p x = w p x + w x p := fun x ↦
        hv.valuationDist_eq_diffValuationDist p x
      have hd_inf : ∀ x : α, valuationDist v p (x ⊓ p) = w p x := fun x ↦ by
        rw [valuationDist_comm, valuationDist_of_le inf_le_right, inf_comm x p]
        rfl
      have hfg_inf : (f ⊓ p) ⊔ (g ⊓ p) = (f ⊔ g) ⊓ p := by
        rw [inf_sup_right]
      rw [hd_inf f, hd_inf g, hfg_inf, hd_inf (f ⊔ g)] at hdown
      have hmax_le : max (w f p) (w g p) ≤ w (f ⊔ g) p :=
        max_le (hw.le_left hiso le_sup_left p) (hw.le_left hiso le_sup_right p)
      have hmin_add : min (w p f + w f p) (w p g + w g p) ≤
          min (w p f) (w p g) + max (w f p) (w g p) := by
        rcases le_total (w p f) (w p g) with hle | hle
        · rw [min_eq_left hle]
          refine (min_le_left _ _).trans ?_
          gcongr
          exact le_max_left _ _
        · rw [min_eq_right hle]
          refine (min_le_right _ _).trans ?_
          gcongr
          exact le_max_right _ _
      rw [hd_eq f, hd_eq g, hd_eq (f ⊔ g)]
      linarith

/-- On `Set.Iio p`, any `d_v`-irreducible element satisfies exact equality
`min (d_v p f) (d_v p g) = d_v p (f ⊔ g)` for an isotone valuation `v`. -/
theorem min_valuationDist_eq_sup_of_lt {v : α → ℝ} [Lattice α]
    (hm : Monotone v) {p f g : α}
    (hp : Metric.IsDistIrredOn (valuationDist v) p) (hf : f < p) (hg : g < p) :
    min (valuationDist v p f) (valuationDist v p g) = valuationDist v p (f ⊔ g) := by
  refine le_antisymm (hp f g) (le_min ?_ ?_)
  · rw [valuationDist_comm v p (f ⊔ g), valuationDist_comm v p f,
      valuationDist_of_le (sup_le hf.le hg.le), valuationDist_of_le hf.le]
    exact sub_le_sub_left (hm le_sup_left) _
  · rw [valuationDist_comm v p (f ⊔ g), valuationDist_comm v p g,
      valuationDist_of_le (sup_le hf.le hg.le), valuationDist_of_le hg.le]
    exact sub_le_sub_left (hm le_sup_right) _

/-- Infinite lower-set reduction for valuation metrics on a completely distributive lattice:
`p` is completely `d_v`-irreducible iff the infimum-supremum inequality holds for every nonempty
subset of `Set.Iio p`. -/
theorem IsValuation.isCompleteDistIrredOn_iff_forall_Iio [CompleteDistribLattice α]
    {v : α → ℝ} (hv : IsValuation v) (hm : Monotone v) (p : α) :
    Metric.IsCompleteDistIrredOn (valuationDist v) p ↔
      ∀ S : Set α, S.Nonempty → (∀ f ∈ S, f < p) →
        sInf ((fun f ↦ valuationDist v p f) '' S) ≤ valuationDist v p (sSup S) := by
  refine ⟨fun hp S hS _ ↦ hp S hS, fun h S hS ↦ ?_⟩
  by_cases hle_ex : ∃ f ∈ S, p ≤ f
  · obtain ⟨f, hfS, hpf⟩ := hle_ex
    have hbdd : BddBelow ((fun g ↦ valuationDist v p g) '' S) :=
      ⟨0, by rintro _ ⟨g, _, rfl⟩; exact valuationDist_nonneg hm p g⟩
    have hmono : valuationDist v p f ≤ valuationDist v p (sSup S) := by
      rw [valuationDist_of_le hpf, valuationDist_of_le (hpf.trans (le_sSup hfS))]
      exact sub_le_sub_right (hm (le_sSup hfS)) _
    exact (csInf_le hbdd ⟨f, hfS, rfl⟩).trans hmono
  · push Not at hle_ex
    let T : Set α := (fun f ↦ f ⊓ p) '' S
    have hT_ne : T.Nonempty := hS.image _
    have hT_lt : ∀ t ∈ T, t < p := by
      rintro _ ⟨f, hfS, rfl⟩
      exact lt_of_le_of_ne inf_le_right fun heq ↦ hle_ex f hfS (heq.symm.trans_le inf_le_left)
    have hdown := h T hT_ne hT_lt
    have hw := hv.diffOfValuation_isDiffValuation
    have hiso := (diffOfValuation_isIsotone_iff v).mpr hm
    set w := diffOfValuation v
    have hd_inf : ∀ x : α, valuationDist v p (x ⊓ p) = w p x := fun x ↦ by
      rw [valuationDist_comm, valuationDist_of_le inf_le_right, inf_comm x p]
      rfl
    have him_T : (fun t ↦ valuationDist v p t) '' T = (fun f ↦ w p f) '' S := by
      ext r
      simp only [T, Set.mem_image, exists_exists_and_eq_and]
      constructor
      · rintro ⟨f, hfS, rfl⟩; exact ⟨f, hfS, (hd_inf f).symm⟩
      · rintro ⟨f, hfS, rfl⟩; exact ⟨f, hfS, hd_inf f⟩
    have hsup_T : sSup T = sSup S ⊓ p := by
      rw [sSup_inf_eq]
      simp only [T, sSup_image]
    rw [him_T, hsup_T, hd_inf (sSup S)] at hdown
    have hbdd_S : BddBelow ((fun f ↦ valuationDist v p f) '' S) :=
      ⟨0, by rintro _ ⟨g, _, rfl⟩; exact valuationDist_nonneg hm p g⟩
    have hinf_add : sInf ((fun f ↦ valuationDist v p f) '' S) ≤
        sInf ((fun f ↦ w p f) '' S) + w (sSup S) p := by
      rw [← sub_le_iff_le_add]
      refine le_csInf (hS.image _) fun r ⟨f, hfS, hrf⟩ ↦ ?_
      rw [← hrf]
      have hd_f : valuationDist v p f = w p f + w f p :=
        hv.valuationDist_eq_diffValuationDist p f
      have hle_w : w f p ≤ w (sSup S) p := hw.le_left hiso (le_sSup hfS) p
      have hle_inf : sInf ((fun g ↦ valuationDist v p g) '' S) ≤ valuationDist v p f :=
        csInf_le hbdd_S ⟨f, hfS, rfl⟩
      linarith
    have hd_sup : valuationDist v p (sSup S) = w p (sSup S) + w (sSup S) p :=
      hv.valuationDist_eq_diffValuationDist p (sSup S)
    linarith

/-- On `Set.Iio p` in a complete lattice, any completely `d_v`-irreducible element satisfies
exact equality `sInf ((valuationDist v p) '' S) = valuationDist v p (sSup S)` for a
monotone valuation `v`. -/
theorem sInf_valuationDist_eq_sSup_of_lt [CompleteLattice α] {v : α → ℝ}
    (hm : Monotone v) {p : α} (hp : Metric.IsCompleteDistIrredOn (valuationDist v) p)
    {S : Set α} (hS : S.Nonempty) (hS_lt : ∀ f ∈ S, f < p) :
    sInf ((fun f ↦ valuationDist v p f) '' S) = valuationDist v p (sSup S) := by
  refine le_antisymm (hp S hS) (le_csInf (hS.image _) ?_)
  rintro _ ⟨f, hfS, rfl⟩
  dsimp only
  have hsup_le : sSup S ≤ p := sSup_le fun g hg ↦ (hS_lt g hg).le
  rw [valuationDist_comm v p (sSup S), valuationDist_comm v p f,
    valuationDist_of_le hsup_le, valuationDist_of_le (hS_lt f hfS).le]
  exact sub_le_sub_left (hm (le_sSup hfS)) _

/-- For a strictly monotone valuation on a distributive lattice, `p` is `d_v`-irreducible if and
only if its strictly lower set `Set.Iio p` is totally ordered (`IsChain (· ≤ ·) (Set.Iio p)`). -/
theorem IsValuation.isDistIrredOn_iff_isChain_Iio [DistribLattice α] {v : α → ℝ}
    (hv : IsValuation v) (hs : StrictMono v) (p : α) :
    Metric.IsDistIrredOn (valuationDist v) p ↔ IsChain (· ≤ ·) (Set.Iio p) := by
  have hm : Monotone v := hs.monotone
  refine ⟨fun hp f hf g hg _ ↦ ?_, fun hchain ↦ ?_⟩
  · have hw := hv.diffOfValuation_isDiffValuation
    have hpos := (diffOfValuation_isPositive_iff v).mpr hs
    set w := diffOfValuation v
    have heq := min_valuationDist_eq_sup_of_lt hm hp hf hg
    have hpf : valuationDist v p f = w p f := by
      rw [valuationDist_comm, valuationDist_of_le hf.le]
      dsimp [w]
      rw [diffOfValuation_def, inf_comm p f, inf_eq_left.mpr hf.le]
    have hpg : valuationDist v p g = w p g := by
      rw [valuationDist_comm, valuationDist_of_le hg.le]
      dsimp [w]
      rw [diffOfValuation_def, inf_comm p g, inf_eq_left.mpr hg.le]
    have hpfg : valuationDist v p (f ⊔ g) = w p (f ⊔ g) := by
      have hfgp : f ⊔ g ≤ p := sup_le hf.le hg.le
      rw [valuationDist_comm, valuationDist_of_le hfgp]
      dsimp [w]
      rw [diffOfValuation_def, inf_comm p (f ⊔ g), inf_eq_left.mpr hfgp]
    have hcf := hw p f g
    rw [inf_eq_right.mpr hg.le] at hcf
    have hcg := hw p g f
    rw [inf_eq_right.mpr hf.le, sup_comm g f] at hcg
    rw [hpf, hpg, hpfg, hcf, hcg] at heq
    have hmin_add : min (w p (f ⊔ g) + w g f) (w p (f ⊔ g) + w f g) =
        w p (f ⊔ g) + min (w g f) (w f g) := by
      rw [min_add_add_left]
    rw [hmin_add] at heq
    have hmin0 : min (w g f) (w f g) = 0 := by linarith
    rcases min_eq_iff.mp hmin0 with ⟨hgf, _⟩ | ⟨hfg, _⟩
    · exact Or.inr (hpos.2 g f hgf)
    · exact Or.inl (hpos.2 f g hfg)
  · rw [hv.isDistIrredOn_iff_forall_Iio hm]
    intro f hf g hg
    rcases hchain.total hf hg with hfg | hgf
    · rw [sup_eq_right.mpr hfg]; exact min_le_right _ _
    · rw [sup_eq_left.mpr hgf]; exact min_le_left _ _

end ChainCharacterization

end Order

end PaperLib
