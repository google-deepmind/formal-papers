module

public import Mathlib.Analysis.Normed.Module.Dual
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.Ordered
public import Mathlib.Topology.UnitInterval

import Mathlib.MeasureTheory.Measure.RegularityCompacts
import TauCeti.MeasureTheory.Integral.RieszMarkovKakutani.Compact

/-!
# Dual Jordan Decomposition and Regular Borel Measures on $C(Z, \mathbb{R})$

This module establishes universal continuous factorization across surjections from compact spaces
onto Hausdorff spaces, the Riesz–Kantorovich Jordan decomposition of continuous linear functionals
on $C(Z, \mathbb{R})$ over compact spaces $Z$, the resulting representation by pairs of finite
regular Borel measures when $Z$ is compact Hausdorff, and nontrivial positive and non-positivity
witnesses on the unit interval:

1. **Compact-to-$T_2$ quotient factorization**
   (`Continuous.existsUnique_comp_eq_of_surjective_of_compactSpace`): any continuous map out of a
   compact space $X$ that is constant on the fibers of a continuous surjection onto a Hausdorff
   space $Y$ factors uniquely through a continuous map on $Y$.
2. **Dual Jordan decomposition**
   (`ContinuousMap.dualPosPart`, `ContinuousMap.dualNegPart`): every continuous linear functional
   $\varphi \in C(Z, \mathbb{R})^*$ over a compact space $Z$ splits linearly as
   $\varphi = \varphi^+ - \varphi^-$ into two positive linear functionals on $C(Z, \mathbb{R})$.
3. **Regular Borel measure representation**
   (`ContinuousMap.exists_regular_measures_dual_eq`): when $Z$ is compact Hausdorff, every
   $\varphi \in C(Z, \mathbb{R})^*$ is represented as the difference of integrals against two
   finite regular Borel measures on $(Z, \mathcal{B}(Z))$.
4. **Unit-interval witnesses**
   (`ContinuousMap.exists_dualPosPart_pos_unitInterval`,
   `ContinuousMap.exists_dualNegPart_ne_zero_unitInterval`): concrete witnesses on
   `C(unitInterval, ℝ)` exhibiting strictly positive simultaneous Jordan parts and a non-positive
   continuous linear functional with nonzero negative Jordan part.

## Main declarations

* `Continuous.existsUnique_comp_eq_of_surjective_of_compactSpace`
* `ContinuousMap.dualPosPart`, `ContinuousMap.dualPosPart_def`,
  `ContinuousMap.dualPosPart_apply_of_nonneg`, `ContinuousMap.dualPosPart_nonneg`,
  `ContinuousMap.apply_le_dualPosPart`, `ContinuousMap.dualPosPart_zero`
* `ContinuousMap.dualNegPart`, `ContinuousMap.dualNegPart_def`,
  `ContinuousMap.dualNegPart_apply`, `ContinuousMap.dualNegPart_nonneg`,
  `ContinuousMap.apply_eq_dualPosPart_sub_dualNegPart`,
  `ContinuousMap.dualPosPart_sub_dualNegPart`, `ContinuousMap.dualNegPart_zero`
* `ContinuousMap.exists_regular_measures_dual_eq`
* `ContinuousMap.exists_dualPosPart_pos_unitInterval`
* `ContinuousMap.exists_dualNegPart_ne_zero_unitInterval`

## Source correspondence

* Classical functional analysis references:
  - F. Riesz, *Sur les opérations fonctionnelles linéaires*, C. R. Acad. Sci. Paris 149 (1909),
    974–977.
  - S. Kakutani, *Concrete representation of abstract $(M)$-spaces*, Ann. of Math. (2) 42 (1941),
    994–1024.
  - A. Grothendieck, *Critères de compacité dans les espaces fonctionnels généraux*, Amer. J.
    Math. 74 (1952), 168–186.

## References

* Oleksandr Maslyuchenko, Vadym Myronyk, Roman Ivasiuk, *Compact subspaces of the space of
  separately continuous functions with the cross-uniform topology*, arXiv:2406.05705 (2024)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Function MeasureTheory Set Topology

/-! ### 1. Compact-to-$T_2$ quotient continuous factorization -/

namespace Continuous

/-- Universal continuous factorization across a continuous surjection from a compact space onto a
Hausdorff space: if `α : X → Z` is continuous and constant on the fibers of a continuous
surjection `γ : X → Y` with `X` compact and `Y` Hausdorff, then there exists a unique continuous
map `β : Y → Z` such that `α = β ∘ γ`. -/
theorem existsUnique_comp_eq_of_surjective_of_compactSpace
    {X Y Z : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [T2Space Y] [TopologicalSpace Z]
    {α : X → Z} (hα : Continuous α) {γ : X → Y} (hγ : Continuous γ)
    (hγ_surj : Function.Surjective γ) (hfac : ∀ x x', γ x = γ x' → α x = α x') :
    ∃! β : Y → Z, Continuous β ∧ α = β ∘ γ := by
  have hq : Topology.IsQuotientMap (⟨γ, hγ⟩ : C(X, Y)) :=
    hγ.isClosedMap.isQuotientMap hγ hγ_surj
  let β : C(Y, Z) := hq.lift ⟨α, hα⟩ hfac
  have hcomp : α = ⇑β ∘ γ := by
    ext x
    exact (DFunLike.congr_fun (hq.lift_comp ⟨α, hα⟩ hfac) x).symm
  refine ⟨β, ⟨β.continuous, hcomp⟩, fun β' ⟨_, hβ'⟩ ↦ ?_⟩
  ext y
  obtain ⟨x, rfl⟩ := hγ_surj y
  calc
    β' (γ x) = (β' ∘ γ) x := rfl
    _ = α x := congrFun hβ'.symm x
    _ = (β ∘ γ) x := congrFun hcomp x
    _ = β (γ x) := rfl

end Continuous

/-! ### 2. Dual positive decomposition and regular Borel measures on `C(Z, ℝ)` -/

namespace ContinuousMap

section DualPosDecomposition

variable {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]

private def dualPosEnvelope (φ : StrongDual ℝ C(Z, ℝ)) (f : C(Z, ℝ)) : ℝ :=
  sSup {r : ℝ | ∃ g : C(Z, ℝ), 0 ≤ g ∧ g ≤ f ∧ φ g = r}

private lemma dualPosEnvelope_bddAbove (φ : StrongDual ℝ C(Z, ℝ)) (f : C(Z, ℝ)) :
    BddAbove {r : ℝ | ∃ g : C(Z, ℝ), 0 ≤ g ∧ g ≤ f ∧ φ g = r} := by
  refine ⟨‖φ‖ * ‖f‖, ?_⟩
  rintro _ ⟨g, hg0, hgf, rfl⟩
  have hgnorm : ‖g‖ ≤ ‖f‖ := by
    rw [ContinuousMap.norm_le _ (norm_nonneg f)]
    intro z
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ g z from hg0 z)]
    exact (hgf z).trans ((le_abs_self _).trans (ContinuousMap.norm_coe_le_norm f z))
  calc
    φ g ≤ |φ g| := le_abs_self _
    _ = ‖φ g‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖φ‖ * ‖g‖ := φ.le_opNorm g
    _ ≤ ‖φ‖ * ‖f‖ := mul_le_mul_of_nonneg_left hgnorm (norm_nonneg φ)

omit [CompactSpace Z] in
private lemma dualPosEnvelope_nonempty (φ : StrongDual ℝ C(Z, ℝ)) {f : C(Z, ℝ)} (hf : 0 ≤ f) :
    {r : ℝ | ∃ g : C(Z, ℝ), 0 ≤ g ∧ g ≤ f ∧ φ g = r}.Nonempty :=
  ⟨0, 0, le_rfl, hf, map_zero φ⟩

private lemma zero_le_dualPosEnvelope (φ : StrongDual ℝ C(Z, ℝ)) {f : C(Z, ℝ)} (hf : 0 ≤ f) :
    0 ≤ dualPosEnvelope φ f :=
  le_csSup (dualPosEnvelope_bddAbove φ f) ⟨0, le_rfl, hf, map_zero φ⟩

private lemma apply_le_dualPosEnvelope (φ : StrongDual ℝ C(Z, ℝ)) {f : C(Z, ℝ)} (hf : 0 ≤ f) :
    φ f ≤ dualPosEnvelope φ f :=
  le_csSup (dualPosEnvelope_bddAbove φ f) ⟨f, hf, le_rfl, rfl⟩

private lemma dualPosEnvelope_add (φ : StrongDual ℝ C(Z, ℝ)) {f₁ f₂ : C(Z, ℝ)}
    (hf₁ : 0 ≤ f₁) (hf₂ : 0 ≤ f₂) :
    dualPosEnvelope φ (f₁ + f₂) = dualPosEnvelope φ f₁ + dualPosEnvelope φ f₂ := by
  have hf12 : 0 ≤ f₁ + f₂ := fun z ↦ add_nonneg (hf₁ z) (hf₂ z)
  refine le_antisymm ?_ ?_
  · refine csSup_le (dualPosEnvelope_nonempty φ hf12) ?_
    rintro _ ⟨g, hg0, hgf, rfl⟩
    let g₁ : C(Z, ℝ) := g ⊓ f₁
    let g₂ : C(Z, ℝ) := g - g₁
    have hg₁0 : 0 ≤ g₁ := le_inf hg0 hf₁
    have hg₁f : g₁ ≤ f₁ := inf_le_right
    have hg₂0 : 0 ≤ g₂ := fun z ↦ sub_nonneg.mpr (min_le_left (g z) (f₁ z))
    have hg₂f : g₂ ≤ f₂ := fun z ↦ by
      have hgz : g z ≤ f₁ z + f₂ z := hgf z
      change g z - min (g z) (f₁ z) ≤ f₂ z
      rcases le_total (g z) (f₁ z) with h | h
      · rw [min_eq_left h, sub_self]
        exact hf₂ z
      · rw [min_eq_right h]
        linarith
    have hg_eq : g = g₁ + g₂ := (add_sub_cancel g₁ g).symm
    rw [hg_eq, map_add]
    exact add_le_add
      (le_csSup (dualPosEnvelope_bddAbove φ f₁) ⟨g₁, hg₁0, hg₁f, rfl⟩)
      (le_csSup (dualPosEnvelope_bddAbove φ f₂) ⟨g₂, hg₂0, hg₂f, rfl⟩)
  · rw [← le_sub_iff_add_le]
    refine csSup_le (dualPosEnvelope_nonempty φ hf₁) ?_
    rintro _ ⟨g₁, hg₁0, hg₁f, rfl⟩
    rw [le_sub_iff_add_le, add_comm, ← le_sub_iff_add_le]
    refine csSup_le (dualPosEnvelope_nonempty φ hf₂) ?_
    rintro _ ⟨g₂, hg₂0, hg₂f, rfl⟩
    rw [le_sub_iff_add_le, add_comm, ← map_add]
    exact le_csSup (dualPosEnvelope_bddAbove φ (f₁ + f₂))
      ⟨g₁ + g₂, fun z ↦ add_nonneg (hg₁0 z) (hg₂0 z),
        fun z ↦ add_le_add (hg₁f z) (hg₂f z), rfl⟩

private lemma dualPosEnvelope_smul (φ : StrongDual ℝ C(Z, ℝ)) {c : ℝ} (hc : 0 ≤ c)
    {f : C(Z, ℝ)} (hf : 0 ≤ f) :
    dualPosEnvelope φ (c • f) = c * dualPosEnvelope φ f := by
  rcases hc.eq_or_lt with rfl | hc_pos
  · simp only [zero_smul, zero_mul, dualPosEnvelope]
    refine le_antisymm (csSup_le (dualPosEnvelope_nonempty φ le_rfl) ?_)
      (le_csSup (dualPosEnvelope_bddAbove φ 0) ⟨0, le_rfl, le_rfl, map_zero φ⟩)
    rintro _ ⟨g, hg0, hgf, rfl⟩
    have hg : g = 0 := le_antisymm hgf hg0
    simp [hg]
  · have hcf : 0 ≤ c • f := fun z ↦ mul_nonneg hc (hf z)
    refine le_antisymm ?_ ?_
    · refine csSup_le (dualPosEnvelope_nonempty φ hcf) ?_
      rintro _ ⟨g, hg0, hgf, rfl⟩
      have h1 : 0 ≤ c⁻¹ • g := fun z ↦ mul_nonneg (inv_nonneg.mpr hc) (hg0 z)
      have h2 : c⁻¹ • g ≤ f := fun z ↦ by
        change c⁻¹ * g z ≤ f z
        rw [inv_mul_le_iff₀ hc_pos]
        exact hgf z
      have hle := le_csSup (dualPosEnvelope_bddAbove φ f) ⟨c⁻¹ • g, h1, h2, rfl⟩
      rw [map_smul, smul_eq_mul, inv_mul_le_iff₀ hc_pos] at hle
      exact hle
    · rw [← le_div_iff₀' hc_pos]
      refine csSup_le (dualPosEnvelope_nonempty φ hf) ?_
      rintro _ ⟨g, hg0, hgf, rfl⟩
      rw [le_div_iff₀' hc_pos, ← smul_eq_mul, ← map_smul]
      exact le_csSup (dualPosEnvelope_bddAbove φ (c • f))
        ⟨c • g, fun z ↦ mul_nonneg hc (hg0 z),
          fun z ↦ mul_le_mul_of_nonneg_left (hgf z) hc, rfl⟩

/-- Jordan positive linear part `φ⁺ : C(Z, ℝ) →ₗ[ℝ] ℝ` of a continuous linear functional
`φ : StrongDual ℝ C(Z, ℝ)` on a compact space `Z`, defined on nonnegative functions by
`sup {φ g | 0 ≤ g ≤ f}` and extended linearly to all of `C(Z, ℝ)`. -/
def dualPosPart (φ : StrongDual ℝ C(Z, ℝ)) : C(Z, ℝ) →ₗ[ℝ] ℝ where
  toFun f :=
    sSup {r : ℝ | ∃ g : C(Z, ℝ), 0 ≤ g ∧ g ≤ f ⊔ 0 ∧ φ g = r} -
      sSup {r : ℝ | ∃ g : C(Z, ℝ), 0 ≤ g ∧ g ≤ (-f) ⊔ 0 ∧ φ g = r}
  map_add' f g := by
    have hpos (h : C(Z, ℝ)) : h = (h ⊔ 0) - ((-h) ⊔ 0) := by
      ext z
      change h z = max (h z) 0 - max (-h z) 0
      rcases le_total 0 (h z) with hz | hz
      · rw [max_eq_left hz, max_eq_right (neg_nonpos.mpr hz), sub_zero]
      · rw [max_eq_right hz, max_eq_left (neg_nonneg.mpr hz), zero_sub, neg_neg]
    have hbal : ((f + g) ⊔ 0) + ((-f) ⊔ 0) + ((-g) ⊔ 0) =
        ((-(f + g)) ⊔ 0) + (f ⊔ 0) + (g ⊔ 0) := by
      ext z
      have h1 := DFunLike.congr_fun (hpos f) z
      have h2 := DFunLike.congr_fun (hpos g) z
      have h3 := DFunLike.congr_fun (hpos (f + g)) z
      change ((f + g) ⊔ 0) z + ((-f) ⊔ 0) z + ((-g) ⊔ 0) z =
        ((-(f + g)) ⊔ 0) z + (f ⊔ 0) z + (g ⊔ 0) z
      change f z = (f ⊔ 0) z - ((-f) ⊔ 0) z at h1
      change g z = (g ⊔ 0) z - ((-g) ⊔ 0) z at h2
      change f z + g z = ((f + g) ⊔ 0) z - ((-(f + g)) ⊔ 0) z at h3
      linarith
    have hnn (u v : C(Z, ℝ)) : 0 ≤ (u ⊔ 0) + (v ⊔ 0) :=
      fun z ↦ add_nonneg ((le_sup_right : (0 : C(Z, ℝ)) ≤ u ⊔ 0) z)
        ((le_sup_right : (0 : C(Z, ℝ)) ≤ v ⊔ 0) z)
    have heq := congrArg (dualPosEnvelope φ) hbal
    rw [dualPosEnvelope_add φ (hnn _ _) le_sup_right,
      dualPosEnvelope_add φ le_sup_right le_sup_right,
      dualPosEnvelope_add φ (hnn _ _) le_sup_right,
      dualPosEnvelope_add φ le_sup_right le_sup_right] at heq
    change dualPosEnvelope φ ((f + g) ⊔ 0) - dualPosEnvelope φ ((-(f + g)) ⊔ 0) =
      (dualPosEnvelope φ (f ⊔ 0) - dualPosEnvelope φ ((-f) ⊔ 0)) +
        (dualPosEnvelope φ (g ⊔ 0) - dualPosEnvelope φ ((-g) ⊔ 0))
    linarith
  map_smul' c f := by
    simp only [RingHom.id_apply, smul_eq_mul]
    change dualPosEnvelope φ ((c • f) ⊔ 0) - dualPosEnvelope φ ((-(c • f)) ⊔ 0) =
      c * (dualPosEnvelope φ (f ⊔ 0) - dualPosEnvelope φ ((-f) ⊔ 0))
    rcases le_total 0 c with hc | hc
    · have h1 : (c • f) ⊔ 0 = c • (f ⊔ 0) := by
        ext z
        change max (c * f z) 0 = c * max (f z) 0
        rw [mul_max_of_nonneg (f z) 0 hc, mul_zero]
      have h2 : (-(c • f)) ⊔ 0 = c • ((-f) ⊔ 0) := by
        ext z
        change max (-(c * f z)) 0 = c * max (-f z) 0
        rw [mul_max_of_nonneg (-f z) 0 hc, mul_zero, mul_neg]
      rw [h1, h2, dualPosEnvelope_smul φ hc le_sup_right,
        dualPosEnvelope_smul φ hc le_sup_right]
      ring
    · have hnc : 0 ≤ -c := neg_nonneg.mpr hc
      have h1 : (c • f) ⊔ 0 = (-c) • ((-f) ⊔ 0) := by
        ext z
        change max (c * f z) 0 = (-c) * max (-f z) 0
        rw [mul_max_of_nonneg (-f z) 0 hnc, mul_zero, neg_mul, mul_neg, neg_neg]
      have h2 : (-(c • f)) ⊔ 0 = (-c) • (f ⊔ 0) := by
        ext z
        change max (-(c * f z)) 0 = (-c) * max (f z) 0
        rw [mul_max_of_nonneg (f z) 0 hnc, mul_zero, neg_mul]
      rw [h1, h2, dualPosEnvelope_smul φ hnc le_sup_right,
        dualPosEnvelope_smul φ hnc le_sup_right]
      ring

/-- Definitional formula for `ContinuousMap.dualPosPart`. -/
theorem dualPosPart_def (φ : StrongDual ℝ C(Z, ℝ)) (f : C(Z, ℝ)) :
    dualPosPart φ f =
      sSup {r : ℝ | ∃ g : C(Z, ℝ), 0 ≤ g ∧ g ≤ f ⊔ 0 ∧ φ g = r} -
        sSup {r : ℝ | ∃ g : C(Z, ℝ), 0 ≤ g ∧ g ≤ (-f) ⊔ 0 ∧ φ g = r} := by
  rfl

/-- On a nonnegative function `f ≥ 0`, `dualPosPart φ f` equals `sup {φ g | 0 ≤ g ≤ f}`. -/
theorem dualPosPart_apply_of_nonneg (φ : StrongDual ℝ C(Z, ℝ)) {f : C(Z, ℝ)} (hf : 0 ≤ f) :
    dualPosPart φ f = sSup {r : ℝ | ∃ g : C(Z, ℝ), 0 ≤ g ∧ g ≤ f ∧ φ g = r} := by
  change dualPosEnvelope φ (f ⊔ 0) - dualPosEnvelope φ ((-f) ⊔ 0) = dualPosEnvelope φ f
  have h1 : f ⊔ 0 = f := sup_eq_left.mpr hf
  have h2 : (-f) ⊔ 0 = 0 := sup_eq_right.mpr fun z ↦ neg_nonpos.mpr (hf z)
  have h0 : dualPosEnvelope φ 0 = 0 := by
    simpa using dualPosEnvelope_smul φ le_rfl (le_rfl : (0 : C(Z, ℝ)) ≤ 0)
  rw [h1, h2, h0, sub_zero]

/-- `ContinuousMap.dualPosPart φ` is nonnegative on nonnegative functions. -/
theorem dualPosPart_nonneg (φ : StrongDual ℝ C(Z, ℝ)) {f : C(Z, ℝ)} (hf : 0 ≤ f) :
    0 ≤ dualPosPart φ f := by
  rw [dualPosPart_apply_of_nonneg φ hf]
  exact zero_le_dualPosEnvelope φ hf

/-- On nonnegative functions `f ≥ 0`, `φ f ≤ dualPosPart φ f`. -/
theorem apply_le_dualPosPart (φ : StrongDual ℝ C(Z, ℝ)) {f : C(Z, ℝ)} (hf : 0 ≤ f) :
    φ f ≤ dualPosPart φ f := by
  rw [dualPosPart_apply_of_nonneg φ hf]
  exact apply_le_dualPosEnvelope φ hf

/-- The Jordan positive part of the zero functional is zero. -/
@[simp, grind =]
theorem dualPosPart_zero : dualPosPart (0 : StrongDual ℝ C(Z, ℝ)) = 0 := by
  ext f
  have hzero (h : C(Z, ℝ)) (hh : 0 ≤ h) : dualPosEnvelope (0 : StrongDual ℝ C(Z, ℝ)) h = 0 :=
    le_antisymm (csSup_le (dualPosEnvelope_nonempty 0 hh) fun _ ⟨_, _, _, hr⟩ ↦ hr ▸ le_rfl)
      (zero_le_dualPosEnvelope 0 hh)
  change dualPosEnvelope (0 : StrongDual ℝ C(Z, ℝ)) (f ⊔ 0) -
      dualPosEnvelope (0 : StrongDual ℝ C(Z, ℝ)) ((-f) ⊔ 0) = 0
  rw [hzero (f ⊔ 0) le_sup_right, hzero ((-f) ⊔ 0) le_sup_right, sub_zero]

/-- Jordan negative linear part `φ⁻ := φ⁺ - φ : C(Z, ℝ) →ₗ[ℝ] ℝ` of a continuous linear
functional `φ : StrongDual ℝ C(Z, ℝ)` on a compact space `Z`. -/
def dualNegPart (φ : StrongDual ℝ C(Z, ℝ)) : C(Z, ℝ) →ₗ[ℝ] ℝ :=
  dualPosPart φ - φ.toLinearMap

/-- Definitional formula for `ContinuousMap.dualNegPart`. -/
theorem dualNegPart_def (φ : StrongDual ℝ C(Z, ℝ)) :
    dualNegPart φ = dualPosPart φ - φ.toLinearMap := by
  rfl

/-- Evaluation of `ContinuousMap.dualNegPart` at `f : C(Z, ℝ)`. -/
@[simp, grind =]
theorem dualNegPart_apply (φ : StrongDual ℝ C(Z, ℝ)) (f : C(Z, ℝ)) :
    dualNegPart φ f = dualPosPart φ f - φ f := by
  rfl

/-- `ContinuousMap.dualNegPart φ` is nonnegative on nonnegative functions. -/
theorem dualNegPart_nonneg (φ : StrongDual ℝ C(Z, ℝ)) {f : C(Z, ℝ)} (hf : 0 ≤ f) :
    0 ≤ dualNegPart φ f := by
  rw [dualNegPart_apply, sub_nonneg]
  exact apply_le_dualPosPart φ hf

/-- Every continuous linear functional `φ : StrongDual ℝ C(Z, ℝ)` splits as
`φ f = dualPosPart φ f - dualNegPart φ f`. -/
@[grind =]
theorem apply_eq_dualPosPart_sub_dualNegPart (φ : StrongDual ℝ C(Z, ℝ)) (f : C(Z, ℝ)) :
    φ f = dualPosPart φ f - dualNegPart φ f := by
  rw [dualNegPart_apply]
  ring

/-- Difference identity `dualPosPart φ f - dualNegPart φ f = φ f`. -/
theorem dualPosPart_sub_dualNegPart (φ : StrongDual ℝ C(Z, ℝ)) (f : C(Z, ℝ)) :
    dualPosPart φ f - dualNegPart φ f = φ f :=
  (apply_eq_dualPosPart_sub_dualNegPart φ f).symm

/-- The Jordan negative part of the zero functional is zero. -/
@[simp, grind =]
theorem dualNegPart_zero : dualNegPart (0 : StrongDual ℝ C(Z, ℝ)) = 0 := by
  ext f
  simp

end DualPosDecomposition

/-! ### 3. Regular Borel measure representation on compact Hausdorff spaces -/

section RegularMeasures

private lemma exists_regular_measures_dual_eq_borel
    {Z : Type*} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
    [MeasurableSpace Z] [BorelSpace Z]
    (φ : StrongDual ℝ C(Z, ℝ)) :
    ∃ μ₁ μ₂ : Measure Z, IsFiniteMeasure μ₁ ∧ IsFiniteMeasure μ₂ ∧
      μ₁.Regular ∧ μ₂.Regular ∧
      ∀ f : C(Z, ℝ), φ f = (∫ z, f z ∂μ₁) - ∫ z, f z ∂μ₂ := by
  obtain ⟨μ₁, hreg₁, hμ₁⟩ := LinearMap.exists_regular_integral_eq
    (dualPosPart φ) fun _ hf ↦ dualPosPart_nonneg φ hf
  obtain ⟨μ₂, hreg₂, hμ₂⟩ := LinearMap.exists_regular_integral_eq
    (dualNegPart φ) fun _ hf ↦ dualNegPart_nonneg φ hf
  have hfin₁ : IsFiniteMeasure μ₁ := ⟨isCompact_univ.measure_lt_top⟩
  have hfin₂ : IsFiniteMeasure μ₂ := ⟨isCompact_univ.measure_lt_top⟩
  refine ⟨μ₁, μ₂, hfin₁, hfin₂, hreg₁, hreg₂, fun f ↦ ?_⟩
  rw [hμ₁ f, hμ₂ f, apply_eq_dualPosPart_sub_dualNegPart]

/-- **Riesz–Markov–Kakutani decomposition for `StrongDual ℝ C(Z, ℝ)`**: on any compact Hausdorff
space `Z`, every continuous linear functional `φ : StrongDual ℝ C(Z, ℝ)` is represented as the
difference of integrals against two finite regular Borel measures on `(Z, borel Z)`. -/
theorem exists_regular_measures_dual_eq
    {Z : Type*} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
    (φ : StrongDual ℝ C(Z, ℝ)) :
    let _ : MeasurableSpace Z := borel Z
    ∃ μ₁ μ₂ : Measure Z, IsFiniteMeasure μ₁ ∧ IsFiniteMeasure μ₂ ∧
      μ₁.Regular ∧ μ₂.Regular ∧
      ∀ f : C(Z, ℝ), φ f = (∫ z, f z ∂μ₁) - ∫ z, f z ∂μ₂ := by
  exact @exists_regular_measures_dual_eq_borel Z _ _ _ (borel Z)
    (@BorelSpace.mk Z _ (borel Z) rfl) φ

end RegularMeasures

/-! ### 4. Unit-interval positive and non-positivity witnesses -/

section Witnesses

/-- Non-trivial positive witness for `dualPosPart` and `dualNegPart` on `unitInterval`: for
`φ = δ₁ - δ₀`, both `dualPosPart φ 1` and `dualNegPart φ 1` are strictly positive while
`φ 1 = dualPosPart φ 1 - dualNegPart φ 1`. -/
theorem exists_dualPosPart_pos_unitInterval :
    ∃ (φ : StrongDual ℝ C(unitInterval, ℝ)) (f : C(unitInterval, ℝ)),
      0 ≤ f ∧ 0 < dualPosPart φ f ∧ 0 < dualNegPart φ f ∧
        φ f = dualPosPart φ f - dualNegPart φ f := by
  let φ : StrongDual ℝ C(unitInterval, ℝ) :=
    (ContinuousMap.evalCLM ℝ (1 : unitInterval)) - (ContinuousMap.evalCLM ℝ (0 : unitInterval))
  let g : C(unitInterval, ℝ) := ⟨Subtype.val, continuous_subtypeVal⟩
  have hg0 : 0 ≤ g := fun x ↦ unitInterval.nonneg x
  have hg1 : g ≤ 1 := fun x ↦ unitInterval.le_one x
  have hφg : φ g = 1 := by
    change g 1 - g 0 = 1
    simp [g]
  have h1_nn : (0 : C(unitInterval, ℝ)) ≤ 1 := fun _ ↦ zero_le_one
  have h1pos : 0 < dualPosPart φ 1 := by
    rw [dualPosPart_apply_of_nonneg φ h1_nn]
    have hmem : 1 ∈ {r : ℝ | ∃ h : C(unitInterval, ℝ), 0 ≤ h ∧ h ≤ 1 ∧ φ h = r} :=
      ⟨g, hg0, hg1, hφg⟩
    exact lt_of_lt_of_le zero_lt_one (le_csSup (dualPosEnvelope_bddAbove φ 1) hmem)
  have hφ1 : φ 1 = 0 := by
    change (1 : C(unitInterval, ℝ)) 1 - (1 : C(unitInterval, ℝ)) 0 = 0
    simp
  refine ⟨φ, 1, h1_nn, h1pos, ?_, apply_eq_dualPosPart_sub_dualNegPart φ 1⟩
  rw [dualNegPart_apply, hφ1, sub_zero]
  exact h1pos

/-- Non-positivity sharpness witness on `unitInterval`: the negated point evaluation `φ = -δ₀`
takes a strictly negative value on the nonnegative constant function `1` and consequently has
`dualNegPart φ ≠ 0`. -/
theorem exists_dualNegPart_ne_zero_unitInterval :
    ∃ φ : StrongDual ℝ C(unitInterval, ℝ),
      (∃ f : C(unitInterval, ℝ), 0 ≤ f ∧ φ f < 0) ∧ dualNegPart φ ≠ 0 := by
  let φ : StrongDual ℝ C(unitInterval, ℝ) := -ContinuousMap.evalCLM ℝ (0 : unitInterval)
  have h1_nn : (0 : C(unitInterval, ℝ)) ≤ 1 := fun _ ↦ zero_le_one
  have hφ1 : φ 1 = -1 := by
    change -((1 : C(unitInterval, ℝ)) 0) = -1
    simp
  refine ⟨φ, ⟨1, h1_nn, by linarith⟩, fun hzero ↦ ?_⟩
  have hpos : 0 ≤ dualPosPart φ 1 := dualPosPart_nonneg φ h1_nn
  have hneg : dualNegPart φ 1 = 0 := by
    rw [hzero]
    rfl
  rw [dualNegPart_apply, hφ1] at hneg
  linarith

end Witnesses

end ContinuousMap
