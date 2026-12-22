/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Variational.InfimalConvolution
public import TauCeti.Analysis.Convex.Recession.Basic
public import TauCeti.Analysis.Convex.Recession.Constant

import Mathlib.Analysis.InnerProductSpace.Convex
import TauCeti.Analysis.Convex.EffectiveDomain.Basic
import TauCeti.Analysis.Convex.FenchelMoreau
import TauCeti.Analysis.Convex.StrictConvexSpace

/-!
# Perspective Functions, Maréchal Conjugates, and Recession Functions

Two homogeneous constructions on `E × ℝ` govern scaling and asymptotic growth in convex analysis:
the *perspective* `(x, t) ↦ t f (t⁻¹ • x)` homogenizes a function along open rays `0 < t`, while
the *recession function* `f^∞` characterizes the recession cone of the real epigraph and equals the
support function of `dom(f⋆)` under Fenchel–Moreau hypotheses.

## Main declarations

* `TauCeti.realPerspective` and `TauCeti.erealPerspective`: real and extended-real perspectives
  `(x, t) ↦ t f (t⁻¹ • x)` on `0 < t` (`0` and `⊤` on `t ≤ 0`), with `_def` and `@[simp]` APIs.
* `TauCeti.prodPairing`: product bilinear pairing `((x, t), (y, τ)) ↦ B x y + t * τ`.
* `TauCeti.convex_openCone`, `TauCeti.realPerspective_smul_of_pos`,
  `TauCeti.convexOn_realPerspective`, `TauCeti.strictConvex_realPerspective_of_ne`, and
  `TauCeti.realPerspective_sum_le`: open-cone convexity, positive homogeneity, joint convexity,
  strict non-radial convexity, and finite-sum subadditivity of `realPerspective`.
* `TauCeti.IsProper.erealPerspective`, `TauCeti.convex_epigraph_erealPerspective`,
  `TauCeti.fenchelConjugate_erealPerspective`, and `TauCeti.fenchelConjugate_erealPerspective_ite`:
  properness, epigraph convexity, and Maréchal's conjugate formula for `erealPerspective`.
* `TauCeti.recessionFun`, `TauCeti.mem_recessionCone_epigraph_iff`,
  `TauCeti.epigraph_recessionFun_eq_recessionCone`, `TauCeti.IsProper.recessionFun_ne_bot`,
  `TauCeti.recessionFun_zero`, `TauCeti.recessionFun_smul_of_pos`, `TauCeti.recessionFun_add_le`,
  `TauCeti.recessionFun_add_le_of_isProper`, `TauCeti.convex_epigraph_recessionFun`, and
  `TauCeti.apply_add_le_add_recessionFun`: recession function and epigraph recession-cone calculus.
* `TauCeti.recessionFun_eq_sSup_strongDual`, `TauCeti.recessionFun_eq_sSup_Ioi`,
  `TauCeti.tendsto_recessionQuotient_atTop_recessionFun`, and
  `TauCeti.recessionConstant_eq_recessionFun_ite`: support-function duality, basepoint independence,
  asymptotic ray limit, and bridge to `TauCeti.recessionConstant`.
* `TauCeti.recessionFun_norm`, `TauCeti.recessionFun_norm_sq_of_ne_zero`,
  `TauCeti.exists_strict_realPerspective_and_conjugate`, and
  `TauCeti.exists_recessionFun_norm_and_quadratic`: `[Nontrivial]` witnesses.

## References

* Yijin Pan, Cunhua Pan, Zhaohui Yang, Ming Chen, *Resource Allocation for D2D Communications
  Underlaying a NOMA-Based Cellular Network*, arXiv:1710.05149 (2017) (source licensed under CC
  BY 4.0).
-/

public section
noncomputable section

open Filter Set Topology
open scoped BigOperators

namespace TauCeti

/-! ### Private ray-combination helpers -/

section RayHelpers
variable {E : Type*} [AddCommMonoid E] [Module ℝ E]
private lemma pos_add_of_combo {t₁ t₂ a b : ℝ} (ht₁ : 0 < t₁) (ht₂ : 0 < t₂)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) : 0 < a * t₁ + b * t₂ := by
  rcases eq_or_lt_of_le ha with rfl | ha'
  · simp only [zero_mul, zero_add] at hab ⊢; rw [hab, one_mul]; exact ht₂
  · exact add_pos_of_pos_of_nonneg (mul_pos ha' ht₁) (mul_nonneg hb ht₂.le)

private lemma inv_smul_combo_eq {x₁ x₂ : E} {t₁ t₂ a b : ℝ}
    (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) (ht : 0 < a * t₁ + b * t₂) :
    (a * t₁ + b * t₂)⁻¹ • (a • x₁ + b • x₂) =
      (a * t₁ / (a * t₁ + b * t₂)) • (t₁⁻¹ • x₁) +
        (b * t₂ / (a * t₁ + b * t₂)) • (t₂⁻¹ • x₂) := by
  simp only [div_eq_inv_mul]; rw [smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
  congr 2 <;> field_simp [ht₁.ne', ht₂.ne', ht.ne']
end RayHelpers
/-! ### Real and extended-real perspective functions -/

section PerspectiveDefs
variable {E : Type*} [SMul ℝ E]
/-- The *real perspective function* `p ↦ p.2 * f (p.2⁻¹ • p.1)` for `0 < p.2`, extended by `0` on
`p.2 ≤ 0`. -/
def realPerspective (f : E → ℝ) (p : E × ℝ) : ℝ := if 0 < p.2 then p.2 * f (p.2⁻¹ • p.1) else 0

/-- The defining `ite` formula of `realPerspective`. -/
theorem realPerspective_def (f : E → ℝ) (p : E × ℝ) :
    realPerspective f p = if 0 < p.2 then p.2 * f (p.2⁻¹ • p.1) else 0 := (rfl)

/-- On the open upper half-space `0 < p.2`, `realPerspective f p` equals
`p.2 * f (p.2⁻¹ • p.1)`. -/
@[simp, grind =] theorem realPerspective_of_pos (f : E → ℝ) {p : E × ℝ} (hp : 0 < p.2) :
    realPerspective f p = p.2 * f (p.2⁻¹ • p.1) := by rw [realPerspective_def, ite_eq_left hp]

/-- On the closed lower half-space `p.2 ≤ 0`, `realPerspective f p` vanishes. -/
@[simp, grind =] theorem realPerspective_of_nonpos (f : E → ℝ) {p : E × ℝ} (hp : p.2 ≤ 0) :
    realPerspective f p = 0 := by rw [realPerspective_def, ite_eq_right (not_lt.2 hp)]

/-- At height `0`, `realPerspective f` evaluates to `0`. -/
@[grind =] theorem realPerspective_zero_right (f : E → ℝ) (x : E) :
    realPerspective f (x, 0) = 0 := by simp

/-- The *extended-real perspective function* `p ↦ (p.2 : EReal) * f (p.2⁻¹ • p.1)` for `0 < p.2`,
extended by `⊤` on `p.2 ≤ 0`. -/
def erealPerspective (f : E → EReal) (p : E × ℝ) : EReal :=
  if 0 < p.2 then (p.2 : EReal) * f (p.2⁻¹ • p.1) else ⊤

/-- The defining `ite` formula of `erealPerspective`. -/
theorem erealPerspective_def (f : E → EReal) (p : E × ℝ) :
    erealPerspective f p = if 0 < p.2 then (p.2 : EReal) * f (p.2⁻¹ • p.1) else ⊤ := (rfl)

/-- On the open upper half-space `0 < p.2`, `erealPerspective f p` equals
`(p.2 : EReal) * f (p.2⁻¹ • p.1)`. -/
@[simp, grind =] theorem erealPerspective_of_pos (f : E → EReal) {p : E × ℝ} (hp : 0 < p.2) :
    erealPerspective f p = (p.2 : EReal) * f (p.2⁻¹ • p.1) := by
  rw [erealPerspective_def, ite_eq_left hp]

/-- On the closed lower half-space `p.2 ≤ 0`, `erealPerspective f p` evaluates to `⊤`. -/
@[simp, grind =] theorem erealPerspective_of_nonpos (f : E → EReal) {p : E × ℝ} (hp : p.2 ≤ 0) :
    erealPerspective f p = ⊤ := by rw [erealPerspective_def, ite_eq_right (not_lt.2 hp)]

/-- At height `0`, `erealPerspective f` evaluates to `⊤`. -/
@[grind =] theorem erealPerspective_zero_right (f : E → EReal) (x : E) :
    erealPerspective f (x, 0) = ⊤ := by simp

/-- On `0 < p.2`, `erealPerspective` of a coerced real function agrees with `realPerspective`. -/
theorem erealPerspective_coe_of_pos (f : E → ℝ) {p : E × ℝ} (hp : 0 < p.2) :
    erealPerspective (fun x ↦ (f x : EReal)) p = (realPerspective f p : EReal) := by
  rw [erealPerspective_of_pos _ hp, realPerspective_of_pos f hp, EReal.coe_mul]
end PerspectiveDefs
section PerspectiveMulAction
variable {E : Type*} [MulAction ℝ E]
/-- At height `1`, `realPerspective f (x, 1)` recovers `f x`. -/
@[grind =] theorem realPerspective_one (f : E → ℝ) (x : E) : realPerspective f (x, 1) = f x := by
  rw [realPerspective_of_pos f zero_lt_one]; simp

/-- At height `1`, `erealPerspective f (x, 1)` recovers `f x`. -/
@[grind =] theorem erealPerspective_one (f : E → EReal) (x : E) :
    erealPerspective f (x, 1) = f x := by
  rw [erealPerspective_of_pos f zero_lt_one]; simp

/-- Positive homogeneity of degree `1` of `realPerspective` on `0 < p.2`. -/
theorem realPerspective_smul_of_pos (f : E → ℝ) {c : ℝ} (hc : 0 < c) {p : E × ℝ} (hp : 0 < p.2) :
    realPerspective f (c • p) = c * realPerspective f p := by
  rw [realPerspective_of_pos f (mul_pos hc hp), realPerspective_of_pos f hp]
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_inv_rev, mul_assoc, ← smul_smul,
    inv_smul_smul₀ hc.ne']

/-- Positive homogeneity of degree `1` of `erealPerspective` on `0 < p.2`. -/
theorem erealPerspective_smul_of_pos (f : E → EReal) {c : ℝ} (hc : 0 < c) {p : E × ℝ}
    (hp : 0 < p.2) :
    erealPerspective f (c • p) = (c : EReal) * erealPerspective f p := by
  rw [erealPerspective_of_pos f (mul_pos hc hp), erealPerspective_of_pos f hp]
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_inv_rev, EReal.coe_mul, mul_assoc,
    ← smul_smul, inv_smul_smul₀ hc.ne']

/-- If `f : E → EReal` is proper, then `erealPerspective f` is proper on `E × ℝ`. -/
theorem IsProper.erealPerspective {f : E → EReal} (hf : IsProper f) :
    IsProper (erealPerspective f) := by
  rw [isProper_iff]
  refine ⟨fun p ↦ ?_, let ⟨x₀, hx₀⟩ := hf.exists_ne_top; ⟨(x₀, 1), by simpa using hx₀⟩⟩
  by_cases hp : 0 < p.2
  · rw [erealPerspective_of_pos f hp]
    exact (EReal.mul_ne_bot _ _).2 ⟨.inl (EReal.coe_ne_bot _), .inr (hf.ne_bot _),
      .inl (EReal.coe_ne_top _), .inl (EReal.coe_nonneg.2 hp.le)⟩
  · rw [erealPerspective_of_nonpos f (not_lt.1 hp)]; exact top_ne_bot
end PerspectiveMulAction
/-! ### Joint convexity, strict non-radial convexity, and finite-sum subadditivity -/

section PerspectiveConvexity
variable {E : Type*} [AddCommMonoid E] [Module ℝ E]
/-- For a convex set `S ⊆ E`, the open cone `{p : E × ℝ | 0 < p.2 ∧ p.2⁻¹ • p.1 ∈ S}` over `S`
is convex in `E × ℝ`. -/
theorem convex_openCone {S : Set E} (hS : Convex ℝ S) :
    Convex ℝ {p : E × ℝ | 0 < p.2 ∧ p.2⁻¹ • p.1 ∈ S} := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  simp only [mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
    smul_eq_mul] at hp₁ hp₂ ⊢
  have ht := pos_add_of_combo hp₁.1 hp₂.1 ha hb hab
  refine ⟨ht, ?_⟩
  rw [inv_smul_combo_eq hp₁.1 hp₂.1 ht]
  exact hS hp₁.2 hp₂.2 (div_nonneg (mul_nonneg ha hp₁.1.le) ht.le)
    (div_nonneg (mul_nonneg hb hp₂.1.le) ht.le) (by rw [← add_div, div_self ht.ne'])

/-- Joint convexity of `realPerspective f` on the open cone over `S` when `ConvexOn ℝ S f`. -/
theorem convexOn_realPerspective {S : Set E} {f : E → ℝ} (hf : ConvexOn ℝ S f) :
    ConvexOn ℝ {p : E × ℝ | 0 < p.2 ∧ p.2⁻¹ • p.1 ∈ S} (realPerspective f) := by
  refine ⟨convex_openCone hf.1, fun p₁ hp₁ p₂ hp₂ a b ha hb hab ↦ ?_⟩
  have hp_mem := convex_openCone hf.1 hp₁ hp₂ ha hb hab
  rw [realPerspective_of_pos f hp_mem.1, realPerspective_of_pos f hp₁.1,
    realPerspective_of_pos f hp₂.1]
  simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul] at hp_mem ⊢
  have ht : 0 < a * p₁.2 + b * p₂.2 := hp_mem.1
  have hf_ineq := hf.2 hp₁.2 hp₂.2 (div_nonneg (mul_nonneg ha hp₁.1.le) ht.le)
    (div_nonneg (mul_nonneg hb hp₂.1.le) ht.le) (by rw [← add_div, div_self ht.ne'])
  simp only [smul_eq_mul] at hf_ineq
  rw [inv_smul_combo_eq hp₁.1 hp₂.1 ht]
  exact (mul_le_mul_of_nonneg_left hf_ineq ht.le).trans_eq (by field_simp [ht.ne'])

/-- Strict convexity of `realPerspective f` along every non-radial open segment in the open cone
over `S` when `StrictConvexOn ℝ S f` and `p₁.2⁻¹ • p₁.1 ≠ p₂.2⁻¹ • p₂.1`. -/
theorem strictConvex_realPerspective_of_ne {S : Set E} {f : E → ℝ} (hf : StrictConvexOn ℝ S f)
    {p₁ p₂ : E × ℝ} (hp₁ : p₁ ∈ {p : E × ℝ | 0 < p.2 ∧ p.2⁻¹ • p.1 ∈ S})
    (hp₂ : p₂ ∈ {p : E × ℝ | 0 < p.2 ∧ p.2⁻¹ • p.1 ∈ S})
    (hne : p₁.2⁻¹ • p₁.1 ≠ p₂.2⁻¹ • p₂.1) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a + b = 1) :
    realPerspective f (a • p₁ + b • p₂) <
      a * realPerspective f p₁ + b * realPerspective f p₂ := by
  have hp_mem := convex_openCone hf.1 hp₁ hp₂ ha.le hb.le hab
  rw [realPerspective_of_pos f hp_mem.1, realPerspective_of_pos f hp₁.1,
    realPerspective_of_pos f hp₂.1]
  simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul] at hp_mem ⊢
  have ht : 0 < a * p₁.2 + b * p₂.2 := hp_mem.1
  have hf_lt := hf.2 hp₁.2 hp₂.2 hne (div_pos (mul_pos ha hp₁.1) ht)
    (div_pos (mul_pos hb hp₂.1) ht) (by rw [← add_div, div_self ht.ne'])
  simp only [smul_eq_mul] at hf_lt
  rw [inv_smul_combo_eq hp₁.1 hp₂.1 ht]
  exact (mul_lt_mul_of_pos_left hf_lt ht).trans_eq (by field_simp [ht.ne'])

/-- Convexity of the real epigraph of `erealPerspective f` in `(E × ℝ) × ℝ` whenever `f` has
convex real epigraph in `E × ℝ`. -/
theorem convex_epigraph_erealPerspective {f : E → EReal} (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) :
    Convex ℝ {q : (E × ℝ) × ℝ | erealPerspective f q.1 ≤ q.2} := by
  intro q₁ hq₁ q₂ hq₂ a b ha hb hab
  simp only [mem_ofPred_eq] at hq₁ hq₂ ⊢
  rcases q₁ with ⟨⟨x₁, t₁⟩, r₁⟩; rcases q₂ with ⟨⟨x₂, t₂⟩, r₂⟩
  have ht₁ : 0 < t₁ := by
    by_contra h; rw [erealPerspective_of_nonpos f (not_lt.1 h), top_le_iff] at hq₁
    exact EReal.coe_ne_top r₁ hq₁
  have ht₂ : 0 < t₂ := by
    by_contra h; rw [erealPerspective_of_nonpos f (not_lt.1 h), top_le_iff] at hq₂
    exact EReal.coe_ne_top r₂ hq₂
  rw [erealPerspective_of_pos f ht₁] at hq₁; rw [erealPerspective_of_pos f ht₂] at hq₂
  have hf₁ : f (t₁⁻¹ • x₁) ≤ ((t₁⁻¹ * r₁ : ℝ) : EReal) := by
    have hmul := mul_le_mul_of_nonneg_left hq₁ (EReal.coe_nonneg.2 (inv_pos.2 ht₁).le)
    rwa [← mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ ht₁.ne', EReal.coe_one, one_mul,
      ← EReal.coe_mul] at hmul
  have hf₂ : f (t₂⁻¹ • x₂) ≤ ((t₂⁻¹ * r₂ : ℝ) : EReal) := by
    have hmul := mul_le_mul_of_nonneg_left hq₂ (EReal.coe_nonneg.2 (inv_pos.2 ht₂).le)
    rwa [← mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ ht₂.ne', EReal.coe_one, one_mul,
      ← EReal.coe_mul] at hmul
  have ht := pos_add_of_combo ht₁ ht₂ ha hb hab
  have hcomb := hf (x := (t₁⁻¹ • x₁, t₁⁻¹ * r₁)) (y := (t₂⁻¹ • x₂, t₂⁻¹ * r₂)) hf₁ hf₂
    (div_nonneg (mul_nonneg ha ht₁.le) ht.le) (div_nonneg (mul_nonneg hb ht₂.le) ht.le)
    (by rw [← add_div, div_self ht.ne'])
  simp only [mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
    smul_eq_mul] at hcomb
  simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd]
  have hq_pos : 0 < (a • (x₁, t₁) + b • (x₂, t₂)).2 := ht
  rw [erealPerspective_of_pos f hq_pos]
  simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
  rw [inv_smul_combo_eq ht₁ ht₂ ht]
  refine (mul_le_mul_of_nonneg_left hcomb (EReal.coe_nonneg.2 ht.le)).trans_eq ?_
  rw [← EReal.coe_mul]; congr 1; field_simp [ht₁.ne', ht₂.ne', ht.ne']
end PerspectiveConvexity
section PerspectiveFiniteSum
variable {E ι : Type*} [AddCommGroup E] [Module ℝ E]
/-- **Finite-sum subadditivity of the real perspective.** If `f : E → ℝ` is convex on `S`, `I` is a
nonempty finite index set, and `0 < t i` with `(t i)⁻¹ • x i ∈ S` for every `i ∈ I`, then
`(∑ i ∈ I, t i)⁻¹ • (∑ i ∈ I, x i) ∈ S` and
`realPerspective f (∑ i ∈ I, x i, ∑ i ∈ I, t i) ≤ ∑ i ∈ I, realPerspective f (x i, t i)`. -/
theorem realPerspective_sum_le {S : Set E} {f : E → ℝ} (hf : ConvexOn ℝ S f)
    {I : Finset ι} (hI : I.Nonempty) {x : ι → E} {t : ι → ℝ}
    (ht : ∀ i ∈ I, 0 < t i) (hx : ∀ i ∈ I, (t i)⁻¹ • x i ∈ S) :
    (∑ i ∈ I, t i)⁻¹ • (∑ i ∈ I, x i) ∈ S ∧
      realPerspective f (∑ i ∈ I, x i, ∑ i ∈ I, t i) ≤
        ∑ i ∈ I, realPerspective f (x i, t i) := by
  set T : ℝ := ∑ i ∈ I, t i
  have hT : 0 < T := Finset.sum_pos ht hI
  let w : ι → ℝ := fun i ↦ t i / T
  have hw_nonneg : ∀ i ∈ I, 0 ≤ w i := fun i hi ↦ div_nonneg (ht i hi).le hT.le
  have hw_sum : ∑ i ∈ I, w i = 1 := by simp only [w, ← Finset.sum_div]; exact div_self hT.ne'
  have hcomb : T⁻¹ • ∑ i ∈ I, x i = ∑ i ∈ I, w i • ((t i)⁻¹ • x i) := by
    rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp only [w, smul_smul]; congr 1; field_simp [(ht i hi).ne', hT.ne']
  refine ⟨hcomb ▸ hf.1.sum_mem hw_nonneg hw_sum hx, ?_⟩
  rw [realPerspective_of_pos f hT]; simp only [hcomb]
  have hjensen := hf.map_sum_le hw_nonneg hw_sum hx
  simp only [smul_eq_mul] at hjensen
  refine (mul_le_mul_of_nonneg_left hjensen hT.le).trans_eq ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [realPerspective_of_pos f (ht i hi)]; simp only [w]; field_simp [hT.ne']
end PerspectiveFiniteSum
/-! ### Product pairing and Maréchal's perspective conjugate formula -/

section MarechalConjugate
variable {E F : Type*} [AddCommMonoid E] [Module ℝ E] [AddCommMonoid F] [Module ℝ F]
/-- The canonical bilinear pairing `((x, t), (y, τ)) ↦ B x y + t * τ` on `(E × ℝ) × (F × ℝ)`
induced by a bilinear pairing `B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ`. -/
def prodPairing (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) : (E × ℝ) →ₗ[ℝ] (F × ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun p q ↦ B p.1 q.1 + p.2 * q.2)
    (fun p₁ p₂ q ↦ by
      simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply, add_mul]; ring)
    (fun c p q ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, map_smul, LinearMap.smul_apply, smul_eq_mul]; ring)
    (fun p q₁ q₂ ↦ by simp only [Prod.fst_add, Prod.snd_add, map_add, mul_add]; ring)
    (fun c p q ↦ by simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_eq_mul]; ring)

/-- The defining formula of `prodPairing`. -/
@[simp, grind =] theorem prodPairing_apply (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (p : E × ℝ) (q : F × ℝ) :
    prodPairing B p q = B p.1 q.1 + p.2 * q.2 := (rfl)

/-- Flipping the arguments of `prodPairing B` yields `prodPairing B.flip`. -/
@[simp, grind =] theorem prodPairing_flip (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) :
    (prodPairing B).flip = prodPairing B.flip :=
  LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by simp [mul_comm]

/-- **Maréchal's perspective conjugate formula.** For any proper functional `f : E → EReal` on a
real dual pair `(E, F, B)`, the Legendre–Fenchel conjugate of `erealPerspective f` with respect to
`prodPairing B` is the extended-real indicator of `{(y, τ) : F × ℝ | f⋆ y ≤ -τ}`. -/
theorem fenchelConjugate_erealPerspective (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) {f : E → EReal}
    (hf : IsProper f) (q : F × ℝ) :
    fenchelConjugate (prodPairing B) (erealPerspective f) q =
      erealIndicator {r : F × ℝ | fenchelConjugate B f r.1 ≤ (-r.2 : ℝ)} q := by
  rcases q with ⟨y, τ⟩
  obtain ⟨x₀, hx₀⟩ := hf.exists_ne_top
  have hterm_pos : ∀ {x : E} {t : ℝ}, 0 < t →
      (prodPairing B (x, t) (y, τ) : EReal) - erealPerspective f (x, t) =
        (t : EReal) * (((B (t⁻¹ • x) y + τ : ℝ) : EReal) - f (t⁻¹ • x)) := by
    intro x t ht
    have hpair : prodPairing B (x, t) (y, τ) = t * (B (t⁻¹ • x) y + τ) := by
      simp only [prodPairing_apply]
      conv_lhs => rw [(smul_inv_smul₀ ht.ne' x).symm]
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]; ring
    rw [erealPerspective_of_pos f ht, hpair, EReal.coe_mul,
      ← EReal.mul_sub_of_nonneg_of_ne_top (EReal.coe_nonneg.2 ht.le) (EReal.coe_ne_top t)]
  by_cases hle : fenchelConjugate B f y ≤ (-τ : ℝ)
  · rw [erealIndicator_of_mem hle]
    refine le_antisymm (fenchelConjugate_le (prodPairing B) fun ⟨x, t⟩ ↦ ?_) ?_
    · by_cases ht : 0 < t
      · rw [hterm_pos ht]
        have hu := (sub_le_fenchelConjugate B f (t⁻¹ • x) y).trans hle
        have hsub : ((B (t⁻¹ • x) y + τ : ℝ) : EReal) - f (t⁻¹ • x) ≤ 0 := by
          have h1 : (B (t⁻¹ • x) y : EReal) - f (t⁻¹ • x) + (τ : EReal) ≤
              ((-τ : ℝ) : EReal) + (τ : EReal) := add_le_add hu le_rfl
          rw [← EReal.coe_add, neg_add_cancel, EReal.coe_zero] at h1
          have h2 : ((B (t⁻¹ • x) y + τ : ℝ) : EReal) - f (t⁻¹ • x) =
              (B (t⁻¹ • x) y : EReal) - f (t⁻¹ • x) + (τ : EReal) := by
            rw [EReal.coe_add, sub_eq_add_neg, sub_eq_add_neg, add_right_comm]
          rwa [h2]
        exact EReal.mul_nonpos_iff.2 (.inl ⟨EReal.coe_nonneg.2 ht.le, hsub⟩)
      · rw [erealPerspective_of_nonpos f (not_lt.1 ht), EReal.sub_top]; exact bot_le
    · refine EReal.ge_of_forall_gt_iff_ge.1 fun r hr ↦ ?_
      have hr0 : r < 0 := EReal.coe_neg'.1 hr
      have hx₀_bot : f x₀ ≠ ⊥ := hf.ne_bot x₀
      set c : ℝ := B x₀ y + τ - (f x₀).toReal
      obtain ⟨t, ht_pos, htr⟩ : ∃ t : ℝ, 0 < t ∧ r < t * c := by
        by_cases hc : 0 ≤ c
        · exact ⟨1, zero_lt_one, hr0.trans_le (by simpa using hc)⟩
        · push Not at hc
          refine ⟨(r / 2) / c, div_pos_of_neg_of_neg (by linarith) hc, ?_⟩
          rw [div_mul_cancel₀ _ hc.ne]; linarith
      have hval := sub_le_fenchelConjugate (prodPairing B) (erealPerspective f) (t • x₀, t) (y, τ)
      rw [hterm_pos ht_pos, inv_smul_smul₀ ht_pos.ne', ← EReal.coe_toReal hx₀ hx₀_bot,
        ← EReal.coe_sub, ← EReal.coe_mul] at hval
      exact (EReal.coe_lt_coe_iff.2 htr).le.trans hval
  · rw [erealIndicator_of_notMem hle]
    push Not at hle
    rw [fenchelConjugate_apply, lt_iSup_iff] at hle
    obtain ⟨u, hu⟩ := hle
    have hu_top : f u ≠ ⊤ := fun hfu ↦ not_lt_bot (by rwa [hfu, EReal.sub_top] at hu)
    have hu_bot : f u ≠ ⊥ := hf.ne_bot u
    rw [← EReal.coe_toReal hu_top hu_bot, ← EReal.coe_sub, EReal.coe_lt_coe_iff] at hu
    have hc_pos : 0 < B u y + τ - (f u).toReal := by linarith
    refine top_le_iff.1 (EReal.ge_of_forall_gt_iff_ge.1 fun z _ ↦ ?_)
    set t : ℝ := max 1 ((|z| + 1) / (B u y + τ - (f u).toReal))
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hval := sub_le_fenchelConjugate (prodPairing B) (erealPerspective f) (t • u, t) (y, τ)
    rw [hterm_pos ht_pos, inv_smul_smul₀ ht_pos.ne', ← EReal.coe_toReal hu_top hu_bot,
      ← EReal.coe_sub, ← EReal.coe_mul] at hval
    refine le_trans (EReal.coe_le_coe_iff.2 ?_) hval
    have hmul := mul_le_mul_of_nonneg_right
      (le_max_right 1 ((|z| + 1) / (B u y + τ - (f u).toReal))) hc_pos.le
    rw [div_mul_cancel₀ _ hc_pos.ne'] at hmul; linarith [le_abs_self z]

/-- Explicit `ite` form of Maréchal's perspective conjugate formula at `(y, τ) : F × ℝ`. -/
theorem fenchelConjugate_erealPerspective_ite (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) {f : E → EReal}
    (hf : IsProper f) (y : F) (τ : ℝ) :
    fenchelConjugate (prodPairing B) (erealPerspective f) (y, τ) =
      if fenchelConjugate B f y ≤ (-τ : ℝ) then 0 else ⊤ := by
  rw [fenchelConjugate_erealPerspective B hf (y, τ)]
  by_cases h : fenchelConjugate B f y ≤ (-τ : ℝ)
  · rw [erealIndicator_of_mem h, ite_eq_left h]
  · rw [erealIndicator_of_notMem h, ite_eq_right h]
end MarechalConjugate
/-! ### Recession function and epigraph recession-cone calculus -/

section RecessionDefs
variable {E : Type*} [Add E] [SMul ℝ E]
/-- The *recession function* `f^∞ : E → EReal` of `f : E → EReal`, defined as the supremum of
difference quotients `t⁻¹ * (f (x + t • d) - (f x).toReal)` over all finite-valued points `x` of `f`
and positive steps `0 < t`. -/
def recessionFun (f : E → EReal) (d : E) : EReal :=
  sSup {q : EReal | ∃ x : E, f x ≠ ⊤ ∧ f x ≠ ⊥ ∧
    ∃ t : ℝ, 0 < t ∧ q = ((t⁻¹ : ℝ) : EReal) * (f (x + t • d) - (f x).toReal)}

/-- The defining `sSup` formula of `recessionFun`. -/
theorem recessionFun_def (f : E → EReal) (d : E) :
    recessionFun f d = sSup {q : EReal | ∃ x : E, f x ≠ ⊤ ∧ f x ≠ ⊥ ∧
      ∃ t : ℝ, 0 < t ∧ q = ((t⁻¹ : ℝ) : EReal) * (f (x + t • d) - (f x).toReal)} := (rfl)

/-- An upper bound on `recessionFun f d` is equivalent to bounding every forward difference quotient
from finite-valued points of `f`. -/
@[simp, grind =] theorem recessionFun_le_iff {f : E → EReal} {d : E} {a : EReal} :
    recessionFun f d ≤ a ↔
      ∀ x : E, f x ≠ ⊤ → f x ≠ ⊥ → ∀ t : ℝ, 0 < t →
        ((t⁻¹ : ℝ) : EReal) * (f (x + t • d) - (f x).toReal) ≤ a := by
  rw [recessionFun_def, sSup_le_iff]
  exact ⟨fun h x hx_top hx_bot t ht ↦ h _ ⟨x, hx_top, hx_bot, t, ht, rfl⟩,
    fun h _ ⟨x, hx_top, hx_bot, t, ht, hq⟩ ↦ hq ▸ h x hx_top hx_bot t ht⟩

/-- Every forward difference quotient from a finite-valued point `x` of `f` with `0 < t` lies below
`recessionFun f d`. -/
theorem mul_sub_toReal_le_recessionFun {f : E → EReal} {x d : E} (hx_top : f x ≠ ⊤)
    (hx_bot : f x ≠ ⊥) {t : ℝ} (ht : 0 < t) :
    ((t⁻¹ : ℝ) : EReal) * (f (x + t • d) - (f x).toReal) ≤ recessionFun f d := by
  rw [recessionFun_def]; exact le_sSup ⟨x, hx_top, hx_bot, t, ht, rfl⟩

/-- The recession function of the identically `⊤` functional is identically `⊥`. -/
@[simp, grind =] theorem recessionFun_top (d : E) : recessionFun (⊤ : E → EReal) d = ⊥ := by
  rw [recessionFun_def]
  have hemp : {q : EReal | ∃ x : E, (⊤ : E → EReal) x ≠ ⊤ ∧ (⊤ : E → EReal) x ≠ ⊥ ∧
      ∃ t : ℝ, 0 < t ∧
        q = ((t⁻¹ : ℝ) : EReal) * ((⊤ : E → EReal) (x + t • d) - ((⊤ : E → EReal) x).toReal)} =
      ∅ := by ext q; simp
  rw [hemp, sSup_empty]
end RecessionDefs
section RecessionEpigraph
variable {E : Type*} [AddCommMonoid E] [Module ℝ E]
/-- **Epigraph recession-cone membership.** For a proper functional `f : E → EReal`, a pair
`(d, r) : E × ℝ` belongs to the recession cone of the real epigraph `{p : E × ℝ | f p.1 ≤ p.2}` if
and only if `recessionFun f d ≤ (r : EReal)`. -/
theorem mem_recessionCone_epigraph_iff {f : E → EReal} (hf : IsProper f) {d : E} {r : ℝ} :
    (d, r) ∈ Set.recessionCone ℝ {p : E × ℝ | f p.1 ≤ p.2} ↔
      recessionFun f d ≤ (r : EReal) := by
  rw [Set.mem_recessionCone, recessionFun_le_iff]
  constructor
  · intro h x hx_top _ t ht
    have hstep := h (x, (f x).toReal) (by simp [EReal.le_coe_toReal hx_top]) t ht.le
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mem_ofPred_eq] at hstep
    have hsub : f (x + t • d) - (f x).toReal ≤ ((t * r : ℝ) : EReal) := by
      rw [EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _)),
        ← EReal.coe_add, add_comm (t * r)]
      exact hstep
    simpa [← EReal.coe_mul, inv_mul_cancel_left₀ ht.ne'] using
      mul_le_mul_of_nonneg_left hsub (EReal.coe_nonneg.2 (inv_pos.2 ht).le)
  · rintro h ⟨x, s⟩ hxs t ht
    simp only [mem_ofPred_eq] at hxs ⊢
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · simpa using hxs
    · have hx_top : f x ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top s) hxs
      have hx_bot : f x ≠ ⊥ := hf.ne_bot x
      have hmul := mul_le_mul_of_nonneg_left (h x hx_top hx_bot t ht_pos)
        (EReal.coe_nonneg.2 ht_pos.le)
      rw [← mul_assoc, ← EReal.coe_mul, mul_inv_cancel₀ ht_pos.ne', EReal.coe_one, one_mul,
        ← EReal.coe_mul] at hmul
      have hadd := (EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot _))
        (.inl (EReal.coe_ne_top _))).1 hmul
      have hfx : ((f x).toReal : EReal) ≤ (s : EReal) := by rwa [EReal.coe_toReal hx_top hx_bot]
      calc
        f (x + t • d) ≤ ((f x).toReal : EReal) + ((t * r : ℝ) : EReal) := by
          simpa [add_comm] using hadd
        _ ≤ (s : EReal) + ((t * r : ℝ) : EReal) := add_le_add hfx le_rfl
        _ = ((s + t * r : ℝ) : EReal) := by rw [← EReal.coe_add]

/-- **Epigraph of the recession function.** For a proper functional `f : E → EReal`, the real
epigraph of `recessionFun f` equals the recession cone of the real epigraph of `f`. -/
theorem epigraph_recessionFun_eq_recessionCone {f : E → EReal} (hf : IsProper f) :
    {p : E × ℝ | recessionFun f p.1 ≤ p.2} =
      (Set.recessionCone ℝ {p : E × ℝ | f p.1 ≤ p.2} : Set (E × ℝ)) := by
  ext ⟨d, r⟩; exact (mem_recessionCone_epigraph_iff hf).symm

/-- For any proper functional `f : E → EReal`, `recessionFun f` never takes the value `⊥`. -/
theorem IsProper.recessionFun_ne_bot {f : E → EReal} (hf : IsProper f) (d : E) :
    recessionFun f d ≠ ⊥ := by
  intro hd
  obtain ⟨x₀, hx₀⟩ := hf.exists_ne_top
  have hrec : ∀ s : ℝ, (d, s) ∈ Set.recessionCone ℝ {p : E × ℝ | f p.1 ≤ p.2} := fun s ↦
    (mem_recessionCone_epigraph_iff hf).2 (hd ▸ bot_le)
  have hx₀_mem : (x₀, (f x₀).toReal) ∈ {p : E × ℝ | f p.1 ≤ p.2} := by
    simp [EReal.le_coe_toReal hx₀]
  have hle : ∀ z : ℝ, f (x₀ + (1 : ℝ) • d) ≤ (z : EReal) := fun z ↦ by
    simpa [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] using
      (Set.mem_recessionCone.1 (hrec (z - (f x₀).toReal))) (x₀, (f x₀).toReal) hx₀_mem 1 zero_le_one
  have hbot : f (x₀ + (1 : ℝ) • d) = ⊥ := by
    induction hfx : f (x₀ + (1 : ℝ) • d) with
    | bot => rfl
    | coe r => exact absurd (hle (r - 1)) (by rw [hfx, EReal.coe_le_coe_iff]; linarith)
    | top => exact absurd (hle 0) (by rw [hfx, top_le_iff]; exact EReal.coe_ne_top 0)
  exact hf.ne_bot (x₀ + (1 : ℝ) • d) hbot

/-- At `0`, the recession function of any proper functional evaluates to `0`. -/
@[grind =] theorem recessionFun_zero {f : E → EReal} (hf : IsProper f) :
    recessionFun f 0 = 0 := by
  refine le_antisymm ?_ ?_
  · rw [recessionFun_le_iff]; intro x hx_top hx_bot t _; rw [smul_zero, add_zero]
    conv_lhs => rw [← EReal.coe_toReal hx_top hx_bot]
    simp
  · obtain ⟨x₀, hx₀⟩ := hf.exists_ne_top
    have hx₀_bot := hf.ne_bot x₀
    have hmem := mul_sub_toReal_le_recessionFun (d := (0 : E)) hx₀ hx₀_bot zero_lt_one
    rw [smul_zero, add_zero] at hmem; conv_lhs at hmem => rw [← EReal.coe_toReal hx₀ hx₀_bot]
    simpa using hmem

/-- If `f : E → EReal` is proper, then `recessionFun f` is also proper. -/
theorem IsProper.recessionFun {f : E → EReal} (hf : IsProper f) : IsProper (recessionFun f) :=
  isProper_iff.2 ⟨hf.recessionFun_ne_bot, 0, by rw [recessionFun_zero hf]; exact EReal.zero_ne_top⟩

/-- Positive homogeneity of degree `1` of `recessionFun` for positive scalars `0 < c`. -/
theorem recessionFun_smul_of_pos {f : E → EReal} {c : ℝ} (hc : 0 < c) (d : E) :
    recessionFun f (c • d) = (c : EReal) * recessionFun f d := by
  refine le_antisymm ?_ ?_
  · rw [recessionFun_le_iff]; intro x hx_top hx_bot t ht
    have hmul := mul_le_mul_of_nonneg_left
      (mul_sub_toReal_le_recessionFun (d := d) hx_top hx_bot (mul_pos ht hc))
      (EReal.coe_nonneg.2 hc.le)
    have hcoeff : c * (t * c)⁻¹ = t⁻¹ := by field_simp [hc.ne', ht.ne']
    rwa [← mul_assoc, ← EReal.coe_mul, hcoeff, ← smul_smul] at hmul
  · have hle : recessionFun f d ≤ ((c⁻¹ : ℝ) : EReal) * recessionFun f (c • d) := by
      rw [recessionFun_le_iff]; intro x hx_top hx_bot t ht
      have hmul := mul_le_mul_of_nonneg_left
        (mul_sub_toReal_le_recessionFun (d := c • d) hx_top hx_bot (mul_pos ht (inv_pos.2 hc)))
        (EReal.coe_nonneg.2 (inv_pos.2 hc).le)
      have hcoeff : c⁻¹ * (t * c⁻¹)⁻¹ = t⁻¹ := by field_simp [hc.ne', ht.ne']
      have hsmul : (t * c⁻¹) • (c • d) = t • d := by
        rw [smul_smul, mul_assoc, inv_mul_cancel₀ hc.ne', mul_one]
      rwa [← mul_assoc, ← EReal.coe_mul, hcoeff, hsmul] at hmul
    have hmul := mul_le_mul_of_nonneg_left hle (EReal.coe_nonneg.2 hc.le)
    rwa [← mul_assoc, ← EReal.coe_mul, mul_inv_cancel₀ hc.ne', EReal.coe_one, one_mul] at hmul

/-- Subadditivity of `recessionFun f` for any proper functional `f : E → EReal`. -/
theorem recessionFun_add_le_of_isProper {f : E → EReal} (hf : IsProper f) (d₁ d₂ : E) :
    recessionFun f (d₁ + d₂) ≤ recessionFun f d₁ + recessionFun f d₂ := by
  refine EReal.le_add_of_forall_gt (.inl (hf.recessionFun_ne_bot d₁))
    (.inr (hf.recessionFun_ne_bot d₂)) fun a ha b hb ↦ ?_
  rcases eq_or_ne a ⊤ with rfl | ha_top
  · rw [EReal.top_add_of_ne_bot (bot_le.trans_lt hb).ne']; exact le_top
  · rcases eq_or_ne b ⊤ with rfl | hb_top
    · rw [EReal.add_top_of_ne_bot (bot_le.trans_lt ha).ne']; exact le_top
    · lift a to ℝ using ⟨ha_top, (bot_le.trans_lt ha).ne'⟩
      lift b to ℝ using ⟨hb_top, (bot_le.trans_lt hb).ne'⟩
      have hab := (Set.recessionCone ℝ {p : E × ℝ | f p.1 ≤ p.2}).add_mem
        ((mem_recessionCone_epigraph_iff hf).2 ha.le) ((mem_recessionCone_epigraph_iff hf).2 hb.le)
      simpa [← EReal.coe_add] using (mem_recessionCone_epigraph_iff hf).1 hab

/-- Subadditivity of `recessionFun f` whenever `f` never takes `⊥` and
`recessionFun f d₁ ≠ ⊥ ∨ recessionFun f d₂ ≠ ⊤`. -/
theorem recessionFun_add_le {f : E → EReal} (hbot : ∀ x, f x ≠ ⊥) {d₁ d₂ : E}
    (h : recessionFun f d₁ ≠ ⊥ ∨ recessionFun f d₂ ≠ ⊤) :
    recessionFun f (d₁ + d₂) ≤ recessionFun f d₁ + recessionFun f d₂ := by
  by_cases hdom : ∃ x₀, f x₀ ≠ ⊤
  · exact recessionFun_add_le_of_isProper (isProper_iff.2 ⟨hbot, hdom⟩) d₁ d₂
  · push Not at hdom; have htop : f = ⊤ := funext hdom
    rcases h with hd₁ | _
    · exact absurd (by simp [htop]) hd₁
    · simp [htop]

/-- Convexity of the real epigraph of `recessionFun f` whenever `f` never takes `⊥`. -/
theorem convex_epigraph_recessionFun {f : E → EReal} (hbot : ∀ x, f x ≠ ⊥) :
    Convex ℝ {p : E × ℝ | recessionFun f p.1 ≤ p.2} := by
  by_cases hdom : ∃ x₀, f x₀ ≠ ⊤
  · rw [epigraph_recessionFun_eq_recessionCone (isProper_iff.2 ⟨hbot, hdom⟩)]
    exact PointedCone.convex (Set.recessionCone ℝ {p : E × ℝ | f p.1 ≤ p.2})
  · push Not at hdom; simp [funext hdom, convex_univ]

/-- Incremental bound `f (x + d) ≤ f x + recessionFun f d` at any finite-valued `x`. -/
theorem apply_add_le_add_recessionFun {f : E → EReal} {x d : E} (hx : f x ≠ ⊤)
    (hbot : f x ≠ ⊥) : f (x + d) ≤ f x + recessionFun f d := by
  have hmem := mul_sub_toReal_le_recessionFun (d := d) hx hbot zero_lt_one
  simp only [inv_one, EReal.coe_one, one_mul, one_smul] at hmem
  have hadd := (EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _))).1
    hmem
  rwa [add_comm (recessionFun f d), EReal.coe_toReal hx hbot] at hadd

/-- Incremental bound `f (x + d) ≤ f x + recessionFun f d` for proper `f` at `f x ≠ ⊤`. -/
theorem IsProper.apply_add_le_add_recessionFun {f : E → EReal} (hf : IsProper f) {x d : E}
    (hx : f x ≠ ⊤) : f (x + d) ≤ f x + TauCeti.recessionFun f d :=
  TauCeti.apply_add_le_add_recessionFun hx (hf.ne_bot x)

/-- Monotonicity of `t ↦ ((t⁻¹ : ℝ) : EReal) * (f (x₀ + t • d) - (f x₀).toReal)` on `(0, +∞)` when
`f` is proper and has convex real epigraph. -/
theorem monotoneOn_recessionQuotient {f : E → EReal} (hf : IsProper f)
    (hconv : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) {x₀ : E} (hx₀ : f x₀ ≠ ⊤) (d : E) :
    MonotoneOn (fun t : ℝ ↦ ((t⁻¹ : ℝ) : EReal) * (f (x₀ + t • d) - (f x₀).toReal)) (Ioi 0) := by
  intro s hs t ht hst; dsimp only
  have hs_pos : 0 < s := hs; have ht_pos : 0 < t := ht
  rcases eq_or_ne (f (x₀ + t • d)) ⊤ with hft_top | hft_top
  · rw [hft_top, EReal.top_sub_coe, EReal.coe_mul_top_of_pos (inv_pos.2 ht_pos)]; exact le_top
  · have hcomb : x₀ + s • d = (1 - s / t) • x₀ + (s / t) • (x₀ + t • d) := by
      rw [smul_add, ← add_assoc, ← add_smul, sub_add_cancel, one_smul, smul_smul,
        div_mul_cancel₀ s ht_pos.ne']
    have hle := le_coe_of_convex_epigraph hconv hx₀ hft_top
      (sub_nonneg.2 ((div_le_one₀ ht_pos).2 hst)) (div_nonneg hs_pos.le ht_pos.le)
      (sub_add_cancel 1 (s / t))
    rw [← hcomb] at hle
    have hsub : f (x₀ + s • d) - (f x₀).toReal ≤
        (((s / t) * ((f (x₀ + t • d)).toReal - (f x₀).toReal) : ℝ) : EReal) := by
      have h1 := EReal.sub_le_sub hle (le_refl ((f x₀).toReal : EReal))
      rw [← EReal.coe_sub] at h1; exact h1.trans (EReal.coe_le_coe_iff.2 (by linarith))
    have hmul := mul_le_mul_of_nonneg_left hsub (EReal.coe_nonneg.2 (inv_pos.2 hs_pos).le)
    rw [← EReal.coe_mul] at hmul
    rw [← EReal.coe_toReal hft_top (hf.ne_bot (x₀ + t • d)), ← EReal.coe_sub, ← EReal.coe_mul]
    refine hmul.trans (EReal.coe_le_coe_iff.2 ?_)
    have hinv : s⁻¹ * ((s / t) * ((f (x₀ + t • d)).toReal - (f x₀).toReal)) =
        t⁻¹ * ((f (x₀ + t • d)).toReal - (f x₀).toReal) := by field_simp [hs_pos.ne', ht_pos.ne']
    linarith

/-- For a proper functional `f` with convex real epigraph and `f x₀ ≠ ⊤`, the forward ray
difference quotients from `x₀` converge as `t → +∞` to their supremum over `(0, +∞)`. -/
theorem tendsto_recessionQuotient_atTop_sSup {f : E → EReal} (hf : IsProper f)
    (hconv : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) {x₀ : E} (hx₀ : f x₀ ≠ ⊤) (d : E) :
    Tendsto (fun t : ℝ ↦ ((t⁻¹ : ℝ) : EReal) * (f (x₀ + t • d) - (f x₀).toReal)) atTop
      (𝓝 (sSup ((fun t : ℝ ↦ ((t⁻¹ : ℝ) : EReal) * (f (x₀ + t • d) - (f x₀).toReal)) ''
        Ioi 0))) := by
  set q : ℝ → EReal := fun t ↦ ((t⁻¹ : ℝ) : EReal) * (f (x₀ + t • d) - (f x₀).toReal)
  have hmono := monotoneOn_recessionQuotient hf hconv hx₀ d
  set g : ℝ → EReal := fun t ↦ q (max t 1)
  have hg_mono : Monotone g := fun s t hst ↦
    hmono (lt_of_lt_of_le zero_lt_one (le_max_right s 1))
      (lt_of_lt_of_le zero_lt_one (le_max_right t 1)) (max_le_max_right 1 hst)
  have hsup_eq : (⨆ t, g t) = sSup (q '' Ioi 0) :=
    le_antisymm
      (iSup_le fun t ↦ le_sSup ⟨max t 1, lt_of_lt_of_le zero_lt_one (le_max_right t 1), rfl⟩)
      (sSup_le fun _ ⟨t, (ht : 0 < t), hq⟩ ↦ hq ▸
        (hmono ht (lt_of_lt_of_le zero_lt_one (le_max_right t 1)) (le_max_left t 1)).trans
          (le_iSup g t))
  rw [← hsup_eq]
  refine (tendsto_atTop_iSup hg_mono).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with t ht; simp only [g, max_eq_left ht]
end RecessionEpigraph
/-! ### Support-function duality and basepoint independence on locally convex spaces -/

section TopologicalRecessionHelper
variable {E : Type*} [AddCommMonoid E] [Module ℝ E] [TopologicalSpace E]
private lemma strongDual_apply_le_sSup_recessionQuotient {f : E → EReal} (hf : IsProper f)
    {x₀ : E} (hx₀ : f x₀ ≠ ⊤) {ℓ : StrongDual ℝ E}
    (hℓ : fenchelConjugate (topDualPairing ℝ E).flip f ℓ ≠ ⊤) (d : E) :
    (ℓ d : EReal) ≤
      sSup ((fun t : ℝ ↦ ((t⁻¹ : ℝ) : EReal) * (f (x₀ + t • d) - (f x₀).toReal)) '' Ioi 0) := by
  have hℓ_bot : fenchelConjugate (topDualPairing ℝ E).flip f ℓ ≠ ⊥ :=
    fenchelConjugate_ne_bot (topDualPairing ℝ E).flip hx₀ ℓ
  refine EReal.ge_of_forall_gt_iff_ge.1 fun r hr ↦ ?_
  have hr' : r < ℓ d := EReal.coe_lt_coe_iff.1 hr
  set c : ℝ := ℓ x₀ - (fenchelConjugate (topDualPairing ℝ E).flip f ℓ).toReal - (f x₀).toReal
  set t : ℝ := max 1 ((|c| + 1) / (ℓ d - r))
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hfy := le_add_fenchelConjugate (topDualPairing ℝ E).flip (hf.ne_bot (x₀ + t • d)) hℓ_bot
  simp only [map_add, map_smul] at hfy
  change (ℓ x₀ + t * ℓ d : ℝ) ≤
      f (x₀ + t • d) + fenchelConjugate (topDualPairing ℝ E).flip f ℓ at hfy
  rw [← EReal.coe_toReal hℓ hℓ_bot] at hfy
  have hsub : ((ℓ x₀ + t * ℓ d - (fenchelConjugate (topDualPairing ℝ E).flip f ℓ).toReal : ℝ) :
      EReal) ≤ f (x₀ + t • d) := by
    rw [EReal.coe_sub]; exact EReal.sub_le_of_le_add <| by simpa [← EReal.coe_add] using hfy
  have hsub2 : ((c + t * ℓ d : ℝ) : EReal) ≤ f (x₀ + t • d) - (f x₀).toReal := by
    simpa only [← EReal.coe_sub, c, sub_right_comm, add_sub_right_comm] using
      EReal.sub_le_sub hsub (le_refl ((f x₀).toReal : EReal))
  have hmul := mul_le_mul_of_nonneg_left hsub2 (EReal.coe_nonneg.2 (inv_pos.2 ht_pos).le)
  refine le_trans ?_ (hmul.trans (le_sSup ⟨t, ht_pos, rfl⟩))
  rw [← EReal.coe_mul, EReal.coe_le_coe_iff]
  have hden_pos : 0 < ℓ d - r := sub_pos.2 hr'
  have hbound := mul_le_mul_of_nonneg_right (le_max_right 1 ((|c| + 1) / (ℓ d - r))) hden_pos.le
  rw [div_mul_cancel₀ _ hden_pos.ne'] at hbound
  have hlin : t * r ≤ c + t * ℓ d := by linarith [neg_abs_le c]
  calc
    r = t⁻¹ * (t * r) := by rw [inv_mul_cancel_left₀ ht_pos.ne']
    _ ≤ t⁻¹ * (c + t * ℓ d) := mul_le_mul_of_nonneg_left hlin (inv_pos.2 ht_pos).le
end TopologicalRecessionHelper
section LocallyConvexRecession
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
/-- **Support-function duality for the recession function.** On a real locally convex topological
vector space `E`, if `f : E → EReal` is proper, lower semicontinuous, and has convex real epigraph,
then `recessionFun f` equals the support function of `dom(f⋆)` in `StrongDual ℝ E`. -/
theorem recessionFun_eq_sSup_strongDual {f : E → EReal} (hf : IsProper f)
    (hconv : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (hlsc : LowerSemicontinuous f) (d : E) :
    recessionFun f d =
      sSup ((fun ℓ : StrongDual ℝ E ↦ (ℓ d : EReal)) ''
        {ℓ : StrongDual ℝ E | fenchelConjugate (topDualPairing ℝ E).flip f ℓ ≠ ⊤}) := by
  let S : Set (StrongDual ℝ E) :=
    {ℓ : StrongDual ℝ E | fenchelConjugate (topDualPairing ℝ E).flip f ℓ ≠ ⊤}
  obtain ⟨x₀, hx₀⟩ := hf.exists_ne_top
  have hx₀_bot := hf.ne_bot x₀
  refine le_antisymm ?_ ?_
  · let σ : EReal := sSup ((fun ℓ : StrongDual ℝ E ↦ (ℓ d : EReal)) '' S)
    change recessionFun f d ≤ σ
    rcases eq_or_ne σ ⊤ with hσ_top | hσ_top
    · rw [hσ_top]; exact le_top
    · have hbiconj := fenchelConjugate_flip_fenchelConjugate_eq
        (B := (topDualPairing ℝ E).flip) (fun ℓ ↦ ⟨ℓ, fun _ ↦ rfl⟩) hconv hlsc hf.ne_bot
      have hS_ne : S.Nonempty := by
        by_contra hS_emp; rw [not_nonempty_iff_eq_empty] at hS_emp
        have htop_all : ∀ ℓ : StrongDual ℝ E, fenchelConjugate (topDualPairing ℝ E).flip f ℓ = ⊤ :=
          fun ℓ ↦ by_contra fun hne ↦ hS_emp.subset hne
        have h1 := (congrFun hbiconj x₀).symm
        rw [show fenchelConjugate (topDualPairing ℝ E).flip f = ⊤ from funext htop_all,
          fenchelConjugate_top] at h1
        exact hx₀_bot h1
      obtain ⟨ℓ₀, hℓ₀⟩ := hS_ne
      have hσ_bot : σ ≠ ⊥ := ne_bot_of_le_ne_bot (EReal.coe_ne_bot (ℓ₀ d)) (le_sSup ⟨ℓ₀, hℓ₀, rfl⟩)
      set s : ℝ := σ.toReal
      have hσ_eq : (s : EReal) = σ := EReal.coe_toReal hσ_top hσ_bot
      rw [← hσ_eq, recessionFun_le_iff]; intro x hx_top hx_bot t ht
      have hfx_le : f (x + t • d) ≤ (((f x).toReal + t * s : ℝ) : EReal) := by
        rw [(congrFun hbiconj (x + t • d)).symm]
        refine fenchelConjugate_le _ fun ℓ ↦ ?_
        by_cases hℓ : ℓ ∈ S
        · have hℓd : ℓ d ≤ s := EReal.coe_le_coe_iff.1 (hσ_eq.symm ▸ le_sSup ⟨ℓ, hℓ, rfl⟩)
          have hfy := sub_le_fenchelConjugate (topDualPairing ℝ E).flip f x ℓ
          simp only [LinearMap.flip_apply, topDualPairing_apply, map_add, map_smul, smul_eq_mul]
            at hfy ⊢
          have hfy' : (ℓ x : EReal) - ((f x).toReal : EReal) ≤
              fenchelConjugate (topDualPairing ℝ E).flip f ℓ := by
            rwa [EReal.coe_toReal hx_top hx_bot]
          have hℓ_bot := fenchelConjugate_ne_bot (topDualPairing ℝ E).flip hx_top ℓ
          rw [← EReal.coe_toReal hℓ hℓ_bot, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hfy' ⊢
          nlinarith
        · rw [not_not.1 hℓ, EReal.sub_top]; exact bot_le
      have hsub : f (x + t • d) - (f x).toReal ≤ ((t * s : ℝ) : EReal) := by
        rw [EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _)),
          ← EReal.coe_add, add_comm (t * s)]
        exact hfx_le
      simpa [← EReal.coe_mul, inv_mul_cancel_left₀ ht.ne'] using
        mul_le_mul_of_nonneg_left hsub (EReal.coe_nonneg.2 (inv_pos.2 ht).le)
  · refine sSup_le fun _ ⟨ℓ, hℓ, hq⟩ ↦ hq ▸
      (strongDual_apply_le_sSup_recessionQuotient hf hx₀ hℓ d).trans
        (sSup_le fun _ ⟨t, (ht : 0 < t), htq⟩ ↦ htq ▸ mul_sub_toReal_le_recessionFun hx₀ hx₀_bot ht)

/-- **Basepoint independence of the recession function.** On a real locally convex topological
vector space `E`, if `f` is proper, lower semicontinuous, and has convex real epigraph, then for
every `x₀` with `f x₀ ≠ ⊤`, `recessionFun f d` equals the supremum of difference quotients anchored
at `x₀` alone. -/
theorem recessionFun_eq_sSup_Ioi {f : E → EReal} (hf : IsProper f)
    (hconv : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (hlsc : LowerSemicontinuous f)
    {x₀ : E} (hx₀ : f x₀ ≠ ⊤) (d : E) :
    recessionFun f d =
      sSup ((fun t : ℝ ↦ ((t⁻¹ : ℝ) : EReal) * (f (x₀ + t • d) - (f x₀).toReal)) '' Ioi 0) := by
  refine le_antisymm ?_
    (sSup_le fun _ ⟨t, (ht : 0 < t), hq⟩ ↦ hq ▸
      mul_sub_toReal_le_recessionFun hx₀ (hf.ne_bot x₀) ht)
  rw [recessionFun_eq_sSup_strongDual hf hconv hlsc d]
  exact sSup_le fun _ ⟨ℓ, hℓ, hq⟩ ↦ hq ▸ strongDual_apply_le_sSup_recessionQuotient hf hx₀ hℓ d

/-- **Asymptotic limit formula for the recession function.** On a real locally convex topological
vector space `E`, if `f` is proper, lower semicontinuous, and has convex real epigraph, then for
every `x₀` with `f x₀ ≠ ⊤`, `t⁻¹ * (f (x₀ + t • d) - (f x₀).toReal)` tends to `recessionFun f d` as
`t → +∞`. -/
theorem tendsto_recessionQuotient_atTop_recessionFun {f : E → EReal} (hf : IsProper f)
    (hconv : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (hlsc : LowerSemicontinuous f)
    {x₀ : E} (hx₀ : f x₀ ≠ ⊤) (d : E) :
    Tendsto (fun t : ℝ ↦ ((t⁻¹ : ℝ) : EReal) * (f (x₀ + t • d) - (f x₀).toReal))
      atTop (𝓝 (recessionFun f d)) := by
  rw [recessionFun_eq_sSup_Ioi hf hconv hlsc hx₀ d]
  exact tendsto_recessionQuotient_atTop_sSup hf hconv hx₀ d

/-- Lower semicontinuity of `recessionFun f` on a locally convex space when `f` is proper, lower
semicontinuous, and has convex real epigraph. -/
theorem lowerSemicontinuous_recessionFun {f : E → EReal} (hf : IsProper f)
    (hconv : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (hlsc : LowerSemicontinuous f) :
    LowerSemicontinuous (recessionFun f) := by
  let S := {ℓ : StrongDual ℝ E | fenchelConjugate (topDualPairing ℝ E).flip f ℓ ≠ ⊤}
  have heq : recessionFun f = fun d : E ↦ ⨆ ℓ : S, ((ℓ.val d : ℝ) : EReal) := by
    ext d; rw [recessionFun_eq_sSup_strongDual hf hconv hlsc d, sSup_image']
  rw [heq]
  exact lowerSemicontinuous_iSup fun ℓ ↦
    (continuous_coe_real_ereal.comp ℓ.val.continuous).lowerSemicontinuous
end LocallyConvexRecession
/-! ### Bridge to `TauCeti.recessionConstant` on `[0, +∞)` -/

section RecessionConstantBridge
/-- **Bridge between `TauCeti.recessionConstant` and `TauCeti.recessionFun`.** For any function
`U : ℝ → ℝ` convex on `Ici 0`, its half-line recession constant `recessionConstant U` agrees with
the recession function at direction `1` of the extension of `U` by `⊤` outside `Ici 0`. -/
theorem recessionConstant_eq_recessionFun_ite {U : ℝ → ℝ} (hU : ConvexOn ℝ (Ici 0) U) :
    recessionConstant U =
      recessionFun (fun s : ℝ ↦ if s ∈ Ici (0 : ℝ) then (U s : EReal) else ⊤) 1 := by
  let φ : ℝ → EReal := fun s ↦ if s ∈ Ici (0 : ℝ) then (U s : EReal) else ⊤
  have hφ_prop : IsProper φ := isProper_ite nonempty_Ici U
  have hφ_conv : Convex ℝ {p : ℝ × ℝ | φ p.1 ≤ p.2} := convexOn_iff_convex_epigraph_ite.1 hU
  have hφ0 : φ 0 ≠ ⊤ := by simp [φ]
  have hφ0_val : (φ 0).toReal = U 0 := by simp [φ]
  have hlim_U := hU.tendsto_div_recessionConstant
  have hdiv_zero (c : ℝ) : Tendsto (fun t : ℝ ↦ ((c / t : ℝ) : EReal)) atTop (𝓝 0) :=
    EReal.coe_zero ▸ EReal.tendsto_coe.2 (tendsto_const_nhds.div_atTop tendsto_id)
  refine le_antisymm ?_ ?_
  · have hq0 := tendsto_recessionQuotient_atTop_sSup hφ_prop hφ_conv hφ0 1
    have hsum := (EReal.continuousAt_add (Or.inr EReal.zero_ne_bot)
      (Or.inr EReal.zero_ne_top)).tendsto.comp (hq0.prodMk_nhds (hdiv_zero (U 0)))
    rw [add_zero] at hsum
    have hcongr : Tendsto (fun t : ℝ ↦ ((U t / t : ℝ) : EReal)) atTop
        (𝓝 (sSup ((fun t : ℝ ↦ ((t⁻¹ : ℝ) : EReal) * (φ (0 + t • 1) - (φ 0).toReal)) ''
          Ioi 0))) := by
      refine hsum.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with t ht
      change ((t⁻¹ : ℝ) : EReal) * (φ (0 + t • 1) - (φ 0).toReal) + ((U 0 / t : ℝ) : EReal) =
        ((U t / t : ℝ) : EReal)
      rw [show φ (0 + t • (1 : ℝ)) = (U t : EReal) by simp [φ, ht.le], hφ0_val, ← EReal.coe_sub,
        ← EReal.coe_mul, ← EReal.coe_add]
      congr 1; field_simp [ht.ne']; ring
    rw [tendsto_nhds_unique hlim_U hcongr]
    exact sSup_le fun _ ⟨t, (ht : 0 < t), hq⟩ ↦ hq ▸
      mul_sub_toReal_le_recessionFun hφ0 (hφ_prop.ne_bot 0) ht
  · rw [recessionFun_le_iff]; intro x hx_top _ t ht
    have hx_nonneg : 0 ≤ x := by
      change x ∈ Ici (0 : ℝ); by_contra hx_not; exact hx_top (by simp [hx_not])
    have hqx := tendsto_recessionQuotient_atTop_sSup hφ_prop hφ_conv hx_top 1
    have hshift := hlim_U.comp (tendsto_atTop_add_const_left atTop x tendsto_id)
    have hratio : Tendsto (fun s : ℝ ↦ (((x + s) / s : ℝ) : EReal)) atTop (𝓝 (1 : EReal)) := by
      rw [← EReal.coe_one]; refine EReal.tendsto_coe.2 ?_
      have h1 : Tendsto (fun s : ℝ ↦ x / s + 1) atTop (𝓝 (0 + 1)) :=
        (tendsto_const_nhds.div_atTop tendsto_id).add tendsto_const_nhds
      rw [zero_add] at h1; refine h1.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with s hs; field_simp [hs.ne']
    have hmul_lim := EReal.Tendsto.mul hratio hshift (.inl one_ne_zero) (.inl one_ne_zero)
      (.inl (EReal.coe_ne_bot 1)) (.inl (EReal.coe_ne_top 1))
    rw [one_mul] at hmul_lim
    have htot := (EReal.continuousAt_add (Or.inr EReal.zero_ne_bot)
      (Or.inr EReal.zero_ne_top)).tendsto.comp (hmul_lim.prodMk_nhds (hdiv_zero (-U x)))
    rw [add_zero] at htot
    have hcongr_x : Tendsto (fun s : ℝ ↦ ((s⁻¹ : ℝ) : EReal) * (φ (x + s • 1) - (φ x).toReal))
        atTop (𝓝 (recessionConstant U)) := by
      refine htot.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with s hs
      have hxs_pos : 0 < x + s := add_pos_of_nonneg_of_pos hx_nonneg hs
      change (((x + s) / s : ℝ) : EReal) * ((U (x + s) / (x + s) : ℝ) : EReal) +
          ((-U x / s : ℝ) : EReal) = ((s⁻¹ : ℝ) : EReal) * (φ (x + s • 1) - (φ x).toReal)
      rw [show φ (x + s • (1 : ℝ)) = (U (x + s) : EReal) by simp [φ, hxs_pos.le],
        show (φ x).toReal = U x by simp [φ, hx_nonneg], ← EReal.coe_sub, ← EReal.coe_mul,
        ← EReal.coe_mul, ← EReal.coe_add]
      congr 1; field_simp [hs.ne', hxs_pos.ne']; ring
    rw [← tendsto_nhds_unique hqx hcongr_x]; exact le_sSup ⟨t, ht, rfl⟩
end RecessionConstantBridge
/-! ### Non-vacuity and separation witnesses -/

section NormedWitnesses
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- The recession function of `x ↦ (‖x‖ : EReal)` on any real normed space is the norm itself. -/
@[simp, grind =] theorem recessionFun_norm (d : E) :
    recessionFun (fun x : E ↦ (‖x‖ : EReal)) d = (‖d‖ : EReal) := by
  refine le_antisymm ?_ ?_
  · rw [recessionFun_le_iff]; intro x _ _ t ht
    rw [EReal.toReal_coe, ← EReal.coe_sub, ← EReal.coe_mul, EReal.coe_le_coe_iff]
    have h1 := norm_add_le x (t • d); rw [norm_smul, Real.norm_of_nonneg ht.le] at h1
    have htri : ‖x + t • d‖ - ‖x‖ ≤ t * ‖d‖ := by linarith
    exact (mul_le_mul_of_nonneg_left htri (inv_pos.2 ht).le).trans_eq
      (inv_mul_cancel_left₀ ht.ne' ‖d‖)
  · simpa using mul_sub_toReal_le_recessionFun (f := fun x : E ↦ (‖x‖ : EReal)) (x := 0) (d := d)
      (EReal.coe_ne_top _) (EReal.coe_ne_bot _) zero_lt_one

/-- For the quadratic functional `x ↦ (‖x‖ ^ 2 : EReal)`, every nonzero direction `d ≠ 0` has
infinite recession slope `recessionFun (fun x ↦ (‖x‖ ^ 2 : EReal)) d = ⊤`. -/
theorem recessionFun_norm_sq_of_ne_zero {d : E} (hd : d ≠ 0) :
    recessionFun (fun x : E ↦ ((‖x‖ ^ 2 : ℝ) : EReal)) d = ⊤ := by
  refine top_le_iff.1 (EReal.ge_of_forall_gt_iff_ge.1 fun r _ ↦ ?_)
  have hd_pos : 0 < ‖d‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hd)
  set t : ℝ := max 1 ((|r| + 1) / ‖d‖ ^ 2)
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine le_trans ?_ (mul_sub_toReal_le_recessionFun (f := fun x : E ↦ ((‖x‖ ^ 2 : ℝ) : EReal))
    (x := 0) (d := d) (EReal.coe_ne_top _) (EReal.coe_ne_bot _) ht_pos)
  simp only [zero_add, norm_smul, Real.norm_of_nonneg ht_pos.le, mul_pow, norm_zero,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, EReal.coe_zero, EReal.toReal_zero,
    sub_zero, ← EReal.coe_mul, EReal.coe_le_coe_iff]
  have hsimp : t⁻¹ * (t ^ 2 * ‖d‖ ^ 2) = t * ‖d‖ ^ 2 := by field_simp [ht_pos.ne']
  rw [hsimp]
  have hmul := mul_le_mul_of_nonneg_right (le_max_right 1 ((|r| + 1) / ‖d‖ ^ 2)) hd_pos.le
  rw [div_mul_cancel₀ _ hd_pos.ne'] at hmul; linarith [le_abs_self r]

/-- **Non-vacuity and separation witness for recession functions** on any nontrivial real normed
space `E`: the norm functional has finite positive recession slope `‖d‖` along `d ≠ 0`, whereas the
quadratic functional `‖x‖ ^ 2` has `recessionFun 0 = 0` and `recessionFun d = ⊤`. -/
theorem exists_recessionFun_norm_and_quadratic [Nontrivial E] :
    ∃ (f g : E → EReal) (d : E),
      IsProper f ∧ IsProper g ∧ LowerSemicontinuous f ∧ LowerSemicontinuous g ∧
        d ≠ 0 ∧ recessionFun f 0 = 0 ∧ recessionFun f d = (‖d‖ : EReal) ∧
        (0 : EReal) < recessionFun f d ∧ recessionFun f d < ⊤ ∧
        recessionFun g 0 = 0 ∧ recessionFun g d = ⊤ := by
  obtain ⟨d, hd⟩ := exists_ne (0 : E)
  let f : E → EReal := fun x ↦ (‖x‖ : EReal)
  let g : E → EReal := fun x ↦ ((‖x‖ ^ 2 : ℝ) : EReal)
  have hf_prop : IsProper f := isProper_coe (fun x : E ↦ ‖x‖)
  have hg_prop : IsProper g := isProper_coe (fun x : E ↦ ‖x‖ ^ 2)
  refine ⟨f, g, d, hf_prop, hg_prop,
    (continuous_coe_real_ereal.comp continuous_norm).lowerSemicontinuous,
    (continuous_coe_real_ereal.comp (continuous_norm.pow 2)).lowerSemicontinuous,
    hd, recessionFun_zero hf_prop, recessionFun_norm d, ?_, ?_, recessionFun_zero hg_prop,
    recessionFun_norm_sq_of_ne_zero hd⟩
  · rw [recessionFun_norm, EReal.coe_pos]; exact norm_pos_iff.2 hd
  · rw [recessionFun_norm]; exact EReal.coe_lt_top ‖d‖
end NormedWitnesses
section HilbertPerspectiveWitness
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
/-- **Non-vacuity witness for strict non-radial perspective convexity vs radial linearity and
Maréchal conjugation** on any nontrivial real inner product space `H`. -/
theorem exists_strict_realPerspective_and_conjugate [Nontrivial H] :
    ∃ (f : H → ℝ) (p₁ p₂ : H × ℝ),
      StrictConvexOn ℝ univ f ∧ 0 < p₁.2 ∧ 0 < p₂.2 ∧ p₁.2⁻¹ • p₁.1 ≠ p₂.2⁻¹ • p₂.1 ∧
        realPerspective f ((2⁻¹ : ℝ) • p₁ + (2⁻¹ : ℝ) • p₂) <
          (2⁻¹ : ℝ) * realPerspective f p₁ + (2⁻¹ : ℝ) * realPerspective f p₂ ∧
        realPerspective f ((2 : ℝ) • p₁) = 2 * realPerspective f p₁ ∧
        fenchelConjugate (prodPairing (innerₗ H))
          (erealPerspective (fun x ↦ (f x : EReal))) (0, 0) = 0 ∧
        fenchelConjugate (prodPairing (innerₗ H))
          (erealPerspective (fun x ↦ (f x : EReal))) (0, 1) = ⊤ := by
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  let f : H → ℝ := fun x ↦ ‖x‖ ^ 2
  have hf_strict : StrictConvexOn ℝ univ f := by
    simpa [f, Real.rpow_two] using (strictConvexOn_norm_rpow (E := H) (q := 2) one_lt_two)
  let p₁ : H × ℝ := (v, 1); let p₂ : H × ℝ := (0, 1)
  have hp₁ : p₁ ∈ {p : H × ℝ | 0 < p.2 ∧ p.2⁻¹ • p.1 ∈ (univ : Set H)} := ⟨zero_lt_one, trivial⟩
  have hp₂ : p₂ ∈ {p : H × ℝ | 0 < p.2 ∧ p.2⁻¹ • p.1 ∈ (univ : Set H)} := ⟨zero_lt_one, trivial⟩
  have hne : p₁.2⁻¹ • p₁.1 ≠ p₂.2⁻¹ • p₂.1 := by simpa [p₁, p₂] using hv
  have hstrict := strictConvex_realPerspective_of_ne hf_strict hp₁ hp₂ hne
    (a := 2⁻¹) (b := 2⁻¹) (by norm_num) (by norm_num) (by norm_num)
  have hhom := realPerspective_smul_of_pos f (c := 2) (by norm_num) (p := p₁) zero_lt_one
  let φ : H → EReal := fun x ↦ (f x : EReal)
  have hφ_prop : IsProper φ := isProper_coe f
  have hconj0 : fenchelConjugate (innerₗ H) φ 0 = 0 := by
    refine le_antisymm (fenchelConjugate_le (innerₗ H) fun x ↦ ?_) ?_
    · simp only [innerₗ_apply_apply, inner_zero_right, φ, f, ← EReal.coe_sub, zero_sub,
        ← EReal.coe_zero, EReal.coe_le_coe_iff]
      linarith [sq_nonneg ‖x‖]
    · simpa [φ, f] using sub_le_fenchelConjugate (innerₗ H) φ 0 0
  refine ⟨f, p₁, p₂, hf_strict, zero_lt_one, zero_lt_one, hne, hstrict, hhom, ?_, ?_⟩
  · rw [fenchelConjugate_erealPerspective_ite (innerₗ H) hφ_prop 0 0, hconj0]; simp
  · rw [fenchelConjugate_erealPerspective_ite (innerₗ H) hφ_prop 0 1, hconj0]
    have hnot : ¬ ((0 : EReal) ≤ ((-1 : ℝ) : EReal)) := by
      rw [← EReal.coe_zero, EReal.coe_le_coe_iff]; norm_num
    exact ite_eq_right hnot
end HilbertPerspectiveWitness
end TauCeti
end
end
