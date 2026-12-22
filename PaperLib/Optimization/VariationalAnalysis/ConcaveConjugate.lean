/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Strict
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Algebra.Module.LocallyConvex
public import TauCeti.Analysis.Convex.Conjugate

import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Convex.EffectiveDomain.Basic
import TauCeti.Analysis.Convex.FenchelMoreau
import TauCeti.Analysis.Convex.FenchelRockafellar

/-!
# The Concave Conjugate and Concave–Indicator Fenchel Duality

For real vector spaces `E` and `F` paired by `B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ`, the *concave conjugate* of
`g : E → EReal` is `g_*(v) = ⨅ x : E, ((B x v : EReal) - g x)` (R. T. Rockafellar, *Convex
Analysis*, Princeton University Press, 1970, §§12, 30–31). Simultaneous sign reflection relates
`erealConcaveConjugate` to `TauCeti.fenchelConjugate` via `g_*(v) = -(-g)^*(-v)`, transferring
hypograph convexity, upper semicontinuity, and Fenchel–Moreau biconjugation `g_{**} = g`.

On a complete real inner product space `G`, Fenchel–Moreau biconjugation and Hilbert-space
Fenchel–Rockafellar strong duality yield composite convex biconjugate and concave-indicator
duality identities along parameterizations `z : U → G` over `S : Set U`, paired with a smooth
strictly concave sharpness counterexample on `EuclideanSpace ℝ (Fin 2)` when `z '' S` is
non-convex.

## Main declarations

* `erealConcaveConjugate`, `erealConcaveConjugate_def`, `erealConcaveConjugate_apply`,
  `erealConcaveConjugate_eq_neg_fenchelConjugate`: concave conjugate definition and involution.
* `erealConcaveConjugate_le`, `le_erealConcaveConjugate_iff`, `le_erealConcaveConjugate`,
  `le_sub_erealConcaveConjugate`, `ne_top_of_erealConcaveConjugate_ne_bot`,
  `toReal_add_toReal_erealConcaveConjugate_le`, `erealConcaveConjugate_eq_bot_of_eq_top`,
  `erealConcaveConjugate_eq_top_iff`, `erealConcaveConjugate_ne_top`, `erealConcaveConjugate_bot`,
  `erealConcaveConjugate_top`, `erealConcaveConjugate_add_const`:
  concave Fenchel–Young calculus and shifts.
* `upperSemicontinuous_erealConcaveConjugate`, `upperSemicontinuous_erealConcaveConjugate_innerₗ`,
  `concave_hypograph_erealConcaveConjugate`,
  `le_erealConcaveConjugate_flip_erealConcaveConjugate`,
  `erealConcaveConjugate_flip_erealConcaveConjugate_eq`,
  `erealConcaveConjugate_innerₗ_erealConcaveConjugate_innerₗ`:
  upper semicontinuity, hypograph convexity, and concave Fenchel–Moreau biconjugation.
* `iSup_add_eq_iSup_sub_fenchelConjugate`, `iSup_le_iInf_sub_erealConcaveConjugate`,
  `iSup_coe_eq_iInf_sub_erealConcaveConjugate_of_convex`,
  `iSup_coe_eq_iInf_sub_erealConcaveConjugate_of_affine`,
  `exists_strict_lt_erealConcaveConjugate_nonconvex_image`: composite convex biconjugate supremum
  identity, concave-indicator duality, and non-convex image sharpness counterexample.

## References

* Dimitris Bertsimas, Xavier Boix, Kimberly Villalobos Carballo, Dick den Hertog, *Robust Upper
  Bounds for Adversarial Training*, arXiv:2112.09279 (2021) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Filter Set Topology
open scoped ContDiff InnerProductSpace

namespace VariationalAnalysis

section PrivateHelpers

private lemma ereal_le_coe_sub_comm {r : ℝ} {a b : EReal} :
    a ≤ (r : EReal) - b ↔ b ≤ (r : EReal) - a := by
  induction a <;> induction b <;> simp only [← EReal.coe_sub, EReal.coe_le_coe_iff,
    EReal.coe_sub_bot, EReal.sub_top, bot_le, le_top, le_bot_iff, top_le_iff,
    EReal.coe_ne_bot, EReal.coe_ne_top, top_ne_bot]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private lemma ereal_coe_sub_eq_top_iff {r : ℝ} {a : EReal} :
    (r : EReal) - a = ⊤ ↔ a = ⊥ := by induction a <;> simp [← EReal.coe_sub]

private lemma ereal_coe_sub_ne_bot_of_ne_top {r : ℝ} {a : EReal} (ha : a ≠ ⊤) :
    (r : EReal) - a ≠ ⊥ := by
  induction a with
  | bot => simp
  | coe s => rw [← EReal.coe_sub]; exact EReal.coe_ne_bot _
  | top => exact (ha rfl).elim

private lemma ereal_iSup_sub_coe {ι : Sort*} (f : ι → EReal) (a : ℝ) :
    (⨆ i, (f i - (a : EReal))) = (⨆ i, f i) - (a : EReal) :=
  (GaloisConnection.l_iSup (l := (· - (a : EReal))) (u := (· + (a : EReal))) fun _ _ ↦ by
    dsimp only
    rw [sub_eq_add_neg, ← EReal.coe_neg, ← EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot _))
      (.inl (EReal.coe_ne_top _)), sub_eq_add_neg, EReal.coe_neg, neg_neg]).symm

private lemma convex_epigraph_neg_of_convex_hypograph {E : Type*} [AddCommGroup E] [Module ℝ E]
    {g : E → EReal} (hg : Convex ℝ {p : E × ℝ | (p.2 : EReal) ≤ g p.1}) :
    Convex ℝ {p : E × ℝ | -g p.1 ≤ (p.2 : EReal)} := by
  let L : E × ℝ →ₗ[ℝ] E × ℝ := (LinearMap.fst ℝ E ℝ).prod (-LinearMap.snd ℝ E ℝ)
  have hpre : {p : E × ℝ | -g p.1 ≤ (p.2 : EReal)} =
      L ⁻¹' {q : E × ℝ | (q.2 : EReal) ≤ g q.1} := by
    ext ⟨x, r⟩; change -g x ≤ (r : EReal) ↔ ((-r : ℝ) : EReal) ≤ g x
    rw [EReal.coe_neg, EReal.neg_le]
  exact hpre ▸ hg.linear_preimage L

private lemma lowerSemicontinuous_neg_of_upperSemicontinuous {X : Type*} [TopologicalSpace X]
    {g : X → EReal} (hg : UpperSemicontinuous g) : LowerSemicontinuous (fun x ↦ -g x) := by
  intro x b hb
  filter_upwards [hg x (-b) (by simpa only [neg_neg] using EReal.neg_lt_neg_iff.mpr hb)] with y hy
  simpa only [neg_neg] using EReal.neg_lt_neg_iff.mpr hy

end PrivateHelpers

/-! ### Concave conjugate definition and calculus on real dual pairs -/

section DualPairMonoid
variable {E F : Type*} [AddCommMonoid E] [Module ℝ E] [AddCommMonoid F] [Module ℝ F]

/-- The *concave conjugate* of `g : E → EReal` with respect to `B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ`, defined at
`v : F` by `⨅ x : E, ((B x v : EReal) - g x)` (Rockafellar, *Convex Analysis*, §12). -/
def erealConcaveConjugate (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (g : E → EReal) (v : F) : EReal :=
  ⨅ x, ((B x v : EReal) - g x)

/-- Function-level defining formula for `VariationalAnalysis.erealConcaveConjugate`. -/
theorem erealConcaveConjugate_def (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (g : E → EReal) :
    erealConcaveConjugate B g = fun v ↦ ⨅ x, ((B x v : EReal) - g x) := (rfl)

-- Not `@[simp]`: preserves `simpNF` on
-- `erealConcaveConjugate_{bot,top,add_const}`.
/-- Pointwise defining formula for `VariationalAnalysis.erealConcaveConjugate`. -/
@[grind =] theorem erealConcaveConjugate_apply (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (g : E → EReal) (v : F) :
    erealConcaveConjugate B g v = ⨅ x, ((B x v : EReal) - g x) := (rfl)

/-- **Concave Fenchel–Young upper bound**: `erealConcaveConjugate B g v ≤ (B x v : EReal) - g x`. -/
theorem erealConcaveConjugate_le (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (g : E → EReal) (x : E) (v : F) :
    erealConcaveConjugate B g v ≤ (B x v : EReal) - g x :=
  iInf_le (fun x ↦ (B x v : EReal) - g x) x

/-- Characterization of lower bounds on `erealConcaveConjugate B g v`. -/
theorem le_erealConcaveConjugate_iff {B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ} {g : E → EReal} {v : F}
    {a : EReal} :
    a ≤ erealConcaveConjugate B g v ↔ ∀ x, a ≤ (B x v : EReal) - g x := le_iInf_iff

/-- Introduction rule for lower-bounding `erealConcaveConjugate B g v`. -/
theorem le_erealConcaveConjugate {B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ} {g : E → EReal} {v : F} {a : EReal}
    (h : ∀ x, a ≤ (B x v : EReal) - g x) : a ≤ erealConcaveConjugate B g v := le_iInf h

/-- **Concave Fenchel–Young inequality** in primal-upper-bound form:
`g x ≤ (B x v : EReal) - erealConcaveConjugate B g v` for all `x : E` and `v : F`. -/
theorem le_sub_erealConcaveConjugate (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (g : E → EReal) (x : E) (v : F) :
    g x ≤ (B x v : EReal) - erealConcaveConjugate B g v :=
  ereal_le_coe_sub_comm.mpr (erealConcaveConjugate_le B g x v)

/-- `erealConcaveConjugate B g` is `⊥` everywhere as soon as `g x = ⊤` at some point `x : E`. -/
theorem erealConcaveConjugate_eq_bot_of_eq_top (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) {g : E → EReal} {x : E}
    (hx : g x = ⊤) (v : F) : erealConcaveConjugate B g v = ⊥ :=
  le_bot_iff.mp <| by
    have h := erealConcaveConjugate_le B g x v
    rwa [hx, EReal.sub_top] at h

/-- Whenever `erealConcaveConjugate B g v ≠ ⊥`, `g` never takes `⊤`. -/
theorem ne_top_of_erealConcaveConjugate_ne_bot {B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ} {g : E → EReal} {v : F}
    (hv : erealConcaveConjugate B g v ≠ ⊥) (x : E) : g x ≠ ⊤ :=
  fun hx ↦ hv (erealConcaveConjugate_eq_bot_of_eq_top B hx v)

/-- `erealConcaveConjugate B g v = ⊤` holds if and only if `g` is identically `⊥`. -/
@[grind =] theorem erealConcaveConjugate_eq_top_iff {B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ} {g : E → EReal}
    {v : F} : erealConcaveConjugate B g v = ⊤ ↔ ∀ x, g x = ⊥ := by
  simp only [erealConcaveConjugate_apply, iInf_eq_top, ereal_coe_sub_eq_top_iff]

/-- If `g x ≠ ⊥` at some `x : E`, then `erealConcaveConjugate B g v ≠ ⊤` for all `v : F`. -/
theorem erealConcaveConjugate_ne_top (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) {g : E → EReal} {x : E}
    (hx : g x ≠ ⊥) (v : F) : erealConcaveConjugate B g v ≠ ⊤ :=
  fun h ↦ hx (erealConcaveConjugate_eq_top_iff.mp h x)

/-- **Concave Fenchel–Young inequality** between finite real representatives when `g x ≠ ⊥` and
`erealConcaveConjugate B g v ≠ ⊥`. -/
theorem toReal_add_toReal_erealConcaveConjugate_le {B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ} {g : E → EReal}
    {x : E} {v : F} (hx : g x ≠ ⊥) (hv : erealConcaveConjugate B g v ≠ ⊥) :
    (g x).toReal + (erealConcaveConjugate B g v).toReal ≤ B x v := by
  have hx_top := ne_top_of_erealConcaveConjugate_ne_bot hv x
  have hv_top := erealConcaveConjugate_ne_top B hx v
  have hle := erealConcaveConjugate_le B g x v
  rw [← EReal.coe_toReal hx_top hx, ← EReal.coe_toReal hv_top hv, ← EReal.coe_sub,
    EReal.coe_le_coe_iff] at hle; linarith

/-- The concave conjugate of `⊥` is identically `⊤`. -/
@[simp, grind =] theorem erealConcaveConjugate_bot (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (v : F) :
    erealConcaveConjugate B (⊥ : E → EReal) v = ⊤ :=
  erealConcaveConjugate_eq_top_iff.mpr fun _ ↦ rfl

/-- The concave conjugate of `⊤` is identically `⊥`. -/
@[simp, grind =] theorem erealConcaveConjugate_top (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (v : F) :
    erealConcaveConjugate B (⊤ : E → EReal) v = ⊥ :=
  erealConcaveConjugate_eq_bot_of_eq_top B (x := 0) rfl v

/-- Adding a finite real constant `r` to `g` subtracts `r` from `erealConcaveConjugate B g`. -/
@[simp] theorem erealConcaveConjugate_add_const (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (g : E → EReal) (r : ℝ)
    (v : F) :
    erealConcaveConjugate B (fun x ↦ g x + (r : EReal)) v =
      erealConcaveConjugate B g v - (r : EReal) := by
  rw [erealConcaveConjugate_apply, erealConcaveConjugate_apply, ← EReal.iInf_sub_coe]
  exact iInf_congr fun x ↦ EReal.coe_sub_add_coe (g x) (B x v) r

/-- Every concave conjugate is upper semicontinuous whenever each `B x` is continuous on `F`. -/
theorem upperSemicontinuous_erealConcaveConjugate {B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ} [TopologicalSpace F]
    (hB : ∀ x, Continuous (B x)) (g : E → EReal) :
    UpperSemicontinuous (erealConcaveConjugate B g) := by
  refine upperSemicontinuous_iInf fun x ↦ ?_
  generalize g x = c; induction c with
  | bot => simpa only [EReal.coe_sub_bot] using continuous_const.upperSemicontinuous
  | coe r =>
    have hcont : Continuous (fun v : F ↦ ((B x v - r : ℝ) : EReal)) :=
      continuous_coe_real_ereal.comp ((hB x).sub continuous_const)
    simpa only [EReal.coe_sub] using hcont.upperSemicontinuous
  | top => simpa only [EReal.sub_top] using continuous_const.upperSemicontinuous

end DualPairMonoid

section DualPairGroup
variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- **Convex–concave conjugation involution**:
`erealConcaveConjugate B g v = -TauCeti.fenchelConjugate B (fun x ↦ -g x) (-v)`. -/
theorem erealConcaveConjugate_eq_neg_fenchelConjugate (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (g : E → EReal)
    (v : F) :
    erealConcaveConjugate B g v = -TauCeti.fenchelConjugate B (fun x ↦ -g x) (-v) := by
  have hneg : -(⨆ x, ((B x (-v) : EReal) - (-g x))) = ⨅ x, -(((B x (-v) : EReal) - (-g x))) :=
    OrderIso.map_iSup EReal.negOrderIso _
  rw [erealConcaveConjugate_apply, TauCeti.fenchelConjugate_apply, hneg]
  refine iInf_congr fun x ↦ ?_
  rw [map_neg, EReal.neg_coe_sub, EReal.coe_neg, sub_eq_add_neg (-g x), neg_neg, add_comm,
    ← sub_eq_add_neg]

private lemma erealConcaveConjugate_flip_erealConcaveConjugate_eq_neg_biconjugate
    (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (g : E → EReal) (x : E) :
    erealConcaveConjugate B.flip (erealConcaveConjugate B g) x =
      -TauCeti.fenchelConjugate B.flip (TauCeti.fenchelConjugate B (fun z ↦ -g z)) x := by
  rw [erealConcaveConjugate_eq_neg_fenchelConjugate]; congr 1
  rw [TauCeti.fenchelConjugate_apply, TauCeti.fenchelConjugate_apply, ← (Equiv.neg F).iSup_comp]
  refine iSup_congr fun w ↦ ?_
  change ((B.flip (-w) (-x) : EReal) - -erealConcaveConjugate B g (-w)) = _
  rw [erealConcaveConjugate_eq_neg_fenchelConjugate, neg_neg, neg_neg, LinearMap.flip_apply,
    LinearMap.flip_apply, map_neg (B (-x)), map_neg B x, LinearMap.neg_apply, neg_neg]

/-- The real hypograph `{(v, r) : F × ℝ | (r : EReal) ≤ erealConcaveConjugate B g v}` is
convex. -/
theorem concave_hypograph_erealConcaveConjugate (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (g : E → EReal) :
    Convex ℝ {p : F × ℝ | (p.2 : EReal) ≤ erealConcaveConjugate B g p.1} := by
  let L : F × ℝ →ₗ[ℝ] F × ℝ := (-LinearMap.fst ℝ F ℝ).prod (-LinearMap.snd ℝ F ℝ)
  have hpre : {p : F × ℝ | (p.2 : EReal) ≤ erealConcaveConjugate B g p.1} =
      L ⁻¹' {q : F × ℝ | TauCeti.fenchelConjugate B (fun x ↦ -g x) q.1 ≤ (q.2 : EReal)} := by
    ext ⟨v, r⟩; change (r : EReal) ≤ erealConcaveConjugate B g v ↔
      TauCeti.fenchelConjugate B (fun x ↦ -g x) (-v) ≤ ((-r : ℝ) : EReal)
    rw [erealConcaveConjugate_eq_neg_fenchelConjugate, EReal.coe_neg, EReal.le_neg]
  exact hpre ▸ (TauCeti.convex_epigraph_fenchelConjugate B (fun x ↦ -g x)).linear_preimage L

/-- **Concave biconjugate inequality**:
`g ≤ erealConcaveConjugate B.flip (erealConcaveConjugate B g)`. -/
theorem le_erealConcaveConjugate_flip_erealConcaveConjugate (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ)
    (g : E → EReal) :
    g ≤ erealConcaveConjugate B.flip (erealConcaveConjugate B g) := fun x ↦ by
  rw [erealConcaveConjugate_flip_erealConcaveConjugate_eq_neg_biconjugate]
  simpa only [EReal.le_neg, neg_neg] using
    TauCeti.fenchelConjugate_flip_fenchelConjugate_le B (fun z ↦ -g z) x

/-- **Concave Fenchel–Moreau theorem** on a locally convex space `E` paired with `F` by `B`
representing `E →L[ℝ] ℝ` (Rockafellar, *Convex Analysis*, §12): if `g : E → EReal` has convex real
hypograph, is upper semicontinuous, and avoids `⊤`, then
`erealConcaveConjugate B.flip (erealConcaveConjugate B g) = g`. -/
theorem erealConcaveConjugate_flip_erealConcaveConjugate_eq [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
    {B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ} {g : E → EReal}
    (hB : ∀ ℓ : E →L[ℝ] ℝ, ∃ v, ∀ x, B x v = ℓ x)
    (hg : Convex ℝ {p : E × ℝ | (p.2 : EReal) ≤ g p.1})
    (husc : UpperSemicontinuous g) (htop : ∀ x, g x ≠ ⊤) :
    erealConcaveConjugate B.flip (erealConcaveConjugate B g) = g := by
  funext x; rw [erealConcaveConjugate_flip_erealConcaveConjugate_eq_neg_biconjugate]
  have hf_eq := TauCeti.fenchelConjugate_flip_fenchelConjugate_eq hB
    (convex_epigraph_neg_of_convex_hypograph hg)
    (lowerSemicontinuous_neg_of_upperSemicontinuous husc) (fun z ↦ by simp [htop z])
  rw [congrFun hf_eq x, neg_neg]

end DualPairGroup

/-! ### Inner product space specializations and concave–indicator Fenchel duality -/

section InnerProductBasic
variable {G : Type*} [SeminormedAddCommGroup G] [InnerProductSpace ℝ G]

/-- On a real seminormed inner product space `G`, `erealConcaveConjugate (innerₗ G) g` is upper
semicontinuous for every `g : G → EReal`. -/
theorem upperSemicontinuous_erealConcaveConjugate_innerₗ (g : G → EReal) :
    UpperSemicontinuous (erealConcaveConjugate (innerₗ G) g) :=
  upperSemicontinuous_erealConcaveConjugate
    (fun x ↦ (continuous_const.inner continuous_id).congr fun y ↦ (innerₗ_apply_apply x y).symm) g

/-- **Weak concave–indicator Fenchel duality** along `z : U → G` on a real seminormed inner
product space `G`. -/
theorem iSup_le_iInf_sub_erealConcaveConjugate {U : Type*} (g : G → EReal) (S : Set U)
    (z : U → G) :
    (⨆ δ ∈ S, g (z δ)) ≤
      ⨅ v ∈ {v : G | erealConcaveConjugate (innerₗ G) g v ≠ ⊥},
        ⨆ δ ∈ S, ((⟪z δ, v⟫_ℝ : EReal) - erealConcaveConjugate (innerₗ G) g v) :=
  le_iInf₂ fun v _ ↦ iSup₂_mono fun δ _ ↦ by
    simpa only [innerₗ_apply_apply] using le_sub_erealConcaveConjugate (innerₗ G) g (z δ) v

end InnerProductBasic

section CompleteInnerProduct
variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]

/-- **Concave Fenchel–Moreau theorem on a complete real inner product space**. -/
theorem erealConcaveConjugate_innerₗ_erealConcaveConjugate_innerₗ {g : G → EReal}
    (hg : Convex ℝ {p : G × ℝ | (p.2 : EReal) ≤ g p.1})
    (husc : UpperSemicontinuous g) (htop : ∀ x, g x ≠ ⊤) :
    erealConcaveConjugate (innerₗ G) (erealConcaveConjugate (innerₗ G) g) = g := by
  have h := erealConcaveConjugate_flip_erealConcaveConjugate_eq (B := innerₗ G)
    (fun ℓ ↦ ⟨(InnerProductSpace.toDual ℝ G).symm ℓ, fun x ↦ by
      rw [innerₗ_apply_apply, real_inner_comm, InnerProductSpace.toDual_symm_apply]⟩)
    hg husc htop
  rwa [flip_innerₗ] at h

/-- **Composite convex biconjugate supremum identity** on a complete real inner product space `G`:
replacing a lower semicontinuous convex `f : G → EReal` avoiding `⊥` by its dual envelope over
`{u : G | f^*(u) ≠ ⊤}` and commuting suprema preserves `⨆ δ ∈ S, (f (z δ) + g (z δ))`. -/
theorem iSup_add_eq_iSup_sub_fenchelConjugate {U : Type*} {f g : G → EReal}
    (hf_conv : Convex ℝ {p : G × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hf_lsc : LowerSemicontinuous f) (hf_bot : ∀ x, f x ≠ ⊥) (S : Set U) (z : U → G) :
    (⨆ δ ∈ S, (f (z δ) + g (z δ))) =
      ⨆ u ∈ {u : G | TauCeti.fenchelConjugate (innerₗ G) f u ≠ ⊤},
        ⨆ δ ∈ S,
          (((⟪z δ, u⟫_ℝ : EReal) - TauCeti.fenchelConjugate (innerₗ G) f u) + g (z δ)) := by
  set fstar := TauCeti.fenchelConjugate (innerₗ G) f
  have hfm : TauCeti.fenchelConjugate (innerₗ G) fstar = f :=
    TauCeti.fenchelConjugate_innerₗ_fenchelConjugate_innerₗ hf_conv hf_lsc hf_bot
  have hdom_ne : ∃ u₀ : G, fstar u₀ ≠ ⊤ := by
    by_contra hall; push Not at hall; have hfstar_top : fstar = ⊤ := funext hall
    exact hf_bot 0 (by rw [← hfm, hfstar_top, TauCeti.fenchelConjugate_top])
  refine le_antisymm (iSup₂_le fun δ hδ ↦ ?_) (iSup₂_le fun u _ ↦ iSup₂_mono fun δ _ ↦ ?_)
  · refine le_trans ?_ (iSup₂_mono fun u _ ↦ le_iSup₂ (f := fun d (_ : d ∈ S) ↦
      ((⟪z d, u⟫_ℝ : EReal) - fstar u) + g (z d)) δ hδ)
    rcases eq_or_ne (g (z δ)) ⊥ with hg_bot | hg_ne_bot
    · rw [hg_bot, EReal.add_bot]; exact bot_le
    rcases eq_or_ne (g (z δ)) ⊤ with hg_top | hg_ne_top
    · obtain ⟨u₀, hu₀⟩ := hdom_ne
      rw [hg_top, EReal.add_top_of_ne_bot (hf_bot (z δ))]
      refine le_trans ?_ (le_iSup₂ (f := fun u (_ : fstar u ≠ ⊤) ↦
        ((⟪z δ, u⟫_ℝ : EReal) - fstar u) + ⊤) u₀ hu₀)
      rw [EReal.add_top_of_ne_bot (ereal_coe_sub_ne_bot_of_ne_top hu₀)]
    · lift g (z δ) to ℝ using ⟨hg_ne_top, hg_ne_bot⟩ with c hc
      have hfz : f (z δ) = ⨆ u ∈ {u : G | fstar u ≠ ⊤}, ((⟪z δ, u⟫_ℝ : EReal) - fstar u) := by
        rw [← hfm, TauCeti.fenchelConjugate_apply]
        refine le_antisymm (iSup_le fun u ↦ ?_) (iSup₂_le fun u _ ↦ ?_)
        · rcases eq_or_ne (fstar u) ⊤ with hut | hut
          · rw [hut, EReal.sub_top]; exact bot_le
          · simpa only [innerₗ_apply_apply, real_inner_comm u (z δ)] using
              le_iSup₂ (f := fun w (_ : w ∈ {w | fstar w ≠ ⊤}) ↦
                (⟪z δ, w⟫_ℝ : EReal) - fstar w) u hut
        · simpa only [innerₗ_apply_apply, real_inner_comm u (z δ)] using
            le_iSup (fun w ↦ (innerₗ G w (z δ) : EReal) - fstar w) u
      have hadd_sub : ∀ a : EReal, a + (c : EReal) = a - ((-c : ℝ) : EReal) := fun a ↦ by
        rw [EReal.coe_neg, sub_eq_add_neg, neg_neg]
      rw [hfz, hadd_sub, ← ereal_iSup_sub_coe]
      refine le_of_eq (iSup_congr fun u ↦ ?_)
      rw [← ereal_iSup_sub_coe]; exact iSup_congr fun _ ↦ (hadd_sub _).symm
  · refine add_le_add ?_ le_rfl; rw [← hfm]
    simpa only [innerₗ_apply_apply, real_inner_comm u (z δ)] using
      TauCeti.sub_le_fenchelConjugate (innerₗ G) fstar u (z δ)

/-- **Strong concave–indicator Fenchel duality** on a complete real inner product space `G`
(Rockafellar, *Convex Analysis*, §31): for continuous concave `g : G → ℝ`, nonempty `S : Set U`,
and convex image `z '' S`, strong equality holds between primal supremum and dual infimum. -/
theorem iSup_coe_eq_iInf_sub_erealConcaveConjugate_of_convex {U : Type*} {g : G → ℝ}
    (hg_conc : ConcaveOn ℝ Set.univ g) (hg_cont : Continuous g) {S : Set U} {z : U → G}
    (hS_ne : S.Nonempty) (hz_conv : Convex ℝ (z '' S)) :
    (⨆ δ ∈ S, (g (z δ) : EReal)) =
      ⨅ v ∈ {v : G | erealConcaveConjugate (innerₗ G) (fun x ↦ (g x : EReal)) v ≠ ⊥},
        ⨆ δ ∈ S,
          ((⟪z δ, v⟫_ℝ : EReal) -
            erealConcaveConjugate (innerₗ G) (fun x ↦ (g x : EReal)) v) := by
  let gE : G → EReal := fun x ↦ (g x : EReal)
  have hweak := iSup_le_iInf_sub_erealConcaveConjugate gE S z
  rcases eq_or_ne (⨆ δ ∈ S, gE (z δ)) ⊤ with htop | hne_top
  · exact le_antisymm hweak (htop ▸ le_top)
  obtain ⟨δ₀, hδ₀⟩ := hS_ne
  classical
  let f₁ : G → EReal := fun x ↦ if x ∈ z '' S then (0 : EReal) else ⊤
  let f₂ : G → EReal := fun x ↦ ((-g x : ℝ) : EReal)
  have hf₁_mem : ∀ {x : G}, x ∈ z '' S → f₁ x = 0 := fun hx ↦ ite_eq_left hx
  have hf₁_notMem : ∀ {x : G}, x ∉ z '' S → f₁ x = ⊤ := fun hx ↦ ite_eq_right hx
  have hf₁_conv : Convex ℝ {q : G × ℝ | f₁ q.1 ≤ (q.2 : EReal)} := by
    simpa [f₁] using TauCeti.convexOn_iff_convex_epigraph_ite.mp (convexOn_const 0 hz_conv)
  have hf₂_conv : Convex ℝ {q : G × ℝ | f₂ q.1 ≤ (q.2 : EReal)} :=
    hg_conc.neg.convex_epigraph_coe
  have hzδ₀_mem : z δ₀ ∈ z '' S := ⟨δ₀, hδ₀, rfl⟩
  have hprimal_eq : (⨅ x : G, (f₁ x + f₂ x)) = -(⨆ δ ∈ S, gE (z δ)) := by
    refine le_antisymm ?_ (le_iInf fun x ↦ ?_)
    · rw [EReal.le_neg]; refine iSup₂_le fun δ hδ ↦ EReal.le_neg.mp ?_
      have hmem : z δ ∈ z '' S := ⟨δ, hδ, rfl⟩
      exact (iInf_le (fun w : G ↦ f₁ w + f₂ w) (z δ)).trans_eq
        (by simp [hf₁_mem hmem, f₂, gE])
    · by_cases hx : x ∈ z '' S
      · rcases hx with ⟨δ, hδ, rfl⟩; have hmem : z δ ∈ z '' S := ⟨δ, hδ, rfl⟩
        rw [show f₁ (z δ) + f₂ (z δ) = -gE (z δ) by
          simp [hf₁_mem hmem, f₂, gE, EReal.coe_neg]]
        exact EReal.neg_le_neg_iff.mpr (le_iSup₂ (f := fun d (_ : d ∈ S) ↦ gE (z d)) δ hδ)
      · simp [hf₁_notMem hx, f₂]
  have hμ_bot : (⨅ x : G, (f₁ x + f₂ x)) ≠ ⊥ := by
    simpa only [hprimal_eq, ne_eq, EReal.neg_eq_bot_iff] using hne_top
  obtain ⟨u, hgap⟩ := TauCeti.exists_iInf_add_eq_neg_fenchelConjugate_sub_of_continuousAt
    hf₁_conv hf₂_conv (ContinuousLinearMap.id ℝ G) (x₀ := z δ₀)
    (by simp [hf₁_mem hzδ₀_mem]) (EReal.coe_ne_top _)
    (continuous_coe_real_ereal.comp hg_cont.neg).continuousAt
  simp only [ContinuousLinearMap.coe_id', id_eq] at hgap
  let y : G := (InnerProductSpace.toDual ℝ G).symm (-u)
  have hdual_conj : ∀ (h : G → EReal) (ℓ : StrongDual ℝ G),
      TauCeti.fenchelConjugate (topDualPairing ℝ G).flip h ℓ =
        TauCeti.fenchelConjugate (innerₗ G) h ((InnerProductSpace.toDual ℝ G).symm ℓ) := by
    intro h ℓ
    rw [TauCeti.fenchelConjugate_apply, TauCeti.fenchelConjugate_apply]
    refine iSup_congr fun x ↦ ?_
    have hpair : (topDualPairing ℝ G).flip x ℓ =
        innerₗ G x ((InnerProductSpace.toDual ℝ G).symm ℓ) := by
      rw [LinearMap.flip_apply, topDualPairing_apply, innerₗ_apply_apply, real_inner_comm,
        InnerProductSpace.toDual_symm_apply]
    rw [hpair]
  have hconj₁ :
      TauCeti.fenchelConjugate (topDualPairing ℝ G).flip f₁
        (-u ∘SL ContinuousLinearMap.id ℝ G) =
      TauCeti.fenchelConjugate (innerₗ G) f₁ y := by
    rw [ContinuousLinearMap.comp_id, hdual_conj]
  have hconj₂ :
      TauCeti.fenchelConjugate (topDualPairing ℝ G).flip f₂ u =
      TauCeti.fenchelConjugate (innerₗ G) f₂ (-y) := by
    rw [hdual_conj]
    simp [y]
  rw [hconj₁, hconj₂] at hgap
  have hyf₂ : TauCeti.fenchelConjugate (innerₗ G) f₂ (-y) ≠ ⊤ := by
    intro htop; rw [htop, EReal.sub_top] at hgap; exact hμ_bot hgap
  have hf₂_ne_bot : TauCeti.fenchelConjugate (innerₗ G) f₂ (-y) ≠ ⊥ :=
    TauCeti.fenchelConjugate_ne_bot (innerₗ G) (x := z δ₀) (EReal.coe_ne_top _) (-y)
  have hyf₁ : TauCeti.fenchelConjugate (innerₗ G) f₁ y ≠ ⊤ := by
    intro htop
    rw [htop, EReal.neg_top, ← EReal.coe_toReal hyf₂ hf₂_ne_bot, EReal.bot_sub] at hgap
    exact hμ_bot hgap
  have hf₂_eq : f₂ = fun x ↦ -gE x := funext fun x ↦ EReal.coe_neg (g x)
  have hcc_eq : erealConcaveConjugate (innerₗ G) gE y =
      -TauCeti.fenchelConjugate (innerₗ G) f₂ (-y) :=
    by rw [hf₂_eq, erealConcaveConjugate_eq_neg_fenchelConjugate]
  have hy_cc_bot : erealConcaveConjugate (innerₗ G) gE y ≠ ⊥ := by
    rw [hcc_eq, ne_eq, EReal.neg_eq_bot_iff]; exact hyf₂
  have hy_cc_top :=
    erealConcaveConjugate_ne_top (innerₗ G) (g := gE) (x := z δ₀) (EReal.coe_ne_bot (g (z δ₀))) y
  have hf₁_conj : TauCeti.fenchelConjugate (innerₗ G) f₁ y = ⨆ δ ∈ S, (⟪z δ, y⟫_ℝ : EReal) := by
    rw [TauCeti.fenchelConjugate_apply]
    refine le_antisymm (iSup_le fun x ↦ ?_) (iSup₂_le fun δ hδ ↦ ?_)
    · by_cases hx : x ∈ z '' S
      · rcases hx with ⟨δ, hδ, rfl⟩; have hmem : z δ ∈ z '' S := ⟨δ, hδ, rfl⟩
        rw [hf₁_mem hmem, sub_zero, innerₗ_apply_apply]
        exact le_iSup₂ (f := fun d (_ : d ∈ S) ↦ (⟪z d, y⟫_ℝ : EReal)) δ hδ
      · simp [hf₁_notMem hx]
    · have hmem : z δ ∈ z '' S := ⟨δ, hδ, rfl⟩
      refine le_trans ?_ (le_iSup (fun x : G ↦ (innerₗ G x y : EReal) - f₁ x) (z δ))
      simp [hf₁_mem hmem, innerₗ_apply_apply]
  have hyf₁_bot : TauCeti.fenchelConjugate (innerₗ G) f₁ y ≠ ⊥ :=
    TauCeti.fenchelConjugate_ne_bot (innerₗ G) (x := z δ₀) (by simp [hf₁_mem hzδ₀_mem]) y
  have hLHS_ne_bot : (⨆ δ ∈ S, gE (z δ)) ≠ ⊥ :=
    ne_bot_of_le_ne_bot (EReal.coe_ne_bot (g (z δ₀)))
      (le_iSup₂ (f := fun d (_ : d ∈ S) ↦ gE (z d)) δ₀ hδ₀)
  set c : ℝ := (erealConcaveConjugate (innerₗ G) gE y).toReal
  have hc_coe : (c : EReal) = erealConcaveConjugate (innerₗ G) gE y :=
    EReal.coe_toReal hy_cc_top hy_cc_bot
  have hLHS_eq : (⨆ δ ∈ S, gE (z δ)) =
      TauCeti.fenchelConjugate (innerₗ G) f₁ y - (c : EReal) := by
    rw [hprimal_eq] at hgap
    have hcc_real : -((TauCeti.fenchelConjugate (innerₗ G) f₂ (-y)).toReal) = c := by
      have h1 : (c : EReal) =
          -(((TauCeti.fenchelConjugate (innerₗ G) f₂ (-y)).toReal : ℝ) : EReal) := by
        rw [hc_coe, hcc_eq, EReal.coe_toReal hyf₂ hf₂_ne_bot]
      exact EReal.coe_eq_coe_iff.mp (h1.trans (EReal.coe_neg _).symm).symm
    rw [← EReal.coe_toReal hne_top hLHS_ne_bot, ← EReal.coe_toReal hyf₁ hyf₁_bot,
      ← EReal.coe_toReal hyf₂ hf₂_ne_bot] at hgap
    rw [← EReal.coe_toReal hne_top hLHS_ne_bot, ← EReal.coe_toReal hyf₁ hyf₁_bot]
    norm_cast at hgap ⊢; linarith
  refine le_antisymm hweak ((iInf₂_le y hy_cc_bot).trans ?_)
  rw [hLHS_eq, hf₁_conj, ← hc_coe, ← ereal_iSup_sub_coe]
  refine le_of_eq (iSup_congr fun δ ↦ ?_); by_cases hδ : δ ∈ S <;> simp [hδ, EReal.bot_sub]

/-- **Affine-parameterization concave–indicator Fenchel duality** on a complete real inner product
space `G`: when `S : Set U` is nonempty convex and `z : U →ᵃ[ℝ] G` is affine, `z '' S` is convex
and strong concave–indicator duality holds. -/
theorem iSup_coe_eq_iInf_sub_erealConcaveConjugate_of_affine {U : Type*} [AddCommGroup U]
    [Module ℝ U] {g : G → ℝ} (hg_conc : ConcaveOn ℝ Set.univ g) (hg_cont : Continuous g)
    {S : Set U} (hS_ne : S.Nonempty) (hS_conv : Convex ℝ S) (z : U →ᵃ[ℝ] G) :
    (⨆ δ ∈ S, (g (z δ) : EReal)) =
      ⨅ v ∈ {v : G | erealConcaveConjugate (innerₗ G) (fun x ↦ (g x : EReal)) v ≠ ⊥},
        ⨆ δ ∈ S,
          ((⟪z δ, v⟫_ℝ : EReal) -
            erealConcaveConjugate (innerₗ G) (fun x ↦ (g x : EReal)) v) :=
  iSup_coe_eq_iInf_sub_erealConcaveConjugate_of_convex hg_conc hg_cont hS_ne
    (hS_conv.affine_image z)

end CompleteInnerProduct

/-! ### Non-convex image sharpness counterexample on `EuclideanSpace ℝ (Fin 2)` -/

section SharpnessCounterexample

/-- **Sharpness of image convexity in concave–indicator Fenchel duality**: on
`EuclideanSpace ℝ (Fin 2)` over `S = Set.Icc (-1 : ℝ) 1`, the smooth strictly concave potential
`g(x) = -‖x‖^2` and smooth curve `z(δ) = (δ, δ^2 - 1)` have non-convex image `z '' S` and exhibit
a strict duality gap `⨆ δ ∈ S, (g (z δ) : EReal) < ⨅ v ∈ {v | g_*(v) ≠ ⊥}, ⨆ δ ∈ S, ...`. -/
theorem exists_strict_lt_erealConcaveConjugate_nonconvex_image :
    ∃ (g : EuclideanSpace ℝ (Fin 2) → ℝ) (z : ℝ → EuclideanSpace ℝ (Fin 2)),
      StrictConcaveOn ℝ Set.univ g ∧ ContDiff ℝ ∞ g ∧ ContDiff ℝ ∞ z ∧
        ¬ Convex ℝ (z '' Set.Icc (-1 : ℝ) 1) ∧
        (⨆ δ ∈ Set.Icc (-1 : ℝ) 1, (g (z δ) : EReal)) <
          ⨅ v ∈ {v : EuclideanSpace ℝ (Fin 2) |
              erealConcaveConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
                (fun x ↦ (g x : EReal)) v ≠ ⊥},
            ⨆ δ ∈ Set.Icc (-1 : ℝ) 1,
              ((⟪z δ, v⟫_ℝ : EReal) -
                erealConcaveConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
                  (fun x ↦ (g x : EReal)) v) := by
  let E2 := EuclideanSpace ℝ (Fin 2); let b := EuclideanSpace.basisFun (Fin 2) ℝ
  let e₀ : E2 := b 0; let e₁ : E2 := b 1
  let g : E2 → ℝ := fun x ↦ -‖x‖ ^ 2; let z : ℝ → E2 := fun δ ↦ δ • e₀ + (δ ^ 2 - 1) • e₁
  have horth := orthonormal_iff_ite.mp b.orthonormal
  have he₀₁ : ⟪e₀, e₁⟫_ℝ = 0 := by rw [horth 0 1]; simp
  have he₁₀ : ⟪e₁, e₀⟫_ℝ = 0 := by rw [real_inner_comm, he₀₁]
  have he₀₀ : ⟪e₀, e₀⟫_ℝ = 1 := by rw [horth 0 0]; simp
  have he₁₁ : ⟪e₁, e₁⟫_ℝ = 1 := by rw [horth 1 1]; simp
  refine ⟨g, z, ?_, (contDiff_norm_sq ℝ).neg, (contDiff_id.smul contDiff_const).add
    (((contDiff_id.pow 2).sub contDiff_const).smul contDiff_const), ?_, ?_⟩
  · refine ⟨convex_univ, fun x _ y _ hxy a b' ha hb hab ↦ ?_⟩
    simp only [g, smul_eq_mul]
    have hdiff_pos : 0 < ‖x - y‖ ^ 2 := sq_pos_of_pos (norm_sub_pos_iff.mpr hxy)
    have hident : ‖a • x + b' • y‖ ^ 2 = a * ‖x‖ ^ 2 + b' * ‖y‖ ^ 2 - a * b' * ‖x - y‖ ^ 2 := by
      calc ‖a • x + b' • y‖ ^ 2
          = a ^ 2 * ‖x‖ ^ 2 + 2 * a * b' * ⟪x, y⟫_ℝ + b' ^ 2 * ‖y‖ ^ 2 := by
            rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
              real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
              real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
              real_inner_smul_left, real_inner_smul_right, real_inner_comm y x,
              real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]; ring
        _ = a * ‖x‖ ^ 2 + b' * ‖y‖ ^ 2 - a * b' * ‖x - y‖ ^ 2 := by
            rw [norm_sub_sq_real]; have hab' : b' = 1 - a := by linarith
            subst hab'; ring
    nlinarith [mul_pos (mul_pos ha hb) hdiff_pos]
  · intro hconv
    have hmid := hconv ⟨-1, by norm_num, rfl⟩ ⟨1, by norm_num, rfl⟩
      (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
    have hmid_zero : (1 / 2 : ℝ) • z (-1) + (1 / 2 : ℝ) • z 1 = 0 := by simp only [z]; norm_num
    rw [hmid_zero] at hmid; rcases hmid with ⟨δ, _, hδ0⟩
    have hc0 : ⟪z δ, e₀⟫_ℝ = 0 := by rw [hδ0, inner_zero_left]
    have hc1 : ⟪z δ, e₁⟫_ℝ = 0 := by rw [hδ0, inner_zero_left]
    simp only [z, inner_add_left, real_inner_smul_left, he₀₀, he₁₀, he₀₁, he₁₁, mul_one,
      mul_zero, add_zero, zero_add] at hc0 hc1
    linarith [sq_eq_zero_iff.mpr hc0]
  · have hprimal_le :
        (⨆ δ ∈ Set.Icc (-1 : ℝ) 1, (g (z δ) : EReal)) ≤ ((-3 / 4 : ℝ) : EReal) := by
      refine iSup₂_le fun δ _ ↦ EReal.coe_le_coe_iff.mpr ?_
      have hnorm : ‖z δ‖ ^ 2 = δ ^ 2 + (δ ^ 2 - 1) ^ 2 := by
        rw [← real_inner_self_eq_norm_sq]
        simp only [z, inner_add_left, inner_add_right, real_inner_smul_left,
          real_inner_smul_right, he₀₀, he₁₁, he₀₁, he₁₀]; ring
      simp only [g, hnorm]; nlinarith [sq_nonneg (δ ^ 2 - 1 / 2)]
    have hdual_ge : (0 : EReal) ≤
        ⨅ v ∈ {v : E2 | erealConcaveConjugate (innerₗ E2) (fun x ↦ (g x : EReal)) v ≠ ⊥},
          ⨆ δ ∈ Set.Icc (-1 : ℝ) 1,
            ((⟪z δ, v⟫_ℝ : EReal) -
              erealConcaveConjugate (innerₗ E2) (fun x ↦ (g x : EReal)) v) := by
      refine le_iInf₂ fun v _ ↦ ?_
      have hcc_nonpos :
          erealConcaveConjugate (innerₗ E2) (fun x ↦ (g x : EReal)) v ≤ 0 := by
        refine (erealConcaveConjugate_le (innerₗ E2) (fun x ↦ (g x : EReal))
          (-(1 / 2 : ℝ) • v) v).trans ?_
        rw [innerₗ_apply_apply, real_inner_smul_left, real_inner_self_eq_norm_sq]
        simp only [g, norm_smul, Real.norm_eq_abs]
        rw [← EReal.coe_sub, ← EReal.coe_zero, EReal.coe_le_coe_iff]
        have habs : |-(1 / 2 : ℝ)| = 1 / 2 := by norm_num
        rw [habs, mul_pow]; nlinarith [sq_nonneg ‖v‖]
      have hz1 : z 1 = e₀ := by simp [z]
      have hzm1 : z (-1) = -e₀ := by simp [z]
      by_cases hv0 : 0 ≤ ⟪e₀, v⟫_ℝ
      · refine le_trans ?_ (le_iSup₂ (f := fun δ (_ : δ ∈ Set.Icc (-1 : ℝ) 1) ↦
          (⟪z δ, v⟫_ℝ : EReal) -
            erealConcaveConjugate (innerₗ E2) (fun x ↦ (g x : EReal)) v) 1 (by norm_num))
        rw [hz1, ← sub_zero (0 : EReal)]
        exact EReal.sub_le_sub (EReal.coe_nonneg.mpr hv0) hcc_nonpos
      · refine le_trans ?_ (le_iSup₂ (f := fun δ (_ : δ ∈ Set.Icc (-1 : ℝ) 1) ↦
          (⟪z δ, v⟫_ℝ : EReal) -
            erealConcaveConjugate (innerₗ E2) (fun x ↦ (g x : EReal)) v) (-1) (by norm_num))
        rw [hzm1, inner_neg_left, ← sub_zero (0 : EReal)]
        exact EReal.sub_le_sub (EReal.coe_nonneg.mpr (by linarith)) hcc_nonpos
    exact (hprimal_le.trans_lt (EReal.coe_lt_coe_iff.mpr (by norm_num))).trans_le hdual_ge

end SharpnessCounterexample

end VariationalAnalysis

end
end
