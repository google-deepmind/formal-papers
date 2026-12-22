/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Convex.FenchelRockafellar
public import PaperLib.Analysis.Variational.InfimalConvolution

import TauCeti.Analysis.Convex.EffectiveDomain.Basic
import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# Biconjugates of Pointwise Maxima of Convex Functions

On a real locally convex topological vector space `X` with continuous dual `StrongDual ℝ X`, taking
the Legendre–Fenchel conjugate reverses order, so the biconjugate of a pointwise maximum satisfies
`f₀⋆⋆(Φ) ⊔ g⋆⋆(Φ) ≤ (f₀ ⊔ g)⋆⋆(Φ)` unconditionally at every linear functional
`Φ : StrongDual ℝ X →ₗ[ℝ] ℝ`. Following Fitzpatrick and Simons (*Proc. Amer. Math. Soc.* 128,
2000), when `f₀ : X → EReal` is proper, lower semicontinuous, and has convex real epigraph and
`g : X → ℝ` is convex and continuous on `X`, lifting `(f₀ ⊔ g)⋆` to the sum of epigraph indicators
`ι_{epi(f₀)} + ι_{epi(g)}` on `X × ℝ` and applying Moreau–Rockafellar conjugate infimal convolution
establishes exact equality `(f₀ ⊔ g)⋆⋆(Φ) = f₀⋆⋆(Φ) ⊔ g⋆⋆(Φ)`. Inducting over finite families of
continuous convex real functions yields simultaneous primal `ε`-approximation of biconjugate values
at arbitrary bidual or paired dual elements.

## Main declarations

* `TauCeti.IsProper.sup_coe`, `TauCeti.IsProper.sup_iSup_coe`, `Convex.convex_epigraph_sup`,
  `Convex.convex_epigraph_sup_coe`, `Convex.convex_epigraph_sup_iSup_coe`,
  `Convex.lowerSemicontinuous_sup_coe`, `Convex.lowerSemicontinuous_sup_iSup_coe`: preservation of
  properness, epigraph convexity, and lower semicontinuity under binary and finite pointwise maxima
  with continuous convex functions.
* `Convex.fenchelConjugate_erealIndicator_epigraph_of_pos`,
  `Convex.fenchelConjugate_erealIndicator_epigraph_of_neg`,
  `Convex.fenchelConjugate_erealIndicator_epigraph_of_eq_zero`,
  `Convex.apply_comp_inl_le_fenchelConjugate_erealIndicator_epigraph`: epigraph indicator
  conjugate evaluation across `ψ(0, 1) > 0`, `ψ(0, 1) < 0`, and `ψ(0, 1) = 0`, and domination of
  `Φ(ψ ∘ inl)` under `h⋆⋆(Φ) ≤ 0`.
* `Convex.fenchelConjugate_eval_sup_coe_eq`, `Convex.fenchelConjugate_strongDual_sup_coe_eq`,
  `Convex.fenchelConjugate_pair_sup_coe_eq`: Fitzpatrick–Simons biconjugate formula for binary
  pointwise maxima under `Module.Dual.eval`, `strongDualPairing`, and general dual pairings.
* `Convex.fenchelConjugate_eval_sup_iSup_coe_eq_of_finite`,
  `Convex.fenchelConjugate_eval_sup_iSup_coe_eq`,
  `Convex.fenchelConjugate_pair_sup_iSup_coe_eq_of_finite`,
  `Convex.fenchelConjugate_pair_sup_iSup_coe_eq`,
  `Convex.fenchelConjugate_strongDual_sup_iSup_coe_eq_of_finite`,
  `Convex.fenchelConjugate_strongDual_sup_iSup_coe_eq`,
  `Convex.exists_forall_le_fenchelBiconjugate_eval_add_pos_of_finite`,
  `Convex.exists_forall_le_fenchelBiconjugate_eval_add_pos`,
  `Convex.exists_forall_le_fenchelBiconjugate_pair_add_pos_of_finite`,
  `Convex.exists_forall_le_fenchelBiconjugate_pair_add_pos`,
  `Convex.exists_forall_le_fenchelBiconjugate_strongDual_add_pos_of_finite`,
  `Convex.exists_forall_le_fenchelBiconjugate_strongDual_add_pos`: finite-family biconjugate
  identities and simultaneous primal `ε`-approximation theorems.
* `Convex.jumpAtZeroRay`, `Convex.isProper_jumpAtZeroRay`,
  `Convex.convex_epigraph_jumpAtZeroRay`, `Convex.not_lowerSemicontinuous_jumpAtZeroRay`,
  `Convex.fenchelBiconjugate_sup_jumpAtZeroRay_gt`,
  `Convex.not_isProper_sup_erealIndicator_disjoint_rays`: sharpness counterexamples on `ℝ`.

## References

* Stephen Simons, *Faces of quasidensity*, arXiv:2407.00479 (2024) (source licensed under CC BY
  4.0).
-/

public section
noncomputable section

open Filter Set Topology TauCeti
open scoped Pointwise

namespace Convex

/-! ### Private extended-real and conjugate shift helpers -/
section PrivateHelpers

private lemma coe_sub_le_zero_iff {r : ℝ} {z : EReal} :
    (r : EReal) - z ≤ 0 ↔ (r : EReal) ≤ z := by
  cases z with
  | bot | top => simp
  | coe s => norm_cast; constructor <;> intro h <;> linarith

private lemma neg_nonpos_of_nonneg {z : EReal} (hz : 0 ≤ z) : -z ≤ 0 := by
  cases z with
  | bot => simp at hz
  | top => simp
  | coe s => rw [← EReal.coe_neg, EReal.coe_nonpos]; linarith [EReal.coe_nonneg.1 hz]

private lemma eq_top_of_forall_coe_lt {z : EReal} (h : ∀ M : ℝ, (M : EReal) < z) : z = ⊤ := by
  cases z with
  | bot => exact absurd (h 0) (not_lt_of_ge bot_le)
  | top => rfl
  | coe s => exact absurd (EReal.coe_lt_coe_iff.1 (h s)) (lt_irrefl s)

private lemma fenchelConjugate_le_zero_iff {E F : Type*} [AddCommMonoid E] [Module ℝ E]
    [AddCommMonoid F] [Module ℝ F] (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) {g : E → EReal} {y : F} :
    fenchelConjugate B g y ≤ 0 ↔ ∀ x, (B x y : EReal) ≤ g x :=
  fenchelConjugate_le_iff B |>.trans (forall_congr' fun _ ↦ coe_sub_le_zero_iff)

private lemma sub_coe_eq_add_neg_coe (z : EReal) (r : ℝ) :
    z - (r : EReal) = z + ((-r : ℝ) : EReal) := by
  cases z with
  | bot | top => rfl
  | coe s => rw [← EReal.coe_sub, ← EReal.coe_add, sub_eq_add_neg]

private lemma sup_add_coe (a b : EReal) (r : ℝ) :
    (a + (r : EReal)) ⊔ (b + (r : EReal)) = (a ⊔ b) + (r : EReal) := by
  rcases le_total a b with hab | hba
  · rw [sup_eq_right.2 hab, sup_eq_right.2 (add_le_add_left hab (r : EReal))]
  · rw [sup_eq_left.2 hba, sup_eq_left.2 (add_le_add_left hba (r : EReal))]

private lemma inv_coe_mul_coe_mul {c : ℝ} (hc : 0 < c) (z : EReal) :
    ((c⁻¹ : ℝ) : EReal) * ((c : EReal) * z) = z := by
  cases z with
  | bot => rw [EReal.coe_mul_bot_of_pos hc, EReal.coe_mul_bot_of_pos (inv_pos.2 hc)]
  | top => rw [EReal.coe_mul_top_of_pos hc, EReal.coe_mul_top_of_pos (inv_pos.2 hc)]
  | coe s => rw [← EReal.coe_mul, ← EReal.coe_mul, inv_mul_cancel_left₀ hc.ne']

private def posMulOrderIso {c : ℝ} (hc : 0 < c) : EReal ≃o EReal where
  toFun z := (c : EReal) * z
  invFun z := ((c⁻¹ : ℝ) : EReal) * z
  left_inv z := inv_coe_mul_coe_mul hc z
  right_inv z := by simpa only [inv_inv] using inv_coe_mul_coe_mul (inv_pos.2 hc) z
  map_rel_iff' {a b} := by
    refine ⟨fun h ↦ ?_, fun h ↦ mul_le_mul_of_nonneg_left h (EReal.coe_nonneg.2 hc.le)⟩
    change (c : EReal) * a ≤ (c : EReal) * b at h
    have hinv := mul_le_mul_of_nonneg_left h (EReal.coe_nonneg.2 (inv_pos.2 hc).le)
    rwa [inv_coe_mul_coe_mul hc a, inv_coe_mul_coe_mul hc b] at hinv

private lemma coe_mul_iSup_of_pos {ι : Type*} {c : ℝ} (hc : 0 < c) (u : ι → EReal) :
    (c : EReal) * (⨆ i, u i) = ⨆ i, ((c : EReal) * u i) :=
  OrderIso.map_iSup (posMulOrderIso hc) u

private lemma fenchelConjugate_fenchelConjugate_add_const {E F G : Type*} [AddCommMonoid E]
    [Module ℝ E] [AddCommMonoid F] [Module ℝ F] [AddCommMonoid G] [Module ℝ G]
    (P : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (Q : F →ₗ[ℝ] G →ₗ[ℝ] ℝ) (h : E → EReal) (r : ℝ) (z : G) :
    fenchelConjugate Q (fenchelConjugate P (fun x ↦ h x + (r : EReal))) z =
      fenchelConjugate Q (fenchelConjugate P h) z + (r : EReal) := by
  have h1 : fenchelConjugate P (fun x ↦ h x + (r : EReal)) =
      fun y ↦ fenchelConjugate P h y + ((-r : ℝ) : EReal) := by
    ext y; rw [fenchelConjugate_add_const, sub_coe_eq_add_neg_coe]
  rw [h1, fenchelConjugate_add_const, sub_coe_eq_add_neg_coe, neg_neg]

private lemma isProper_add_coe {E : Type*} {h : E → EReal} (hh : IsProper h) (r : ℝ) :
    IsProper (fun x ↦ h x + (r : EReal)) :=
  let ⟨x₀, hx₀⟩ := hh.exists_ne_top
  isProper_iff.2 ⟨fun x ↦ EReal.add_ne_bot_iff.2 ⟨hh.ne_bot x, EReal.coe_ne_bot r⟩,
    x₀, EReal.add_ne_top hx₀ (EReal.coe_ne_top r)⟩

private lemma convex_epigraph_add_coe {E : Type*} [AddCommGroup E] [Module ℝ E] {h : E → EReal}
    (hh : Convex ℝ {p : E × ℝ | h p.1 ≤ p.2}) (r : ℝ) :
    Convex ℝ {p : E × ℝ | h p.1 + (r : EReal) ≤ p.2} := by
  have heq : {p : E × ℝ | h p.1 + (r : EReal) ≤ p.2} =
      ((0 : E), r) +ᵥ {p : E × ℝ | h p.1 ≤ p.2} := by
    ext ⟨x, t⟩
    simp only [mem_ofPred_eq, mem_vadd_set_iff_neg_vadd_mem, Prod.neg_mk, neg_zero, vadd_eq_add,
      Prod.fst_add, zero_add, Prod.snd_add]
    cases hx : h x with
    | bot | top => simp
    | coe s => norm_cast; constructor <;> intro hle <;> linarith
  exact heq ▸ hh.vadd _

private lemma lowerSemicontinuous_add_coe {E : Type*} [TopologicalSpace E] {h : E → EReal}
    (hh : LowerSemicontinuous h) (r : ℝ) :
    LowerSemicontinuous (fun x ↦ h x + (r : EReal)) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage] at hh ⊢; intro y
  have heq : (fun x ↦ h x + (r : EReal)) ⁻¹' Iic y = h ⁻¹' Iic (y - (r : EReal)) := by
    ext x; simp only [mem_preimage, mem_Iic]
    cases hx : h x with
    | bot | top =>
      cases y with
      | bot | top => simp
      | coe t => simp [← EReal.coe_sub]
    | coe s =>
      cases y with
      | bot | top => simp
      | coe t => norm_cast; constructor <;> intro hle <;> linarith
  exact heq ▸ hh (y - (r : EReal))

private lemma convexOn_sub_const {E : Type*} [AddCommMonoid E] [Module ℝ E] {g : E → ℝ}
    (hg : ConvexOn ℝ univ g) (r : ℝ) : ConvexOn ℝ univ (fun x ↦ g x - r) :=
  ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
    have h := hg.2 (mem_univ x) (mem_univ y) ha hb hab
    have hr : a * r + b * r = r := by rw [← add_mul, hab, one_mul]
    simp only [smul_eq_mul] at h ⊢; linarith⟩

private lemma exists_fenchelConjugate_ne_top {X : Type*} [AddCommGroup X] [Module ℝ X]
    [TopologicalSpace X] [IsTopologicalAddGroup X] [ContinuousSMul ℝ X] [LocallyConvexSpace ℝ X]
    {h : X → EReal} (hh_prop : IsProper h) (hh_conv : Convex ℝ {p : X × ℝ | h p.1 ≤ p.2})
    (hh_lsc : LowerSemicontinuous h) :
    ∃ (ℓ₀ : StrongDual ℝ X) (c₀ : ℝ),
      (∀ x, ((ℓ₀ x + c₀ : ℝ) : EReal) ≤ h x) ∧
        fenchelConjugate strongDualPairing h ℓ₀ ≤ ((-c₀ : ℝ) : EReal) := by
  obtain ⟨x₀, r₀, hr₀⟩ := hh_prop.exists_eq_coe
  obtain ⟨ℓ₀, c₀, hle, -⟩ := exists_affine_le_of_lt hh_conv hh_lsc hh_prop.ne_bot
    (x₀ := x₀) (t := r₀ - 1) (by rw [hr₀, EReal.coe_lt_coe_iff]; linarith)
  refine ⟨ℓ₀, c₀, hle, fenchelConjugate_le strongDualPairing fun x ↦ ?_⟩
  rw [strongDualPairing_apply, EReal.coe_sub_le_comm, ← EReal.coe_sub, sub_neg_eq_add]
  exact hle x

private lemma biconjugate_eval_ne_bot {X : Type*} [AddCommGroup X] [Module ℝ X]
    [TopologicalSpace X] [IsTopologicalAddGroup X] [ContinuousSMul ℝ X] [LocallyConvexSpace ℝ X]
    {h : X → EReal} (hh_prop : IsProper h) (hh_conv : Convex ℝ {p : X × ℝ | h p.1 ≤ p.2})
    (hh_lsc : LowerSemicontinuous h) (Φ : StrongDual ℝ X →ₗ[ℝ] ℝ) :
    fenchelConjugate (Module.Dual.eval ℝ (StrongDual ℝ X))
      (fenchelConjugate strongDualPairing h) Φ ≠ ⊥ := by
  obtain ⟨ℓ₀, c₀, -, hℓ₀⟩ := exists_fenchelConjugate_ne_top hh_prop hh_conv hh_lsc
  exact fenchelConjugate_ne_bot (Module.Dual.eval ℝ (StrongDual ℝ X))
    (ne_top_of_le_ne_top (EReal.coe_ne_top (-c₀)) hℓ₀) Φ

private lemma biconjugate_pair_eq_eval {X Y Z : Type*} [AddCommGroup X] [Module ℝ X]
    [TopologicalSpace X] [AddCommMonoid Y] [Module ℝ Y] [AddCommMonoid Z] [Module ℝ Z]
    (P : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ) (Q : Y →ₗ[ℝ] Z →ₗ[ℝ] ℝ) (e : Y ≃ₗ[ℝ] StrongDual ℝ X)
    (hP : ∀ x y, P x y = e y x) (h : X → EReal) (z : Z) :
    fenchelConjugate Q (fenchelConjugate P h) z =
      fenchelConjugate (Module.Dual.eval ℝ (StrongDual ℝ X))
        (fenchelConjugate strongDualPairing h) ((Q.flip z).comp e.symm.toLinearMap) := by
  have h1 (y : Y) : fenchelConjugate P h y = fenchelConjugate strongDualPairing h (e y) := by
    rw [fenchelConjugate_apply, fenchelConjugate_apply]
    exact iSup_congr fun x ↦ by rw [hP x y, strongDualPairing_apply]
  rw [fenchelConjugate_apply, fenchelConjugate_apply]
  exact e.toEquiv.iSup_congr fun y ↦ by simp [h1 y]

private lemma biconjugate_eval_zero_eq_zero {X : Type*} [AddCommGroup X] [Module ℝ X]
    [TopologicalSpace X] (Φ : StrongDual ℝ X →ₗ[ℝ] ℝ) :
    fenchelConjugate (Module.Dual.eval ℝ (StrongDual ℝ X))
      (fenchelConjugate strongDualPairing (fun _ : X ↦ (0 : EReal))) Φ = 0 := by
  have hconj : fenchelConjugate strongDualPairing (fun _ : X ↦ (0 : EReal)) =
      erealIndicator {(0 : StrongDual ℝ X)} := by
    ext ℓ; by_cases hℓ : ℓ = 0
    · subst hℓ; rw [erealIndicator_of_mem (mem_singleton 0), fenchelConjugate_apply]
      simp [strongDualPairing_apply]
    · rw [erealIndicator_of_notMem hℓ, fenchelConjugate_apply]
      obtain ⟨v, hv⟩ : ∃ v : X, ℓ v ≠ 0 := by
        by_contra! hall; exact hℓ (ContinuousLinearMap.ext hall)
      refine eq_top_of_forall_coe_lt fun M ↦ ?_
      have hterm := le_iSup (fun x ↦ ((strongDualPairing x ℓ : EReal) - (0 : EReal)))
        (((M + 1) / ℓ v) • v)
      rw [strongDualPairing_apply, sub_zero] at hterm
      refine lt_of_lt_of_le ?_ hterm
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hv, EReal.coe_lt_coe_iff]; linarith
  rw [hconj, fenchelConjugate_erealIndicator_zero]

end PrivateHelpers

end Convex

/-! ### Regularity preservation under binary and finite pointwise maxima -/
section RegularityPreservation

namespace TauCeti.IsProper

/-- Pointwise maximum of a proper `f₀ : E → EReal` with any coerced real `g : E → ℝ` is proper. -/
theorem sup_coe {E : Type*} {f₀ : E → EReal} (hf₀ : IsProper f₀) (g : E → ℝ) :
    IsProper (f₀ ⊔ fun x ↦ (g x : EReal)) := by
  obtain ⟨x₀, hx₀⟩ := hf₀.exists_ne_top
  refine isProper_iff.2 ⟨fun x ↦ by simp [Pi.sup_apply, EReal.coe_ne_bot (g x)], x₀, ?_⟩
  rw [Pi.sup_apply]; intro h
  rcases le_total (f₀ x₀) (g x₀ : EReal) with hle | hle
  · rw [sup_eq_right.2 hle] at h; exact EReal.coe_ne_top (g x₀) h
  · rw [sup_eq_left.2 hle] at h; exact hx₀ h

/-- Pointwise maximum of a proper `f₀ : E → EReal` with a finite family of coerced real functions
`f : ι → E → ℝ` remains proper. -/
theorem sup_iSup_coe {E ι : Type*} [Finite ι] {f₀ : E → EReal} (hf₀ : IsProper f₀)
    (f : ι → E → ℝ) :
    IsProper (f₀ ⊔ ⨆ i : ι, fun x ↦ (f i x : EReal)) := by
  induction ι using Finite.induction_empty_option with
  | of_equiv e ih =>
    have heq : (⨆ j, fun x ↦ (f j x : EReal)) = ⨆ i, fun x ↦ (f (e i) x : EReal) :=
      (e.iSup_congr fun _ ↦ rfl).symm
    exact heq ▸ ih (f ∘ e)
  | h_empty => simpa using hf₀
  | h_option ih =>
    rw [iSup_option, ← sup_assoc, sup_right_comm]
    exact (ih fun a ↦ f (some a)).sup_coe (f none)

end TauCeti.IsProper

namespace Convex

/-- The real epigraph of `f₁ ⊔ f₂` is convex whenever those of `f₁` and `f₂` are convex. -/
theorem convex_epigraph_sup {E : Type*} [AddCommMonoid E] [SMul ℝ E] {f₁ f₂ : E → EReal}
    (hf₁ : Convex ℝ {p : E × ℝ | f₁ p.1 ≤ p.2}) (hf₂ : Convex ℝ {p : E × ℝ | f₂ p.1 ≤ p.2}) :
    Convex ℝ {p : E × ℝ | (f₁ ⊔ f₂) p.1 ≤ p.2} := by
  have heq : {p : E × ℝ | (f₁ ⊔ f₂) p.1 ≤ p.2} =
      {p : E × ℝ | f₁ p.1 ≤ p.2} ∩ {p : E × ℝ | f₂ p.1 ≤ p.2} := by
    ext p; simp [Pi.sup_apply, sup_le_iff]
  exact heq ▸ hf₁.inter hf₂

/-- Pointwise maximum of `f₀ : E → EReal` with convex real epigraph and a convex real function
`g : E → ℝ` has convex real epigraph. -/
theorem convex_epigraph_sup_coe {E : Type*} [AddCommMonoid E] [Module ℝ E] {f₀ : E → EReal}
    {g : E → ℝ} (hf₀ : Convex ℝ {p : E × ℝ | f₀ p.1 ≤ p.2}) (hg : ConvexOn ℝ univ g) :
    Convex ℝ {p : E × ℝ | (f₀ ⊔ fun x ↦ (g x : EReal)) p.1 ≤ p.2} :=
  convex_epigraph_sup hf₀ hg.convex_epigraph_coe

/-- Pointwise maximum of `f₀ : E → EReal` with convex real epigraph and a finite family of convex
real functions `f : ι → E → ℝ` has convex real epigraph. -/
theorem convex_epigraph_sup_iSup_coe {E ι : Type*} [AddCommMonoid E] [Module ℝ E] [Finite ι]
    {f₀ : E → EReal} {f : ι → E → ℝ} (hf₀ : Convex ℝ {p : E × ℝ | f₀ p.1 ≤ p.2})
    (hf : ∀ i, ConvexOn ℝ univ (f i)) :
    Convex ℝ {p : E × ℝ | (f₀ ⊔ ⨆ i : ι, fun x ↦ (f i x : EReal)) p.1 ≤ p.2} := by
  induction ι using Finite.induction_empty_option with
  | of_equiv e ih =>
    have heq : (⨆ j, fun x ↦ (f j x : EReal)) = ⨆ i, fun x ↦ (f (e i) x : EReal) :=
      (e.iSup_congr fun _ ↦ rfl).symm
    exact heq ▸ ih fun i ↦ hf (e i)
  | h_empty => simpa using hf₀
  | h_option ih =>
    rw [iSup_option, ← sup_assoc, sup_right_comm]
    exact convex_epigraph_sup_coe (ih fun a ↦ hf (some a)) (hf none)

/-- Pointwise maximum of a lower semicontinuous `f₀ : E → EReal` and a continuous `g : E → ℝ` is
lower semicontinuous. -/
theorem lowerSemicontinuous_sup_coe {E : Type*} [TopologicalSpace E] {f₀ : E → EReal}
    {g : E → ℝ} (hf₀ : LowerSemicontinuous f₀) (hg : Continuous g) :
    LowerSemicontinuous (f₀ ⊔ fun x ↦ (g x : EReal)) :=
  hf₀.sup (continuous_coe_real_ereal.comp hg).lowerSemicontinuous

/-- Pointwise maximum of a lower semicontinuous `f₀ : E → EReal` and a finite family of continuous
real functions `f : ι → E → ℝ` is lower semicontinuous. -/
theorem lowerSemicontinuous_sup_iSup_coe {E ι : Type*} [TopologicalSpace E] [Finite ι]
    {f₀ : E → EReal} {f : ι → E → ℝ} (hf₀ : LowerSemicontinuous f₀)
    (hf : ∀ i, Continuous (f i)) :
    LowerSemicontinuous (f₀ ⊔ ⨆ i : ι, fun x ↦ (f i x : EReal)) := by
  induction ι using Finite.induction_empty_option with
  | of_equiv e ih =>
    have heq : (⨆ j, fun x ↦ (f j x : EReal)) = ⨆ i, fun x ↦ (f (e i) x : EReal) :=
      (e.iSup_congr fun _ ↦ rfl).symm
    exact heq ▸ ih fun i ↦ hf (e i)
  | h_empty => simpa using hf₀
  | h_option ih =>
    rw [iSup_option, ← sup_assoc, sup_right_comm]
    exact lowerSemicontinuous_sup_coe (ih fun a ↦ hf (some a)) (hf none)

end Convex

end RegularityPreservation

namespace Convex

/-! ### Epigraph indicator conjugate evaluation and linear-functional domination -/
section EpigraphIndicatorConjugate

variable {X : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]

private lemma apply_prod_decomp (ψ : StrongDual ℝ (X × ℝ)) (x : X) (t : ℝ) :
    ψ (x, t) = ψ.comp (ContinuousLinearMap.inl ℝ X ℝ) x + t * ψ (0, 1) := by
  conv_lhs => rw [show ((x, t) : X × ℝ) = (x, 0) + t • ((0 : X), (1 : ℝ)) by ext <;> simp]
  rw [map_add, map_smul, smul_eq_mul, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.inl_apply]

/-- When `0 < ψ (0, 1)` and `h : X → EReal` is proper, the Legendre–Fenchel conjugate of the
epigraph indicator `erealIndicator {p : X × ℝ | h p.1 ≤ p.2}` at `ψ` equals `⊤`. -/
theorem fenchelConjugate_erealIndicator_epigraph_of_pos {h : X → EReal} (hh : IsProper h)
    {ψ : StrongDual ℝ (X × ℝ)} (hpos : 0 < ψ (0, 1)) :
    fenchelConjugate strongDualPairing (erealIndicator {p : X × ℝ | h p.1 ≤ p.2}) ψ = ⊤ := by
  obtain ⟨x₀, r₀, hr₀⟩ := hh.exists_eq_coe
  refine eq_top_of_forall_coe_lt fun M ↦ ?_
  set t := max r₀ ((M + 1 - ψ.comp (ContinuousLinearMap.inl ℝ X ℝ) x₀) / ψ (0, 1))
  have hmem : (x₀, t) ∈ {p : X × ℝ | h p.1 ≤ p.2} := by
    simp only [mem_ofPred_eq, hr₀, EReal.coe_le_coe_iff]; exact le_max_left _ _
  have hle := sub_le_fenchelConjugate strongDualPairing
    (erealIndicator {p : X × ℝ | h p.1 ≤ p.2}) (x₀, t) ψ
  rw [strongDualPairing_apply, erealIndicator_of_mem hmem, sub_zero, apply_prod_decomp] at hle
  refine lt_of_lt_of_le (EReal.coe_lt_coe_iff.2 ?_) hle
  linarith [(div_le_iff₀ hpos).1 (le_max_right r₀
    ((M + 1 - ψ.comp (ContinuousLinearMap.inl ℝ X ℝ) x₀) / ψ (0, 1)))]

/-- When `ψ (0, 1) < 0` and `h : X → EReal` never takes `⊥`, the conjugate of the epigraph
indicator at `ψ` equals `(-ψ (0, 1)) * h⋆((-ψ (0, 1))⁻¹ • (ψ ∘ inl))`. -/
theorem fenchelConjugate_erealIndicator_epigraph_of_neg {h : X → EReal} (hbot : ∀ x, h x ≠ ⊥)
    {ψ : StrongDual ℝ (X × ℝ)} (hneg : ψ (0, 1) < 0) :
    fenchelConjugate strongDualPairing (erealIndicator {p : X × ℝ | h p.1 ≤ p.2}) ψ =
      ((-ψ (0, 1) : ℝ) : EReal) * fenchelConjugate strongDualPairing h
        ((-ψ (0, 1))⁻¹ • ψ.comp (ContinuousLinearMap.inl ℝ X ℝ)) := by
  set lam := -ψ (0, 1)
  have hlam : 0 < lam := neg_pos.2 hneg
  set ψX : StrongDual ℝ X := ψ.comp (ContinuousLinearMap.inl ℝ X ℝ)
  refine le_antisymm (fenchelConjugate_le strongDualPairing fun ⟨x, t⟩ ↦ ?_) ?_
  · by_cases hmem : (x, t) ∈ {p : X × ℝ | h p.1 ≤ p.2}
    · rw [erealIndicator_of_mem hmem, sub_zero, strongDualPairing_apply, apply_prod_decomp]
      have hx_top : h x ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top t) hmem
      set rx := (h x).toReal
      have hrx : h x = (rx : EReal) := (EReal.coe_toReal hx_top (hbot x)).symm
      have hrx_le : rx ≤ t := EReal.coe_le_coe_iff.1 (hrx ▸ hmem)
      have hterm_le : ((ψX x + t * ψ (0, 1) : ℝ) : EReal) ≤
          (lam : EReal) * ((strongDualPairing x (lam⁻¹ • ψX) : EReal) - h x) := by
        rw [hrx, strongDualPairing_apply, smul_apply, smul_eq_mul, ← EReal.coe_sub, ← EReal.coe_mul,
          EReal.coe_le_coe_iff, mul_sub, mul_inv_cancel_left₀ hlam.ne',
          show ψ (0, 1) = -lam by ring]
        nlinarith
      exact hterm_le.trans (mul_le_mul_of_nonneg_left
        (sub_le_fenchelConjugate strongDualPairing h x (lam⁻¹ • ψX)) (EReal.coe_nonneg.2 hlam.le))
    · rw [erealIndicator_of_notMem hmem, EReal.sub_top]; exact bot_le
  · rw [fenchelConjugate_apply, coe_mul_iSup_of_pos hlam]
    refine iSup_le fun x ↦ ?_
    rcases eq_or_ne (h x) ⊤ with hx_top | hx_top
    · rw [hx_top, EReal.sub_top, EReal.coe_mul_bot_of_pos hlam]; exact bot_le
    · set rx := (h x).toReal
      have hrx : h x = (rx : EReal) := (EReal.coe_toReal hx_top (hbot x)).symm
      have hmem : (x, rx) ∈ {p : X × ℝ | h p.1 ≤ p.2} := by simp [hrx]
      have hle := sub_le_fenchelConjugate strongDualPairing
        (erealIndicator {p : X × ℝ | h p.1 ≤ p.2}) (x, rx) ψ
      rw [erealIndicator_of_mem hmem, sub_zero, strongDualPairing_apply, apply_prod_decomp] at hle
      refine le_trans ?_ hle
      rw [hrx, strongDualPairing_apply, smul_apply, smul_eq_mul, ← EReal.coe_sub, ← EReal.coe_mul,
        EReal.coe_le_coe_iff, mul_sub, mul_inv_cancel_left₀ hlam.ne']; linarith

/-- When `ψ (0, 1) = 0` and `h : X → EReal` never takes `⊥`, the conjugate of the epigraph
indicator at `ψ` equals `(erealIndicator {x | h x ≠ ⊤})⋆ (ψ ∘ inl)`. -/
theorem fenchelConjugate_erealIndicator_epigraph_of_eq_zero {h : X → EReal} (hbot : ∀ x, h x ≠ ⊥)
    {ψ : StrongDual ℝ (X × ℝ)} (hzero : ψ (0, 1) = 0) :
    fenchelConjugate strongDualPairing (erealIndicator {p : X × ℝ | h p.1 ≤ p.2}) ψ =
      fenchelConjugate strongDualPairing (erealIndicator {x : X | h x ≠ ⊤})
        (ψ.comp (ContinuousLinearMap.inl ℝ X ℝ)) := by
  set ψX : StrongDual ℝ X := ψ.comp (ContinuousLinearMap.inl ℝ X ℝ)
  refine le_antisymm (fenchelConjugate_le strongDualPairing fun ⟨x, t⟩ ↦ ?_)
    (fenchelConjugate_le strongDualPairing fun x ↦ ?_)
  · by_cases hmem : (x, t) ∈ {p : X × ℝ | h p.1 ≤ p.2}
    · have hx : x ∈ {x : X | h x ≠ ⊤} := ne_top_of_le_ne_top (EReal.coe_ne_top t) hmem
      have hle := sub_le_fenchelConjugate strongDualPairing (erealIndicator {x : X | h x ≠ ⊤}) x ψX
      rw [erealIndicator_of_mem hx, sub_zero, strongDualPairing_apply] at hle
      rwa [erealIndicator_of_mem hmem, sub_zero, strongDualPairing_apply, apply_prod_decomp,
        hzero, mul_zero, add_zero]
    · rw [erealIndicator_of_notMem hmem, EReal.sub_top]; exact bot_le
  · by_cases hx : x ∈ {x : X | h x ≠ ⊤}
    · set rx := (h x).toReal
      have hrx : h x = (rx : EReal) := (EReal.coe_toReal hx (hbot x)).symm
      have hmem : (x, rx) ∈ {p : X × ℝ | h p.1 ≤ p.2} := by simp [hrx]
      have hle := sub_le_fenchelConjugate strongDualPairing
        (erealIndicator {p : X × ℝ | h p.1 ≤ p.2}) (x, rx) ψ
      rw [erealIndicator_of_mem hmem, sub_zero, strongDualPairing_apply, apply_prod_decomp,
        hzero, mul_zero, add_zero] at hle
      rwa [erealIndicator_of_mem hx, sub_zero, strongDualPairing_apply]
    · rw [erealIndicator_of_notMem hx, EReal.sub_top]; exact bot_le

/-- **Epigraph indicator conjugate domination lemma.** Let `X` be a real locally convex topological
vector space and let `h : X → EReal` be proper, lower semicontinuous, and have convex real epigraph.
If an `ℝ`-linear functional `Φ : StrongDual ℝ X →ₗ[ℝ] ℝ` satisfies `h⋆⋆(Φ) ≤ 0`, then every
`ψ : StrongDual ℝ (X × ℝ)` satisfies `Φ (ψ ∘ inl) ≤ (erealIndicator (epi h))⋆ ψ`. -/
theorem apply_comp_inl_le_fenchelConjugate_erealIndicator_epigraph [IsTopologicalAddGroup X]
    [ContinuousSMul ℝ X] [LocallyConvexSpace ℝ X] {h : X → EReal}
    (hh_prop : IsProper h) (hh_conv : Convex ℝ {p : X × ℝ | h p.1 ≤ p.2})
    (hh_lsc : LowerSemicontinuous h) {Φ : StrongDual ℝ X →ₗ[ℝ] ℝ}
    (hΦ : fenchelConjugate (Module.Dual.eval ℝ (StrongDual ℝ X))
      (fenchelConjugate strongDualPairing h) Φ ≤ 0)
    (ψ : StrongDual ℝ (X × ℝ)) :
    (Φ (ψ.comp (ContinuousLinearMap.inl ℝ X ℝ)) : EReal) ≤
      fenchelConjugate strongDualPairing (erealIndicator {p : X × ℝ | h p.1 ≤ p.2}) ψ := by
  have hΦ_le : ∀ ℓ : StrongDual ℝ X, (Φ ℓ : EReal) ≤ fenchelConjugate strongDualPairing h ℓ :=
    (fenchelConjugate_le_zero_iff (Module.Dual.eval ℝ (StrongDual ℝ X))).1 hΦ
  set ψX : StrongDual ℝ X := ψ.comp (ContinuousLinearMap.inl ℝ X ℝ)
  rcases lt_trichotomy (ψ (0, 1)) 0 with hneg | hzero | hpos
  · rw [fenchelConjugate_erealIndicator_epigraph_of_neg hh_prop.ne_bot hneg]
    set lam := -ψ (0, 1)
    have hlam : 0 < lam := neg_pos.2 hneg
    have h1 := mul_le_mul_of_nonneg_left (hΦ_le (lam⁻¹ • ψX)) (EReal.coe_nonneg.2 hlam.le)
    rwa [← EReal.coe_mul, map_smul, smul_eq_mul, mul_inv_cancel_left₀ hlam.ne'] at h1
  · rw [fenchelConjugate_erealIndicator_epigraph_of_eq_zero hh_prop.ne_bot hzero]
    set supDom := fenchelConjugate strongDualPairing (erealIndicator {x : X | h x ≠ ⊤}) ψX
    rcases eq_or_ne supDom ⊤ with htop | hne_top
    · exact htop ▸ le_top
    · obtain ⟨x₀, hx₀⟩ := hh_prop.exists_ne_top
      have hne_bot : supDom ≠ ⊥ := fenchelConjugate_ne_bot strongDualPairing
        (by rw [erealIndicator_of_mem hx₀]; exact EReal.coe_ne_top 0) ψX
      set c := supDom.toReal
      have hc_eq : (c : EReal) = supDom := EReal.coe_toReal hne_top hne_bot
      have hdom_le {z : X} (hz : h z ≠ ⊤) : ψX z ≤ c := by
        have hle := sub_le_fenchelConjugate strongDualPairing
          (erealIndicator {x : X | h x ≠ ⊤}) z ψX
        rw [erealIndicator_of_mem hz, sub_zero, strongDualPairing_apply] at hle
        change (ψX z : EReal) ≤ supDom at hle
        rwa [← hc_eq, EReal.coe_le_coe_iff] at hle
      obtain ⟨ℓ₀, c₀, haff, -⟩ := exists_fenchelConjugate_ne_top hh_prop hh_conv hh_lsc
      have hpert {μ : ℝ} (hμ : 0 < μ) : Φ ℓ₀ + μ * Φ ψX ≤ -c₀ + μ * c := by
        have hconj_le : fenchelConjugate strongDualPairing h (ℓ₀ + μ • ψX) ≤
            ((-c₀ + μ * c : ℝ) : EReal) :=
          fenchelConjugate_le strongDualPairing fun x ↦ by
            rcases eq_or_ne (h x) ⊤ with hx | hx
            · rw [hx, EReal.sub_top]; exact bot_le
            · set rx := (h x).toReal
              have hrx : h x = (rx : EReal) := (EReal.coe_toReal hx (hh_prop.ne_bot x)).symm
              have haff_x : ℓ₀ x + c₀ ≤ rx := EReal.coe_le_coe_iff.1 (hrx ▸ haff x)
              rw [hrx, strongDualPairing_apply, add_apply, smul_apply, smul_eq_mul,
                ← EReal.coe_sub, EReal.coe_le_coe_iff]
              nlinarith [hdom_le hx]
        have hΦ_μ := (hΦ_le (ℓ₀ + μ • ψX)).trans hconj_le
        rwa [map_add, map_smul, smul_eq_mul, EReal.coe_le_coe_iff] at hΦ_μ
      rw [← hc_eq, EReal.coe_le_coe_iff]; by_contra! hgt
      have hd : 0 < Φ ψX - c := sub_pos.2 hgt
      set μ := (|-c₀ - Φ ℓ₀| + 1) / (Φ ψX - c)
      have hμ : 0 < μ := div_pos (by positivity) hd
      have hmul : μ * (Φ ψX - c) = |-c₀ - Φ ℓ₀| + 1 := div_mul_cancel₀ _ hd.ne'
      linarith [hpert hμ, le_abs_self (-c₀ - Φ ℓ₀)]
  · rw [fenchelConjugate_erealIndicator_epigraph_of_pos hh_prop hpos]; exact le_top

end EpigraphIndicatorConjugate

/-! ### Fitzpatrick–Simons biconjugate of binary pointwise maxima -/
section BinaryMaxBiconjugate

variable {X : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]

private lemma fenchelConjugate_sup_coe_eq_epigraph_sum {f₀ : X → EReal}
    (hf₀_bot : ∀ x, f₀ x ≠ ⊥) (g : X → ℝ) (ℓ : StrongDual ℝ X) :
    fenchelConjugate strongDualPairing (f₀ ⊔ fun x ↦ (g x : EReal)) ℓ =
      fenchelConjugate (topDualPairing ℝ (X × ℝ)).flip
        (erealIndicator {p : X × ℝ | f₀ p.1 ≤ p.2} +
          erealIndicator {p : X × ℝ | (g p.1 : EReal) ≤ p.2})
        (ℓ.comp (ContinuousLinearMap.fst ℝ X ℝ) - ContinuousLinearMap.snd ℝ X ℝ) := by
  refine le_antisymm (fenchelConjugate_le strongDualPairing fun x ↦ ?_)
    (fenchelConjugate_le (topDualPairing ℝ (X × ℝ)).flip fun ⟨x, t⟩ ↦ ?_)
  · simp only [Pi.sup_apply, strongDualPairing_apply]
    rcases eq_or_ne (f₀ x) ⊤ with hx | hx
    · simp [hx]
    · set rx := (f₀ x).toReal
      have hrx : f₀ x = (rx : EReal) := (EReal.coe_toReal hx (hf₀_bot x)).symm
      set t := max rx (g x)
      have hmem₁ : (x, t) ∈ {p : X × ℝ | f₀ p.1 ≤ p.2} := by
        simp only [mem_ofPred_eq, hrx, EReal.coe_le_coe_iff]; exact le_max_left _ _
      have hmem₂ : (x, t) ∈ {p : X × ℝ | (g p.1 : EReal) ≤ p.2} := by
        simp only [mem_ofPred_eq, EReal.coe_le_coe_iff]; exact le_max_right _ _
      have hle := sub_le_fenchelConjugate (topDualPairing ℝ (X × ℝ)).flip
        (erealIndicator {p : X × ℝ | f₀ p.1 ≤ p.2} +
          erealIndicator {p : X × ℝ | (g p.1 : EReal) ≤ p.2})
        (x, t) (ℓ.comp (ContinuousLinearMap.fst ℝ X ℝ) - ContinuousLinearMap.snd ℝ X ℝ)
      have hpair_eq : (topDualPairing ℝ (X × ℝ)).flip (x, t)
          (ℓ.comp (ContinuousLinearMap.fst ℝ X ℝ) - ContinuousLinearMap.snd ℝ X ℝ) = ℓ x - t := rfl
      rw [Pi.add_apply, erealIndicator_of_mem hmem₁, erealIndicator_of_mem hmem₂, add_zero,
        sub_zero, hpair_eq] at hle
      have hmax_coe : ((t : ℝ) : EReal) = (rx : EReal) ⊔ (g x : EReal) := by
        dsimp only [t]
        rcases le_total rx (g x) with h | h
        · rw [max_eq_right h, sup_eq_right.2 (EReal.coe_le_coe_iff.2 h)]
        · rw [max_eq_left h, sup_eq_left.2 (EReal.coe_le_coe_iff.2 h)]
      rwa [hrx, ← hmax_coe, ← EReal.coe_sub]
  · by_cases h₁ : (x, t) ∈ {p : X × ℝ | f₀ p.1 ≤ p.2}
    · by_cases h₂ : (x, t) ∈ {p : X × ℝ | (g p.1 : EReal) ≤ p.2}
      · have hpair_eq : (topDualPairing ℝ (X × ℝ)).flip (x, t)
            (ℓ.comp (ContinuousLinearMap.fst ℝ X ℝ) - ContinuousLinearMap.snd ℝ X ℝ) =
              ℓ x - t := rfl
        rw [Pi.add_apply, erealIndicator_of_mem h₁, erealIndicator_of_mem h₂, add_zero, sub_zero,
          hpair_eq, EReal.coe_sub]
        have hsup_le : (f₀ ⊔ fun w ↦ (g w : EReal)) x ≤ (t : EReal) := sup_le h₁ h₂
        refine le_trans (EReal.sub_le_sub le_rfl hsup_le) ?_
        simpa only [strongDualPairing_apply] using
          sub_le_fenchelConjugate strongDualPairing (f₀ ⊔ fun w ↦ (g w : EReal)) x ℓ
      · rw [Pi.add_apply, erealIndicator_of_mem h₁, erealIndicator_of_notMem h₂, zero_add,
          EReal.sub_top]; exact bot_le
    · rw [Pi.add_apply, erealIndicator_of_notMem h₁,
        EReal.top_add_of_ne_bot (erealIndicator_ne_bot _ _), EReal.sub_top]; exact bot_le

variable [IsTopologicalAddGroup X] [ContinuousSMul ℝ X] [LocallyConvexSpace ℝ X]

private lemma exists_fenchelConjugate_add_eq_add {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    {F₁ F₂ : E → EReal} (hF₁_conv : Convex ℝ {p : E × ℝ | F₁ p.1 ≤ p.2})
    (hF₂_conv : Convex ℝ {p : E × ℝ | F₂ p.1 ≤ p.2})
    (hF₁_bot : ∀ p, F₁ p ≠ ⊥) (hF₂_bot : ∀ p, F₂ p ≠ ⊥)
    {p₀ : E} (hF₁_p₀ : F₁ p₀ ≠ ⊤) {c : ℝ} (hF₂_nhds : ∀ᶠ p in 𝓝 p₀, F₂ p ≤ (c : EReal))
    {ℓ : StrongDual ℝ E} (hne_top : fenchelConjugate strongDualPairing (F₁ + F₂) ℓ ≠ ⊤) :
    ∃ η : StrongDual ℝ E,
      fenchelConjugate strongDualPairing (F₁ + F₂) ℓ =
        fenchelConjugate strongDualPairing F₁ η +
          fenchelConjugate strongDualPairing F₂ (ℓ - η) := by
  let f₁ : E → EReal := fun p ↦ F₁ p - (ℓ p : EReal)
  let A : E →L[ℝ] E := ContinuousLinearMap.id ℝ E
  have hsub_le {z : EReal} {r t : ℝ} :
      z - (r : EReal) ≤ (t : EReal) ↔ z ≤ ((t + r : ℝ) : EReal) := by
    cases z with
    | bot | top => simp
    | coe s => norm_cast; constructor <;> intro h <;> linarith
  have hf₁_conv : Convex ℝ {q : E × ℝ | f₁ q.1 ≤ q.2} := by
    rintro ⟨p₁, t₁⟩ h₁ ⟨p₂, t₂⟩ h₂ a b ha hb hab
    simp only [mem_ofPred_eq, f₁, hsub_le] at h₁ h₂ ⊢
    have hcomb := hF₁_conv (x := (p₁, t₁ + ℓ p₁)) h₁ (y := (p₂, t₂ + ℓ p₂)) h₂ ha hb hab
    simpa only [mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, map_add, map_smul,
      show a * (t₁ + ℓ p₁) + b * (t₂ + ℓ p₂) =
        a * t₁ + b * t₂ + (a * ℓ p₁ + b * ℓ p₂) by ring] using hcomb
  have hqual : HasFenchelQualification f₁ F₂ A := by
    rw [hasFenchelQualification_iff]
    refine ⟨fun p ↦ ?_, hF₂_bot, p₀, {p | F₂ p ≤ (c : EReal)}, c, hF₂_nhds, ?_, fun _ hy ↦ hy⟩
    · dsimp only [f₁]; rw [sub_coe_eq_add_neg_coe]
      exact EReal.add_ne_bot_iff.2 ⟨hF₁_bot p, EReal.coe_ne_bot _⟩
    · dsimp only [f₁]; rw [sub_coe_eq_add_neg_coe]
      exact EReal.add_ne_top hF₁_p₀ (EReal.coe_ne_top _)
  have hprimal_eq :
      fenchelPrimalVal f₁ F₂ A = -fenchelConjugate strongDualPairing (F₁ + F₂) ℓ := by
    rw [fenchelPrimalVal_def, fenchelConjugate_apply]
    have hpt (p : E) :
        f₁ p + F₂ (A p) = -((strongDualPairing p ℓ : EReal) - (F₁ + F₂) p) := by
      dsimp only [f₁, A, ContinuousLinearMap.id_apply]; rw [Pi.add_apply, strongDualPairing_apply]
      have hb₁ := hF₁_bot p; have hb₂ := hF₂_bot p
      cases h₁ : F₁ p with
      | bot => exact absurd h₁ hb₁
      | top => rw [EReal.top_sub_coe, EReal.top_add_of_ne_bot hb₂]; simp
      | coe s₁ =>
        cases h₂ : F₂ p with
        | bot => exact absurd h₂ hb₂
        | top => simp [← EReal.coe_sub]
        | coe s₂ => norm_cast; ring
    have hiInf_eq : (⨅ p : E, f₁ p + F₂ (A p)) =
        ⨅ p : E, -((strongDualPairing p ℓ : EReal) - (F₁ + F₂) p) :=
      iInf_congr fun p ↦ hpt p
    rw [hiInf_eq]
    refine le_antisymm ?_
      (le_iInf fun p ↦ EReal.neg_le_neg_iff.2
        (le_iSup (fun q ↦ (strongDualPairing q ℓ : EReal) - (F₁ + F₂) q) p))
    rw [← EReal.neg_le_neg_iff, neg_neg]
    refine iSup_le fun p ↦ ?_
    rw [← EReal.neg_le_neg_iff, neg_neg]
    exact iInf_le (fun q ↦ -((strongDualPairing q ℓ : EReal) - (F₁ + F₂) q)) p
  have hprimal_ne_bot : fenchelPrimalVal f₁ F₂ A ≠ ⊥ := by
    rw [hprimal_eq]; intro h
    exact hne_top (by simpa using congrArg Neg.neg h)
  obtain ⟨yStar, -, hEq⟩ := exists_fenchelDual_attainment hf₁_conv hF₂_conv hqual hprimal_ne_bot
  rw [hprimal_eq] at hEq
  have hEq' := congrArg Neg.neg hEq
  rw [neg_neg, neg_neg] at hEq'
  have hconj₁ : fenchelConjugate strongDualPairing f₁ (-yStar ∘SL A) =
      fenchelConjugate strongDualPairing F₁ (ℓ - yStar) := by
    rw [fenchelConjugate_apply, fenchelConjugate_apply]
    refine iSup_congr fun p ↦ ?_
    dsimp only [f₁, A]
    rw [strongDualPairing_apply, strongDualPairing_apply]
    have hb₁ := hF₁_bot p
    cases h₁ : F₁ p with
    | bot => exact absurd h₁ hb₁
    | top => simp
    | coe s₁ =>
      change ((-yStar p : ℝ) : EReal) - ((s₁ : EReal) - (ℓ p : EReal)) =
        ((ℓ p - yStar p : ℝ) : EReal) - (s₁ : EReal)
      norm_cast; ring
  refine ⟨ℓ - yStar, ?_⟩
  rw [sub_sub_cancel, ← hconj₁]
  exact hEq'

private lemma biconjugate_eval_sup_coe_le_zero {f₀ : X → EReal} {g : X → ℝ}
    (hf₀_prop : IsProper f₀) (hf₀_conv : Convex ℝ {p : X × ℝ | f₀ p.1 ≤ p.2})
    (hf₀_lsc : LowerSemicontinuous f₀) (hg_conv : ConvexOn ℝ univ g) (hg_cont : Continuous g)
    {Φ : StrongDual ℝ X →ₗ[ℝ] ℝ}
    (hΦ₀ : fenchelConjugate (Module.Dual.eval ℝ (StrongDual ℝ X))
      (fenchelConjugate strongDualPairing f₀) Φ ≤ 0)
    (hΦg : fenchelConjugate (Module.Dual.eval ℝ (StrongDual ℝ X))
      (fenchelConjugate strongDualPairing (fun x ↦ (g x : EReal))) Φ ≤ 0) :
    fenchelConjugate (Module.Dual.eval ℝ (StrongDual ℝ X))
      (fenchelConjugate strongDualPairing (f₀ ⊔ fun x ↦ (g x : EReal))) Φ ≤ 0 := by
  rw [fenchelConjugate_le_zero_iff]; intro ℓ; rw [Module.Dual.eval_apply]
  rcases eq_or_ne (fenchelConjugate strongDualPairing (f₀ ⊔ fun x ↦ (g x : EReal)) ℓ) ⊤ with
    htop | hne_top
  · exact htop ▸ le_top
  · let F₁ := erealIndicator {p : X × ℝ | f₀ p.1 ≤ p.2}
    let F₂ := erealIndicator {p : X × ℝ | (g p.1 : EReal) ≤ p.2}
    let ℓTil : StrongDual ℝ (X × ℝ) :=
      ℓ.comp (ContinuousLinearMap.fst ℝ X ℝ) - ContinuousLinearMap.snd ℝ X ℝ
    have hbridge := fenchelConjugate_sup_coe_eq_epigraph_sum hf₀_prop.ne_bot g ℓ
    rw [← strongDualPairing_def] at hbridge
    obtain ⟨x₀, r₀, hr₀⟩ := hf₀_prop.exists_eq_coe
    let t₀ := max r₀ (g x₀) + 1
    have hF₁_p₀ : F₁ (x₀, t₀) ≠ ⊤ := by
      have hm : (x₀, t₀) ∈ {p : X × ℝ | f₀ p.1 ≤ p.2} := by
        simp only [mem_ofPred_eq, hr₀, EReal.coe_le_coe_iff]
        exact (le_max_left r₀ (g x₀)).trans (le_add_of_nonneg_right zero_le_one)
      dsimp only [F₁]; rw [erealIndicator_of_mem hm]; exact EReal.coe_ne_top 0
    have hF₂_nhds : ∀ᶠ p : X × ℝ in 𝓝 (x₀, t₀), F₂ p ≤ ((0 : ℝ) : EReal) := by
      have hcont_sub : Continuous (fun p : X × ℝ ↦ g p.1 - p.2) :=
        (hg_cont.comp continuous_fst).sub continuous_snd
      have hlt_p₀ : g x₀ - t₀ < 0 := by linarith [le_max_right r₀ (g x₀)]
      refine ((hcont_sub.continuousAt (x := (x₀, t₀))).eventually
        (isOpen_Iio.mem_nhds hlt_p₀)).mono fun p hp ↦ ?_
      have hm : p ∈ {p : X × ℝ | (g p.1 : EReal) ≤ p.2} := by
        simp only [mem_ofPred_eq, EReal.coe_le_coe_iff]; exact (sub_neg.1 hp).le
      dsimp only [F₂]; rw [erealIndicator_of_mem hm, EReal.coe_zero]
    obtain ⟨η, hsum_eq⟩ := exists_fenchelConjugate_add_eq_add
      (convex_epigraph_erealIndicator_iff.2 hf₀_conv)
      (convex_epigraph_erealIndicator_iff.2 hg_conv.convex_epigraph_coe)
      (erealIndicator_ne_bot _) (erealIndicator_ne_bot _)
      hF₁_p₀ hF₂_nhds (hbridge ▸ hne_top)
    have hdom₁ := apply_comp_inl_le_fenchelConjugate_erealIndicator_epigraph
      hf₀_prop hf₀_conv hf₀_lsc hΦ₀ η
    have hdom₂ := apply_comp_inl_le_fenchelConjugate_erealIndicator_epigraph
      (isProper_coe g) hg_conv.convex_epigraph_coe
      (continuous_coe_real_ereal.comp hg_cont).lowerSemicontinuous hΦg (ℓTil - η)
    have hinl : η.comp (ContinuousLinearMap.inl ℝ X ℝ) +
        (ℓTil - η).comp (ContinuousLinearMap.inl ℝ X ℝ) = ℓ := by ext x; simp [ℓTil]
    have hLHS : (Φ ℓ : EReal) = (Φ (η.comp (ContinuousLinearMap.inl ℝ X ℝ)) : EReal) +
        (Φ ((ℓTil - η).comp (ContinuousLinearMap.inl ℝ X ℝ)) : EReal) := by
      rw [← hinl, map_add, EReal.coe_add]
    rw [hLHS, hbridge, hsum_eq]
    exact add_le_add hdom₁ hdom₂

/-- **Fitzpatrick–Simons biconjugate of a binary pointwise maximum** (`Module.Dual.eval` form):
on any real locally convex topological vector space `X`, if `f₀ : X → EReal` is proper, lower
semicontinuous, and has convex real epigraph and `g : X → ℝ` is convex on `Set.univ` and
continuous, then `(f₀ ⊔ coe ∘ g)⋆⋆(Φ) = f₀⋆⋆(Φ) ⊔ (coe ∘ g)⋆⋆(Φ)` for every `ℝ`-linear functional
`Φ : StrongDual ℝ X →ₗ[ℝ] ℝ`. -/
theorem fenchelConjugate_eval_sup_coe_eq {f₀ : X → EReal} {g : X → ℝ}
    (hf₀_prop : IsProper f₀) (hf₀_conv : Convex ℝ {p : X × ℝ | f₀ p.1 ≤ p.2})
    (hf₀_lsc : LowerSemicontinuous f₀) (hg_conv : ConvexOn ℝ univ g) (hg_cont : Continuous g)
    (Φ : StrongDual ℝ X →ₗ[ℝ] ℝ) :
    fenchelConjugate (Module.Dual.eval ℝ (StrongDual ℝ X))
        (fenchelConjugate strongDualPairing (f₀ ⊔ fun x ↦ (g x : EReal))) Φ =
      fenchelConjugate (Module.Dual.eval ℝ (StrongDual ℝ X))
          (fenchelConjugate strongDualPairing f₀) Φ ⊔
        fenchelConjugate (Module.Dual.eval ℝ (StrongDual ℝ X))
          (fenchelConjugate strongDualPairing (fun x ↦ (g x : EReal))) Φ := by
  set b₀ := fenchelConjugate (Module.Dual.eval ℝ (StrongDual ℝ X))
    (fenchelConjugate strongDualPairing f₀) Φ
  set bg := fenchelConjugate (Module.Dual.eval ℝ (StrongDual ℝ X))
    (fenchelConjugate strongDualPairing (fun x ↦ (g x : EReal))) Φ
  have hge : b₀ ⊔ bg ≤ fenchelConjugate (Module.Dual.eval ℝ (StrongDual ℝ X))
      (fenchelConjugate strongDualPairing (f₀ ⊔ fun x ↦ (g x : EReal))) Φ :=
    sup_le (fenchelConjugate_antitone _ (fenchelConjugate_antitone _ le_sup_left) Φ)
      (fenchelConjugate_antitone _ (fenchelConjugate_antitone _ le_sup_right) Φ)
  refine le_antisymm ?_ hge
  rcases eq_or_ne (b₀ ⊔ bg) ⊤ with htop | hne_top
  · exact htop ▸ le_top
  · have hb₀_bot : b₀ ≠ ⊥ := biconjugate_eval_ne_bot hf₀_prop hf₀_conv hf₀_lsc Φ
    have hsup_bot : b₀ ⊔ bg ≠ ⊥ := fun h ↦ hb₀_bot (le_bot_iff.1 (le_sup_left.trans h.le))
    set r := (b₀ ⊔ bg).toReal
    have hr_eq : (r : EReal) = b₀ ⊔ bg := EReal.coe_toReal hne_top hsup_bot
    have hb₀_le : b₀ + ((-r : ℝ) : EReal) ≤ 0 := by
      have h2 := add_le_add_left (hr_eq ▸ le_sup_left : b₀ ≤ (r : EReal)) ((-r : ℝ) : EReal)
      rwa [← EReal.coe_add, add_neg_cancel, EReal.coe_zero] at h2
    have hbg_le : bg + ((-r : ℝ) : EReal) ≤ 0 := by
      have h2 := add_le_add_left (hr_eq ▸ le_sup_right : bg ≤ (r : EReal)) ((-r : ℝ) : EReal)
      rwa [← EReal.coe_add, add_neg_cancel, EReal.coe_zero] at h2
    have hgTil_coe : (fun x ↦ ((g x - r : ℝ) : EReal)) =
        fun x ↦ (g x : EReal) + ((-r : ℝ) : EReal) := by
      ext x; rw [← EReal.coe_add, sub_eq_add_neg]
    have hsup_eq : ((fun x ↦ f₀ x + ((-r : ℝ) : EReal)) ⊔ fun x ↦ ((g x - r : ℝ) : EReal)) =
        fun x ↦ (f₀ ⊔ fun w ↦ (g w : EReal)) x + ((-r : ℝ) : EReal) := by
      ext x; rw [Pi.sup_apply, Pi.sup_apply, congrFun hgTil_coe x, sup_add_coe]
    have hle0 := biconjugate_eval_sup_coe_le_zero
      (f₀ := fun x ↦ f₀ x + ((-r : ℝ) : EReal)) (g := fun x ↦ g x - r)
      (isProper_add_coe hf₀_prop (-r)) (convex_epigraph_add_coe hf₀_conv (-r))
      (lowerSemicontinuous_add_coe hf₀_lsc (-r))
      (convexOn_sub_const hg_conv r) (hg_cont.sub continuous_const)
      (by rwa [fenchelConjugate_fenchelConjugate_add_const])
      (by rwa [hgTil_coe, fenchelConjugate_fenchelConjugate_add_const])
    rw [hsup_eq, fenchelConjugate_fenchelConjugate_add_const] at hle0
    have hadd := add_le_add hle0 (le_rfl : (r : EReal) ≤ (r : EReal))
    rwa [zero_add, add_assoc, ← EReal.coe_add, neg_add_cancel, EReal.coe_zero, add_zero,
      hr_eq] at hadd

/-- **Fitzpatrick–Simons biconjugate of a binary pointwise maximum** (general dual-pair form):
for pairings `P : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ` and `Q : Y →ₗ[ℝ] Z →ₗ[ℝ] ℝ` with a linear isomorphism
`e : Y ≃ₗ[ℝ] StrongDual ℝ X` satisfying `∀ x y, P x y = e y x`, the `(P, Q)`-biconjugate of
`f₀ ⊔ coe ∘ g` equals the pointwise maximum of the `(P, Q)`-biconjugates of `f₀` and `coe ∘ g`. -/
theorem fenchelConjugate_pair_sup_coe_eq {Y Z : Type*} [AddCommMonoid Y] [Module ℝ Y]
    [AddCommMonoid Z] [Module ℝ Z] (P : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ) (Q : Y →ₗ[ℝ] Z →ₗ[ℝ] ℝ)
    (e : Y ≃ₗ[ℝ] StrongDual ℝ X) (hP : ∀ x y, P x y = e y x) {f₀ : X → EReal} {g : X → ℝ}
    (hf₀_prop : IsProper f₀) (hf₀_conv : Convex ℝ {p : X × ℝ | f₀ p.1 ≤ p.2})
    (hf₀_lsc : LowerSemicontinuous f₀) (hg_conv : ConvexOn ℝ univ g) (hg_cont : Continuous g)
    (z : Z) :
    fenchelConjugate Q (fenchelConjugate P (f₀ ⊔ fun x ↦ (g x : EReal))) z =
      fenchelConjugate Q (fenchelConjugate P f₀) z ⊔
        fenchelConjugate Q (fenchelConjugate P (fun x ↦ (g x : EReal))) z := by
  rw [biconjugate_pair_eq_eval P Q e hP, biconjugate_pair_eq_eval P Q e hP f₀,
    biconjugate_pair_eq_eval P Q e hP (fun x ↦ (g x : EReal)),
    fenchelConjugate_eval_sup_coe_eq hf₀_prop hf₀_conv hf₀_lsc hg_conv hg_cont]

/-- **Fitzpatrick–Simons biconjugate of a binary pointwise maximum** (`strongDualPairing` form on
the strong bidual `StrongDual ℝ (StrongDual ℝ X)`). -/
theorem fenchelConjugate_strongDual_sup_coe_eq {f₀ : X → EReal} {g : X → ℝ}
    (hf₀_prop : IsProper f₀) (hf₀_conv : Convex ℝ {p : X × ℝ | f₀ p.1 ≤ p.2})
    (hf₀_lsc : LowerSemicontinuous f₀) (hg_conv : ConvexOn ℝ univ g) (hg_cont : Continuous g)
    (Φ : StrongDual ℝ (StrongDual ℝ X)) :
    fenchelConjugate strongDualPairing
        (fenchelConjugate strongDualPairing (f₀ ⊔ fun x ↦ (g x : EReal))) Φ =
      fenchelConjugate strongDualPairing (fenchelConjugate strongDualPairing f₀) Φ ⊔
        fenchelConjugate strongDualPairing
          (fenchelConjugate strongDualPairing (fun x ↦ (g x : EReal))) Φ :=
  fenchelConjugate_pair_sup_coe_eq strongDualPairing strongDualPairing
    (LinearEquiv.refl ℝ (StrongDual ℝ X)) (fun x y ↦ strongDualPairing_apply x y)
    hf₀_prop hf₀_conv hf₀_lsc hg_conv hg_cont Φ

end BinaryMaxBiconjugate

/-! ### Finite-family induction and simultaneous `ε`-approximation -/
section FiniteMaxBiconjugate

variable {X : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
  [IsTopologicalAddGroup X] [ContinuousSMul ℝ X] [LocallyConvexSpace ℝ X]

/-- Finite-index Fitzpatrick–Simons biconjugate identity (`Module.Dual.eval` form, `[Finite ι]`). -/
theorem fenchelConjugate_eval_sup_iSup_coe_eq_of_finite {ι : Type*} [Finite ι]
    {f₀ : X → EReal} {f : ι → X → ℝ} (hf₀_prop : IsProper f₀)
    (hf₀_conv : Convex ℝ {p : X × ℝ | f₀ p.1 ≤ p.2}) (hf₀_lsc : LowerSemicontinuous f₀)
    (hf_conv : ∀ i, ConvexOn ℝ univ (f i)) (hf_cont : ∀ i, Continuous (f i))
    (Φ : StrongDual ℝ X →ₗ[ℝ] ℝ) :
    fenchelConjugate (Module.Dual.eval ℝ (StrongDual ℝ X))
        (fenchelConjugate strongDualPairing (f₀ ⊔ ⨆ i : ι, fun x ↦ (f i x : EReal))) Φ =
      fenchelConjugate (Module.Dual.eval ℝ (StrongDual ℝ X))
          (fenchelConjugate strongDualPairing f₀) Φ ⊔
        ⨆ i : ι, fenchelConjugate (Module.Dual.eval ℝ (StrongDual ℝ X))
          (fenchelConjugate strongDualPairing (fun x ↦ (f i x : EReal))) Φ := by
  induction ι using Finite.induction_empty_option with
  | of_equiv e ih =>
    have heq₁ : (⨆ j, fun x ↦ (f j x : EReal)) = ⨆ i, fun x ↦ (f (e i) x : EReal) :=
      (e.iSup_congr fun _ ↦ rfl).symm
    have heq₂ : (⨆ j, fenchelConjugate (Module.Dual.eval ℝ (StrongDual ℝ X))
        (fenchelConjugate strongDualPairing (fun x ↦ (f j x : EReal))) Φ) =
      ⨆ i, fenchelConjugate (Module.Dual.eval ℝ (StrongDual ℝ X))
        (fenchelConjugate strongDualPairing (fun x ↦ (f (e i) x : EReal))) Φ :=
      (e.iSup_congr fun _ ↦ rfl).symm
    rw [heq₁, heq₂]; exact ih (fun i ↦ hf_conv (e i)) (fun i ↦ hf_cont (e i))
  | h_empty => simp
  | h_option ih =>
    rw [iSup_option, ← sup_assoc, sup_right_comm,
      fenchelConjugate_eval_sup_coe_eq (hf₀_prop.sup_iSup_coe fun a ↦ f (some a))
        (convex_epigraph_sup_iSup_coe hf₀_conv fun a ↦ hf_conv (some a))
        (lowerSemicontinuous_sup_iSup_coe hf₀_lsc fun a ↦ hf_cont (some a))
        (hf_conv none) (hf_cont none) Φ,
      ih (fun a ↦ hf_conv (some a)) (fun a ↦ hf_cont (some a)),
      iSup_option, ← sup_assoc, sup_right_comm]

/-- Finite-family Fitzpatrick–Simons biconjugate identity (`Module.Dual.eval` form, `Fin k`). -/
theorem fenchelConjugate_eval_sup_iSup_coe_eq {k : ℕ} {f₀ : X → EReal} {f : Fin k → X → ℝ}
    (hf₀_prop : IsProper f₀) (hf₀_conv : Convex ℝ {p : X × ℝ | f₀ p.1 ≤ p.2})
    (hf₀_lsc : LowerSemicontinuous f₀) (hf_conv : ∀ i, ConvexOn ℝ univ (f i))
    (hf_cont : ∀ i, Continuous (f i)) (Φ : StrongDual ℝ X →ₗ[ℝ] ℝ) :
    fenchelConjugate (Module.Dual.eval ℝ (StrongDual ℝ X))
        (fenchelConjugate strongDualPairing (f₀ ⊔ ⨆ i : Fin k, (fun x ↦ (f i x : EReal)))) Φ =
      fenchelConjugate (Module.Dual.eval ℝ (StrongDual ℝ X))
          (fenchelConjugate strongDualPairing f₀) Φ ⊔
        ⨆ i : Fin k, fenchelConjugate (Module.Dual.eval ℝ (StrongDual ℝ X))
          (fenchelConjugate strongDualPairing (fun x ↦ (f i x : EReal))) Φ :=
  fenchelConjugate_eval_sup_iSup_coe_eq_of_finite hf₀_prop hf₀_conv hf₀_lsc hf_conv hf_cont Φ

/-- Finite-index Fitzpatrick–Simons biconjugate identity for general pairings `(P, Q, e)`. -/
theorem fenchelConjugate_pair_sup_iSup_coe_eq_of_finite {Y Z ι : Type*} [AddCommMonoid Y]
    [Module ℝ Y] [AddCommMonoid Z] [Module ℝ Z] [Finite ι] (P : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ)
    (Q : Y →ₗ[ℝ] Z →ₗ[ℝ] ℝ) (e : Y ≃ₗ[ℝ] StrongDual ℝ X) (hP : ∀ x y, P x y = e y x)
    {f₀ : X → EReal} {f : ι → X → ℝ} (hf₀_prop : IsProper f₀)
    (hf₀_conv : Convex ℝ {p : X × ℝ | f₀ p.1 ≤ p.2}) (hf₀_lsc : LowerSemicontinuous f₀)
    (hf_conv : ∀ i, ConvexOn ℝ univ (f i)) (hf_cont : ∀ i, Continuous (f i)) (z : Z) :
    fenchelConjugate Q (fenchelConjugate P (f₀ ⊔ ⨆ i : ι, fun x ↦ (f i x : EReal))) z =
      fenchelConjugate Q (fenchelConjugate P f₀) z ⊔
        ⨆ i : ι, fenchelConjugate Q (fenchelConjugate P (fun x ↦ (f i x : EReal))) z := by
  simp_rw [biconjugate_pair_eq_eval P Q e hP]
  exact fenchelConjugate_eval_sup_iSup_coe_eq_of_finite hf₀_prop hf₀_conv hf₀_lsc hf_conv hf_cont _

/-- Finite-family Fitzpatrick–Simons biconjugate identity for general pairings `(P, Q, e)` indexed
by `Fin k` (`k : ℕ`). -/
theorem fenchelConjugate_pair_sup_iSup_coe_eq {Y Z : Type*} [AddCommMonoid Y] [Module ℝ Y]
    [AddCommMonoid Z] [Module ℝ Z] (P : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ) (Q : Y →ₗ[ℝ] Z →ₗ[ℝ] ℝ)
    (e : Y ≃ₗ[ℝ] StrongDual ℝ X) (hP : ∀ x y, P x y = e y x) {k : ℕ} {f₀ : X → EReal}
    {f : Fin k → X → ℝ} (hf₀_prop : IsProper f₀) (hf₀_conv : Convex ℝ {p : X × ℝ | f₀ p.1 ≤ p.2})
    (hf₀_lsc : LowerSemicontinuous f₀) (hf_conv : ∀ i, ConvexOn ℝ univ (f i))
    (hf_cont : ∀ i, Continuous (f i)) (z : Z) :
    fenchelConjugate Q (fenchelConjugate P (f₀ ⊔ ⨆ i : Fin k, (fun x ↦ (f i x : EReal)))) z =
      fenchelConjugate Q (fenchelConjugate P f₀) z ⊔
        ⨆ i : Fin k, fenchelConjugate Q (fenchelConjugate P (fun x ↦ (f i x : EReal))) z :=
  fenchelConjugate_pair_sup_iSup_coe_eq_of_finite P Q e hP hf₀_prop hf₀_conv hf₀_lsc
    hf_conv hf_cont z

/-- Finite-index Fitzpatrick–Simons biconjugate identity (`strongDualPairing` form). -/
theorem fenchelConjugate_strongDual_sup_iSup_coe_eq_of_finite {ι : Type*} [Finite ι]
    {f₀ : X → EReal} {f : ι → X → ℝ} (hf₀_prop : IsProper f₀)
    (hf₀_conv : Convex ℝ {p : X × ℝ | f₀ p.1 ≤ p.2}) (hf₀_lsc : LowerSemicontinuous f₀)
    (hf_conv : ∀ i, ConvexOn ℝ univ (f i)) (hf_cont : ∀ i, Continuous (f i))
    (Φ : StrongDual ℝ (StrongDual ℝ X)) :
    fenchelConjugate strongDualPairing
        (fenchelConjugate strongDualPairing (f₀ ⊔ ⨆ i : ι, fun x ↦ (f i x : EReal))) Φ =
      fenchelConjugate strongDualPairing (fenchelConjugate strongDualPairing f₀) Φ ⊔
        ⨆ i : ι, fenchelConjugate strongDualPairing
          (fenchelConjugate strongDualPairing (fun x ↦ (f i x : EReal))) Φ :=
  fenchelConjugate_pair_sup_iSup_coe_eq_of_finite strongDualPairing strongDualPairing
    (LinearEquiv.refl ℝ (StrongDual ℝ X)) (fun x y ↦ strongDualPairing_apply x y)
    hf₀_prop hf₀_conv hf₀_lsc hf_conv hf_cont Φ

/-- Finite-family Fitzpatrick–Simons biconjugate identity (`strongDualPairing` form, `Fin k`). -/
theorem fenchelConjugate_strongDual_sup_iSup_coe_eq {k : ℕ} {f₀ : X → EReal} {f : Fin k → X → ℝ}
    (hf₀_prop : IsProper f₀) (hf₀_conv : Convex ℝ {p : X × ℝ | f₀ p.1 ≤ p.2})
    (hf₀_lsc : LowerSemicontinuous f₀) (hf_conv : ∀ i, ConvexOn ℝ univ (f i))
    (hf_cont : ∀ i, Continuous (f i)) (Φ : StrongDual ℝ (StrongDual ℝ X)) :
    fenchelConjugate strongDualPairing
        (fenchelConjugate strongDualPairing (f₀ ⊔ ⨆ i : Fin k, (fun x ↦ (f i x : EReal)))) Φ =
      fenchelConjugate strongDualPairing (fenchelConjugate strongDualPairing f₀) Φ ⊔
        ⨆ i : Fin k, fenchelConjugate strongDualPairing
          (fenchelConjugate strongDualPairing (fun x ↦ (f i x : EReal))) Φ :=
  fenchelConjugate_strongDual_sup_iSup_coe_eq_of_finite hf₀_prop hf₀_conv hf₀_lsc
    hf_conv hf_cont Φ

private lemma exists_forall_le_eval_of_ne_top {ι : Type*} [Finite ι] {f₀ : X → EReal}
    {f : ι → X → ℝ} (hf₀_prop : IsProper f₀) (hf₀_conv : Convex ℝ {p : X × ℝ | f₀ p.1 ≤ p.2})
    (hf₀_lsc : LowerSemicontinuous f₀) (hf_conv : ∀ i, ConvexOn ℝ univ (f i))
    (hf_cont : ∀ i, Continuous (f i)) {Φ : StrongDual ℝ X →ₗ[ℝ] ℝ}
    (h0_top : fenchelConjugate (Module.Dual.eval ℝ (StrongDual ℝ X))
      (fenchelConjugate strongDualPairing f₀) Φ ≠ ⊤)
    (hi_top : ∀ i, fenchelConjugate (Module.Dual.eval ℝ (StrongDual ℝ X))
      (fenchelConjugate strongDualPairing (fun w ↦ (f i w : EReal))) Φ ≠ ⊤)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ x : X,
      f₀ x ≤ fenchelConjugate (Module.Dual.eval ℝ (StrongDual ℝ X))
          (fenchelConjugate strongDualPairing f₀) Φ + (ε : EReal) ∧
        ∀ i : ι, (f i x : EReal) ≤
          fenchelConjugate (Module.Dual.eval ℝ (StrongDual ℝ X))
            (fenchelConjugate strongDualPairing (fun w ↦ (f i w : EReal))) Φ + (ε : EReal) := by
  have h0_bot := biconjugate_eval_ne_bot hf₀_prop hf₀_conv hf₀_lsc Φ
  have hi_bot (i : ι) := biconjugate_eval_ne_bot (isProper_coe (f i))
    (hf_conv i).convex_epigraph_coe
    (continuous_coe_real_ereal.comp (hf_cont i)).lowerSemicontinuous Φ
  set r₀ := (fenchelConjugate (Module.Dual.eval ℝ (StrongDual ℝ X))
    (fenchelConjugate strongDualPairing f₀) Φ).toReal
  have hr₀ : (r₀ : EReal) = fenchelConjugate (Module.Dual.eval ℝ (StrongDual ℝ X))
      (fenchelConjugate strongDualPairing f₀) Φ := EReal.coe_toReal h0_top h0_bot
  let r : ι → ℝ := fun i ↦ (fenchelConjugate (Module.Dual.eval ℝ (StrongDual ℝ X))
    (fenchelConjugate strongDualPairing (fun w ↦ (f i w : EReal))) Φ).toReal
  have hr (i : ι) : (r i : EReal) = fenchelConjugate (Module.Dual.eval ℝ (StrongDual ℝ X))
      (fenchelConjugate strongDualPairing (fun w ↦ (f i w : EReal))) Φ :=
    EReal.coe_toReal (hi_top i) (hi_bot i)
  let g₀ : X → EReal := fun x ↦ f₀ x + ((-r₀ : ℝ) : EReal)
  let g : ι → X → ℝ := fun i x ↦ f i x - r i
  let G : X → EReal := g₀ ⊔ ⨆ i : ι, fun x ↦ (g i x : EReal)
  have hG_biconj : fenchelConjugate (Module.Dual.eval ℝ (StrongDual ℝ X))
      (fenchelConjugate strongDualPairing G) Φ = 0 := by
    dsimp only [G]
    rw [fenchelConjugate_eval_sup_iSup_coe_eq_of_finite (f₀ := g₀) (f := g)
      (isProper_add_coe hf₀_prop (-r₀)) (convex_epigraph_add_coe hf₀_conv (-r₀))
      (lowerSemicontinuous_add_coe hf₀_lsc (-r₀))
      (fun i ↦ convexOn_sub_const (hf_conv i) (r i))
      (fun i ↦ (hf_cont i).sub continuous_const) Φ]
    have hg₀_eq : fenchelConjugate (Module.Dual.eval ℝ (StrongDual ℝ X))
        (fenchelConjugate strongDualPairing g₀) Φ = 0 := by
      dsimp only [g₀]
      rw [fenchelConjugate_fenchelConjugate_add_const, ← hr₀, ← EReal.coe_add, add_neg_cancel,
        EReal.coe_zero]
    have hgi_le : (⨆ i : ι, fenchelConjugate (Module.Dual.eval ℝ (StrongDual ℝ X))
        (fenchelConjugate strongDualPairing (fun x ↦ (g i x : EReal))) Φ) ≤ 0 := by
      refine iSup_le fun i ↦ ?_
      have heq : (fun x ↦ (g i x : EReal)) = fun x ↦ (f i x : EReal) + ((-r i : ℝ) : EReal) := by
        ext x; dsimp only [g]; rw [← EReal.coe_add, sub_eq_add_neg]
      rw [heq, fenchelConjugate_fenchelConjugate_add_const, ← hr i, ← EReal.coe_add,
        add_neg_cancel, EReal.coe_zero]
    exact le_antisymm (sup_le hg₀_eq.le hgi_le) (hg₀_eq ▸ le_sup_left)
  obtain ⟨x, hx⟩ : ∃ x : X, G x < (ε : EReal) := by
    by_contra! hall
    have h0_le : (0 : EReal) ≤ fenchelConjugate strongDualPairing G 0 :=
      (fenchelConjugate_le_zero_iff (Module.Dual.eval ℝ (StrongDual ℝ X))).1 hG_biconj.le 0 |>
        fun h ↦ by simpa using h
    have hconj_le : fenchelConjugate strongDualPairing G 0 ≤ ((-ε : ℝ) : EReal) :=
      fenchelConjugate_le strongDualPairing fun x ↦ by
        rw [strongDualPairing_apply, zero_apply, EReal.coe_zero, zero_sub]
        have hneg := EReal.neg_le_neg_iff.2 (hall x)
        rwa [EReal.coe_neg]
    linarith [EReal.coe_nonneg.1 (h0_le.trans hconj_le)]
  have hx₀ : g₀ x ≤ (ε : EReal) :=
    (show g₀ x ≤ G x by dsimp only [G]; rw [Pi.sup_apply]; exact le_sup_left).trans hx.le
  refine ⟨x, ?_, fun i ↦ ?_⟩
  · have hadd : g₀ x + (r₀ : EReal) ≤ (ε : EReal) + (r₀ : EReal) := add_le_add hx₀ le_rfl
    have hg₀x : g₀ x + (r₀ : EReal) = f₀ x := by
      dsimp only [g₀]; rw [add_assoc, ← EReal.coe_add, neg_add_cancel, EReal.coe_zero, add_zero]
    rwa [hg₀x, add_comm (ε : EReal), hr₀] at hadd
  · have hxi : (g i x : EReal) ≤ (ε : EReal) := by
      have hle₁ : (g i x : EReal) ≤ (⨆ j : ι, fun w ↦ (g j w : EReal)) x := by
        rw [iSup_apply]; exact le_iSup (fun j ↦ (g j x : EReal)) i
      have hle₂ : (⨆ j : ι, fun w ↦ (g j w : EReal)) x ≤ G x := by
        dsimp only [G]; rw [Pi.sup_apply]; exact le_sup_right
      exact (hle₁.trans hle₂).trans hx.le
    rw [← hr i, ← EReal.coe_add, EReal.coe_le_coe_iff]
    linarith [EReal.coe_le_coe_iff.1 hxi]

/-- **Simultaneous primal `ε`-approximation of finite biconjugate families** (`Module.Dual.eval`
form, `[Finite ι]`): for every `Φ : StrongDual ℝ X →ₗ[ℝ] ℝ` and `0 < ε`, there exists `x : X`
simultaneously satisfying `f₀ x ≤ f₀⋆⋆(Φ) + ε` and `f i x ≤ (f i)⋆⋆(Φ) + ε` for all `i : ι`. -/
theorem exists_forall_le_fenchelBiconjugate_eval_add_pos_of_finite {ι : Type*} [Finite ι]
    {f₀ : X → EReal} {f : ι → X → ℝ} (hf₀_prop : IsProper f₀)
    (hf₀_conv : Convex ℝ {p : X × ℝ | f₀ p.1 ≤ p.2}) (hf₀_lsc : LowerSemicontinuous f₀)
    (hf_conv : ∀ i, ConvexOn ℝ univ (f i)) (hf_cont : ∀ i, Continuous (f i))
    (Φ : StrongDual ℝ X →ₗ[ℝ] ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ x : X,
      f₀ x ≤ fenchelConjugate (Module.Dual.eval ℝ (StrongDual ℝ X))
          (fenchelConjugate strongDualPairing f₀) Φ + (ε : EReal) ∧
        ∀ i : ι, (f i x : EReal) ≤
          fenchelConjugate (Module.Dual.eval ℝ (StrongDual ℝ X))
            (fenchelConjugate strongDualPairing (fun w ↦ (f i w : EReal))) Φ + (ε : EReal) := by
  let S := {i : ι // fenchelConjugate (Module.Dual.eval ℝ (StrongDual ℝ X))
    (fenchelConjugate strongDualPairing (fun w ↦ (f i w : EReal))) Φ ≠ ⊤}
  rcases eq_or_ne (fenchelConjugate (Module.Dual.eval ℝ (StrongDual ℝ X))
      (fenchelConjugate strongDualPairing f₀) Φ) ⊤ with h0_top | h0_ne
  · obtain ⟨x, -, hS⟩ := exists_forall_le_eval_of_ne_top (f₀ := fun _ ↦ (0 : EReal))
      (f := fun j : S ↦ f j.val) (isProper_coe fun _ ↦ 0)
      (convexOn_const 0 convex_univ).convex_epigraph_coe continuous_const.lowerSemicontinuous
      (fun j ↦ hf_conv j.val) (fun j ↦ hf_cont j.val)
      (by rw [biconjugate_eval_zero_eq_zero]; exact EReal.coe_ne_top 0) (fun j ↦ j.property) hε
    refine ⟨x, by rw [h0_top, EReal.top_add_coe]; exact le_top, fun i ↦ ?_⟩
    rcases eq_or_ne (fenchelConjugate (Module.Dual.eval ℝ (StrongDual ℝ X))
        (fenchelConjugate strongDualPairing (fun w ↦ (f i w : EReal))) Φ) ⊤ with hi_top | hi_ne
    · rw [hi_top, EReal.top_add_coe]; exact le_top
    · exact hS ⟨i, hi_ne⟩
  · obtain ⟨x, hx₀, hS⟩ := exists_forall_le_eval_of_ne_top (f := fun j : S ↦ f j.val)
      hf₀_prop hf₀_conv hf₀_lsc (fun j ↦ hf_conv j.val)
        (fun j ↦ hf_cont j.val) h0_ne (fun j ↦ j.property) hε
    refine ⟨x, hx₀, fun i ↦ ?_⟩
    rcases eq_or_ne (fenchelConjugate (Module.Dual.eval ℝ (StrongDual ℝ X))
        (fenchelConjugate strongDualPairing (fun w ↦ (f i w : EReal))) Φ) ⊤ with hi_top | hi_ne
    · rw [hi_top, EReal.top_add_coe]; exact le_top
    · exact hS ⟨i, hi_ne⟩

/-- **Simultaneous primal `ε`-approximation of finite biconjugate families** (`Module.Dual.eval`
form, indexed by `Fin k`). -/
theorem exists_forall_le_fenchelBiconjugate_eval_add_pos {k : ℕ} {f₀ : X → EReal}
    {f : Fin k → X → ℝ} (hf₀_prop : IsProper f₀)
    (hf₀_conv : Convex ℝ {p : X × ℝ | f₀ p.1 ≤ p.2}) (hf₀_lsc : LowerSemicontinuous f₀)
    (hf_conv : ∀ i, ConvexOn ℝ univ (f i)) (hf_cont : ∀ i, Continuous (f i))
    (Φ : StrongDual ℝ X →ₗ[ℝ] ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ x : X,
      f₀ x ≤ fenchelConjugate (Module.Dual.eval ℝ (StrongDual ℝ X))
          (fenchelConjugate strongDualPairing f₀) Φ + (ε : EReal) ∧
        ∀ i : Fin k, (f i x : EReal) ≤
          fenchelConjugate (Module.Dual.eval ℝ (StrongDual ℝ X))
            (fenchelConjugate strongDualPairing (fun w ↦ (f i w : EReal))) Φ + (ε : EReal) :=
  exists_forall_le_fenchelBiconjugate_eval_add_pos_of_finite hf₀_prop hf₀_conv hf₀_lsc
    hf_conv hf_cont Φ hε

/-- **Simultaneous primal `ε`-approximation of finite biconjugate families** for general pairings
`(P, Q, e)` and `[Finite ι]`. -/
theorem exists_forall_le_fenchelBiconjugate_pair_add_pos_of_finite {Y Z ι : Type*}
    [AddCommMonoid Y] [Module ℝ Y] [AddCommMonoid Z] [Module ℝ Z] [Finite ι]
    (P : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ) (Q : Y →ₗ[ℝ] Z →ₗ[ℝ] ℝ) (e : Y ≃ₗ[ℝ] StrongDual ℝ X)
    (hP : ∀ x y, P x y = e y x) {f₀ : X → EReal} {f : ι → X → ℝ} (hf₀_prop : IsProper f₀)
    (hf₀_conv : Convex ℝ {p : X × ℝ | f₀ p.1 ≤ p.2}) (hf₀_lsc : LowerSemicontinuous f₀)
    (hf_conv : ∀ i, ConvexOn ℝ univ (f i)) (hf_cont : ∀ i, Continuous (f i))
    (z : Z) {ε : ℝ} (hε : 0 < ε) :
    ∃ x : X,
      f₀ x ≤ fenchelConjugate Q (fenchelConjugate P f₀) z + (ε : EReal) ∧
        ∀ i : ι, (f i x : EReal) ≤
          fenchelConjugate Q (fenchelConjugate P (fun w ↦ (f i w : EReal))) z + (ε : EReal) := by
  simp_rw [biconjugate_pair_eq_eval P Q e hP]
  exact exists_forall_le_fenchelBiconjugate_eval_add_pos_of_finite hf₀_prop hf₀_conv hf₀_lsc
    hf_conv hf_cont _ hε

/-- **Simultaneous primal `ε`-approximation of finite biconjugate families** for general pairings
`(P, Q, e)` indexed by `Fin k` (`k : ℕ`). -/
theorem exists_forall_le_fenchelBiconjugate_pair_add_pos {Y Z : Type*} [AddCommMonoid Y]
    [Module ℝ Y] [AddCommMonoid Z] [Module ℝ Z] (P : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ) (Q : Y →ₗ[ℝ] Z →ₗ[ℝ] ℝ)
    (e : Y ≃ₗ[ℝ] StrongDual ℝ X) (hP : ∀ x y, P x y = e y x) {k : ℕ} {f₀ : X → EReal}
    {f : Fin k → X → ℝ} (hf₀_prop : IsProper f₀) (hf₀_conv : Convex ℝ {p : X × ℝ | f₀ p.1 ≤ p.2})
    (hf₀_lsc : LowerSemicontinuous f₀) (hf_conv : ∀ i, ConvexOn ℝ univ (f i))
    (hf_cont : ∀ i, Continuous (f i)) (z : Z) {ε : ℝ} (hε : 0 < ε) :
    ∃ x : X,
      f₀ x ≤ fenchelConjugate Q (fenchelConjugate P f₀) z + (ε : EReal) ∧
        ∀ i : Fin k, (f i x : EReal) ≤
          fenchelConjugate Q (fenchelConjugate P (fun w ↦ (f i w : EReal))) z + (ε : EReal) :=
  exists_forall_le_fenchelBiconjugate_pair_add_pos_of_finite P Q e hP hf₀_prop hf₀_conv hf₀_lsc
    hf_conv hf_cont z hε

/-- **Simultaneous primal `ε`-approximation of finite biconjugate families** (`strongDualPairing`
form, `[Finite ι]`). -/
theorem exists_forall_le_fenchelBiconjugate_strongDual_add_pos_of_finite {ι : Type*} [Finite ι]
    {f₀ : X → EReal} {f : ι → X → ℝ} (hf₀_prop : IsProper f₀)
    (hf₀_conv : Convex ℝ {p : X × ℝ | f₀ p.1 ≤ p.2}) (hf₀_lsc : LowerSemicontinuous f₀)
    (hf_conv : ∀ i, ConvexOn ℝ univ (f i)) (hf_cont : ∀ i, Continuous (f i))
    (Φ : StrongDual ℝ (StrongDual ℝ X)) {ε : ℝ} (hε : 0 < ε) :
    ∃ x : X,
      f₀ x ≤ fenchelConjugate strongDualPairing (fenchelConjugate strongDualPairing f₀) Φ +
          (ε : EReal) ∧
        ∀ i : ι, (f i x : EReal) ≤
          fenchelConjugate strongDualPairing
            (fenchelConjugate strongDualPairing (fun w ↦ (f i w : EReal))) Φ + (ε : EReal) :=
  exists_forall_le_fenchelBiconjugate_pair_add_pos_of_finite strongDualPairing strongDualPairing
    (LinearEquiv.refl ℝ (StrongDual ℝ X)) (fun x y ↦ strongDualPairing_apply x y)
    hf₀_prop hf₀_conv hf₀_lsc hf_conv hf_cont Φ hε

/-- **Simultaneous primal `ε`-approximation of finite biconjugate families** (`strongDualPairing`
form, indexed by `Fin k`). -/
theorem exists_forall_le_fenchelBiconjugate_strongDual_add_pos {k : ℕ} {f₀ : X → EReal}
    {f : Fin k → X → ℝ} (hf₀_prop : IsProper f₀)
    (hf₀_conv : Convex ℝ {p : X × ℝ | f₀ p.1 ≤ p.2}) (hf₀_lsc : LowerSemicontinuous f₀)
    (hf_conv : ∀ i, ConvexOn ℝ univ (f i)) (hf_cont : ∀ i, Continuous (f i))
    (Φ : StrongDual ℝ (StrongDual ℝ X)) {ε : ℝ} (hε : 0 < ε) :
    ∃ x : X,
      f₀ x ≤ fenchelConjugate strongDualPairing (fenchelConjugate strongDualPairing f₀) Φ +
          (ε : EReal) ∧
        ∀ i : Fin k, (f i x : EReal) ≤
          fenchelConjugate strongDualPairing
            (fenchelConjugate strongDualPairing (fun w ↦ (f i w : EReal))) Φ + (ε : EReal) :=
  exists_forall_le_fenchelBiconjugate_strongDual_add_pos_of_finite hf₀_prop hf₀_conv hf₀_lsc
    hf_conv hf_cont Φ hε

end FiniteMaxBiconjugate

/-! ### Sharpness counterexamples on `ℝ` -/
section SharpnessCounterexamples

/-- Convex proper functional on `ℝ` equal to `⊤` on `(-∞, 0)`, `1` at `0`, and `0` on `(0, ∞)`,
exhibiting a jump discontinuity at the boundary point `0`. -/
def jumpAtZeroRay (x : ℝ) : EReal :=
  if x < 0 then ⊤ else if x = 0 then 1 else 0

/-- Defining piecewise formula of `jumpAtZeroRay`. -/
theorem jumpAtZeroRay_def (x : ℝ) :
    jumpAtZeroRay x = if x < 0 then ⊤ else if x = 0 then 1 else 0 := (rfl)

@[simp, grind =]
theorem jumpAtZeroRay_of_lt_zero {x : ℝ} (hx : x < 0) : jumpAtZeroRay x = ⊤ := by
  simp [jumpAtZeroRay_def, hx]

@[simp, grind =]
theorem jumpAtZeroRay_zero : jumpAtZeroRay 0 = 1 := by simp [jumpAtZeroRay_def]

@[simp, grind =]
theorem jumpAtZeroRay_of_pos {x : ℝ} (hx : 0 < x) : jumpAtZeroRay x = 0 := by
  simp [jumpAtZeroRay_def, hx.not_gt, hx.ne']

/-- `jumpAtZeroRay` is proper on `ℝ`. -/
theorem isProper_jumpAtZeroRay : IsProper jumpAtZeroRay := by
  refine isProper_iff.2 ⟨fun x ↦ ?_, 0, ?_⟩
  · rcases lt_trichotomy x 0 with hx | rfl | hx
    · simp [hx]
    · rw [jumpAtZeroRay_zero, ← EReal.coe_one]; exact EReal.coe_ne_bot 1
    · simp [hx]
  · rw [jumpAtZeroRay_zero, ← EReal.coe_one]; exact EReal.coe_ne_top 1

private lemma nonneg_of_jumpAtZeroRay_le {x r : ℝ} (h : jumpAtZeroRay x ≤ (r : EReal)) :
    0 ≤ x ∧ 0 ≤ r := by
  have hx : 0 ≤ x := by
    by_contra! hlt; rw [jumpAtZeroRay_of_lt_zero hlt] at h
    exact EReal.coe_ne_top r (top_le_iff.1 h)
  refine ⟨hx, ?_⟩
  rcases eq_or_lt_of_le hx with rfl | hpos
  · rw [jumpAtZeroRay_zero, ← EReal.coe_one, EReal.coe_le_coe_iff] at h; linarith
  · rwa [jumpAtZeroRay_of_pos hpos, ← EReal.coe_zero, EReal.coe_le_coe_iff] at h

/-- `jumpAtZeroRay` has convex real epigraph in `ℝ × ℝ`. -/
theorem convex_epigraph_jumpAtZeroRay :
    Convex ℝ {p : ℝ × ℝ | jumpAtZeroRay p.1 ≤ p.2} := by
  rintro ⟨x₁, r₁⟩ h₁ ⟨x₂, r₂⟩ h₂ a b ha hb hab
  simp only [mem_ofPred_eq] at h₁ h₂ ⊢
  obtain ⟨hx₁, hr₁⟩ := nonneg_of_jumpAtZeroRay_le h₁
  obtain ⟨hx₂, hr₂⟩ := nonneg_of_jumpAtZeroRay_le h₂
  simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
  rcases eq_or_lt_of_le (by positivity : 0 ≤ a * x₁ + b * x₂) with hcomb0 | hcomb_pos
  · rw [← hcomb0, jumpAtZeroRay_zero, ← EReal.coe_one, EReal.coe_le_coe_iff]
    have ha_r₁ : a ≤ a * r₁ := by
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · simp
      · obtain rfl : x₁ = 0 := by nlinarith
        rw [jumpAtZeroRay_zero, ← EReal.coe_one, EReal.coe_le_coe_iff] at h₁; nlinarith
    have hb_r₂ : b ≤ b * r₂ := by
      rcases eq_or_lt_of_le hb with rfl | hb_pos
      · simp
      · obtain rfl : x₂ = 0 := by nlinarith
        rw [jumpAtZeroRay_zero, ← EReal.coe_one, EReal.coe_le_coe_iff] at h₂; nlinarith
    linarith
  · rw [jumpAtZeroRay_of_pos hcomb_pos, ← EReal.coe_zero, EReal.coe_le_coe_iff]; positivity

/-- `jumpAtZeroRay` fails lower semicontinuity on `ℝ` (at `0`). -/
theorem not_lowerSemicontinuous_jumpAtZeroRay : ¬ LowerSemicontinuous jumpAtZeroRay := by
  intro hlsc
  have hcl := (lowerSemicontinuous_iff_isClosed_preimage.1 hlsc) ((2⁻¹ : ℝ) : EReal)
  have hmem : ∀ᶠ x : ℝ in 𝓝[>] 0, x ∈ jumpAtZeroRay ⁻¹' Iic ((2⁻¹ : ℝ) : EReal) :=
    eventually_nhdsWithin_of_forall fun x (hx : 0 < x) ↦ by
      simp only [mem_preimage, mem_Iic, jumpAtZeroRay_of_pos hx, ← EReal.coe_zero,
        EReal.coe_le_coe_iff]; norm_num
  have h0 := hcl.mem_of_tendsto (tendsto_id.mono_left nhdsWithin_le_nhds) hmem
  simp only [mem_preimage, mem_Iic, jumpAtZeroRay_zero, ← EReal.coe_one,
    EReal.coe_le_coe_iff] at h0
  norm_num at h0

private lemma biconjugate_strongDual_zero_eq_zero {h : ℝ → EReal}
    (hc0 : fenchelConjugate strongDualPairing h 0 = 0)
    (hge : ∀ ℓ : StrongDual ℝ ℝ, 0 ≤ fenchelConjugate strongDualPairing h ℓ) :
    fenchelConjugate strongDualPairing (fenchelConjugate strongDualPairing h) 0 = 0 := by
  refine le_antisymm (fenchelConjugate_le strongDualPairing fun ℓ ↦ ?_) ?_
  · rw [strongDualPairing_apply, zero_apply, EReal.coe_zero, zero_sub]
    exact neg_nonpos_of_nonneg (hge ℓ)
  · simpa [strongDualPairing_apply, hc0] using
      sub_le_fenchelConjugate strongDualPairing (fenchelConjugate strongDualPairing h) 0 0

/-- **Sharpness of lower semicontinuity on `ℝ`**: `erealIndicator (Iic 0)` is proper, convex, and
lower semicontinuous, while `jumpAtZeroRay` is proper and convex without lower semicontinuity, and
at `0 : StrongDual ℝ (StrongDual ℝ ℝ)` the biconjugate of their pointwise maximum equals `1`,
strictly exceeding `0 = (erealIndicator (Iic 0))⋆⋆(0) ⊔ jumpAtZeroRay⋆⋆(0)`. -/
theorem fenchelBiconjugate_sup_jumpAtZeroRay_gt :
    fenchelConjugate strongDualPairing
        (fenchelConjugate strongDualPairing (erealIndicator (Iic (0 : ℝ)))) 0 ⊔
      fenchelConjugate strongDualPairing
        (fenchelConjugate strongDualPairing jumpAtZeroRay) 0 <
    fenchelConjugate strongDualPairing
        (fenchelConjugate strongDualPairing
          (erealIndicator (Iic (0 : ℝ)) ⊔ jumpAtZeroRay)) 0 := by
  have hb₁ : fenchelConjugate strongDualPairing
      (fenchelConjugate strongDualPairing (erealIndicator (Iic (0 : ℝ)))) 0 = 0 := by
    refine biconjugate_strongDual_zero_eq_zero (le_antisymm
      (fenchelConjugate_le strongDualPairing fun x ↦ ?_) ?_) fun ℓ ↦ ?_
    · by_cases hx : x ∈ Iic (0 : ℝ) <;> simp [hx, strongDualPairing_apply]
    · simpa [strongDualPairing_apply] using
        sub_le_fenchelConjugate strongDualPairing (erealIndicator (Iic (0 : ℝ))) 0 0
    · simpa [strongDualPairing_apply] using
        sub_le_fenchelConjugate strongDualPairing (erealIndicator (Iic (0 : ℝ))) 0 ℓ
  have hb₂ : fenchelConjugate strongDualPairing
      (fenchelConjugate strongDualPairing jumpAtZeroRay) 0 = 0 := by
    refine biconjugate_strongDual_zero_eq_zero (le_antisymm
      (fenchelConjugate_le strongDualPairing fun x ↦ ?_) ?_) fun ℓ ↦ ?_
    · rcases lt_trichotomy x 0 with hx | rfl | hx
      · simp [hx]
      · rw [strongDualPairing_apply, zero_apply, jumpAtZeroRay_zero, ← EReal.coe_one,
          ← EReal.coe_sub, EReal.coe_nonpos]; norm_num
      · simp [hx, strongDualPairing_apply]
    · simpa [strongDualPairing_apply] using
        sub_le_fenchelConjugate strongDualPairing jumpAtZeroRay 1 0
    · refine EReal.ge_of_forall_gt_iff_ge.1 fun t ht ↦ ?_
      have ht_neg : t < 0 := EReal.coe_lt_coe_iff.1 (by simpa using ht)
      set δ := (-t) / (|ℓ 1| + 1)
      have hδ : 0 < δ := div_pos (neg_pos.2 ht_neg) (by positivity)
      refine le_trans ?_ (sub_le_fenchelConjugate strongDualPairing jumpAtZeroRay δ ℓ)
      rw [jumpAtZeroRay_of_pos hδ, sub_zero, strongDualPairing_apply,
        show ℓ δ = δ * ℓ 1 by rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one],
        EReal.coe_le_coe_iff]
      have h3 : δ * (|ℓ 1| + 1) = -t := div_mul_cancel₀ _ (by positivity)
      nlinarith [neg_abs_le (ℓ 1)]
  have hbsup : fenchelConjugate strongDualPairing
      (fenchelConjugate strongDualPairing
        (erealIndicator (Iic (0 : ℝ)) ⊔ jumpAtZeroRay)) 0 = 1 := by
    have h01 : (0 : EReal) ⊔ 1 = ((1 : ℝ) : EReal) :=
      (sup_eq_right.2 zero_le_one).trans EReal.coe_one.symm
    have hconj (ℓ : StrongDual ℝ ℝ) :
        fenchelConjugate strongDualPairing
          (erealIndicator (Iic (0 : ℝ)) ⊔ jumpAtZeroRay) ℓ = ((-1 : ℝ) : EReal) := by
      refine le_antisymm (fenchelConjugate_le strongDualPairing fun x ↦ ?_) ?_
      · rcases lt_trichotomy x 0 with hx | rfl | hx
        · simp [Pi.sup_apply, hx]
        · rw [Pi.sup_apply, erealIndicator_of_mem (le_rfl : (0 : ℝ) ∈ Iic 0), jumpAtZeroRay_zero,
            h01, strongDualPairing_apply, map_zero, ← EReal.coe_sub, EReal.coe_le_coe_iff]
          norm_num
        · simp [Pi.sup_apply, hx]
      · have hle := sub_le_fenchelConjugate strongDualPairing
          (erealIndicator (Iic (0 : ℝ)) ⊔ jumpAtZeroRay) 0 ℓ
        rwa [Pi.sup_apply, erealIndicator_of_mem (le_rfl : (0 : ℝ) ∈ Iic 0), jumpAtZeroRay_zero,
          h01, strongDualPairing_apply, map_zero, ← EReal.coe_sub, zero_sub] at hle
    rw [fenchelConjugate_apply]
    simp [hconj, strongDualPairing_apply, ← EReal.coe_neg, ← EReal.coe_one]
  rw [hb₁, hb₂, hbsup, sup_idem]
  exact zero_lt_one

/-- **Sharpness of continuity and domain overlap on `ℝ`**: for any `a < b`, the disjoint closed
half-ray indicators `erealIndicator (Iic a)` and `erealIndicator (Ici b)` are both proper, lower
semicontinuous, and have convex real epigraphs, yet their pointwise maximum is identically `⊤` and
therefore not proper. -/
theorem not_isProper_sup_erealIndicator_disjoint_rays {a b : ℝ} (hab : a < b) :
    IsProper (erealIndicator (Iic a)) ∧
      Convex ℝ {p : ℝ × ℝ | erealIndicator (Iic a) p.1 ≤ p.2} ∧
      LowerSemicontinuous (erealIndicator (Iic a)) ∧
      IsProper (erealIndicator (Ici b)) ∧
      Convex ℝ {p : ℝ × ℝ | erealIndicator (Ici b) p.1 ≤ p.2} ∧
      LowerSemicontinuous (erealIndicator (Ici b)) ∧
      ¬ IsProper (erealIndicator (Iic a) ⊔ erealIndicator (Ici b)) := by
  refine ⟨isProper_erealIndicator_iff.2 ⟨a, le_rfl⟩,
    convex_epigraph_erealIndicator_iff.2 (convex_Iic a),
    lowerSemicontinuous_erealIndicator_iff.2 isClosed_Iic,
    isProper_erealIndicator_iff.2 ⟨b, le_rfl⟩,
    convex_epigraph_erealIndicator_iff.2 (convex_Ici b),
    lowerSemicontinuous_erealIndicator_iff.2 isClosed_Ici, ?_⟩
  rw [isProper_iff]; push Not; intro _ x; rw [Pi.sup_apply]
  by_cases hxa : x ∈ Iic a
  · have hxb : x ∉ Ici b := not_le.2 ((mem_Iic.1 hxa).trans_lt hab)
    rw [erealIndicator_of_notMem hxb, sup_top_eq]
  · rw [erealIndicator_of_notMem hxa, top_sup_eq]

end SharpnessCounterexamples

end Convex

end
end
