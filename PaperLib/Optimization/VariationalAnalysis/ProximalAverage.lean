module

public import PaperLib.Optimization.VariationalAnalysis.ProximalCalculus

import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Topology.Baire.CompleteMetrizable
import TauCeti.Analysis.Convex.Differentiability
import TauCeti.Analysis.Convex.EffectiveDomain.Basic
import TauCeti.Analysis.Convex.FenchelMoreau
import TauCeti.Data.EReal.Quantale

/-!
# The Class $\Gamma_0(H)$ and the Weighted Proximal Average

Hilbert-space theory of the class $\Gamma_0(H)$ of proper, convex, lower-semicontinuous
extended-real functionals, the quadratic potential $q(x) = \frac{1}{2}\|x\|^2$, and the weighted
proximal average $p_\mu(\mathbf{f}, w)$ with its Fenchel–Moreau conjugate duality, Moreau envelope
and proximal mapping identities, variational attainment, and exact effective domain formula.
Coercivity, supercoercivity, and Legendre functions are developed separately in
`PaperLib.Optimization.VariationalAnalysis.LegendreCoercivity`.

## Main declarations

- `InGamma0`, `halfNormSq`, `inGamma0_halfNormSq`, `fenchelConjugate_coe_mul_halfNormSq`,
  `InGamma0.fenchelConjugate`, `InGamma0.biconjugate_eq`,
  `InGamma0.mem_subdifferential_fenchelConjugate_iff`.
- `proximalAverage`, `inGamma0_proximalAverage`, `fenchelConjugate_proximalAverage`,
  `moreauYosida_proximalAverage`, `toReal_moreauYosida_proximalAverage`,
  `proximalOp_proximalAverage`, `proximalAverage_eq_inv_mul_one`,
  `proximalAverage_self_fenchelConjugate`, `proximalAverage_const`,
  `exists_attained_proximalAverage`, `proximalAverage_eq_iInf`, `effDom_proximalAverage`,
  `nonempty_interior_effDom_proximalAverage`, `effDom_proximalAverage_eq_univ`.
-/

@[expose] public section

open Bornology Filter Set Topology
open TauCeti (fenchelConjugate moreauYosida subdifferential)
open scoped ENNReal NNReal InnerProductSpace

namespace VariationalAnalysis

/-! ### Private `EReal` helpers -/

private lemma coe_mul_ne_bot {c : ℝ} (hc : 0 ≤ c) {z : EReal} (hz : z ≠ ⊥) :
    (c : EReal) * z ≠ ⊥ := by
  induction z with
  | bot => exact absurd rfl hz | coe _ => rw [← EReal.coe_mul]; exact EReal.coe_ne_bot _
  | top => rcases eq_or_lt_of_le hc with rfl | h
           · simp
           · rw [EReal.coe_mul_top_of_pos h]; exact top_ne_bot

private lemma coe_mul_ne_top {c : ℝ} (hc : 0 ≤ c) {z : EReal} (hz : z ≠ ⊤) :
    (c : EReal) * z ≠ ⊤ := by
  induction z with
  | top => exact absurd rfl hz | coe _ => rw [← EReal.coe_mul]; exact EReal.coe_ne_top _
  | bot => rcases eq_or_lt_of_le hc with rfl | h
           · simp
           · rw [EReal.coe_mul_bot_of_pos h]; exact bot_ne_top

private lemma sum_ereal_ne_bot {ι : Type*} (s : Finset ι) (a : ι → EReal)
    (ha : ∀ i ∈ s, a i ≠ ⊥) : (∑ i ∈ s, a i) ≠ ⊥ :=
  Finset.sum_induction a (· ≠ ⊥) (fun _ _ h₁ h₂ ↦ EReal.add_ne_bot_iff.2 ⟨h₁, h₂⟩) (by simp) ha

private lemma sum_ereal_ne_top {ι : Type*} (s : Finset ι) (a : ι → EReal)
    (ha : ∀ i ∈ s, a i ≠ ⊤) : (∑ i ∈ s, a i) ≠ ⊤ :=
  Finset.sum_induction a (· ≠ ⊤) (fun _ _ h₁ h₂ ↦ EReal.add_ne_top h₁ h₂) (by simp) ha

private lemma sum_wmul_eq_coe {ι : Type*} (s : Finset ι) (w : ι → ℝ) (a : ι → EReal)
    (hfin : ∀ i ∈ s, w i = 0 ∨ (a i ≠ ⊥ ∧ a i ≠ ⊤)) :
    (∑ i ∈ s, (w i : EReal) * a i) = ((∑ i ∈ s, w i * (a i).toReal : ℝ) : EReal) := by
  have hcoe (t : Finset ι) (b : ι → ℝ) : (∑ i ∈ t, (b i : EReal)) = ((∑ i ∈ t, b i : ℝ) : EReal) :=
    by induction t using Finset.cons_induction with
    | empty => simp | cons _ _ _ ih => rw [Finset.sum_cons, Finset.sum_cons, ih, ← EReal.coe_add]
  rw [← hcoe]; refine Finset.sum_congr rfl fun i hi ↦ ?_
  rcases hfin i hi with hwi | ⟨hb, ht⟩
  · simp [hwi]
  · set r : ℝ := (a i).toReal; rw [(EReal.coe_toReal ht hb).symm, ← EReal.coe_mul]

private lemma sum_wmul_eq_top_of_mem {ι : Type*} {s : Finset ι} {w : ι → ℝ} {a : ι → EReal}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hbot : ∀ i ∈ s, a i ≠ ⊥) {i₀ : ι} (hi₀ : i₀ ∈ s)
    (hwi₀ : 0 < w i₀) (htop : a i₀ = ⊤) : (∑ i ∈ s, (w i : EReal) * a i) = ⊤ := by
  classical
  rw [← Finset.add_sum_erase s _ hi₀, htop, EReal.coe_mul_top_of_pos hwi₀]
  exact EReal.top_add_of_ne_bot (sum_ereal_ne_bot _ _ fun i hi ↦
    coe_mul_ne_bot (hw i (Finset.mem_of_mem_erase hi)) (hbot i (Finset.mem_of_mem_erase hi)))

private lemma lsc_add_of_ne_bot {E : Type*} [TopologicalSpace E] {f g : E → EReal}
    (hf : LowerSemicontinuous f) (hg : LowerSemicontinuous g)
    (hfb : ∀ x, f x ≠ ⊥) (hgb : ∀ x, g x ≠ ⊥) : LowerSemicontinuous (fun x ↦ f x + g x) :=
  hf.add' hg fun x ↦ EReal.continuousAt_add (.inr (hgb x)) (.inl (hfb x))

private lemma coe_sub_sub_coe (a : EReal) (r s : ℝ) :
    ((r - s : ℝ) : EReal) - a = ((r : EReal) - a) - (s : EReal) := by
  induction a with
  | bot => simp [sub_eq_add_neg] | top => simp
  | coe _ => simp only [← EReal.coe_sub, EReal.coe_eq_coe_iff]; ring

private lemma coe_add_sub_eq_sub_sub_coe (a : EReal) (r s : ℝ) :
    ((r + s : ℝ) : EReal) - a = (r : EReal) - (a - (s : EReal)) := by
  induction a with
  | bot => simp [sub_eq_add_neg] | top => simp
  | coe _ => simp only [← EReal.coe_sub, EReal.coe_eq_coe_iff]; ring

private lemma iSup_sub {ι : Type*} (f : ι → EReal) (a : EReal) :
    (⨆ i, (f i - a)) = (⨆ i, f i) - a := by
  simp_rw [sub_eq_add_neg]; exact (AddQuantale.iSup_add_distrib (f := f) (x := -a)).symm

private lemma coe_mul_sub_of_pos {c : ℝ} (hc : 0 < c) (r : ℝ) (a : EReal) :
    ((c * r : ℝ) : EReal) - (c : EReal) * a = (c : EReal) * ((r : EReal) - a) := by
  induction a with
  | bot => rw [EReal.coe_mul_bot_of_pos hc, EReal.coe_sub_bot, EReal.coe_sub_bot,
      EReal.coe_mul_top_of_pos hc]
  | top => rw [EReal.coe_mul_top_of_pos hc, EReal.sub_top, EReal.sub_top,
      EReal.coe_mul_bot_of_pos hc]
  | coe _ => simp only [← EReal.coe_mul, ← EReal.coe_sub, EReal.coe_eq_coe_iff]; ring

private lemma coe_mul_iSup_of_pos {ι : Type*} {c : ℝ} (hc : 0 < c) (g : ι → EReal) :
    (c : EReal) * (⨆ i, g i) = ⨆ i, ((c : EReal) * g i) := by
  refine le_antisymm ?_ (iSup_le fun i ↦ mul_le_mul_of_nonneg_left (le_iSup g i)
    (EReal.coe_nonneg.2 hc.le))
  have h1 : (⨆ i, g i) ≤ ((c⁻¹ : ℝ) : EReal) * (⨆ i, ((c : EReal) * g i)) := iSup_le fun i ↦ by
    rw [← EReal.coe_mul_le_coe_mul_iff hc, ← mul_assoc, ← EReal.coe_mul,
      mul_inv_cancel₀ hc.ne', EReal.coe_one, one_mul]; exact le_iSup (fun j ↦ (c : EReal) * g j) i
  have h2 := mul_le_mul_of_nonneg_left h1 (EReal.coe_nonneg.2 hc.le)
  rwa [← mul_assoc, ← EReal.coe_mul, mul_inv_cancel₀ hc.ne', EReal.coe_one, one_mul] at h2

/-! ### The class $\Gamma_0$ and the quadratic potential $q(x) = \frac{1}{2}\|x\|^2$ -/

section Gamma0AndQuadratic

/-- The class $\Gamma_0(E)$ of proper, lower-semicontinuous, extended-real functions with convex
real epigraph $\{(x, r) \in E \times \mathbb{R} \mid f(x) \le r\}$. -/
def InGamma0 {E : Type*} [AddCommMonoid E] [SMul ℝ E] [TopologicalSpace E] (f : E → EReal) : Prop :=
  IsProperPotential f ∧ LowerSemicontinuous f ∧ Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)}

section InGamma0API
variable {E : Type*} [AddCommMonoid E] [SMul ℝ E] [TopologicalSpace E] {f : E → EReal}

theorem inGamma0_def (f : E → EReal) : InGamma0 f = (IsProperPotential f ∧ LowerSemicontinuous f ∧
    Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)}) := rfl

@[grind =] theorem inGamma0_iff : InGamma0 f ↔ IsProperPotential f ∧ LowerSemicontinuous f ∧
    Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)} := Iff.rfl

theorem InGamma0.isProperPotential (hf : InGamma0 f) : IsProperPotential f := hf.1

theorem InGamma0.lowerSemicontinuous (hf : InGamma0 f) : LowerSemicontinuous f := hf.2.1

theorem InGamma0.convex_epigraph (hf : InGamma0 f) :
    Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)} := hf.2.2

theorem InGamma0.ne_bot (hf : InGamma0 f) (x : E) : f x ≠ ⊥ := hf.1.ne_bot x

theorem InGamma0.exists_ne_top (hf : InGamma0 f) : ∃ x₀ : E, f x₀ ≠ ⊤ := hf.1.exists_ne_top

/-- A characteristic indicator $\delta_C$ belongs to $\Gamma_0(E)$ iff $C$ is nonempty, closed, and
convex. -/
theorem inGamma0_charIndicator_iff {C : Set E} :
    InGamma0 (charIndicator C) ↔ C.Nonempty ∧ IsClosed C ∧ Convex ℝ C := by
  rw [inGamma0_iff, isProperPotential_iff, lowerSemicontinuous_charIndicator_iff,
    convex_epigraph_charIndicator_iff]
  exact ⟨fun ⟨⟨_, x₀, hx₀⟩, hcl, hconv⟩ ↦ ⟨⟨x₀, by by_contra h; exact hx₀ (by simp [h])⟩,
    hcl, hconv⟩, fun ⟨⟨x₀, hx₀⟩, hcl, hconv⟩ ↦ ⟨⟨charIndicator_ne_bot C, x₀, by simp [hx₀]⟩,
    hcl, hconv⟩⟩

/-- Positive scalar multiplication preserves $\Gamma_0(E)$. -/
theorem InGamma0.smul_pos (hf : InGamma0 f) {c : ℝ} (hc : 0 < c) :
    InGamma0 (fun x ↦ (c : EReal) * f x) := by
  refine ⟨⟨fun x ↦ coe_mul_ne_bot hc.le (hf.ne_bot x),
    let ⟨x₀, hx₀⟩ := hf.exists_ne_top; ⟨x₀, coe_mul_ne_top hc.le hx₀⟩⟩, ?_,
    (TauCeti.convex_epigraph_coe_mul_iff hc f).2 hf.convex_epigraph⟩
  rw [lowerSemicontinuous_iff_isClosed_preimage]; intro a
  rcases eq_or_ne a ⊤ with rfl | ht; · convert isClosed_univ using 1; ext x; simp
  rcases eq_or_ne a ⊥ with rfl | hb
  · convert isClosed_empty using 1; ext x
    simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_le]
    exact bot_lt_iff_ne_bot.2 (coe_mul_ne_bot hc.le (hf.ne_bot x))
  · set r : ℝ := a.toReal; have ha : a = (r : EReal) := (EReal.coe_toReal ht hb).symm
    convert (lowerSemicontinuous_iff_isClosed_preimage.1 hf.lowerSemicontinuous)
      ((c⁻¹ * r : ℝ) : EReal) using 1
    ext x; simp only [mem_preimage, mem_Iic, ha]
    rw [show (r : EReal) = (c : EReal) * ((c⁻¹ * r : ℝ) : EReal) by
      rw [← EReal.coe_mul, mul_inv_cancel_left₀ hc.ne'], EReal.coe_mul_le_coe_mul_iff hc]

/-- Adding a real constant preserves $\Gamma_0(E)$. -/
theorem InGamma0.add_const (hf : InGamma0 f) (r : ℝ) : InGamma0 (fun x ↦ f x + (r : EReal)) := by
  refine ⟨⟨fun x ↦ EReal.add_ne_bot_iff.2 ⟨hf.ne_bot x, EReal.coe_ne_bot r⟩,
    let ⟨x₀, hx₀⟩ := hf.exists_ne_top; ⟨x₀, EReal.add_ne_top hx₀ (EReal.coe_ne_top r)⟩⟩,
    lsc_add_of_ne_bot hf.lowerSemicontinuous continuous_const.lowerSemicontinuous
      hf.ne_bot (fun _ ↦ EReal.coe_ne_bot r), fun ⟨x₁, t₁⟩ h₁ ⟨x₂, t₂⟩ h₂ a b ha hb hab ↦ ?_⟩
  simp only [mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at h₁ h₂ ⊢
  rw [← EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot r)) (.inl (EReal.coe_ne_top r)),
    ← EReal.coe_sub] at h₁ h₂ ⊢
  have hc := hf.convex_epigraph (x := (x₁, t₁ - r)) (y := (x₂, t₂ - r)) h₁ h₂ ha hb hab
  simp only [mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hc
  rwa [show a * (t₁ - r) + b * (t₂ - r) = a * t₁ + b * t₂ - r by linear_combination -r * hab] at hc

/-- Pointwise sum of two $\Gamma_0(E)$ functions with intersecting effective domains is in
$\Gamma_0(E)$. -/
theorem InGamma0.add_of_exists_ne_top {g : E → EReal} (hf : InGamma0 f) (hg : InGamma0 g)
    (hdom : ∃ x₀ : E, f x₀ ≠ ⊤ ∧ g x₀ ≠ ⊤) : InGamma0 (fun x ↦ f x + g x) := by
  refine ⟨⟨fun x ↦ EReal.add_ne_bot_iff.2 ⟨hf.ne_bot x, hg.ne_bot x⟩,
    let ⟨x₀, h₁, h₂⟩ := hdom; ⟨x₀, EReal.add_ne_top h₁ h₂⟩⟩,
    lsc_add_of_ne_bot hf.lowerSemicontinuous hg.lowerSemicontinuous hf.ne_bot hg.ne_bot,
    fun ⟨x₁, t₁⟩ h₁ ⟨x₂, t₂⟩ h₂ a b ha hb hab ↦ ?_⟩
  simp only [mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at h₁ h₂ ⊢
  have hfin {z : E} {t : ℝ} (h : f z + g z ≤ (t : EReal)) :
      f z ≠ ⊤ ∧ g z ≠ ⊤ ∧ (f z).toReal + (g z).toReal ≤ t := by
    have hf' : f z ≠ ⊤ := fun ht ↦ EReal.coe_ne_top t
      (top_le_iff.1 (by rwa [ht, EReal.top_add_of_ne_bot (hg.ne_bot z)] at h))
    have hg' : g z ≠ ⊤ := fun ht ↦ EReal.coe_ne_top t
      (top_le_iff.1 (by rwa [ht, EReal.add_top_of_ne_bot (hf.ne_bot z)] at h))
    exact ⟨hf', hg', by rwa [← EReal.coe_toReal hf' (hf.ne_bot z),
      ← EReal.coe_toReal hg' (hg.ne_bot z), ← EReal.coe_add, EReal.coe_le_coe_iff] at h⟩
  obtain ⟨hf₁, hg₁, hr₁⟩ := hfin h₁; obtain ⟨hf₂, hg₂, hr₂⟩ := hfin h₂
  refine (add_le_add (TauCeti.le_coe_of_convex_epigraph hf.convex_epigraph hf₁ hf₂ ha hb hab)
    (TauCeti.le_coe_of_convex_epigraph hg.convex_epigraph hg₁ hg₂ ha hb hab)).trans ?_
  rw [← EReal.coe_add, EReal.coe_le_coe_iff]
  nlinarith [mul_le_mul_of_nonneg_left hr₁ ha, mul_le_mul_of_nonneg_left hr₂ hb]
end InGamma0API

/-- The quadratic potential $q(x) = \frac{1}{2}\|x\|^2$ taking values in $\overline{\mathbb{R}}$. -/
noncomputable def halfNormSq {E : Type*} [Norm E] (x : E) : EReal :=
  (((2 : ℝ)⁻¹ * ‖x‖ ^ 2 : ℝ) : EReal)

theorem halfNormSq_def {E : Type*} [Norm E] (x : E) :
    halfNormSq x = (((2 : ℝ)⁻¹ * ‖x‖ ^ 2 : ℝ) : EReal) := rfl

@[grind =] theorem halfNormSq_apply {E : Type*} [Norm E] (x : E) :
    halfNormSq x = (((2 : ℝ)⁻¹ * ‖x‖ ^ 2 : ℝ) : EReal) := rfl

@[simp] theorem halfNormSq_ne_bot {E : Type*} [Norm E] (x : E) : halfNormSq x ≠ ⊥ :=
  EReal.coe_ne_bot _

@[simp] theorem halfNormSq_ne_top {E : Type*} [Norm E] (x : E) : halfNormSq x ≠ ⊤ :=
  EReal.coe_ne_top _

theorem halfNormSq_nonneg {E : Type*} [SeminormedAddCommGroup E] (x : E) : 0 ≤ halfNormSq x :=
  EReal.coe_nonneg.2 (by positivity)

@[simp] theorem toReal_halfNormSq {E : Type*} [Norm E] (x : E) :
    (halfNormSq x).toReal = (2 : ℝ)⁻¹ * ‖x‖ ^ 2 := rfl

@[simp] theorem halfNormSq_zero {E : Type*} [SeminormedAddCommGroup E] :
    halfNormSq (0 : E) = 0 := by simp [halfNormSq_apply]

@[simp] theorem halfNormSq_neg {E : Type*} [SeminormedAddCommGroup E] (x : E) :
    halfNormSq (-x) = halfNormSq x := by simp [halfNormSq_apply]

section SeminormedGamma0
variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {f : E → EReal}

/-- The quadratic potential $q(x) = \frac{1}{2}\|x\|^2$ belongs to $\Gamma_0(E)$. -/
theorem inGamma0_halfNormSq : InGamma0 (halfNormSq : E → EReal) := by
  refine ⟨⟨halfNormSq_ne_bot, 0, halfNormSq_ne_top 0⟩, (continuous_coe_real_ereal.comp
    (continuous_const.mul (continuous_norm.pow 2))).lowerSemicontinuous, ?_⟩
  have hconv : ConvexOn ℝ Set.univ (fun z : E ↦ (2 : ℝ)⁻¹ * ‖z‖ ^ 2) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩; simp only [smul_eq_mul]
    have htri : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ := (norm_add_le _ _).trans_eq <| by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    have h1 := pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hd : a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - (a * ‖x‖ + b * ‖y‖) ^ 2 = a * b * (‖x‖ - ‖y‖) ^ 2 := by
      linear_combination (a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2) * hab.symm
    nlinarith [sq_nonneg (‖x‖ - ‖y‖), mul_nonneg ha hb]
  convert hconv.convex_epigraph using 1; ext ⟨z, r⟩
  simp only [mem_ofPred_eq, halfNormSq_apply, EReal.coe_le_coe_iff, mem_univ, true_and]

/-- Adding a nonnegative multiple of $q$ preserves $\Gamma_0(E)$. -/
theorem InGamma0.add_coe_mul_halfNormSq (hf : InGamma0 f) {c : ℝ} (hc : 0 ≤ c) :
    InGamma0 (fun x ↦ f x + (c : EReal) * halfNormSq x) := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos; · simpa using hf
  obtain ⟨x₀, hx₀⟩ := hf.exists_ne_top
  exact hf.add_of_exists_ne_top (inGamma0_halfNormSq.smul_pos hc_pos)
    ⟨x₀, hx₀, coe_mul_ne_top hc (halfNormSq_ne_top x₀)⟩

/-- Adding `halfNormSq` preserves $\Gamma_0(E)$. -/
theorem InGamma0.add_halfNormSq (hf : InGamma0 f) : InGamma0 (fun x ↦ f x + halfNormSq x) := by
  simpa using hf.add_coe_mul_halfNormSq zero_le_one

/-- Translating the argument $x \mapsto f(x - x_0)$ preserves $\Gamma_0(E)$. -/
theorem InGamma0.comp_sub (hf : InGamma0 f) (x₀ : E) : InGamma0 (fun x ↦ f (x - x₀)) := by
  refine ⟨⟨fun x ↦ hf.ne_bot (x - x₀),
    let ⟨z₀, hz₀⟩ := hf.exists_ne_top; ⟨z₀ + x₀, by simpa using hz₀⟩⟩,
    hf.lowerSemicontinuous.comp (continuous_id.sub continuous_const),
    fun ⟨x₁, t₁⟩ h₁ ⟨x₂, t₂⟩ h₂ a b ha hb hab ↦ ?_⟩
  simp only [mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at h₁ h₂ ⊢
  have hc := hf.convex_epigraph (x := (x₁ - x₀, t₁)) (y := (x₂ - x₀, t₂)) h₁ h₂ ha hb hab
  simp only [mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hc
  rwa [show a • (x₁ - x₀) + b • (x₂ - x₀) = a • x₁ + b • x₂ - x₀ by
    rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul]] at hc
end SeminormedGamma0

/-- Adding a continuous affine tilt $x \mapsto \langle x, y \rangle + c$ preserves $\Gamma_0(H)$. -/
theorem InGamma0.add_affine {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f : H → EReal} (hf : InGamma0 f) (y : H) (c : ℝ) :
    InGamma0 (fun x ↦ f x + ((⟪x, y⟫_ℝ + c : ℝ) : EReal)) :=
  ⟨⟨fun x ↦ EReal.add_ne_bot_iff.2 ⟨hf.ne_bot x, EReal.coe_ne_bot _⟩,
    let ⟨x₀, hx₀⟩ := hf.exists_ne_top; ⟨x₀, EReal.add_ne_top hx₀ (EReal.coe_ne_top _)⟩⟩,
    lsc_add_of_ne_bot hf.lowerSemicontinuous (continuous_coe_real_ereal.comp
      ((continuous_id.inner continuous_const).add continuous_const)).lowerSemicontinuous
      hf.ne_bot (fun _ ↦ EReal.coe_ne_bot _),
    (TauCeti.convex_epigraph_add_affine_iff (innerₗ H) y c).2 hf.convex_epigraph⟩

/-- On any real inner product space, $(c \cdot q)^\star = c^{-1} q$ for $c > 0$. -/
theorem fenchelConjugate_coe_mul_halfNormSq {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℝ H] {c : ℝ} (hc : 0 < c) :
    fenchelConjugate (innerₗ H) (fun x ↦ (c : EReal) * halfNormSq x) =
      fun y ↦ ((c⁻¹ : ℝ) : EReal) * halfNormSq y := by
  ext y; refine le_antisymm (TauCeti.fenchelConjugate_le (innerₗ H) fun x ↦ ?_) ?_
  · rw [innerₗ_apply_apply, halfNormSq_apply, halfNormSq_apply, ← EReal.coe_mul, ← EReal.coe_mul,
      ← EReal.coe_sub, EReal.coe_le_coe_iff]
    have hsq : 0 ≤ ‖c • x - y‖ ^ 2 / (2 * c) := by positivity
    rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hc.le, mul_pow,
      real_inner_smul_left] at hsq
    have : (c ^ 2 * ‖x‖ ^ 2 - 2 * (c * ⟪x, y⟫_ℝ) + ‖y‖ ^ 2) / (2 * c) =
        c⁻¹ * ((2 : ℝ)⁻¹ * ‖y‖ ^ 2) - (⟪x, y⟫_ℝ - c * ((2 : ℝ)⁻¹ * ‖x‖ ^ 2)) := by
      field_simp [hc.ne']; ring
    linarith
  · refine le_trans ?_ (TauCeti.sub_le_fenchelConjugate (innerₗ H)
      (fun x ↦ (c : EReal) * halfNormSq x) (c⁻¹ • y) y)
    rw [innerₗ_apply_apply, real_inner_smul_left, real_inner_self_eq_norm_sq, halfNormSq_apply,
      halfNormSq_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hc.le), mul_pow,
      ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    field_simp [hc.ne']; ring_nf; rfl

/-- Self-conjugacy of the quadratic potential: $q^\star = q$. -/
@[simp] theorem fenchelConjugate_halfNormSq {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℝ H] : fenchelConjugate (innerₗ H) (halfNormSq : H → EReal) = halfNormSq :=
  by simpa only [EReal.coe_one, inv_one, one_mul] using
    fenchelConjugate_coe_mul_halfNormSq (H := H) zero_lt_one

/-- Subdifferential of the quadratic potential: $\partial q(x) = \{x\}$. -/
@[simp] theorem subdifferential_halfNormSq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (x : H) : subdifferential (innerₗ H) (halfNormSq : H → EReal) x = {x} :=
  by
  ext y; rw [TauCeti.mem_subdifferential_iff_add_fenchelConjugate_eq, fenchelConjugate_halfNormSq,
    innerₗ_apply_apply, halfNormSq_apply, halfNormSq_apply, ← EReal.coe_add, EReal.coe_eq_coe_iff,
    mem_singleton_iff]
  have hid : (2 : ℝ)⁻¹ * ‖x‖ ^ 2 + (2 : ℝ)⁻¹ * ‖y‖ ^ 2 - ⟪x, y⟫_ℝ = (2 : ℝ)⁻¹ * ‖x - y‖ ^ 2 := by
    rw [norm_sub_sq_real]; ring
  exact ⟨fun h ↦ (sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 (by linarith)))).symm,
    fun h ↦ by subst h; rw [sub_self, norm_zero] at hid; linarith⟩

section HilbertGamma0
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {f : H → EReal}

/-- On a Hilbert space, the Legendre–Fenchel conjugate maps $\Gamma_0(H)$ into $\Gamma_0(H)$. -/
theorem InGamma0.fenchelConjugate (hf : InGamma0 f) :
    InGamma0 (TauCeti.fenchelConjugate (innerₗ H) f) :=
  ⟨isProperPotential_fenchelConjugate_innerₗ hf.isProperPotential hf.convex_epigraph
    hf.lowerSemicontinuous, TauCeti.lowerSemicontinuous_fenchelConjugate_innerₗ f,
    TauCeti.convex_epigraph_fenchelConjugate (innerₗ H) f⟩

/-- Fenchel–Moreau biconjugation for $f \in \Gamma_0(H)$: $f^{\star\star} = f$. -/
theorem InGamma0.biconjugate_eq (hf : InGamma0 f) :
    TauCeti.fenchelConjugate (innerₗ H) (TauCeti.fenchelConjugate (innerₗ H) f) = f :=
  TauCeti.fenchelConjugate_innerₗ_fenchelConjugate_innerₗ hf.convex_epigraph
    hf.lowerSemicontinuous hf.ne_bot

/-- Conjugate-subgradient reciprocity for $f \in \Gamma_0(H)$:
$x \in \partial f^\star(y) \iff y \in \partial f(x)$. -/
theorem InGamma0.mem_subdifferential_fenchelConjugate_iff (hf : InGamma0 f) {x y : H} :
    x ∈ subdifferential (innerₗ H) (TauCeti.fenchelConjugate (innerₗ H) f) y ↔
      y ∈ subdifferential (innerₗ H) f x := by
  simpa only [flip_innerₗ] using TauCeti.mem_subdifferential_fenchelConjugate_iff (innerₗ H)
    (y := y) (by simpa only [flip_innerₗ] using congrFun hf.biconjugate_eq x)
end HilbertGamma0

/-- Non-vacuity witness for `InGamma0`. -/
theorem exists_nontrivial_inGamma0 (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] : ∃ (f : E → EReal) (a b : E), a ≠ b ∧ f a ≠ f b ∧ InGamma0 f := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  refine ⟨halfNormSq, 0, v, hv.symm, ?_, inGamma0_halfNormSq⟩
  rw [halfNormSq_zero, halfNormSq_apply, ← EReal.coe_zero, ne_eq, EReal.coe_eq_coe_iff]
  exact (show (0 : ℝ) < (2 : ℝ)⁻¹ * ‖v‖ ^ 2 by have := norm_pos_iff.2 hv; positivity).ne

/-- Non-tautology witness for `InGamma0`. -/
theorem exists_nontrivial_not_inGamma0 (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] : ∃ (f : E → EReal) (a b : E), a ≠ b ∧ f a ≠ f b ∧ ¬ InGamma0 f :=
  let ⟨f, a, b, hab, hfab, hnot⟩ := exists_nontrivial_not_isProperPotential E
  ⟨f, a, b, hab, hfab, fun h ↦ hnot h.isProperPotential⟩
end Gamma0AndQuadratic

/-! ### Proximal average: definition, duality, scaling, and proximal identity -/

section ProximalAverageCore
variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The weighted proximal average $p_\mu(\mathbf{f}, w)$ defined via the Fenchel conjugate formula
$p_\mu(\mathbf{f}, w)(x) = \bigl(\sum_{i \in s} w_i (f_i + \mu^{-1} q)^\star\bigr)^\star(x) -
\mu^{-1} q(x)$. -/
noncomputable def proximalAverage (s : Finset ι) (f : ι → H → EReal) (w : ι → ℝ) (μ : ℝ)
    (x : H) : EReal :=
  fenchelConjugate (innerₗ H) (fun u ↦ ∑ i ∈ s, (w i : EReal) * fenchelConjugate (innerₗ H)
    (fun z ↦ f i z + ((μ⁻¹ : ℝ) : EReal) * halfNormSq z) u) x -
    ((μ⁻¹ : ℝ) : EReal) * halfNormSq x

theorem proximalAverage_def (s : Finset ι) (f : ι → H → EReal) (w : ι → ℝ) (μ : ℝ) :
    proximalAverage s f w μ = fun x ↦ fenchelConjugate (innerₗ H) (fun u ↦ ∑ i ∈ s, (w i : EReal) *
      fenchelConjugate (innerₗ H) (fun z ↦ f i z + ((μ⁻¹ : ℝ) : EReal) * halfNormSq z) u) x -
      ((μ⁻¹ : ℝ) : EReal) * halfNormSq x := rfl

@[grind =] theorem proximalAverage_apply (s : Finset ι) (f : ι → H → EReal) (w : ι → ℝ) (μ : ℝ)
    (x : H) : proximalAverage s f w μ x = fenchelConjugate (innerₗ H) (fun u ↦ ∑ i ∈ s,
      (w i : EReal) * fenchelConjugate (innerₗ H) (fun z ↦ f i z + ((μ⁻¹ : ℝ) : EReal) *
        halfNormSq z) u) x - ((μ⁻¹ : ℝ) : EReal) * halfNormSq x := rfl

/-- Completing the square: $(f + \mu^{-1} q)^\star(u) = \mu q(u) - e_\mu f(\mu u)$ for $\mu > 0$.
-/
theorem fenchelConjugate_add_inv_mul_halfNormSq (f : H → EReal) {μ : ℝ} (hμ : 0 < μ) (u : H) :
    fenchelConjugate (innerₗ H) (fun z ↦ f z + ((μ⁻¹ : ℝ) : EReal) * halfNormSq z) u =
      ((μ : ℝ) : EReal) * halfNormSq u - moreauYosida f (⟨μ, hμ.le⟩ : ℝ≥0) (μ • u) := by
  let τ : ℝ≥0 := ⟨μ, hμ.le⟩; have hτ : 0 < τ := NNReal.coe_pos.1 hμ
  have hsub (r : ℝ) (g : H → EReal) : (r : EReal) - ⨅ i, g i = ⨆ i, ((r : EReal) - g i) :=
    le_antisymm (EReal.coe_sub_le_comm.2 <| le_iInf fun i ↦ EReal.coe_sub_le_comm.2 <|
      le_iSup (fun j ↦ (r : EReal) - g j) i) (iSup_le fun i ↦ EReal.sub_le_sub le_rfl (iInf_le g i))
  rw [TauCeti.fenchelConjugate_apply, TauCeti.moreauYosida_eq_iInf (τ := τ),
    show ((μ : ℝ) : EReal) * halfNormSq u = ((μ * ((2 : ℝ)⁻¹ * ‖u‖ ^ 2) : ℝ) : EReal) by
      rw [halfNormSq_apply, ← EReal.coe_mul], hsub]
  refine iSup_congr fun z ↦ ?_
  rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ (μ • u) z, dist_eq_norm,
    innerₗ_apply_apply, halfNormSq_apply, ← EReal.coe_mul]
  have hid : ⟪z, u⟫_ℝ - μ⁻¹ * ((2 : ℝ)⁻¹ * ‖z‖ ^ 2) =
      μ * ((2 : ℝ)⁻¹ * ‖u‖ ^ 2) - ‖μ • u - z‖ ^ 2 / (2 * (τ : ℝ)) := by
    change _ = μ * ((2 : ℝ)⁻¹ * ‖u‖ ^ 2) - ‖μ • u - z‖ ^ 2 / (2 * μ)
    rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hμ.le, mul_pow, real_inner_smul_left,
      real_inner_comm]; field_simp [hμ.ne']; ring
  induction f z with
  | bot => rw [EReal.bot_add, EReal.coe_sub_bot, EReal.bot_add, EReal.coe_sub_bot]
  | top => rw [EReal.top_add_coe, EReal.sub_top, EReal.top_add_coe, EReal.sub_top]
  | coe _ => simp only [← EReal.coe_add, ← EReal.coe_sub, EReal.coe_eq_coe_iff]; linarith

/-- **Scaling formula**: $p_\mu(\mathbf{f}, w)(x) = \mu^{-1} p_1(\mu \mathbf{f}, w)(x)$ for
$\mu > 0$. -/
theorem proximalAverage_eq_inv_mul_one {s : Finset ι} {f : ι → H → EReal} {w : ι → ℝ}
    {μ : ℝ} (hμ : 0 < μ) (x : H) : proximalAverage s f w μ x =
      ((μ⁻¹ : ℝ) : EReal) * proximalAverage s (fun i z ↦ (μ : EReal) * f i z) w 1 x := by
  have hconj (i : ι) (u : H) : fenchelConjugate (innerₗ H) (fun z ↦ (μ : EReal) * f i z +
        ((1⁻¹ : ℝ) : EReal) * halfNormSq z) u = (μ : EReal) * fenchelConjugate (innerₗ H)
          (fun z ↦ f i z + ((μ⁻¹ : ℝ) : EReal) * halfNormSq z) (μ⁻¹ • u) := by
    simp only [inv_one, EReal.coe_one, one_mul, TauCeti.fenchelConjugate_apply]
    rw [coe_mul_iSup_of_pos hμ]; refine iSup_congr fun z ↦ ?_
    rw [innerₗ_apply_apply, innerₗ_apply_apply, real_inner_smul_right, halfNormSq_apply]
    have h1 : (μ : EReal) * (f i z + ((μ⁻¹ : ℝ) : EReal) * (((2 : ℝ)⁻¹ * ‖z‖ ^ 2 : ℝ) : EReal)) =
        (μ : EReal) * f i z + (((2 : ℝ)⁻¹ * ‖z‖ ^ 2 : ℝ) : EReal) := by
      rw [EReal.left_distrib_of_nonneg_of_ne_top (EReal.coe_nonneg.2 hμ.le) (EReal.coe_ne_top _),
        ← mul_assoc, ← EReal.coe_mul, mul_inv_cancel₀ hμ.ne', EReal.coe_one, one_mul]
    rw [← h1]
    conv_lhs => rw [show ⟪z, u⟫_ℝ = μ * (μ⁻¹ * ⟪z, u⟫_ℝ) by field_simp [hμ.ne']]
    exact coe_mul_sub_of_pos hμ _ _
  have hsum (u : H) : (∑ i ∈ s, (w i : EReal) * fenchelConjugate (innerₗ H) (fun z ↦
      (μ : EReal) * f i z + ((1⁻¹ : ℝ) : EReal) * halfNormSq z) u) = (μ : EReal) * ∑ i ∈ s,
      (w i : EReal) * fenchelConjugate (innerₗ H) (fun z ↦ f i z +
        ((μ⁻¹ : ℝ) : EReal) * halfNormSq z) (μ⁻¹ • u) := by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a _ _ ih =>
      rw [Finset.sum_cons, Finset.sum_cons, hconj a u, ih, EReal.left_distrib_of_nonneg_of_ne_top
        (EReal.coe_nonneg.2 hμ.le) (EReal.coe_ne_top μ), mul_left_comm]
  rw [proximalAverage_apply, proximalAverage_apply]
  have houter : fenchelConjugate (innerₗ H) (fun u ↦ ∑ i ∈ s, (w i : EReal) *
      fenchelConjugate (innerₗ H) (fun z ↦ (μ : EReal) * f i z +
        ((1⁻¹ : ℝ) : EReal) * halfNormSq z) u) x = (μ : EReal) * fenchelConjugate (innerₗ H)
      (fun v ↦ ∑ i ∈ s, (w i : EReal) * fenchelConjugate (innerₗ H) (fun z ↦ f i z +
        ((μ⁻¹ : ℝ) : EReal) * halfNormSq z) v) x := by
    rw [TauCeti.fenchelConjugate_apply, TauCeti.fenchelConjugate_apply, coe_mul_iSup_of_pos hμ]
    let e : H ≃ H := ⟨(μ • ·), (μ⁻¹ • ·), inv_smul_smul₀ hμ.ne', smul_inv_smul₀ hμ.ne'⟩
    rw [← e.iSup_comp]; refine iSup_congr fun v ↦ ?_
    change ((innerₗ H (μ • v) x : ℝ) : EReal) - (∑ i ∈ s, (w i : EReal) * fenchelConjugate
      (innerₗ H) (fun z ↦ (μ : EReal) * f i z + ((1⁻¹ : ℝ) : EReal) * halfNormSq z) (μ • v)) = _
    rw [hsum (μ • v), inv_smul_smul₀ hμ.ne', innerₗ_apply_apply, innerₗ_apply_apply,
      real_inner_smul_left]; exact coe_mul_sub_of_pos hμ _ _
  rw [houter, inv_one, EReal.coe_one, one_mul, halfNormSq_apply,
    EReal.mul_sub_of_nonneg_of_ne_top (EReal.coe_nonneg.2 (inv_pos.2 hμ).le) (EReal.coe_ne_top _)]
  conv_rhs => rw [← mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ hμ.ne', EReal.coe_one, one_mul]

private lemma moreauYosida_fin {f : H → EReal} (hf : InGamma0 f) {τ : ℝ≥0} (hτ : 0 < τ) (x : H) :
    moreauYosida f τ x ≠ ⊥ ∧ moreauYosida f τ x ≠ ⊤ :=
  ⟨moreauYosida_ne_bot hf.isProperPotential hf.convex_epigraph hf.lowerSemicontinuous hτ x,
    moreauYosida_ne_top hf.isProperPotential hτ x⟩

section HilbertProximalAverage
variable [CompleteSpace H]

private lemma nnreal_mk_inv {μ : ℝ} (hμ : 0 < μ) :
    (⟨μ, hμ.le⟩ : ℝ≥0)⁻¹ = (⟨μ⁻¹, (inv_pos.2 hμ).le⟩ : ℝ≥0) := by ext; exact NNReal.coe_inv _

/-- For $f \in \Gamma_0(H)$ on a Hilbert space and $\mu > 0$,
$(f + \mu^{-1} q)^\star = e_{\mu^{-1}}(f^\star)$. -/
theorem fenchelConjugate_add_inv_mul_halfNormSq_eq_moreauYosida {f : H → EReal} (hf : InGamma0 f)
    {μ : ℝ} (hμ : 0 < μ) (u : H) :
    fenchelConjugate (innerₗ H) (fun z ↦ f z + ((μ⁻¹ : ℝ) : EReal) * halfNormSq z) u =
      moreauYosida (fenchelConjugate (innerₗ H) f) (⟨μ⁻¹, (inv_pos.2 hμ).le⟩ : ℝ≥0) u := by
  let τ : ℝ≥0 := ⟨μ, hμ.le⟩; let τinv : ℝ≥0 := ⟨μ⁻¹, (inv_pos.2 hμ).le⟩
  have hτ : 0 < τ := NNReal.coe_pos.1 hμ; have hτ' : 0 < τinv := NNReal.coe_pos.1 (inv_pos.2 hμ)
  have hdec := toReal_moreauYosida_add_fenchelConjugate hf.isProperPotential hf.convex_epigraph
    hf.lowerSemicontinuous hτ (μ • u)
  rw [show τ⁻¹ = τinv from nnreal_mk_inv hμ] at hdec
  change _ + (moreauYosida _ τinv (μ⁻¹ • (μ • u))).toReal = ‖μ • u‖ ^ 2 / (2 * μ) at hdec
  rw [inv_smul_smul₀ hμ.ne', norm_smul, Real.norm_of_nonneg hμ.le, mul_pow] at hdec
  have h1 := moreauYosida_fin hf hτ (μ • u); have h2 := moreauYosida_fin hf.fenchelConjugate hτ' u
  rw [fenchelConjugate_add_inv_mul_halfNormSq f hμ u, halfNormSq_apply, ← EReal.coe_mul,
    ← EReal.coe_toReal h1.2 h1.1, ← EReal.coe_toReal h2.2 h2.1, ← EReal.coe_sub,
    EReal.coe_eq_coe_iff]
  have : μ ^ 2 * ‖u‖ ^ 2 / (2 * μ) = μ * ((2 : ℝ)⁻¹ * ‖u‖ ^ 2) := by field_simp [hμ.ne']
  linarith

private lemma sum_moreauYosida_add_conj {s : Finset ι} {f : ι → H → EReal} {w : ι → ℝ} {μ : ℝ}
    (hf : ∀ i ∈ s, InGamma0 (f i)) (hw1 : ∑ i ∈ s, w i = 1) (hμ : 0 < μ) (x : H) :
    (∑ i ∈ s, w i * (moreauYosida (f i) (⟨μ, hμ.le⟩ : ℝ≥0) x).toReal) +
      (∑ i ∈ s, w i * (moreauYosida (fenchelConjugate (innerₗ H) (f i))
        (⟨μ⁻¹, (inv_pos.2 hμ).le⟩ : ℝ≥0) (μ⁻¹ • x)).toReal) = ‖x‖ ^ 2 / (2 * μ) := by
  let τ : ℝ≥0 := ⟨μ, hμ.le⟩; let τinv : ℝ≥0 := ⟨μ⁻¹, (inv_pos.2 hμ).le⟩
  have hτ : 0 < τ := NNReal.coe_pos.1 hμ; rw [← Finset.sum_add_distrib]
  have hterm : ∑ i ∈ s, (w i * (moreauYosida (f i) τ x).toReal +
      w i * (moreauYosida (fenchelConjugate (innerₗ H) (f i)) τinv (μ⁻¹ • x)).toReal) =
      ∑ i ∈ s, w i * (‖x‖ ^ 2 / (2 * μ)) := Finset.sum_congr rfl fun i hi ↦ by
    have hdec := toReal_moreauYosida_add_fenchelConjugate (hf i hi).isProperPotential
      (hf i hi).convex_epigraph (hf i hi).lowerSemicontinuous hτ x
    rw [show τ⁻¹ = τinv from nnreal_mk_inv hμ] at hdec
    change _ + (moreauYosida _ τinv (μ⁻¹ • x)).toReal = ‖x‖ ^ 2 / (2 * μ) at hdec
    rw [← mul_add, hdec]
  exact hterm.trans (by rw [← Finset.sum_mul, hw1, one_mul])

private lemma inGamma0_weighted_sum_moreauYosida {s : Finset ι} {f : ι → H → EReal} {w : ι → ℝ}
    (hf : ∀ i ∈ s, InGamma0 (f i)) (hw : ∀ i ∈ s, 0 ≤ w i) {τ : ℝ≥0} (hτ : 0 < τ) :
    InGamma0 (fun x ↦ ∑ i ∈ s, (w i : EReal) * moreauYosida (f i) τ x) := by
  let g : H → ℝ := fun x ↦ ∑ i ∈ s, w i * (moreauYosida (f i) τ x).toReal
  have heq : (fun x ↦ ∑ i ∈ s, (w i : EReal) * moreauYosida (f i) τ x) = fun x ↦ (g x : EReal) :=
    funext fun x ↦ sum_wmul_eq_coe s w _ fun i hi ↦ .inr (moreauYosida_fin (hf i hi) hτ x)
  have hg_conv : ConvexOn ℝ Set.univ g := ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
    simp only [g, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hle := (convexOn_toReal_moreauYosida (hf i hi).isProperPotential (hf i hi).convex_epigraph
      (hf i hi).lowerSemicontinuous hτ).2 (mem_univ x) (mem_univ y) ha hb hab
    simp only [smul_eq_mul] at hle; linarith [mul_le_mul_of_nonneg_left hle (hw i hi)]⟩
  have hg_cont : Continuous g := continuous_finsetSum s fun i hi ↦ continuous_const.mul <|
    continuous_iff_continuousAt.2 fun x ↦ (hasGradientAt_toReal_moreauYosida
      (hf i hi).isProperPotential (hf i hi).convex_epigraph (hf i hi).lowerSemicontinuous
      hτ x).hasFDerivAt.continuousAt
  rw [heq]; refine ⟨⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩,
    (continuous_coe_real_ereal.comp hg_cont).lowerSemicontinuous, ?_⟩
  convert hg_conv.convex_epigraph using 1; ext ⟨_, _⟩; simp

private theorem proximalAverage_eq_fenchelConjugate_dual {s : Finset ι} {f : ι → H → EReal}
    {w : ι → ℝ} {μ : ℝ} (hf : ∀ i ∈ s, InGamma0 (f i)) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hw1 : ∑ i ∈ s, w i = 1) (hμ : 0 < μ) : proximalAverage s f w μ = fenchelConjugate (innerₗ H)
      (proximalAverage s (fun i ↦ fenchelConjugate (innerₗ H) (f i)) w μ⁻¹) := by
  have hμinv : 0 < μ⁻¹ := inv_pos.2 hμ
  let τ : ℝ≥0 := ⟨μ, hμ.le⟩; let τinv : ℝ≥0 := ⟨μ⁻¹, hμinv.le⟩
  have hτ : 0 < τ := NNReal.coe_pos.1 hμ; have hτinv : 0 < τinv := NNReal.coe_pos.1 hμinv
  let φ : H → EReal := fun y ↦ ∑ i ∈ s, (w i : EReal) * moreauYosida (f i) τ y
  let ψ : H → EReal := fun u ↦ ∑ i ∈ s, (w i : EReal) *
    moreauYosida (fenchelConjugate (innerₗ H) (f i)) τinv u
  have hψ_eq : (fun u ↦ ∑ i ∈ s, (w i : EReal) * fenchelConjugate (innerₗ H)
      (fun z ↦ f i z + ((μ⁻¹ : ℝ) : EReal) * halfNormSq z) u) = ψ := funext fun u ↦
    Finset.sum_congr rfl fun i hi ↦ by
      rw [fenchelConjugate_add_inv_mul_halfNormSq_eq_moreauYosida (hf i hi) hμ u]
  have hφ_eq : (fun y ↦ ∑ i ∈ s, (w i : EReal) * fenchelConjugate (innerₗ H)
      (fun z ↦ fenchelConjugate (innerₗ H) (f i) z +
        (((μ⁻¹)⁻¹ : ℝ) : EReal) * halfNormSq z) y) = φ := funext fun y ↦
    Finset.sum_congr rfl fun i hi ↦ by
      rw [fenchelConjugate_add_inv_mul_halfNormSq_eq_moreauYosida (hf i hi).fenchelConjugate
        hμinv y, (hf i hi).biconjugate_eq]; congr 2; ext; simp [τ]
  have hφ_g : InGamma0 φ := inGamma0_weighted_sum_moreauYosida hf hw hτ
  have hφ_coe (y : H) : φ y = ((∑ i ∈ s, w i * (moreauYosida (f i) τ y).toReal : ℝ) : EReal) :=
    sum_wmul_eq_coe s w _ fun i hi ↦ .inr (moreauYosida_fin (hf i hi) hτ y)
  have hψ_add_φ (u : H) : ψ u = ((μ * ((2 : ℝ)⁻¹ * ‖u‖ ^ 2) : ℝ) : EReal) - φ (μ • u) := by
    rw [show ψ u = ((∑ i ∈ s, w i * (moreauYosida (fenchelConjugate (innerₗ H) (f i)) τinv u).toReal
        : ℝ) : EReal) from sum_wmul_eq_coe s w _ fun i hi ↦ .inr
        (moreauYosida_fin (hf i hi).fenchelConjugate hτinv u),
      hφ_coe (μ • u), ← EReal.coe_sub, EReal.coe_eq_coe_iff]
    have hdec := sum_moreauYosida_add_conj hf hw1 hμ (μ • u)
    rw [inv_smul_smul₀ hμ.ne', norm_smul, Real.norm_of_nonneg hμ.le, mul_pow] at hdec
    have : μ ^ 2 * ‖u‖ ^ 2 / (2 * μ) = μ * ((2 : ℝ)⁻¹ * ‖u‖ ^ 2) := by field_simp [hμ.ne']
    linarith
  ext x; rw [proximalAverage_apply, hψ_eq, TauCeti.fenchelConjugate_apply, halfNormSq_apply,
    ← EReal.coe_mul, ← iSup_sub]
  let e : H ≃ H := ⟨(μ • ·), (μ⁻¹ • ·), inv_smul_smul₀ hμ.ne', smul_inv_smul₀ hμ.ne'⟩
  have hlhs : (⨆ u, (((innerₗ H u x : ℝ) : EReal) - ψ u - ((μ⁻¹ * ((2 : ℝ)⁻¹ * ‖x‖ ^ 2) : ℝ) :
      EReal))) = ⨆ y, (φ y - ((‖x - y‖ ^ 2 / (2 * μ) : ℝ) : EReal)) := by
    rw [← e.symm.iSup_comp]; refine iSup_congr fun y ↦ ?_
    change ((innerₗ H (μ⁻¹ • y) x : ℝ) : EReal) - ψ (μ⁻¹ • y) - _ = _
    rw [hψ_add_φ (μ⁻¹ • y), smul_inv_smul₀ hμ.ne', innerₗ_apply_apply, real_inner_smul_left,
      hφ_coe y, norm_smul, Real.norm_of_nonneg hμinv.le, mul_pow, ← EReal.coe_sub, ← EReal.coe_sub,
      ← EReal.coe_sub, ← EReal.coe_sub, EReal.coe_eq_coe_iff, norm_sub_sq_real, real_inner_comm y x]
    field_simp [hμ.ne']; ring
  have hmid : (⨆ y, (φ y - ((‖x - y‖ ^ 2 / (2 * μ) : ℝ) : EReal))) = ⨆ u,
      ((⨆ y, (((⟪y, u⟫_ℝ - ‖x - y‖ ^ 2 / (2 * μ) : ℝ) : EReal))) -
        fenchelConjugate (innerₗ H) φ u) := calc
    _ = ⨆ y, (fenchelConjugate (innerₗ H) (fenchelConjugate (innerₗ H) φ) y -
          ((‖x - y‖ ^ 2 / (2 * μ) : ℝ) : EReal)) :=
        iSup_congr fun y ↦ by rw [congrFun hφ_g.biconjugate_eq.symm y]
    _ = ⨆ y, ⨆ u, (((innerₗ H u y : ℝ) : EReal) - fenchelConjugate (innerₗ H) φ u -
          ((‖x - y‖ ^ 2 / (2 * μ) : ℝ) : EReal)) :=
        iSup_congr fun y ↦ by rw [TauCeti.fenchelConjugate_apply, ← iSup_sub]
    _ = ⨆ u, ⨆ y, (((⟪y, u⟫_ℝ - ‖x - y‖ ^ 2 / (2 * μ) : ℝ) : EReal) -
          fenchelConjugate (innerₗ H) φ u) := by
        rw [iSup_comm]; exact iSup_congr fun u ↦ iSup_congr fun y ↦ by
          rw [innerₗ_apply_apply, real_inner_comm u y, coe_sub_sub_coe]
    _ = _ := iSup_congr fun u ↦ iSup_sub _ _
  have hinner (u : H) : (⨆ y, (((⟪y, u⟫_ℝ - ‖x - y‖ ^ 2 / (2 * μ) : ℝ) : EReal))) =
      ((⟪x, u⟫_ℝ + μ * ((2 : ℝ)⁻¹ * ‖u‖ ^ 2) : ℝ) : EReal) := by
    refine le_antisymm (iSup_le fun y ↦ EReal.coe_le_coe_iff.2 ?_) (le_trans ?_
      (le_iSup (fun y : H ↦ ((⟪y, u⟫_ℝ - ‖x - y‖ ^ 2 / (2 * μ) : ℝ) : EReal)) (x + μ • u)))
    · have hsq : 0 ≤ ‖y - (x + μ • u)‖ ^ 2 / (2 * μ) := by positivity
      rw [show y - (x + μ • u) = -(x - y) - μ • u by abel, norm_sub_sq_real, norm_neg, norm_smul,
        Real.norm_of_nonneg hμ.le, mul_pow, inner_neg_left, real_inner_smul_right, inner_sub_left]
        at hsq
      have : (‖x - y‖ ^ 2 - 2 * -(μ * (⟪x, u⟫_ℝ - ⟪y, u⟫_ℝ)) + μ ^ 2 * ‖u‖ ^ 2) / (2 * μ) =
          (⟪x, u⟫_ℝ + μ * ((2 : ℝ)⁻¹ * ‖u‖ ^ 2)) - (⟪y, u⟫_ℝ - ‖x - y‖ ^ 2 / (2 * μ)) := by
        field_simp [hμ.ne']; ring
      linarith
    · rw [EReal.coe_le_coe_iff, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
        show x - (x + μ • u) = -(μ • u) by abel, norm_neg, norm_smul,
        Real.norm_of_nonneg hμ.le, mul_pow]
      have : μ * ‖u‖ ^ 2 - μ ^ 2 * ‖u‖ ^ 2 / (2 * μ) = μ * ((2 : ℝ)⁻¹ * ‖u‖ ^ 2) := by
        field_simp [hμ.ne']; ring
      linarith
  rw [hlhs, hmid, TauCeti.fenchelConjugate_apply]; refine iSup_congr fun u ↦ ?_
  rw [hinner u, proximalAverage_apply, hφ_eq, inv_inv, innerₗ_apply_apply, real_inner_comm u x,
    halfNormSq_apply, ← EReal.coe_mul, coe_add_sub_eq_sub_sub_coe]

/-- **Duality of the proximal average**:
$\bigl(p_\mu(\mathbf{f}, w)\bigr)^\star = p_{\mu^{-1}}(\mathbf{f}^\star, w)$. -/
theorem fenchelConjugate_proximalAverage {s : Finset ι} {f : ι → H → EReal} {w : ι → ℝ} {μ : ℝ}
    (hf : ∀ i ∈ s, InGamma0 (f i)) (hw : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i = 1)
    (hμ : 0 < μ) : fenchelConjugate (innerₗ H) (proximalAverage s f w μ) =
      proximalAverage s (fun i ↦ fenchelConjugate (innerₗ H) (f i)) w μ⁻¹ := by
  have h := proximalAverage_eq_fenchelConjugate_dual
    (f := fun i ↦ fenchelConjugate (innerₗ H) (f i)) (μ := μ⁻¹)
    (fun i hi ↦ (hf i hi).fenchelConjugate) hw hw1 (inv_pos.2 hμ)
  rw [inv_inv] at h
  have hcongr : proximalAverage s (fun i ↦ fenchelConjugate (innerₗ H)
      (fenchelConjugate (innerₗ H) (f i))) w μ = proximalAverage s f w μ := by
    ext x; rw [proximalAverage_apply, proximalAverage_apply]; congr 3; ext u
    exact Finset.sum_congr rfl fun i hi ↦ by rw [(hf i hi).biconjugate_eq]
  rw [hcongr] at h; exact h.symm

/-- Upper bound for `proximalAverage` from any weighted decomposition $\sum_{i \in s} w_i y_i = x$.
-/
theorem proximalAverage_le_of_sum_smul_eq {s : Finset ι} {f : ι → H → EReal} {w : ι → ℝ}
    (hf : ∀ i ∈ s, InGamma0 (f i)) (hw : ∀ i ∈ s, 0 ≤ w i) {μ : ℝ} (hμ : 0 < μ)
    {x : H} {y : ι → H} (hy : ∑ i ∈ s, w i • y i = x) :
    proximalAverage s f w μ x ≤ (∑ i ∈ s, (w i : EReal) * f i (y i)) +
      (((2 * μ)⁻¹ * (∑ i ∈ s, w i * ‖y i‖ ^ 2 - ‖x‖ ^ 2) : ℝ) : EReal) := by
  by_cases hall : ∀ i ∈ s, w i = 0 ∨ f i (y i) ≠ ⊤
  · rw [proximalAverage_apply, halfNormSq_apply, ← EReal.coe_mul,
      EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _))]
    refine TauCeti.fenchelConjugate_le (innerₗ H) fun u ↦ ?_
    have hτ' : 0 < (⟨μ⁻¹, (inv_pos.2 hμ).le⟩ : ℝ≥0) := NNReal.coe_pos.1 (inv_pos.2 hμ)
    have hfin_c (i : ι) (hi : i ∈ s) : fenchelConjugate (innerₗ H) (fun z ↦ f i z +
        ((μ⁻¹ : ℝ) : EReal) * halfNormSq z) u ≠ ⊥ ∧ fenchelConjugate (innerₗ H) (fun z ↦ f i z +
        ((μ⁻¹ : ℝ) : EReal) * halfNormSq z) u ≠ ⊤ := by
      rw [fenchelConjugate_add_inv_mul_halfNormSq_eq_moreauYosida (hf i hi) hμ u]
      exact moreauYosida_fin (hf i hi).fenchelConjugate hτ' u
    rw [sum_wmul_eq_coe s w _ (fun i hi ↦ .inr (hfin_c i hi)),
      sum_wmul_eq_coe s w _ (fun i hi ↦ (hall i hi).imp id fun ht ↦ ⟨(hf i hi).ne_bot (y i), ht⟩),
      innerₗ_apply_apply, real_inner_comm x u, ← EReal.coe_sub, ← EReal.coe_add, ← EReal.coe_add,
      EReal.coe_le_coe_iff]
    have hxy : ⟪x, u⟫_ℝ = ∑ i ∈ s, w i * ⟪y i, u⟫_ℝ := by
      rw [← hy, sum_inner]; exact Finset.sum_congr rfl fun i _ ↦ real_inner_smul_left _ _ _
    have hsum_fy := Finset.sum_le_sum fun i hi ↦ show w i * (⟪y i, u⟫_ℝ - (fenchelConjugate
        (innerₗ H) (fun z ↦ f i z + ((μ⁻¹ : ℝ) : EReal) * halfNormSq z) u).toReal) ≤
        w i * ((f i (y i)).toReal + μ⁻¹ * ((2 : ℝ)⁻¹ * ‖y i‖ ^ 2)) by
      rcases hall i hi with hwi | hfit; · simp [hwi]
      refine mul_le_mul_of_nonneg_left ?_ (hw i hi)
      have hsub := TauCeti.sub_le_fenchelConjugate (innerₗ H)
        (fun z ↦ f i z + ((μ⁻¹ : ℝ) : EReal) * halfNormSq z) (y i) u
      rw [innerₗ_apply_apply, halfNormSq_apply, ← EReal.coe_mul, ← EReal.coe_toReal hfit
        ((hf i hi).ne_bot (y i)), ← EReal.coe_add, ← EReal.coe_sub,
        ← EReal.coe_toReal (hfin_c i hi).2 (hfin_c i hi).1, EReal.coe_le_coe_iff] at hsub
      linarith
    rw [Finset.sum_congr rfl (fun i _ ↦ mul_sub (w i) _ _), Finset.sum_sub_distrib, ← hxy]
      at hsum_fy
    have h1 : ∑ i ∈ s, w i * ((f i (y i)).toReal + μ⁻¹ * ((2 : ℝ)⁻¹ * ‖y i‖ ^ 2)) =
        (∑ i ∈ s, w i * (f i (y i)).toReal) + μ⁻¹ * (2 : ℝ)⁻¹ * (∑ i ∈ s, w i * ‖y i‖ ^ 2) := by
      simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]; congr 1
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have : (∑ i ∈ s, w i * (f i (y i)).toReal) + μ⁻¹ * (2 : ℝ)⁻¹ * (∑ i ∈ s, w i * ‖y i‖ ^ 2) =
        (∑ i ∈ s, w i * (f i (y i)).toReal) + (2 * μ)⁻¹ * (∑ i ∈ s, w i * ‖y i‖ ^ 2 - ‖x‖ ^ 2) +
          μ⁻¹ * ((2 : ℝ)⁻¹ * ‖x‖ ^ 2) := by field_simp [hμ.ne']; ring
    linarith
  · classical
    push Not at hall; obtain ⟨i₀, hi₀, hwi₀, htop⟩ := hall
    rw [sum_wmul_eq_top_of_mem hw (fun i hi ↦ (hf i hi).ne_bot _) hi₀
      (lt_of_le_of_ne (hw i₀ hi₀) (Ne.symm hwi₀)) htop, EReal.top_add_coe]; exact le_top

/-- **$\Gamma_0$-regularity of the proximal average**: $p_\mu(\mathbf{f}, w) \in \Gamma_0(H)$. -/
theorem inGamma0_proximalAverage {s : Finset ι} {f : ι → H → EReal} {w : ι → ℝ} {μ : ℝ}
    (hf : ∀ i ∈ s, InGamma0 (f i)) (hw : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i = 1)
    (hμ : 0 < μ) : InGamma0 (proximalAverage s f w μ) := by
  have hdual := proximalAverage_eq_fenchelConjugate_dual hf hw hw1 hμ
  refine ⟨⟨fun x ↦ ?_, ?_⟩, hdual ▸ TauCeti.lowerSemicontinuous_fenchelConjugate_innerₗ _,
    hdual ▸ TauCeti.convex_epigraph_fenchelConjugate (innerₗ H) _⟩
  · rw [proximalAverage_apply, halfNormSq_apply, ← EReal.coe_mul]
    have hτ' : 0 < (⟨μ⁻¹, (inv_pos.2 hμ).le⟩ : ℝ≥0) := NNReal.coe_pos.1 (inv_pos.2 hμ)
    have h0 : (∑ i ∈ s, (w i : EReal) * fenchelConjugate (innerₗ H)
        (fun z ↦ f i z + ((μ⁻¹ : ℝ) : EReal) * halfNormSq z) 0) ≠ ⊤ :=
      sum_ereal_ne_top s _ fun i hi ↦ by
        rw [fenchelConjugate_add_inv_mul_halfNormSq_eq_moreauYosida (hf i hi) hμ 0]
        exact coe_mul_ne_top (hw i hi) (moreauYosida_ne_top
          (hf i hi).fenchelConjugate.isProperPotential hτ' 0)
    intro hbot; rw [sub_eq_add_neg, ← EReal.coe_neg] at hbot
    exact EReal.add_ne_bot_iff.2 ⟨TauCeti.fenchelConjugate_ne_bot (innerₗ H) h0 x,
      EReal.coe_ne_bot _⟩ hbot
  · classical
    choose y hy using fun i (hi : i ∈ s) ↦ (hf i hi).exists_ne_top
    let y' : ι → H := fun i ↦ if hi : i ∈ s then y i hi else 0
    exact ⟨∑ i ∈ s, w i • y' i, ne_top_of_le_ne_top (EReal.add_ne_top (sum_ereal_ne_top s _
      fun i hi ↦ coe_mul_ne_top (hw i hi) (by simp [y', hi, hy i hi])) (EReal.coe_ne_top _))
      (proximalAverage_le_of_sum_smul_eq hf hw hμ rfl)⟩

/-- **Moreau–Yosida envelope identity for the proximal average**:
$e_\mu(p_\mu(\mathbf{f}, w))(x) = \sum_{i \in s} w_i e_\mu f_i(x)$. -/
theorem moreauYosida_proximalAverage {s : Finset ι} {f : ι → H → EReal} {w : ι → ℝ} {μ : ℝ}
    (hf : ∀ i ∈ s, InGamma0 (f i)) (hw : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i = 1)
    (hμ : 0 < μ) (x : H) : moreauYosida (proximalAverage s f w μ) (⟨μ, hμ.le⟩ : ℝ≥0) x =
      ∑ i ∈ s, (w i : EReal) * moreauYosida (f i) (⟨μ, hμ.le⟩ : ℝ≥0) x := by
  let τ : ℝ≥0 := ⟨μ, hμ.le⟩; let τinv : ℝ≥0 := ⟨μ⁻¹, (inv_pos.2 hμ).le⟩
  have hτ : 0 < τ := NNReal.coe_pos.1 hμ; have hτinv : 0 < τinv := NNReal.coe_pos.1 (inv_pos.2 hμ)
  let ψ : H → EReal := fun u ↦ ∑ i ∈ s, (w i : EReal) *
    moreauYosida (fenchelConjugate (innerₗ H) (f i)) τinv u
  have hp_add : (fun z ↦ proximalAverage s f w μ z + ((μ⁻¹ : ℝ) : EReal) * halfNormSq z) =
      fenchelConjugate (innerₗ H) ψ := by
    ext z; rw [proximalAverage_apply, halfNormSq_apply, ← EReal.coe_mul, EReal.sub_add_cancel]
    congr 1; ext u; exact Finset.sum_congr rfl fun i hi ↦ by
      rw [fenchelConjugate_add_inv_mul_halfNormSq_eq_moreauYosida (hf i hi) hμ u]
  have hkey : fenchelConjugate (innerₗ H) (fun z ↦ proximalAverage s f w μ z +
      ((μ⁻¹ : ℝ) : EReal) * halfNormSq z) (μ⁻¹ • x) = ψ (μ⁻¹ • x) := by
    rw [hp_add, (inGamma0_weighted_sum_moreauYosida (fun i hi ↦ (hf i hi).fenchelConjugate)
      hw hτinv).biconjugate_eq]
  rw [fenchelConjugate_add_inv_mul_halfNormSq (proximalAverage s f w μ) hμ (μ⁻¹ • x),
    smul_inv_smul₀ hμ.ne'] at hkey
  have hp_fin := moreauYosida_fin (inGamma0_proximalAverage hf hw hw1 hμ) hτ x
  rw [show ψ (μ⁻¹ • x) = ((∑ i ∈ s, w i * (moreauYosida (fenchelConjugate (innerₗ H) (f i))
        τinv (μ⁻¹ • x)).toReal : ℝ) : EReal) from
      sum_wmul_eq_coe s w _ fun i hi ↦ .inr (moreauYosida_fin (hf i hi).fenchelConjugate hτinv _),
    halfNormSq_apply, ← EReal.coe_mul, ← EReal.coe_toReal hp_fin.2 hp_fin.1, ← EReal.coe_sub,
    EReal.coe_eq_coe_iff] at hkey
  rw [sum_wmul_eq_coe s w _ fun i hi ↦ .inr (moreauYosida_fin (hf i hi) hτ x),
    ← EReal.coe_toReal hp_fin.2 hp_fin.1, EReal.coe_eq_coe_iff]
  have : μ * ((2 : ℝ)⁻¹ * ‖μ⁻¹ • x‖ ^ 2) = ‖x‖ ^ 2 / (2 * μ) := by
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 hμ).le, mul_pow]; field_simp [hμ.ne']
  linarith [sum_moreauYosida_add_conj hf hw1 hμ x]

/-- Real-valued Moreau–Yosida envelope identity for the proximal average. -/
theorem toReal_moreauYosida_proximalAverage {s : Finset ι} {f : ι → H → EReal} {w : ι → ℝ}
    {μ : ℝ} (hf : ∀ i ∈ s, InGamma0 (f i)) (hw : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i = 1)
    (hμ : 0 < μ) (x : H) : (moreauYosida (proximalAverage s f w μ) (⟨μ, hμ.le⟩ : ℝ≥0) x).toReal =
      ∑ i ∈ s, w i * (moreauYosida (f i) (⟨μ, hμ.le⟩ : ℝ≥0) x).toReal := by
  let τ : ℝ≥0 := ⟨μ, hμ.le⟩; have hτ : 0 < τ := NNReal.coe_pos.1 hμ
  rw [moreauYosida_proximalAverage hf hw hw1 hμ x,
    sum_wmul_eq_coe s w _ fun i hi ↦ .inr (moreauYosida_fin (hf i hi) hτ x), EReal.toReal_coe]

/-- **Key proximal operator identity**:
$\mathrm{prox}_{\mu p_\mu(\mathbf{f}, w)}(x) = \sum_{i \in s} w_i \, \mathrm{prox}_{\mu f_i}(x)$.
-/
theorem proximalOp_proximalAverage {s : Finset ι} {f : ι → H → EReal} {w : ι → ℝ} {μ : ℝ}
    (hf : ∀ i ∈ s, InGamma0 (f i)) (hw : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i = 1)
    (hμ : 0 < μ) (x : H) : proximalOp (proximalAverage s f w μ) (⟨μ, hμ.le⟩ : ℝ≥0) x =
      ∑ i ∈ s, w i • proximalOp (f i) (⟨μ, hμ.le⟩ : ℝ≥0) x := by
  let τ : ℝ≥0 := ⟨μ, hμ.le⟩; have hτ : 0 < τ := NNReal.coe_pos.1 hμ
  have hp_g := inGamma0_proximalAverage hf hw hw1 hμ
  have hgl := (hasGradientAt_toReal_moreauYosida hp_g.isProperPotential hp_g.convex_epigraph
    hp_g.lowerSemicontinuous hτ x).hasFDerivAt
  rw [show (fun z ↦ (moreauYosida (proximalAverage s f w μ) τ z).toReal) =
      fun z ↦ ∑ i ∈ s, w i * (moreauYosida (f i) τ z).toReal from
    funext (toReal_moreauYosida_proximalAverage hf hw hw1 hμ)] at hgl
  have hgr : HasFDerivAt (fun z ↦ ∑ i ∈ s, w i * (moreauYosida (f i) τ z).toReal)
      (InnerProductSpace.toDual ℝ H (∑ i ∈ s, w i • (μ⁻¹ • (x - proximalOp (f i) τ x)))) x := by
    have hfd := HasFDerivAt.fun_sum fun i hi ↦
      ((hasGradientAt_toReal_moreauYosida (hf i hi).isProperPotential (hf i hi).convex_epigraph
        (hf i hi).lowerSemicontinuous hτ x).hasFDerivAt.const_mul (w i))
    convert hfd using 1; rw [map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ map_smul (InnerProductSpace.toDual ℝ H) _ _
  have hmul : x - proximalOp (proximalAverage s f w μ) τ x =
      ∑ i ∈ s, w i • (x - proximalOp (f i) τ x) := by
    have h1 := congrArg (fun v : H ↦ μ • v)
      ((InnerProductSpace.toDual ℝ H).injective (hgl.unique hgr))
    change μ • μ⁻¹ • (x - proximalOp (proximalAverage s f w μ) τ x) = _ at h1
    rw [smul_inv_smul₀ hμ.ne', Finset.smul_sum] at h1
    rw [h1]; exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_comm μ (w i), smul_inv_smul₀ hμ.ne']
  simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw1, one_smul] at hmul
  exact neg_injective (by
    have h := congrArg (fun v : H ↦ v - x) hmul; simpa only [sub_sub_cancel_left] using h)

/-- **Self-dual pair identity**: the equal-weight proximal average of $(f, f^\star)$ at scale
$\mu = 1$ equals $q = \frac{1}{2}\|\cdot\|^2$. -/
theorem proximalAverage_self_fenchelConjugate {f : H → EReal} (hf : InGamma0 f) :
    proximalAverage (Finset.univ : Finset (Fin 2))
      ![f, fenchelConjugate (innerₗ H) f] (fun _ ↦ (2 : ℝ)⁻¹) 1 = halfNormSq := by
  ext x; rw [proximalAverage_apply, inv_one, EReal.coe_one, one_mul]
  have hsum : (fun u ↦ ∑ i : Fin 2, (((2 : ℝ)⁻¹ : ℝ) : EReal) * fenchelConjugate (innerₗ H)
      (fun z ↦ (![f, fenchelConjugate (innerₗ H) f] i) z + (1 : EReal) * halfNormSq z) u) =
      fun u ↦ (((2 : ℝ)⁻¹ : ℝ) : EReal) * halfNormSq u := by
    ext u; rw [Fin.sum_univ_two]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have h1 := fenchelConjugate_add_inv_mul_halfNormSq_eq_moreauYosida hf zero_lt_one u
    have h2 := fenchelConjugate_add_inv_mul_halfNormSq_eq_moreauYosida hf.fenchelConjugate
      zero_lt_one u
    rw [hf.biconjugate_eq] at h2
    have hmk : (⟨(1 : ℝ)⁻¹, (inv_pos.2 zero_lt_one).le⟩ : ℝ≥0) = (1 : ℝ≥0) := by ext; simp
    rw [hmk] at h1 h2; simp only [inv_one, EReal.coe_one] at h1 h2; rw [h1, h2]
    have hfin₁ := moreauYosida_fin hf (zero_lt_one : (0 : ℝ≥0) < 1) u
    have hfin₂ := moreauYosida_fin hf.fenchelConjugate (zero_lt_one : (0 : ℝ≥0) < 1) u
    have hdec := toReal_moreauYosida_add_fenchelConjugate_one hf.isProperPotential
      hf.convex_epigraph hf.lowerSemicontinuous u
    rw [← EReal.coe_toReal hfin₁.2 hfin₁.1, ← EReal.coe_toReal hfin₂.2 hfin₂.1, halfNormSq_apply,
      ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_mul, EReal.coe_eq_coe_iff]
    linarith
  rw [hsum, fenchelConjugate_coe_mul_halfNormSq (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹)]
  dsimp only; rw [inv_inv, halfNormSq_apply, ← EReal.coe_mul, ← EReal.coe_sub,
    EReal.coe_eq_coe_iff]; ring

/-- Idempotence of the proximal average: $p_\mu(\text{const } g, w) = g$. -/
theorem proximalAverage_const {s : Finset ι} {g : H → EReal} (hg : InGamma0 g) {w : ι → ℝ}
    (hw1 : ∑ i ∈ s, w i = 1) {μ : ℝ} (hμ : 0 < μ) : proximalAverage s (fun _ ↦ g) w μ = g := by
  have hτ' : 0 < (⟨μ⁻¹, (inv_pos.2 hμ).le⟩ : ℝ≥0) := NNReal.coe_pos.1 (inv_pos.2 hμ)
  have hsum : (fun u ↦ ∑ i ∈ s, (w i : EReal) * fenchelConjugate (innerₗ H)
      (fun z ↦ g z + ((μ⁻¹ : ℝ) : EReal) * halfNormSq z) u) =
      fenchelConjugate (innerₗ H) (fun z ↦ g z + ((μ⁻¹ : ℝ) : EReal) * halfNormSq z) := by
    ext u; rw [fenchelConjugate_add_inv_mul_halfNormSq_eq_moreauYosida hg hμ u]
    have hfin := moreauYosida_fin hg.fenchelConjugate hτ' u
    rw [sum_wmul_eq_coe s w _ (fun _ _ ↦ .inr hfin), ← Finset.sum_mul, hw1, one_mul,
      EReal.coe_toReal hfin.2 hfin.1]
  ext x; rw [proximalAverage_apply, hsum,
    (hg.add_coe_mul_halfNormSq (inv_pos.2 hμ).le).biconjugate_eq]
  change g x + ((μ⁻¹ : ℝ) : EReal) * halfNormSq x - ((μ⁻¹ : ℝ) : EReal) * halfNormSq x = g x
  rw [halfNormSq_apply, ← EReal.coe_mul, EReal.add_sub_cancel_right]

end HilbertProximalAverage
end ProximalAverageCore

/-! ### Variational reformulation (Eq. (2)), exact attainment, and effective domain -/

section VariationalReformulation
variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma toReal_add_quad {f : H → EReal} (hf : InGamma0 f) {μ : ℝ} {z : H} (hz : f z ≠ ⊤) :
    (f z + ((μ⁻¹ : ℝ) : EReal) * halfNormSq z).toReal =
      (f z).toReal + μ⁻¹ * ((2 : ℝ)⁻¹ * ‖z‖ ^ 2) := by
  set r : ℝ := (f z).toReal
  rw [(EReal.coe_toReal hz (hf.ne_bot z)).symm, halfNormSq_apply, ← EReal.coe_mul, ← EReal.coe_add,
    EReal.toReal_coe]

private lemma sum_wmul_add_quad_sub {s : Finset ι} {f : ι → H → EReal} {w : ι → ℝ} {μ : ℝ}
    (hf : ∀ i ∈ s, InGamma0 (f i)) (hw : ∀ i ∈ s, 0 < w i) (hμ : 0 < μ) (x : H) (y : ι → H) :
    (∑ i ∈ s, (w i : EReal) * (f i (y i) + ((μ⁻¹ : ℝ) : EReal) * halfNormSq (y i))) -
        ((μ⁻¹ : ℝ) : EReal) * halfNormSq x = (∑ i ∈ s, (w i : EReal) * f i (y i)) +
        (((2 * μ)⁻¹ * (∑ i ∈ s, w i * ‖y i‖ ^ 2 - ‖x‖ ^ 2) : ℝ) : EReal) := by
  by_cases hall : ∀ i ∈ s, f i (y i) ≠ ⊤
  · rw [sum_wmul_eq_coe s w _ (fun i hi ↦ .inr ⟨EReal.add_ne_bot_iff.2 ⟨(hf i hi).ne_bot _,
        coe_mul_ne_bot (inv_pos.2 hμ).le (halfNormSq_ne_bot _)⟩,
        EReal.add_ne_top (hall i hi) (coe_mul_ne_top (inv_pos.2 hμ).le (halfNormSq_ne_top _))⟩),
      sum_wmul_eq_coe s w _ (fun i hi ↦ .inr ⟨(hf i hi).ne_bot _, hall i hi⟩),
      halfNormSq_apply, ← EReal.coe_mul, ← EReal.coe_sub, ← EReal.coe_add, EReal.coe_eq_coe_iff]
    have htr : ∑ i ∈ s, w i * (f i (y i) + ((μ⁻¹ : ℝ) : EReal) * halfNormSq (y i)).toReal =
        (∑ i ∈ s, w i * (f i (y i)).toReal) + (μ⁻¹ * (2 : ℝ)⁻¹) * ∑ i ∈ s, w i * ‖y i‖ ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i hi ↦ by rw [toReal_add_quad (hf i hi) (hall i hi)]; ring
    rw [htr]; field_simp [hμ.ne']; ring
  · classical
    push Not at hall; obtain ⟨i₀, hi₀, htop⟩ := hall
    have hl := sum_wmul_eq_top_of_mem (a := fun i ↦ f i (y i) + ((μ⁻¹ : ℝ) : EReal) *
      halfNormSq (y i)) (fun i hi ↦ (hw i hi).le)
      (fun i hi ↦ EReal.add_ne_bot_iff.2 ⟨(hf i hi).ne_bot _, coe_mul_ne_bot (inv_pos.2 hμ).le
        (halfNormSq_ne_bot _)⟩) hi₀ (hw i₀ hi₀)
      (by rw [htop, halfNormSq_apply, ← EReal.coe_mul, EReal.top_add_coe])
    have hr := sum_wmul_eq_top_of_mem (fun i hi ↦ (hw i hi).le) (fun i hi ↦ (hf i hi).ne_bot _)
      hi₀ (hw i₀ hi₀) htop
    rw [hl, hr, halfNormSq_apply, ← EReal.coe_mul, EReal.top_sub_coe, EReal.top_add_coe]

private lemma parallelogram_quad_sum {s : Finset ι} {f : ι → H → EReal} {w : ι → ℝ} {μ : ℝ}
    (hf : ∀ i ∈ s, InGamma0 (f i)) (hw : ∀ i ∈ s, 0 < w i) (hμ : 0 < μ)
    {y₁ y₂ : ι → H} (h₁ : ∀ i ∈ s, f i (y₁ i) ≠ ⊤) (h₂ : ∀ i ∈ s, f i (y₂ i) ≠ ⊤) :
    (∀ i ∈ s, f i ((2 : ℝ)⁻¹ • (y₁ i + y₂ i)) ≠ ⊤) ∧
      (∑ i ∈ s, w i * (f i ((2 : ℝ)⁻¹ • (y₁ i + y₂ i)) +
          ((μ⁻¹ : ℝ) : EReal) * halfNormSq ((2 : ℝ)⁻¹ • (y₁ i + y₂ i))).toReal) +
        (8 * μ)⁻¹ * ∑ i ∈ s, w i * ‖y₁ i - y₂ i‖ ^ 2 ≤
        (2 : ℝ)⁻¹ * (∑ i ∈ s, w i * (f i (y₁ i) + ((μ⁻¹ : ℝ) : EReal) * halfNormSq (y₁ i)).toReal +
          ∑ i ∈ s, w i * (f i (y₂ i) + ((μ⁻¹ : ℝ) : EReal) * halfNormSq (y₂ i)).toReal) := by
  have hmid (i : ι) (hi : i ∈ s) : f i ((2 : ℝ)⁻¹ • (y₁ i + y₂ i)) ≤
      (((2 : ℝ)⁻¹ * (f i (y₁ i)).toReal + (2 : ℝ)⁻¹ * (f i (y₂ i)).toReal : ℝ) : EReal) := by
    simpa only [← smul_add] using TauCeti.le_coe_of_convex_epigraph (hf i hi).convex_epigraph
      (h₁ i hi) (h₂ i hi) (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num)
  have hm_top (i : ι) (hi : i ∈ s) : f i ((2 : ℝ)⁻¹ • (y₁ i + y₂ i)) ≠ ⊤ :=
    ne_top_of_le_ne_top (EReal.coe_ne_top _) (hmid i hi)
  refine ⟨hm_top, ?_⟩
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have hfm : (f i ((2 : ℝ)⁻¹ • (y₁ i + y₂ i))).toReal ≤
      (2 : ℝ)⁻¹ * (f i (y₁ i)).toReal + (2 : ℝ)⁻¹ * (f i (y₂ i)).toReal := by
    have := hmid i hi
    rwa [← EReal.coe_toReal (hm_top i hi) ((hf i hi).ne_bot _), EReal.coe_le_coe_iff] at this
  rw [toReal_add_quad (hf i hi) (hm_top i hi), toReal_add_quad (hf i hi) (h₁ i hi),
    toReal_add_quad (hf i hi) (h₂ i hi)]
  have hmn : ‖(2 : ℝ)⁻¹ • (y₁ i + y₂ i)‖ ^ 2 = (4 : ℝ)⁻¹ * ‖y₁ i + y₂ i‖ ^ 2 := by
    simp only [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹), mul_pow]; norm_num
  have hq : μ⁻¹ * ((2 : ℝ)⁻¹ * ‖(2 : ℝ)⁻¹ • (y₁ i + y₂ i)‖ ^ 2) + (8 * μ)⁻¹ * ‖y₁ i - y₂ i‖ ^ 2 =
      (2 : ℝ)⁻¹ * (μ⁻¹ * ((2 : ℝ)⁻¹ * ‖y₁ i‖ ^ 2) + μ⁻¹ * ((2 : ℝ)⁻¹ * ‖y₂ i‖ ^ 2)) := by
    rw [hmn, show ‖y₁ i + y₂ i‖ ^ 2 = 2 * ‖y₁ i‖ ^ 2 + 2 * ‖y₂ i‖ ^ 2 - ‖y₁ i - y₂ i‖ ^ 2 by
      linarith [parallelogram_law_with_norm ℝ (y₁ i) (y₂ i)]]; field_simp [hμ.ne']; ring
  nlinarith [hw i hi]

end VariationalReformulation

section NormedVariationalHelpers
variable {ι H : Type*} [NormedAddCommGroup H]

private lemma lsc_sum_wmul_le {s : Finset ι} {g : ι → H → EReal} {w : ι → ℝ} {v : ℝ}
    (hg : ∀ i ∈ s, LowerSemicontinuous (g i)) (hbot : ∀ i ∈ s, ∀ z, g i z ≠ ⊥)
    (hw : ∀ i ∈ s, 0 < w i) (hw1 : ∑ i ∈ s, w i = 1) {seq : ℕ → ι → H} {y : ι → H}
    (hlim : ∀ i ∈ s, Tendsto (fun n ↦ seq n i) atTop (𝓝 (y i)))
    (hfin : ∀ n, ∀ i ∈ s, g i (seq n i) ≠ ⊤)
    (hle : ∀ n, ∑ i ∈ s, w i * (g i (seq n i)).toReal ≤ v) :
    ∑ i ∈ s, (w i : EReal) * g i (y i) ≤ (v : EReal) := by
  classical
  by_contra hgt; push Not at hgt
  have hex_a : ∃ a : ι → ℝ, (∀ i ∈ s, (a i : EReal) < g i (y i)) ∧ v < ∑ i ∈ s, w i * a i := by
    by_cases hall : ∀ i ∈ s, g i (y i) ≠ ⊤
    · have hv_lt : v < ∑ i ∈ s, w i * (g i (y i)).toReal := by
        rwa [sum_wmul_eq_coe s w _ fun i hi ↦ .inr ⟨hbot i hi _, hall i hi⟩,
          EReal.coe_lt_coe_iff] at hgt
      set δ : ℝ := (∑ i ∈ s, w i * (g i (y i)).toReal - v) / 2
      have hδ : 0 < δ := by positivity
      refine ⟨fun i ↦ (g i (y i)).toReal - δ, fun i hi ↦ ?_, ?_⟩
      · set r : ℝ := (g i (y i)).toReal
        rw [(EReal.coe_toReal (hall i hi) (hbot i hi _)).symm, EReal.coe_lt_coe_iff]
        dsimp; linarith
      · simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw1, one_mul]
        dsimp only [δ]; linarith
    · push Not at hall; obtain ⟨i₀, hi₀, htop⟩ := hall
      let a₀ : ι → ℝ := fun i ↦ if g i (y i) = ⊤ then 0 else (g i (y i)).toReal - 1
      let c₀ : ℝ := (w i₀)⁻¹ * (v + 1 - ∑ j ∈ s.erase i₀, w j * a₀ j)
      refine ⟨fun i ↦ if i = i₀ then c₀ else a₀ i, fun i hi ↦ ?_, ?_⟩
      · by_cases heq : i = i₀
        · subst heq; simp [htop, EReal.coe_lt_top]
        · simp only [heq, ↓reduceIte, a₀]; split_ifs with ht
          · rw [ht]; exact EReal.coe_lt_top _
          · set r : ℝ := (g i (y i)).toReal
            rw [(EReal.coe_toReal ht (hbot i hi _)).symm, EReal.coe_lt_coe_iff]; linarith
      · rw [← Finset.add_sum_erase s _ hi₀]; simp only [↓reduceIte]
        rw [Finset.sum_congr rfl fun j hj ↦ by rw [ite_eq_right (Finset.ne_of_mem_erase hj)],
          show w i₀ * c₀ = v + 1 - ∑ j ∈ s.erase i₀, w j * a₀ j from
            mul_inv_cancel_left₀ (hw i₀ hi₀).ne' _]; linarith
  obtain ⟨a, ha_lt, ha_sum⟩ := hex_a
  obtain ⟨n, hn⟩ := (eventually_all_finset s |>.2 fun i hi ↦
    (hlim i hi).eventually ((hg i hi) (y i) (a i) (ha_lt i hi))).exists
  have hgt_n : v < ∑ i ∈ s, w i * (g i (seq n i)).toReal := ha_sum.trans_le <|
    Finset.sum_le_sum fun i hi ↦ by
      have hlt : (a i : EReal) < g i (seq n i) := hn i hi
      rw [← EReal.coe_toReal (hfin n i hi) (hbot i hi _), EReal.coe_lt_coe_iff] at hlt
      exact mul_le_mul_of_nonneg_left hlt.le (hw i hi).le
  linarith [hle n]

private lemma tendsto_sum_smul {s : Finset ι} {w : ι → ℝ} {seq : ℕ → ι → H} {y : ι → H}
    [Module ℝ H] [ContinuousSMul ℝ H]
    (hlim : ∀ i ∈ s, Tendsto (fun n ↦ seq n i) atTop (𝓝 (y i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, w i • seq n i) atTop (𝓝 (∑ i ∈ s, w i • y i)) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a t _ ih =>
    simp_rw [Finset.sum_cons]
    exact ((hlim a (Finset.mem_cons_self a t)).const_smul (w a)).add
      (ih fun i hi ↦ hlim i (Finset.mem_cons_of_mem hi))

end NormedVariationalHelpers

section VariationalReformulation
variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

section CompleteVariational
variable [CompleteSpace H]

private lemma proximalAverage_step {s : Finset ι} {f : ι → H → EReal} {w : ι → ℝ} {μ : ℝ}
    (hf : ∀ i ∈ s, InGamma0 (f i)) (hw : ∀ i ∈ s, 0 < w i) (hw1 : ∑ i ∈ s, w i = 1)
    (hμ : 0 < μ) {x : H} (hx : proximalAverage s f w μ x ≠ ⊤) :
    ∃ (z : ℕ → H) (seq : ℕ → ι → H), Tendsto z atTop (𝓝 x) ∧
      ∀ n, (proximalAverage s f w μ (z n) + ((μ⁻¹ : ℝ) : EReal) * halfNormSq (z n) ≤
          proximalAverage s f w μ x + ((μ⁻¹ : ℝ) : EReal) * halfNormSq x) ∧
        (proximalAverage s f w μ (z n) + ((μ⁻¹ : ℝ) : EReal) * halfNormSq (z n) ≠ ⊤) ∧
        (∑ i ∈ s, w i • seq n i = z n) ∧ (∀ i ∈ s, f i (seq n i) ≠ ⊤) ∧
        (∑ i ∈ s, w i * (f i (seq n i) + ((μ⁻¹ : ℝ) : EReal) * halfNormSq (seq n i)).toReal =
          (proximalAverage s f w μ (z n) + ((μ⁻¹ : ℝ) : EReal) * halfNormSq (z n)).toReal) := by
  have hμinv : 0 < μ⁻¹ := inv_pos.2 hμ; have hw0 : ∀ i ∈ s, 0 ≤ w i := fun i hi ↦ (hw i hi).le
  let τ : ℝ≥0 := ⟨μ, hμ.le⟩; let τinv : ℝ≥0 := ⟨μ⁻¹, hμinv.le⟩
  have hτ : 0 < τ := NNReal.coe_pos.1 hμ; have hτinv : 0 < τinv := NNReal.coe_pos.1 hμinv
  let h : H → EReal := fun z ↦ proximalAverage s f w μ z + ((μ⁻¹ : ℝ) : EReal) * halfNormSq z
  have hh_g : InGamma0 h := (inGamma0_proximalAverage hf hw0 hw1 hμ).add_coe_mul_halfNormSq hμinv.le
  let ψ : H → EReal := fun u ↦ ∑ i ∈ s, (w i : EReal) *
    moreauYosida (fenchelConjugate (innerₗ H) (f i)) τinv u
  have hψ_g : InGamma0 ψ :=
    inGamma0_weighted_sum_moreauYosida (fun i hi ↦ (hf i hi).fenchelConjugate) hw0 hτinv
  have hψ_coe (u : H) : ψ u = ((∑ i ∈ s, w i * (moreauYosida (fenchelConjugate (innerₗ H) (f i))
      τinv u).toReal : ℝ) : EReal) :=
    sum_wmul_eq_coe s w _ fun i hi ↦ .inr (moreauYosida_fin (hf i hi).fenchelConjugate hτinv u)
  have hh_eq_conj : h = fenchelConjugate (innerₗ H) ψ := by
    ext z; have hcoe : ((μ⁻¹ : ℝ) : EReal) * halfNormSq z =
        ((μ⁻¹ * ((2 : ℝ)⁻¹ * ‖z‖ ^ 2) : ℝ) : EReal) := by rw [halfNormSq_apply, ← EReal.coe_mul]
    change proximalAverage s f w μ z + ((μ⁻¹ : ℝ) : EReal) * halfNormSq z = _
    rw [proximalAverage_apply, hcoe, EReal.sub_add_cancel]; congr 1; ext u
    exact Finset.sum_congr rfl fun i hi ↦ by
      rw [fenchelConjugate_add_inv_mul_halfNormSq_eq_moreauYosida (hf i hi) hμ u]
  have hhx_top : h x ≠ ⊤ := EReal.add_ne_top hx (coe_mul_ne_top hμinv.le (halfNormSq_ne_top x))
  set v : ℝ := (h x).toReal
  have hv : h x = (v : EReal) := (EReal.coe_toReal hhx_top (hh_g.ne_bot x)).symm
  let t : ℕ → ℝ≥0 := fun n ↦ ⟨(n + 1 : ℝ)⁻¹, (inv_pos.2 (Nat.cast_add_one_pos n)).le⟩
  have ht_pos (n : ℕ) : 0 < t n := NNReal.coe_pos.1 (inv_pos.2 (Nat.cast_add_one_pos n))
  let z : ℕ → H := fun n ↦ proximalOp h (t n) x
  let u : ℕ → H := fun n ↦ ((t n : ℝ)⁻¹) • (x - z n)
  let seq : ℕ → ι → H := fun n i ↦ proximalOp (f i) τ (μ • u n)
  have hzn_le (n : ℕ) : (h (z n) ≤ h x ∧ h (z n) ≠ ⊤) ∧
      ‖x - z n‖ ^ 2 ≤ 2 * (n + 1 : ℝ)⁻¹ * (v + (ψ 0).toReal) := by
    have hmy : moreauYosida h (t n) x ≤ h x := by
      rw [TauCeti.moreauYosida_eq_iInf]; exact (iInf_le _ x).trans (by simp)
    have hmy_fin := moreauYosida_fin hh_g (ht_pos n) x
    have htr_le : (moreauYosida h (t n) x).toReal ≤ v := by
      rwa [← EReal.coe_toReal hmy_fin.2 hmy_fin.1, hv, EReal.coe_le_coe_iff] at hmy
    have hdec := toReal_moreauYosida_eq hh_g.isProperPotential hh_g.convex_epigraph
      hh_g.lowerSemicontinuous (ht_pos n) x
    have hzn_top : h (z n) ≠ ⊤ := apply_proximalOp_ne_top hh_g.isProperPotential
      hh_g.convex_epigraph hh_g.lowerSemicontinuous (ht_pos n) x
    have hlb : -((ψ 0).toReal) ≤ (h (z n)).toReal := by
      have hsub := TauCeti.sub_le_fenchelConjugate (innerₗ H) ψ 0 (z n)
      rw [← hh_eq_conj, innerₗ_apply_apply, inner_zero_left, hψ_coe 0,
        ← EReal.coe_toReal hzn_top (hh_g.ne_bot _), ← EReal.coe_sub, EReal.coe_le_coe_iff] at hsub
      simpa only [hψ_coe 0, EReal.toReal_coe, zero_sub] using hsub
    have hdec' : (moreauYosida h (t n) x).toReal =
        (h (z n)).toReal + ‖x - z n‖ ^ 2 / (2 * (n + 1 : ℝ)⁻¹) := hdec
    have hpos : (0 : ℝ) < 2 * (n + 1 : ℝ)⁻¹ := by positivity
    refine ⟨⟨by rw [hv, ← EReal.coe_toReal hzn_top (hh_g.ne_bot _), EReal.coe_le_coe_iff]
                nlinarith [div_nonneg (sq_nonneg ‖x - z n‖) hpos.le], hzn_top⟩, ?_⟩
    exact (div_le_iff₀ hpos).1 (by linarith) |>.trans_eq (mul_comm _ _)
  refine ⟨z, seq, ?_, fun n ↦ ?_⟩
  · rw [Metric.tendsto_atTop]; intro ε hε
    set M : ℝ := max 1 (v + (ψ 0).toReal)
    have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (show 0 < ε ^ 2 / (2 * M) by positivity)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hle1 : (n + 1 : ℝ)⁻¹ ≤ (N + 1 : ℝ)⁻¹ :=
      inv_anti₀ (Nat.cast_add_one_pos N) (by exact_mod_cast Nat.add_le_add_right hn 1)
    have hlt1 : (N + 1 : ℝ)⁻¹ < ε ^ 2 / (2 * M) := by simpa [one_div] using hN
    have hinv : (0 : ℝ) ≤ (n + 1 : ℝ)⁻¹ := (inv_pos.2 (Nat.cast_add_one_pos n)).le
    have h3 : 2 * (n + 1 : ℝ)⁻¹ * (v + (ψ 0).toReal) ≤ 2 * (N + 1 : ℝ)⁻¹ * M := by
      nlinarith [le_max_right (1 : ℝ) (v + (ψ 0).toReal)]
    have h4 : 2 * (ε ^ 2 / (2 * M)) * M = ε ^ 2 := by field_simp [hM.ne']
    rw [dist_eq_norm, norm_sub_rev]; nlinarith [norm_nonneg (x - z n), (hzn_le n).2]
  · have hzn_mem : z n ∈ subdifferential (innerₗ H) ψ (u n) :=
      hψ_g.mem_subdifferential_fenchelConjugate_iff.1 (hh_eq_conj ▸
        smul_sub_proximalOp_mem_subdifferential hh_g.isProperPotential hh_g.convex_epigraph
          hh_g.lowerSemicontinuous (ht_pos n) x)
    have hgrad_i (i : ι) (hi : i ∈ s) : (τinv : ℝ)⁻¹ • (u n - proximalOp
        (fenchelConjugate (innerₗ H) (f i)) τinv (u n)) = seq n i := by
      have hmd := moreau_decomposition_proximalOp (hf i hi).isProperPotential
        (hf i hi).convex_epigraph (hf i hi).lowerSemicontinuous hτ (μ • u n)
      rw [show τ⁻¹ = τinv from nnreal_mk_inv hμ,
        show ((τ : ℝ)⁻¹ • (μ • u n)) = u n from inv_smul_smul₀ hμ.ne' (u n)] at hmd
      change (μ⁻¹)⁻¹ • _ = proximalOp (f i) τ (μ • u n)
      rw [inv_inv, smul_sub]; exact sub_eq_of_eq_add hmd
    have hψr : (fun w0 ↦ (ψ w0).toReal) = fun w0 ↦ ∑ i ∈ s, w i * (moreauYosida
        (fenchelConjugate (innerₗ H) (f i)) τinv w0).toReal :=
      funext fun w0 ↦ by rw [hψ_coe w0, EReal.toReal_coe]
    have hfd : HasFDerivAt (fun w0 ↦ (ψ w0).toReal)
        (InnerProductSpace.toDual ℝ H (∑ i ∈ s, w i • seq n i)) (u n) := by
      rw [hψr]; have h1 := HasFDerivAt.fun_sum fun i hi ↦ ((hasGradientAt_toReal_moreauYosida
        (hf i hi).fenchelConjugate.isProperPotential (hf i hi).fenchelConjugate.convex_epigraph
        (hf i hi).fenchelConjugate.lowerSemicontinuous hτinv (u n)).hasFDerivAt.const_mul (w i))
      convert h1 using 1; rw [map_sum]
      exact Finset.sum_congr rfl fun i hi ↦ by rw [← hgrad_i i hi, map_smul]
    have hsum_eq : ∑ i ∈ s, w i • seq n i = z n := (InnerProductSpace.toDual ℝ H).injective <|
      hfd.unique (TauCeti.hasGradientAt_toReal_of_mem_subdifferential hzn_mem
        (Eventually.of_forall fun w0 ↦ by rw [hψ_coe w0]; exact EReal.coe_ne_top _)
        hfd.differentiableAt).hasFDerivAt
    have hfin_i (i : ι) (hi : i ∈ s) : f i (seq n i) ≠ ⊤ :=
      apply_proximalOp_ne_top (hf i hi).isProperPotential (hf i hi).convex_epigraph
        (hf i hi).lowerSemicontinuous hτ (μ • u n)
    refine ⟨(hzn_le n).1.1, (hzn_le n).1.2, hsum_eq, hfin_i, ?_⟩
    have hterm (i : ι) (hi : i ∈ s) : (f i (seq n i) + ((μ⁻¹ : ℝ) : EReal) *
        halfNormSq (seq n i)).toReal + (moreauYosida (fenchelConjugate (innerₗ H) (f i))
          τinv (u n)).toReal = ⟪seq n i, u n⟫_ℝ := by
      have hmy1 := toReal_moreauYosida_eq (hf i hi).isProperPotential (hf i hi).convex_epigraph
        (hf i hi).lowerSemicontinuous hτ (μ • u n)
      have hdec := toReal_moreauYosida_add_fenchelConjugate (hf i hi).isProperPotential
        (hf i hi).convex_epigraph (hf i hi).lowerSemicontinuous hτ (μ • u n)
      rw [show τ⁻¹ = τinv from nnreal_mk_inv hμ,
        show ((τ : ℝ)⁻¹ • (μ • u n)) = u n from inv_smul_smul₀ hμ.ne' (u n)] at hdec
      have hgtr := toReal_add_quad (hf i hi) (hfin_i i hi) (μ := μ)
      have hnorm : ‖μ • u n‖ ^ 2 / (2 * μ) - ‖μ • u n - seq n i‖ ^ 2 / (2 * μ) =
          ⟪seq n i, u n⟫_ℝ - μ⁻¹ * ((2 : ℝ)⁻¹ * ‖seq n i‖ ^ 2) := by
        rw [← sub_div, norm_sub_sq_real, real_inner_smul_left, real_inner_comm (u n)]
        field_simp [hμ.ne']; ring
      change _ = (f i (seq n i)).toReal + ‖μ • u n - seq n i‖ ^ 2 / (2 * μ) at hmy1
      change _ + _ = ‖μ • u n‖ ^ 2 / (2 * μ) at hdec; linarith
    have hfy_ψ : (ψ (u n)).toReal + (h (z n)).toReal = ⟪u n, z n⟫_ℝ := by
      simpa only [← hh_eq_conj, innerₗ_apply_apply] using
        TauCeti.toReal_add_toReal_fenchelConjugate_eq_of_mem_subdifferential (innerₗ H) hzn_mem
    have h1 : (∑ i ∈ s, w i * (f i (seq n i) + ((μ⁻¹ : ℝ) : EReal) * halfNormSq (seq n i)).toReal)
        + (ψ (u n)).toReal = ⟪z n, u n⟫_ℝ := by
      rw [hψ_coe (u n), EReal.toReal_coe, ← Finset.sum_add_distrib, ← hsum_eq, sum_inner]
      exact Finset.sum_congr rfl fun i hi ↦ by rw [← mul_add, hterm i hi, real_inner_smul_left]
    rw [real_inner_comm] at h1; linarith

/-- **Exact attainment and uniqueness on $s$** for the infimum defining $p_\mu(\mathbf{f}, w)(x)$
whenever $x \in \mathrm{dom}\, p_\mu(\mathbf{f}, w)$. -/
theorem exists_attained_proximalAverage {s : Finset ι} {f : ι → H → EReal} {w : ι → ℝ} {μ : ℝ}
    (hf : ∀ i ∈ s, InGamma0 (f i)) (hw : ∀ i ∈ s, 0 < w i) (hw1 : ∑ i ∈ s, w i = 1)
    (hμ : 0 < μ) {x : H} (hx : proximalAverage s f w μ x ≠ ⊤) :
    ∃ y : ι → H, ∑ i ∈ s, w i • y i = x ∧ (∀ i ∈ s, f i (y i) ≠ ⊤) ∧
      proximalAverage s f w μ x = (∑ i ∈ s, (w i : EReal) * f i (y i)) +
          (((2 * μ)⁻¹ * (∑ i ∈ s, w i * ‖y i‖ ^ 2 - ‖x‖ ^ 2) : ℝ) : EReal) ∧
      ∀ y' : ι → H, ∑ i ∈ s, w i • y' i = x →
        proximalAverage s f w μ x = (∑ i ∈ s, (w i : EReal) * f i (y' i)) +
            (((2 * μ)⁻¹ * (∑ i ∈ s, w i * ‖y' i‖ ^ 2 - ‖x‖ ^ 2) : ℝ) : EReal) →
        ∀ i ∈ s, y' i = y i := by
  classical
  have hμinv : 0 < μ⁻¹ := inv_pos.2 hμ; have hw0 : ∀ i ∈ s, 0 ≤ w i := fun i hi ↦ (hw i hi).le
  let g : ι → H → EReal := fun i z ↦ f i z + ((μ⁻¹ : ℝ) : EReal) * halfNormSq z
  have hg (i : ι) (hi : i ∈ s) : InGamma0 (g i) := (hf i hi).add_coe_mul_halfNormSq hμinv.le
  let h : H → EReal := fun z ↦ proximalAverage s f w μ z + ((μ⁻¹ : ℝ) : EReal) * halfNormSq z
  have hh_g : InGamma0 h := (inGamma0_proximalAverage hf hw0 hw1 hμ).add_coe_mul_halfNormSq hμinv.le
  have hhx_top : h x ≠ ⊤ := EReal.add_ne_top hx (coe_mul_ne_top hμinv.le (halfNormSq_ne_top x))
  set v : ℝ := (h x).toReal
  have hv : h x = (v : EReal) := (EReal.coe_toReal hhx_top (hh_g.ne_bot x)).symm
  have hh_le {z : H} {y : ι → H} (hy : ∑ i ∈ s, w i • y i = z) :
      h z ≤ ∑ i ∈ s, (w i : EReal) * g i (y i) := by
    have hle := proximalAverage_le_of_sum_smul_eq hf hw0 hμ hy
    rw [← sum_wmul_add_quad_sub hf hw hμ z y] at hle
    have h2 := add_le_add hle (le_refl (((μ⁻¹ : ℝ) : EReal) * halfNormSq z))
    rwa [halfNormSq_apply, ← EReal.coe_mul, EReal.sub_add_cancel] at h2
  obtain ⟨z, seq, hz_tend, hprops⟩ := proximalAverage_step hf hw hw1 hμ hx
  have hzn_tr (n : ℕ) : (h (z n)).toReal ≤ v := by
    have h1 : h (z n) ≤ h x := (hprops n).1; have htop : h (z n) ≠ ⊤ := (hprops n).2.1
    rwa [← EReal.coe_toReal htop (hh_g.ne_bot _), hv, EReal.coe_le_coe_iff] at h1
  have hcauchy (i : ι) (hi : i ∈ s) : CauchySeq (fun n ↦ seq n i) := by
    rw [Metric.cauchySeq_iff]; intro ε hε
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (hh_g.lowerSemicontinuous x _
      (show ((v - w i * ε ^ 2 / (8 * μ) : ℝ) : EReal) < h x by
        rw [hv, EReal.coe_lt_coe_iff]; have := hw i hi
        linarith [show 0 < w i * ε ^ 2 / (8 * μ) by positivity]))
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hz_tend δ hδ
    refine ⟨N, fun n hn k hk ↦ ?_⟩
    let m := fun j ↦ (2 : ℝ)⁻¹ • (seq n j + seq k j)
    have hm_sum : ∑ j ∈ s, w j • m j = (2 : ℝ)⁻¹ • (z n + z k) := by
      simp only [m, smul_add, smul_comm (w _) (2⁻¹ : ℝ), Finset.sum_add_distrib, ← Finset.smul_sum,
        (hprops n).2.2.1, (hprops k).2.2.1]
    have hm_ball : dist ((2 : ℝ)⁻¹ • (z n + z k)) x < δ := by
      rw [dist_eq_norm, show (2 : ℝ)⁻¹ • (z n + z k) - x =
          (2 : ℝ)⁻¹ • ((z n - x) + (z k - x)) by module,
        norm_smul, Real.norm_of_nonneg (by norm_num)]
      have h1 : ‖z n - x‖ < δ := by simpa [dist_eq_norm] using hN n hn
      have h2 : ‖z k - x‖ < δ := by simpa [dist_eq_norm] using hN k hk
      linarith [norm_add_le (z n - x) (z k - x)]
    obtain ⟨hm_fin, hpar⟩ := parallelogram_quad_sum hf hw hμ (hprops n).2.2.2.1 (hprops k).2.2.2.1
    have hlow : v - w i * ε ^ 2 / (8 * μ) < ∑ j ∈ s, w j * (g j (m j)).toReal := by
      have h1 := (hball hm_ball).trans_le (hh_le hm_sum)
      rwa [sum_wmul_eq_coe s w _ fun j hj ↦ .inr ⟨(hg j hj).ne_bot _,
        EReal.add_ne_top (hm_fin j hj) (coe_mul_ne_top hμinv.le (halfNormSq_ne_top _))⟩,
        EReal.coe_lt_coe_iff] at h1
    change ∑ j ∈ s, w j * (g j (m j)).toReal + _ ≤ (2 : ℝ)⁻¹ * (_ + _) at hpar
    rw [(hprops n).2.2.2.2, (hprops k).2.2.2.2] at hpar
    change _ ≤ (2 : ℝ)⁻¹ * ((h (z n)).toReal + (h (z k)).toReal) at hpar
    have hterm : w i * ‖seq n i - seq k i‖ ^ 2 ≤ ∑ j ∈ s, w j * ‖seq n j - seq k j‖ ^ 2 :=
      Finset.single_le_sum (f := fun j ↦ w j * ‖seq n j - seq k j‖ ^ 2)
        (fun j hj ↦ mul_nonneg (hw j hj).le (sq_nonneg _)) hi
    have hinv_pos : (0 : ℝ) < (8 * μ)⁻¹ := by positivity
    have hsq1 : (8 * μ)⁻¹ * (w i * ‖seq n i - seq k i‖ ^ 2) < (8 * μ)⁻¹ * (w i * ε ^ 2) := by
      have : w i * ε ^ 2 / (8 * μ) = (8 * μ)⁻¹ * (w i * ε ^ 2) := by ring
      nlinarith [hzn_tr n, hzn_tr k, mul_le_mul_of_nonneg_left hterm hinv_pos.le]
    have hsq2 : ‖seq n i - seq k i‖ ^ 2 < ε ^ 2 :=
      lt_of_mul_lt_mul_left (lt_of_mul_lt_mul_left hsq1 hinv_pos.le) (hw i hi).le
    rw [dist_eq_norm]; nlinarith [norm_nonneg (seq n i - seq k i)]
  choose lim hlim using fun i (hi : i ∈ s) ↦ cauchySeq_tendsto_of_complete (hcauchy i hi)
  let y : ι → H := fun i ↦ if hi : i ∈ s then lim i hi else 0
  have hy_lim (i : ι) (hi : i ∈ s) : Tendsto (fun n ↦ seq n i) atTop (𝓝 (y i)) := by
    simpa only [y, hi, ↓reduceDIte] using hlim i hi
  have hy_sum : ∑ i ∈ s, w i • y i = x := tendsto_nhds_unique
    (by have := tendsto_sum_smul (w := w) hy_lim; rwa [show (fun n ↦ ∑ i ∈ s, w i • seq n i) = z
      from funext fun n ↦ (hprops n).2.2.1] at this) hz_tend
  have hsum_le : ∑ i ∈ s, (w i : EReal) * g i (y i) ≤ (v : EReal) :=
    lsc_sum_wmul_le (fun i hi ↦ (hg i hi).lowerSemicontinuous) (fun i hi ↦ (hg i hi).ne_bot)
      hw hw1 hy_lim (fun n i hi ↦ EReal.add_ne_top ((hprops n).2.2.2.1 i hi)
        (coe_mul_ne_top hμinv.le (halfNormSq_ne_top _)))
      (fun n ↦ ((hprops n).2.2.2.2).le.trans (hzn_tr n))
  have hfin_of_le {u' : ι → H} (hu' : ∑ i ∈ s, (w i : EReal) * g i (u' i) ≤ (v : EReal)) :
      ∀ i ∈ s, f i (u' i) ≠ ⊤ := fun i hi htop ↦
    EReal.coe_ne_top v (top_le_iff.1 ((sum_wmul_eq_top_of_mem hw0 (fun j hj ↦ (hg j hj).ne_bot _)
      hi (hw i hi) (by change f i (u' i) + _ = ⊤; rw [htop, halfNormSq_apply, ← EReal.coe_mul,
        EReal.top_add_coe])) ▸ hu'))
  have hfin_y := hfin_of_le hsum_le
  have hh_eq_y : h x = ∑ i ∈ s, (w i : EReal) * g i (y i) :=
    le_antisymm (hh_le hy_sum) (hv.symm ▸ hsum_le)
  have hpx_eq : proximalAverage s f w μ x = (∑ i ∈ s, (w i : EReal) * f i (y i)) +
      (((2 * μ)⁻¹ * (∑ i ∈ s, w i * ‖y i‖ ^ 2 - ‖x‖ ^ 2) : ℝ) : EReal) := by
    rw [← sum_wmul_add_quad_sub hf hw hμ x y, ← hh_eq_y]
    simp only [h, halfNormSq_apply, ← EReal.coe_mul, EReal.add_sub_cancel_right]
  refine ⟨y, hy_sum, hfin_y, hpx_eq, fun y' hy'_sum hy'_eq i hi ↦ ?_⟩
  have hh_eq_y' : h x = ∑ j ∈ s, (w j : EReal) * g j (y' j) := by
    change proximalAverage s f w μ x + ((μ⁻¹ : ℝ) : EReal) * halfNormSq x = _
    rw [hy'_eq, ← sum_wmul_add_quad_sub hf hw hμ x y', halfNormSq_apply, ← EReal.coe_mul,
      EReal.sub_add_cancel]
  have hfin_y' := hfin_of_le (hh_eq_y'.symm.trans_le hv.le)
  let m := fun j ↦ (2 : ℝ)⁻¹ • (y' j + y j)
  have hm_sum : ∑ j ∈ s, w j • m j = x := by
    simp only [m, smul_add, smul_comm (w _) (2⁻¹ : ℝ), Finset.sum_add_distrib, ← Finset.smul_sum,
      hy'_sum, hy_sum, ← add_smul]; norm_num
  obtain ⟨hm_fin, hpar⟩ := parallelogram_quad_sum hf hw hμ hfin_y' hfin_y
  have hm_ge : v ≤ ∑ j ∈ s, w j * (g j (m j)).toReal := by
    have h1 := hv ▸ hh_le hm_sum
    rwa [sum_wmul_eq_coe s w _ fun j hj ↦ .inr ⟨(hg j hj).ne_bot _,
      EReal.add_ne_top (hm_fin j hj) (coe_mul_ne_top hμinv.le (halfNormSq_ne_top _))⟩,
      EReal.coe_le_coe_iff] at h1
  have htr {u' : ι → H} (hu'_eq : h x = ∑ j ∈ s, (w j : EReal) * g j (u' j))
      (hu'_fin : ∀ j ∈ s, f j (u' j) ≠ ⊤) : ∑ j ∈ s, w j * (g j (u' j)).toReal = v := by
    have := hu'_eq.symm.trans hv
    rwa [sum_wmul_eq_coe s w _ fun j hj ↦ .inr ⟨(hg j hj).ne_bot _,
      EReal.add_ne_top (hu'_fin j hj) (coe_mul_ne_top hμinv.le (halfNormSq_ne_top _))⟩,
      EReal.coe_eq_coe_iff] at this
  change ∑ j ∈ s, w j * (g j (m j)).toReal + _ ≤
    (2 : ℝ)⁻¹ * (∑ j ∈ s, w j * (g j (y' j)).toReal + ∑ j ∈ s, w j * (g j (y j)).toReal) at hpar
  rw [htr hh_eq_y' hfin_y', htr hh_eq_y hfin_y] at hpar
  have hterm : w i * ‖y' i - y i‖ ^ 2 ≤ 0 :=
    (Finset.single_le_sum (f := fun j ↦ w j * ‖y' j - y j‖ ^ 2)
      (fun j hj ↦ mul_nonneg (hw j hj).le (sq_nonneg _)) hi).trans
      (by nlinarith [inv_pos.2 (show (0 : ℝ) < 8 * μ by positivity)])
  exact sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1
    (le_antisymm (nonpos_of_mul_nonpos_right hterm (hw i hi)) (sq_nonneg _))))

/-- **Variational / infimal-convolution reformulation of `proximalAverage`**. -/
theorem proximalAverage_eq_iInf {s : Finset ι} {f : ι → H → EReal} {w : ι → ℝ} {μ : ℝ}
    (hf : ∀ i ∈ s, InGamma0 (f i)) (hw : ∀ i ∈ s, 0 < w i) (hw1 : ∑ i ∈ s, w i = 1)
    (hμ : 0 < μ) (x : H) :
    proximalAverage s f w μ x = ⨅ (y : ι → H) (_ : ∑ i ∈ s, w i • y i = x),
      ((∑ i ∈ s, (w i : EReal) * f i (y i)) +
        (((2 * μ)⁻¹ * (∑ i ∈ s, w i * ‖y i‖ ^ 2 - ‖x‖ ^ 2) : ℝ) : EReal)) := by
  refine le_antisymm (le_iInf fun y ↦ le_iInf fun hy ↦
    proximalAverage_le_of_sum_smul_eq hf (fun i hi ↦ (hw i hi).le) hμ hy) ?_
  by_cases hx : proximalAverage s f w μ x = ⊤
  · rw [hx]; exact le_top
  · obtain ⟨y, hy_sum, _, hy_eq, _⟩ := exists_attained_proximalAverage hf hw hw1 hμ hx
    rw [hy_eq]; exact iInf₂_le y hy_sum

/-- **Exact effective domain of `proximalAverage`**:
$\mathrm{dom}\, p_\mu(\mathbf{f}, w) = \sum_{i \in s} w_i \mathrm{dom}\, f_i$. -/
theorem effDom_proximalAverage {s : Finset ι} {f : ι → H → EReal} {w : ι → ℝ} {μ : ℝ}
    (hf : ∀ i ∈ s, InGamma0 (f i)) (hw : ∀ i ∈ s, 0 < w i) (hw1 : ∑ i ∈ s, w i = 1)
    (hμ : 0 < μ) : {x : H | proximalAverage s f w μ x ≠ ⊤} =
      {x : H | ∃ y : ι → H, (∀ i ∈ s, f i (y i) ≠ ⊤) ∧ ∑ i ∈ s, w i • y i = x} := by
  ext x; constructor
  · intro hx; obtain ⟨y, hy_sum, hy_fin, _⟩ := exists_attained_proximalAverage hf hw hw1 hμ hx
    exact ⟨y, hy_fin, hy_sum⟩
  · rintro ⟨y, hy_fin, hy_sum⟩
    exact ne_top_of_le_ne_top (EReal.add_ne_top (sum_ereal_ne_top s _ fun i hi ↦
      coe_mul_ne_top (hw i hi).le (hy_fin i hi)) (EReal.coe_ne_top _))
      (proximalAverage_le_of_sum_smul_eq hf (fun i hi ↦ (hw i hi).le) hμ hy_sum)

private lemma exists_base_ne_top_proximalAverage {s : Finset ι} {f : ι → H → EReal} {w : ι → ℝ}
    {μ : ℝ} (hf : ∀ i ∈ s, InGamma0 (f i)) (hw : ∀ i ∈ s, 0 ≤ w i) (hμ : 0 < μ)
    {i₀ : ι} (hi₀ : i₀ ∈ s) :
    ∃ b : H, ∀ u : H, f i₀ u ≠ ⊤ → proximalAverage s f w μ (w i₀ • u + b) ≠ ⊤ := by
  classical
  choose y hy using fun i (hi : i ∈ s) ↦ (hf i hi).exists_ne_top
  refine ⟨∑ i ∈ s.erase i₀, w i • (if hi : i ∈ s then y i hi else 0), fun u hu ↦ ?_⟩
  let y' : ι → H := fun i ↦ if i = i₀ then u else if hi : i ∈ s then y i hi else 0
  have hsum : ∑ i ∈ s, w i • y' i = w i₀ • u +
      ∑ i ∈ s.erase i₀, w i • (if hi : i ∈ s then y i hi else 0) := by
    rw [← Finset.add_sum_erase s _ hi₀]; simp only [y', ↓reduceIte]
    congr 1; exact Finset.sum_congr rfl fun i hi ↦ by simp [Finset.ne_of_mem_erase hi]
  refine ne_top_of_le_ne_top (EReal.add_ne_top (sum_ereal_ne_top s _ fun i hi ↦
    coe_mul_ne_top (hw i hi) ?_) (EReal.coe_ne_top _))
    (proximalAverage_le_of_sum_smul_eq hf hw hμ hsum)
  by_cases heq : i = i₀
  · subst heq; simp [y', hu]
  · simp [y', heq, hi, hy i hi]

/-- Dominance of nonempty interior of the effective domain under `proximalAverage`. -/
theorem nonempty_interior_effDom_proximalAverage {s : Finset ι} {f : ι → H → EReal} {w : ι → ℝ}
    {μ : ℝ} (hf : ∀ i ∈ s, InGamma0 (f i)) (hw : ∀ i ∈ s, 0 ≤ w i) (hμ : 0 < μ) {i₀ : ι}
    (hi₀ : i₀ ∈ s) (hwi₀ : 0 < w i₀) (hint : (interior {x : H | f i₀ x ≠ ⊤}).Nonempty) :
    (interior {x : H | proximalAverage s f w μ x ≠ ⊤}).Nonempty := by
  obtain ⟨x₀, hx₀⟩ := hint; obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 isOpen_interior x₀ hx₀
  obtain ⟨b, hb⟩ := exists_base_ne_top_proximalAverage hf hw hμ hi₀
  refine ⟨w i₀ • x₀ + b, mem_interior.2 ⟨Metric.ball (w i₀ • x₀ + b) (w i₀ * r), fun x hx ↦ ?_,
    Metric.isOpen_ball, Metric.mem_ball_self (by positivity)⟩⟩
  let u : H := x₀ + (w i₀)⁻¹ • (x - (w i₀ • x₀ + b))
  have hu : u ∈ Metric.ball x₀ r := by
    simp only [u, Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (inv_pos.2 hwi₀).le]
    have := mul_lt_mul_of_pos_left (show ‖x - (w i₀ • x₀ + b)‖ < w i₀ * r by
      simpa [Metric.mem_ball, dist_eq_norm] using hx) (inv_pos.2 hwi₀)
    rwa [← mul_assoc, inv_mul_cancel₀ hwi₀.ne', one_mul] at this
  have hx_eq : w i₀ • u + b = x := by simp only [u, smul_add, smul_inv_smul₀ hwi₀.ne']; abel
  exact hx_eq ▸ hb u (interior_subset (hball hu))

/-- Dominance of full effective domain under `proximalAverage`. -/
theorem effDom_proximalAverage_eq_univ {s : Finset ι} {f : ι → H → EReal} {w : ι → ℝ} {μ : ℝ}
    (hf : ∀ i ∈ s, InGamma0 (f i)) (hw : ∀ i ∈ s, 0 ≤ w i) (hμ : 0 < μ) {i₀ : ι}
    (hi₀ : i₀ ∈ s) (hwi₀ : 0 < w i₀) (hfull : ∀ x : H, f i₀ x ≠ ⊤) (x : H) :
    proximalAverage s f w μ x ≠ ⊤ := by
  obtain ⟨b, hb⟩ := exists_base_ne_top_proximalAverage hf hw hμ hi₀
  have hx_eq : w i₀ • ((w i₀)⁻¹ • (x - b)) + b = x := by
    rw [smul_inv_smul₀ hwi₀.ne', sub_add_cancel]
  exact hx_eq ▸ hb _ (hfull _)

end CompleteVariational
end VariationalReformulation

end VariationalAnalysis
