module

public import PaperLib.Analysis.SpecialFunctions.HilferFractional.HilferDerivative
public import PaperLib.Analysis.SpecialFunctions.MittagLeffler
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.UniformSpace.Equicontinuity

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Function.JacobianOneDim
import TauCeti.Topology.ContinuousMap.Ascoli

/-!
# $\psi$-Riemann–Liouville Fractional Integrals and $\psi$-Weighted Banach Spaces

Develops fractional integration with respect to an admissible $C^1$ strictly increasing scale
function $\psi : \mathbb{R} \to \mathbb{R}$ on general real normed and Banach spaces $E$, together
with $\psi$-weighted continuous spaces $C_{\gamma; \psi}([a, b]; E)$, their bundled Banach space
carrier `PsiHilfer.PsiWeightedContinuousMap`, Jacobian diffeomorphism conjugation to classical
Riemann–Liouville integrals on $[\psi(a), \psi(b)]$, Arzelà–Ascoli relative compactness, Euler Beta
power rules, the fractional semigroup law, weighted operator norm bounds, Abel injectivity, and
exact Mittag-Leffler integral evaluation under standard Lean axioms.

## Main declarations

- `PsiHilfer.IsPsiScaleOn`, `PsiHilfer.IsPsiScaleOn.strictMonoOn`,
  `PsiHilfer.isPsiScaleOn_id`, `PsiHilfer.psiInvOn`, `PsiHilfer.psiInvOn_apply_self`,
  `PsiHilfer.apply_psiInvOn`, `PsiHilfer.continuousOn_psiInvOn`,
  `PsiHilfer.strictMonoOn_psiInvOn`: admissible $C^1$ scale functions and their inverse.
- `PsiHilfer.psiRiemannLiouvilleIntegral`, `PsiHilfer.PsiRiemannLiouvilleIntegrable`,
  `PsiHilfer.unitalPsiRiemannLiouvilleIntegral`,
  `PsiHilfer.psiRiemannLiouvilleIntegrable_iff_riemannLiouvilleIntegrable`,
  `PsiHilfer.psiRiemannLiouvilleIntegral_eq_riemannLiouvilleIntegral`,
  `PsiHilfer.unitalPsiRiemannLiouvilleIntegral_eq_unitalRiemannLiouvilleIntegral`:
  $\psi$-Riemann–Liouville fractional integrals and Jacobian conjugation.
- `PsiHilfer.MemPsiWeightedContinuousOn`, `PsiHilfer.psiWeightedContinuousNorm`,
  `PsiHilfer.memPsiWeightedContinuousOn_iff_comp_psiInvOn`,
  `PsiHilfer.psiWeightedContinuousNorm_eq_comp_psiInvOn`,
  `PsiHilfer.PsiWeightedContinuousMap`,
  `PsiHilfer.PsiWeightedContinuousMap.weightedProfileLinearIsometryEquiv`,
  `PsiHilfer.PsiWeightedContinuousMap.ofMem`,
  `PsiHilfer.PsiWeightedContinuousMap.isCompact_closure_of_bounded_of_equicontinuous`:
  $\psi$-weighted continuous spaces, bundled Banach carrier, and Arzelà–Ascoli compactness.
- `PsiHilfer.psiRiemannLiouvilleIntegral_sub_rpow`,
  `PsiHilfer.unitalPsiRiemannLiouvilleIntegral_sub_rpow`,
  `PsiHilfer.psiRiemannLiouvilleIntegral_comp_of_memPsiWeightedContinuousOn`,
  `PsiHilfer.memPsiWeightedContinuousOn_psiRiemannLiouvilleIntegral`,
  `PsiHilfer.psiWeightedContinuousNorm_psiRiemannLiouvilleIntegral_le`,
  `PsiHilfer.eqOn_zero_of_psiRiemannLiouvilleIntegral_eq_zero_of_memPsiWeightedContinuousOn`,
  `PsiHilfer.mul_psiRiemannLiouvilleIntegral_mittagLefflerOne`,
  `PsiHilfer.psiRiemannLiouvilleIntegral_mittagLefflerOne_of_ne_zero`: Beta power rules,
  semigroup law, weighted norm bounds, injectivity, and Mittag-Leffler integral evaluation.

## References

* Ashwini D. Mali, Kishor D. Kucche, *Nonlocal Boundary Value Problem for Generalized Hilfer
  Implicit Fractional Differential Equations*, arXiv:2001.08479 (2020) (source licensed under CC
  BY 4.0).
-/

public section

open Filter Function MeasureTheory Set
open scoped Topology Interval

namespace PsiHilfer

private lemma nhdsGT_le_nhdsWithin_Icc {a b : ℝ} (hab : a < b) : 𝓝[>] a ≤ 𝓝[Icc a b] a :=
  nhdsWithin_le_iff.mpr (mem_of_superset (Ioc_mem_nhdsGT hab) Ioc_subset_Icc_self)

private lemma rpow_neg_smul_rpow_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r γ : ℝ} (hr : 0 < r) (v : E) : r ^ (-γ) • (r ^ γ • v) = v := by
  rw [smul_smul, ← Real.rpow_add hr, neg_add_cancel, Real.rpow_zero, one_smul]

private lemma rpow_smul_rpow_neg_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r γ : ℝ} (hr : 0 < r) (v : E) : r ^ γ • (r ^ (-γ) • v) = v := by
  rw [smul_smul, ← Real.rpow_add hr, add_neg_cancel, Real.rpow_zero, one_smul]

/-! ### 1. Admissible $C^1$ Scale Functions and Order-Preserving Inverse -/

section PsiScale

/-- Admissible $C^1$ scale function on $[a, b]$: $\psi \in C^1([a, b])$ with strictly positive
within-set derivative on $[a, b]$. -/
def IsPsiScaleOn (a b : ℝ) (ψ : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 1 ψ (Icc a b) ∧ ∀ t ∈ Icc a b, 0 < derivWithin ψ (Icc a b) t

@[grind =] theorem isPsiScaleOn_iff {a b : ℝ} {ψ : ℝ → ℝ} :
    IsPsiScaleOn a b ψ ↔
      ContDiffOn ℝ 1 ψ (Icc a b) ∧ ∀ t ∈ Icc a b, 0 < derivWithin ψ (Icc a b) t := by rfl

theorem IsPsiScaleOn.contDiffOn {a b : ℝ} {ψ : ℝ → ℝ} (hψ : IsPsiScaleOn a b ψ) :
    ContDiffOn ℝ 1 ψ (Icc a b) := hψ.1

theorem IsPsiScaleOn.continuousOn {a b : ℝ} {ψ : ℝ → ℝ} (hψ : IsPsiScaleOn a b ψ) :
    ContinuousOn ψ (Icc a b) := hψ.1.continuousOn

theorem IsPsiScaleOn.derivWithin_pos {a b t : ℝ} {ψ : ℝ → ℝ} (hψ : IsPsiScaleOn a b ψ)
    (ht : t ∈ Icc a b) : 0 < derivWithin ψ (Icc a b) t := hψ.2 t ht

theorem IsPsiScaleOn.hasDerivWithinAt {a b t : ℝ} {ψ : ℝ → ℝ} (hψ : IsPsiScaleOn a b ψ)
    (ht : t ∈ Icc a b) : HasDerivWithinAt ψ (derivWithin ψ (Icc a b) t) (Icc a b) t :=
  (hψ.contDiffOn.differentiableOn (by norm_num) t ht).hasDerivWithinAt

theorem IsPsiScaleOn.derivWithin_eq_deriv {a b t : ℝ} {ψ : ℝ → ℝ} (hψ : IsPsiScaleOn a b ψ)
    (ht : t ∈ Ioo a b) : derivWithin ψ (Icc a b) t = deriv ψ t :=
  (((hψ.hasDerivWithinAt (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)).deriv).symm

theorem IsPsiScaleOn.hasDerivAt_on_Ioo {a b t : ℝ} {ψ : ℝ → ℝ} (hψ : IsPsiScaleOn a b ψ)
    (ht : t ∈ Ioo a b) : HasDerivAt ψ (deriv ψ t) t :=
  hψ.derivWithin_eq_deriv ht ▸
    (hψ.hasDerivWithinAt (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

theorem IsPsiScaleOn.deriv_pos_on_Ioo {a b t : ℝ} {ψ : ℝ → ℝ} (hψ : IsPsiScaleOn a b ψ)
    (ht : t ∈ Ioo a b) : 0 < deriv ψ t :=
  hψ.derivWithin_eq_deriv ht ▸ hψ.derivWithin_pos (Ioo_subset_Icc_self ht)

/-- Every admissible scale function on $[a, b]$ ($a \le b$) is strictly increasing on $[a, b]$. -/
theorem IsPsiScaleOn.strictMonoOn {a b : ℝ} (hab : a ≤ b) {ψ : ℝ → ℝ} (hψ : IsPsiScaleOn a b ψ) :
    StrictMonoOn ψ (Icc a b) := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp [strictMonoOn_singleton]
  · exact strictMonoOn_of_deriv_pos (convex_Icc a b) hψ.continuousOn fun t ht ↦
      hψ.deriv_pos_on_Ioo (by rwa [interior_Icc] at ht)

theorem IsPsiScaleOn.sub_pos {a b t : ℝ} {ψ : ℝ → ℝ} (hψ : IsPsiScaleOn a b ψ) (ht : t ∈ Ioc a b) :
    0 < ψ t - ψ a := by
  have hab : a ≤ b := (ht.1.trans_le ht.2).le
  exact _root_.sub_pos.mpr (hψ.strictMonoOn hab ⟨le_rfl, hab⟩ (Ioc_subset_Icc_self ht) ht.1)

theorem IsPsiScaleOn.of_contDiff {a b : ℝ} (hab : a < b) {ψ : ℝ → ℝ} (h1 : ContDiff ℝ 1 ψ)
    (h2 : ∀ t ∈ Icc a b, 0 < deriv ψ t) : IsPsiScaleOn a b ψ :=
  ⟨h1.contDiffOn, fun t ht ↦ by
    rw [((h1.differentiable (by norm_num) t).hasDerivAt.hasDerivWithinAt).derivWithin
      (uniqueDiffOn_Icc hab t ht)]; exact h2 t ht⟩

theorem isPsiScaleOn_id {a b : ℝ} (hab : a < b) : IsPsiScaleOn a b id :=
  IsPsiScaleOn.of_contDiff hab contDiff_id fun _ _ ↦ by simp

theorem exists_isPsiScaleOn {a b : ℝ} (hab : a < b) : ∃ ψ : ℝ → ℝ, IsPsiScaleOn a b ψ :=
  ⟨id, isPsiScaleOn_id hab⟩

theorem not_isPsiScaleOn_const {a b : ℝ} (hab : a < b) (c : ℝ) :
    ¬ IsPsiScaleOn a b (fun _ ↦ c) := fun h ↦ by
  have hpos := h.derivWithin_pos (t := a) ⟨le_rfl, hab.le⟩
  rw [(hasDerivWithinAt_const a (Icc a b) c).derivWithin (uniqueDiffOn_Icc hab a ⟨le_rfl, hab.le⟩)]
    at hpos; exact lt_irrefl 0 hpos

private lemma bijOn_Icc_psi {a b : ℝ} (hab : a ≤ b) {ψ : ℝ → ℝ} (hψ : IsPsiScaleOn a b ψ) :
    BijOn ψ (Icc a b) (Icc (ψ a) (ψ b)) :=
  let hmono := (hψ.strictMonoOn hab).monotoneOn
  ⟨fun _ ht ↦ ⟨hmono ⟨le_rfl, hab⟩ ht ht.1, hmono ht ⟨hab, le_rfl⟩ ht.2⟩,
    (hψ.strictMonoOn hab).injOn, intermediate_value_Icc hab hψ.continuousOn⟩

private lemma mem_Ioc_psi {a b x : ℝ} (hab : a < b) {ψ : ℝ → ℝ} (hψ : IsPsiScaleOn a b ψ)
    (hx : x ∈ Ioc a b) : ψ x ∈ Ioc (ψ a) (ψ b) :=
  ⟨hψ.strictMonoOn hab.le ⟨le_rfl, hab.le⟩ (Ioc_subset_Icc_self hx) hx.1,
    (hψ.strictMonoOn hab.le).monotoneOn (Ioc_subset_Icc_self hx) ⟨hab.le, le_rfl⟩ hx.2⟩

private lemma image_Ioo_psi {a b x : ℝ} (hab : a ≤ b) {ψ : ℝ → ℝ} (hψ : IsPsiScaleOn a b ψ)
    (hx : x ∈ Icc a b) : ψ '' Ioo a x = Ioo (ψ a) (ψ x) := by
  have hsm := hψ.strictMonoOn hab
  refine Subset.antisymm (fun _ ⟨s, hs, hψs⟩ ↦ hψs ▸
    ⟨hsm ⟨le_rfl, hab⟩ ⟨hs.1.le, hs.2.le.trans hx.2⟩ hs.1,
      hsm ⟨hs.1.le, hs.2.le.trans hx.2⟩ hx hs.2⟩) fun u hu ↦ ?_
  have hax : a < x := hx.1.lt_of_ne fun h ↦ (hu.1.trans hu.2).ne (congrArg ψ h)
  obtain ⟨s, hs, hψs⟩ := intermediate_value_Icc hax.le
    (hψ.continuousOn.mono (Icc_subset_Icc_right hx.2)) ⟨hu.1.le, hu.2.le⟩
  exact ⟨s, ⟨hs.1.lt_of_ne (fun h ↦ hu.1.ne (h ▸ hψs)),
    hs.2.lt_of_ne (fun h ↦ hu.2.ne (h ▸ hψs.symm))⟩, hψs⟩

/-- Order-preserving inverse of an admissible scale function $\psi$ on $[a, b]$. -/
noncomputable def psiInvOn (a b : ℝ) (ψ : ℝ → ℝ) (u : ℝ) : ℝ := Function.invFunOn ψ (Icc a b) u

lemma psiInvOn_def (a b : ℝ) (ψ : ℝ → ℝ) (u : ℝ) :
    psiInvOn a b ψ u = Function.invFunOn ψ (Icc a b) u := by rfl

theorem psiInvOn_mem_Icc {a b u : ℝ} {ψ : ℝ → ℝ} (hab : a ≤ b) (hψ : IsPsiScaleOn a b ψ)
    (hu : u ∈ Icc (ψ a) (ψ b)) : psiInvOn a b ψ u ∈ Icc a b :=
  (bijOn_Icc_psi hab hψ).surjOn.mapsTo_invFunOn hu

@[simp] theorem psiInvOn_apply_self {a b t : ℝ} {ψ : ℝ → ℝ} (hab : a ≤ b) (hψ : IsPsiScaleOn a b ψ)
    (ht : t ∈ Icc a b) : psiInvOn a b ψ (ψ t) = t :=
  (hψ.strictMonoOn hab).injOn.leftInvOn_invFunOn ht

theorem apply_psiInvOn {a b u : ℝ} {ψ : ℝ → ℝ} (hab : a ≤ b) (hψ : IsPsiScaleOn a b ψ)
    (hu : u ∈ Icc (ψ a) (ψ b)) : ψ (psiInvOn a b ψ u) = u :=
  (bijOn_Icc_psi hab hψ).surjOn.rightInvOn_invFunOn hu

@[simp] theorem psiInvOn_id {a b u : ℝ} (hu : u ∈ Icc a b) : psiInvOn a b id u = u :=
  Function.invFunOn_eq (f := id) ⟨u, hu, rfl⟩

theorem strictMonoOn_psiInvOn {a b : ℝ} {ψ : ℝ → ℝ} (hab : a ≤ b) (hψ : IsPsiScaleOn a b ψ) :
    StrictMonoOn (psiInvOn a b ψ) (Icc (ψ a) (ψ b)) := fun u₁ hu₁ u₂ hu₂ hlt ↦ by
  by_contra! hle
  have hψle := (hψ.strictMonoOn hab).monotoneOn (psiInvOn_mem_Icc hab hψ hu₂)
    (psiInvOn_mem_Icc hab hψ hu₁) hle
  rw [apply_psiInvOn hab hψ hu₁, apply_psiInvOn hab hψ hu₂] at hψle; exact hlt.not_ge hψle

theorem psiInvOn_mem_Ioc {a b u : ℝ} {ψ : ℝ → ℝ} (hab : a < b) (hψ : IsPsiScaleOn a b ψ)
    (hu : u ∈ Ioc (ψ a) (ψ b)) : psiInvOn a b ψ u ∈ Ioc a b := by
  have hu' := Ioc_subset_Icc_self hu
  have hψab := (hψ.strictMonoOn hab.le ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab).le
  exact ⟨by simpa [psiInvOn_apply_self hab.le hψ ⟨le_rfl, hab.le⟩] using
    strictMonoOn_psiInvOn hab.le hψ ⟨le_rfl, hψab⟩ hu' hu.1, (psiInvOn_mem_Icc hab.le hψ hu').2⟩

theorem psiInvOn_mem_Ioo {a b u : ℝ} {ψ : ℝ → ℝ} (hab : a < b) (hψ : IsPsiScaleOn a b ψ)
    (hu : u ∈ Ioo (ψ a) (ψ b)) : psiInvOn a b ψ u ∈ Ioo a b := by
  have hu' := Ioo_subset_Icc_self hu
  have hψab := (hψ.strictMonoOn hab.le ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab).le
  exact ⟨(psiInvOn_mem_Ioc hab hψ (Ioo_subset_Ioc_self hu)).1,
    by simpa [psiInvOn_apply_self hab.le hψ ⟨hab.le, le_rfl⟩] using
      strictMonoOn_psiInvOn hab.le hψ hu' ⟨hψab, le_rfl⟩ hu.2⟩

/-- `psiInvOn a b ψ` is continuous on $[\psi(a), \psi(b)]$. -/
theorem continuousOn_psiInvOn {a b : ℝ} {ψ : ℝ → ℝ} (hab : a ≤ b) (hψ : IsPsiScaleOn a b ψ) :
    ContinuousOn (psiInvOn a b ψ) (Icc (ψ a) (ψ b)) := by
  have hbij := bijOn_Icc_psi hab hψ
  have he_cont : Continuous hbij.equiv :=
    (continuousOn_iff_continuous_domRestrict.mp hψ.continuousOn).codRestrict
      fun x ↦ hbij.mapsTo x.property
  let h : Icc a b ≃ₜ Icc (ψ a) (ψ b) := he_cont.homeoOfEquivCompactToT2
  rw [continuousOn_iff_continuous_domRestrict]
  refine (continuous_subtypeVal.comp h.symm.continuous).congr fun u ↦ ?_
  have h1 : ψ (h.symm u : ℝ) = (u : ℝ) := congrArg Subtype.val (h.apply_symm_apply u)
  change (h.symm u : ℝ) = psiInvOn a b ψ (u : ℝ)
  symm; rw [← h1]; exact psiInvOn_apply_self hab hψ (h.symm u).property

end PsiScale

/-! ### 2. $\psi$-Riemann–Liouville Fractional Integral and Diffeomorphism Conjugation -/

section PsiIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Left-sided $\psi$-Riemann–Liouville fractional integral of order $\mu \in \mathbb{R}$ anchored
at $a \in \mathbb{R}$ with respect to $\psi : \mathbb{R} \to \mathbb{R}$. -/
noncomputable def psiRiemannLiouvilleIntegral (μ a : ℝ) (ψ : ℝ → ℝ) (f : ℝ → E) (x : ℝ) : E :=
  ∫ t in Ioo a x, (deriv ψ t * ((ψ x - ψ t) ^ (μ - 1) / Real.Gamma μ)) • f t

lemma psiRiemannLiouvilleIntegral_def (μ a : ℝ) (ψ : ℝ → ℝ) (f : ℝ → E) (x : ℝ) :
    psiRiemannLiouvilleIntegral μ a ψ f x =
      ∫ t in Ioo a x, (deriv ψ t * ((ψ x - ψ t) ^ (μ - 1) / Real.Gamma μ)) • f t := by rfl

/-- Integrability predicate for the left-sided $\psi$-Riemann–Liouville fractional integral. -/
def PsiRiemannLiouvilleIntegrable (μ a : ℝ) (ψ : ℝ → ℝ) (f : ℝ → E) (x : ℝ) : Prop :=
  IntegrableOn (fun t ↦ (deriv ψ t * ((ψ x - ψ t) ^ (μ - 1) / Real.Gamma μ)) • f t) (Ioo a x)

@[simp, grind =] theorem psiRiemannLiouvilleIntegrable_iff {μ a : ℝ} {ψ : ℝ → ℝ} {f : ℝ → E}
    {x : ℝ} : PsiRiemannLiouvilleIntegrable μ a ψ f x ↔
      IntegrableOn (fun t ↦ (deriv ψ t * ((ψ x - ψ t) ^ (μ - 1) / Real.Gamma μ)) • f t)
        (Ioo a x) := by rfl

/-- Unital left-sided $\psi$-Riemann–Liouville fractional integral $\widetilde{I}_{a^+}^{\mu; \psi}$
extending `MeasureTheory.psiRiemannLiouvilleIntegral` at order $\mu = 0$ to the identity. -/
noncomputable def unitalPsiRiemannLiouvilleIntegral (μ a : ℝ) (ψ : ℝ → ℝ) (f : ℝ → E) (x : ℝ) :
    E := by classical exact if μ = 0 then f x else psiRiemannLiouvilleIntegral μ a ψ f x

lemma unitalPsiRiemannLiouvilleIntegral_def (μ a : ℝ) (ψ : ℝ → ℝ) (f : ℝ → E) (x : ℝ) :
    unitalPsiRiemannLiouvilleIntegral μ a ψ f x =
      by classical exact if μ = 0 then f x else psiRiemannLiouvilleIntegral μ a ψ f x := by rfl

@[simp, grind =] theorem unitalPsiRiemannLiouvilleIntegral_zero_order (a : ℝ) (ψ : ℝ → ℝ)
    (f : ℝ → E) (x : ℝ) : unitalPsiRiemannLiouvilleIntegral 0 a ψ f x = f x := by
  classical simp [unitalPsiRiemannLiouvilleIntegral_def]

theorem unitalPsiRiemannLiouvilleIntegral_of_ne_zero {μ : ℝ} (hμ : μ ≠ 0) (a : ℝ) (ψ : ℝ → ℝ)
    (f : ℝ → E) (x : ℝ) :
    unitalPsiRiemannLiouvilleIntegral μ a ψ f x = psiRiemannLiouvilleIntegral μ a ψ f x := by
  classical simp [unitalPsiRiemannLiouvilleIntegral_def, hμ]

theorem unitalPsiRiemannLiouvilleIntegral_of_pos {μ : ℝ} (hμ : 0 < μ) (a : ℝ) (ψ : ℝ → ℝ)
    (f : ℝ → E) (x : ℝ) :
    unitalPsiRiemannLiouvilleIntegral μ a ψ f x = psiRiemannLiouvilleIntegral μ a ψ f x :=
  unitalPsiRiemannLiouvilleIntegral_of_ne_zero hμ.ne' a ψ f x

theorem psiRiemannLiouvilleIntegrable_of_le {μ a x : ℝ} (h : x ≤ a) (ψ : ℝ → ℝ) (f : ℝ → E) :
    PsiRiemannLiouvilleIntegrable μ a ψ f x := by
  rw [psiRiemannLiouvilleIntegrable_iff, Ioo_eq_empty_of_le h]; exact integrableOn_empty

theorem psiRiemannLiouvilleIntegrable_zero (μ a : ℝ) (ψ : ℝ → ℝ) (x : ℝ) :
    PsiRiemannLiouvilleIntegrable μ a ψ (0 : ℝ → E) x := by simp [psiRiemannLiouvilleIntegrable_iff]

theorem PsiRiemannLiouvilleIntegrable.neg {μ a x : ℝ} {ψ : ℝ → ℝ} {f : ℝ → E}
    (hf : PsiRiemannLiouvilleIntegrable μ a ψ f x) :
    PsiRiemannLiouvilleIntegrable μ a ψ (-f) x := by
  rw [psiRiemannLiouvilleIntegrable_iff] at hf ⊢; simp_rw [Pi.neg_apply, smul_neg]; exact hf.neg

theorem PsiRiemannLiouvilleIntegrable.smul {μ a x : ℝ} {ψ : ℝ → ℝ} {f : ℝ → E} (c : ℝ)
    (hf : PsiRiemannLiouvilleIntegrable μ a ψ f x) :
    PsiRiemannLiouvilleIntegrable μ a ψ (c • f) x := by
  rw [psiRiemannLiouvilleIntegrable_iff] at hf ⊢
  simp_rw [Pi.smul_apply, smul_comm _ c]; exact hf.smul c

theorem PsiRiemannLiouvilleIntegrable.add {μ a x : ℝ} {ψ : ℝ → ℝ} {f g : ℝ → E}
    (hf : PsiRiemannLiouvilleIntegrable μ a ψ f x) (hg : PsiRiemannLiouvilleIntegrable μ a ψ g x) :
    PsiRiemannLiouvilleIntegrable μ a ψ (f + g) x := by
  rw [psiRiemannLiouvilleIntegrable_iff] at hf hg ⊢
  simp_rw [Pi.add_apply, smul_add]; exact hf.add hg

theorem PsiRiemannLiouvilleIntegrable.sub {μ a x : ℝ} {ψ : ℝ → ℝ} {f g : ℝ → E}
    (hf : PsiRiemannLiouvilleIntegrable μ a ψ f x) (hg : PsiRiemannLiouvilleIntegrable μ a ψ g x) :
    PsiRiemannLiouvilleIntegrable μ a ψ (f - g) x := by
  rw [psiRiemannLiouvilleIntegrable_iff] at hf hg ⊢
  simp_rw [Pi.sub_apply, smul_sub]; exact hf.sub hg

theorem psiRiemannLiouvilleIntegral_congr {μ a x : ℝ} {ψ : ℝ → ℝ} {f g : ℝ → E}
    (h : EqOn f g (Ioo a x)) :
    psiRiemannLiouvilleIntegral μ a ψ f x = psiRiemannLiouvilleIntegral μ a ψ g x :=
  setIntegral_congr_fun measurableSet_Ioo fun _ ht ↦ by rw [h ht]

@[grind =] theorem psiRiemannLiouvilleIntegral_of_le {μ a x : ℝ} (h : x ≤ a) (ψ : ℝ → ℝ)
    (f : ℝ → E) : psiRiemannLiouvilleIntegral μ a ψ f x = 0 := by
  rw [psiRiemannLiouvilleIntegral_def, Ioo_eq_empty_of_le h, setIntegral_empty]

@[simp, grind =] theorem psiRiemannLiouvilleIntegral_same (μ a : ℝ) (ψ : ℝ → ℝ) (f : ℝ → E) :
    psiRiemannLiouvilleIntegral μ a ψ f a = 0 := psiRiemannLiouvilleIntegral_of_le le_rfl ψ f

@[simp, grind =] theorem psiRiemannLiouvilleIntegral_zero (μ a : ℝ) (ψ : ℝ → ℝ) (x : ℝ) :
    psiRiemannLiouvilleIntegral μ a ψ (0 : ℝ → E) x = 0 := by simp [psiRiemannLiouvilleIntegral_def]

@[simp, grind =] theorem psiRiemannLiouvilleIntegral_neg (μ a : ℝ) (ψ : ℝ → ℝ) (f : ℝ → E)
    (x : ℝ) : psiRiemannLiouvilleIntegral μ a ψ (-f) x = -psiRiemannLiouvilleIntegral μ a ψ f x :=
  by simp [psiRiemannLiouvilleIntegral_def, integral_neg]

@[simp, grind =] theorem psiRiemannLiouvilleIntegral_const_smul (μ a c : ℝ) (ψ : ℝ → ℝ)
    (f : ℝ → E) (x : ℝ) :
    psiRiemannLiouvilleIntegral μ a ψ (c • f) x = c • psiRiemannLiouvilleIntegral μ a ψ f x := by
  rw [psiRiemannLiouvilleIntegral_def, psiRiemannLiouvilleIntegral_def, ← integral_smul]
  exact setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ smul_comm _ c (f t)

theorem psiRiemannLiouvilleIntegral_add {μ a x : ℝ} {ψ : ℝ → ℝ} {f g : ℝ → E}
    (hf : PsiRiemannLiouvilleIntegrable μ a ψ f x) (hg : PsiRiemannLiouvilleIntegrable μ a ψ g x) :
    psiRiemannLiouvilleIntegral μ a ψ (f + g) x =
      psiRiemannLiouvilleIntegral μ a ψ f x + psiRiemannLiouvilleIntegral μ a ψ g x := by
  simp only [psiRiemannLiouvilleIntegral_def, Pi.add_apply, smul_add]; exact integral_add hf hg

theorem psiRiemannLiouvilleIntegral_sub {μ a x : ℝ} {ψ : ℝ → ℝ} {f g : ℝ → E}
    (hf : PsiRiemannLiouvilleIntegrable μ a ψ f x) (hg : PsiRiemannLiouvilleIntegrable μ a ψ g x) :
    psiRiemannLiouvilleIntegral μ a ψ (f - g) x =
      psiRiemannLiouvilleIntegral μ a ψ f x - psiRiemannLiouvilleIntegral μ a ψ g x := by
  simp only [psiRiemannLiouvilleIntegral_def, Pi.sub_apply, smul_sub]; exact integral_sub hf hg

theorem psiRiemannLiouvilleIntegral_eq_inv_gamma_smul_intervalIntegral
    {μ a x : ℝ} (ψ : ℝ → ℝ) (f : ℝ → E) (hax : a ≤ x) :
    psiRiemannLiouvilleIntegral μ a ψ f x =
      (Real.Gamma μ)⁻¹ • ∫ t in a..x, (deriv ψ t * (ψ x - ψ t) ^ (μ - 1)) • f t := by
  rw [psiRiemannLiouvilleIntegral_def, intervalIntegral.integral_of_le hax,
    integral_Ioc_eq_integral_Ioo, ← integral_smul]
  exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by
    rw [smul_smul]; congr 1; rw [div_eq_inv_mul]; ring

@[simp] theorem psiRiemannLiouvilleIntegral_id (μ a : ℝ) (f : ℝ → E) (x : ℝ) :
    psiRiemannLiouvilleIntegral μ a id f x = riemannLiouvilleIntegral μ a f x := by
  simp [psiRiemannLiouvilleIntegral_def, riemannLiouvilleIntegral_def]

theorem psiRiemannLiouvilleIntegrable_id_iff {μ a : ℝ} {f : ℝ → E} {x : ℝ} :
    PsiRiemannLiouvilleIntegrable μ a id f x ↔ RiemannLiouvilleIntegrable μ a f x := by
  simp [psiRiemannLiouvilleIntegrable_iff, riemannLiouvilleIntegrable_iff]

@[simp] theorem unitalPsiRiemannLiouvilleIntegral_id (μ a : ℝ) (f : ℝ → E) (x : ℝ) :
    unitalPsiRiemannLiouvilleIntegral μ a id f x = unitalRiemannLiouvilleIntegral μ a f x := by
  by_cases hμ : μ = 0
  · subst hμ; simp [unitalRiemannLiouvilleIntegral_zero_order]
  · rw [unitalPsiRiemannLiouvilleIntegral_of_ne_zero hμ,
      unitalRiemannLiouvilleIntegral_of_ne_zero hμ, psiRiemannLiouvilleIntegral_id]

theorem psiRiemannLiouvilleIntegral_nonneg {μ a b x : ℝ} {ψ : ℝ → ℝ} {f : ℝ → ℝ}
    (hμ : 0 < μ) (hψ : IsPsiScaleOn a b ψ) (hx : x ∈ Icc a b) (hf : ∀ t ∈ Ioo a x, 0 ≤ f t) :
    0 ≤ psiRiemannLiouvilleIntegral μ a ψ f x := by
  refine setIntegral_nonneg measurableSet_Ioo fun t ht ↦ ?_
  have hd : 0 < deriv ψ t := hψ.deriv_pos_on_Ioo ⟨ht.1, ht.2.trans_le hx.2⟩
  have hsub : 0 < ψ x - ψ t := _root_.sub_pos.mpr
    (hψ.strictMonoOn (hx.1.trans hx.2) ⟨ht.1.le, ht.2.le.trans hx.2⟩ hx ht.2)
  have hG : 0 < Real.Gamma μ := Real.Gamma_pos_of_pos hμ
  have hft : 0 ≤ f t := hf t ht
  rw [smul_eq_mul]; positivity

theorem psiRiemannLiouvilleIntegral_mono_on {μ a b x : ℝ} {ψ : ℝ → ℝ} {f g : ℝ → ℝ}
    (hμ : 0 < μ) (hψ : IsPsiScaleOn a b ψ) (hx : x ∈ Icc a b)
    (hf : PsiRiemannLiouvilleIntegrable μ a ψ f x) (hg : PsiRiemannLiouvilleIntegrable μ a ψ g x)
    (hfg : ∀ t ∈ Ioo a x, f t ≤ g t) :
    psiRiemannLiouvilleIntegral μ a ψ f x ≤ psiRiemannLiouvilleIntegral μ a ψ g x := by
  rw [← sub_nonneg, ← psiRiemannLiouvilleIntegral_sub hg hf]
  exact psiRiemannLiouvilleIntegral_nonneg hμ hψ hx fun t ht ↦ sub_nonneg.mpr (hfg t ht)

theorem norm_psiRiemannLiouvilleIntegral_le_integral_norm {μ a b x : ℝ} {ψ : ℝ → ℝ} {f : ℝ → E}
    (hμ : 0 < μ) (hψ : IsPsiScaleOn a b ψ) (hx : x ∈ Icc a b) :
    ‖psiRiemannLiouvilleIntegral μ a ψ f x‖ ≤
      psiRiemannLiouvilleIntegral μ a ψ (fun s ↦ ‖f s‖) x := by
  rw [psiRiemannLiouvilleIntegral_def, psiRiemannLiouvilleIntegral_def]
  refine (norm_integral_le_integral_norm _).trans_eq
    (setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_)
  have hd : 0 < deriv ψ t := hψ.deriv_pos_on_Ioo ⟨ht.1, ht.2.trans_le hx.2⟩
  have hsub : 0 < ψ x - ψ t := _root_.sub_pos.mpr
    (hψ.strictMonoOn (hx.1.trans hx.2) ⟨ht.1.le, ht.2.le.trans hx.2⟩ hx ht.2)
  have hG : 0 < Real.Gamma μ := Real.Gamma_pos_of_pos hμ
  rw [norm_smul, smul_eq_mul, Real.norm_of_nonneg (by positivity)]

/-- **Jacobian integrability conjugation**: `PsiRiemannLiouvilleIntegrable μ a ψ f x` holds iff
`f ∘ psiInvOn a b ψ` is Riemann–Liouville integrable anchored at $\psi(a)$ at $\psi(x)$. -/
theorem psiRiemannLiouvilleIntegrable_iff_riemannLiouvilleIntegrable
    {μ a b x : ℝ} {ψ : ℝ → ℝ} {f : ℝ → E} (hab : a < b) (hψ : IsPsiScaleOn a b ψ)
    (hx : x ∈ Icc a b) :
    PsiRiemannLiouvilleIntegrable μ a ψ f x ↔
      RiemannLiouvilleIntegrable μ (ψ a) (f ∘ psiInvOn a b ψ) (ψ x) := by
  rw [psiRiemannLiouvilleIntegrable_iff, riemannLiouvilleIntegrable_iff,
    ← image_Ioo_psi hab.le hψ hx, integrableOn_image_iff_integrableOn_abs_deriv_smul
      measurableSet_Ioo
      (fun s hs ↦ (hψ.hasDerivAt_on_Ioo ⟨hs.1, hs.2.trans_le hx.2⟩).hasDerivWithinAt)
      ((hψ.strictMonoOn hab.le).injOn.mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right hx.2)))]
  refine ⟨fun h ↦ h.congr_fun (fun s hs ↦ ?_) measurableSet_Ioo,
    fun h ↦ h.congr_fun (fun s hs ↦ ?_) measurableSet_Ioo⟩ <;> {
    dsimp only [Function.comp_apply]
    rw [abs_of_pos (hψ.deriv_pos_on_Ioo ⟨hs.1, hs.2.trans_le hx.2⟩),
      psiInvOn_apply_self hab.le hψ ⟨hs.1.le, hs.2.le.trans hx.2⟩, mul_smul] }

/-- **Jacobian integral conjugation**:
$(I_{a^+}^{\mu; \psi} f)(x) = (I_{\psi(a)^+}^\mu (f \circ \psi^{-1}))(\psi(x))$. -/
theorem psiRiemannLiouvilleIntegral_eq_riemannLiouvilleIntegral
    {μ a b x : ℝ} {ψ : ℝ → ℝ} {f : ℝ → E} (hab : a < b) (hψ : IsPsiScaleOn a b ψ)
    (hx : x ∈ Icc a b) :
    psiRiemannLiouvilleIntegral μ a ψ f x =
      riemannLiouvilleIntegral μ (ψ a) (f ∘ psiInvOn a b ψ) (ψ x) := by
  rw [psiRiemannLiouvilleIntegral_def, riemannLiouvilleIntegral_def, ← image_Ioo_psi hab.le hψ hx,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      (fun s hs ↦ (hψ.hasDerivAt_on_Ioo ⟨hs.1, hs.2.trans_le hx.2⟩).hasDerivWithinAt)
      ((hψ.strictMonoOn hab.le).injOn.mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right hx.2)))]
  refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
  dsimp only [Function.comp_apply]
  rw [abs_of_pos (hψ.deriv_pos_on_Ioo ⟨hs.1, hs.2.trans_le hx.2⟩),
    psiInvOn_apply_self hab.le hψ ⟨hs.1.le, hs.2.le.trans hx.2⟩, mul_smul]

theorem unitalPsiRiemannLiouvilleIntegral_eq_unitalRiemannLiouvilleIntegral
    {μ a b x : ℝ} {ψ : ℝ → ℝ} {f : ℝ → E} (hab : a < b) (hψ : IsPsiScaleOn a b ψ)
    (hx : x ∈ Icc a b) :
    unitalPsiRiemannLiouvilleIntegral μ a ψ f x =
      unitalRiemannLiouvilleIntegral μ (ψ a) (f ∘ psiInvOn a b ψ) (ψ x) := by
  by_cases hμ : μ = 0
  · subst hμ; simp [unitalRiemannLiouvilleIntegral_zero_order, psiInvOn_apply_self hab.le hψ hx]
  · rw [unitalPsiRiemannLiouvilleIntegral_of_ne_zero hμ,
      unitalRiemannLiouvilleIntegral_of_ne_zero hμ,
      psiRiemannLiouvilleIntegral_eq_riemannLiouvilleIntegral hab hψ hx]

end PsiIntegral

/-! ### 3. $\psi$-Weighted Continuous Space and Bundled Banach Space -/

section PsiWeightedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Membership in $C_{\gamma; \psi}([a, b]; E)$: there exists $g : \mathbb{R} \to E$ continuous on
$[a, b]$ with $g(x) = (\psi(x) - \psi(a))^\gamma \bullet f(x)$ for all $x \in (a, b]$. -/
def MemPsiWeightedContinuousOn (γ a b : ℝ) (ψ : ℝ → ℝ) (f : ℝ → E) : Prop :=
  ∃ g : ℝ → E, ContinuousOn g (Icc a b) ∧ ∀ x ∈ Ioc a b, g x = (ψ x - ψ a) ^ γ • f x

@[simp, grind =] theorem memPsiWeightedContinuousOn_iff {γ a b : ℝ} {ψ : ℝ → ℝ} {f : ℝ → E} :
    MemPsiWeightedContinuousOn γ a b ψ f ↔
      ∃ g : ℝ → E, ContinuousOn g (Icc a b) ∧ ∀ x ∈ Ioc a b, g x = (ψ x - ψ a) ^ γ • f x := by rfl

/-- Weighted supremum norm $\|f\|_{C_{\gamma; \psi}} = \sup_{x \in (a, b]}
\|(\psi(x) - \psi(a))^\gamma \bullet f(x)\|$ on $C_{\gamma; \psi}([a, b]; E)$. -/
noncomputable def psiWeightedContinuousNorm (γ a b : ℝ) (ψ : ℝ → ℝ) (f : ℝ → E) : ℝ :=
  sSup ((fun x ↦ ‖(ψ x - ψ a) ^ γ • f x‖) '' Ioc a b)

lemma psiWeightedContinuousNorm_def (γ a b : ℝ) (ψ : ℝ → ℝ) (f : ℝ → E) :
    psiWeightedContinuousNorm γ a b ψ f =
      sSup ((fun x ↦ ‖(ψ x - ψ a) ^ γ • f x‖) '' Ioc a b) := by rfl

theorem memPsiWeightedContinuousOn_id_iff {γ a b : ℝ} {f : ℝ → E} :
    MemPsiWeightedContinuousOn γ a b id f ↔ MemWeightedContinuousOn γ a b f := by
  simp [memPsiWeightedContinuousOn_iff, memWeightedContinuousOn_iff]

@[simp] theorem psiWeightedContinuousNorm_id (γ a b : ℝ) (f : ℝ → E) :
    psiWeightedContinuousNorm γ a b id f = weightedContinuousNorm γ a b f := by
  simp [psiWeightedContinuousNorm_def, weightedContinuousNorm_def]

/-- **Weighted-space conjugation**: $f \in C_{\gamma; \psi}([a, b]; E)$ iff
$f \circ \psi^{-1} \in C_\gamma([\psi(a), \psi(b)]; E)$. -/
theorem memPsiWeightedContinuousOn_iff_comp_psiInvOn {γ a b : ℝ} {ψ : ℝ → ℝ} {f : ℝ → E}
    (hab : a < b) (hψ : IsPsiScaleOn a b ψ) :
    MemPsiWeightedContinuousOn γ a b ψ f ↔
      MemWeightedContinuousOn γ (ψ a) (ψ b) (f ∘ psiInvOn a b ψ) := by
  rw [memPsiWeightedContinuousOn_iff, memWeightedContinuousOn_iff]
  refine ⟨fun ⟨g, hg, hfg⟩ ↦ ⟨g ∘ psiInvOn a b ψ, hg.comp (continuousOn_psiInvOn hab.le hψ)
      (fun _ hu ↦ psiInvOn_mem_Icc hab.le hψ hu), fun u hu ↦ ?_⟩,
    fun ⟨G, hG, hFG⟩ ↦ ⟨G ∘ ψ, hG.comp hψ.continuousOn (bijOn_Icc_psi hab.le hψ).mapsTo,
      fun x hx ↦ ?_⟩⟩
  · simp only [Function.comp_apply, hfg _ (psiInvOn_mem_Ioc hab hψ hu),
      apply_psiInvOn hab.le hψ (Ioc_subset_Icc_self hu)]
  · simp only [Function.comp_apply, hFG (ψ x) (mem_Ioc_psi hab hψ hx),
      psiInvOn_apply_self hab.le hψ (Ioc_subset_Icc_self hx)]

/-- **Weighted-norm conjugation**:
$\|f\|_{C_{\gamma; \psi}[a, b]} = \|f \circ \psi^{-1}\|_{C_\gamma[\psi(a), \psi(b)]}$. -/
theorem psiWeightedContinuousNorm_eq_comp_psiInvOn {γ a b : ℝ} {ψ : ℝ → ℝ} {f : ℝ → E}
    (hab : a < b) (hψ : IsPsiScaleOn a b ψ) :
    psiWeightedContinuousNorm γ a b ψ f =
      weightedContinuousNorm γ (ψ a) (ψ b) (f ∘ psiInvOn a b ψ) := by
  rw [psiWeightedContinuousNorm_def, weightedContinuousNorm_def]; congr 1; ext r
  exact ⟨fun ⟨x, hx, hr⟩ ↦ ⟨ψ x, mem_Ioc_psi hab hψ hx, by
      simpa [psiInvOn_apply_self hab.le hψ (Ioc_subset_Icc_self hx)] using hr⟩,
    fun ⟨u, hu, hr⟩ ↦ ⟨psiInvOn a b ψ u, psiInvOn_mem_Ioc hab hψ hu, by
      simpa [apply_psiInvOn hab.le hψ (Ioc_subset_Icc_self hu)] using hr⟩⟩

theorem MemPsiWeightedContinuousOn.congr {γ a b : ℝ} {ψ : ℝ → ℝ} {f₁ f₂ : ℝ → E}
    (hf : MemPsiWeightedContinuousOn γ a b ψ f₁) (h : EqOn f₁ f₂ (Ioc a b)) :
    MemPsiWeightedContinuousOn γ a b ψ f₂ :=
  let ⟨g, hg, hfg⟩ := hf; ⟨g, hg, fun x hx ↦ by rw [hfg x hx, h hx]⟩

theorem MemPsiWeightedContinuousOn.zero_fun (γ a b : ℝ) (ψ : ℝ → ℝ) :
    MemPsiWeightedContinuousOn γ a b ψ (fun _ ↦ (0 : E)) :=
  ⟨fun _ ↦ 0, continuousOn_const, fun _ _ ↦ by simp⟩

theorem MemPsiWeightedContinuousOn.of_continuousOn {γ a b : ℝ} {ψ : ℝ → ℝ} {f : ℝ → E}
    (hγ : 0 ≤ γ) (hψ : IsPsiScaleOn a b ψ) (hf : ContinuousOn f (Icc a b)) :
    MemPsiWeightedContinuousOn γ a b ψ f :=
  ⟨fun x ↦ (ψ x - ψ a) ^ γ • f x,
    ((hψ.continuousOn.sub continuousOn_const).rpow_const fun _ _ ↦ Or.inr hγ).smul hf,
    fun _ _ ↦ rfl⟩

theorem MemPsiWeightedContinuousOn.const {γ a b : ℝ} {ψ : ℝ → ℝ} (hγ : 0 ≤ γ)
    (hψ : IsPsiScaleOn a b ψ) (c : E) : MemPsiWeightedContinuousOn γ a b ψ (fun _ ↦ c) :=
  MemPsiWeightedContinuousOn.of_continuousOn hγ hψ continuousOn_const

theorem MemPsiWeightedContinuousOn.add {γ a b : ℝ} {ψ : ℝ → ℝ} {f₁ f₂ : ℝ → E}
    (hf₁ : MemPsiWeightedContinuousOn γ a b ψ f₁) (hf₂ : MemPsiWeightedContinuousOn γ a b ψ f₂) :
    MemPsiWeightedContinuousOn γ a b ψ (fun x ↦ f₁ x + f₂ x) :=
  let ⟨g₁, hg₁, h₁⟩ := hf₁; let ⟨g₂, hg₂, h₂⟩ := hf₂
  ⟨fun x ↦ g₁ x + g₂ x, hg₁.add hg₂, fun x hx ↦ by dsimp only; rw [h₁ x hx, h₂ x hx, smul_add]⟩

theorem MemPsiWeightedContinuousOn.sub {γ a b : ℝ} {ψ : ℝ → ℝ} {f₁ f₂ : ℝ → E}
    (hf₁ : MemPsiWeightedContinuousOn γ a b ψ f₁) (hf₂ : MemPsiWeightedContinuousOn γ a b ψ f₂) :
    MemPsiWeightedContinuousOn γ a b ψ (fun x ↦ f₁ x - f₂ x) :=
  let ⟨g₁, hg₁, h₁⟩ := hf₁; let ⟨g₂, hg₂, h₂⟩ := hf₂
  ⟨fun x ↦ g₁ x - g₂ x, hg₁.sub hg₂, fun x hx ↦ by dsimp only; rw [h₁ x hx, h₂ x hx, smul_sub]⟩

theorem MemPsiWeightedContinuousOn.neg {γ a b : ℝ} {ψ : ℝ → ℝ} {f : ℝ → E}
    (hf : MemPsiWeightedContinuousOn γ a b ψ f) :
    MemPsiWeightedContinuousOn γ a b ψ (fun x ↦ -f x) :=
  let ⟨g, hg, hfg⟩ := hf
  ⟨fun x ↦ -g x, hg.neg, fun x hx ↦ by dsimp only; rw [hfg x hx, smul_neg]⟩

theorem MemPsiWeightedContinuousOn.smul {γ a b : ℝ} {ψ : ℝ → ℝ} {f : ℝ → E}
    (hf : MemPsiWeightedContinuousOn γ a b ψ f) (c : ℝ) :
    MemPsiWeightedContinuousOn γ a b ψ (fun x ↦ c • f x) :=
  let ⟨g, hg, hfg⟩ := hf
  ⟨fun x ↦ c • g x, hg.const_smul c, fun x hx ↦ by dsimp only; rw [hfg x hx, smul_comm]⟩

theorem MemPsiWeightedContinuousOn.continuousOn_Ioc {γ a b : ℝ} {ψ : ℝ → ℝ} {f : ℝ → E}
    (hf : MemPsiWeightedContinuousOn γ a b ψ f) (hψ : IsPsiScaleOn a b ψ) :
    ContinuousOn f (Ioc a b) := by
  obtain ⟨g, hg, hfg⟩ := hf
  exact (((((hψ.continuousOn.mono Ioc_subset_Icc_self).sub continuousOn_const).rpow_const (p := -γ)
    fun _ hx ↦ Or.inl (hψ.sub_pos hx).ne').smul (hg.mono Ioc_subset_Icc_self))).congr fun x hx ↦ by
      change f x = (ψ x - ψ a) ^ (-γ) • g x; rw [hfg x hx, rpow_neg_smul_rpow_smul (hψ.sub_pos hx)]

theorem MemPsiWeightedContinuousOn.mono_weight {γ₁ γ₂ a b : ℝ} {ψ : ℝ → ℝ} {f : ℝ → E}
    (hf : MemPsiWeightedContinuousOn γ₁ a b ψ f) (hψ : IsPsiScaleOn a b ψ) (hγ : γ₁ ≤ γ₂) :
    MemPsiWeightedContinuousOn γ₂ a b ψ f :=
  let ⟨g, hg, hfg⟩ := hf
  ⟨fun x ↦ (ψ x - ψ a) ^ (γ₂ - γ₁) • g x,
    ((hψ.continuousOn.sub continuousOn_const).rpow_const fun _ _ ↦ Or.inr (sub_nonneg.mpr hγ)).smul
      hg, fun x hx ↦ by dsimp only; rw [hfg x hx, smul_smul, ← Real.rpow_add (hψ.sub_pos hx),
        sub_add_cancel]⟩

theorem memPsiWeightedContinuousOn_sub_rpow_smul {γ δ a b : ℝ} {ψ : ℝ → ℝ}
    (hψ : IsPsiScaleOn a b ψ) (h : 0 ≤ γ + δ - 1) (c : E) :
    MemPsiWeightedContinuousOn γ a b ψ (fun x ↦ (ψ x - ψ a) ^ (δ - 1) • c) :=
  ⟨fun x ↦ (ψ x - ψ a) ^ (γ + δ - 1) • c,
    ((hψ.continuousOn.sub continuousOn_const).rpow_const fun _ _ ↦ Or.inr h).smul
      continuousOn_const,
    fun x hx ↦ by dsimp only; rw [smul_smul, ← Real.rpow_add (hψ.sub_pos hx), add_sub_assoc]⟩

theorem psiWeightedContinuousNorm_nonneg (γ a b : ℝ) (ψ : ℝ → ℝ) (f : ℝ → E) :
    0 ≤ psiWeightedContinuousNorm γ a b ψ f :=
  Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ norm_nonneg _

theorem psiWeightedContinuousNorm_of_le {γ a b : ℝ} (hba : b ≤ a) (ψ : ℝ → ℝ) (f : ℝ → E) :
    psiWeightedContinuousNorm γ a b ψ f = 0 := by
  rw [psiWeightedContinuousNorm_def, Ioc_eq_empty_of_le hba, image_empty, Real.sSup_empty]

theorem psiWeightedContinuousNorm_congr {γ a b : ℝ} {ψ : ℝ → ℝ} {f₁ f₂ : ℝ → E}
    (h : EqOn f₁ f₂ (Ioc a b)) :
    psiWeightedContinuousNorm γ a b ψ f₁ = psiWeightedContinuousNorm γ a b ψ f₂ := by
  rw [psiWeightedContinuousNorm_def, psiWeightedContinuousNorm_def]
  exact congrArg sSup (image_congr fun _ hx ↦ by rw [h hx])

@[simp] theorem psiWeightedContinuousNorm_zero_fun (γ a b : ℝ) (ψ : ℝ → ℝ) :
    psiWeightedContinuousNorm γ a b ψ (fun _ ↦ (0 : E)) = 0 := by
  rcases le_or_gt b a with hba | hab
  · exact psiWeightedContinuousNorm_of_le hba ψ _
  · rw [psiWeightedContinuousNorm_def]
    have himg : ((fun x ↦ ‖(ψ x - ψ a) ^ γ • (0 : E)‖) '' Ioc a b) = {0} := by
      ext r; simp only [smul_zero, norm_zero, mem_image, mem_singleton_iff]
      exact ⟨fun ⟨_, _, hr⟩ ↦ hr.symm, fun hr ↦ ⟨b, ⟨hab, le_rfl⟩, hr.symm⟩⟩
    rw [himg, csSup_singleton]

@[simp] theorem psiWeightedContinuousNorm_neg (γ a b : ℝ) (ψ : ℝ → ℝ) (f : ℝ → E) :
    psiWeightedContinuousNorm γ a b ψ (-f) = psiWeightedContinuousNorm γ a b ψ f := by
  simp [psiWeightedContinuousNorm_def]

theorem psiWeightedContinuousNorm_smul (γ a b c : ℝ) (ψ : ℝ → ℝ) (f : ℝ → E) :
    psiWeightedContinuousNorm γ a b ψ (fun x ↦ c • f x) =
      |c| * psiWeightedContinuousNorm γ a b ψ f := by
  rw [psiWeightedContinuousNorm_def, psiWeightedContinuousNorm_def, ← smul_eq_mul,
    ← Real.sSup_smul_of_nonneg (abs_nonneg c), ← image_smul, image_image]
  exact congrArg sSup (image_congr fun _ _ ↦ by
    rw [smul_comm, norm_smul, Real.norm_eq_abs, smul_eq_mul])

theorem norm_rpow_smul_le_psiWeightedContinuousNorm {γ a b x : ℝ} {ψ : ℝ → ℝ} {f : ℝ → E}
    (hψ : IsPsiScaleOn a b ψ) (hf : MemPsiWeightedContinuousOn γ a b ψ f) (hx : x ∈ Ioc a b) :
    ‖(ψ x - ψ a) ^ γ • f x‖ ≤ psiWeightedContinuousNorm γ a b ψ f := by
  have hab : a < b := hx.1.trans_le hx.2
  rw [psiWeightedContinuousNorm_eq_comp_psiInvOn hab hψ]
  simpa [psiInvOn_apply_self hab.le hψ (Ioc_subset_Icc_self hx)] using
    norm_rpow_smul_le_weightedContinuousNorm
      ((memPsiWeightedContinuousOn_iff_comp_psiInvOn hab hψ).mp hf) (mem_Ioc_psi hab hψ hx)

theorem psiWeightedContinuousNorm_le_iff {γ a b C : ℝ} {ψ : ℝ → ℝ} {f : ℝ → E}
    (hψ : IsPsiScaleOn a b ψ) (hf : MemPsiWeightedContinuousOn γ a b ψ f) (hC : 0 ≤ C) :
    psiWeightedContinuousNorm γ a b ψ f ≤ C ↔ ∀ x ∈ Ioc a b, ‖(ψ x - ψ a) ^ γ • f x‖ ≤ C := by
  rcases le_or_gt b a with hba | hab
  · simp [psiWeightedContinuousNorm_of_le hba, hC, Ioc_eq_empty_of_le hba]
  · rw [psiWeightedContinuousNorm_eq_comp_psiInvOn hab hψ, weightedContinuousNorm_le_iff
      ((memPsiWeightedContinuousOn_iff_comp_psiInvOn hab hψ).mp hf) hC]
    refine ⟨fun h x hx ↦ ?_, fun h u hu ↦ ?_⟩
    · simpa [psiInvOn_apply_self hab.le hψ (Ioc_subset_Icc_self hx)] using
        h (ψ x) (mem_Ioc_psi hab hψ hx)
    · simpa [apply_psiInvOn hab.le hψ (Ioc_subset_Icc_self hu)] using
        h (psiInvOn a b ψ u) (psiInvOn_mem_Ioc hab hψ hu)

theorem psiWeightedContinuousNorm_add_le {γ a b : ℝ} {ψ : ℝ → ℝ} {f₁ f₂ : ℝ → E}
    (hψ : IsPsiScaleOn a b ψ) (hf₁ : MemPsiWeightedContinuousOn γ a b ψ f₁)
    (hf₂ : MemPsiWeightedContinuousOn γ a b ψ f₂) :
    psiWeightedContinuousNorm γ a b ψ (fun x ↦ f₁ x + f₂ x) ≤
      psiWeightedContinuousNorm γ a b ψ f₁ + psiWeightedContinuousNorm γ a b ψ f₂ := by
  rcases le_or_gt b a with hba | hab
  · simp [psiWeightedContinuousNorm_of_le hba]
  · simp only [psiWeightedContinuousNorm_eq_comp_psiInvOn hab hψ]
    exact weightedContinuousNorm_add_le
      ((memPsiWeightedContinuousOn_iff_comp_psiInvOn hab hψ).mp hf₁)
      ((memPsiWeightedContinuousOn_iff_comp_psiInvOn hab hψ).mp hf₂)

theorem psiWeightedContinuousNorm_sub_eq_zero_iff_eqOn {γ a b : ℝ} {ψ : ℝ → ℝ} {f₁ f₂ : ℝ → E}
    (hψ : IsPsiScaleOn a b ψ) (hf₁ : MemPsiWeightedContinuousOn γ a b ψ f₁)
    (hf₂ : MemPsiWeightedContinuousOn γ a b ψ f₂) :
    psiWeightedContinuousNorm γ a b ψ (fun x ↦ f₁ x - f₂ x) = 0 ↔ EqOn f₁ f₂ (Ioc a b) := by
  rcases le_or_gt b a with hba | hab
  · simp [psiWeightedContinuousNorm_of_le hba, Ioc_eq_empty_of_le hba]
  · rw [psiWeightedContinuousNorm_eq_comp_psiInvOn hab hψ]
    change weightedContinuousNorm γ (ψ a) (ψ b)
      (fun u ↦ (f₁ ∘ psiInvOn a b ψ) u - (f₂ ∘ psiInvOn a b ψ) u) = 0 ↔ _
    rw [weightedContinuousNorm_sub_eq_zero_iff_eqOn
      ((memPsiWeightedContinuousOn_iff_comp_psiInvOn hab hψ).mp hf₁)
      ((memPsiWeightedContinuousOn_iff_comp_psiInvOn hab hψ).mp hf₂)]
    refine ⟨fun h x hx ↦ ?_, fun h _ hu ↦ h (psiInvOn_mem_Ioc hab hψ hu)⟩
    simpa [psiInvOn_apply_self hab.le hψ (Ioc_subset_Icc_self hx)] using h (mem_Ioc_psi hab hψ hx)

theorem psiWeightedContinuousNorm_eq_sSup_Icc {γ a b : ℝ} {ψ : ℝ → ℝ} {f g : ℝ → E}
    (hab : a < b) (hg : ContinuousOn g (Icc a b))
    (hfg : ∀ x ∈ Ioc a b, g x = (ψ x - ψ a) ^ γ • f x) :
    psiWeightedContinuousNorm γ a b ψ f = sSup ((fun x ↦ ‖g x‖) '' Icc a b) := by
  rw [psiWeightedContinuousNorm_def]
  have hgn : ContinuousOn (fun x ↦ ‖g x‖) (Icc a b) := continuous_norm.comp_continuousOn hg
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  have hbdd : BddAbove ((fun x ↦ ‖g x‖) '' Icc a b) := ⟨M, fun _ ⟨x, hx, hr⟩ ↦ hr ▸ hM x hx⟩
  have hsub : ((fun x ↦ ‖(ψ x - ψ a) ^ γ • f x‖) '' Ioc a b) ⊆ (fun x ↦ ‖g x‖) '' Icc a b :=
    fun _ ⟨x, hx, hr⟩ ↦ ⟨x, Ioc_subset_Icc_self hx, (congrArg norm (hfg x hx)).trans hr⟩
  refine le_antisymm (csSup_le_csSup hbdd ⟨_, b, ⟨hab, le_rfl⟩, rfl⟩ hsub)
    (csSup_le ⟨_, b, ⟨hab.le, le_rfl⟩, rfl⟩ fun _ ⟨x, hx, hr⟩ ↦ hr ▸ ?_)
  rcases hx.1.eq_or_lt with rfl | hax
  · refine le_of_tendsto ((hgn a ⟨le_rfl, hab.le⟩).mono_left (nhdsGT_le_nhdsWithin_Icc hab))
      (eventually_of_mem (Ioc_mem_nhdsGT hab) fun t ht ↦ ?_)
    change ‖g t‖ ≤ _; rw [hfg t ht]; exact le_csSup (hbdd.mono hsub) ⟨t, ht, rfl⟩
  · change ‖g x‖ ≤ _; rw [hfg x ⟨hax, hx.2⟩]; exact le_csSup (hbdd.mono hsub) ⟨x, ⟨hax, hx.2⟩, rfl⟩

end PsiWeightedSpace

/-- Bundled $\psi$-weighted continuous function $f \in C_{\gamma; \psi}([a, b]; E)$, represented
canonically by its continuous weighted profile $g \in C([a, b]; E)$ satisfying
$g(t) = (\psi(t) - \psi(a))^\gamma \bullet f(t)$ on $(a, b]$. -/
@[ext]
structure PsiWeightedContinuousMap (γ a b : ℝ) (ψ : ℝ → ℝ) (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] where
  /-- Continuous extension of $t \mapsto (\psi(t) - \psi(a))^\gamma \bullet f(t)$ to $[a, b]$. -/
  weightedProfile : ContinuousMap (Icc a b) E

namespace PsiWeightedContinuousMap

section AlgebraAndNorm

variable {γ a b : ℝ} {ψ : ℝ → ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Pointwise evaluation of $f \in C_{\gamma; \psi}([a, b]; E)$ on $\mathbb{R}$, equal to
$(\psi(t) - \psi(a))^{-\gamma} \bullet g(t)$ for $t \in (a, b]$ and $0$ outside $(a, b]$. -/
@[coe] noncomputable def eval (f : PsiWeightedContinuousMap γ a b ψ E) (t : ℝ) : E := by
  classical exact if ht : t ∈ Ioc a b then
    (ψ t - ψ a) ^ (-γ) • f.weightedProfile ⟨t, Ioc_subset_Icc_self ht⟩ else 0

/-- Coercion of `PsiWeightedContinuousMap` to functions $\mathbb{R} \to E$. -/
noncomputable instance instCoeFun :
    CoeFun (PsiWeightedContinuousMap γ a b ψ E) (fun _ ↦ ℝ → E) := ⟨eval⟩

theorem apply_of_mem_Ioc (f : PsiWeightedContinuousMap γ a b ψ E) {t : ℝ} (ht : t ∈ Ioc a b) :
    f t = (ψ t - ψ a) ^ (-γ) • f.weightedProfile ⟨t, Ioc_subset_Icc_self ht⟩ := by
  classical
  change (if h : t ∈ Ioc a b then
    (ψ t - ψ a) ^ (-γ) • f.weightedProfile ⟨t, Ioc_subset_Icc_self h⟩ else 0) = _
  split_ifs; rfl

theorem apply_of_notMem_Ioc (f : PsiWeightedContinuousMap γ a b ψ E) {t : ℝ} (ht : t ∉ Ioc a b) :
    f t = 0 := by
  classical
  change (if h : t ∈ Ioc a b then
    (ψ t - ψ a) ^ (-γ) • f.weightedProfile ⟨t, Ioc_subset_Icc_self h⟩ else 0) = 0
  split_ifs; rfl

/-- Zero element of `PsiWeightedContinuousMap`. -/
instance instZero : Zero (PsiWeightedContinuousMap γ a b ψ E) := ⟨⟨0⟩⟩

/-- Addition on `PsiWeightedContinuousMap`. -/
instance instAdd : Add (PsiWeightedContinuousMap γ a b ψ E) :=
  ⟨fun f g ↦ ⟨f.weightedProfile + g.weightedProfile⟩⟩

/-- Negation on `PsiWeightedContinuousMap`. -/
instance instNeg : Neg (PsiWeightedContinuousMap γ a b ψ E) := ⟨fun f ↦ ⟨-f.weightedProfile⟩⟩

/-- Subtraction on `PsiWeightedContinuousMap`. -/
instance instSub : Sub (PsiWeightedContinuousMap γ a b ψ E) :=
  ⟨fun f g ↦ ⟨f.weightedProfile - g.weightedProfile⟩⟩

/-- Natural scalar action on `PsiWeightedContinuousMap`. -/
instance instSMulNat : SMul ℕ (PsiWeightedContinuousMap γ a b ψ E) :=
  ⟨fun n f ↦ ⟨n • f.weightedProfile⟩⟩

/-- Integer scalar action on `PsiWeightedContinuousMap`. -/
instance instSMulInt : SMul ℤ (PsiWeightedContinuousMap γ a b ψ E) :=
  ⟨fun n f ↦ ⟨n • f.weightedProfile⟩⟩

/-- Real scalar multiplication on `PsiWeightedContinuousMap`. -/
instance instSMulReal : SMul ℝ (PsiWeightedContinuousMap γ a b ψ E) :=
  ⟨fun c f ↦ ⟨c • f.weightedProfile⟩⟩

@[simp] theorem zero_weightedProfile :
    (0 : PsiWeightedContinuousMap γ a b ψ E).weightedProfile = 0 := by rfl

@[simp] theorem add_weightedProfile (f g : PsiWeightedContinuousMap γ a b ψ E) :
    (f + g).weightedProfile = f.weightedProfile + g.weightedProfile := by rfl

@[simp] theorem neg_weightedProfile (f : PsiWeightedContinuousMap γ a b ψ E) :
    (-f).weightedProfile = -f.weightedProfile := by rfl

@[simp] theorem sub_weightedProfile (f g : PsiWeightedContinuousMap γ a b ψ E) :
    (f - g).weightedProfile = f.weightedProfile - g.weightedProfile := by rfl

@[simp] theorem smul_weightedProfile (c : ℝ) (f : PsiWeightedContinuousMap γ a b ψ E) :
    (c • f).weightedProfile = c • f.weightedProfile := by rfl

@[simp] theorem zero_apply (t : ℝ) : (0 : PsiWeightedContinuousMap γ a b ψ E) t = 0 := by
  by_cases ht : t ∈ Ioc a b
  · rw [apply_of_mem_Ioc _ ht]; simp
  · exact apply_of_notMem_Ioc _ ht

@[simp] theorem add_apply (f g : PsiWeightedContinuousMap γ a b ψ E) (t : ℝ) :
    (f + g) t = f t + g t := by
  by_cases ht : t ∈ Ioc a b
  · rw [apply_of_mem_Ioc _ ht, apply_of_mem_Ioc _ ht, apply_of_mem_Ioc _ ht, add_weightedProfile,
      _root_.add_apply, smul_add]
  · rw [apply_of_notMem_Ioc _ ht, apply_of_notMem_Ioc _ ht, apply_of_notMem_Ioc _ ht, add_zero]

@[simp] theorem neg_apply (f : PsiWeightedContinuousMap γ a b ψ E) (t : ℝ) : (-f) t = -f t := by
  by_cases ht : t ∈ Ioc a b
  · rw [apply_of_mem_Ioc _ ht, apply_of_mem_Ioc _ ht, neg_weightedProfile,
      _root_.neg_apply, smul_neg]
  · rw [apply_of_notMem_Ioc _ ht, apply_of_notMem_Ioc _ ht, neg_zero]

@[simp] theorem sub_apply (f g : PsiWeightedContinuousMap γ a b ψ E) (t : ℝ) :
    (f - g) t = f t - g t := by
  by_cases ht : t ∈ Ioc a b
  · rw [apply_of_mem_Ioc _ ht, apply_of_mem_Ioc _ ht, apply_of_mem_Ioc _ ht, sub_weightedProfile,
      _root_.sub_apply, smul_sub]
  · rw [apply_of_notMem_Ioc _ ht, apply_of_notMem_Ioc _ ht, apply_of_notMem_Ioc _ ht, sub_zero]

@[simp] theorem smul_apply (c : ℝ) (f : PsiWeightedContinuousMap γ a b ψ E) (t : ℝ) :
    (c • f) t = c • f t := by
  by_cases ht : t ∈ Ioc a b
  · rw [apply_of_mem_Ioc _ ht, apply_of_mem_Ioc _ ht, smul_weightedProfile,
      _root_.smul_apply, smul_comm]
  · rw [apply_of_notMem_Ioc _ ht, apply_of_notMem_Ioc _ ht, smul_zero]

/-- Additive group structure on `PsiWeightedContinuousMap`. -/
instance instAddCommGroup : AddCommGroup (PsiWeightedContinuousMap γ a b ψ E) :=
  Function.Injective.addCommGroup weightedProfile (fun _ _ ↦ PsiWeightedContinuousMap.ext)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Real module structure on `PsiWeightedContinuousMap`. -/
instance instModule : Module ℝ (PsiWeightedContinuousMap γ a b ψ E) :=
  Function.Injective.module ℝ
    { toFun := weightedProfile, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ ↦ PsiWeightedContinuousMap.ext) (fun _ _ ↦ rfl)

/-- Norm on `PsiWeightedContinuousMap` defined as `‖f.weightedProfile‖`. -/
noncomputable instance instNorm : Norm (PsiWeightedContinuousMap γ a b ψ E) :=
  ⟨fun f ↦ ‖f.weightedProfile‖⟩

/-- Normed group structure on `PsiWeightedContinuousMap` induced by `weightedProfile`. -/
noncomputable instance instNormedAddCommGroup :
    NormedAddCommGroup (PsiWeightedContinuousMap γ a b ψ E) :=
  { MetricSpace.induced weightedProfile (fun _ _ ↦ PsiWeightedContinuousMap.ext) inferInstance,
    instAddCommGroup with
    norm := Norm.norm
    dist_eq := fun f g ↦ dist_eq_norm_neg_add f.weightedProfile g.weightedProfile }

/-- Real normed space structure on `PsiWeightedContinuousMap`. -/
noncomputable instance instNormedSpace :
    NormedSpace ℝ (PsiWeightedContinuousMap γ a b ψ E) where
  norm_smul_le c f := norm_smul_le c f.weightedProfile

theorem norm_def (f : PsiWeightedContinuousMap γ a b ψ E) : ‖f‖ = ‖f.weightedProfile‖ := by rfl

/-- Canonical $\mathbb{R}$-linear isometric equivalence
$C_{\gamma; \psi}([a, b]; E) \simeq_{\mathrm{li}} C([a, b]; E)$ given by `weightedProfile`. -/
noncomputable def weightedProfileLinearIsometryEquiv :
    PsiWeightedContinuousMap γ a b ψ E ≃ₗᵢ[ℝ] ContinuousMap (Icc a b) E where
  toFun := weightedProfile
  invFun g := ⟨g⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ := fun _ ↦ rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

@[simp] theorem weightedProfileLinearIsometryEquiv_apply (f : PsiWeightedContinuousMap γ a b ψ E) :
    weightedProfileLinearIsometryEquiv f = f.weightedProfile := by rfl

@[simp] theorem weightedProfileLinearIsometryEquiv_symm_apply (g : ContinuousMap (Icc a b) E) :
    (weightedProfileLinearIsometryEquiv (γ := γ) (ψ := ψ)).symm g = ⟨g⟩ := by rfl

/-- Banach completeness of `PsiWeightedContinuousMap` when $E$ is complete. -/
instance instCompleteSpace [CompleteSpace E] :
    CompleteSpace (PsiWeightedContinuousMap γ a b ψ E) :=
  (weightedProfileLinearIsometryEquiv (γ := γ) (a := a) (b := b) (ψ := ψ)
    (E := E)).toIsometryEquiv.completeSpace

@[simp, grind =] theorem rpow_smul_apply (f : PsiWeightedContinuousMap γ a b ψ E)
    (hψ : IsPsiScaleOn a b ψ) {t : ℝ} (ht : t ∈ Ioc a b) :
    (ψ t - ψ a) ^ γ • f t = f.weightedProfile ⟨t, Ioc_subset_Icc_self ht⟩ := by
  rw [f.apply_of_mem_Ioc ht, rpow_smul_rpow_neg_smul (hψ.sub_pos ht)]

theorem memPsiWeightedContinuousOn (f : PsiWeightedContinuousMap γ a b ψ E)
    (hψ : IsPsiScaleOn a b ψ) : MemPsiWeightedContinuousOn γ a b ψ f := by
  rcases lt_or_ge b a with hba | hab
  · exact ⟨fun _ ↦ 0, by rw [Icc_eq_empty_of_lt hba]; exact continuousOn_empty _,
      fun _ ht ↦ False.elim ((ht.1.trans_le ht.2).not_gt hba)⟩
  · let clamp : ℝ → Icc a b := fun t ↦
      ⟨max a (min b t), le_max_left _ _, max_le hab (min_le_left _ _)⟩
    refine ⟨fun t ↦ f.weightedProfile (clamp t),
      (f.weightedProfile.continuous.comp ((continuous_const.max
        (continuous_const.min continuous_id)).subtype_mk _)).continuousOn, fun t ht ↦ ?_⟩
    have ht_eq : clamp t = ⟨t, Ioc_subset_Icc_self ht⟩ :=
      Subtype.ext (by simp [clamp, min_eq_right ht.2, max_eq_right ht.1.le])
    dsimp only; rw [ht_eq, ← f.rpow_smul_apply hψ ht]

theorem norm_eq_psiWeightedContinuousNorm (f : PsiWeightedContinuousMap γ a b ψ E)
    (hab : a < b) (hψ : IsPsiScaleOn a b ψ) : ‖f‖ = psiWeightedContinuousNorm γ a b ψ f := by
  refine le_antisymm ?_ ((psiWeightedContinuousNorm_le_iff hψ (f.memPsiWeightedContinuousOn hψ)
    (norm_nonneg f)).mpr fun t ht ↦ by
      rw [f.rpow_smul_apply hψ ht, norm_def]; exact f.weightedProfile.norm_coe_le_norm _)
  rw [norm_def, (ContinuousMap.norm_le _ (psiWeightedContinuousNorm_nonneg γ a b ψ f))]
  rintro ⟨x, hx⟩
  rcases hx.1.eq_or_lt with rfl | hax
  · let g : ℝ → ℝ := fun t ↦ ‖f.weightedProfile ⟨max a (min b t),
      le_max_left _ _, max_le hab.le (min_le_left _ _)⟩‖
    have hg : Continuous g := continuous_norm.comp (f.weightedProfile.continuous.comp
      ((continuous_const.max (continuous_const.min continuous_id)).subtype_mk _))
    have hga : g a = ‖f.weightedProfile ⟨a, hx⟩‖ :=
      congrArg (fun p ↦ ‖f.weightedProfile p‖) (Subtype.ext (by simp [min_eq_right hab.le]))
    refine le_of_tendsto (hga ▸ hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (eventually_of_mem (Ioc_mem_nhdsGT hab) fun t ht ↦ ?_)
    have ht_eq : g t = ‖f.weightedProfile ⟨t, Ioc_subset_Icc_self ht⟩‖ :=
      congrArg (fun p ↦ ‖f.weightedProfile p‖)
        (Subtype.ext (by simp [min_eq_right ht.2, max_eq_right ht.1.le]))
    rw [ht_eq, ← f.rpow_smul_apply hψ ht]
    exact norm_rpow_smul_le_psiWeightedContinuousNorm hψ (f.memPsiWeightedContinuousOn hψ) ht
  · rw [← f.rpow_smul_apply hψ ⟨hax, hx.2⟩]
    exact norm_rpow_smul_le_psiWeightedContinuousNorm hψ (f.memPsiWeightedContinuousOn hψ)
      ⟨hax, hx.2⟩

theorem norm_le_iff (f : PsiWeightedContinuousMap γ a b ψ E) (hab : a < b)
    (hψ : IsPsiScaleOn a b ψ) {C : ℝ} (hC : 0 ≤ C) :
    ‖f‖ ≤ C ↔ ∀ t ∈ Ioc a b, ‖(ψ t - ψ a) ^ γ • f t‖ ≤ C := by
  rw [f.norm_eq_psiWeightedContinuousNorm hab hψ]
  exact psiWeightedContinuousNorm_le_iff hψ (f.memPsiWeightedContinuousOn hψ) hC

theorem ext_Ioc {f₁ f₂ : PsiWeightedContinuousMap γ a b ψ E} (hab : a < b)
    (hψ : IsPsiScaleOn a b ψ) (h : ∀ t ∈ Ioc a b, f₁ t = f₂ t) : f₁ = f₂ := by
  rw [← sub_eq_zero, ← norm_eq_zero, (f₁ - f₂).norm_eq_psiWeightedContinuousNorm hab hψ,
    psiWeightedContinuousNorm_congr (f₂ := fun x ↦ f₁ x - f₂ x) fun t _ ↦ sub_apply f₁ f₂ t]
  exact (psiWeightedContinuousNorm_sub_eq_zero_iff_eqOn hψ (f₁.memPsiWeightedContinuousOn hψ)
    (f₂.memPsiWeightedContinuousOn hψ)).mpr h

/-- Canonical constructor lifting an unbundled `u` satisfying `MemPsiWeightedContinuousOn` into
`PsiWeightedContinuousMap`. -/
noncomputable def ofMem (hab : a < b) (hψ : IsPsiScaleOn a b ψ) {u : ℝ → E}
    (hu : MemPsiWeightedContinuousOn γ a b ψ u) : PsiWeightedContinuousMap γ a b ψ E :=
  let hF := (memPsiWeightedContinuousOn_iff_comp_psiInvOn hab hψ).mp hu
  ⟨⟨(Icc a b).domRestrict (Classical.choose hF ∘ ψ), continuousOn_iff_continuous_domRestrict.mp
    ((Classical.choose_spec hF).1.comp hψ.continuousOn (bijOn_Icc_psi hab.le hψ).mapsTo)⟩⟩

@[simp] theorem ofMem_apply_of_mem_Ioc (hab : a < b) (hψ : IsPsiScaleOn a b ψ) {u : ℝ → E}
    (hu : MemPsiWeightedContinuousOn γ a b ψ u) {t : ℝ} (ht : t ∈ Ioc a b) :
    ofMem hab hψ hu t = u t := by
  let hF := (memPsiWeightedContinuousOn_iff_comp_psiInvOn hab hψ).mp hu
  rw [apply_of_mem_Ioc _ ht]
  change (ψ t - ψ a) ^ (-γ) • Classical.choose hF (ψ t) = u t
  rw [(Classical.choose_spec hF).2 (ψ t) (mem_Ioc_psi hab hψ ht), Function.comp_apply,
    psiInvOn_apply_self hab.le hψ (Ioc_subset_Icc_self ht),
    rpow_neg_smul_rpow_smul (hψ.sub_pos ht)]

@[simp] theorem norm_ofMem (hab : a < b) (hψ : IsPsiScaleOn a b ψ) {u : ℝ → E}
    (hu : MemPsiWeightedContinuousOn γ a b ψ u) :
    ‖ofMem hab hψ hu‖ = psiWeightedContinuousNorm γ a b ψ u := by
  rw [(ofMem hab hψ hu).norm_eq_psiWeightedContinuousNorm hab hψ]
  exact psiWeightedContinuousNorm_congr fun _ ht ↦ ofMem_apply_of_mem_Ioc hab hψ hu ht

/-- **Arzelà–Ascoli relative compactness in $C_{\gamma; \psi}([a, b]; E)$**: when $E$ is a proper
metric space, any norm-bounded subset $S \subseteq C_{\gamma; \psi}([a, b]; E)$ whose weighted
profiles are equicontinuous on $[a, b]$ has compact closure. -/
theorem isCompact_closure_of_bounded_of_equicontinuous [ProperSpace E]
    {S : Set (PsiWeightedContinuousMap γ a b ψ E)} (hS_bdd : Bornology.IsBounded S)
    (hS_equi : Equicontinuous (fun f : S ↦ (f.val.weightedProfile : Icc a b → E))) :
    IsCompact (closure S) := by
  obtain ⟨R, hR⟩ := hS_bdd.subset_closedBall 0
  let e := weightedProfileLinearIsometryEquiv (γ := γ) (a := a) (b := b) (ψ := ψ) (E := E)
  have hcomp : IsCompact (closure (range fun f : S ↦ e f.val)) :=
    ArzelaAscoli.isCompact_closure_range_of_equicontinuous hS_equi fun x ↦
      ⟨Metric.closedBall 0 R, isCompact_closedBall 0 R, fun f ↦ by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact (f.val.weightedProfile.norm_coe_le_norm x).trans
          (by simpa [Metric.mem_closedBall, dist_zero_right, norm_def] using hR f.property)⟩
  have hrng : (range fun f : S ↦ e f.val) = e '' S := by ext g; simp [e]
  rw [hrng] at hcomp
  exact (hcomp.image e.symm.continuous).of_isClosed_subset isClosed_closure fun f hf ↦
    ⟨e f, image_closure_subset_closure_image e.continuous ⟨f, hf, rfl⟩, e.symm_apply_apply f⟩

end AlgebraAndNorm

end PsiWeightedContinuousMap

/-! ### 4. Power Rules, Semigroup, Boundedness, Injectivity, and Mittag-Leffler Identity -/

section PsiFractionalCalculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Euler Beta power rule for `psiRiemannLiouvilleIntegral`. -/
theorem psiRiemannLiouvilleIntegral_sub_rpow {μ δ a b x : ℝ} {ψ : ℝ → ℝ}
    (hμ : 0 < μ) (hδ : 0 < δ) (hab : a < b) (hψ : IsPsiScaleOn a b ψ) (hx : x ∈ Ioc a b) :
    psiRiemannLiouvilleIntegral μ a ψ (fun t ↦ (ψ t - ψ a) ^ (δ - 1)) x =
      Real.Gamma δ / Real.Gamma (μ + δ) * (ψ x - ψ a) ^ (μ + δ - 1) := by
  have hψx := mem_Ioc_psi hab hψ hx
  rw [psiRiemannLiouvilleIntegral_eq_riemannLiouvilleIntegral hab hψ (Ioc_subset_Icc_self hx),
    riemannLiouvilleIntegral_congr (g := fun u ↦ (u - ψ a) ^ (δ - 1)) fun u hu ↦ by
      dsimp only [Function.comp_apply]
      rw [apply_psiInvOn hab.le hψ ⟨hu.1.le, hu.2.le.trans hψx.2⟩],
    riemannLiouvilleIntegral_sub_rpow hμ (by linarith) hψx.1,
    show δ - 1 + 1 = δ by ring, show μ + (δ - 1) + 1 = μ + δ by ring,
    show μ + (δ - 1) = μ + δ - 1 by ring]

theorem psiRiemannLiouvilleIntegral_sub_rpow_smul [CompleteSpace E] {μ δ a b x : ℝ} {ψ : ℝ → ℝ}
    (hμ : 0 < μ) (hδ : 0 < δ) (hab : a < b) (hψ : IsPsiScaleOn a b ψ) (hx : x ∈ Ioc a b) (c : E) :
    psiRiemannLiouvilleIntegral μ a ψ (fun t ↦ (ψ t - ψ a) ^ (δ - 1) • c) x =
      (Real.Gamma δ / Real.Gamma (μ + δ) * (ψ x - ψ a) ^ (μ + δ - 1)) • c := by
  rw [psiRiemannLiouvilleIntegral_def]; simp_rw [smul_smul]
  rw [integral_smul_const, ← psiRiemannLiouvilleIntegral_sub_rpow hμ hδ hab hψ hx,
    psiRiemannLiouvilleIntegral_def]; simp only [smul_eq_mul]

theorem unitalPsiRiemannLiouvilleIntegral_sub_rpow {μ δ a b x : ℝ} {ψ : ℝ → ℝ}
    (hμ : 0 ≤ μ) (hδ : 0 < δ) (hab : a < b) (hψ : IsPsiScaleOn a b ψ) (hx : x ∈ Ioc a b) :
    unitalPsiRiemannLiouvilleIntegral μ a ψ (fun t ↦ (ψ t - ψ a) ^ (δ - 1)) x =
      Real.Gamma δ / Real.Gamma (μ + δ) * (ψ x - ψ a) ^ (μ + δ - 1) := by
  rcases hμ.eq_or_lt with rfl | hpos
  · rw [unitalPsiRiemannLiouvilleIntegral_zero_order, zero_add,
      div_self (Real.Gamma_pos_of_pos hδ).ne', one_mul]
  · rw [unitalPsiRiemannLiouvilleIntegral_of_pos hpos,
      psiRiemannLiouvilleIntegral_sub_rpow hpos hδ hab hψ hx]

theorem unitalPsiRiemannLiouvilleIntegral_sub_rpow_smul [CompleteSpace E] {μ δ a b x : ℝ}
    {ψ : ℝ → ℝ} (hμ : 0 ≤ μ) (hδ : 0 < δ) (hab : a < b) (hψ : IsPsiScaleOn a b ψ)
    (hx : x ∈ Ioc a b) (c : E) :
    unitalPsiRiemannLiouvilleIntegral μ a ψ (fun t ↦ (ψ t - ψ a) ^ (δ - 1) • c) x =
      (Real.Gamma δ / Real.Gamma (μ + δ) * (ψ x - ψ a) ^ (μ + δ - 1)) • c := by
  rcases hμ.eq_or_lt with rfl | hpos
  · rw [unitalPsiRiemannLiouvilleIntegral_zero_order, zero_add,
      div_self (Real.Gamma_pos_of_pos hδ).ne', one_mul]
  · rw [unitalPsiRiemannLiouvilleIntegral_of_pos hpos,
      psiRiemannLiouvilleIntegral_sub_rpow_smul hpos hδ hab hψ hx c]

theorem psiRiemannLiouvilleIntegrable_of_memPsiWeightedContinuousOn {μ γ a b x : ℝ} {ψ : ℝ → ℝ}
    {f : ℝ → E} (hμ : 0 < μ) (hγ : γ < 1) (hab : a < b) (hψ : IsPsiScaleOn a b ψ)
    (hf : MemPsiWeightedContinuousOn γ a b ψ f) (hx : x ∈ Icc a b) :
    PsiRiemannLiouvilleIntegrable μ a ψ f x :=
  (psiRiemannLiouvilleIntegrable_iff_riemannLiouvilleIntegrable hab hψ hx).mpr
    (riemannLiouvilleIntegrable_of_memWeightedContinuousOn hμ hγ
      ((memPsiWeightedContinuousOn_iff_comp_psiInvOn hab hψ).mp hf)
      ((bijOn_Icc_psi hab.le hψ).mapsTo hx))

/-- Every $f \in C_{\gamma; \psi}([a, b]; E)$ with $\gamma < 1$ and admissible $\psi$ is interval
integrable on $[a, x]$ for every $x \in [a, b]$. -/
theorem MemPsiWeightedContinuousOn.intervalIntegrable {γ a b x : ℝ} {ψ : ℝ → ℝ} {f : ℝ → E}
    (hf : MemPsiWeightedContinuousOn γ a b ψ f) (hψ : IsPsiScaleOn a b ψ) (hγ : γ < 1)
    (hx : x ∈ Icc a b) : IntervalIntegrable f volume a x := by
  rcases hx.1.eq_or_lt with rfl | hax
  · exact IntervalIntegrable.refl
  · have hab : a < b := hax.trans_le hx.2
    have hint : IntegrableOn (fun t ↦ deriv ψ t • f t) (Ioo a x) := by
      simpa [psiRiemannLiouvilleIntegrable_iff, Real.Gamma_one] using
        psiRiemannLiouvilleIntegrable_of_memPsiWeightedContinuousOn zero_lt_one hγ hab hψ hf hx
    obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨a, le_rfl, hab.le⟩
      (hψ.contDiffOn.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl)
    have hm : 0 < derivWithin ψ (Icc a b) t₀ := hψ.derivWithin_pos ht₀
    refine (intervalIntegrable_iff_integrableOn_Ioo_of_le hax.le).mpr
      ((hint.norm.const_mul (derivWithin ψ (Icc a b) t₀)⁻¹).mono' (((hf.continuousOn_Ioc hψ).mono
        (Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc_right hx.2))).aestronglyMeasurable
          measurableSet_Ioo) ?_)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hle : derivWithin ψ (Icc a b) t₀ ≤ deriv ψ t :=
      hψ.derivWithin_eq_deriv ⟨ht.1, ht.2.trans_le hx.2⟩ ▸ hmin ⟨ht.1.le, ht.2.le.trans hx.2⟩
    rw [norm_smul, Real.norm_of_nonneg (hm.le.trans hle)]
    exact (le_inv_mul_iff₀ hm).mpr (mul_le_mul_of_nonneg_right hle (norm_nonneg _))

private lemma eqOn_psiRL_comp_psiInvOn {μ a b : ℝ} {ψ : ℝ → ℝ} {f : ℝ → E}
    (hab : a < b) (hψ : IsPsiScaleOn a b ψ) :
    EqOn ((psiRiemannLiouvilleIntegral μ a ψ f) ∘ psiInvOn a b ψ)
      (riemannLiouvilleIntegral μ (ψ a) (f ∘ psiInvOn a b ψ)) (Icc (ψ a) (ψ b)) := fun u hu ↦ by
  dsimp only [Function.comp_apply]
  rw [psiRiemannLiouvilleIntegral_eq_riemannLiouvilleIntegral hab hψ
    (psiInvOn_mem_Icc hab.le hψ hu), apply_psiInvOn hab.le hψ hu]

theorem memPsiWeightedContinuousOn_psiRiemannLiouvilleIntegral {μ γ a b : ℝ} {ψ : ℝ → ℝ}
    {f : ℝ → E} (hμ : 0 < μ) (hγ : γ < 1) (hab : a < b) (hψ : IsPsiScaleOn a b ψ)
    (hf : MemPsiWeightedContinuousOn γ a b ψ f) :
    MemPsiWeightedContinuousOn γ a b ψ (psiRiemannLiouvilleIntegral μ a ψ f) :=
  (memPsiWeightedContinuousOn_iff_comp_psiInvOn hab hψ).mpr
    ((memWeightedContinuousOn_riemannLiouvilleIntegral hμ hγ
      ((memPsiWeightedContinuousOn_iff_comp_psiInvOn hab hψ).mp hf)).congr
      ((eqOn_psiRL_comp_psiInvOn hab hψ).symm.mono Ioc_subset_Icc_self))

/-- Operator norm bound on $C_{\gamma; \psi}([a, b]; E)$:
$\|I_{a^+}^{\mu; \psi} f\|_{C_{\gamma; \psi}} \le
\frac{\Gamma(1 - \gamma)}{\Gamma(1 - \gamma + \mu)} (\psi(b) - \psi(a))^\mu
\|f\|_{C_{\gamma; \psi}}$. -/
theorem psiWeightedContinuousNorm_psiRiemannLiouvilleIntegral_le {μ γ a b : ℝ} {ψ : ℝ → ℝ}
    {f : ℝ → E} (hμ : 0 < μ) (hγ : γ < 1) (hab : a < b) (hψ : IsPsiScaleOn a b ψ)
    (hf : MemPsiWeightedContinuousOn γ a b ψ f) :
    psiWeightedContinuousNorm γ a b ψ (psiRiemannLiouvilleIntegral μ a ψ f) ≤
      Real.Gamma (1 - γ) / Real.Gamma (1 - γ + μ) * (ψ b - ψ a) ^ μ *
        psiWeightedContinuousNorm γ a b ψ f := by
  rw [psiWeightedContinuousNorm_eq_comp_psiInvOn hab hψ,
    psiWeightedContinuousNorm_eq_comp_psiInvOn hab hψ,
    weightedContinuousNorm_congr ((eqOn_psiRL_comp_psiInvOn hab hψ).mono Ioc_subset_Icc_self)]
  exact weightedContinuousNorm_riemannLiouvilleIntegral_le hμ hγ
    (hψ.strictMonoOn hab.le ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab)
    ((memPsiWeightedContinuousOn_iff_comp_psiInvOn hab hψ).mp hf)

theorem memPsiWeightedContinuousOn_zero_psiRiemannLiouvilleIntegral {μ γ a b : ℝ} {ψ : ℝ → ℝ}
    {f : ℝ → E} (hμ : 0 < μ) (hγ : γ < 1) (hγμ : γ ≤ μ) (hab : a < b) (hψ : IsPsiScaleOn a b ψ)
    (hf : MemPsiWeightedContinuousOn γ a b ψ f) :
    MemPsiWeightedContinuousOn 0 a b ψ (psiRiemannLiouvilleIntegral μ a ψ f) :=
  (memPsiWeightedContinuousOn_iff_comp_psiInvOn hab hψ).mpr
    ((memWeightedContinuousOn_zero_riemannLiouvilleIntegral hμ hγ hγμ
      ((memPsiWeightedContinuousOn_iff_comp_psiInvOn hab hψ).mp hf)).congr
      ((eqOn_psiRL_comp_psiInvOn hab hψ).symm.mono Ioc_subset_Icc_self))

theorem psiWeightedContinuousNorm_zero_psiRiemannLiouvilleIntegral_le {μ γ a b : ℝ} {ψ : ℝ → ℝ}
    {f : ℝ → E} (hμ : 0 < μ) (hγ : γ < 1) (hγμ : γ ≤ μ) (hab : a < b) (hψ : IsPsiScaleOn a b ψ)
    (hf : MemPsiWeightedContinuousOn γ a b ψ f) :
    psiWeightedContinuousNorm 0 a b ψ (psiRiemannLiouvilleIntegral μ a ψ f) ≤
      Real.Gamma (1 - γ) / Real.Gamma (1 - γ + μ) * (ψ b - ψ a) ^ (μ - γ) *
        psiWeightedContinuousNorm γ a b ψ f := by
  rw [psiWeightedContinuousNorm_eq_comp_psiInvOn hab hψ,
    psiWeightedContinuousNorm_eq_comp_psiInvOn hab hψ,
    weightedContinuousNorm_congr ((eqOn_psiRL_comp_psiInvOn hab hψ).mono Ioc_subset_Icc_self)]
  exact weightedContinuousNorm_zero_riemannLiouvilleIntegral_le hμ hγ hγμ
    (hψ.strictMonoOn hab.le ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab)
    ((memPsiWeightedContinuousOn_iff_comp_psiInvOn hab hψ).mp hf)

theorem continuousOn_Icc_psiRiemannLiouvilleIntegral_of_lt {μ γ a b : ℝ} {ψ : ℝ → ℝ} {f : ℝ → E}
    (hμ : 0 < μ) (hγ : γ < 1) (hγμ : γ < μ) (hab : a < b) (hψ : IsPsiScaleOn a b ψ)
    (hf : MemPsiWeightedContinuousOn γ a b ψ f) :
    ContinuousOn (psiRiemannLiouvilleIntegral μ a ψ f) (Icc a b) :=
  ((continuousOn_Icc_riemannLiouvilleIntegral_of_lt hμ hγ hγμ
    ((memPsiWeightedContinuousOn_iff_comp_psiInvOn hab hψ).mp hf)).comp hψ.continuousOn
    (bijOn_Icc_psi hab.le hψ).mapsTo).congr fun _ hx ↦
      psiRiemannLiouvilleIntegral_eq_riemannLiouvilleIntegral hab hψ hx

/-- **$\psi$-Riemann–Liouville fractional semigroup theorem on $C_{\gamma; \psi}([a, b]; E)$**. -/
theorem psiRiemannLiouvilleIntegral_comp_of_memPsiWeightedContinuousOn [CompleteSpace E]
    {μ χ γ a b x : ℝ} {ψ : ℝ → ℝ} {f : ℝ → E} (hμ : 0 < μ) (hχ : 0 < χ) (hγ : γ < 1)
    (hab : a < b) (hψ : IsPsiScaleOn a b ψ) (hf : MemPsiWeightedContinuousOn γ a b ψ f)
    (hx : x ∈ Icc a b) :
    psiRiemannLiouvilleIntegral μ a ψ (psiRiemannLiouvilleIntegral χ a ψ f) x =
      psiRiemannLiouvilleIntegral (μ + χ) a ψ f x := by
  have hψxb := (hψ.strictMonoOn hab.le).monotoneOn hx ⟨hab.le, le_rfl⟩ hx.2
  rw [psiRiemannLiouvilleIntegral_eq_riemannLiouvilleIntegral hab hψ hx,
    psiRiemannLiouvilleIntegral_eq_riemannLiouvilleIntegral hab hψ hx,
    riemannLiouvilleIntegral_congr ((eqOn_psiRL_comp_psiInvOn hab hψ).mono
      (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right hψxb))),
    riemannLiouvilleIntegral_comp_of_memWeightedContinuousOn hμ hχ hγ
      ((memPsiWeightedContinuousOn_iff_comp_psiInvOn hab hψ).mp hf)
      ((bijOn_Icc_psi hab.le hψ).mapsTo hx)]

theorem psiRiemannLiouvilleIntegral_comp_of_continuousOn [CompleteSpace E]
    {μ χ a b x : ℝ} {ψ : ℝ → ℝ} {f : ℝ → E} (hμ : 0 < μ) (hχ : 0 < χ) (hab : a < b)
    (hψ : IsPsiScaleOn a b ψ) (hf : ContinuousOn f (Icc a b)) (hx : x ∈ Icc a b) :
    psiRiemannLiouvilleIntegral μ a ψ (psiRiemannLiouvilleIntegral χ a ψ f) x =
      psiRiemannLiouvilleIntegral (μ + χ) a ψ f x :=
  psiRiemannLiouvilleIntegral_comp_of_memPsiWeightedContinuousOn hμ hχ zero_lt_one hab hψ
    (MemPsiWeightedContinuousOn.of_continuousOn le_rfl hψ hf) hx

/-- **Abel injectivity of $I_{a^+}^{\mu; \psi}$ on $C_{\gamma; \psi}([a, b]; E)$**. -/
theorem eqOn_zero_of_psiRiemannLiouvilleIntegral_eq_zero_of_memPsiWeightedContinuousOn
    [CompleteSpace E] {μ γ a b : ℝ} {ψ : ℝ → ℝ} {g : ℝ → E}
    (hμ0 : 0 < μ) (hμ1 : μ < 1) (hγ : γ < 1) (hab : a < b) (hψ : IsPsiScaleOn a b ψ)
    (hg : MemPsiWeightedContinuousOn γ a b ψ g)
    (hzero : ∀ s ∈ Ioc a b, psiRiemannLiouvilleIntegral μ a ψ g s = 0) :
    EqOn g 0 (Ioc a b) := by
  have hG : EqOn (g ∘ psiInvOn a b ψ) 0 (Ioc (ψ a) (ψ b)) :=
    eqOn_zero_of_riemannLiouvilleIntegral_eq_zero_of_memWeightedContinuousOn hμ0 hμ1 hγ
      ((memPsiWeightedContinuousOn_iff_comp_psiInvOn hab hψ).mp hg) fun u hu ↦ by
        have hs := psiInvOn_mem_Ioc hab hψ hu
        rw [← apply_psiInvOn hab.le hψ (Ioc_subset_Icc_self hu),
          ← psiRiemannLiouvilleIntegral_eq_riemannLiouvilleIntegral hab hψ (Ioc_subset_Icc_self hs),
          hzero _ hs]
  exact fun x hx ↦ by
    simpa [psiInvOn_apply_self hab.le hψ (Ioc_subset_Icc_self hx)] using hG (mem_Ioc_psi hab hψ hx)

private lemma mul_riemannLiouvilleIntegral_mittagLefflerOne {μ a x : ℝ} (hμ : 0 < μ) (c : ℝ)
    (hax : a ≤ x) :
    c * riemannLiouvilleIntegral μ a (fun t ↦ Real.mittagLefflerOne μ (c * (t - a) ^ μ)) x =
      Real.mittagLefflerOne μ (c * (x - a) ^ μ) - 1 := by
  rcases hax.eq_or_lt with rfl | hlt
  · simp [Real.zero_rpow hμ.ne', Real.mittagLefflerOne_zero]
  · let L : ℝ := x - a
    have hL : 0 < L := _root_.sub_pos.mpr hlt
    have hGμ : 0 < Real.Gamma μ := Real.Gamma_pos_of_pos hμ
    let F : ℕ → ℝ → ℝ := fun k t ↦
      ((x - t) ^ (μ - 1) / Real.Gamma μ) * ((c * (t - a) ^ μ) ^ k / Real.Gamma (μ * k + 1))
    let B : ℕ → ℝ → ℝ := fun k t ↦
      ((|c| * L ^ μ) ^ k / Real.Gamma (μ * k + 1)) * ((x - t) ^ (μ - 1) / Real.Gamma μ)
    have hker_int : IntegrableOn (fun t ↦ (x - t) ^ (μ - 1) / Real.Gamma μ) (Ioo a x) := by
      simpa [riemannLiouvilleIntegrable_iff] using
        ContinuousOn.riemannLiouvilleIntegrable hμ (continuousOn_const (c := (1 : ℝ)))
    have hmeas_F : ∀ k, AEStronglyMeasurable (F k) (volume.restrict (Ioo a x)) := fun k ↦
      ((((continuousOn_const (s := Ioo a x)).sub continuousOn_id).rpow_const
          fun _ ht ↦ Or.inl (_root_.sub_pos.mpr ht.2).ne').div_const _ |>.mul
        (((continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).rpow_const
          fun _ _ ↦ Or.inr hμ.le)).pow k).div_const _)).aestronglyMeasurable measurableSet_Ioo
    have hnorm_F : ∀ k, ∀ᵐ t ∂volume.restrict (Ioo a x), ‖F k t‖ ≤ B k t := fun k ↦ by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have hta : 0 < t - a := _root_.sub_pos.mpr ht.1
      have hxt : 0 < x - t := _root_.sub_pos.mpr ht.2
      have hGk : 0 < Real.Gamma (μ * k + 1) := Real.Gamma_pos_of_pos (by positivity)
      have hpow_le : |(c * (t - a) ^ μ) ^ k| ≤ (|c| * L ^ μ) ^ k := by
        rw [abs_pow, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hta _)]
        exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow hta.le (sub_le_sub_right ht.2.le a) hμ.le) (abs_nonneg c)) k
      dsimp only [F, B]
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (Real.rpow_pos_of_pos hxt _),
        abs_of_pos hGμ, abs_div, abs_of_pos hGk, mul_comm]
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hpow_le hGk.le) (by positivity)
    have hint_sum := hasSum_integral_of_dominated_convergence
      (f := fun t ↦ ((x - t) ^ (μ - 1) / Real.Gamma μ) * Real.mittagLefflerOne μ (c * (t - a) ^ μ))
      B hmeas_F hnorm_F
      (Filter.Eventually.of_forall fun _ ↦
        (Real.hasSum_mittagLeffler hμ 1 (|c| * L ^ μ)).summable.mul_right _)
      (by simp_rw [B, tsum_mul_right]; exact hker_int.const_mul _)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with t _
          rw [Real.mittagLefflerOne_def]
          exact (Real.hasSum_mittagLeffler hμ 1 (c * (t - a) ^ μ)).mul_left _)
    have hterm : ∀ k : ℕ, c * ∫ t in Ioo a x, F k t =
        (c * L ^ μ) ^ (k + 1) / Real.Gamma (μ * ((k + 1 : ℕ) : ℝ) + 1) := fun k ↦ by
      have hGk : 0 < Real.Gamma (μ * k + 1) := Real.Gamma_pos_of_pos (by positivity)
      have hcongr : (∫ t in Ioo a x, F k t) = (c ^ k / Real.Gamma (μ * k + 1)) *
          riemannLiouvilleIntegral μ a (fun t ↦ (t - a) ^ (μ * k)) x := by
        rw [riemannLiouvilleIntegral_def, ← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
        dsimp only [F]; rw [smul_eq_mul, mul_pow, ← Real.rpow_natCast ((t - a) ^ μ) k,
          ← Real.rpow_mul (_root_.sub_pos.mpr ht.1).le]; ring
      have hLpow : L ^ (μ + μ * (k : ℝ)) = (L ^ μ) ^ (k + 1) := by
        rw [← Real.rpow_natCast (L ^ μ) (k + 1), ← Real.rpow_mul hL.le]; congr 1; push_cast; ring
      rw [hcongr, riemannLiouvilleIntegral_sub_rpow hμ
        (by linarith [mul_nonneg hμ.le (Nat.cast_nonneg (α := ℝ) k)]) hlt]
      change c * (c ^ k / Real.Gamma (μ * k + 1) *
        (Real.Gamma (μ * k + 1) / Real.Gamma (μ + μ * k + 1) * L ^ (μ + μ * k))) = _
      rw [hLpow, show μ + μ * (k : ℝ) + 1 = μ * ((k + 1 : ℕ) : ℝ) + 1 by push_cast; ring, mul_pow]
      field_simp [hGk.ne', (Real.Gamma_pos_of_pos
        (by positivity : 0 < μ * ((k + 1 : ℕ) : ℝ) + 1)).ne']; ring
    have h1 : HasSum (fun k : ℕ ↦ c * ∫ t in Ioo a x, F k t)
        (c * riemannLiouvilleIntegral μ a
          (fun t ↦ Real.mittagLefflerOne μ (c * (t - a) ^ μ)) x) := by
      rw [riemannLiouvilleIntegral_def]; simpa only [smul_eq_mul] using hint_sum.mul_left c
    simp_rw [hterm] at h1
    exact h1.unique (by
      simpa [Finset.sum_range_one, Real.Gamma_one, ← Real.mittagLefflerOne_def] using
        (hasSum_nat_add_iff' 1).mpr (Real.hasSum_mittagLeffler hμ 1 (c * L ^ μ)))

/-- **Mittag-Leffler $\psi$-fractional integral identity**:
$c \cdot I_{a^+}^{\mu; \psi}(s \mapsto E_\mu(c(\psi(s) - \psi(a))^\mu))(x) =
E_\mu(c(\psi(x) - \psi(a))^\mu) - 1$. -/
theorem mul_psiRiemannLiouvilleIntegral_mittagLefflerOne {μ a b x : ℝ} {ψ : ℝ → ℝ}
    (hμ : 0 < μ) (c : ℝ) (hab : a < b) (hψ : IsPsiScaleOn a b ψ) (hx : x ∈ Icc a b) :
    c * psiRiemannLiouvilleIntegral μ a ψ
        (fun s ↦ Real.mittagLefflerOne μ (c * (ψ s - ψ a) ^ μ)) x =
      Real.mittagLefflerOne μ (c * (ψ x - ψ a) ^ μ) - 1 := by
  have hψax := (hψ.strictMonoOn hab.le).monotoneOn ⟨le_rfl, hab.le⟩ hx hx.1
  have hψxb := (hψ.strictMonoOn hab.le).monotoneOn hx ⟨hab.le, le_rfl⟩ hx.2
  rw [psiRiemannLiouvilleIntegral_eq_riemannLiouvilleIntegral hab hψ hx,
    riemannLiouvilleIntegral_congr
      (g := fun u ↦ Real.mittagLefflerOne μ (c * (u - ψ a) ^ μ)) fun u hu ↦ by
        dsimp only [Function.comp_apply]
        rw [apply_psiInvOn hab.le hψ ⟨hu.1.le, hu.2.le.trans hψxb⟩],
    mul_riemannLiouvilleIntegral_mittagLefflerOne hμ c hψax]

theorem psiRiemannLiouvilleIntegral_mittagLefflerOne_of_ne_zero {μ a b x c : ℝ} {ψ : ℝ → ℝ}
    (hμ : 0 < μ) (hc : c ≠ 0) (hab : a < b) (hψ : IsPsiScaleOn a b ψ) (hx : x ∈ Icc a b) :
    psiRiemannLiouvilleIntegral μ a ψ
        (fun s ↦ Real.mittagLefflerOne μ (c * (ψ s - ψ a) ^ μ)) x =
      c⁻¹ * (Real.mittagLefflerOne μ (c * (ψ x - ψ a) ^ μ) - 1) :=
  (eq_inv_mul_iff_mul_eq₀ hc).mpr (mul_psiRiemannLiouvilleIntegral_mittagLefflerOne hμ c hab hψ hx)

theorem exists_memPsiWeightedContinuousOn [Nontrivial E] {γ a b : ℝ} {ψ : ℝ → ℝ}
    (hψ : IsPsiScaleOn a b ψ) : ∃ f : ℝ → E, f ≠ 0 ∧ MemPsiWeightedContinuousOn γ a b ψ f := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  refine ⟨fun x ↦ if x = a then v else (ψ x - ψ a) ^ (-γ) • v,
    fun h ↦ hv (by simpa using congrFun h a), ?_⟩
  exact (memPsiWeightedContinuousOn_sub_rpow_smul (δ := 1 - γ) hψ (by linarith) v).congr
    fun x hx ↦ by dsimp only; rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hx.1.ne' h),
      show 1 - γ - 1 = -γ by ring]

theorem exists_not_memPsiWeightedContinuousOn [Nontrivial E] {γ a b : ℝ} {ψ : ℝ → ℝ}
    (hab : a < b) (hψ : IsPsiScaleOn a b ψ) :
    ∃ f : ℝ → E, ¬ MemPsiWeightedContinuousOn γ a b ψ f := by
  obtain ⟨F, hF⟩ := exists_not_memWeightedContinuousOn (E := E) (μ := γ)
    (hψ.strictMonoOn hab.le ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab)
  refine ⟨F ∘ ψ, fun h ↦ hF (((memPsiWeightedContinuousOn_iff_comp_psiInvOn hab hψ).mp h).congr
    fun u hu ↦ ?_)⟩
  dsimp only [Function.comp_apply]; rw [apply_psiInvOn hab.le hψ (Ioc_subset_Icc_self hu)]

end PsiFractionalCalculus

end PsiHilfer
