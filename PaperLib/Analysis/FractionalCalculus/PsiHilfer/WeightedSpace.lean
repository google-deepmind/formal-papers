module

public import PaperLib.Analysis.SpecialFunctions.HilferFractional.WeightedSpace

import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# $\Psi$-Weighted Continuous Spaces and $\Psi$-Riemann–Liouville Fractional Integrals

Develops $\Psi$-weighted continuous spaces $C_{\gamma; \Psi}([a, b]; E)$ and left-sided
$\Psi$-Riemann–Liouville fractional integrals $I_{a^+}^{\mu; \Psi}$ on general real normed and
Banach spaces $E$, for any strictly increasing $C^1$ profile $\Psi$ on $[a, b]$ with $\Psi' > 0$.
By establishing the $C^1$-diffeomorphism inverse $\Psi^{-1}$ on $[\Psi(a), \Psi(b)]$ and
one-dimensional Jacobian change-of-variables conjugation with `riemannLiouvilleIntegral` and
`MemWeightedContinuousOn`, we transport completeness, weighted boundedness, smoothing, semigroup
composition, power rules, and injectivity from classical Riemann–Liouville theory.

## Main declarations

- `PaperLib.MeasureTheory.IsPsiScale`: regularity class for $\Psi \in C^1([a, b])$ with
  $\Psi' > 0$ on $[a, b]$ (and its inverse `PaperLib.MeasureTheory.IsPsiScale.invFun` on
  $[\Psi(a), \Psi(b)]$).
- `PaperLib.MeasureTheory.MemPsiWeightedContinuousOn`,
  `PaperLib.MeasureTheory.psiWeightedContinuousNorm`:
  $\Psi$-weighted continuous spaces $C_{\gamma; \Psi}([a, b]; E)$, conjugation isometry, and
  Banach completeness `PaperLib.MeasureTheory.exists_memPsiWeightedContinuousOn_tendsto_of_cauchy`.
- `PaperLib.MeasureTheory.psiRiemannLiouvilleIntegral`,
  `PaperLib.MeasureTheory.PsiRiemannLiouvilleIntegrable`,
  `PaperLib.MeasureTheory.unitalPsiRiemannLiouvilleIntegral`: left-sided $\Psi$-Riemann–Liouville
  fractional integral and its unital order-$0$ extension.
- `PaperLib.MeasureTheory.psiRiemannLiouvilleIntegral_comp`,
  `PaperLib.MeasureTheory.psiRiemannLiouvilleIntegrable_comp_iff`,
  `PaperLib.MeasureTheory.psiRiemannLiouvilleIntegral_eq_riemannLiouvilleIntegral_comp_invFun`,
  `PaperLib.MeasureTheory.psiRiemannLiouvilleIntegral_sub_rpow`,
  `PaperLib.MeasureTheory.psiRiemannLiouvilleIntegral_comp_of_memPsiWeightedContinuousOn`,
  `PaperLib.MeasureTheory.memPsiWeightedContinuousOn_psiRiemannLiouvilleIntegral`,
  `PaperLib.MeasureTheory.psiWeightedContinuousNorm_psiRiemannLiouvilleIntegral_le`,
  `PaperLib.MeasureTheory.memPsiWeightedContinuousOn_zero_psiRiemannLiouvilleIntegral`,
  `PaperLib.MeasureTheory.continuousOn_Icc_psiRiemannLiouvilleIntegral_of_lt`:
  conjugation identities, power rule, semigroup law, boundedness, and smoothing.

## References

* Kishor D. Kucche, Jyoti P. Kharade, *Global Existence and Ulam--Hyers Stability of
  $\Psi$--Hilfer Fractional Differential Equations*, arXiv:1807.10105 (2018) (source licensed
  under CC BY 4.0).
-/

public section

open Filter _root_.MeasureTheory Set
open scoped Topology Interval

namespace PaperLib.MeasureTheory

/-! ### 1. Smooth Strictly Increasing Profile $\Psi$ and Its Inverse -/

section PsiProfile

/-- Regularity predicate for a $\Psi$-Hilfer profile function on $[a, b]$:
$a < b$, $\Psi$ is differentiable on $[a, b]$ (via `HasDerivWithinAt` on $[a, b]$ with its
derivative `deriv Ψ`), `deriv Ψ` is continuous on $[a, b]$, and `0 < deriv Ψ t` on $[a, b]$. -/
structure IsPsiScale (Ψ : ℝ → ℝ) (a b : ℝ) : Prop where
  /-- Strictly ordered interval endpoints $a < b$. -/
  lt : a < b
  /-- $\Psi$ is differentiable on $[a, b]$ within $[a, b]$ with derivative `deriv Ψ`. -/
  hasDerivWithinAt : ∀ t ∈ Icc a b, HasDerivWithinAt Ψ (deriv Ψ t) (Icc a b) t
  /-- $\Psi'$ is continuous on $[a, b]$. -/
  continuousOn_deriv : ContinuousOn (deriv Ψ) (Icc a b)
  /-- $\Psi'(t) > 0$ for all $t \in [a, b]$. -/
  deriv_pos : ∀ t ∈ Icc a b, 0 < deriv Ψ t

namespace IsPsiScale

variable {Ψ : ℝ → ℝ} {a b : ℝ}

/-- Construct `IsPsiScale Ψ a b` from pointwise differentiability on $[a, b]$, continuity of
`deriv Ψ`, and positivity of `deriv Ψ` on $[a, b]$. -/
theorem of_hasDerivAt (hab : a < b) (hdiff : ∀ t ∈ Icc a b, DifferentiableAt ℝ Ψ t)
    (hcont' : ContinuousOn (deriv Ψ) (Icc a b)) (hpos : ∀ t ∈ Icc a b, 0 < deriv Ψ t) :
    IsPsiScale Ψ a b :=
  ⟨hab, fun t ht ↦ (hdiff t ht).hasDerivAt.hasDerivWithinAt, hcont', hpos⟩

/-- The identity function `id` is a valid profile on any $[a, b]$ with $a < b$. -/
theorem id (hab : a < b) : IsPsiScale id a b :=
  of_hasDerivAt hab (fun _ _ ↦ differentiableAt_id)
    (by simpa [deriv_id''] using
      (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (1 : ℝ)) (Icc a b)))
    (fun _ _ ↦ by simp)

/-- $\Psi$ is continuous on $[a, b]$. -/
theorem continuousOn (hΨ : IsPsiScale Ψ a b) : ContinuousOn Ψ (Icc a b) :=
  fun t ht ↦ (hΨ.hasDerivWithinAt t ht).continuousWithinAt

/-- $\Psi$ has ordinary derivative `deriv Ψ t` at every interior point $t \in (a, b)$. -/
theorem hasDerivAt_of_mem_Ioo (hΨ : IsPsiScale Ψ a b) {t : ℝ} (ht : t ∈ Ioo a b) :
    HasDerivAt Ψ (deriv Ψ t) t :=
  (hΨ.hasDerivWithinAt t (Ioo_subset_Icc_self ht)).hasDerivAt
    (Icc_mem_nhds ht.1 ht.2)

/-- $\Psi$ is strictly increasing on $[a, b]$. -/
theorem strictMonoOn (hΨ : IsPsiScale Ψ a b) : StrictMonoOn Ψ (Icc a b) :=
  strictMonoOn_of_deriv_pos (convex_Icc a b) hΨ.continuousOn fun t ht ↦ by
    rw [interior_Icc] at ht
    exact hΨ.deriv_pos t (Ioo_subset_Icc_self ht)

/-- $\Psi$ is injective on $[a, b]$. -/
theorem injOn (hΨ : IsPsiScale Ψ a b) : InjOn Ψ (Icc a b) :=
  hΨ.strictMonoOn.injOn

/-- $\Psi(a) < \Psi(b)$. -/
theorem map_lt (hΨ : IsPsiScale Ψ a b) : Ψ a < Ψ b :=
  hΨ.strictMonoOn ⟨le_rfl, hΨ.lt.le⟩ ⟨hΨ.lt.le, le_rfl⟩ hΨ.lt

/-- $\Psi([a, b]) = [\Psi(a), \Psi(b)]$. -/
theorem image_Icc (hΨ : IsPsiScale Ψ a b) : Ψ '' Icc a b = Icc (Ψ a) (Ψ b) := by
  apply Subset.antisymm
  · rintro _ ⟨t, ht, rfl⟩
    exact ⟨hΨ.strictMonoOn.monotoneOn ⟨le_rfl, hΨ.lt.le⟩ ht ht.1,
      hΨ.strictMonoOn.monotoneOn ht ⟨hΨ.lt.le, le_rfl⟩ ht.2⟩
  · exact intermediate_value_Icc hΨ.lt.le hΨ.continuousOn

/-- $\Psi((a, t]) = (\Psi(a), \Psi(t)]$ for $t \in [a, b]$. -/
theorem image_Ioc (hΨ : IsPsiScale Ψ a b) {t : ℝ} (ht : t ∈ Icc a b) :
    Ψ '' Ioc a t = Ioc (Ψ a) (Ψ t) := by
  apply Subset.antisymm
  · rintro _ ⟨s, hs, rfl⟩
    have hs_cc : s ∈ Icc a b := ⟨hs.1.le, hs.2.trans ht.2⟩
    exact ⟨hΨ.strictMonoOn ⟨le_rfl, hΨ.lt.le⟩ hs_cc hs.1,
      hΨ.strictMonoOn.monotoneOn hs_cc ht hs.2⟩
  · intro u hu
    have hu_mem : u ∈ Icc (Ψ a) (Ψ b) :=
      ⟨hu.1.le, hu.2.trans (hΨ.strictMonoOn.monotoneOn ht ⟨hΨ.lt.le, le_rfl⟩ ht.2)⟩
    rw [← hΨ.image_Icc] at hu_mem
    obtain ⟨s, hs, rfl⟩ := hu_mem
    refine ⟨s, ⟨?_, ?_⟩, rfl⟩
    · by_contra hle; push Not at hle
      exact hu.1.not_ge (hΨ.strictMonoOn.monotoneOn hs ⟨le_rfl, hΨ.lt.le⟩ hle)
    · by_contra hlt; push Not at hlt
      exact hu.2.not_gt (hΨ.strictMonoOn ht hs hlt)

/-- $\Psi((a, t)) = (\Psi(a), \Psi(t))$ for $t \in [a, b]$. -/
theorem image_Ioo (hΨ : IsPsiScale Ψ a b) {t : ℝ} (ht : t ∈ Icc a b) :
    Ψ '' Ioo a t = Ioo (Ψ a) (Ψ t) := by
  apply Subset.antisymm
  · rintro _ ⟨s, hs, rfl⟩
    have hs_cc : s ∈ Icc a b := ⟨hs.1.le, hs.2.le.trans ht.2⟩
    exact ⟨hΨ.strictMonoOn ⟨le_rfl, hΨ.lt.le⟩ hs_cc hs.1,
      hΨ.strictMonoOn hs_cc ht hs.2⟩
  · intro u hu
    have hu_mem : u ∈ Ioc (Ψ a) (Ψ t) := Ioo_subset_Ioc_self hu
    rw [← hΨ.image_Ioc ht] at hu_mem
    obtain ⟨s, hs, rfl⟩ := hu_mem
    refine ⟨s, ⟨hs.1, lt_of_le_of_ne hs.2 fun hst ↦ hu.2.ne (congrArg Ψ hst)⟩, rfl⟩

/-- Canonical right/left inverse $\Psi^{-1} : \mathbb{R} \to \mathbb{R}$ on $[\Psi(a), \Psi(b)]$,
defined via `Function.invFunOn Ψ (Icc a b)`. -/
@[expose]
noncomputable def invFun (Ψ : ℝ → ℝ) (a b : ℝ) : ℝ → ℝ :=
  Function.invFunOn Ψ (Icc a b)

/-- Definitional unfolding of `IsPsiScale.invFun`. -/
lemma invFun_def (Ψ : ℝ → ℝ) (a b : ℝ) :
    invFun Ψ a b = Function.invFunOn Ψ (Icc a b) := by rfl

/-- $\Psi^{-1}$ maps $[\Psi(a), \Psi(b)]$ into $[a, b]$. -/
theorem invFun_mem_Icc (hΨ : IsPsiScale Ψ a b) {u : ℝ} (hu : u ∈ Icc (Ψ a) (Ψ b)) :
    invFun Ψ a b u ∈ Icc a b := by
  rw [← hΨ.image_Icc] at hu
  exact Function.invFunOn_mem hu

/-- Right inverse identity: $\Psi(\Psi^{-1}(u)) = u$ for $u \in [\Psi(a), \Psi(b)]$. -/
theorem apply_invFun (hΨ : IsPsiScale Ψ a b) {u : ℝ} (hu : u ∈ Icc (Ψ a) (Ψ b)) :
    Ψ (invFun Ψ a b u) = u := by
  rw [← hΨ.image_Icc] at hu
  exact Function.invFunOn_eq hu

/-- Left inverse identity: $\Psi^{-1}(\Psi(t)) = t$ for $t \in [a, b]$. -/
theorem invFun_apply (hΨ : IsPsiScale Ψ a b) {t : ℝ} (ht : t ∈ Icc a b) :
    invFun Ψ a b (Ψ t) = t :=
  hΨ.injOn (hΨ.invFun_mem_Icc (hΨ.image_Icc ▸ mem_image_of_mem Ψ ht)) ht
    (hΨ.apply_invFun (hΨ.image_Icc ▸ mem_image_of_mem Ψ ht))

/-- Endpoint evaluation $\Psi^{-1}(\Psi(a)) = a$. -/
theorem invFun_left (hΨ : IsPsiScale Ψ a b) : invFun Ψ a b (Ψ a) = a :=
  hΨ.invFun_apply ⟨le_rfl, hΨ.lt.le⟩

/-- Endpoint evaluation $\Psi^{-1}(\Psi(b)) = b$. -/
theorem invFun_right (hΨ : IsPsiScale Ψ a b) : invFun Ψ a b (Ψ b) = b :=
  hΨ.invFun_apply ⟨hΨ.lt.le, le_rfl⟩

/-- $\Psi^{-1}$ is strictly increasing on $[\Psi(a), \Psi(b)]$. -/
theorem strictMonoOn_invFun (hΨ : IsPsiScale Ψ a b) :
    StrictMonoOn (invFun Ψ a b) (Icc (Ψ a) (Ψ b)) := by
  intro u hu v hv huv
  by_contra hle; push Not at hle
  have h1 := hΨ.strictMonoOn.monotoneOn (hΨ.invFun_mem_Icc hv) (hΨ.invFun_mem_Icc hu) hle
  rw [hΨ.apply_invFun hv, hΨ.apply_invFun hu] at h1
  exact huv.not_ge h1

/-- $\Psi^{-1}$ maps $(\Psi(a), \Psi(t)]$ into $(a, t]$ for $t \in [a, b]$. -/
theorem invFun_mem_Ioc (hΨ : IsPsiScale Ψ a b) {t u : ℝ} (ht : t ∈ Icc a b)
    (hu : u ∈ Ioc (Ψ a) (Ψ t)) : invFun Ψ a b u ∈ Ioc a t := by
  have hu_cc : u ∈ Icc (Ψ a) (Ψ b) :=
    ⟨hu.1.le, hu.2.trans (hΨ.strictMonoOn.monotoneOn ht ⟨hΨ.lt.le, le_rfl⟩ ht.2)⟩
  have h1 : invFun Ψ a b (Ψ a) < invFun Ψ a b u :=
    hΨ.strictMonoOn_invFun ⟨le_rfl, hΨ.map_lt.le⟩ hu_cc hu.1
  have h2 : invFun Ψ a b u ≤ invFun Ψ a b (Ψ t) :=
    hΨ.strictMonoOn_invFun.monotoneOn hu_cc (hΨ.image_Icc ▸ mem_image_of_mem Ψ ht) hu.2
  rw [hΨ.invFun_left] at h1
  rw [hΨ.invFun_apply ht] at h2
  exact ⟨h1, h2⟩

/-- $\Psi^{-1}$ maps $(\Psi(a), \Psi(t))$ into $(a, t)$ for $t \in [a, b]$. -/
theorem invFun_mem_Ioo (hΨ : IsPsiScale Ψ a b) {t u : ℝ} (ht : t ∈ Icc a b)
    (hu : u ∈ Ioo (Ψ a) (Ψ t)) : invFun Ψ a b u ∈ Ioo a t := by
  have hu_cc : u ∈ Icc (Ψ a) (Ψ b) :=
    ⟨hu.1.le, hu.2.le.trans (hΨ.strictMonoOn.monotoneOn ht ⟨hΨ.lt.le, le_rfl⟩ ht.2)⟩
  have h1 : invFun Ψ a b (Ψ a) < invFun Ψ a b u :=
    hΨ.strictMonoOn_invFun ⟨le_rfl, hΨ.map_lt.le⟩ hu_cc hu.1
  have h2 : invFun Ψ a b u < invFun Ψ a b (Ψ t) :=
    hΨ.strictMonoOn_invFun hu_cc (hΨ.image_Icc ▸ mem_image_of_mem Ψ ht) hu.2
  rw [hΨ.invFun_left] at h1
  rw [hΨ.invFun_apply ht] at h2
  exact ⟨h1, h2⟩

/-- $\Psi^{-1}$ is continuous on $[\Psi(a), \Psi(b)]$. -/
theorem continuousOn_invFun (hΨ : IsPsiScale Ψ a b) :
    ContinuousOn (invFun Ψ a b) (Icc (Ψ a) (Ψ b)) := by
  let f : Icc a b → Icc (Ψ a) (Ψ b) :=
    fun x ↦ ⟨Ψ x.val, hΨ.image_Icc ▸ mem_image_of_mem Ψ x.property⟩
  have hf_bij : Function.Bijective f :=
    ⟨fun x y h ↦ Subtype.ext (hΨ.injOn x.property y.property (congrArg Subtype.val h)),
     fun y ↦ ⟨⟨invFun Ψ a b y.val, hΨ.invFun_mem_Icc y.property⟩, Subtype.ext
         (hΨ.apply_invFun y.property)⟩⟩
  have hf_cont : Continuous f :=
    Continuous.subtype_mk
      (hΨ.continuousOn.comp_continuous continuous_subtypeVal fun x ↦ x.property) _
  let e : Icc a b ≃ₜ Icc (Ψ a) (Ψ b) :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf_bij) hf_cont
  have hcont : Continuous (fun y : Icc (Ψ a) (Ψ b) ↦ (e.symm y).val) :=
    continuous_subtypeVal.comp e.symm.continuous
  rw [continuousOn_iff_continuous_domRestrict]
  refine hcont.congr fun y ↦ ?_
  change (e.symm y).val = invFun Ψ a b y.val
  have hye : Ψ (e.symm y).val = y.val := congrArg Subtype.val (e.apply_symm_apply y)
  exact hΨ.injOn (e.symm y).property (hΨ.invFun_mem_Icc y.property) (hye.trans
      (hΨ.apply_invFun y.property).symm)

/-- Interior differentiability of $\Psi^{-1}$: for every $u \in (\Psi(a), \Psi(b))$,
`HasDerivAt (invFun Ψ a b) (deriv Ψ (invFun Ψ a b u))⁻¹ u`. -/
theorem hasDerivAt_invFun (hΨ : IsPsiScale Ψ a b) {u : ℝ} (hu : u ∈ Ioo (Ψ a) (Ψ b)) :
    HasDerivAt (invFun Ψ a b) (deriv Ψ (invFun Ψ a b u))⁻¹ u := by
  have ht_oo : invFun Ψ a b u ∈ Ioo a b := hΨ.invFun_mem_Ioo ⟨hΨ.lt.le, le_rfl⟩ hu
  have hΨt : HasDerivAt Ψ (deriv Ψ (invFun Ψ a b u)) (invFun Ψ a b u) :=
    hΨ.hasDerivAt_of_mem_Ioo ht_oo
  have hpos : deriv Ψ (invFun Ψ a b u) ≠ 0 :=
    (hΨ.deriv_pos _ (Ioo_subset_Icc_self ht_oo)).ne'
  have hcont_inv : ContinuousAt (invFun Ψ a b) u :=
    hΨ.continuousOn_invFun.continuousAt (Icc_mem_nhds hu.1 hu.2)
  have hright : ∀ᶠ v in 𝓝 u, Ψ (invFun Ψ a b v) = v := by
    filter_upwards [isOpen_Ioo.mem_nhds hu] with v hv
    exact hΨ.apply_invFun (Ioo_subset_Icc_self hv)
  exact hΨt.of_local_left_inverse hcont_inv hpos hright

/-- Uniform positive bounds on $\Psi'$ on $[a, b]$: there exist $0 < m \le M$ with
$m \le \Psi'(t) \le M$ for all $t \in [a, b]$. -/
theorem exists_deriv_bounds (hΨ : IsPsiScale Ψ a b) :
    ∃ m M : ℝ, 0 < m ∧ ∀ t ∈ Icc a b, m ≤ deriv Ψ t ∧ deriv Ψ t ≤ M := by
  have hne : (Icc a b).Nonempty := ⟨a, le_rfl, hΨ.lt.le⟩
  obtain ⟨t_min, ht_min, hmin⟩ := isCompact_Icc.exists_isMinOn hne hΨ.continuousOn_deriv
  obtain ⟨t_max, _, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hΨ.continuousOn_deriv
  exact ⟨deriv Ψ t_min, deriv Ψ t_max, hΨ.deriv_pos t_min ht_min,
    fun t ht ↦ ⟨hmin ht, hmax ht⟩⟩

/-- Sub-interval restriction: if $a < b' \le b$, then `IsPsiScale Ψ a b'`. -/
theorem mono_right (hΨ : IsPsiScale Ψ a b) {b' : ℝ} (hab' : a < b') (hb'b : b' ≤ b) :
    IsPsiScale Ψ a b' :=
  ⟨hab',
   fun t ht ↦
     (hΨ.hasDerivWithinAt t (Icc_subset_Icc_right hb'b ht)).mono (Icc_subset_Icc_right hb'b),
   hΨ.continuousOn_deriv.mono (Icc_subset_Icc_right hb'b),
   fun t ht ↦ hΨ.deriv_pos t (Icc_subset_Icc_right hb'b ht)⟩

/-- Right-hand limit transport under $\Psi$:
`Tendsto f (𝓝[>] a) l ↔ Tendsto (f ∘ invFun Ψ a b) (𝓝[>] (Ψ a)) l`. -/
theorem tendsto_nhdsGT_iff_comp_invFun {α : Type*} {l : Filter α} (hΨ : IsPsiScale Ψ a b)
    (f : ℝ → α) :
    Tendsto f (𝓝[>] a) l ↔ Tendsto (f ∘ invFun Ψ a b) (𝓝[>] (Ψ a)) l := by
  have h1 : Tendsto Ψ (𝓝[>] a) (𝓝[>] (Ψ a)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hle : 𝓝[>] a ≤ 𝓝[Icc a b] a :=
        nhdsWithin_le_iff.mpr (mem_of_superset (Ioc_mem_nhdsGT hΨ.lt) Ioc_subset_Icc_self)
      exact (hΨ.continuousOn a ⟨le_rfl, hΨ.lt.le⟩).mono_left hle
    · filter_upwards [Ioc_mem_nhdsGT hΨ.lt] with t ht
      exact hΨ.strictMonoOn ⟨le_rfl, hΨ.lt.le⟩ (Ioc_subset_Icc_self ht) ht.1
  have h2 : Tendsto (invFun Ψ a b) (𝓝[>] (Ψ a)) (𝓝[>] a) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hle : 𝓝[>] (Ψ a) ≤ 𝓝[Icc (Ψ a) (Ψ b)] (Ψ a) :=
        nhdsWithin_le_iff.mpr (mem_of_superset (Ioc_mem_nhdsGT hΨ.map_lt) Ioc_subset_Icc_self)
      simpa [hΨ.invFun_left] using
        (hΨ.continuousOn_invFun (Ψ a) ⟨le_rfl, hΨ.map_lt.le⟩).mono_left hle
    · filter_upwards [Ioc_mem_nhdsGT hΨ.map_lt] with u hu
      exact (hΨ.invFun_mem_Ioc ⟨hΨ.lt.le, le_rfl⟩ hu).1
  refine ⟨fun hf ↦ hf.comp h2, fun hfc ↦ ?_⟩
  refine (hfc.comp h1).congr' ?_
  filter_upwards [Ioc_mem_nhdsGT hΨ.lt] with t ht
  exact congrArg f (hΨ.invFun_apply (Ioc_subset_Icc_self ht))

end IsPsiScale

end PsiProfile

/-! ### 2. $\Psi$-Weighted Continuous Spaces $C_{\gamma; \Psi}([a, b]; E)$ -/

section PsiWeightedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Membership in the $\Psi$-weighted continuous space $C_{\gamma; \Psi}([a, b]; E)$:
there exists $g : \mathbb{R} \to E$ continuous on $[a, b]$ such that
$g(t) = (\Psi(t) - \Psi(a))^\gamma \bullet h(t)$ for all $t \in (a, b]$. -/
def MemPsiWeightedContinuousOn (Ψ : ℝ → ℝ) (γ a b : ℝ) (h : ℝ → E) : Prop :=
  ∃ g : ℝ → E, ContinuousOn g (Icc a b) ∧ ∀ t ∈ Ioc a b, g t = (Ψ t - Ψ a) ^ γ • h t

@[grind =]
theorem memPsiWeightedContinuousOn_iff {Ψ : ℝ → ℝ} {γ a b : ℝ} {h : ℝ → E} :
    MemPsiWeightedContinuousOn Ψ γ a b h ↔
      ∃ g : ℝ → E, ContinuousOn g (Icc a b) ∧ ∀ t ∈ Ioc a b, g t = (Ψ t - Ψ a) ^ γ • h t :=
  Iff.rfl

/-- $\Psi$-weighted supremum norm
$\|h\|_{C_{\gamma; \Psi}[a, b]} =
\sup_{t \in (a, b]} \|(\Psi(t) - \Psi(a))^\gamma \bullet h(t)\|$. -/
noncomputable def psiWeightedContinuousNorm (Ψ : ℝ → ℝ) (γ a b : ℝ) (h : ℝ → E) : ℝ :=
  sSup ((fun t ↦ ‖(Ψ t - Ψ a) ^ γ • h t‖) '' Ioc a b)

/-- Definitional unfolding of `PaperLib.MeasureTheory.psiWeightedContinuousNorm`. -/
lemma psiWeightedContinuousNorm_def (Ψ : ℝ → ℝ) (γ a b : ℝ) (h : ℝ → E) :
    psiWeightedContinuousNorm Ψ γ a b h =
      sSup ((fun t ↦ ‖(Ψ t - Ψ a) ^ γ • h t‖) '' Ioc a b) := by rfl

/-- Conjugation equivalence for membership:
$h \in C_{\gamma; \Psi}([a, b]; E) \iff h \circ \Psi^{-1} \in C_\gamma([\Psi(a), \Psi(b)]; E)$. -/
theorem memPsiWeightedContinuousOn_iff_comp_invFun {Ψ : ℝ → ℝ} {γ a b : ℝ} {h : ℝ → E}
    (hΨ : IsPsiScale Ψ a b) :
    MemPsiWeightedContinuousOn Ψ γ a b h ↔
      MemWeightedContinuousOn γ (Ψ a) (Ψ b) (h ∘ IsPsiScale.invFun Ψ a b) := by
  constructor
  · rintro ⟨g, hg, hfg⟩
    refine ⟨g ∘ IsPsiScale.invFun Ψ a b,
      hg.comp hΨ.continuousOn_invFun (fun u hu ↦ hΨ.invFun_mem_Icc hu), fun u hu ↦ ?_⟩
    have ht : IsPsiScale.invFun Ψ a b u ∈ Ioc a b := hΨ.invFun_mem_Ioc ⟨hΨ.lt.le, le_rfl⟩ hu
    have hΨu : Ψ (IsPsiScale.invFun Ψ a b u) = u := hΨ.apply_invFun (Ioc_subset_Icc_self hu)
    simp only [Function.comp_apply, hfg _ ht, hΨu]
  · rintro ⟨g, hg, hfg⟩
    refine ⟨g ∘ Ψ, hg.comp hΨ.continuousOn (fun t ht ↦ hΨ.image_Icc ▸ mem_image_of_mem Ψ ht),
      fun t ht ↦ ?_⟩
    have hu : Ψ t ∈ Ioc (Ψ a) (Ψ b) :=
      hΨ.image_Ioc ⟨hΨ.lt.le, le_rfl⟩ ▸ mem_image_of_mem Ψ ht
    simp only [Function.comp_apply, hfg _ hu, hΨ.invFun_apply (Ioc_subset_Icc_self ht)]

/-- Conjugation isometry for the $\Psi$-weighted norm:
$\|h\|_{C_{\gamma; \Psi}[a, b]} = \|h \circ \Psi^{-1}\|_{C_\gamma[\Psi(a), \Psi(b)]}$. -/
theorem psiWeightedContinuousNorm_eq_comp_invFun {Ψ : ℝ → ℝ} {γ a b : ℝ} {h : ℝ → E}
    (hΨ : IsPsiScale Ψ a b) :
    psiWeightedContinuousNorm Ψ γ a b h =
      weightedContinuousNorm γ (Ψ a) (Ψ b) (h ∘ IsPsiScale.invFun Ψ a b) := by
  rw [psiWeightedContinuousNorm_def, weightedContinuousNorm_def]
  congr 1; ext r; constructor
  · rintro ⟨t, ht, rfl⟩
    refine ⟨Ψ t, hΨ.image_Ioc ⟨hΨ.lt.le, le_rfl⟩ ▸ mem_image_of_mem Ψ ht, ?_⟩
    simp only [Function.comp_apply, hΨ.invFun_apply (Ioc_subset_Icc_self ht)]
  · rintro ⟨u, hu, rfl⟩
    refine ⟨IsPsiScale.invFun Ψ a b u, hΨ.invFun_mem_Ioc ⟨hΨ.lt.le, le_rfl⟩ hu, ?_⟩
    simp only [Function.comp_apply, hΨ.apply_invFun (Ioc_subset_Icc_self hu)]

/-- `MemPsiWeightedContinuousOn` depends only on the values of $h$ on $(a, b]$. -/
theorem MemPsiWeightedContinuousOn.congr {Ψ : ℝ → ℝ} {γ a b : ℝ} {h₁ h₂ : ℝ → E}
    (hh : MemPsiWeightedContinuousOn Ψ γ a b h₁) (heq : EqOn h₁ h₂ (Ioc a b)) :
    MemPsiWeightedContinuousOn Ψ γ a b h₂ :=
  let ⟨g, hg, hfg⟩ := hh; ⟨g, hg, fun t ht ↦ by rw [hfg t ht, heq ht]⟩

/-- The zero function belongs to $C_{\gamma; \Psi}([a, b]; E)$. -/
theorem MemPsiWeightedContinuousOn.zero_fun (Ψ : ℝ → ℝ) (γ a b : ℝ) :
    MemPsiWeightedContinuousOn Ψ γ a b (fun _ ↦ (0 : E)) :=
  ⟨fun _ ↦ 0, continuousOn_const, fun _ _ ↦ by simp⟩

/-- Every function continuous on $[a, b]$ belongs to $C_{\gamma; \Psi}([a, b]; E)$ for
$\gamma \ge 0$ when $\Psi$ is continuous on $[a, b]$. -/
theorem MemPsiWeightedContinuousOn.of_continuousOn {Ψ : ℝ → ℝ} {γ a b : ℝ} {h : ℝ → E}
    (hγ : 0 ≤ γ) (hΨ : ContinuousOn Ψ (Icc a b)) (hh : ContinuousOn h (Icc a b)) :
    MemPsiWeightedContinuousOn Ψ γ a b h :=
  ⟨fun t ↦ (Ψ t - Ψ a) ^ γ • h t,
    ((hΨ.sub continuousOn_const).rpow_const fun _ _ ↦ Or.inr hγ).smul hh,
    fun _ _ ↦ rfl⟩

/-- $C_{\gamma; \Psi}([a, b]; E)$ is closed under addition. -/
theorem MemPsiWeightedContinuousOn.add {Ψ : ℝ → ℝ} {γ a b : ℝ} {h₁ h₂ : ℝ → E}
    (h1 : MemPsiWeightedContinuousOn Ψ γ a b h₁) (h2 : MemPsiWeightedContinuousOn Ψ γ a b h₂) :
    MemPsiWeightedContinuousOn Ψ γ a b (fun t ↦ h₁ t + h₂ t) :=
  let ⟨g₁, hg₁, hf₁⟩ := h1; let ⟨g₂, hg₂, hf₂⟩ := h2
  ⟨fun t ↦ g₁ t + g₂ t, hg₁.add hg₂,
    fun t ht ↦ by dsimp only; rw [hf₁ t ht, hf₂ t ht, smul_add]⟩

/-- $C_{\gamma; \Psi}([a, b]; E)$ is closed under subtraction. -/
theorem MemPsiWeightedContinuousOn.sub {Ψ : ℝ → ℝ} {γ a b : ℝ} {h₁ h₂ : ℝ → E}
    (h1 : MemPsiWeightedContinuousOn Ψ γ a b h₁) (h2 : MemPsiWeightedContinuousOn Ψ γ a b h₂) :
    MemPsiWeightedContinuousOn Ψ γ a b (fun t ↦ h₁ t - h₂ t) :=
  let ⟨g₁, hg₁, hf₁⟩ := h1; let ⟨g₂, hg₂, hf₂⟩ := h2
  ⟨fun t ↦ g₁ t - g₂ t, hg₁.sub hg₂,
    fun t ht ↦ by dsimp only; rw [hf₁ t ht, hf₂ t ht, smul_sub]⟩

/-- $C_{\gamma; \Psi}([a, b]; E)$ is closed under scalar multiplication. -/
theorem MemPsiWeightedContinuousOn.smul {Ψ : ℝ → ℝ} {γ a b : ℝ} {h : ℝ → E}
    (hh : MemPsiWeightedContinuousOn Ψ γ a b h) (c : ℝ) :
    MemPsiWeightedContinuousOn Ψ γ a b (fun t ↦ c • h t) :=
  let ⟨g, hg, hfg⟩ := hh
  ⟨fun t ↦ c • g t, hg.const_smul c, fun t ht ↦ by dsimp only; rw [hfg t ht, smul_comm]⟩

/-- Restriction to a subinterval $[a, b'] \subseteq [a, b]$. -/
theorem MemPsiWeightedContinuousOn.mono_interval {Ψ : ℝ → ℝ} {γ a b b' : ℝ} {h : ℝ → E}
    (hh : MemPsiWeightedContinuousOn Ψ γ a b h) (hb' : b' ≤ b) :
    MemPsiWeightedContinuousOn Ψ γ a b' h :=
  let ⟨g, hg, hfg⟩ := hh
  ⟨g, hg.mono (Icc_subset_Icc_right hb'), fun t ht ↦ hfg t (Ioc_subset_Ioc_right hb' ht)⟩

/-- Every $h \in C_{\gamma; \Psi}([a, b]; E)$ is continuous on $(a, b]$. -/
theorem MemPsiWeightedContinuousOn.continuousOn_Ioc {Ψ : ℝ → ℝ} {γ a b : ℝ} {h : ℝ → E}
    (hΨ : IsPsiScale Ψ a b) (hh : MemPsiWeightedContinuousOn Ψ γ a b h) :
    ContinuousOn h (Ioc a b) := by
  have hc := ((memPsiWeightedContinuousOn_iff_comp_invFun hΨ).mp hh).continuousOn_Ioc
  refine (hc.comp (hΨ.continuousOn.mono Ioc_subset_Icc_self) fun t ht ↦
    hΨ.image_Ioc ⟨hΨ.lt.le, le_rfl⟩ ▸ mem_image_of_mem Ψ ht).congr fun t ht ↦ ?_
  simp only [Function.comp_apply, hΨ.invFun_apply (Ioc_subset_Icc_self ht)]

/-- Power functions $(\Psi(t) - \Psi(a))^{\delta - 1} \bullet c$ lie in
$C_{\gamma; \Psi}([a, b]; E)$ whenever $0 \le \gamma + \delta - 1$. -/
theorem memPsiWeightedContinuousOn_sub_rpow_smul {Ψ : ℝ → ℝ} {γ δ a b : ℝ}
    (hΨ : IsPsiScale Ψ a b) (h : 0 ≤ γ + δ - 1) (c : E) :
    MemPsiWeightedContinuousOn Ψ γ a b (fun t ↦ (Ψ t - Ψ a) ^ (δ - 1) • c) := by
  rw [memPsiWeightedContinuousOn_iff_comp_invFun hΨ]
  refine (memWeightedContinuousOn_sub_rpow_smul h c).congr fun u hu ↦ ?_
  simp only [Function.comp_apply, hΨ.apply_invFun (Ioc_subset_Icc_self hu)]

/-- `psiWeightedContinuousNorm` is nonnegative. -/
theorem psiWeightedContinuousNorm_nonneg (Ψ : ℝ → ℝ) (γ a b : ℝ) (h : ℝ → E) :
    0 ≤ psiWeightedContinuousNorm Ψ γ a b h :=
  Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact norm_nonneg _)

/-- `psiWeightedContinuousNorm` depends only on the values of $h$ on $(a, b]$. -/
theorem psiWeightedContinuousNorm_congr {Ψ : ℝ → ℝ} {γ a b : ℝ} {h₁ h₂ : ℝ → E}
    (heq : EqOn h₁ h₂ (Ioc a b)) :
    psiWeightedContinuousNorm Ψ γ a b h₁ = psiWeightedContinuousNorm Ψ γ a b h₂ := by
  rw [psiWeightedContinuousNorm_def, psiWeightedContinuousNorm_def]
  congr 1; exact image_congr fun t ht ↦ by rw [heq ht]

/-- Pointwise weighted norm bound on $(a, b]$ for $h \in C_{\gamma; \Psi}([a, b]; E)$. -/
theorem norm_psi_rpow_smul_le_psiWeightedContinuousNorm {Ψ : ℝ → ℝ} {γ a b t : ℝ} {h : ℝ → E}
    (hΨ : IsPsiScale Ψ a b) (hh : MemPsiWeightedContinuousOn Ψ γ a b h) (ht : t ∈ Ioc a b) :
    ‖(Ψ t - Ψ a) ^ γ • h t‖ ≤ psiWeightedContinuousNorm Ψ γ a b h := by
  rw [psiWeightedContinuousNorm_eq_comp_invFun hΨ]
  have hu : Ψ t ∈ Ioc (Ψ a) (Ψ b) :=
    hΨ.image_Ioc ⟨hΨ.lt.le, le_rfl⟩ ▸ mem_image_of_mem Ψ ht
  simpa only [Function.comp_apply, hΨ.invFun_apply (Ioc_subset_Icc_self ht)] using
    norm_rpow_smul_le_weightedContinuousNorm
      ((memPsiWeightedContinuousOn_iff_comp_invFun hΨ).mp hh) hu

/-- Upper-bound characterization of `psiWeightedContinuousNorm`. -/
theorem psiWeightedContinuousNorm_le_iff {Ψ : ℝ → ℝ} {γ a b C : ℝ} {h : ℝ → E}
    (hΨ : IsPsiScale Ψ a b) (hh : MemPsiWeightedContinuousOn Ψ γ a b h) (hC : 0 ≤ C) :
    psiWeightedContinuousNorm Ψ γ a b h ≤ C ↔ ∀ t ∈ Ioc a b, ‖(Ψ t - Ψ a) ^ γ • h t‖ ≤ C := by
  refine ⟨fun hle t ht ↦ (norm_psi_rpow_smul_le_psiWeightedContinuousNorm hΨ hh ht).trans hle,
    fun hpt ↦ ?_⟩
  rw [psiWeightedContinuousNorm_eq_comp_invFun hΨ,
    weightedContinuousNorm_le_iff ((memPsiWeightedContinuousOn_iff_comp_invFun hΨ).mp hh) hC]
  intro u hu
  have ht := hΨ.invFun_mem_Ioc ⟨hΨ.lt.le, le_rfl⟩ hu
  simpa only [Function.comp_apply, hΨ.apply_invFun (Ioc_subset_Icc_self hu)] using hpt _ ht

/-- Monotonicity of `psiWeightedContinuousNorm` in the right endpoint $t \le b$. -/
theorem psiWeightedContinuousNorm_mono_right {Ψ : ℝ → ℝ} {γ a t b : ℝ} {h : ℝ → E}
    (hΨ : IsPsiScale Ψ a b) (hh : MemPsiWeightedContinuousOn Ψ γ a b h)
    (hat : a < t) (htb : t ≤ b) :
    psiWeightedContinuousNorm Ψ γ a t h ≤ psiWeightedContinuousNorm Ψ γ a b h :=
  (psiWeightedContinuousNorm_le_iff (hΨ.mono_right hat htb) (hh.mono_interval htb)
    (psiWeightedContinuousNorm_nonneg Ψ γ a b h)).mpr fun _ hs ↦
      norm_psi_rpow_smul_le_psiWeightedContinuousNorm hΨ hh (Ioc_subset_Ioc_right htb hs)

/-- Subadditivity of `psiWeightedContinuousNorm`. -/
theorem psiWeightedContinuousNorm_add_le {Ψ : ℝ → ℝ} {γ a b : ℝ} {h₁ h₂ : ℝ → E}
    (hΨ : IsPsiScale Ψ a b)
    (h1 : MemPsiWeightedContinuousOn Ψ γ a b h₁) (h2 : MemPsiWeightedContinuousOn Ψ γ a b h₂) :
    psiWeightedContinuousNorm Ψ γ a b (fun t ↦ h₁ t + h₂ t) ≤
      psiWeightedContinuousNorm Ψ γ a b h₁ + psiWeightedContinuousNorm Ψ γ a b h₂ := by
  rw [psiWeightedContinuousNorm_eq_comp_invFun hΨ, psiWeightedContinuousNorm_eq_comp_invFun hΨ,
    psiWeightedContinuousNorm_eq_comp_invFun hΨ]
  exact weightedContinuousNorm_add_le
    ((memPsiWeightedContinuousOn_iff_comp_invFun hΨ).mp h1)
    ((memPsiWeightedContinuousOn_iff_comp_invFun hΨ).mp h2)

/-- Triangle inequality for the $\Psi$-weighted distance. -/
theorem psiWeightedContinuousNorm_sub_triangle {Ψ : ℝ → ℝ} {γ a b : ℝ} {h₁ h₂ h₃ : ℝ → E}
    (hΨ : IsPsiScale Ψ a b)
    (h1 : MemPsiWeightedContinuousOn Ψ γ a b h₁) (h2 : MemPsiWeightedContinuousOn Ψ γ a b h₂)
    (h3 : MemPsiWeightedContinuousOn Ψ γ a b h₃) :
    psiWeightedContinuousNorm Ψ γ a b (fun t ↦ h₁ t - h₃ t) ≤
      psiWeightedContinuousNorm Ψ γ a b (fun t ↦ h₁ t - h₂ t) +
        psiWeightedContinuousNorm Ψ γ a b (fun t ↦ h₂ t - h₃ t) := by
  rw [show (fun t ↦ h₁ t - h₃ t) = fun t ↦ (h₁ t - h₂ t) + (h₂ t - h₃ t) by ext t; abel]
  exact psiWeightedContinuousNorm_add_le hΨ (h1.sub h2) (h2.sub h3)

/-- Identity of indiscernibles on $(a, b]$:
$\|h_1 - h_2\|_{C_{\gamma; \Psi}[a, b]} = 0 \iff h_1 = h_2$ on $(a, b]$. -/
theorem psiWeightedContinuousNorm_sub_eq_zero_iff_eqOn {Ψ : ℝ → ℝ} {γ a b : ℝ} {h₁ h₂ : ℝ → E}
    (hΨ : IsPsiScale Ψ a b)
    (h1 : MemPsiWeightedContinuousOn Ψ γ a b h₁) (h2 : MemPsiWeightedContinuousOn Ψ γ a b h₂) :
    psiWeightedContinuousNorm Ψ γ a b (fun t ↦ h₁ t - h₂ t) = 0 ↔ EqOn h₁ h₂ (Ioc a b) := by
  rw [psiWeightedContinuousNorm_eq_comp_invFun hΨ,
    show (fun t ↦ h₁ t - h₂ t) ∘ IsPsiScale.invFun Ψ a b =
      fun u ↦ (h₁ ∘ IsPsiScale.invFun Ψ a b) u - (h₂ ∘ IsPsiScale.invFun Ψ a b) u from rfl,
    weightedContinuousNorm_sub_eq_zero_iff_eqOn
      ((memPsiWeightedContinuousOn_iff_comp_invFun hΨ).mp h1)
      ((memPsiWeightedContinuousOn_iff_comp_invFun hΨ).mp h2)]
  constructor
  · intro heq t ht
    have hu : Ψ t ∈ Ioc (Ψ a) (Ψ b) :=
      hΨ.image_Ioc ⟨hΨ.lt.le, le_rfl⟩ ▸ mem_image_of_mem Ψ ht
    simpa only [Function.comp_apply, hΨ.invFun_apply (Ioc_subset_Icc_self ht)] using heq hu
  · intro heq u hu
    exact heq (hΨ.invFun_mem_Ioc ⟨hΨ.lt.le, le_rfl⟩ hu)

/-- **Completeness of $C_{\gamma; \Psi}([a, b]; E)$**: on a real Banach space $E$, every Cauchy
sequence in $C_{\gamma; \Psi}([a, b]; E)$ converges in `psiWeightedContinuousNorm` to a limit
in $C_{\gamma; \Psi}([a, b]; E)$. -/
theorem exists_memPsiWeightedContinuousOn_tendsto_of_cauchy [CompleteSpace E]
    {Ψ : ℝ → ℝ} {γ a b : ℝ} {f : ℕ → ℝ → E}
    (hΨ : IsPsiScale Ψ a b)
    (hf : ∀ n, MemPsiWeightedContinuousOn Ψ γ a b (f n))
    (hcauchy : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N,
      psiWeightedContinuousNorm Ψ γ a b (fun t ↦ f m t - f n t) < ε) :
    ∃ f_lim : ℝ → E, MemPsiWeightedContinuousOn Ψ γ a b f_lim ∧
      Tendsto (fun n ↦ psiWeightedContinuousNorm Ψ γ a b (fun t ↦ f n t - f_lim t))
        atTop (𝓝 0) := by
  obtain ⟨g_lim, hg_lim, htend⟩ := exists_memWeightedContinuousOn_tendsto_of_cauchy
    (f := fun n ↦ f n ∘ IsPsiScale.invFun Ψ a b)
    (fun n ↦ (memPsiWeightedContinuousOn_iff_comp_invFun hΨ).mp (hf n))
    (fun ε hε ↦ by
      obtain ⟨N, hN⟩ := hcauchy ε hε
      exact ⟨N, fun m hm n hn ↦ by
        have h := hN m hm n hn
        rw [psiWeightedContinuousNorm_eq_comp_invFun hΨ] at h
        exact h⟩)
  refine ⟨g_lim ∘ Ψ, ?_, ?_⟩
  · rw [memPsiWeightedContinuousOn_iff_comp_invFun hΨ]
    exact hg_lim.congr fun u hu ↦ by
      simp only [Function.comp_apply, hΨ.apply_invFun (Ioc_subset_Icc_self hu)]
  · refine htend.congr fun n ↦ ?_
    rw [psiWeightedContinuousNorm_eq_comp_invFun hΨ]
    refine weightedContinuousNorm_congr fun u hu ↦ ?_
    simp only [Function.comp_apply, hΨ.apply_invFun (Ioc_subset_Icc_self hu)]

/-- Positive non-vacuity witness for `MemPsiWeightedContinuousOn`. -/
theorem exists_memPsiWeightedContinuousOn [Nontrivial E] {Ψ : ℝ → ℝ} {γ a b : ℝ}
    (hΨ : IsPsiScale Ψ a b) :
    ∃ h : ℝ → E, h ≠ 0 ∧ MemPsiWeightedContinuousOn Ψ γ a b h := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  refine ⟨fun t ↦ (Ψ t - Ψ a) ^ ((1 - γ) - 1) • v, fun h0 ↦ hv ?_,
    memPsiWeightedContinuousOn_sub_rpow_smul hΨ (by linarith) v⟩
  have hb := congrFun h0 b
  simp only [Pi.zero_apply, smul_eq_zero] at hb
  exact hb.resolve_left (Real.rpow_pos_of_pos (sub_pos.mpr hΨ.map_lt) _).ne'

end PsiWeightedSpace

/-! ### 3. $\Psi$-Riemann–Liouville Fractional Integral and Conjugation -/

section PsiRiemannLiouville

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Left-sided $\Psi$-Riemann–Liouville fractional integral of order $\mu \in \mathbb{R}$ anchored
at $a$:
$(I_{a^+}^{\mu; \Psi} h)(t) = \frac{1}{\Gamma(\mu)} \int_{(a, t)} \Psi'(\eta)
(\Psi(t) - \Psi(\eta))^{\mu - 1} \bullet h(\eta)\,\mathrm{d}\eta$. -/
@[expose]
noncomputable def psiRiemannLiouvilleIntegral (Ψ : ℝ → ℝ) (μ a : ℝ) (h : ℝ → E) (t : ℝ) : E :=
  ∫ η in Ioo a t, ((deriv Ψ η * (Ψ t - Ψ η) ^ (μ - 1)) / Real.Gamma μ) • h η

/-- Definitional unfolding of `PaperLib.MeasureTheory.psiRiemannLiouvilleIntegral`. -/
lemma psiRiemannLiouvilleIntegral_def (Ψ : ℝ → ℝ) (μ a : ℝ) (h : ℝ → E) (t : ℝ) :
    psiRiemannLiouvilleIntegral Ψ μ a h t =
      ∫ η in Ioo a t, ((deriv Ψ η * (Ψ t - Ψ η) ^ (μ - 1)) / Real.Gamma μ) • h η := by rfl

/-- Integrability predicate for `PaperLib.MeasureTheory.psiRiemannLiouvilleIntegral`. -/
@[expose]
def PsiRiemannLiouvilleIntegrable (Ψ : ℝ → ℝ) (μ a : ℝ) (h : ℝ → E) (t : ℝ) : Prop :=
  IntegrableOn (fun η ↦ ((deriv Ψ η * (Ψ t - Ψ η) ^ (μ - 1)) / Real.Gamma μ) • h η) (Ioo a t)

@[simp, grind =]
theorem psiRiemannLiouvilleIntegrable_iff {Ψ : ℝ → ℝ} {μ a t : ℝ} {h : ℝ → E} :
    PsiRiemannLiouvilleIntegrable Ψ μ a h t ↔
      IntegrableOn (fun η ↦ ((deriv Ψ η * (Ψ t - Ψ η) ^ (μ - 1)) / Real.Gamma μ) • h η)
        (Ioo a t) := Iff.rfl

/-- Unital left-sided $\Psi$-Riemann–Liouville fractional integral extending order $\mu = 0$ to
the identity operator. -/
noncomputable def unitalPsiRiemannLiouvilleIntegral (Ψ : ℝ → ℝ) (μ a : ℝ) (h : ℝ → E) (t : ℝ) : E :=
  by classical exact if μ = 0 then h t else psiRiemannLiouvilleIntegral Ψ μ a h t

/-- Definitional unfolding of `PaperLib.MeasureTheory.unitalPsiRiemannLiouvilleIntegral`. -/
lemma unitalPsiRiemannLiouvilleIntegral_def (Ψ : ℝ → ℝ) (μ a : ℝ) (h : ℝ → E) (t : ℝ) :
    unitalPsiRiemannLiouvilleIntegral Ψ μ a h t =
      by classical exact if μ = 0 then h t else psiRiemannLiouvilleIntegral Ψ μ a h t := by rfl

@[grind =]
theorem unitalPsiRiemannLiouvilleIntegral_zero_order (Ψ : ℝ → ℝ) (a : ℝ) (h : ℝ → E) (t : ℝ) :
    unitalPsiRiemannLiouvilleIntegral Ψ 0 a h t = h t := by
  classical simp [unitalPsiRiemannLiouvilleIntegral_def]

@[simp, grind =]
theorem unitalPsiRiemannLiouvilleIntegral_zero_order_fun (Ψ : ℝ → ℝ) (a : ℝ) (h : ℝ → E) :
    unitalPsiRiemannLiouvilleIntegral Ψ 0 a h = h :=
  funext fun t ↦ unitalPsiRiemannLiouvilleIntegral_zero_order Ψ a h t

theorem unitalPsiRiemannLiouvilleIntegral_of_ne_zero {Ψ : ℝ → ℝ} {μ : ℝ} (hμ : μ ≠ 0)
    (a : ℝ) (h : ℝ → E) (t : ℝ) :
    unitalPsiRiemannLiouvilleIntegral Ψ μ a h t = psiRiemannLiouvilleIntegral Ψ μ a h t := by
  classical simp [unitalPsiRiemannLiouvilleIntegral_def, hμ]

theorem unitalPsiRiemannLiouvilleIntegral_of_pos {Ψ : ℝ → ℝ} {μ : ℝ} (hμ : 0 < μ)
    (a : ℝ) (h : ℝ → E) (t : ℝ) :
    unitalPsiRiemannLiouvilleIntegral Ψ μ a h t = psiRiemannLiouvilleIntegral Ψ μ a h t :=
  unitalPsiRiemannLiouvilleIntegral_of_ne_zero hμ.ne' a h t

/-- Interval-integral form of `psiRiemannLiouvilleIntegral` for $a \le t$. -/
theorem psiRiemannLiouvilleIntegral_eq_inv_gamma_smul_intervalIntegral
    {Ψ : ℝ → ℝ} {μ a t : ℝ} (h : ℝ → E) (hat : a ≤ t) :
    psiRiemannLiouvilleIntegral Ψ μ a h t =
      (Real.Gamma μ)⁻¹ • ∫ η in a..t, (deriv Ψ η * (Ψ t - Ψ η) ^ (μ - 1)) • h η := by
  rw [psiRiemannLiouvilleIntegral_def, intervalIntegral.integral_of_le hat,
    integral_Ioc_eq_integral_Ioo, ← integral_smul]
  exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by rw [div_eq_inv_mul, mul_smul]

/-- For $t \le a$, `psiRiemannLiouvilleIntegral` vanishes. -/
theorem psiRiemannLiouvilleIntegral_of_le {Ψ : ℝ → ℝ} {μ a t : ℝ} (h : t ≤ a) (f : ℝ → E) :
    psiRiemannLiouvilleIntegral Ψ μ a f t = 0 := by
  rw [psiRiemannLiouvilleIntegral_def, Ioo_eq_empty_of_le h, setIntegral_empty]

@[simp, grind =]
theorem psiRiemannLiouvilleIntegral_same (Ψ : ℝ → ℝ) (μ a : ℝ) (f : ℝ → E) :
    psiRiemannLiouvilleIntegral Ψ μ a f a = 0 :=
  psiRiemannLiouvilleIntegral_of_le le_rfl f

@[simp, grind =]
theorem psiRiemannLiouvilleIntegral_zero (Ψ : ℝ → ℝ) (μ a t : ℝ) :
    psiRiemannLiouvilleIntegral Ψ μ a (0 : ℝ → E) t = 0 := by
  simp [psiRiemannLiouvilleIntegral_def]

/-- Congruence of `psiRiemannLiouvilleIntegral` on $(a, t)$. -/
theorem psiRiemannLiouvilleIntegral_congr {Ψ : ℝ → ℝ} {μ a t : ℝ} {f g : ℝ → E}
    (h : EqOn f g (Ioo a t)) :
    psiRiemannLiouvilleIntegral Ψ μ a f t = psiRiemannLiouvilleIntegral Ψ μ a g t :=
  setIntegral_congr_fun measurableSet_Ioo fun η hη ↦ by rw [h hη]

/-- Local congruence of `PsiRiemannLiouvilleIntegrable` when scales agree on $[a, t]$ and
integrands agree on $(a, t)$. -/
theorem psiRiemannLiouvilleIntegrable_congr_scale {Ψ₁ Ψ₂ : ℝ → ℝ} {μ a t : ℝ} {f₁ f₂ : ℝ → E}
    (hΨ : EqOn Ψ₁ Ψ₂ (Icc a t)) (hf : EqOn f₁ f₂ (Ioo a t)) :
    PsiRiemannLiouvilleIntegrable Ψ₁ μ a f₁ t ↔ PsiRiemannLiouvilleIntegrable Ψ₂ μ a f₂ t := by
  rcases le_or_gt t a with hle | hat
  · rw [psiRiemannLiouvilleIntegrable_iff, psiRiemannLiouvilleIntegrable_iff,
      Ioo_eq_empty_of_le hle]
    exact iff_of_true integrableOn_empty integrableOn_empty
  · rw [psiRiemannLiouvilleIntegrable_iff, psiRiemannLiouvilleIntegrable_iff]
    refine integrableOn_congr_fun (fun η hη ↦ ?_) measurableSet_Ioo
    have hΨ_oo := hΨ.mono Ioo_subset_Icc_self
    rw [hΨ_oo.deriv isOpen_Ioo hη, hΨ ⟨hat.le, le_rfl⟩, hΨ_oo hη, hf hη]

/-- Local congruence of `psiRiemannLiouvilleIntegral` when scales agree on $[a, t]$ and
integrands agree on $(a, t)$. -/
theorem psiRiemannLiouvilleIntegral_congr_scale {Ψ₁ Ψ₂ : ℝ → ℝ} {μ a t : ℝ} {f₁ f₂ : ℝ → E}
    (hΨ : EqOn Ψ₁ Ψ₂ (Icc a t)) (hf : EqOn f₁ f₂ (Ioo a t)) :
    psiRiemannLiouvilleIntegral Ψ₁ μ a f₁ t = psiRiemannLiouvilleIntegral Ψ₂ μ a f₂ t := by
  rcases le_or_gt t a with hle | hat
  · rw [psiRiemannLiouvilleIntegral_of_le hle, psiRiemannLiouvilleIntegral_of_le hle]
  · rw [psiRiemannLiouvilleIntegral_def, psiRiemannLiouvilleIntegral_def]
    refine setIntegral_congr_fun measurableSet_Ioo fun η hη ↦ ?_
    have hΨ_oo := hΨ.mono Ioo_subset_Icc_self
    rw [hΨ_oo.deriv isOpen_Ioo hη, hΨ ⟨hat.le, le_rfl⟩, hΨ_oo hη, hf hη]

/-- **General Jacobian integrability conjugation**: for $a \le t$ and a continuous scale $\Psi$
on $[a, t]$ differentiable on $(a, t)$ with $\Psi' > 0$ on $(a, t)$,
$F \circ \Psi$ is $\Psi$-Riemann–Liouville integrable at $(\mu, a, t)$ iff $F$ is classically
Riemann–Liouville integrable at $(\mu, \Psi(a), \Psi(t))$. -/
theorem psiRiemannLiouvilleIntegrable_comp_iff {Ψ : ℝ → ℝ} {μ a t : ℝ} {F : ℝ → E}
    (hat : a ≤ t) (hΨ_cont : ContinuousOn Ψ (Icc a t))
    (hΨ_diff : DifferentiableOn ℝ Ψ (Ioo a t)) (hΨ_pos : ∀ η ∈ Ioo a t, 0 < deriv Ψ η) :
    PsiRiemannLiouvilleIntegrable Ψ μ a (F ∘ Ψ) t ↔
      RiemannLiouvilleIntegrable μ (Ψ a) F (Ψ t) := by
  have hΨ_mono : StrictMonoOn Ψ (Icc a t) :=
    strictMonoOn_of_deriv_pos (convex_Icc a t) hΨ_cont (by rwa [interior_Icc])
  have hder : ∀ η ∈ Ioo a t, HasDerivWithinAt Ψ (deriv Ψ η) (Ioo a t) η := fun η hη ↦
    (hΨ_diff.differentiableAt (Ioo_mem_nhds hη.1 hη.2)).hasDerivAt.hasDerivWithinAt
  rw [riemannLiouvilleIntegrable_iff, ← hΨ_cont.image_Ioo_of_strictMonoOn hat hΨ_mono,
    integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hder
      (hΨ_mono.mono Ioo_subset_Icc_self).injOn, psiRiemannLiouvilleIntegrable_iff]
  refine integrableOn_congr_fun (fun η hη ↦ ?_) measurableSet_Ioo
  rw [abs_of_pos (hΨ_pos η hη), smul_smul, Function.comp_apply, mul_div_assoc]

/-- **General Jacobian integral conjugation**: for $a \le t$ and a continuous scale $\Psi$ on
$[a, t]$ differentiable on $(a, t)$ with $\Psi' > 0$ on $(a, t)$,
$(I_{a^+}^{\mu; \Psi} (F \circ \Psi))(t) = (I_{\Psi(a)^+}^\mu F)(\Psi(t))$. -/
theorem psiRiemannLiouvilleIntegral_comp {Ψ : ℝ → ℝ} {μ a t : ℝ} {F : ℝ → E}
    (hat : a ≤ t) (hΨ_cont : ContinuousOn Ψ (Icc a t))
    (hΨ_diff : DifferentiableOn ℝ Ψ (Ioo a t)) (hΨ_pos : ∀ η ∈ Ioo a t, 0 < deriv Ψ η) :
    psiRiemannLiouvilleIntegral Ψ μ a (F ∘ Ψ) t =
      riemannLiouvilleIntegral μ (Ψ a) F (Ψ t) := by
  have hΨ_mono : StrictMonoOn Ψ (Icc a t) :=
    strictMonoOn_of_deriv_pos (convex_Icc a t) hΨ_cont (by rwa [interior_Icc])
  have hder : ∀ η ∈ Ioo a t, HasDerivWithinAt Ψ (deriv Ψ η) (Ioo a t) η := fun η hη ↦
    (hΨ_diff.differentiableAt (Ioo_mem_nhds hη.1 hη.2)).hasDerivAt.hasDerivWithinAt
  rw [riemannLiouvilleIntegral_def, ← hΨ_cont.image_Ioo_of_strictMonoOn hat hΨ_mono,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hder
      (hΨ_mono.mono Ioo_subset_Icc_self).injOn, psiRiemannLiouvilleIntegral_def]
  refine setIntegral_congr_fun measurableSet_Ioo fun η hη ↦ ?_
  rw [abs_of_pos (hΨ_pos η hη), smul_smul, Function.comp_apply, mul_div_assoc]

/-- **Change-of-variables integrability conjugation**: for $t \in [a, b]$,
$h$ is $\Psi$-Riemann–Liouville integrable at $(\mu, a, t)$ iff $h \circ \Psi^{-1}$ is
Riemann–Liouville integrable at $(\mu, \Psi(a), \Psi(t))$. -/
theorem psiRiemannLiouvilleIntegrable_iff_comp_invFun {Ψ : ℝ → ℝ} {μ a b t : ℝ} {h : ℝ → E}
    (hΨ : IsPsiScale Ψ a b) (ht : t ∈ Icc a b) :
    PsiRiemannLiouvilleIntegrable Ψ μ a h t ↔
      RiemannLiouvilleIntegrable μ (Ψ a) (h ∘ IsPsiScale.invFun Ψ a b) (Ψ t) := by
  have hsub_oo : Ioo a t ⊆ Ioo a b := Ioo_subset_Ioo_right ht.2
  rw [← psiRiemannLiouvilleIntegrable_comp_iff ht.1
    (hΨ.continuousOn.mono (Icc_subset_Icc_right ht.2))
    (fun η hη ↦ (hΨ.hasDerivAt_of_mem_Ioo (hsub_oo hη)).differentiableAt.differentiableWithinAt)
    (fun η hη ↦ hΨ.deriv_pos η (Ioo_subset_Icc_self (hsub_oo hη)))]
  exact psiRiemannLiouvilleIntegrable_congr_scale (eqOn_refl Ψ _) fun η hη ↦ by
    simp only [Function.comp_apply, hΨ.invFun_apply ⟨hη.1.le, hη.2.le.trans ht.2⟩]

/-- **Change-of-variables integral conjugation**: for $t \in [a, b]$,
$(I_{a^+}^{\mu; \Psi} h)(t) = (I_{\Psi(a)^+}^\mu (h \circ \Psi^{-1}))(\Psi(t))$. -/
theorem psiRiemannLiouvilleIntegral_eq_riemannLiouvilleIntegral_comp_invFun
    {Ψ : ℝ → ℝ} {μ a b t : ℝ} {h : ℝ → E}
    (hΨ : IsPsiScale Ψ a b) (ht : t ∈ Icc a b) :
    psiRiemannLiouvilleIntegral Ψ μ a h t =
      riemannLiouvilleIntegral μ (Ψ a) (h ∘ IsPsiScale.invFun Ψ a b) (Ψ t) := by
  have hsub_oo : Ioo a t ⊆ Ioo a b := Ioo_subset_Ioo_right ht.2
  rw [← psiRiemannLiouvilleIntegral_comp ht.1
    (hΨ.continuousOn.mono (Icc_subset_Icc_right ht.2))
    (fun η hη ↦ (hΨ.hasDerivAt_of_mem_Ioo (hsub_oo hη)).differentiableAt.differentiableWithinAt)
    (fun η hη ↦ hΨ.deriv_pos η (Ioo_subset_Icc_self (hsub_oo hη)))]
  exact psiRiemannLiouvilleIntegral_congr_scale (eqOn_refl Ψ _) fun η hη ↦ by
    simp only [Function.comp_apply, hΨ.invFun_apply ⟨hη.1.le, hη.2.le.trans ht.2⟩]

/-- Linearity (addition) of `psiRiemannLiouvilleIntegral`. -/
theorem psiRiemannLiouvilleIntegral_add {Ψ : ℝ → ℝ} {μ a t : ℝ} {f g : ℝ → E}
    (hf : PsiRiemannLiouvilleIntegrable Ψ μ a f t)
    (hg : PsiRiemannLiouvilleIntegrable Ψ μ a g t) :
    psiRiemannLiouvilleIntegral Ψ μ a (fun η ↦ f η + g η) t =
      psiRiemannLiouvilleIntegral Ψ μ a f t + psiRiemannLiouvilleIntegral Ψ μ a g t := by
  rw [psiRiemannLiouvilleIntegral_def, psiRiemannLiouvilleIntegral_def,
    psiRiemannLiouvilleIntegral_def, ← integral_add hf hg]
  exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ smul_add _ _ _

/-- Linearity (subtraction) of `psiRiemannLiouvilleIntegral`. -/
theorem psiRiemannLiouvilleIntegral_sub {Ψ : ℝ → ℝ} {μ a t : ℝ} {f g : ℝ → E}
    (hf : PsiRiemannLiouvilleIntegrable Ψ μ a f t)
    (hg : PsiRiemannLiouvilleIntegrable Ψ μ a g t) :
    psiRiemannLiouvilleIntegral Ψ μ a (fun η ↦ f η - g η) t =
      psiRiemannLiouvilleIntegral Ψ μ a f t - psiRiemannLiouvilleIntegral Ψ μ a g t := by
  rw [psiRiemannLiouvilleIntegral_def, psiRiemannLiouvilleIntegral_def,
    psiRiemannLiouvilleIntegral_def, ← integral_sub hf hg]
  exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ smul_sub _ _ _

/-- Linearity (scalar multiplication) of `psiRiemannLiouvilleIntegral`. -/
theorem psiRiemannLiouvilleIntegral_const_smul (Ψ : ℝ → ℝ) (μ a c : ℝ) (f : ℝ → E) (t : ℝ) :
    psiRiemannLiouvilleIntegral Ψ μ a (fun η ↦ c • f η) t =
      c • psiRiemannLiouvilleIntegral Ψ μ a f t := by
  rw [psiRiemannLiouvilleIntegral_def, psiRiemannLiouvilleIntegral_def, ← integral_smul]
  exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ smul_comm _ _ _

/-- Monotonicity of `psiRiemannLiouvilleIntegral` for real-valued functions when $\mu > 0$. -/
theorem psiRiemannLiouvilleIntegral_mono_on {Ψ : ℝ → ℝ} {μ a b t : ℝ} {f g : ℝ → ℝ}
    (hΨ : IsPsiScale Ψ a b) (hμ : 0 < μ) (ht : t ∈ Icc a b)
    (hf : PsiRiemannLiouvilleIntegrable Ψ μ a f t)
    (hg : PsiRiemannLiouvilleIntegrable Ψ μ a g t)
    (hfg : ∀ η ∈ Ioo a t, f η ≤ g η) :
    psiRiemannLiouvilleIntegral Ψ μ a f t ≤ psiRiemannLiouvilleIntegral Ψ μ a g t := by
  rw [psiRiemannLiouvilleIntegral_def, psiRiemannLiouvilleIntegral_def]
  refine setIntegral_mono_on hf hg measurableSet_Ioo fun η hη ↦ ?_
  have hη_cc : η ∈ Icc a b := ⟨hη.1.le, hη.2.le.trans ht.2⟩
  have hker : 0 ≤ deriv Ψ η * (Ψ t - Ψ η) ^ (μ - 1) / Real.Gamma μ :=
    div_nonneg (mul_nonneg (hΨ.deriv_pos η hη_cc).le
      (Real.rpow_nonneg (sub_pos.mpr (hΨ.strictMonoOn hη_cc ht hη.2)).le _))
      (Real.Gamma_pos_of_pos hμ).le
  simpa only [smul_eq_mul] using mul_le_mul_of_nonneg_left (hfg η hη) hker

/-- Norm bound for `psiRiemannLiouvilleIntegral`:
$\|(I_{a^+}^{\mu; \Psi} f)(t)\| \le (I_{a^+}^{\mu; \Psi} \|f\|)(t)$ when $\mu > 0$. -/
theorem norm_psiRiemannLiouvilleIntegral_le {Ψ : ℝ → ℝ} {μ a b t : ℝ} {f : ℝ → E}
    (hΨ : IsPsiScale Ψ a b) (hμ : 0 < μ) (ht : t ∈ Icc a b)
    (hf : PsiRiemannLiouvilleIntegrable Ψ μ a f t) :
    ‖psiRiemannLiouvilleIntegral Ψ μ a f t‖ ≤
      psiRiemannLiouvilleIntegral Ψ μ a (fun η ↦ ‖f η‖) t := by
  rw [psiRiemannLiouvilleIntegral_def, psiRiemannLiouvilleIntegral_def]
  have hint_norm : IntegrableOn
      (fun η ↦ (deriv Ψ η * (Ψ t - Ψ η) ^ (μ - 1) / Real.Gamma μ) • ‖f η‖) (Ioo a t) := by
    refine IntegrableOn.congr_fun hf.norm (fun η hη ↦ ?_) measurableSet_Ioo
    have hη_cc : η ∈ Icc a b := ⟨hη.1.le, hη.2.le.trans ht.2⟩
    have hker : 0 ≤ deriv Ψ η * (Ψ t - Ψ η) ^ (μ - 1) / Real.Gamma μ :=
      div_nonneg (mul_nonneg (hΨ.deriv_pos η hη_cc).le
        (Real.rpow_nonneg (sub_pos.mpr (hΨ.strictMonoOn hη_cc ht hη.2)).le _))
        (Real.Gamma_pos_of_pos hμ).le
    rw [norm_smul, Real.norm_of_nonneg hker, smul_eq_mul]
  refine norm_integral_le_of_norm_le hint_norm ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with η hη
  have hη_cc : η ∈ Icc a b := ⟨hη.1.le, hη.2.le.trans ht.2⟩
  have hker : 0 ≤ deriv Ψ η * (Ψ t - Ψ η) ^ (μ - 1) / Real.Gamma μ :=
    div_nonneg (mul_nonneg (hΨ.deriv_pos η hη_cc).le
      (Real.rpow_nonneg (sub_pos.mpr (hΨ.strictMonoOn hη_cc ht hη.2)).le _))
      (Real.Gamma_pos_of_pos hμ).le
  rw [norm_smul, Real.norm_of_nonneg hker, smul_eq_mul]

/-- Integrability of `psiRiemannLiouvilleIntegral` on $C_{\gamma; \Psi}([a, b]; E)$ for $\mu > 0$,
$\gamma < 1$. -/
theorem psiRiemannLiouvilleIntegrable_of_memPsiWeightedContinuousOn
    {Ψ : ℝ → ℝ} {μ γ a b t : ℝ} {h : ℝ → E}
    (hΨ : IsPsiScale Ψ a b) (hμ : 0 < μ) (hγ : γ < 1)
    (hh : MemPsiWeightedContinuousOn Ψ γ a b h) (ht : t ∈ Icc a b) :
    PsiRiemannLiouvilleIntegrable Ψ μ a h t := by
  rw [psiRiemannLiouvilleIntegrable_iff_comp_invFun hΨ ht]
  exact riemannLiouvilleIntegrable_of_memWeightedContinuousOn hμ hγ
    ((memPsiWeightedContinuousOn_iff_comp_invFun hΨ).mp hh)
    (hΨ.image_Icc ▸ mem_image_of_mem Ψ ht)

/-- **Power rule** for the $\Psi$-Riemann–Liouville fractional integral:
for $\mu > 0$, $\delta > 0$, and $t \in (a, b]$,
$(I_{a^+}^{\mu; \Psi} (\eta \mapsto (\Psi(\eta) - \Psi(a))^{\delta - 1}))(t) =
\frac{\Gamma(\delta)}{\Gamma(\mu + \delta)} (\Psi(t) - \Psi(a))^{\mu + \delta - 1}$. -/
theorem psiRiemannLiouvilleIntegral_sub_rpow {Ψ : ℝ → ℝ} {μ δ a b t : ℝ}
    (hΨ : IsPsiScale Ψ a b) (hμ : 0 < μ) (hδ : 0 < δ) (ht : t ∈ Ioc a b) :
    psiRiemannLiouvilleIntegral Ψ μ a (fun η ↦ (Ψ η - Ψ a) ^ (δ - 1)) t =
      Real.Gamma δ / Real.Gamma (μ + δ) * (Ψ t - Ψ a) ^ (μ + δ - 1) := by
  rw [psiRiemannLiouvilleIntegral_eq_riemannLiouvilleIntegral_comp_invFun hΨ
    (Ioc_subset_Icc_self ht)]
  have hcongr : riemannLiouvilleIntegral μ (Ψ a)
      ((fun η ↦ (Ψ η - Ψ a) ^ (δ - 1)) ∘ IsPsiScale.invFun Ψ a b) (Ψ t) =
      riemannLiouvilleIntegral μ (Ψ a) (fun u ↦ (u - Ψ a) ^ (δ - 1)) (Ψ t) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    have hu_cc : u ∈ Icc (Ψ a) (Ψ b) :=
      ⟨hu.1.le, hu.2.le.trans
        (hΨ.strictMonoOn.monotoneOn (Ioc_subset_Icc_self ht) ⟨hΨ.lt.le, le_rfl⟩ ht.2)⟩
    simp only [Function.comp_apply, hΨ.apply_invFun hu_cc]
  rw [hcongr, riemannLiouvilleIntegral_sub_rpow hμ (by linarith)
    (hΨ.strictMonoOn ⟨le_rfl, hΨ.lt.le⟩ (Ioc_subset_Icc_self ht) ht.1)]
  ring_nf

/-- Constant rule:
$(I_{a^+}^{\mu; \Psi} (fun _ ↦ c))(t) = \frac{(\Psi(t) - \Psi(a))^\mu}{\Gamma(\mu + 1)} \bullet c$
for $\mu > 0$ and $t \in [a, b]$. -/
theorem psiRiemannLiouvilleIntegral_const [CompleteSpace E] {Ψ : ℝ → ℝ} {μ a b t : ℝ}
    (hΨ : IsPsiScale Ψ a b) (hμ : 0 < μ) (ht : t ∈ Icc a b) (c : E) :
    psiRiemannLiouvilleIntegral Ψ μ a (fun _ ↦ c) t =
      ((Ψ t - Ψ a) ^ μ / Real.Gamma (μ + 1)) • c := by
  rw [psiRiemannLiouvilleIntegral_eq_riemannLiouvilleIntegral_comp_invFun hΨ ht]
  exact riemannLiouvilleIntegral_const hμ
    (hΨ.strictMonoOn.monotoneOn ⟨le_rfl, hΨ.lt.le⟩ ht ht.1) c

/-- **Semigroup law** for the $\Psi$-Riemann–Liouville fractional integral on
$C_{\gamma; \Psi}([a, b]; E)$: for $\mu > 0$, $\nu > 0$, $\gamma < 1$,
$h \in C_{\gamma; \Psi}([a, b]; E)$, and $t \in [a, b]$,
$(I_{a^+}^{\mu; \Psi} (I_{a^+}^{\nu; \Psi} h))(t) = (I_{a^+}^{\mu + \nu; \Psi} h)(t)$. -/
theorem psiRiemannLiouvilleIntegral_comp_of_memPsiWeightedContinuousOn [CompleteSpace E]
    {Ψ : ℝ → ℝ} {μ ν γ a b t : ℝ} {h : ℝ → E}
    (hΨ : IsPsiScale Ψ a b) (hμ : 0 < μ) (hν : 0 < ν) (hγ : γ < 1)
    (hh : MemPsiWeightedContinuousOn Ψ γ a b h) (ht : t ∈ Icc a b) :
    psiRiemannLiouvilleIntegral Ψ μ a (psiRiemannLiouvilleIntegral Ψ ν a h) t =
      psiRiemannLiouvilleIntegral Ψ (μ + ν) a h t := by
  rw [psiRiemannLiouvilleIntegral_eq_riemannLiouvilleIntegral_comp_invFun hΨ ht,
    psiRiemannLiouvilleIntegral_eq_riemannLiouvilleIntegral_comp_invFun hΨ ht]
  have hcongr : riemannLiouvilleIntegral μ (Ψ a)
      (psiRiemannLiouvilleIntegral Ψ ν a h ∘ IsPsiScale.invFun Ψ a b) (Ψ t) =
      riemannLiouvilleIntegral μ (Ψ a)
        (riemannLiouvilleIntegral ν (Ψ a) (h ∘ IsPsiScale.invFun Ψ a b)) (Ψ t) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    have hu_cc : u ∈ Icc (Ψ a) (Ψ b) :=
      ⟨hu.1.le, hu.2.le.trans (hΨ.strictMonoOn.monotoneOn ht ⟨hΨ.lt.le, le_rfl⟩ ht.2)⟩
    have hη_cc : IsPsiScale.invFun Ψ a b u ∈ Icc a b := hΨ.invFun_mem_Icc hu_cc
    simp only [Function.comp_apply,
      psiRiemannLiouvilleIntegral_eq_riemannLiouvilleIntegral_comp_invFun hΨ hη_cc,
      hΨ.apply_invFun hu_cc]
  rw [hcongr]
  exact riemannLiouvilleIntegral_comp_of_memWeightedContinuousOn hμ hν hγ
    ((memPsiWeightedContinuousOn_iff_comp_invFun hΨ).mp hh)
    (hΨ.image_Icc ▸ mem_image_of_mem Ψ ht)

private lemma psiRiemannLiouvilleIntegral_comp_invFun_eqOn
    {Ψ : ℝ → ℝ} {μ a b : ℝ} {h : ℝ → E} (hΨ : IsPsiScale Ψ a b) :
    EqOn (psiRiemannLiouvilleIntegral Ψ μ a h ∘ IsPsiScale.invFun Ψ a b)
      (riemannLiouvilleIntegral μ (Ψ a) (h ∘ IsPsiScale.invFun Ψ a b)) (Ioc (Ψ a) (Ψ b)) := by
  intro u hu
  have hu_cc := Ioc_subset_Icc_self hu
  simp only [Function.comp_apply,
    psiRiemannLiouvilleIntegral_eq_riemannLiouvilleIntegral_comp_invFun hΨ
      (hΨ.invFun_mem_Icc hu_cc),
    hΨ.apply_invFun hu_cc]

/-- **Weighted mapping property**: for $\mu > 0$ and $\gamma < 1$, $I_{a^+}^{\mu; \Psi}$ maps
$C_{\gamma; \Psi}([a, b]; E)$ into itself. -/
theorem memPsiWeightedContinuousOn_psiRiemannLiouvilleIntegral
    {Ψ : ℝ → ℝ} {μ γ a b : ℝ} {h : ℝ → E}
    (hΨ : IsPsiScale Ψ a b) (hμ : 0 < μ) (hγ : γ < 1)
    (hh : MemPsiWeightedContinuousOn Ψ γ a b h) :
    MemPsiWeightedContinuousOn Ψ γ a b (psiRiemannLiouvilleIntegral Ψ μ a h) := by
  rw [memPsiWeightedContinuousOn_iff_comp_invFun hΨ]
  exact (memWeightedContinuousOn_riemannLiouvilleIntegral hμ hγ
    ((memPsiWeightedContinuousOn_iff_comp_invFun hΨ).mp hh)).congr
    (psiRiemannLiouvilleIntegral_comp_invFun_eqOn hΨ).symm

/-- **Weighted boundedness**: for $\mu > 0$ and $\gamma < 1$,
$\|I_{a^+}^{\mu; \Psi} h\|_{C_{\gamma; \Psi}[a, b]} \le
\frac{\Gamma(1 - \gamma)}{\Gamma(1 - \gamma + \mu)} (\Psi(b) - \Psi(a))^\mu
\|h\|_{C_{\gamma; \Psi}[a, b]}$. -/
theorem psiWeightedContinuousNorm_psiRiemannLiouvilleIntegral_le
    {Ψ : ℝ → ℝ} {μ γ a b : ℝ} {h : ℝ → E}
    (hΨ : IsPsiScale Ψ a b) (hμ : 0 < μ) (hγ : γ < 1)
    (hh : MemPsiWeightedContinuousOn Ψ γ a b h) :
    psiWeightedContinuousNorm Ψ γ a b (psiRiemannLiouvilleIntegral Ψ μ a h) ≤
      Real.Gamma (1 - γ) / Real.Gamma (1 - γ + μ) * (Ψ b - Ψ a) ^ μ *
        psiWeightedContinuousNorm Ψ γ a b h := by
  rw [psiWeightedContinuousNorm_eq_comp_invFun hΨ, psiWeightedContinuousNorm_eq_comp_invFun hΨ,
    weightedContinuousNorm_congr (psiRiemannLiouvilleIntegral_comp_invFun_eqOn hΨ)]
  exact weightedContinuousNorm_riemannLiouvilleIntegral_le hμ hγ hΨ.map_lt
    ((memPsiWeightedContinuousOn_iff_comp_invFun hΨ).mp hh)

/-- **Smoothing into $C_{0; \Psi}([a, b]; E)$**: for $\mu > 0$, $\gamma < 1$, and $\gamma \le \mu$,
$I_{a^+}^{\mu; \Psi}$ maps $C_{\gamma; \Psi}([a, b]; E)$ into $C_{0; \Psi}([a, b]; E)$. -/
theorem memPsiWeightedContinuousOn_zero_psiRiemannLiouvilleIntegral
    {Ψ : ℝ → ℝ} {μ γ a b : ℝ} {h : ℝ → E}
    (hΨ : IsPsiScale Ψ a b) (hμ : 0 < μ) (hγ : γ < 1) (hγμ : γ ≤ μ)
    (hh : MemPsiWeightedContinuousOn Ψ γ a b h) :
    MemPsiWeightedContinuousOn Ψ 0 a b (psiRiemannLiouvilleIntegral Ψ μ a h) := by
  rw [memPsiWeightedContinuousOn_iff_comp_invFun hΨ]
  exact (memWeightedContinuousOn_zero_riemannLiouvilleIntegral hμ hγ hγμ
    ((memPsiWeightedContinuousOn_iff_comp_invFun hΨ).mp hh)).congr
    (psiRiemannLiouvilleIntegral_comp_invFun_eqOn hΨ).symm

/-- Quantitative $C_{0; \Psi}$-norm bound for $I_{a^+}^{\mu; \Psi}$ when $\gamma \le \mu$. -/
theorem psiWeightedContinuousNorm_zero_psiRiemannLiouvilleIntegral_le
    {Ψ : ℝ → ℝ} {μ γ a b : ℝ} {h : ℝ → E}
    (hΨ : IsPsiScale Ψ a b) (hμ : 0 < μ) (hγ : γ < 1) (hγμ : γ ≤ μ)
    (hh : MemPsiWeightedContinuousOn Ψ γ a b h) :
    psiWeightedContinuousNorm Ψ 0 a b (psiRiemannLiouvilleIntegral Ψ μ a h) ≤
      Real.Gamma (1 - γ) / Real.Gamma (1 - γ + μ) * (Ψ b - Ψ a) ^ (μ - γ) *
        psiWeightedContinuousNorm Ψ γ a b h := by
  rw [psiWeightedContinuousNorm_eq_comp_invFun hΨ, psiWeightedContinuousNorm_eq_comp_invFun hΨ,
    weightedContinuousNorm_congr (psiRiemannLiouvilleIntegral_comp_invFun_eqOn hΨ)]
  exact weightedContinuousNorm_zero_riemannLiouvilleIntegral_le hμ hγ hγμ hΨ.map_lt
    ((memPsiWeightedContinuousOn_iff_comp_invFun hΨ).mp hh)

/-- Continuity on $[a, b]$ when $\gamma < \mu$: for $\mu > 0$, $\gamma < 1$, and $\gamma < \mu$,
$I_{a^+}^{\mu; \Psi} h$ is continuous on $[a, b]$. -/
theorem continuousOn_Icc_psiRiemannLiouvilleIntegral_of_lt
    {Ψ : ℝ → ℝ} {μ γ a b : ℝ} {h : ℝ → E}
    (hΨ : IsPsiScale Ψ a b) (hμ : 0 < μ) (hγ : γ < 1) (hγμ : γ < μ)
    (hh : MemPsiWeightedContinuousOn Ψ γ a b h) :
    ContinuousOn (psiRiemannLiouvilleIntegral Ψ μ a h) (Icc a b) := by
  have hc := continuousOn_Icc_riemannLiouvilleIntegral_of_lt hμ hγ hγμ
    ((memPsiWeightedContinuousOn_iff_comp_invFun hΨ).mp hh)
  refine (hc.comp hΨ.continuousOn fun t ht ↦ hΨ.image_Icc ▸ mem_image_of_mem Ψ ht).congr
    fun t ht ↦ ?_
  exact psiRiemannLiouvilleIntegral_eq_riemannLiouvilleIntegral_comp_invFun hΨ ht

end PsiRiemannLiouville

end PaperLib.MeasureTheory
