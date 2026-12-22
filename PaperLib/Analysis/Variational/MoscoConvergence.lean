module

public import PaperLib.Analysis.Variational.DirectMethod
public import PaperLib.Analysis.Variational.MoreauDecomposition
public import TauCeti.Topology.Semicontinuity.GammaConvergence

import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.LocallyConvex.WeakSpace.Norm
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic
import TauCeti.Topology.Algebra.Module.WeakSpace.DiagonalNet
import TauCeti.Topology.Algebra.Module.WeakSpace.GammaConvergence
import TauCeti.Topology.Algebra.Module.WeakSpace.Semicontinuity

/-!
# Mosco Variational Convergence in Normed, Reflexive, and Hilbert Spaces

In infinite-dimensional normed spaces, norm `Γ`-convergence (`TauCeti.TendstoGamma`) is too weak
to pass global minimization problems to the limit under norm-coercivity bounds because norm-bounded
minimizing sequences converge only weakly, whereas weak `Γ`-convergence is too strong because
recovery sequences typically converge in norm. Mosco resolved this asymmetry by pairing the weak
sequential `liminf` inequality with strong norm recovery sequences.

This module develops Mosco convergence (`TauCeti.TendstoMosco`) and uniform norm-coercivity
(`TauCeti.IsUniformNormCoercive`), establishes structural properties, convexity stability,
finite-dimensional equivalence with norm `Γ`-convergence, and an explicit infinite-dimensional
separation witness on `ℓ²(ℕ)`, proves the fundamental variational theorem on reflexive normed
spaces, and proves Mosco stability of Moreau–Yosida envelopes together with strong norm convergence
of proximal points on real Hilbert spaces.

## Main declarations

* `TauCeti.TendstoMosco`, `TauCeti.tendstoMosco_def`, `TauCeti.tendstoMosco_iff`,
  `TauCeti.TendstoMosco.le_liminf`, `TauCeti.TendstoMosco.exists_tendsto_limsup_le`.
* `TauCeti.IsUniformNormCoercive`, `TauCeti.isUniformNormCoercive_def`,
  `TauCeti.isUniformNormCoercive_iff`, `TauCeti.IsUniformNormCoercive.comp`,
  `TauCeti.isUniformNormCoercive_const_iff`.
* `TauCeti.TendstoMosco.tendstoGamma`, `TauCeti.TendstoMosco.lowerSemicontinuous`,
  `TauCeti.TendstoMosco.comp`, `TauCeti.TendstoMosco.add_strongDual`,
  `TauCeti.tendstoMosco_const_iff`.
* `TauCeti.TendstoGamma.convex_epigraph`, `TauCeti.TendstoMosco.convex_epigraph`,
  `TauCeti.TendstoMosco.seqLowerSemicontinuous_toWeakSpace_of_convex_epigraph`,
  `TauCeti.tendstoMosco_iff_tendstoGamma`,
  `TauCeti.tendstoGamma_and_not_tendstoMosco_of_apply_lp_single_two`,
  `TauCeti.tendstoGamma_and_not_tendstoMosco_indicator_lp_single_two`,
  `TauCeti.tendstoGamma_and_not_tendstoMosco_lp_two`.
* `TauCeti.TendstoMosco.isMinOn_of_tendsto_toWeakSpace`, `TauCeti.TendstoMosco.tendsto_iInf`,
  `TauCeti.TendstoMosco.exists_isMinOn`,
  `TauCeti.TendstoMosco.tendsto_toWeakSpace_of_unique_isMinOn`.
* `TauCeti.TendstoMosco.tendsto_moreauEnvelope`, `TauCeti.TendstoMosco.tendsto_moreauYosida`,
  `TauCeti.TendstoMosco.tendsto_proximalMap`,
  `TauCeti.TendstoMosco.tendsto_norm_proximalMap_sub`.
* `TauCeti.exists_nontrivial_hilbert_mosco_proximal_witness`,
  `TauCeti.exists_isUniformNormCoercive_and_not_isUniformNormCoercive`.

## References

* Jacek Gondzio, Matti Lassas, Salla-Maaria Latva-Äijö, Samuli Siltanen, Filippo Zanetti,
  *Material-separating regularizer for multi-energy X-ray tomography*, arXiv:2107.03535 (2021)
  (source licensed under CC BY 4.0).
-/

public section

open Bornology Filter Function Metric Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace TauCeti

/-! ### Mosco convergence and uniform norm-coercivity -/

section Defs

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- A sequence of extended-real functionals `F : ℕ → E → EReal` on a real seminormed space `E`
*Mosco-converges* to `f : E → EReal` if:
1. (weak `liminf` inequality) `f x ≤ liminf_{n → ∞} F n (u n)` for every `x : E` and every
   sequence `u : ℕ → E` converging weakly to `x`; and
2. (strong recovery sequence) for every `x : E`, there exists `u : ℕ → E` converging in norm to
   `x` such that `limsup_{n → ∞} F n (u n) ≤ f x`. -/
def TendstoMosco (F : ℕ → E → EReal) (f : E → EReal) : Prop :=
  (∀ ⦃x : E⦄ ⦃u : ℕ → E⦄,
    Tendsto (fun n ↦ toWeakSpace ℝ E (u n)) atTop (𝓝 (toWeakSpace ℝ E x)) →
    f x ≤ liminf (fun n ↦ F n (u n)) atTop) ∧
  ∀ x : E, ∃ u : ℕ → E, Tendsto u atTop (𝓝 x) ∧ limsup (fun n ↦ F n (u n)) atTop ≤ f x

/-- Definitional characterization of `TendstoMosco F f`. -/
theorem tendstoMosco_def (F : ℕ → E → EReal) (f : E → EReal) :
    TendstoMosco F f ↔
      (∀ ⦃x : E⦄ ⦃u : ℕ → E⦄,
        Tendsto (fun n ↦ toWeakSpace ℝ E (u n)) atTop (𝓝 (toWeakSpace ℝ E x)) →
        f x ≤ liminf (fun n ↦ F n (u n)) atTop) ∧
      ∀ x : E, ∃ u : ℕ → E, Tendsto u atTop (𝓝 x) ∧ limsup (fun n ↦ F n (u n)) atTop ≤ f x :=
  Iff.rfl

/-- Simp characterization of `TendstoMosco F f` via weak `liminf` and strong recovery. -/
@[simp, grind =]
theorem tendstoMosco_iff {F : ℕ → E → EReal} {f : E → EReal} :
    TendstoMosco F f ↔
      (∀ ⦃x : E⦄ ⦃u : ℕ → E⦄,
        Tendsto (fun n ↦ toWeakSpace ℝ E (u n)) atTop (𝓝 (toWeakSpace ℝ E x)) →
        f x ≤ liminf (fun n ↦ F n (u n)) atTop) ∧
      ∀ x : E, ∃ u : ℕ → E, Tendsto u atTop (𝓝 x) ∧ limsup (fun n ↦ F n (u n)) atTop ≤ f x :=
  Iff.rfl

/-- Weak sequential `liminf` inequality of Mosco convergence: if `u_n ⇀ x`, then
`f x ≤ liminf_{n → ∞} F n (u n)`. -/
theorem TendstoMosco.le_liminf {F : ℕ → E → EReal} {f : E → EReal} (h : TendstoMosco F f)
    {x : E} {u : ℕ → E}
    (hu : Tendsto (fun n ↦ toWeakSpace ℝ E (u n)) atTop (𝓝 (toWeakSpace ℝ E x))) :
    f x ≤ liminf (fun n ↦ F n (u n)) atTop := h.1 hu

/-- Strong norm recovery sequence of Mosco convergence: for every `x : E`, there exists `u_n → x`
in norm with `limsup_{n → ∞} F n (u n) ≤ f x`. -/
theorem TendstoMosco.exists_tendsto_limsup_le {F : ℕ → E → EReal} {f : E → EReal}
    (h : TendstoMosco F f) (x : E) :
    ∃ u : ℕ → E, Tendsto u atTop (𝓝 x) ∧ limsup (fun n ↦ F n (u n)) atTop ≤ f x := h.2 x

end Defs

section UniformNormCoercivity

variable {E : Type*} [SeminormedAddCommGroup E]

/-- A sequence of extended-real functionals `F : ℕ → E → EReal` is *uniformly norm-coercive* if
for every real level `t : ℝ` there exists `R : ℝ` such that `F n x ≤ t → ‖x‖ ≤ R` for all `n : ℕ`
and `x : E`. -/
def IsUniformNormCoercive (F : ℕ → E → EReal) : Prop :=
  ∀ t : ℝ, ∃ R : ℝ, ∀ n x, F n x ≤ t → ‖x‖ ≤ R

/-- Definitional characterization of `IsUniformNormCoercive F`. -/
theorem isUniformNormCoercive_def (F : ℕ → E → EReal) :
    IsUniformNormCoercive F ↔ ∀ t : ℝ, ∃ R : ℝ, ∀ n x, F n x ≤ t → ‖x‖ ≤ R := Iff.rfl

/-- Simp characterization of `IsUniformNormCoercive F` via uniform sublevel norm bounds. -/
@[simp, grind =]
theorem isUniformNormCoercive_iff {F : ℕ → E → EReal} :
    IsUniformNormCoercive F ↔ ∀ t : ℝ, ∃ R : ℝ, ∀ n x, F n x ≤ t → ‖x‖ ≤ R := Iff.rfl

/-- Uniform norm-coercivity passes to arbitrary reindexings `σ : ℕ → ℕ`. -/
theorem IsUniformNormCoercive.comp {F : ℕ → E → EReal} (hF : IsUniformNormCoercive F)
    (σ : ℕ → ℕ) : IsUniformNormCoercive (fun k ↦ F (σ k)) :=
  fun t ↦ (hF t).imp fun _ hR k x hx ↦ hR (σ k) x hx

/-- Pointwise dominance preserves uniform norm-coercivity. -/
theorem IsUniformNormCoercive.mono {F G : ℕ → E → EReal} (hF : IsUniformNormCoercive F)
    (hle : ∀ n x, F n x ≤ G n x) : IsUniformNormCoercive G :=
  fun t ↦ (hF t).imp fun _ hR n x hx ↦ hR n x ((hle n x).trans hx)

/-- Each member `F n` of a uniformly norm-coercive sequence is norm-coercive. -/
theorem IsUniformNormCoercive.isNormCoercive {F : ℕ → E → EReal}
    (hF : IsUniformNormCoercive F) (n : ℕ) : IsNormCoercive (F n) :=
  isNormCoercive_iff.2 fun t ↦
    let ⟨R, hR⟩ := hF t; isBounded_iff_forall_norm_le.2 ⟨R, fun x hx ↦ hR n x hx⟩

/-- A constant sequence `fun _ ↦ f` is uniformly norm-coercive if and only if `f` is
norm-coercive. -/
theorem isUniformNormCoercive_const_iff {f : E → EReal} :
    IsUniformNormCoercive (fun _ : ℕ ↦ f) ↔ IsNormCoercive f :=
  ⟨fun h ↦ h.isNormCoercive 0, fun hf t ↦
    let ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 (isNormCoercive_iff.1 hf t)
    ⟨R, fun _ x hx ↦ hR x hx⟩⟩

/-- Uniform linear or superlinear norm growth `F n x ≥ α * ‖x‖ ^ p - β` (`α > 0`, `p ≥ 1`) implies
uniform norm-coercivity. -/
theorem isUniformNormCoercive_of_rpow_norm_le {F : ℕ → E → EReal} {α β p : ℝ}
    (hα : 0 < α) (hp : 1 ≤ p)
    (hgrowth : ∀ n x, ((α * ‖x‖ ^ p - β : ℝ) : EReal) ≤ F n x) : IsUniformNormCoercive F :=
  (isUniformNormCoercive_const_iff.2
    (isNormCoercive_of_rpow_norm_le hα hp fun _ : E ↦ le_rfl)).mono hgrowth

end UniformNormCoercivity

/-! ### Structural properties, convexity stability, and finite- vs infinite-dimensional behavior -/

section BasicProperties

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Mosco convergence implies norm `Γ`-convergence.** Since norm convergence implies weak
convergence, every Mosco-convergent sequence `Γ`-converges in the norm topology. -/
theorem TendstoMosco.tendstoGamma {F : ℕ → E → EReal} {f : E → EReal} (h : TendstoMosco F f) :
    TendstoGamma F f :=
  ⟨fun x _ hu ↦ h.le_liminf (((toWeakSpaceCLM ℝ E).continuous.tendsto x).comp hu),
    h.exists_tendsto_limsup_le⟩

/-- Every Mosco limit on a real seminormed space is norm-lower-semicontinuous. -/
theorem TendstoMosco.lowerSemicontinuous {F : ℕ → E → EReal} {f : E → EReal}
    (h : TendstoMosco F f) : LowerSemicontinuous f :=
  h.tendstoGamma.lowerSemicontinuous

/-- Mosco convergence is preserved under composition with any index map `σ : ℕ → ℕ` tending to
infinity. -/
theorem TendstoMosco.comp {F : ℕ → E → EReal} {f : E → EReal} (h : TendstoMosco F f)
    {σ : ℕ → ℕ} (hσ : Tendsto σ atTop atTop) : TendstoMosco (fun k ↦ F (σ k)) f := by
  refine ⟨fun x u hu ↦ ?_, fun x ↦ ?_⟩
  · have key {ψ : ℕ → ℕ} (hψ : StrictMono ψ) {v : ℕ → E}
        (hv : Tendsto (fun j ↦ toWeakSpace ℝ E (v j)) atTop (𝓝 (toWeakSpace ℝ E x))) :
        f x ≤ liminf (fun j ↦ F (ψ j) (v j)) atTop := by
      have hw : Tendsto (fun n ↦ toWeakSpace ℝ E (Function.extend ψ v (fun _ ↦ x) n))
          atTop (𝓝 (toWeakSpace ℝ E x)) := tendsto_def.2 fun U hU ↦ by
        obtain ⟨J, hJ⟩ := eventually_atTop.1 (hv.eventually_mem hU)
        filter_upwards [eventually_ge_atTop (ψ J)] with n hn
        by_cases hn' : ∃ j, ψ j = n
        · obtain ⟨j, rfl⟩ := hn'
          rw [mem_preimage, hψ.injective.extend_apply]
          exact hJ j (hψ.le_iff_le.1 hn)
        · rw [mem_preimage, Function.extend_apply' _ _ _ hn']
          exact mem_of_mem_nhds hU
      simpa only [Function.comp_def, hψ.injective.extend_apply] using
        (h.le_liminf hw).trans (hψ.tendsto_atTop.liminf_le_liminf_comp
          (u := fun n ↦ F n (Function.extend ψ v (fun _ ↦ x) n)))
    by_contra! hlt
    obtain ⟨c, hlc, hcf⟩ := exists_between hlt
    obtain ⟨ψ₁, hψ₁, hψ₁c⟩ :=
      extraction_of_frequently_atTop (frequently_lt_of_liminf_lt (by isBoundedDefault) hlc)
    obtain ⟨ψ₂, hψ₂, hσψ⟩ := strictMono_subseq_of_tendsto_atTop (hσ.comp hψ₁.tendsto_atTop)
    refine hcf.not_ge ((key hσψ (hu.comp (hψ₁.comp hψ₂).tendsto_atTop)).trans ?_)
    exact (liminf_le_liminf (Eventually.of_forall fun j ↦ (hψ₁c (ψ₂ j)).le)).trans_eq
      (liminf_const c)
  · obtain ⟨u, hu, hle⟩ := h.exists_tendsto_limsup_le x
    exact ⟨u ∘ σ, hu.comp hσ, (hσ.limsup_comp_le_limsup (u := fun n ↦ F n (u n))).trans hle⟩

/-- **Dual perturbation stability of Mosco convergence.** If `F_n →^M f` and `ℓ_n → ℓ₀` in
operator norm in `StrongDual ℝ E`, then `F_n + ℓ_n →^M f + ℓ₀`. -/
theorem TendstoMosco.add_strongDual {F : ℕ → E → EReal} {f : E → EReal} (h : TendstoMosco F f)
    {ℓ : ℕ → StrongDual ℝ E} {ℓ₀ : StrongDual ℝ E} (hℓ : Tendsto ℓ atTop (𝓝 ℓ₀)) :
    TendstoMosco (fun n x ↦ F n x + (ℓ n x : EReal)) (fun x ↦ f x + (ℓ₀ x : EReal)) := by
  have hpair {x : E} {u : ℕ → E}
      (hu : Tendsto (fun n ↦ toWeakSpace ℝ E (u n)) atTop (𝓝 (toWeakSpace ℝ E x))) :
      Tendsto (fun n ↦ ((ℓ n (u n) : ℝ) : EReal)) atTop (𝓝 ((ℓ₀ x : ℝ) : EReal)) := by
    refine EReal.tendsto_coe.2 <| tendsto_iff_norm_sub_tendsto_zero.2 ?_
    obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.1 hu.isBounded_range_of_toWeakSpace
    set B := max M 0
    have hB : 0 ≤ B := le_max_right M 0
    have hdiff_zero : Tendsto (fun n ↦ ‖ℓ n - ℓ₀‖ * B + ‖ℓ₀ (u n) - ℓ₀ x‖) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n ↦ ‖ℓ n - ℓ₀‖ * B) atTop (𝓝 0) := by
        simpa using (tendsto_iff_norm_sub_tendsto_zero.1 hℓ).mul_const B
      have h2 : Tendsto (fun n ↦ ‖ℓ₀ (u n) - ℓ₀ x‖) atTop (𝓝 0) :=
        tendsto_iff_norm_sub_tendsto_zero.1
          (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.1 hu ℓ₀)
      simpa using h1.add h2
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hdiff_zero
    have hun : ‖u n‖ ≤ B := (hM (u n) (mem_range_self n)).trans (le_max_left M 0)
    calc ‖ℓ n (u n) - ℓ₀ x‖ = ‖(ℓ n - ℓ₀) (u n) + (ℓ₀ (u n) - ℓ₀ x)‖ := by
          rw [sub_apply, sub_add_sub_cancel]
      _ ≤ ‖(ℓ n - ℓ₀) (u n)‖ + ‖ℓ₀ (u n) - ℓ₀ x‖ := norm_add_le _ _
      _ ≤ ‖ℓ n - ℓ₀‖ * ‖u n‖ + ‖ℓ₀ (u n) - ℓ₀ x‖ :=
          add_le_add ((ℓ n - ℓ₀).le_opNorm (u n)) le_rfl
      _ ≤ ‖ℓ n - ℓ₀‖ * B + ‖ℓ₀ (u n) - ℓ₀ x‖ :=
          add_le_add (mul_le_mul_of_nonneg_left hun (norm_nonneg _)) le_rfl
  refine ⟨fun x u hu ↦ ?_, fun x ↦ ?_⟩
  · calc f x + (ℓ₀ x : EReal)
        ≤ liminf (fun n ↦ F n (u n)) atTop + liminf (fun n ↦ (ℓ n (u n) : EReal)) atTop := by
          rw [(hpair hu).liminf_eq]; exact add_le_add (h.le_liminf hu) le_rfl
      _ ≤ liminf (fun n ↦ F n (u n) + (ℓ n (u n) : EReal)) atTop := EReal.le_liminf_add
  · obtain ⟨u, hu, hle⟩ := h.exists_tendsto_limsup_le x
    have hu_weak := ((toWeakSpaceCLM ℝ E).continuous.tendsto x).comp hu
    have hlim := hpair hu_weak
    refine ⟨u, hu, ?_⟩
    calc limsup (fun n ↦ F n (u n) + (ℓ n (u n) : EReal)) atTop
        ≤ limsup (fun n ↦ F n (u n)) atTop + limsup (fun n ↦ (ℓ n (u n) : EReal)) atTop :=
          EReal.limsup_add_le (.inr (by rw [hlim.limsup_eq]; exact EReal.coe_ne_top _))
            (.inr (by rw [hlim.limsup_eq]; exact EReal.coe_ne_bot _))
      _ ≤ f x + (ℓ₀ x : EReal) := by rw [hlim.limsup_eq]; exact add_le_add hle le_rfl

/-- The constant sequence `fun _ ↦ f` Mosco-converges to `f` if and only if `f` is sequentially
weakly lower semicontinuous on `WeakSpace ℝ E`. -/
theorem tendstoMosco_const_iff {f : E → EReal} :
    TendstoMosco (fun _ : ℕ ↦ f) f ↔
      SeqLowerSemicontinuous (fun w : WeakSpace ℝ E ↦ f ((toWeakSpace ℝ E).symm w)) :=
  ⟨fun h ↦ seqLowerSemicontinuous_iff_le_liminf.2 fun w v hv ↦ by
    have hv' : Tendsto (fun n ↦ toWeakSpace ℝ E ((toWeakSpace ℝ E).symm (v n))) atTop
        (𝓝 (toWeakSpace ℝ E ((toWeakSpace ℝ E).symm w))) := by
      simpa only [LinearEquiv.apply_symm_apply] using hv
    exact h.le_liminf hv',
  fun hf ↦ ⟨fun x u hu ↦ by
    simpa only [Function.comp_def, LinearEquiv.symm_apply_apply] using
      seqLowerSemicontinuous_iff_le_liminf.1 hf (toWeakSpace ℝ E x) hu,
    fun x ↦ ⟨fun _ ↦ x, tendsto_const_nhds, by simp⟩⟩⟩

/-- **Convexity stability under norm `Γ`-convergence.** If each `F n` has convex real epigraph and
`F` `Γ`-converges in norm to `f`, then `f` also has convex real epigraph. -/
theorem TendstoGamma.convex_epigraph {F : ℕ → E → EReal} {f : E → EReal} (h : TendstoGamma F f)
    (hconv : ∀ n, Convex ℝ {p : E × ℝ | F n p.1 ≤ p.2}) :
    Convex ℝ {p : E × ℝ | f p.1 ≤ p.2} := by
  rintro ⟨x, r⟩ hxr ⟨y, s⟩ hys a b ha hb hab
  simp only [mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hxr hys ⊢
  obtain ⟨u, hu_lim, hu_sup⟩ := h.exists_tendsto_limsup_le x
  obtain ⟨v, hv_lim, hv_sup⟩ := h.exists_tendsto_limsup_le y
  have hcomb_lim : Tendsto (fun n ↦ a • u n + b • v n) atTop (𝓝 (a • x + b • y)) :=
    (hu_lim.const_smul a).add (hv_lim.const_smul b)
  suffices ∀ ε : ℝ, 0 < ε → f (a • x + b • y) ≤ ((a * r + b * s + ε : ℝ) : EReal) by
    by_contra! hgt
    obtain ⟨t, hrt, htf⟩ := EReal.lt_iff_exists_real_btwn.1 hgt
    have hε : 0 < t - (a * r + b * s) := sub_pos.2 (EReal.coe_lt_coe_iff.1 hrt)
    have hle := this (t - (a * r + b * s)) hε
    rw [add_sub_cancel] at hle
    exact htf.not_ge hle
  intro ε hε
  have hev_u : ∀ᶠ n in atTop, F n (u n) < ((r + ε : ℝ) : EReal) :=
    eventually_lt_of_limsup_lt
      ((hu_sup.trans hxr).trans_lt (EReal.coe_lt_coe_iff.2 (lt_add_of_pos_right r hε)))
  have hev_v : ∀ᶠ n in atTop, F n (v n) < ((s + ε : ℝ) : EReal) :=
    eventually_lt_of_limsup_lt
      ((hv_sup.trans hys).trans_lt (EReal.coe_lt_coe_iff.2 (lt_add_of_pos_right s hε)))
  have hev_comb : ∀ᶠ n in atTop, F n (a • u n + b • v n) ≤ ((a * r + b * s + ε : ℝ) : EReal) :=
    (hev_u.and hev_v).mono fun n ⟨hun, hvn⟩ ↦ by
      have hmem := hconv n (x := (u n, r + ε)) (y := (v n, s + ε)) hun.le hvn.le ha hb hab
      have hlin : a * (r + ε) + b * (s + ε) = a * r + b * s + ε := by linear_combination ε * hab
      simpa only [mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, hlin] using hmem
  exact (h.le_liminf hcomb_lim).trans
    ((liminf_le_liminf hev_comb).trans_eq (liminf_const _))

/-- **Convexity stability under Mosco convergence.** If each `F n` has convex real epigraph and
`F_n →^M f`, then `f` has convex real epigraph. -/
theorem TendstoMosco.convex_epigraph {F : ℕ → E → EReal} {f : E → EReal} (h : TendstoMosco F f)
    (hconv : ∀ n, Convex ℝ {p : E × ℝ | F n p.1 ≤ p.2}) :
    Convex ℝ {p : E × ℝ | f p.1 ≤ p.2} :=
  h.tendstoGamma.convex_epigraph hconv

/-- If each `F n` has convex real epigraph and `F_n →^M f`, then `f` is both weakly lower
semicontinuous and sequentially weakly lower semicontinuous on `WeakSpace ℝ E`. -/
theorem TendstoMosco.seqLowerSemicontinuous_toWeakSpace_of_convex_epigraph
    {F : ℕ → E → EReal} {f : E → EReal} (h : TendstoMosco F f)
    (hconv : ∀ n, Convex ℝ {p : E × ℝ | F n p.1 ≤ p.2}) :
    LowerSemicontinuous (fun w : WeakSpace ℝ E ↦ f ((toWeakSpace ℝ E).symm w)) ∧
      SeqLowerSemicontinuous (fun w : WeakSpace ℝ E ↦ f ((toWeakSpace ℝ E).symm w)) :=
  ⟨(lowerSemicontinuous_iff_weakSpace_of_convex_epigraph (h.convex_epigraph hconv)).1
    h.lowerSemicontinuous,
    h.lowerSemicontinuous.seqLowerSemicontinuous_toWeakSpace_of_convex_epigraph
      (h.convex_epigraph hconv)⟩

end BasicProperties

section FiniteAndInfiniteDim

/-- In a finite-dimensional real normed space, weak sequential convergence and norm convergence
coincide. -/
theorem tendsto_toWeakSpace_iff_tendsto_of_finiteDimensional
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {u : ℕ → E} {x : E} :
    Tendsto (fun n ↦ toWeakSpace ℝ E (u n)) atTop (𝓝 (toWeakSpace ℝ E x)) ↔
      Tendsto u atTop (𝓝 x) := by
  refine ⟨fun hu ↦ ?_, fun hu ↦ ((toWeakSpaceCLM ℝ E).continuous.tendsto x).comp hu⟩
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 hu.isBounded_range_of_toWeakSpace
  exact TauCeti.tendsto_of_tendsto_toWeakSpace_of_isCompact (isCompact_closedBall 0 R)
    (Eventually.of_forall fun n ↦ mem_closedBall_zero_iff.2 (hR (u n) (mem_range_self n))) hu

/-- **Finite-dimensional equivalence of Mosco and norm `Γ`-convergence.** When `E` is
finite-dimensional over `ℝ`, `TendstoMosco F f` holds if and only if `TendstoGamma F f` holds. -/
theorem tendstoMosco_iff_tendstoGamma
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {F : ℕ → E → EReal} {f : E → EReal} :
    TendstoMosco F f ↔ TendstoGamma F f :=
  ⟨TendstoMosco.tendstoGamma, fun h ↦
    ⟨fun _ _ hu ↦ h.le_liminf (tendsto_toWeakSpace_iff_tendsto_of_finiteDimensional.1 hu),
      h.exists_tendsto_limsup_le⟩⟩

/-- **Infinite-dimensional separation between norm `Γ`-convergence and Mosco convergence
(pointwise specification).** On `ℓ²(ℕ) = lp (fun _ : ℕ ↦ ℝ) 2`, any sequence of extended-real
functionals `F` satisfying `F n (lp.single 2 n 1) = -1` for all `n` and `F n x = 0` for all
`x ≠ lp.single 2 n 1` `Γ`-converges in the norm topology to `0` (`TendstoGamma F 0`) and does not
Mosco-converge to `0` (`¬ TendstoMosco F 0`). -/
theorem tendstoGamma_and_not_tendstoMosco_of_apply_lp_single_two
    {F : ℕ → lp (fun _ : ℕ ↦ ℝ) 2 → EReal}
    (h_diag : ∀ n, F n (lp.single 2 n (1 : ℝ)) = -1)
    (h_off : ∀ n x, x ≠ lp.single 2 n (1 : ℝ) → F n x = 0) :
    TendstoGamma F 0 ∧ ¬ TendstoMosco F 0 := by
  let e : ℕ → lp (fun _ : ℕ ↦ ℝ) 2 := fun n ↦ lp.single 2 n (1 : ℝ)
  have he_dist {m n : ℕ} (hmn : m ≠ n) : 1 ≤ ‖e m - e n‖ := by
    have hval : (e m - e n : lp (fun _ : ℕ ↦ ℝ) 2) m = 1 := by
      simp [e, Pi.single_eq_same, Pi.single_eq_of_ne hmn]
    simpa [hval] using lp.norm_apply_le_norm (p := 2) two_ne_zero (e m - e n) m
  have hev_zero {x : lp (fun _ : ℕ ↦ ℝ) 2} {u : ℕ → lp (fun _ : ℕ ↦ ℝ) 2}
      (hu : Tendsto u atTop (𝓝 x)) : ∀ᶠ n in atTop, F n (u n) = 0 := by
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hu.cauchySeq (1 / 2) (by norm_num)
    by_cases hex : ∃ m ≥ N, u m = e m
    · obtain ⟨m, hmN, hum⟩ := hex
      filter_upwards [eventually_gt_atTop m] with n hmn
      refine h_off n (u n) fun hun ↦ ?_
      have hlt := hN m hmN n (hmN.trans hmn.le)
      rw [dist_eq_norm, hum, hun] at hlt
      linarith [he_dist hmn.ne]
    · push Not at hex
      filter_upwards [eventually_ge_atTop N] with n hn
      exact h_off n (u n) (hex n hn)
  refine ⟨⟨fun x u hu ↦ ?_, fun x ↦ ⟨fun _ ↦ x, tendsto_const_nhds, ?_⟩⟩, fun hM ↦ ?_⟩
  · exact (liminf_const (0 : EReal)).symm.trans_le
      (Filter.liminf_congr (hev_zero hu)).symm.le
  · exact (Filter.limsup_congr (hev_zero tendsto_const_nhds)).trans_le (by simp)
  · have hle : (0 : EReal) ≤ liminf (fun n ↦ F n (e n)) atTop :=
      hM.le_liminf tendsto_toWeakSpace_lp_single_two
    have hF_e (n : ℕ) : F n (e n) = ((-1 : ℝ) : EReal) := by simpa [e] using h_diag n
    simp only [hF_e, liminf_const] at hle
    exact not_lt_of_ge hle (EReal.coe_lt_coe_iff.2 (by norm_num : (-1 : ℝ) < 0))

/-- **Infinite-dimensional separation between norm `Γ`-convergence and Mosco convergence
(explicit indicator sequence).** On `ℓ²(ℕ) = lp (fun _ : ℕ ↦ ℝ) 2`, the explicit sequence
`fun n ↦ Set.indicator {lp.single 2 n (1 : ℝ)} (fun _ ↦ (-1 : EReal))` (taking the value `-1` at
`lp.single 2 n 1` and `0` elsewhere) `Γ`-converges in the norm topology to `0` and does not
Mosco-converge to `0`. -/
theorem tendstoGamma_and_not_tendstoMosco_indicator_lp_single_two :
    TendstoGamma (fun n : ℕ ↦ Set.indicator {lp.single 2 n (1 : ℝ)} (fun _ ↦ (-1 : EReal))) 0 ∧
      ¬ TendstoMosco
        (fun n : ℕ ↦ Set.indicator {lp.single 2 n (1 : ℝ)} (fun _ ↦ (-1 : EReal))) 0 :=
  tendstoGamma_and_not_tendstoMosco_of_apply_lp_single_two
    (fun _ ↦ Set.indicator_of_mem rfl _) (fun _ _ hx ↦ Set.indicator_of_notMem hx _)

/-- **Existential infinite-dimensional separation witness on `ℓ²(ℕ)`.** On
`ℓ²(ℕ) = lp (fun _ : ℕ ↦ ℝ) 2`, there exists a sequence of extended-real functionals `F`
satisfying `F n (lp.single 2 n 1) = -1` for all `n` and `F n x = 0` for all
`x ≠ lp.single 2 n 1` such that `TendstoGamma F 0` holds in the norm topology while
`¬ TendstoMosco F 0`. -/
theorem tendstoGamma_and_not_tendstoMosco_lp_two :
    ∃ F : ℕ → lp (fun _ : ℕ ↦ ℝ) 2 → EReal,
      (∀ n, F n (lp.single 2 n (1 : ℝ)) = -1) ∧
        (∀ n x, x ≠ lp.single 2 n (1 : ℝ) → F n x = 0) ∧
        TendstoGamma F 0 ∧ ¬ TendstoMosco F 0 :=
  ⟨_, fun _ ↦ indicator_of_mem rfl _, fun _ _ hx ↦ indicator_of_notMem hx _,
    tendstoGamma_and_not_tendstoMosco_indicator_lp_single_two⟩

end FiniteAndInfiniteDim

/-! ### Fundamental variational theorem for Mosco convergence on reflexive spaces -/

section FundamentalTheorem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Fundamental variational theorem for Mosco convergence (part i, weak cluster points).**
If `F_n →^M f`, each `u n` globally minimizes `F n`, and `u (σ k) ⇀ x₀` along `σ k → ∞`, then
`x₀` globally minimizes `f`. -/
theorem TendstoMosco.isMinOn_of_tendsto_toWeakSpace {F : ℕ → E → EReal} {f : E → EReal}
    (hM : TendstoMosco F f) {u : ℕ → E} (hu : ∀ n, IsMinOn (F n) univ (u n))
    {σ : ℕ → ℕ} (hσ : Tendsto σ atTop atTop) {x₀ : E}
    (hx₀ : Tendsto (fun k ↦ toWeakSpace ℝ E (u (σ k))) atTop (𝓝 (toWeakSpace ℝ E x₀))) :
    IsMinOn f univ x₀ := fun y _ ↦ by
  obtain ⟨v, -, hle⟩ := (hM.comp hσ).exists_tendsto_limsup_le y
  calc f x₀ ≤ liminf (fun k ↦ F (σ k) (u (σ k))) atTop := (hM.comp hσ).le_liminf hx₀
    _ ≤ liminf (fun k ↦ F (σ k) (v k)) atTop :=
        liminf_le_liminf (Eventually.of_forall fun k ↦ hu (σ k) (mem_univ (v k)))
    _ ≤ limsup (fun k ↦ F (σ k) (v k)) atTop := liminf_le_limsup
    _ ≤ f y := hle

/-- **Fundamental variational theorem for Mosco convergence (part ii, convergence of infima).**
On a reflexive real normed space `E`, if `F_n →^M f` and `F` is uniformly norm-coercive, then
`⨅ x, F n x → ⨅ x, f x`. -/
theorem TendstoMosco.tendsto_iInf (hE : Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    {F : ℕ → E → EReal} {f : E → EReal} (hM : TendstoMosco F f)
    (hcoerc : IsUniformNormCoercive F) :
    Tendsto (fun n ↦ ⨅ x, F n x) atTop (𝓝 (⨅ x, f x)) := by
  refine tendsto_of_le_liminf_of_limsup_le (le_of_forall_lt fun c hc ↦ ?_)
    hM.tendstoGamma.limsup_iInf_le
  by_contra! hlt
  obtain ⟨t, hlim_t, htc⟩ := EReal.lt_iff_exists_real_btwn.1 (lt_of_le_of_lt hlt hc)
  have hfreq : ∃ᶠ n in atTop, ∃ y : E, F n y < (t : EReal) :=
    (frequently_lt_of_liminf_lt (by isBoundedDefault) hlim_t).mono fun _ hn ↦ iInf_lt_iff.1 hn
  obtain ⟨φ, hφ, hφP⟩ := extraction_of_frequently_atTop hfreq
  choose w hw using hφP
  obtain ⟨R, hR⟩ := hcoerc t
  have hw_bdd : IsBounded (range w) :=
    isBounded_iff_forall_norm_le.2 ⟨R, fun _ ⟨k, hk⟩ ↦ hk ▸ hR (φ k) (w k) (hw k).le⟩
  obtain ⟨x₀, ψ, hψ, hx₀_weak⟩ := TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure
    (TauCeti.isCompact_closure_toWeakSpace_of_isBounded hE hw_bdd) (fun k ↦ mem_range_self k)
  have hfx₀ : f x₀ ≤ (t : EReal) :=
    ((hM.comp (hφ.comp hψ).tendsto_atTop).le_liminf hx₀_weak).trans
      ((liminf_le_liminf (Eventually.of_forall fun j ↦ (hw (ψ j)).le)).trans_eq (liminf_const _))
  exact htc.not_ge ((iInf_le f x₀).trans hfx₀)

/-- **Fundamental variational theorem for Mosco convergence (part ii, attainment of minimum).**
On a reflexive real normed space `E`, if `F_n →^M f` and `F` is uniformly norm-coercive, then
`f` attains its global infimum on `E`. -/
theorem TendstoMosco.exists_isMinOn (hE : Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    {F : ℕ → E → EReal} {f : E → EReal} (hM : TendstoMosco F f)
    (hcoerc : IsUniformNormCoercive F) :
    ∃ x₀ : E, IsMinOn f univ x₀ ∧ ⨅ x, f x = f x₀ := by
  set m : EReal := ⨅ x, f x
  rcases eq_or_ne m ⊤ with hm_top | hm_top
  · have hmin : IsMinOn f univ (0 : E) := fun y _ ↦
      le_top.trans (by simpa only [m, hm_top] using iInf_le f y)
    exact ⟨0, hmin, le_antisymm (iInf_le f 0) (le_iInf fun y ↦ hmin (mem_univ y))⟩
  · obtain ⟨c, hc_anti, hcm, hc_lim⟩ := exists_seq_strictAnti_tendsto' (lt_top_iff_ne_top.2 hm_top)
    have hev : ∀ k, ∀ᶠ n in atTop, ∃ y : E, F n y < c k := fun k ↦
      ((hM.tendsto_iInf hE hcoerc).eventually (gt_mem_nhds (hcm k).1)).mono
        fun _ hn ↦ iInf_lt_iff.1 hn
    obtain ⟨φ, hφ, hφP⟩ := extraction_forall_of_eventually hev
    choose y hy using hφP
    have hc0_top : c 0 ≠ ⊤ := (hcm 0).2.ne
    have hc0_bot : c 0 ≠ ⊥ := (hcm 0).1.ne_bot
    obtain ⟨R, hR⟩ := hcoerc (c 0).toReal
    have hy_bdd : IsBounded (range y) := isBounded_iff_forall_norm_le.2 ⟨R, fun _ ⟨k, hk⟩ ↦ by
      subst hk
      refine hR (φ k) (y k) ?_
      rw [EReal.coe_toReal hc0_top hc0_bot]
      exact (hy k).le.trans (hc_anti.antitone (Nat.zero_le k))⟩
    obtain ⟨x₀, ψ, hψ, hx₀_weak⟩ := TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure
      (TauCeti.isCompact_closure_toWeakSpace_of_isBounded hE hy_bdd) (fun k ↦ mem_range_self k)
    have hfx₀ : f x₀ ≤ m :=
      ((hM.comp (hφ.comp hψ).tendsto_atTop).le_liminf hx₀_weak).trans
        ((liminf_le_liminf (Eventually.of_forall fun j ↦ (hy (ψ j)).le)).trans_eq
          (hc_lim.comp hψ.tendsto_atTop).liminf_eq)
    have hmin : IsMinOn f univ x₀ := fun z _ ↦ hfx₀.trans (iInf_le f z)
    exact ⟨x₀, hmin, le_antisymm (iInf_le f x₀) hfx₀⟩

/-- **Fundamental variational theorem for Mosco convergence (part ii, Urysohn weak convergence).**
On a reflexive real normed space `E`, if `F_n →^M f`, `F` is uniformly norm-coercive, `x₀` is the
unique global minimizer of `f`, and `u n` globally minimizes `F n` for each `n`, then `u_n ⇀ x₀`. -/
theorem TendstoMosco.tendsto_toWeakSpace_of_unique_isMinOn
    (hE : Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    {F : ℕ → E → EReal} {f : E → EReal} (hM : TendstoMosco F f)
    (hcoerc : IsUniformNormCoercive F) {x₀ : E} (hmin : IsMinOn f univ x₀)
    (huniq : ∀ y, IsMinOn f univ y → y = x₀)
    {u : ℕ → E} (hu : ∀ n, IsMinOn (F n) univ (u n)) :
    Tendsto (fun n ↦ toWeakSpace ℝ E (u n)) atTop (𝓝 (toWeakSpace ℝ E x₀)) := by
  by_cases hsub : Subsingleton E
  · exact tendsto_const_nhds.congr fun n ↦ congrArg (toWeakSpace ℝ E) (hsub.elim x₀ (u n))
  · rw [not_subsingleton_iff_nontrivial] at hsub
    obtain ⟨z, hz⟩ := exists_ne x₀
    have hfx₀_lt_top : f x₀ < ⊤ := by
      by_contra! htop
      have hmin_z : IsMinOn f univ z := fun y _ ↦
        (le_top.trans (top_le_iff.1 htop).symm.le).trans (hmin (mem_univ y))
      exact hz (huniq z hmin_z)
    have hm_eq : (⨅ x, f x) = f x₀ :=
      le_antisymm (iInf_le f x₀) (le_iInf fun y ↦ hmin (mem_univ y))
    have hFu_eq (n : ℕ) : (⨅ x, F n x) = F n (u n) :=
      le_antisymm (iInf_le (F n) (u n)) (le_iInf fun y ↦ hu n (mem_univ y))
    obtain ⟨t, hft⟩ : ∃ t : ℝ, f x₀ < (t : EReal) := by
      induction hfx : f x₀ with
      | bot => exact ⟨0, EReal.bot_lt_coe 0⟩
      | coe r => exact ⟨r + 1, EReal.coe_lt_coe_iff.2 (lt_add_one r)⟩
      | top => exact False.elim (lt_irrefl ⊤ (hfx ▸ hfx₀_lt_top))
    have hlim_inf := hM.tendsto_iInf hE hcoerc
    simp only [hm_eq, hFu_eq] at hlim_inf
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hlim_inf.eventually (Iio_mem_nhds hft))
    obtain ⟨R, hR⟩ := hcoerc t
    have hu_bdd : IsBounded (range u) := by
      have htail : IsBounded (u '' {n : ℕ | N ≤ n}) :=
        isBounded_iff_forall_norm_le.2 ⟨R, fun _ ⟨n, hn, h⟩ ↦ h ▸ hR n (u n) (hN n hn).le⟩
      exact (((finite_lt_nat N).image u).isBounded.union htail).subset fun _ ⟨n, hn⟩ ↦
        hn ▸ (lt_or_ge n N).imp (fun h ↦ ⟨n, h, rfl⟩) (fun h ↦ ⟨n, h, rfl⟩)
    refine tendsto_of_subseq_tendsto fun ν hν ↦ ?_
    obtain ⟨σ, -, hνσ⟩ := strictMono_subseq_of_tendsto_atTop hν
    obtain ⟨q, τ, hτ, hq_weak⟩ := TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure
      (TauCeti.isCompact_closure_toWeakSpace_of_isBounded hE hu_bdd)
        (fun k ↦ mem_range_self (ν (σ k)))
    have hq_min : IsMinOn f univ q :=
      hM.isMinOn_of_tendsto_toWeakSpace hu (hνσ.comp hτ).tendsto_atTop hq_weak
    exact ⟨fun j ↦ σ (τ j), huniq q hq_min ▸ hq_weak⟩

end FundamentalTheorem

/-! ### Mosco stability of Moreau–Yosida envelopes and strong convergence of proximal points -/

section MoreauYosidaStability

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma tendsto_moreauEnvelope_and_proximalMap_aux
    {F : ℕ → H → EReal} {f : H → EReal}
    (hF_prop : ∀ n, IsProper (F n)) (hf_prop : IsProper f)
    (hF_conv : ∀ n, Convex ℝ {p : H × ℝ | F n p.1 ≤ p.2})
    (hf_conv : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2})
    (hF_lsc : ∀ n, LowerSemicontinuous (F n)) (hf_lsc : LowerSemicontinuous f)
    (hM : TendstoMosco F f)
    (hminor : ∃ c₀ c₁ : ℝ, ∀ n y, ((-c₀ - c₁ * ‖y‖ : ℝ) : EReal) ≤ F n y)
    {τ : ℝ≥0} (hτ : 0 < τ) (x : H) :
    Tendsto (fun n ↦ moreauEnvelope (F n) τ x) atTop (𝓝 (moreauEnvelope f τ x)) ∧
      Tendsto (fun n ↦ proximalMap (F n) τ x) atTop (𝓝 (proximalMap f τ x)) := by
  have hτ' : (0 : ℝ) < τ := NNReal.coe_pos.2 hτ
  set p := proximalMap f τ x
  let pn : ℕ → H := fun n ↦ proximalMap (F n) τ x
  have hp_top : f p ≠ ⊤ := apply_proximalMap_ne_top hf_prop hf_conv hf_lsc hτ x
  obtain ⟨w, hw_lim, hw_sup⟩ := hM.exists_tendsto_limsup_le p
  obtain ⟨c₀, c₁, hc_min⟩ := hminor
  have hw_ereal : limsup (fun n ↦ F n (w n) + ((‖x - w n‖ ^ 2 / (2 * τ) : ℝ) : EReal)) atTop ≤
      ((moreauEnvelope f τ x : ℝ) : EReal) := by
    have hpen_lim : Tendsto (fun n ↦ ((‖x - w n‖ ^ 2 / (2 * (τ : ℝ)) : ℝ) : EReal)) atTop
        (𝓝 ((‖x - p‖ ^ 2 / (2 * (τ : ℝ)) : ℝ) : EReal)) :=
      (continuous_coe_real_ereal.tendsto _).comp
        ((((continuous_const.sub continuous_id).norm.pow 2).div_const _).continuousAt.tendsto.comp
          hw_lim)
    calc limsup (fun n ↦ F n (w n) + ((‖x - w n‖ ^ 2 / (2 * τ) : ℝ) : EReal)) atTop
        ≤ limsup (fun n ↦ F n (w n)) atTop +
          limsup (fun n ↦ ((‖x - w n‖ ^ 2 / (2 * (τ : ℝ)) : ℝ) : EReal)) atTop :=
          EReal.limsup_add_le (.inr (by rw [hpen_lim.limsup_eq]; exact EReal.coe_ne_top _))
            (.inr (by rw [hpen_lim.limsup_eq]; exact EReal.coe_ne_bot _))
      _ ≤ f p + ((‖x - p‖ ^ 2 / (2 * (τ : ℝ)) : ℝ) : EReal) := by
          rw [hpen_lim.limsup_eq]; exact add_le_add hw_sup le_rfl
      _ = ((moreauEnvelope f τ x : ℝ) : EReal) := by
          rw [moreauEnvelope_eq_toReal_add_div hf_prop hf_conv hf_lsc hτ x, EReal.coe_add,
            EReal.coe_toReal hp_top (hf_prop.ne_bot p)]
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 <| eventually_lt_of_limsup_lt <|
    hw_ereal.trans_lt (EReal.coe_lt_coe_iff.2 (lt_add_one (moreauEnvelope f τ x)))
  have hwn_top (n : ℕ) (hn : N₀ ≤ n) : F n (w n) ≠ ⊤ := fun ht ↦ by
    have h := hN₀ n hn; rw [ht, EReal.top_add_coe] at h; exact not_top_lt h
  have hpn_bdd : IsBounded (range pn) := by
    set C₁ := max c₁ 0
    have hC₁ : 0 ≤ C₁ := le_max_right c₁ 0
    set B := moreauEnvelope f τ x + 1 + c₀ + (τ : ℝ) * C₁ ^ 2 + C₁ * ‖x‖
    have htail (n : ℕ) (hn : N₀ ≤ n) :
        ‖pn n‖ ≤ ‖x‖ + Real.sqrt (max 0 (B * (4 * (τ : ℝ)))) := by
      have hwn := (hN₀ n hn).le
      rw [← EReal.coe_toReal (hwn_top n hn) ((hF_prop n).ne_bot _), ← EReal.coe_add,
        EReal.coe_le_coe_iff] at hwn
      have henv_le : moreauEnvelope (F n) τ x ≤ moreauEnvelope f τ x + 1 :=
        (moreauEnvelope_le_toReal_add_div (hF_prop n) (hF_conv n) (hF_lsc n) hτ x
          (hwn_top n hn)).trans hwn
      have hp_fin := apply_proximalMap_ne_top (hF_prop n) (hF_conv n) (hF_lsc n) hτ x
      have hminor_pn : -c₀ - c₁ * ‖pn n‖ ≤ (F n (pn n)).toReal := by
        have hm := hc_min n (pn n)
        rwa [← EReal.coe_toReal hp_fin ((hF_prop n).ne_bot _), EReal.coe_le_coe_iff] at hm
      have henv_eq := moreauEnvelope_eq_toReal_add_div (hF_prop n) (hF_conv n) (hF_lsc n) hτ x
      have hC₁_mul : c₁ * ‖pn n‖ ≤ C₁ * ‖pn n‖ :=
        mul_le_mul_of_nonneg_right (le_max_left c₁ 0) (norm_nonneg _)
      have htri_pn : ‖pn n‖ ≤ ‖x‖ + ‖x - pn n‖ := by
        calc ‖pn n‖ = ‖x - (x - pn n)‖ := by rw [sub_sub_cancel]
          _ ≤ ‖x‖ + ‖x - pn n‖ := norm_sub_le x (x - pn n)
      have hC₁_tri : C₁ * ‖pn n‖ ≤ C₁ * ‖x‖ + C₁ * ‖x - pn n‖ := by
        linarith [mul_le_mul_of_nonneg_left htri_pn hC₁]
      have hyoung : C₁ * ‖x - pn n‖ ≤ ‖x - pn n‖ ^ 2 / (4 * (τ : ℝ)) + (τ : ℝ) * C₁ ^ 2 := by
        rw [div_add' _ _ _ (by positivity : (4 * (τ : ℝ)) ≠ 0),
          le_div_iff₀ (by positivity : (0 : ℝ) < 4 * τ)]
        nlinarith [sq_nonneg (‖x - pn n‖ - 2 * (τ : ℝ) * C₁)]
      have hquarter : ‖x - pn n‖ ^ 2 / (4 * (τ : ℝ)) ≤ B := by
        have hhalf : ‖x - pn n‖ ^ 2 / (2 * (τ : ℝ)) - ‖x - pn n‖ ^ 2 / (4 * (τ : ℝ)) =
            ‖x - pn n‖ ^ 2 / (4 * (τ : ℝ)) := by ring
        dsimp only [B, pn] at *; linarith
      have hsq_le : ‖x - pn n‖ ^ 2 ≤ max 0 (B * (4 * (τ : ℝ))) :=
        ((div_le_iff₀ (by positivity : (0 : ℝ) < 4 * τ)).1 hquarter).trans (le_max_right _ _)
      have hdx : ‖x - pn n‖ ≤ Real.sqrt (max 0 (B * (4 * (τ : ℝ)))) := by
        rw [← Real.sqrt_sq (norm_nonneg (x - pn n))]; exact Real.sqrt_le_sqrt hsq_le
      linarith
    have htail_set : IsBounded (pn '' {n : ℕ | N₀ ≤ n}) :=
      isBounded_iff_forall_norm_le.2
        ⟨‖x‖ + Real.sqrt (max 0 (B * (4 * (τ : ℝ)))), fun _ ⟨n, hn, h⟩ ↦ h ▸ htail n hn⟩
    exact (((finite_lt_nat N₀).image pn).isBounded.union htail_set).subset fun _ ⟨n, hn⟩ ↦
      hn ▸ (lt_or_ge n N₀).imp (fun h ↦ ⟨n, h, rfl⟩) (fun h ↦ ⟨n, h, rfl⟩)
  have henv_ereal : Tendsto (fun n ↦ ((moreauEnvelope (F n) τ x : ℝ) : EReal)) atTop
      (𝓝 ((moreauEnvelope f τ x : ℝ) : EReal)) := by
    refine tendsto_of_le_liminf_of_limsup_le ?_ ?_
    · by_contra! hlt
      obtain ⟨c, hlim_lt, hcf⟩ := exists_between hlt
      obtain ⟨φ, hφ_mono, hφc⟩ :=
        extraction_of_frequently_atTop (frequently_lt_of_liminf_lt (by isBoundedDefault) hlim_lt)
      have hrefl : Surjective (NormedSpace.inclusionInDoubleDual ℝ H) :=
        surjective_inclusionInDoubleDual_of_innerProductSpace
      obtain ⟨q, ψ, hψ_mono, hq_weak⟩ := TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure
        (TauCeti.isCompact_closure_toWeakSpace_of_isBounded hrefl hpn_bdd)
          (fun k ↦ mem_range_self (φ k))
      have hsub_weak : Tendsto (fun j ↦ toWeakSpace ℝ H (x - pn (φ (ψ j)))) atTop
          (𝓝 (toWeakSpace ℝ H (x - q))) := by
        have h1 : Tendsto (fun _ : ℕ ↦ (toWeakSpaceCLM ℝ H) x) atTop (𝓝 ((toWeakSpaceCLM ℝ H) x)) :=
          tendsto_const_nhds
        simpa only [toWeakSpaceCLM_apply, map_sub] using h1.sub hq_weak
      have hpen_liminf : ((‖x - q‖ ^ 2 / (2 * (τ : ℝ)) : ℝ) : EReal) ≤
          liminf (fun j ↦ ((‖x - pn (φ (ψ j))‖ ^ 2 / (2 * (τ : ℝ)) : ℝ) : EReal)) atTop := by
        have hlsc_sq : LowerSemicontinuous
            (fun w : WeakSpace ℝ H ↦ ‖(toWeakSpace ℝ H).symm w‖ ^ (2 : ℝ)) :=
          TauCeti.lowerSemicontinuous_norm_rpow_comp_toWeakSpace_symm zero_le_two
        have h1 := (seqLowerSemicontinuousAt_real_iff_le_liminf_ereal.1
          (hlsc_sq.seqLowerSemicontinuous.seqLowerSemicontinuousAt (toWeakSpace ℝ H (x - q))))
          hsub_weak
        simp only [LinearEquiv.symm_apply_apply, Real.rpow_two] at h1
        have hc_div : (0 : ℝ) ≤ (2 * (τ : ℝ))⁻¹ := by positivity
        have hmul := mul_le_mul_of_nonneg_left h1 (EReal.coe_nonneg.2 hc_div)
        rw [← EReal.liminf_const_mul_of_nonneg_of_ne_top (EReal.coe_nonneg.2 hc_div)
          (EReal.coe_ne_top _)] at hmul
        simpa only [← EReal.coe_mul, inv_mul_eq_div] using hmul
      have hF_liminf : f q ≤ liminf (fun j ↦ F (φ (ψ j)) (pn (φ (ψ j)))) atTop :=
        (hM.comp (hφ_mono.comp hψ_mono).tendsto_atTop).le_liminf hq_weak
      have hsum_le : ((moreauEnvelope f τ x : ℝ) : EReal) ≤
          liminf (fun j ↦ ((moreauEnvelope (F (φ (ψ j))) τ x : ℝ) : EReal)) atTop := by
        calc ((moreauEnvelope f τ x : ℝ) : EReal)
            = moreauYosida f τ x := coe_moreauEnvelope_eq_moreauYosida hf_prop hf_conv hf_lsc hτ x
          _ ≤ f q + ((‖x - q‖ ^ 2 / (2 * (τ : ℝ)) : ℝ) : EReal) := by
              simpa only [coe_edist_sq_div_eq_coe_dist_sq_div hτ, dist_eq_norm] using
                moreauYosida_le f τ (edist_ne_top x q)
          _ ≤ liminf (fun j ↦ F (φ (ψ j)) (pn (φ (ψ j)))) atTop +
              liminf (fun j ↦ ((‖x - pn (φ (ψ j))‖ ^ 2 / (2 * (τ : ℝ)) : ℝ) : EReal)) atTop :=
              add_le_add hF_liminf hpen_liminf
          _ ≤ liminf (fun j ↦ F (φ (ψ j)) (pn (φ (ψ j))) +
              ((‖x - pn (φ (ψ j))‖ ^ 2 / (2 * (τ : ℝ)) : ℝ) : EReal)) atTop :=
              EReal.le_liminf_add
          _ = liminf (fun j ↦ ((moreauEnvelope (F (φ (ψ j))) τ x : ℝ) : EReal)) atTop := by
              refine Filter.liminf_congr (Eventually.of_forall fun j ↦ ?_)
              have hpj := apply_proximalMap_ne_top
                (hF_prop (φ (ψ j))) (hF_conv (φ (ψ j))) (hF_lsc (φ (ψ j))) hτ x
              rw [moreauEnvelope_eq_toReal_add_div
                (hF_prop (φ (ψ j))) (hF_conv (φ (ψ j))) (hF_lsc (φ (ψ j))) hτ x,
                EReal.coe_add, EReal.coe_toReal hpj ((hF_prop (φ (ψ j))).ne_bot _)]
      have hsub_le : liminf (fun j ↦ ((moreauEnvelope (F (φ (ψ j))) τ x : ℝ) : EReal)) atTop ≤ c :=
        (liminf_le_liminf (Eventually.of_forall fun j ↦ (hφc (ψ j)).le)).trans_eq (liminf_const c)
      exact hcf.not_ge (hsum_le.trans hsub_le)
    · refine (limsup_le_limsup (Eventually.of_forall fun n ↦ ?_)).trans hw_ereal
      rw [coe_moreauEnvelope_eq_moreauYosida (hF_prop n) (hF_conv n) (hF_lsc n) hτ x]
      simpa only [coe_edist_sq_div_eq_coe_dist_sq_div hτ, dist_eq_norm] using
        moreauYosida_le (F n) τ (edist_ne_top x (w n))
  have henv_real : Tendsto (fun n ↦ moreauEnvelope (F n) τ x) atTop (𝓝 (moreauEnvelope f τ x)) :=
    EReal.tendsto_coe.1 henv_ereal
  have hwp_zero : Tendsto (fun n ↦ ‖w n - pn n‖) atTop (𝓝 0) := by
    have hsq_zero : Tendsto (fun n ↦ ((‖w n - pn n‖ ^ 2 / (2 * (τ : ℝ)) : ℝ) : EReal))
        atTop (𝓝 (0 : EReal)) := by
      refine tendsto_of_le_liminf_of_limsup_le ?_ ?_
      · exact (liminf_const (0 : EReal)).symm.trans_le
          (liminf_le_liminf (Eventually.of_forall fun n ↦ EReal.coe_nonneg.2 (by positivity)))
      · let negEnv : ℕ → EReal := fun n ↦ ((-moreauEnvelope (F n) τ x : ℝ) : EReal)
        have hneg_lim : Tendsto negEnv atTop (𝓝 ((-moreauEnvelope f τ x : ℝ) : EReal)) :=
          EReal.tendsto_coe.2 henv_real.neg
        have hev_ineq : ∀ᶠ n in atTop,
            ((‖w n - pn n‖ ^ 2 / (2 * (τ : ℝ)) : ℝ) : EReal) ≤
              (F n (w n) + ((‖x - w n‖ ^ 2 / (2 * (τ : ℝ)) : ℝ) : EReal)) + negEnv n := by
          filter_upwards [eventually_ge_atTop N₀] with n hn
          have hsm := moreauEnvelope_add_div_le_toReal_add_div
            (hF_prop n) (hF_conv n) (hF_lsc n) hτ x (hwn_top n hn)
          dsimp only [negEnv, pn]
          rw [← EReal.coe_toReal (hwn_top n hn) ((hF_prop n).ne_bot _), ← EReal.coe_add,
            ← EReal.coe_add, EReal.coe_le_coe_iff]
          linarith
        calc limsup (fun n ↦ ((‖w n - pn n‖ ^ 2 / (2 * (τ : ℝ)) : ℝ) : EReal)) atTop
            ≤ limsup (fun n ↦ (F n (w n) + ((‖x - w n‖ ^ 2 / (2 * (τ : ℝ)) : ℝ) : EReal)) +
                negEnv n) atTop := limsup_le_limsup hev_ineq
          _ ≤ limsup (fun n ↦ F n (w n) + ((‖x - w n‖ ^ 2 / (2 * (τ : ℝ)) : ℝ) : EReal)) atTop +
              limsup negEnv atTop :=
              EReal.limsup_add_le (.inr (by rw [hneg_lim.limsup_eq]; exact EReal.coe_ne_top _))
                (.inr (by rw [hneg_lim.limsup_eq]; exact EReal.coe_ne_bot _))
          _ ≤ ((moreauEnvelope f τ x : ℝ) : EReal) + ((-moreauEnvelope f τ x : ℝ) : EReal) := by
              rw [hneg_lim.limsup_eq]; exact add_le_add hw_ereal le_rfl
          _ = 0 := by rw [← EReal.coe_add, add_neg_cancel, EReal.coe_zero]
    have hdiv_real : Tendsto (fun n ↦ ‖w n - pn n‖ ^ 2 / (2 * (τ : ℝ))) atTop (𝓝 0) :=
      EReal.tendsto_coe.1 hsq_zero
    have hsq_real : Tendsto (fun n ↦ ‖w n - pn n‖ ^ 2) atTop (𝓝 0) := by
      simpa [div_mul_cancel₀ _ (by positivity : (2 * (τ : ℝ)) ≠ 0)] using
        hdiv_real.mul_const (2 * (τ : ℝ))
    simpa only [Real.sqrt_zero, Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using
      (Real.continuous_sqrt.tendsto 0).comp hsq_real
  have hpn_lim : Tendsto pn atTop (𝓝 p) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hw_zero : Tendsto (fun n ↦ ‖w n - p‖) atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.1 hw_lim
    have hsum0 : Tendsto (fun n ↦ ‖w n - pn n‖ + ‖w n - p‖) atTop (𝓝 0) := by
      simpa using hwp_zero.add hw_zero
    exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ by
      rw [norm_sub_rev (w n) (pn n)]; exact norm_sub_le_norm_sub_add_norm_sub (pn n) (w n) p) hsum0
  exact ⟨henv_real, hpn_lim⟩

/-- **Mosco stability of real Moreau–Yosida envelopes (part i).** On a real Hilbert space `H`, if
`F n` and `f` are proper, lower semicontinuous, and have convex real epigraphs, `F_n →^M f`, and
`F` admits a uniform affine radial minorant `-c₀ - c₁ ‖y‖ ≤ F n y`, then
`moreauEnvelope (F n) τ x → moreauEnvelope f τ x` in `ℝ` for every `0 < τ` and `x : H`. -/
theorem TendstoMosco.tendsto_moreauEnvelope
    {F : ℕ → H → EReal} {f : H → EReal} (hM : TendstoMosco F f)
    (hF_prop : ∀ n, IsProper (F n)) (hf_prop : IsProper f)
    (hF_conv : ∀ n, Convex ℝ {p : H × ℝ | F n p.1 ≤ p.2})
    (hf_conv : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2})
    (hF_lsc : ∀ n, LowerSemicontinuous (F n)) (hf_lsc : LowerSemicontinuous f)
    (hminor : ∃ c₀ c₁ : ℝ, ∀ n y, ((-c₀ - c₁ * ‖y‖ : ℝ) : EReal) ≤ F n y)
    {τ : ℝ≥0} (hτ : 0 < τ) (x : H) :
    Tendsto (fun n ↦ moreauEnvelope (F n) τ x) atTop (𝓝 (moreauEnvelope f τ x)) :=
  (tendsto_moreauEnvelope_and_proximalMap_aux hF_prop hf_prop hF_conv hf_conv hF_lsc hf_lsc hM
    hminor hτ x).1

/-- **Mosco stability of extended-real Moreau–Yosida approximations (part i, `EReal` form).**
Under the hypotheses of `TendstoMosco.tendsto_moreauEnvelope`,
`moreauYosida (F n) τ x → moreauYosida f τ x` in `EReal` for every `0 < τ` and `x : H`. -/
theorem TendstoMosco.tendsto_moreauYosida
    {F : ℕ → H → EReal} {f : H → EReal} (hM : TendstoMosco F f)
    (hF_prop : ∀ n, IsProper (F n)) (hf_prop : IsProper f)
    (hF_conv : ∀ n, Convex ℝ {p : H × ℝ | F n p.1 ≤ p.2})
    (hf_conv : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2})
    (hF_lsc : ∀ n, LowerSemicontinuous (F n)) (hf_lsc : LowerSemicontinuous f)
    (hminor : ∃ c₀ c₁ : ℝ, ∀ n y, ((-c₀ - c₁ * ‖y‖ : ℝ) : EReal) ≤ F n y)
    {τ : ℝ≥0} (hτ : 0 < τ) (x : H) :
    Tendsto (fun n ↦ moreauYosida (F n) τ x) atTop (𝓝 (moreauYosida f τ x)) := by
  have henv := EReal.tendsto_coe.2 <| hM.tendsto_moreauEnvelope hF_prop hf_prop hF_conv hf_conv
    hF_lsc hf_lsc hminor hτ x
  rw [coe_moreauEnvelope_eq_moreauYosida hf_prop hf_conv hf_lsc hτ x] at henv
  exact henv.congr fun n ↦ coe_moreauEnvelope_eq_moreauYosida (hF_prop n) (hF_conv n) (hF_lsc n)
    hτ x

/-- **Strong norm convergence of proximal points under Mosco convergence (part ii).** Under the
hypotheses of `TendstoMosco.tendsto_moreauEnvelope`, `proximalMap (F n) τ x → proximalMap f τ x`
in the norm topology of `H` for every `0 < τ` and `x : H`. -/
theorem TendstoMosco.tendsto_proximalMap
    {F : ℕ → H → EReal} {f : H → EReal} (hM : TendstoMosco F f)
    (hF_prop : ∀ n, IsProper (F n)) (hf_prop : IsProper f)
    (hF_conv : ∀ n, Convex ℝ {p : H × ℝ | F n p.1 ≤ p.2})
    (hf_conv : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2})
    (hF_lsc : ∀ n, LowerSemicontinuous (F n)) (hf_lsc : LowerSemicontinuous f)
    (hminor : ∃ c₀ c₁ : ℝ, ∀ n y, ((-c₀ - c₁ * ‖y‖ : ℝ) : EReal) ≤ F n y)
    {τ : ℝ≥0} (hτ : 0 < τ) (x : H) :
    Tendsto (fun n ↦ proximalMap (F n) τ x) atTop (𝓝 (proximalMap f τ x)) :=
  (tendsto_moreauEnvelope_and_proximalMap_aux hF_prop hf_prop hF_conv hf_conv hF_lsc hf_lsc hM
    hminor hτ x).2

/-- Norm-difference form of proximal convergence: `‖proximalMap (F n) τ x - proximalMap f τ x‖ → 0`
as `n → ∞`. -/
theorem TendstoMosco.tendsto_norm_proximalMap_sub
    {F : ℕ → H → EReal} {f : H → EReal} (hM : TendstoMosco F f)
    (hF_prop : ∀ n, IsProper (F n)) (hf_prop : IsProper f)
    (hF_conv : ∀ n, Convex ℝ {p : H × ℝ | F n p.1 ≤ p.2})
    (hf_conv : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2})
    (hF_lsc : ∀ n, LowerSemicontinuous (F n)) (hf_lsc : LowerSemicontinuous f)
    (hminor : ∃ c₀ c₁ : ℝ, ∀ n y, ((-c₀ - c₁ * ‖y‖ : ℝ) : EReal) ≤ F n y)
    {τ : ℝ≥0} (hτ : 0 < τ) (x : H) :
    Tendsto (fun n ↦ ‖proximalMap (F n) τ x - proximalMap f τ x‖) atTop (𝓝 0) :=
  tendsto_iff_norm_sub_tendsto_zero.1 <| hM.tendsto_proximalMap hF_prop hf_prop hF_conv hf_conv
    hF_lsc hf_lsc hminor hτ x

end MoreauYosidaStability

/-! ### Non-vacuity and non-tautology witnesses -/

section Witnesses

/-- Non-tautology witness for `IsUniformNormCoercive` on any nontrivial real normed space `E`:
there exist both a uniformly norm-coercive sequence and a non-uniformly-norm-coercive sequence. -/
theorem exists_isUniformNormCoercive_and_not_isUniformNormCoercive
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E] :
    (∃ F : ℕ → E → EReal, IsUniformNormCoercive F) ∧
      ∃ G : ℕ → E → EReal, ¬ IsUniformNormCoercive G := by
  refine ⟨⟨fun _ x ↦ (‖x‖ : EReal),
    isUniformNormCoercive_const_iff.2
      (isNormCoercive_of_rpow_norm_le (α := 1) (β := 0) (p := 1) zero_lt_one le_rfl
        fun x ↦ by simp)⟩,
    ⟨fun _ _ ↦ 0, fun hG ↦ ?_⟩⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  obtain ⟨R, hR⟩ := hG 0
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 hv
  obtain ⟨n, hn⟩ := exists_nat_gt (max R 0 / ‖v‖)
  have hle := hR 0 ((n : ℝ) • v) le_rfl
  rw [norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg n)] at hle
  linarith [le_max_left R 0, (div_lt_iff₀ hv_pos).1 hn]

/-- Active non-vacuity witness on any nontrivial real Hilbert space `H`: for `v₀ ≠ 0`, the
perturbed quadratic sequence `F n y = ‖y‖ ^ 2 / 2 + ⟪((n + 1 : ℝ)⁻¹) • v₀, y⟫` (`F n ≠ f`) is
proper, lower semicontinuous, convex, and uniformly norm-coercive, Mosco-converges to
`f y = ‖y‖ ^ 2 / 2`, and satisfies Moreau–Yosida envelope and proximal convergence at `v₀ ≠ 0`. -/
theorem exists_nontrivial_hilbert_mosco_proximal_witness
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H]
    {τ : ℝ≥0} (hτ : 0 < τ) :
    ∃ (F : ℕ → H → EReal) (f : H → EReal) (x : H),
      x ≠ 0 ∧ (∀ n, F n ≠ f) ∧
        (∀ n, IsProper (F n)) ∧ IsProper f ∧
        IsUniformNormCoercive F ∧ TendstoMosco F f ∧
        Tendsto (fun n ↦ moreauEnvelope (F n) τ x) atTop (𝓝 (moreauEnvelope f τ x)) ∧
        Tendsto (fun n ↦ proximalMap (F n) τ x) atTop (𝓝 (proximalMap f τ x)) := by
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : H)
  let f : H → EReal := fun y ↦ ((‖y‖ ^ 2 / 2 : ℝ) : EReal)
  let ℓ : ℕ → StrongDual ℝ H := fun n ↦ InnerProductSpace.toDual ℝ H (((n : ℝ) + 1)⁻¹ • v₀)
  let F : ℕ → H → EReal := fun n y ↦ f y + (ℓ n y : EReal)
  have hf_prop : IsProper f := isProper_half_norm_sq
  have hf_conv : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2} := convex_epigraph_half_norm_sq
  have hf_lsc : LowerSemicontinuous f := lowerSemicontinuous_half_norm_sq
  have hf_wlsc : SeqLowerSemicontinuous (fun w : WeakSpace ℝ H ↦ f ((toWeakSpace ℝ H).symm w)) :=
    hf_lsc.seqLowerSemicontinuous_toWeakSpace_of_convex_epigraph hf_conv
  have hℓ_lim : Tendsto ℓ atTop (𝓝 0) := by
    have hv_lim : Tendsto (fun n : ℕ ↦ (((n : ℝ) + 1)⁻¹ • v₀)) atTop (𝓝 0) := by
      simpa only [one_div, zero_smul] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const v₀
    simpa only [Function.comp_def, ℓ, map_zero] using
      ((InnerProductSpace.toDual ℝ H).continuous.tendsto 0).comp hv_lim
  have hM : TendstoMosco F f := by
    simpa only [F, zero_apply, EReal.coe_zero, add_zero] using
      (tendstoMosco_const_iff.2 hf_wlsc).add_strongDual hℓ_lim
  have hF_prop (n : ℕ) : IsProper (F n) :=
    isProper_iff.2 ⟨fun y ↦ by dsimp only [F, f]; rw [← EReal.coe_add]; exact EReal.coe_ne_bot _,
      0, by simp [F, f]⟩
  have hF_lsc (n : ℕ) : LowerSemicontinuous (F n) := by
    have hcont : Continuous (fun y : H ↦ ‖y‖ ^ 2 / 2 + ℓ n y) :=
      ((continuous_norm.pow 2).div_const 2).add (ℓ n).continuous
    have heq : F n = fun y ↦ ((‖y‖ ^ 2 / 2 + ℓ n y : ℝ) : EReal) := by
      ext y; simp [F, f, EReal.coe_add]
    exact heq ▸ (continuous_coe_real_ereal.comp hcont).lowerSemicontinuous
  have hF_conv (n : ℕ) : Convex ℝ {p : H × ℝ | F n p.1 ≤ p.2} := by
    intro p₁ hp₁ p₂ hp₂ a b ha hb hab
    simp only [F, f, mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
      smul_eq_mul, map_add, map_smul, ← EReal.coe_add, EReal.coe_le_coe_iff] at hp₁ hp₂ ⊢
    have hq := hf_conv (x := (p₁.1, p₁.2 - ℓ n p₁.1)) (y := (p₂.1, p₂.2 - ℓ n p₂.1))
      (by simp only [mem_ofPred_eq, f, EReal.coe_le_coe_iff]; linarith)
      (by simp only [mem_ofPred_eq, f, EReal.coe_le_coe_iff]; linarith) ha hb hab
    simp only [mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, f,
      EReal.coe_le_coe_iff] at hq
    linarith
  have hℓ_norm (n : ℕ) : ‖ℓ n‖ ≤ ‖v₀‖ := by
    dsimp only [ℓ]
    rw [LinearIsometryEquiv.norm_map, norm_smul, Real.norm_of_nonneg (by positivity)]
    have hinv : ((n : ℝ) + 1)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
    exact mul_le_of_le_one_left (norm_nonneg v₀) hinv
  have hminor : ∀ n y, ((-‖v₀‖ * ‖y‖ : ℝ) : EReal) ≤ F n y := fun n y ↦ by
    have habs : |ℓ n y| ≤ ‖v₀‖ * ‖y‖ := by
      calc |ℓ n y| = ‖ℓ n y‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖ℓ n‖ * ‖y‖ := (ℓ n).le_opNorm y
        _ ≤ ‖v₀‖ * ‖y‖ := mul_le_mul_of_nonneg_right (hℓ_norm n) (norm_nonneg y)
    have hsq0 : 0 ≤ ‖y‖ ^ 2 / 2 := by positivity
    rw [show F n y = ((‖y‖ ^ 2 / 2 + ℓ n y : ℝ) : EReal) by simp [F, f, EReal.coe_add],
      EReal.coe_le_coe_iff]
    linarith [neg_abs_le (ℓ n y)]
  have hcoerc : IsUniformNormCoercive F := by
    refine isUniformNormCoercive_of_rpow_norm_le (α := 1 / 4) (β := ‖v₀‖ ^ 2) (p := 2)
      (by norm_num) (by norm_num) fun n y ↦ ?_
    have habs : |ℓ n y| ≤ ‖v₀‖ * ‖y‖ := by
      calc |ℓ n y| = ‖ℓ n y‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖ℓ n‖ * ‖y‖ := (ℓ n).le_opNorm y
        _ ≤ ‖v₀‖ * ‖y‖ := mul_le_mul_of_nonneg_right (hℓ_norm n) (norm_nonneg y)
    have hF_eq : F n y = ((‖y‖ ^ 2 / 2 + ℓ n y : ℝ) : EReal) := by simp [F, f, EReal.coe_add]
    rw [Real.rpow_two, hF_eq,
      EReal.coe_le_coe_iff]
    nlinarith [sq_nonneg (‖y‖ / 2 - ‖v₀‖), neg_abs_le (ℓ n y)]
  have hF_ne (n : ℕ) : F n ≠ f := fun hEq ↦ by
    have hv := congrFun hEq v₀
    simp only [F, f, ← EReal.coe_add, EReal.coe_eq_coe_iff, add_eq_left] at hv
    dsimp only [ℓ] at hv
    rw [InnerProductSpace.toDual_apply_apply, real_inner_smul_left,
      real_inner_self_eq_norm_sq] at hv
    have hv_pos : 0 < (((n : ℝ) + 1)⁻¹) * ‖v₀‖ ^ 2 :=
      mul_pos (inv_pos.2 (by positivity)) (sq_pos_of_pos (norm_pos_iff.2 hv₀))
    linarith
  have hminor_ex : ∃ c₀ c₁ : ℝ, ∀ n y, ((-c₀ - c₁ * ‖y‖ : ℝ) : EReal) ≤ F n y :=
    ⟨0, ‖v₀‖, fun n y ↦ by simpa [neg_mul] using hminor n y⟩
  exact ⟨F, f, v₀, hv₀, hF_ne, hF_prop, hf_prop, hcoerc, hM,
    hM.tendsto_moreauEnvelope hF_prop hf_prop hF_conv hf_conv hF_lsc hf_lsc hminor_ex hτ v₀,
    hM.tendsto_proximalMap hF_prop hf_prop hF_conv hf_conv hF_lsc hf_lsc hminor_ex hτ v₀⟩

end Witnesses

end TauCeti
