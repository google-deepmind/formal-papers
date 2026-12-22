module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Complex.Basic
public import PaperLib.Analysis.Complex.UnivalentDistortion.AreaTheorem
public import TauCeti.Analysis.Complex.Conformal.Continuation.Basic

import Mathlib.Analysis.Analytic.Inverse
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Connected
import TauCeti.Analysis.Complex.Conformal.GlobalBranch

/-!
# Analytic Implicit Branches, Proper Path Lifting, and Polynomial Inverse Branches

This module develops analytic continuation of implicit algebraic/analytic curve branches via proper
path lifting and monodromy on simply connected domains:
1. **Local analytic implicit branch**: `Complex.exists_analyticAt_implicit_of_deriv_ne_zero`
   constructs a local analytic branch $h$ solving $G(\eta, h(\eta)) = 0$ with a uniqueness
   neighborhood whenever $G : \mathbb{C} \times \mathbb{C} \to \mathbb{C}$ is analytic and
   $\partial_u G(\eta_0, u_0) \ne 0$.
2. **Proper path lifting and analytic continuation**:
   `Complex.exists_continuous_lift_and_continuesAlong` lifts an initial root along any continuous
   path $\gamma : [0, 1] \to \mathbb{C}$ whenever all solutions along $\gamma$ stay uniformly
   bounded and have nonvanishing fiber derivative.
3. **Polynomial inverse balls**: `Polynomial.exists_analyticOnNhd_localInverse_ball` constructs
   a holomorphic inverse branch of $P \in \mathbb{C}[z]$ on any open disc $B(P(z_0), R)$ free of
   critical values.
4. **Dubinin--Sugawa algebro-analytic lift**:
   `Polynomial.exists_analyticOnNhd_dubininSugawa_lift` constructs the injective schlicht curve
   $g \in \mathcal{S}$ solving $t\,u(\eta)^n = R(\eta u(\eta))$ on $B(0, 1)$ and omitting
   $(u(0)\,w)^{-1}$ for every critical point $w$ of $Q$.

## Main declarations

* `Complex.exists_analyticAt_implicit_of_deriv_ne_zero`
* `Complex.exists_continuous_lift_and_continuesAlong`
* `Polynomial.exists_analyticOnNhd_localInverse_ball`
* `Polynomial.exists_analyticOnNhd_dubininSugawa_lift`

## References

* K. Mahesh Krishna, *C*-algebraic Smale Mean Value Conjecture and Dubinin-Sugawa Dual Mean
  Value Conjecture*, arXiv:2206.08154 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter Metric Set Topology unitInterval

namespace Complex

/-! ### Local analytic implicit branch and proper path lifting -/

private noncomputable def prodLinearEquivOfDerivNeZero (α β : ℂ) (hβ : β ≠ 0) :
    (ℂ × ℂ) ≃L[ℂ] (ℂ × ℂ) :=
  let L : (ℂ × ℂ) →ₗ[ℂ] (ℂ × ℂ) :=
    { toFun := fun p ↦ (p.1, α * p.1 + β * p.2)
      map_add' := fun p q ↦ by ext <;> simp ; ring
      map_smul' := fun c p ↦ by ext <;> simp ; ring }
  let Linv : (ℂ × ℂ) →ₗ[ℂ] (ℂ × ℂ) :=
    { toFun := fun q ↦ (q.1, β⁻¹ * (q.2 - α * q.1))
      map_add' := fun p q ↦ by ext <;> simp ; ring
      map_smul' := fun c p ↦ by ext <;> simp ; ring }
  LinearEquiv.toContinuousLinearEquiv
    { __ := L
      invFun := Linv
      left_inv := fun p ↦ by ext <;> simp [L, Linv]; field_simp [hβ]
      right_inv := fun q ↦ by
        ext <;> simp [L, Linv]
        field_simp [hβ]; ring }

/-- **Analytic implicit function branch with local uniqueness**: if $G : \mathbb{C} \times
\mathbb{C} \to \mathbb{C}$ is analytic on $\mathbb{C} \times \mathbb{C}$, $G(\eta_0, u_0) = 0$,
and $\partial_u G(\eta_0, u_0) \ne 0$, then there exist a function $h : \mathbb{C} \to \mathbb{C}$
analytic at $\eta_0$ with $h(\eta_0) = u_0$ and open neighborhoods $U$ of $\eta_0$ and $V$ of
$u_0$ such that on $U \times V$, $G(\eta, u) = 0 \iff u = h(\eta)$. -/
theorem exists_analyticAt_implicit_of_deriv_ne_zero {G : ℂ → ℂ → ℂ}
    (hG : AnalyticOnNhd ℂ (Function.uncurry G) Set.univ) {η₀ u₀ : ℂ}
    (hroot : G η₀ u₀ = 0) (hdu : deriv (G η₀) u₀ ≠ 0) :
    ∃ (h : ℂ → ℂ) (U V : Set ℂ), IsOpen U ∧ IsOpen V ∧ η₀ ∈ U ∧ u₀ ∈ V ∧
      AnalyticAt ℂ h η₀ ∧ h η₀ = u₀ ∧
      ∀ η ∈ U, ∀ u ∈ V, G η u = 0 ↔ u = h η := by
  let Φ : ℂ × ℂ → ℂ × ℂ := fun p ↦ (p.1, G p.1 p.2)
  have hG_an : AnalyticAt ℂ (Function.uncurry G) (η₀, u₀) := hG (η₀, u₀) (Set.mem_univ _)
  have hΦ_an : AnalyticAt ℂ Φ (η₀, u₀) := analyticAt_fst.prod hG_an
  have hG_at : DifferentiableAt ℂ (Function.uncurry G) (η₀, u₀) := hG_an.differentiableAt
  let D : (ℂ × ℂ) →L[ℂ] ℂ := fderiv ℂ (Function.uncurry G) (η₀, u₀)
  let α : ℂ := D (1, 0)
  let β : ℂ := D (0, 1)
  have hβ_eq : β = deriv (G η₀) u₀ := by
    have hcomp : HasDerivAt (fun u ↦ Function.uncurry G (η₀, u)) (D (0, 1)) u₀ := by
      have h1 : HasDerivAt (fun u : ℂ ↦ (η₀, u)) (0, 1) u₀ :=
        (hasDerivAt_const u₀ η₀).prodMk (hasDerivAt_id u₀)
      exact (hG_at.hasFDerivAt.comp_hasDerivAt u₀ h1)
    exact hcomp.deriv.symm
  have hβ_ne : β ≠ 0 := hβ_eq ▸ hdu
  let i : (ℂ × ℂ) ≃L[ℂ] (ℂ × ℂ) := prodLinearEquivOfDerivNeZero α β hβ_ne
  have hi_eq : fderiv ℂ Φ (η₀, u₀) = (i : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) := by
    have hf : HasFDerivAt Φ (ContinuousLinearMap.fst ℂ ℂ ℂ |>.prod D) (η₀, u₀) :=
      (hasFDerivAt_fst).prodMk hG_at.hasFDerivAt
    rw [hf.fderiv]
    refine ContinuousLinearMap.ext fun p ↦ Prod.ext rfl ?_
    change D p = α * p.1 + β * p.2
    have hp : p = p.1 • (1, 0) + p.2 • (0, 1) := by ext <;> simp
    conv_lhs => rw [hp, D.map_add, D.map_smul, D.map_smul]
    simp [α, β, smul_eq_mul, mul_comm]
  have hstrict : HasStrictFDerivAt Φ (i : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) (η₀, u₀) :=
    hi_eq ▸ hΦ_an.hasStrictFDerivAt
  let e : OpenPartialHomeomorph (ℂ × ℂ) (ℂ × ℂ) := hstrict.toOpenPartialHomeomorph _
  have hmem_src : (η₀, u₀) ∈ e.source := hstrict.mem_toOpenPartialHomeomorph_source
  have he_val : e (η₀, u₀) = (η₀, 0) := by
    change Φ (η₀, u₀) = (η₀, 0); simp [Φ, hroot]
  have hmem_tgt : (η₀, (0 : ℂ)) ∈ e.target := he_val ▸ e.map_source hmem_src
  have he_symm_an : AnalyticAt ℂ e.symm (η₀, (0 : ℂ)) :=
    he_val ▸ e.analyticAt_symm' hmem_src hΦ_an hi_eq
  let h : ℂ → ℂ := fun η ↦ (e.symm (η, 0)).2
  have hh_an : AnalyticAt ℂ h η₀ :=
    analyticAt_snd.comp (he_symm_an.comp₂ analyticAt_id analyticAt_const)
  have hh_val : h η₀ = u₀ := by
    dsimp [h]; rw [← he_val, e.left_inv hmem_src]
  obtain ⟨U₀, V₀, hU₀_open, hV₀_open, hη₀_U₀, hu₀_V₀, hUV_sub⟩ :=
    isOpen_prod_iff.mp e.open_source η₀ u₀ hmem_src
  have hcont_pair : ContinuousAt (fun η : ℂ ↦ (η, (0 : ℂ))) η₀ :=
    continuousAt_id.prodMk continuousAt_const
  obtain ⟨U₁, hU₁_sub, hU₁_open, hη₀_U₁⟩ :=
    _root_.mem_nhds_iff.mp (hcont_pair.preimage_mem_nhds (e.open_target.mem_nhds hmem_tgt))
  refine ⟨h, U₀ ∩ U₁, V₀, hU₀_open.inter hU₁_open, hV₀_open, ⟨hη₀_U₀, hη₀_U₁⟩, hu₀_V₀,
    hh_an, hh_val, fun η hη u hu ↦ ?_⟩
  have hηu_src : (η, u) ∈ e.source := hUV_sub (mk_mem_prod hη.1 hu)
  have hη0_tgt : (η, (0 : ℂ)) ∈ e.target := hU₁_sub hη.2
  have h_symm_fst : (e.symm (η, 0)).1 = η := by
    have h1 := congrArg Prod.fst (e.right_inv hη0_tgt)
    simpa [e, Φ] using h1
  have h_symm_eq : e.symm (η, 0) = (η, h η) := Prod.ext h_symm_fst rfl
  constructor
  · intro hG0
    have he_eq : e (η, u) = (η, 0) := by change Φ (η, u) = (η, 0); simp [Φ, hG0]
    have h2 := congrArg (fun p ↦ (e.symm p).2) he_eq
    simpa [h, e.left_inv hηu_src] using h2
  · rintro rfl
    have h2 := congrArg Prod.snd (e.right_inv hη0_tgt)
    rw [h_symm_eq] at h2
    exact h2

/-- **Proper path lifting and analytic continuation**: if $G : \mathbb{C} \times \mathbb{C} \to
\mathbb{C}$ is analytic on $\mathbb{C} \times \mathbb{C}$, $\gamma : [0, 1] \to \mathbb{C}$ is
continuous, and all roots of $G(\gamma(t), w) = 0$ stay uniformly bounded by $M$ with
$\partial_u G(\gamma(t), w) \ne 0$, then any initial root $(\gamma(0), u_0)$ lifts to a continuous
path $u : [0, 1] \to \mathbb{C}$ and the local analytic implicit branch at $(\gamma(0), u_0)$
continues analytically along $\gamma$. -/
theorem exists_continuous_lift_and_continuesAlong {G : ℂ → ℂ → ℂ}
    (hG : AnalyticOnNhd ℂ (Function.uncurry G) Set.univ) {γ : I → ℂ} (hγ : Continuous γ)
    {u₀ : ℂ} (hu₀ : G (γ 0) u₀ = 0) {M : ℝ}
    (hbound : ∀ t : I, ∀ w : ℂ, G (γ t) w = 0 → ‖w‖ ≤ M ∧ deriv (G (γ t)) w ≠ 0) :
    ∃ (u : I → ℂ) (h₀ : ℂ → ℂ), Continuous u ∧ u 0 = u₀ ∧
      (∀ t : I, G (γ t) (u t) = 0) ∧
      AnalyticAt ℂ h₀ (γ 0) ∧ h₀ (γ 0) = u₀ ∧
      (∀ᶠ η in 𝓝 (γ 0), G η (h₀ η) = 0) ∧
      TauCeti.ContinuesAlong h₀ γ := by
  have hG_cont : Continuous (Function.uncurry G) :=
    continuous_iff_continuousAt.mpr fun p ↦ (hG p (Set.mem_univ _)).continuousAt
  have hloc : ∀ (t : I) (w : ℂ), G (γ t) w = 0 →
      ∃ (h : ℂ → ℂ) (U V : Set ℂ), IsOpen U ∧ IsOpen V ∧ γ t ∈ U ∧ w ∈ V ∧
        AnalyticAt ℂ h (γ t) ∧ h (γ t) = w ∧
        ∀ η ∈ U, ∀ u ∈ V, G η u = 0 ↔ u = h η := fun t w hw ↦
    exists_analyticAt_implicit_of_deriv_ne_zero hG hw (hbound t w hw).2
  have huniq_interval : ∀ {a b : I} (hab : a ≤ b) {u₁ u₂ : I → ℂ}
      (hc₁ : ContinuousOn u₁ (Icc a b)) (hc₂ : ContinuousOn u₂ (Icc a b))
      (h1 : ∀ t ∈ Icc a b, G (γ t) (u₁ t) = 0) (h2 : ∀ t ∈ Icc a b, G (γ t) (u₂ t) = 0)
      {t₀ : I} (ht₀ : t₀ ∈ Icc a b) (heq : u₁ t₀ = u₂ t₀),
      ∀ t ∈ Icc a b, u₁ t = u₂ t := by
    intro a b _ u₁ u₂ hc₁ hc₂ h1 h2 t₀ ht₀ heq
    let S : Set (Icc a b) := {t | u₁ t.val = u₂ t.val}
    have hS_ne : S.Nonempty := ⟨⟨t₀, ht₀⟩, heq⟩
    have hS_closed : IsClosed S := isClosed_eq
      (continuousOn_iff_continuous_domRestrict.mp hc₁)
      (continuousOn_iff_continuous_domRestrict.mp hc₂)
    have hS_open : IsOpen S := by
      rw [isOpen_iff_mem_nhds]
      rintro ⟨t, ht⟩ (htu : u₁ t = u₂ t)
      obtain ⟨h, U, V, hU, hV, hγt, hu₁t, _, _, himp⟩ := hloc t (u₁ t) (h1 t ht)
      have ht_U : (fun s : Icc a b ↦ γ s.val) ⁻¹' U ∈ 𝓝 (⟨t, ht⟩ : Icc a b) :=
        (hγ.comp continuous_subtypeVal).continuousAt.preimage_mem_nhds (hU.mem_nhds hγt)
      have ht_V₁ : (Icc a b).domRestrict u₁ ⁻¹' V ∈ 𝓝 (⟨t, ht⟩ : Icc a b) :=
        (continuousOn_iff_continuous_domRestrict.mp hc₁).continuousAt.preimage_mem_nhds
          (hV.mem_nhds hu₁t)
      have ht_V₂ : (Icc a b).domRestrict u₂ ⁻¹' V ∈ 𝓝 (⟨t, ht⟩ : Icc a b) :=
        (continuousOn_iff_continuous_domRestrict.mp hc₂).continuousAt.preimage_mem_nhds
          (hV.mem_nhds (show u₂ t ∈ V from htu ▸ hu₁t))
      filter_upwards [ht_U, ht_V₁, ht_V₂] with ⟨s, hs⟩ hsU hsV₁ hsV₂
      have e1 : u₁ s = h (γ s) := (himp (γ s) hsU (u₁ s) hsV₁).mp (h1 s hs)
      have e2 : u₂ s = h (γ s) := (himp (γ s) hsU (u₂ s) hsV₂).mp (h2 s hs)
      exact e1.trans e2.symm
    have hpre : PreconnectedSpace (Icc a b) :=
      isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
    have hEq_univ : S = univ := IsClopen.eq_univ ⟨hS_closed, hS_open⟩ hS_ne
    intro t ht
    have hmem : (⟨t, ht⟩ : Icc a b) ∈ S := hEq_univ ▸ mem_univ (⟨t, ht⟩ : Icc a b)
    exact hmem
  let S : Set I := {t : I | ∃ u : I → ℂ, ContinuousOn u (Icc 0 t) ∧ u 0 = u₀ ∧
    ∀ s ∈ Icc 0 t, G (γ s) (u s) = 0}
  have hS0 : (0 : I) ∈ S := ⟨fun _ ↦ u₀, continuousOn_const, rfl, fun s hs ↦ by
    have hs0 : s = 0 := le_antisymm hs.2 bot_le
    simpa [hs0] using hu₀⟩
  let Tval : ℝ := sSup ((fun t : I ↦ (t : ℝ)) '' S)
  have hS_ne : ((fun t : I ↦ (t : ℝ)) '' S).Nonempty := ⟨0, ⟨0, hS0, rfl⟩⟩
  have hT_nonneg : 0 ≤ Tval := le_csSup ⟨(1 : ℝ), by rintro _ ⟨t, _, rfl⟩; exact t.property.2⟩
    ⟨0, hS0, rfl⟩
  have hT_le_one : Tval ≤ 1 := csSup_le hS_ne (by rintro _ ⟨t, _, rfl⟩; exact t.property.2)
  let T : I := ⟨Tval, hT_nonneg, hT_le_one⟩
  have hS_compat : ∀ {t₁ t₂ : I} {u₁ u₂ : I → ℂ},
      ContinuousOn u₁ (Icc 0 t₁) → u₁ 0 = u₀ → (∀ s ∈ Icc 0 t₁, G (γ s) (u₁ s) = 0) →
      ContinuousOn u₂ (Icc 0 t₂) → u₂ 0 = u₀ → (∀ s ∈ Icc 0 t₂, G (γ s) (u₂ s) = 0) →
      ∀ s : I, s ≤ t₁ → s ≤ t₂ → u₁ s = u₂ s := by
    refine fun {t₁ t₂ u₁ u₂} hc₁ h0₁ hg₁ hc₂ h0₂ hg₂ s hs₁ hs₂ ↦ ?_
    have hmin_le : s ≤ min t₁ t₂ := le_min hs₁ hs₂
    have hmin : s ∈ Icc (0 : I) (min t₁ t₂) := ⟨bot_le, hmin_le⟩
    exact huniq_interval bot_le
      (hc₁.mono (Icc_subset_Icc_right (min_le_left _ _)))
      (hc₂.mono (Icc_subset_Icc_right (min_le_right _ _)))
      (fun r hr ↦ hg₁ r ⟨hr.1, hr.2.trans (min_le_left _ _)⟩)
      (fun r hr ↦ hg₂ r ⟨hr.1, hr.2.trans (min_le_right _ _)⟩)
      ⟨bot_le, bot_le⟩ (h0₁.trans h0₂.symm) s hmin
  have hT_in_S : T ∈ S := by
    rcases eq_or_lt_of_le (bot_le : (0 : I) ≤ T) with hT0 | hT_pos
    · have hT0' : T = 0 := hT0.symm
      rw [hT0']
      exact hS0
    have hlt_mem : ∀ s : I, s < T → s ∈ S := by
      intro s hs
      have hs_lt : (s : ℝ) < Tval := hs
      obtain ⟨r, ⟨t, htS, rfl⟩, hsr⟩ := exists_lt_of_lt_csSup hS_ne hs_lt
      obtain ⟨u, hc, h0, hg⟩ := htS
      have hst : s ≤ t := le_of_lt hsr
      exact ⟨u, hc.mono (Icc_subset_Icc_right hst), h0, fun x hx ↦ hg x ⟨hx.1, hx.2.trans hst⟩⟩
    let uLim : I → ℂ := fun s ↦ if hs : s < T then (hlt_mem s hs).choose s else 0
    have huLim_cont : ContinuousOn uLim (Ico 0 T) := by
      rw [continuousOn_iff_continuous_domRestrict, continuous_iff_continuousAt]
      rintro ⟨s, hs⟩
      obtain ⟨t, hst, htT⟩ : ∃ t : I, s < t ∧ t < T := by
        obtain ⟨x, hx1, hx2⟩ := exists_between (show (s : ℝ) < Tval from hs.2)
        have hx0 : 0 ≤ x := le_trans s.property.1 hx1.le
        have hx1' : x ≤ 1 := hx2.le.trans hT_le_one
        exact ⟨⟨x, hx0, hx1'⟩, hx1, hx2⟩
      obtain ⟨u, hc, h0, hg⟩ := hlt_mem t htT
      have hev : (Ico (0 : I) T).domRestrict uLim =ᶠ[𝓝 (⟨s, hs⟩ : Ico (0 : I) T)]
          (Ico (0 : I) T).domRestrict u := by
        have hmem : {r : Ico (0 : I) T | r.val < t} ∈ 𝓝 (⟨s, hs⟩ : Ico (0 : I) T) :=
          (isOpen_Iio.preimage continuous_subtypeVal).mem_nhds hst
        filter_upwards [hmem] with r hr
        have hrT : r.val < T := lt_trans hr htT
        change uLim r.val = u r.val
        simp only [uLim, hrT, ↓reduceDIte]
        have hspec := (hlt_mem r.val hrT).choose_spec
        exact hS_compat hspec.1 hspec.2.1 hspec.2.2 hc h0 hg r.val le_rfl (le_of_lt hr)
      have hcont_u : ContinuousAt ((Ico (0 : I) T).domRestrict u) ⟨s, hs⟩ := by
        have hsub : Ico 0 T ∩ Iio t ⊆ Icc 0 t := fun r hr ↦ ⟨hr.1.1, hr.2.le⟩
        have hwithin : ContinuousWithinAt u (Ico 0 T) s :=
          (hc.continuousWithinAt ⟨hs.1, le_of_lt hst⟩).mono_of_mem_nhdsWithin
            (Filter.mem_of_superset (Filter.inter_mem self_mem_nhdsWithin
              (mem_nhdsWithin_of_mem_nhds (isOpen_Iio.mem_nhds hst))) hsub)
        exact (continuousWithinAt_iff_continuousAt_domRestrict u hs).mp hwithin
      exact hcont_u.congr hev.symm
    have hT_pos' : (0 : ℝ) < Tval := hT_pos
    have hs_seq_mem : ∀ k : ℕ, (⟨Tval * (1 - 1 / ((k : ℝ) + 2)), by
        have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
        have h1 : 0 ≤ 1 - 1 / ((k : ℝ) + 2) := by rw [sub_nonneg, div_le_one hk2]; linarith
        have h2 : 1 - 1 / ((k : ℝ) + 2) ≤ 1 := by
          linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 2) by positivity]
        exact ⟨mul_nonneg hT_nonneg h1,
          (mul_le_of_le_one_right hT_nonneg h2).trans hT_le_one⟩⟩ : I) < T := by
      intro k
      change Tval * (1 - 1 / ((k : ℝ) + 2)) < Tval
      have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
      nlinarith [show (0 : ℝ) < 1 / ((k : ℝ) + 2) by positivity]
    let seq : ℕ → I := fun k ↦ ⟨Tval * (1 - 1 / ((k : ℝ) + 2)), by
      have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
      have h1 : 0 ≤ 1 - 1 / ((k : ℝ) + 2) := by rw [sub_nonneg, div_le_one hk2]; linarith
      have h2 : 1 - 1 / ((k : ℝ) + 2) ≤ 1 := by
        linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 2) by positivity]
      exact ⟨mul_nonneg hT_nonneg h1, (mul_le_of_le_one_right hT_nonneg h2).trans hT_le_one⟩⟩
    have huLim_root : ∀ s : I, s < T → G (γ s) (uLim s) = 0 := by
      intro s hs
      simp only [uLim, hs, ↓reduceDIte]
      exact (hlt_mem s hs).choose_spec.2.2 s ⟨bot_le, le_rfl⟩
    have huLim_bound : ∀ k : ℕ, uLim (seq k) ∈ Metric.closedBall (0 : ℂ) M := by
      intro k
      rw [mem_closedBall_zero_iff]
      exact (hbound (seq k) (uLim (seq k)) (huLim_root (seq k) (hs_seq_mem k))).1
    obtain ⟨wStar, hwStar_mem, φ, hφ_mono, hφ_tend⟩ :=
      (isCompact_closedBall (0 : ℂ) M).tendsto_subseq huLim_bound
    have hseq_tend : Tendsto (fun k : ℕ ↦ seq (φ k)) atTop (𝓝 T) := by
      have hreal : Tendsto (fun k : ℕ ↦ Tval * (1 - 1 / (((φ k : ℕ) : ℝ) + 2)))
          atTop (𝓝 Tval) := by
        have h1 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / (((φ k : ℕ) : ℝ) + 2)) atTop (𝓝 0) :=
          (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
            ((tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop).atTop_add tendsto_const_nhds)
        simpa using (tendsto_const_nhds (x := Tval)).mul
          ((tendsto_const_nhds (x := (1 : ℝ))).sub h1)
      exact tendsto_subtype_rng.mpr hreal
    have hwStar_root : G (γ T) wStar = 0 := by
      have hlim : Tendsto (fun k : ℕ ↦ G (γ (seq (φ k))) (uLim (seq (φ k))))
          atTop (𝓝 (G (γ T) wStar)) :=
        (hG_cont.tendsto (γ T, wStar)).comp
          ((hγ.continuousAt.tendsto.comp hseq_tend).prodMk_nhds hφ_tend)
      have hzero : (fun k : ℕ ↦ G (γ (seq (φ k))) (uLim (seq (φ k)))) = 0 := by
        ext k; exact huLim_root (seq (φ k)) (hs_seq_mem (φ k))
      rw [hzero] at hlim
      exact tendsto_nhds_unique hlim tendsto_const_nhds
    obtain ⟨h, U, V, hU, hV, hγT, hwStarV, hh_an, hh_val, himp⟩ := hloc T wStar hwStar_root
    have hU_cont : ∃ U' ⊆ U, IsOpen U' ∧ γ T ∈ U' ∧ ContinuousOn h U' ∧ MapsTo h U' V := by
      obtain ⟨r, hr, hball⟩ := hh_an.exists_ball_analyticOnNhd
      have hcont_at : ContinuousAt h (γ T) := hh_an.continuousAt
      obtain ⟨U₁, hU₁_sub, hU₁_open, hγTU₁⟩ :=
        _root_.mem_nhds_iff.mp (hcont_at.preimage_mem_nhds (hh_val ▸ hV.mem_nhds hwStarV))
      refine ⟨U ∩ Metric.ball (γ T) r ∩ U₁, inter_subset_left.trans inter_subset_left,
        (hU.inter isOpen_ball).inter hU₁_open, ⟨⟨hγT, mem_ball_self hr⟩, hγTU₁⟩,
        (hball.mono (inter_subset_left.trans inter_subset_right)).continuousOn,
        fun η hη ↦ hU₁_sub hη.2⟩
    obtain ⟨U', hU'U, hU'open, hγTU', hh_cont, hh_maps⟩ := hU_cont
    have hγ_nhds : γ ⁻¹' U' ∈ 𝓝 T := hγ.continuousAt.preimage_mem_nhds (hU'open.mem_nhds hγTU')
    obtain ⟨a, haT, ha_sub⟩ : ∃ a : I, a < T ∧ Icc a T ⊆ γ ⁻¹' U' := by
      obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hγ_nhds
      let aval : ℝ := max 0 (Tval - r / 2)
      have ha_nn : 0 ≤ aval := le_max_left _ _
      have ha_lt_Tval : aval < Tval := max_lt hT_pos' (by linarith)
      have ha_le1 : aval ≤ 1 := ha_lt_Tval.le.trans hT_le_one
      refine ⟨⟨aval, ha_nn, ha_le1⟩, ha_lt_Tval, fun s hs ↦ hball ?_⟩
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq,
        abs_of_nonpos (sub_nonpos.mpr (show (s : ℝ) ≤ Tval from hs.2)), neg_sub]
      have hs_ge : Tval - r / 2 ≤ (s : ℝ) := (le_max_right _ _).trans hs.1
      linarith
    have hk_ev : ∀ᶠ k in atTop, a < seq (φ k) ∧ uLim (seq (φ k)) ∈ V :=
      (hseq_tend.eventually (Ioi_mem_nhds haT)).and (hφ_tend.eventually (hV.mem_nhds hwStarV))
    obtain ⟨k, haks, hVk⟩ := hk_ev.exists
    let s₁ : I := seq (φ k)
    have hs₁_lt : s₁ < T := hs_seq_mem (φ k)
    have hs₁_eq : uLim s₁ = h (γ s₁) := by
      have hs₁_mem : s₁ ∈ Icc a T := ⟨le_of_lt haks, le_of_lt hs₁_lt⟩
      exact (himp (γ s₁) (hU'U (ha_sub hs₁_mem)) (uLim s₁) hVk).mp (huLim_root s₁ hs₁_lt)
    have hh_root_on : ∀ r ∈ Icc a T, G (γ r) (h (γ r)) = 0 := fun r hr ↦
      (himp (γ r) (hU'U (ha_sub hr)) (h (γ r)) (hh_maps (ha_sub hr))).mpr rfl
    obtain ⟨u₁, hc₁, h0₁, hg₁⟩ := hlt_mem s₁ hs₁_lt
    have hu₁_s₁ : u₁ s₁ = h (γ s₁) := by
      have hspec := (hlt_mem s₁ hs₁_lt).choose_spec
      have heq1 : uLim s₁ = u₁ s₁ := by
        simp only [uLim, hs₁_lt, ↓reduceDIte]
        exact hS_compat hspec.1 hspec.2.1 hspec.2.2 hc₁ h0₁ hg₁ s₁ le_rfl le_rfl
      exact heq1.symm.trans hs₁_eq
    let uT : I → ℂ := fun r ↦ if r ≤ s₁ then u₁ r else h (γ r)
    have huT_cont_left : ContinuousOn uT (Icc 0 s₁) :=
      hc₁.congr fun r hr ↦ by dsimp [uT]; simp [hr.2]
    have huT_cont_right : ContinuousOn uT (Icc s₁ T) := by
      have hmaps : MapsTo γ (Icc s₁ T) U' := fun r hr ↦
        ha_sub ⟨le_of_lt (haks.trans_le hr.1), hr.2⟩
      refine (hh_cont.comp hγ.continuousOn hmaps).congr fun r hr ↦ ?_
      dsimp [uT]
      rcases eq_or_lt_of_le hr.1 with rfl | hlt
      · simp [hu₁_s₁]
      · simp [not_le_of_gt hlt]
    have huT_cont : ContinuousOn uT (Icc 0 T) := by
      rw [show Icc (0 : I) T = Icc 0 s₁ ∪ Icc s₁ T from
        (Icc_union_Icc_eq_Icc bot_le hs₁_lt.le).symm]
      exact huT_cont_left.union_of_isClosed huT_cont_right isClosed_Icc isClosed_Icc
    refine ⟨uT, huT_cont, by simp [uT, h0₁], fun r hr ↦ ?_⟩
    dsimp [uT]
    split_ifs with hrs
    · exact hg₁ r ⟨hr.1, hrs⟩
    · exact hh_root_on r ⟨le_of_lt (haks.trans_le (le_of_not_ge hrs)), hr.2⟩
  have hT_eq_one : T = 1 := by
    by_contra hTne
    have hT_lt : T < 1 := lt_of_le_of_ne hT_le_one hTne
    obtain ⟨uT, hcT, h0T, hgT⟩ := hT_in_S
    obtain ⟨h, U, V, hU, hV, hγT, huTV, hh_an, hh_val, himp⟩ :=
      hloc T (uT T) (hgT T ⟨bot_le, le_rfl⟩)
    obtain ⟨r₀, hr₀, hball⟩ := hh_an.exists_ball_analyticOnNhd
    obtain ⟨U₁, hU₁_sub, hU₁_open, hγTU₁⟩ :=
      _root_.mem_nhds_iff.mp (hh_an.continuousAt.preimage_mem_nhds (hh_val ▸ hV.mem_nhds huTV))
    let U' : Set ℂ := U ∩ Metric.ball (γ T) r₀ ∩ U₁
    have hU'open : IsOpen U' := (hU.inter isOpen_ball).inter hU₁_open
    have hγTU' : γ T ∈ U' := ⟨⟨hγT, mem_ball_self hr₀⟩, hγTU₁⟩
    obtain ⟨r, hr, hball_sub⟩ := Metric.mem_nhds_iff.mp
      (hγ.continuousAt.preimage_mem_nhds (hU'open.mem_nhds hγTU'))
    let bval : ℝ := min 1 (Tval + r / 2)
    have hb_gt : Tval < bval := lt_min hT_lt (by linarith)
    let b : I := ⟨bval, le_trans hT_nonneg hb_gt.le, min_le_left _ _⟩
    have hTb : T < b := hb_gt
    have hb_sub : Icc T b ⊆ γ ⁻¹' U' := fun s hs ↦ hball_sub (by
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq,
        abs_of_nonneg (sub_nonneg.mpr (show Tval ≤ (s : ℝ) from hs.1))]
      have hs_le : (s : ℝ) ≤ Tval + r / 2 :=
        (show (s : ℝ) ≤ bval from hs.2).trans (min_le_right _ _)
      linarith)
    let uExt : I → ℂ := fun s ↦ if s ≤ T then uT s else h (γ s)
    have huExt_cont_left : ContinuousOn uExt (Icc 0 T) :=
      hcT.congr fun s hs ↦ by dsimp [uExt]; simp [hs.2]
    have huExt_cont_right : ContinuousOn uExt (Icc T b) := by
      have hh_cont : ContinuousOn h U' :=
        (hball.mono (inter_subset_left.trans inter_subset_right)).continuousOn
      refine (hh_cont.comp hγ.continuousOn hb_sub).congr fun s hs ↦ ?_
      dsimp [uExt]
      rcases eq_or_lt_of_le hs.1 with rfl | hlt
      · simp [hh_val]
      · simp [not_le_of_gt hlt]
    have huExt_cont : ContinuousOn uExt (Icc 0 b) := by
      rw [show Icc (0 : I) b = Icc 0 T ∪ Icc T b from
        (Icc_union_Icc_eq_Icc bot_le hTb.le).symm]
      exact huExt_cont_left.union_of_isClosed huExt_cont_right isClosed_Icc isClosed_Icc
    have hb_mem : b ∈ S := ⟨uExt, huExt_cont, by simp [uExt, h0T], fun s hs ↦ by
      dsimp [uExt]
      split_ifs with hsT
      · exact hgT s ⟨hs.1, hsT⟩
      · have hs_mem : s ∈ Icc T b := ⟨le_of_not_ge hsT, hs.2⟩
        exact (himp (γ s) ((hb_sub hs_mem).1.1) (h (γ s)) (hU₁_sub (hb_sub hs_mem).2)).mpr rfl⟩
    have hb_le_T : (b : ℝ) ≤ Tval := le_csSup ⟨(1 : ℝ), by rintro _ ⟨t, _, rfl⟩; exact t.property.2⟩
      ⟨b, hb_mem, rfl⟩
    linarith [hb_gt]
  rw [hT_eq_one] at hT_in_S
  obtain ⟨u, hu_cont, hu0_eq, hu_root⟩ := hT_in_S
  have hu_cont' : Continuous u := by
    rw [← continuousOn_univ, show (univ : Set I) = Icc 0 1 from by
      ext x; simp only [mem_univ, mem_Icc, true_iff]; exact ⟨x.property.1, x.property.2⟩]
    exact hu_cont
  have hu_root' : ∀ t : I, G (γ t) (u t) = 0 := fun t ↦ hu_root t ⟨t.property.1, t.property.2⟩
  choose! h_fam U_fam V_fam hU_fam hV_fam hγ_fam hu_fam han_fam hval_fam himp_fam using
    fun t : I ↦ hloc t (u t) (hu_root' t)
  refine ⟨u, h_fam 0, hu_cont', hu0_eq, hu_root', han_fam 0, (hval_fam 0).trans hu0_eq, ?_, ?_⟩
  · obtain ⟨U₁, hU₁_sub, hU₁_open, hγ0U₁⟩ :=
      _root_.mem_nhds_iff.mp ((han_fam 0).continuousAt.preimage_mem_nhds
        ((hval_fam 0).symm ▸ (hV_fam 0).mem_nhds (hu_fam 0)))
    filter_upwards [(hU_fam 0).mem_nhds (hγ_fam 0), hU₁_open.mem_nhds hγ0U₁] with η hηU hηU₁
    exact (himp_fam 0 η hηU (h_fam 0 η) (hU₁_sub hηU₁)).mpr rfl
  · rw [TauCeti.continuesAlong_iff_exists]
    refine ⟨h_fam, ⟨hγ.continuousOn, fun t _ ↦ han_fam t, fun t _ ↦ ?_⟩, EventuallyEq.rfl⟩
    have hγ_U : γ ⁻¹' U_fam t ∈ 𝓝 t :=
      hγ.continuousAt.preimage_mem_nhds ((hU_fam t).mem_nhds (hγ_fam t))
    have hu_V : u ⁻¹' V_fam t ∈ 𝓝 t :=
      hu_cont'.continuousAt.preimage_mem_nhds ((hV_fam t).mem_nhds (hu_fam t))
    filter_upwards [nhdsWithin_le_nhds hγ_U, nhdsWithin_le_nhds hu_V] with s hsU hsV
    have hV_s : (h_fam s) ⁻¹' V_fam t ∈ 𝓝 (γ s) := by
      have hmem : h_fam s (γ s) ∈ V_fam t := by rw [hval_fam s]; exact hsV
      exact (han_fam s).continuousAt.preimage_mem_nhds ((hV_fam t).mem_nhds hmem)
    have hU_s : U_fam s ∈ 𝓝 (γ s) := (hU_fam s).mem_nhds (hγ_fam s)
    have hV_ss : (h_fam s) ⁻¹' V_fam s ∈ 𝓝 (γ s) :=
      (han_fam s).continuousAt.preimage_mem_nhds
        ((hval_fam s).symm ▸ (hV_fam s).mem_nhds (hu_fam s))
    filter_upwards [(hU_fam t).mem_nhds hsU, hU_s, hV_s, hV_ss] with η hηUt hηUs hηVt hηVs
    have hGs : G η (h_fam s η) = 0 := (himp_fam s η hηUs (h_fam s η) hηVs).mpr rfl
    exact (himp_fam t η hηUt (h_fam s η) hηVt).mp hGs

end Complex

namespace Polynomial

private lemma exists_norm_bound_polynomial_sub {P : ℂ[X]} (hP : 1 ≤ P.natDegree) (Mη : ℝ) :
    ∃ M : ℝ, ∀ η w : ℂ, ‖η‖ ≤ Mη → P.eval w - η = 0 → ‖w‖ ≤ M := by
  have hP0 : P ≠ 0 := fun h ↦ by simp [h] at hP
  have hlead : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hP0
  let R₀ : ℝ :=
    max 1 (1 + (∑ i ∈ Finset.range P.natDegree, ‖P.coeff i‖ + Mη + 1) / ‖P.leadingCoeff‖)
  refine ⟨R₀, fun η w hη hroot ↦ ?_⟩
  by_contra hgt; push Not at hgt
  have hw1 : 1 ≤ ‖w‖ := le_of_lt ((le_max_left _ _).trans_lt hgt)
  have hP_eval : P.eval w = P.leadingCoeff * w ^ P.natDegree +
      ∑ i ∈ Finset.range P.natDegree, P.coeff i * w ^ i := by
    rw [eval_eq_sum_range, Finset.sum_range_succ, leadingCoeff, add_comm]
  have heq : P.leadingCoeff * w ^ P.natDegree =
      η - ∑ i ∈ Finset.range P.natDegree, P.coeff i * w ^ i := by
    linear_combination hroot - hP_eval
  have hnorm_lhs : ‖P.leadingCoeff‖ * ‖w‖ ^ P.natDegree ≤
      Mη + ∑ i ∈ Finset.range P.natDegree, ‖P.coeff i‖ * ‖w‖ ^ (P.natDegree - 1) := by
    rw [← norm_pow, ← norm_mul, heq]
    refine (norm_sub_le _ _).trans (add_le_add hη ((norm_sum_le _ _).trans ?_))
    refine Finset.sum_le_sum fun i hi ↦ ?_
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hw1 (by
      have := Finset.mem_range.mp hi; omega)) (norm_nonneg _)
  have hw_pos : 0 < ‖w‖ := lt_of_lt_of_le zero_lt_one hw1
  have hpow : ‖w‖ ^ P.natDegree = ‖w‖ * ‖w‖ ^ (P.natDegree - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hP]
  rw [hpow, ← Finset.sum_mul, ← mul_assoc] at hnorm_lhs
  have hpow_pos : 0 < ‖w‖ ^ (P.natDegree - 1) := pow_pos hw_pos _
  have hpow_ge1 : 1 ≤ ‖w‖ ^ (P.natDegree - 1) := one_le_pow₀ hw1
  have hMη_nn : 0 ≤ Mη := (norm_nonneg η).trans hη
  have hle_rhs : Mη + (∑ i ∈ Finset.range P.natDegree, ‖P.coeff i‖) * ‖w‖ ^ (P.natDegree - 1) ≤
      (Mη + ∑ i ∈ Finset.range P.natDegree, ‖P.coeff i‖) * ‖w‖ ^ (P.natDegree - 1) := by
    nlinarith
  have hlead_pos : 0 < ‖P.leadingCoeff‖ := norm_pos_iff.mpr hlead
  have hle_w : ‖P.leadingCoeff‖ * ‖w‖ ≤ Mη + ∑ i ∈ Finset.range P.natDegree, ‖P.coeff i‖ :=
    le_of_mul_le_mul_right (hnorm_lhs.trans hle_rhs) hpow_pos
  have hw_le : ‖w‖ ≤ (∑ i ∈ Finset.range P.natDegree, ‖P.coeff i‖ + Mη + 1) / ‖P.leadingCoeff‖ := by
    rw [le_div_iff₀ hlead_pos]; linarith
  linarith [le_max_right (1 : ℝ)
    (1 + (∑ i ∈ Finset.range P.natDegree, ‖P.coeff i‖ + Mη + 1) / ‖P.leadingCoeff‖)]

/-- **Holomorphic inverse branch on critical-value-free discs**: if $P \in \mathbb{C}[z]$ has
degree $\ge 1$, $P'(z_0) \ne 0$, and $R > 0$ satisfies $R \le \|P(z_0) - P(w)\|$ for every
critical point $w$ of $P$, then there exists $h : \mathbb{C} \to \mathbb{C}$ analytic on
`Metric.ball (P.eval z₀) R` such that $h(P(z_0)) = z_0$, $h'(P(z_0)) = (P'(z_0))^{-1}$, and
$P(h(\eta)) = \eta$ for all $\eta \in B(P(z_0), R)$. -/
theorem exists_analyticOnNhd_localInverse_ball {P : ℂ[X]} (hP : 1 ≤ P.natDegree)
    {z₀ : ℂ} (hz₀ : P.derivative.eval z₀ ≠ 0) {R : ℝ} (hR : 0 < R)
    (hcrit : ∀ w : ℂ, P.derivative.eval w = 0 → R ≤ ‖P.eval z₀ - P.eval w‖) :
    ∃ h : ℂ → ℂ, AnalyticOnNhd ℂ h (Metric.ball (P.eval z₀) R) ∧
      h (P.eval z₀) = z₀ ∧ deriv h (P.eval z₀) = (P.derivative.eval z₀)⁻¹ ∧
      ∀ η ∈ Metric.ball (P.eval z₀) R, P.eval (h η) = η := by
  let G : ℂ → ℂ → ℂ := fun η w ↦ P.eval w - η
  have hG_an : AnalyticOnNhd ℂ (Function.uncurry G) Set.univ := fun p _ ↦
    ((AnalyticOnNhd.eval_polynomial P p.2 (Set.mem_univ _)).comp analyticAt_snd).sub analyticAt_fst
  have hderivG : ∀ η w, deriv (G η) w = P.derivative.eval w := fun η w ↦ by
    have hd : HasDerivAt (fun x ↦ P.eval x - η) (P.derivative.eval w) w := by
      simpa using (P.hasDerivAt w).sub_const η
    exact hd.deriv
  obtain ⟨h₀, U₀, V₀, hU₀, hV₀, hη₀U, hz₀V, hh₀_an, hh₀_val, himp₀⟩ :=
    Complex.exists_analyticAt_implicit_of_deriv_ne_zero hG_an (sub_self (P.eval z₀))
      (by rw [hderivG]; exact hz₀)
  have hcont_in : TauCeti.ContinuesInside h₀ (Metric.ball (P.eval z₀) R) (P.eval z₀) := by
    refine TauCeti.ContinuesInside.of_forall fun γ hγ hγU hγ0 ↦ ?_
    let Mη : ℝ := ‖P.eval z₀‖ + R
    obtain ⟨M, hM⟩ := exists_norm_bound_polynomial_sub hP Mη
    have hγ_bdd : ∀ t : I, ‖γ t‖ ≤ Mη := fun t ↦ by
      have ht := mem_ball_iff_norm.mp (hγU t)
      have := norm_add_le (γ t - P.eval z₀) (P.eval z₀)
      simpa [Mη] using this.trans (by linarith)
    have hbound : ∀ t : I, ∀ w : ℂ, G (γ t) w = 0 → ‖w‖ ≤ M ∧ deriv (G (γ t)) w ≠ 0 := by
      intro t w hGw
      refine ⟨hM (γ t) w (hγ_bdd t) hGw, ?_⟩
      rw [hderivG]
      intro hPw
      have hle := hcrit w hPw
      have hlt : ‖P.eval z₀ - γ t‖ < R := by simpa [mem_ball, dist_eq_norm'] using hγU t
      have heq : P.eval w = γ t := sub_eq_zero.mp hGw
      rw [heq] at hle
      linarith
    obtain ⟨u, h₁, _, _, _, hh₁_an, hh₁_val, hh₁_eq, hcont⟩ :=
      Complex.exists_continuous_lift_and_continuesAlong hG_an hγ
        (by rw [hγ0]; exact sub_self (P.eval z₀)) hbound
    have hev0 : h₁ =ᶠ[𝓝 (γ 0)] h₀ := by
      have hV_nhds : h₁ ⁻¹' V₀ ∈ 𝓝 (γ 0) :=
        hh₁_an.continuousAt.preimage_mem_nhds (hh₁_val.symm ▸ hV₀.mem_nhds hz₀V)
      filter_upwards [hγ0 ▸ hU₀.mem_nhds hη₀U, hV_nhds, hh₁_eq] with η hηU hηV hGη
      exact (himp₀ η hηU (h₁ η) hηV).mp hGη
    exact hcont.congr hev0
  have hsc : IsSimplyConnected (Metric.ball (P.eval z₀) R) :=
    have : ContractibleSpace (Metric.ball (P.eval z₀) R) := contractibleSpace_ball hR
    SimplyConnectedSpace.ofContractible _
  obtain ⟨h, hh_an, hh_eq⟩ :=
    hcont_in.exists_analyticOnNhd isOpen_ball hsc (mem_ball_self hR)
  have hh_val : h (P.eval z₀) = z₀ := hh_eq.eq_of_nhds.trans hh₀_val
  have hP_comp_ev : (fun η ↦ P.eval (h η)) =ᶠ[𝓝 (P.eval z₀)] id := by
    have hV_nhds : h ⁻¹' V₀ ∈ 𝓝 (P.eval z₀) :=
      (hh_an _ (mem_ball_self hR)).continuousAt.preimage_mem_nhds (hh_val.symm ▸ hV₀.mem_nhds hz₀V)
    filter_upwards [hU₀.mem_nhds hη₀U, hV_nhds, hh_eq] with η hηU hηV hη_eq
    have hh₀_ev : h₀ η ∈ V₀ := hη_eq ▸ hηV
    exact sub_eq_zero.mp ((himp₀ η hηU (h₀ η) hh₀_ev).mpr rfl) |> fun h1 ↦ by rwa [hη_eq]
  have hP_comp_eq : ∀ η ∈ Metric.ball (P.eval z₀) R, P.eval (h η) = η := by
    have hcomp_an : AnalyticOnNhd ℂ (fun η ↦ P.eval (h η)) (Metric.ball (P.eval z₀) R) :=
      fun η hη ↦ (AnalyticOnNhd.eval_polynomial P (h η) (Set.mem_univ _)).comp (hh_an η hη)
    exact hcomp_an.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_id
      (convex_ball (P.eval z₀) R).isPreconnected (mem_ball_self hR) hP_comp_ev
  have hh_deriv : deriv h (P.eval z₀) = (P.derivative.eval z₀)⁻¹ := by
    have hd_comp : HasDerivAt (fun η ↦ P.eval (h η))
        (P.derivative.eval (h (P.eval z₀)) * deriv h (P.eval z₀)) (P.eval z₀) :=
      (P.hasDerivAt _).comp (P.eval z₀) (hh_an _ (mem_ball_self hR)).differentiableAt.hasDerivAt
    have hd_id : HasDerivAt (fun η ↦ P.eval (h η)) 1 (P.eval z₀) :=
      (hasDerivAt_id (P.eval z₀)).congr_of_eventuallyEq hP_comp_ev
    have h1 := hd_comp.unique hd_id
    rw [hh_val] at h1
    exact eq_inv_of_mul_eq_one_right h1
  exact ⟨h, hh_an, hh_val, hh_deriv, hP_comp_eq⟩

private lemma revPoly_eval_eq (Q : ℂ[X]) {h : ℂ} (hh : h ≠ 0) :
    (∑ j ∈ Finset.range (Q.natDegree + 1), C (Q.coeff j) * X ^ (Q.natDegree - j)).eval h =
      h ^ Q.natDegree * Q.eval h⁻¹ := by
  rw [← coe_evalRingHom, map_sum]
  conv_rhs => rw [eval_eq_sum_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_le : j ≤ Q.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  simp only [coe_evalRingHom, eval_mul, eval_C, eval_pow, eval_X]
  have hpow : h ^ Q.natDegree * h⁻¹ ^ j = h ^ (Q.natDegree - j) := by
    rw [inv_pow, ← pow_sub_mul_pow h hj_le, mul_assoc, mul_inv_cancel₀ (pow_ne_zero j hh),
      mul_one]
  calc Q.coeff j * h ^ (Q.natDegree - j)
      = Q.coeff j * (h ^ Q.natDegree * h⁻¹ ^ j) := by rw [← hpow]
    _ = h ^ Q.natDegree * (Q.coeff j * h⁻¹ ^ j) := by ring

private lemma revPoly_deriv_eval_eq (Q : ℂ[X]) (hQdeg : 2 ≤ Q.natDegree) {h : ℂ} (hh : h ≠ 0) :
    (∑ j ∈ Finset.range (Q.natDegree + 1),
        C (Q.coeff j) * X ^ (Q.natDegree - j)).derivative.eval h =
      (Q.natDegree : ℂ) * h ^ (Q.natDegree - 1) * Q.eval h⁻¹ -
        h ^ (Q.natDegree - 2) * Q.derivative.eval h⁻¹ := by
  let Rpoly : ℂ[X] := ∑ j ∈ Finset.range (Q.natDegree + 1), C (Q.coeff j) * X ^ (Q.natDegree - j)
  have hd_R : HasDerivAt (fun z ↦ Rpoly.eval z) (Rpoly.derivative.eval h) h := Rpoly.hasDerivAt h
  have hd_rhs : HasDerivAt (fun z ↦ z ^ Q.natDegree * Q.eval z⁻¹)
      ((Q.natDegree : ℂ) * h ^ (Q.natDegree - 1) * Q.eval h⁻¹ +
        h ^ Q.natDegree * (Q.derivative.eval h⁻¹ * -(h ^ 2)⁻¹)) h := by
    have hd1 : HasDerivAt (fun z : ℂ ↦ z ^ Q.natDegree)
        ((Q.natDegree : ℂ) * h ^ (Q.natDegree - 1)) h :=
      hasDerivAt_pow Q.natDegree h
    have hd2 : HasDerivAt (fun z : ℂ ↦ Q.eval z⁻¹) (Q.derivative.eval h⁻¹ * -(h ^ 2)⁻¹) h :=
      HasDerivAt.comp (h₂ := fun x : ℂ ↦ Q.eval x) (h := fun y : ℂ ↦ y⁻¹) h
        (Q.hasDerivAt h⁻¹) (hasDerivAt_inv hh)
    exact hd1.mul hd2
  have hev : (fun z ↦ z ^ Q.natDegree * Q.eval z⁻¹) =ᶠ[𝓝 h] (fun z ↦ Rpoly.eval z) := by
    filter_upwards [isOpen_ne.mem_nhds hh] with z hz
    exact (revPoly_eval_eq Q hz).symm
  have huniq := hd_R.unique (hd_rhs.congr_of_eventuallyEq hev.symm)
  have hpow2 : h ^ Q.natDegree = h ^ (Q.natDegree - 2) * h ^ 2 := by
    rw [← pow_add, Nat.sub_add_cancel hQdeg]
  have hterm : h ^ Q.natDegree * (Q.derivative.eval h⁻¹ * -(h ^ 2)⁻¹) =
      -(h ^ (Q.natDegree - 2) * Q.derivative.eval h⁻¹) := by
    calc h ^ Q.natDegree * (Q.derivative.eval h⁻¹ * -(h ^ 2)⁻¹)
        = (h ^ (Q.natDegree - 2) * h ^ 2) * (Q.derivative.eval h⁻¹ * -(h ^ 2)⁻¹) := by
            rw [hpow2]
      _ = -(h ^ (Q.natDegree - 2) * Q.derivative.eval h⁻¹) := by
            field_simp [pow_ne_zero 2 hh]
  linear_combination huniq + hterm

/-- **Dubinin--Sugawa algebro-analytic lift**: for a normalized polynomial
$Q(w) = w + a_2 w^2 + \dots + a_n w^n$ of degree $n \ge 2$ and any $t > \max_{Q'(w)=0} |Q(w)|$,
the equation $t u^n = R(\eta u)$ admits a holomorphic nonvanishing solution $u$ on $B(0, 1)$
whose rescaled map $g(\eta) = \eta u(\eta) / u(0)$ belongs to $\mathcal{S}$ and omits
$(u(0) w)^{-1}$ for every critical point $w$ of $Q$. -/
theorem exists_analyticOnNhd_dubininSugawa_lift {Q : ℂ[X]} (hQdeg : 2 ≤ Q.natDegree)
    (hQ0 : Q.eval 0 = 0) (hQ1 : Q.derivative.eval 0 = 1) {t : ℝ} (ht : 0 < t)
    (hcrit : ∀ w : ℂ, Q.derivative.eval w = 0 → ‖Q.eval w‖ < t) :
    ∃ u : ℂ → ℂ, AnalyticOnNhd ℂ u (Metric.ball 0 1) ∧
      u 0 ≠ 0 ∧ u 0 ^ Q.natDegree = Q.coeff Q.natDegree / (t : ℂ) ∧
      (∀ η ∈ Metric.ball 0 1, u η ≠ 0) ∧
      Complex.IsSchlicht (fun η ↦ η * u η / u 0) ∧
      (∀ w : ℂ, Q.derivative.eval w = 0 →
        w ≠ 0 ∧ (u 0 * w)⁻¹ ∉ (fun η ↦ η * u η / u 0) '' Metric.ball 0 1) := by
  let n : ℕ := Q.natDegree
  have hn_pos : 0 < n := lt_of_lt_of_le (by omega) hQdeg
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
  have hQ_ne : Q ≠ 0 := fun h ↦ by simp [n, h] at hn_pos
  have han_ne : Q.coeff n ≠ 0 := leadingCoeff_ne_zero.mpr hQ_ne
  have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hQ_coeff0 : Q.coeff 0 = 0 := (coeff_zero_eq_eval_zero Q).trans hQ0
  let Rpoly : ℂ[X] := ∑ j ∈ Finset.range (n + 1), C (Q.coeff j) * X ^ (n - j)
  have hR0 : Rpoly.eval 0 = Q.coeff n := by
    dsimp [Rpoly]
    rw [← coe_evalRingHom, map_sum, Finset.sum_eq_single n]
    · simp
    · intro j hj hjn
      have hsub : n - j ≠ 0 := by have := Finset.mem_range.mp hj; omega
      simp [zero_pow hsub]
    · intro hmem; exact False.elim (hmem (Finset.mem_range.mpr (Nat.lt_succ_self n)))
  let G : ℂ → ℂ → ℂ := fun η w ↦ (t : ℂ) * w ^ n - Rpoly.eval (η * w)
  have hG_an : AnalyticOnNhd ℂ (Function.uncurry G) Set.univ := by
    intro p _
    have hmul : AnalyticAt ℂ (fun q : ℂ × ℂ ↦ q.1 * q.2) p := analyticAt_fst.mul analyticAt_snd
    have hev : AnalyticAt ℂ (fun q : ℂ × ℂ ↦ Rpoly.eval (q.1 * q.2)) p := by
      simpa [aeval_def, eval₂_eq_eval_map] using hmul.aeval_polynomial Rpoly
    exact (analyticAt_const.mul (analyticAt_snd.pow n)).sub hev
  have hG_deriv : ∀ η w : ℂ,
      deriv (G η) w = (n : ℂ) * (t : ℂ) * w ^ (n - 1) - η * Rpoly.derivative.eval (η * w) := by
    intro η w
    have hd1 : HasDerivAt (fun z : ℂ ↦ (t : ℂ) * z ^ n) ((n : ℂ) * (t : ℂ) * w ^ (n - 1)) w := by
      simpa [mul_assoc, mul_left_comm, mul_comm] using ((hasDerivAt_pow n w).const_mul (t : ℂ))
    have hd2 : HasDerivAt (fun z : ℂ ↦ Rpoly.eval (η * z))
        (η * Rpoly.derivative.eval (η * w)) w := by
      have hm : HasDerivAt (fun z : ℂ ↦ η * z) η w := by
        simpa using (hasDerivAt_id w).const_mul η
      exact ((Rpoly.hasDerivAt (η * w)).comp w hm).congr_deriv (mul_comm _ _)
    exact (hd1.sub hd2).deriv
  let u₀ : ℂ := Complex.exp (Complex.log (Q.coeff n / (t : ℂ)) / (n : ℂ))
  have hu₀_pow : u₀ ^ n = Q.coeff n / (t : ℂ) := by
    dsimp [u₀]
    rw [← Complex.exp_natCast_mul, mul_div_cancel₀ _ hn_ne, Complex.exp_log
        (div_ne_zero han_ne ht_ne)]
  have hu₀_ne : u₀ ≠ 0 := Complex.exp_ne_zero _
  have hG_root0 : G 0 u₀ = 0 := by
    dsimp [G]
    rw [zero_mul, hR0, hu₀_pow, mul_div_cancel₀ _ ht_ne, sub_self]
  let M : ℝ := max 1 ((∑ j ∈ Finset.range (n + 1), ‖Q.coeff j‖) / t)
  have hG_prop : ∀ η ∈ Metric.closedBall (0 : ℂ) 1, ∀ w : ℂ, G η w = 0 →
      ‖w‖ ≤ M ∧ w ≠ 0 ∧ (η ∈ Metric.ball (0 : ℂ) 1 → deriv (G η) w ≠ 0) ∧
        (η ≠ 0 → Q.eval (η * w)⁻¹ = (t : ℂ) / η ^ n) := by
    intro η hη w hGw
    have hη_le : ‖η‖ ≤ 1 := mem_closedBall_zero_iff.mp hη
    have hw_ne : w ≠ 0 := by
      intro hw0
      rw [hw0] at hGw
      simp only [G, ne_eq, hn_pos.ne', not_false_eq_true, zero_pow, mul_zero, hR0, zero_sub,
        neg_eq_zero] at hGw
      exact han_ne hGw
    have hnorm_bound : ‖w‖ ≤ M := by
      by_cases hw1 : ‖w‖ ≤ 1
      · exact hw1.trans (le_max_left _ _)
      push Not at hw1
      have htw : t * ‖w‖ ^ n = ‖Rpoly.eval (η * w)‖ := by
        have h1 : (t : ℂ) * w ^ n = Rpoly.eval (η * w) := sub_eq_zero.mp hGw
        have h2 := congrArg norm h1
        simpa [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht.le] using h2
      have hR_le : ‖Rpoly.eval (η * w)‖ ≤
          (∑ j ∈ Finset.range (n + 1), ‖Q.coeff j‖) * ‖w‖ ^ (n - 1) := by
        dsimp [Rpoly]
        rw [← coe_evalRingHom, map_sum]
        refine (norm_sum_le _ _).trans ?_
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun j hj ↦ ?_
        rcases eq_or_ne j 0 with rfl | hj0
        · simp [hQ_coeff0]
        · simp only [coe_evalRingHom, eval_mul, eval_C, eval_pow, eval_X, norm_mul, norm_pow]
          have hηw_le : ‖η‖ * ‖w‖ ≤ ‖w‖ :=
            mul_le_of_le_one_left (norm_nonneg w) hη_le
          have hpow1 : (‖η‖ * ‖w‖) ^ (n - j) ≤ ‖w‖ ^ (n - j) :=
            pow_le_pow_left₀ (by positivity) hηw_le _
          have hpow2 : ‖w‖ ^ (n - j) ≤ ‖w‖ ^ (n - 1) :=
            pow_le_pow_right₀ hw1.le (by omega)
          exact mul_le_mul_of_nonneg_left (hpow1.trans hpow2) (norm_nonneg _)
      have hw_pos : 0 < ‖w‖ := zero_lt_one.trans hw1
      have hpow_pos : 0 < ‖w‖ ^ (n - 1) := pow_pos hw_pos _
      have hpow_eq : ‖w‖ ^ n = ‖w‖ * ‖w‖ ^ (n - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hn_pos]
      have hmul_le : t * ‖w‖ * ‖w‖ ^ (n - 1) ≤
          (∑ j ∈ Finset.range (n + 1), ‖Q.coeff j‖) * ‖w‖ ^ (n - 1) := by
        linarith [htw, hR_le, show t * ‖w‖ ^ n = t * ‖w‖ * ‖w‖ ^ (n - 1) by rw [hpow_eq]; ring]
      have hle1 : t * ‖w‖ ≤ ∑ j ∈ Finset.range (n + 1), ‖Q.coeff j‖ :=
        le_of_mul_le_mul_right hmul_le hpow_pos
      have hle2 : ‖w‖ ≤ (∑ j ∈ Finset.range (n + 1), ‖Q.coeff j‖) / t :=
        (le_div_iff₀ ht).mpr (by linarith)
      exact hle2.trans (le_max_right _ _)
    have hQ_eq : η ≠ 0 → Q.eval (η * w)⁻¹ = (t : ℂ) / η ^ n := by
      intro hη0
      have hh_ne : η * w ≠ 0 := mul_ne_zero hη0 hw_ne
      have h1 : (t : ℂ) * w ^ n = (η * w) ^ n * Q.eval (η * w)⁻¹ := by
        calc (t : ℂ) * w ^ n = Rpoly.eval (η * w) := sub_eq_zero.mp hGw
          _ = (η * w) ^ n * Q.eval (η * w)⁻¹ := revPoly_eval_eq Q hh_ne
      rw [mul_pow] at h1
      have hwn : w ^ n ≠ 0 := pow_ne_zero n hw_ne
      have hηn : η ^ n ≠ 0 := pow_ne_zero n hη0
      have h2 : (t : ℂ) = η ^ n * Q.eval (η * w)⁻¹ := by
        apply mul_right_cancel₀ hwn
        linear_combination h1
      exact eq_div_of_mul_eq hηn (by linear_combination -h2)
    refine ⟨hnorm_bound, hw_ne, fun hη_ball ↦ ?_, hQ_eq⟩
    rcases eq_or_ne η 0 with rfl | hη0
    · rw [hG_deriv, zero_mul, sub_zero]
      exact mul_ne_zero (mul_ne_zero hn_ne ht_ne) (pow_ne_zero _ hw_ne)
    · have hh_ne : η * w ≠ 0 := mul_ne_zero hη0 hw_ne
      have hQw_eq := hQ_eq hη0
      have hη_norm_pos : 0 < ‖η‖ := norm_pos_iff.mpr hη0
      have hη_lt1 : ‖η‖ < 1 := mem_ball_zero_iff.mp hη_ball
      have hη_pow_lt1 : ‖η‖ ^ n < 1 := pow_lt_one₀ hη_norm_pos.le hη_lt1 hn_pos.ne'
      have hη_pow_pos : 0 < ‖η‖ ^ n := pow_pos hη_norm_pos n
      have hQ_gt : t < ‖Q.eval (η * w)⁻¹‖ := by
        rw [hQw_eq, norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht.le,
          lt_div_iff₀ hη_pow_pos]
        nlinarith
      have hQd_ne : Q.derivative.eval (η * w)⁻¹ ≠ 0 := fun h0 ↦
        not_lt_of_ge (hcrit _ h0).le hQ_gt
      have hR' : Rpoly.derivative.eval (η * w) =
          (n : ℂ) * (η * w) ^ (n - 1) * Q.eval (η * w)⁻¹ -
            (η * w) ^ (n - 2) * Q.derivative.eval (η * w)⁻¹ :=
        revPoly_deriv_eval_eq Q hQdeg hh_ne
      have hcancel : η * ((n : ℂ) * (η * w) ^ (n - 1) * Q.eval (η * w)⁻¹) =
          (n : ℂ) * (t : ℂ) * w ^ (n - 1) := by
        rw [mul_pow, hQw_eq]
        have hη_pow : η * η ^ (n - 1) = η ^ n := by
          rw [← pow_succ', Nat.sub_add_cancel hn_pos]
        have hηn : η ^ n ≠ 0 := pow_ne_zero n hη0
        calc η * ((n : ℂ) * (η ^ (n - 1) * w ^ (n - 1)) * ((t : ℂ) / η ^ n))
            = (n : ℂ) * (t : ℂ) * w ^ (n - 1) * ((η * η ^ (n - 1)) / η ^ n) := by ring
          _ = (n : ℂ) * (t : ℂ) * w ^ (n - 1) * (η ^ n / η ^ n) := by rw [hη_pow]
          _ = (n : ℂ) * (t : ℂ) * w ^ (n - 1) := by rw [div_self hηn, mul_one]
      have hderiv_eq : deriv (G η) w =
          η * (η * w) ^ (n - 2) * Q.derivative.eval (η * w)⁻¹ := by
        rw [hG_deriv, hR', mul_sub, hcancel]
        ring
      rw [hderiv_eq]
      exact mul_ne_zero (mul_ne_zero hη0 (pow_ne_zero _ hh_ne)) hQd_ne
  obtain ⟨h₀, U₀, V₀, hU₀, hV₀, h0U₀, hu₀V₀, hh₀_an, hh₀_val, himp₀⟩ :=
    Complex.exists_analyticAt_implicit_of_deriv_ne_zero hG_an hG_root0
      ((hG_prop 0 (mem_closedBall_self zero_le_one) u₀ hG_root0).2.2.1
        (mem_ball_self one_pos))
  have hcont_in : TauCeti.ContinuesInside h₀ (Metric.ball (0 : ℂ) 1) 0 := by
    refine TauCeti.ContinuesInside.of_forall fun γ hγ hγU hγ0 ↦ ?_
    have hbound : ∀ s : I, ∀ w : ℂ, G (γ s) w = 0 → ‖w‖ ≤ M ∧ deriv (G (γ s)) w ≠ 0 := by
      intro s w hGs
      have hp := hG_prop (γ s) (ball_subset_closedBall (hγU s)) w hGs
      exact ⟨hp.1, hp.2.2.1 (hγU s)⟩
    obtain ⟨_, h₁, _, _, _, hh₁_an, hh₁_val, hh₁_eq, hcont⟩ :=
      Complex.exists_continuous_lift_and_continuesAlong hG_an hγ (by simpa [hγ0] using hG_root0)
        hbound
    have hev0 : h₁ =ᶠ[𝓝 (γ 0)] h₀ := by
      have hV_nhds : h₁ ⁻¹' V₀ ∈ 𝓝 (γ 0) :=
        hh₁_an.continuousAt.preimage_mem_nhds (hh₁_val.symm ▸ hV₀.mem_nhds hu₀V₀)
      filter_upwards [hγ0 ▸ hU₀.mem_nhds h0U₀, hV_nhds, hh₁_eq] with η hηU hηV hGη
      exact (himp₀ η hηU (h₁ η) hηV).mp hGη
    exact hcont.congr hev0
  have hsc : IsSimplyConnected (Metric.ball (0 : ℂ) 1) :=
    have : ContractibleSpace (Metric.ball (0 : ℂ) 1) := contractibleSpace_ball one_pos
    SimplyConnectedSpace.ofContractible _
  obtain ⟨u, hu_an, hu_eq⟩ :=
    hcont_in.exists_analyticOnNhd isOpen_ball hsc (mem_ball_self one_pos)
  have hu_val0 : u 0 = u₀ := hu_eq.eq_of_nhds.trans hh₀_val
  have hG_ev : (fun η ↦ G η (u η)) =ᶠ[𝓝 (0 : ℂ)] 0 := by
    have hV_nhds : u ⁻¹' V₀ ∈ 𝓝 (0 : ℂ) :=
      (hu_an _ (mem_ball_self one_pos)).continuousAt.preimage_mem_nhds
        (hu_val0.symm ▸ hV₀.mem_nhds hu₀V₀)
    filter_upwards [hU₀.mem_nhds h0U₀, hV_nhds, hu_eq] with η hηU hηV hη_eq
    have hh₀_ev : h₀ η ∈ V₀ := hη_eq ▸ hηV
    have hG0 := (himp₀ η hηU (h₀ η) hh₀_ev).mpr rfl
    change G η (u η) = 0
    rwa [hη_eq]
  have hG_eq : ∀ η ∈ Metric.ball (0 : ℂ) 1, G η (u η) = 0 := by
    have hG_comp_an : AnalyticOnNhd ℂ (fun η ↦ G η (u η)) (Metric.ball (0 : ℂ) 1) := fun η hη ↦
      (hG_an (η, u η) (Set.mem_univ _)).comp₂ analyticAt_id (hu_an η hη)
    exact hG_comp_an.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      (convex_ball (0 : ℂ) 1).isPreconnected (mem_ball_self one_pos) hG_ev
  have hu_ne : ∀ η ∈ Metric.ball (0 : ℂ) 1, u η ≠ 0 := fun η hη ↦
    (hG_prop η (ball_subset_closedBall hη) (u η) (hG_eq η hη)).2.1
  let H : ℂ → ℂ := fun η ↦ η * u η
  let g : ℂ → ℂ := fun η ↦ H η / u 0
  have hH_inj : Set.InjOn H (Metric.ball 0 1) := by
    intro η₁ hη₁ η₂ hη₂ hHeq
    rcases eq_or_ne η₁ 0 with rfl | hη₁0
    · have h0 : η₂ * u η₂ = 0 := by simpa [H] using hHeq.symm
      exact (mul_eq_zero.mp h0).resolve_right (hu_ne η₂ hη₂) |>.symm
    · have hη₂0 : η₂ ≠ 0 := by
        intro h2
        rw [h2] at hHeq
        have h0 : η₁ * u η₁ = 0 := by simpa [H] using hHeq
        exact hη₁0 ((mul_eq_zero.mp h0).resolve_right (hu_ne η₁ hη₁))
      have hu_pow_eq : u η₁ ^ n = u η₂ ^ n := by
        have h1 : (t : ℂ) * u η₁ ^ n = Rpoly.eval (H η₁) := sub_eq_zero.mp (hG_eq η₁ hη₁)
        have h2 : (t : ℂ) * u η₂ ^ n = Rpoly.eval (H η₂) := sub_eq_zero.mp (hG_eq η₂ hη₂)
        rw [hHeq, ← h2] at h1
        exact mul_left_cancel₀ ht_ne h1
      let ζ : ℂ := η₂ / η₁
      have hζ_mul : ζ * η₁ = η₂ := div_mul_cancel₀ η₂ hη₁0
      have hu_ζ : u η₁ = ζ * u η₂ := by
        have h1 : η₁ * u η₁ = (ζ * η₁) * u η₂ := by simpa [H, hζ_mul] using hHeq
        exact mul_left_cancel₀ hη₁0 (by linear_combination h1)
      have hζ_pow : ζ ^ n = 1 := by
        have h1 : (ζ * u η₂) ^ n = u η₂ ^ n := hu_ζ ▸ hu_pow_eq
        rw [mul_pow] at h1
        exact mul_right_cancel₀ (pow_ne_zero n (hu_ne η₂ hη₂)) (by simpa using h1)
      have hζ_norm : ‖ζ‖ = 1 := by
        have h1 : ‖ζ‖ ^ n = 1 ^ n := by rw [← norm_pow, hζ_pow, norm_one, one_pow]
        exact (pow_left_inj₀ (norm_nonneg ζ) zero_le_one hn_pos.ne').mp h1
      let uTilde : ℂ → ℂ := fun η ↦ ζ * u (ζ * η)
      have huTilde_an : AnalyticOnNhd ℂ uTilde (Metric.ball (0 : ℂ) 1) := by
        intro η hη
        have hζη : ζ * η ∈ Metric.ball (0 : ℂ) 1 := by
          rw [mem_ball_zero_iff, norm_mul, hζ_norm, one_mul]
          exact mem_ball_zero_iff.mp hη
        exact analyticAt_const.mul ((hu_an (ζ * η) hζη).comp (analyticAt_const.mul analyticAt_id))
      have hGuTilde : ∀ η ∈ Metric.ball (0 : ℂ) 1, G η (uTilde η) = 0 := by
        intro η hη
        have hζη : ζ * η ∈ Metric.ball (0 : ℂ) 1 := by
          rw [mem_ball_zero_iff, norm_mul, hζ_norm, one_mul]
          exact mem_ball_zero_iff.mp hη
        have hGζη := hG_eq (ζ * η) hζη
        dsimp [G, uTilde] at hGζη ⊢
        rw [mul_pow, hζ_pow, mul_left_comm (t : ℂ) 1, one_mul,
          show η * (ζ * u (ζ * η)) = (ζ * η) * u (ζ * η) by ring]
        exact hGζη
      have huTilde_eq_η₁ : uTilde η₁ = u η₁ := by
        dsimp [uTilde]
        rw [hζ_mul, ← hu_ζ]
      obtain ⟨h₁, U₁, V₁, hU₁, hV₁, hη₁U₁, huV₁, _, _, himp₁⟩ :=
        Complex.exists_analyticAt_implicit_of_deriv_ne_zero hG_an (hG_eq η₁ hη₁)
          ((hG_prop η₁ (ball_subset_closedBall hη₁) (u η₁) (hG_eq η₁ hη₁)).2.2.1 hη₁)
      have hev_η₁ : uTilde =ᶠ[𝓝 η₁] u := by
        have hU_mem : U₁ ∩ Metric.ball (0 : ℂ) 1 ∈ 𝓝 η₁ :=
          (hU₁.inter isOpen_ball).mem_nhds ⟨hη₁U₁, hη₁⟩
        have hVu : u ⁻¹' V₁ ∈ 𝓝 η₁ :=
          (hu_an η₁ hη₁).continuousAt.preimage_mem_nhds (hV₁.mem_nhds huV₁)
        have hVuTilde : uTilde ⁻¹' V₁ ∈ 𝓝 η₁ :=
          (huTilde_an η₁ hη₁).continuousAt.preimage_mem_nhds
            (huTilde_eq_η₁.symm ▸ hV₁.mem_nhds huV₁)
        filter_upwards [hU_mem, hVu, hVuTilde] with η ⟨hηU, hηb⟩ hηV hηVTilde
        have h1 := (himp₁ η hηU (uTilde η) hηVTilde).mp (hGuTilde η hηb)
        have h2 := (himp₁ η hηU (u η) hηV).mp (hG_eq η hηb)
        exact h1.trans h2.symm
      have heqOn := huTilde_an.eqOn_of_preconnected_of_eventuallyEq hu_an
        (convex_ball (0 : ℂ) 1).isPreconnected hη₁ hev_η₁
      have h0_eq : ζ * u 0 = u 0 := by
        simpa [uTilde] using heqOn (mem_ball_self one_pos)
      have hζ_one : ζ = 1 := by
        apply mul_right_cancel₀ (hu_val0.symm ▸ hu₀_ne)
        simpa using h0_eq
      rw [← hζ_mul, hζ_one, one_mul]
  have hg_schlicht : Complex.IsSchlicht g := by
    have hu0_ne' : u 0 ≠ 0 := hu_val0.symm ▸ hu₀_ne
    have hH_diff : DifferentiableOn ℂ H (Metric.ball 0 1) := fun η hη ↦
      (analyticAt_id.mul (hu_an η hη)).differentiableAt.differentiableWithinAt
    have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1) := hH_diff.div_const (u 0)
    have hg_inj : Set.InjOn g (Metric.ball 0 1) := fun η₁ hη₁ η₂ hη₂ hgeq ↦
      hH_inj hη₁ hη₂ (by
        have h1 : H η₁ / u 0 = H η₂ / u 0 := hgeq
        exact (div_left_inj₀ hu0_ne').mp h1)
    have hg0 : g 0 = 0 := by simp [g, H]
    have hg_deriv : deriv g 0 = 1 := by
      have hdH : HasDerivAt H (u 0) 0 := by
        have hdu := (hu_an 0 (mem_ball_self one_pos)).differentiableAt.hasDerivAt
        have hprod := (hasDerivAt_id (0 : ℂ)).mul hdu
        simpa [H, Pi.mul_def] using hprod
      have hdg : HasDerivAt g (u 0 / u 0) 0 := hdH.div_const (u 0)
      rw [div_self hu0_ne'] at hdg
      exact hdg.deriv
    exact Complex.isSchlicht_iff.mpr ⟨hg_diff, hg_inj, hg0, hg_deriv⟩
  refine ⟨u, hu_an, hu_val0.symm ▸ hu₀_ne, hu_val0.symm ▸ hu₀_pow, hu_ne, hg_schlicht, ?_⟩
  intro w hw
  have hw0 : w ≠ 0 := by
    intro h0
    rw [h0, hQ1] at hw
    exact one_ne_zero hw
  refine ⟨hw0, ?_⟩
  rintro ⟨η, hη, hgeq⟩
  have hneq0 : (u 0 * w)⁻¹ ≠ 0 := inv_ne_zero (mul_ne_zero (hu_val0.symm ▸ hu₀_ne) hw0)
  have hη0 : η ≠ 0 := by
    intro h0
    dsimp [g, H] at hgeq
    rw [h0, zero_mul, zero_div] at hgeq
    exact hneq0 hgeq.symm
  have hw_eq : w = (η * u η)⁻¹ := by
    have h1 : η * u η / u 0 = (u 0 * w)⁻¹ := hgeq
    have hu0_ne' : u 0 ≠ 0 := hu_val0.symm ▸ hu₀_ne
    have h2 : η * u η = w⁻¹ := by
      calc η * u η = (η * u η / u 0) * u 0 := by field_simp [hu0_ne']
        _ = (u 0 * w)⁻¹ * u 0 := by rw [h1]
        _ = w⁻¹ := by field_simp [hu0_ne', hw0]
    rw [h2, inv_inv]
  have hQw := (hG_prop η (ball_subset_closedBall hη) (u η) (hG_eq η hη)).2.2.2 hη0
  rw [← hw_eq] at hQw
  have hη_norm_pos : 0 < ‖η‖ := norm_pos_iff.mpr hη0
  have hη_lt1 : ‖η‖ < 1 := mem_ball_zero_iff.mp hη
  have hη_pow_lt1 : ‖η‖ ^ n < 1 := pow_lt_one₀ hη_norm_pos.le hη_lt1 hn_pos.ne'
  have hη_pow_pos : 0 < ‖η‖ ^ n := pow_pos hη_norm_pos n
  have hQ_gt : t < ‖Q.eval w‖ := by
    rw [hQw, norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht.le,
      lt_div_iff₀ hη_pow_pos]
    nlinarith
  exact not_lt_of_ge (hcrit w hw).le hQ_gt

end Polynomial
