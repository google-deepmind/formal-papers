module

public import PaperLib.Dynamics.Meromorphic.Basic
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.Complex.BranchLogRoot
import TauCeti.Analysis.Complex.Conformal.GlobalBranch
import TauCeti.Analysis.Complex.Conformal.ImageSimplyConnected
import TauCeti.Analysis.Complex.Conformal.Inverse.Function
import TauCeti.Analysis.Complex.Conformal.LocalDegree

/-!
# Pole Tracts, Half-Plane Continuation, and Rippon–Stallard Exhaustion

This module constructs and uniformizes pole tracts of meromorphic functions in the Eremenko–Lyubich
class $\mathcal{B}$, and proves the Rippon–Stallard exhaustion of exterior preimages when $\infty$
is not an asymptotic value:

1. Exterior preimages `Dynamics.meroExteriorPreimage` ($W_f(R)$) and pole tracts
   `Dynamics.poleTract` ($U_f(a, R) = \mathrm{connectedComponentIn}\,W_f(R)\,a$), together with
   global continuity of `TauCeti.RiemannSurface.sphereMap` and openness of $W_f(R)$ and $U_f(a, R)$.
2. Global analytic continuation of inverse-branch germs across logarithmic left
   half-planes $H_{R'} = \{\zeta \in \mathbb{C} \mid \mathrm{Re}\,\zeta < -\log R'\}$
   (`Dynamics.exists_analyticOnNhd_halfPlane_inverse`) when $R' > 0$ bounds the finite singular set
   $S_{\mathrm{fin}}(f)$.
3. Biholomorphic uniformization of pole tracts (`Dynamics.exists_poleTract_parametrization` and
   `Dynamics.exists_poleTract_biholomorphism`, corresponding to Mayer–Urbański Lemma 3.1) for
   **all** $f \in \mathcal{B}$, together with compactness of $\overline{U_f(a, R)}$, uniqueness of
   the enclosed pole, simple connectedness, and pairwise disjointness of pole tracts.
4. The Rippon–Stallard pole-tract exhaustion (`Dynamics.meroExteriorPreimage_eq_biUnion_poleTract`,
   `[RS99a, Lemma 2.1]`): $W_f(R) = \bigcup_{a \in \mathcal{P}(f)} U_f(a, R)$ whenever $f \in
   \mathcal{B}$ and $\infty$ is not a meromorphic asymptotic value of $f$.

## Main declarations

* `Dynamics.meroExteriorPreimage`, `Dynamics.poleTract`,
  `Dynamics.continuous_sphereMap_of_meromorphicOn`, `Dynamics.isOpen_meroExteriorPreimage`,
  `Dynamics.isOpen_poleTract`
* `Dynamics.exists_analyticOnNhd_halfPlane_inverse`
* `Dynamics.exists_poleTract_parametrization`, `Dynamics.exists_poleTract_biholomorphism`,
  `Dynamics.isCompact_closure_poleTract`, `Dynamics.isSimplyConnected_poleTract`,
  `Dynamics.poleTract_inter_meromorphicPoles`, `Dynamics.disjoint_poleTract`
* `Dynamics.meroExteriorPreimage_eq_biUnion_poleTract`

## References

* Volker Mayer, Mariusz Urbański, *The exact value of Hausdorff dimension of escaping sets of
  class $\mathcal{B}$ meromorphic functions*, arXiv:2103.02254 (2021) (source licensed under CC
  BY 4.0).
-/

public section

namespace Dynamics

open Filter Metric OnePoint Set Topology ValueDistribution

/-! ### Section 2.1: Exterior Preimages and Pole Tracts -/

section ExteriorAndTract

/-- Meromorphic exterior preimage $W_f(R) := \{z \in \mathbb{C} \mid 0 < m_f(z) \lor
R < \|f_{\mathrm{nf}}(z)\|\}$. -/
noncomputable def meroExteriorPreimage (f : ℂ → ℂ) (R : ℝ) : Set ℂ :=
  {z : ℂ | 0 < poleMultiplicity f z ∨ R < ‖meroEval f z‖}

/-- Definitional formula for `Dynamics.meroExteriorPreimage`. -/
theorem meroExteriorPreimage_def (f : ℂ → ℂ) (R : ℝ) :
    meroExteriorPreimage f R = {z : ℂ | 0 < poleMultiplicity f z ∨ R < ‖meroEval f z‖} := by rfl

/-- Membership characterization for `Dynamics.meroExteriorPreimage`. -/
@[simp, grind =]
theorem mem_meroExteriorPreimage_iff {f : ℂ → ℂ} {R : ℝ} {z : ℂ} :
    z ∈ meroExteriorPreimage f R ↔ 0 < poleMultiplicity f z ∨ R < ‖meroEval f z‖ := by rfl

/-- Every pole of `f` belongs to `meroExteriorPreimage f R` for every `R : ℝ`. -/
theorem meromorphicPoles_subset_meroExteriorPreimage (f : ℂ → ℂ) (R : ℝ) :
    meromorphicPoles f ⊆ meroExteriorPreimage f R := fun _ ha ↦
  mem_meroExteriorPreimage_iff.mpr (Or.inl (mem_meromorphicPoles_iff.mp ha))

/-- `meroExteriorPreimage f R` is antitone in the threshold `R`. -/
theorem antitone_meroExteriorPreimage (f : ℂ → ℂ) : Antitone (meroExteriorPreimage f) :=
  fun _ _ hR _ hz ↦ by
  rw [mem_meroExteriorPreimage_iff] at hz ⊢
  exact hz.imp id (lt_of_le_of_lt hR)

/-- For `f` meromorphic on `ℂ`, `TauCeti.RiemannSurface.sphereMap f : ℂ → OnePoint ℂ` is globally
continuous. -/
theorem continuous_sphereMap_of_meromorphicOn {f : ℂ → ℂ} (hf : MeromorphicOn f Set.univ) :
    Continuous (TauCeti.RiemannSurface.sphereMap f) := by
  have hrs : ∀ z : ℂ, TauCeti.RiemannSurface.MeromorphicAt f z := fun z ↦ by
    rw [TauCeti.RiemannSurface.meromorphicAt_def]; simpa using hf z (mem_univ z)
  exact (TauCeti.RiemannSurface.mdifferentiable_sphereMap hrs).continuous

/-- For `f` meromorphic on `ℂ`, `meroExteriorPreimage f R` is the preimage under `sphereMap f` of
`{∞} ∪ ((↑) '' {w : ℂ | R < ‖w‖})`. -/
theorem meroExteriorPreimage_eq_preimage_sphereMap {f : ℂ → ℂ} (hf : MeromorphicOn f Set.univ)
    (R : ℝ) :
    meroExteriorPreimage f R =
      TauCeti.RiemannSurface.sphereMap f ⁻¹'
        ({(∞ : OnePoint ℂ)} ∪ ((↑) '' {w : ℂ | R < ‖w‖})) := by
  ext z
  rw [mem_meroExteriorPreimage_iff, mem_preimage, mem_union, mem_singleton_iff]
  rcases Nat.eq_zero_or_pos (poleMultiplicity f z) with hz0 | hzpos
  · simp [sphereMap_eq_coe_meroEval hf hz0, hz0]
  · simp [(sphereMap_eq_infty_iff_poleMultiplicity_pos hf z).mpr hzpos, hzpos]

/-- For `f` meromorphic on `ℂ`, `meroExteriorPreimage f R` is open in `ℂ` for every `R : ℝ`. -/
theorem isOpen_meroExteriorPreimage {f : ℂ → ℂ} (hf : MeromorphicOn f Set.univ) (R : ℝ) :
    IsOpen (meroExteriorPreimage f R) := by
  rw [meroExteriorPreimage_eq_preimage_sphereMap hf R]
  have heq : ({(∞ : OnePoint ℂ)} ∪ ((↑) '' {w : ℂ | R < ‖w‖})) =
      (((↑) '' Metric.closedBall (0 : ℂ) R : Set (OnePoint ℂ))ᶜ) := by
    ext p
    induction p using OnePoint.rec with
    | infty => simp
    | coe w => simp [not_le]
  rw [heq]
  exact (((isCompact_closedBall (0 : ℂ) R).image
    OnePoint.continuous_coe).isClosed.isOpen_compl).preimage
    (continuous_sphereMap_of_meromorphicOn hf)

/-- The pole tract $U_f(a, R)$ of $f$ at $a \in \mathbb{C}$ above level $R \in \mathbb{R}$, defined
as `connectedComponentIn (meroExteriorPreimage f R) a`. -/
noncomputable def poleTract (f : ℂ → ℂ) (a : ℂ) (R : ℝ) : Set ℂ :=
  connectedComponentIn (meroExteriorPreimage f R) a

/-- Definitional formula for `Dynamics.poleTract`. -/
theorem poleTract_def (f : ℂ → ℂ) (a : ℂ) (R : ℝ) :
    poleTract f a R = connectedComponentIn (meroExteriorPreimage f R) a := by rfl

/-- Membership characterization for `Dynamics.poleTract`. -/
@[simp, grind =] theorem mem_poleTract_iff {f : ℂ → ℂ} {a z : ℂ} {R : ℝ} :
    z ∈ poleTract f a R ↔ z ∈ connectedComponentIn (meroExteriorPreimage f R) a := by rfl

/-- Every pole tract `poleTract f a R` is contained in `meroExteriorPreimage f R`. -/
theorem poleTract_subset_meroExteriorPreimage (f : ℂ → ℂ) (a : ℂ) (R : ℝ) :
    poleTract f a R ⊆ meroExteriorPreimage f R := by
  rw [poleTract_def]; exact connectedComponentIn_subset _ _

/-- Every pole `a ∈ meromorphicPoles f` belongs to its own tract `poleTract f a R`. -/
theorem self_mem_poleTract {f : ℂ → ℂ} {a : ℂ} (ha : a ∈ meromorphicPoles f) (R : ℝ) :
    a ∈ poleTract f a R := by
  rw [poleTract_def]
  exact mem_connectedComponentIn (meromorphicPoles_subset_meroExteriorPreimage f R ha)

/-- For every pole `a ∈ meromorphicPoles f`, `poleTract f a R` is connected. -/
theorem isConnected_poleTract {f : ℂ → ℂ} {a : ℂ} (ha : a ∈ meromorphicPoles f) (R : ℝ) :
    IsConnected (poleTract f a R) := by
  rw [poleTract_def]
  exact ⟨⟨a, mem_connectedComponentIn (meromorphicPoles_subset_meroExteriorPreimage f R ha)⟩,
    isPreconnected_connectedComponentIn⟩

/-- For `f` meromorphic on `ℂ`, every pole tract `poleTract f a R` is open in `ℂ`. -/
theorem isOpen_poleTract {f : ℂ → ℂ} (hf : MeromorphicOn f Set.univ) (a : ℂ) (R : ℝ) :
    IsOpen (poleTract f a R) := by
  rw [poleTract_def]; exact (isOpen_meroExteriorPreimage hf R).connectedComponentIn

/-- `poleTract f a R` is antitone in `R`. -/
theorem antitone_poleTract (f : ℂ → ℂ) (a : ℂ) : Antitone (poleTract f a) :=
  fun _ _ hR ↦ by
  rw [poleTract_def, poleTract_def]
  exact connectedComponentIn_mono a (antitone_meroExteriorPreimage f hR)

/-- Two pole tracts at the same level `R` are either identical or disjoint. -/
theorem poleTract_eq_or_disjoint (f : ℂ → ℂ) (a₁ a₂ : ℂ) (R : ℝ) :
    poleTract f a₁ R = poleTract f a₂ R ∨ Disjoint (poleTract f a₁ R) (poleTract f a₂ R) := by
  rw [poleTract_def, poleTract_def]
  by_cases hdisj : Disjoint (connectedComponentIn (meroExteriorPreimage f R) a₁)
      (connectedComponentIn (meroExteriorPreimage f R) a₂)
  · exact Or.inr hdisj
  · left
    obtain ⟨z, hz1, hz2⟩ := not_disjoint_iff.mp hdisj
    have h1 := connectedComponentIn_eq hz1
    have h2 := connectedComponentIn_eq hz2
    exact h1.trans h2.symm

/-- Positive witness for `Dynamics.poleTract`: `1 ∈ poleTract (fun z ↦ (z - 1)⁻¹) 1 1`. -/
theorem one_mem_poleTract_inv_sub_one :
    (1 : ℂ) ∈ poleTract (fun z : ℂ ↦ (z - 1)⁻¹) 1 1 :=
  self_mem_poleTract (by simp) 1

/-- Negative witness for `Dynamics.poleTract`: `3 ∉ poleTract (fun z ↦ (z - 1)⁻¹) 1 1`. -/
theorem three_notMem_poleTract_inv_sub_one :
    (3 : ℂ) ∉ poleTract (fun z : ℂ ↦ (z - 1)⁻¹) 1 1 := by
  intro h3
  have hw := mem_meroExteriorPreimage_iff.mp (poleTract_subset_meroExteriorPreimage _ _ _ h3)
  have hnp : (3 : ℂ) ∉ meromorphicPoles (fun z : ℂ ↦ (z - 1)⁻¹) := by simp
  rcases hw with hp | hgt
  · exact hnp (mem_meromorphicPoles_iff.mpr hp)
  · have hnf : meroEval (fun z : ℂ ↦ (z - 1)⁻¹) 3 = ((3 : ℂ) - 1)⁻¹ := by
      have han : AnalyticAt ℂ (fun z : ℂ ↦ (z - 1)⁻¹) 3 :=
        (analyticAt_id.sub analyticAt_const).inv (by norm_num)
      have hm : MeromorphicOn (fun z : ℂ ↦ (z - 1)⁻¹) Set.univ := fun _ _ ↦
        ((analyticAt_id.sub analyticAt_const).meromorphicAt).fun_inv
      have hcoe := sphereMap_eq_coe_meroEval hm (poleMultiplicity_eq_zero_of_analyticAt han)
      rw [TauCeti.RiemannSurface.sphereMap_of_continuousAt han.continuousAt] at hcoe
      exact (OnePoint.coe_eq_coe.mp hcoe).symm
    rw [hnf] at hgt; norm_num at hgt

end ExteriorAndTract

/-! ### Section 2.2: Global Inverse-Branch Continuation on Logarithmic Left Half-Planes -/

section HalfPlaneContinuation

private lemma convex_re_lt (c : ℝ) : Convex ℝ {ζ : ℂ | ζ.re < c} := by
  intro x hx y hy a b ha hb hab
  simp only [mem_ofPred, Complex.add_re, Complex.real_smul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hx hy ⊢
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp only [zero_add] at hab; subst hab; simpa using hy
  · have h1 : a * x.re < a * c := mul_lt_mul_of_pos_left hx ha_pos
    have h2 : b * y.re ≤ b * c := mul_le_mul_of_nonneg_left hy.le hb
    linarith [show a * c + b * c = c by linear_combination c * hab]

private lemma analyticOnNhd_of_differentiableAt {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hf : ∀ z ∈ U, DifferentiableAt ℂ f z) : AnalyticOnNhd ℂ f U :=
  DifferentiableOn.analyticOnNhd (fun z hz ↦ (hf z hz).differentiableWithinAt) hU

private lemma eq_of_clusterPt_nhds {α : Type*} [TopologicalSpace α] [T2Space α] {x y : α}
    (hcl : ClusterPt x (𝓝 y)) : x = y := by
  by_contra hne
  obtain ⟨U₁, U₂, hU₁, hU₂, hx₁, hy₂, hdisj⟩ := t2_separation hne
  have hne_bot : (𝓝 x ⊓ 𝓝 y).NeBot := hcl
  obtain ⟨z, hz₁, hz₂⟩ := Filter.nonempty_of_mem (f := 𝓝 x ⊓ 𝓝 y)
    (Filter.inter_mem_inf (hU₁.mem_nhds hx₁) (hU₂.mem_nhds hy₂))
  exact Set.disjoint_left.mp hdisj hz₁ hz₂

private lemma norm_exp_neg_gt_of_re_lt {R' : ℝ} (hR' : 0 < R') {ζ : ℂ}
    (hζ : ζ.re < -Real.log R') : R' < ‖Complex.exp (-ζ)‖ := by
  rw [Complex.norm_exp, Complex.neg_re, ← Real.exp_log hR']
  exact Real.exp_lt_exp.mpr (by linarith)

private lemma exp_neg_notMem_finiteSingularValues {f : ℂ → ℂ} {R' : ℝ} (hR' : 0 < R')
    (hS : ∀ w ∈ finiteSingularValues f, ‖w‖ ≤ R') {ζ : ℂ} (hζ : ζ.re < -Real.log R') :
    Complex.exp (-ζ) ∉ finiteSingularValues f := fun hmem ↦
  (norm_exp_neg_gt_of_re_lt hR' hζ).not_ge (hS _ hmem)

private lemma exists_local_exp_inverse {f : ℂ → ℂ} (hf : MeromorphicOn f Set.univ) {R' : ℝ}
    (hR' : 0 < R') (hS : ∀ w ∈ finiteSingularValues f, ‖w‖ ≤ R') {ζ₀ z₀ : ℂ}
    (hζ₀ : ζ₀.re < -Real.log R') (hz₀_pole : poleMultiplicity f z₀ = 0)
    (hz₀_eq : meroEval f z₀ = Complex.exp (-ζ₀)) :
    ∃ (U B : Set ℂ) (h : ℂ → ℂ),
      IsOpen U ∧ z₀ ∈ U ∧ IsOpen B ∧ ζ₀ ∈ B ∧
      B ⊆ {ζ : ℂ | ζ.re < -Real.log R'} ∧
      AnalyticOnNhd ℂ h B ∧ h ζ₀ = z₀ ∧
      (∀ ζ ∈ B, h ζ ∈ U ∧ poleMultiplicity f (h ζ) = 0 ∧ meroEval f (h ζ) = Complex.exp (-ζ)) ∧
      (∀ ζ ∈ B, ∀ z ∈ U, meroEval f z = Complex.exp (-ζ) → z = h ζ) := by
  have hnot_cv : meroEval f z₀ ∉ meromorphicCriticalValues f := fun hcv ↦
    exp_neg_notMem_finiteSingularValues hR' hS hζ₀
      (hz₀_eq ▸ mem_finiteSingularValues_iff.mpr (Or.inl hcv))
  have hd_ne : deriv (meroEval f) z₀ ≠ 0 := hf.deriv_meroEval_ne_zero hz₀_pole hnot_cv
  have han0 : AnalyticAt ℂ (meroEval f) z₀ := analyticAt_meroEval hz₀_pole
  obtain ⟨r₁, hr₁, han_ball⟩ := han0.exists_ball_analyticOnNhd
  obtain ⟨W, hW_nhds, hinj_W⟩ := (TauCeti.exists_injOn_nhds_iff_deriv_ne_zero han0).mpr hd_ne
  obtain ⟨r₂, hr₂, hr₂W⟩ := Metric.mem_nhds_iff.mp hW_nhds
  let r : ℝ := min r₁ r₂
  have hr_pos : 0 < r := lt_min hr₁ hr₂
  let U : Set ℂ := Metric.ball z₀ r
  have hU_open : IsOpen U := isOpen_ball
  have hz₀U : z₀ ∈ U := mem_ball_self hr_pos
  have han_U : AnalyticOnNhd ℂ (meroEval f) U :=
    han_ball.mono (ball_subset_ball (min_le_left _ _))
  have hdiff_U : DifferentiableOn ℂ (meroEval f) U := han_U.differentiableOn
  have hinj_U : InjOn (meroEval f) U :=
    hinj_W.mono ((ball_subset_ball (min_le_right _ _)).trans hr₂W)
  let V : Set ℂ := meroEval f '' U
  have hV_open : IsOpen V :=
    TauCeti.isOpen_image_of_differentiableOn_of_injOn hU_open hdiff_U hinj_U
  have hw₀V : Complex.exp (-ζ₀) ∈ V := ⟨z₀, hz₀U, hz₀_eq⟩
  let ψ : ℂ → ℂ := Function.invFunOn (meroEval f) U
  have hψ_an : AnalyticOnNhd ℂ ψ V := (hdiff_U.invFunOn hU_open hinj_U).analyticOnNhd hV_open
  have hH_open : IsOpen {ζ : ℂ | ζ.re < -Real.log R'} :=
    isOpen_lt Complex.continuous_re continuous_const
  have hpre_open : IsOpen ({ζ : ℂ | ζ.re < -Real.log R'} ∩
      (fun ζ : ℂ ↦ Complex.exp (-ζ)) ⁻¹' V) :=
    hH_open.inter (hV_open.preimage (Complex.continuous_exp.comp continuous_neg))
  obtain ⟨ρ, hρ_pos, hB_sub⟩ := Metric.isOpen_iff.mp hpre_open ζ₀ ⟨hζ₀, hw₀V⟩
  let B : Set ℂ := Metric.ball ζ₀ ρ
  let h : ℂ → ℂ := fun ζ ↦ ψ (Complex.exp (-ζ))
  have hh_an : AnalyticOnNhd ℂ h B :=
    analyticOnNhd_of_differentiableAt isOpen_ball fun ζ hζB ↦
      (hψ_an _ (hB_sub hζB).2).differentiableAt.comp ζ differentiableAt_id.neg.cexp
  have hleft : ∀ z ∈ U, ψ (meroEval f z) = z := fun z hz ↦ hinj_U.leftInvOn_invFunOn hz
  have hh_ζ₀ : h ζ₀ = z₀ := by dsimp [h]; rw [← hz₀_eq]; exact hleft z₀ hz₀U
  refine ⟨U, B, h, hU_open, hz₀U, isOpen_ball, mem_ball_self hρ_pos,
    fun ζ hζB ↦ (hB_sub hζB).1, hh_an, hh_ζ₀, fun ζ hζB ↦ ?_, fun ζ _ z hzU hzeq ↦ ?_⟩
  · obtain ⟨z, hzU, hzeq⟩ := (hB_sub hζB).2
    dsimp only at hzeq
    have hhz : h ζ = z := by
      change ψ (Complex.exp (-ζ)) = z
      rw [← hzeq]; exact hleft z hzU
    exact ⟨hhz ▸ hzU, hhz ▸ (analyticAt_meroEval_iff hf).mp (han_U z hzU), hhz ▸ hzeq⟩
  · change z = ψ (Complex.exp (-ζ))
    rw [← hzeq]; exact (hleft z hzU).symm

private lemma continuation_preserves_exp_eq {f : ℂ → ℂ} (hf : MeromorphicOn f Set.univ)
    {c : ℝ → ℂ} (hc : Continuous c) {J : Set ℝ} (hJ : IsPreconnected J) {t₀ : ℝ} (ht₀ : t₀ ∈ J)
    {G : ℝ → ℂ → ℂ} (hG : TauCeti.IsAnalyticContinuationAlong G c J)
    (hp₀ : poleMultiplicity f (G t₀ (c t₀)) = 0)
    (heq₀ : (meroEval f ∘ G t₀) =ᶠ[𝓝 (c t₀)] fun ζ ↦ Complex.exp (-ζ)) :
    ∀ t ∈ J, poleMultiplicity f (G t (c t)) = 0 ∧
      (meroEval f ∘ G t) =ᶠ[𝓝 (c t)] fun ζ ↦ Complex.exp (-ζ) := by
  classical
  let P : ℝ → Bool := fun t ↦
    decide (poleMultiplicity f (G t (c t)) = 0 ∧
      (meroEval f ∘ G t) =ᶠ[𝓝 (c t)] fun ζ ↦ Complex.exp (-ζ))
  suffices hconst : ∀ t ∈ J, P t = P t₀ by
    intro t ht
    exact of_decide_eq_true ((hconst t ht).trans (decide_eq_true ⟨hp₀, heq₀⟩))
  refine fun t ht ↦ hJ.apply_eq_of_eventually_eq (f := P) ?_ ht ht₀
  intro s hs
  by_cases hPs : poleMultiplicity f (G s (c s)) = 0 ∧
      (meroEval f ∘ G s) =ᶠ[𝓝 (c s)] fun ζ ↦ Complex.exp (-ζ)
  · obtain ⟨r₁, hr₁, _⟩ := (hG.analyticAt s hs).exists_ball_analyticOnNhd
    have hnp_open : IsOpen ({z : ℂ | poleMultiplicity f z = 0}) := by
      convert (isClosed_meromorphicPoles hf).isOpen_compl using 1
      ext z; simp [mem_meromorphicPoles_iff]
    have hev_np : ∀ᶠ ζ in 𝓝 (c s), poleMultiplicity f (G s ζ) = 0 :=
      (hG.analyticAt s hs).continuousAt.eventually (hnp_open.mem_nhds hPs.1)
    obtain ⟨r₂, hr₂, hr₂_eq⟩ := Metric.eventually_nhds_iff_ball.mp (hev_np.and hPs.2)
    let r := min r₁ r₂
    have hc_near : ∀ᶠ u in 𝓝[J] s, c u ∈ Metric.ball (c s) r :=
      (hc.continuousAt.eventually
        (Metric.ball_mem_nhds (c s) (lt_min hr₁ hr₂))).filter_mono nhdsWithin_le_nhds
    filter_upwards [hG.locallyEq s hs, hc_near] with u hu_eq hu_ball
    have hu_r₂ : c u ∈ Metric.ball (c s) r₂ := ball_subset_ball (min_le_right _ _) hu_ball
    have hu_np : poleMultiplicity f (G u (c u)) = 0 :=
      hu_eq.eq_of_nhds ▸ (hr₂_eq (c u) hu_r₂).1
    have hu_germ : (meroEval f ∘ G u) =ᶠ[𝓝 (c u)] fun ζ ↦ Complex.exp (-ζ) := by
      refine (hu_eq.fun_comp (meroEval f)).trans ?_
      filter_upwards [isOpen_ball.mem_nhds hu_r₂] with ζ hζ using (hr₂_eq ζ hζ).2
    simp [P, hPs, hu_np, hu_germ]
  · by_contra hnot_ev
    have hfreq_true : ∃ᶠ u in 𝓝[J] s,
        poleMultiplicity f (G u (c u)) = 0 ∧
          (meroEval f ∘ G u) =ᶠ[𝓝 (c u)] fun ζ ↦ Complex.exp (-ζ) := by
      refine (Filter.not_eventually.mp hnot_ev).mono fun u hu ↦ ?_
      simp only [P, decide_eq_false hPs] at hu
      exact of_decide_eq_true (Bool.eq_true_of_ne_false hu)
    obtain ⟨r₁, hr₁, hG_ball⟩ := (hG.analyticAt s hs).exists_ball_analyticOnNhd
    have hc_near : ∀ᶠ u in 𝓝[J] s, c u ∈ Metric.ball (c s) r₁ :=
      (hc.continuousAt.eventually (Metric.ball_mem_nhds (c s) hr₁)).filter_mono nhdsWithin_le_nhds
    have hfreq_both := hfreq_true.and_eventually ((hG.locallyEq s hs).and hc_near)
    have hlhs_cont : ContinuousAt (fun u ↦ TauCeti.RiemannSurface.sphereMap f (G s (c u))) s :=
      (continuous_sphereMap_of_meromorphicOn hf).continuousAt.comp
        ((hG.analyticAt s hs).continuousAt.comp hc.continuousAt)
    have hrhs_cont : ContinuousAt (fun u ↦ (Complex.exp (-c u) : OnePoint ℂ)) s :=
      OnePoint.continuous_coe.continuousAt.comp
        (Complex.continuous_exp.continuousAt.comp hc.continuousAt.neg)
    have hfreq_sphere : ∃ᶠ u in 𝓝[J] s,
        TauCeti.RiemannSurface.sphereMap f (G s (c u)) = (Complex.exp (-c u) : OnePoint ℂ) := by
      refine hfreq_both.mono fun u ⟨⟨hu_np, hu_germ⟩, hu_eq, _⟩ ↦ ?_
      rw [hu_eq.symm.eq_of_nhds, sphereMap_eq_coe_meroEval hf hu_np]
      exact congrArg OnePoint.some hu_germ.eq_of_nhds
    have hsphere_eq :
        TauCeti.RiemannSurface.sphereMap f (G s (c s)) = (Complex.exp (-c s) : OnePoint ℂ) := by
      by_contra hne
      obtain ⟨U₁, U₂, hU₁, hU₂, hx₁, hx₂, hdisj⟩ := t2_separation hne
      have hev₁ : ∀ᶠ u in 𝓝[J] s, TauCeti.RiemannSurface.sphereMap f (G s (c u)) ∈ U₁ :=
        (hlhs_cont.eventually (hU₁.mem_nhds hx₁)).filter_mono nhdsWithin_le_nhds
      have hev₂ : ∀ᶠ u in 𝓝[J] s, (Complex.exp (-c u) : OnePoint ℂ) ∈ U₂ :=
        (hrhs_cont.eventually (hU₂.mem_nhds hx₂)).filter_mono nhdsWithin_le_nhds
      obtain ⟨u, hsp, hu₁, hu₂⟩ := (hfreq_sphere.and_eventually (hev₁.and hev₂)).exists
      exact Set.disjoint_left.mp hdisj hu₁ (hsp ▸ hu₂)
    have hs_np : poleMultiplicity f (G s (c s)) = 0 := by
      by_contra hpos
      exact OnePoint.coe_ne_infty _ (hsphere_eq.symm.trans
        ((sphereMap_eq_infty_iff_poleMultiplicity_pos hf (G s (c s))).mpr
          (Nat.pos_of_ne_zero hpos)))
    obtain ⟨r_f, hr_f, hf_ball⟩ := (analyticAt_meroEval hs_np).exists_ball_analyticOnNhd
    obtain ⟨r₂, hr₂, hr₂_sub⟩ := Metric.eventually_nhds_iff_ball.mp
      ((hG.analyticAt s hs).continuousAt.eventually (Metric.ball_mem_nhds _ hr_f))
    let r := min r₁ r₂
    have hr_pos : 0 < r := lt_min hr₁ hr₂
    have hcomp_an : AnalyticOnNhd ℂ (meroEval f ∘ G s) (Metric.ball (c s) r) := fun ζ hζ ↦
      (hf_ball _ (hr₂_sub ζ (ball_subset_ball (min_le_right _ _) hζ))).comp
        (hG_ball ζ (ball_subset_ball (min_le_left _ _) hζ))
    have hexp_an : AnalyticOnNhd ℂ (fun ζ : ℂ ↦ Complex.exp (-ζ)) (Metric.ball (c s) r) :=
      analyticOnNhd_of_differentiableAt isOpen_ball fun _ _ ↦ differentiableAt_id.neg.cexp
    have hc_r : ∀ᶠ u in 𝓝[J] s, c u ∈ Metric.ball (c s) r :=
      (hc.continuousAt.eventually
        (Metric.ball_mem_nhds (c s) hr_pos)).filter_mono nhdsWithin_le_nhds
    obtain ⟨u, ⟨⟨_, hu_germ⟩, hu_eq, _⟩, hu_in_r⟩ := (hfreq_both.and_eventually hc_r).exists
    have hgerm_u : (meroEval f ∘ G s) =ᶠ[𝓝 (c u)] fun ζ ↦ Complex.exp (-ζ) :=
      (hu_eq.symm.fun_comp (meroEval f)).trans hu_germ
    exact hPs ⟨hs_np, TauCeti.eventuallyEq_nhds_of_analyticOnNhd_ball hcomp_an hexp_an hu_in_r
      (mem_ball_self hr_pos) hgerm_u⟩

/-- **Global inverse-branch continuation on logarithmic left half-planes.** Let `f` be meromorphic
on `ℂ` and let `R' > 0` satisfy `∀ w ∈ finiteSingularValues f, ‖w‖ ≤ R'`. Set
`H := {ζ : ℂ | ζ.re < -Real.log R'}`. Given `ζ₀ ∈ H` and a non-pole `z₀ : ℂ` with
`meroEval f z₀ = Complex.exp (-ζ₀)`, there exists a unique analytic map `F : ℂ → ℂ` on `H` with
`F ζ₀ = z₀` and `meroEval f (F ζ) = Complex.exp (-ζ)` (avoiding poles everywhere on `H`); moreover,
`F` agrees near `ζ₀` with any analytic germ `g₀` satisfying `g₀ ζ₀ = z₀` and
`meroEval f ∘ g₀ =ᶠ[𝓝 ζ₀] (fun ζ ↦ Complex.exp (-ζ))`. -/
theorem exists_analyticOnNhd_halfPlane_inverse {f : ℂ → ℂ} (hf : MeromorphicOn f Set.univ)
    {R' : ℝ} (hR' : 0 < R') (hS : ∀ w ∈ finiteSingularValues f, ‖w‖ ≤ R') {ζ₀ z₀ : ℂ}
    (hζ₀ : ζ₀.re < -Real.log R') (hz₀_pole : poleMultiplicity f z₀ = 0)
    (hz₀_eq : meroEval f z₀ = Complex.exp (-ζ₀)) :
    ∃ F : ℂ → ℂ,
      AnalyticOnNhd ℂ F {ζ : ℂ | ζ.re < -Real.log R'} ∧
      F ζ₀ = z₀ ∧
      (∀ ζ : ℂ, ζ.re < -Real.log R' →
        poleMultiplicity f (F ζ) = 0 ∧ meroEval f (F ζ) = Complex.exp (-ζ)) ∧
      (∀ g₀ : ℂ → ℂ, AnalyticAt ℂ g₀ ζ₀ → g₀ ζ₀ = z₀ →
        (meroEval f ∘ g₀) =ᶠ[𝓝 ζ₀] (fun ζ ↦ Complex.exp (-ζ)) → F =ᶠ[𝓝 ζ₀] g₀) ∧
      (∀ G : ℂ → ℂ, AnalyticOnNhd ℂ G {ζ : ℂ | ζ.re < -Real.log R'} → G ζ₀ = z₀ →
        (∀ ζ : ℂ, ζ.re < -Real.log R' → meroEval f (G ζ) = Complex.exp (-ζ)) →
        EqOn G F {ζ : ℂ | ζ.re < -Real.log R'}) := by
  let H : Set ℂ := {ζ : ℂ | ζ.re < -Real.log R'}
  have hH_open : IsOpen H := isOpen_lt Complex.continuous_re continuous_const
  have hH_conv : Convex ℝ H := convex_re_lt (-Real.log R')
  have hH_sc : IsSimplyConnected H := by
    have : ContractibleSpace H := hH_conv.contractibleSpace ⟨ζ₀, hζ₀⟩
    exact SimplyConnectedSpace.ofContractible H
  obtain ⟨U₀, B₀, g₀, hU₀_open, hz₀_U₀, hB₀_open, hζ₀B₀, _, hg₀_an_B₀, hg₀_z₀, hg₀_spec,
    hg₀_uniq⟩ := exists_local_exp_inverse hf hR' hS hζ₀ hz₀_pole hz₀_eq
  have hg₀_an : AnalyticAt ℂ g₀ ζ₀ := hg₀_an_B₀ ζ₀ hζ₀B₀
  have hg₀_eq : (meroEval f ∘ g₀) =ᶠ[𝓝 ζ₀] fun ζ ↦ Complex.exp (-ζ) := by
    filter_upwards [hB₀_open.mem_nhds hζ₀B₀] with ζ hζ using (hg₀_spec ζ hζ).2.2
  have hcont_inside : TauCeti.ContinuesInside g₀ H ζ₀ := by
    refine TauCeti.ContinuesInside.of_forall fun c hc hcH hc0 ↦ ?_
    let c' : ℝ → ℂ := fun t ↦ c (projIcc (0 : ℝ) 1 zero_le_one t)
    have hc'_cont : Continuous c' := hc.comp continuous_projIcc
    have hc'_H : ∀ t : ℝ, c' t ∈ H := fun _ ↦ hcH _
    have hc'0 : c' 0 = ζ₀ := by simpa [c'] using hc0
    let T : Set ℝ := {t : ℝ | t ∈ Icc (0 : ℝ) 1 ∧
      ∃ G : ℝ → ℂ → ℂ, TauCeti.IsAnalyticContinuationAlong G c' (Icc 0 t) ∧ G 0 =ᶠ[𝓝 (c' 0)] g₀}
    have h0T : (0 : ℝ) ∈ T := by
      refine ⟨⟨le_rfl, zero_le_one⟩, fun _ ↦ g₀,
        TauCeti.IsAnalyticContinuationAlong.const hc'_cont.continuousOn fun t ht ↦ ?_,
        EventuallyEq.rfl⟩
      have ht0 : t = 0 := le_antisymm ht.2 ht.1
      subst ht0; rw [hc'0]; exact hg₀_an
    have hT_bdd : BddAbove T := ⟨1, fun _ ht ↦ ht.1.2⟩
    let τ : ℝ := sSup T
    have hτ_nonneg : 0 ≤ τ := le_csSup hT_bdd h0T
    have hτ_le_one : τ ≤ 1 := csSup_le ⟨0, h0T⟩ fun _ ht ↦ ht.1.2
    have hIco_sub : Ico 0 τ ⊆ T := fun s hs ↦ by
      obtain ⟨t, ⟨ht_Icc, G, hG, hG0⟩, hst⟩ := exists_lt_of_lt_csSup ⟨0, h0T⟩ hs.2
      exact ⟨⟨hs.1, hst.le.trans ht_Icc.2⟩, G, hG.mono (Icc_subset_Icc_right hst.le), hG0⟩
    have hτT : τ ∈ T := by
      rcases eq_or_lt_of_le hτ_nonneg with hτ0 | hτ_pos
      · exact hτ0 ▸ h0T
      · classical
        let chooseG : ∀ s : ℝ, s ∈ Ico 0 τ → ℝ → ℂ → ℂ := fun s hs ↦ (hIco_sub hs).2.choose
        have hchooseG : ∀ (s : ℝ) (hs : s ∈ Ico 0 τ),
            TauCeti.IsAnalyticContinuationAlong (chooseG s hs) c' (Icc 0 s) ∧
              chooseG s hs 0 =ᶠ[𝓝 (c' 0)] g₀ := fun s hs ↦ (hIco_sub hs).2.choose_spec
        have hagree : ∀ (s₁ s₂ : ℝ) (hs₁ : s₁ ∈ Ico 0 τ) (hs₂ : s₂ ∈ Ico 0 τ) (u : ℝ),
            u ∈ Icc 0 (min s₁ s₂) → chooseG s₁ hs₁ u =ᶠ[𝓝 (c' u)] chooseG s₂ hs₂ u :=
          fun s₁ s₂ hs₁ hs₂ u hu ↦
            ((hchooseG s₁ hs₁).1.mono (Icc_subset_Icc_right (min_le_left s₁ s₂))).eventuallyEq
              ((hchooseG s₂ hs₂).1.mono (Icc_subset_Icc_right (min_le_right s₁ s₂)))
              isPreconnected_Icc ⟨le_rfl, le_min hs₁.1 hs₂.1⟩ hu
              ((hchooseG s₁ hs₁).2.trans (hchooseG s₂ hs₂).2.symm)
        let β : ℝ → ℂ := fun s ↦ if hs : s ∈ Ico 0 τ then chooseG s hs s (c' s) else 0
        have hβ_spec : ∀ s ∈ Ico 0 τ,
            poleMultiplicity f (β s) = 0 ∧ meroEval f (β s) = Complex.exp (-c' s) := by
          intro s hs
          have hGs := hchooseG s hs
          have h0_np : poleMultiplicity f (chooseG s hs 0 (c' 0)) = 0 := by
            rw [hGs.2.eq_of_nhds, hc'0, hg₀_z₀]; exact hz₀_pole
          have h0_eq : (meroEval f ∘ chooseG s hs 0) =ᶠ[𝓝 (c' 0)] fun ζ ↦ Complex.exp (-ζ) :=
            (hGs.2.fun_comp (meroEval f)).trans (hc'0 ▸ hg₀_eq)
          have hs_prop := continuation_preserves_exp_eq hf hc'_cont isPreconnected_Icc
            ⟨le_rfl, hs.1⟩ hGs.1 h0_np h0_eq s ⟨hs.1, le_rfl⟩
          have hβs : β s = chooseG s hs s (c' s) := dite_eq_left_of_eq_true (eq_true hs)
          exact ⟨hβs ▸ hs_prop.1, hβs ▸ hs_prop.2.eq_of_nhds⟩
        have hβ_cont : ContinuousOn β (Ico 0 τ) := by
          intro s hs
          obtain ⟨s₁, hs_lt, hs₁_lt⟩ := exists_between hs.2
          have hs₁ : s₁ ∈ Ico 0 τ := ⟨hs.1.trans hs_lt.le, hs₁_lt⟩
          have hGs₁ := (hchooseG s₁ hs₁).1
          have hev_nhds : ∀ᶠ u in 𝓝[Ico 0 τ] s, β u = chooseG s₁ hs₁ s (c' u) := by
            have hloc := hGs₁.locallyEq s ⟨hs.1, hs_lt.le⟩
            have hloc' : ∀ᶠ u in 𝓝[Ico 0 τ] s,
                u ∈ Ico 0 τ ∧ u ∈ Icc 0 s₁ ∧ chooseG s₁ hs₁ u =ᶠ[𝓝 (c' u)] chooseG s₁ hs₁ s := by
              rw [Filter.Eventually, mem_nhdsWithin] at hloc ⊢
              obtain ⟨V, hVo, hsV, hVsub⟩ := hloc
              exact ⟨V ∩ Iio s₁, hVo.inter isOpen_Iio, ⟨hsV, hs_lt⟩, fun u ⟨⟨huV, hu_lt⟩, huI⟩ ↦
                ⟨huI, ⟨huI.1, hu_lt.le⟩, hVsub ⟨huV, huI.1, hu_lt.le⟩⟩⟩
            filter_upwards [hloc'] with u ⟨huI, huIcc, hu_eq⟩
            have hβu : β u = chooseG u huI u (c' u) := dite_eq_left_of_eq_true (eq_true huI)
            rw [hβu]
            exact (hagree u s₁ huI hs₁ u ⟨huI.1, le_min le_rfl huIcc.2⟩).eq_of_nhds.trans
              hu_eq.eq_of_nhds
          have hβs : β s = chooseG s hs s (c' s) := dite_eq_left_of_eq_true (eq_true hs)
          exact (((hGs₁.analyticAt s ⟨hs.1, hs_lt.le⟩).continuousAt.comp
            hc'_cont.continuousAt).continuousWithinAt).congr_of_eventuallyEq hev_nhds
            (hβs.trans (hagree s s₁ hs hs₁ s ⟨hs.1, le_min le_rfl hs_lt.le⟩).eq_of_nhds)
        have hnot_cob : ¬ Tendsto β (𝓝[<] τ) (Bornology.cobounded ℂ) := by
          intro hcob
          let σ : ℝ → ℝ := fun u ↦ τ * (1 - 1 / (max u 0 + 1))
          have hσ_cont : Continuous σ :=
            continuous_const.mul (continuous_const.sub
              (continuous_const.div ((continuous_id.max continuous_const).add continuous_const)
                fun u ↦ by linarith [le_max_right u 0]))
          have hσ_mem : ∀ u : ℝ, σ u ∈ Ico 0 τ := fun u ↦ by
            have hden : 1 ≤ max u 0 + 1 := by linarith [le_max_right u 0]
            have hdiv_pos : 0 < 1 / (max u 0 + 1) := by positivity
            have hdiv_le : 1 / (max u 0 + 1) ≤ 1 := div_le_one_of_le₀ hden (by positivity)
            exact ⟨mul_nonneg hτ_pos.le (by linarith), by nlinarith⟩
          have hσ_lim : Tendsto σ atTop (𝓝[<] τ) := by
            rw [tendsto_nhdsWithin_iff]
            refine ⟨?_, Filter.Eventually.of_forall fun u ↦ (hσ_mem u).2⟩
            have h0 : Tendsto (fun u : ℝ ↦ 1 / (max u 0 + 1)) atTop (𝓝 0) := by
              simp_rw [one_div]
              refine tendsto_inv_atTop_zero.comp
                (Filter.tendsto_atTop_mono (fun u : ℝ ↦ ?_) tendsto_id)
              dsimp only [id]; linarith [le_max_left u 0]
            have h1 : Tendsto (fun u : ℝ ↦ τ * (1 - 1 / (max u 0 + 1))) atTop (𝓝 (τ * (1 - 0))) :=
              ((tendsto_const_nhds (x := (1 : ℝ))).sub h0).const_mul τ
            simpa only [sub_zero, mul_one] using h1
          let γ : ℝ → ℂ := β ∘ σ
          have hγ_eq : Tendsto (fun u ↦ meroEval f (γ u)) atTop (𝓝 (Complex.exp (-c' τ))) :=
            (((Complex.continuous_exp.comp hc'_cont.neg).tendsto τ).comp
              (hσ_lim.mono_right nhdsWithin_le_nhds)).congr
              fun u ↦ ((hβ_spec _ (hσ_mem u)).2).symm
          have hav : Complex.exp (-c' τ) ∈ finiteAsymptoticValues f :=
            (mem_finiteAsymptoticValues_iff_exists_pole_free_curve hf).mpr
              ⟨γ, hβ_cont.comp_continuous hσ_cont hσ_mem, hcob.comp hσ_lim,
                fun u ↦ (hβ_spec _ (hσ_mem u)).1, hγ_eq⟩
          exact exp_neg_notMem_finiteSingularValues hR' hS (hc'_H τ)
            (mem_finiteSingularValues_iff.mpr (Or.inr hav))
        rw [← tendsto_norm_atTop_iff_cobounded, Filter.tendsto_atTop] at hnot_cob
        push Not at hnot_cob
        obtain ⟨M, hfreq_M⟩ := hnot_cob
        let A : Set ℝ := {s ∈ Ico 0 τ | β s ∈ Metric.closedBall (0 : ℂ) M}
        have hfreq_A : ∃ᶠ s in 𝓝[<] τ, s ∈ A :=
          (hfreq_M.and_eventually (Ico_mem_nhdsLT hτ_pos)).mono fun s ⟨hM, hsI⟩ ↦
            ⟨hsI, mem_closedBall_zero_iff.mpr hM.le⟩
        let F_fil : Filter ℝ := 𝓝[<] τ ⊓ 𝓟 A
        have hF_ne : F_fil.NeBot := Filter.frequently_iff_neBot.mp hfreq_A
        have hA_mem : A ∈ F_fil := Filter.mem_inf_of_right (Filter.mem_principal_self A)
        have hmap_le : Filter.map β F_fil ≤ 𝓟 (Metric.closedBall (0 : ℂ) M) := by
          rw [Filter.map_le_iff_le_comap, Filter.comap_principal]
          exact inf_le_right.trans (principal_mono.mpr fun s hs ↦ hs.2)
        obtain ⟨z_star, _, hcl⟩ :=
          (isCompact_closedBall (0 : ℂ) M).exists_clusterPt (f := Filter.map β F_fil) hmap_le
        have hsphere_lim : Tendsto (fun s ↦ TauCeti.RiemannSurface.sphereMap f (β s)) F_fil
            (𝓝 (Complex.exp (-c' τ) : OnePoint ℂ)) := by
          have hexp_cont : Continuous (fun s : ℝ ↦ (Complex.exp (-c' s) : OnePoint ℂ)) :=
            OnePoint.continuous_coe.comp
              (Complex.continuous_exp.comp (continuous_neg.comp hc'_cont))
          refine ((hexp_cont.tendsto τ).mono_left
            (inf_le_left.trans nhdsWithin_le_nhds)).congr' ?_
          exact Filter.eventually_inf_principal.mpr (Filter.Eventually.of_forall fun s hs ↦ by
            dsimp only
            rw [sphereMap_eq_coe_meroEval hf (hβ_spec s hs.1).1, (hβ_spec s hs.1).2])
        have hcl_sphere : ClusterPt (TauCeti.RiemannSurface.sphereMap f z_star)
            (𝓝 (Complex.exp (-c' τ) : OnePoint ℂ)) := by
          have h1 : ClusterPt (TauCeti.RiemannSurface.sphereMap f z_star)
              (Filter.map (TauCeti.RiemannSurface.sphereMap f ∘ β) F_fil) := by
            rw [← Filter.map_map]
            exact hcl.map (continuous_sphereMap_of_meromorphicOn hf).continuousAt tendsto_map
          exact h1.mono hsphere_lim
        have hsphere_z : TauCeti.RiemannSurface.sphereMap f z_star =
            (Complex.exp (-c' τ) : OnePoint ℂ) := eq_of_clusterPt_nhds hcl_sphere
        have hz_np : poleMultiplicity f z_star = 0 := by
          by_contra hpos
          exact OnePoint.coe_ne_infty _ (hsphere_z.symm.trans
            ((sphereMap_eq_infty_iff_poleMultiplicity_pos hf z_star).mpr
              (Nat.pos_of_ne_zero hpos)))
        have hz_eq : meroEval f z_star = Complex.exp (-c' τ) := by
          rw [sphereMap_eq_coe_meroEval hf hz_np] at hsphere_z
          exact OnePoint.coe_eq_coe.mp hsphere_z
        obtain ⟨U_s, B_s, h_s, hUs_open, hz_Us, hBs_open, hcτ_Bs, _, hhs_an, _, _, hhs_uniq⟩ :=
          exists_local_exp_inverse hf hR' hS (hc'_H τ) hz_np hz_eq
        obtain ⟨δ, hδ_pos, hδ_B⟩ :=
          Metric.mem_nhds_iff.mp (hc'_cont.continuousAt (hBs_open.mem_nhds hcτ_Bs))
        have hIoo_mem : Ioo (max 0 (τ - δ)) τ ∈ F_fil :=
          Filter.mem_inf_of_left (Ioo_mem_nhdsLT (max_lt hτ_pos (by linarith)))
        have hne_inter : (𝓝 z_star ⊓ Filter.map β F_fil).NeBot := hcl
        obtain ⟨_, hw_Us, ⟨t₁, ⟨ht₁_Ioo, ht₁_A⟩, rfl⟩⟩ :=
          Filter.nonempty_of_mem (f := 𝓝 z_star ⊓ Filter.map β F_fil)
            (Filter.inter_mem_inf (hUs_open.mem_nhds hz_Us)
              (Filter.image_mem_map (Filter.inter_mem hIoo_mem hA_mem)))
        have ht₁_Ico : t₁ ∈ Ico 0 τ := ht₁_A.1
        set G₁ := chooseG t₁ ht₁_Ico
        have hG₁ : TauCeti.IsAnalyticContinuationAlong G₁ c' (Icc 0 t₁) ∧
            G₁ 0 =ᶠ[𝓝 (c' 0)] g₀ := hchooseG t₁ ht₁_Ico
        have ht₁_prop : poleMultiplicity f (G₁ t₁ (c' t₁)) = 0 ∧
            (meroEval f ∘ G₁ t₁) =ᶠ[𝓝 (c' t₁)] fun ζ ↦ Complex.exp (-ζ) := by
          have h0_np : poleMultiplicity f (G₁ 0 (c' 0)) = 0 := by
            rw [hG₁.2.eq_of_nhds, hc'0, hg₀_z₀]; exact hz₀_pole
          have h0_eq : (meroEval f ∘ G₁ 0) =ᶠ[𝓝 (c' 0)] fun ζ ↦ Complex.exp (-ζ) :=
            (hG₁.2.fun_comp (meroEval f)).trans (hc'0 ▸ hg₀_eq)
          exact continuation_preserves_exp_eq hf hc'_cont isPreconnected_Icc
            ⟨le_rfl, ht₁_Ico.1⟩ hG₁.1 h0_np h0_eq t₁ ⟨ht₁_Ico.1, le_rfl⟩
        have hc't₁_Bs : c' t₁ ∈ B_s := hδ_B <| by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          have hmax : τ - δ < t₁ := (le_max_right 0 (τ - δ)).trans_lt ht₁_Ioo.1
          exact ⟨by linarith [ht₁_Ioo.2], by linarith [ht₁_Ioo.2]⟩
        have hG₁_Us : G₁ t₁ (c' t₁) ∈ U_s := by
          have hβt₁ : β t₁ = G₁ t₁ (c' t₁) := dite_eq_left_of_eq_true (eq_true ht₁_Ico)
          rwa [← hβt₁]
        have hgerm_eq : G₁ t₁ =ᶠ[𝓝 (c' t₁)] h_s := by
          filter_upwards [(hG₁.1.analyticAt t₁ ⟨ht₁_Ico.1, le_rfl⟩).continuousAt
            (hUs_open.mem_nhds hG₁_Us), hBs_open.mem_nhds hc't₁_Bs, ht₁_prop.2] with ζ hζU hζB hζeq
          exact hhs_uniq ζ hζB (G₁ t₁ ζ) hζU hζeq
        let G_glue : ℝ → ℂ → ℂ := fun u ↦ if u ≤ t₁ then G₁ u else h_s
        have hglue_left : TauCeti.IsAnalyticContinuationAlong G_glue c' (Icc 0 t₁) :=
          hG₁.1.congr fun u hu ↦ by simp [G_glue, hu.2]
        have hconst_right : TauCeti.IsAnalyticContinuationAlong (fun _ ↦ h_s) c' (Icc t₁ τ) :=
          TauCeti.IsAnalyticContinuationAlong.const hc'_cont.continuousOn fun u hu ↦
            hhs_an (c' u) <| hδ_B <| by
              rw [Metric.mem_ball, Real.dist_eq, abs_lt]
              have hmax : τ - δ < t₁ := (le_max_right 0 (τ - δ)).trans_lt ht₁_Ioo.1
              exact ⟨by linarith [hu.1, hu.2], by linarith [hu.1, hu.2]⟩
        have hglue_right : TauCeti.IsAnalyticContinuationAlong G_glue c' (Icc t₁ τ) :=
          hconst_right.congr fun u hu ↦ by
            dsimp [G_glue]; split_ifs with hle
            · have hut : u = t₁ := le_antisymm hle hu.1
              subst hut; exact hgerm_eq
            · exact EventuallyEq.rfl
        have hunion := hglue_left.union hglue_right isClosed_Icc isClosed_Icc
        rw [Icc_union_Icc_eq_Icc ht₁_Ico.1 ht₁_Ico.2.le] at hunion
        refine ⟨⟨hτ_nonneg, hτ_le_one⟩, G_glue, hunion, ?_⟩
        simp only [G_glue, ht₁_Ico.1, ↓reduceIte]; exact hG₁.2
    have hτ_eq_one : τ = 1 := by
      by_contra hne1
      have hτ_lt : τ < 1 := lt_of_le_of_ne hτ_le_one hne1
      rcases hτT with ⟨_, Gτ, hGτ, hGτ0⟩
      obtain ⟨r, hr_pos, hr_an⟩ := (hGτ.analyticAt τ ⟨hτ_nonneg, le_rfl⟩).exists_ball_analyticOnNhd
      obtain ⟨δ, hδ_pos, hδ_ball⟩ :=
        Metric.mem_nhds_iff.mp (hc'_cont.continuousAt (Metric.ball_mem_nhds (c' τ) hr_pos))
      let τ' : ℝ := min 1 (τ + δ / 2)
      have hτ_lt' : τ < τ' := lt_min hτ_lt (by linarith)
      let G_ext : ℝ → ℂ → ℂ := fun u ↦ if u ≤ τ then Gτ u else Gτ τ
      have hext_left : TauCeti.IsAnalyticContinuationAlong G_ext c' (Icc 0 τ) :=
        hGτ.congr fun u hu ↦ by simp [G_ext, hu.2]
      have hconst_ext : TauCeti.IsAnalyticContinuationAlong (fun _ ↦ Gτ τ) c' (Icc τ τ') :=
        TauCeti.IsAnalyticContinuationAlong.const hc'_cont.continuousOn fun u hu ↦
          hr_an (c' u) <| hδ_ball <| by
            rw [Metric.mem_ball, Real.dist_eq, abs_lt]
            have hu_le : u ≤ τ + δ / 2 := hu.2.trans (min_le_right _ _)
            exact ⟨by linarith [hu.1], by linarith [hu.1]⟩
      have hext_right : TauCeti.IsAnalyticContinuationAlong G_ext c' (Icc τ τ') :=
        hconst_ext.congr fun u hu ↦ by
          dsimp [G_ext]; split_ifs with hle
          · have huτ : u = τ := le_antisymm hle hu.1
            subst huτ; exact EventuallyEq.rfl
          · exact EventuallyEq.rfl
      have hunion := hext_left.union hext_right isClosed_Icc isClosed_Icc
      rw [Icc_union_Icc_eq_Icc hτ_nonneg hτ_lt'.le] at hunion
      exact not_le.mpr hτ_lt' (le_csSup hT_bdd
        ⟨⟨hτ_nonneg.trans hτ_lt'.le, min_le_left _ _⟩, G_ext, hunion,
          by simp only [G_ext, hτ_nonneg, ↓reduceIte]; exact hGτ0⟩)
    rcases (hτ_eq_one ▸ hτT : (1 : ℝ) ∈ T) with ⟨_, G₁, hG₁, hG₁0⟩
    have hc_eq : c = c' ∘ (Subtype.val : unitInterval → ℝ) := by
      ext x; dsimp [c']; congr 1
      exact (projIcc_of_mem zero_le_one x.property).symm
    refine TauCeti.continuesAlong_iff_exists.mpr ⟨G₁ ∘ Subtype.val, ?_, by simpa [c'] using hG₁0⟩
    rw [hc_eq]
    exact hG₁.reparam continuous_subtypeVal.continuousOn fun x _ ↦ x.property
  obtain ⟨F, hF_an, hF_germ⟩ := hcont_inside.exists_analyticOnNhd hH_open hH_sc hζ₀
  have hF_z₀ : F ζ₀ = z₀ := hF_germ.eq_of_nhds.trans hg₀_z₀
  have hF_prop : ∀ ζ ∈ H, poleMultiplicity f (F ζ) = 0 ∧ meroEval f (F ζ) = Complex.exp (-ζ) := by
    intro ζ hζ
    let seg : ℝ → ℂ := fun t ↦ (1 - t) • ζ₀ + t • ζ
    have hseg_cont : Continuous seg :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    have hconst_F : TauCeti.IsAnalyticContinuationAlong (fun _ ↦ F) seg (Icc 0 1) :=
      TauCeti.IsAnalyticContinuationAlong.const hseg_cont.continuousOn fun t ht ↦
        hF_an (seg t) (hH_conv hζ₀ hζ (sub_nonneg.mpr ht.2) ht.1 (by ring))
    have hseg0 : seg 0 = ζ₀ := by simp [seg]
    have hseg1 : seg 1 = ζ := by simp [seg]
    have hp0 : poleMultiplicity f (F (seg 0)) = 0 := by rw [hseg0, hF_z₀]; exact hz₀_pole
    have heq0 : (meroEval f ∘ F) =ᶠ[𝓝 (seg 0)] fun w ↦ Complex.exp (-w) := by
      rw [hseg0]
      exact (hF_germ.fun_comp (meroEval f)).trans hg₀_eq
    have h1 := continuation_preserves_exp_eq hf hseg_cont isPreconnected_Icc
      ⟨le_rfl, zero_le_one⟩ hconst_F hp0 heq0 1 ⟨zero_le_one, le_rfl⟩
    rw [hseg1] at h1
    exact ⟨h1.1, h1.2.eq_of_nhds⟩
  refine ⟨F, hF_an, hF_z₀, hF_prop, fun g₁ hg₁_an hg₁_z₀ hg₁_eq ↦ ?_,
    fun G hG_an hG_z₀ hG_eq ↦ ?_⟩
  · have hg₁_U₀ : ∀ᶠ ζ in 𝓝 ζ₀, g₁ ζ ∈ U₀ :=
      hg₁_an.continuousAt (hg₁_z₀.symm ▸ hU₀_open.mem_nhds hz₀_U₀)
    have hg₁_g₀ : g₁ =ᶠ[𝓝 ζ₀] g₀ := by
      filter_upwards [hg₁_U₀, hB₀_open.mem_nhds hζ₀B₀, hg₁_eq] with ζ hζU hζB hζeq
      exact hg₀_uniq ζ hζB (g₁ ζ) hζU hζeq
    exact hF_germ.trans hg₁_g₀.symm
  · have hG_U₀ : ∀ᶠ ζ in 𝓝 ζ₀, G ζ ∈ U₀ :=
      (hG_an ζ₀ hζ₀).continuousAt (hG_z₀.symm ▸ hU₀_open.mem_nhds hz₀_U₀)
    have hG_germ : G =ᶠ[𝓝 ζ₀] g₀ := by
      filter_upwards [hG_U₀, hB₀_open.mem_nhds hζ₀B₀, hH_open.mem_nhds hζ₀] with ζ hζU hζB hζH
      exact hg₀_uniq ζ hζB (G ζ) hζU (hG_eq ζ hζH)
    exact hG_an.eqOn_of_preconnected_of_eventuallyEq hF_an hH_conv.isPreconnected hζ₀
      (hG_germ.trans hF_germ.symm)

end HalfPlaneContinuation

/-! ### Section 2.3: Biholomorphic Uniformization of Pole Tracts and Exhaustion -/

section PoleTractUniformization

private lemma exists_radius_between_singularValues {f : ℂ → ℂ} (hf : InClassB f) {R₀ : ℝ}
    (hR₀ : 0 < R₀) (hS : closure (finiteSingularValues f) ⊆ Metric.ball 0 R₀) :
    ∃ R' : ℝ, 0 < R' ∧ R' < R₀ ∧ ∀ w ∈ finiteSingularValues f, ‖w‖ ≤ R' := by
  let K := closure (finiteSingularValues f)
  rcases K.eq_empty_or_nonempty with hempty | hne
  · refine ⟨R₀ / 2, half_pos hR₀, half_lt_self hR₀, fun w hw ↦ ?_⟩
    have hwK : w ∈ K := subset_closure hw
    rw [hempty] at hwK; exact hwK.elim
  · have hK_comp : IsCompact K := Metric.isCompact_of_isClosed_isBounded
      isClosed_closure hf.isBounded_closure_finiteSingularValues
    obtain ⟨w₀, hw₀K, hw₀_max⟩ := hK_comp.exists_isMaxOn hne continuous_norm.continuousOn
    have hw₀_lt : ‖w₀‖ < R₀ := mem_ball_zero_iff.mp (hS hw₀K)
    let R' : ℝ := (max 0 ‖w₀‖ + R₀) / 2
    have hmax_lt : max 0 ‖w₀‖ < R₀ := max_lt hR₀ hw₀_lt
    refine ⟨R', by dsimp [R']; linarith [le_max_left (0 : ℝ) ‖w₀‖],
      by dsimp [R']; linarith, fun w hw ↦ ?_⟩
    have hw_le : ‖w‖ ≤ ‖w₀‖ := hw₀_max (subset_closure hw)
    dsimp [R']; linarith [le_max_right (0 : ℝ) ‖w₀‖]

private lemma exists_local_pole_root {f : ℂ → ℂ} (hf : MeromorphicOn f Set.univ) {a : ℂ}
    (ha : a ∈ meromorphicPoles f) :
    ∃ (ε : ℝ) (φ₀ : ℂ → ℂ), 0 < ε ∧
      AnalyticOnNhd ℂ φ₀ (Metric.ball 0 ε) ∧
      InjOn φ₀ (Metric.ball 0 ε) ∧
      φ₀ 0 = a ∧ ‖deriv φ₀ 0‖ = poleScale f a ∧
      ∀ u ∈ Metric.ball 0 ε, u ≠ 0 →
        poleMultiplicity f (φ₀ u) = 0 ∧ meroEval f (φ₀ u) = (u ^ poleMultiplicity f a)⁻¹ := by
  set m := poleMultiplicity f a
  have hm_pos : 0 < m := mem_meromorphicPoles_iff.mp ha
  have hm_ne : m ≠ 0 := hm_pos.ne'
  have hord_a : meromorphicOrderAt f a = (-(m : ℤ) : WithTop ℤ) := by
    have hm_def : m = (-(meromorphicOrderAt f a).untop₀).toNat := by
      change poleMultiplicity f a = _
      rw [poleMultiplicity_def, MeromorphicOn.divisor_apply hf (mem_univ a)]
    rcases eq_or_ne (meromorphicOrderAt f a) ⊤ with htop | hntop
    · rw [htop] at hm_def; simp at hm_def; omega
    · lift meromorphicOrderAt f a to ℤ using hntop with k hk
      simp only [WithTop.untop₀_coe] at hm_def
      have hk_neg : 0 < -k := by
        by_contra hle
        rw [Int.toNat_of_nonpos (not_lt.mp hle)] at hm_def
        omega
      have hk_eq : k = -(m : ℤ) := by
        have hm_int : (m : ℤ) = -k := by rw [hm_def, Int.toNat_of_nonneg hk_neg.le]
        linarith
      simp [hk_eq]
  obtain ⟨gf, hgf_an, hgf0, hf_eq⟩ := (meromorphicOrderAt_eq_int_iff (hf a (mem_univ a))).mp hord_a
  have htrail : meromorphicTrailingCoeffAt f a = gf a :=
    hgf_an.meromorphicTrailingCoeffAt_of_ne_zero_of_eq_nhdsNE hgf0 hf_eq
  have hinv_an : AnalyticAt ℂ (fun z ↦ (gf z)⁻¹) a := hgf_an.inv hgf0
  have hinv_ord : analyticOrderAt (fun z ↦ (gf z)⁻¹) a = 0 :=
    analyticOrderAt_eq_zero.mpr (Or.inr (inv_ne_zero hgf0))
  obtain ⟨u₀, hu₀_an, hu₀_pow⟩ :=
    (TauCeti.exists_eventuallyEq_pow_iff_dvd hinv_an hm_ne).mpr (hinv_ord ▸ dvd_zero _)
  have hu₀_a_pow : u₀ a ^ m = (gf a)⁻¹ :=
    (Filter.EventuallyEq.eq_of_nhds hu₀_pow).symm
  have hu₀_ne : u₀ a ≠ 0 := fun h0 ↦ inv_ne_zero hgf0 (by rw [← hu₀_a_pow, h0, zero_pow hm_ne])
  let ψ₀ : ℂ → ℂ := fun z ↦ (z - a) * u₀ z
  have hψ₀_an : AnalyticAt ℂ ψ₀ a := (analyticAt_id.sub analyticAt_const).mul hu₀_an
  have hψ₀_a : ψ₀ a = 0 := by simp [ψ₀]
  have hψ₀_deriv : deriv ψ₀ a = u₀ a := by
    have hd : HasDerivAt ψ₀ (1 * u₀ a + (a - a) * deriv u₀ a) a :=
      ((hasDerivAt_id a).sub_const a).mul hu₀_an.differentiableAt.hasDerivAt
    simpa using hd.deriv
  have hψ₀_norm : ‖deriv ψ₀ a‖ = (poleScale f a)⁻¹ := by
    have hps_pos : 0 < poleScale f a := poleScale_pos hf ha
    have hpow1 : (‖deriv ψ₀ a‖) ^ m = (poleScale f a ^ m)⁻¹ := by
      rw [hψ₀_deriv, ← norm_pow, hu₀_a_pow, norm_inv, ← htrail, poleScale_pow_poleMultiplicity ha]
    rw [← inv_pow] at hpow1
    exact (pow_left_inj₀ (norm_nonneg _) (inv_nonneg.mpr hps_pos.le) hm_ne).mp hpow1
  have hmero_eq : ∀ᶠ z in 𝓝[≠] a,
      poleMultiplicity f z = 0 ∧ ψ₀ z ≠ 0 ∧ meroEval f z = (ψ₀ z ^ m)⁻¹ := by
    have hfin_poles : ((meromorphicPoles f ∩ Metric.closedBall (0 : ℂ) (‖a‖ + 1)) \ {a}).Finite :=
      (finite_meromorphicPoles_inter_closedBall f (‖a‖ + 1)).subset sdiff_subset
    have hiso_open : IsOpen (((meromorphicPoles f ∩
        Metric.closedBall (0 : ℂ) (‖a‖ + 1)) \ {a})ᶜ) :=
      hfin_poles.isClosed.isOpen_compl
    have ha_in_iso : a ∈ ((meromorphicPoles f ∩
        Metric.closedBall (0 : ℂ) (‖a‖ + 1)) \ {a})ᶜ := by simp
    have hball_sub : Metric.ball a 1 ⊆ Metric.closedBall (0 : ℂ) (‖a‖ + 1) := fun z hz ↦ by
      rw [mem_ball, dist_eq_norm] at hz
      rw [mem_closedBall_zero_iff]
      linarith [norm_sub_norm_le z a]
    have hiso_nhds : ∀ᶠ z in 𝓝[≠] a, poleMultiplicity f z = 0 := by
      have hmem_nhds : ∀ᶠ z in 𝓝 a,
          z ∈ ((meromorphicPoles f ∩ Metric.closedBall (0 : ℂ) (‖a‖ + 1)) \ {a})ᶜ ∧
            z ∈ Metric.ball a 1 :=
        Filter.inter_mem (hiso_open.mem_nhds ha_in_iso) (Metric.ball_mem_nhds a one_pos)
      filter_upwards [hmem_nhds.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z
        ⟨hz_compl, hz_ball⟩ hzne
      by_contra hpos
      exact hz_compl ⟨⟨mem_meromorphicPoles_iff.mpr (Nat.pos_of_ne_zero hpos),
        hball_sub hz_ball⟩, hzne⟩
    have hu₀_ev : ∀ᶠ z in 𝓝[≠] a, (gf z)⁻¹ = u₀ z ^ m ∧ u₀ z ≠ 0 :=
      (hu₀_pow.and (hu₀_an.continuousAt.eventually_ne hu₀_ne)).filter_mono nhdsWithin_le_nhds
    filter_upwards [hiso_nhds, self_mem_nhdsWithin, hf.meroEval_eventuallyEq_nhdsNE a, hf_eq,
      hu₀_ev] with z hz_np hzne hmero hfeq ⟨hu₀_eq, hu₀_z⟩
    refine ⟨hz_np, mul_ne_zero (sub_ne_zero.mpr hzne) hu₀_z, ?_⟩
    rw [hmero, hfeq]; dsimp only [ψ₀]
    rw [mul_pow, ← hu₀_eq, zpow_neg, zpow_natCast, smul_eq_mul, mul_inv, inv_inv]
  obtain ⟨r₁, hr₁, hψ₀_ball⟩ := hψ₀_an.exists_ball_analyticOnNhd
  obtain ⟨W, hW_nhds, hinj_W⟩ :=
    (TauCeti.exists_injOn_nhds_iff_deriv_ne_zero hψ₀_an).mpr (hψ₀_deriv ▸ hu₀_ne)
  obtain ⟨r₂, hr₂, hr₂W⟩ := Metric.mem_nhds_iff.mp hW_nhds
  rw [eventually_nhdsWithin_iff] at hmero_eq
  obtain ⟨r₃, hr₃, hr₃_eq⟩ := Metric.eventually_nhds_iff_ball.mp hmero_eq
  let r_a : ℝ := min r₁ (min r₂ r₃)
  have hr_a_pos : 0 < r_a := lt_min hr₁ (lt_min hr₂ hr₃)
  let U_a : Set ℂ := Metric.ball a r_a
  have hUa_open : IsOpen U_a := isOpen_ball
  have ha_Ua : a ∈ U_a := mem_ball_self hr_a_pos
  have hψ₀_diff : DifferentiableOn ℂ ψ₀ U_a :=
    (hψ₀_ball.mono (ball_subset_ball (min_le_left _ _))).differentiableOn
  have hψ₀_inj : InjOn ψ₀ U_a :=
    hinj_W.mono ((ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _))).trans hr₂W)
  let V_a : Set ℂ := ψ₀ '' U_a
  have hVa_open : IsOpen V_a :=
    TauCeti.isOpen_image_of_differentiableOn_of_injOn hUa_open hψ₀_diff hψ₀_inj
  obtain ⟨ε, hε_pos, hε_Va⟩ := Metric.isOpen_iff.mp hVa_open 0 ⟨a, ha_Ua, hψ₀_a⟩
  let φ₀ : ℂ → ℂ := Function.invFunOn ψ₀ U_a
  have hφ₀_an : AnalyticOnNhd ℂ φ₀ (Metric.ball 0 ε) :=
    ((hψ₀_diff.invFunOn hUa_open hψ₀_inj).analyticOnNhd hVa_open).mono hε_Va
  have hleft : ∀ z ∈ U_a, φ₀ (ψ₀ z) = z := fun z hz ↦ hψ₀_inj.leftInvOn_invFunOn hz
  have hright : ∀ u ∈ V_a, φ₀ u ∈ U_a ∧ ψ₀ (φ₀ u) = u := by
    rintro u ⟨z, hz, rfl⟩; rw [hleft z hz]; exact ⟨hz, rfl⟩
  have hφ₀_0 : φ₀ 0 = a := by rw [← hψ₀_a]; exact hleft a ha_Ua
  have hφ₀_inj : InjOn φ₀ (Metric.ball 0 ε) := fun u₁ hu₁ u₂ hu₂ heq ↦ by
    rw [← (hright u₁ (hε_Va hu₁)).2, ← (hright u₂ (hε_Va hu₂)).2, heq]
  have hφ₀_norm : ‖deriv φ₀ 0‖ = poleScale f a := by
    have hd_inv := TauCeti.hasDerivAt_invFunOn hψ₀_diff hUa_open hψ₀_inj ha_Ua
    rw [hψ₀_a] at hd_inv
    rw [hd_inv.deriv, norm_inv, hψ₀_norm, inv_inv]
  refine ⟨ε, φ₀, hε_pos, hφ₀_an, hφ₀_inj, hφ₀_0, hφ₀_norm, fun u hu hu0 ↦ ?_⟩
  obtain ⟨hφu_Ua, hψφu⟩ := hright u (hε_Va hu)
  have hφu_ne_a : φ₀ u ≠ a := fun heq ↦ hu0 (by rw [← hψφu, heq, hψ₀_a])
  have hφu_r₃ : φ₀ u ∈ Metric.ball a r₃ :=
    ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hφu_Ua
  obtain ⟨hnp, _, hmeq⟩ := hr₃_eq (φ₀ u) hφu_r₃ hφu_ne_a
  rw [hψφu] at hmeq; exact ⟨hnp, hmeq⟩

/-- **Pole-tract uniformization parametrization (Mayer–Urbański Lemma 3.1, inverse form).**
For any `f ∈ B`, any `R₀ > 0` with `closure (finiteSingularValues f) ⊆ Metric.ball 0 R₀`, and any
pole `a ∈ meromorphicPoles f` of multiplicity `m = poleMultiplicity f a`, there exist
`R' ∈ Ioo 0 R₀` and an injective analytic map `Φ` on `Metric.ball 0 (R' ^ (-1 / m))` sending `0` to
`a` with `‖deriv Φ 0‖ = poleScale f a` and `meroEval f (Φ u) = (u ^ m)⁻¹` for `u ≠ 0`, such that for
every `R ≥ R₀`, `Φ '' Metric.ball 0 (R ^ (-1 / m)) = poleTract f a R` and
`closure (poleTract f a R) = Φ '' Metric.closedBall 0 (R ^ (-1 / m))`. -/
theorem exists_poleTract_parametrization {f : ℂ → ℂ} (hf : InClassB f) {R₀ : ℝ} (hR₀ : 0 < R₀)
    (hS : closure (finiteSingularValues f) ⊆ Metric.ball 0 R₀) {a : ℂ}
    (ha : a ∈ meromorphicPoles f) :
    ∃ (R' : ℝ) (Φ : ℂ → ℂ),
      0 < R' ∧ R' < R₀ ∧
      AnalyticOnNhd ℂ Φ (Metric.ball 0 (R' ^ (-1 / (poleMultiplicity f a : ℝ)))) ∧
      InjOn Φ (Metric.ball 0 (R' ^ (-1 / (poleMultiplicity f a : ℝ)))) ∧
      Φ 0 = a ∧ ‖deriv Φ 0‖ = poleScale f a ∧
      (∀ u ∈ Metric.ball 0 (R' ^ (-1 / (poleMultiplicity f a : ℝ))), u ≠ 0 →
        poleMultiplicity f (Φ u) = 0 ∧ meroEval f (Φ u) = (u ^ poleMultiplicity f a)⁻¹) ∧
      (∀ R ≥ R₀,
        Φ '' Metric.ball 0 (R ^ (-1 / (poleMultiplicity f a : ℝ))) = poleTract f a R ∧
        closure (poleTract f a R) =
          Φ '' Metric.closedBall 0 (R ^ (-1 / (poleMultiplicity f a : ℝ)))) := by
  set m := poleMultiplicity f a
  have hm_pos : 0 < m := mem_meromorphicPoles_iff.mp ha
  have hm_ne : m ≠ 0 := hm_pos.ne'
  have hm_real_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hm_c_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm_ne
  obtain ⟨R', hR'_pos, hR'_lt, hR'_S⟩ := exists_radius_between_singularValues hf hR₀ hS
  obtain ⟨ε₀, φ₀, hε₀_pos, hφ₀_an, hφ₀_inj, hφ₀_0, hφ₀_norm, hφ₀_spec⟩ :=
    exists_local_pole_root hf.meromorphicOn ha
  let r' : ℝ := R' ^ (-1 / (m : ℝ))
  have hr'_pos : 0 < r' := Real.rpow_pos_of_pos hR'_pos _
  let ε : ℝ := min ε₀ r' / 2
  have hε_pos : 0 < ε := half_pos (lt_min hε₀_pos hr'_pos)
  have hε_lt_ε₀ : ε < ε₀ := (half_lt_self (lt_min hε₀_pos hr'_pos)).trans_le (min_le_left _ _)
  have hε_lt_r' : ε < r' := (half_lt_self (lt_min hε₀_pos hr'_pos)).trans_le (min_le_right _ _)
  have hlog_ε : (m : ℝ) * Real.log ε < -Real.log R' := by
    have hlt : Real.log ε < Real.log r' := Real.log_lt_log hε_pos hε_lt_r'
    rw [Real.log_rpow hR'_pos] at hlt
    have hm_ne_r : (m : ℝ) ≠ 0 := hm_real_pos.ne'
    calc (m : ℝ) * Real.log ε < (m : ℝ) * (-1 / (m : ℝ) * Real.log R') :=
          mul_lt_mul_of_pos_left hlt hm_real_pos
      _ = -Real.log R' := by field_simp [hm_ne_r]
  let H_ε : Set ℂ := {ζ : ℂ | ζ.re < (m : ℝ) * Real.log ε}
  let H' : Set ℂ := {ζ : ℂ | ζ.re < -Real.log R'}
  have hH_ε_open : IsOpen H_ε := isOpen_lt Complex.continuous_re continuous_const
  have hH_ε_sub : H_ε ⊆ H' := fun ζ hζ ↦ lt_trans hζ hlog_ε
  have hH_ε_conv : Convex ℝ H_ε := convex_re_lt ((m : ℝ) * Real.log ε)
  have hH'_conv : Convex ℝ H' := convex_re_lt (-Real.log R')
  let F₀ : ℂ → ℂ := fun ζ ↦ φ₀ (Complex.exp (ζ / (m : ℂ)))
  have hexp_in_ε : ∀ ζ ∈ H_ε, Complex.exp (ζ / (m : ℂ)) ∈ Metric.ball 0 ε := fun ζ hζ ↦ by
    rw [mem_ball_zero_iff, Complex.norm_exp]
    have hre : (ζ / (m : ℂ)).re = ζ.re / (m : ℝ) := by simp
    rw [hre, ← Real.exp_log hε_pos]
    have hlt_re : ζ.re < Real.log ε * (m : ℝ) := by
      linarith [show ζ.re < (m : ℝ) * Real.log ε from hζ]
    exact Real.exp_lt_exp.mpr ((div_lt_iff₀ hm_real_pos).mpr hlt_re)
  have hF₀_an : AnalyticOnNhd ℂ F₀ H_ε :=
    analyticOnNhd_of_differentiableAt hH_ε_open fun ζ hζ ↦
      (hφ₀_an _ (ball_subset_ball hε_lt_ε₀.le (hexp_in_ε ζ hζ))).differentiableAt.comp ζ
        (differentiableAt_id.div_const (m : ℂ)).cexp
  have hF₀_spec : ∀ ζ ∈ H_ε,
      poleMultiplicity f (F₀ ζ) = 0 ∧ meroEval f (F₀ ζ) = Complex.exp (-ζ) := fun ζ hζ ↦ by
    obtain ⟨hnp, hmeq⟩ := hφ₀_spec _ (ball_subset_ball hε_lt_ε₀.le (hexp_in_ε ζ hζ))
      (Complex.exp_ne_zero _)
    refine ⟨hnp, hmeq.trans ?_⟩
    rw [← Complex.exp_natCast_mul, mul_div_cancel₀ _ hm_c_ne, Complex.exp_neg]
  let ζ₀ : ℂ := (((m : ℝ) * Real.log (ε / 2) : ℝ) : ℂ)
  have hζ₀_Hε : ζ₀ ∈ H_ε := by
    simp only [H_ε, ζ₀, mem_ofPred, Complex.ofReal_re]
    exact mul_lt_mul_of_pos_left (Real.log_lt_log (half_pos hε_pos) (half_lt_self hε_pos))
      hm_real_pos
  have hζ₀_H' : ζ₀ ∈ H' := hH_ε_sub hζ₀_Hε
  obtain ⟨F, hF_an, _, hF_spec, hF_germ_uniq, _⟩ :=
    exists_analyticOnNhd_halfPlane_inverse hf.meromorphicOn hR'_pos hR'_S hζ₀_H'
      (hF₀_spec ζ₀ hζ₀_Hε).1 (hF₀_spec ζ₀ hζ₀_Hε).2
  have hF_F₀_germ : F =ᶠ[𝓝 ζ₀] F₀ :=
    hF_germ_uniq F₀ (hF₀_an ζ₀ hζ₀_Hε) rfl
      (by filter_upwards [hH_ε_open.mem_nhds hζ₀_Hε] with ζ hζ using (hF₀_spec ζ hζ).2)
  have hF_eq_F₀ : EqOn F F₀ H_ε :=
    (hF_an.mono hH_ε_sub).eqOn_of_preconnected_of_eventuallyEq hF₀_an hH_ε_conv.isPreconnected
      hζ₀_Hε hF_F₀_germ
  let P_per : ℂ := 2 * Real.pi * Complex.I * (m : ℂ)
  have hP_re : ∀ k : ℤ, ((k : ℂ) * P_per).re = 0 := fun _ ↦ by simp [P_per]
  have hF_per : ∀ (k : ℤ) {ζ : ℂ}, ζ ∈ H' → F (ζ + (k : ℂ) * P_per) = F ζ := by
    intro k
    let F_k : ℂ → ℂ := fun ζ ↦ F (ζ + (k : ℂ) * P_per)
    have hshift_H' : ∀ ζ ∈ H', ζ + (k : ℂ) * P_per ∈ H' := fun ζ hζ ↦ by
      simp only [H', mem_ofPred, Complex.add_re, hP_re k, add_zero]; exact hζ
    have hshift_Hε : ∀ ζ ∈ H_ε, ζ + (k : ℂ) * P_per ∈ H_ε := fun ζ hζ ↦ by
      simp only [H_ε, mem_ofPred, Complex.add_re, hP_re k, add_zero]; exact hζ
    have hFk_an : AnalyticOnNhd ℂ F_k H' :=
      analyticOnNhd_of_differentiableAt (isOpen_lt Complex.continuous_re continuous_const)
        fun ζ hζ ↦ (hF_an _ (hshift_H' ζ hζ)).differentiableAt.comp ζ
          (differentiableAt_id.add_const _)
    have hFk_germ : F_k =ᶠ[𝓝 ζ₀] F := by
      filter_upwards [hH_ε_open.mem_nhds hζ₀_Hε] with ζ hζ
      dsimp only [F_k]
      rw [hF_eq_F₀ (hshift_Hε ζ hζ), hF_eq_F₀ hζ]; dsimp only [F₀]; congr 1
      have hdiv : (ζ + (k : ℂ) * P_per) / (m : ℂ) =
          ζ / (m : ℂ) + (k : ℂ) * (2 * Real.pi * Complex.I) := by
        dsimp only [P_per]; field_simp [hm_c_ne]
      rw [hdiv, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    exact fun {ζ} hζ ↦
      hFk_an.eqOn_of_preconnected_of_eventuallyEq hF_an hH'_conv.isPreconnected hζ₀_H' hFk_germ hζ
  let D' : Set ℂ := Metric.ball 0 r'
  let Φ : ℂ → ℂ := fun u ↦ if u = 0 then a else F ((m : ℂ) * Complex.log u)
  have hmlog_H' : ∀ u ∈ D', u ≠ 0 → (m : ℂ) * Complex.log u ∈ H' := fun u hu hu0 ↦ by
    have hlog_lt : Real.log ‖u‖ < Real.log r' :=
      Real.log_lt_log (norm_pos_iff.mpr hu0) (mem_ball_zero_iff.mp hu)
    rw [Real.log_rpow hR'_pos] at hlog_lt
    have hre : ((m : ℂ) * Complex.log u).re = (m : ℝ) * Real.log ‖u‖ := by simp [Complex.log_re]
    simp only [H', mem_ofPred, hre]
    have hm_ne_r : (m : ℝ) ≠ 0 := hm_real_pos.ne'
    calc (m : ℝ) * Real.log ‖u‖ < (m : ℝ) * (-1 / (m : ℝ) * Real.log R') :=
          mul_lt_mul_of_pos_left hlog_lt hm_real_pos
      _ = -Real.log R' := by field_simp [hm_ne_r]
  have hΦ_eq_φ₀ : EqOn Φ φ₀ (Metric.ball 0 ε) := fun u hu ↦ by
    rcases eq_or_ne u 0 with rfl | hu0
    · simp [Φ, hφ₀_0]
    · simp only [Φ, hu0, ↓reduceIte]
      have hζ_Hε : (m : ℂ) * Complex.log u ∈ H_ε := by
        have hre : ((m : ℂ) * Complex.log u).re = (m : ℝ) * Real.log ‖u‖ := by
          simp [Complex.log_re]
        simp only [H_ε, mem_ofPred, hre]
        exact mul_lt_mul_of_pos_left
          (Real.log_lt_log (norm_pos_iff.mpr hu0) (mem_ball_zero_iff.mp hu)) hm_real_pos
      rw [hF_eq_F₀ hζ_Hε]; dsimp only [F₀]
      rw [mul_div_cancel_left₀ _ hm_c_ne, Complex.exp_log hu0]
  have hΦ_0 : Φ 0 = a := by simp [Φ]
  have hΦ_germ0 : Φ =ᶠ[𝓝 0] φ₀ :=
    Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hε_pos) hΦ_eq_φ₀
  have hΦ_norm : ‖deriv Φ 0‖ = poleScale f a := by rw [hΦ_germ0.deriv_eq, hφ₀_norm]
  have hΦ_an : AnalyticOnNhd ℂ Φ D' := by
    intro u₀ hu₀
    rcases eq_or_ne u₀ 0 with rfl | hu₀_ne
    · exact (hφ₀_an 0 (mem_ball_self hε₀_pos)).congr hΦ_germ0.symm
    · by_cases hslit : u₀ ∈ Complex.slitPlane
      · let W : Set ℂ := D' ∩ Complex.slitPlane
        have hW_open : IsOpen W := isOpen_ball.inter Complex.isOpen_slitPlane
        have hu₀W : u₀ ∈ W := ⟨hu₀, hslit⟩
        have hdiff_W : DifferentiableOn ℂ (fun u ↦ F ((m : ℂ) * Complex.log u)) W := fun u huW ↦
          ((hF_an _ (hmlog_H' u huW.1 (Complex.slitPlane_ne_zero huW.2))).differentiableAt.comp u
            ((differentiableAt_id.clog huW.2).const_mul (m : ℂ))).differentiableWithinAt
        refine (hdiff_W.analyticOnNhd hW_open u₀ hu₀W).congr ?_
        filter_upwards [hW_open.mem_nhds hu₀W] with u huW
        simp [Φ, Complex.slitPlane_ne_zero huW.2]
      · have hneg_slit : -u₀ ∈ Complex.slitPlane := by
          rw [Complex.mem_slitPlane_iff] at hslit ⊢
          push Not at hslit
          left
          have hre_ne : u₀.re ≠ 0 := fun hr0 ↦ hu₀_ne (Complex.ext hr0 hslit.2)
          simp [lt_of_le_of_ne hslit.1 hre_ne]
        let W : Set ℂ := D' ∩ (fun u : ℂ ↦ -u) ⁻¹' Complex.slitPlane
        have hW_open : IsOpen W :=
          isOpen_ball.inter (Complex.isOpen_slitPlane.preimage continuous_neg)
        have hu₀W : u₀ ∈ W := ⟨hu₀, hneg_slit⟩
        let g_neg : ℂ → ℂ := fun u ↦ F ((m : ℂ) * (Complex.log (-u) + Real.pi * Complex.I))
        have hg_in_H' : ∀ u ∈ W, (m : ℂ) * (Complex.log (-u) + Real.pi * Complex.I) ∈ H' := by
          intro u huW
          have hu_ne : u ≠ 0 := neg_ne_zero.mp (Complex.slitPlane_ne_zero huW.2)
          have hre_eq : ((m : ℂ) * (Complex.log (-u) + Real.pi * Complex.I)).re =
              ((m : ℂ) * Complex.log u).re := by simp [Complex.log_re]
          simp only [H', mem_ofPred, hre_eq]; exact hmlog_H' u huW.1 hu_ne
        have hdiff_W : DifferentiableOn ℂ g_neg W := fun u huW ↦
          ((hF_an _ (hg_in_H' u huW)).differentiableAt.comp u
            (((differentiableAt_id.neg.clog huW.2).add
              (differentiableAt_const _)).const_mul (m : ℂ))).differentiableWithinAt
        refine (hdiff_W.analyticOnNhd hW_open u₀ hu₀W).congr ?_
        filter_upwards [hW_open.mem_nhds hu₀W] with u huW
        have hnu : -u ≠ 0 := Complex.slitPlane_ne_zero huW.2
        have hu_ne : u ≠ 0 := neg_ne_zero.mp hnu
        simp only [Φ, hu_ne, ↓reduceIte, g_neg]
        have hexp_eq : Complex.exp (Complex.log u) =
            Complex.exp (Complex.log (-u) + Real.pi * Complex.I) := by
          rw [Complex.exp_log hu_ne, Complex.exp_add, Complex.exp_log hnu, Complex.exp_pi_mul_I]
          ring
        obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp_eq
        have hmul : (m : ℂ) * Complex.log u =
            (m : ℂ) * (Complex.log (-u) + Real.pi * Complex.I) + (k : ℂ) * P_per := by
          rw [hk]; dsimp only [P_per]; ring
        rw [hmul, hF_per k (hg_in_H' u huW)]
  have hΦ_spec : ∀ u ∈ D', u ≠ 0 →
      poleMultiplicity f (Φ u) = 0 ∧ meroEval f (Φ u) = (u ^ m)⁻¹ := fun u hu hu0 ↦ by
    simp only [Φ, hu0, ↓reduceIte]
    obtain ⟨hnp, hmeq⟩ := hF_spec _ (hmlog_H' u hu hu0)
    refine ⟨hnp, hmeq.trans ?_⟩
    rw [Complex.exp_neg, Complex.exp_natCast_mul, Complex.exp_log hu0]
  have hΦ_inj : InjOn Φ D' := by
    intro u₁ hu₁ u₂ hu₂ heq
    rcases eq_or_ne u₁ 0 with rfl | hu₁0
    · rcases eq_or_ne u₂ 0 with rfl | hu₂0
      · rfl
      · have hp1 : 0 < poleMultiplicity f (Φ 0) := by rw [hΦ_0]; exact hm_pos
        rw [heq, (hΦ_spec u₂ hu₂ hu₂0).1] at hp1; exact absurd hp1 (lt_irrefl 0)
    · rcases eq_or_ne u₂ 0 with rfl | hu₂0
      · have hp2 : 0 < poleMultiplicity f (Φ 0) := by rw [hΦ_0]; exact hm_pos
        rw [← heq, (hΦ_spec u₁ hu₁ hu₁0).1] at hp2; exact absurd hp2 (lt_irrefl 0)
      · obtain ⟨hnp₁, hmeq₁⟩ := hΦ_spec u₁ hu₁ hu₁0
        obtain ⟨_, hmeq₂⟩ := hΦ_spec u₂ hu₂ hu₂0
        have hpow_eq : u₁ ^ m = u₂ ^ m := inv_injective (hmeq₁.symm.trans (heq ▸ hmeq₂))
        let ω : ℂ := u₂ / u₁
        have hu₂_eq : u₂ = ω * u₁ := (div_mul_cancel₀ u₂ hu₁0).symm
        have hω_pow : ω ^ m = 1 := by
          dsimp [ω]; rw [div_pow, hpow_eq, div_self (pow_ne_zero m hu₂0)]
        have hω_norm : ‖ω‖ = 1 := by
          have h1 : ‖ω‖ ^ m = (1 : ℝ) ^ m := by rw [one_pow, ← norm_pow, hω_pow, norm_one]
          exact (pow_left_inj₀ (norm_nonneg _) zero_le_one hm_ne).mp h1
        have hz_gt : R' < ‖meroEval f (Φ u₁)‖ := by
          rw [hmeq₁, norm_inv, norm_pow]
          have hpow_lt : ‖u₁‖ ^ m < (R' ^ (-1 / (m : ℝ))) ^ m :=
            pow_lt_pow_left₀ (mem_ball_zero_iff.mp hu₁) (norm_nonneg _) hm_ne
          have hrpow_m : (R' ^ (-1 / (m : ℝ))) ^ m = R'⁻¹ := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hR'_pos.le]
            have hm_ne_r : (m : ℝ) ≠ 0 := hm_real_pos.ne'
            have hexp_m1 : -1 / (m : ℝ) * (m : ℝ) = -1 := by field_simp [hm_ne_r]
            rw [hexp_m1, Real.rpow_neg_one]
          rw [hrpow_m] at hpow_lt
          exact (lt_inv_comm₀ hR'_pos (pow_pos (norm_pos_iff.mpr hu₁0) m)).mpr hpow_lt
        have hd_ne : deriv (meroEval f) (Φ u₁) ≠ 0 :=
          hf.meromorphicOn.deriv_meroEval_ne_zero hnp₁ fun hcv ↦
            hz_gt.not_ge (hR'_S _ (mem_finiteSingularValues_iff.mpr (Or.inl hcv)))
        obtain ⟨W_z, hWz_nhds, hinj_Wz⟩ :=
          (TauCeti.exists_injOn_nhds_iff_deriv_ne_zero (analyticAt_meroEval hnp₁)).mpr hd_ne
        let Φ_ω : ℂ → ℂ := fun u ↦ Φ (ω * u)
        have hω_maps : ∀ u ∈ D', ω * u ∈ D' := fun u hu ↦ by
          rw [mem_ball_zero_iff, norm_mul, hω_norm, one_mul]; exact mem_ball_zero_iff.mp hu
        have hΦω_an : AnalyticOnNhd ℂ Φ_ω D' :=
          analyticOnNhd_of_differentiableAt isOpen_ball fun u hu ↦
            (hΦ_an _ (hω_maps u hu)).differentiableAt.comp u (differentiableAt_id.const_mul ω)
        have hΦω_u₁ : Φ_ω u₁ = Φ u₁ := by dsimp [Φ_ω]; rw [← hu₂_eq, heq]
        have hgerm_eq : Φ_ω =ᶠ[𝓝 u₁] Φ := by
          filter_upwards [(hΦ_an u₁ hu₁).continuousAt hWz_nhds,
            (hΦω_an u₁ hu₁).continuousAt (hΦω_u₁ ▸ hWz_nhds),
            isOpen_ball.mem_nhds hu₁, isOpen_ne.mem_nhds hu₁0] with u huW₁ huW₂ huD hu_ne
          apply hinj_Wz huW₂ huW₁
          have hωu_ne : ω * u ≠ 0 :=
            mul_ne_zero (norm_ne_zero_iff.mp (hω_norm ▸ one_ne_zero)) hu_ne
          rw [(hΦ_spec (ω * u) (hω_maps u huD) hωu_ne).2, (hΦ_spec u huD hu_ne).2,
            mul_pow, hω_pow, one_mul]
        have heq_D' : EqOn Φ_ω Φ D' :=
          hΦω_an.eqOn_of_preconnected_of_eventuallyEq hΦ_an (convex_ball 0 r').isPreconnected
            hu₁ hgerm_eq
        have hd_Φ : HasDerivAt Φ (deriv Φ 0) 0 :=
          (hΦ_an 0 (mem_ball_self hr'_pos)).differentiableAt.hasDerivAt
        have hd_Φω : HasDerivAt Φ_ω (deriv Φ 0 * ω) 0 := by
          have hd_in : HasDerivAt (fun u ↦ ω * u) ω 0 := by
            simpa using (hasDerivAt_id (0 : ℂ)).const_mul ω
          have hd_out : HasDerivAt Φ (deriv Φ 0) (ω * 0) := by simp [hd_Φ]
          exact hd_out.comp 0 hd_in
        have hgerm0 : Φ =ᶠ[𝓝 0] Φ_ω :=
          Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hr'_pos) fun u hu ↦ (heq_D' hu).symm
        have hderiv_eq : deriv Φ 0 = deriv Φ 0 * ω :=
          (hd_Φ.congr_of_eventuallyEq hgerm0.symm).unique hd_Φω
        have hd0_ne : deriv Φ 0 ≠ 0 :=
          norm_ne_zero_iff.mp (hΦ_norm ▸ (poleScale_pos hf.meromorphicOn ha).ne')
        have hω_one : ω = 1 := mul_left_cancel₀ hd0_ne (hderiv_eq.symm.trans (mul_one _).symm)
        rw [hu₂_eq, hω_one, one_mul]
  refine ⟨R', Φ, hR'_pos, hR'_lt, hΦ_an, hΦ_inj, hΦ_0, hΦ_norm, hΦ_spec, fun R hR ↦ ?_⟩
  have hR_gt_R' : R' < R := hR'_lt.trans_le hR
  have hR_pos : 0 < R := hR₀.trans_le hR
  let r_R : ℝ := R ^ (-1 / (m : ℝ))
  have hrR_pos : 0 < r_R := Real.rpow_pos_of_pos hR_pos _
  have hrR_lt_r' : r_R < r' :=
    Real.rpow_lt_rpow_of_neg hR'_pos hR_gt_R' (div_neg_of_neg_of_pos (by norm_num) hm_real_pos)
  have hclosed_sub : Metric.closedBall (0 : ℂ) r_R ⊆ D' := closedBall_subset_ball hrR_lt_r'
  let D_R : Set ℂ := Metric.ball 0 r_R
  let V_R : Set ℂ := Φ '' D_R
  have hDR_sub : D_R ⊆ D' := ball_subset_closedBall.trans hclosed_sub
  have hVR_open : IsOpen V_R :=
    TauCeti.isOpen_image_of_differentiableOn_of_injOn isOpen_ball
      (hΦ_an.mono hDR_sub).differentiableOn (hΦ_inj.mono hDR_sub)
  have ha_VR : a ∈ V_R := ⟨0, mem_ball_self hrR_pos, hΦ_0⟩
  have hVR_conn : IsConnected V_R :=
    ((convex_ball (0 : ℂ) r_R).isConnected ⟨0, mem_ball_self hrR_pos⟩).image Φ
      (hΦ_an.mono hDR_sub).continuousOn
  have hVR_sub_W : V_R ⊆ meroExteriorPreimage f R := by
    rintro _ ⟨u, hu, rfl⟩
    rw [mem_meroExteriorPreimage_iff]
    rcases eq_or_ne u 0 with rfl | hu0
    · left; rw [hΦ_0]; exact hm_pos
    · right
      rw [(hΦ_spec u (hDR_sub hu) hu0).2, norm_inv, norm_pow]
      have hpow_lt : ‖u‖ ^ m < (R ^ (-1 / (m : ℝ))) ^ m :=
        pow_lt_pow_left₀ (mem_ball_zero_iff.mp hu) (norm_nonneg _) hm_ne
      have hrpow_m : (R ^ (-1 / (m : ℝ))) ^ m = R⁻¹ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hR_pos.le]
        have hm_ne_r : (m : ℝ) ≠ 0 := hm_real_pos.ne'
        have hexp_m1 : -1 / (m : ℝ) * (m : ℝ) = -1 := by field_simp [hm_ne_r]
        rw [hexp_m1, Real.rpow_neg_one]
      rw [hrpow_m] at hpow_lt
      exact (lt_inv_comm₀ hR_pos (pow_pos (norm_pos_iff.mpr hu0) m)).mpr hpow_lt
  have hΦ_cont_cl : ContinuousOn Φ (Metric.closedBall 0 r_R) :=
    (hΦ_an.mono hclosed_sub).continuousOn
  have hcl_eq : closure V_R = Φ '' Metric.closedBall 0 r_R := by
    have hcomp : IsCompact (Φ '' Metric.closedBall 0 r_R) :=
      (isCompact_closedBall 0 r_R).image_of_continuousOn hΦ_cont_cl
    refine Subset.antisymm (closure_minimal (image_mono ball_subset_closedBall) hcomp.isClosed) ?_
    have hΦ_cont_ball : ContinuousOn Φ (closure D_R) := by
      dsimp [D_R]; rw [closure_ball 0 hrR_pos.ne']; exact hΦ_cont_cl
    have himg_cl := hΦ_cont_ball.image_closure
    dsimp [D_R] at himg_cl
    rwa [closure_ball 0 hrR_pos.ne'] at himg_cl
  have hcl_inter_W : closure V_R ∩ meroExteriorPreimage f R ⊆ V_R := by
    rintro z ⟨hz_cl, hz_W⟩
    rw [hcl_eq] at hz_cl
    obtain ⟨u, hu_cl, rfl⟩ := hz_cl
    by_cases hu_lt : ‖u‖ < r_R
    · exact ⟨u, mem_ball_zero_iff.mpr hu_lt, rfl⟩
    · have hu_eq_rR : ‖u‖ = r_R := le_antisymm (mem_closedBall_zero_iff.mp hu_cl) (not_lt.mp hu_lt)
      have hu0 : u ≠ 0 := norm_ne_zero_iff.mp (hu_eq_rR ▸ hrR_pos.ne')
      obtain ⟨hnp, hmeq⟩ := hΦ_spec u (hclosed_sub hu_cl) hu0
      have hnorm_R : ‖meroEval f (Φ u)‖ = R := by
        rw [hmeq, norm_inv, norm_pow, hu_eq_rR]; dsimp [r_R]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hR_pos.le]
        have hm_ne_r : (m : ℝ) ≠ 0 := hm_real_pos.ne'
        have hexp_m1 : -1 / (m : ℝ) * (m : ℝ) = -1 := by field_simp [hm_ne_r]
        rw [hexp_m1, Real.rpow_neg_one, inv_inv]
      rcases mem_meroExteriorPreimage_iff.mp hz_W with hp | hgt
      · rw [hnp] at hp; exact absurd hp (lt_irrefl 0)
      · rw [hnorm_R] at hgt; exact absurd hgt (lt_irrefl R)
  have hVR_eq_tract : V_R = poleTract f a R := by
    rw [poleTract_def]
    refine Subset.antisymm (hVR_conn.isPreconnected.subset_connectedComponentIn ha_VR hVR_sub_W) ?_
    exact isPreconnected_connectedComponentIn.subset_of_closure_inter_subset hVR_open
      ⟨a, mem_connectedComponentIn (hVR_sub_W ha_VR), ha_VR⟩
      fun z ⟨hzcl, hzC⟩ ↦ hcl_inter_W ⟨hzcl, connectedComponentIn_subset _ _ hzC⟩
  exact ⟨hVR_eq_tract, hVR_eq_tract ▸ hcl_eq⟩

/-- **Biholomorphic uniformization of pole tracts in class $\mathcal{B}$ (Mayer–Urbański Lemma
3.1).** For any `f ∈ B`, any `R₀ > 0` with `closure (finiteSingularValues f) ⊆ Metric.ball 0 R₀`,
and any pole `a ∈ meromorphicPoles f` of multiplicity `m = poleMultiplicity f a`, there exist
holomorphic maps `Ψ` (on `poleTract f a R₀`) and `Φ` (on `Metric.ball 0 (R₀ ^ (-1 / m))`) that are
mutually inverse biholomorphisms, mapping `poleTract f a R` onto `Metric.ball 0 (R ^ (-1 / m))` for
every `R ≥ R₀`, with `Ψ a = 0`, `Φ 0 = a`, `‖deriv Ψ a‖ = (poleScale f a)⁻¹`,
`‖deriv Φ 0‖ = poleScale f a`, and `meroEval f z = (Ψ z ^ m)⁻¹` on `poleTract f a R₀ \ {a}`. -/
theorem exists_poleTract_biholomorphism {f : ℂ → ℂ} (hf : InClassB f) {R₀ : ℝ} (hR₀ : 0 < R₀)
    (hS : closure (finiteSingularValues f) ⊆ Metric.ball 0 R₀) {a : ℂ}
    (ha : a ∈ meromorphicPoles f) :
    ∃ (Ψ Φ : ℂ → ℂ),
      AnalyticOnNhd ℂ Ψ (poleTract f a R₀) ∧
      AnalyticOnNhd ℂ Φ (Metric.ball 0 (R₀ ^ (-1 / (poleMultiplicity f a : ℝ)))) ∧
      LeftInvOn Ψ Φ (Metric.ball 0 (R₀ ^ (-1 / (poleMultiplicity f a : ℝ)))) ∧
      RightInvOn Ψ Φ (poleTract f a R₀) ∧
      Ψ a = 0 ∧ Φ 0 = a ∧
      ‖deriv Ψ a‖ = (poleScale f a)⁻¹ ∧ ‖deriv Φ 0‖ = poleScale f a ∧
      (∀ R ≥ R₀,
        BijOn Ψ (poleTract f a R) (Metric.ball 0 (R ^ (-1 / (poleMultiplicity f a : ℝ)))) ∧
        BijOn Φ (Metric.ball 0 (R ^ (-1 / (poleMultiplicity f a : ℝ)))) (poleTract f a R)) ∧
      (∀ z ∈ poleTract f a R₀, z ≠ a →
        poleMultiplicity f z = 0 ∧ meroEval f z = (Ψ z ^ poleMultiplicity f a)⁻¹) := by
  set m := poleMultiplicity f a
  have hm_real_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr (mem_meromorphicPoles_iff.mp ha)
  obtain ⟨R', Φ, hR'_pos, hR'_lt, hΦ_an', hΦ_inj', hΦ_0, hΦ_norm, hΦ_spec, hΦ_tracts⟩ :=
    exists_poleTract_parametrization hf hR₀ hS ha
  let r₀ : ℝ := R₀ ^ (-1 / (m : ℝ))
  have hr₀_pos : 0 < r₀ := Real.rpow_pos_of_pos hR₀ _
  have hr₀_lt : r₀ < R' ^ (-1 / (m : ℝ)) :=
    Real.rpow_lt_rpow_of_neg hR'_pos hR'_lt (div_neg_of_neg_of_pos (by norm_num) hm_real_pos)
  let D₀ : Set ℂ := Metric.ball 0 r₀
  have hD₀_sub : D₀ ⊆ Metric.ball 0 (R' ^ (-1 / (m : ℝ))) := ball_subset_ball hr₀_lt.le
  have hΦ_an : AnalyticOnNhd ℂ Φ D₀ := hΦ_an'.mono hD₀_sub
  have hΦ_inj : InjOn Φ D₀ := hΦ_inj'.mono hD₀_sub
  have htract₀ : Φ '' D₀ = poleTract f a R₀ := (hΦ_tracts R₀ le_rfl).1
  let Ψ : ℂ → ℂ := Function.invFunOn Φ D₀
  have hU₀_open : IsOpen (poleTract f a R₀) := isOpen_poleTract hf.meromorphicOn a R₀
  have hΨ_an : AnalyticOnNhd ℂ Ψ (poleTract f a R₀) := by
    rw [← htract₀]
    exact (hΦ_an.differentiableOn.invFunOn isOpen_ball hΦ_inj).analyticOnNhd
      (htract₀.symm ▸ hU₀_open)
  have hleft : LeftInvOn Ψ Φ D₀ := hΦ_inj.leftInvOn_invFunOn
  have hright : RightInvOn Ψ Φ (poleTract f a R₀) := by
    intro z hz; rw [← htract₀] at hz; rcases hz with ⟨u, hu, rfl⟩; rw [hleft hu]
  have hΨ_a : Ψ a = 0 := by rw [← hΦ_0]; exact hleft (mem_ball_self hr₀_pos)
  have hΨ_norm : ‖deriv Ψ a‖ = (poleScale f a)⁻¹ := by
    have hd_inv :=
      TauCeti.hasDerivAt_invFunOn hΦ_an.differentiableOn isOpen_ball hΦ_inj (mem_ball_self hr₀_pos)
    rw [hΦ_0] at hd_inv
    rw [hd_inv.deriv, norm_inv, hΦ_norm]
  refine ⟨Ψ, Φ, hΨ_an, hΦ_an, hleft, hright, hΨ_a, hΦ_0, hΨ_norm, hΦ_norm,
    fun R hR ↦ ?_, fun z hz hza ↦ ?_⟩
  · have hrR_le : R ^ (-1 / (m : ℝ)) ≤ r₀ := by
      rcases eq_or_lt_of_le hR with rfl | hlt
      · exact le_rfl
      · exact (Real.rpow_lt_rpow_of_neg hR₀ hlt
          (div_neg_of_neg_of_pos (by norm_num) hm_real_pos)).le
    let D_R := Metric.ball (0 : ℂ) (R ^ (-1 / (m : ℝ)))
    have hDR_sub : D_R ⊆ D₀ := ball_subset_ball hrR_le
    have himg : Φ '' D_R = poleTract f a R := (hΦ_tracts R hR).1
    have hbij_Φ : BijOn Φ D_R (poleTract f a R) :=
      ⟨himg ▸ mapsTo_image Φ D_R, hΦ_inj.mono hDR_sub, himg ▸ surjOn_image Φ D_R⟩
    have hmaps_Ψ : MapsTo Ψ (poleTract f a R) D_R := by
      intro z hz; rw [← himg] at hz
      rcases hz with ⟨u, hu, rfl⟩; rw [hleft (hDR_sub hu)]; exact hu
    have hinj_Ψ : InjOn Ψ (poleTract f a R) := fun z₁ hz₁ z₂ hz₂ heq ↦ by
      have hU_sub := antitone_poleTract f a hR
      rw [← hright (hU_sub hz₁), ← hright (hU_sub hz₂), heq]
    have hsurj_Ψ : SurjOn Ψ (poleTract f a R) D_R := fun u hu ↦
      ⟨Φ u, himg ▸ mem_image_of_mem Φ hu, hleft (hDR_sub hu)⟩
    exact ⟨⟨hmaps_Ψ, hinj_Ψ, hsurj_Ψ⟩, hbij_Φ⟩
  · rw [← htract₀] at hz
    rcases hz with ⟨u, hu, rfl⟩
    have hu0 : u ≠ 0 := fun h0 ↦ hza (h0 ▸ hΦ_0)
    rw [hleft hu]; exact hΦ_spec u (hD₀_sub hu) hu0

/-- For `f ∈ B`, `closure (finiteSingularValues f) ⊆ Metric.ball 0 R₀` (`R₀ > 0`), any pole `a`,
and `R ≥ R₀`, `closure (poleTract f a R)` is compact. -/
theorem isCompact_closure_poleTract {f : ℂ → ℂ} (hf : InClassB f) {R₀ : ℝ} (hR₀ : 0 < R₀)
    (hS : closure (finiteSingularValues f) ⊆ Metric.ball 0 R₀) {a : ℂ}
    (ha : a ∈ meromorphicPoles f) {R : ℝ} (hR : R₀ ≤ R) :
    IsCompact (closure (poleTract f a R)) := by
  obtain ⟨R', Φ, hR'_pos, hR'_lt, hΦ_an, _, _, _, _, hΦ_tracts⟩ :=
    exists_poleTract_parametrization hf hR₀ hS ha
  have hm_pos : 0 < (poleMultiplicity f a : ℝ) := Nat.cast_pos.mpr (mem_meromorphicPoles_iff.mp ha)
  have hr_lt : R ^ (-1 / (poleMultiplicity f a : ℝ)) < R' ^ (-1 / (poleMultiplicity f a : ℝ)) :=
    Real.rpow_lt_rpow_of_neg hR'_pos (hR'_lt.trans_le hR)
      (div_neg_of_neg_of_pos (by norm_num) hm_pos)
  rw [(hΦ_tracts R hR).2]
  exact (isCompact_closedBall 0 _).image_of_continuousOn
    (hΦ_an.mono (closedBall_subset_ball hr_lt)).continuousOn

/-- Every pole tract `poleTract f a R` (`R ≥ R₀`) of `f ∈ B` is bounded. -/
theorem isBounded_poleTract {f : ℂ → ℂ} (hf : InClassB f) {R₀ : ℝ} (hR₀ : 0 < R₀)
    (hS : closure (finiteSingularValues f) ⊆ Metric.ball 0 R₀) {a : ℂ}
    (ha : a ∈ meromorphicPoles f) {R : ℝ} (hR : R₀ ≤ R) :
    Bornology.IsBounded (poleTract f a R) :=
  (isCompact_closure_poleTract hf hR₀ hS ha hR).isBounded.subset subset_closure

/-- Every pole tract `poleTract f a R` (`R ≥ R₀`) of `f ∈ B` is simply connected. -/
theorem isSimplyConnected_poleTract {f : ℂ → ℂ} (hf : InClassB f) {R₀ : ℝ} (hR₀ : 0 < R₀)
    (hS : closure (finiteSingularValues f) ⊆ Metric.ball 0 R₀) {a : ℂ}
    (ha : a ∈ meromorphicPoles f) {R : ℝ} (hR : R₀ ≤ R) :
    IsSimplyConnected (poleTract f a R) := by
  obtain ⟨R', Φ, hR'_pos, hR'_lt, hΦ_an, hΦ_inj, _, _, _, hΦ_tracts⟩ :=
    exists_poleTract_parametrization hf hR₀ hS ha
  let m := poleMultiplicity f a
  let r_R := R ^ (-1 / (m : ℝ))
  have hrR_pos : 0 < r_R := Real.rpow_pos_of_pos (hR₀.trans_le hR) _
  have hm_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr (mem_meromorphicPoles_iff.mp ha)
  have hDR_sub : Metric.ball (0 : ℂ) r_R ⊆ Metric.ball 0 (R' ^ (-1 / (m : ℝ))) :=
    ball_subset_ball (Real.rpow_lt_rpow_of_neg hR'_pos (hR'_lt.trans_le hR)
      (div_neg_of_neg_of_pos (by norm_num) hm_pos)).le
  have : ContractibleSpace ↥(Metric.ball (0 : ℂ) r_R) :=
    (convex_ball (0 : ℂ) r_R).contractibleSpace ⟨0, mem_ball_self hrR_pos⟩
  have hsc_ball : IsSimplyConnected (Metric.ball (0 : ℂ) r_R) :=
    SimplyConnectedSpace.ofContractible _
  rw [← (hΦ_tracts R hR).1]
  exact TauCeti.isSimplyConnected_image_of_differentiableOn_of_injOn isOpen_ball hsc_ball
    (hΦ_an.mono hDR_sub).differentiableOn (hΦ_inj.mono hDR_sub)

/-- Each pole tract `poleTract f a R` (`R ≥ R₀`) contains `a` as its unique pole:
`poleTract f a R ∩ meromorphicPoles f = {a}`. -/
theorem poleTract_inter_meromorphicPoles {f : ℂ → ℂ} (hf : InClassB f) {R₀ : ℝ} (hR₀ : 0 < R₀)
    (hS : closure (finiteSingularValues f) ⊆ Metric.ball 0 R₀) {a : ℂ}
    (ha : a ∈ meromorphicPoles f) {R : ℝ} (hR : R₀ ≤ R) :
    poleTract f a R ∩ meromorphicPoles f = {a} := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hspec⟩ :=
    exists_poleTract_biholomorphism hf hR₀ hS ha
  ext z
  rw [mem_inter_iff, mem_singleton_iff]
  refine ⟨fun ⟨hzU, hzp⟩ ↦ ?_, ?_⟩
  · by_contra hza
    have hnp := (hspec z (antitone_poleTract f a hR hzU) hza).1
    exact absurd (mem_meromorphicPoles_iff.mp hzp) (by simp [hnp])
  · rintro rfl; exact ⟨self_mem_poleTract ha R, ha⟩

/-- Distinct poles `a₁ ≠ a₂` of `f ∈ B` have pairwise disjoint pole tracts above `R₀`. -/
theorem disjoint_poleTract {f : ℂ → ℂ} (hf : InClassB f) {R₀ : ℝ} (hR₀ : 0 < R₀)
    (hS : closure (finiteSingularValues f) ⊆ Metric.ball 0 R₀) {a₁ a₂ : ℂ}
    (ha₁ : a₁ ∈ meromorphicPoles f) (ha₂ : a₂ ∈ meromorphicPoles f) (hne : a₁ ≠ a₂)
    {R : ℝ} (hR : R₀ ≤ R) :
    Disjoint (poleTract f a₁ R) (poleTract f a₂ R) := by
  rcases poleTract_eq_or_disjoint f a₁ a₂ R with heq | hdisj
  · exfalso
    have ha₂_in : a₂ ∈ poleTract f a₁ R ∩ meromorphicPoles f :=
      ⟨heq ▸ self_mem_poleTract ha₂ R, ha₂⟩
    rw [poleTract_inter_meromorphicPoles hf hR₀ hS ha₁ hR, mem_singleton_iff] at ha₂_in
    exact hne ha₂_in.symm
  · exact hdisj

/-- **Rippon–Stallard pole-tract exhaustion (`[RS99a, Lemma 2.1]`).** If `f ∈ B` and `∞` is not a
meromorphic asymptotic value of `f`, then for any `R₀ > 0` with
`closure (finiteSingularValues f) ⊆ Metric.ball 0 R₀` and every `R ≥ R₀`,
`meroExteriorPreimage f R = ⋃ a ∈ meromorphicPoles f, poleTract f a R`. -/
theorem meroExteriorPreimage_eq_biUnion_poleTract {f : ℂ → ℂ} (hf : InClassB f)
    (hno_av : ¬ IsMeromorphicAsymptoticValue f (∞ : OnePoint ℂ)) {R₀ : ℝ} (hR₀ : 0 < R₀)
    (hS : closure (finiteSingularValues f) ⊆ Metric.ball 0 R₀) {R : ℝ} (hR : R₀ ≤ R) :
    meroExteriorPreimage f R = ⋃ a ∈ meromorphicPoles f, poleTract f a R := by
  refine Subset.antisymm (fun z₀ hz₀ ↦ ?_)
    (iUnion₂_subset fun a _ ↦ poleTract_subset_meroExteriorPreimage f a R)
  rw [mem_iUnion₂]
  rcases Nat.eq_zero_or_pos (poleMultiplicity f z₀) with hz₀_np | hz₀_p
  · have hR_pos : 0 < R := hR₀.trans_le hR
    have hw₀_gt : R < ‖meroEval f z₀‖ := by
      rcases mem_meroExteriorPreimage_iff.mp hz₀ with hp | hgt
      · omega
      · exact hgt
    have hw₀_ne : meroEval f z₀ ≠ 0 := norm_ne_zero_iff.mp (hR_pos.trans hw₀_gt).ne'
    obtain ⟨R', hR'_pos, hR'_lt, hR'_S⟩ := exists_radius_between_singularValues hf hR₀ hS
    let ζ₀ : ℂ := -Complex.log (meroEval f z₀)
    have hζ₀_exp : meroEval f z₀ = Complex.exp (-ζ₀) := by simp [ζ₀, Complex.exp_log hw₀_ne]
    have hζ₀_re : ζ₀.re < -Real.log R' := by
      simp only [ζ₀, Complex.neg_re, Complex.log_re, neg_lt_neg_iff]
      exact Real.log_lt_log hR'_pos ((hR'_lt.trans_le hR).trans hw₀_gt)
    obtain ⟨F, hF_an, hF_z₀, hF_spec, _, _⟩ :=
      exists_analyticOnNhd_halfPlane_inverse hf.meromorphicOn hR'_pos hR'_S hζ₀_re hz₀_np hζ₀_exp
    let γ_pos : ℝ → ℂ := fun t ↦ F (ζ₀ - (t : ℂ))
    have hsub_H' : ∀ t : ℝ, 0 ≤ t → ζ₀ - (t : ℂ) ∈ {ζ : ℂ | ζ.re < -Real.log R'} :=
      fun t ht ↦ by simp only [mem_ofPred, Complex.sub_re, Complex.ofReal_re]; linarith
    have hγ_cont : ContinuousOn γ_pos (Ici 0) := fun t ht ↦ by
      have hsub_cont : ContinuousAt (fun s : ℝ ↦ ζ₀ - (s : ℂ)) t :=
        continuousAt_const.sub Complex.continuous_ofReal.continuousAt
      exact (ContinuousAt.comp (g := F) (f := fun s : ℝ ↦ ζ₀ - (s : ℂ))
        (hF_an _ (hsub_H' t ht)).continuousAt hsub_cont).continuousWithinAt
    have hγ_spec : ∀ t : ℝ, 0 ≤ t →
        poleMultiplicity f (γ_pos t) = 0 ∧
          meroEval f (γ_pos t) = Complex.exp (t : ℂ) * meroEval f z₀ := fun t ht ↦ by
      obtain ⟨hnp, hmeq⟩ := hF_spec _ (hsub_H' t ht)
      refine ⟨hnp, hmeq.trans ?_⟩
      rw [neg_sub, sub_eq_add_neg, Complex.exp_add, ← hζ₀_exp]
    have hγ_in_W : ∀ t : ℝ, 0 ≤ t → γ_pos t ∈ meroExteriorPreimage f R := fun t ht ↦ by
      rw [mem_meroExteriorPreimage_iff]; right
      rw [(hγ_spec t ht).2, norm_mul, Complex.norm_exp, Complex.ofReal_re]
      nlinarith [Real.one_le_exp ht]
    have hnot_cob : ¬ Tendsto γ_pos atTop (Bornology.cobounded ℂ) := by
      intro hcob
      let γ : ℝ → ℂ := fun t ↦ γ_pos (max t 0)
      have hmax_top : Tendsto (fun t : ℝ ↦ max t 0) atTop atTop :=
        Filter.tendsto_atTop_mono (fun t ↦ le_max_left t 0) tendsto_id
      have hγ_all_cont : Continuous γ :=
        hγ_cont.comp_continuous (continuous_id.max continuous_const) fun t ↦ le_max_right t 0
      have hγ_lim_inf : Tendsto (fun t ↦ TauCeti.RiemannSurface.sphereMap f (γ t))
          atTop (𝓝 (∞ : OnePoint ℂ)) := by
        have hcoe : ∀ t : ℝ, TauCeti.RiemannSurface.sphereMap f (γ t) =
            (meroEval f (γ t) : OnePoint ℂ) := fun t ↦
          sphereMap_eq_coe_meroEval hf.meromorphicOn (hγ_spec (max t 0) (le_max_right t 0)).1
        simp_rw [hcoe]
        refine OnePoint.tendsto_coe_infty.comp ?_
        rw [coclosedCompact_eq_cocompact, Metric.cobounded_eq_cocompact.symm,
          ← tendsto_norm_atTop_iff_cobounded]
        refine Filter.tendsto_atTop_mono (fun t : ℝ ↦ ?_)
          ((Real.tendsto_exp_atTop.comp hmax_top).atTop_mul_const (hR_pos.trans hw₀_gt))
        rw [(hγ_spec (max t 0) (le_max_right t 0)).2, norm_mul, Complex.norm_exp,
          Complex.ofReal_re]
        rfl
      exact hno_av (isMeromorphicAsymptoticValue_iff.mpr
        ⟨hf.meromorphicOn, γ, hγ_all_cont, hcob.comp hmax_top, hγ_lim_inf⟩)
    rw [← tendsto_norm_atTop_iff_cobounded, Filter.tendsto_atTop] at hnot_cob
    push Not at hnot_cob
    obtain ⟨M, hfreq_M⟩ := hnot_cob
    let A : Set ℝ := {t : ℝ | 0 ≤ t ∧ γ_pos t ∈ Metric.closedBall (0 : ℂ) M}
    have hfreq_A : ∃ᶠ t in atTop, t ∈ A :=
      (hfreq_M.and_eventually (Filter.Ici_mem_atTop 0)).mono fun t ⟨hM, ht0⟩ ↦
        ⟨ht0, mem_closedBall_zero_iff.mpr hM.le⟩
    let F_fil : Filter ℝ := atTop ⊓ 𝓟 A
    have hF_ne : F_fil.NeBot := Filter.frequently_iff_neBot.mp hfreq_A
    have hA_mem : A ∈ F_fil := Filter.mem_inf_of_right (Filter.mem_principal_self A)
    have hmap_le : Filter.map γ_pos F_fil ≤ 𝓟 (Metric.closedBall (0 : ℂ) M) := by
      rw [Filter.map_le_iff_le_comap, Filter.comap_principal]
      exact inf_le_right.trans (principal_mono.mpr fun t ht ↦ ht.2)
    obtain ⟨a_pole, _, hcl⟩ :=
      (isCompact_closedBall (0 : ℂ) M).exists_clusterPt (f := Filter.map γ_pos F_fil) hmap_le
    have hsphere_lim : Tendsto (fun t ↦ TauCeti.RiemannSurface.sphereMap f (γ_pos t)) F_fil
        (𝓝 (∞ : OnePoint ℂ)) := by
      have hcoe_lim : Tendsto (fun t : ℝ ↦ (meroEval f (γ_pos t) : OnePoint ℂ)) F_fil
          (𝓝 (∞ : OnePoint ℂ)) := by
        refine OnePoint.tendsto_coe_infty.comp ?_
        rw [coclosedCompact_eq_cocompact, Metric.cobounded_eq_cocompact.symm,
          ← tendsto_norm_atTop_iff_cobounded]
        have hexp_lim : Tendsto (fun t : ℝ ↦ Real.exp t * ‖meroEval f z₀‖) F_fil atTop :=
          (Real.tendsto_exp_atTop.atTop_mul_const (hR_pos.trans hw₀_gt)).mono_left inf_le_left
        refine Filter.tendsto_atTop_mono' _ ?_ hexp_lim
        exact Filter.eventually_inf_principal.mpr (Filter.Eventually.of_forall fun t ht ↦ by
          dsimp only
          rw [(hγ_spec t ht.1).2, norm_mul, Complex.norm_exp, Complex.ofReal_re])
      refine hcoe_lim.congr' ?_
      exact Filter.eventually_inf_principal.mpr (Filter.Eventually.of_forall fun t ht ↦
        (sphereMap_eq_coe_meroEval hf.meromorphicOn (hγ_spec t ht.1).1).symm)
    have hcl_sphere : ClusterPt (TauCeti.RiemannSurface.sphereMap f a_pole)
        (𝓝 (∞ : OnePoint ℂ)) := by
      have h1 : ClusterPt (TauCeti.RiemannSurface.sphereMap f a_pole)
          (Filter.map (TauCeti.RiemannSurface.sphereMap f ∘ γ_pos) F_fil) := by
        rw [← Filter.map_map]
        exact hcl.map (continuous_sphereMap_of_meromorphicOn hf.meromorphicOn).continuousAt
          tendsto_map
      exact h1.mono hsphere_lim
    have hsphere_a : TauCeti.RiemannSurface.sphereMap f a_pole = (∞ : OnePoint ℂ) :=
      eq_of_clusterPt_nhds hcl_sphere
    have ha_mem : a_pole ∈ meromorphicPoles f :=
      mem_meromorphicPoles_iff.mpr
        ((sphereMap_eq_infty_iff_poleMultiplicity_pos hf.meromorphicOn a_pole).mp hsphere_a)
    have hU_nhds : poleTract f a_pole R ∈ 𝓝 a_pole :=
      (isOpen_poleTract hf.meromorphicOn a_pole R).mem_nhds (self_mem_poleTract ha_mem R)
    have hne_inter : (𝓝 a_pole ⊓ Filter.map γ_pos F_fil).NeBot := hcl
    obtain ⟨_, hw_U, ⟨T, hT_A, rfl⟩⟩ :=
      Filter.nonempty_of_mem (f := 𝓝 a_pole ⊓ Filter.map γ_pos F_fil)
        (Filter.inter_mem_inf hU_nhds (Filter.image_mem_map hA_mem))
    refine ⟨a_pole, ha_mem, ?_⟩
    have hseg_conn : IsPreconnected (γ_pos '' Icc 0 T) :=
      isPreconnected_Icc.image γ_pos (hγ_cont.mono Icc_subset_Ici_self)
    have hseg_W : γ_pos '' Icc 0 T ⊆ meroExteriorPreimage f R := by
      rintro _ ⟨t, ht, rfl⟩; exact hγ_in_W t ht.1
    have hz₀_in_seg : z₀ ∈ γ_pos '' Icc 0 T := ⟨0, ⟨le_rfl, hT_A.1⟩, by simp [γ_pos, hF_z₀]⟩
    have hsub_comp : γ_pos '' Icc 0 T ⊆ connectedComponentIn (meroExteriorPreimage f R) (γ_pos T) :=
      hseg_conn.subset_connectedComponentIn ⟨T, ⟨hT_A.1, le_rfl⟩, rfl⟩ hseg_W
    rw [poleTract_def] at hw_U ⊢
    have hcomp_eq := connectedComponentIn_eq hw_U
    rw [← hcomp_eq] at hsub_comp
    exact hsub_comp hz₀_in_seg
  · exact ⟨z₀, mem_meromorphicPoles_iff.mpr hz₀_p,
      self_mem_poleTract (mem_meromorphicPoles_iff.mpr hz₀_p) R⟩

end PoleTractUniformization

end Dynamics
