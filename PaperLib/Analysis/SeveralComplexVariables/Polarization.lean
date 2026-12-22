module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Basic

import PaperLib.Analysis.SeveralComplexVariables.MonomialSeries.CauchyTaylor
import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Multivariate Holomorphic Polarization off the Conjugate Diagonal

This module proves complex analyticity of complex-differentiable maps into Banach spaces on open
subsets of `Fin n → ℂ` and `(Fin n → ℂ) × (Fin m → ℂ)`, introduces the conjugate domain
`Complex.conjDomain`, proves the real-subspace identity principle on open polydiscs and
preconnected open sets, and establishes D'Angelo's multivariate holomorphic polarization theorem
off the conjugate diagonal `(z, star z)` on `U ×ˢ conjDomain U`, together with a two-variable
bidisc kernel polarization witness and a disconnected-domain sharpness counterexample.

## Main declarations

* `Complex.analyticOnNhd_of_differentiableOn`,
  `Complex.analyticOnNhd_of_differentiableOn_prod`: complex differentiability on an open subset of
  `Fin n → ℂ` or `(Fin n → ℂ) × (Fin m → ℂ)` implies `AnalyticOnNhd` for complete codomains.
* `Complex.conjDomain`, `Complex.conjDomain_def`, `Complex.mem_conjDomain`,
  `Complex.conjDomain_conjDomain`, `Complex.star_mem_conjDomain_iff`, `Complex.conjDomain_empty`,
  `Complex.conjDomain_univ`, `Complex.conjDomain_nonempty`, `Complex.isOpen_conjDomain`,
  `Complex.isPreconnected_conjDomain`, `Complex.isConnected_conjDomain`,
  `Complex.conjDomain_polydisc`, `Complex.conjDomain_polydisc_zero`,
  `Complex.conjDomain_ball_zero`: the conjugate domain `{z | star z ∈ U}` and its involutive,
  topological, and polydisc properties.
* `Complex.eqOn_zero_polydisc_of_real`, `Complex.eqOn_zero_of_eventually_real_add`: multivariate
  real-subspace identity theorem on open polydiscs and preconnected open sets.
* `Complex.eqOn_zero_of_conj_diag_analyticOnNhd`, `Complex.eqOn_zero_of_conj_diag`,
  `Complex.eq_zero_of_conj_diag`, `Complex.eqOn_of_conj_diag_analyticOnNhd`,
  `Complex.eqOn_of_conj_diag`, `Complex.eq_of_conj_diag`: holomorphic polarization off the
  conjugate diagonal on `U ×ˢ conjDomain U`.
* `Complex.bidisc_kernel_polarization`,
  `Complex.exists_analyticOnNhd_conj_diag_eq_zero_ne_zero`: two-variable bidisc kernel
  polarization non-vacuity witness and disconnected-domain sharpness counterexample.

## References

* Jim Agler, Connor Evans, Zinaida Lykova, N. J. Young, *Boundary behavior of functions in the
  Schur-Agler class of the polydisc*, arXiv:2508.13742 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Metric Set Topology

namespace Complex

/-! ### Complex Analyticity on Coordinate and Product Domains -/

private def prodPiCLE (n m : ℕ) :
    ((Fin n → ℂ) × (Fin m → ℂ)) ≃L[ℂ] (Fin (n + m) → ℂ) where
  toFun p := Fin.addCases p.1 p.2
  map_add' p q := by
    ext k
    refine k.addCases (fun i ↦ ?_) (fun j ↦ ?_) <;> simp
  map_smul' c p := by
    ext k
    refine k.addCases (fun i ↦ ?_) (fun j ↦ ?_) <;> simp
  invFun w := (fun i ↦ w (Fin.castAdd m i), fun j ↦ w (Fin.natAdd n j))
  left_inv p := by
    ext i <;> simp
  right_inv w := by
    ext k
    refine k.addCases (fun i ↦ ?_) (fun j ↦ ?_) <;> simp
  continuous_toFun :=
    continuous_pi fun k ↦ k.addCases
      (fun i ↦ by simp only [Fin.addCases_left]; fun_prop)
      (fun j ↦ by simp only [Fin.addCases_right]; fun_prop)
  continuous_invFun := by fun_prop

private lemma prodPiCLE_symm_apply (n m : ℕ) (w : Fin (n + m) → ℂ) :
    (prodPiCLE n m).symm w = (fun i ↦ w (Fin.castAdd m i), fun j ↦ w (Fin.natAdd n j)) :=
  rfl

section AnalyticOfDifferentiable

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- Every complex-differentiable map `f : (Fin n → ℂ) → E` into a complex Banach space `E` on an
open set `U` is complex-analytic on `U`. -/
theorem analyticOnNhd_of_differentiableOn {n : ℕ} {f : (Fin n → ℂ) → E} {U : Set (Fin n → ℂ)}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) : AnalyticOnNhd ℂ f U := by
  simpa only [holomorphicTaylorCoeff_zero] using analyticOnNhd_holomorphicTaylorCoeff hU hf 0

/-- Every complex-differentiable map `f : (Fin n → ℂ) × (Fin m → ℂ) → E` into a complex Banach
space `E` on an open set `W` is complex-analytic on `W`. -/
theorem analyticOnNhd_of_differentiableOn_prod {n m : ℕ} {f : (Fin n → ℂ) × (Fin m → ℂ) → E}
    {W : Set ((Fin n → ℂ) × (Fin m → ℂ))} (hW : IsOpen W)
    (hf : DifferentiableOn ℂ f W) : AnalyticOnNhd ℂ f W := by
  let e := prodPiCLE n m
  have han : AnalyticOnNhd ℂ (f ∘ e.symm) (e.symm ⁻¹' W) :=
    analyticOnNhd_of_differentiableOn (hW.preimage e.symm.continuous)
      (hf.comp e.symm.differentiableOn (mapsTo_preimage _ _))
  intro p hp
  have hp' : e p ∈ e.symm ⁻¹' W := by simpa only [mem_preimage, e.symm_apply_apply] using hp
  exact ((han (e p) hp').comp (e.analyticAt p)).congr
    (Eventually.of_forall fun q ↦ by simp)

end AnalyticOfDifferentiable

/-! ### The Conjugate Domain -/

section ConjDomain

variable {n : ℕ}

/-- The conjugate domain `{z | star z ∈ U}` of a subset `U ⊆ Fin n → ℂ` with respect to
coordinatewise complex conjugation `star`. -/
def conjDomain (U : Set (Fin n → ℂ)) : Set (Fin n → ℂ) := {z | star z ∈ U}

/-- Definitional unfolding of `Complex.conjDomain`. -/
theorem conjDomain_def (U : Set (Fin n → ℂ)) : conjDomain U = {z | star z ∈ U} := by
  rfl

@[simp, grind =]
theorem mem_conjDomain {U : Set (Fin n → ℂ)} {z : Fin n → ℂ} :
    z ∈ conjDomain U ↔ star z ∈ U := by
  rfl

/-- Applying `conjDomain` twice recovers the original set. -/
@[simp, grind =]
theorem conjDomain_conjDomain (U : Set (Fin n → ℂ)) : conjDomain (conjDomain U) = U := by
  ext z
  simp

/-- A conjugate point `star z` lies in `conjDomain U` if and only if `z ∈ U`. -/
theorem star_mem_conjDomain_iff {U : Set (Fin n → ℂ)} {z : Fin n → ℂ} :
    star z ∈ conjDomain U ↔ z ∈ U := by
  simp

@[simp, grind =]
theorem conjDomain_empty : conjDomain (∅ : Set (Fin n → ℂ)) = ∅ := by
  ext z
  simp

@[simp, grind =]
theorem conjDomain_univ : conjDomain (univ : Set (Fin n → ℂ)) = univ := by
  ext z
  simp

@[simp, grind =]
theorem conjDomain_nonempty {U : Set (Fin n → ℂ)} : (conjDomain U).Nonempty ↔ U.Nonempty :=
  ⟨fun ⟨z, hz⟩ ↦ ⟨star z, hz⟩, fun ⟨z, hz⟩ ↦ ⟨star z, by simpa using hz⟩⟩

/-- If `U` is open, then `conjDomain U` is open. -/
theorem isOpen_conjDomain {U : Set (Fin n → ℂ)} (hU : IsOpen U) : IsOpen (conjDomain U) :=
  hU.preimage continuous_star

/-- If `U` is preconnected, then `conjDomain U` is preconnected. -/
theorem isPreconnected_conjDomain {U : Set (Fin n → ℂ)} (hU : IsPreconnected U) :
    IsPreconnected (conjDomain U) := by
  have himg : star '' U = conjDomain U := by
    ext z
    exact ⟨fun ⟨w, hw, hwz⟩ ↦ by simpa [← hwz] using hw,
      fun hz ↦ ⟨star z, hz, star_star z⟩⟩
  exact himg ▸ hU.image star continuous_star.continuousOn

/-- If `U` is connected, then `conjDomain U` is connected. -/
theorem isConnected_conjDomain {U : Set (Fin n → ℂ)} (hU : IsConnected U) :
    IsConnected (conjDomain U) :=
  ⟨conjDomain_nonempty.mpr hU.nonempty, isPreconnected_conjDomain hU.isPreconnected⟩

/-- The conjugate domain of an open polydisc `∏ j, ball (c j) (R j)` is the open polydisc
`∏ j, ball (star c j) (R j)`. -/
theorem conjDomain_polydisc (c : Fin n → ℂ) (R : Fin n → ℝ) :
    conjDomain (univ.pi fun j ↦ ball (c j) (R j)) =
      univ.pi fun j ↦ ball (star c j) (R j) := by
  ext z
  simp only [mem_conjDomain, Set.mem_univ_pi, mem_ball, dist_eq_norm, Pi.star_apply]
  refine forall_congr' fun j ↦ ?_
  have hnorm : ‖star (z j) - c j‖ = ‖z j - star (c j)‖ := by
    rw [← norm_star (z j - star (c j)), star_sub, star_star]
  rw [hnorm]

/-- An open polydisc centered at `0` is invariant under `conjDomain`. -/
@[simp]
theorem conjDomain_polydisc_zero (R : Fin n → ℝ) :
    conjDomain (univ.pi fun j : Fin n ↦ ball (0 : ℂ) (R j)) =
      univ.pi fun j : Fin n ↦ ball (0 : ℂ) (R j) := by
  simpa using conjDomain_polydisc (0 : Fin n → ℂ) R

/-- An open ball centered at `0` in `Fin n → ℂ` is invariant under `conjDomain`. -/
@[simp]
theorem conjDomain_ball_zero (r : ℝ) :
    conjDomain (ball (0 : Fin n → ℂ) r) = ball (0 : Fin n → ℂ) r := by
  ext z
  simp

end ConjDomain

/-! ### Real-Subspace Identity Principle -/

section RealIdentity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **Real-subspace identity theorem on an open polydisc.** If `G : (Fin m → ℂ) → E` is
complex-analytic on the open polydisc `∏ i, ball 0 δ` and vanishes on every real tuple `x` with
`∀ i, |x i| < δ`, then `G` vanishes identically on `∏ i, ball 0 δ`. -/
theorem eqOn_zero_polydisc_of_real {m : ℕ} {δ : ℝ} {G : (Fin m → ℂ) → E}
    (hG : AnalyticOnNhd ℂ G (univ.pi fun _ ↦ ball (0 : ℂ) δ))
    (hreal : ∀ x : Fin m → ℝ, (∀ i, |x i| < δ) → G (fun i ↦ (x i : ℂ)) = 0) :
    EqOn G 0 (univ.pi fun _ ↦ ball (0 : ℂ) δ) := by
  induction m with
  | zero =>
    intro z _
    have hz : z = fun i : Fin 0 ↦ ((i.elim0 : ℝ) : ℂ) := funext fun i ↦ i.elim0
    rw [hz, Pi.zero_apply]
    exact hreal (fun i ↦ i.elim0) (fun i ↦ i.elim0)
  | succ m ih =>
    intro z hz
    have hz0 : z 0 ∈ ball (0 : ℂ) δ := hz 0 trivial
    have hδ : 0 < δ := (norm_nonneg (z 0)).trans_lt (mem_ball_zero_iff.mp hz0)
    have hfirst (x' : Fin m → ℝ) (hx' : ∀ i, |x' i| < δ) :
        G (Fin.cons (z 0) (fun i ↦ (x' i : ℂ))) = 0 := by
      let γ : ℂ → Fin (m + 1) → ℂ := fun w ↦ Fin.cons w (fun i ↦ (x' i : ℂ))
      have hγ_an (w : ℂ) : AnalyticAt ℂ γ w :=
        AnalyticAt.pi fun j ↦ j.cases
          (by simp only [Fin.cons_zero]; fun_prop)
          (fun i ↦ by simp only [Fin.cons_succ]; fun_prop)
      have hγ_maps : MapsTo γ (ball (0 : ℂ) δ) (univ.pi fun _ ↦ ball (0 : ℂ) δ) := by
        intro w hw j _
        refine j.cases (by simpa only [γ, Fin.cons_zero] using hw) fun i ↦ ?_
        simp only [γ, Fin.cons_succ, mem_ball_zero_iff, norm_real, Real.norm_eq_abs]
        exact hx' i
      have hg : AnalyticOnNhd ℂ (G ∘ γ) (ball (0 : ℂ) δ) :=
        fun w hw ↦ (hG (γ w) (hγ_maps hw)).comp (hγ_an w)
      have hseq_tendsto : Tendsto (fun k : ℕ ↦ ((δ / ((k : ℝ) + 2) : ℝ) : ℂ)) atTop (𝓝[≠] 0) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
          (Eventually.of_forall fun k ↦ ?_)
        · have hreal_lim : Tendsto (fun k : ℕ ↦ δ / ((k : ℝ) + 2)) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop
              (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          exact (continuous_ofReal.tendsto' 0 0 ofReal_zero).comp hreal_lim
        · rw [mem_compl_singleton_iff, ofReal_ne_zero]
          exact div_ne_zero hδ.ne' (by positivity)
      have hfreq : ∃ᶠ w in 𝓝[≠] (0 : ℂ), (G ∘ γ) w = 0 := by
        refine hseq_tendsto.frequently (Frequently.of_forall fun k ↦ ?_)
        let t : ℝ := δ / ((k : ℝ) + 2)
        have ht : |t| < δ := by
          rw [abs_of_pos (by positivity)]
          exact div_lt_self hδ (by linarith)
        let tx : Fin (m + 1) → ℝ := Fin.cons t x'
        have hcons : γ (t : ℂ) = fun j ↦ (tx j : ℂ) := by
          ext j
          refine j.cases ?_ fun i ↦ ?_ <;> simp [γ, tx]
        change G (γ (t : ℂ)) = 0
        rw [hcons]
        exact hreal tx fun j ↦ j.cases ht hx'
      exact hg.eqOn_zero_of_preconnected_of_frequently_eq_zero
        (convex_ball (0 : ℂ) δ).isPreconnected (mem_ball_self hδ) hfreq hz0
    let σ : (Fin m → ℂ) → Fin (m + 1) → ℂ := fun w ↦ Fin.cons (z 0) w
    have hσ_an (w : Fin m → ℂ) : AnalyticAt ℂ σ w :=
      AnalyticAt.pi fun j ↦ j.cases
        (by simp only [Fin.cons_zero]; fun_prop)
        (fun i ↦ by
          simp only [Fin.cons_succ]
          exact (ContinuousLinearMap.proj (R := ℂ) i).analyticAt w)
    have hσ_maps : MapsTo σ (univ.pi fun _ ↦ ball (0 : ℂ) δ)
        (univ.pi fun _ ↦ ball (0 : ℂ) δ) :=
      fun w hw j _ ↦ j.cases hz0 fun i ↦ hw i trivial
    have hG' : AnalyticOnNhd ℂ (G ∘ σ) (univ.pi fun _ ↦ ball (0 : ℂ) δ) :=
      fun w hw ↦ (hG (σ w) (hσ_maps hw)).comp (hσ_an w)
    have htail : Fin.tail z ∈ univ.pi fun _ ↦ ball (0 : ℂ) δ :=
      fun i _ ↦ hz i.succ trivial
    have hval : (G ∘ σ) (Fin.tail z) = 0 := ih hG' hfirst htail
    simpa only [σ, Function.comp_apply, Fin.cons_self_tail, Pi.zero_apply] using hval

/-- **Real-subspace identity theorem on a preconnected open domain.** If `F : (Fin m → ℂ) → E` is
complex-analytic on an open preconnected set `U`, `a ∈ U`, and `F (a + x) = 0` for all real
tuples `x : Fin m → ℝ` sufficiently close to `0`, then `F` vanishes identically on `U`. -/
theorem eqOn_zero_of_eventually_real_add {m : ℕ} {U : Set (Fin m → ℂ)} (hU : IsOpen U)
    (hU_conn : IsPreconnected U) {F : (Fin m → ℂ) → E} (hF : AnalyticOnNhd ℂ F U)
    {a : Fin m → ℂ} (ha : a ∈ U)
    (hreal : ∀ᶠ x : Fin m → ℝ in 𝓝 0, F (fun i ↦ a i + (x i : ℂ)) = 0) :
    EqOn F 0 U := by
  obtain ⟨ε₁, hε₁, hballU⟩ := Metric.isOpen_iff.mp hU a ha
  obtain ⟨ε₂, hε₂, hballR⟩ := Metric.eventually_nhds_iff.mp hreal
  let δ : ℝ := min ε₁ ε₂
  have hδ : 0 < δ := lt_min hε₁ hε₂
  let P : Set (Fin m → ℂ) := univ.pi fun _ ↦ ball (0 : ℂ) δ
  have hP_sub : ∀ w ∈ P, a + w ∈ U := by
    intro w hw
    refine hballU ((dist_pi_lt_iff hε₁).mpr fun i ↦ ?_)
    simpa only [Pi.add_apply, dist_self_add_left] using
      (mem_ball_zero_iff.mp (hw i trivial)).trans_le (min_le_left _ _)
  have hG : AnalyticOnNhd ℂ (fun w ↦ F (a + w)) P :=
    fun w hw ↦ (hF (a + w) (hP_sub w hw)).comp (analyticAt_const.add analyticAt_id)
  have hG_real (x : Fin m → ℝ) (hx : ∀ i, |x i| < δ) :
      F (a + fun i ↦ (x i : ℂ)) = 0 := by
    have hdist : dist x 0 < ε₂ := (dist_pi_lt_iff hε₂).mpr fun i ↦ by
      simpa only [dist_zero_right, Pi.zero_apply, Real.norm_eq_abs] using
        (hx i).trans_le (min_le_right _ _)
    exact hballR hdist
  have hG_zero : EqOn (fun w ↦ F (a + w)) 0 P := eqOn_zero_polydisc_of_real hG hG_real
  have hP_open : IsOpen P := isOpen_set_pi finite_univ fun _ _ ↦ isOpen_ball
  have h0P : (0 : Fin m → ℂ) ∈ P := fun _ _ ↦ mem_ball_self hδ
  have hsub_nhds : (fun z ↦ z - a) ⁻¹' P ∈ 𝓝 a := by
    have hcont : ContinuousAt (fun z : Fin m → ℂ ↦ z - a) a := by fun_prop
    have h0_nhds : P ∈ 𝓝 ((fun z : Fin m → ℂ ↦ z - a) a) := by
      simp only [sub_self]
      exact hP_open.mem_nhds h0P
    exact hcont.preimage_mem_nhds h0_nhds
  have hF_ev : F =ᶠ[𝓝 a] 0 := by
    filter_upwards [hsub_nhds] with z hz
    have hz0 : F (a + (z - a)) = 0 := hG_zero hz
    simpa only [add_sub_cancel, Pi.zero_apply] using hz0
  exact hF.eqOn_zero_of_preconnected_of_eventuallyEq_zero hU_conn ha hF_ev

end RealIdentity

/-! ### Holomorphic Polarization off the Conjugate Diagonal -/

section Polarization

/-- **Holomorphic polarization off the conjugate diagonal (`AnalyticOnNhd` version).** If `U` is
an open preconnected subset of `Fin n → ℂ` and `H : (Fin n → ℂ) × (Fin n → ℂ) → E` is
complex-analytic on `U ×ˢ conjDomain U` and vanishes on `(z, star z)` for every `z ∈ U`, then `H`
vanishes identically on `U ×ˢ conjDomain U` (without completeness assumptions on `E`). -/
theorem eqOn_zero_of_conj_diag_analyticOnNhd {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {n : ℕ} {U : Set (Fin n → ℂ)} (hU : IsOpen U)
    (hU_conn : IsPreconnected U) {H : (Fin n → ℂ) × (Fin n → ℂ) → E}
    (hH : AnalyticOnNhd ℂ H (U ×ˢ conjDomain U))
    (hdiag : ∀ z ∈ U, H (z, star z) = 0) :
    EqOn H 0 (U ×ˢ conjDomain U) := by
  rcases U.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · rw [empty_prod]
    exact eqOn_empty H 0
  let e := prodPiCLE n n
  let Φ₀ : (Fin n → ℂ) × (Fin n → ℂ) → (Fin n → ℂ) × (Fin n → ℂ) :=
    fun p ↦ (a + p.1 + Complex.I • p.2, star a + p.1 - Complex.I • p.2)
  let Φ : (Fin (n + n) → ℂ) → (Fin n → ℂ) × (Fin n → ℂ) := Φ₀ ∘ e.symm
  have hΦ₀_an (p : (Fin n → ℂ) × (Fin n → ℂ)) : AnalyticAt ℂ Φ₀ p :=
    ((analyticAt_const.fun_add analyticAt_fst).fun_add
      ((analyticAt_const (v := Complex.I)).smul analyticAt_snd)).prod
      ((analyticAt_const.fun_add analyticAt_fst).fun_sub
        ((analyticAt_const (v := Complex.I)).smul analyticAt_snd))
  have hΦ_an (w : Fin (n + n) → ℂ) : AnalyticAt ℂ Φ w :=
    (hΦ₀_an (e.symm w)).comp (e.symm.analyticAt w)
  have hΦ_cont : Continuous Φ := continuous_iff_continuousAt.mpr fun w ↦ (hΦ_an w).continuousAt
  have hW_open : IsOpen (U ×ˢ conjDomain U) := hU.prod (isOpen_conjDomain hU)
  have ha_mem : (a, star a) ∈ U ×ˢ conjDomain U := ⟨ha, star_mem_conjDomain_iff.mpr ha⟩
  have hΦ0 : Φ 0 = (a, star a) := by
    simp [Φ, Φ₀]
  have hV_open : IsOpen (Φ ⁻¹' (U ×ˢ conjDomain U)) := hW_open.preimage hΦ_cont
  obtain ⟨r, hr, hB_sub⟩ := Metric.isOpen_iff.mp hV_open 0
    (by simpa only [mem_preimage, hΦ0] using ha_mem)
  let B : Set (Fin (n + n) → ℂ) := ball 0 r
  have hΨ_an : AnalyticOnNhd ℂ (H ∘ Φ) B :=
    fun w hw ↦ (hH (Φ w) (hB_sub hw)).comp (hΦ_an w)
  let zMap : (Fin (n + n) → ℝ) → Fin n → ℂ := fun x j ↦
    a j + (x (Fin.castAdd n j) : ℂ) + Complex.I * (x (Fin.natAdd n j) : ℂ)
  have hzMap_cont : Continuous zMap := by fun_prop
  have hzMap0 : zMap 0 = a := by
    ext j
    simp [zMap]
  have hΨ_real : ∀ᶠ x : Fin (n + n) → ℝ in 𝓝 0,
      (H ∘ Φ) (fun i ↦ (0 : Fin (n + n) → ℂ) i + (x i : ℂ)) = 0 := by
    have ha_nhds : U ∈ 𝓝 (zMap 0) := by
      rw [hzMap0]
      exact hU.mem_nhds ha
    have hz_nhds : zMap ⁻¹' U ∈ 𝓝 (0 : Fin (n + n) → ℝ) :=
      hzMap_cont.continuousAt.preimage_mem_nhds ha_nhds
    filter_upwards [hz_nhds] with x hx
    have hΦx : Φ (fun i ↦ (0 : Fin (n + n) → ℂ) i + (x i : ℂ)) = (zMap x, star (zMap x)) := by
      ext j <;> simp [Φ, Φ₀, e, prodPiCLE_symm_apply, zMap, sub_eq_add_neg]
    change H (Φ (fun i ↦ (0 : Fin (n + n) → ℂ) i + (x i : ℂ))) = 0
    rw [hΦx]
    exact hdiag (zMap x) hx
  have hΨ_zero : EqOn (H ∘ Φ) 0 B :=
    eqOn_zero_of_eventually_real_add isOpen_ball (convex_ball 0 r).isPreconnected hΨ_an
      (mem_ball_self hr) hΨ_real
  let Θ₀ : (Fin n → ℂ) × (Fin n → ℂ) → (Fin n → ℂ) × (Fin n → ℂ) := fun q ↦
    ((2 : ℂ)⁻¹ • ((q.1 - a) + (q.2 - star a)),
      (-Complex.I * (2 : ℂ)⁻¹) • ((q.1 - a) - (q.2 - star a)))
  let Θ : (Fin n → ℂ) × (Fin n → ℂ) → Fin (n + n) → ℂ := e ∘ Θ₀
  have hΘ_cont : Continuous Θ := e.continuous.comp (by fun_prop)
  have hΘa : Θ (a, star a) = 0 := by
    simp [Θ, Θ₀]
  have hΦΘ (q : (Fin n → ℂ) × (Fin n → ℂ)) : Φ (Θ q) = q := by
    change Φ₀ (e.symm (e (Θ₀ q))) = q
    rw [e.symm_apply_apply]
    ext j
    · simp only [Φ₀, Θ₀, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.star_apply, smul_eq_mul]
      linear_combination (norm := ring_nf)
        -((2 : ℂ)⁻¹ * (q.1 j - a j - (q.2 j - star (a j)))) * Complex.I_sq
    · simp only [Φ₀, Θ₀, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.star_apply, smul_eq_mul]
      linear_combination (norm := ring_nf)
        ((2 : ℂ)⁻¹ * (q.1 j - a j - (q.2 j - star (a j)))) * Complex.I_sq
  have hH_ev : H =ᶠ[𝓝 (a, star a)] 0 := by
    have h0B : B ∈ 𝓝 (Θ (a, star a)) := by
      rw [hΘa]
      exact isOpen_ball.mem_nhds (mem_ball_self hr)
    have hΘB : Θ ⁻¹' B ∈ 𝓝 (a, star a) := hΘ_cont.continuousAt.preimage_mem_nhds h0B
    filter_upwards [hΘB] with q hq
    rw [← hΦΘ q]
    exact hΨ_zero hq
  exact hH.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (hU_conn.prod (isPreconnected_conjDomain hU_conn)) ha_mem hH_ev

/-- **Holomorphic polarization off the conjugate diagonal (`DifferentiableOn` version).** If `E`
is a complex Banach space, `U ⊆ Fin n → ℂ` is open and preconnected, and
`H : (Fin n → ℂ) × (Fin n → ℂ) → E` is complex differentiable on `U ×ˢ conjDomain U` and vanishes
on `(z, star z)` for every `z ∈ U`, then `H` vanishes identically on `U ×ˢ conjDomain U`. -/
theorem eqOn_zero_of_conj_diag {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {n : ℕ} {U : Set (Fin n → ℂ)} (hU : IsOpen U)
    (hU_conn : IsPreconnected U) {H : (Fin n → ℂ) × (Fin n → ℂ) → E}
    (hH : DifferentiableOn ℂ H (U ×ˢ conjDomain U))
    (hdiag : ∀ z ∈ U, H (z, star z) = 0) :
    EqOn H 0 (U ×ˢ conjDomain U) :=
  eqOn_zero_of_conj_diag_analyticOnNhd hU hU_conn
    (analyticOnNhd_of_differentiableOn_prod (hU.prod (isOpen_conjDomain hU)) hH) hdiag

/-- Pointwise evaluation form of `Complex.eqOn_zero_of_conj_diag`: under the same assumptions,
`H (z, star w) = 0` for all `z ∈ U` and `w ∈ U`. -/
theorem eq_zero_of_conj_diag {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {n : ℕ} {U : Set (Fin n → ℂ)} (hU : IsOpen U)
    (hU_conn : IsPreconnected U) {H : (Fin n → ℂ) × (Fin n → ℂ) → E}
    (hH : DifferentiableOn ℂ H (U ×ˢ conjDomain U))
    (hdiag : ∀ z ∈ U, H (z, star z) = 0) {z w : Fin n → ℂ} (hz : z ∈ U) (hw : w ∈ U) :
    H (z, star w) = 0 :=
  eqOn_zero_of_conj_diag hU hU_conn hH hdiag ⟨hz, star_mem_conjDomain_iff.mpr hw⟩

/-- Two maps `F, G : (Fin n → ℂ) × (Fin n → ℂ) → E` complex-analytic on `U ×ˢ conjDomain U` for an
open preconnected `U ⊆ Fin n → ℂ` that agree on `(z, star z)` for all `z ∈ U` agree throughout
`U ×ˢ conjDomain U`. -/
theorem eqOn_of_conj_diag_analyticOnNhd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {n : ℕ} {U : Set (Fin n → ℂ)} (hU : IsOpen U) (hU_conn : IsPreconnected U)
    {F G : (Fin n → ℂ) × (Fin n → ℂ) → E}
    (hF : AnalyticOnNhd ℂ F (U ×ˢ conjDomain U))
    (hG : AnalyticOnNhd ℂ G (U ×ˢ conjDomain U))
    (hdiag : ∀ z ∈ U, F (z, star z) = G (z, star z)) :
    EqOn F G (U ×ˢ conjDomain U) := fun q hq ↦
  sub_eq_zero.mp (show (F - G) q = 0 from
    eqOn_zero_of_conj_diag_analyticOnNhd hU hU_conn (hF.sub hG)
      (fun z hz ↦ sub_eq_zero.mpr (hdiag z hz)) hq)

/-- Two maps `F, G : (Fin n → ℂ) × (Fin n → ℂ) → E` into a complex Banach space `E` that are
complex differentiable on `U ×ˢ conjDomain U` for an open preconnected `U ⊆ Fin n → ℂ` and agree on
`(z, star z)` for all `z ∈ U` agree throughout `U ×ˢ conjDomain U`. -/
theorem eqOn_of_conj_diag {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {n : ℕ} {U : Set (Fin n → ℂ)} (hU : IsOpen U)
    (hU_conn : IsPreconnected U) {F G : (Fin n → ℂ) × (Fin n → ℂ) → E}
    (hF : DifferentiableOn ℂ F (U ×ˢ conjDomain U))
    (hG : DifferentiableOn ℂ G (U ×ˢ conjDomain U))
    (hdiag : ∀ z ∈ U, F (z, star z) = G (z, star z)) :
    EqOn F G (U ×ˢ conjDomain U) := fun q hq ↦
  sub_eq_zero.mp (show (F - G) q = 0 from
    eqOn_zero_of_conj_diag hU hU_conn (hF.sub hG)
      (fun z hz ↦ sub_eq_zero.mpr (hdiag z hz)) hq)

/-- Pointwise evaluation form of `Complex.eqOn_of_conj_diag`: two holomorphic maps `F, G` on
`U ×ˢ conjDomain U` agreeing on `(z, star z)` for `z ∈ U` satisfy `F (z, star w) = G (z, star w)`
for all `z ∈ U` and `w ∈ U`. -/
theorem eq_of_conj_diag {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {n : ℕ} {U : Set (Fin n → ℂ)} (hU : IsOpen U)
    (hU_conn : IsPreconnected U) {F G : (Fin n → ℂ) × (Fin n → ℂ) → E}
    (hF : DifferentiableOn ℂ F (U ×ˢ conjDomain U))
    (hG : DifferentiableOn ℂ G (U ×ˢ conjDomain U))
    (hdiag : ∀ z ∈ U, F (z, star z) = G (z, star z)) {z w : Fin n → ℂ}
    (hz : z ∈ U) (hw : w ∈ U) :
    F (z, star w) = G (z, star w) :=
  eqOn_of_conj_diag hU hU_conn hF hG hdiag ⟨hz, star_mem_conjDomain_iff.mpr hw⟩

end Polarization

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- **Two-variable bidisc kernel polarization witness.** Polarizing the real diagonal norm identity
`1 - ‖z 0 * z 1‖ ^ 2 = (1 - ‖z 0‖ ^ 2) + ‖z 0‖ ^ 2 * (1 - ‖z 1‖ ^ 2)` on the open unit ball
`ball 0 1 ⊆ Fin 2 → ℂ` via `Complex.eq_of_conj_diag` yields
`1 - star (w 0 * w 1) * (z 0 * z 1) =`
`(1 - star (w 0) * z 0) + star (w 0) * z 0 * (1 - star (w 1) * z 1)` for all `z, w ∈ ball 0 1`. -/
theorem bidisc_kernel_polarization :
    (∀ z ∈ ball (0 : Fin 2 → ℂ) 1,
      1 - ‖z 0 * z 1‖ ^ 2 = (1 - ‖z 0‖ ^ 2) + ‖z 0‖ ^ 2 * (1 - ‖z 1‖ ^ 2)) ∧
    ∀ z ∈ ball (0 : Fin 2 → ℂ) 1, ∀ w ∈ ball (0 : Fin 2 → ℂ) 1,
      1 - star (w 0 * w 1) * (z 0 * z 1) =
        (1 - star (w 0) * z 0) + star (w 0) * z 0 * (1 - star (w 1) * z 1) := by
  have hnorm_id (z : Fin 2 → ℂ) :
      1 - ‖z 0 * z 1‖ ^ 2 = (1 - ‖z 0‖ ^ 2) + ‖z 0‖ ^ 2 * (1 - ‖z 1‖ ^ 2) := by
    rw [norm_mul]
    ring
  refine ⟨fun z _ ↦ hnorm_id z, fun z hz w hw ↦ ?_⟩
  let U : Set (Fin 2 → ℂ) := ball 0 1
  let F : (Fin 2 → ℂ) × (Fin 2 → ℂ) → ℂ := fun p ↦ 1 - (p.2 0 * p.2 1) * (p.1 0 * p.1 1)
  let G : (Fin 2 → ℂ) × (Fin 2 → ℂ) → ℂ :=
    fun p ↦ (1 - p.2 0 * p.1 0) + p.2 0 * p.1 0 * (1 - p.2 1 * p.1 1)
  have hF : DifferentiableOn ℂ F (U ×ˢ conjDomain U) := by
    intro p _
    exact (by fun_prop : DifferentiableAt ℂ F p).differentiableWithinAt
  have hG : DifferentiableOn ℂ G (U ×ˢ conjDomain U) := by
    intro p _
    exact (by fun_prop : DifferentiableAt ℂ G p).differentiableWithinAt
  have hconj_norm (u : ℂ) : star u * u = ((‖u‖ ^ 2 : ℝ) : ℂ) := by
    rw [star_def, mul_comm, mul_conj, normSq_eq_norm_sq, ofReal_pow]
  have hdiag (v : Fin 2 → ℂ) (_ : v ∈ U) : F (v, star v) = G (v, star v) := by
    dsimp only [F, G, Pi.star_apply]
    have hprod : star (v 0) * star (v 1) * (v 0 * v 1) = ((‖v 0 * v 1‖ ^ 2 : ℝ) : ℂ) := by
      rw [← star_mul', hconj_norm]
    rw [hprod, hconj_norm (v 0), hconj_norm (v 1)]
    exact_mod_cast hnorm_id v
  have hpol := eq_of_conj_diag isOpen_ball (convex_ball (0 : Fin 2 → ℂ) 1).isPreconnected
    hF hG hdiag hz hw
  simpa only [F, G, Pi.star_apply, star_mul'] using hpol

/-- **Sharpness of `IsPreconnected U` in holomorphic polarization.** On the disconnected open set
`U = ball 0 1 ∪ ball 3 1 ⊆ Fin 1 → ℂ`, there exists an explicit `H : (Fin 1 → ℂ) × (Fin 1 → ℂ) → ℂ`
that is complex-analytic on `U ×ˢ conjDomain U` and satisfies `H (z, star z) = 0` for all `z ∈ U`,
while `(0, 3) ∈ U ×ˢ conjDomain U` and `H (0, 3) = 1 ≠ 0`. -/
theorem exists_analyticOnNhd_conj_diag_eq_zero_ne_zero :
    IsOpen (ball (0 : Fin 1 → ℂ) 1 ∪ ball 3 1) ∧
    ¬ IsPreconnected (ball (0 : Fin 1 → ℂ) 1 ∪ ball 3 1) ∧
    ((0 : Fin 1 → ℂ), (3 : Fin 1 → ℂ)) ∈
      (ball (0 : Fin 1 → ℂ) 1 ∪ ball 3 1) ×ˢ conjDomain (ball (0 : Fin 1 → ℂ) 1 ∪ ball 3 1) ∧
    ∃ H : (Fin 1 → ℂ) × (Fin 1 → ℂ) → ℂ,
      AnalyticOnNhd ℂ H ((ball (0 : Fin 1 → ℂ) 1 ∪ ball 3 1) ×ˢ
        conjDomain (ball (0 : Fin 1 → ℂ) 1 ∪ ball 3 1)) ∧
      (∀ z ∈ ball (0 : Fin 1 → ℂ) 1 ∪ ball 3 1, H (z, star z) = 0) ∧
      H (0, 3) = 1 := by
  let U : Set (Fin 1 → ℂ) := ball 0 1 ∪ ball 3 1
  have hU_open : IsOpen U := isOpen_ball.union isOpen_ball
  have h0U : (0 : Fin 1 → ℂ) ∈ U := Or.inl (mem_ball_self zero_lt_one)
  have h3U : (3 : Fin 1 → ℂ) ∈ U := Or.inr (mem_ball_self zero_lt_one)
  have h03_mem : ((0 : Fin 1 → ℂ), (3 : Fin 1 → ℂ)) ∈ U ×ˢ conjDomain U :=
    ⟨h0U, by simp [h3U]⟩
  let H : (Fin 1 → ℂ) × (Fin 1 → ℂ) → ℂ :=
    fun p ↦ if ‖p.1 0‖ < 2 ∧ 2 < ‖p.2 0‖ then 1 else 0
  have hB0_lt {z : Fin 1 → ℂ} (hz : z ∈ ball (0 : Fin 1 → ℂ) 1) : ‖z 0‖ < 2 := by
    have hz0 : ‖z 0‖ < 1 := (norm_le_pi_norm z 0).trans_lt (mem_ball_zero_iff.mp hz)
    linarith
  have hB3_gt {z : Fin 1 → ℂ} (hz : z ∈ ball (3 : Fin 1 → ℂ) 1) : 2 < ‖z 0‖ := by
    have hdist : ‖z 0 - 3‖ < 1 := by
      simpa only [Pi.sub_apply, Pi.ofNat_apply] using
        (norm_le_pi_norm (z - 3) 0).trans_lt (mem_ball_iff_norm.mp hz)
    have htri : ‖(3 : ℂ)‖ - ‖z 0‖ ≤ ‖(3 : ℂ) - z 0‖ := norm_sub_norm_le 3 (z 0)
    rw [norm_sub_rev] at htri
    have h3norm : ‖(3 : ℂ)‖ = 3 := by norm_num
    linarith
  have hconjB3 {z : Fin 1 → ℂ} (hz : z ∈ conjDomain (ball (3 : Fin 1 → ℂ) 1)) : 2 < ‖z 0‖ := by
    simpa only [Pi.star_apply, norm_star] using hB3_gt hz
  have hconjB0 {z : Fin 1 → ℂ} (hz : z ∈ conjDomain (ball (0 : Fin 1 → ℂ) 1)) : ‖z 0‖ < 2 := by
    simpa only [Pi.star_apply, norm_star] using hB0_lt hz
  have hH_an : AnalyticOnNhd ℂ H (U ×ˢ conjDomain U) := by
    rintro ⟨z, w⟩ ⟨hz | hz, hw | hw⟩
    · refine (analyticAt_const (v := (0 : ℂ))).congr ?_
      filter_upwards [(isOpen_ball.prod (isOpen_conjDomain isOpen_ball)).mem_nhds ⟨hz, hw⟩]
        with q hq
      exact (ite_eq_right_iff.mpr fun h ↦ (not_lt_of_gt h.2 (hconjB0 hq.2)).elim).symm
    · refine (analyticAt_const (v := (1 : ℂ))).congr ?_
      filter_upwards [(isOpen_ball.prod (isOpen_conjDomain isOpen_ball)).mem_nhds ⟨hz, hw⟩]
        with q hq
      exact (ite_eq_left_iff.mpr fun h ↦ (h ⟨hB0_lt hq.1, hconjB3 hq.2⟩).elim).symm
    · refine (analyticAt_const (v := (0 : ℂ))).congr ?_
      filter_upwards [(isOpen_ball.prod (isOpen_conjDomain isOpen_ball)).mem_nhds ⟨hz, hw⟩]
        with q hq
      exact (ite_eq_right_iff.mpr fun h ↦ (not_lt_of_gt (hB3_gt hq.1) h.1).elim).symm
    · refine (analyticAt_const (v := (0 : ℂ))).congr ?_
      filter_upwards [(isOpen_ball.prod (isOpen_conjDomain isOpen_ball)).mem_nhds ⟨hz, hw⟩]
        with q hq
      exact (ite_eq_right_iff.mpr fun h ↦ (not_lt_of_gt (hB3_gt hq.1) h.1).elim).symm
  have hH_diag (z : Fin 1 → ℂ) (_ : z ∈ U) : H (z, star z) = 0 := by
    simp only [H, Pi.star_apply, norm_star, ite_eq_right_iff]
    exact fun h ↦ (lt_asymm h.1 h.2).elim
  have hH_03 : H (0, 3) = 1 := by
    simp only [H, Pi.ofNat_apply, ite_eq_left_iff]
    intro h
    exfalso
    exact h (by norm_num)
  have hnot_conn : ¬ IsPreconnected U := fun hconn ↦ by
    have hzero := eqOn_zero_of_conj_diag_analyticOnNhd hU_open hconn hH_an hH_diag h03_mem
    rw [hH_03] at hzero
    exact one_ne_zero hzero
  exact ⟨hU_open, hnot_conn, h03_mem, H, hH_an, hH_diag, hH_03⟩

end Witnesses

end Complex
