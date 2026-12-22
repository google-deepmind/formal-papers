/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.LocalStability
public import PaperLib.Optimization.FeedbackLinearization.NormalForm

import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Analysis.ODE.Straightening

/-!
# Local Byrnes–Isidori Completion, Zero-Dynamics Stability, and Actuator Witness

Local differential-geometric completion to Byrnes–Isidori normal form, continuous-time Lyapunov
matrix stability for zero dynamics, and the 4-dimensional square-root actuator normal-form witness,
completing `PaperLib.Optimization.FeedbackLinearization.NormalForm`:

1. **Local Byrnes–Isidori completion and full-state feedback linearization**:
   * Full-state case $r = \dim_{\mathbb{R}} E$: invertibility of $DH(x)$ at every $x \in U$
     (`Dynamics.fderiv_normalOutputCoord_bijective_of_finrank_eq`) and local $C^m$ diffeomorphism
     realization (`Dynamics.exists_diffeomorph_normalOutputCoord_of_finrank_eq`).
   * General completion $r \le \dim_{\mathbb{R}} E$: annihilator hyperplane extension
     (`Dynamics.exists_annihilator_extension_bijective`), local affine $C^m$ normal-form
     completion (`Dynamics.exists_diffeomorph_normalForm_local`), and flow-box normal-form
     completion satisfying $L_g T \equiv 0$ on $U_0$
     (`Dynamics.exists_diffeomorph_normalForm_flowBox`, with $C^1$ specialization for $C^r$ data
     `Dynamics.exists_diffeomorph_normalForm_flowBox_of_contDiffOn`).
2. **Zero-dynamics local exponential stability**:
   * Construction of a symmetric positive-definite Lyapunov matrix $P$ solving
     $P Q_0 + Q_0^\top P = -I$ from a Hurwitz-stable matrix $Q_0$
     (`Dynamics.exists_posDef_lyapunovMatrix_of_isHurwitzStable`).
   * Quadratic Lyapunov decrease along zero-dynamics trajectories $\dot{\eta} = q_0(\eta)$ near $0$
     (`Dynamics.hasDerivAt_lyapunovMatrix_le_of_zeroDynamics`,
     `Dynamics.exists_ball_lyapunov_expDecay_of_zeroDynamics`), plus general finite-dimensional
     normed-space local exponential stability
     (`Dynamics.exists_localExpDecay_of_zeroDynamics_isHurwitzStable`).
3. **4D square-root actuator normal-form witness**:
   * Open half-space domain `Dynamics.sqrtActuatorDomain`, target domain
     `Dynamics.sqrtActuatorTarget`, dynamics `Dynamics.sqrtActuatorDrift` and
     `Dynamics.sqrtActuatorInput`, output `Dynamics.sqrtActuatorOutput`, internal state
     `Dynamics.sqrtActuatorInternal`, and global $C^\infty$ diffeomorphism
     `Dynamics.sqrtActuatorNormalDiffeo`.
   * Verification of relative degree $r = 3 < 4$ (`Dynamics.sqrtActuator_relDegThree`), exact
     internal dynamics $\dot{\eta} = \frac{T_0}{T_1} z_1$ and zero-dynamics constancy
     (`Dynamics.sqrtActuator_internalDynamics`), and an explicit numerical witness
     (`Dynamics.sqrtActuator_concrete_witness`).

## Main declarations

* `Dynamics.fderiv_normalOutputCoord_bijective_of_finrank_eq`,
  `Dynamics.exists_diffeomorph_normalOutputCoord_of_finrank_eq`,
  `Dynamics.exists_annihilator_extension_bijective`,
  `Dynamics.exists_diffeomorph_normalForm_local`,
  `Dynamics.exists_diffeomorph_normalForm_flowBox`,
  `Dynamics.exists_diffeomorph_normalForm_flowBox_of_contDiffOn`.
* `Dynamics.exists_posDef_lyapunovMatrix_of_isHurwitzStable`,
  `Dynamics.hasDerivAt_lyapunovMatrix_le_of_zeroDynamics`,
  `Dynamics.exists_ball_lyapunov_expDecay_of_zeroDynamics`,
  `Dynamics.exists_localExpDecay_of_zeroDynamics_isHurwitzStable`.
* `Dynamics.sqrtActuatorDomain`, `Dynamics.sqrtActuatorTarget`, `Dynamics.sqrtActuatorDrift`,
  `Dynamics.sqrtActuatorInput`, `Dynamics.sqrtActuatorOutput`, `Dynamics.sqrtActuatorInternal`,
  `Dynamics.sqrtActuatorNormalDiffeo`, `Dynamics.sqrtActuator_relDegThree`,
  `Dynamics.sqrtActuator_internalDynamics`, `Dynamics.sqrtActuator_concrete_witness`.

## References

* Alexey Starykh, *Nonlinear Control Synthesis for a Self-energizing Electro-Hydraulic Brake*,
  arXiv:1005.2694 (2010) (source licensed under CC BY 3.0).
-/

@[expose] public section

open Filter
open scoped ContDiff InnerProductSpace Manifold Matrix Topology

namespace Dynamics

/-! ### 1. Local Byrnes–Isidori Completion and Full-State Linearization -/

section LocalCompletion

private def diffeomorphOfOpenPartialHomeomorph
    {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {n : ℕ∞ω}
    (Θ : OpenPartialHomeomorph E G) {Φ : E → G}
    (hΘ : (Θ : E → G) = Φ) (hΦ : ContDiffOn ℝ n Φ Θ.source)
    (hsymm : ContDiffOn ℝ n Θ.symm Θ.target) :
    (⟨Θ.source, Θ.open_source⟩ : TopologicalSpace.Opens E) ≃ₘ^n⟮𝓘(ℝ, E), 𝓘(ℝ, G)⟯
      (⟨Θ.target, Θ.open_target⟩ : TopologicalSpace.Opens G) :=
  Diffeomorph.ofContDiffOn ⟨Θ.source, Θ.open_source⟩ ⟨Θ.target, Θ.open_target⟩ Φ Θ.symm
    (fun _ hx ↦ hΘ ▸ Θ.map_source hx) (fun _ hy ↦ Θ.map_target hy)
    (fun _ hx ↦ by rw [← hΘ]; exact Θ.left_inv hx)
    (fun _ hy ↦ by rw [← hΘ]; exact Θ.right_inv hy) hΦ hsymm

private lemma fderiv_normalOutputCoord_eq_pi
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {h : E → ℝ} {U : Set E} {r : ℕ}
    (hU : IsOpen U) {nf nh : ℕ∞ω} (hf : ContDiffOn ℝ nf f U) (hh : ContDiffOn ℝ nh h U)
    (hrf : 1 < r → ((r - 1 : ℕ) : ℕ∞ω) ≤ nf) (hrh : (r : ℕ∞ω) ≤ nh)
    {x : E} (hx : x ∈ U) :
    fderiv ℝ (normalOutputCoord f h r) x =
      ContinuousLinearMap.pi fun i : Fin r ↦ fderiv ℝ (iteratedLieDeriv f i.val h) x := by
  have hpi : HasFDerivAt (normalOutputCoord f h r)
      (ContinuousLinearMap.pi fun i : Fin r ↦ fderiv ℝ (iteratedLieDeriv f i.val h) x) x := by
    rw [hasFDerivAt_pi]
    intro i
    have heq : (fun y ↦ normalOutputCoord f h r y i) = iteratedLieDeriv f i.val h :=
      funext fun y ↦ normalOutputCoord_def f h r y i
    rw [heq]
    refine (differentiableAt_iteratedLieDeriv_of_contDiffOn hU hx hf hh i.val
      (fun _ ↦ le_trans (Nat.cast_le.mpr (by omega)) (hrf (by omega)))
      (le_trans (Nat.cast_le.mpr (by omega)) hrh)).hasFDerivAt
  exact hpi.fderiv

private lemma relDeg_reg_le_one {m : ℕ∞} (hm : 1 ≤ m) {r : ℕ} (hr : 0 < r) {nf nh : ℕ∞ω}
    (hrf : 1 < r → (m : ℕ∞ω) + ((r - 2 : ℕ) : ℕ∞ω) ≤ nf)
    (hrh : (m : ℕ∞ω) + ((r - 1 : ℕ) : ℕ∞ω) ≤ nh) :
    (1 < r → ((r - 1 : ℕ) : ℕ∞ω) ≤ nf) ∧ ((r : ℕ∞ω) ≤ nh) := by
  have hm1 : (1 : ℕ∞ω) ≤ (m : ℕ∞ω) := by exact_mod_cast hm
  refine ⟨fun hr1 ↦ ?_, ?_⟩
  · have hcast : (1 : ℕ∞ω) + ((r - 2 : ℕ) : ℕ∞ω) = ((r - 1 : ℕ) : ℕ∞ω) := by
      rw [← Nat.cast_one, ← Nat.cast_add, show 1 + (r - 2) = r - 1 by omega]
    exact hcast ▸ (add_le_add_left hm1 _).trans (hrf hr1)
  · have hcast : (1 : ℕ∞ω) + ((r - 1 : ℕ) : ℕ∞ω) = (r : ℕ∞ω) := by
      rw [← Nat.cast_one, ← Nat.cast_add, show 1 + (r - 1) = r by omega]
    exact hcast ▸ (add_le_add_left hm1 _).trans hrh

/-- **Full-state differential invertibility ($r = \dim_{\mathbb{R}} E$)**: if `(f, g, h)` has
nonlinear relative degree `r = Module.finrank ℝ E` on open `U` with `f, g ∈ C^{r-1}(U)` (when
`1 < r`) and `h ∈ C^r(U)`, then `fderiv ℝ (normalOutputCoord f h r) x` is bijective at every
`x ∈ U`. -/
theorem fderiv_normalOutputCoord_bijective_of_finrank_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f g : E → E} {h : E → ℝ} {U : Set E} {r : ℕ}
    (hU : IsOpen U) (hr : HasNonlinearRelativeDegreeOn f g h U r)
    (hdim : r = Module.finrank ℝ E) {nf ng nh : ℕ∞ω}
    (hf : ContDiffOn ℝ nf f U) (hg : ContDiffOn ℝ ng g U) (hh : ContDiffOn ℝ nh h U)
    (hrf : 1 < r → ((r - 1 : ℕ) : ℕ∞ω) ≤ nf) (hrg : 1 < r → ((r - 1 : ℕ) : ℕ∞ω) ≤ ng)
    (hrh : (r : ℕ∞ω) ≤ nh) {x : E} (hx : x ∈ U) :
    Function.Bijective (fderiv ℝ (normalOutputCoord f h r) x) := by
  rw [fderiv_normalOutputCoord_eq_pi hU hf hh hrf hrh hx]
  have hli := linearIndependent_fderiv_iteratedLieDeriv hr hU hf hg hh hrf hrg (fun _ ↦ hrh) hx
  let DH : Fin r → (E →L[ℝ] ℝ) := fun i ↦ fderiv ℝ (iteratedLieDeriv f i.val h) x
  let d : Fin r → Module.Dual ℝ E := fun i ↦ (DH i : E →ₗ[ℝ] ℝ)
  have hd_li : LinearIndependent ℝ d :=
    hli.map' (ContinuousLinearMap.coeLM ℝ) (LinearMap.ker_eq_bot.mpr fun _ _ hxy ↦
      ContinuousLinearMap.ext fun v ↦ LinearMap.congr_fun hxy v)
  let S : Submodule ℝ (Module.Dual ℝ E) := Submodule.span ℝ (Set.range d)
  have hS_top : S = ⊤ := Submodule.eq_top_of_finrank_eq
    (by rw [finrank_span_eq_card hd_li, Fintype.card_fin, Subspace.dual_finrank_eq, hdim])
  have hinj : Function.Injective (ContinuousLinearMap.pi DH) := by
    change Function.Injective (ContinuousLinearMap.pi DH : E →ₗ[ℝ] Fin r → ℝ)
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    rw [← Module.forall_dual_apply_eq_zero_iff ℝ v]
    intro φ
    refine Submodule.span_induction (p := fun ψ _ ↦ ψ v = 0) ?_ rfl
      (fun _ _ _ _ ha hb ↦ by simp [ha, hb])
      (fun a _ _ ha ↦ by simp [ha]) (hS_top ▸ Submodule.mem_top : φ ∈ S)
    rintro _ ⟨i, rfl⟩
    exact congrFun hv i
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [Module.finrank_fin_fun, hdim])).mp hinj⟩

/-- **Full-state local $C^m$ feedback linearization ($r = \dim_{\mathbb{R}} E$)**: around any
`x₀ ∈ U`, `normalOutputCoord f h r` restricts to a genuine $C^m$ diffeomorphism from an open
neighborhood `U₀ ⊆ U` of `x₀` onto an open subset `V₀ ⊆ Fin r → ℝ`. -/
theorem exists_diffeomorph_normalOutputCoord_of_finrank_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {m : ℕ∞} (hm : 1 ≤ m) {f g : E → E} {h : E → ℝ} {U : Set E} {r : ℕ}
    (hU : IsOpen U) (hr : HasNonlinearRelativeDegreeOn f g h U r)
    (hdim : r = Module.finrank ℝ E) {nf ng nh : ℕ∞ω}
    (hf : ContDiffOn ℝ nf f U) (hg : ContDiffOn ℝ ng g U) (hh : ContDiffOn ℝ nh h U)
    (hrf : 1 < r → (m : ℕ∞ω) + ((r - 2 : ℕ) : ℕ∞ω) ≤ nf)
    (hrg : 1 < r → ((r - 1 : ℕ) : ℕ∞ω) ≤ ng)
    (hrh : (m : ℕ∞ω) + ((r - 1 : ℕ) : ℕ∞ω) ≤ nh)
    {x₀ : E} (hx₀ : x₀ ∈ U) :
    ∃ (U₀ : TopologicalSpace.Opens E) (V₀ : TopologicalSpace.Opens (Fin r → ℝ))
      (Φ : U₀ ≃ₘ^(m : ℕ∞ω)⟮𝓘(ℝ, E), 𝓘(ℝ, Fin r → ℝ)⟯ V₀),
      x₀ ∈ U₀ ∧ (U₀ : Set E) ⊆ U ∧
        ∀ (x : E) (hx : x ∈ U₀), (Φ ⟨x, hx⟩).val = normalOutputCoord f h r x := by
  have hcomp : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  obtain ⟨hrf1, hrh1⟩ := relDeg_reg_le_one hm hr.pos hrf hrh
  have hH_cd : ContDiffOn ℝ (m : ℕ∞ω) (normalOutputCoord f h r) U :=
    contDiffOn_normalOutputCoord hU hf hh hrf hrh
  have hbij := fderiv_normalOutputCoord_bijective_of_finrank_eq hU hr hdim hf hg hh
    hrf1 hrg hrh1 hx₀
  let e : E ≃L[ℝ] (Fin r → ℝ) :=
    (LinearEquiv.ofBijective (fderiv ℝ (normalOutputCoord f h r) x₀ : E →ₗ[ℝ] Fin r → ℝ)
      hbij).toContinuousLinearEquiv
  obtain ⟨Θ, hΘ, hx₀Θ, hΘU, hΘsymm⟩ := TauCeti.ContDiffOn.exists_openPartialHomeomorph hH_cd
    hU hx₀ (by exact_mod_cast hm) (e := e) (by ext v; rfl)
  refine ⟨⟨Θ.source, Θ.open_source⟩, ⟨Θ.target, Θ.open_target⟩,
    diffeomorphOfOpenPartialHomeomorph Θ hΘ (hH_cd.mono hΘU) hΘsymm, hx₀Θ, hΘU, fun x hx ↦ ?_⟩
  exact Diffeomorph.coe_ofContDiffOn_apply ⟨Θ.source, Θ.open_source⟩ ⟨Θ.target, Θ.open_target⟩
    (normalOutputCoord f h r) Θ.symm _ _ _ _ _ _ ⟨x, hx⟩

private lemma submodule_basis_of_finrank_eq
    {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (C' : Submodule ℝ V) {k : ℕ} (hC'_fin : Module.finrank ℝ C' = k) :
    ∃ b : Fin k → V, (∀ j, b j ∈ C') ∧ Submodule.span ℝ (Set.range b) = C' := by
  let bC := Module.finBasisOfFinrankEq ℝ C' hC'_fin
  refine ⟨fun j ↦ (bC j : V), fun j ↦ (bC j).property, le_antisymm ?_ ?_⟩
  · rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩; exact (bC j).property
  · intro w hw
    have hw_span : (⟨w, hw⟩ : C') ∈ Submodule.span ℝ (Set.range bC) := by
      rw [bC.span_eq]; exact Submodule.mem_top
    refine Submodule.span_induction
      (p := fun (u : C') _ ↦ (u : V) ∈ Submodule.span ℝ (Set.range fun j ↦ (bC j : V)))
      ?_ (by simp) (fun _ _ _ _ ha hb ↦ Submodule.add_mem _ ha hb)
      (fun a _ _ ha ↦ Submodule.smul_mem _ a ha) hw_span
    rintro _ ⟨j, rfl⟩; exact Submodule.subset_span ⟨j, rfl⟩

private lemma exists_submodule_basis_compl
    {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (W₀ S_minus : Submodule ℝ V) (hS : S_minus ≤ W₀) {k : ℕ}
    (hk : Module.finrank ℝ W₀ = Module.finrank ℝ S_minus + k) :
    ∃ (C' : Submodule ℝ V) (b : Fin k → V),
      C' ≤ W₀ ∧ S_minus ⊓ C' = ⊥ ∧ Module.finrank ℝ C' = k ∧
        (∀ j, b j ∈ C') ∧ Submodule.span ℝ (Set.range b) = C' := by
  obtain ⟨C_all, hC_all⟩ := Submodule.exists_isCompl S_minus
  let C' : Submodule ℝ V := W₀ ⊓ C_all
  have hC'_le : C' ≤ W₀ := inf_le_left
  have hdisj : S_minus ⊓ C' = ⊥ := by
    rw [eq_bot_iff]
    intro x ⟨hxS, _, hxC⟩
    exact (eq_bot_iff.mp hC_all.inf_eq_bot) ⟨hxS, hxC⟩
  have hsup : S_minus ⊔ C' = W₀ := by
    refine le_antisymm (sup_le hS hC'_le) fun x hx ↦ ?_
    have hx_sup : x ∈ S_minus ⊔ C_all := hC_all.sup_eq_top ▸ Submodule.mem_top
    obtain ⟨s, hs, c, hc, hsc⟩ := Submodule.mem_sup.mp hx_sup
    have hcW : c ∈ W₀ := by rw [← hsc] at hx; simpa using W₀.sub_mem hx (hS hs)
    exact Submodule.mem_sup.mpr ⟨s, hs, c, ⟨hcW, hc⟩, hsc⟩
  have hC'_fin : Module.finrank ℝ C' = k := by
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq S_minus C'
    rw [hsup, hdisj, finrank_bot, add_zero] at hadd
    omega
  obtain ⟨b, hb_mem, hb_span⟩ := submodule_basis_of_finrank_eq C' hC'_fin
  exact ⟨C', b, hC'_le, hdisj, hC'_fin, hb_mem, hb_span⟩

/-- **Annihilator hyperplane extension**: given `0 < r`, linearly independent covectors
`DH : Fin r → (E →L[ℝ] ℝ)` on finite-dimensional `E`, and a vector `v₀ : E` annihilated by
`DH i` for `i.1 < r - 1` with `DH ⟨r - 1, _⟩ v₀ ≠ 0`, there exists a continuous linear map
`M : E →L[ℝ] (Fin (Module.finrank ℝ E - r) → ℝ)` such that `M v₀ = 0` and
`M.prod (ContinuousLinearMap.pi DH)` is bijective. -/
theorem exists_annihilator_extension_bijective
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {r : ℕ} (hr : 0 < r) {DH : Fin r → (E →L[ℝ] ℝ)} (hli : LinearIndependent ℝ DH)
    {v₀ : E} (hv₀_lt : ∀ i : Fin r, i.val < r - 1 → DH i v₀ = 0)
    (hv₀_last : DH ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩ v₀ ≠ 0) :
    ∃ M : E →L[ℝ] (Fin (Module.finrank ℝ E - r) → ℝ),
      M v₀ = 0 ∧ Function.Bijective (M.prod (ContinuousLinearMap.pi DH)) := by
  let n : ℕ := Module.finrank ℝ E
  let d : Fin r → Module.Dual ℝ E := fun i ↦ (DH i : E →ₗ[ℝ] ℝ)
  have hd_li : LinearIndependent ℝ d :=
    hli.map' (ContinuousLinearMap.coeLM ℝ) (LinearMap.ker_eq_bot.mpr fun _ _ hxy ↦
      ContinuousLinearMap.ext fun v ↦ LinearMap.congr_fun hxy v)
  have hr_le : r ≤ n := by
    have hcard := hd_li.fintype_card_le_finrank
    rwa [Fintype.card_fin, Subspace.dual_finrank_eq] at hcard
  let eval_v₀ : Module.Dual ℝ E →ₗ[ℝ] ℝ := Module.Dual.eval ℝ E v₀
  let W₀ : Submodule ℝ (Module.Dual ℝ E) := LinearMap.ker eval_v₀
  have heval_surj : Function.Surjective eval_v₀ := fun c ↦
    ⟨(c / DH ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩ v₀) • d ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩,
      by simp [eval_v₀, d, hv₀_last]⟩
  have hW₀_fin : Module.finrank ℝ W₀ = n - 1 := by
    have hrank := LinearMap.finrank_range_add_finrank_ker eval_v₀
    rw [LinearMap.range_eq_top.mpr heval_surj, finrank_top, Module.finrank_self,
      Subspace.dual_finrank_eq] at hrank
    change 1 + Module.finrank ℝ W₀ = n at hrank; omega
  let d_minus : Fin (r - 1) → Module.Dual ℝ E := fun i ↦ d ⟨i.val, by omega⟩
  have hd_minus_li : LinearIndependent ℝ d_minus :=
    hd_li.comp _ fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)
  let S_minus : Submodule ℝ (Module.Dual ℝ E) := Submodule.span ℝ (Set.range d_minus)
  have hS_minus_le : S_minus ≤ W₀ := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact hv₀_lt ⟨i.val, by omega⟩ i.isLt
  have hS_minus_fin : Module.finrank ℝ S_minus = r - 1 := by
    rw [finrank_span_eq_card hd_minus_li, Fintype.card_fin]
  obtain ⟨C', b, hC'_le, hdisj_minus, hC'_fin, hb_mem, hb_span⟩ :=
    exists_submodule_basis_compl W₀ S_minus hS_minus_le (k := n - r)
      (by rw [hW₀_fin, hS_minus_fin]; omega)
  let M : E →L[ℝ] (Fin (n - r) → ℝ) :=
    LinearMap.toContinuousLinearMap (LinearMap.pi fun j ↦ (b j : E →ₗ[ℝ] ℝ))
  refine ⟨M, funext fun j ↦ hC'_le (hb_mem j), ?_⟩
  let S_H : Submodule ℝ (Module.Dual ℝ E) := Submodule.span ℝ (Set.range d)
  have hS_H_fin : Module.finrank ℝ S_H = r := by rw [finrank_span_eq_card hd_li, Fintype.card_fin]
  have hd0 : ∀ i : Fin r, i.val < r - 1 → d i v₀ = 0 := hv₀_lt
  have hdisj : S_H ⊓ C' = ⊥ := by
    rw [eq_bot_iff]
    intro α hα
    rw [Submodule.mem_inf] at hα
    have hα_W₀ : α ∈ W₀ := hC'_le hα.2
    have hα_span : α ∈ Submodule.span ℝ (Set.range d) := hα.1
    rw [Submodule.mem_span_range_iff_exists_fun] at hα_span
    obtain ⟨c, rfl⟩ := hα_span
    have hlast0 : c ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩ = 0 := by
      have heval0 : eval_v₀ (∑ i : Fin r, c i • d i) = 0 := hα_W₀
      simp only [eval_v₀, Module.Dual.eval_apply, LinearMap.coe_sum, Finset.sum_apply,
        LinearMap.smul_apply, smul_eq_mul] at heval0
      have hsingle : ∑ i : Fin r, c i * d i v₀ =
          c ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩ * d ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩ v₀ := by
        rw [Finset.sum_eq_single ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩]
        · intro i _ hi
          have hi_lt := i.isLt
          have hilt : i.val < r - 1 := by
            have : i.val ≠ r - 1 := fun heq ↦ hi (Fin.ext heq)
            omega
          rw [hd0 i hilt, mul_zero]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      rw [hsingle, mul_eq_zero] at heval0
      exact heval0.resolve_right hv₀_last
    have hmem_S_minus : (∑ i : Fin r, c i • d i) ∈ S_minus := by
      refine Submodule.sum_mem _ fun i _ ↦ ?_
      have hi_lt := i.isLt
      by_cases hilt : i.val < r - 1
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i.val, hilt⟩, rfl⟩)
      · have heq : i = ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩ := Fin.ext (by dsimp only; omega)
        rw [heq, hlast0, zero_smul]; exact Submodule.zero_mem _
    exact (eq_bot_iff.mp hdisj_minus) ⟨hmem_S_minus, hα.2⟩
  have hsup_top : S_H ⊔ C' = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq S_H C'
    rw [hdisj, finrank_bot, add_zero, hS_H_fin, hC'_fin] at hadd
    rw [hadd, Subspace.dual_finrank_eq]; omega
  have hinj : Function.Injective (M.prod (ContinuousLinearMap.pi DH)) := by
    let L : E →ₗ[ℝ] ((Fin (n - r) → ℝ) × (Fin r → ℝ)) :=
      (M.prod (ContinuousLinearMap.pi DH)).toLinearMap
    change Function.Injective L
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    have hv_M : M v = 0 := congrArg Prod.fst hv
    have hv_H : ContinuousLinearMap.pi DH v = 0 := congrArg Prod.snd hv
    have hC'_zero : ∀ ψ ∈ C', ψ v = 0 := fun ψ hψ ↦ by
      have hψ_span : ψ ∈ Submodule.span ℝ (Set.range b) := hb_span.symm ▸ hψ
      refine Submodule.span_induction (p := fun (u : Module.Dual ℝ E) _ ↦ u v = 0) ?_ rfl
        (fun _ _ _ _ ha hb ↦ by simp [ha, hb]) (fun _ _ _ ha ↦ by simp [ha]) hψ_span
      rintro _ ⟨j, rfl⟩
      exact congrFun hv_M j
    have hSH_zero : ∀ ψ ∈ S_H, ψ v = 0 := fun ψ hψ ↦ by
      refine Submodule.span_induction (p := fun u _ ↦ u v = 0) ?_ rfl
        (fun _ _ _ _ ha hb ↦ by simp [ha, hb]) (fun _ _ _ ha ↦ by simp [ha]) hψ
      rintro _ ⟨i, rfl⟩
      exact congrFun hv_H i
    rw [← Module.forall_dual_apply_eq_zero_iff ℝ v]
    intro φ
    obtain ⟨ψ₁, hψ₁, ψ₂, hψ₂, rfl⟩ := Submodule.mem_sup.mp (hsup_top ▸ Submodule.mem_top : φ ∈ _)
    simp [hSH_zero ψ₁ hψ₁, hC'_zero ψ₂ hψ₂]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun]; omega)).mp hinj⟩

/-- **Local affine $C^m$ completion to Byrnes–Isidori normal form**: on finite-dimensional `E`
with `(f, g, h)` of nonlinear relative degree `r` on open `U` and `x₀ ∈ U`, there exist an affine
map `T : E → (Fin (Module.finrank ℝ E - r) → ℝ)` (with `T x₀ = 0`) and a $C^m$-diffeomorphism
`Φ` on an open neighborhood `U₀ ⊆ U` of `x₀` matching `(T x, normalOutputCoord f h r x)`. -/
theorem exists_diffeomorph_normalForm_local
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {m : ℕ∞} (hm : 1 ≤ m) {f g : E → E} {h : E → ℝ} {U : Set E} {r : ℕ}
    (hU : IsOpen U) (hr : HasNonlinearRelativeDegreeOn f g h U r) {nf ng nh : ℕ∞ω}
    (hf : ContDiffOn ℝ nf f U) (hg : ContDiffOn ℝ ng g U) (hh : ContDiffOn ℝ nh h U)
    (hrf : 1 < r → (m : ℕ∞ω) + ((r - 2 : ℕ) : ℕ∞ω) ≤ nf)
    (hrg : 1 < r → ((r - 1 : ℕ) : ℕ∞ω) ≤ ng)
    (hrh : (m : ℕ∞ω) + ((r - 1 : ℕ) : ℕ∞ω) ≤ nh)
    {x₀ : E} (hx₀ : x₀ ∈ U) :
    ∃ (T : E → (Fin (Module.finrank ℝ E - r) → ℝ))
      (U₀ : TopologicalSpace.Opens E)
      (V₀ : TopologicalSpace.Opens ((Fin (Module.finrank ℝ E - r) → ℝ) × (Fin r → ℝ)))
      (Φ : U₀ ≃ₘ^(m : ℕ∞ω)⟮𝓘(ℝ, E), 𝓘(ℝ, (Fin (Module.finrank ℝ E - r) → ℝ) × (Fin r → ℝ))⟯ V₀),
      T x₀ = 0 ∧
        (∃ M : E →L[ℝ] (Fin (Module.finrank ℝ E - r) → ℝ), ∀ x, T x = M (x - x₀)) ∧
        x₀ ∈ U₀ ∧ (U₀ : Set E) ⊆ U ∧
        ∀ (x : E) (hx : x ∈ U₀), (Φ ⟨x, hx⟩).val = (T x, normalOutputCoord f h r x) := by
  have hcomp : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  obtain ⟨hrf1, hrh1⟩ := relDeg_reg_le_one hm hr.pos hrf hrh
  have hli := linearIndependent_fderiv_iteratedLieDeriv hr hU hf hg hh hrf1 hrg (fun _ ↦ hrh1) hx₀
  let DH : Fin r → (E →L[ℝ] ℝ) := fun i ↦ fderiv ℝ (iteratedLieDeriv f i.val h) x₀
  obtain ⟨M, _, hbij⟩ := exists_annihilator_extension_bijective hr.pos hli (v₀ := g x₀)
    (fun i hi ↦ by simpa only [DH, ← lieDeriv_def] using hr.lieDeriv_g_eq_zero hi hx₀)
    (by simpa only [DH, ← lieDeriv_def] using hr.decoupling_ne_zero hx₀)
  let T : E → (Fin (Module.finrank ℝ E - r) → ℝ) := fun x ↦ M (x - x₀)
  let φ : E → (Fin (Module.finrank ℝ E - r) → ℝ) × (Fin r → ℝ) :=
    fun x ↦ (T x, normalOutputCoord f h r x)
  have hH_cd : ContDiffOn ℝ (m : ℕ∞ω) (normalOutputCoord f h r) U :=
    contDiffOn_normalOutputCoord hU hf hh hrf hrh
  have hφ_cd : ContDiffOn ℝ (m : ℕ∞ω) φ U :=
    ((M.contDiff.comp (contDiff_id.sub contDiff_const)).contDiffOn).prodMk hH_cd
  have hT_deriv : HasFDerivAt T M x₀ := by
    simpa [T] using M.hasFDerivAt.comp x₀ ((hasFDerivAt_id x₀).sub_const x₀)
  have hm0 : (m : ℕ∞ω) ≠ 0 := by
    have : (1 : ℕ∞ω) ≤ m := by exact_mod_cast hm
    exact (lt_of_lt_of_le zero_lt_one this).ne'
  have hH_diff : DifferentiableAt ℝ (normalOutputCoord f h r) x₀ :=
    (hH_cd.contDiffAt (hU.mem_nhds hx₀)).differentiableAt hm0
  have hφ_fderiv : fderiv ℝ φ x₀ = M.prod (ContinuousLinearMap.pi DH) := by
    have h := (hT_deriv.prodMk hH_diff.hasFDerivAt).fderiv
    rwa [fderiv_normalOutputCoord_eq_pi hU hf hh hrf1 hrh1 hx₀] at h
  let e : E ≃L[ℝ] ((Fin (Module.finrank ℝ E - r) → ℝ) × (Fin r → ℝ)) :=
    (LinearEquiv.ofBijective ((M.prod (ContinuousLinearMap.pi DH)) : E →ₗ[ℝ] _)
      hbij).toContinuousLinearEquiv
  obtain ⟨Θ, hΘ, hx₀Θ, hΘU, hΘsymm⟩ := TauCeti.ContDiffOn.exists_openPartialHomeomorph hφ_cd
    hU hx₀ (by exact_mod_cast hm) (e := e) (by rw [hφ_fderiv]; ext v <;> rfl)
  refine ⟨T, ⟨Θ.source, Θ.open_source⟩, ⟨Θ.target, Θ.open_target⟩,
    diffeomorphOfOpenPartialHomeomorph Θ hΘ (hφ_cd.mono hΘU) hΘsymm,
    by simp [T], ⟨M, fun _ ↦ rfl⟩, hx₀Θ, hΘU, fun x hx ↦ ?_⟩
  exact Diffeomorph.coe_ofContDiffOn_apply ⟨Θ.source, Θ.open_source⟩ ⟨Θ.target, Θ.open_target⟩
    φ Θ.symm _ _ _ _ _ _ ⟨x, hx⟩

/-- **Flow-box $C^m$ completion to Byrnes–Isidori normal form with $L_g T \equiv 0$**: adding
`ContDiffOn ℝ ng g U` with `(m : ℕ∞ω) ≤ ng`, there exist a $C^m$ complementary map `T` and a local
$C^m$ diffeomorphism `Φ = (T, normalOutputCoord f h r)` on an open neighborhood `U₀ ⊆ U` of `x₀`
satisfying `lieDeriv g T x = 0` for every `x ∈ U₀`. -/
theorem exists_diffeomorph_normalForm_flowBox
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {m : ℕ∞} (hm : 1 ≤ m) {f g : E → E} {h : E → ℝ} {U : Set E} {r : ℕ}
    (hU : IsOpen U) (hr : HasNonlinearRelativeDegreeOn f g h U r) {nf ng nh : ℕ∞ω}
    (hf : ContDiffOn ℝ nf f U) (hg : ContDiffOn ℝ ng g U) (hh : ContDiffOn ℝ nh h U)
    (hrf : 1 < r → (m : ℕ∞ω) + ((r - 2 : ℕ) : ℕ∞ω) ≤ nf)
    (hrg : 1 < r → ((r - 1 : ℕ) : ℕ∞ω) ≤ ng)
    (hgm : (m : ℕ∞ω) ≤ ng)
    (hrh : (m : ℕ∞ω) + ((r - 1 : ℕ) : ℕ∞ω) ≤ nh)
    {x₀ : E} (hx₀ : x₀ ∈ U) :
    ∃ (T : E → (Fin (Module.finrank ℝ E - r) → ℝ))
      (U₀ : TopologicalSpace.Opens E)
      (V₀ : TopologicalSpace.Opens ((Fin (Module.finrank ℝ E - r) → ℝ) × (Fin r → ℝ)))
      (Φ : U₀ ≃ₘ^(m : ℕ∞ω)⟮𝓘(ℝ, E), 𝓘(ℝ, (Fin (Module.finrank ℝ E - r) → ℝ) × (Fin r → ℝ))⟯ V₀),
      x₀ ∈ U₀ ∧ (U₀ : Set E) ⊆ U ∧
        (∀ (x : E) (hx : x ∈ U₀), (Φ ⟨x, hx⟩).val = (T x, normalOutputCoord f h r x)) ∧
        (∀ x ∈ U₀, lieDeriv g T x = 0) := by
  have hcomp : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hm1 : (1 : ℕ∞ω) ≤ (m : ℕ∞ω) := by exact_mod_cast hm
  have hm0 : (m : ℕ∞ω) ≠ 0 := (lt_of_lt_of_le zero_lt_one hm1).ne'
  have hg₀ : g x₀ ≠ 0 := fun h0 ↦ hr.decoupling_ne_zero hx₀ (by simp [lieDeriv_def, h0])
  obtain ⟨ψ, hx₀ψ, hψ_cd, hψ_symm_cd, hψ_deriv⟩ :=
    TauCeti.exists_openPartialHomeomorph_fderiv_eq_const hm (hg.of_le hgm)
      (hU.mem_nhds hx₀) hg₀
  have hψ_diff : ∀ y ∈ ψ.source, DifferentiableAt ℝ ψ y := fun y hy ↦
    (hψ_cd y hy).differentiableAt hm0
  have hψ_symm_diff : DifferentiableAt ℝ ψ.symm (ψ x₀) :=
    (hψ_symm_cd (ψ x₀) (ψ.map_source hx₀ψ)).differentiableAt hm0
  have hleft_id : (fderiv ℝ ψ.symm (ψ x₀)).comp (fderiv ℝ ψ x₀) = ContinuousLinearMap.id ℝ E := by
    have hev : ψ.symm ∘ ψ =ᶠ[𝓝 x₀] id :=
      Filter.eventuallyEq_of_mem (ψ.open_source.mem_nhds hx₀ψ) fun y hy ↦ ψ.left_inv hy
    rw [← fderiv_comp x₀ hψ_symm_diff (hψ_diff x₀ hx₀ψ), hev.fderiv_eq, fderiv_id]
  have hright_id : (fderiv ℝ ψ x₀).comp (fderiv ℝ ψ.symm (ψ x₀)) = ContinuousLinearMap.id ℝ E := by
    have hev : ψ ∘ ψ.symm =ᶠ[𝓝 (ψ x₀)] id :=
      Filter.eventuallyEq_of_mem (ψ.open_target.mem_nhds (ψ.map_source hx₀ψ)) fun z hz ↦
        ψ.right_inv hz
    have hdiff_at : DifferentiableAt ℝ ψ (ψ.symm (ψ x₀)) := by
      rw [ψ.left_inv hx₀ψ]; exact hψ_diff x₀ hx₀ψ
    have heq := fderiv_comp (ψ x₀) hdiff_at hψ_symm_diff
    rw [hev.fderiv_eq, fderiv_id, ψ.left_inv hx₀ψ] at heq
    exact heq.symm
  let Λ₀ : E ≃L[ℝ] E := ContinuousLinearEquiv.ofContinuousLinearMap (fderiv ℝ ψ x₀)
    (fderiv ℝ ψ.symm (ψ x₀)) hright_id hleft_id
  have hΛ₀_symm_g : Λ₀.symm (g x₀) = g x₀ :=
    Λ₀.symm_apply_eq.mpr (hψ_deriv x₀ hx₀ψ).symm
  obtain ⟨hrf1, hrh1⟩ := relDeg_reg_le_one hm hr.pos hrf hrh
  have hli := linearIndependent_fderiv_iteratedLieDeriv hr hU hf hg hh hrf1 hrg (fun _ ↦ hrh1) hx₀
  let DH : Fin r → (E →L[ℝ] ℝ) := fun i ↦ fderiv ℝ (iteratedLieDeriv f i.val h) x₀
  obtain ⟨M, hMg, hbij⟩ := exists_annihilator_extension_bijective hr.pos hli (v₀ := g x₀)
    (fun i hi ↦ by simpa only [DH, ← lieDeriv_def] using hr.lieDeriv_g_eq_zero hi hx₀)
    (by simpa only [DH, ← lieDeriv_def] using hr.decoupling_ne_zero hx₀)
  let L_M : E →L[ℝ] (Fin (Module.finrank ℝ E - r) → ℝ) := M.comp (Λ₀.symm : E →L[ℝ] E)
  let T : E → (Fin (Module.finrank ℝ E - r) → ℝ) := fun x ↦ L_M (ψ x)
  let U₁ : Set E := U ∩ ψ.source
  have hU₁ : IsOpen U₁ := hU.inter ψ.open_source
  have hx₀U₁ : x₀ ∈ U₁ := ⟨hx₀, hx₀ψ⟩
  have hT_cd : ContDiffOn ℝ (m : ℕ∞ω) T U₁ :=
    L_M.contDiff.comp_contDiffOn fun y hy ↦ (hψ_cd y hy.2).contDiffWithinAt
  have hH_cd : ContDiffOn ℝ (m : ℕ∞ω) (normalOutputCoord f h r) U₁ :=
    (contDiffOn_normalOutputCoord hU hf hh hrf hrh).mono Set.inter_subset_left
  let φ : E → (Fin (Module.finrank ℝ E - r) → ℝ) × (Fin r → ℝ) :=
    fun x ↦ (T x, normalOutputCoord f h r x)
  have hφ_cd : ContDiffOn ℝ (m : ℕ∞ω) φ U₁ := hT_cd.prodMk hH_cd
  have hT_fderiv_x₀ : fderiv ℝ T x₀ = M := by
    rw [(show HasFDerivAt T (L_M.comp (fderiv ℝ ψ x₀)) x₀ from
      L_M.hasFDerivAt.comp x₀ (hψ_diff x₀ hx₀ψ).hasFDerivAt).fderiv]
    ext v i
    change M (Λ₀.symm (Λ₀ v)) i = M v i
    rw [Λ₀.symm_apply_apply]
  have hφ_fderiv : fderiv ℝ φ x₀ = M.prod (ContinuousLinearMap.pi DH) := by
    have hT_d : HasFDerivAt T (fderiv ℝ T x₀) x₀ :=
      (L_M.differentiableAt.comp x₀ (hψ_diff x₀ hx₀ψ)).hasFDerivAt
    have hH_d : HasFDerivAt (normalOutputCoord f h r) (fderiv ℝ (normalOutputCoord f h r) x₀) x₀ :=
      ((hH_cd.contDiffAt (hU₁.mem_nhds hx₀U₁)).differentiableAt hm0).hasFDerivAt
    have h := (show HasFDerivAt φ
        ((fderiv ℝ T x₀).prod (fderiv ℝ (normalOutputCoord f h r) x₀)) x₀ from
      hT_d.prodMk hH_d).fderiv
    rwa [hT_fderiv_x₀, fderiv_normalOutputCoord_eq_pi hU hf hh hrf1 hrh1 hx₀] at h
  let e : E ≃L[ℝ] ((Fin (Module.finrank ℝ E - r) → ℝ) × (Fin r → ℝ)) :=
    (LinearEquiv.ofBijective ((M.prod (ContinuousLinearMap.pi DH)) : E →ₗ[ℝ] _)
      hbij).toContinuousLinearEquiv
  obtain ⟨Θ, hΘ, hx₀Θ, hΘU₁, hΘsymm⟩ := TauCeti.ContDiffOn.exists_openPartialHomeomorph hφ_cd
    hU₁ hx₀U₁ hm1 (e := e) (by rw [hφ_fderiv]; ext v <;> rfl)
  refine ⟨T, ⟨Θ.source, Θ.open_source⟩, ⟨Θ.target, Θ.open_target⟩,
    diffeomorphOfOpenPartialHomeomorph Θ hΘ (hφ_cd.mono hΘU₁) hΘsymm,
    hx₀Θ, hΘU₁.trans Set.inter_subset_left, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · exact Diffeomorph.coe_ofContDiffOn_apply ⟨Θ.source, Θ.open_source⟩ ⟨Θ.target, Θ.open_target⟩
      φ Θ.symm _ _ _ _ _ _ ⟨x, hx⟩
  · have hxψ : x ∈ ψ.source := (hΘU₁ hx).2
    rw [lieDeriv_def, (show HasFDerivAt T (L_M.comp (fderiv ℝ ψ x)) x from
        L_M.hasFDerivAt.comp x (hψ_diff x hxψ).hasFDerivAt).fderiv,
      ContinuousLinearMap.comp_apply, hψ_deriv x hxψ]
    change M (Λ₀.symm (g x₀)) = 0
    rw [hΛ₀_symm_g, hMg]

/-- **Sharp $C^r$-data specialization ($m = 1$)**: when `f, g, h` are all of class `C^r` on open
`U`, `exists_diffeomorph_normalForm_flowBox` produces a local $C^1$ Byrnes–Isidori diffeomorphism
around `x₀ ∈ U` with `L_g T ≡ 0`. -/
theorem exists_diffeomorph_normalForm_flowBox_of_contDiffOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f g : E → E} {h : E → ℝ} {U : Set E} {r : ℕ}
    (hU : IsOpen U) (hr : HasNonlinearRelativeDegreeOn f g h U r)
    (hf : ContDiffOn ℝ r f U) (hg : ContDiffOn ℝ r g U) (hh : ContDiffOn ℝ r h U)
    {x₀ : E} (hx₀ : x₀ ∈ U) :
    ∃ (T : E → (Fin (Module.finrank ℝ E - r) → ℝ))
      (U₀ : TopologicalSpace.Opens E)
      (V₀ : TopologicalSpace.Opens ((Fin (Module.finrank ℝ E - r) → ℝ) × (Fin r → ℝ)))
      (Φ : U₀ ≃ₘ^((1 : ℕ∞) : ℕ∞ω)⟮𝓘(ℝ, E),
        𝓘(ℝ, (Fin (Module.finrank ℝ E - r) → ℝ) × (Fin r → ℝ))⟯ V₀),
      x₀ ∈ U₀ ∧ (U₀ : Set E) ⊆ U ∧
        (∀ (x : E) (hx : x ∈ U₀), (Φ ⟨x, hx⟩).val = (T x, normalOutputCoord f h r x)) ∧
        (∀ x ∈ U₀, lieDeriv g T x = 0) := by
  have hrpos := hr.pos
  have h1 : ((1 : ℕ∞) : ℕ∞ω) = ((1 : ℕ) : ℕ∞ω) := rfl
  exact exists_diffeomorph_normalForm_flowBox (m := 1) le_rfl hU hr hf hg hh
    (fun hr1 ↦ by rw [h1, ← Nat.cast_add]; exact Nat.cast_le.mpr (by omega))
    (fun _ ↦ Nat.cast_le.mpr (by omega))
    (by rw [h1]; exact Nat.cast_le.mpr hrpos)
    (by rw [h1, ← Nat.cast_add]; exact Nat.cast_le.mpr (by omega)) hx₀

end LocalCompletion

/-! ### 2. Zero-Dynamics Local Exponential Stability -/

section ZeroDynamicsStability

private lemma toLp_eq_sum_single {d : ℕ} (u : Fin d → ℝ) :
    WithLp.toLp 2 u = ∑ i : Fin d, u i • EuclideanSpace.single i (1 : ℝ) := by
  ext j
  simp [EuclideanSpace.single, Pi.single_apply]

private lemma sum_smul_lyapunovBilinForm_left {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {B : H →L[ℝ] H} (hB : B.IsHurwitzStable)
    {ι : Type*} (s : Finset ι) (a : ι → H) (v : H) :
    B.lyapunovBilinForm (∑ i ∈ s, a i) v = ∑ i ∈ s, B.lyapunovBilinForm (a i) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, hB.lyapunovBilinForm_add_left, ih]

private lemma sum_smul_lyapunovBilinForm_right {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {B : H →L[ℝ] H} (hB : B.IsHurwitzStable)
    {ι : Type*} (s : Finset ι) (u : H) (b : ι → H) :
    B.lyapunovBilinForm u (∑ j ∈ s, b j) = ∑ j ∈ s, B.lyapunovBilinForm u (b j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, hB.lyapunovBilinForm_add_right, ih]

/-- **Continuous-time Lyapunov matrix solution from Hurwitz stability**: if
`Q₀ : Matrix (Fin d) (Fin d) ℝ` is Hurwitz stable, then the Gram-like matrix built from
`ContinuousLinearMap.lyapunovBilinForm` of `Matrix.toEuclideanCLM (𝕜 := ℝ) Q₀` is Hermitian,
positive definite, and solves `P * Q₀ + Q₀ᵀ * P = -1`. -/
theorem exists_posDef_lyapunovMatrix_of_isHurwitzStable
    {d : ℕ} {Q₀ : Matrix (Fin d) (Fin d) ℝ} (hQ : Q₀.IsHurwitzStable) :
    ∃ P : Matrix (Fin d) (Fin d) ℝ,
      P.IsHermitian ∧ P.PosDef ∧ P * Q₀ + Q₀ᵀ * P = -1 := by
  let B : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    Matrix.toEuclideanCLM (𝕜 := ℝ) Q₀
  have hB : B.IsHurwitzStable := (Matrix.isHurwitzStable_toEuclideanCLM_iff Q₀).mpr hQ
  let e : Fin d → EuclideanSpace ℝ (Fin d) := fun i ↦ EuclideanSpace.single i (1 : ℝ)
  let P : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j ↦ B.lyapunovBilinForm (e i) (e j)
  have hPherm : P.IsHermitian := by
    ext i j; simp [P, Matrix.conjTranspose_apply, ContinuousLinearMap.lyapunovBilinForm_symm]
  have hquad_eq : ∀ u v : Fin d → ℝ,
      u ⬝ᵥ (P *ᵥ v) = B.lyapunovBilinForm (WithLp.toLp 2 u) (WithLp.toLp 2 v) := by
    intro u v
    rw [toLp_eq_sum_single u, toLp_eq_sum_single v, sum_smul_lyapunovBilinForm_left hB]
    simp only [sum_smul_lyapunovBilinForm_right hB, ContinuousLinearMap.lyapunovBilinForm_smul_left,
      ContinuousLinearMap.lyapunovBilinForm_smul_right, dotProduct, Matrix.mulVec]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [P, Matrix.of_apply]; ring
  have hPpos : P.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hPherm, fun v hv ↦ ?_⟩
    rw [star_trivial, hquad_eq v v]
    have hlow := hB.le_lyapunovQuadratic (WithLp.toLp 2 v)
    change (1 / (2 * (‖B‖ + 1))) * ‖WithLp.toLp 2 v‖ ^ 2 ≤
      B.lyapunovBilinForm (WithLp.toLp 2 v) (WithLp.toLp 2 v) at hlow
    have hvE : WithLp.toLp 2 v ≠ 0 := fun h0 ↦ hv (by simpa using congrArg WithLp.ofLp h0)
    exact lt_of_lt_of_le (by positivity) hlow
  have hpolar : ∀ u v : EuclideanSpace ℝ (Fin d),
      B.lyapunovBilinForm u (B v) + B.lyapunovBilinForm v (B u) = -⟪u, v⟫_ℝ := by
    intro u v
    have huv := hB.two_mul_lyapunovBilinForm_apply (u + v)
    have hu := hB.two_mul_lyapunovBilinForm_apply u
    have hv := hB.two_mul_lyapunovBilinForm_apply v
    rw [map_add, hB.lyapunovBilinForm_add_left, hB.lyapunovBilinForm_add_right,
      hB.lyapunovBilinForm_add_right, ← real_inner_self_eq_norm_sq, inner_add_left,
      inner_add_right, inner_add_right, real_inner_comm v u] at huv
    rw [← real_inner_self_eq_norm_sq] at hu hv
    have hcomm : ⟪v, u⟫_ℝ = ⟪u, v⟫_ℝ := real_inner_comm u v
    linarith
  have hB_single : ∀ j : Fin d, B (e j) = ∑ k : Fin d, Q₀ k j • e k := fun j ↦ by
    ext i
    simp [B, e, EuclideanSpace.single, Pi.single_apply]
  refine ⟨P, hPherm, hPpos, ?_⟩
  ext i j
  have hij := hpolar (e i) (e j)
  rw [hB_single j, hB_single i, sum_smul_lyapunovBilinForm_right hB,
    sum_smul_lyapunovBilinForm_right hB] at hij
  simp only [ContinuousLinearMap.lyapunovBilinForm_smul_right] at hij
  have h1 : (P * Q₀) i j = ∑ k : Fin d, Q₀ k j * B.lyapunovBilinForm (e i) (e k) := by
    rw [Matrix.mul_apply]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    change P i k * Q₀ k j = Q₀ k j * P i k; ring
  have h2 : (Q₀ᵀ * P) i j = ∑ k : Fin d, Q₀ k i * B.lyapunovBilinForm (e j) (e k) := by
    rw [Matrix.mul_apply]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.transpose_apply, ContinuousLinearMap.lyapunovBilinForm_symm]; rfl
  have h3 : -⟪e i, e j⟫_ℝ = (-1 : Matrix (Fin d) (Fin d) ℝ) i j := by
    simp [e, EuclideanSpace.single, PiLp.inner_apply, PiLp.single_apply, Matrix.one_apply]
  rw [Matrix.add_apply, h1, h2, hij, h3]

private lemma symm_of_isHermitian_real {d : ℕ} {P : Matrix (Fin d) (Fin d) ℝ}
    (hP : P.IsHermitian) : P.IsSymm := by
  simpa [Matrix.IsSymm, Matrix.conjTranspose_eq_transpose_of_trivial] using hP.eq

private lemma dotProduct_mulVec_comm_of_isHermitian {d : ℕ} {P : Matrix (Fin d) (Fin d) ℝ}
    (hP : P.IsHermitian) (u v : Fin d → ℝ) : u ⬝ᵥ (P *ᵥ v) = v ⬝ᵥ (P *ᵥ u) := by
  have hsymm := symm_of_isHermitian_real hP
  rw [Matrix.dotProduct_mulVec, ← hsymm.eq, Matrix.vecMul_transpose, dotProduct_comm, hsymm.eq]

private lemma pi_norm_sq_le_dotProduct {d : ℕ} (v : Fin d → ℝ) : ‖v‖ ^ 2 ≤ v ⬝ᵥ v := by
  have hnn : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i)
  have hsqrt : ‖v‖ ≤ Real.sqrt (v ⬝ᵥ v) := by
    rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    intro i
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    refine Real.sqrt_le_sqrt ?_
    simpa only [sq, dotProduct] using
      Finset.single_le_sum (f := fun j ↦ v j * v j) (fun j _ ↦ mul_self_nonneg (v j))
        (Finset.mem_univ i)
  calc ‖v‖ ^ 2 ≤ (Real.sqrt (v ⬝ᵥ v)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hsqrt 2
    _ = v ⬝ᵥ v := Real.sq_sqrt hnn

private lemma abs_dotProduct_mulVec_le {d : ℕ} (P : Matrix (Fin d) (Fin d) ℝ) (u v : Fin d → ℝ) :
    |u ⬝ᵥ (P *ᵥ v)| ≤ (∑ i : Fin d, ∑ j : Fin d, |P i j|) * ‖u‖ * ‖v‖ := by
  calc |u ⬝ᵥ (P *ᵥ v)|
      = |∑ i : Fin d, u i * ∑ j : Fin d, P i j * v j| := rfl
    _ ≤ ∑ i : Fin d, |u i * ∑ j : Fin d, P i j * v j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin d, ‖u‖ * ∑ j : Fin d, |P i j| * ‖v‖ := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [abs_mul]
        refine mul_le_mul (norm_le_pi_norm u i)
          ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_))
          (abs_nonneg _) (norm_nonneg _)
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (norm_le_pi_norm v j) (abs_nonneg _)
    _ = (∑ i : Fin d, ∑ j : Fin d, |P i j|) * ‖u‖ * ‖v‖ := by
        simp only [← Finset.sum_mul, ← Finset.mul_sum]; ring

private lemma lyapunovMatrix_deriv_le_of_norm_le
    {d : ℕ} {P Q₀ : Matrix (Fin d) (Fin d) ℝ}
    (hP : P.IsHermitian) (hlyap : P * Q₀ + Q₀ᵀ * P = -1)
    {q₀ : (Fin d → ℝ) → (Fin d → ℝ)} (hq₀ : q₀ 0 = 0)
    (hq_deriv : HasFDerivAt q₀ (LinearMap.toContinuousLinearMap Q₀.mulVecLin) 0) :
    ∃ δ > (0 : ℝ), ∀ v : Fin d → ℝ, ‖v‖ ≤ δ →
      2 * (v ⬝ᵥ (P *ᵥ q₀ v)) ≤ -(1 / 2 : ℝ) * (v ⬝ᵥ v) := by
  let C_P : ℝ := ∑ i : Fin d, ∑ j : Fin d, |P i j|
  let ε : ℝ := 1 / (4 * (C_P + 1))
  have hε : 0 < ε := by positivity
  obtain ⟨δ₀, hδ₀, hrem⟩ := Metric.eventually_nhds_iff.mp
    (Asymptotics.isLittleO_iff.mp hq_deriv.isLittleO hε)
  refine ⟨δ₀ / 2, half_pos hδ₀, fun v hv ↦ ?_⟩
  have hR_le : ‖q₀ v - Q₀ *ᵥ v‖ ≤ ε * ‖v‖ := by
    simpa [hq₀] using hrem (by rw [dist_zero_right]; exact hv.trans_lt (half_lt_self hδ₀))
  let R : Fin d → ℝ := q₀ v - Q₀ *ᵥ v
  have hlin_id : 2 * (v ⬝ᵥ (P *ᵥ (Q₀ *ᵥ v))) = -(v ⬝ᵥ v) := by
    have hsymm_term : v ⬝ᵥ (P *ᵥ (Q₀ *ᵥ v)) = v ⬝ᵥ ((Q₀ᵀ * P) *ᵥ v) := by
      rw [dotProduct_mulVec_comm_of_isHermitian hP v (Q₀ *ᵥ v)]
      symm
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    calc 2 * (v ⬝ᵥ (P *ᵥ (Q₀ *ᵥ v)))
        = v ⬝ᵥ ((P * Q₀) *ᵥ v) + v ⬝ᵥ ((Q₀ᵀ * P) *ᵥ v) := by
          rw [← Matrix.mulVec_mulVec, ← hsymm_term, two_mul]
      _ = v ⬝ᵥ ((P * Q₀ + Q₀ᵀ * P) *ᵥ v) := by rw [Matrix.add_mulVec, dotProduct_add]
      _ = -(v ⬝ᵥ v) := by rw [hlyap, Matrix.neg_mulVec, Matrix.one_mulVec, dotProduct_neg]
  have h2rem : 2 * (v ⬝ᵥ (P *ᵥ R)) ≤ (1 / 2 : ℝ) * (v ⬝ᵥ v) := by
    have hC_P : 0 ≤ C_P := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have h1 : 2 * (v ⬝ᵥ (P *ᵥ R)) ≤ 2 * (C_P * ‖v‖ * ‖R‖) :=
      mul_le_mul_of_nonneg_left ((le_abs_self _).trans (abs_dotProduct_mulVec_le P v R))
        (by norm_num)
    have h2 : 2 * (C_P * ‖v‖ * ‖R‖) ≤ (2 * C_P * ε) * ‖v‖ ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hR_le (mul_nonneg hC_P (norm_nonneg v))
      nlinarith
    have hcoeff : 2 * C_P * ε ≤ (1 / 2 : ℝ) := by
      dsimp [ε]; rw [mul_div_assoc', div_le_iff₀ (by positivity)]; linarith
    exact (h1.trans h2).trans (mul_le_mul hcoeff (pi_norm_sq_le_dotProduct v)
      (sq_nonneg _) (by norm_num))
  rw [show q₀ v = Q₀ *ᵥ v + R by simp [R], Matrix.mulVec_add, dotProduct_add, mul_add, hlin_id]
  linarith

private lemma hasDerivWithinAt_quadForm_matrix {d : ℕ} {P : Matrix (Fin d) (Fin d) ℝ}
    (hP : P.IsHermitian) {η : ℝ → Fin d → ℝ} {dη : Fin d → ℝ} {s : Set ℝ} {t : ℝ}
    (hη : HasDerivWithinAt η dη s t) :
    HasDerivWithinAt (fun τ ↦ η τ ⬝ᵥ (P *ᵥ η τ)) (2 * (η t ⬝ᵥ (P *ᵥ dη))) s t := by
  have hcoord : ∀ i : Fin d, HasDerivWithinAt (fun τ ↦ η τ i) (dη i) s t := fun i ↦
    hasDerivWithinAt_pi.mp hη i
  have hPη : HasDerivWithinAt (fun τ ↦ P *ᵥ η τ) (P *ᵥ dη) s t := by
    rw [hasDerivWithinAt_pi]
    intro i
    simpa only [Matrix.mulVec, dotProduct] using
      HasDerivWithinAt.fun_sum fun j _ ↦ (hcoord j).const_mul (P i j)
  have hdot : HasDerivWithinAt (fun τ ↦ η τ ⬝ᵥ (P *ᵥ η τ))
      (dη ⬝ᵥ (P *ᵥ η t) + η t ⬝ᵥ (P *ᵥ dη)) s t := by
    simpa only [dotProduct, Pi.mul_apply, Finset.sum_add_distrib] using
      HasDerivWithinAt.fun_sum fun i _ ↦ (hcoord i).mul (hasDerivWithinAt_pi.mp hPη i)
  refine hdot.congr_deriv ?_
  rw [dotProduct_mulVec_comm_of_isHermitian hP dη (η t), two_mul]

/-- **Quadratic Lyapunov decrease along zero-dynamics trajectories**: given `P.IsHermitian`
solving `P * Q₀ + Q₀ᵀ * P = -1` and `q₀ : (Fin d → ℝ) → (Fin d → ℝ)` with `q₀ 0 = 0` and
Fréchet derivative `Q₀` at `0`, on a sufficiently small ball `‖η t‖ ≤ δ`, any trajectory of
`η' = q₀(η)` satisfies `d/dt (ηᵀ P η) = 2 ηᵀ P q₀(η) ≤ -(1 / 2) ‖η‖₂²`. -/
theorem hasDerivAt_lyapunovMatrix_le_of_zeroDynamics
    {d : ℕ} {P Q₀ : Matrix (Fin d) (Fin d) ℝ}
    (hP : P.IsHermitian) (hlyap : P * Q₀ + Q₀ᵀ * P = -1)
    {q₀ : (Fin d → ℝ) → (Fin d → ℝ)} (hq₀ : q₀ 0 = 0)
    (hq_deriv : HasFDerivAt q₀ (LinearMap.toContinuousLinearMap Q₀.mulVecLin) 0) :
    ∃ δ > (0 : ℝ), ∀ (η : ℝ → Fin d → ℝ) (t : ℝ), ‖η t‖ ≤ δ →
      HasDerivAt η (q₀ (η t)) t →
      HasDerivAt (fun s ↦ η s ⬝ᵥ (P *ᵥ η s)) (2 * (η t ⬝ᵥ (P *ᵥ q₀ (η t)))) t ∧
        2 * (η t ⬝ᵥ (P *ᵥ q₀ (η t))) ≤ -(1 / 2 : ℝ) * (η t ⬝ᵥ η t) := by
  obtain ⟨δ, hδ, hle⟩ := lyapunovMatrix_deriv_le_of_norm_le hP hlyap hq₀ hq_deriv
  exact ⟨δ, hδ, fun η t hnorm hη ↦ ⟨hasDerivWithinAt_univ.mp
    (hasDerivWithinAt_quadForm_matrix hP hη.hasDerivWithinAt), hle (η t) hnorm⟩⟩

private lemma exists_pos_quadForm_lower_bound {d : ℕ} {P : Matrix (Fin d) (Fin d) ℝ}
    (hPpos : P.PosDef) :
    ∃ c₁ > (0 : ℝ), ∀ v : Fin d → ℝ, c₁ * ‖v‖ ^ 2 ≤ v ⬝ᵥ (P *ᵥ v) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine ⟨1, one_pos, fun v ↦ ?_⟩
    simp [Subsingleton.elim v 0]
  · let S : Set (Fin d → ℝ) := Metric.sphere (0 : Fin d → ℝ) 1
    have hS_ne : S.Nonempty := by
      refine ⟨fun _ ↦ 1, ?_⟩
      dsimp only [S]
      rw [Metric.mem_sphere, dist_zero_right]
      exact le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun _ ↦ by norm_num)
        (by simpa using norm_le_pi_norm (fun _ : Fin d ↦ (1 : ℝ)) ⟨0, hd⟩)
    let φ : (Fin d → ℝ) → ℝ := fun w ↦ w ⬝ᵥ (P *ᵥ w)
    have hφ_cont : Continuous φ :=
      continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)
    obtain ⟨w₀, hw₀S, hw₀_min⟩ :=
      (isCompact_sphere (0 : Fin d → ℝ) 1).exists_isMinOn hS_ne hφ_cont.continuousOn
    have hw₀_ne : w₀ ≠ 0 := fun h0 ↦ by
      have hw : w₀ ∈ S := hw₀S
      dsimp only [S] at hw
      rw [Metric.mem_sphere, h0, dist_self] at hw
      norm_num at hw
    have hc₁ : 0 < φ w₀ := by
      simpa only [φ, star_trivial] using hPpos.dotProduct_mulVec_pos hw₀_ne
    refine ⟨φ w₀, hc₁, fun v ↦ ?_⟩
    by_cases hv : v = 0
    · simp [hv]
    · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      let w : Fin d → ℝ := ‖v‖⁻¹ • v
      have hwS : w ∈ S := by
        dsimp only [S]
        rw [Metric.mem_sphere, dist_zero_right]
        simp [w, norm_smul, inv_mul_cancel₀ hv_pos.ne']
      have hw_le : φ w₀ ≤ φ w := hw₀_min hwS
      have hscale : φ w = (‖v‖ ^ 2)⁻¹ * φ v := by
        simp only [φ, w, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]; ring
      rw [hscale, inv_mul_eq_div, le_div_iff₀ (sq_pos_of_pos hv_pos)] at hw_le
      exact hw_le

/-- **Local ball invariance and exponential decay for zero dynamics**: under `P.PosDef` solving
`P * Q₀ + Q₀ᵀ * P = -1` and `q₀ 0 = 0`, `HasFDerivAt q₀ Q₀ 0`, for any prescribed radius `r > 0`,
solutions of `η' = q₀(η)` on `[0, ∞)` starting in `‖η 0‖ < δ` remain inside the `r`-ball, satisfy
`d/dt (ηᵀ P η) ≤ -(1 / 2) ‖η‖₂²`, decay exponentially in both `P`-energy and norm, and converge
to `0`. -/
theorem exists_ball_lyapunov_expDecay_of_zeroDynamics
    {d : ℕ} {P Q₀ : Matrix (Fin d) (Fin d) ℝ}
    (hPpos : P.PosDef) (hlyap : P * Q₀ + Q₀ᵀ * P = -1)
    {q₀ : (Fin d → ℝ) → (Fin d → ℝ)} (hq₀ : q₀ 0 = 0)
    (hq_deriv : HasFDerivAt q₀ (LinearMap.toContinuousLinearMap Q₀.mulVecLin) 0)
    {r : ℝ} (hr : 0 < r) :
    ∃ δ ∈ Set.Ioo (0 : ℝ) r, ∃ μ > (0 : ℝ), ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
      ∀ η : ℝ → Fin d → ℝ, ContinuousOn η (Set.Ici 0) →
        (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt η (q₀ (η t)) (Set.Ici 0) t) →
        ‖η 0‖ < δ →
        (∀ t ≥ (0 : ℝ), ‖η t‖ < r ∧
          2 * (η t ⬝ᵥ (P *ᵥ q₀ (η t))) ≤ -(1 / 2 : ℝ) * (η t ⬝ᵥ η t) ∧
          η t ⬝ᵥ (P *ᵥ η t) ≤ Real.exp (-μ * t) * (η 0 ⬝ᵥ (P *ᵥ η 0)) ∧
          ‖η t‖ ≤ K * Real.exp (-α * t) * ‖η 0‖) ∧
          Tendsto η atTop (𝓝 0) := by
  obtain ⟨c₁, hc₁, hlow⟩ := exists_pos_quadForm_lower_bound hPpos
  let C_P : ℝ := ∑ i : Fin d, ∑ j : Fin d, |P i j| + 1
  have hC_P : 0 < C_P := by
    have hnn : 0 ≤ ∑ i : Fin d, ∑ j : Fin d, |P i j| :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    linarith
  have hup_norm : ∀ v : Fin d → ℝ, v ⬝ᵥ (P *ᵥ v) ≤ C_P * ‖v‖ ^ 2 := fun v ↦ by
    have h1 := (le_abs_self _).trans (abs_dotProduct_mulVec_le P v v)
    have h2 : (∑ i : Fin d, ∑ j : Fin d, |P i j|) * ‖v‖ * ‖v‖ ≤ C_P * ‖v‖ ^ 2 := by
      rw [mul_assoc, ← sq]
      exact mul_le_mul_of_nonneg_right (by dsimp [C_P]; linarith) (sq_nonneg _)
    exact h1.trans h2
  have hup_dot : ∀ v : Fin d → ℝ, v ⬝ᵥ (P *ᵥ v) ≤ C_P * (v ⬝ᵥ v) := fun v ↦
    (hup_norm v).trans (mul_le_mul_of_nonneg_left (pi_norm_sq_le_dotProduct v) hC_P.le)
  obtain ⟨δ₀, hδ₀, hderiv_le⟩ :=
    lyapunovMatrix_deriv_le_of_norm_le hPpos.isHermitian hlyap hq₀ hq_deriv
  let ρ : ℝ := min r δ₀
  have hρ : 0 < ρ := lt_min hr hδ₀
  let B : ℝ := c₁ * (ρ / 2) ^ 2
  have hB : 0 < B := by positivity
  let μ : ℝ := 1 / (2 * C_P)
  have hμ : 0 < μ := by positivity
  let α : ℝ := μ / 2
  have hα : 0 < α := by positivity
  let K : ℝ := max 1 (Real.sqrt (C_P / c₁))
  let δ : ℝ := min (r / 2) (Real.sqrt (B / C_P))
  refine ⟨δ, ⟨lt_min (half_pos hr) (Real.sqrt_pos.mpr (div_pos hB hC_P)),
    (min_le_left _ _).trans_lt (half_lt_self hr)⟩, μ, hμ, K, le_max_left _ _, α, hα,
    fun η hη_cont hη_deriv hη0 ↦ ?_⟩
  let V : ℝ → ℝ := fun s ↦ η s ⬝ᵥ (P *ᵥ η s)
  let V' : ℝ → ℝ := fun s ↦ 2 * (η s ⬝ᵥ (P *ᵥ q₀ (η s)))
  have hV_cont : ContinuousOn V (Set.Ici 0) :=
    (continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)).comp_continuousOn
      hη_cont
  have hV_deriv : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivWithinAt V (V' s) (Set.Ici s) s := fun s hs ↦
    hasDerivWithinAt_quadForm_matrix hPpos.isHermitian
      ((hη_deriv s hs).mono (Set.Ici_subset_Ici.mpr hs))
  have hV0_le : V 0 ≤ B := by
    have hsq : ‖η 0‖ ^ 2 ≤ B / C_P := by
      have hle := pow_le_pow_left₀ (norm_nonneg _) (hη0.le.trans (min_le_right _ _)) 2
      rwa [Real.sq_sqrt (div_pos hB hC_P).le] at hle
    calc V 0 ≤ C_P * ‖η 0‖ ^ 2 := hup_norm (η 0)
      _ ≤ C_P * (B / C_P) := mul_le_mul_of_nonneg_left hsq hC_P.le
      _ = B := mul_div_cancel₀ B hC_P.ne'
  have hbelow_norm : ∀ v : Fin d → ℝ, v ⬝ᵥ (P *ᵥ v) ≤ B → ‖v‖ ≤ ρ / 2 := fun v hv ↦
    le_of_sq_le_sq (le_of_mul_le_mul_left ((hlow v).trans hv) hc₁) (by positivity)
  have hV_dec : ∀ s ∈ Set.Ici (0 : ℝ), V s ≤ B → V' s ≤ -μ * V s := fun s _ hVs ↦ by
    have hη_le : ‖η s‖ ≤ δ₀ :=
      (hbelow_norm (η s) hVs).trans ((half_lt_self hρ).le.trans (min_le_right r δ₀))
    have hdiv : V s / C_P ≤ η s ⬝ᵥ η s :=
      (div_le_iff₀ hC_P).mpr (by rw [mul_comm]; exact hup_dot (η s))
    calc V' s ≤ -(1 / 2 : ℝ) * (η s ⬝ᵥ η s) := hderiv_le (η s) hη_le
      _ ≤ -(1 / 2 : ℝ) * (V s / C_P) := mul_le_mul_of_nonpos_left hdiv (by norm_num)
      _ = -μ * V s := by dsimp only [μ]; field_simp [hC_P.ne']
  have hbound : ∀ t ≥ (0 : ℝ), ‖η t‖ < r ∧
      2 * (η t ⬝ᵥ (P *ᵥ q₀ (η t))) ≤ -(1 / 2 : ℝ) * (η t ⬝ᵥ η t) ∧
      η t ⬝ᵥ (P *ᵥ η t) ≤ Real.exp (-μ * t) * (η 0 ⬝ᵥ (P *ᵥ η 0)) ∧
      ‖η t‖ ≤ K * Real.exp (-α * t) * ‖η 0‖ := by
    intro t ht
    obtain ⟨hVt_bar, hVt_exp⟩ :=
      ODE.le_of_hasDerivWithinAt_le_neg_below_barrier hμ hB hV_cont hV_deriv hV0_le hV_dec ht
    rw [sub_zero] at hVt_exp
    have hnorm_half : ‖η t‖ ≤ ρ / 2 := hbelow_norm (η t) hVt_bar
    refine ⟨hnorm_half.trans_lt ((half_lt_self hρ).trans_le (min_le_left r δ₀)),
      hderiv_le (η t) (hnorm_half.trans ((half_lt_self hρ).le.trans (min_le_right r δ₀))),
      by simpa only [mul_comm (V 0)] using hVt_exp, le_of_sq_le_sq ?_ (by positivity)⟩
    have h1 : c₁ * ‖η t‖ ^ 2 ≤ C_P * ‖η 0‖ ^ 2 * Real.exp (-μ * t) :=
      (hlow (η t)).trans (hVt_exp.trans (mul_le_mul_of_nonneg_right (hup_norm _)
        (Real.exp_pos _).le))
    have h2 : ‖η t‖ ^ 2 ≤ (C_P / c₁) * ‖η 0‖ ^ 2 * Real.exp (-μ * t) := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hc₁]; linarith
    have hsq_exp : (Real.exp (-α * t)) ^ 2 = Real.exp (-μ * t) := by
      rw [← Real.exp_natCast_mul]; congr 1; dsimp [α]; ring
    have hKsq : C_P / c₁ ≤ K ^ 2 := by
      have := pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_right (1 : ℝ) (Real.sqrt (C_P / c₁))) 2
      rwa [Real.sq_sqrt (div_pos hC_P hc₁).le] at this
    calc ‖η t‖ ^ 2 ≤ (C_P / c₁) * ‖η 0‖ ^ 2 * Real.exp (-μ * t) := h2
      _ ≤ K ^ 2 * ‖η 0‖ ^ 2 * Real.exp (-μ * t) := by gcongr
      _ = (K * Real.exp (-α * t) * ‖η 0‖) ^ 2 := by rw [mul_pow, mul_pow, hsq_exp]; ring
  refine ⟨hbound, squeeze_zero_norm' (a := fun t : ℝ ↦ K * Real.exp (-α * t) * ‖η 0‖) ?_ ?_⟩
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact (hbound t ht).2.2.2
  · have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-α * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hα))
    simpa [mul_zero] using (hexp.const_mul K).mul_const ‖η 0‖

/-- **General finite-dimensional zero-dynamics local exponential stability**: for a normal-form
internal vector field `q : F × (Fin r → ℝ) → F` on finite-dimensional `F` with `q (0, 0) = 0` and
Hurwitz-stable zero-dynamics Jacobian `A` at `0`, every solution of `η' = q (η, 0)` on `[0, ∞)`
starting sufficiently close to `0` remains inside any prescribed `ρ`-ball, decays exponentially,
and converges to `0`. -/
theorem exists_localExpDecay_of_zeroDynamics_isHurwitzStable
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {r : ℕ} {q : F × (Fin r → ℝ) → F} {A : F →L[ℝ] F}
    (hq0 : q (0, 0) = 0) (hq_deriv : HasFDerivAt (fun η ↦ q (η, 0)) A 0)
    (hA : A.IsHurwitzStable) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ δ ∈ Set.Ioo (0 : ℝ) ρ, ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
      ∀ η : ℝ → F, ContinuousOn η (Set.Ici 0) →
        (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt η (q (η t, 0)) (Set.Ici 0) t) →
        ‖η 0‖ < δ →
        (∀ t ≥ (0 : ℝ), ‖η t‖ < ρ ∧ ‖η t‖ ≤ K * Real.exp (-α * t) * ‖η 0‖) ∧
          Tendsto η atTop (𝓝 0) := by
  obtain ⟨δ, hδ, K, hK, α, hα, hdec⟩ :=
    ODE.exists_ball_localExpDecay_of_hasFDerivAt_isHurwitzStable hρ hq0 hq_deriv hA
  refine ⟨δ, hδ, K, hK, α, hα, fun η hη_cont hη_deriv hη0 ↦ ?_⟩
  have hbound : ∀ t ≥ (0 : ℝ), ‖η t‖ < ρ ∧ ‖η t‖ ≤ K * Real.exp (-α * t) * ‖η 0‖ := fun t ht ↦ by
    simpa only [sub_zero] using hdec η hη_cont hη_deriv (by simpa only [sub_zero] using hη0) t ht
  refine ⟨hbound, squeeze_zero_norm' (a := fun t : ℝ ↦ K * Real.exp (-α * t) * ‖η 0‖) ?_ ?_⟩
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact (hbound t ht).2
  · have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-α * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hα))
    simpa [mul_zero] using (hexp.const_mul K).mul_const ‖η 0‖

end ZeroDynamicsStability

/-! ### 3. 4D Square-Root Actuator Normal-Form Witness -/

section SqrtActuatorWitness

/-- Open half-space operating domain `{x : Fin 4 → ℝ | 0 < x 1 - x 0 - α * p₀}` for the
4-dimensional square-root actuator witness. -/
def sqrtActuatorDomain (α p₀ : ℝ) : TopologicalSpace.Opens (Fin 4 → ℝ) where
  carrier := {x : Fin 4 → ℝ | 0 < x 1 - x 0 - α * p₀}
  is_open' := isOpen_lt continuous_const
    (((continuous_apply 1).sub (continuous_apply 0)).sub continuous_const)

/-- Definitional unfolding of `Dynamics.sqrtActuatorDomain`. -/
theorem sqrtActuatorDomain_def (α p₀ : ℝ) :
    (sqrtActuatorDomain α p₀ : Set (Fin 4 → ℝ)) = {x : Fin 4 → ℝ | 0 < x 1 - x 0 - α * p₀} := rfl

@[simp, grind =]
theorem mem_sqrtActuatorDomain_iff {α p₀ : ℝ} {x : Fin 4 → ℝ} :
    x ∈ sqrtActuatorDomain α p₀ ↔ 0 < x 1 - x 0 - α * p₀ := Iff.rfl

/-- Target open half-space `{p : ℝ × (Fin 3 → ℝ) | 0 < p.2 0 - p.1 - α * p₀}` in
Byrnes–Isidori coordinates for the 4D square-root actuator witness. -/
def sqrtActuatorTarget (α p₀ : ℝ) : TopologicalSpace.Opens (ℝ × (Fin 3 → ℝ)) where
  carrier := {p : ℝ × (Fin 3 → ℝ) | 0 < p.2 0 - p.1 - α * p₀}
  is_open' := isOpen_lt continuous_const
    (by fun_prop : Continuous fun p : ℝ × (Fin 3 → ℝ) ↦ p.2 0 - p.1 - α * p₀)

/-- Definitional unfolding of `Dynamics.sqrtActuatorTarget`. -/
theorem sqrtActuatorTarget_def (α p₀ : ℝ) :
    (sqrtActuatorTarget α p₀ : Set (ℝ × (Fin 3 → ℝ))) =
      {p : ℝ × (Fin 3 → ℝ) | 0 < p.2 0 - p.1 - α * p₀} := rfl

@[simp, grind =]
theorem mem_sqrtActuatorTarget_iff {α p₀ : ℝ} {p : ℝ × (Fin 3 → ℝ)} :
    p ∈ sqrtActuatorTarget α p₀ ↔ 0 < p.2 0 - p.1 - α * p₀ := Iff.rfl

/-- Drift vector field of the 4-dimensional square-root actuator witness on `Fin 4 → ℝ`. -/
noncomputable def sqrtActuatorDrift (α p₀ T₀ T₁ Dv ωv : ℝ) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![T₀ * x 3 * Real.sqrt (x 1 - x 0 - α * p₀),
    T₁ * x 3 * Real.sqrt (x 1 - x 0 - α * p₀),
    -2 * Dv * ωv * x 2 - ωv ^ 2 * x 3,
    x 2]

/-- Definitional unfolding of `Dynamics.sqrtActuatorDrift`. -/
theorem sqrtActuatorDrift_def (α p₀ T₀ T₁ Dv ωv : ℝ) (x : Fin 4 → ℝ) :
    sqrtActuatorDrift α p₀ T₀ T₁ Dv ωv x =
      ![T₀ * x 3 * Real.sqrt (x 1 - x 0 - α * p₀),
        T₁ * x 3 * Real.sqrt (x 1 - x 0 - α * p₀),
        -2 * Dv * ωv * x 2 - ωv ^ 2 * x 3,
        x 2] := rfl

@[simp, grind =]
theorem sqrtActuatorDrift_apply (α p₀ T₀ T₁ Dv ωv : ℝ) (x : Fin 4 → ℝ) :
    sqrtActuatorDrift α p₀ T₀ T₁ Dv ωv x =
      ![T₀ * x 3 * Real.sqrt (x 1 - x 0 - α * p₀),
        T₁ * x 3 * Real.sqrt (x 1 - x 0 - α * p₀),
        -2 * Dv * ωv * x 2 - ωv ^ 2 * x 3,
        x 2] := rfl

/-- Control vector field of the 4-dimensional square-root actuator witness:
`g(x) = ![0, 0, ωv ^ 2 * Kv, 0]`. -/
def sqrtActuatorInput (Kv ωv : ℝ) (_ : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![0, 0, ωv ^ 2 * Kv, 0]

/-- Definitional unfolding of `Dynamics.sqrtActuatorInput`. -/
theorem sqrtActuatorInput_def (Kv ωv : ℝ) (x : Fin 4 → ℝ) :
    sqrtActuatorInput Kv ωv x = ![0, 0, ωv ^ 2 * Kv, 0] := rfl

@[simp, grind =]
theorem sqrtActuatorInput_apply (Kv ωv : ℝ) (x : Fin 4 → ℝ) :
    sqrtActuatorInput Kv ωv x = ![0, 0, ωv ^ 2 * Kv, 0] := rfl

/-- Output function of the 4-dimensional square-root actuator witness: `h(x) = x 1`. -/
def sqrtActuatorOutput (x : Fin 4 → ℝ) : ℝ := x 1

/-- Definitional unfolding of `Dynamics.sqrtActuatorOutput`. -/
theorem sqrtActuatorOutput_def (x : Fin 4 → ℝ) : sqrtActuatorOutput x = x 1 := rfl

@[simp, grind =]
theorem sqrtActuatorOutput_apply (x : Fin 4 → ℝ) : sqrtActuatorOutput x = x 1 := rfl

/-- Complementary internal coordinate of the 4-dimensional square-root actuator witness:
`η(x) = x 0`. -/
def sqrtActuatorInternal (x : Fin 4 → ℝ) : ℝ := x 0

/-- Definitional unfolding of `Dynamics.sqrtActuatorInternal`. -/
theorem sqrtActuatorInternal_def (x : Fin 4 → ℝ) : sqrtActuatorInternal x = x 0 := rfl

@[simp, grind =]
theorem sqrtActuatorInternal_apply (x : Fin 4 → ℝ) : sqrtActuatorInternal x = x 0 := rfl

private lemma contDiffOn_sqrt_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Δ : E → ℝ} {U : Set E} (hΔ_cd : ContDiff ℝ ∞ Δ) (hΔ_pos : ∀ x ∈ U, 0 < Δ x) :
    ContDiffOn ℝ ∞ (fun x ↦ Real.sqrt (Δ x)) U := fun x hx ↦
  ((hΔ_cd.contDiffAt).sqrt (hΔ_pos x hx).ne').contDiffWithinAt

/-- Explicit global $C^\infty$ Byrnes–Isidori diffeomorphism between `sqrtActuatorDomain α p₀`
and `sqrtActuatorTarget α p₀` when `T₁ ≠ 0`. -/
noncomputable def sqrtActuatorNormalDiffeo (α p₀ T₀ T₁ : ℝ) (hT₁ : T₁ ≠ 0) :
    sqrtActuatorDomain α p₀ ≃ₘ^∞⟮𝓘(ℝ, Fin 4 → ℝ), 𝓘(ℝ, ℝ × (Fin 3 → ℝ))⟯
      sqrtActuatorTarget α p₀ :=
  Diffeomorph.ofContDiffOn (sqrtActuatorDomain α p₀) (sqrtActuatorTarget α p₀)
    (fun x ↦ (x 0,
      ![x 1,
        T₁ * x 3 * Real.sqrt (x 1 - x 0 - α * p₀),
        T₁ * x 2 * Real.sqrt (x 1 - x 0 - α * p₀) + (1 / 2 : ℝ) * T₁ * (T₁ - T₀) * x 3 ^ 2]))
    (fun p ↦
      ![p.1, p.2 0,
        (p.2 2 - (1 / 2 : ℝ) * T₁ * (T₁ - T₀) *
            (p.2 1 / (T₁ * Real.sqrt (p.2 0 - p.1 - α * p₀))) ^ 2) /
          (T₁ * Real.sqrt (p.2 0 - p.1 - α * p₀)),
        p.2 1 / (T₁ * Real.sqrt (p.2 0 - p.1 - α * p₀))])
    (fun x hx ↦ by simpa using hx)
    (fun p hp ↦ by simpa using hp)
    (fun x hx ↦ by
      have hx' : 0 < x 1 - x 0 - α * p₀ := hx
      have hs : Real.sqrt (x 1 - x 0 - α * p₀) ≠ 0 := (Real.sqrt_pos.mpr hx').ne'
      ext i; fin_cases i
      · rfl
      · rfl
      · change (T₁ * x 2 * Real.sqrt (x 1 - x 0 - α * p₀) +
            (1 / 2 : ℝ) * T₁ * (T₁ - T₀) * x 3 ^ 2 -
          (1 / 2 : ℝ) * T₁ * (T₁ - T₀) *
            (T₁ * x 3 * Real.sqrt (x 1 - x 0 - α * p₀) /
              (T₁ * Real.sqrt (x 1 - x 0 - α * p₀))) ^ 2) /
          (T₁ * Real.sqrt (x 1 - x 0 - α * p₀)) = x 2
        have hx3 : T₁ * x 3 * Real.sqrt (x 1 - x 0 - α * p₀) /
            (T₁ * Real.sqrt (x 1 - x 0 - α * p₀)) = x 3 := by field_simp [hT₁, hs]
        rw [hx3]; field_simp [hT₁, hs]; ring
      · change T₁ * x 3 * Real.sqrt (x 1 - x 0 - α * p₀) /
            (T₁ * Real.sqrt (x 1 - x 0 - α * p₀)) = x 3
        field_simp [hT₁, hs])
    (fun p hp ↦ by
      have hp' : 0 < p.2 0 - p.1 - α * p₀ := mem_sqrtActuatorTarget_iff.mp hp
      have hs : Real.sqrt (p.2 0 - p.1 - α * p₀) ≠ 0 := (Real.sqrt_pos.mpr hp').ne'
      ext1
      · rfl
      · ext i; fin_cases i
        · rfl
        · change T₁ * (p.2 1 / (T₁ * Real.sqrt (p.2 0 - p.1 - α * p₀))) *
              Real.sqrt (p.2 0 - p.1 - α * p₀) = p.2 1
          field_simp [hT₁, hs]
        · change T₁ * ((p.2 2 - (1 / 2 : ℝ) * T₁ * (T₁ - T₀) *
              (p.2 1 / (T₁ * Real.sqrt (p.2 0 - p.1 - α * p₀))) ^ 2) /
              (T₁ * Real.sqrt (p.2 0 - p.1 - α * p₀))) *
              Real.sqrt (p.2 0 - p.1 - α * p₀) +
            (1 / 2 : ℝ) * T₁ * (T₁ - T₀) *
              (p.2 1 / (T₁ * Real.sqrt (p.2 0 - p.1 - α * p₀))) ^ 2 = p.2 2
          field_simp [hT₁, hs]; ring)
    (by
      have hΔ_cd : ContDiff ℝ ∞ (fun x : Fin 4 → ℝ ↦ x 1 - x 0 - α * p₀) :=
        ((contDiff_apply ℝ (fun _ : Fin 4 ↦ ℝ) 1).sub
          (contDiff_apply ℝ (fun _ : Fin 4 ↦ ℝ) 0)).sub contDiff_const
      have hsqrt_cd : ContDiffOn ℝ ∞ (fun x : Fin 4 → ℝ ↦ Real.sqrt (x 1 - x 0 - α * p₀))
          (sqrtActuatorDomain α p₀) := contDiffOn_sqrt_sub hΔ_cd fun _ hx ↦ hx
      refine ((contDiff_apply ℝ (fun _ : Fin 4 ↦ ℝ) 0).contDiffOn).prodMk ?_
      rw [contDiffOn_pi]
      intro i; fin_cases i
      · exact (contDiff_apply ℝ (fun _ : Fin 4 ↦ ℝ) 1).contDiffOn
      · exact ((contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin 4 ↦ ℝ) 3)).contDiffOn).mul
          hsqrt_cd
      · exact (((contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin 4 ↦ ℝ) 2)).contDiffOn).mul
          hsqrt_cd).add
          ((contDiff_const.mul ((contDiff_apply ℝ (fun _ : Fin 4 ↦ ℝ) 3).pow 2)).contDiffOn))
    (by
      have hΔ_cd : ContDiff ℝ ∞ (fun p : ℝ × (Fin 3 → ℝ) ↦ p.2 0 - p.1 - α * p₀) :=
        (((contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 0).comp contDiff_snd).sub contDiff_fst).sub
          contDiff_const
      have hden_cd : ContDiffOn ℝ ∞
          (fun p : ℝ × (Fin 3 → ℝ) ↦ T₁ * Real.sqrt (p.2 0 - p.1 - α * p₀))
          (sqrtActuatorTarget α p₀) :=
        contDiffOn_const.mul (contDiffOn_sqrt_sub hΔ_cd fun _ hp ↦ mem_sqrtActuatorTarget_iff.mp hp)
      have hden_ne : ∀ p ∈ (sqrtActuatorTarget α p₀ : Set (ℝ × (Fin 3 → ℝ))),
          T₁ * Real.sqrt (p.2 0 - p.1 - α * p₀) ≠ 0 := fun _ hp ↦
        mul_ne_zero hT₁ (Real.sqrt_pos.mpr (mem_sqrtActuatorTarget_iff.mp hp)).ne'
      have hx₃_cd : ContDiffOn ℝ ∞
          (fun p : ℝ × (Fin 3 → ℝ) ↦ p.2 1 / (T₁ * Real.sqrt (p.2 0 - p.1 - α * p₀)))
          (sqrtActuatorTarget α p₀) :=
        (((contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 1).comp contDiff_snd).contDiffOn).div hden_cd
          hden_ne
      have hx₂_cd : ContDiffOn ℝ ∞
          (fun p : ℝ × (Fin 3 → ℝ) ↦
            (p.2 2 - (1 / 2 : ℝ) * T₁ * (T₁ - T₀) *
              (p.2 1 / (T₁ * Real.sqrt (p.2 0 - p.1 - α * p₀))) ^ 2) /
              (T₁ * Real.sqrt (p.2 0 - p.1 - α * p₀)))
          (sqrtActuatorTarget α p₀) :=
        ((((contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 2).comp contDiff_snd).contDiffOn).sub
          (contDiffOn_const.mul (hx₃_cd.pow 2))).div hden_cd hden_ne
      rw [contDiffOn_pi]
      intro i; fin_cases i
      · exact contDiff_fst.contDiffOn
      · exact ((contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 0).comp contDiff_snd).contDiffOn
      · exact hx₂_cd
      · exact hx₃_cd)

@[simp, grind =]
theorem coe_sqrtActuatorNormalDiffeo_apply (α p₀ T₀ T₁ : ℝ) (hT₁ : T₁ ≠ 0)
    (x : sqrtActuatorDomain α p₀) :
    ((sqrtActuatorNormalDiffeo α p₀ T₀ T₁ hT₁ x : sqrtActuatorTarget α p₀) : ℝ × (Fin 3 → ℝ)) =
      (x.val 0,
        ![x.val 1,
          T₁ * x.val 3 * Real.sqrt (x.val 1 - x.val 0 - α * p₀),
          T₁ * x.val 2 * Real.sqrt (x.val 1 - x.val 0 - α * p₀) +
            (1 / 2 : ℝ) * T₁ * (T₁ - T₀) * x.val 3 ^ 2]) :=
  Diffeomorph.coe_ofContDiffOn_apply (sqrtActuatorDomain α p₀) (sqrtActuatorTarget α p₀)
    _ _ _ _ _ _ _ _ x

private lemma differentiableAt_proj_finFour (i : Fin 4) (x : Fin 4 → ℝ) :
    DifferentiableAt ℝ (fun y : Fin 4 → ℝ ↦ y i) x :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) i).differentiableAt

private lemma sqrtActuator_iteratedLieDeriv_one_eq
    (α p₀ T₀ T₁ Dv ωv : ℝ) (x : Fin 4 → ℝ) :
    iteratedLieDeriv (sqrtActuatorDrift α p₀ T₀ T₁ Dv ωv) 1 sqrtActuatorOutput x =
      T₁ * x 3 * Real.sqrt (x 1 - x 0 - α * p₀) := by
  rw [iteratedLieDeriv_one]
  change lieDeriv (sqrtActuatorDrift α p₀ T₀ T₁ Dv ωv) (fun y : Fin 4 → ℝ ↦ y 1) x = _
  rw [lieDeriv_apply, sqrtActuatorDrift_apply]; rfl

private lemma sqrtActuator_iteratedLieDeriv_one_fun (α p₀ T₀ T₁ Dv ωv : ℝ) :
    iteratedLieDeriv (sqrtActuatorDrift α p₀ T₀ T₁ Dv ωv) 1 sqrtActuatorOutput =
      fun y : Fin 4 → ℝ ↦ T₁ * y 3 * Real.sqrt (y 1 - y 0 - α * p₀) :=
  funext (sqrtActuator_iteratedLieDeriv_one_eq α p₀ T₀ T₁ Dv ωv)

private lemma sqrtActuator_lieDeriv_sqrt {α p₀ : ℝ} (V : (Fin 4 → ℝ) → (Fin 4 → ℝ))
    {x : Fin 4 → ℝ} (hx : x ∈ sqrtActuatorDomain α p₀) :
    DifferentiableAt ℝ (fun y : Fin 4 → ℝ ↦ Real.sqrt (y 1 - y 0 - α * p₀)) x ∧
      lieDeriv V (fun y : Fin 4 → ℝ ↦ Real.sqrt (y 1 - y 0 - α * p₀)) x =
        (V x 1 - V x 0) / (2 * Real.sqrt (x 1 - x 0 - α * p₀)) := by
  have h01 : DifferentiableAt ℝ (fun y : Fin 4 → ℝ ↦ y 1 - y 0) x :=
    (differentiableAt_proj_finFour 1 x).sub (differentiableAt_proj_finFour 0 x)
  have hΔ : DifferentiableAt ℝ (fun y : Fin 4 → ℝ ↦ y 1 - y 0 - α * p₀) x :=
    h01.sub (differentiableAt_const (α * p₀))
  have hne : x 1 - x 0 - α * p₀ ≠ 0 := hx.ne'
  refine ⟨hΔ.sqrt hne, ?_⟩
  rw [lieDeriv_fun_sqrt hΔ hne, lieDeriv_fun_sub h01 (differentiableAt_const _),
    lieDeriv_fun_sub (differentiableAt_proj_finFour 1 x) (differentiableAt_proj_finFour 0 x),
    lieDeriv_apply, lieDeriv_apply, lieDeriv_fun_const, sub_zero]

private lemma sqrtActuator_lieDeriv_g_one_eq_zero
    {α p₀ T₀ T₁ Dv ωv Kv : ℝ} {x : Fin 4 → ℝ} (hx : x ∈ sqrtActuatorDomain α p₀) :
    lieDeriv (sqrtActuatorInput Kv ωv)
      (iteratedLieDeriv (sqrtActuatorDrift α p₀ T₀ T₁ Dv ωv) 1 sqrtActuatorOutput) x = 0 := by
  rw [sqrtActuator_iteratedLieDeriv_one_fun]
  obtain ⟨hsqrt, hLsqrt⟩ := sqrtActuator_lieDeriv_sqrt (sqrtActuatorInput Kv ωv) hx
  rw [lieDeriv_fun_mul ((differentiableAt_proj_finFour 3 x).const_mul T₁) hsqrt,
    lieDeriv_fun_const_mul, lieDeriv_apply, hLsqrt]
  simp [sqrtActuatorInput_apply]

private lemma sqrtActuator_iteratedLieDeriv_two_eq
    {α p₀ T₀ T₁ Dv ωv : ℝ} {x : Fin 4 → ℝ} (hx : x ∈ sqrtActuatorDomain α p₀) :
    iteratedLieDeriv (sqrtActuatorDrift α p₀ T₀ T₁ Dv ωv) 2 sqrtActuatorOutput x =
      T₁ * x 2 * Real.sqrt (x 1 - x 0 - α * p₀) + (1 / 2 : ℝ) * T₁ * (T₁ - T₀) * x 3 ^ 2 := by
  rw [iteratedLieDeriv_succ, sqrtActuator_iteratedLieDeriv_one_fun]
  obtain ⟨hsqrt, hLsqrt⟩ :=
    sqrtActuator_lieDeriv_sqrt (sqrtActuatorDrift α p₀ T₀ T₁ Dv ωv) hx
  rw [lieDeriv_fun_mul ((differentiableAt_proj_finFour 3 x).const_mul T₁) hsqrt,
    lieDeriv_fun_const_mul, lieDeriv_apply, hLsqrt, sqrtActuatorDrift_apply]
  have hs : Real.sqrt (x 1 - x 0 - α * p₀) ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
  dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  field_simp [hs]

private lemma sqrtActuator_decoupling_eq
    {α p₀ T₀ T₁ Dv ωv Kv : ℝ} {x : Fin 4 → ℝ} (hx : x ∈ sqrtActuatorDomain α p₀) :
    lieDeriv (sqrtActuatorInput Kv ωv)
      (iteratedLieDeriv (sqrtActuatorDrift α p₀ T₀ T₁ Dv ωv) 2 sqrtActuatorOutput) x =
      T₁ * ωv ^ 2 * Kv * Real.sqrt (x 1 - x 0 - α * p₀) := by
  have hev : iteratedLieDeriv (sqrtActuatorDrift α p₀ T₀ T₁ Dv ωv) 2 sqrtActuatorOutput =ᶠ[𝓝 x]
      fun y : Fin 4 → ℝ ↦
        T₁ * y 2 * Real.sqrt (y 1 - y 0 - α * p₀) + (1 / 2 : ℝ) * T₁ * (T₁ - T₀) * y 3 ^ 2 :=
    Filter.eventuallyEq_of_mem ((sqrtActuatorDomain α p₀).isOpen.mem_nhds hx) fun _ hy ↦
      sqrtActuator_iteratedLieDeriv_two_eq hy
  rw [lieDeriv_def, hev.fderiv_eq, ← lieDeriv_def]
  obtain ⟨hsqrt, hLsqrt⟩ := sqrtActuator_lieDeriv_sqrt (sqrtActuatorInput Kv ωv) hx
  have h1 : DifferentiableAt ℝ (fun y : Fin 4 → ℝ ↦ T₁ * y 2 * Real.sqrt (y 1 - y 0 - α * p₀)) x :=
    ((differentiableAt_proj_finFour 2 x).const_mul T₁).mul hsqrt
  have h2 : DifferentiableAt ℝ (fun y : Fin 4 → ℝ ↦ (1 / 2 : ℝ) * T₁ * (T₁ - T₀) * y 3 ^ 2) x :=
    ((differentiableAt_proj_finFour 3 x).pow 2).const_mul _
  rw [lieDeriv_fun_add h1 h2,
    lieDeriv_fun_mul ((differentiableAt_proj_finFour 2 x).const_mul T₁) hsqrt,
    lieDeriv_fun_const_mul, lieDeriv_apply, hLsqrt, lieDeriv_fun_const_mul,
    lieDeriv_pow 2 (differentiableAt_proj_finFour 3 x), lieDeriv_apply]
  simp only [Fin.isValue, sqrtActuatorInput_apply, Nat.succ_eq_add_one, Nat.reduceAdd,
    Matrix.cons_val, Matrix.cons_val_one, Matrix.cons_val_zero, sub_self, zero_div, mul_zero,
    add_zero, one_div, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  ring

/-- Alignment of `Dynamics.sqrtActuatorNormalDiffeo` with
`(sqrtActuatorInternal, normalOutputCoord)`. -/
theorem sqrtActuatorNormalDiffeo_eq_normalOutputCoord
    {α p₀ T₀ T₁ Dv ωv : ℝ} (hT₁ : T₁ ≠ 0) {x : Fin 4 → ℝ} (hx : x ∈ sqrtActuatorDomain α p₀) :
    ((sqrtActuatorNormalDiffeo α p₀ T₀ T₁ hT₁ ⟨x, hx⟩ : sqrtActuatorTarget α p₀) :
        ℝ × (Fin 3 → ℝ)) =
      (sqrtActuatorInternal x,
        normalOutputCoord (sqrtActuatorDrift α p₀ T₀ T₁ Dv ωv) sqrtActuatorOutput 3 x) := by
  rw [coe_sqrtActuatorNormalDiffeo_apply]
  ext1
  · rfl
  · ext i; fin_cases i
    · rfl
    · exact (sqrtActuator_iteratedLieDeriv_one_eq α p₀ T₀ T₁ Dv ωv x).symm
    · exact (sqrtActuator_iteratedLieDeriv_two_eq hx).symm

/-- **Relative degree 3 of the 4D square-root actuator witness**: whenever `T₁ ≠ 0`, `Kv ≠ 0`, and
`ωv ≠ 0`, `(sqrtActuatorDrift, sqrtActuatorInput, sqrtActuatorOutput)` has nonlinear relative degree
`3` on `sqrtActuatorDomain α p₀` with decoupling coefficient
`T₁ * ωv ^ 2 * Kv * Real.sqrt (x 1 - x 0 - α * p₀)`. -/
theorem sqrtActuator_relDegThree {α p₀ T₀ T₁ Dv ωv Kv : ℝ}
    (hT₁ : T₁ ≠ 0) (hKv : Kv ≠ 0) (hωv : ωv ≠ 0) :
    HasNonlinearRelativeDegreeOn
      (sqrtActuatorDrift α p₀ T₀ T₁ Dv ωv)
      (sqrtActuatorInput Kv ωv)
      sqrtActuatorOutput
      (sqrtActuatorDomain α p₀) 3 ∧
    ∀ x ∈ sqrtActuatorDomain α p₀,
      lieDeriv (sqrtActuatorInput Kv ωv)
        (iteratedLieDeriv (sqrtActuatorDrift α p₀ T₀ T₁ Dv ωv) 2 sqrtActuatorOutput) x =
        T₁ * ωv ^ 2 * Kv * Real.sqrt (x 1 - x 0 - α * p₀) := by
  refine ⟨⟨by norm_num, fun k hk x hx ↦ ?_, fun x hx ↦ ?_⟩, fun x hx ↦
    sqrtActuator_decoupling_eq hx⟩
  · have hk' : k = 0 ∨ k = 1 := by omega
    rcases hk' with rfl | rfl
    · rw [iteratedLieDeriv_zero]
      change lieDeriv (sqrtActuatorInput Kv ωv) (fun y : Fin 4 → ℝ ↦ y 1) x = 0
      rw [lieDeriv_apply, sqrtActuatorInput_apply]; rfl
    · exact sqrtActuator_lieDeriv_g_one_eq_zero hx
  · rw [show 3 - 1 = 2 by rfl, sqrtActuator_decoupling_eq hx]
    have hsq : Real.sqrt (x 1 - x 0 - α * p₀) ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hT₁ (pow_ne_zero 2 hωv)) hKv) hsq

/-- **Internal dynamics and zero-dynamics constancy of the 4D square-root actuator witness**:
1. `lieDeriv (sqrtActuatorInput Kv ωv) sqrtActuatorInternal x = 0` everywhere.
2. `lieDeriv (sqrtActuatorDrift α p₀ T₀ T₁ Dv ωv) sqrtActuatorInternal x = (T₀ / T₁) * z₁`.
3. Under `sqrtActuatorNormalDiffeo`, trajectories in `sqrtActuatorDomain α p₀` solve the actuator
   ODE if and only if `(η, z)` solves the Byrnes–Isidori normal form with `η' = (T₀ / T₁) * z₁`.
4. Whenever `z = 0` on an open preconnected interval `I`, `η(t) = x₀(t)` is constant on `I`. -/
theorem sqrtActuator_internalDynamics {α p₀ T₀ T₁ Dv ωv Kv : ℝ}
    (hT₁ : T₁ ≠ 0) (hKv : Kv ≠ 0) (hωv : ωv ≠ 0) :
    (∀ x : Fin 4 → ℝ, lieDeriv (sqrtActuatorInput Kv ωv) sqrtActuatorInternal x = 0) ∧
    (∀ x : Fin 4 → ℝ,
      lieDeriv (sqrtActuatorDrift α p₀ T₀ T₁ Dv ωv) sqrtActuatorInternal x =
        (T₀ / T₁) * normalOutputCoord (sqrtActuatorDrift α p₀ T₀ T₁ Dv ωv)
          sqrtActuatorOutput 3 x 1) ∧
    (∀ {s : Set ℝ} {t u : ℝ} (_ : s ∈ 𝓝 t) {x : ℝ → Fin 4 → ℝ}
      (_ : ∀ τ ∈ s, x τ ∈ sqrtActuatorDomain α p₀),
      HasDerivAt x (sqrtActuatorDrift α p₀ T₀ T₁ Dv ωv (x t) +
          u • sqrtActuatorInput Kv ωv (x t)) t ↔
        HasDerivAt (fun τ ↦ sqrtActuatorInternal (x τ))
          ((T₀ / T₁) * normalOutputCoord (sqrtActuatorDrift α p₀ T₀ T₁ Dv ωv)
            sqrtActuatorOutput 3 (x t) 1) t ∧
        HasDerivAt (fun τ ↦ normalOutputCoord (sqrtActuatorDrift α p₀ T₀ T₁ Dv ωv)
            sqrtActuatorOutput 3 (x τ))
          (Matrix.brunovskyA 3 *ᵥ normalOutputCoord (sqrtActuatorDrift α p₀ T₀ T₁ Dv ωv)
              sqrtActuatorOutput 3 (x t) +
            (iteratedLieDeriv (sqrtActuatorDrift α p₀ T₀ T₁ Dv ωv) 3 sqrtActuatorOutput (x t) +
              u * (T₁ * ωv ^ 2 * Kv * Real.sqrt (x t 1 - x t 0 - α * p₀))) •
              Matrix.brunovskyB 3) t) ∧
    (∀ {I : Set ℝ} (_ : IsOpen I) (_ : IsPreconnected I) {x : ℝ → Fin 4 → ℝ} {u : ℝ → ℝ},
      (∀ t ∈ I, x t ∈ sqrtActuatorDomain α p₀) →
      (∀ t ∈ I, normalOutputCoord (sqrtActuatorDrift α p₀ T₀ T₁ Dv ωv)
        sqrtActuatorOutput 3 (x t) = 0) →
      (∀ t ∈ I, HasDerivAt x (sqrtActuatorDrift α p₀ T₀ T₁ Dv ωv (x t) +
        u t • sqrtActuatorInput Kv ωv (x t)) t) →
      ∀ {t₁ t₂ : ℝ}, t₁ ∈ I → t₂ ∈ I →
        sqrtActuatorInternal (x t₁) = sqrtActuatorInternal (x t₂)) := by
  have hgT : ∀ x : Fin 4 → ℝ, lieDeriv (sqrtActuatorInput Kv ωv) sqrtActuatorInternal x = 0 :=
    fun x ↦ by
      change lieDeriv (sqrtActuatorInput Kv ωv) (fun y : Fin 4 → ℝ ↦ y 0) x = 0
      rw [lieDeriv_apply, sqrtActuatorInput_apply]; rfl
  have hfT : ∀ x : Fin 4 → ℝ,
      lieDeriv (sqrtActuatorDrift α p₀ T₀ T₁ Dv ωv) sqrtActuatorInternal x =
        (T₀ / T₁) * normalOutputCoord (sqrtActuatorDrift α p₀ T₀ T₁ Dv ωv)
          sqrtActuatorOutput 3 x 1 := fun x ↦ by
    change lieDeriv (sqrtActuatorDrift α p₀ T₀ T₁ Dv ωv) (fun y : Fin 4 → ℝ ↦ y 0) x = _
    rw [lieDeriv_apply, sqrtActuatorDrift_apply, normalOutputCoord_def]
    simp only [Fin.val_one]
    rw [sqrtActuator_iteratedLieDeriv_one_eq]
    dsimp only [Matrix.cons_val_zero]
    field_simp [hT₁]
  obtain ⟨hrel, hdec⟩ := sqrtActuator_relDegThree (α := α) (p₀ := p₀) (T₀ := T₀)
    (Dv := Dv) hT₁ hKv hωv
  refine ⟨hgT, hfT, ?_, ?_⟩
  · intro s t u hs x hxU
    have ht : t ∈ s := mem_of_mem_nhds hs
    have hiff := hasDerivAt_iff_normalForm_diffeomorph (n := ∞) (by simp)
      (sqrtActuatorNormalDiffeo α p₀ T₀ T₁ hT₁) hrel
      (fun y hy ↦ sqrtActuatorNormalDiffeo_eq_normalOutputCoord hT₁ hy)
      (u := u) hs hxU (fun τ _ ↦ rfl)
    rw [hfT (x t), hgT (x t), smul_zero, add_zero,
      show 3 - 1 = 2 by rfl, hdec (x t) (hxU t ht)] at hiff
    exact hiff
  · intro I hI hIc x u hxU hz0 hx_deriv t₁ t₂ ht₁ ht₂
    refine isConst_of_zeroDynamics (η := fun τ ↦ sqrtActuatorInternal (x τ)) (u := u) hI hIc hxU
      (fun _ _ ↦ rfl) hz0 (fun y _ ↦ hgT y)
      (fun y _ hy0 ↦ by rw [hfT y, hy0, Pi.zero_apply, mul_zero]) ?_ ht₁ ht₂
    intro t ht
    exact (hasDerivAt_normalForm_of_diffeomorph (n := ∞) (by simp)
      (sqrtActuatorNormalDiffeo α p₀ T₀ T₁ hT₁) hrel
      (fun y hy ↦ sqrtActuatorNormalDiffeo_eq_normalOutputCoord hT₁ hy)
      (hxU t ht) (hx_deriv t ht)).1

/-- **Concrete numerical witness for the 4D square-root actuator system**: taking parameters
`α = 1, p₀ = 1, T₀ = 1, T₁ = 2, Dv = 1, ωv = 1, Kv = 1`:
1. Relative degree `3` holds on `sqrtActuatorDomain 1 1`.
2. Along the moving non-equilibrium trajectory `x_mov t = ![(t + 2) ^ 2 / 4, (t + 2) ^ 2 / 2 + 1,
   0, 1]` on `Set.Ioi (-2)` with `u ≡ 1`, every point stays in `sqrtActuatorDomain 1 1`, solves the
   actuator ODE, and has nonvanishing decoupling `t + 2 > 0`.
3. The constant equilibrium trajectory `x_zd t = ![-5, 0, 0, 0]` stays in `sqrtActuatorDomain 1 1`,
   zeros `normalOutputCoord`, solves the `u ≡ 0` ODE globally on `ℝ`, and preserves
   `sqrtActuatorInternal (x_zd t) = -5`. -/
theorem sqrtActuator_concrete_witness :
    let f := sqrtActuatorDrift 1 1 1 2 1 1
    let g := sqrtActuatorInput 1 1
    let h := sqrtActuatorOutput
    let U := sqrtActuatorDomain 1 1
    let x_mov : ℝ → Fin 4 → ℝ := fun t ↦ ![(t + 2) ^ 2 / 4, (t + 2) ^ 2 / 2 + 1, 0, 1]
    let x_zd : ℝ → Fin 4 → ℝ := fun _ ↦ ![-5, 0, 0, 0]
    HasNonlinearRelativeDegreeOn f g h U 3 ∧
      (∀ t ∈ Set.Ioi (-2 : ℝ),
        x_mov t ∈ U ∧
        HasDerivAt x_mov (f (x_mov t) + (1 : ℝ) • g (x_mov t)) t ∧
        lieDeriv g (iteratedLieDeriv f 2 h) (x_mov t) = t + 2 ∧
        lieDeriv g (iteratedLieDeriv f 2 h) (x_mov t) ≠ 0) ∧
      (∀ t : ℝ,
        x_zd t ∈ U ∧
        normalOutputCoord f h 3 (x_zd t) = 0 ∧
        HasDerivAt x_zd (f (x_zd t) + (0 : ℝ) • g (x_zd t)) t ∧
        sqrtActuatorInternal (x_zd t) = -5) := by
  dsimp only
  obtain ⟨hrel, hdec⟩ := sqrtActuator_relDegThree (α := 1) (p₀ := 1) (T₀ := 1) (T₁ := 2)
    (Dv := 1) (ωv := 1) (Kv := 1) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨hrel, fun t ht ↦ ?_, fun t ↦ ?_⟩
  · have ht2 : 0 < t + 2 := by linarith [Set.mem_Ioi.mp ht]
    have hΔ_eq : (t + 2) ^ 2 / 2 + 1 - (t + 2) ^ 2 / 4 - 1 * 1 = ((t + 2) / 2) ^ 2 := by ring
    have hmem : ![(t + 2) ^ 2 / 4, (t + 2) ^ 2 / 2 + 1, 0, 1] ∈ sqrtActuatorDomain 1 1 := by
      rw [mem_sqrtActuatorDomain_iff]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hΔ_eq]
      positivity
    have hsqrt_eq : Real.sqrt (((t + 2) / 2) ^ 2) = (t + 2) / 2 := Real.sqrt_sq (by linarith)
    have hderiv : HasDerivAt (fun s : ℝ ↦ ![(s + 2) ^ 2 / 4, (s + 2) ^ 2 / 2 + 1, 0, 1])
        (sqrtActuatorDrift 1 1 1 2 1 1 ![(t + 2) ^ 2 / 4, (t + 2) ^ 2 / 2 + 1, 0, 1] +
          (1 : ℝ) • sqrtActuatorInput 1 1 ![(t + 2) ^ 2 / 4, (t + 2) ^ 2 / 2 + 1, 0, 1]) t := by
      have hd0 : HasDerivAt (fun s : ℝ ↦ (s + 2) ^ 2 / 4) ((t + 2) / 2) t := by
        have h := (((hasDerivAt_id t).add_const 2).pow 2).div_const 4
        exact h.congr_deriv (by simp; ring)
      have hd1 : HasDerivAt (fun s : ℝ ↦ (s + 2) ^ 2 / 2 + 1) (t + 2) t := by
        have h := ((((hasDerivAt_id t).add_const 2).pow 2).div_const 2).add_const 1
        exact h.congr_deriv (by simp)
      have hpi : HasDerivAt (fun s : ℝ ↦ ![(s + 2) ^ 2 / 4, (s + 2) ^ 2 / 2 + 1, 0, 1])
          ![(t + 2) / 2, t + 2, 0, 0] t := by
        rw [hasDerivAt_pi]
        intro i; fin_cases i
        · exact hd0
        · exact hd1
        · exact hasDerivAt_const t (0 : ℝ)
        · exact hasDerivAt_const t (1 : ℝ)
      refine hpi.congr_deriv ?_
      rw [sqrtActuatorDrift_apply, sqrtActuatorInput_apply]
      ext i; fin_cases i
      · change (t + 2) / 2 =
          1 * 1 * Real.sqrt ((t + 2) ^ 2 / 2 + 1 - (t + 2) ^ 2 / 4 - 1 * 1) + 1 * 0
        rw [hΔ_eq, hsqrt_eq]; ring
      · change t + 2 =
          2 * 1 * Real.sqrt ((t + 2) ^ 2 / 2 + 1 - (t + 2) ^ 2 / 4 - 1 * 1) + 1 * 0
        rw [hΔ_eq, hsqrt_eq]; ring
      · change (0 : ℝ) = (-2 * 1 * 1 * 0 - 1 ^ 2 * 1) + 1 * (1 ^ 2 * 1)
        norm_num
      · change (0 : ℝ) = 0 + 1 * 0
        norm_num
    have hdec_t : lieDeriv (sqrtActuatorInput 1 1)
        (iteratedLieDeriv (sqrtActuatorDrift 1 1 1 2 1 1) 2 sqrtActuatorOutput)
        ![(t + 2) ^ 2 / 4, (t + 2) ^ 2 / 2 + 1, 0, 1] = t + 2 := by
      rw [hdec _ hmem]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hΔ_eq, hsqrt_eq]
      ring
    exact ⟨hmem, hderiv, hdec_t, by rw [hdec_t]; exact ht2.ne'⟩
  · have hmem : (![-5, 0, 0, 0] : Fin 4 → ℝ) ∈ sqrtActuatorDomain 1 1 := by
      rw [mem_sqrtActuatorDomain_iff]; norm_num
    have hz : normalOutputCoord (sqrtActuatorDrift 1 1 1 2 1 1) sqrtActuatorOutput 3
        ![-5, 0, 0, 0] = 0 := by
      ext i; fin_cases i
      · rfl
      · rw [normalOutputCoord_mk, sqrtActuator_iteratedLieDeriv_one_eq]; simp
      · rw [normalOutputCoord_mk, sqrtActuator_iteratedLieDeriv_two_eq hmem]; simp
    have hderiv : HasDerivAt (fun _ : ℝ ↦ (![-5, 0, 0, 0] : Fin 4 → ℝ))
        (sqrtActuatorDrift 1 1 1 2 1 1 ![-5, 0, 0, 0] +
          (0 : ℝ) • sqrtActuatorInput 1 1 ![-5, 0, 0, 0]) t := by
      refine (hasDerivAt_const t (![-5, 0, 0, 0] : Fin 4 → ℝ)).congr_deriv ?_
      ext i; fin_cases i <;> simp [sqrtActuatorDrift_apply, sqrtActuatorInput_apply]
    exact ⟨hmem, hz, hderiv, rfl⟩

end SqrtActuatorWitness

end Dynamics
