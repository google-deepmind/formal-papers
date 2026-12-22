module

public import PaperLib.Dynamics.Hamiltonian.SymplecticHenon.HenonLayer

import PaperLib.Analysis.Approximation.ShallowNetwork.PolynomialSynthesis
import PaperLib.Dynamics.Hamiltonian.SymplecticHenon.RidgeFlow
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.ODE.Gronwall
import TauCeti.Analysis.Calculus.ParametricFDeriv
import TauCeti.Dynamics.Flow.TimeDependent
import TauCeti.Dynamics.Flow.Variational
import TauCeti.Geometry.Symplectic.Duality
import TauCeti.RingTheory.MvPolynomial.Polarization

/-!
# Lie–Trotter Hénon Approximation of Compactly Supported Hamiltonian Flows

Global smooth symplectic evolution for spatially compactly supported time-dependent Hamiltonians on
`[0, 1]` and uniform approximation of shifted time-`1` compactly supported Hamiltonian flows on
closed balls by finite compositions of compactly supported smooth four-fold Hénon layers via
time-freezing, multivariate `C¹` polynomial approximation, ridge polarization, and Lie–Trotter
splitting.

## Main declarations

- `Dynamics.exists_compactSupport_hamiltonianEvolution`: existence of global smooth symplectic
  evolutions for time-dependent Hamiltonians spatially supported in a ball on `[0, 1]`.
- `Dynamics.exists_henonComp_approx_compactSupport_hamiltonianFlow`: uniform approximation of
  `z ↦ ψ 1 z + c` on `Metric.closedBall 0 R` by compositions of compactly supported smooth
  four-fold Hénon layers.

## References

* Yongsheng Chen, Wei Guo, Qi Tang, Xinghui Zhong, *Reduced-order modeling of Hamiltonian
  dynamics based on symplectic neural networks*, arXiv:2508.11911 (2025) (source licensed under
  CC BY 4.0).
-/

public section

namespace Dynamics

open Filter Function InnerProductSpace Matrix Metric Set
open scoped ContDiff Gradient NNReal RealInnerProductSpace Topology


/-! ### Compactly supported Hamiltonian evolutions and Lie–Trotter Hénon approximation -/

section CompactSupportFlowApprox

variable {n : ℕ}

private noncomputable def spacetimeCutoffHamiltonian {R_H : ℝ} (hRH : 0 < R_H)
    (H : ℝ → EuclideanSpace ℝ (Fin n ⊕ Fin n) → ℝ) (t : ℝ)
    (z : EuclideanSpace ℝ (Fin n ⊕ Fin n)) : ℝ :=
  let χt : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  let χz : ContDiffBump (0 : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :=
    ⟨R_H, R_H + 1, hRH, lt_add_one R_H⟩
  (χt t * χz z) * H t z

private lemma contDiff_uncurry_spacetimeCutoffHamiltonian {R_H : ℝ} (hRH : 0 < R_H)
    {H : ℝ → EuclideanSpace ℝ (Fin n ⊕ Fin n) → ℝ} (hH : ContDiff ℝ ∞ (Function.uncurry H)) :
    ContDiff ℝ ∞ (Function.uncurry (spacetimeCutoffHamiltonian hRH H)) := by
  let χt : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  let χz : ContDiffBump (0 : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :=
    ⟨R_H, R_H + 1, hRH, lt_add_one R_H⟩
  exact ((χt.contDiff.comp contDiff_fst).mul (χz.contDiff.comp contDiff_snd)).mul hH

private lemma hasCompactSupport_uncurry_spacetimeCutoffHamiltonian {R_H : ℝ} (hRH : 0 < R_H)
    (H : ℝ → EuclideanSpace ℝ (Fin n ⊕ Fin n) → ℝ) :
    HasCompactSupport (Function.uncurry (spacetimeCutoffHamiltonian hRH H)) := by
  let χt : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  let χz : ContDiffBump (0 : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :=
    ⟨R_H, R_H + 1, hRH, lt_add_one R_H⟩
  refine (HasCompactSupport.of_support_subset_isCompact
    (f := fun p : ℝ × EuclideanSpace ℝ (Fin n ⊕ Fin n) ↦ χt p.1 * χz p.2)
    (χt.hasCompactSupport.prod χz.hasCompactSupport) fun p hp ↦
      ⟨subset_tsupport _ (left_ne_zero_of_mul hp),
        subset_tsupport _ (right_ne_zero_of_mul hp)⟩).mul_right

private lemma spacetimeCutoffHamiltonian_eq_on_Icc {R_H : ℝ} (hRH : 0 < R_H)
    {H : ℝ → EuclideanSpace ℝ (Fin n ⊕ Fin n) → ℝ}
    (hsupp : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ z, R_H ≤ ‖z‖ → H t z = 0)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    spacetimeCutoffHamiltonian hRH H t = H t := by
  let χt : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  let χz : ContDiffBump (0 : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :=
    ⟨R_H, R_H + 1, hRH, lt_add_one R_H⟩
  have hχt : χt t = 1 := χt.one_of_mem_closedBall <| by
    rw [mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]; exact ht.2
  ext z; change (χt t * χz z) * H t z = H t z; rw [hχt, one_mul]
  by_cases hz : ‖z‖ ≤ R_H
  · rw [χz.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr hz), one_mul]
  · push Not at hz; rw [hsupp t ht z hz.le, mul_zero]

private lemma apply_fderiv_timeDependentFlow_hamiltonianVectorField
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (ω₀ : TauCeti.SymplecticForm V) {H : ℝ → V → ℝ} {K : ℝ≥0}
    (hv : LipschitzWith K
      (TauCeti.timeDependentSuspension (fun t y ↦ ω₀.hamiltonianVectorField (H t) y)))
    (hV : ContDiff ℝ 1 (fun p : ℝ × V ↦ ω₀.hamiltonianVectorField (H p.1) p.2))
    (hH2 : ∀ t, ContDiff ℝ 2 (H t)) (s t : ℝ) (z u v : V) :
    ω₀ (fderiv ℝ (TauCeti.timeDependentFlow
          (fun r y ↦ ω₀.hamiltonianVectorField (H r) y) hv s t) z u)
      (fderiv ℝ (TauCeti.timeDependentFlow
          (fun r y ↦ ω₀.hamiltonianVectorField (H r) y) hv s t) z v) =
      ω₀ u v := by
  let X := fun r y ↦ ω₀.hamiltonianVectorField (H r) y
  let g : ℝ → ℝ := fun r ↦
    ω₀ (fderiv ℝ (TauCeti.timeDependentFlow X hv s r) z u)
      (fderiv ℝ (TauCeti.timeDependentFlow X hv s r) z v)
  have hg_deriv : ∀ r : ℝ, HasDerivAt g 0 r := fun r ↦ by
    have hD := TauCeti.hasDerivAt_fderiv_timeDependentFlow hv hV s r z
    have hu : HasDerivAt (fun τ ↦ fderiv ℝ (TauCeti.timeDependentFlow X hv s τ) z u)
        (fderiv ℝ (X r) (TauCeti.timeDependentFlow X hv s r z)
          (fderiv ℝ (TauCeti.timeDependentFlow X hv s r) z u)) r :=
      (hD.clm_apply (hasDerivAt_const r u)).congr_deriv (by simp [X])
    have hv' : HasDerivAt (fun τ ↦ fderiv ℝ (TauCeti.timeDependentFlow X hv s τ) z v)
        (fderiv ℝ (X r) (TauCeti.timeDependentFlow X hv s r z)
          (fderiv ℝ (TauCeti.timeDependentFlow X hv s r) z v)) r :=
      (hD.clm_apply (hasDerivAt_const r v)).congr_deriv (by simp [X])
    exact (ω₀.hasDerivAt_apply_comp hu hv').congr_deriv
      (ω₀.apply_fderiv_hamiltonianVectorField_add (hH2 r).contDiffAt _ _)
  have hconst : g t = g s :=
    is_const_of_deriv_eq_zero (fun r ↦ (hg_deriv r).differentiableAt) (fun r ↦ (hg_deriv r).deriv)
      t s
  have hself : TauCeti.timeDependentFlow X hv s s = id :=
    funext (TauCeti.timeDependentFlow_self X hv s)
  simpa [g, hself] using hconst

private lemma exists_lipschitz_and_bound_cutoffHamiltonian {R_H : ℝ} (hRH : 0 < R_H)
    {H : ℝ → EuclideanSpace ℝ (Fin n ⊕ Fin n) → ℝ} (hH : ContDiff ℝ ∞ (Function.uncurry H)) :
    ∃ (K : ℝ≥0) (M : ℝ), 0 ≤ M ∧
      LipschitzWith K (TauCeti.timeDependentSuspension
        (fun t z ↦ (canonicalSymplecticForm n).hamiltonianVectorField
          (spacetimeCutoffHamiltonian hRH H t) z)) ∧
      (∀ t, LipschitzWith K ((canonicalSymplecticForm n).hamiltonianVectorField
        (spacetimeCutoffHamiltonian hRH H t))) ∧
      (∀ t z, ‖(canonicalSymplecticForm n).hamiltonianVectorField
        (spacetimeCutoffHamiltonian hRH H t) z‖ ≤ M) ∧
      ContDiff ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin n ⊕ Fin n) ↦
        (canonicalSymplecticForm n).hamiltonianVectorField
          (spacetimeCutoffHamiltonian hRH H p.1) p.2) := by
  set Hc := spacetimeCutoffHamiltonian hRH H
  have hHc_cd := contDiff_uncurry_spacetimeCutoffHamiltonian hRH hH
  have hHc_cpt := hasCompactSupport_uncurry_spacetimeCutoffHamiltonian hRH H
  let V : ℝ × EuclideanSpace ℝ (Fin n ⊕ Fin n) → EuclideanSpace ℝ (Fin n ⊕ Fin n) :=
    fun p ↦ (canonicalSymplecticForm n).hamiltonianVectorField (Hc p.1) p.2
  have hV_eq : V = fun p ↦ (canonicalSymplecticForm n).toBilinForm.toContinuousBilinearMap.inverse
      ((fderiv ℝ (Function.uncurry Hc) p).comp (ContinuousLinearMap.inr ℝ ℝ _)) := by
    funext ⟨t, x⟩
    rw [show V (t, x) = (canonicalSymplecticForm n).hamiltonianVectorField (Hc t) x from rfl,
      (canonicalSymplecticForm n).hamiltonianVectorField_def]
    exact congrArg _
      ((fderiv_timeSlice (hHc_cd.differentiable (by decide) (t, x))).trans
        (spatialFDeriv_def _ _ _))
  have hV_cd : ContDiff ℝ ∞ V := by
    rw [hV_eq]
    exact (canonicalSymplecticForm n).toBilinForm.toContinuousBilinearMap.inverse.contDiff.comp
      ((hHc_cd.fderiv_right (m := ∞) le_rfl).clm_comp contDiff_const)
  have hV_cpt : HasCompactSupport V :=
    HasCompactSupport.of_support_subset_isCompact hHc_cpt fun ⟨t, x⟩ hp ↦
      by_contra fun hnot ↦ hp <|
        (canonicalSymplecticForm n).hamiltonianVectorField_eq_zero_of_notMem_tsupport_uncurry hnot
  obtain ⟨K, hK⟩ := (hV_cd.of_le (m := 1) (by decide)).lipschitzWith_of_hasCompactSupport hV_cpt
    one_ne_zero
  obtain ⟨B, hB⟩ := hV_cd.continuous.bounded_above_of_compact_support hV_cpt
  have hSusp : LipschitzWith K (TauCeti.timeDependentSuspension
      (fun t z ↦ (canonicalSymplecticForm n).hamiltonianVectorField (Hc t) z)) :=
    TauCeti.lipschitzWith_timeDependentSuspension hK
  exact ⟨K, max 0 B, le_max_left 0 B, hSusp,
    TauCeti.lipschitzWith_of_lipschitzWith_timeDependentSuspension _ hSusp,
    fun t z ↦ (hB (t, z)).trans (le_max_right 0 B), hV_cd⟩

/-- **Existence of global smooth symplectic evolutions for compactly supported Hamiltonians**:
for any smooth time-dependent Hamiltonian `H : ℝ → EuclideanSpace ℝ (Fin n ⊕ Fin n) → ℝ` whose
spatial support on `t ∈ [0, 1]` is contained in `Metric.ball 0 R_H` (`0 < R_H`), there exists a
global family `ψ` starting at the identity at `t = 0`, solving Hamilton's ODE on `[0, 1]`, and
acting by smooth bijective symplectic maps for every `t ∈ [0, 1]`. -/
theorem exists_compactSupport_hamiltonianEvolution
    {H : ℝ → EuclideanSpace ℝ (Fin n ⊕ Fin n) → ℝ} {R_H : ℝ} (hRH : 0 < R_H)
    (hH : ContDiff ℝ ∞ (Function.uncurry H))
    (hsupp : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ z, R_H ≤ ‖z‖ → H t z = 0) :
    ∃ ψ : ℝ → EuclideanSpace ℝ (Fin n ⊕ Fin n) → EuclideanSpace ℝ (Fin n ⊕ Fin n),
      (∀ z, ψ 0 z = z) ∧
        (∀ z, ∀ t ∈ Set.Icc (0 : ℝ) 1,
          HasDerivAt (fun s ↦ ψ s z)
            ((canonicalSymplecticForm n).hamiltonianVectorField (H t) (ψ t z)) t) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1,
          IsSymplecticMap (ψ t) ∧ Function.Bijective (ψ t) ∧ ContDiff ℝ ∞ (ψ t)) := by
  let Hc := spacetimeCutoffHamiltonian hRH H
  let X := fun t z ↦ (canonicalSymplecticForm n).hamiltonianVectorField (Hc t) z
  have hHc2 : ContDiff ℝ 2 (Function.uncurry Hc) :=
    (contDiff_uncurry_spacetimeCutoffHamiltonian hRH hH).of_le (by decide)
  obtain ⟨K, -, -, hSusp, -, -, hV_cd⟩ := exists_lipschitz_and_bound_cutoffHamiltonian hRH hH
  let ψ := fun t z ↦ TauCeti.timeDependentFlow X hSusp 0 t z
  refine ⟨ψ, fun z ↦ TauCeti.timeDependentFlow_self X hSusp 0 z,
    fun z t ht ↦ ?_, fun t _ ↦ ⟨?_, ?_, ?_⟩⟩
  · have hd := TauCeti.hasDerivAt_timeDependentFlow X hSusp 0 t z
    have heq : Hc t = H t := spacetimeCutoffHamiltonian_eq_on_Icc hRH hsupp ht
    rwa [show X t (ψ t z) = (canonicalSymplecticForm n).hamiltonianVectorField (H t) (ψ t z) by
      simp [X, heq]] at hd
  · rw [isSymplecticMap_iff_forall_canonicalSymplecticForm_fderiv
      (TauCeti.differentiable_timeDependentFlow hSusp (hV_cd.of_le (by decide)) 0 t)]
    exact fun z u v ↦ apply_fderiv_timeDependentFlow_hamiltonianVectorField
      (canonicalSymplecticForm n) hSusp (hV_cd.of_le (by decide))
      (fun r ↦ hHc2.comp (contDiff_const.prodMk contDiff_id)) 0 t z u v
  · exact TauCeti.bijective_timeDependentFlow X hSusp 0 t
  · exact TauCeti.contDiff_timeDependentFlow_apply hSusp (r := ⊤) hV_cd 0 t

private lemma eq_cutoffFlow_on_Icc
    {H : ℝ → EuclideanSpace ℝ (Fin n ⊕ Fin n) → ℝ} {R_H : ℝ} (hRH : 0 < R_H)
    (hsupp : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ z, R_H ≤ ‖z‖ → H t z = 0) {K : ℝ≥0}
    (hSusp : LipschitzWith K (TauCeti.timeDependentSuspension
      (fun t z ↦ (canonicalSymplecticForm n).hamiltonianVectorField
        (spacetimeCutoffHamiltonian hRH H t) z)))
    (hSlice : ∀ t, LipschitzWith K ((canonicalSymplecticForm n).hamiltonianVectorField
      (spacetimeCutoffHamiltonian hRH H t)))
    {ψ : ℝ → EuclideanSpace ℝ (Fin n ⊕ Fin n) → EuclideanSpace ℝ (Fin n ⊕ Fin n)}
    (hψ0 : ∀ z, ψ 0 z = z)
    (hψ_ode : ∀ z, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun s ↦ ψ s z)
        ((canonicalSymplecticForm n).hamiltonianVectorField (H t) (ψ t z)) t)
    (z : EuclideanSpace ℝ (Fin n ⊕ Fin n)) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ψ t z = TauCeti.timeDependentFlow
      (fun u y ↦ (canonicalSymplecticForm n).hamiltonianVectorField
        (spacetimeCutoffHamiltonian hRH H u) y) hSusp 0 t z := by
  let Hc := spacetimeCutoffHamiltonian hRH H
  let X := fun u y ↦ (canonicalSymplecticForm n).hamiltonianVectorField (Hc u) y
  let γ := fun s ↦ TauCeti.timeDependentFlow X hSusp 0 s z
  have hγ_d := fun s ↦ TauCeti.hasDerivAt_timeDependentFlow X hSusp 0 s z
  have hψ_d : ∀ s ∈ Set.Ico 0 t, HasDerivWithinAt (fun u ↦ ψ u z)
      ((canonicalSymplecticForm n).hamiltonianVectorField (Hc s) (ψ s z)) (Set.Ici s) s :=
    fun s hs ↦ by
      have hs1 : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.le.trans ht.2⟩
      have heq : Hc s = H s := spacetimeCutoffHamiltonian_eq_on_Icc hRH hsupp hs1
      rw [heq]; exact (hψ_ode z s hs1).hasDerivWithinAt
  have hdist := dist_le_of_trajectories_ODE (δ := 0) hSlice
    (fun s hs ↦ (hψ_ode z s ⟨hs.1, hs.2.trans ht.2⟩).continuousAt.continuousWithinAt) hψ_d
    (fun s _ ↦ (hγ_d s).continuousAt.continuousWithinAt)
    (fun s _ ↦ (hγ_d s).hasDerivWithinAt) (by simp [hψ0 z]) t ⟨ht.1, le_rfl⟩
  rw [zero_mul] at hdist; exact dist_le_zero.mp hdist

private lemma norm_timeDependentHamiltonianFlow_sub_self_le
    {Hc : ℝ → EuclideanSpace ℝ (Fin n ⊕ Fin n) → ℝ} {K : ℝ≥0} {M : ℝ}
    (hSusp : LipschitzWith K (TauCeti.timeDependentSuspension
      (fun t z ↦ (canonicalSymplecticForm n).hamiltonianVectorField (Hc t) z)))
    (hM : ∀ t z, ‖(canonicalSymplecticForm n).hamiltonianVectorField (Hc t) z‖ ≤ M)
    {s t : ℝ} (hst : s ≤ t) (z : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    ‖TauCeti.timeDependentFlow
        (fun u y ↦ (canonicalSymplecticForm n).hamiltonianVectorField (Hc u) y) hSusp s t z - z‖ ≤
      M * (t - s) := by
  rw [TauCeti.timeDependentFlow_eq_integral, add_sub_cancel_left]
  simpa [abs_of_nonneg (sub_nonneg.mpr hst)] using
    intervalIntegral.norm_integral_le_of_norm_le_const (a := s) (b := t) (C := M)
      (fun u _ ↦ hM u _)

private lemma norm_timeDependentHamiltonianFlow_sub_euler_le
    {Hc : ℝ → EuclideanSpace ℝ (Fin n ⊕ Fin n) → ℝ} {K : ℝ≥0}
    (hSusp : LipschitzWith K (TauCeti.timeDependentSuspension
      (fun t z ↦ (canonicalSymplecticForm n).hamiltonianVectorField (Hc t) z)))
    {t₀ s τ δ : ℝ} (hτ : 0 ≤ τ) (u : EuclideanSpace ℝ (Fin n ⊕ Fin n))
    (hosc : ∀ r ∈ Set.Icc s (s + τ),
      ‖(canonicalSymplecticForm n).hamiltonianVectorField (Hc r)
        (TauCeti.timeDependentFlow
          (fun w y ↦ (canonicalSymplecticForm n).hamiltonianVectorField (Hc w) y) hSusp s r u) -
        (canonicalSymplecticForm n).hamiltonianVectorField (Hc t₀) u‖ ≤ δ) :
    ‖TauCeti.timeDependentFlow
        (fun w y ↦ (canonicalSymplecticForm n).hamiltonianVectorField (Hc w) y) hSusp s (s + τ) u -
      (u + τ • (canonicalSymplecticForm n).hamiltonianVectorField (Hc t₀) u)‖ ≤ δ * τ := by
  let X := fun w y ↦ (canonicalSymplecticForm n).hamiltonianVectorField (Hc w) y
  let g := fun r ↦ X r (TauCeti.timeDependentFlow X hSusp s r u)
  have hg_cont : Continuous g := by
    have hv_cont : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin n ⊕ Fin n) ↦ X p.1 p.2) :=
      TauCeti.continuous_uncurry_of_lipschitzWith_timeDependentSuspension X hSusp
    exact hv_cont.comp (continuous_id.prodMk
      ((TauCeti.continuous_timeDependentFlow X hSusp).comp
        (by fun_prop : Continuous fun r : ℝ ↦ ((s, r), u))))
  have hint_eq : TauCeti.timeDependentFlow X hSusp s (s + τ) u =
      u + ∫ r in s..(s + τ), g r :=
    TauCeti.timeDependentFlow_eq_integral X hSusp s (s + τ) u
  have heq : TauCeti.timeDependentFlow X hSusp s (s + τ) u -
      (u + τ • (canonicalSymplecticForm n).hamiltonianVectorField (Hc t₀) u) =
      ∫ r in s..(s + τ), (g r - (canonicalSymplecticForm n).hamiltonianVectorField (Hc t₀) u) := by
    rw [hint_eq,
      intervalIntegral.integral_sub (hg_cont.intervalIntegrable s (s + τ)) intervalIntegrable_const,
      intervalIntegral.integral_const, add_sub_cancel_left]; abel
  rw [heq]
  simpa [abs_of_nonneg hτ] using
    intervalIntegral.norm_integral_le_of_norm_le_const (a := s) (b := s + τ) (C := δ) fun r hr ↦ by
      rw [Set.uIoc_of_le (le_add_of_nonneg_right hτ)] at hr; exact hosc r ⟨hr.1.le, hr.2⟩

/-! #### Multivariate `C¹` polynomial approximation and ridge polarization on phase space -/

private lemma contDiff_mvPoly_eval {ι : Type*} [Fintype ι] (q : MvPolynomial ι ℝ) :
    ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ ι ↦ MvPolynomial.eval y.ofLp q) := by
  classical
  induction q using MvPolynomial.induction_on with
  | C a => simpa using (contDiff_const : ContDiff ℝ ∞ fun _ : EuclideanSpace ℝ ι ↦ a)
  | add q₁ q₂ h1 h2 => simpa [map_add] using h1.add h2
  | mul_X q' i ih =>
    simpa [map_mul, MvPolynomial.eval_X] using ih.mul (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

private lemma exists_mvPolynomial_hamiltonianVectorField_sub_lt
    {K : Set (EuclideanSpace ℝ (Fin n ⊕ Fin n))} (hK : IsCompact K)
    {f : EuclideanSpace ℝ (Fin n ⊕ Fin n) → ℝ} (hf : ContDiff ℝ ∞ f) {δ : ℝ} (hδ : 0 < δ) :
    ∃ p : MvPolynomial (Fin n ⊕ Fin n) ℝ, ∀ z ∈ K,
      ‖(canonicalSymplecticForm n).hamiltonianVectorField
          (fun y ↦ MvPolynomial.eval y.ofLp p) z -
        (canonicalSymplecticForm n).hamiltonianVectorField f z‖ < δ := by
  let L : EuclideanSpace ℝ (Fin (n + n)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n ⊕ Fin n) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ finSumFinEquiv.symm
  obtain ⟨p₀, hp₀⟩ := ShallowNetwork.exists_mvPolynomial_iteratedFDeriv_sub_lt (k := 1)
    (hK.image L.symm.continuous) ((hf.comp L.contDiff).of_le (WithTop.coe_le_coe.mpr le_top)) hδ
  let p : MvPolynomial (Fin n ⊕ Fin n) ℝ := MvPolynomial.rename finSumFinEquiv.symm p₀
  have hp_eval : ∀ y : EuclideanSpace ℝ (Fin n ⊕ Fin n),
      MvPolynomial.eval y.ofLp p = MvPolynomial.eval (L.symm y).ofLp p₀ := fun y ↦ by
    have harg : y.ofLp ∘ finSumFinEquiv.symm = (L.symm y).ofLp := by
      ext i; simp [L, LinearIsometryEquiv.piLpCongrLeft_symm,
        LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft']
    rw [MvPolynomial.eval_rename, harg]
  refine ⟨p, fun z hz ↦ ?_⟩
  let g₀ : EuclideanSpace ℝ (Fin (n + n)) → ℝ := fun v ↦ MvPolynomial.eval v.ofLp p₀ - f (L v)
  let g : EuclideanSpace ℝ (Fin n ⊕ Fin n) → ℝ := fun y ↦ MvPolynomial.eval y.ofLp p - f y
  let LsymmCLM : EuclideanSpace ℝ (Fin n ⊕ Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + n)) :=
    L.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hg_eq : g = g₀ ∘ LsymmCLM := funext fun y ↦ by simp [g, g₀, LsymmCLM, hp_eval y]
  have hg₀_diff : DifferentiableAt ℝ g₀ (LsymmCLM z) :=
    (((contDiff_mvPoly_eval p₀).sub (hf.comp L.contDiff)).differentiable (by decide)) (LsymmCLM z)
  have hLnorm : ‖LsymmCLM‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by simp [LsymmCLM]
  have hcomp : fderiv ℝ g z = (fderiv ℝ g₀ (LsymmCLM z)).comp LsymmCLM := by
    rw [hg_eq]; exact (hg₀_diff.hasFDerivAt.comp z LsymmCLM.hasFDerivAt).fderiv
  have hX_sub : (canonicalSymplecticForm n).hamiltonianVectorField
        (fun y ↦ MvPolynomial.eval y.ofLp p) z -
      (canonicalSymplecticForm n).hamiltonianVectorField f z =
      Matrix.toEuclideanLin (poissonMatrix n) (gradient g z) := by
    rw [← (canonicalSymplecticForm n).hamiltonianVectorField_sub
      ((contDiff_mvPoly_eval p).differentiable (by decide) z) (hf.differentiable (by decide) z),
      hamiltonianVectorField_canonicalSymplecticForm]; rfl
  rw [hX_sub, norm_toEuclideanLin_poissonMatrix, _root_.gradient, LinearIsometryEquiv.norm_map,
    hcomp]
  calc ‖(fderiv ℝ g₀ (LsymmCLM z)).comp LsymmCLM‖
      ≤ ‖fderiv ℝ g₀ (LsymmCLM z)‖ * ‖LsymmCLM‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖fderiv ℝ g₀ (LsymmCLM z)‖ * 1 := mul_le_mul_of_nonneg_left hLnorm (norm_nonneg _)
    _ = ‖iteratedFDeriv ℝ 1 g₀ (L.symm z)‖ := by rw [mul_one, norm_iteratedFDeriv_one]; rfl
    _ < δ := hp₀ 1 le_rfl (L.symm z) (mem_image_of_mem L.symm hz)

private noncomputable def ridgeSum :
    List (ℝ × EuclideanSpace ℝ (Fin n ⊕ Fin n) × ℕ) → EuclideanSpace ℝ (Fin n ⊕ Fin n) → ℝ
  | [] => 0
  | (α, ξ, d) :: rest => fun z ↦ ridgeHamiltonian α ξ d z + ridgeSum rest z

private lemma contDiff_ridgeSum {m : WithTop ℕ∞} :
    ∀ ridges : List (ℝ × EuclideanSpace ℝ (Fin n ⊕ Fin n) × ℕ), ContDiff ℝ m (ridgeSum ridges)
  | [] => contDiff_const
  | (α, ξ, d) :: rest => (contDiff_ridgeHamiltonian α ξ d).add (contDiff_ridgeSum rest)

private lemma ridgeSum_append (l₁ l₂ : List (ℝ × EuclideanSpace ℝ (Fin n ⊕ Fin n) × ℕ))
    (z : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    ridgeSum (l₁ ++ l₂) z = ridgeSum l₁ z + ridgeSum l₂ z := by
  induction l₁ with
  | nil => simp [ridgeSum]
  | cons p rest ih => rcases p with ⟨α, ξ, d⟩; simp [ridgeSum, ih, add_assoc]

private lemma ridgeSum_smul (c : ℝ) (l : List (ℝ × EuclideanSpace ℝ (Fin n ⊕ Fin n) × ℕ))
    (z : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    ridgeSum (l.map fun p ↦ (c * p.1, p.2)) z = c * ridgeSum l z := by
  induction l with
  | nil => simp [ridgeSum]
  | cons p rest ih =>
    rcases p with ⟨α, ξ, d⟩; simp only [List.map_cons, ridgeSum, ridgeHamiltonian_apply, ih]; ring

private lemma exists_ridgeSum_eq_mvPolynomial_eval (p : MvPolynomial (Fin n ⊕ Fin n) ℝ) :
    ∃ ridges : List (ℝ × EuclideanSpace ℝ (Fin n ⊕ Fin n) × ℕ),
      ∀ z : EuclideanSpace ℝ (Fin n ⊕ Fin n), ridgeSum ridges z = MvPolynomial.eval z.ofLp p := by
  let ev : MvPolynomial (Fin n ⊕ Fin n) ℝ →ₗ[ℝ] (EuclideanSpace ℝ (Fin n ⊕ Fin n) → ℝ) :=
    { toFun := fun q z ↦ MvPolynomial.eval z.ofLp q
      map_add' := fun q₁ q₂ ↦ funext fun _ ↦ map_add _ q₁ q₂
      map_smul' := fun _ _ ↦ funext fun _ ↦ by
        simp [Algebra.smul_def, MvPolynomial.algebraMap_eq] }
  have hlin_eval : ∀ (v : Fin n ⊕ Fin n → ℝ) (z : EuclideanSpace ℝ (Fin n ⊕ Fin n)),
      MvPolynomial.eval z.ofLp (∑ i : Fin n ⊕ Fin n, v i • MvPolynomial.X i) =
        ⟪WithLp.toLp 2 v, z⟫_ℝ := fun v z ↦ by
    rw [map_sum, EuclideanSpace.inner_eq_star_dotProduct]; simp only [star_trivial, dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_mul, MvPolynomial.eval_C,
        MvPolynomial.eval_X, mul_comm]
  have hmem_span : ev p ∈ Submodule.span ℝ {g : EuclideanSpace ℝ (Fin n ⊕ Fin n) → ℝ |
      ∃ (ξ : EuclideanSpace ℝ (Fin n ⊕ Fin n)) (m : ℕ), g = fun z ↦ ⟪ξ, z⟫_ℝ ^ m} := by
    rw [← MvPolynomial.sum_homogeneousComponent p, map_sum]
    refine Submodule.sum_mem _ fun m _ ↦ ?_
    have hdense : ∀ q : MvPolynomial (Fin n ⊕ Fin n) ℝ,
        (∀ x ∈ (Set.univ : Set (Fin n ⊕ Fin n → ℝ)), MvPolynomial.eval x q = 0) → q = 0 :=
      fun q hq ↦ MvPolynomial.funext fun x ↦ hq x (mem_univ x)
    have hhom : MvPolynomial.homogeneousComponent m p ∈ Submodule.span ℝ
        ((fun v : Fin n ⊕ Fin n → ℝ ↦ (∑ i, v i • MvPolynomial.X i) ^ m) '' Set.univ) := by
      rw [TauCeti.MvPolynomial.span_sum_smul_X_pow_eq_homogeneousSubmodule Set.univ hdense m]
      exact MvPolynomial.homogeneousComponent_isHomogeneous m p
    have hmap := Submodule.mem_map_of_mem (f := ev) hhom
    rw [Submodule.map_span] at hmap
    refine Submodule.span_mono ?_ hmap
    rintro _ ⟨_, ⟨v, -, rfl⟩, rfl⟩
    exact ⟨WithLp.toLp 2 v, m, funext fun z ↦ by
      change MvPolynomial.eval z.ofLp ((∑ i, v i • MvPolynomial.X i) ^ m) = _
      rw [map_pow, hlin_eval]⟩
  have hind : ∀ {g : EuclideanSpace ℝ (Fin n ⊕ Fin n) → ℝ},
      g ∈ Submodule.span ℝ {g : EuclideanSpace ℝ (Fin n ⊕ Fin n) → ℝ |
        ∃ (ξ : EuclideanSpace ℝ (Fin n ⊕ Fin n)) (m : ℕ), g = fun z ↦ ⟪ξ, z⟫_ℝ ^ m} →
      ∃ ridges : List (ℝ × EuclideanSpace ℝ (Fin n ⊕ Fin n) × ℕ), ∀ z, ridgeSum ridges z = g z := by
    intro g hg
    induction hg using Submodule.span_induction with
    | mem _ h => rcases h with ⟨ξ, m, rfl⟩; exact ⟨[(1, ξ, m)], fun z ↦ by simp [ridgeSum]⟩
    | zero => exact ⟨[], fun _ ↦ rfl⟩
    | add _ _ _ _ ih₁ ih₂ =>
      obtain ⟨l₁, hl₁⟩ := ih₁; obtain ⟨l₂, hl₂⟩ := ih₂
      exact ⟨l₁ ++ l₂, fun z ↦ by rw [ridgeSum_append, hl₁, hl₂]; rfl⟩
    | smul c _ _ ih =>
      obtain ⟨l, hl⟩ := ih
      exact ⟨l.map fun q ↦ (c * q.1, q.2), fun z ↦ by rw [ridgeSum_smul, hl]; rfl⟩
  exact hind hmem_span

/-! #### Lie–Trotter ridge splitting, discrete telescoping, and Hénon flow approximation -/

private noncomputable def ridgeFlowComp :
    List (ℝ × EuclideanSpace ℝ (Fin n ⊕ Fin n) × ℕ × ℝ) →
      EuclideanSpace ℝ (Fin n ⊕ Fin n) → EuclideanSpace ℝ (Fin n ⊕ Fin n)
  | [] => id
  | (α, ξ, d, τ) :: rest => ridgeFlowComp rest ∘ ridgeHamiltonianFlow α ξ d τ

private lemma ridgeFlowComp_append (l₁ l₂ : List (ℝ × EuclideanSpace ℝ (Fin n ⊕ Fin n) × ℕ × ℝ)) :
    ridgeFlowComp (l₁ ++ l₂) = ridgeFlowComp l₂ ∘ ridgeFlowComp l₁ := by
  induction l₁ with
  | nil => rfl
  | cons p rest ih => rcases p with ⟨α, ξ, d, τ⟩; simp [ridgeFlowComp, ih, Function.comp_assoc]

private lemma ridgeFlowComp_replicate_flatten (m : ℕ)
    (s : List (ℝ × EuclideanSpace ℝ (Fin n ⊕ Fin n) × ℕ × ℝ)) :
    ridgeFlowComp ((List.replicate m s).flatten) = (ridgeFlowComp s)^[m] := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.replicate_succ, List.flatten_cons, ridgeFlowComp_append, ih, Function.iterate_succ]

private lemma exists_henonComp_eq_ridgeFlowComp_on_closedBall :
    ∀ (steps : List (ℝ × EuclideanSpace ℝ (Fin n ⊕ Fin n) × ℕ × ℝ)) {R : ℝ}, 0 ≤ R →
      ∃ layers : List ((EuclideanSpace ℝ (Fin n) → ℝ) × EuclideanSpace ℝ (Fin n)),
        (∀ p ∈ layers, ContDiff ℝ ∞ p.1 ∧ HasCompactSupport p.1) ∧
          ∀ z ∈ Metric.closedBall 0 R, henonComp layers z = ridgeFlowComp steps z
  | [], _, _ => ⟨[], by simp, fun _ _ ↦ by simp [ridgeFlowComp]⟩
  | (α, ξ, d, τ) :: rest, R, hR => by
    obtain ⟨l₁, _, hl₁_props, hl₁_eq⟩ :=
      exists_henonComp_eq_ridgeHamiltonianFlow_on_closedBall α ξ d τ hR
    obtain ⟨B, hB⟩ := ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n ⊕ Fin n)) R).image
      (contDiff_ridgeHamiltonianFlow (m := 0) α ξ d τ).continuous).isBounded.subset_closedBall 0
    obtain ⟨l₂, hl₂_props, hl₂_eq⟩ :=
      exists_henonComp_eq_ridgeFlowComp_on_closedBall rest (le_max_left 0 B)
    refine ⟨l₁ ++ l₂, fun p hp ↦ (List.mem_append.mp hp).elim (hl₁_props p) (hl₂_props p),
      fun z hz ↦ ?_⟩
    have hw : ridgeHamiltonianFlow α ξ d τ z ∈ Metric.closedBall 0 (max 0 B) :=
      closedBall_subset_closedBall (le_max_right 0 B) (hB (mem_image_of_mem _ hz))
    rw [henonComp_append, Function.comp_apply, hl₁_eq z hz, hl₂_eq _ hw]; rfl

private def ridgeStepList (ridges : List (ℝ × EuclideanSpace ℝ (Fin n ⊕ Fin n) × ℕ)) (τ : ℝ) :
    List (ℝ × EuclideanSpace ℝ (Fin n ⊕ Fin n) × ℕ × ℝ) :=
  ridges.map fun r ↦ (r.1, r.2.1, r.2.2, τ)

private lemma exists_ridgeStep_euler_bound :
    ∀ (ridges : List (ℝ × EuclideanSpace ℝ (Fin n ⊕ Fin n) × ℕ)) {R₂ : ℝ}, 0 ≤ R₂ →
      ∃ C ≥ 0, ∃ τ₀ > 0, ∀ {τ : ℝ}, 0 ≤ τ → τ ≤ τ₀ →
        ∀ u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n ⊕ Fin n)) R₂,
          ‖ridgeFlowComp (ridgeStepList ridges τ) u -
            (u + τ • (canonicalSymplecticForm n).hamiltonianVectorField (ridgeSum ridges) u)‖ ≤
            C * τ ^ 2
  | [], _, _ => by
    refine ⟨0, le_rfl, 1, one_pos, fun _ _ _ _ ↦ ?_⟩
    have h0 : (canonicalSymplecticForm n).hamiltonianVectorField
        (ridgeSum ([] : List (ℝ × EuclideanSpace ℝ (Fin n ⊕ Fin n) × ℕ))) = 0 :=
      (canonicalSymplecticForm n).hamiltonianVectorField_const 0
    simp [ridgeStepList, ridgeFlowComp, h0]
  | (α, ξ, d) :: rest, R₂, hR₂ => by
    let h₁ := ridgeHamiltonian α ξ d
    let h_rest := ridgeSum rest
    have hX₁_cont : Continuous ((canonicalSymplecticForm n).hamiltonianVectorField h₁) :=
      ((canonicalSymplecticForm n).contDiff_hamiltonianVectorField (n := 0)
        (contDiff_ridgeHamiltonian (m := 1) α ξ d)).continuous
    obtain ⟨B₁', hB₁'⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n ⊕ Fin n)) R₂)
      |>.exists_bound_of_continuousOn hX₁_cont.continuousOn
    set B₁ : ℝ := max 0 B₁'
    have hB₁_nonneg : 0 ≤ B₁ := le_max_left 0 B₁'
    have hB₁ : ∀ u ∈ Metric.closedBall 0 R₂,
        ‖(canonicalSymplecticForm n).hamiltonianVectorField h₁ u‖ ≤ B₁ :=
      fun u hu ↦ (hB₁' u hu).trans (le_max_right 0 B₁')
    set τ₁ : ℝ := 1 / (B₁ + 1)
    have hτ₁_pos : 0 < τ₁ := by positivity
    obtain ⟨C_rest, hC_rest, τ_rest, hτ_rest, hIH⟩ :=
      exists_ridgeStep_euler_bound rest (by linarith : 0 ≤ R₂ + 1)
    have hXrest_cd : ContDiff ℝ 1 ((canonicalSymplecticForm n).hamiltonianVectorField h_rest) :=
      (canonicalSymplecticForm n).contDiff_hamiltonianVectorField (contDiff_ridgeSum (m := 2) rest)
    obtain ⟨L', hL'⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n ⊕ Fin n)) (R₂ + 1))
      |>.exists_bound_of_continuousOn (hXrest_cd.continuous_fderiv one_ne_zero).continuousOn
    set L_rest : ℝ := max 0 L'
    have hL_nonneg : 0 ≤ L_rest := le_max_left 0 L'
    refine ⟨C_rest + L_rest * B₁, by positivity, min τ₁ τ_rest, lt_min hτ₁_pos hτ_rest,
      fun {τ} hτ0 hτ_le u hu ↦ ?_⟩
    have hτ_τ₁ : τ ≤ τ₁ := hτ_le.trans (min_le_left _ _)
    have hτ_rest' : τ ≤ τ_rest := hτ_le.trans (min_le_right _ _)
    let u₁ := ridgeHamiltonianFlow α ξ d τ u
    have hu₁_eq : u₁ = u + τ • (canonicalSymplecticForm n).hamiltonianVectorField h₁ u :=
      ridgeHamiltonianFlow_eq_add_smul_hamiltonianVectorField α ξ d τ u
    have hu₁_sub : ‖u₁ - u‖ ≤ B₁ * τ := by
      rw [hu₁_eq, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hτ0, mul_comm]
      exact mul_le_mul_of_nonneg_right (hB₁ u hu) hτ0
    have hu₁_ball : u₁ ∈ Metric.closedBall 0 (R₂ + 1) := by
      rw [mem_closedBall_zero_iff]
      have huR : ‖u‖ ≤ R₂ := mem_closedBall_zero_iff.mp hu
      have hBτ : B₁ * τ ≤ 1 := by
        calc B₁ * τ ≤ B₁ * τ₁ := mul_le_mul_of_nonneg_left hτ_τ₁ hB₁_nonneg
          _ ≤ (B₁ + 1) * (1 / (B₁ + 1)) := mul_le_mul_of_nonneg_right (by linarith) hτ₁_pos.le
          _ = 1 := mul_one_div_cancel (by positivity)
      calc ‖u₁‖ = ‖u + (u₁ - u)‖ := by abel_nf
        _ ≤ ‖u‖ + ‖u₁ - u‖ := norm_add_le _ _
        _ ≤ R₂ + 1 := by linarith
    have hLip_rest : ‖(canonicalSymplecticForm n).hamiltonianVectorField h_rest u₁ -
        (canonicalSymplecticForm n).hamiltonianVectorField h_rest u‖ ≤ L_rest * (B₁ * τ) :=
      ((convex_closedBall (0 : EuclideanSpace ℝ (Fin n ⊕ Fin n)) (R₂ + 1))
        |>.norm_image_sub_le_of_norm_fderiv_le
          (fun x _ ↦ hXrest_cd.differentiable one_ne_zero x)
          (fun x hx ↦ (hL' x hx).trans (le_max_right 0 L'))
          (closedBall_subset_closedBall (by linarith) hu) hu₁_ball).trans
        (mul_le_mul_of_nonneg_left hu₁_sub hL_nonneg)
    have hX_sum : (canonicalSymplecticForm n).hamiltonianVectorField
        (ridgeSum ((α, ξ, d) :: rest)) u =
        (canonicalSymplecticForm n).hamiltonianVectorField h₁ u +
          (canonicalSymplecticForm n).hamiltonianVectorField h_rest u := by
      have hsum_eq : ridgeSum ((α, ξ, d) :: rest) = fun z ↦ 1 * h₁ z + 1 * h_rest z := by
        ext z; simp [ridgeSum, h₁, h_rest]
      rw [hsum_eq, (canonicalSymplecticForm n).hamiltonianVectorField_const_mul_add_const_mul
        ((contDiff_ridgeHamiltonian (m := 1) α ξ d).differentiable one_ne_zero u)
        ((contDiff_ridgeSum (m := 1) rest).differentiable one_ne_zero u) 1 1, one_smul, one_smul]
    have hsplit : ridgeFlowComp (ridgeStepList ((α, ξ, d) :: rest) τ) u -
        (u + τ • (canonicalSymplecticForm n).hamiltonianVectorField
          (ridgeSum ((α, ξ, d) :: rest)) u) =
        (ridgeFlowComp (ridgeStepList rest τ) u₁ -
          (u₁ + τ • (canonicalSymplecticForm n).hamiltonianVectorField h_rest u₁)) +
          τ • ((canonicalSymplecticForm n).hamiltonianVectorField h_rest u₁ -
            (canonicalSymplecticForm n).hamiltonianVectorField h_rest u) := by
      change ridgeFlowComp (ridgeStepList rest τ) u₁ - _ = _; rw [hX_sum, hu₁_eq]; module
    rw [hsplit]
    have h1 := hIH hτ0 hτ_rest' u₁ hu₁_ball
    have h2 : ‖τ • ((canonicalSymplecticForm n).hamiltonianVectorField h_rest u₁ -
        (canonicalSymplecticForm n).hamiltonianVectorField h_rest u)‖ ≤
        τ * (L_rest * (B₁ * τ)) := by
      rw [norm_smul, Real.norm_of_nonneg hτ0]; exact mul_le_mul_of_nonneg_left hLip_rest hτ0
    calc ‖(ridgeFlowComp (ridgeStepList rest τ) u₁ -
            (u₁ + τ • (canonicalSymplecticForm n).hamiltonianVectorField h_rest u₁)) +
          τ • ((canonicalSymplecticForm n).hamiltonianVectorField h_rest u₁ -
            (canonicalSymplecticForm n).hamiltonianVectorField h_rest u)‖
        ≤ C_rest * τ ^ 2 + τ * (L_rest * (B₁ * τ)) := (norm_add_le _ _).trans (add_le_add h1 h2)
      _ = (C_rest + L_rest * B₁) * τ ^ 2 := by ring

private def seqIter {α : Type*} (G : ℕ → α → α) (x₀ : α) : ℕ → α
  | 0 => x₀
  | q + 1 => G q (seqIter G x₀ q)

private lemma seqIter_const {α : Type*} (S : α → α) (x₀ : α) (m : ℕ) :
    seqIter (fun _ ↦ S) x₀ m = S^[m] x₀ := by
  induction m with
  | zero => rfl
  | succ m ih => rw [seqIter, ih, Function.iterate_succ_apply']

private lemma ridgeFlowComp_ofFn_flatten {N : ℕ}
    (steps : Fin N → List (ℝ × EuclideanSpace ℝ (Fin n ⊕ Fin n) × ℕ × ℝ))
    (x₀ : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    ridgeFlowComp ((List.ofFn steps).flatten) x₀ =
      seqIter (fun q ↦ if hq : q < N then ridgeFlowComp (steps ⟨q, hq⟩) else id) x₀ N := by
  induction N generalizing x₀ with
  | zero => simp [ridgeFlowComp, seqIter]
  | succ N ih =>
    rw [List.ofFn_succ, List.flatten_cons, ridgeFlowComp_append, Function.comp_apply, ih]
    have hshift : ∀ (r : ℕ), r ≤ N →
        seqIter (fun q ↦ if hq : q < N then ridgeFlowComp (steps ⟨q + 1, Nat.succ_lt_succ hq⟩)
          else id) (ridgeFlowComp (steps 0) x₀) r =
        seqIter (fun q ↦ if hq : q < N + 1 then ridgeFlowComp (steps ⟨q, hq⟩) else id) x₀
          (r + 1) := by
      intro r hr
      induction r with
      | zero => simp [seqIter]
      | succ r ihr =>
        have hrN : r < N := Nat.lt_of_succ_le hr
        have hrN1 : r + 1 < N + 1 := Nat.succ_lt_succ hrN
        rw [seqIter, dite_eq_left_of_eq_true (eq_true hrN), ihr hrN.le]
        symm
        rw [seqIter, dite_eq_left_of_eq_true (eq_true hrN1)]
    exact hshift N le_rfl

private lemma discrete_lipschitz_telescoping {m : ℕ}
    {F G : ℕ → EuclideanSpace ℝ (Fin n ⊕ Fin n) → EuclideanSpace ℝ (Fin n ⊕ Fin n)}
    {L : ℝ≥0} (hL1 : (1 : ℝ) ≤ L) {R_base R_dom η : ℝ} (hdom : R_base + 1 ≤ R_dom)
    (hη0 : 0 ≤ η) (hbudget : (m : ℝ) * (L : ℝ) ^ m * η < 1)
    {x₀ : EuclideanSpace ℝ (Fin n ⊕ Fin n)} (hv : ∀ q ≤ m, ‖seqIter F x₀ q‖ ≤ R_base)
    (hLip : ∀ q < m, LipschitzWith L (F q))
    (hstep : ∀ q < m, ∀ y ∈ Metric.closedBall 0 R_dom, ‖G q y - F q y‖ ≤ η) :
    ∀ q ≤ m, ‖seqIter G x₀ q - seqIter F x₀ q‖ ≤ (q : ℝ) * (L : ℝ) ^ q * η := by
  intro q hqm
  induction q with
  | zero => simp [seqIter]
  | succ q ih =>
    have hq_lt : q < m := Nat.lt_of_succ_le hqm
    have hprev := ih hq_lt.le
    have hprev_lt1 : (q : ℝ) * (L : ℝ) ^ q * η < 1 := by
      have hmul : (q : ℝ) * (L : ℝ) ^ q ≤ (m : ℝ) * (L : ℝ) ^ m :=
        mul_le_mul (Nat.cast_le.mpr hq_lt.le) (pow_le_pow_right₀ hL1 hq_lt.le)
          (pow_nonneg (zero_le_one.trans hL1) q) (Nat.cast_nonneg m)
      exact (mul_le_mul_of_nonneg_right hmul hη0).trans_lt hbudget
    have hu_mem : seqIter G x₀ q ∈ Metric.closedBall 0 R_dom := by
      rw [mem_closedBall_zero_iff]
      calc ‖seqIter G x₀ q‖
          = ‖seqIter F x₀ q + (seqIter G x₀ q - seqIter F x₀ q)‖ := by abel_nf
        _ ≤ ‖seqIter F x₀ q‖ + ‖seqIter G x₀ q - seqIter F x₀ q‖ := norm_add_le _ _
        _ ≤ R_dom := by linarith [hv q hq_lt.le, hprev]
    have hFLip : ‖F q (seqIter G x₀ q) - F q (seqIter F x₀ q)‖ ≤
        (L : ℝ) * ‖seqIter G x₀ q - seqIter F x₀ q‖ := by
      simpa [dist_eq_norm] using (hLip q hq_lt).dist_le_mul (seqIter G x₀ q) (seqIter F x₀ q)
    have h1_pow : η ≤ (L : ℝ) ^ (q + 1) * η := by
      simpa using mul_le_mul_of_nonneg_right (one_le_pow₀ hL1 : (1 : ℝ) ≤ (L : ℝ) ^ (q + 1)) hη0
    have hpow : (L : ℝ) * ((q : ℝ) * (L : ℝ) ^ q * η) = (q : ℝ) * (L : ℝ) ^ (q + 1) * η := by
      rw [pow_succ]; ring
    have htri : ‖seqIter G x₀ (q + 1) - seqIter F x₀ (q + 1)‖ ≤
        ‖G q (seqIter G x₀ q) - F q (seqIter G x₀ q)‖ +
          ‖F q (seqIter G x₀ q) - F q (seqIter F x₀ q)‖ := by
      simpa [seqIter] using norm_add_le (G q (seqIter G x₀ q) - F q (seqIter G x₀ q))
        (F q (seqIter G x₀ q) - F q (seqIter F x₀ q))
    have hstep_q := hstep q hq_lt _ hu_mem
    have hlip_q := hFLip.trans (mul_le_mul_of_nonneg_left hprev (zero_le_one.trans hL1))
    calc ‖seqIter G x₀ (q + 1) - seqIter F x₀ (q + 1)‖
        ≤ (L : ℝ) ^ (q + 1) * η + (q : ℝ) * (L : ℝ) ^ (q + 1) * η := by linarith
      _ = ((q + 1 : ℕ) : ℝ) * (L : ℝ) ^ (q + 1) * η := by push_cast; ring

private lemma exists_macroStep_ridgeFlowComp_approx
    {Hc : ℝ → EuclideanSpace ℝ (Fin n ⊕ Fin n) → ℝ} (hHc_cd : ContDiff ℝ ∞ (Function.uncurry Hc))
    {K : ℝ≥0} {M : ℝ} (hM0 : 0 ≤ M)
    (hSusp : LipschitzWith K (TauCeti.timeDependentSuspension
      (fun t z ↦ (canonicalSymplecticForm n).hamiltonianVectorField (Hc t) z)))
    (hM : ∀ t z, ‖(canonicalSymplecticForm n).hamiltonianVectorField (Hc t) z‖ ≤ M)
    {R_big h δ_err δ_uc : ℝ} (hR_big : 0 ≤ R_big) (hh_pos : 0 < h) (hh_le1 : h ≤ 1)
    (hδ_pos : 0 < δ_err) (hh_lt_uc : h < δ_uc)
    (hMh_lt : (M + 1) * h < min 1 δ_uc)
    (hδ_uc : ∀ p ∈ Set.Icc (0 : ℝ) 1 ×ˢ
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin n ⊕ Fin n)) (R_big + M + 2),
      ∀ q ∈ Set.Icc (0 : ℝ) 1 ×ˢ
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin n ⊕ Fin n)) (R_big + M + 2),
      dist p q < δ_uc →
      dist ((canonicalSymplecticForm n).hamiltonianVectorField (Hc p.1) p.2)
        ((canonicalSymplecticForm n).hamiltonianVectorField (Hc q.1) q.2) < δ_err)
    (hbudget_macro : h * Real.exp (K : ℝ) * (3 * δ_err) < 1)
    {tk : ℝ} (htk0 : 0 ≤ tk) (htk1 : tk + h ≤ 1) :
    ∃ steps : List (ℝ × EuclideanSpace ℝ (Fin n ⊕ Fin n) × ℕ × ℝ),
      ∀ w ∈ Metric.closedBall 0 R_big,
        ‖ridgeFlowComp steps w -
          TauCeti.timeDependentFlow
            (fun u y ↦ (canonicalSymplecticForm n).hamiltonianVectorField (Hc u) y)
            hSusp tk (tk + h) w‖ ≤
          h * Real.exp (K : ℝ) * (3 * δ_err) := by
  let X := fun u y ↦ (canonicalSymplecticForm n).hamiltonianVectorField (Hc u) y
  let Φ := TauCeti.timeDependentFlow X hSusp
  set R₂ : ℝ := R_big + M + 1
  set R₃ : ℝ := R_big + M + 2
  have hR₂0 : 0 ≤ R₂ := by positivity
  have htk_mem : tk ∈ Set.Icc (0 : ℝ) 1 := ⟨htk0, by linarith⟩
  obtain ⟨p_k, hp_k⟩ := exists_mvPolynomial_hamiltonianVectorField_sub_lt
    (isCompact_closedBall 0 R₂) (hHc_cd.comp (contDiff_const.prodMk contDiff_id)) hδ_pos
  obtain ⟨ridges_k, hridges_k⟩ := exists_ridgeSum_eq_mvPolynomial_eval p_k
  have hpoly_eq : ridgeSum ridges_k = fun y ↦ MvPolynomial.eval y.ofLp p_k := funext hridges_k
  obtain ⟨C_k, hC_k0, τ₀_k, hτ₀_k, heuler_k⟩ := exists_ridgeStep_euler_bound ridges_k hR₂0
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt (max (h / τ₀_k) (C_k * h / δ_err))
  let m : ℕ := m₀ + 1
  have hm_pos : 0 < m := Nat.succ_pos m₀
  have hm_cast_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
  set τ : ℝ := h / (m : ℝ)
  have hτ_pos : 0 < τ := div_pos hh_pos hm_cast_pos
  have hmτ : (m : ℝ) * τ = h := mul_div_cancel₀ h hm_cast_pos.ne'
  have hτ_le_h : τ ≤ h := div_le_self hh_pos.le (by exact_mod_cast hm_pos)
  have hτ_le_τ₀ : τ ≤ τ₀_k := by
    have hgt : h / τ₀_k < (m : ℝ) :=
      (le_max_left _ _).trans_lt (hm₀.trans (Nat.cast_lt.mpr (Nat.lt_succ_self m₀)))
    exact ((div_lt_iff₀ hm_cast_pos).mpr
      ((div_lt_iff₀ hτ₀_k).mp hgt |>.trans_eq (mul_comm _ _))).le
  have hCτ_le : C_k * τ ≤ δ_err := by
    have hgt : C_k * h / δ_err < (m : ℝ) :=
      (le_max_right _ _).trans_lt (hm₀.trans (Nat.cast_lt.mpr (Nat.lt_succ_self m₀)))
    have hmul := (div_lt_iff₀ hδ_pos).mp hgt
    rw [show C_k * τ = (C_k * h) / (m : ℝ) by simp [τ, mul_div_assoc]]
    exact ((div_lt_iff₀ hm_cast_pos).mpr (by linarith)).le
  refine ⟨(List.replicate m (ridgeStepList ridges_k τ)).flatten, fun w hw ↦ ?_⟩
  rw [ridgeFlowComp_replicate_flatten]
  let S_τ := ridgeFlowComp (ridgeStepList ridges_k τ)
  let F_micro := fun q : ℕ ↦ Φ (tk + (q : ℝ) * τ) (tk + ((q + 1 : ℕ) : ℝ) * τ)
  have hv_eq : ∀ q : ℕ, seqIter F_micro w q = Φ tk (tk + (q : ℝ) * τ) w := fun q ↦ by
    induction q with
    | zero => simp [seqIter, Φ, TauCeti.timeDependentFlow_self]
    | succ q ih =>
      rw [seqIter, ih]
      exact TauCeti.timeDependentFlow_trans X hSusp
        tk (tk + (q : ℝ) * τ) (tk + ((q + 1 : ℕ) : ℝ) * τ) w
  set L_micro : ℝ≥0 := (Real.exp ((K : ℝ) * τ)).toNNReal
  have hL_coe : (L_micro : ℝ) = Real.exp ((K : ℝ) * τ) := Real.coe_toNNReal _ (Real.exp_nonneg _)
  have hL_ge1 : (1 : ℝ) ≤ L_micro :=
    hL_coe ▸ Real.one_le_exp (mul_nonneg (NNReal.coe_nonneg K) hτ_pos.le)
  have hL_pow : (L_micro : ℝ) ^ m ≤ Real.exp (K : ℝ) := by
    rw [hL_coe, ← Real.exp_natCast_mul, show (m : ℝ) * ((K : ℝ) * τ) =
        (K : ℝ) * ((m : ℝ) * τ) by ring,
      hmτ]
    exact Real.exp_le_exp.mpr (mul_le_of_le_one_right (NNReal.coe_nonneg K) hh_le1)
  set η_micro : ℝ := 3 * δ_err * τ
  have hη0 : 0 ≤ η_micro := by positivity
  have hprod_le : (m : ℝ) * (L_micro : ℝ) ^ m * η_micro ≤ h * Real.exp (K : ℝ) * (3 * δ_err) := by
    rw [show (m : ℝ) * (L_micro : ℝ) ^ m * η_micro =
      ((m : ℝ) * τ) * (L_micro : ℝ) ^ m * (3 * δ_err) by simp [η_micro]; ring, hmτ]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hL_pow hh_pos.le) (by positivity)
  have hv_bound : ∀ q ≤ m, ‖seqIter F_micro w q‖ ≤ R_big + M := fun q hqm ↦ by
    rw [hv_eq q]
    have hqτ : (q : ℝ) * τ ≤ 1 :=
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hqm) hτ_pos.le).trans (hmτ.symm ▸ hh_le1)
    have hdisp := norm_timeDependentHamiltonianFlow_sub_self_le (s := tk) (t := tk + (q : ℝ) * τ)
      hSusp hM (le_add_of_nonneg_right (by positivity)) w
    rw [add_sub_cancel_left] at hdisp
    have hwR : ‖w‖ ≤ R_big := mem_closedBall_zero_iff.mp hw
    have htri : ‖Φ tk (tk + (q : ℝ) * τ) w‖ ≤ ‖w‖ + ‖Φ tk (tk + (q : ℝ) * τ) w - w‖ := by
      simpa using norm_add_le w (Φ tk (tk + (q : ℝ) * τ) w - w)
    linarith [mul_le_mul_of_nonneg_left hqτ hM0]
  have hF_lip : ∀ q < m, LipschitzWith L_micro (F_micro q) := fun q _ ↦ by
    have hsub : tk + ((q + 1 : ℕ) : ℝ) * τ - (tk + (q : ℝ) * τ) = τ := by push_cast; ring
    have hlip := TauCeti.lipschitzWith_timeDependentFlow X hSusp
      (tk + (q : ℝ) * τ) (tk + ((q + 1 : ℕ) : ℝ) * τ)
    rwa [hsub, abs_of_nonneg hτ_pos.le] at hlip
  have hstep_micro : ∀ q < m, ∀ u ∈ Metric.closedBall 0 R₂, ‖S_τ u - F_micro q u‖ ≤ η_micro :=
    fun q hqm u hu ↦ by
      set sq := tk + (q : ℝ) * τ
      have hsq_add : sq + τ = tk + ((q + 1 : ℕ) : ℝ) * τ := by simp [sq]; ring
      have hq1_le : ((q + 1 : ℕ) : ℝ) * τ ≤ h :=
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hqm) hτ_pos.le).trans_eq hmτ
      have heuler1 := heuler_k hτ_pos.le hτ_le_τ₀ u hu
      have hpoly1 : ‖τ • ((canonicalSymplecticForm n).hamiltonianVectorField
            (ridgeSum ridges_k) u -
          (canonicalSymplecticForm n).hamiltonianVectorField (Hc tk) u)‖ ≤ δ_err * τ := by
        rw [norm_smul, Real.norm_of_nonneg hτ_pos.le, mul_comm, hpoly_eq]
        exact mul_le_mul_of_nonneg_right (hp_k u hu).le hτ_pos.le
      have heuler2 : ‖Φ sq (sq + τ) u -
          (u + τ • (canonicalSymplecticForm n).hamiltonianVectorField (Hc tk) u)‖ ≤ δ_err * τ := by
        refine norm_timeDependentHamiltonianFlow_sub_euler_le hSusp hτ_pos.le u fun r hr ↦ ?_
        have hqτ0 : (0 : ℝ) ≤ (q : ℝ) * τ := by positivity
        have hr_mem : r ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hr.1], by linarith [hr.2]⟩
        have hr_tk : |r - tk| < δ_uc := by
          rw [abs_of_nonneg (by linarith [hr.1])]; exact (by linarith [hr.2] : r - tk ≤ h).trans_lt
            hh_lt_uc
        have hMdisp_lt : ‖Φ sq r u - u‖ < min 1 δ_uc :=
          (norm_timeDependentHamiltonianFlow_sub_self_le hSusp hM hr.1 u).trans_lt <|
            (mul_le_mul_of_nonneg_left (by linarith [hr.1, hr.2] : r - sq ≤ h) hM0).trans_lt <|
              (mul_le_mul_of_nonneg_right (by linarith) hh_pos.le).trans_lt hMh_lt
        have hu_R₃ : u ∈ Metric.closedBall 0 R₃ :=
          closedBall_subset_closedBall (by linarith : R₂ ≤ R₃) hu
        have hΦu_R₃ : Φ sq r u ∈ Metric.closedBall 0 R₃ := by
          rw [mem_closedBall_zero_iff]
          have huR₂ : ‖u‖ ≤ R₂ := mem_closedBall_zero_iff.mp hu
          have htri : ‖Φ sq r u‖ ≤ ‖u‖ + ‖Φ sq r u - u‖ := by
            simpa using norm_add_le u (Φ sq r u - u)
          linarith [hMdisp_lt.trans_le (min_le_left 1 δ_uc)]
        have hp_dist : dist (r, Φ sq r u) (tk, u) < δ_uc := by
          rw [Prod.dist_eq, max_lt_iff]
          exact ⟨by simpa [Real.dist_eq] using hr_tk,
            by simpa [dist_eq_norm] using hMdisp_lt.trans_le (min_le_right 1 δ_uc)⟩
        have hlt := hδ_uc (r, Φ sq r u) ⟨hr_mem, hΦu_R₃⟩ (tk, u) ⟨htk_mem, hu_R₃⟩ hp_dist
        rw [dist_eq_norm] at hlt; exact hlt.le
      have hdecomp : S_τ u - F_micro q u =
          (S_τ u - (u + τ • (canonicalSymplecticForm n).hamiltonianVectorField
            (ridgeSum ridges_k) u)) +
          τ • ((canonicalSymplecticForm n).hamiltonianVectorField (ridgeSum ridges_k) u -
            (canonicalSymplecticForm n).hamiltonianVectorField (Hc tk) u) -
          (Φ sq (sq + τ) u -
            (u + τ • (canonicalSymplecticForm n).hamiltonianVectorField (Hc tk) u)) := by
        simp only [F_micro, ← hsq_add]; module
      have hsq_tau : C_k * τ ^ 2 ≤ δ_err * τ := by
        rw [_root_.sq, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hCτ_le hτ_pos.le
      rw [hdecomp]
      linarith [norm_sub_le
        ((S_τ u - (u + τ • (canonicalSymplecticForm n).hamiltonianVectorField
          (ridgeSum ridges_k) u)) +
          τ • ((canonicalSymplecticForm n).hamiltonianVectorField (ridgeSum ridges_k) u -
            (canonicalSymplecticForm n).hamiltonianVectorField (Hc tk) u))
        (Φ sq (sq + τ) u -
          (u + τ • (canonicalSymplecticForm n).hamiltonianVectorField (Hc tk) u)),
        norm_add_le
          (S_τ u - (u + τ • (canonicalSymplecticForm n).hamiltonianVectorField
            (ridgeSum ridges_k) u))
          (τ • ((canonicalSymplecticForm n).hamiltonianVectorField (ridgeSum ridges_k) u -
            (canonicalSymplecticForm n).hamiltonianVectorField (Hc tk) u))]
  have htele := discrete_lipschitz_telescoping (G := fun _ ↦ S_τ) hL_ge1
    (by linarith : (R_big + M) + 1 ≤ R₂) hη0 (hprod_le.trans_lt hbudget_macro) hv_bound hF_lip
    hstep_micro m le_rfl
  rw [seqIter_const, hv_eq m, hmτ] at htele
  exact htele.trans hprod_le

/-- **Approximation of compactly supported Hamiltonian flows by smooth four-fold Hénon layers**:
for any smooth time-dependent Hamiltonian `H : ℝ → EuclideanSpace ℝ (Fin n ⊕ Fin n) → ℝ` vanishing
for `R_H ≤ ‖z‖` (`0 < R_H`) on `t ∈ [0, 1]`, any trajectory family `ψ` with `ψ 0 = id` solving
Hamilton's ODE on `[0, 1]`, any phase-space shift `c`, any radius `R ≥ 0`, and any `ε > 0`, there
exists a finite list of smooth compactly supported four-fold Hénon layers uniformly approximating
`z ↦ ψ 1 z + c` within `ε` on `Metric.closedBall 0 R`. -/
theorem exists_henonComp_approx_compactSupport_hamiltonianFlow
    {H : ℝ → EuclideanSpace ℝ (Fin n ⊕ Fin n) → ℝ} {R_H : ℝ} (hRH : 0 < R_H)
    (hH : ContDiff ℝ ∞ (Function.uncurry H))
    (hsupp : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ z, R_H ≤ ‖z‖ → H t z = 0)
    {ψ : ℝ → EuclideanSpace ℝ (Fin n ⊕ Fin n) → EuclideanSpace ℝ (Fin n ⊕ Fin n)}
    (hψ0 : ∀ z, ψ 0 z = z)
    (hψ_ode : ∀ z, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun s ↦ ψ s z)
        ((canonicalSymplecticForm n).hamiltonianVectorField (H t) (ψ t z)) t)
    (c : EuclideanSpace ℝ (Fin n ⊕ Fin n)) {R : ℝ} (hR : 0 ≤ R) {ε : ℝ} (hε : 0 < ε) :
    ∃ layers : List ((EuclideanSpace ℝ (Fin n) → ℝ) × EuclideanSpace ℝ (Fin n)),
      (∀ p ∈ layers, ContDiff ℝ ∞ p.1 ∧ HasCompactSupport p.1) ∧
        ∀ z ∈ Metric.closedBall 0 R, ‖henonComp layers z - (ψ 1 z + c)‖ < ε := by
  let Hc := spacetimeCutoffHamiltonian hRH H
  let X := fun u y ↦ (canonicalSymplecticForm n).hamiltonianVectorField (Hc u) y
  have hHc_cd := contDiff_uncurry_spacetimeCutoffHamiltonian hRH hH
  obtain ⟨K, M, hM0, hSusp, hSlice, hM, hV_cd⟩ :=
    exists_lipschitz_and_bound_cutoffHamiltonian hRH hH
  let Φ := TauCeti.timeDependentFlow X hSusp
  have hψ1 : ∀ z, ψ 1 z = Φ 0 1 z := fun z ↦
    eq_cutoffFlow_on_Icc hRH hsupp hSusp hSlice hψ0 hψ_ode z ⟨zero_le_one, le_rfl⟩
  set R₁ : ℝ := R + M
  set R_big : ℝ := R₁ + 1
  have hR_big0 : 0 ≤ R_big := by positivity
  set E_K : ℝ := Real.exp (K : ℝ)
  have hEK_pos : 0 < E_K := Real.exp_pos _
  have hEK_ge1 : 1 ≤ E_K := Real.one_le_exp (NNReal.coe_nonneg K)
  set ε₀ : ℝ := min (1 / 2) (ε / 2)
  have hε₀_pos : 0 < ε₀ := lt_min (by norm_num) (half_pos hε)
  have hε₀_lt1 : ε₀ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hε₀_ltε : ε₀ < ε := (min_le_right _ _).trans_lt (half_lt_self hε)
  set δ_err : ℝ := ε₀ / (3 * E_K * E_K)
  have hδ_pos : 0 < δ_err := by positivity
  obtain ⟨δ_uc, hδ_uc_pos, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n ⊕ Fin n))
      (R_big + M + 2))).uniformContinuousOn_of_continuous hV_cd.continuous.continuousOn)
    δ_err hδ_pos
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (max (1 / δ_uc) ((M + 1) / min 1 δ_uc))
  let N : ℕ := N₀ + 1
  have hN_pos : 0 < N := Nat.succ_pos N₀
  have hN_cast_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  set h : ℝ := 1 / (N : ℝ)
  have hh_pos : 0 < h := by positivity
  have hh_le1 : h ≤ 1 := (div_le_iff₀ hN_cast_pos).mpr (by rw [one_mul]; exact_mod_cast hN_pos)
  have hNh : (N : ℝ) * h = 1 := mul_one_div_cancel hN_cast_pos.ne'
  have hh_lt_uc : h < δ_uc := (div_lt_iff₀ hN_cast_pos).mpr <|
    ((div_lt_iff₀ hδ_uc_pos).mp ((le_max_left _ _).trans_lt
      (hN₀.trans (Nat.cast_lt.mpr (Nat.lt_succ_self N₀))))).trans_eq (mul_comm _ _)
  have hMh_lt : (M + 1) * h < min 1 δ_uc := by
    have hmul := (div_lt_iff₀ (lt_min one_pos hδ_uc_pos)).mp ((le_max_right _ _).trans_lt
      (hN₀.trans (Nat.cast_lt.mpr (Nat.lt_succ_self N₀))))
    rw [show (M + 1) * h = (M + 1) / (N : ℝ) by ring]
    exact (div_lt_iff₀ hN_cast_pos).mpr (by linarith)
  have hbudget_macro : h * E_K * (3 * δ_err) < 1 := by
    have h1 : h * E_K * (3 * δ_err) ≤ ε₀ := by
      calc h * E_K * (3 * δ_err) ≤ 1 * E_K * (3 * δ_err) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh_le1 hEK_pos.le)
              (by positivity)
        _ ≤ E_K * E_K * (3 * δ_err) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hEK_ge1 hEK_pos.le)
              (by positivity)
        _ = ε₀ := by simp only [δ_err]; field_simp [hEK_pos.ne']
    exact h1.trans_lt hε₀_lt1
  have hmacro_step : ∀ k : Fin N,
      ∃ steps_k : List (ℝ × EuclideanSpace ℝ (Fin n ⊕ Fin n) × ℕ × ℝ),
        ∀ w ∈ Metric.closedBall 0 R_big,
          ‖ridgeFlowComp steps_k w - Φ ((k : ℝ) * h) (((k : ℕ) + 1 : ℝ) * h) w‖ ≤
            h * E_K * (3 * δ_err) := fun k ↦ by
    have hk1 : (k : ℝ) * h + h ≤ 1 := by
      calc (k : ℝ) * h + h = ((k : ℕ) + 1 : ℝ) * h := by ring
        _ ≤ (N : ℝ) * h := mul_le_mul_of_nonneg_right (by exact_mod_cast k.isLt) hh_pos.le
        _ = 1 := hNh
    obtain ⟨steps_k, hsteps_k⟩ := exists_macroStep_ridgeFlowComp_approx hHc_cd hM0 hSusp hM
      hR_big0 hh_pos hh_le1 hδ_pos hh_lt_uc hMh_lt hδ_uc hbudget_macro (by positivity) hk1
    exact ⟨steps_k, fun w hw ↦ by
      simpa [Φ, show (k : ℝ) * h + h = ((k : ℕ) + 1 : ℝ) * h by ring] using hsteps_k w hw⟩
  choose macroSteps hmacroSteps using hmacro_step
  let allSteps := (List.ofFn macroSteps).flatten
  set L_macro : ℝ≥0 := (Real.exp ((K : ℝ) * h)).toNNReal
  have hL_coe : (L_macro : ℝ) = Real.exp ((K : ℝ) * h) := Real.coe_toNNReal _ (Real.exp_nonneg _)
  have hL_ge1 : (1 : ℝ) ≤ L_macro :=
    hL_coe ▸ Real.one_le_exp (mul_nonneg (NNReal.coe_nonneg K) hh_pos.le)
  have hL_pow : (L_macro : ℝ) ^ N = E_K := by
    rw [hL_coe, ← Real.exp_natCast_mul,
      show (N : ℝ) * ((K : ℝ) * h) = (K : ℝ) * ((N : ℝ) * h) by ring, hNh, mul_one]
  set η_macro : ℝ := h * E_K * (3 * δ_err)
  have hmacro_total : (N : ℝ) * (L_macro : ℝ) ^ N * η_macro = ε₀ := by
    rw [hL_pow, show (N : ℝ) * E_K * η_macro = ((N : ℝ) * h) * (3 * E_K * E_K * δ_err) by
      simp [η_macro]; ring, hNh, one_mul]
    simp only [δ_err]; field_simp [hEK_pos.ne']
  let F_macro := fun q : ℕ ↦ Φ ((q : ℝ) * h) (((q + 1 : ℕ) : ℝ) * h)
  let G_macro := fun q : ℕ ↦ if hq : q < N then ridgeFlowComp (macroSteps ⟨q, hq⟩) else id
  have hv_macro_eq : ∀ z q, seqIter F_macro z q = Φ 0 ((q : ℝ) * h) z := fun z q ↦ by
    induction q with
    | zero => simp [seqIter, Φ, TauCeti.timeDependentFlow_self]
    | succ q ih =>
      rw [seqIter, ih]
      exact TauCeti.timeDependentFlow_trans X hSusp
        0 ((q : ℝ) * h) (((q + 1 : ℕ) : ℝ) * h) z
  have hall_approx : ∀ z ∈ Metric.closedBall 0 R, ‖ridgeFlowComp allSteps z - Φ 0 1 z‖ < ε :=
    fun z hz ↦ by
      have hzR : ‖z‖ ≤ R := mem_closedBall_zero_iff.mp hz
      have hv_bdd : ∀ q ≤ N, ‖seqIter F_macro z q‖ ≤ R₁ := fun q hqN ↦ by
        rw [hv_macro_eq z q]
        have hqh : (q : ℝ) * h ≤ 1 :=
          (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hqN) hh_pos.le).trans_eq hNh
        have hdisp := norm_timeDependentHamiltonianFlow_sub_self_le hSusp hM
          (by positivity : (0 : ℝ) ≤ (q : ℝ) * h) z
        rw [sub_zero] at hdisp
        have htri : ‖Φ 0 ((q : ℝ) * h) z‖ ≤ ‖z‖ + ‖Φ 0 ((q : ℝ) * h) z - z‖ := by
          simpa using norm_add_le z (Φ 0 ((q : ℝ) * h) z - z)
        linarith [mul_le_mul_of_nonneg_left hqh hM0]
      have hF_lip : ∀ q < N, LipschitzWith L_macro (F_macro q) := fun q _ ↦ by
        have hsub : ((q + 1 : ℕ) : ℝ) * h - (q : ℝ) * h = h := by push_cast; ring
        have hlip := TauCeti.lipschitzWith_timeDependentFlow X hSusp
          ((q : ℝ) * h) (((q + 1 : ℕ) : ℝ) * h)
        rwa [hsub, abs_of_nonneg hh_pos.le] at hlip
      have hstep : ∀ q < N, ∀ y ∈ Metric.closedBall 0 R_big, ‖G_macro q y - F_macro q y‖ ≤
          η_macro := fun q hqN y hy ↦ by
        simp only [G_macro, hqN, ↓reduceDIte, F_macro]
        simpa [Nat.cast_add, Nat.cast_one] using hmacroSteps ⟨q, hqN⟩ y hy
      have htele := discrete_lipschitz_telescoping hL_ge1 (le_rfl : R₁ + 1 ≤ R_big)
        (by positivity) (hmacro_total.trans_lt hε₀_lt1) hv_bdd hF_lip hstep N le_rfl
      rw [← ridgeFlowComp_ofFn_flatten, hv_macro_eq z N, hNh, hmacro_total] at htele
      exact htele.trans_lt hε₀_ltε
  obtain ⟨layers₀, hlayers₀_props, hlayers₀_eq⟩ :=
    exists_henonComp_eq_ridgeFlowComp_on_closedBall allSteps hR
  obtain ⟨B_end, hB_end⟩ := ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n ⊕ Fin n)) R).image
    (contDiff_infty_henonComp fun p hp ↦ (hlayers₀_props p hp).1).continuous)
      |>.isBounded.subset_closedBall 0
  obtain ⟨V_c, η_c, hVc_smooth, hVc_cpt, hVc_eq⟩ :=
    exists_henonLayer_eq_add_const_on_closedBall (le_max_left 0 B_end) c
  refine ⟨layers₀ ++ [(V_c, η_c)], ?_, fun z hz ↦ ?_⟩
  · intro p hp
    exact (List.mem_append.mp hp).elim (hlayers₀_props p) fun hp₁ ↦
      (List.mem_singleton.mp hp₁) ▸ ⟨hVc_smooth, hVc_cpt⟩
  · have hw_end : henonComp layers₀ z ∈ Metric.closedBall 0 (max 0 B_end) :=
      closedBall_subset_closedBall (le_max_right 0 B_end) (hB_end (mem_image_of_mem _ hz))
    rw [henonComp_append, Function.comp_apply, henonComp_singleton, hVc_eq _ hw_end,
      hlayers₀_eq z hz, hψ1 z, add_sub_add_right_eq_sub]
    exact hall_approx z hz

end CompactSupportFlowApprox

end Dynamics
