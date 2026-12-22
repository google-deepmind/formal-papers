module

public import PaperLib.Dynamics.Flow.Fenichel.SpectralSplitting

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.LinearAlgebra.Dimension.Finrank
import TauCeti.Analysis.Calculus.ImplicitFunction.Basic
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Intertwining

/-!
# Global Smooth Spectral Splittings for Normally Hyperbolic Equilibrium Manifolds

This module constructs global $C^\infty$ pairwise-orthogonal spectral splittings and
block-diagonal linear models on open neighborhoods of compact subsets $K_0 \subseteq M_0$ of
normally hyperbolic equilibrium submanifolds, under standard Lean axioms:

1. **Local smooth spectral splitting (`PaperLib.Dynamics.exists_smooth_spectral_splitting_nhds`)**:
   via the implicit function theorem on off-diagonal conjugations $S(A)^{-1} A S(A)$, local
   $C^\infty$ dependence of $(P_c^*, P_s^*, P_u^*)$ on $A$ near any $A_0$ with $A_0 P_{c,0} = 0$.
2. **Global smooth splitting (`PaperLib.Dynamics.SmoothFenichelSplitting` and
   `PaperLib.Dynamics.exists_smoothFenichelSplitting`)**:
   globally $C^\infty$ exact pairwise-orthogonal projections `Pc, Ps, Pu` and block-diagonal linear
   model `A₀` on an open neighborhood `W ⊇ K₀`, arbitrarily close to the exact splitting and
   Jacobian `DF` on `K₀`, with uniform exponential decay bounds on `W`.

## References

* N. Fenichel, *Geometric singular perturbation theory for ordinary differential equations*,
  J. Differential Equations **31** (1979), 53–98.
* C. Kuehn, *Multiple Time Scale Dynamics*, Applied Mathematical Sciences **191**,
  Springer, Cham, 2015, Chapter 3.
-/

public section

namespace PaperLib.Dynamics

open Set Filter Topology Metric ContinuousLinearMap
open scoped ContDiff

section GlobalSplitting

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Local smooth spectral splitting via block-diagonalization IFT**: if `A₀` has an exponential
trichotomy `(Pc₀, Ps₀, Pu₀)` with `A₀ * Pc₀ = 0`, then on an open neighborhood `U` of `A₀` in
`E →L[ℝ] E` there exist $C^\infty$ maps `Pc, Ps, Pu : (E →L[ℝ] E) → (E →L[ℝ] E)` and uniform
constants `Kc', Kh', α' > 0` such that `Pc A₀ = Pc₀`, `Ps A₀ = Ps₀`, `Pu A₀ = Pu₀`, and every
`A ∈ U` satisfies `HasExponentialTrichotomy A (Pc A) (Ps A) (Pu A) Kc' Kh' (α' / 2) α'`. -/
theorem exists_smooth_spectral_splitting_nhds
    {A₀ Pc₀ Ps₀ Pu₀ : E →L[ℝ] E} {Kc₀ Kh₀ γ₀ α₀ : ℝ}
    (htri₀ : _root_.Dynamics.HasExponentialTrichotomy A₀ Pc₀ Ps₀ Pu₀ Kc₀ Kh₀ γ₀ α₀)
    (hA₀Pc₀ : A₀ * Pc₀ = 0) :
    ∃ (U : Set (E →L[ℝ] E)) (Pc Ps Pu : (E →L[ℝ] E) → (E →L[ℝ] E)) (Kc' Kh' α' : ℝ),
      IsOpen U ∧ A₀ ∈ U ∧ 0 < Kc' ∧ 0 < Kh' ∧ 0 < α' ∧
      ContDiffOn ℝ ∞ Pc U ∧ ContDiffOn ℝ ∞ Ps U ∧ ContDiffOn ℝ ∞ Pu U ∧
      Pc A₀ = Pc₀ ∧ Ps A₀ = Ps₀ ∧ Pu A₀ = Pu₀ ∧
      ∀ A ∈ U, _root_.Dynamics.HasExponentialTrichotomy A (Pc A) (Ps A) (Pu A)
        Kc' Kh' (α' / 2) α' := by
  let R := E →L[ℝ] E
  rcases htri₀ with ⟨hPc₀, hPs₀, hPu₀, hcs₀, hsc₀, hcu₀, huc₀, hsu₀, hus₀, hsum₀,
    hcA₀, hsA₀, huA₀, hKc₀, hKh₀, hγ₀, hγα₀, hbc₀, hbs₀, hbu₀⟩
  have hα₀ : 0 < α₀ := lt_of_le_of_lt hγ₀ hγα₀
  -- Off-diagonal subspace `OffDiag = {X | Pc₀ X Pc₀ = 0 ∧ Ps₀ X Ps₀ = 0 ∧ Pu₀ X Pu₀ = 0}`
  let OffDiag : Submodule ℝ R :=
    { carrier := {X : R | Pc₀ * X * Pc₀ = 0 ∧ Ps₀ * X * Ps₀ = 0 ∧ Pu₀ * X * Pu₀ = 0}
      zero_mem' := by simp
      add_mem' := fun {X Y} hX hY ↦ by
        refine ⟨?_, ?_, ?_⟩
        · rw [mul_add, add_mul, hX.1, hY.1, add_zero]
        · rw [mul_add, add_mul, hX.2.1, hY.2.1, add_zero]
        · rw [mul_add, add_mul, hX.2.2, hY.2.2, add_zero]
      smul_mem' := fun c {X} hX ↦ by
        refine ⟨?_, ?_, ?_⟩
        · rw [mul_smul_comm, smul_mul_assoc, hX.1, smul_zero]
        · rw [mul_smul_comm, smul_mul_assoc, hX.2.1, smul_zero]
        · rw [mul_smul_comm, smul_mul_assoc, hX.2.2, smul_zero] }
  let offDiagFun : R → R := fun B ↦ B - Pc₀ * B * Pc₀ - Ps₀ * B * Ps₀ - Pu₀ * B * Pu₀
  have hoff_mem : ∀ B : R, offDiagFun B ∈ OffDiag := fun B ↦ by
    have hdiag_idem : ∀ P : R, IsIdempotentElem P → P * (P * B * P) * P = P * B * P := by
      intro P hP
      calc
        P * (P * B * P) * P = (P * P) * B * (P * P) := by noncomm_ring
        _ = P * B * P := by rw [hP.eq]
    have hdiag_zero : ∀ P Q : R, P * Q = 0 → P * (Q * B * Q) * P = 0 := by
      intro P Q hPQ
      calc
        P * (Q * B * Q) * P = (P * Q) * B * (Q * P) := by noncomm_ring
        _ = 0 := by rw [hPQ, zero_mul, zero_mul]
    refine ⟨?_, ?_, ?_⟩
    · dsimp [offDiagFun]
      simp only [mul_sub, sub_mul]
      rw [hdiag_idem Pc₀ hPc₀, hdiag_zero Pc₀ Ps₀ hcs₀, hdiag_zero Pc₀ Pu₀ hcu₀,
        sub_self, sub_zero, sub_zero]
    · dsimp [offDiagFun]
      simp only [mul_sub, sub_mul]
      rw [hdiag_zero Ps₀ Pc₀ hsc₀, hdiag_idem Ps₀ hPs₀, hdiag_zero Ps₀ Pu₀ hsu₀]
      simp only [sub_zero, sub_self]
    · dsimp [offDiagFun]
      simp only [mul_sub, sub_mul]
      rw [hdiag_zero Pu₀ Pc₀ huc₀, hdiag_zero Pu₀ Ps₀ hus₀, hdiag_idem Pu₀ hPu₀]
      simp only [sub_zero, sub_self]
  let offDiagProj : R →L[ℝ] OffDiag :=
    LinearMap.toContinuousLinearMap
      { toFun := fun B ↦ ⟨offDiagFun B, hoff_mem B⟩
        map_add' := fun B₁ B₂ ↦ by
          apply Subtype.ext; dsimp [offDiagFun]
          simp only [mul_add, add_mul]; abel
        map_smul' := fun c B ↦ by
          apply Subtype.ext; dsimp [offDiagFun]
          simp only [smul_sub, mul_smul_comm, smul_mul_assoc] }
  let incl : OffDiag →L[ℝ] R := OffDiag.subtypeL
  let Φ : R × OffDiag → OffDiag :=
    fun p ↦ offDiagProj (Ring.inverse (1 + incl p.2) * p.1 * (1 + incl p.2))
  let S : Set (R × OffDiag) := {p : R × OffDiag | IsUnit (1 + incl p.2)}
  have hS_open : IsOpen S :=
    Units.isOpen.preimage (continuous_const.add (incl.continuous.comp continuous_snd))
  have hptS : (A₀, (0 : OffDiag)) ∈ S := by
    change IsUnit (1 + incl 0)
    rw [map_zero, add_zero]
    exact isUnit_one
  have hΦ_cd : ContDiffOn ℝ ∞ Φ S := by
    intro p hp
    rcases hp with ⟨u, hu⟩
    have h1X : ContDiffAt ℝ ∞ (fun q : R × OffDiag ↦ 1 + incl q.2) p :=
      contDiffAt_const.add (incl.contDiff.contDiffAt.comp p contDiffAt_snd)
    have hinv_at : ContDiffAt ℝ ∞ Ring.inverse (1 + incl p.2) :=
      hu ▸ contDiffAt_ringInverse (𝕜 := ℝ) (n := ∞) u
    have hinv : ContDiffAt ℝ ∞ (fun q : R × OffDiag ↦ Ring.inverse (1 + incl q.2)) p :=
      ContDiffAt.comp (g := Ring.inverse) p hinv_at h1X
    have hprod : ContDiffAt ℝ ∞
        (fun q : R × OffDiag ↦ Ring.inverse (1 + incl q.2) * q.1 * (1 + incl q.2)) p :=
      (hinv.mul contDiffAt_fst).mul h1X
    exact (offDiagProj.contDiff.contDiffAt.comp p hprod).contDiffWithinAt
  have hΦ0 : Φ (A₀, 0) = 0 := by
    apply Subtype.ext
    have h10 : (1 : R) + incl 0 = 1 := by rw [map_zero, add_zero]
    change offDiagFun (Ring.inverse (1 + incl 0) * A₀ * (1 + incl 0)) = 0
    rw [h10, Ring.inverse_one, one_mul, mul_one]
    have hA₀_diag : Pc₀ * A₀ * Pc₀ + Ps₀ * A₀ * Ps₀ + Pu₀ * A₀ * Pu₀ = A₀ := by
      have hc : Pc₀ * A₀ * Pc₀ = A₀ * Pc₀ := by rw [← hcA₀.eq, mul_assoc, hPc₀.eq]
      have hs : Ps₀ * A₀ * Ps₀ = A₀ * Ps₀ := by rw [← hsA₀.eq, mul_assoc, hPs₀.eq]
      have hu : Pu₀ * A₀ * Pu₀ = A₀ * Pu₀ := by rw [← huA₀.eq, mul_assoc, hPu₀.eq]
      rw [hc, hs, hu, ← mul_add, ← mul_add, hsum₀, mul_one]
    dsimp [offDiagFun]
    rw [sub_sub, sub_sub, ← add_assoc, hA₀_diag, sub_self]
  let L : OffDiag →L[ℝ] OffDiag :=
    LinearMap.toContinuousLinearMap
      { toFun := fun H ↦ offDiagProj (A₀ * incl H - incl H * A₀)
        map_add' := fun H₁ H₂ ↦ by
          rw [map_add, mul_add, add_mul, ← map_add]
          congr 1; abel
        map_smul' := fun c H ↦ by
          rw [map_smul, mul_smul_comm, smul_mul_assoc, ← smul_sub, map_smul]; rfl }
  have hD₂Φ : fderiv ℝ Φ (A₀, (0 : OffDiag)) ∘L ContinuousLinearMap.inr ℝ R OffDiag = L := by
    have h1X_d : HasFDerivAt (fun X : OffDiag ↦ 1 + incl X) incl 0 := by
      have h := (hasFDerivAt_const (1 : R) (0 : OffDiag)).add incl.hasFDerivAt
      rwa [zero_add] at h
    have hinv_d : HasFDerivAt (fun X : OffDiag ↦ Ring.inverse (1 + incl X)) (-incl) 0 := by
      have h1 : HasFDerivAt Ring.inverse
          (-ContinuousLinearMap.mulLeftRight ℝ R (1 : R) (1 : R)) (1 : R) := by
        simpa using (hasFDerivAt_ringInverse (𝕜 := ℝ) (1 : Rˣ))
      have h1' : HasFDerivAt Ring.inverse
          (-ContinuousLinearMap.mulLeftRight ℝ R (1 : R) (1 : R)) (1 + incl 0) := by
        rwa [map_zero, add_zero]
      have h3 : HasFDerivAt (fun X : OffDiag ↦ Ring.inverse (1 + incl X))
          ((-ContinuousLinearMap.mulLeftRight ℝ R (1 : R) (1 : R)) ∘L incl) 0 :=
        HasFDerivAt.comp (g := Ring.inverse) (f := fun X : OffDiag ↦ 1 + incl X) 0 h1' h1X_d
      have hder : (-ContinuousLinearMap.mulLeftRight ℝ R (1 : R) (1 : R)) ∘L incl = -incl := by
        apply ContinuousLinearMap.ext; intro H; simp
      rwa [hder] at h3
    have hmul_d : HasFDerivAt (fun X : OffDiag ↦ Ring.inverse (1 + incl X) * A₀ * (1 + incl X))
        ((ContinuousLinearMap.mul ℝ R).isBoundedBilinearMap.deriv (A₀, (1 : R)) ∘L
          (((ContinuousLinearMap.mul ℝ R).isBoundedBilinearMap.deriv ((1 : R), A₀) ∘L
            ((-incl).prod (0 : OffDiag →L[ℝ] R))).prod incl)) 0 := by
      have hleft_raw := ((ContinuousLinearMap.mul ℝ R).isBoundedBilinearMap.hasFDerivAt
        (Ring.inverse (1 + incl 0), A₀)).comp 0 (hinv_d.prodMk (hasFDerivAt_const A₀ 0))
      have hleft : HasFDerivAt (fun X : OffDiag ↦ Ring.inverse (1 + incl X) * A₀)
          ((ContinuousLinearMap.mul ℝ R).isBoundedBilinearMap.deriv ((1 : R), A₀) ∘L
            ((-incl).prod (0 : OffDiag →L[ℝ] R))) 0 := by
        rwa [map_zero, add_zero, Ring.inverse_one] at hleft_raw
      have hfull_raw := ((ContinuousLinearMap.mul ℝ R).isBoundedBilinearMap.hasFDerivAt
        (Ring.inverse (1 + incl 0) * A₀, 1 + incl 0)).comp 0 (hleft.prodMk h1X_d)
      rwa [map_zero, add_zero, Ring.inverse_one, one_mul] at hfull_raw
    have hcomp_d : HasFDerivAt (fun X : OffDiag ↦ Φ (A₀, X)) L 0 := by
      have h := offDiagProj.hasFDerivAt.comp 0 hmul_d
      have hL_eq : offDiagProj.comp
          ((ContinuousLinearMap.mul ℝ R).isBoundedBilinearMap.deriv (A₀, (1 : R)) ∘L
            (((ContinuousLinearMap.mul ℝ R).isBoundedBilinearMap.deriv ((1 : R), A₀) ∘L
              ((-incl).prod (0 : OffDiag →L[ℝ] R))).prod incl)) = L := by
        apply ContinuousLinearMap.ext; intro H
        change offDiagProj (A₀ * incl H + ((1 : R) * (0 : R) + (-incl H) * A₀) * 1) =
          offDiagProj (A₀ * incl H - incl H * A₀)
        congr 1
        simp [sub_eq_add_neg]
      rw [hL_eq] at h
      exact h
    have h2 : HasFDerivAt (fun X : OffDiag ↦ Φ (A₀, X))
        (fderiv ℝ Φ (A₀, (0 : OffDiag)) ∘L ContinuousLinearMap.inr ℝ R OffDiag) 0 := by
      have hd := (hΦ_cd.contDiffAt (hS_open.mem_nhds hptS)).differentiableAt (by simp)
        |>.hasFDerivAt
      have hinr : HasFDerivAt (fun X : OffDiag ↦ (A₀, X))
          (ContinuousLinearMap.inr ℝ R OffDiag) 0 :=
        (hasFDerivAt_const A₀ (0 : OffDiag)).prodMk (hasFDerivAt_id (0 : OffDiag))
      exact hd.comp 0 hinr
    exact h2.unique hcomp_d
  have hL_inj : Function.Injective L := by
    intro H₁ H₂ hH
    have hsub : L (H₁ - H₂) = 0 := by rw [map_sub, hH, sub_self]
    let X : R := incl (H₁ - H₂)
    have hX_off : Pc₀ * X * Pc₀ = 0 ∧ Ps₀ * X * Ps₀ = 0 ∧ Pu₀ * X * Pu₀ = 0 := (H₁ - H₂).property
    have hAX_off : A₀ * X - X * A₀ ∈ OffDiag := by
      have hcomm_off : ∀ P : R, Commute A₀ P → P * X * P = 0 →
          P * (A₀ * X - X * A₀) * P = 0 := by
        intro P hAP hPXP
        have ht1 : P * (A₀ * X) * P = A₀ * (P * X * P) := by
          rw [← mul_assoc P A₀ X, hAP.symm.eq]; noncomm_ring
        have ht2 : P * (X * A₀) * P = (P * X * P) * A₀ := by
          calc
            P * (X * A₀) * P = (P * X) * (A₀ * P) := by noncomm_ring
            _ = (P * X) * (P * A₀) := by rw [hAP.eq]
            _ = (P * X * P) * A₀ := by noncomm_ring
        rw [mul_sub, sub_mul, ht1, ht2, hPXP, mul_zero, zero_mul, sub_self]
      exact ⟨hcomm_off Pc₀ hcA₀ hX_off.1, hcomm_off Ps₀ hsA₀ hX_off.2.1,
        hcomm_off Pu₀ huA₀ hX_off.2.2⟩
    have hcomm : Commute A₀ X := by
      have h0 : offDiagFun (A₀ * X - X * A₀) = 0 := congrArg Subtype.val hsub
      have hdiag0 : offDiagFun (A₀ * X - X * A₀) = A₀ * X - X * A₀ := by
        dsimp [offDiagFun]
        rw [hAX_off.1, hAX_off.2.1, hAX_off.2.2, sub_zero, sub_zero, sub_zero]
      rw [hdiag0] at h0
      exact sub_eq_zero.mp h0
    have hbc_pos : ∀ t ≥ 0, ∀ w,
        ‖NormedSpace.exp (t • A₀) (Pc₀ w)‖ ≤ Kc₀ * Real.exp (γ₀ * t) * ‖w‖ :=
      fun t ht w ↦ by simpa [abs_of_nonneg ht] using hbc₀ t w
    have hbc_neg : ∀ t ≥ 0, ∀ w,
        ‖NormedSpace.exp ((-t) • A₀) (Pc₀ w)‖ ≤ Kc₀ * Real.exp (γ₀ * t) * ‖w‖ :=
      fun t ht w ↦ by simpa [abs_neg, abs_of_nonneg ht] using hbc₀ (-t) w
    have hbu_neg : ∀ t ≥ 0, ∀ w,
        ‖NormedSpace.exp ((-t) • A₀) (Pu₀ w)‖ ≤ Kh₀ * Real.exp (-α₀ * t) * ‖w‖ :=
      fun t ht w ↦ by simpa [mul_neg, neg_mul] using hbu₀ (-t) (by linarith) w
    have hzero_neg {P Q : R} (hAP : Commute A₀ P) (hAQ : Commute A₀ Q)
        {C₁ C₂ r₁ r₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hr : r₁ + r₂ < 0)
        (hP : ∀ t ≥ 0, ∀ w, ‖NormedSpace.exp ((-t) • A₀) (P w)‖ ≤ C₁ * Real.exp (r₁ * t) * ‖w‖)
        (hQ : ∀ t ≥ 0, ∀ v, ‖NormedSpace.exp (t • A₀) (Q v)‖ ≤ C₂ * Real.exp (r₂ * t) * ‖v‖) :
        P * X * Q = 0 :=
      clm_mul_eq_zero_of_exp_decay (A := -A₀) hAP.neg_left hAQ.neg_left hcomm.neg_left
        hC₁ hC₂ hr (fun t ht w ↦ by simpa [smul_neg, neg_smul] using hP t ht w)
        (fun t ht v ↦ by simpa [smul_neg, neg_smul] using hQ t ht v)
    have hsc_X : Ps₀ * X * Pc₀ = 0 :=
      clm_mul_eq_zero_of_exp_decay hsA₀ hcA₀ hcomm hKh₀.le hKc₀.le (by linarith) hbs₀ hbc_neg
    have hsu_X : Ps₀ * X * Pu₀ = 0 :=
      clm_mul_eq_zero_of_exp_decay hsA₀ huA₀ hcomm hKh₀.le hKh₀.le (by linarith) hbs₀ hbu_neg
    have hcs_X : Pc₀ * X * Ps₀ = 0 :=
      hzero_neg hcA₀ hsA₀ hKc₀.le hKh₀.le (by linarith) hbc_neg hbs₀
    have hus_X : Pu₀ * X * Ps₀ = 0 :=
      hzero_neg huA₀ hsA₀ hKh₀.le hKh₀.le (by linarith) hbu_neg hbs₀
    have huc_X : Pu₀ * X * Pc₀ = 0 :=
      hzero_neg huA₀ hcA₀ hKh₀.le hKc₀.le (by linarith) hbu_neg hbc_pos
    have hcu_X : Pc₀ * X * Pu₀ = 0 :=
      clm_mul_eq_zero_of_exp_decay hcA₀ huA₀ hcomm hKc₀.le hKh₀.le (by linarith) hbc_pos hbu_neg
    have hX0 : X = 0 := by
      have h1 : X = (Pc₀ + Ps₀ + Pu₀) * X * (Pc₀ + Ps₀ + Pu₀) := by rw [hsum₀, one_mul, mul_one]
      rw [h1]
      simp only [add_mul, mul_add, hX_off.1, hX_off.2.1, hX_off.2.2,
        hsc_X, hsu_X, hcs_X, hus_X, huc_X, hcu_X, add_zero]
    exact sub_eq_zero.mp (Subtype.ext hX0)
  have hL_bij : Function.Bijective L.toLinearMap :=
    ⟨hL_inj, LinearMap.injective_iff_surjective.mp hL_inj⟩
  have hL_inv :
      (fderiv ℝ Φ (A₀, (0 : OffDiag)) ∘L ContinuousLinearMap.inr ℝ R OffDiag).IsInvertible := by
    rw [hD₂Φ]
    let e : OffDiag ≃L[ℝ] OffDiag :=
      (LinearEquiv.ofBijective L.toLinearMap hL_bij).toContinuousLinearEquiv
    exact ContinuousLinearMap.IsInvertible.of_inverse (g := (e.symm : OffDiag →L[ℝ] OffDiag))
      (ContinuousLinearMap.ext fun x ↦ e.apply_symm_apply x)
      (ContinuousLinearMap.ext fun x ↦ e.symm_apply_apply x)
  have hne0 : (∞ : ℕ∞ω) ≠ 0 := by simp
  have hΦ_at : ContDiffAt ℝ ∞ Φ (A₀, (0 : OffDiag)) := hΦ_cd.contDiffAt (hS_open.mem_nhds hptS)
  obtain ⟨W₀, hW₀_open, hA₀W₀, hX_cd⟩ :=
    hΦ_cd.exists_isOpen_contDiffOn_implicitFunction hS_open hptS hne0 hL_inv
  let Xf : R → OffDiag := hΦ_at.implicitFunction hne0 hL_inv
  have hXf0 : Xf A₀ = 0 := hΦ_at.implicitFunction_apply_self hne0 hL_inv
  have hXf_eq : ∀ᶠ A in 𝓝 A₀, Φ (A, Xf A) = 0 := by
    simpa [hΦ0] using hΦ_at.eventually_apply_implicitFunction hne0 hL_inv
  let Sf : R → R := fun A ↦ 1 + incl (Xf A)
  have hSf0 : Sf A₀ = 1 := by simp [Sf, hXf0]
  have hSf_cd : ContDiffOn ℝ ∞ Sf W₀ :=
    contDiffOn_const.add (incl.contDiff.contDiffOn.comp hX_cd fun _ _ ↦ mem_univ _)
  have hSf_cont0 : ContinuousAt Sf A₀ := hSf_cd.continuousOn.continuousAt (hW₀_open.mem_nhds hA₀W₀)
  have hSf_unit : ∀ᶠ A in 𝓝 A₀, IsUnit (Sf A) := by
    have h1 : ∀ᶠ y : R in 𝓝 1, IsUnit y := Units.isOpen.mem_nhds isUnit_one
    exact hSf_cont0.eventually (by rwa [hSf0])
  let Pc : R → R := fun A ↦ Sf A * Pc₀ * Ring.inverse (Sf A)
  let Ps : R → R := fun A ↦ Sf A * Ps₀ * Ring.inverse (Sf A)
  let Pu : R → R := fun A ↦ Sf A * Pu₀ * Ring.inverse (Sf A)
  have hPc_A₀ : Pc A₀ = Pc₀ := by simp [Pc, hSf0, Ring.inverse_one]
  have hPs_A₀ : Ps A₀ = Ps₀ := by simp [Ps, hSf0, Ring.inverse_one]
  have hPu_A₀ : Pu A₀ = Pu₀ := by simp [Pu, hSf0, Ring.inverse_one]
  let W₁ : Set R := W₀ ∩ {A : R | IsUnit (Sf A)}
  have hW₁_open : IsOpen W₁ :=
    hSf_cd.continuousOn.isOpen_inter_preimage hW₀_open Units.isOpen
  have hA₀W₁ : A₀ ∈ W₁ := ⟨hA₀W₀, by simp [hSf0]⟩
  have hSinv_cd : ContDiffOn ℝ ∞ (fun A ↦ Ring.inverse (Sf A)) W₁ := fun A hA ↦ by
    rcases hA.2 with ⟨u, hu⟩
    have hinv_at : ContDiffAt ℝ ∞ Ring.inverse (Sf A) :=
      hu ▸ contDiffAt_ringInverse (𝕜 := ℝ) (n := ∞) u
    exact (hinv_at.comp A (hSf_cd.contDiffAt (hW₀_open.mem_nhds hA.1))).contDiffWithinAt
  have hPc_cd : ContDiffOn ℝ ∞ Pc W₁ :=
    ((hSf_cd.mono inter_subset_left).mul contDiffOn_const).mul hSinv_cd
  have hPs_cd : ContDiffOn ℝ ∞ Ps W₁ :=
    ((hSf_cd.mono inter_subset_left).mul contDiffOn_const).mul hSinv_cd
  have hPu_cd : ContDiffOn ℝ ∞ Pu W₁ :=
    ((hSf_cd.mono inter_subset_left).mul contDiffOn_const).mul hSinv_cd
  have halg_ev : ∀ᶠ A in 𝓝 A₀,
      IsIdempotentElem (Pc A) ∧ IsIdempotentElem (Ps A) ∧ IsIdempotentElem (Pu A) ∧
      Pc A * Ps A = 0 ∧ Ps A * Pc A = 0 ∧ Pc A * Pu A = 0 ∧ Pu A * Pc A = 0 ∧
      Ps A * Pu A = 0 ∧ Pu A * Ps A = 0 ∧ Pc A + Ps A + Pu A = 1 ∧
      Commute A (Pc A) ∧ Commute A (Ps A) ∧ Commute A (Pu A) := by
    filter_upwards [hSf_unit, hXf_eq] with A hAu hΦA
    rcases hAu with ⟨u, hu⟩
    have hinv : Ring.inverse (Sf A) = (u⁻¹ : Rˣ) := by rw [← hu, Ring.inverse_unit]
    have hconj_mul : ∀ Q₁ Q₂ : R,
        (Sf A * Q₁ * Ring.inverse (Sf A)) * (Sf A * Q₂ * Ring.inverse (Sf A)) =
          Sf A * (Q₁ * Q₂) * Ring.inverse (Sf A) := fun Q₁ Q₂ ↦ by
      rw [hinv, ← hu]
      simp only [mul_assoc, Units.inv_mul_cancel_left]
    have hB_comm : ∀ Q : R, Commute (Ring.inverse (Sf A) * A * Sf A) Q →
        Commute A (Sf A * Q * Ring.inverse (Sf A)) := fun Q hQ ↦ by
      rw [Commute, SemiconjBy] at hQ ⊢
      have h1 := congrArg (fun Z ↦ (u : R) * Z * (u⁻¹ : Rˣ)) hQ
      rw [hinv, ← hu] at h1 ⊢
      simpa only [mul_assoc, Units.inv_mul_cancel_left, Units.mul_inv_cancel_left,
        Units.mul_inv, mul_one] using h1
    let B : R := Ring.inverse (Sf A) * A * Sf A
    have hB_diag : B = Pc₀ * B * Pc₀ + Ps₀ * B * Ps₀ + Pu₀ * B * Pu₀ := by
      have h0 : offDiagFun B = 0 := congrArg Subtype.val hΦA
      dsimp [offDiagFun] at h0
      rw [sub_sub, sub_sub, ← add_assoc] at h0
      exact sub_eq_zero.mp h0
    have hB_comm_blk : ∀ P Q₁ Q₂ : R, IsIdempotentElem P →
        P * Q₁ = 0 → Q₁ * P = 0 → P * Q₂ = 0 → Q₂ * P = 0 →
        Commute (P * B * P + Q₁ * B * Q₁ + Q₂ * B * Q₂) P := by
      intro P Q₁ Q₂ hP hPQ₁ hQ₁P hPQ₂ hQ₂P
      rw [Commute, SemiconjBy]
      have hL1 : (P * B * P) * P = P * B * P := by rw [mul_assoc, hP.eq]
      have hL2 : (Q₁ * B * Q₁) * P = 0 := by rw [mul_assoc, hQ₁P, mul_zero]
      have hL3 : (Q₂ * B * Q₂) * P = 0 := by rw [mul_assoc, hQ₂P, mul_zero]
      have hR1 : P * (P * B * P) = P * B * P := by rw [← mul_assoc, ← mul_assoc, hP.eq]
      have hR2 : P * (Q₁ * B * Q₁) = 0 := by rw [← mul_assoc, ← mul_assoc, hPQ₁, zero_mul, zero_mul]
      have hR3 : P * (Q₂ * B * Q₂) = 0 := by rw [← mul_assoc, ← mul_assoc, hPQ₂, zero_mul, zero_mul]
      simp only [add_mul, mul_add, hL1, hL2, hL3, hR1, hR2, hR3, add_zero]
    have hB_c : Commute B Pc₀ := by
      rw [hB_diag]
      exact hB_comm_blk Pc₀ Ps₀ Pu₀ hPc₀ hcs₀ hsc₀ hcu₀ huc₀
    have hB_s : Commute B Ps₀ := by
      have hdiag' : B = Ps₀ * B * Ps₀ + Pc₀ * B * Pc₀ + Pu₀ * B * Pu₀ := by
        nth_rw 1 [hB_diag]; abel
      rw [hdiag']
      exact hB_comm_blk Ps₀ Pc₀ Pu₀ hPs₀ hsc₀ hcs₀ hsu₀ hus₀
    have hB_u : Commute B Pu₀ := by
      have hdiag' : B = Pu₀ * B * Pu₀ + Pc₀ * B * Pc₀ + Ps₀ * B * Ps₀ := by
        nth_rw 1 [hB_diag]; abel
      rw [hdiag']
      exact hB_comm_blk Pu₀ Pc₀ Ps₀ hPu₀ huc₀ hcu₀ hus₀ hsu₀
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hB_comm Pc₀ hB_c, hB_comm Ps₀ hB_s,
      hB_comm Pu₀ hB_u⟩
    · change Pc A * Pc A = Pc A; simp only [Pc, hconj_mul, hPc₀.eq]
    · change Ps A * Ps A = Ps A; simp only [Ps, hconj_mul, hPs₀.eq]
    · change Pu A * Pu A = Pu A; simp only [Pu, hconj_mul, hPu₀.eq]
    · simp only [Pc, Ps, hconj_mul, hcs₀, mul_zero, zero_mul]
    · simp only [Pc, Ps, hconj_mul, hsc₀, mul_zero, zero_mul]
    · simp only [Pc, Pu, hconj_mul, hcu₀, mul_zero, zero_mul]
    · simp only [Pc, Pu, hconj_mul, huc₀, mul_zero, zero_mul]
    · simp only [Ps, Pu, hconj_mul, hsu₀, mul_zero, zero_mul]
    · simp only [Ps, Pu, hconj_mul, hus₀, mul_zero, zero_mul]
    · change Sf A * Pc₀ * Ring.inverse (Sf A) + Sf A * Ps₀ * Ring.inverse (Sf A) +
        Sf A * Pu₀ * Ring.inverse (Sf A) = 1
      rw [← add_mul, ← add_mul, ← mul_add, ← mul_add, hsum₀, mul_one, hinv, ← hu, Units.mul_inv]
  obtain ⟨Ks', αs', hKs', hαs', hdec_s⟩ := exists_uniform_exp_decay_of_cont
    (B := id) (P := Ps) continuousAt_id (hPs_cd.continuousOn.continuousAt (hW₁_open.mem_nhds hA₀W₁))
    (halg_ev.mono fun _ h ↦ h.2.1) (halg_ev.mono fun _ h ↦ h.2.2.2.2.2.2.2.2.2.2.2.1)
    hKh₀ hα₀ (by simpa [hPs_A₀] using hbs₀)
  obtain ⟨Ku', αu', hKu', hαu', hdec_u⟩ := exists_uniform_exp_decay_of_cont
    (B := fun A : R ↦ -A) (P := Pu) continuousAt_id.neg
    (hPu_cd.continuousOn.continuousAt (hW₁_open.mem_nhds hA₀W₁))
    (halg_ev.mono fun _ h ↦ h.2.2.1)
    (halg_ev.mono fun _ h ↦ h.2.2.2.2.2.2.2.2.2.2.2.2.neg_left)
    hKh₀ hα₀ (fun t ht v ↦ by
      simpa [hPu_A₀, smul_neg, neg_smul, mul_neg, neg_mul] using hbu₀ (-t) (by linarith) v)
  let α' : ℝ := min αs' αu'
  have hα'_pos : 0 < α' := lt_min hαs' hαu'
  let Kh' : ℝ := max Ks' Ku'
  have hKh'_pos : 0 < Kh' := lt_max_of_lt_left hKs'
  let Kc' : ℝ := ‖Pc₀‖ + 1
  have hKc'_pos : 0 < Kc' := by positivity
  have hPc_cont0 : ContinuousAt Pc A₀ := hPc_cd.continuousOn.continuousAt (hW₁_open.mem_nhds hA₀W₁)
  have hAPc_small : ∀ᶠ A in 𝓝 A₀, ‖A * Pc A‖ < α' / 2 := by
    have hcont : ContinuousAt (fun A : R ↦ A * Pc A) A₀ := continuousAt_id.mul hPc_cont0
    have h0 : ‖A₀ * Pc A₀‖ < α' / 2 := by rw [hPc_A₀, hA₀Pc₀, norm_zero]; positivity
    exact hcont.norm.eventually (gt_mem_nhds h0)
  have hPc_norm : ∀ᶠ A in 𝓝 A₀, ‖Pc A‖ < Kc' := by
    have h0 : ‖Pc A₀‖ < Kc' := by rw [hPc_A₀]; dsimp [Kc']; linarith
    exact hPc_cont0.norm.eventually (gt_mem_nhds h0)
  have hα'_le_s : α' ≤ αs' := min_le_left αs' αu'
  have hα'_le_u : α' ≤ αu' := min_le_right αs' αu'
  have hKs'_le : Ks' ≤ Kh' := le_max_left Ks' Ku'
  have hKu'_le : Ku' ≤ Kh' := le_max_right Ks' Ku'
  have hall : ∀ᶠ A in 𝓝 A₀, A ∈ W₁ ∧
      _root_.Dynamics.HasExponentialTrichotomy A (Pc A) (Ps A) (Pu A) Kc' Kh' (α' / 2) α' := by
    filter_upwards [hW₁_open.mem_nhds hA₀W₁, halg_ev, hdec_s, hdec_u, hAPc_small, hPc_norm]
      with A hAW₁ halg hds hdu hAPc hPcb
    refine ⟨hAW₁, halg.1, halg.2.1, halg.2.2.1, halg.2.2.2.1, halg.2.2.2.2.1, halg.2.2.2.2.2.1,
      halg.2.2.2.2.2.2.1, halg.2.2.2.2.2.2.2.1, halg.2.2.2.2.2.2.2.2.1,
      halg.2.2.2.2.2.2.2.2.2.1, halg.2.2.2.2.2.2.2.2.2.2.1, halg.2.2.2.2.2.2.2.2.2.2.2.1,
      halg.2.2.2.2.2.2.2.2.2.2.2.2, hKc'_pos, hKh'_pos, by positivity, half_lt_self hα'_pos,
      ?_, ?_, ?_⟩
    · intro t v
      let +nondep : NormedAlgebra ℚ (E →L[ℝ] E) := .restrictScalars ℚ ℝ _
      have hcomm : Commute (A * Pc A) (Pc A) :=
        halg.2.2.2.2.2.2.2.2.2.2.1.mul_left (Commute.refl (Pc A))
      have hsc : SemiconjBy (Pc A) (t • (A * Pc A)) (t • A) := by
        have hBP : (A * Pc A) * Pc A = A * Pc A := by rw [mul_assoc, halg.1.eq]
        exact (hcomm.smul_left t).eq.symm.trans (by rw [smul_mul_assoc, smul_mul_assoc, hBP])
      have hexp : NormedSpace.exp (t • A) * Pc A = NormedSpace.exp (t • (A * Pc A)) * Pc A := by
        rw [← hsc.exp_right.eq, (hcomm.smul_left t).exp_left.eq]
      rw [← mul_apply_eq_comp, hexp, mul_apply_eq_comp]
      have h1 : ‖NormedSpace.exp (t • (A * Pc A))‖ ≤ Real.exp (α' / 2 * |t|) := by
        refine (TauCeti.norm_exp_le_exp_norm ContinuousLinearMap.norm_id_le _).trans
          (Real.exp_le_exp.mpr ?_)
        rw [norm_smul, Real.norm_eq_abs, mul_comm]
        exact mul_le_mul_of_nonneg_right hAPc.le (abs_nonneg t)
      calc
        ‖NormedSpace.exp (t • (A * Pc A)) (Pc A v)‖
            ≤ ‖NormedSpace.exp (t • (A * Pc A))‖ * ‖Pc A v‖ :=
              ContinuousLinearMap.le_opNorm _ _
        _ ≤ Real.exp (α' / 2 * |t|) * (Kc' * ‖v‖) :=
              mul_le_mul h1 ((Pc A).le_opNorm v |>.trans
                (mul_le_mul_of_nonneg_right hPcb.le (norm_nonneg v)))
                (norm_nonneg _) (Real.exp_nonneg _)
        _ = Kc' * Real.exp (α' / 2 * |t|) * ‖v‖ := by ring
    · intro t ht v
      have hexp_le : -αs' * t ≤ -α' * t := mul_le_mul_of_nonneg_right (neg_le_neg hα'_le_s) ht
      refine (hds t ht v).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg v))
      exact mul_le_mul hKs'_le (Real.exp_le_exp.mpr hexp_le) (Real.exp_nonneg _) hKh'_pos.le
    · intro t ht v
      have h1 := hdu (-t) (by linarith) v
      rw [show (-t) • (-A) = t • A by rw [neg_smul_neg]] at h1
      have hexp_le : -αu' * (-t) ≤ α' * t := by
        have ht' : 0 ≤ -t := neg_nonneg.mpr ht
        have := mul_le_mul_of_nonneg_right (neg_le_neg hα'_le_u) ht'
        linarith
      refine h1.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg v))
      exact mul_le_mul hKu'_le (Real.exp_le_exp.mpr hexp_le) (Real.exp_nonneg _) hKh'_pos.le
  obtain ⟨U, hU_sub, hU_open, hA₀U⟩ := _root_.mem_nhds_iff.mp hall
  have hUW₁ : U ⊆ W₁ := fun A hA ↦ (hU_sub hA).1
  exact ⟨U, Pc, Ps, Pu, Kc', Kh', α', hU_open, hA₀U, hKc'_pos, hKh'_pos, hα'_pos,
    hPc_cd.mono hUW₁, hPs_cd.mono hUW₁, hPu_cd.mono hUW₁, hPc_A₀, hPs_A₀, hPu_A₀,
    fun A hA ↦ (hU_sub hA).2⟩

end GlobalSplitting

/-- Bundled global $C^\infty$ pairwise-orthogonal spectral splitting and block-diagonal linear
model on an open neighborhood `W ⊇ K₀` of a compact subset `K₀` of a normally hyperbolic
equilibrium submanifold `M₀`. -/
structure SmoothFenichelSplitting {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → E) (M₀ K₀ : Set E) where
  /-- Open neighborhood of `K₀` on which the splitting and exponential bounds hold. -/
  W : Set E
  isOpen_W : IsOpen W
  K₀_subset_W : K₀ ⊆ W
  /-- Globally $C^\infty$ center projection on `W`. -/
  Pc : E → (E →L[ℝ] E)
  /-- Globally $C^\infty$ stable projection on `W`. -/
  Ps : E → (E →L[ℝ] E)
  /-- Globally $C^\infty$ unstable projection on `W`. -/
  Pu : E → (E →L[ℝ] E)
  /-- Globally $C^\infty$ block-diagonal normal linear model on `W`. -/
  A₀ : E → (E →L[ℝ] E)
  contDiff_Pc : ContDiffOn ℝ ∞ Pc W
  contDiff_Ps : ContDiffOn ℝ ∞ Ps W
  contDiff_Pu : ContDiffOn ℝ ∞ Pu W
  contDiff_A₀ : ContDiffOn ℝ ∞ A₀ W
  idem_Pc : ∀ x ∈ W, IsIdempotentElem (Pc x)
  idem_Ps : ∀ x ∈ W, IsIdempotentElem (Ps x)
  idem_Pu : ∀ x ∈ W, IsIdempotentElem (Pu x)
  mul_Pc_Ps : ∀ x ∈ W, Pc x * Ps x = 0
  mul_Ps_Pc : ∀ x ∈ W, Ps x * Pc x = 0
  mul_Pc_Pu : ∀ x ∈ W, Pc x * Pu x = 0
  mul_Pu_Pc : ∀ x ∈ W, Pu x * Pc x = 0
  mul_Ps_Pu : ∀ x ∈ W, Ps x * Pu x = 0
  mul_Pu_Ps : ∀ x ∈ W, Pu x * Ps x = 0
  sum_projs : ∀ x ∈ W, Pc x + Ps x + Pu x = 1
  A₀_mul_Pc : ∀ x ∈ W, A₀ x * Pc x = 0
  Pc_mul_A₀ : ∀ x ∈ W, Pc x * A₀ x = 0
  comm_A₀_Ps : ∀ x ∈ W, Commute (A₀ x) (Ps x)
  comm_A₀_Pu : ∀ x ∈ W, Commute (A₀ x) (Pu x)
  /-- Uniform hyperbolic prefactor constant for `A₀` on `W`. -/
  Kh : ℝ
  /-- Uniform hyperbolic exponential decay rate for `A₀` on `W`. -/
  α : ℝ
  Kh_pos : 0 < Kh
  α_pos : 0 < α
  decay_s : ∀ x ∈ W, ∀ t : ℝ, 0 ≤ t → ∀ v : E,
    ‖NormedSpace.exp (t • A₀ x) (Ps x v)‖ ≤ Kh * Real.exp (-α * t) * ‖v‖
  decay_u : ∀ x ∈ W, ∀ t : ℝ, t ≤ 0 → ∀ v : E,
    ‖NormedSpace.exp (t • A₀ x) (Pu x v)‖ ≤ Kh * Real.exp (α * t) * ‖v‖
  /-- Uniform approximation tolerance on `K₀` for `Pc` and `A₀`. -/
  tol : ℝ
  tol_pos : 0 < tol
  /-- Exact tangent projection on `K₀` onto the $C^1$ geometric tangent space ($C^1$ regularity
  suffices for tangent spaces of $C^r$ submanifolds with $r \ge 1$). -/
  exactPc : E → (E →L[ℝ] E)
  exact_Pc_idem : ∀ x ∈ K₀, IsIdempotentElem (exactPc x)
  exact_Pc_range : ∀ x ∈ K₀,
    LinearMap.range (exactPc x).toLinearMap =
      _root_.Dynamics.geomTangentSubspace (1 : WithTop ℕ∞) M₀ x
  exact_Pc_close : ∀ x ∈ K₀, ‖Pc x - exactPc x‖ < tol
  exact_Pc_invertible : ∀ x ∈ K₀, ‖Pc x - exactPc x‖ * (2 * ‖exactPc x‖ + 1) < 1 / 2
  A₀_close : ∀ x ∈ K₀, ‖A₀ x - fderiv ℝ F x‖ < tol

section GlobalSplitting

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Two nearby idempotents in `E →L[ℝ] E` have the same rank: if `‖Q - P‖ * (2 ‖P‖ + 1) < 1`,
then `T := 1 + (Q - P) * (2 P - 1)` is a unit satisfying `T * P = Q * T`. -/
private lemma finrank_range_eq_of_idempotent_close {P Q : E →L[ℝ] E}
    (hP : IsIdempotentElem P) (hQ : IsIdempotentElem Q)
    (hclose : ‖Q - P‖ * (2 * ‖P‖ + 1) < 1) :
    Module.finrank ℝ (LinearMap.range Q.toLinearMap) =
      Module.finrank ℝ (LinearMap.range P.toLinearMap) := by
  let S : E →L[ℝ] E := (Q - P) * ((2 : ℝ) • P - 1)
  have hS : ‖-S‖ < 1 := by
    rw [norm_neg]
    calc
      ‖S‖ ≤ ‖Q - P‖ * ‖(2 : ℝ) • P - 1‖ := opNorm_comp_le _ _
      _ ≤ ‖Q - P‖ * (2 * ‖P‖ + 1) := by
        gcongr
        calc
          ‖(2 : ℝ) • P - 1‖ ≤ ‖(2 : ℝ) • P‖ + ‖(1 : E →L[ℝ] E)‖ := norm_sub_le _ _
          _ ≤ 2 * ‖P‖ + 1 := by
            rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
            have h1 : ‖(1 : E →L[ℝ] E)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
            linarith
      _ < 1 := hclose
  let u : (E →L[ℝ] E)ˣ := Units.oneSub (-S) hS
  have hu : (u : E →L[ℝ] E) = 1 + S := by simp [u, Units.val_oneSub]
  have hconj : (u : E →L[ℝ] E) * P = Q * (u : E →L[ℝ] E) := by
    rw [hu]
    have hP2 : P * P = P := hP.eq
    have hQ2 : Q * Q = Q := hQ.eq
    have hL : (1 + S) * P = Q * P := by
      dsimp [S]
      have h21 : ((2 : ℝ) • P - 1) * P = P := by
        rw [sub_mul, one_mul, smul_mul_assoc, hP2]
        nth_rw 2 [← one_smul ℝ P]
        rw [← sub_smul]
        norm_num
      rw [add_mul, one_mul, mul_assoc, h21, sub_mul, hP2]
      abel
    have hR : Q * (1 + S) = Q * P := by
      dsimp [S]
      have h1 : Q * (Q - P) = Q - Q * P := by rw [mul_sub, hQ2]
      rw [mul_add, mul_one, ← mul_assoc, h1, sub_mul, mul_sub, mul_sub, mul_one, mul_one,
        mul_smul_comm, mul_smul_comm, mul_assoc, hP2]
      abel
    exact hL.trans hR.symm
  let e : E ≃ₗ[ℝ] E := LinearEquiv.ofLinearMap (u : E →L[ℝ] E).toLinearMap
    ((u⁻¹ : (E →L[ℝ] E)ˣ) : E →L[ℝ] E).toLinearMap
    (LinearMap.ext fun v ↦ by
      change ((u : E →L[ℝ] E) * ((u⁻¹ : (E →L[ℝ] E)ˣ) : E →L[ℝ] E)) v = v
      rw [u.mul_inv, one_apply_eq_self])
    (LinearMap.ext fun v ↦ by
      change (((u⁻¹ : (E →L[ℝ] E)ˣ) : E →L[ℝ] E) * (u : E →L[ℝ] E)) v = v
      rw [u.inv_mul, one_apply_eq_self])
  have hrange_eq : LinearMap.range Q.toLinearMap =
      Submodule.map e.toLinearMap (LinearMap.range P.toLinearMap) := by
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩
      refine ⟨P (((u⁻¹ : (E →L[ℝ] E)ˣ) : E →L[ℝ] E) v), ⟨_, rfl⟩, ?_⟩
      change ((u : E →L[ℝ] E) * P) (((u⁻¹ : (E →L[ℝ] E)ˣ) : E →L[ℝ] E) v) = Q v
      rw [hconj, mul_apply_eq_comp, ← mul_apply_eq_comp (u : E →L[ℝ] E),
        u.mul_inv, one_apply_eq_self]
    · rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
      refine ⟨(u : E →L[ℝ] E) v, ?_⟩
      have h1 := congrArg (· v) hconj
      simpa [mul_apply_eq_comp, e] using h1.symm
  rw [hrange_eq]
  exact e.finrank_map_eq (LinearMap.range P.toLinearMap)

/-- Private helper extracting the exact continuous spectral projections `Pc*, Ps*, Pu*` on a
compact subset `K₀ ⊆ M₀ ∩ Ω`, together with pointwise exponential decay bounds. -/
private lemma exists_exact_continuous_splitting
    {F : E → E} {Ω M₀ K₀ : Set E} {d : ℕ}
    (hΩ : IsOpen Ω) (hF : ContDiffOn ℝ 1 F Ω)
    (hnh : _root_.Dynamics.IsNormallyHyperbolicEquilSet F M₀ d)
    (hK₀M : K₀ ⊆ M₀) (hK₀Ω : K₀ ⊆ Ω) :
    ∃ (PcStar PsStar PuStar : E → E →L[ℝ] E),
      ContinuousOn PcStar K₀ ∧ ContinuousOn PsStar K₀ ∧ ContinuousOn PuStar K₀ ∧
      (∀ x ∈ K₀, LinearMap.range (PcStar x).toLinearMap =
        _root_.Dynamics.geomTangentSubspace (1 : WithTop ℕ∞) M₀ x) ∧
      (∀ x ∈ K₀,
        IsIdempotentElem (PcStar x) ∧ IsIdempotentElem (PsStar x) ∧ IsIdempotentElem (PuStar x) ∧
        PcStar x * PsStar x = 0 ∧ PsStar x * PcStar x = 0 ∧
        PcStar x * PuStar x = 0 ∧ PuStar x * PcStar x = 0 ∧
        PsStar x * PuStar x = 0 ∧ PuStar x * PsStar x = 0 ∧
        PcStar x + PsStar x + PuStar x = 1 ∧
        fderiv ℝ F x * PcStar x = 0 ∧
        Commute (fderiv ℝ F x) (PsStar x) ∧ Commute (fderiv ℝ F x) (PuStar x) ∧
        fderiv ℝ F x =
          PsStar x * fderiv ℝ F x * PsStar x + PuStar x * fderiv ℝ F x * PuStar x) ∧
      (∀ x ∈ K₀, ∃ Kh α : ℝ, 0 < Kh ∧ 0 < α ∧
        (∀ t ≥ 0, ∀ v : E,
          ‖NormedSpace.exp (t • fderiv ℝ F x) (PsStar x v)‖ ≤ Kh * Real.exp (-α * t) * ‖v‖) ∧
        (∀ t ≤ 0, ∀ v : E,
          ‖NormedSpace.exp (t • fderiv ℝ F x) (PuStar x v)‖ ≤ Kh * Real.exp (α * t) * ‖v‖)) := by
  classical
  let R := E →L[ℝ] E
  -- Step 1: exact projections `Pc*(x), Ps*(x), Pu*(x)` at every `x ∈ K₀`
  have hexact : ∀ x : K₀, ∃ (Pc Ps Pu : R) (Kh α : ℝ),
      0 < Kh ∧ 0 < α ∧
      fderiv ℝ F x.val * Pc = 0 ∧
      LinearMap.range Pc.toLinearMap =
        _root_.Dynamics.geomTangentSubspace (1 : WithTop ℕ∞) M₀ x.val ∧
      ∀ γ : ℝ, 0 < γ → γ < α → ∃ Kc : ℝ, 0 < Kc ∧
        _root_.Dynamics.HasExponentialTrichotomy (fderiv ℝ F x.val) Pc Ps Pu Kc Kh γ α :=
    fun x ↦ exists_hasExponentialTrichotomy_of_normallyHyperbolic hnh (hK₀M x.property)
  choose Pc0 Ps0 Pu0 Kh0 α0 hKh0 hα0 hAPc0 hrange0 htri0 using hexact
  let PcStar : E → R := fun x ↦ if hx : x ∈ K₀ then Pc0 ⟨x, hx⟩ else 0
  let PsStar : E → R := fun x ↦ if hx : x ∈ K₀ then Ps0 ⟨x, hx⟩ else 0
  let PuStar : E → R := fun x ↦ if hx : x ∈ K₀ then Pu0 ⟨x, hx⟩ else 0
  have hDF_cont : ContinuousOn (fderiv ℝ F) Ω := hF.continuousOn_fderiv_of_isOpen hΩ le_rfl
  -- Step 2: local agreement of `(PcStar, PsStar, PuStar)` with local smooth splittings
  have hlocal : ∀ x : K₀, ∃ (V : Set E) (PcL PsL PuL : E → R) (KhL αL : ℝ),
      IsOpen V ∧ x.val ∈ V ∧ V ⊆ Ω ∧ 0 < KhL ∧ 0 < αL ∧
      ContinuousOn PcL V ∧ ContinuousOn PsL V ∧ ContinuousOn PuL V ∧
      (∀ y ∈ K₀ ∩ V, PcStar y = PcL y ∧ PsStar y = PsL y ∧ PuStar y = PuL y) ∧
      (∀ y ∈ K₀ ∩ V,
        (∀ t ≥ 0, ∀ v : E,
          ‖NormedSpace.exp (t • fderiv ℝ F y) (PsStar y v)‖ ≤ KhL * Real.exp (-αL * t) * ‖v‖) ∧
        (∀ t ≤ 0, ∀ v : E,
          ‖NormedSpace.exp (t • fderiv ℝ F y) (PuStar y v)‖ ≤ KhL * Real.exp (αL * t) * ‖v‖)) := by
    intro x
    obtain ⟨Kc_x, _, htri_x⟩ :=
      htri0 x (α0 x / 2) (half_pos (hα0 x)) (half_lt_self (hα0 x))
    obtain ⟨U, PcU, PsU, PuU, Kc', Kh', α', hU_open, hDF_in, _, hKh', hα',
      hPcU_cd, hPsU_cd, hPuU_cd, hPcU_x, -, -, hU_tri⟩ :=
      exists_smooth_spectral_splitting_nhds htri_x (hAPc0 x)
    let U₁ : Set R := U ∩ {A : R | ‖PcU A - Pc0 x‖ * (2 * ‖Pc0 x‖ + 1) < 1}
    have hU₁_open : IsOpen U₁ := by
      have hcont_f : ContinuousOn (fun A : R ↦ ‖PcU A - Pc0 x‖ * (2 * ‖Pc0 x‖ + 1)) U :=
        ((hPcU_cd.continuousOn.sub continuousOn_const).norm).mul continuousOn_const
      exact hcont_f.isOpen_inter_preimage hU_open isOpen_Iio
    have hDF_in₁ : fderiv ℝ F x.val ∈ U₁ := by
      refine ⟨hDF_in, ?_⟩
      change ‖PcU (fderiv ℝ F x.val) - Pc0 x‖ * (2 * ‖Pc0 x‖ + 1) < 1
      rw [hPcU_x, sub_self, norm_zero, zero_mul]
      exact zero_lt_one
    let V : Set E := Ω ∩ (fderiv ℝ F) ⁻¹' U₁
    have hV_open : IsOpen V := hDF_cont.isOpen_inter_preimage hΩ hU₁_open
    have hxV : x.val ∈ V := ⟨hK₀Ω x.property, hDF_in₁⟩
    have hV_U : ∀ y ∈ V, fderiv ℝ F y ∈ U := fun _ hy ↦ hy.2.1
    have hagree : ∀ y ∈ K₀ ∩ V,
        PcStar y = PcU (fderiv ℝ F y) ∧
        PsStar y = PsU (fderiv ℝ F y) ∧
        PuStar y = PuU (fderiv ℝ F y) := by
      intro y ⟨hyK, hyV⟩
      rcases hU_tri (fderiv ℝ F y) hyV.2.1 with
        ⟨hPcU, hPsU, hPuU, hcsU, hscU, hcuU, hucU, hsuU, husU, hsumU,
          hcAU, hsAU, huAU, _, hKhU, _, _, _, hbsU, hbuU⟩
      obtain ⟨_, _, htri_y⟩ :=
        htri0 ⟨y, hyK⟩ (α0 ⟨y, hyK⟩ / 2) (half_pos (hα0 ⟨y, hyK⟩)) (half_lt_self (hα0 ⟨y, hyK⟩))
      rcases htri_y with
        ⟨hPcy, hPsy, hPuy, hcsy, hscy, hcuy, hucy, hsuy, husy, hsumy,
          hcAy, hsAy, huAy, _, hKhy, _, _, _, hbsy, hbuy⟩
      have hexp_c0 : ∀ t : ℝ, ∀ v : E,
          NormedSpace.exp (t • fderiv ℝ F y) (Pc0 ⟨y, hyK⟩ v) = Pc0 ⟨y, hyK⟩ v :=
        exp_apply_eq_self_of_mul_eq_zero (hAPc0 ⟨y, hyK⟩)
      have hbound_c0 : ∀ t ≥ 0, ∀ v : E,
          ‖NormedSpace.exp ((-t) • fderiv ℝ F y) (Pc0 ⟨y, hyK⟩ v)‖ ≤
            (‖Pc0 ⟨y, hyK⟩‖ + 1) * Real.exp (0 * t) * ‖v‖ := fun t _ v ↦ by
        rw [hexp_c0, zero_mul, Real.exp_zero, mul_one]
        exact ((Pc0 ⟨y, hyK⟩).le_opNorm v).trans (by nlinarith [norm_nonneg v])
      have hbound_c0_pos : ∀ t ≥ 0, ∀ v : E,
          ‖NormedSpace.exp (t • fderiv ℝ F y) (Pc0 ⟨y, hyK⟩ v)‖ ≤
            (‖Pc0 ⟨y, hyK⟩‖ + 1) * Real.exp (0 * t) * ‖v‖ := fun t _ v ↦ by
        rw [hexp_c0, zero_mul, Real.exp_zero, mul_one]
        exact ((Pc0 ⟨y, hyK⟩).le_opNorm v).trans (by nlinarith [norm_nonneg v])
      have hPc_sub : PcU (fderiv ℝ F y) * Pc0 ⟨y, hyK⟩ = Pc0 ⟨y, hyK⟩ := by
        have hsUc0 : PsU (fderiv ℝ F y) * Pc0 ⟨y, hyK⟩ = 0 := by
          simpa using clm_mul_eq_zero_of_exp_decay (C₂ := ‖Pc0 ⟨y, hyK⟩‖ + 1) hsAU hcAy
            (Commute.one_right _) hKhU.le (by positivity) (by linarith)
            hbsU hbound_c0
        have huUc0 : PuU (fderiv ℝ F y) * Pc0 ⟨y, hyK⟩ = 0 := by
          have := clm_mul_eq_zero_of_exp_decay (A := -fderiv ℝ F y)
            (C₂ := ‖Pc0 ⟨y, hyK⟩‖ + 1) (r₁ := -α') (r₂ := 0)
            huAU.neg_left hcAy.neg_left (Commute.one_right _)
            hKhU.le (by positivity) (by linarith)
            (fun t ht w ↦ by
              simpa [smul_neg, neg_smul, mul_neg, neg_mul] using hbuU (-t) (by linarith) w)
            (fun t ht v ↦ by
              simpa [smul_neg, neg_smul] using hbound_c0_pos t ht v)
          simpa using this
        have h1 := congrArg (· * Pc0 ⟨y, hyK⟩) hsumU
        rw [one_mul, add_mul, add_mul, hsUc0, huUc0, add_zero, add_zero] at h1
        exact h1
      have hrange_le : LinearMap.range (Pc0 ⟨y, hyK⟩).toLinearMap ≤
          LinearMap.range (PcU (fderiv ℝ F y)).toLinearMap := by
        rintro _ ⟨v, rfl⟩
        refine ⟨Pc0 ⟨y, hyK⟩ v, ?_⟩
        simpa [mul_apply_eq_comp] using congrArg (· v) hPc_sub
      have hrank_eq : Module.finrank ℝ (LinearMap.range (PcU (fderiv ℝ F y)).toLinearMap) =
          Module.finrank ℝ (LinearMap.range (Pc0 ⟨y, hyK⟩).toLinearMap) := by
        have h1 := finrank_range_eq_of_idempotent_close htri_x.1 hPcU hyV.2.2
        rw [h1, hrange0 x, hrange0 ⟨y, hyK⟩,
          hnh.1.finrank_geomTangentSubspace (hK₀M x.property),
          hnh.1.finrank_geomTangentSubspace (hK₀M hyK)]
      have hrange_eq : LinearMap.range (Pc0 ⟨y, hyK⟩).toLinearMap =
          LinearMap.range (PcU (fderiv ℝ F y)).toLinearMap :=
        Submodule.eq_of_le_of_finrank_eq hrange_le hrank_eq.symm
      have hAPcU : fderiv ℝ F y * PcU (fderiv ℝ F y) = 0 := by
        ext v
        have hv : PcU (fderiv ℝ F y) v ∈ LinearMap.range (Pc0 ⟨y, hyK⟩).toLinearMap := by
          rw [hrange_eq]; exact ⟨v, rfl⟩
        obtain ⟨w, hw⟩ := hv
        rw [mul_apply_eq_comp, zero_apply, ← hw]
        have h1 := congrArg (· w) (hAPc0 ⟨y, hyK⟩)
        simpa [mul_apply_eq_comp] using h1
      have htri_U0 : _root_.Dynamics.HasExponentialTrichotomy (fderiv ℝ F y)
          (PcU (fderiv ℝ F y)) (PsU (fderiv ℝ F y)) (PuU (fderiv ℝ F y))
          (‖PcU (fderiv ℝ F y)‖ + 1) Kh' 0 α' :=
        ⟨hPcU, hPsU, hPuU, hcsU, hscU, hcuU, hucU, hsuU, husU, hsumU,
          hcAU, hsAU, huAU, by positivity, hKhU, le_rfl, hα',
          fun t v ↦ by
            rw [exp_apply_eq_self_of_mul_eq_zero hAPcU, zero_mul, Real.exp_zero, mul_one]
            exact ((PcU (fderiv ℝ F y)).le_opNorm v).trans (by nlinarith [norm_nonneg v]),
          hbsU, hbuU⟩
      have htri_y0 : _root_.Dynamics.HasExponentialTrichotomy (fderiv ℝ F y)
          (Pc0 ⟨y, hyK⟩) (Ps0 ⟨y, hyK⟩) (Pu0 ⟨y, hyK⟩)
          (‖Pc0 ⟨y, hyK⟩‖ + 1) (Kh0 ⟨y, hyK⟩) 0 (α0 ⟨y, hyK⟩) :=
        ⟨hPcy, hPsy, hPuy, hcsy, hscy, hcuy, hucy, hsuy, husy, hsumy,
          hcAy, hsAy, huAy, by positivity, hKhy, le_rfl, hα0 ⟨y, hyK⟩,
          fun t v ↦ by
            rw [hexp_c0, zero_mul, Real.exp_zero, mul_one]
            exact ((Pc0 ⟨y, hyK⟩).le_opNorm v).trans (by nlinarith [norm_nonneg v]),
          hbsy, hbuy⟩
      obtain ⟨hPc_eq, hPs_eq, hPu_eq⟩ :=
        hasExponentialTrichotomy_unique_projs htri_y0 htri_U0 hα' (hα0 ⟨y, hyK⟩)
      simp only [PcStar, PsStar, PuStar, hyK, ↓reduceDIte]
      exact ⟨hPc_eq, hPs_eq, hPu_eq⟩
    refine ⟨V, PcU ∘ fderiv ℝ F, PsU ∘ fderiv ℝ F, PuU ∘ fderiv ℝ F, Kh', α', hV_open, hxV,
      inter_subset_left, hKh', hα',
      hPcU_cd.continuousOn.comp (hDF_cont.mono inter_subset_left) hV_U,
      hPsU_cd.continuousOn.comp (hDF_cont.mono inter_subset_left) hV_U,
      hPuU_cd.continuousOn.comp (hDF_cont.mono inter_subset_left) hV_U, hagree, ?_⟩
    intro y hy
    obtain ⟨_, hPs_eq, hPu_eq⟩ := hagree y hy
    rcases hU_tri (fderiv ℝ F y) hy.2.2.1 with
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hbsU, hbuU⟩
    rw [hPs_eq, hPu_eq]
    exact ⟨hbsU, hbuU⟩
  choose Vx PcL PsL PuL KhL αL hVx_open hxVx hVxΩ hKhL hαL
    hPcL_c hPsL_c hPuL_c hloc_eq hloc_dec using hlocal
  -- Step 3: continuity of `PcStar, PsStar, PuStar` on `K₀` and algebraic identities on `K₀`
  have hcont_of_loc : ∀ {f : E → R} {fL : K₀ → E → R},
      (∀ x, ContinuousOn (fL x) (Vx x)) →
      (∀ x y, y ∈ K₀ ∩ Vx x → f y = fL x y) → ContinuousOn f K₀ := fun hfL heq y hy ↦ by
    have hVmem : Vx ⟨y, hy⟩ ∈ 𝓝 y := (hVx_open ⟨y, hy⟩).mem_nhds (hxVx ⟨y, hy⟩)
    exact ((hfL ⟨y, hy⟩).continuousAt hVmem).continuousWithinAt.congr_of_eventuallyEq
      (Filter.eventually_of_mem (inter_mem_nhdsWithin K₀ hVmem) fun z hz ↦ heq ⟨y, hy⟩ z hz)
      (heq ⟨y, hy⟩ y ⟨hy, hxVx ⟨y, hy⟩⟩)
  have hPcStar_c : ContinuousOn PcStar K₀ := hcont_of_loc hPcL_c fun x y hy ↦ (hloc_eq x y hy).1
  have hPsStar_c : ContinuousOn PsStar K₀ := hcont_of_loc hPsL_c fun x y hy ↦ (hloc_eq x y hy).2.1
  have hPuStar_c : ContinuousOn PuStar K₀ := hcont_of_loc hPuL_c fun x y hy ↦ (hloc_eq x y hy).2.2
  have hStar_tri : ∀ x ∈ K₀,
      IsIdempotentElem (PcStar x) ∧ IsIdempotentElem (PsStar x) ∧ IsIdempotentElem (PuStar x) ∧
      PcStar x * PsStar x = 0 ∧ PsStar x * PcStar x = 0 ∧
      PcStar x * PuStar x = 0 ∧ PuStar x * PcStar x = 0 ∧
      PsStar x * PuStar x = 0 ∧ PuStar x * PsStar x = 0 ∧
      PcStar x + PsStar x + PuStar x = 1 ∧
      fderiv ℝ F x * PcStar x = 0 ∧
      Commute (fderiv ℝ F x) (PsStar x) ∧ Commute (fderiv ℝ F x) (PuStar x) ∧
      fderiv ℝ F x = PsStar x * fderiv ℝ F x * PsStar x + PuStar x * fderiv ℝ F x * PuStar x := by
    intro x hx
    obtain ⟨_, _, htri⟩ :=
      htri0 ⟨x, hx⟩ (α0 ⟨x, hx⟩ / 2) (half_pos (hα0 ⟨x, hx⟩)) (half_lt_self (hα0 ⟨x, hx⟩))
    rcases htri with
      ⟨hPc, hPs, hPu, hcs, hsc, hcu, huc, hsu, hus, hsum, _, hsA, huA, _, _, _, _, _, _, _⟩
    simp only [PcStar, PsStar, PuStar, hx, ↓reduceDIte]
    have hDF_eq : fderiv ℝ F x =
        Ps0 ⟨x, hx⟩ * fderiv ℝ F x * Ps0 ⟨x, hx⟩ + Pu0 ⟨x, hx⟩ * fderiv ℝ F x * Pu0 ⟨x, hx⟩ := by
      have h1 := congrArg (fderiv ℝ F x * ·) hsum
      rw [mul_one, mul_add, mul_add, hAPc0 ⟨x, hx⟩, zero_add] at h1
      have hs1 : Ps0 ⟨x, hx⟩ * fderiv ℝ F x * Ps0 ⟨x, hx⟩ = fderiv ℝ F x * Ps0 ⟨x, hx⟩ := by
        rw [← hsA.eq, mul_assoc, hPs.eq]
      have hu1 : Pu0 ⟨x, hx⟩ * fderiv ℝ F x * Pu0 ⟨x, hx⟩ = fderiv ℝ F x * Pu0 ⟨x, hx⟩ := by
        rw [← huA.eq, mul_assoc, hPu.eq]
      rw [hs1, hu1, h1]
    exact ⟨hPc, hPs, hPu, hcs, hsc, hcu, huc, hsu, hus, hsum, hAPc0 ⟨x, hx⟩, hsA, huA, hDF_eq⟩
  exact ⟨PcStar, PsStar, PuStar, hPcStar_c, hPsStar_c, hPuStar_c,
    fun x hx ↦ by simp only [PcStar, hx, ↓reduceDIte]; exact hrange0 ⟨x, hx⟩,
    hStar_tri, fun x hx ↦ ⟨KhL ⟨x, hx⟩, αL ⟨x, hx⟩, hKhL ⟨x, hx⟩, hαL ⟨x, hx⟩,
      hloc_dec ⟨x, hx⟩ x ⟨hx, hxVx ⟨x, hx⟩⟩⟩⟩

omit [FiniteDimensional ℝ E] in
/-- Elementary norm estimate for `P * B * P - P₀ * B₀ * P₀` in `E →L[ℝ] E`. -/
private lemma norm_conj_sub_le (P P₀ B B₀ : E →L[ℝ] E) :
    ‖P * B * P - P₀ * B₀ * P₀‖ ≤
      ‖P‖ * ‖B - B₀‖ * ‖P‖ + ‖P - P₀‖ * ‖B₀‖ * ‖P‖ + ‖P₀‖ * ‖B₀‖ * ‖P - P₀‖ := by
  have hsplit : P * B * P - P₀ * B₀ * P₀ =
      P * (B - B₀) * P + (P - P₀) * B₀ * P + P₀ * B₀ * (P - P₀) := by noncomm_ring
  rw [hsplit]
  have hmul : ∀ X Y Z : E →L[ℝ] E, ‖X * Y * Z‖ ≤ ‖X‖ * ‖Y‖ * ‖Z‖ := fun X Y Z ↦
    (opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right (opNorm_comp_le _ _) (norm_nonneg _))
  linarith [norm_add_le (P * (B - B₀) * P + (P - P₀) * B₀ * P) (P₀ * B₀ * (P - P₀)),
    norm_add_le (P * (B - B₀) * P) ((P - P₀) * B₀ * P),
    hmul P (B - B₀) P, hmul (P - P₀) B₀ P, hmul P₀ B₀ (P - P₀)]

/-- Private helper constructing global `C^∞` pairwise-orthogonal idempotents `Pc, Ps, Pu` and
block-diagonal `A₀` on an open set `W₂` (`K₀ ⊆ W₂ ⊆ Ω`), within `ε_tgt` of the exact continuous
splitting `(PcStar, PsStar, PuStar, DF)` on compact nonempty `K₀`. -/
private lemma exists_smooth_approx_splitting_on_open
    {Ω K₀ : Set E} {PcStar PsStar PuStar DF : E → E →L[ℝ] E} {ε_tgt : ℝ}
    (hΩ : IsOpen Ω) (hK₀ : IsCompact K₀) (hK₀ne : K₀.Nonempty) (hK₀Ω : K₀ ⊆ Ω)
    (hPcStar_c : ContinuousOn PcStar K₀) (hPsStar_c : ContinuousOn PsStar K₀)
    (hPuStar_c : ContinuousOn PuStar K₀) (hDF_K₀ : ContinuousOn DF K₀)
    (hStar_tri : ∀ x ∈ K₀,
      IsIdempotentElem (PcStar x) ∧ IsIdempotentElem (PsStar x) ∧ IsIdempotentElem (PuStar x) ∧
      PcStar x * PsStar x = 0 ∧ PsStar x * PcStar x = 0 ∧
      PcStar x * PuStar x = 0 ∧ PuStar x * PcStar x = 0 ∧
      PsStar x * PuStar x = 0 ∧ PuStar x * PsStar x = 0 ∧
      PcStar x + PsStar x + PuStar x = 1 ∧
      DF x * PcStar x = 0 ∧ Commute (DF x) (PsStar x) ∧ Commute (DF x) (PuStar x) ∧
      DF x = PsStar x * DF x * PsStar x + PuStar x * DF x * PuStar x)
    (hε_tgt : 0 < ε_tgt) (hε_le1 : ε_tgt ≤ 1) :
    ∃ (W₂ : Set E) (Pc Ps Pu A₀ : E → E →L[ℝ] E),
      IsOpen W₂ ∧ K₀ ⊆ W₂ ∧ W₂ ⊆ Ω ∧
      ContDiffOn ℝ ∞ Pc W₂ ∧ ContDiffOn ℝ ∞ Ps W₂ ∧
      ContDiffOn ℝ ∞ Pu W₂ ∧ ContDiffOn ℝ ∞ A₀ W₂ ∧
      (∀ x ∈ W₂,
        IsIdempotentElem (Pc x) ∧ IsIdempotentElem (Ps x) ∧ IsIdempotentElem (Pu x) ∧
        Pc x * Ps x = 0 ∧ Ps x * Pc x = 0 ∧ Pc x * Pu x = 0 ∧ Pu x * Pc x = 0 ∧
        Ps x * Pu x = 0 ∧ Pu x * Ps x = 0 ∧ Pc x + Ps x + Pu x = 1 ∧
        A₀ x * Pc x = 0 ∧ Pc x * A₀ x = 0 ∧
        Commute (A₀ x) (Ps x) ∧ Commute (A₀ x) (Pu x)) ∧
      (∀ x ∈ K₀,
        ‖Pc x - PcStar x‖ < ε_tgt ∧
        ‖Pc x - PcStar x‖ * (2 * ‖PcStar x‖ + 1) < 1 / 2 ∧
        ‖Ps x - PsStar x‖ < ε_tgt ∧
        ‖Pu x - PuStar x‖ < ε_tgt ∧
        ‖A₀ x - DF x‖ < ε_tgt) := by
  let R := E →L[ℝ] E
  obtain ⟨x_c, -, hMc_max⟩ := hK₀.exists_isMaxOn hK₀ne (continuous_norm.comp_continuousOn hPcStar_c)
  obtain ⟨x_s, -, hMs_max⟩ := hK₀.exists_isMaxOn hK₀ne (continuous_norm.comp_continuousOn hPsStar_c)
  obtain ⟨x_u, -, hMu_max⟩ := hK₀.exists_isMaxOn hK₀ne (continuous_norm.comp_continuousOn hPuStar_c)
  obtain ⟨x_A, -, hMA_max⟩ := hK₀.exists_isMaxOn hK₀ne (continuous_norm.comp_continuousOn hDF_K₀)
  let M : ℝ := max (max ‖PcStar x_c‖ ‖PsStar x_s‖) (max ‖PuStar x_u‖ ‖DF x_A‖) + 1
  have hM_ge1 : 1 ≤ M := by
    have : 0 ≤ max (max ‖PcStar x_c‖ ‖PsStar x_s‖) (max ‖PuStar x_u‖ ‖DF x_A‖) :=
      le_trans (norm_nonneg _) (le_trans (le_max_left _ _) (le_max_left _ _))
    dsimp [M]; linarith
  have hleM : ∀ {a : ℝ}, a ≤ max (max ‖PcStar x_c‖ ‖PsStar x_s‖) (max ‖PuStar x_u‖ ‖DF x_A‖) →
      a ≤ M := fun h ↦ h.trans (by dsimp [M]; linarith)
  have hPc_M : ∀ x ∈ K₀, ‖PcStar x‖ ≤ M :=
    fun x hx ↦ hleM <| (hMc_max hx).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hPs_M : ∀ x ∈ K₀, ‖PsStar x‖ ≤ M :=
    fun x hx ↦ hleM <| (hMs_max hx).trans ((le_max_right _ _).trans (le_max_left _ _))
  have hPu_M : ∀ x ∈ K₀, ‖PuStar x‖ ≤ M :=
    fun x hx ↦ hleM <| (hMu_max hx).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hDF_M : ∀ x ∈ K₀, ‖DF x‖ ≤ M :=
    fun x hx ↦ hleM <| (hMA_max hx).trans ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨ρ, ret, hρ_pos, hret_cd, hret_idem, hret_fix, _, hret_ann⟩ :=
    exists_contDiffOn_idempotentRetraction (E := E)
  let U_ret : Set R := {A : R | ‖A * A - A‖ < ρ}
  have hU_ret_open : IsOpen U_ret :=
    isOpen_lt (((continuous_id.mul continuous_id).sub continuous_id).norm) continuous_const
  let ε_p : ℝ := min (min (ε_tgt / (48 * M ^ 2)) (1 / (4 * (2 * M + 1)))) (1 / 2)
  have hε_p : 0 < ε_p := by positivity
  let IdSet : Set R := PcStar '' K₀ ∪ PsStar '' K₀
  have hId_comp : IsCompact IdSet :=
    (hK₀.image_of_continuousOn hPcStar_c).union (hK₀.image_of_continuousOn hPsStar_c)
  have hId_idem : ∀ P ∈ IdSet, IsIdempotentElem P := by
    rintro P (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
    · exact (hStar_tri x hx).1
    · exact (hStar_tri x hx).2.1
  have hret_unif_gen : ∀ ε₀ : ℝ, 0 < ε₀ → ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ P ∈ IdSet, ∀ A : R, ‖A - P‖ < δ₀ → A ∈ U_ret ∧ ‖ret A - P‖ < 2 * ε₀ := by
    intro ε₀ hε₀
    have hloc : ∀ P : IdSet, ∃ rP : ℝ, 0 < rP ∧
        ∀ A : R, ‖A - P.val‖ < rP → A ∈ U_ret ∧ ‖ret A - P.val‖ < ε₀ := by
      intro P
      have hP_in : P.val ∈ U_ret := by
        change ‖P.val * P.val - P.val‖ < ρ
        rw [(hId_idem P.val P.property).eq, sub_self, norm_zero]
        exact hρ_pos
      have hcont : ContinuousAt ret P.val :=
        hret_cd.continuousOn.continuousAt (hU_ret_open.mem_nhds hP_in)
      have h1 : ∀ᶠ A in 𝓝 P.val, A ∈ U_ret := hU_ret_open.mem_nhds hP_in
      have h2 : ∀ᶠ A in 𝓝 P.val, ‖ret A - P.val‖ < ε₀ := by
        have h0 : ‖ret P.val - P.val‖ < ε₀ := by
          rw [hret_fix P.val (hId_idem P.val P.property), sub_self, norm_zero]; exact hε₀
        exact (hcont.sub continuousAt_const).norm.eventually (gt_mem_nhds h0)
      obtain ⟨rP, hrP, hsub⟩ := Metric.eventually_nhds_iff.mp (h1.and h2)
      exact ⟨rP, hrP, fun A hA ↦ hsub (by simpa [dist_eq_norm] using hA)⟩
    choose rP hrP_pos hrP_prop using hloc
    obtain ⟨sP, hsP_cov⟩ := hId_comp.elim_finite_subcover
      (fun P : IdSet ↦ ball P.val (rP P / 2)) (fun _ ↦ isOpen_ball)
      (fun P hP ↦ mem_iUnion.mpr ⟨⟨P, hP⟩, mem_ball_self (half_pos (hrP_pos ⟨P, hP⟩))⟩)
    have hsP_ne : sP.Nonempty := by
      obtain ⟨x, hx⟩ := hK₀ne
      obtain ⟨P, hP, _⟩ := mem_iUnion₂.mp (hsP_cov (Or.inl ⟨x, hx, rfl⟩))
      exact ⟨P, hP⟩
    let δ₀ : ℝ := sP.inf' hsP_ne (fun P ↦ rP P / 2)
    refine ⟨δ₀, (Finset.lt_inf'_iff hsP_ne).mpr fun P _ ↦ half_pos (hrP_pos P), ?_⟩
    intro P hP A hA
    obtain ⟨Q, hQs, hPQ⟩ := mem_iUnion₂.mp (hsP_cov hP)
    have hPQ' : ‖P - Q.val‖ < rP Q / 2 := by simpa [dist_eq_norm] using hPQ
    have hAQ : ‖A - Q.val‖ < rP Q := by
      have hle : δ₀ ≤ rP Q / 2 := Finset.inf'_le (fun P ↦ rP P / 2) hQs
      calc
        ‖A - Q.val‖ = ‖(A - P) + (P - Q.val)‖ := by abel_nf
        _ ≤ ‖A - P‖ + ‖P - Q.val‖ := norm_add_le _ _
        _ < δ₀ + rP Q / 2 := add_lt_add hA hPQ'
        _ ≤ rP Q / 2 + rP Q / 2 := by linarith
        _ = rP Q := add_halves _
    obtain ⟨hA_in, hretA⟩ := hrP_prop Q A hAQ
    obtain ⟨_, hretP⟩ := hrP_prop Q P (by linarith [hrP_pos Q])
    rw [hret_fix P (hId_idem P hP)] at hretP
    refine ⟨hA_in, ?_⟩
    calc
      ‖ret A - P‖ = ‖(ret A - Q.val) - (P - Q.val)‖ := by abel_nf
      _ ≤ ‖ret A - Q.val‖ + ‖P - Q.val‖ := norm_sub_le _ _
      _ < ε₀ + ε₀ := add_lt_add hretA hretP
      _ = 2 * ε₀ := by ring
  obtain ⟨δ_ret, hδ_ret, hret_unif⟩ := hret_unif_gen ε_p hε_p
  let ε_c : ℝ := min ε_p (δ_ret / (16 * (M + 1) ^ 2))
  have hε_c : 0 < ε_c := lt_min hε_p (by positivity)
  obtain ⟨δ_ret_c, hδ_ret_c, hret_unif_c⟩ := hret_unif_gen ε_c hε_c
  obtain ⟨PcT, hPcT_cd, hPcT_ap⟩ :=
    exists_contDiff_approx_of_continuousOn hK₀ hPcStar_c hδ_ret_c
  let ε_s_in : ℝ := δ_ret / (4 * (M + 2) ^ 2)
  have hε_s_in : 0 < ε_s_in := by positivity
  obtain ⟨PsT, hPsT_cd, hPsT_ap⟩ :=
    exists_contDiff_approx_of_continuousOn hK₀ hPsStar_c hε_s_in
  let ε_A_in : ℝ := ε_tgt / (8 * (M + 1) ^ 2)
  have hε_A_in : 0 < ε_A_in := by positivity
  obtain ⟨AT, hAT_cd, hAT_ap⟩ :=
    exists_contDiff_approx_of_continuousOn hK₀ hDF_K₀ hε_A_in
  let Pc : E → R := fun x ↦ ret (PcT x)
  let Ph : E → R := fun x ↦ 1 - Pc x
  let Bs : E → R := fun x ↦ Ph x * PsT x * Ph x
  let Ps : E → R := fun x ↦ ret (Bs x)
  let Pu : E → R := fun x ↦ Ph x - Ps x
  let A₀ : E → R := fun x ↦ Ps x * AT x * Ps x + Pu x * AT x * Pu x
  have hPc_K₀ : ∀ x ∈ K₀, PcT x ∈ U_ret ∧ ‖Pc x - PcStar x‖ < 2 * ε_c := fun x hx ↦
    hret_unif_c (PcStar x) (Or.inl ⟨x, hx, rfl⟩) (PcT x) (hPcT_ap x hx)
  have hBs_K₀ : ∀ x ∈ K₀, Bs x ∈ U_ret ∧ ‖Ps x - PsStar x‖ < 2 * ε_p := by
    intro x hx
    have htri := hStar_tri x hx
    have hPhStar : (1 - PcStar x) * PsStar x * (1 - PcStar x) = PsStar x := by
      rw [sub_mul, one_mul, htri.2.2.2.1, sub_zero, mul_sub, mul_one, htri.2.2.2.2.1, sub_zero]
    have hPh_diff : ‖Ph x - (1 - PcStar x)‖ < 2 * ε_c := by
      have heq : Ph x - (1 - PcStar x) = -(Pc x - PcStar x) := by dsimp [Ph]; abel
      rw [heq, norm_neg]; exact (hPc_K₀ x hx).2
    have hPhStar_bd : ‖1 - PcStar x‖ ≤ M + 1 := by
      calc
        ‖1 - PcStar x‖ ≤ ‖(1 : R)‖ + ‖PcStar x‖ := norm_sub_le _ _
        _ ≤ 1 + M := add_le_add ContinuousLinearMap.norm_id_le (hPc_M x hx)
        _ = M + 1 := add_comm _ _
    have hPh_bd : ‖Ph x‖ ≤ M + 2 := by
      have h2εc : 2 * ε_c ≤ 1 := by
        have : ε_c ≤ 1 / 2 := (min_le_left _ _).trans (min_le_right _ _)
        linarith
      calc
        ‖Ph x‖ = ‖(Ph x - (1 - PcStar x)) + (1 - PcStar x)‖ := by abel_nf
        _ ≤ ‖Ph x - (1 - PcStar x)‖ + ‖1 - PcStar x‖ := norm_add_le _ _
        _ ≤ 1 + (M + 1) := add_le_add (hPh_diff.le.trans h2εc) hPhStar_bd
        _ = M + 2 := by ring
    have hBs_diff : ‖Bs x - PsStar x‖ < δ_ret := by
      have hmain : ‖Bs x - PsStar x‖ ≤
          ‖Ph x‖ * ‖PsT x - PsStar x‖ * ‖Ph x‖ +
          ‖Ph x - (1 - PcStar x)‖ * ‖PsStar x‖ * ‖Ph x‖ +
          ‖1 - PcStar x‖ * ‖PsStar x‖ * ‖Ph x - (1 - PcStar x)‖ := by
        calc
          ‖Bs x - PsStar x‖ =
              ‖Ph x * PsT x * Ph x - (1 - PcStar x) * PsStar x * (1 - PcStar x)‖ := by rw [hPhStar]
          _ ≤ _ := norm_conj_sub_le _ _ _ _
      have h1 : ‖Ph x‖ * ‖PsT x - PsStar x‖ * ‖Ph x‖ < δ_ret / 4 := by
        calc
          ‖Ph x‖ * ‖PsT x - PsStar x‖ * ‖Ph x‖ ≤ (M + 2) * ‖PsT x - PsStar x‖ * (M + 2) := by gcongr
          _ = (M + 2) ^ 2 * ‖PsT x - PsStar x‖ := by ring
          _ < (M + 2) ^ 2 * ε_s_in := mul_lt_mul_of_pos_left (hPsT_ap x hx) (by positivity)
          _ = δ_ret / 4 := by dsimp [ε_s_in]; field_simp
      have h2 : ‖Ph x - (1 - PcStar x)‖ * ‖PsStar x‖ * ‖Ph x‖ < δ_ret / 4 := by
        have hM2 : M * (M + 2) ≤ 2 * (M + 1) ^ 2 := by nlinarith
        calc
          ‖Ph x - (1 - PcStar x)‖ * ‖PsStar x‖ * ‖Ph x‖
              ≤ ‖Ph x - (1 - PcStar x)‖ * M * (M + 2) := by gcongr; exact hPs_M x hx
          _ = ‖Ph x - (1 - PcStar x)‖ * (M * (M + 2)) := by ring
          _ < (2 * ε_c) * (M * (M + 2)) := mul_lt_mul_of_pos_right hPh_diff (by positivity)
          _ ≤ (2 * ε_c) * (2 * (M + 1) ^ 2) := by gcongr
          _ ≤ (2 * (δ_ret / (16 * (M + 1) ^ 2))) * (2 * (M + 1) ^ 2) := by
                gcongr; exact min_le_right _ _
          _ = δ_ret / 4 := by field_simp; ring
      have h3 : ‖1 - PcStar x‖ * ‖PsStar x‖ * ‖Ph x - (1 - PcStar x)‖ < δ_ret / 4 := by
        have hM2 : (M + 1) * M ≤ 2 * (M + 1) ^ 2 := by nlinarith
        calc
          ‖1 - PcStar x‖ * ‖PsStar x‖ * ‖Ph x - (1 - PcStar x)‖
              ≤ (M + 1) * M * ‖Ph x - (1 - PcStar x)‖ := by gcongr; exact hPs_M x hx
          _ < ((M + 1) * M) * (2 * ε_c) := mul_lt_mul_of_pos_left hPh_diff (by positivity)
          _ ≤ (2 * (M + 1) ^ 2) * (2 * ε_c) := by gcongr
          _ ≤ (2 * (M + 1) ^ 2) * (2 * (δ_ret / (16 * (M + 1) ^ 2))) := by
                gcongr; exact min_le_right _ _
          _ = δ_ret / 4 := by field_simp; ring
      linarith
    exact hret_unif (PsStar x) (Or.inr ⟨x, hx, rfl⟩) (Bs x) hBs_diff
  have hPu_K₀ : ∀ x ∈ K₀, ‖Pu x - PuStar x‖ < 4 * ε_p := fun x hx ↦ by
    have hsum := (hStar_tri x hx).2.2.2.2.2.2.2.2.2.1
    have hdiff : Pu x - PuStar x = -(Pc x - PcStar x) - (Ps x - PsStar x) := by
      dsimp [Pu, Ph]
      rw [show PuStar x = 1 - PcStar x - PsStar x by rw [← hsum]; abel]; abel
    rw [hdiff]
    calc
      ‖-(Pc x - PcStar x) - (Ps x - PsStar x)‖
          ≤ ‖-(Pc x - PcStar x)‖ + ‖Ps x - PsStar x‖ := norm_sub_le _ _
      _ = ‖Pc x - PcStar x‖ + ‖Ps x - PsStar x‖ := by rw [norm_neg]
      _ < 2 * ε_c + 2 * ε_p := add_lt_add (hPc_K₀ x hx).2 (hBs_K₀ x hx).2
      _ ≤ 2 * ε_p + 2 * ε_p := by linarith [min_le_left ε_p (δ_ret / (16 * (M + 1) ^ 2))]
      _ = 4 * ε_p := by ring
  have h4εp_tgt : 4 * ε_p ≤ ε_tgt / 12 := by
    have h1 : ε_p ≤ ε_tgt / (48 * M ^ 2) := (min_le_left _ _).trans (min_le_left _ _)
    have hM2 : (1 : ℝ) ≤ M ^ 2 := by nlinarith
    have h3 : ε_tgt / (48 * M ^ 2) ≤ ε_tgt / 48 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    linarith
  have hA₀_K₀ : ∀ x ∈ K₀, ‖A₀ x - DF x‖ < ε_tgt := by
    intro x hx
    have hDF_eq := (hStar_tri x hx).2.2.2.2.2.2.2.2.2.2.2.2.2
    have hquad : ∀ P Pstar B Bstar : R, ‖Pstar‖ ≤ M → ‖Bstar‖ ≤ M →
        ‖P - Pstar‖ < 4 * ε_p → ‖B - Bstar‖ < ε_A_in →
        ‖P * B * P - Pstar * Bstar * Pstar‖ < ε_tgt / 2 := by
      intro P Pstar B Bstar hPst hBst hPd hBd
      have hεp_le : ε_p ≤ ε_tgt / (48 * M ^ 2) := (min_le_left _ _).trans (min_le_left _ _)
      have hP_bd : ‖P‖ ≤ M + 1 := by
        calc
          ‖P‖ = ‖(P - Pstar) + Pstar‖ := by abel_nf
          _ ≤ ‖P - Pstar‖ + ‖Pstar‖ := norm_add_le _ _
          _ ≤ 1 + M := add_le_add (by linarith) hPst
          _ = M + 1 := add_comm _ _
      have hmain := norm_conj_sub_le P Pstar B Bstar
      have ht1 : ‖P‖ * ‖B - Bstar‖ * ‖P‖ < ε_tgt / 8 := by
        calc
          ‖P‖ * ‖B - Bstar‖ * ‖P‖ ≤ (M + 1) * ‖B - Bstar‖ * (M + 1) := by gcongr
          _ = (M + 1) ^ 2 * ‖B - Bstar‖ := by ring
          _ < (M + 1) ^ 2 * ε_A_in := mul_lt_mul_of_pos_left hBd (by positivity)
          _ = ε_tgt / 8 := by dsimp [ε_A_in]; field_simp
      have ht2 : ‖P - Pstar‖ * ‖Bstar‖ * ‖P‖ < ε_tgt / 6 := by
        have hM_mul : M * (M + 1) ≤ 2 * M ^ 2 := by nlinarith
        calc
          ‖P - Pstar‖ * ‖Bstar‖ * ‖P‖ ≤ ‖P - Pstar‖ * M * (M + 1) := by gcongr
          _ = ‖P - Pstar‖ * (M * (M + 1)) := by ring
          _ < (4 * ε_p) * (M * (M + 1)) := mul_lt_mul_of_pos_right hPd (by positivity)
          _ ≤ (4 * ε_p) * (2 * M ^ 2) := by gcongr
          _ ≤ (4 * (ε_tgt / (48 * M ^ 2))) * (2 * M ^ 2) := by gcongr
          _ = ε_tgt / 6 := by field_simp; ring
      have ht3 : ‖Pstar‖ * ‖Bstar‖ * ‖P - Pstar‖ < ε_tgt / 12 := by
        calc
          ‖Pstar‖ * ‖Bstar‖ * ‖P - Pstar‖ ≤ M * M * ‖P - Pstar‖ := by gcongr
          _ < (M * M) * (4 * ε_p) := mul_lt_mul_of_pos_left hPd (by positivity)
          _ ≤ (M * M) * (4 * (ε_tgt / (48 * M ^ 2))) := by gcongr
          _ = ε_tgt / 12 := by field_simp; ring
      linarith
    have hPs_lt : ‖Ps x - PsStar x‖ < 4 * ε_p := by linarith [(hBs_K₀ x hx).2]
    have h1 := hquad (Ps x) (PsStar x) (AT x) (DF x) (hPs_M x hx) (hDF_M x hx) hPs_lt (hAT_ap x hx)
    have h2 := hquad (Pu x) (PuStar x) (AT x) (DF x) (hPu_M x hx) (hDF_M x hx)
      (hPu_K₀ x hx) (hAT_ap x hx)
    have hsplitA : A₀ x - DF x =
        (Ps x * AT x * Ps x - PsStar x * DF x * PsStar x) +
        (Pu x * AT x * Pu x - PuStar x * DF x * PuStar x) := by
      dsimp [A₀]; nth_rw 1 [hDF_eq]; abel
    rw [hsplitA]
    exact (norm_add_le _ _).trans_lt (by linarith)
  let W₁ : Set E := Ω ∩ PcT ⁻¹' U_ret
  have hW₁_open : IsOpen W₁ := hΩ.inter (hU_ret_open.preimage hPcT_cd.continuous)
  have hPc_cd₁ : ContDiffOn ℝ ∞ Pc W₁ := hret_cd.comp hPcT_cd.contDiffOn (fun _ hx ↦ hx.2)
  have hPh_cd₁ : ContDiffOn ℝ ∞ Ph W₁ := contDiffOn_const.sub hPc_cd₁
  have hBs_cd₁ : ContDiffOn ℝ ∞ Bs W₁ := (hPh_cd₁.mul hPsT_cd.contDiffOn).mul hPh_cd₁
  let W₂ : Set E := W₁ ∩ Bs ⁻¹' U_ret
  have hW₂_open : IsOpen W₂ := hBs_cd₁.continuousOn.isOpen_inter_preimage hW₁_open hU_ret_open
  have hPc_cd₂ : ContDiffOn ℝ ∞ Pc W₂ := hPc_cd₁.mono inter_subset_left
  have hPs_cd₂ : ContDiffOn ℝ ∞ Ps W₂ :=
    hret_cd.comp (hBs_cd₁.mono inter_subset_left) (fun _ hx ↦ hx.2)
  have hPu_cd₂ : ContDiffOn ℝ ∞ Pu W₂ := (hPh_cd₁.mono inter_subset_left).sub hPs_cd₂
  have hA₀_cd₂ : ContDiffOn ℝ ∞ A₀ W₂ :=
    ((hPs_cd₂.mul hAT_cd.contDiffOn).mul hPs_cd₂).add
      ((hPu_cd₂.mul hAT_cd.contDiffOn).mul hPu_cd₂)
  refine ⟨W₂, Pc, Ps, Pu, A₀, hW₂_open, fun x hx ↦ ⟨⟨hK₀Ω hx, (hPc_K₀ x hx).1⟩, (hBs_K₀ x hx).1⟩,
    fun _ hx ↦ hx.1.1, hPc_cd₂, hPs_cd₂, hPu_cd₂, hA₀_cd₂, ?_, ?_⟩
  · intro x hx
    have hidem_Pc : IsIdempotentElem (Pc x) := hret_idem _ hx.1.2
    have hidem_Ps : IsIdempotentElem (Ps x) := hret_idem _ hx.2
    have hPcPh : Pc x * Ph x = 0 := by
      dsimp [Ph]; rw [mul_sub, mul_one, hidem_Pc.eq, sub_self]
    have hPhPc : Ph x * Pc x = 0 := by
      dsimp [Ph]; rw [sub_mul, one_mul, hidem_Pc.eq, sub_self]
    have hPcB : Pc x * Bs x = 0 := by
      dsimp [Bs]; rw [← mul_assoc, ← mul_assoc, hPcPh, zero_mul, zero_mul]
    have hBPc : Bs x * Pc x = 0 := by
      dsimp [Bs]; rw [mul_assoc, hPhPc, mul_zero]
    have ⟨hmul_cs, hmul_sc⟩ := hret_ann (Bs x) (Pc x) hx.2 hidem_Pc hPcB hBPc
    have hmul_cu : Pc x * Pu x = 0 := by
      dsimp [Pu, Ph]; rw [mul_sub, mul_sub, mul_one, hidem_Pc.eq, sub_self, hmul_cs, sub_zero]
    have hmul_uc : Pu x * Pc x = 0 := by
      dsimp [Pu, Ph]; rw [sub_mul, sub_mul, one_mul, hidem_Pc.eq, sub_self, hmul_sc, sub_zero]
    have hmul_su : Ps x * Pu x = 0 := by
      dsimp [Pu, Ph]; rw [mul_sub, mul_sub, mul_one, hmul_sc, sub_zero, hidem_Ps.eq, sub_self]
    have hmul_us : Pu x * Ps x = 0 := by
      dsimp [Pu, Ph]; rw [sub_mul, sub_mul, one_mul, hmul_cs, sub_zero, hidem_Ps.eq, sub_self]
    have hsum : Pc x + Ps x + Pu x = 1 := by dsimp [Pu, Ph]; abel
    have hidem_Pu : IsIdempotentElem (Pu x) := by
      change Pu x * Pu x = Pu x
      have h1 := congrArg (Pu x * ·) hsum
      rwa [mul_one, mul_add, mul_add, hmul_uc, hmul_us, zero_add, zero_add] at h1
    refine ⟨hidem_Pc, hidem_Ps, hidem_Pu, hmul_cs, hmul_sc, hmul_cu, hmul_uc, hmul_su, hmul_us,
      hsum, ?_, ?_, ?_, ?_⟩
    · dsimp [A₀]
      rw [add_mul, mul_assoc, hmul_sc, mul_zero, mul_assoc, hmul_uc, mul_zero, add_zero]
    · dsimp [A₀]
      rw [mul_add, ← mul_assoc, ← mul_assoc, hmul_cs, zero_mul, zero_mul,
        ← mul_assoc, ← mul_assoc, hmul_cu, zero_mul, zero_mul, add_zero]
    · dsimp [Commute, SemiconjBy, A₀]
      calc
        (Ps x * AT x * Ps x + Pu x * AT x * Pu x) * Ps x
            = Ps x * AT x * (Ps x * Ps x) + Pu x * AT x * (Pu x * Ps x) := by
              simp only [add_mul, mul_assoc]
        _ = Ps x * AT x * Ps x := by rw [hidem_Ps.eq, hmul_us, mul_zero, add_zero]
        _ = (Ps x * Ps x) * AT x * Ps x + (Ps x * Pu x) * AT x * Pu x := by
              rw [hidem_Ps.eq, hmul_su, zero_mul, zero_mul, add_zero]
        _ = Ps x * (Ps x * AT x * Ps x + Pu x * AT x * Pu x) := by
              simp only [mul_add, mul_assoc]
    · dsimp [Commute, SemiconjBy, A₀]
      calc
        (Ps x * AT x * Ps x + Pu x * AT x * Pu x) * Pu x
            = Ps x * AT x * (Ps x * Pu x) + Pu x * AT x * (Pu x * Pu x) := by
              simp only [add_mul, mul_assoc]
        _ = Pu x * AT x * Pu x := by rw [hmul_su, mul_zero, zero_add, hidem_Pu.eq]
        _ = (Pu x * Ps x) * AT x * Ps x + (Pu x * Pu x) * AT x * Pu x := by
              rw [hmul_us, zero_mul, zero_mul, zero_add, hidem_Pu.eq]
        _ = Pu x * (Ps x * AT x * Ps x + Pu x * AT x * Pu x) := by
              simp only [mul_add, mul_assoc]
  · intro x hx
    have hPc_lt : ‖Pc x - PcStar x‖ < 2 * ε_p :=
      (hPc_K₀ x hx).2.trans_le (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num))
    have hεp2 : ε_p ≤ 1 / (4 * (2 * M + 1)) := (min_le_left _ _).trans (min_le_right _ _)
    refine ⟨by linarith, ?_, by linarith [(hBs_K₀ x hx).2], by linarith [hPu_K₀ x hx], hA₀_K₀ x hx⟩
    calc
      ‖Pc x - PcStar x‖ * (2 * ‖PcStar x‖ + 1)
          ≤ ‖Pc x - PcStar x‖ * (2 * M + 1) := by gcongr; exact hPc_M x hx
      _ < (2 * ε_p) * (2 * M + 1) := mul_lt_mul_of_pos_right hPc_lt (by positivity)
      _ ≤ (2 * (1 / (4 * (2 * M + 1)))) * (2 * M + 1) := by gcongr
      _ = 1 / 2 := by field_simp; ring

/-- **Existence of a family of global $C^\infty$ pairwise-orthogonal splittings and block-diagonal
linear models** arbitrarily close (`< η`) to the exact spectral splitting and Jacobian `DF` on
compact `K₀ ⊆ M₀`, with **uniform** exponential decay constants `(Kh, α)` and operator-norm bound
`M` independent of the approximation tolerance `η > 0`. -/
theorem exists_smoothFenichelSplitting
    {F : E → E} {Ω M₀ K₀ : Set E} {d : ℕ}
    (hΩ : IsOpen Ω) (hF : ContDiffOn ℝ 1 F Ω)
    (hnh : _root_.Dynamics.IsNormallyHyperbolicEquilSet F M₀ d)
    (hK₀ : IsCompact K₀) (hK₀M : K₀ ⊆ M₀) (hK₀Ω : K₀ ⊆ Ω) :
    ∃ (Kh α M : ℝ), 0 < Kh ∧ 0 < α ∧ 1 ≤ M ∧
      ∀ {η : ℝ}, 0 < η →
        ∃ S : SmoothFenichelSplitting F M₀ K₀,
          S.Kh = Kh ∧ S.α = α ∧ S.tol = η ∧ S.W ⊆ Ω ∧
          (∀ x ∈ K₀, ‖S.Pc x‖ ≤ M ∧ ‖S.Ps x‖ ≤ M ∧ ‖S.Pu x‖ ≤ M ∧ ‖S.A₀ x‖ ≤ M) ∧
          (∀ x ∈ K₀, ‖S.A₀ x - fderiv ℝ F x‖ < η) ∧
          (∀ x ∈ K₀, ‖S.Pc x - S.exactPc x‖ < η) := by
  classical
  let R := E →L[ℝ] E
  rcases K₀.eq_empty_or_nonempty with rfl | hK₀ne
  · refine ⟨1, 1, 1, one_pos, one_pos, le_rfl, fun {η} hη ↦ ⟨{
      W := ∅
      isOpen_W := isOpen_empty
      K₀_subset_W := Subset.rfl
      Pc := fun _ ↦ 0
      Ps := fun _ ↦ 0
      Pu := fun _ ↦ 1
      A₀ := fun _ ↦ 0
      contDiff_Pc := contDiffOn_empty
      contDiff_Ps := contDiffOn_empty
      contDiff_Pu := contDiffOn_empty
      contDiff_A₀ := contDiffOn_empty
      idem_Pc := fun _ h ↦ h.elim
      idem_Ps := fun _ h ↦ h.elim
      idem_Pu := fun _ h ↦ h.elim
      mul_Pc_Ps := fun _ h ↦ h.elim
      mul_Ps_Pc := fun _ h ↦ h.elim
      mul_Pc_Pu := fun _ h ↦ h.elim
      mul_Pu_Pc := fun _ h ↦ h.elim
      mul_Ps_Pu := fun _ h ↦ h.elim
      mul_Pu_Ps := fun _ h ↦ h.elim
      sum_projs := fun _ h ↦ h.elim
      A₀_mul_Pc := fun _ h ↦ h.elim
      Pc_mul_A₀ := fun _ h ↦ h.elim
      comm_A₀_Ps := fun _ h ↦ h.elim
      comm_A₀_Pu := fun _ h ↦ h.elim
      Kh := 1
      α := 1
      Kh_pos := one_pos
      α_pos := one_pos
      decay_s := fun _ h ↦ h.elim
      decay_u := fun _ h ↦ h.elim
      tol := η
      tol_pos := hη
      exactPc := fun _ ↦ 0
      exact_Pc_idem := fun _ h ↦ h.elim
      exact_Pc_range := fun _ h ↦ h.elim
      exact_Pc_close := fun _ h ↦ h.elim
      exact_Pc_invertible := fun _ h ↦ h.elim
      A₀_close := fun _ h ↦ h.elim },
      rfl, rfl, rfl, empty_subset _, fun _ h ↦ h.elim, fun _ h ↦ h.elim, fun _ h ↦ h.elim⟩⟩
  have hDF_cont : ContinuousOn (fderiv ℝ F) Ω := hF.continuousOn_fderiv_of_isOpen hΩ le_rfl
  have hDF_K₀ : ContinuousOn (fderiv ℝ F) K₀ := hDF_cont.mono hK₀Ω
  obtain ⟨PcStar, PsStar, PuStar, hPcStar_c, hPsStar_c, hPuStar_c,
    hrange_star, hStar_tri, hpt_dec⟩ :=
    exists_exact_continuous_splitting hΩ hF hnh hK₀M hK₀Ω
  -- Uniform decay neighborhoods around `(DF x, PsStar x)` and `(-DF x, PuStar x)`
  have hdec_pt : ∀ x : K₀, ∃ (δd Khd αd : ℝ), 0 < δd ∧ 0 < Khd ∧ 0 < αd ∧
      (∀ B P : R, ‖B - fderiv ℝ F x.val‖ < δd → ‖P - PsStar x.val‖ < δd →
        IsIdempotentElem P → Commute B P →
        ∀ t ≥ 0, ∀ v : E, ‖NormedSpace.exp (t • B) (P v)‖ ≤ Khd * Real.exp (-αd * t) * ‖v‖) ∧
      (∀ B Q : R, ‖B - fderiv ℝ F x.val‖ < δd → ‖Q - PuStar x.val‖ < δd →
        IsIdempotentElem Q → Commute B Q →
        ∀ t ≤ 0, ∀ v : E, ‖NormedSpace.exp (t • B) (Q v)‖ ≤ Khd * Real.exp (αd * t) * ‖v‖) := by
    intro x
    obtain ⟨KhL, αL, hKhL, hαL, hds, hdu⟩ := hpt_dec x.val x.property
    obtain ⟨Ks, αs, hKs, hαs, hevs⟩ := exists_uniform_exp_decay_of_cont
      (X := {p : R × R | IsIdempotentElem p.2 ∧ Commute p.1 p.2})
      (B := fun p ↦ p.val.1) (P := fun p ↦ p.val.2)
      (x₀ := ⟨(fderiv ℝ F x.val, PsStar x.val),
        ⟨(hStar_tri x.val x.property).2.1, (hStar_tri x.val x.property).2.2.2.2.2.2.2.2.2.2.2.1⟩⟩)
      (continuous_fst.comp continuous_subtypeVal).continuousAt
      (continuous_snd.comp continuous_subtypeVal).continuousAt
      (Eventually.of_forall fun p ↦ p.property.1) (Eventually.of_forall fun p ↦ p.property.2)
      hKhL hαL hds
    obtain ⟨Ku, αu, hKu, hαu, hevu⟩ := exists_uniform_exp_decay_of_cont
      (X := {p : R × R | IsIdempotentElem p.2 ∧ Commute p.1 p.2})
      (B := fun p ↦ -p.val.1) (P := fun p ↦ p.val.2)
      (x₀ := ⟨(fderiv ℝ F x.val, PuStar x.val),
        ⟨(hStar_tri x.val x.property).2.2.1,
            (hStar_tri x.val x.property).2.2.2.2.2.2.2.2.2.2.2.2.1⟩⟩)
      ((continuous_fst.comp continuous_subtypeVal).neg).continuousAt
      (continuous_snd.comp continuous_subtypeVal).continuousAt
      (Eventually.of_forall fun p ↦ p.property.1)
          (Eventually.of_forall fun p ↦ p.property.2.neg_left)
      hKhL hαL (fun t ht v ↦ by
        simpa [smul_neg, neg_smul, mul_neg, neg_mul] using hdu (-t) (by linarith) v)
    obtain ⟨δs, hδs, hδs_sub⟩ := Metric.eventually_nhds_iff.mp hevs
    obtain ⟨δu, hδu, hδu_sub⟩ := Metric.eventually_nhds_iff.mp hevu
    refine ⟨min δs δu, max Ks Ku, min αs αu, lt_min hδs hδu, lt_max_of_lt_left hKs,
      lt_min hαs hαu, ?_, ?_⟩
    · intro B P hB hP hPidem hBP t ht v
      have hdist : dist
          (⟨(B, P), ⟨hPidem, hBP⟩⟩ : {p : R × R | IsIdempotentElem p.2 ∧ Commute p.1 p.2})
          ⟨(fderiv ℝ F x.val, PsStar x.val),
            ⟨(hStar_tri x.val x.property).2.1,
                (hStar_tri x.val x.property).2.2.2.2.2.2.2.2.2.2.2.1⟩⟩ < δs := by
        change max (dist B (fderiv ℝ F x.val)) (dist P (PsStar x.val)) < δs
        rw [dist_eq_norm, dist_eq_norm]
        exact max_lt (lt_of_lt_of_le hB (min_le_left _ _)) (lt_of_lt_of_le hP (min_le_left _ _))
      refine (hδs_sub hdist t ht v).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg v))
      exact mul_le_mul (le_max_left _ _) (Real.exp_le_exp.mpr (by nlinarith [min_le_left αs αu]))
        (Real.exp_nonneg _) (by positivity)
    · intro B Q hB hQ hQidem hBQ t ht v
      have hdist : dist
          (⟨(B, Q), ⟨hQidem, hBQ⟩⟩ : {p : R × R | IsIdempotentElem p.2 ∧ Commute p.1 p.2})
          ⟨(fderiv ℝ F x.val, PuStar x.val),
            ⟨(hStar_tri x.val x.property).2.2.1,
                (hStar_tri x.val x.property).2.2.2.2.2.2.2.2.2.2.2.2.1⟩⟩ < δu := by
        change max (dist B (fderiv ℝ F x.val)) (dist Q (PuStar x.val)) < δu
        rw [dist_eq_norm, dist_eq_norm]
        exact max_lt (lt_of_lt_of_le hB (min_le_right _ _)) (lt_of_lt_of_le hQ (min_le_right _ _))
      have h1 := hδu_sub hdist (-t) (by linarith) v
      rw [show (-t) • (-B) = t • B by rw [neg_smul_neg]] at h1
      refine h1.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg v))
      exact mul_le_mul (le_max_right _ _) (Real.exp_le_exp.mpr (by nlinarith [min_le_right αs αu]))
        (Real.exp_nonneg _) (by positivity)
  choose δd Khd αd hδd hKhd hαd hdecs hdecu using hdec_pt
  have hcov_dec : ∀ x : K₀, ∃ U : Set E, IsOpen U ∧ x.val ∈ U ∧
      ∀ y ∈ K₀ ∩ U, ‖fderiv ℝ F y - fderiv ℝ F x.val‖ < δd x / 2 ∧
        ‖PsStar y - PsStar x.val‖ < δd x / 2 ∧ ‖PuStar y - PuStar x.val‖ < δd x / 2 := by
    intro x
    have hev : ∀ {f : E → R}, ContinuousOn f K₀ →
        ∀ᶠ y in 𝓝 x.val, y ∈ K₀ → ‖f y - f x.val‖ < δd x / 2 := fun {f} hf ↦ by
      rw [← eventually_nhdsWithin_iff]
      refine ((hf x.val x.property).sub continuousWithinAt_const).norm.eventually (gt_mem_nhds ?_)
      simpa using half_pos (hδd x)
    obtain ⟨U, hU_sub, hU_open, hxU⟩ :=
      _root_.mem_nhds_iff.mp ((hev hDF_K₀).and ((hev hPsStar_c).and (hev hPuStar_c)))
    exact ⟨U, hU_open, hxU, fun y ⟨hyK, hyU⟩ ↦
      ⟨(hU_sub hyU).1 hyK, (hU_sub hyU).2.1 hyK, (hU_sub hyU).2.2 hyK⟩⟩
  choose Ud hUd_open hxUd hUd_bd using hcov_dec
  obtain ⟨sd, hsd_cov⟩ := hK₀.elim_finite_subcover Ud hUd_open
    (fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, hxUd ⟨x, hx⟩⟩)
  have hsd_ne : sd.Nonempty := by
    obtain ⟨x, hx⟩ := hK₀ne
    obtain ⟨i, hi, _⟩ := mem_iUnion₂.mp (hsd_cov hx)
    exact ⟨i, hi⟩
  let δ_dec : ℝ := sd.inf' hsd_ne (fun i ↦ δd i / 2)
  have hδ_dec : 0 < δ_dec := (Finset.lt_inf'_iff hsd_ne).mpr fun i _ ↦ half_pos (hδd i)
  let Kh : ℝ := sd.sup' hsd_ne Khd
  have hKh_pos : 0 < Kh := by
    obtain ⟨i, hi⟩ := hsd_ne
    exact lt_of_lt_of_le (hKhd i) (Finset.le_sup' Khd hi)
  let α : ℝ := sd.inf' hsd_ne αd
  have hα_pos : 0 < α := (Finset.lt_inf'_iff hsd_ne).mpr fun i _ ↦ hαd i
  obtain ⟨xc, -, hxc⟩ := hK₀.exists_isMaxOn hK₀ne hPcStar_c.norm
  obtain ⟨xs, -, hxs⟩ := hK₀.exists_isMaxOn hK₀ne hPsStar_c.norm
  obtain ⟨xu, -, hxu⟩ := hK₀.exists_isMaxOn hK₀ne hPuStar_c.norm
  obtain ⟨xA, -, hxA⟩ := hK₀.exists_isMaxOn hK₀ne hDF_K₀.norm
  let M : ℝ := max (max ‖PcStar xc‖ ‖PsStar xs‖) (max ‖PuStar xu‖ ‖fderiv ℝ F xA‖) + 2
  have hM_ge1 : 1 ≤ M := by
    have h0 : 0 ≤ max (max ‖PcStar xc‖ ‖PsStar xs‖) (max ‖PuStar xu‖ ‖fderiv ℝ F xA‖) :=
      le_trans (norm_nonneg _) (le_trans (le_max_left _ _) (le_max_left _ _))
    linarith
  refine ⟨Kh, α, M, hKh_pos, hα_pos, hM_ge1, fun {η} hη ↦ ?_⟩
  let ε_tgt : ℝ := min (min η 1) δ_dec
  have hε_tgt : 0 < ε_tgt := lt_min (lt_min hη one_pos) hδ_dec
  have hε_le1 : ε_tgt ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  obtain ⟨W₂, Pc, Ps, Pu, A₀, hW₂_open, hK₀_W₂, hW₂_Ω, hPc_cd₂, hPs_cd₂, hPu_cd₂, hA₀_cd₂,
    halg, herr⟩ :=
    exists_smooth_approx_splitting_on_open hΩ hK₀ hK₀ne hK₀Ω hPcStar_c hPsStar_c hPuStar_c hDF_K₀
      hStar_tri hε_tgt hε_le1
  let Wdec : Set E := ⋃ i ∈ sd,
    {x ∈ W₂ | ‖A₀ x - fderiv ℝ F i.val‖ < δd i ∧ ‖Ps x - PsStar i.val‖ < δd i ∧
      ‖Pu x - PuStar i.val‖ < δd i}
  have hWdec_open : IsOpen Wdec := by
    refine isOpen_biUnion fun i _ ↦ ?_
    have h1 : IsOpen (W₂ ∩ {x | ‖A₀ x - fderiv ℝ F i.val‖ < δd i}) :=
      ((hA₀_cd₂.continuousOn.sub continuousOn_const).norm).isOpen_inter_preimage hW₂_open isOpen_Iio
    have h2 : IsOpen (W₂ ∩ {x | ‖Ps x - PsStar i.val‖ < δd i}) :=
      ((hPs_cd₂.continuousOn.sub continuousOn_const).norm).isOpen_inter_preimage hW₂_open isOpen_Iio
    have h3 : IsOpen (W₂ ∩ {x | ‖Pu x - PuStar i.val‖ < δd i}) :=
      ((hPu_cd₂.continuousOn.sub continuousOn_const).norm).isOpen_inter_preimage hW₂_open isOpen_Iio
    convert (h1.inter h2).inter h3 using 1
    ext x; simp [and_assoc, and_left_comm, and_comm]
  have hWdec_sub₂ : Wdec ⊆ W₂ := fun x hx ↦ (mem_iUnion₂.mp hx).choose_spec.2.1
  have hK₀_Wdec : K₀ ⊆ Wdec := by
    intro x hx
    obtain ⟨i, his, hxi⟩ := mem_iUnion₂.mp (hsd_cov hx)
    obtain ⟨hbdA, hbdS, hbdU⟩ := hUd_bd i x ⟨hx, hxi⟩
    have hε_le : ε_tgt ≤ δd i / 2 :=
      (min_le_right _ _).trans (Finset.inf'_le (fun j ↦ δd j / 2) his)
    have htri : ∀ a b c : R, ‖a - b‖ < ε_tgt → ‖b - c‖ < δd i / 2 → ‖a - c‖ < δd i :=
      fun a b c hab hbc ↦ by
        have h := norm_add_le (a - b) (b - c)
        rw [sub_add_sub_cancel] at h
        linarith
    exact mem_iUnion₂.mpr ⟨i, his, hK₀_W₂ hx,
      htri _ _ _ (herr x hx).2.2.2.2 hbdA,
      htri _ _ _ (herr x hx).2.2.1 hbdS,
      htri _ _ _ (herr x hx).2.2.2.1 hbdU⟩
  refine ⟨{
      W := Wdec
      isOpen_W := hWdec_open
      K₀_subset_W := hK₀_Wdec
      Pc := Pc
      Ps := Ps
      Pu := Pu
      A₀ := A₀
      contDiff_Pc := hPc_cd₂.mono hWdec_sub₂
      contDiff_Ps := hPs_cd₂.mono hWdec_sub₂
      contDiff_Pu := hPu_cd₂.mono hWdec_sub₂
      contDiff_A₀ := hA₀_cd₂.mono hWdec_sub₂
      idem_Pc := fun x hx ↦ (halg x (hWdec_sub₂ hx)).1
      idem_Ps := fun x hx ↦ (halg x (hWdec_sub₂ hx)).2.1
      idem_Pu := fun x hx ↦ (halg x (hWdec_sub₂ hx)).2.2.1
      mul_Pc_Ps := fun x hx ↦ (halg x (hWdec_sub₂ hx)).2.2.2.1
      mul_Ps_Pc := fun x hx ↦ (halg x (hWdec_sub₂ hx)).2.2.2.2.1
      mul_Pc_Pu := fun x hx ↦ (halg x (hWdec_sub₂ hx)).2.2.2.2.2.1
      mul_Pu_Pc := fun x hx ↦ (halg x (hWdec_sub₂ hx)).2.2.2.2.2.2.1
      mul_Ps_Pu := fun x hx ↦ (halg x (hWdec_sub₂ hx)).2.2.2.2.2.2.2.1
      mul_Pu_Ps := fun x hx ↦ (halg x (hWdec_sub₂ hx)).2.2.2.2.2.2.2.2.1
      sum_projs := fun x hx ↦ (halg x (hWdec_sub₂ hx)).2.2.2.2.2.2.2.2.2.1
      A₀_mul_Pc := fun x hx ↦ (halg x (hWdec_sub₂ hx)).2.2.2.2.2.2.2.2.2.2.1
      Pc_mul_A₀ := fun x hx ↦ (halg x (hWdec_sub₂ hx)).2.2.2.2.2.2.2.2.2.2.2.1
      comm_A₀_Ps := fun x hx ↦ (halg x (hWdec_sub₂ hx)).2.2.2.2.2.2.2.2.2.2.2.2.1
      comm_A₀_Pu := fun x hx ↦ (halg x (hWdec_sub₂ hx)).2.2.2.2.2.2.2.2.2.2.2.2.2
      Kh := Kh
      α := α
      Kh_pos := hKh_pos
      α_pos := hα_pos
      decay_s := fun x hx t ht v ↦ by
        obtain ⟨i, his, hx₂, hA_lt, hS_lt, _⟩ := mem_iUnion₂.mp hx
        have h1 := hdecs i (A₀ x) (Ps x) hA_lt hS_lt (halg x hx₂).2.1
          (halg x hx₂).2.2.2.2.2.2.2.2.2.2.2.2.1 t ht v
        refine h1.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg v))
        exact mul_le_mul (Finset.le_sup' Khd his)
          (Real.exp_le_exp.mpr (by nlinarith [Finset.inf'_le αd his]))
          (Real.exp_nonneg _) (by positivity)
      decay_u := fun x hx t ht v ↦ by
        obtain ⟨i, his, hx₂, hA_lt, _, hU_lt⟩ := mem_iUnion₂.mp hx
        have h1 := hdecu i (A₀ x) (Pu x) hA_lt hU_lt (halg x hx₂).2.2.1
          (halg x hx₂).2.2.2.2.2.2.2.2.2.2.2.2.2 t ht v
        refine h1.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg v))
        exact mul_le_mul (Finset.le_sup' Khd his)
          (Real.exp_le_exp.mpr (by nlinarith [Finset.inf'_le αd his]))
          (Real.exp_nonneg _) (by positivity)
      tol := η
      tol_pos := hη
      exactPc := PcStar
      exact_Pc_idem := fun x hx ↦ (hStar_tri x hx).1
      exact_Pc_range := hrange_star
      exact_Pc_close := fun x hx ↦
        (herr x hx).1.trans_le ((min_le_left _ _).trans (min_le_left _ _))
      exact_Pc_invertible := fun x hx ↦ (herr x hx).2.1
      A₀_close := fun x hx ↦
        (herr x hx).2.2.2.2.trans_le ((min_le_left _ _).trans (min_le_left _ _)) },
    rfl, rfl, rfl, fun x hx ↦ hW₂_Ω (hWdec_sub₂ hx), fun x hx ↦ ?_,
    fun x hx ↦ (herr x hx).2.2.2.2.trans_le ((min_le_left _ _).trans (min_le_left _ _)),
    fun x hx ↦ (herr x hx).1.trans_le ((min_le_left _ _).trans (min_le_left _ _))⟩
  have hMsub : max (max ‖PcStar xc‖ ‖PsStar xs‖) (max ‖PuStar xu‖ ‖fderiv ℝ F xA‖) = M - 2 := by
    dsimp [M]; ring
  have hbd : ∀ {a b : R}, ‖a - b‖ < ε_tgt → ‖b‖ ≤ M - 2 → ‖a‖ ≤ M := fun {a b} hab hb ↦ by
    have htri : ‖a‖ ≤ ‖a - b‖ + ‖b‖ := by simpa [sub_add_cancel] using norm_add_le (a - b) b
    linarith
  exact ⟨hbd (herr x hx).1 (hMsub ▸ (hxc hx).trans ((le_max_left _ _).trans (le_max_left _ _))),
    hbd (herr x hx).2.2.1 (hMsub ▸ (hxs hx).trans ((le_max_right _ _).trans (le_max_left _ _))),
    hbd (herr x hx).2.2.2.1 (hMsub ▸ (hxu hx).trans ((le_max_left _ _).trans (le_max_right _ _))),
    hbd (herr x hx).2.2.2.2
      (hMsub ▸ (hxA hx).trans ((le_max_right _ _).trans (le_max_right _ _)))⟩

end GlobalSplitting

end PaperLib.Dynamics
