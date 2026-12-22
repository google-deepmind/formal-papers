/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Flow.CompleteLyapunov.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Dynamics.Flow.CompleteLyapunov.CantorSeries
import PaperLib.Dynamics.Flow.CompleteLyapunov.PairLyapunov
import PaperLib.Dynamics.Flow.CompleteLyapunov.Rescaling
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.Bases
import TauCeti.Analysis.Calculus.Gradient

/-!
# The Suhr–Hafstein Smooth Complete Lyapunov Theorem and Rescaled Corollaries

This module proves the Suhr–Hafstein smooth complete Lyapunov theorem under standard Lean axioms,
proves linear-isometry invariance of open-domain flows, chain recurrence, and complete Lyapunov
functions, and derives consequences for arbitrary regularity $l$, global Euclidean phase space,
finite-dimensional real inner product spaces, and incomplete $C^1$ vector fields via smooth complete
positive rescalings:

1. **Linear-isometry transport**:
   conjugation of `ODE.localFlowDomain`, `ODE.localFlow`, `ODE.IsCompleteOn`,
   `ODE.chainRecurrentSetOn`, `ODE.ChainTransitiveRelOn`, `Dynamics.orbitalDeriv`,
   `ODE.IsLyapunovOn`, and `ODE.IsCompleteLyapunovOn` across any linear isometric equivalence
   $e : E \simeq_{\mathrm{li}} F$.
2. **Suhr–Hafstein theorem (`ODE.exists_smooth_completeLyapunovOn`)**:
   every complete $C^1$ vector field $X$ on open $U \subseteq \mathbb{R}^n$ admits a complete
   $C^\infty$-Lyapunov function $\tau$ with $\nabla \tau = 0$ on $\mathcal{R}_X$ and
   $\dot{\tau}_X < 0$ on $U \setminus \mathcal{R}_X$, proved via smooth pair Lyapunov separation
   (`PaperLib.Dynamics.Flow.CompleteLyapunov.PairLyapunov`) and Cantor-weighted Fréchet series
   (`PaperLib.Dynamics.Flow.CompleteLyapunov.CantorSeries`).
3. **Finite-regularity, finite-dimensional, and rescaled corollaries**:
   critical-set identities $\{p \in U \mid \nabla \tau(p) = 0\} =
   \{p \in U \mid \dot{\tau}_X(p) = 0\} = \mathcal{R}_X$, finite-regularity $C^l$ and global
   $\mathbb{R}^n$ specializations, transport to finite-dimensional real inner product spaces, and
   rescaled smooth Lyapunov functions for arbitrary $C^1$ vector fields relative to compact subsets.

## Main results

* `ODE.mem_localFlowDomain_conj_linearIsometryEquiv_iff`,
  `ODE.localFlow_conj_linearIsometryEquiv`, `ODE.isCompleteOn_conj_linearIsometryEquiv_iff`,
  `ODE.isChainRecurrentOn_conj_linearIsometryEquiv_iff`,
  `ODE.chainRecurrentSetOn_conj_linearIsometryEquiv`,
  `ODE.chainTransitiveRelOn_conj_linearIsometryEquiv_iff`,
  `ODE.orbitalDeriv_comp_linearIsometryEquiv`,
  `ODE.isLyapunovOn_comp_linearIsometryEquiv_iff`,
  `ODE.isCompleteLyapunovOn_comp_linearIsometryEquiv_iff`
* `ODE.exists_smooth_completeLyapunovOn`
* `ODE.exists_completeLyapunovOn_of_isCompleteOn`, `ODE.exists_completeLyapunovOn_univ`,
  `ODE.exists_completeLyapunovOn_of_finiteDimensional`
* `ODE.exists_rescaled_smooth_completeLyapunovOn_of_finiteDimensional`,
  `ODE.exists_rescaled_smooth_completeLyapunovOn`

## References

* S. Suhr and S. Hafstein, *Smooth complete Lyapunov functions for ODEs*,
  J. Math. Anal. Appl. **499** (2021), no. 1, 125003, Theorem 1.2 and Definition 4.5.
  DOI: `10.1016/j.jmaa.2021.125003`.
* C. C. Conley, *Isolated Invariant Sets and the Morse Index*,
  CBMS Regional Conference Series in Mathematics **38**, American Mathematical Society,
  Providence, RI, 1978, II.§6.4. DOI: `10.1090/cbms/038`.
* P. Bernhard and S. Suhr, *Lyapunov functions and Conley decomposition*,
  Commun. Math. Phys. **359** (2018), 467–498.
* A. Katok and B. Hasselblatt, *Introduction to the Modern Theory of Dynamical Systems*,
  Encyclopedia of Mathematics and its Applications **54**, Cambridge University Press, 1995.
  DOI: `10.1017/cbo9780511809187`.
* C. Chicone, *Ordinary Differential Equations with Applications*,
  Texts in Applied Mathematics **34**, Springer, New York, 1999.
  DOI: `10.1007/b97645`.
* M. Hurley, *Chain recurrence, semiflows, and gradients*,
  J. Dynam. Differential Equations **7** (1995), no. 3, 437–456.
  DOI: `10.1007/bf02219371`.
* J. A. De Souza, *Complete Lyapunov functions of control systems*,
  Systems Control Lett. **61** (2012), no. 2, 322–326.
  DOI: `10.1016/j.sysconle.2011.11.013`.
* C. Argáez, P. Giesl, and S. Hafstein, *Computational Approach for Complete Lyapunov Functions*,
  in *Dynamical Systems in Theoretical Perspective*, Springer Proc. Math. Stat. **248**,
  Springer, Cham, 2018. DOI: `10.1007/978-3-319-96598-7_1`.
* Peter Giesl, Sigurdur Hafstein, Stefan Suhr, *Existence of complete Lyapunov functions with
  prescribed orbital derivative*, arXiv:2107.00634 (2021) (source licensed under CC BY 4.0).

## Tags

complete Lyapunov function, chain recurrence, Suhr-Hafstein theorem, autonomous ODE,
smooth rescaling
-/

public section

noncomputable section

open Filter Function InnerProductSpace Metric Real Set TopologicalSpace
open scoped ContDiff Gradient RealInnerProductSpace Topology

namespace ODE

/-! ### Part 1: Linear-isometry transport under standard Lean axioms -/

section LinearIsometryFlow

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private lemma preimage_symm_preimage (e : E ≃ₗᵢ[ℝ] F) (U : Set E) :
    (e : E → F) ⁻¹' (e.symm ⁻¹' U) = U := by
  ext x
  simp

private lemma conj_symm_conj (e : E ≃ₗᵢ[ℝ] F) (X : E → E) :
    (fun x ↦ e.symm (e (X (e.symm (e x))))) = X :=
  funext fun x ↦ by simp

private lemma contDiffOn_conj_linearIsometryEquiv {U : Set E} {X : E → E}
    (hX : ContDiffOn ℝ 1 X U) (e : E ≃ₗᵢ[ℝ] F) :
    ContDiffOn ℝ 1 (fun y ↦ e (X (e.symm y))) (e.symm ⁻¹' U) :=
  e.contDiff.comp_contDiffOn (hX.comp e.symm.contDiff.contDiffOn fun _ hy ↦ hy)

private theorem mem_localFlowDomain_and_eq_conj_linearIsometryEquiv {U : Set E} (hU : IsOpen U)
    {X : E → E} (hX : ContDiffOn ℝ 1 X U) (e : E ≃ₗᵢ[ℝ] F) {t : ℝ} {p : E}
    (ht : (t, p) ∈ localFlowDomain U X) :
    (t, e p) ∈ localFlowDomain (e.symm ⁻¹' U) (fun y ↦ e (X (e.symm y))) ∧
      localFlow (e.symm ⁻¹' U) (fun y ↦ e (X (e.symm y))) t (e p) =
        e (localFlow U X t p) := by
  let γ : ℝ → F := fun s ↦ e (localFlow U X s p)
  have hγ0 : γ 0 = e p := congrArg e (localFlow_zero U X p)
  have hγ_sol : ∀ s ∈ {s : ℝ | (s, p) ∈ localFlowDomain U X},
      γ s ∈ e.symm ⁻¹' U ∧ HasDerivAt γ ((fun y ↦ e (X (e.symm y))) (γ s)) s := fun s hs ↦ by
    refine ⟨by simpa [γ] using localFlow_mem hs, ?_⟩
    have hd := e.toLinearIsometry.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_localFlow hU hX hs)
    change HasDerivAt γ (e (X (e.symm (e (localFlow U X s p))))) s
    rw [e.symm_apply_apply]
    exact hd
  obtain ⟨hdom, heq⟩ := subset_localFlowDomain_and_eqOn_of_solution
    (e.symm.continuous.isOpen_preimage U hU) (contDiffOn_conj_linearIsometryEquiv hX e)
    (isOpen_localFlowDomain_slice U X p) (ordConnected_localFlowDomain_slice U X p)
    (zero_mem_localFlowDomain_of_mem ht) hγ0 hγ_sol
  exact ⟨hdom t ht, (heq ht).symm⟩

/-- Conjugating a $C^1$ vector field on open $U \subseteq E$ by a linear isometric equivalence
$e : E \simeq_{\mathrm{li}} F$ preserves membership in `ODE.localFlowDomain`. -/
theorem mem_localFlowDomain_conj_linearIsometryEquiv_iff {U : Set E} (hU : IsOpen U)
    {X : E → E} (hX : ContDiffOn ℝ 1 X U) (e : E ≃ₗᵢ[ℝ] F) {t : ℝ} {p : E} :
    (t, e p) ∈ localFlowDomain (e.symm ⁻¹' U) (fun y ↦ e (X (e.symm y))) ↔
      (t, p) ∈ localFlowDomain U X := by
  refine ⟨fun ht' ↦ ?_, fun ht ↦ (mem_localFlowDomain_and_eq_conj_linearIsometryEquiv hU hX e ht).1⟩
  have hback := (mem_localFlowDomain_and_eq_conj_linearIsometryEquiv
    (e.symm.continuous.isOpen_preimage U hU) (contDiffOn_conj_linearIsometryEquiv hX e)
    e.symm ht').1
  rwa [e.symm_symm, preimage_symm_preimage, conj_symm_conj, e.symm_apply_apply] at hback

/-- Equivariance of `ODE.localFlow` under conjugation by a linear isometric equivalence
$e : E \simeq_{\mathrm{li}} F$. -/
theorem localFlow_conj_linearIsometryEquiv {U : Set E} (hU : IsOpen U)
    {X : E → E} (hX : ContDiffOn ℝ 1 X U) (e : E ≃ₗᵢ[ℝ] F) {t : ℝ} {p : E}
    (ht : (t, p) ∈ localFlowDomain U X) :
    localFlow (e.symm ⁻¹' U) (fun y ↦ e (X (e.symm y))) t (e p) =
      e (localFlow U X t p) :=
  (mem_localFlowDomain_and_eq_conj_linearIsometryEquiv hU hX e ht).2

/-- Conjugating a $C^1$ vector field on open $U \subseteq E$ by a linear isometric equivalence
$e : E \simeq_{\mathrm{li}} F$ preserves `ODE.IsCompleteOn`. -/
theorem isCompleteOn_conj_linearIsometryEquiv_iff {U : Set E} (hU : IsOpen U)
    {X : E → E} (hX : ContDiffOn ℝ 1 X U) (e : E ≃ₗᵢ[ℝ] F) :
    IsCompleteOn (e.symm ⁻¹' U) (fun y ↦ e (X (e.symm y))) ↔ IsCompleteOn U X := by
  rw [isCompleteOn_iff, isCompleteOn_iff]
  exact ⟨fun hc' p hp t ↦ (mem_localFlowDomain_conj_linearIsometryEquiv_iff hU hX e).mp
    (hc' (e p) (by simpa using hp) t),
    fun hc y hy t ↦ by simpa using
      (mem_localFlowDomain_conj_linearIsometryEquiv_iff hU hX e).mpr (hc (e.symm y) hy t)⟩

private lemma isLocalGaugeChain_conj_linearIsometryEquiv {U : Set E} (hU : IsOpen U)
    {X : E → E} (hX : ContDiffOn ℝ 1 X U) (e : E ≃ₗᵢ[ℝ] F)
    {ε : E → ℝ} {T : ℝ} (hT : 0 ≤ T) {m : ℕ} {pts : ℕ → E} {times : ℕ → ℝ}
    (hch : IsLocalGaugeChain U X ε T m pts times) :
    IsLocalGaugeChain (e.symm ⁻¹' U) (fun y ↦ e (X (e.symm y)))
      (fun y ↦ ε (e.symm y)) T m (fun i ↦ e (pts i)) times := by
  rw [isLocalGaugeChain_iff] at hch ⊢
  refine ⟨hch.1, fun i hi ↦ by simpa using hch.2.1 i hi, fun i hi ↦ ?_⟩
  obtain ⟨hti, hdom, hdist⟩ := hch.2.2 i hi
  refine ⟨hti, fun s hs ↦
    (mem_localFlowDomain_conj_linearIsometryEquiv_iff hU hX e).mpr (hdom s hs), ?_⟩
  rw [localFlow_conj_linearIsometryEquiv hU hX e (hdom (times i) ⟨hT.trans hti, le_rfl⟩),
    e.isometry.dist_eq, e.symm_apply_apply]
  exact hdist

private lemma isChainRecurrentOn_conj_of_isChainRecurrentOn {U : Set E} (hU : IsOpen U)
    {X : E → E} (hX : ContDiffOn ℝ 1 X U) (e : E ≃ₗᵢ[ℝ] F) {p : E}
    (hp : IsChainRecurrentOn U X p) :
    IsChainRecurrentOn (e.symm ⁻¹' U) (fun y ↦ e (X (e.symm y))) (e p) := by
  rw [isChainRecurrentOn_iff] at hp ⊢
  refine ⟨by simpa using hp.1, fun T hT ε' hε'_cont hε'_pos ↦ ?_⟩
  obtain ⟨m, pts, times, hch, h0, hm⟩ := hp.2 T hT (fun x ↦ ε' (e x))
    (hε'_cont.comp e.continuous.continuousOn fun _ hx ↦ by simpa using hx)
    (fun x hx ↦ hε'_pos (e x) (by simpa using hx))
  have hch' := isLocalGaugeChain_conj_linearIsometryEquiv hU hX e hT.le hch
  have hε_eq : (fun y ↦ ε' (e (e.symm y))) = ε' := funext fun y ↦ by simp
  rw [hε_eq] at hch'
  exact ⟨m, fun i ↦ e (pts i), times, hch', congrArg e h0, congrArg e hm⟩

/-- Invariance of `ODE.IsChainRecurrentOn` under conjugation by a linear isometric equivalence
$e : E \simeq_{\mathrm{li}} F$. -/
theorem isChainRecurrentOn_conj_linearIsometryEquiv_iff {U : Set E} (hU : IsOpen U)
    {X : E → E} (hX : ContDiffOn ℝ 1 X U) (e : E ≃ₗᵢ[ℝ] F) {p : E} :
    IsChainRecurrentOn (e.symm ⁻¹' U) (fun y ↦ e (X (e.symm y))) (e p) ↔
      IsChainRecurrentOn U X p := by
  refine ⟨fun hp' ↦ ?_, isChainRecurrentOn_conj_of_isChainRecurrentOn hU hX e⟩
  have hback := isChainRecurrentOn_conj_of_isChainRecurrentOn
    (e.symm.continuous.isOpen_preimage U hU) (contDiffOn_conj_linearIsometryEquiv hX e) e.symm hp'
  rwa [e.symm_symm, preimage_symm_preimage, conj_symm_conj, e.symm_apply_apply] at hback

/-- Equivariance of `ODE.chainRecurrentSetOn` under conjugation by a linear isometric equivalence
$e : E \simeq_{\mathrm{li}} F$. -/
theorem chainRecurrentSetOn_conj_linearIsometryEquiv {U : Set E} (hU : IsOpen U)
    {X : E → E} (hX : ContDiffOn ℝ 1 X U) (e : E ≃ₗᵢ[ℝ] F) :
    chainRecurrentSetOn (e.symm ⁻¹' U) (fun y ↦ e (X (e.symm y))) =
      e.symm ⁻¹' chainRecurrentSetOn U X := by
  ext y
  rw [mem_chainRecurrentSetOn_iff, mem_preimage, mem_chainRecurrentSetOn_iff,
    ← isChainRecurrentOn_conj_linearIsometryEquiv_iff hU hX e, e.apply_symm_apply]

private lemma chainTransitiveRelOn_conj_of_chainTransitiveRelOn {U : Set E} (hU : IsOpen U)
    {X : E → E} (hX : ContDiffOn ℝ 1 X U) (e : E ≃ₗᵢ[ℝ] F) {p q : E}
    (hpq : ChainTransitiveRelOn U X p q) :
    ChainTransitiveRelOn (e.symm ⁻¹' U) (fun y ↦ e (X (e.symm y))) (e p) (e q) := by
  rw [chainTransitiveRelOn_iff] at hpq ⊢
  rcases hpq with ⟨hp, hq, T, hT, hchain⟩
  refine ⟨isChainRecurrentOn_conj_of_isChainRecurrentOn hU hX e hp,
    isChainRecurrentOn_conj_of_isChainRecurrentOn hU hX e hq, T, hT,
    fun ε' hε'_cont hε'_pos ↦ ?_⟩
  obtain ⟨m, pts, times, hch, h0, hm, k, hk, hpts_k⟩ := hchain (fun x ↦ ε' (e x))
    (hε'_cont.comp e.continuous.continuousOn fun _ hx ↦ by simpa using hx)
    (fun x hx ↦ hε'_pos (e x) (by simpa using hx))
  have hch' := isLocalGaugeChain_conj_linearIsometryEquiv hU hX e hT.le hch
  have hε_eq : (fun y ↦ ε' (e (e.symm y))) = ε' := funext fun y ↦ by simp
  rw [hε_eq] at hch'
  exact ⟨m, fun i ↦ e (pts i), times, hch', congrArg e h0, congrArg e hm,
    k, hk, congrArg e hpts_k⟩

/-- Invariance of `ODE.ChainTransitiveRelOn` under conjugation by a linear isometric equivalence
$e : E \simeq_{\mathrm{li}} F$. -/
theorem chainTransitiveRelOn_conj_linearIsometryEquiv_iff {U : Set E} (hU : IsOpen U)
    {X : E → E} (hX : ContDiffOn ℝ 1 X U) (e : E ≃ₗᵢ[ℝ] F) {p q : E} :
    ChainTransitiveRelOn (e.symm ⁻¹' U) (fun y ↦ e (X (e.symm y))) (e p) (e q) ↔
      ChainTransitiveRelOn U X p q := by
  refine ⟨fun hpq' ↦ ?_, chainTransitiveRelOn_conj_of_chainTransitiveRelOn hU hX e⟩
  have hback := chainTransitiveRelOn_conj_of_chainTransitiveRelOn
    (e.symm.continuous.isOpen_preimage U hU) (contDiffOn_conj_linearIsometryEquiv hX e) e.symm hpq'
  rwa [e.symm_symm, preimage_symm_preimage, conj_symm_conj, e.symm_apply_apply,
    e.symm_apply_apply] at hback

end LinearIsometryFlow

section LinearIsometryLyapunov

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- Equivariance of `Dynamics.orbitalDeriv` under pullback along a linear isometric equivalence
$e : E \simeq_{\mathrm{li}} F$. -/
theorem orbitalDeriv_comp_linearIsometryEquiv (e : E ≃ₗᵢ[ℝ] F) (X : E → E) (f : F → ℝ)
    (p : E) :
    Dynamics.orbitalDeriv X (f ∘ e) p =
      Dynamics.orbitalDeriv (fun y ↦ e (X (e.symm y))) f (e p) := by
  rw [Dynamics.orbitalDeriv_eq_inner_gradient, Dynamics.orbitalDeriv_eq_inner_gradient,
    TauCeti.gradient_comp_linearIsometryEquiv_right,
    e.symm_apply_apply, ← e.inner_map_map (e.symm (∇ f (e p))) (X p), e.apply_symm_apply]

private lemma isLyapunovOn_comp_of_isLyapunovOn {l : ℕ∞} {U : Set E} {X : E → E}
    (e : E ≃ₗᵢ[ℝ] F) {τ : F → ℝ}
    (hτ : IsLyapunovOn l (e.symm ⁻¹' U) (fun y ↦ e (X (e.symm y))) τ) :
    IsLyapunovOn l U X (τ ∘ e) := by
  rw [isLyapunovOn_iff]
  refine ⟨hτ.contDiffOn.comp e.contDiff.contDiffOn fun _ hx ↦ by simpa using hx,
    fun p hp ↦ ?_, fun p hp hg ↦ ?_⟩
  · rw [orbitalDeriv_comp_linearIsometryEquiv]
    exact hτ.orbitalDeriv_nonpos (by simpa using hp)
  · rw [TauCeti.gradient_comp_linearIsometryEquiv_right] at hg
    rw [orbitalDeriv_comp_linearIsometryEquiv]
    exact hτ.orbitalDeriv_neg_of_gradient_ne_zero (by simpa using hp) fun h0 ↦ hg (by simp [h0])

/-- Equivalence of `ODE.IsLyapunovOn` under pullback along a linear isometric equivalence
$e : E \simeq_{\mathrm{li}} F$. -/
theorem isLyapunovOn_comp_linearIsometryEquiv_iff {l : ℕ∞} {U : Set E} {X : E → E}
    (e : E ≃ₗᵢ[ℝ] F) {τ : F → ℝ} :
    IsLyapunovOn l U X (τ ∘ e) ↔
      IsLyapunovOn l (e.symm ⁻¹' U) (fun y ↦ e (X (e.symm y))) τ := by
  refine ⟨fun hτ ↦ ?_, isLyapunovOn_comp_of_isLyapunovOn e⟩
  have hτ' : IsLyapunovOn l (e.symm.symm ⁻¹' (e.symm ⁻¹' U))
      (fun x ↦ e.symm ((fun y ↦ e (X (e.symm y))) (e.symm.symm x))) (τ ∘ e) := by
    rwa [e.symm_symm, preimage_symm_preimage, conj_symm_conj]
  have hback := isLyapunovOn_comp_of_isLyapunovOn
    (U := e.symm ⁻¹' U) (X := fun y ↦ e (X (e.symm y))) e.symm (τ := τ ∘ e) hτ'
  have hcomp : (τ ∘ e) ∘ e.symm = τ := funext fun y ↦ by simp
  rwa [hcomp] at hback

private lemma isCompleteLyapunovOn_comp_of_isCompleteLyapunovOn {l : ℕ∞} {U : Set E}
    (hU : IsOpen U) {X : E → E} (hX : ContDiffOn ℝ 1 X U) (e : E ≃ₗᵢ[ℝ] F) {τ : F → ℝ}
    (hτ : IsCompleteLyapunovOn l (e.symm ⁻¹' U) (fun y ↦ e (X (e.symm y))) τ) :
    IsCompleteLyapunovOn l U X (τ ∘ e) := by
  let U' : Set F := e.symm ⁻¹' U
  let X' : F → F := fun y ↦ e (X (e.symm y))
  have himg_R : e '' chainRecurrentSetOn U X = chainRecurrentSetOn U' X' := by
    rw [chainRecurrentSetOn_conj_linearIsometryEquiv hU hX e]
    ext y
    exact ⟨fun ⟨x, hx, heq⟩ ↦ by subst heq; simpa using hx,
      fun hy ↦ ⟨e.symm y, hy, e.apply_symm_apply y⟩⟩
  rw [isCompleteLyapunovOn_iff]
  refine ⟨isLyapunovOn_comp_of_isLyapunovOn e hτ.isLyapunovOn, fun p hp t ht hdom ↦ ?_, ?_,
    (forall_levelSet_eq_chainTransitiveComponentOn_iff).mpr fun p hp q hq ↦ ?_⟩
  · have hp' : e p ∈ U' \ chainRecurrentSetOn U' X' :=
      ⟨by simpa [U'] using hp.1, fun hR ↦ hp.2 <| mem_chainRecurrentSetOn_iff.mpr <|
        (isChainRecurrentOn_conj_linearIsometryEquiv_iff hU hX e).mp
          (mem_chainRecurrentSetOn_iff.mp hR)⟩
    have hlt := hτ.strict_decrease hp' ht
      ((mem_localFlowDomain_conj_linearIsometryEquiv_iff hU hX e).mpr hdom)
    rwa [localFlow_conj_linearIsometryEquiv hU hX e hdom] at hlt
  · rw [image_comp, himg_R]
    exact hτ.isNowhereDense_image
  · have hp' : e p ∈ chainRecurrentSetOn U' X' := mem_chainRecurrentSetOn_iff.mpr <|
      (isChainRecurrentOn_conj_linearIsometryEquiv_iff hU hX e).mpr
        (mem_chainRecurrentSetOn_iff.mp hp)
    have hq' : e q ∈ chainRecurrentSetOn U' X' := mem_chainRecurrentSetOn_iff.mpr <|
      (isChainRecurrentOn_conj_linearIsometryEquiv_iff hU hX e).mpr
        (mem_chainRecurrentSetOn_iff.mp hq)
    exact (hτ.eq_iff_chainTransitiveRelOn hp' hq').trans
      (chainTransitiveRelOn_conj_linearIsometryEquiv_iff hU hX e)

/-- Equivalence of `ODE.IsCompleteLyapunovOn` under pullback along a linear isometric equivalence
$e : E \simeq_{\mathrm{li}} F$. -/
theorem isCompleteLyapunovOn_comp_linearIsometryEquiv_iff {l : ℕ∞} {U : Set E}
    (hU : IsOpen U) {X : E → E} (hX : ContDiffOn ℝ 1 X U) (e : E ≃ₗᵢ[ℝ] F) {τ : F → ℝ} :
    IsCompleteLyapunovOn l U X (τ ∘ e) ↔
      IsCompleteLyapunovOn l (e.symm ⁻¹' U) (fun y ↦ e (X (e.symm y))) τ := by
  refine ⟨fun hτ ↦ ?_, isCompleteLyapunovOn_comp_of_isCompleteLyapunovOn hU hX e⟩
  have hτ' : IsCompleteLyapunovOn l (e.symm.symm ⁻¹' (e.symm ⁻¹' U))
      (fun x ↦ e.symm ((fun y ↦ e (X (e.symm y))) (e.symm.symm x))) (τ ∘ e) := by
    rwa [e.symm_symm, preimage_symm_preimage, conj_symm_conj]
  have hback := isCompleteLyapunovOn_comp_of_isCompleteLyapunovOn
    (e.symm.continuous.isOpen_preimage U hU) (contDiffOn_conj_linearIsometryEquiv hX e)
    e.symm hτ'
  have hcomp : (τ ∘ e) ∘ e.symm = τ := funext fun y ↦ by simp
  rwa [hcomp] at hback

end LinearIsometryLyapunov

/-! ### Part 2: Proof of the Suhr–Hafstein Smooth Complete Lyapunov Theorem -/

section SuhrHafsteinProof

private lemma isLyapunovOn_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (l : ℕ∞) (U : Set E) (X : E → E) :
    IsLyapunovOn l U X (fun _ ↦ 0) :=
  isLyapunovOn_iff.mpr ⟨contDiffOn_const, fun x _ ↦ by simp,
    fun x _ hg ↦ False.elim (hg (gradient_const x (0 : ℝ)))⟩

/-- **Suhr–Hafstein smooth complete Lyapunov theorem** (S. Suhr and S. Hafstein, *Smooth complete
Lyapunov functions for ODEs*, J. Math. Anal. Appl. **499** (2021), no. 1, 125003, Theorem 1.2 and
Definition 4.5; C. Conley, *Isolated Invariant Sets and the Morse Index*, CBMS Regional Conf. Ser.
Math. **38** (1978), II.§6.4; P. Bernhard and S. Suhr, Commun. Math. Phys. **359** (2018),
467–498): every complete $C^1$ vector field $X$ on an open subset $U \subseteq \mathbb{R}^n$ admits
a smooth complete $C^\infty$-Lyapunov function $\tau$ whose gradient vanishes on
`ODE.chainRecurrentSetOn U X` and whose orbital derivative is strictly negative everywhere on
$U \setminus \mathcal{R}_X$. -/
theorem exists_smooth_completeLyapunovOn (n : ℕ)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hX : ContDiffOn ℝ 1 X U) (hc : IsCompleteOn U X) :
    ∃ τ : EuclideanSpace ℝ (Fin n) → ℝ,
      IsCompleteLyapunovOn (⊤ : ℕ∞) U X τ ∧
      (∀ p ∈ chainRecurrentSetOn U X, gradient τ p = 0) ∧
      (∀ p ∈ U \ chainRecurrentSetOn U X, Dynamics.orbitalDeriv X τ p < 0) := by
  classical
  let R : Set (EuclideanSpace ℝ (Fin n)) := chainRecurrentSetOn U X
  -- Step 1: Select smooth pair Lyapunov functions for points in `U \ R` and non-equivalent pairs.
  have h_pair₁ : ∀ p : EuclideanSpace ℝ (Fin n), ∃ β : EuclideanSpace ℝ (Fin n) → ℝ,
      IsLyapunovOn (⊤ : ℕ∞) U X β ∧
      (∀ x ∈ R, (β x = 0 ∨ β x = 1) ∧ gradient β x = 0) ∧
      (∀ x ∈ R, ∀ y ∈ R, ChainTransitiveRelOn U X x y → β x = β y) ∧
      (p ∈ U \ R → Dynamics.orbitalDeriv X β p < 0) := by
    intro p
    by_cases hp : p ∈ U \ R
    · obtain ⟨β, h1, -, h3, h4, h5⟩ :=
        exists_pairLyapunovOn_of_notMem_chainRecurrentSetOn hU hX hc hp
      exact ⟨β, h1, h3, h4, fun _ ↦ h5⟩
    · exact ⟨fun _ ↦ 0, isLyapunovOn_zero (⊤ : ℕ∞) U X,
        fun x _ ↦ ⟨Or.inl rfl, gradient_const x (0 : ℝ)⟩,
        fun _ _ _ _ _ ↦ rfl, fun h ↦ absurd h hp⟩
  choose β₁ hβ₁_lyap hβ₁_R hβ₁_eq hβ₁_neg using h_pair₁
  have h_pair₂ : ∀ z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
      ∃ β : EuclideanSpace ℝ (Fin n) → ℝ,
        IsLyapunovOn (⊤ : ℕ∞) U X β ∧
        (∀ x ∈ R, (β x = 0 ∨ β x = 1) ∧ gradient β x = 0) ∧
        (∀ x ∈ R, ∀ y ∈ R, ChainTransitiveRelOn U X x y → β x = β y) ∧
        (z.1 ∈ R ∧ z.2 ∈ R ∧ ¬ ChainTransitiveRelOn U X z.1 z.2 → 1 / 2 < |β z.1 - β z.2|) := by
    intro z
    by_cases hz : z.1 ∈ R ∧ z.2 ∈ R ∧ ¬ ChainTransitiveRelOn U X z.1 z.2
    · obtain ⟨β, h1, -, h3, h4, h5⟩ :=
        exists_pairLyapunovOn_of_not_chainTransitiveRelOn hU hX hc hz.1 hz.2.1 hz.2.2
      exact ⟨β, h1, h3, h4, fun _ ↦ h5⟩
    · exact ⟨fun _ ↦ 0, isLyapunovOn_zero (⊤ : ℕ∞) U X,
        fun x _ ↦ ⟨Or.inl rfl, gradient_const x (0 : ℝ)⟩,
        fun _ _ _ _ _ ↦ rfl, fun h ↦ absurd h hz⟩
  choose β₂ hβ₂_lyap hβ₂_R hβ₂_eq hβ₂_sep using h_pair₂
  -- Step 2: Reduce both open covers to countable subcollections via second countability.
  let S₁ : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin n)) := fun p ↦
    {x ∈ U | p ∈ U \ R ∧ Dynamics.orbitalDeriv X (β₁ p) x < 0}
  have hS₁_open : ∀ p, IsOpen (S₁ p) := fun p ↦ by
    by_cases hp : p ∈ U \ R
    · have heq : S₁ p = {x ∈ U | Dynamics.orbitalDeriv X (β₁ p) x ∈ Iio (0 : ℝ)} := by
        ext x
        exact and_congr_right fun _ ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨hp, h⟩⟩
      rw [heq]
      exact (Dynamics.continuousOn_orbitalDeriv hU hX.continuousOn
        ((hβ₁_lyap p).contDiffOn.of_le (by simp))).isOpen_inter_preimage hU isOpen_Iio
    · have heq : S₁ p = ∅ := by
        ext x
        exact ⟨fun h ↦ absurd h.2.1 hp, False.elim⟩
      rw [heq]
      exact isOpen_empty
  obtain ⟨T₁, hT₁_count, hT₁_eq⟩ := TopologicalSpace.isOpen_iUnion_countable S₁ hS₁_open
  let S₂ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
      Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) := fun z ↦
    {w ∈ U ×ˢ U | (z.1 ∈ R ∧ z.2 ∈ R ∧ ¬ ChainTransitiveRelOn U X z.1 z.2) ∧
      1 / 2 < |β₂ z w.1 - β₂ z w.2|}
  have hS₂_open : ∀ z, IsOpen (S₂ z) := fun z ↦ by
    by_cases hz : z.1 ∈ R ∧ z.2 ∈ R ∧ ¬ ChainTransitiveRelOn U X z.1 z.2
    · have heq : S₂ z = {w ∈ U ×ˢ U | |β₂ z w.1 - β₂ z w.2| ∈ Ioi (1 / 2 : ℝ)} := by
        ext w
        exact and_congr_right fun _ ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨hz, h⟩⟩
      rw [heq]
      have hcont : ContinuousOn (fun w : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          |β₂ z w.1 - β₂ z w.2|) (U ×ˢ U) :=
        (((hβ₂_lyap z).contDiffOn.continuousOn.comp continuousOn_fst
            (fun _ (hw : _ ∈ U ×ˢ U) ↦ hw.1)).sub
          ((hβ₂_lyap z).contDiffOn.continuousOn.comp continuousOn_snd
            (fun _ (hw : _ ∈ U ×ˢ U) ↦ hw.2))).abs
      exact hcont.isOpen_inter_preimage (hU.prod hU) isOpen_Ioi
    · have heq : S₂ z = ∅ := by
        ext w
        exact ⟨fun h ↦ absurd h.2.1 hz, False.elim⟩
      rw [heq]
      exact isOpen_empty
  obtain ⟨T₂, hT₂_count, hT₂_eq⟩ := TopologicalSpace.isOpen_iUnion_countable S₂ hS₂_open
  have : Countable T₁ := hT₁_count.to_subtype
  have : Countable T₂ := hT₂_count.to_subtype
  obtain ⟨idx, hidx_surj⟩ := exists_surjective_nat (Option (↥T₁ ⊕ ↥T₂))
  let β : ℕ → EuclideanSpace ℝ (Fin n) → ℝ := fun k ↦
    match idx k with
    | none => fun _ ↦ 0
    | some (Sum.inl p) => β₁ p.val
    | some (Sum.inr z) => β₂ z.val
  have hβ_lyap : ∀ k, IsLyapunovOn (⊤ : ℕ∞) U X (β k) := fun k ↦ by
    dsimp only [β]
    cases idx k with
    | none => exact isLyapunovOn_zero (⊤ : ℕ∞) U X
    | some s => cases s with
      | inl p => exact hβ₁_lyap p.val
      | inr z => exact hβ₂_lyap z.val
  have hβ_R : ∀ k, ∀ x ∈ R, (β k x = 0 ∨ β k x = 1) ∧ gradient (β k) x = 0 := fun k ↦ by
    dsimp only [β]
    cases idx k with
    | none => exact fun x _ ↦ ⟨Or.inl rfl, gradient_const x (0 : ℝ)⟩
    | some s => cases s with
      | inl p => exact hβ₁_R p.val
      | inr z => exact hβ₂_R z.val
  have hβ_eq : ∀ k, ∀ x ∈ R, ∀ y ∈ R, ChainTransitiveRelOn U X x y → β k x = β k y :=
    fun k ↦ by
      dsimp only [β]
      cases idx k with
      | none => exact fun _ _ _ _ _ ↦ rfl
      | some s => cases s with
        | inl p => exact hβ₁_eq p.val
        | inr z => exact hβ₂_eq z.val
  -- Step 3: Form the Cantor-weighted `C^∞` series `τ = ∑' k, w k * β k`.
  obtain ⟨w, hw_pos, hw_step, _, hτ_cd, _, hτ_fd_summ, hτ_fd_eq⟩ :=
    exists_cantorWeighted_smooth_tsum hU β fun k ↦ (hβ_lyap k).contDiffOn
  let τ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ ∑' k, w k * β k x
  -- Step 4: Verify gradient vanishing on `R`, strict decrease off `R`, and binary separation.
  have hgradR : ∀ p ∈ R, gradient τ p = 0 := by
    intro p hpR
    have hpU : p ∈ U := chainRecurrentSetOn_subset U X hpR
    obtain ⟨_, hgrad_eq⟩ := gradient_tsum_of_fderiv_tsum (hτ_fd_summ p hpU) (hτ_fd_eq p hpU)
    rw [hgrad_eq, tsum_congr fun k ↦ by rw [(hβ_R k p hpR).2, smul_zero], tsum_zero]
  have hneg : ∀ p ∈ U \ R, Dynamics.orbitalDeriv X τ p < 0 := by
    intro p hp
    obtain ⟨hs_orb, horb_eq⟩ :=
      orbitalDeriv_tsum_of_fderiv_tsum (hτ_fd_summ p hp.1) (hτ_fd_eq p hp.1)
    have hp_uni : p ∈ ⋃ q ∈ T₁, S₁ q := by
      rw [hT₁_eq]
      exact mem_iUnion.mpr ⟨p, hp.1, hp, hβ₁_neg p hp⟩
    obtain ⟨q, hqT₁, hp_S₁⟩ := mem_iUnion₂.mp hp_uni
    obtain ⟨k₀, hk₀⟩ := hidx_surj (some (Sum.inl ⟨q, hqT₁⟩))
    have hβ_k₀ : β k₀ = β₁ q := by dsimp only [β]; rw [hk₀]
    have hterm_nonpos : ∀ k, w k * Dynamics.orbitalDeriv X (β k) p ≤ 0 := fun k ↦
      mul_nonpos_of_nonneg_of_nonpos (hw_pos k).le ((hβ_lyap k).orbitalDeriv_nonpos hp.1)
    have hk₀_neg : w k₀ * Dynamics.orbitalDeriv X (β k₀) p < 0 :=
      mul_neg_of_pos_of_neg (hw_pos k₀) (hβ_k₀ ▸ hp_S₁.2.2)
    have hle_neg : -(w k₀ * Dynamics.orbitalDeriv X (β k₀) p) ≤
        ∑' k, -(w k * Dynamics.orbitalDeriv X (β k) p) :=
      hs_orb.neg.le_tsum k₀ fun k _ ↦ neg_nonneg.mpr (hterm_nonpos k)
    rw [tsum_neg, ← horb_eq] at hle_neg
    linarith
  have hnd : IsNowhereDense (τ '' R) := by
    refine isNowhereDense_of_subset_binary_tsum hw_pos hw_step ?_
    rintro _ ⟨p, hpR, rfl⟩
    exact ⟨fun k ↦ β k p, fun k ↦ (hβ_R k p hpR).1, rfl⟩
  have hsep : ∀ p ∈ R, ∀ q ∈ R, τ p = τ q ↔ ChainTransitiveRelOn U X p q := by
    intro p hp q hq
    refine ⟨fun hτpq ↦ ?_, fun hpq ↦ tsum_congr fun k ↦ by rw [hβ_eq k p hp q hq hpq]⟩
    have hβ_pt : ∀ k, β k p = β k q := eq_of_tsum_binary_eq_of_le_div_three hw_pos hw_step
      (fun k ↦ (hβ_R k p hp).1) (fun k ↦ (hβ_R k q hq).1) hτpq
    by_contra hnot
    have hpq_uni : (p, q) ∈ ⋃ z ∈ T₂, S₂ z := by
      rw [hT₂_eq]
      refine mem_iUnion.mpr ⟨(p, q), ⟨chainRecurrentSetOn_subset U X hp,
        chainRecurrentSetOn_subset U X hq⟩, ⟨hp, hq, hnot⟩, hβ₂_sep (p, q) ⟨hp, hq, hnot⟩⟩
    obtain ⟨z, hzT₂, hpq_S₂⟩ := mem_iUnion₂.mp hpq_uni
    obtain ⟨k₀, hk₀⟩ := hidx_surj (some (Sum.inr ⟨z, hzT₂⟩))
    have hβ_k₀ : β k₀ = β₂ z := by dsimp only [β]; rw [hk₀]
    have hsep_z : 1 / 2 < |β₂ z p - β₂ z q| := hpq_S₂.2.2
    rw [← hβ_k₀, hβ_pt k₀, sub_self, abs_zero] at hsep_z
    linarith
  exact ⟨τ, (isCompleteLyapunovOn_of_orbitalDeriv_neg (le_top : (1 : ℕ∞) ≤ ⊤) hU hX hc
    hτ_cd hgradR hneg hnd hsep).1, hgradR, hneg⟩

end SuhrHafsteinProof

/-! ### Part 3: Finite-Regularity, Finite-Dimensional, and Rescaled Corollaries -/

section Corollaries

/-- Finite-regularity specialization and exact critical-set identities for the Suhr–Hafstein smooth
complete Lyapunov theorem: every complete $C^1$ vector field $X$ on an open subset
$U \subseteq \mathbb{R}^n$ admits a smooth function $\tau : \mathbb{R}^n \to \mathbb{R}$ which is a
complete $C^l$-Lyapunov function for every $l \in \mathbb{N} \cup \{\infty\}$ and whose gradient and
orbital-derivative zero sets in $U$ both coincide with $\mathcal{R}_X$. -/
theorem exists_completeLyapunovOn_of_isCompleteOn (n : ℕ) (l : ℕ∞)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hX : ContDiffOn ℝ 1 X U) (hc : IsCompleteOn U X) :
    ∃ τ : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiffOn ℝ (⊤ : ℕ∞) τ U ∧
      IsCompleteLyapunovOn l U X τ ∧
      {p ∈ U | gradient τ p = 0} = chainRecurrentSetOn U X ∧
      {p ∈ U | Dynamics.orbitalDeriv X τ p = 0} = chainRecurrentSetOn U X ∧
      (∀ p ∈ U \ chainRecurrentSetOn U X, Dynamics.orbitalDeriv X τ p < 0) := by
  obtain ⟨τ, hτ_top, hgradR, hneg⟩ := exists_smooth_completeLyapunovOn n hU hX hc
  obtain ⟨-, hgrad_set, horb_set⟩ := isCompleteLyapunovOn_of_orbitalDeriv_neg
    (le_top : (1 : ℕ∞) ≤ ⊤) hU hX hc hτ_top.contDiffOn hgradR hneg
    hτ_top.isNowhereDense_image fun p hp q hq ↦ hτ_top.eq_iff_chainTransitiveRelOn hp hq
  exact ⟨τ, hτ_top.contDiffOn, hτ_top.of_le le_top, hgrad_set, horb_set, hneg⟩

/-- Global Euclidean phase-space specialization (`U = Set.univ`) of
`ODE.exists_completeLyapunovOn_of_isCompleteOn`. -/
theorem exists_completeLyapunovOn_univ (n : ℕ) (l : ℕ∞)
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hX : ContDiff ℝ 1 X) (hc : IsCompleteOn univ X) :
    ∃ τ : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) τ ∧
      IsCompleteLyapunovOn l univ X τ ∧
      {p | gradient τ p = 0} = chainRecurrentSetOn univ X ∧
      {p | Dynamics.orbitalDeriv X τ p = 0} = chainRecurrentSetOn univ X ∧
      (∀ p ∉ chainRecurrentSetOn univ X, Dynamics.orbitalDeriv X τ p < 0) := by
  obtain ⟨τ, hcd, hcl, hgrad_set, horb_set, hneg⟩ :=
    exists_completeLyapunovOn_of_isCompleteOn n l isOpen_univ hX.contDiffOn hc
  simp only [mem_univ, true_and] at hgrad_set horb_set
  exact ⟨τ, contDiffOn_univ.mp hcd, hcl, hgrad_set, horb_set,
    fun p hp ↦ hneg p ⟨mem_univ p, hp⟩⟩

/-- Coordinate-free smooth complete Lyapunov theorem on any finite-dimensional real inner product
space $E$: every complete $C^1$ vector field $X$ on an open subset $U \subseteq E$ admits a smooth
function $\tau : E \to \mathbb{R}$ which is a complete $C^l$-Lyapunov function for $X$ with
$\{p \in U \mid \nabla \tau(p) = 0\} = \{p \in U \mid \dot{\tau}_X(p) = 0\} = \mathcal{R}_X$ and
$\dot{\tau}_X(p) < 0$ on $U \setminus \mathcal{R}_X$. -/
theorem exists_completeLyapunovOn_of_finiteDimensional
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (l : ℕ∞) {U : Set E} (hU : IsOpen U) {X : E → E}
    (hX : ContDiffOn ℝ 1 X U) (hc : IsCompleteOn U X) :
    ∃ τ : E → ℝ,
      ContDiffOn ℝ (⊤ : ℕ∞) τ U ∧
      IsCompleteLyapunovOn l U X τ ∧
      {p ∈ U | gradient τ p = 0} = chainRecurrentSetOn U X ∧
      {p ∈ U | Dynamics.orbitalDeriv X τ p = 0} = chainRecurrentSetOn U X ∧
      (∀ p ∈ U \ chainRecurrentSetOn U X, Dynamics.orbitalDeriv X τ p < 0) := by
  let n : ℕ := Module.finrank ℝ E
  let e : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) := (stdOrthonormalBasis ℝ E).repr
  obtain ⟨τ', hcd', hcl', hgrad', -, hneg'⟩ :=
    exists_completeLyapunovOn_of_isCompleteOn n l (e.symm.continuous.isOpen_preimage U hU)
      (contDiffOn_conj_linearIsometryEquiv hX e)
      ((isCompleteOn_conj_linearIsometryEquiv_iff hU hX e).mpr hc)
  have hcl : IsCompleteLyapunovOn l U X (τ' ∘ e) :=
    (isCompleteLyapunovOn_comp_linearIsometryEquiv_iff hU hX e).mpr hcl'
  have hgrad_set : {p ∈ U | gradient (τ' ∘ e) p = 0} = chainRecurrentSetOn U X := by
    ext p
    simp only [Set.mem_ofPred_eq, TauCeti.gradient_comp_linearIsometryEquiv_right,
      map_eq_zero_iff _ e.symm.injective]
    have hmem_iff : e p ∈ {y ∈ e.symm ⁻¹' U | gradient τ' y = 0} ↔
        p ∈ U ∧ gradient τ' (e p) = 0 := by simp
    rw [← hmem_iff, hgrad', mem_chainRecurrentSetOn_iff, mem_chainRecurrentSetOn_iff]
    exact isChainRecurrentOn_conj_linearIsometryEquiv_iff hU hX e
  refine ⟨τ' ∘ e, hcd'.comp e.contDiff.contDiffOn fun _ hx ↦ by simpa using hx,
    hcl, hgrad_set, hcl.isLyapunovOn.zero_set_orbitalDeriv_eq.trans hgrad_set, fun p hp ↦ ?_⟩
  rw [orbitalDeriv_comp_linearIsometryEquiv]
  exact hneg' (e p) ⟨by simpa using hp.1, fun hR ↦ hp.2 <| mem_chainRecurrentSetOn_iff.mpr <|
    (isChainRecurrentOn_conj_linearIsometryEquiv_iff hU hX e).mp
      (mem_chainRecurrentSetOn_iff.mp hR)⟩

/-- Coordinate-free smooth Lyapunov function via complete positive rescaling on any
finite-dimensional real inner product space $E$: for any open $U \subseteq E$, compact
$K \subseteq U$, and (possibly incomplete) $C^1$ vector field $X : E \to E$ on $U$, there exist an
open neighborhood $W$ of $K$ in $U$, a smooth positive rescaling $\mu : E \to (0, 1]$ on $U$ equal
to $1$ on $W$ such that $\mu \cdot X$ is complete on $U$, and a smooth complete $C^\infty$-Lyapunov
function $\tau$ for $\mu \cdot X$ which is also a $C^\infty$-Lyapunov function for $X$ with
critical locus $\mathcal{R}_{\mu X}$. -/
theorem exists_rescaled_smooth_completeLyapunovOn_of_finiteDimensional
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {U : Set E} (hU : IsOpen U) {K : Set E} (hK : IsCompact K) (hKU : K ⊆ U)
    {X : E → E} (hX : ContDiffOn ℝ 1 X U) :
    ∃ (μ : E → ℝ) (W : Set E) (τ : E → ℝ),
      IsOpen W ∧ K ⊆ W ∧ W ⊆ U ∧
      ContDiffOn ℝ (⊤ : ℕ∞) μ U ∧
      (∀ x ∈ U, 0 < μ x ∧ μ x ≤ 1) ∧
      (∀ x ∈ W, μ x = 1) ∧
      IsCompleteOn U (fun x ↦ μ x • X x) ∧
      IsCompleteLyapunovOn (⊤ : ℕ∞) U (fun x ↦ μ x • X x) τ ∧
      IsLyapunovOn (⊤ : ℕ∞) U X τ ∧
      {p ∈ U | gradient τ p = 0} = chainRecurrentSetOn U (fun x ↦ μ x • X x) ∧
      {p ∈ U | Dynamics.orbitalDeriv X τ p = 0} = chainRecurrentSetOn U (fun x ↦ μ x • X x) ∧
      (∀ p ∈ U \ chainRecurrentSetOn U (fun x ↦ μ x • X x), Dynamics.orbitalDeriv X τ p < 0) := by
  obtain ⟨μ, W, hW_open, hKW, hWU, hμ_cd, hμ_bds, hμ_one, hc_smul⟩ :=
    exists_contDiffOn_pos_eq_one_nhds_isCompleteOn_smul hU hK hKU hX
  have hμ1 : ContDiffOn ℝ 1 μ U := hμ_cd.of_le (by simp)
  obtain ⟨τ, -, hτ_cl, hgrad_set, -, hneg_smul⟩ :=
    exists_completeLyapunovOn_of_finiteDimensional (⊤ : ℕ∞) hU
      (X := fun x ↦ μ x • X x) (hμ1.smul hX) hc_smul
  have hτ_lyap : IsLyapunovOn (⊤ : ℕ∞) U X τ :=
    (isLyapunovOn_smul_iff_of_pos fun x hx ↦ (hμ_bds x hx).1).mp hτ_cl.isLyapunovOn
  refine ⟨μ, W, τ, hW_open, hKW, hWU, hμ_cd, hμ_bds, hμ_one, hc_smul, hτ_cl, hτ_lyap,
    hgrad_set, hτ_lyap.zero_set_orbitalDeriv_eq.trans hgrad_set, fun p hp ↦ ?_⟩
  have hsmul := hneg_smul p hp
  rw [Dynamics.orbitalDeriv_smul, mul_neg_iff] at hsmul
  exact hsmul.elim And.right fun ⟨hμ_neg, _⟩ ↦ absurd hμ_neg (hμ_bds p hp.1).1.not_gt

/-- Smooth Lyapunov function via complete positive rescaling for an arbitrary (possibly incomplete)
$C^1$ vector field $X$ on an open subset $U \subseteq \mathbb{R}^n$ relative to any compact subset
$K \subseteq U$. -/
theorem exists_rescaled_smooth_completeLyapunovOn (n : ℕ)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K) (hKU : K ⊆ U)
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hX : ContDiffOn ℝ 1 X U) :
    ∃ (μ : EuclideanSpace ℝ (Fin n) → ℝ) (W : Set (EuclideanSpace ℝ (Fin n)))
      (τ : EuclideanSpace ℝ (Fin n) → ℝ),
      IsOpen W ∧ K ⊆ W ∧ W ⊆ U ∧
      ContDiffOn ℝ (⊤ : ℕ∞) μ U ∧
      (∀ x ∈ U, 0 < μ x ∧ μ x ≤ 1) ∧
      (∀ x ∈ W, μ x = 1) ∧
      IsCompleteOn U (fun x ↦ μ x • X x) ∧
      IsCompleteLyapunovOn (⊤ : ℕ∞) U (fun x ↦ μ x • X x) τ ∧
      IsLyapunovOn (⊤ : ℕ∞) U X τ ∧
      {p ∈ U | gradient τ p = 0} = chainRecurrentSetOn U (fun x ↦ μ x • X x) ∧
      {p ∈ U | Dynamics.orbitalDeriv X τ p = 0} = chainRecurrentSetOn U (fun x ↦ μ x • X x) ∧
      (∀ p ∈ U \ chainRecurrentSetOn U (fun x ↦ μ x • X x),
        Dynamics.orbitalDeriv X τ p < 0) :=
  exists_rescaled_smooth_completeLyapunovOn_of_finiteDimensional hU hK hKU hX

end Corollaries

end ODE
