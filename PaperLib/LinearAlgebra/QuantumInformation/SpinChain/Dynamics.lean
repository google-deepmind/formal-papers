module

public import PaperLib.LinearAlgebra.QuantumInformation.SpinChain.Superoperator
public import TauCeti.Analysis.ODE.DysonSeries
import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Time-Dependent Unitary Propagators, Time-Reversal Duality, and Duhamel Formula

This module develops time-dependent quantum spin-chain dynamics via Dyson series propagators:
the Liouvillian superoperator `liouvillian`, Schrödinger propagator `schrodingerProp`, backward
propagator `backwardSchrodingerProp`, Heisenberg evolution `heisenbergEvol`, and two-time
superoperator propagator `superProp`.

## Main definitions

- `PaperLib.QuantumInformation.liouvillian`, `PaperLib.QuantumInformation.liouvillianRLM`: the
  commutator superoperator $\mathcal{L}_H(t)(B) = i[H(t), B]$ with norm bound and Jacobi identity.
- `PaperLib.QuantumInformation.schrodingerProp`,
  `PaperLib.QuantumInformation.backwardSchrodingerProp`,
  `PaperLib.QuantumInformation.heisenbergEvol`, `PaperLib.QuantumInformation.superProp`: unitary
  time-ordered propagators in the Schrödinger, Heisenberg, and superoperator pictures.

## Main results

- `PaperLib.QuantumInformation.backwardSchrodingerProp_rev_eq_schrodingerProp_adjoint`,
  `PaperLib.QuantumInformation.heisenbergEvol_eq_superProp_rev`: time-reversal duality expressing
  $\alpha_H(T)(A) = \mathcal{U}_{H_{\mathrm{rev}}}(T, 0)(A)$ for $H_{\mathrm{rev}}(t) = H(T - t)$.
- `PaperLib.QuantumInformation.superProp_duhamel`: interaction-picture Duhamel formula for
  $\mathcal{U}_{H_0 + W}(t, s)$.
- `PaperLib.QuantumInformation.projSuperop_superProp_comm_of_decoupled`: commutation of
  $\mathcal{P}_\omega$ with decoupled dynamics across $\omega \sqcup \omega^c$.
- `PaperLib.QuantumInformation.superProp_mem_of_closed_invariant`: invariance of any closed real
  subspace under $\mathcal{U}_H(t, s)$ when $\mathcal{L}_H(r)$ preserves it.

## References

- B. Nachtergaele and R. Sims, *Lieb–Robinson bounds and the exponential clustering theorem*,
  Comm. Math. Phys. **265** (2006), 119–130. DOI: `10.1007/s00220-006-1556-1`.
- S. Bravyi, M. B. Hastings, and F. Verstraete, *Lieb–Robinson bounds and the generation of
  correlations and topological quantum order*, Phys. Rev. Lett. **97** (2006), 050401.
  DOI: `10.1103/physrevlett.97.050401`.
* Christopher L. Baldwin, *Sub-ballistic operator growth in spin chains with heavy-tailed random
  fields*, arXiv:2409.17242 (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators InnerProductSpace
open MeasureTheory intervalIntegral

namespace PaperLib.QuantumInformation

section AdjointCalculus

/-- Continuous $\mathbb{R}$-linear adjoint map on `SpinChainOp N d`. -/
@[expose] noncomputable def adjointRLM (N d : ℕ) : SpinChainOp N d →L[ℝ] SpinChainOp N d :=
  let L : SpinChainOp N d →ₗ[ℝ] SpinChainOp N d :=
    { toFun := ContinuousLinearMap.adjoint
      map_add' := map_add _
      map_smul' := fun r A ↦ by
        have hsmul : ∀ (s : ℝ) (x : SpinChainSpace N d), s • x = (s : ℂ) • x := fun s x ↦ by
          ext i; simp [Complex.real_smul]
        apply ContinuousLinearMap.ext
        intro ψ
        apply ext_inner_right ℂ
        intro φ
        rw [ContinuousLinearMap.adjoint_inner_left, smul_apply]
        change ⟪ψ, r • A φ⟫_ℂ = ⟪r • A.adjoint ψ, φ⟫_ℂ
        rw [hsmul, hsmul, inner_smul_right,
          inner_smul_left, ContinuousLinearMap.adjoint_inner_left, Complex.conj_ofReal] }
  AddMonoidHomClass.continuous_of_bound L 1 (fun A ↦ by simp [L]) |> fun h ↦ { L with cont := h }

@[simp, grind =]
lemma adjointRLM_apply {N d : ℕ} (A : SpinChainOp N d) :
    adjointRLM N d A = A.adjoint :=
  rfl

lemma adjoint_mul_op {N d : ℕ} (A B : SpinChainOp N d) :
    (A * B).adjoint = B.adjoint * A.adjoint :=
  ContinuousLinearMap.adjoint_comp A B

lemma adjoint_smul_op {N d : ℕ} (c : ℂ) (A : SpinChainOp N d) :
    (c • A).adjoint = starRingEnd ℂ c • A.adjoint := by
  apply ContinuousLinearMap.ext
  intro ψ
  apply ext_inner_right ℂ
  intro φ
  rw [ContinuousLinearMap.adjoint_inner_left, smul_apply, inner_smul_right,
    smul_apply, inner_smul_left, ContinuousLinearMap.adjoint_inner_left]
  simp

lemma adjoint_I_smul_mul {N d : ℕ} {A H : SpinChainOp N d} (hH : H.adjoint = H) :
    ((Complex.I • H) * A).adjoint = -(Complex.I • (A.adjoint * H)) := by
  rw [adjoint_mul_op, adjoint_smul_op, hH, Complex.conj_I, neg_smul, mul_neg, mul_smul_comm]

lemma hasDerivAt_adjoint {N d : ℕ} {F : ℝ → SpinChainOp N d} {F' : SpinChainOp N d} {t : ℝ}
    (hF : HasDerivAt F F' t) :
    HasDerivAt (fun s ↦ (F s).adjoint) F'.adjoint t :=
  (adjointRLM N d).hasFDerivAt.comp_hasDerivAt t hF

lemma continuous_mul_op {N d : ℕ} {f g : ℝ → SpinChainOp N d}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun t ↦ f t * g t) :=
  hf.mul hg

lemma continuous_const_smul_op {N d : ℕ} (c : ℂ) {f : ℝ → SpinChainOp N d}
    (hf : Continuous f) :
    Continuous (fun t ↦ c • f t) :=
  hf.const_smul c

lemma continuous_add_op {N d : ℕ} {f g : ℝ → SpinChainOp N d}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun t ↦ f t + g t) :=
  hf.add hg

lemma continuous_sub_op {N d : ℕ} {f g : ℝ → SpinChainOp N d}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun t ↦ f t - g t) :=
  hf.sub hg

lemma continuous_adjoint_op {N d : ℕ} {f : ℝ → SpinChainOp N d} (hf : Continuous f) :
    Continuous (fun t ↦ (f t).adjoint) :=
  (adjointRLM N d).continuous.comp hf

private lemma hasDerivAt_sub_op {N d : ℕ} {f g : ℝ → SpinChainOp N d} {f' g' : SpinChainOp N d}
    {t : ℝ} (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ f s - g s) (f' - g') t :=
  hf.sub hg

private lemma hasDerivAt_smul_const_op {N d : ℕ} (c : ℂ) {f : ℝ → SpinChainOp N d}
    {f' : SpinChainOp N d} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ c • f s) (c • f') t :=
  hf.const_smul c

end AdjointCalculus

section Liouvillian

/-- The Liouvillian superoperator $\mathcal{L}_H(t)(B) := i [H(t), B] = i (H(t) B - B H(t))$. -/
@[expose] noncomputable def liouvillian {N d : ℕ} (H : ℝ → SpinChainOp N d) (t : ℝ) :
    SpinChainOp N d →L[ℂ] SpinChainOp N d :=
  let L : SpinChainOp N d →ₗ[ℂ] SpinChainOp N d :=
    { toFun := fun B ↦ Complex.I • (H t * B - B * H t)
      map_add' := fun B₁ B₂ ↦ by
        simp only [mul_add, add_mul]
        rw [← smul_add]
        congr 1
        abel
      map_smul' := fun c B ↦ by
        simp only [mul_smul_comm, smul_mul_assoc, ← smul_sub, smul_comm Complex.I c,
          RingHom.id_apply] }
  { L with cont := L.continuous_of_finiteDimensional }

@[simp, grind =]
lemma liouvillian_apply {N d : ℕ} (H : ℝ → SpinChainOp N d) (t : ℝ) (B : SpinChainOp N d) :
    liouvillian H t B = Complex.I • (H t * B - B * H t) :=
  rfl

/-- Real-linear restriction of `liouvillian H t` for real-parameter ODE integration. -/
@[expose] noncomputable def liouvillianRLM {N d : ℕ} (H : ℝ → SpinChainOp N d) (t : ℝ) :
    SpinChainOp N d →L[ℝ] SpinChainOp N d :=
  (liouvillian H t).restrictScalars ℝ

@[simp, grind =]
lemma liouvillianRLM_apply {N d : ℕ} (H : ℝ → SpinChainOp N d) (t : ℝ) (B : SpinChainOp N d) :
    liouvillianRLM H t B = Complex.I • (H t * B - B * H t) :=
  rfl

lemma liouvillian_add_hamiltonian {N d : ℕ} (H₁ H₂ : ℝ → SpinChainOp N d) (t : ℝ)
    (B : SpinChainOp N d) :
    liouvillian (fun s ↦ H₁ s + H₂ s) t B = liouvillian H₁ t B + liouvillian H₂ t B := by
  simp only [liouvillian_apply, add_mul, mul_add, ← smul_add]
  congr 1
  abel

lemma liouvillian_finset_sum {N d : ℕ} {ι : Type*} (s : Finset ι)
    (H : ι → ℝ → SpinChainOp N d) (t : ℝ) (B : SpinChainOp N d) :
    liouvillian (fun r ↦ ∑ i ∈ s, H i r) t B = ∑ i ∈ s, liouvillian (H i) t B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [liouvillian_apply]
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [liouvillian_add_hamiltonian, ih]

lemma liouvillian_smul_hamiltonian {N d : ℕ} (c : ℝ → ℂ) (H : ℝ → SpinChainOp N d) (t : ℝ)
    (B : SpinChainOp N d) :
    liouvillian (fun s ↦ c s • H s) t B = c t • liouvillian H t B := by
  simp only [liouvillian_apply, smul_mul_assoc, mul_smul_comm, ← smul_sub,
    smul_comm Complex.I (c t)]

lemma norm_liouvillian_apply_le {N d : ℕ} (H : ℝ → SpinChainOp N d) (t : ℝ)
    (B : SpinChainOp N d) :
    ‖liouvillian H t B‖ ≤ 2 * ‖H t‖ * ‖B‖ := by
  rw [liouvillian_apply, norm_smul, Complex.norm_I, one_mul]
  calc ‖H t * B - B * H t‖
      ≤ ‖H t * B‖ + ‖B * H t‖ := norm_sub_le _ _
    _ ≤ ‖H t‖ * ‖B‖ + ‖B‖ * ‖H t‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ = 2 * ‖H t‖ * ‖B‖ := by ring

lemma continuous_liouvillianRLM {N d : ℕ} {H : ℝ → SpinChainOp N d} (hH : Continuous H) :
    Continuous (liouvillianRLM H) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  change Filter.Tendsto (liouvillianRLM H) (nhds t₀) (nhds (liouvillianRLM H t₀))
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hH_tend : Filter.Tendsto H (nhds t₀) (nhds (H t₀)) := hH.continuousAt
  rw [Metric.tendsto_nhds] at hH_tend
  filter_upwards [hH_tend (ε / 4) (by positivity)] with t ht
  rw [dist_eq_norm] at ht ⊢
  have hle : ‖liouvillianRLM H t - liouvillianRLM H t₀‖ ≤ 2 * ‖H t - H t₀‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun B ↦ ?_
    change ‖Complex.I • (H t * B - B * H t) - Complex.I • (H t₀ * B - B * H t₀)‖ ≤ _
    have heq : Complex.I • (H t * B - B * H t) - Complex.I • (H t₀ * B - B * H t₀) =
        Complex.I • ((H t - H t₀) * B - B * (H t - H t₀)) := by
      rw [← smul_sub, sub_mul, mul_sub]
      congr 1
      abel
    rw [heq, norm_smul, Complex.norm_I, one_mul]
    calc ‖(H t - H t₀) * B - B * (H t - H t₀)‖
        ≤ ‖(H t - H t₀) * B‖ + ‖B * (H t - H t₀)‖ := norm_sub_le _ _
      _ ≤ ‖H t - H t₀‖ * ‖B‖ + ‖B‖ * ‖H t - H t₀‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ = 2 * ‖H t - H t₀‖ * ‖B‖ := by ring
  linarith

/-- Jacobi identity in Liouvillian form:
$\mathcal{L}_A(\mathcal{L}_H(B)) - \mathcal{L}_H(\mathcal{L}_A(B)) = -[[A, H], B]$. -/
lemma liouvillian_comm_eq_commutator {N d : ℕ} (A H B : SpinChainOp N d) :
    Complex.I • (A * (Complex.I • (H * B - B * H)) - (Complex.I • (H * B - B * H)) * A) -
      Complex.I • (H * (Complex.I • (A * B - B * A)) - (Complex.I • (A * B - B * A)) * H) =
      -((A * H - H * A) * B - B * (A * H - H * A)) := by
  simp only [mul_smul_comm, smul_mul_assoc, ← smul_sub, smul_smul, Complex.I_mul_I, neg_one_smul]
  simp only [mul_sub, sub_mul, mul_assoc]
  abel

lemma hasDerivAt_liouvillian_const_op {N d : ℕ} (A : SpinChainOp N d)
    {X : ℝ → SpinChainOp N d} {X' : SpinChainOp N d} {t : ℝ} (hX : HasDerivAt X X' t) :
    HasDerivAt (fun s ↦ Complex.I • (A * X s - X s * A))
      (Complex.I • (A * X' - X' * A)) t := by
  have h1 : HasDerivAt (fun s ↦ A * X s - X s * A) (A * X' - X' * A) t := by
    refine hasDerivAt_sub_op ((hasDerivAt_const t A).mul hX) (hX.mul (hasDerivAt_const t A))
      |>.congr_deriv ?_
    simp
  exact hasDerivAt_smul_const_op Complex.I h1

lemma hasDerivAt_liouvillian_op {N d : ℕ} {H : ℝ → SpinChainOp N d} {H' : SpinChainOp N d}
    {X : ℝ → SpinChainOp N d} {X' : SpinChainOp N d} {t : ℝ}
    (hH : HasDerivAt H H' t) (hX : HasDerivAt X X' t) :
    HasDerivAt (fun s ↦ liouvillian H s (X s))
      (Complex.I • (H' * X t - X t * H') + liouvillian H t X') t := by
  simp only [liouvillian_apply]
  have h1 : HasDerivAt (fun s ↦ H s * X s - X s * H s)
      ((H' * X t + H t * X') - (X' * H t + X t * H')) t :=
    hasDerivAt_sub_op (hH.mul hX) (hX.mul hH)
  have h2 := hasDerivAt_smul_const_op Complex.I h1
  refine h2.congr_deriv ?_
  rw [← smul_add]
  congr 1
  abel

lemma isSupportedOn_liouvillian {N d : ℕ} {S : Finset (Fin N)} {H : ℝ → SpinChainOp N d}
    {t : ℝ} (hH : IsSupportedOn S (H t)) {B : SpinChainOp N d} (hB : IsSupportedOn S B) :
    IsSupportedOn S (liouvillian H t B) := by
  rw [liouvillian_apply]
  exact ((hH.mul hB).sub (hB.mul hH)).smul Complex.I

lemma liouvillian_projSuperop_of_subset {N d : ℕ} {ω S : Finset (Fin N)} (hSω : S ⊆ ω)
    {H : ℝ → SpinChainOp N d} {t : ℝ} (hH : IsSupportedOn S (H t)) (B : SpinChainOp N d) :
    liouvillian H t (projSuperop ω B) = liouvillian H t B := by
  simp only [liouvillian_apply]
  have hlie : ⁅H t, projSuperop ω B⁆ = ⁅H t, B⁆ := lie_projSuperop_of_subset hSω hH B
  change Complex.I • ⁅H t, projSuperop ω B⁆ = Complex.I • ⁅H t, B⁆
  rw [hlie]

end Liouvillian

section Propagators

/-- Time-ordered Schrödinger propagator $U_H(t)$ solving $\partial_t U_H(t) = -i H(t) U_H(t)$ with
$U_H(0) = 1$. -/
@[expose] noncomputable def schrodingerProp {N d : ℕ} (H : ℝ → SpinChainOp N d) (t : ℝ) :
    SpinChainOp N d :=
  TauCeti.dysonSeriesLeft (fun s ↦ (-Complex.I) • H s) t

/-- Backward time-ordered propagator $V_H(t)$ solving $\partial_t V_H(t) = i H(t) V_H(t)$ with
$V_H(0) = 1$. -/
@[expose] noncomputable def backwardSchrodingerProp {N d : ℕ} (H : ℝ → SpinChainOp N d) (t : ℝ) :
    SpinChainOp N d :=
  TauCeti.dysonSeriesLeft (fun s ↦ Complex.I • H s) t

/-- Heisenberg-picture time evolution $\alpha_H(t)(A) := U_H(t)^\dagger A U_H(t)$. -/
@[expose] noncomputable def heisenbergEvol {N d : ℕ} (H : ℝ → SpinChainOp N d) (t : ℝ)
    (A : SpinChainOp N d) : SpinChainOp N d :=
  (schrodingerProp H t).adjoint * A * schrodingerProp H t

/-- Two-time superoperator propagator
$\mathcal{U}_H(t, s)(B) := V_H(t) V_H(s)^\dagger B V_H(s) V_H(t)^\dagger$. -/
@[expose] noncomputable def superProp {N d : ℕ} (H : ℝ → SpinChainOp N d) (t s : ℝ)
    (B : SpinChainOp N d) : SpinChainOp N d :=
  backwardSchrodingerProp H t * (backwardSchrodingerProp H s).adjoint * B *
    backwardSchrodingerProp H s * (backwardSchrodingerProp H t).adjoint

/-- Definitional expansion of `schrodingerProp`. -/
lemma schrodingerProp_def {N d : ℕ} (H : ℝ → SpinChainOp N d) (t : ℝ) :
    schrodingerProp H t = TauCeti.dysonSeriesLeft (fun s ↦ (-Complex.I) • H s) t :=
  rfl

/-- Definitional expansion of `backwardSchrodingerProp`. -/
lemma backwardSchrodingerProp_def {N d : ℕ} (H : ℝ → SpinChainOp N d) (t : ℝ) :
    backwardSchrodingerProp H t = TauCeti.dysonSeriesLeft (fun s ↦ Complex.I • H s) t :=
  rfl

/-- Definitional expansion of `heisenbergEvol`. -/
lemma heisenbergEvol_def {N d : ℕ} (H : ℝ → SpinChainOp N d) (t : ℝ) (A : SpinChainOp N d) :
    heisenbergEvol H t A = (schrodingerProp H t).adjoint * A * schrodingerProp H t :=
  rfl

/-- Definitional expansion of `superProp`. -/
lemma superProp_def {N d : ℕ} (H : ℝ → SpinChainOp N d) (t s : ℝ) (B : SpinChainOp N d) :
    superProp H t s B =
      backwardSchrodingerProp H t * (backwardSchrodingerProp H s).adjoint * B *
        backwardSchrodingerProp H s * (backwardSchrodingerProp H t).adjoint :=
  rfl

@[simp]
lemma schrodingerProp_zero {N d : ℕ} (H : ℝ → SpinChainOp N d) :
    schrodingerProp H 0 = 1 :=
  TauCeti.dysonSeriesLeft_zero _

@[simp]
lemma backwardSchrodingerProp_zero {N d : ℕ} (H : ℝ → SpinChainOp N d) :
    backwardSchrodingerProp H 0 = 1 :=
  TauCeti.dysonSeriesLeft_zero _

@[simp]
lemma heisenbergEvol_zero {N d : ℕ} (H : ℝ → SpinChainOp N d) (A : SpinChainOp N d) :
    heisenbergEvol H 0 A = A := by
  have hone : (1 : SpinChainOp N d).adjoint = 1 := ContinuousLinearMap.adjoint_id
  simp [heisenbergEvol, hone]

lemma hasDerivAt_schrodingerProp {N d : ℕ} {H : ℝ → SpinChainOp N d} (hH : Continuous H)
    (t : ℝ) :
    HasDerivAt (schrodingerProp H) (((-Complex.I) • H t) * schrodingerProp H t) t :=
  TauCeti.hasDerivAt_dysonSeriesLeft (continuous_const_smul_op (-Complex.I) hH) t

lemma hasDerivAt_backwardSchrodingerProp {N d : ℕ} {H : ℝ → SpinChainOp N d} (hH : Continuous H)
    (t : ℝ) :
    HasDerivAt (backwardSchrodingerProp H) ((Complex.I • H t) * backwardSchrodingerProp H t) t :=
  TauCeti.hasDerivAt_dysonSeriesLeft (continuous_const_smul_op Complex.I hH) t

lemma continuous_schrodingerProp {N d : ℕ} {H : ℝ → SpinChainOp N d} (hH : Continuous H) :
    Continuous (schrodingerProp H) :=
  TauCeti.continuous_dysonSeriesLeft (continuous_const_smul_op (-Complex.I) hH)

lemma continuous_backwardSchrodingerProp {N d : ℕ} {H : ℝ → SpinChainOp N d} (hH : Continuous H) :
    Continuous (backwardSchrodingerProp H) :=
  TauCeti.continuous_dysonSeriesLeft (continuous_const_smul_op Complex.I hH)

lemma unitary_left_dysonSeriesLeft {N d : ℕ} {p : ℝ → SpinChainOp N d}
    (hp : Continuous p) (hskew : ∀ t, (p t).adjoint = -p t) (t : ℝ) :
    (TauCeti.dysonSeriesLeft p t).adjoint * TauCeti.dysonSeriesLeft p t = 1 := by
  set Ψ := TauCeti.dysonSeriesLeft p
  have hΨ : ∀ s, HasDerivAt Ψ (p s * Ψ s) s := TauCeti.hasDerivAt_dysonSeriesLeft hp
  have hΨa : ∀ s, HasDerivAt (fun r ↦ (Ψ r).adjoint) (-(Ψ s).adjoint * p s) s := by
    intro s
    refine (hasDerivAt_adjoint (hΨ s)).congr_deriv ?_
    rw [adjoint_mul_op, hskew s, mul_neg, neg_mul]
  have hd : ∀ s, HasDerivAt (fun r ↦ (Ψ r).adjoint * Ψ r) 0 s := by
    intro s
    refine ((hΨa s).mul (hΨ s)).congr_deriv ?_
    simp only [neg_mul, mul_assoc, neg_add_cancel]
  have hconst := is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt)
    (fun s ↦ (hd s).deriv) t 0
  have hone : (1 : SpinChainOp N d).adjoint = 1 := ContinuousLinearMap.adjoint_id
  simpa [Ψ, hone] using hconst

lemma unitary_right_dysonSeriesLeft {N d : ℕ} {p : ℝ → SpinChainOp N d}
    (hp : Continuous p) (hskew : ∀ t, (p t).adjoint = -p t) (t : ℝ) :
    TauCeti.dysonSeriesLeft p t * (TauCeti.dysonSeriesLeft p t).adjoint = 1 := by
  set Ψ := TauCeti.dysonSeriesLeft p
  have hΨ : ∀ s, HasDerivAt Ψ (p s * Ψ s) s := TauCeti.hasDerivAt_dysonSeriesLeft hp
  have hΨa : ∀ s, HasDerivAt (fun r ↦ (Ψ r).adjoint) (-(Ψ s).adjoint * p s) s := by
    intro s
    refine (hasDerivAt_adjoint (hΨ s)).congr_deriv ?_
    rw [adjoint_mul_op, hskew s, mul_neg, neg_mul]
  let L : ℝ → SpinChainOp N d →L[ℝ] SpinChainOp N d := fun s ↦
    ContinuousLinearMap.mul ℝ (SpinChainOp N d) (p s) -
      (ContinuousLinearMap.mul ℝ (SpinChainOp N d)).flip (p s)
  have hL : Continuous L :=
    ((ContinuousLinearMap.mul ℝ (SpinChainOp N d)).continuous.comp hp).sub
      ((ContinuousLinearMap.mul ℝ (SpinChainOp N d)).flip.continuous.comp hp)
  have heq : (fun s ↦ Ψ s * (Ψ s).adjoint) = fun _ ↦ 1 := by
    refine hL.eq_of_hasDerivAt_clm_apply (fun s ↦ ?_) (fun s ↦ ?_) (t₀ := 0) ?_
    · refine ((hΨ s).mul (hΨa s)).congr_deriv ?_
      simp only [L, sub_apply, ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply',
        mul_neg, neg_mul, mul_assoc, ← sub_eq_add_neg]
    · exact (hasDerivAt_const s (1 : SpinChainOp N d)).congr_deriv (by simp [L])
    · have hone : (1 : SpinChainOp N d).adjoint = 1 := ContinuousLinearMap.adjoint_id
      simp [Ψ, hone]
  exact congrFun heq t

@[simp]
lemma schrodingerProp_adjoint_mul_self {N d : ℕ} {H : ℝ → SpinChainOp N d}
    (hH : Continuous H) (hsa : ∀ t, (H t).adjoint = H t) (t : ℝ) :
    (schrodingerProp H t).adjoint * schrodingerProp H t = 1 := by
  refine unitary_left_dysonSeriesLeft (continuous_const_smul_op (-Complex.I) hH) (fun s ↦ ?_) t
  simp [adjoint_smul_op, hsa s]

@[simp]
lemma schrodingerProp_mul_adjoint_self {N d : ℕ} {H : ℝ → SpinChainOp N d}
    (hH : Continuous H) (hsa : ∀ t, (H t).adjoint = H t) (t : ℝ) :
    schrodingerProp H t * (schrodingerProp H t).adjoint = 1 := by
  refine unitary_right_dysonSeriesLeft (continuous_const_smul_op (-Complex.I) hH) (fun s ↦ ?_) t
  simp [adjoint_smul_op, hsa s]

@[simp]
lemma backwardSchrodingerProp_adjoint_mul_self {N d : ℕ} {H : ℝ → SpinChainOp N d}
    (hH : Continuous H) (hsa : ∀ t, (H t).adjoint = H t) (t : ℝ) :
    (backwardSchrodingerProp H t).adjoint * backwardSchrodingerProp H t = 1 := by
  refine unitary_left_dysonSeriesLeft (continuous_const_smul_op Complex.I hH) (fun s ↦ ?_) t
  rw [adjoint_smul_op, hsa s, Complex.conj_I, neg_smul]

@[simp]
lemma backwardSchrodingerProp_mul_adjoint_self {N d : ℕ} {H : ℝ → SpinChainOp N d}
    (hH : Continuous H) (hsa : ∀ t, (H t).adjoint = H t) (t : ℝ) :
    backwardSchrodingerProp H t * (backwardSchrodingerProp H t).adjoint = 1 := by
  refine unitary_right_dysonSeriesLeft (continuous_const_smul_op Complex.I hH) (fun s ↦ ?_) t
  rw [adjoint_smul_op, hsa s, Complex.conj_I, neg_smul]

@[simp]
lemma superProp_self {N d : ℕ} {H : ℝ → SpinChainOp N d}
    (hH : Continuous H) (hsa : ∀ t, (H t).adjoint = H t) (t : ℝ) (B : SpinChainOp N d) :
    superProp H t t B = B := by
  rw [superProp]
  have h1 : backwardSchrodingerProp H t * (backwardSchrodingerProp H t).adjoint = 1 :=
    backwardSchrodingerProp_mul_adjoint_self hH hsa t
  calc backwardSchrodingerProp H t * (backwardSchrodingerProp H t).adjoint * B *
        backwardSchrodingerProp H t * (backwardSchrodingerProp H t).adjoint
      = (backwardSchrodingerProp H t * (backwardSchrodingerProp H t).adjoint) * B *
        (backwardSchrodingerProp H t * (backwardSchrodingerProp H t).adjoint) := by
          simp only [mul_assoc]
    _ = B := by rw [h1, one_mul, mul_one]

lemma superProp_comp {N d : ℕ} {H : ℝ → SpinChainOp N d}
    (hH : Continuous H) (hsa : ∀ t, (H t).adjoint = H t) (t r s : ℝ)
    (B : SpinChainOp N d) :
    superProp H t r (superProp H r s B) = superProp H t s B := by
  simp only [superProp]
  have hr : (backwardSchrodingerProp H r).adjoint * backwardSchrodingerProp H r = 1 :=
    backwardSchrodingerProp_adjoint_mul_self hH hsa r
  calc backwardSchrodingerProp H t * (backwardSchrodingerProp H r).adjoint *
        (backwardSchrodingerProp H r * (backwardSchrodingerProp H s).adjoint * B *
          backwardSchrodingerProp H s * (backwardSchrodingerProp H r).adjoint) *
        backwardSchrodingerProp H r * (backwardSchrodingerProp H t).adjoint
      = backwardSchrodingerProp H t *
        ((backwardSchrodingerProp H r).adjoint * backwardSchrodingerProp H r) *
        (backwardSchrodingerProp H s).adjoint * B * backwardSchrodingerProp H s *
        ((backwardSchrodingerProp H r).adjoint * backwardSchrodingerProp H r) *
        (backwardSchrodingerProp H t).adjoint := by simp only [mul_assoc]
    _ = backwardSchrodingerProp H t * (backwardSchrodingerProp H s).adjoint * B *
        backwardSchrodingerProp H s * (backwardSchrodingerProp H t).adjoint := by
          rw [hr, mul_one, mul_one]

lemma superProp_add {N d : ℕ} (H : ℝ → SpinChainOp N d) (t s : ℝ) (A B : SpinChainOp N d) :
    superProp H t s (A + B) = superProp H t s A + superProp H t s B := by
  simp only [superProp, mul_add, add_mul]

lemma superProp_sub {N d : ℕ} (H : ℝ → SpinChainOp N d) (t s : ℝ) (A B : SpinChainOp N d) :
    superProp H t s (A - B) = superProp H t s A - superProp H t s B := by
  simp only [superProp, mul_sub, sub_mul]

lemma superProp_smul {N d : ℕ} (H : ℝ → SpinChainOp N d) (t s : ℝ) (c : ℂ)
    (B : SpinChainOp N d) :
    superProp H t s (c • B) = c • superProp H t s B := by
  simp only [superProp, mul_smul_comm, smul_mul_assoc]

lemma norm_superProp {N d : ℕ} {H : ℝ → SpinChainOp N d}
    (hH : Continuous H) (hsa : ∀ t, (H t).adjoint = H t) (t s : ℝ) (B : SpinChainOp N d) :
    ‖superProp H t s B‖ = ‖B‖ := by
  set U := backwardSchrodingerProp H t * (backwardSchrodingerProp H s).adjoint
  have hadj : U.adjoint = backwardSchrodingerProp H s * (backwardSchrodingerProp H t).adjoint := by
    rw [adjoint_mul_op, ContinuousLinearMap.adjoint_adjoint]
  have h1 : U.adjoint * U = 1 := by
    rw [hadj]
    calc backwardSchrodingerProp H s * (backwardSchrodingerProp H t).adjoint *
          (backwardSchrodingerProp H t * (backwardSchrodingerProp H s).adjoint)
        = backwardSchrodingerProp H s *
          ((backwardSchrodingerProp H t).adjoint * backwardSchrodingerProp H t) *
          (backwardSchrodingerProp H s).adjoint := by simp only [mul_assoc]
      _ = 1 := by
          rw [backwardSchrodingerProp_adjoint_mul_self hH hsa t, mul_one,
            backwardSchrodingerProp_mul_adjoint_self hH hsa s]
  have h2 : U * U.adjoint = 1 := by
    rw [hadj]
    calc backwardSchrodingerProp H t * (backwardSchrodingerProp H s).adjoint *
          (backwardSchrodingerProp H s * (backwardSchrodingerProp H t).adjoint)
        = backwardSchrodingerProp H t *
          ((backwardSchrodingerProp H s).adjoint * backwardSchrodingerProp H s) *
          (backwardSchrodingerProp H t).adjoint := by simp only [mul_assoc]
      _ = 1 := by
          rw [backwardSchrodingerProp_adjoint_mul_self hH hsa s, mul_one,
            backwardSchrodingerProp_mul_adjoint_self hH hsa t]
  have heq : superProp H t s B = U * B * U.adjoint := by
    simp only [superProp, hadj, U, mul_assoc]
  rw [heq, opNorm_unitary_conj h1 h2]

lemma norm_heisenbergEvol {N d : ℕ} {H : ℝ → SpinChainOp N d}
    (hH : Continuous H) (hsa : ∀ t, (H t).adjoint = H t) (t : ℝ) (A : SpinChainOp N d) :
    ‖heisenbergEvol H t A‖ = ‖A‖ := by
  set U := (schrodingerProp H t).adjoint
  have hadj : U.adjoint = schrodingerProp H t := ContinuousLinearMap.adjoint_adjoint _
  have h1 : U.adjoint * U = 1 := by
    rw [hadj]
    exact schrodingerProp_mul_adjoint_self hH hsa t
  have h2 : U * U.adjoint = 1 := by
    rw [hadj]
    exact schrodingerProp_adjoint_mul_self hH hsa t
  have heq : heisenbergEvol H t A = U * A * U.adjoint := by
    rw [heisenbergEvol, hadj]
  rw [heq, opNorm_unitary_conj h1 h2]

lemma continuous_heisenbergEvol {N d : ℕ} {H : ℝ → SpinChainOp N d} (hH : Continuous H)
    (A : SpinChainOp N d) :
    Continuous (fun t ↦ heisenbergEvol H t A) :=
  continuous_mul_op
    (continuous_mul_op (continuous_adjoint_op (continuous_schrodingerProp hH)) continuous_const)
    (continuous_schrodingerProp hH)

lemma continuous_superProp_left {N d : ℕ} {H : ℝ → SpinChainOp N d} (hH : Continuous H)
    (s : ℝ) (B : SpinChainOp N d) :
    Continuous (fun t ↦ superProp H t s B) :=
  continuous_mul_op
    (continuous_mul_op
      (continuous_mul_op
        (continuous_mul_op (continuous_backwardSchrodingerProp hH) continuous_const)
        continuous_const)
      continuous_const)
    (continuous_adjoint_op (continuous_backwardSchrodingerProp hH))

lemma hasDerivAt_superProp_left {N d : ℕ} {H : ℝ → SpinChainOp N d}
    (hH : Continuous H) (hsa : ∀ t, (H t).adjoint = H t) (t s : ℝ) (B : SpinChainOp N d) :
    HasDerivAt (fun r ↦ superProp H r s B) (liouvillian H t (superProp H t s B)) t := by
  set V := backwardSchrodingerProp H
  set C := (V s).adjoint * B * V s
  have hV : HasDerivAt V ((Complex.I • H t) * V t) t := hasDerivAt_backwardSchrodingerProp hH t
  have hVa : HasDerivAt (fun r ↦ (V r).adjoint) (-(Complex.I • ((V t).adjoint * H t))) t :=
    (hasDerivAt_adjoint hV).congr_deriv (adjoint_I_smul_mul (hsa t))
  have hprod : HasDerivAt (fun r ↦ (V r * C) * (V r).adjoint)
      (((Complex.I • H t) * V t * C) * (V t).adjoint +
        (V t * C) * (-(Complex.I • ((V t).adjoint * H t)))) t :=
    (hV.mul_const C).mul hVa
  refine hprod.congr_deriv ?_
  rw [smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, mul_neg, mul_smul_comm, ← sub_eq_add_neg,
    ← smul_sub]
  simp only [superProp, V, C, liouvillian_apply, mul_assoc]

lemma hasDerivAt_superProp_right {N d : ℕ} {H : ℝ → SpinChainOp N d}
    (hH : Continuous H) (hsa : ∀ t, (H t).adjoint = H t) (t s : ℝ) (B : SpinChainOp N d) :
    HasDerivAt (fun r ↦ superProp H t r B) (-superProp H t s (liouvillian H s B)) s := by
  set V := backwardSchrodingerProp H
  have hV : HasDerivAt V ((Complex.I • H s) * V s) s := hasDerivAt_backwardSchrodingerProp hH s
  have hVa : HasDerivAt (fun r ↦ (V r).adjoint) (-(Complex.I • ((V s).adjoint * H s))) s :=
    (hasDerivAt_adjoint hV).congr_deriv (adjoint_I_smul_mul (hsa s))
  have hmid : HasDerivAt (fun r ↦ (V r).adjoint * B * V r)
      ((-(Complex.I • ((V s).adjoint * H s))) * B * V s +
        (V s).adjoint * B * ((Complex.I • H s) * V s)) s :=
    (hVa.mul_const B).mul hV
  have hfull : HasDerivAt (fun r ↦ V t * ((V r).adjoint * B * V r) * (V t).adjoint)
      (V t * ((-(Complex.I • ((V s).adjoint * H s))) * B * V s +
        (V s).adjoint * B * ((Complex.I • H s) * V s)) * (V t).adjoint) s :=
    (hmid.const_mul (V t)).mul_const (V t).adjoint
  refine hfull.congr_deriv ?_
  simp only [superProp, V, liouvillian_apply, mul_add, add_mul, mul_sub, sub_mul, neg_mul,
    mul_neg, smul_mul_assoc, mul_smul_comm, ← smul_neg, ← smul_add, mul_assoc]
  congr 1
  abel

/-- Time-reversal duality for propagators: for $H_{\mathrm{rev}}(t) := H(T - t)$,
$V_{H_{\mathrm{rev}}}(T) = U_H(T)^\dagger$. -/
theorem backwardSchrodingerProp_rev_eq_schrodingerProp_adjoint {N d : ℕ}
    {H : ℝ → SpinChainOp N d} (hH : Continuous H) (hsa : ∀ t, (H t).adjoint = H t)
    (T : ℝ) :
    backwardSchrodingerProp (fun t ↦ H (T - t)) T = (schrodingerProp H T).adjoint := by
  let Hrev : ℝ → SpinChainOp N d := fun t ↦ H (T - t)
  have hHrev : Continuous Hrev := hH.comp (continuous_const.sub continuous_id)
  let F : ℝ → SpinChainOp N d := fun t ↦ (schrodingerProp H (T - t)).adjoint *
    backwardSchrodingerProp Hrev t
  have hF : ∀ t, HasDerivAt F 0 t := by
    intro t
    have hid : HasDerivAt (fun x : ℝ ↦ x) 1 t := hasDerivAt_id t
    have hsub : HasDerivAt (fun s : ℝ ↦ T - s) (-1) t := hid.const_sub T
    have hU : HasDerivAt (fun s : ℝ ↦ schrodingerProp H (T - s))
        ((Complex.I • H (T - t)) * schrodingerProp H (T - t)) t := by
      refine ((hasDerivAt_schrodingerProp hH (T - t)).scomp t hsub).congr_deriv ?_
      simp only [neg_smul, one_smul, neg_mul, neg_neg]
    have hUa : HasDerivAt (fun s ↦ (schrodingerProp H (T - s)).adjoint)
        (-(Complex.I • ((schrodingerProp H (T - t)).adjoint * H (T - t)))) t :=
      (hasDerivAt_adjoint hU).congr_deriv (adjoint_I_smul_mul (hsa (T - t)))
    have hV := hasDerivAt_backwardSchrodingerProp hHrev t
    refine (hUa.mul hV).congr_deriv ?_
    simp only [Hrev, smul_mul_assoc, mul_smul_comm, neg_mul, mul_assoc, neg_add_cancel]
  have hconst := is_const_of_deriv_eq_zero (fun t ↦ (hF t).differentiableAt)
    (fun t ↦ (hF t).deriv) T 0
  have hone : (1 : SpinChainOp N d).adjoint = 1 := ContinuousLinearMap.adjoint_id
  simpa [F, Hrev, hone] using hconst

/-- Time-reversal duality for Heisenberg evolution: for any horizon $T \in \mathbb{R}$,
$\alpha_H(T)(A) = \mathcal{U}_{H_{\mathrm{rev}}}(T, 0)(A)$ where
$H_{\mathrm{rev}}(t) := H(T - t)$. -/
theorem heisenbergEvol_eq_superProp_rev {N d : ℕ} {H : ℝ → SpinChainOp N d}
    (hH : Continuous H) (hsa : ∀ t, (H t).adjoint = H t)
    (T : ℝ) (A : SpinChainOp N d) :
    heisenbergEvol H T A = superProp (fun t ↦ H (T - t)) T 0 A := by
  have hV := backwardSchrodingerProp_rev_eq_schrodingerProp_adjoint hH hsa T
  have hone : (1 : SpinChainOp N d).adjoint = 1 := ContinuousLinearMap.adjoint_id
  rw [superProp, backwardSchrodingerProp_zero, hone, mul_one, mul_one, hV,
    ContinuousLinearMap.adjoint_adjoint, heisenbergEvol]

/-- Interaction-picture Duhamel identity: for $H(r) = H_0(r) + W(r)$ with $H_0, W$ continuous
and self-adjoint,
$\mathcal{U}_H(t, s)(B) = \mathcal{U}_{H_0}(t, s)(B) +
\int_s^t \mathcal{U}_{H_0}(t, r)\,\mathcal{L}_W(r)\,\mathcal{U}_H(r, s)(B)\,\mathrm{d}r$. -/
theorem superProp_duhamel {N d : ℕ} {H₀ W : ℝ → SpinChainOp N d}
    (hH₀ : Continuous H₀) (hsa₀ : ∀ t, (H₀ t).adjoint = H₀ t)
    (hW : Continuous W) (hsaW : ∀ t, (W t).adjoint = W t)
    (t s : ℝ) (B : SpinChainOp N d) :
    superProp (fun r ↦ H₀ r + W r) t s B =
      superProp H₀ t s B +
        ∫ r in s..t,
          superProp H₀ t r (liouvillian W r (superProp (fun u ↦ H₀ u + W u) r s B)) := by
  let H : ℝ → SpinChainOp N d := fun r ↦ H₀ r + W r
  have hH : Continuous H := continuous_add_op hH₀ hW
  have hsa : ∀ r, (H r).adjoint = H r := fun r ↦ by
    simp only [H, map_add, hsa₀ r, hsaW r]
  let X : ℝ → SpinChainOp N d := fun r ↦ superProp H r s B
  have hX : ∀ r, HasDerivAt X (liouvillian H r (X r)) r :=
    fun r ↦ hasDerivAt_superProp_left hH hsa r s B
  let G : ℝ → SpinChainOp N d := fun r ↦ superProp H₀ t r (X r)
  have hG : ∀ r, HasDerivAt G (superProp H₀ t r (liouvillian W r (X r))) r := by
    intro r
    set V₀ := backwardSchrodingerProp H₀
    have hV₀ : HasDerivAt V₀ ((Complex.I • H₀ r) * V₀ r) r :=
      hasDerivAt_backwardSchrodingerProp hH₀ r
    have hV₀a : HasDerivAt (fun u ↦ (V₀ u).adjoint)
        (-(Complex.I • ((V₀ r).adjoint * H₀ r))) r :=
      (hasDerivAt_adjoint hV₀).congr_deriv (adjoint_I_smul_mul (hsa₀ r))
    have hmid1 : HasDerivAt (fun u ↦ (V₀ u).adjoint * X u)
        ((-(Complex.I • ((V₀ r).adjoint * H₀ r))) * X r +
          (V₀ r).adjoint * liouvillian H r (X r)) r :=
      hV₀a.mul (hX r)
    have hmid2 : HasDerivAt (fun u ↦ ((V₀ u).adjoint * X u) * V₀ u)
        (((-(Complex.I • ((V₀ r).adjoint * H₀ r))) * X r +
            (V₀ r).adjoint * liouvillian H r (X r)) * V₀ r +
          ((V₀ r).adjoint * X r) * ((Complex.I • H₀ r) * V₀ r)) r :=
      hmid1.mul hV₀
    have hfull := (hmid2.const_mul (V₀ t)).mul_const (V₀ t).adjoint
    have hGeq : (fun u ↦ V₀ t * (((V₀ u).adjoint * X u) * V₀ u) * (V₀ t).adjoint) = G := by
      funext u
      simp only [G, superProp, V₀, mul_assoc]
    rw [hGeq] at hfull
    refine hfull.congr_deriv ?_
    have hL : liouvillian H r (X r) = liouvillian H₀ r (X r) + liouvillian W r (X r) :=
      liouvillian_add_hamiltonian H₀ W r (X r)
    rw [hL]
    simp only [superProp, V₀, liouvillian_apply, mul_add, add_mul, mul_sub, sub_mul,
      smul_mul_assoc, mul_smul_comm, neg_mul, mul_neg, mul_assoc, ← smul_neg, ← smul_add]
    congr 1
    abel
  have hcont_int : Continuous (fun r ↦ superProp H₀ t r (liouvillian W r (X r))) := by
    have hV₀ := continuous_backwardSchrodingerProp hH₀
    have hV₀a := continuous_adjoint_op hV₀
    have hXcont : Continuous X := continuous_superProp_left hH s B
    have hLX : Continuous (fun r ↦ liouvillian W r (X r)) := by
      change Continuous (fun r ↦ Complex.I • (W r * X r - X r * W r))
      exact continuous_const_smul_op Complex.I
        (continuous_sub_op (continuous_mul_op hW hXcont) (continuous_mul_op hXcont hW))
    exact continuous_mul_op
      (continuous_mul_op
        (continuous_mul_op (continuous_mul_op continuous_const hV₀a) hLX)
        hV₀)
      continuous_const
  have hint := integral_eq_sub_of_hasDerivAt (fun r _ ↦ hG r) (hcont_int.intervalIntegrable s t)
  have hGt : G t = superProp H t s B := superProp_self hH₀ hsa₀ t (X t)
  have hGs : G s = superProp H₀ t s B := by simp [G, X, superProp_self hH hsa s B]
  rw [hGt, hGs] at hint
  exact eq_add_of_sub_eq' hint.symm

end Propagators

section ClosedSubspaceInvariance

/-- A closed real subspace of a real Banach space is closed under interval integration of
continuous paths taking values in the subspace. -/
lemma intervalIntegral_mem_of_isClosed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (M : Submodule ℝ E) (hM : IsClosed (M : Set E)) {g : ℝ → E}
    (hg : Continuous g) (hgM : ∀ r, g r ∈ M) (a b : ℝ) :
    (∫ r in a..b, g r) ∈ M := by
  by_contra hz
  set z := ∫ r in a..b, g r
  obtain ⟨f, c, hlt, hcz⟩ := geometric_hahn_banach_closed_point M.convex hM hz
  have hc0 : 0 < c := by simpa using hlt 0 M.zero_mem
  have hf0 : ∀ y ∈ M, f y = 0 := by
    intro y hy
    by_contra hfy
    have hmem : ((c + 1) / f y) • y ∈ M := M.smul_mem _ hy
    have hlt1 := hlt _ hmem
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hfy] at hlt1
    linarith
  have hint : IntervalIntegrable g volume a b := hg.intervalIntegrable a b
  have hf_int : f z = ∫ r in a..b, f (g r) := (f.intervalIntegral_comp_comm hint).symm
  have hzero : (fun r ↦ f (g r)) = fun _ ↦ 0 := funext fun r ↦ hf0 (g r) (hgM r)
  rw [hzero, intervalIntegral.integral_zero] at hf_int
  linarith

/-- If a closed real subspace $M$ of a real Banach space $E$ is invariant under a continuous family
of bounded linear operators $L(r) : E \to_L[\mathbb{R}] E$, then the left Dyson propagator
$\mathrm{dysonSeriesLeft}(L, u)(x_0)$ remains in $M$ whenever $x_0 \in M$. -/
theorem dysonSeriesLeft_apply_mem_of_closed_invariant {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (M : Submodule ℝ E) (hM : IsClosed (M : Set E))
    {L : ℝ → E →L[ℝ] E} (hL : Continuous L) (hinv : ∀ r, ∀ x ∈ M, L r x ∈ M)
    (u : ℝ) {x₀ : E} (hx₀ : x₀ ∈ M) :
    TauCeti.dysonSeriesLeft L u x₀ ∈ M := by
  have : CompleteSpace M := hM.completeSpace_coe
  let LM : ℝ → M →L[ℝ] M := fun r ↦
    { toFun := fun x ↦ ⟨L r x.val, hinv r x.val x.property⟩
      map_add' := fun x y ↦ Subtype.ext (map_add (L r) x.val y.val)
      map_smul' := fun c x ↦ Subtype.ext (map_smul (L r) c x.val)
      cont := ((L r).continuous.comp continuous_subtypeVal).subtype_mk _ }
  have hLM : Continuous LM := by
    rw [continuous_iff_continuousAt]
    intro r₀
    change Filter.Tendsto LM (nhds r₀) (nhds (LM r₀))
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hL_tend : Filter.Tendsto L (nhds r₀) (nhds (L r₀)) := hL.continuousAt
    rw [Metric.tendsto_nhds] at hL_tend
    filter_upwards [hL_tend ε hε] with r hr
    rw [dist_eq_norm] at hr ⊢
    refine (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y ↦ ?_).trans_lt hr
    change ‖(L r y.val - L r₀ y.val : E)‖ ≤ ‖L r - L r₀‖ * ‖(y.val : E)‖
    rw [← sub_apply]
    exact ContinuousLinearMap.le_opNorm _ _
  let w : ℝ → E := fun v ↦ (TauCeti.dysonSeriesLeft LM v ⟨x₀, hx₀⟩).val
  have hw : ∀ v, HasDerivAt w (L v (w v)) v := by
    intro v
    have h1 := TauCeti.hasDerivAt_dysonSeriesLeft_apply hLM ⟨x₀, hx₀⟩ v
    exact M.subtypeL.hasFDerivAt.comp_hasDerivAt v h1
  have heq : w u = TauCeti.dysonSeriesLeft L u x₀ := by
    simpa [w] using TauCeti.eq_dysonSeriesLeft_apply hL hw u
  rw [← heq]
  exact (TauCeti.dysonSeriesLeft LM u ⟨x₀, hx₀⟩).property

/-- If a closed real subspace $M \subseteq \mathrm{SpinChainOp}\,N\,d$ is invariant under
$\mathcal{L}_H(r)$ for every $r \in \mathbb{R}$, then $M$ is invariant under $\mathcal{U}_H(t, s)$
for all $t, s \in \mathbb{R}$. -/
theorem superProp_mem_of_closed_invariant {N d : ℕ} (M : Submodule ℝ (SpinChainOp N d))
    (hM : IsClosed (M : Set (SpinChainOp N d))) {H : ℝ → SpinChainOp N d}
    (hH : Continuous H) (hsa : ∀ t, (H t).adjoint = H t)
    (hinv : ∀ r, ∀ X ∈ M, liouvillian H r X ∈ M) (t s : ℝ) {B : SpinChainOp N d} (hB : B ∈ M) :
    superProp H t s B ∈ M := by
  let L : ℝ → SpinChainOp N d →L[ℝ] SpinChainOp N d := fun u ↦ liouvillianRLM H (s + u)
  have hL : Continuous L := (continuous_liouvillianRLM hH).comp (continuous_const.add continuous_id)
  have hsol : ∀ u, superProp H (s + u) s B = TauCeti.dysonSeriesLeft L u B := by
    intro u
    have h0 : superProp H (s + 0) s B = B := by simpa using superProp_self hH hsa s B
    have h1 := TauCeti.eq_dysonSeriesLeft_apply hL (w := fun u ↦ superProp H (s + u) s B)
      (fun r ↦ by
        have hid : HasDerivAt (fun x : ℝ ↦ x) 1 r := hasDerivAt_id r
        have hadd : HasDerivAt (fun x : ℝ ↦ s + x) 1 r := hid.const_add s
        have hd := (hasDerivAt_superProp_left hH hsa (s + r) s B).scomp r hadd
        simpa [L, Function.comp_def] using hd) u
    rw [h1, h0]
  have hmem_u : ∀ u : ℝ, TauCeti.dysonSeriesLeft L u B ∈ M :=
    fun u ↦ dysonSeriesLeft_apply_mem_of_closed_invariant M hM hL
      (fun r X hX ↦ hinv (s + r) X hX) u hB
  have hts : superProp H t s B = TauCeti.dysonSeriesLeft L (t - s) B := by
    have h1 := hsol (t - s)
    simpa [add_sub_cancel] using h1
  rw [hts]
  exact hmem_u (t - s)

end ClosedSubspaceInvariance

section LocalityAndDecoupling

/-- Real submodule of `SpinChainOp N d` consisting of operators supported on `S`. -/
@[expose] def supportedSubmodule (N d : ℕ) (S : Finset (Fin N)) :
    Submodule ℝ (SpinChainOp N d) where
  carrier := {A | IsSupportedOn S A}
  zero_mem' := isSupportedOn_zero S
  add_mem' ha hb := ha.add hb
  smul_mem' c _ hA := hA.smul (c : ℂ)

@[simp]
lemma mem_supportedSubmodule {N d : ℕ} {S : Finset (Fin N)} {A : SpinChainOp N d} :
    A ∈ supportedSubmodule N d S ↔ IsSupportedOn S A :=
  Iff.rfl

lemma isClosed_supportedSubmodule (N d : ℕ) (S : Finset (Fin N)) :
    IsClosed (supportedSubmodule N d S : Set (SpinChainOp N d)) :=
  isClosed_isSupportedOn S

lemma isSupportedOn_dysonSeriesLeft {N d : ℕ} {S : Finset (Fin N)}
    {p : ℝ → SpinChainOp N d} (hp : Continuous p) (hpS : ∀ r, IsSupportedOn S (p r)) (t : ℝ) :
    IsSupportedOn S (TauCeti.dysonSeriesLeft p t) := by
  let L : ℝ → SpinChainOp N d →L[ℝ] SpinChainOp N d :=
    fun r ↦ ContinuousLinearMap.mul ℝ (SpinChainOp N d) (p r)
  have hL : Continuous L := (ContinuousLinearMap.mul ℝ (SpinChainOp N d)).continuous.comp hp
  have heq : TauCeti.dysonSeriesLeft p t = TauCeti.dysonSeriesLeft L t 1 := by
    refine TauCeti.eq_dysonSeriesLeft_apply hL (w := TauCeti.dysonSeriesLeft p)
      (fun r ↦ ?_) t |>.trans ?_
    · exact TauCeti.hasDerivAt_dysonSeriesLeft hp r
    · simp
  rw [heq]
  exact dysonSeriesLeft_apply_mem_of_closed_invariant (supportedSubmodule N d S)
    (isClosed_supportedSubmodule N d S) hL (fun r _ hX ↦ (hpS r).mul hX) t
    (isSupportedOn_one S)

lemma isSupportedOn_schrodingerProp {N d : ℕ} {S : Finset (Fin N)}
    {H : ℝ → SpinChainOp N d} (hH : Continuous H) (hHS : ∀ r, IsSupportedOn S (H r)) (t : ℝ) :
    IsSupportedOn S (schrodingerProp H t) :=
  isSupportedOn_dysonSeriesLeft (continuous_const_smul_op (-Complex.I) hH)
    (fun r ↦ (hHS r).smul (-Complex.I)) t

lemma isSupportedOn_backwardSchrodingerProp {N d : ℕ} {S : Finset (Fin N)}
    {H : ℝ → SpinChainOp N d} (hH : Continuous H) (hHS : ∀ r, IsSupportedOn S (H r)) (t : ℝ) :
    IsSupportedOn S (backwardSchrodingerProp H t) :=
  isSupportedOn_dysonSeriesLeft (continuous_const_smul_op Complex.I hH)
    (fun r ↦ (hHS r).smul Complex.I) t

lemma isSupportedOn_superProp {N d : ℕ} {S : Finset (Fin N)}
    {H : ℝ → SpinChainOp N d} (hH : Continuous H) (hHS : ∀ r, IsSupportedOn S (H r))
    (t s : ℝ) {B : SpinChainOp N d} (hB : IsSupportedOn S B) :
    IsSupportedOn S (superProp H t s B) := by
  have hVt := isSupportedOn_backwardSchrodingerProp hH hHS t
  have hVs := isSupportedOn_backwardSchrodingerProp hH hHS s
  exact (((hVt.mul hVs.adjoint).mul hB).mul hVs).mul hVt.adjoint

lemma backwardSchrodingerProp_add_of_disjoint {N d : ℕ} {S₁ S₂ : Finset (Fin N)}
    (hdisj : Disjoint S₁ S₂) {H₁ H₂ : ℝ → SpinChainOp N d}
    (hH₁ : Continuous H₁) (hS₁ : ∀ r, IsSupportedOn S₁ (H₁ r))
    (hH₂ : Continuous H₂) (hS₂ : ∀ r, IsSupportedOn S₂ (H₂ r)) (t : ℝ) :
    backwardSchrodingerProp (fun r ↦ H₁ r + H₂ r) t =
      backwardSchrodingerProp H₁ t * backwardSchrodingerProp H₂ t := by
  have hV₁ := isSupportedOn_backwardSchrodingerProp hH₁ hS₁
  have hcomm : ∀ r, backwardSchrodingerProp H₁ r * (Complex.I • H₂ r) =
      (Complex.I • H₂ r) * backwardSchrodingerProp H₁ r :=
    fun r ↦ (hV₁ r).commute_of_disjoint hdisj ((hS₂ r).smul Complex.I)
  have hd : ∀ r, HasDerivAt (fun u ↦ backwardSchrodingerProp H₁ u * backwardSchrodingerProp H₂ u)
      ((Complex.I • (H₁ r + H₂ r)) *
        (backwardSchrodingerProp H₁ r * backwardSchrodingerProp H₂ r)) r := by
    intro r
    have h1 := hasDerivAt_backwardSchrodingerProp hH₁ r
    have h2 := hasDerivAt_backwardSchrodingerProp hH₂ r
    refine (h1.mul h2).congr_deriv ?_
    rw [smul_add, add_mul, mul_assoc (Complex.I • H₁ r)]
    congr 1
    calc backwardSchrodingerProp H₁ r * (Complex.I • H₂ r * backwardSchrodingerProp H₂ r)
        = (backwardSchrodingerProp H₁ r * (Complex.I • H₂ r)) *
            backwardSchrodingerProp H₂ r := by simp only [mul_assoc]
      _ = ((Complex.I • H₂ r) * backwardSchrodingerProp H₁ r) *
            backwardSchrodingerProp H₂ r := by rw [hcomm r]
      _ = Complex.I • H₂ r * (backwardSchrodingerProp H₁ r *
            backwardSchrodingerProp H₂ r) := by simp only [mul_assoc]
  have hmul := TauCeti.eq_dysonSeriesLeft_mul
    (continuous_const_smul_op Complex.I (continuous_add_op hH₁ hH₂)) hd t
  simpa [backwardSchrodingerProp] using hmul.symm

/-- If $H_0(r) = H_1(r) + H_2(r)$ decouples $\omega^c$ from $\omega$, then $\mathcal{P}_\omega$
commutes with $\mathcal{U}_{H_0}(t, s)$. -/
theorem projSuperop_superProp_comm_of_decoupled {N d : ℕ} (ω : Finset (Fin N))
    {H₀ H₁ H₂ : ℝ → SpinChainOp N d}
    (hH₀ : ∀ r, H₀ r = H₁ r + H₂ r)
    (hH₁ : Continuous H₁) (hsa₁ : ∀ r, (H₁ r).adjoint = H₁ r)
    (hS₁ : ∀ r, IsSupportedOn (Finset.univ \ ω) (H₁ r))
    (hH₂ : Continuous H₂) (hsa₂ : ∀ r, (H₂ r).adjoint = H₂ r)
    (hS₂ : ∀ r, IsSupportedOn ω (H₂ r))
    (t s : ℝ) (B : SpinChainOp N d) :
    projSuperop ω (superProp H₀ t s B) = superProp H₀ t s (projSuperop ω B) := by
  have hH₀eq : H₀ = fun r ↦ H₁ r + H₂ r := funext hH₀
  subst hH₀eq
  have hdisj : Disjoint (Finset.univ \ ω) ω := disjoint_sdiff_self_left
  have hVt := backwardSchrodingerProp_add_of_disjoint hdisj hH₁ hS₁ hH₂ hS₂ t
  have hVs := backwardSchrodingerProp_add_of_disjoint hdisj hH₁ hS₁ hH₂ hS₂ s
  set V₁t := backwardSchrodingerProp H₁ t
  set V₂t := backwardSchrodingerProp H₂ t
  set V₁s := backwardSchrodingerProp H₁ s
  set V₂s := backwardSchrodingerProp H₂ s
  have hprod : backwardSchrodingerProp (fun r ↦ H₁ r + H₂ r) t *
      (backwardSchrodingerProp (fun r ↦ H₁ r + H₂ r) s).adjoint =
      [V₁t, V₂t, V₂s.adjoint, V₁s.adjoint].prod := by
    rw [hVt, hVs, adjoint_mul_op]
    simp only [List.prod_cons, List.prod_nil, mul_one, mul_assoc]
  have hadj_prod : [V₁t, V₂t, V₂s.adjoint, V₁s.adjoint].prod.adjoint =
      backwardSchrodingerProp (fun r ↦ H₁ r + H₂ r) s *
        (backwardSchrodingerProp (fun r ↦ H₁ r + H₂ r) t).adjoint := by
    simp only [List.prod_cons, List.prod_nil, mul_one, adjoint_mul_op,
      ContinuousLinearMap.adjoint_adjoint, hVt, hVs, mul_assoc]
  have hsuper : ∀ X : SpinChainOp N d,
      superProp (fun r ↦ H₁ r + H₂ r) t s X =
        [V₁t, V₂t, V₂s.adjoint, V₁s.adjoint].prod * X *
          [V₁t, V₂t, V₂s.adjoint, V₁s.adjoint].prod.adjoint := by
    intro X
    rw [superProp, hadj_prod, ← hprod]
    simp only [mul_assoc]
  rw [hsuper B, hsuper (projSuperop ω B)]
  refine projSuperop_prod_unitary_conj ω [V₁t, V₂t, V₂s.adjoint, V₁s.adjoint] ?_ B
  intro U hU
  rcases List.mem_cons.1 hU with rfl | hU
  · exact ⟨Finset.univ \ ω, Or.inr hdisj, isSupportedOn_backwardSchrodingerProp hH₁ hS₁ t,
      backwardSchrodingerProp_adjoint_mul_self hH₁ hsa₁ t,
      backwardSchrodingerProp_mul_adjoint_self hH₁ hsa₁ t⟩
  rcases List.mem_cons.1 hU with rfl | hU
  · exact ⟨ω, Or.inl Finset.Subset.rfl, isSupportedOn_backwardSchrodingerProp hH₂ hS₂ t,
      backwardSchrodingerProp_adjoint_mul_self hH₂ hsa₂ t,
      backwardSchrodingerProp_mul_adjoint_self hH₂ hsa₂ t⟩
  rcases List.mem_cons.1 hU with rfl | hU
  · exact ⟨ω, Or.inl Finset.Subset.rfl, (isSupportedOn_backwardSchrodingerProp hH₂ hS₂ s).adjoint,
      by rw [ContinuousLinearMap.adjoint_adjoint,
        backwardSchrodingerProp_mul_adjoint_self hH₂ hsa₂ s],
      by rw [ContinuousLinearMap.adjoint_adjoint,
        backwardSchrodingerProp_adjoint_mul_self hH₂ hsa₂ s]⟩
  rcases List.mem_cons.1 hU with rfl | hU
  · exact ⟨Finset.univ \ ω, Or.inr hdisj,
      (isSupportedOn_backwardSchrodingerProp hH₁ hS₁ s).adjoint,
      by rw [ContinuousLinearMap.adjoint_adjoint,
        backwardSchrodingerProp_mul_adjoint_self hH₁ hsa₁ s],
      by rw [ContinuousLinearMap.adjoint_adjoint,
        backwardSchrodingerProp_adjoint_mul_self hH₁ hsa₁ s]⟩
  · exact absurd hU List.not_mem_nil

end LocalityAndDecoupling

end PaperLib.QuantumInformation
