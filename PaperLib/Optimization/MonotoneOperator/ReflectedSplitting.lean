module

public import PaperLib.Optimization.MonotoneOperator.Perturbation

import Mathlib.Analysis.InnerProductSpace.Convex
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic
import TauCeti.Topology.Algebra.Module.WeakSpace.DiagonalNet
import TauCeti.Topology.Algebra.Module.WeakSpace.GammaConvergence
import TauCeti.Topology.Algebra.Module.WeakSpace.Semicontinuity

/-!
# One-Call Reflection Splittings: Forward-Reflected-Backward and Reflected-Forward-Backward

Single-evaluation reflection splitting schemes for structured monotone inclusions
$0 \in A(x) + B(x)$ in real vector, inner product, and Hilbert spaces, where
$A : H \to \mathcal{P}(H)$ is maximally monotone and $B : H \to H$ is single-valued, monotone, and
Lipschitz without cocoercivity:

1. **FRB and RFB state-space operators, iterate sequences, and stationarity**:
   lifted one-step state maps `frbStateStep` (Malitsky–Tam forward-reflected-backward) and
   `rfbStateStep` (Cevher–Vũ reflected-forward-backward) on $H \times H$, primal iterate sequences
   `frbIter` and `rfbIter`, two-step recursion formulas, characterization of diagonal fixed points,
   and stationarity at zeros $x_\star \in \mathrm{zer}(A + B)$.
2. **Exact coincidence for reflection-preserving, affine, and linear operators**:
   exact identity `rfbStateStep A B lam = frbStateStep A B lam` and
   `rfbIter A B lam x₀ xPrev k = frbIter A B lam x₀ xPrev k` whenever
   $B(2u - v) = 2 B(u) - B(v)$, specialized to real affine maps (`H →ᵃ[ℝ] H`), linear maps
   (`H →ₗ[ℝ] H`), and continuous linear maps (`H →L[ℝ] H`).
3. **Malitsky–Tam Lyapunov descent and unconditional weak convergence**:
   state-space Lyapunov functional `frbLyapunov`, coercivity lower bound `frbLyapunov_lower_bound`,
   one-step descent `IsMaximalMonotone.frbLyapunov_step_add_le`, square-summable step differences,
   asymptotic regularity, boundedness, anchor squared-norm limits, strongly vanishing $(A + B)$
   inclusion residuals, unconditional weak convergence on any real Hilbert space for
   $\lambda \in (0, \frac{1}{2L})$, and strong convergence in finite dimensions.
4. **Non-vacuity and sharpness witnesses**:
   nontrivial Hilbert-space weak convergence witness, nonlinear monotone operator $B(x) = x^3$ on
   $\mathbb{R}$ separating RFB and FRB at step $k = 1$, and step-size divergence witness at
   $\lambda = 1 > \frac{1}{2L}$ on $\mathbb{R}$.

## Main declarations

- FRB & RFB operators and stationarity: `frbStateStep`, `frbStateStep_def`, `frbStateStep_apply`,
  `frbIter`, `frbIter_def`, `frbIter_zero`, `frbIter_one`, `frbStateStep_iterate_succ`,
  `frbIter_add_two`, `rfbStateStep`, `rfbStateStep_def`, `rfbStateStep_apply`, `rfbIter`,
  `rfbIter_def`, `rfbIter_zero`, `rfbIter_one`, `rfbStateStep_iterate_succ`, `rfbIter_add_two`,
  `mem_zeroSet_opAdd_ofFun_iff`, `IsMaximalMonotone.resolvent_sub_smul_eq_self_iff`,
  `IsMaximalMonotone.frbStateStep_eq_self_iff`, `IsMaximalMonotone.rfbStateStep_eq_self_iff`,
  `IsMaximalMonotone.frbIter_eq_of_mem_zeroSet`, `IsMaximalMonotone.rfbIter_eq_of_mem_zeroSet`.
- Affine & linear coincidence: `rfbStateStep_eq_frbStateStep_of_map_two_smul_sub`,
  `rfbIter_eq_frbIter_of_map_two_smul_sub`, `rfbStateStep_eq_frbStateStep_affineMap`,
  `rfbIter_eq_frbIter_affineMap`, `rfbStateStep_eq_frbStateStep_linearMap`,
  `rfbIter_eq_frbIter_linearMap`, `rfbStateStep_eq_frbStateStep_continuousLinearMap`,
  `rfbIter_eq_frbIter_continuousLinearMap`.
- Lyapunov analysis & convergence: `frbLyapunov`, `frbLyapunov_def`, `frbLyapunov_lower_bound`,
  `IsMaximalMonotone.frbLyapunov_step_add_le`,
  `IsMaximalMonotone.summable_norm_frbIter_succ_sub_sq`,
  `IsMaximalMonotone.tendsto_frbIter_succ_sub_zero`,
  `IsMaximalMonotone.isBounded_range_frbIter`,
  `IsMaximalMonotone.exists_tendsto_norm_frbIter_sub_sq`,
  `IsMaximalMonotone.frbIter_residual_mem_opAdd`,
  `IsMaximalMonotone.tendsto_frbIter_residual_zero`,
  `IsMaximalMonotone.existsUnique_mem_zeroSet_and_tendsto_toWeakSpace_frbIter_of_mul_lt_one`,
  `IsMaximalMonotone.existsUnique_mem_zeroSet_and_tendsto_toWeakSpace_frbIter`,
  `IsMaximalMonotone.existsUnique_mem_zeroSet_and_tendsto_frbIter_of_mul_lt_one`,
  `IsMaximalMonotone.existsUnique_mem_zeroSet_and_tendsto_frbIter`.
- Witnesses: `exists_nontrivial_frbIter_weak_convergence_witness`,
  `rfbIter_ne_frbIter_cubic_witness`, `frbIter_not_tendsto_zero_stepsize_one_witness`.

## References

* Yekini Shehu, *The sharp step-size constant for one-call reflection splittings on monotone
  inclusions*, arXiv:2609.18373 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Bornology Filter Set Topology
open scoped InnerProductSpace NNReal

namespace MonotoneOperator

/-! ### Forward-Reflected-Backward and Reflected-Forward-Backward Iterations -/

section ZeroSetOpAdd

variable {H : Type*} [AddCommGroup H]

/-- A point $x \in H$ belongs to `zeroSet (opAdd A (ofFun B))` if and only if $-B(x) \in A(x)$. -/
theorem mem_zeroSet_opAdd_ofFun_iff {A : H → Set H} {B : H → H} {x : H} :
    x ∈ zeroSet (opAdd A (ofFun B)) ↔ -B x ∈ A x := by
  simp only [mem_zeroSet_iff, mem_opAdd_iff, mem_ofFun_iff, exists_eq_left]
  exact ⟨fun ⟨u, hu, hsum⟩ ↦ (eq_neg_of_add_eq_zero_left hsum) ▸ hu,
    fun hneg ↦ ⟨-B x, hneg, neg_add_cancel (B x)⟩⟩

end ZeroSetOpAdd

section ModuleDefs

variable {H : Type*} [AddCommGroup H] [Module ℝ H]

/-- Lifted state-space step $(u, v) \mapsto (J_{\lambda A}(u - 2\lambda B(u) + \lambda B(v)),\, u)$
of the Malitsky–Tam forward-reflected-backward (FRB) splitting method on $H \times H$. -/
noncomputable def frbStateStep (A : H → Set H) (B : H → H) (lam : ℝ) (p : H × H) : H × H :=
  (resolvent A lam (p.1 - (2 * lam) • B p.1 + lam • B p.2), p.1)

/-- Definitional unfolding of `MonotoneOperator.frbStateStep`. -/
theorem frbStateStep_def (A : H → Set H) (B : H → H) (lam : ℝ) :
    frbStateStep A B lam =
      fun p ↦ (resolvent A lam (p.1 - (2 * lam) • B p.1 + lam • B p.2), p.1) := rfl

/-- Pointwise evaluation formula for `MonotoneOperator.frbStateStep`. -/
@[simp, grind =]
theorem frbStateStep_apply (A : H → Set H) (B : H → H) (lam : ℝ) (p : H × H) :
    frbStateStep A B lam p =
      (resolvent A lam (p.1 - (2 * lam) • B p.1 + lam • B p.2), p.1) := rfl

/-- Primal iterate sequence $x_k = \pi_1((\Phi_{\mathrm{FRB}}^{A, B, \lambda})^k(x_0, x_{-1}))$ of
the forward-reflected-backward splitting method initialized at $(x_0, x_{-1}) \in H \times H$. -/
noncomputable def frbIter (A : H → Set H) (B : H → H) (lam : ℝ) (x₀ xPrev : H) (k : ℕ) : H :=
  ((frbStateStep A B lam)^[k] (x₀, xPrev)).1

/-- Definitional unfolding of `MonotoneOperator.frbIter`. -/
theorem frbIter_def (A : H → Set H) (B : H → H) (lam : ℝ) (x₀ xPrev : H) (k : ℕ) :
    frbIter A B lam x₀ xPrev k = ((frbStateStep A B lam)^[k] (x₀, xPrev)).1 := rfl

/-- At $k = 0$, `frbIter` returns the initial iterate $x_0$. -/
@[simp, grind =]
theorem frbIter_zero (A : H → Set H) (B : H → H) (lam : ℝ) (x₀ xPrev : H) :
    frbIter A B lam x₀ xPrev 0 = x₀ := rfl

/-- At $k = 1$, `frbIter` evaluates one forward-reflected-backward step from $(x_0, x_{-1})$. -/
@[simp, grind =]
theorem frbIter_one (A : H → Set H) (B : H → H) (lam : ℝ) (x₀ xPrev : H) :
    frbIter A B lam x₀ xPrev 1 = resolvent A lam (x₀ - (2 * lam) • B x₀ + lam • B xPrev) := rfl

/-- For every $k \ge 0$, the $(k + 1)$-st state iterate of `frbStateStep` from $(x_0, x_{-1})$
equals the consecutive iterate pair `(frbIter ... (k + 1), frbIter ... k)`. -/
theorem frbStateStep_iterate_succ (A : H → Set H) (B : H → H) (lam : ℝ) (x₀ xPrev : H) (k : ℕ) :
    (frbStateStep A B lam)^[k + 1] (x₀, xPrev) =
      (frbIter A B lam x₀ xPrev (k + 1), frbIter A B lam x₀ xPrev k) := by
  ext
  · rfl
  · rw [Function.iterate_succ_apply', frbStateStep_apply, frbIter_def]
    rfl

/-- Two-step primal recursion $x_{k+2} = J_{\lambda A}(x_{k+1} - 2\lambda B(x_{k+1}) +
\lambda B(x_k))$ for `frbIter`. -/
@[simp, grind =]
theorem frbIter_add_two (A : H → Set H) (B : H → H) (lam : ℝ) (x₀ xPrev : H) (k : ℕ) :
    frbIter A B lam x₀ xPrev (k + 2) =
      resolvent A lam (frbIter A B lam x₀ xPrev (k + 1) -
        (2 * lam) • B (frbIter A B lam x₀ xPrev (k + 1)) +
        lam • B (frbIter A B lam x₀ xPrev k)) := by
  rw [frbIter_def, show k + 2 = (k + 1) + 1 from rfl, Function.iterate_succ_apply',
    frbStateStep_iterate_succ, frbStateStep_apply]

/-- Lifted state-space step $(u, v) \mapsto (J_{\lambda A}(u - \lambda B(2u - v)),\, u)$ of the
Cevher–Vũ reflected-forward-backward (RFB) splitting method on $H \times H$. -/
noncomputable def rfbStateStep (A : H → Set H) (B : H → H) (lam : ℝ) (p : H × H) : H × H :=
  (resolvent A lam (p.1 - lam • B ((2 : ℝ) • p.1 - p.2)), p.1)

/-- Definitional unfolding of `MonotoneOperator.rfbStateStep`. -/
theorem rfbStateStep_def (A : H → Set H) (B : H → H) (lam : ℝ) :
    rfbStateStep A B lam =
      fun p ↦ (resolvent A lam (p.1 - lam • B ((2 : ℝ) • p.1 - p.2)), p.1) := rfl

/-- Pointwise evaluation formula for `MonotoneOperator.rfbStateStep`. -/
@[simp, grind =]
theorem rfbStateStep_apply (A : H → Set H) (B : H → H) (lam : ℝ) (p : H × H) :
    rfbStateStep A B lam p =
      (resolvent A lam (p.1 - lam • B ((2 : ℝ) • p.1 - p.2)), p.1) := rfl

/-- Primal iterate sequence $y_k = \pi_1((\Phi_{\mathrm{RFB}}^{A, B, \lambda})^k(x_0, x_{-1}))$ of
the reflected-forward-backward splitting method initialized at $(x_0, x_{-1}) \in H \times H$. -/
noncomputable def rfbIter (A : H → Set H) (B : H → H) (lam : ℝ) (x₀ xPrev : H) (k : ℕ) : H :=
  ((rfbStateStep A B lam)^[k] (x₀, xPrev)).1

/-- Definitional unfolding of `MonotoneOperator.rfbIter`. -/
theorem rfbIter_def (A : H → Set H) (B : H → H) (lam : ℝ) (x₀ xPrev : H) (k : ℕ) :
    rfbIter A B lam x₀ xPrev k = ((rfbStateStep A B lam)^[k] (x₀, xPrev)).1 := rfl

/-- At $k = 0$, `rfbIter` returns the initial iterate $x_0$. -/
@[simp, grind =]
theorem rfbIter_zero (A : H → Set H) (B : H → H) (lam : ℝ) (x₀ xPrev : H) :
    rfbIter A B lam x₀ xPrev 0 = x₀ := rfl

/-- At $k = 1$, `rfbIter` evaluates one reflected-forward-backward step from $(x_0, x_{-1})$. -/
@[simp, grind =]
theorem rfbIter_one (A : H → Set H) (B : H → H) (lam : ℝ) (x₀ xPrev : H) :
    rfbIter A B lam x₀ xPrev 1 = resolvent A lam (x₀ - lam • B ((2 : ℝ) • x₀ - xPrev)) := rfl

/-- For every $k \ge 0$, the $(k + 1)$-st state iterate of `rfbStateStep` from $(x_0, x_{-1})$
equals the consecutive iterate pair `(rfbIter ... (k + 1), rfbIter ... k)`. -/
theorem rfbStateStep_iterate_succ (A : H → Set H) (B : H → H) (lam : ℝ) (x₀ xPrev : H) (k : ℕ) :
    (rfbStateStep A B lam)^[k + 1] (x₀, xPrev) =
      (rfbIter A B lam x₀ xPrev (k + 1), rfbIter A B lam x₀ xPrev k) := by
  ext
  · rfl
  · rw [Function.iterate_succ_apply', rfbStateStep_apply, rfbIter_def]
    rfl

/-- Two-step primal recursion $y_{k+2} = J_{\lambda A}(y_{k+1} - \lambda B(2 y_{k+1} - y_k))$ for
`rfbIter`. -/
@[simp, grind =]
theorem rfbIter_add_two (A : H → Set H) (B : H → H) (lam : ℝ) (x₀ xPrev : H) (k : ℕ) :
    rfbIter A B lam x₀ xPrev (k + 2) =
      resolvent A lam (rfbIter A B lam x₀ xPrev (k + 1) -
        lam • B ((2 : ℝ) • rfbIter A B lam x₀ xPrev (k + 1) -
          rfbIter A B lam x₀ xPrev k)) := by
  rw [rfbIter_def, show k + 2 = (k + 1) + 1 from rfl, Function.iterate_succ_apply',
    rfbStateStep_iterate_succ, rfbStateStep_apply]

end ModuleDefs

section Stationarity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Forward-backward fixed-point characterization: for maximally monotone $A$ on a real Hilbert
space and $\lambda > 0$, $J_{\lambda A}(x - \lambda B(x)) = x \iff x \in \mathrm{zer}(A + B)$. -/
theorem IsMaximalMonotone.resolvent_sub_smul_eq_self_iff {A : H → Set H}
    (hA : IsMaximalMonotone A) {B : H → H} {lam : ℝ} (hlam : 0 < lam) {x : H} :
    resolvent A lam (x - lam • B x) = x ↔ x ∈ zeroSet (opAdd A (ofFun B)) := by
  rw [eq_comm, hA.eq_resolvent_iff_mem hlam, mem_zeroSet_opAdd_ofFun_iff, sub_sub_cancel_left,
    ← smul_neg, inv_smul_smul₀ hlam.ne']

/-- Fixed points of `frbStateStep A B lam` ($\lambda > 0$) are precisely the diagonal pairs
`(u, u)` with `u ∈ zeroSet (opAdd A (ofFun B))`. -/
theorem IsMaximalMonotone.frbStateStep_eq_self_iff {A : H → Set H}
    (hA : IsMaximalMonotone A) {B : H → H} {lam : ℝ} (hlam : 0 < lam) {p : H × H} :
    frbStateStep A B lam p = p ↔ p.1 = p.2 ∧ p.1 ∈ zeroSet (opAdd A (ofFun B)) := by
  rw [frbStateStep_apply, Prod.ext_iff]
  have harg : p.1 - (2 * lam) • B p.1 + lam • B p.1 = p.1 - lam • B p.1 := by
    rw [two_mul, add_smul]; abel
  constructor
  · rintro ⟨h1, h2⟩
    rw [← h2, harg] at h1
    exact ⟨h2, (hA.resolvent_sub_smul_eq_self_iff hlam).mp h1⟩
  · rintro ⟨h12, hmem⟩
    rw [← h12, harg]
    exact ⟨(hA.resolvent_sub_smul_eq_self_iff hlam).mpr hmem, rfl⟩

/-- Fixed points of `rfbStateStep A B lam` ($\lambda > 0$) are precisely the diagonal pairs
`(u, u)` with `u ∈ zeroSet (opAdd A (ofFun B))`. -/
theorem IsMaximalMonotone.rfbStateStep_eq_self_iff {A : H → Set H}
    (hA : IsMaximalMonotone A) {B : H → H} {lam : ℝ} (hlam : 0 < lam) {p : H × H} :
    rfbStateStep A B lam p = p ↔ p.1 = p.2 ∧ p.1 ∈ zeroSet (opAdd A (ofFun B)) := by
  rw [rfbStateStep_apply, Prod.ext_iff]
  constructor
  · rintro ⟨h1, h2⟩
    rw [← h2, two_smul, add_sub_cancel_right] at h1
    exact ⟨h2, (hA.resolvent_sub_smul_eq_self_iff hlam).mp h1⟩
  · rintro ⟨h12, hmem⟩
    rw [← h12, two_smul, add_sub_cancel_right]
    exact ⟨(hA.resolvent_sub_smul_eq_self_iff hlam).mpr hmem, rfl⟩

/-- Stationarity of FRB at zeros: if $A$ is maximally monotone on a real Hilbert space,
$\lambda > 0$, and $x_\star \in \mathrm{zer}(A + B)$, then `frbIter A B lam xStar xStar k = xStar`
for every $k \in \mathbb{N}$. -/
theorem IsMaximalMonotone.frbIter_eq_of_mem_zeroSet {A : H → Set H}
    (hA : IsMaximalMonotone A) {B : H → H} {lam : ℝ} (hlam : 0 < lam) {xStar : H}
    (hxStar : xStar ∈ zeroSet (opAdd A (ofFun B))) (k : ℕ) :
    frbIter A B lam xStar xStar k = xStar := by
  have hfix : Function.IsFixedPt (frbStateStep A B lam) (xStar, xStar) :=
    (hA.frbStateStep_eq_self_iff hlam).mpr ⟨rfl, hxStar⟩
  rw [frbIter_def, (hfix.iterate k).eq]

/-- Stationarity of RFB at zeros: if $A$ is maximally monotone on a real Hilbert space,
$\lambda > 0$, and $x_\star \in \mathrm{zer}(A + B)$, then `rfbIter A B lam xStar xStar k = xStar`
for every $k \in \mathbb{N}$. -/
theorem IsMaximalMonotone.rfbIter_eq_of_mem_zeroSet {A : H → Set H}
    (hA : IsMaximalMonotone A) {B : H → H} {lam : ℝ} (hlam : 0 < lam) {xStar : H}
    (hxStar : xStar ∈ zeroSet (opAdd A (ofFun B))) (k : ℕ) :
    rfbIter A B lam xStar xStar k = xStar := by
  have hfix : Function.IsFixedPt (rfbStateStep A B lam) (xStar, xStar) :=
    (hA.rfbStateStep_eq_self_iff hlam).mpr ⟨rfl, hxStar⟩
  rw [rfbIter_def, (hfix.iterate k).eq]

end Stationarity

/-! ### Coincidence of RFB and FRB for Affine and Linear Operators -/

section AffineCoincidence

section ModuleCoincidence

variable {H : Type*} [AddCommGroup H] [Module ℝ H]

/-- Whenever $B(2u - v) = 2 B(u) - B(v)$ for all $u, v \in H$, the RFB and FRB state-space step
operators coincide identically. -/
theorem rfbStateStep_eq_frbStateStep_of_map_two_smul_sub (A : H → Set H) {B : H → H}
    (hB : ∀ u v : H, B ((2 : ℝ) • u - v) = (2 : ℝ) • B u - B v) (lam : ℝ) :
    rfbStateStep A B lam = frbStateStep A B lam := by
  funext p
  simp only [rfbStateStep_apply, frbStateStep_apply, hB p.1 p.2, smul_sub, smul_smul,
    mul_comm lam 2]
  congr 2; abel

/-- Whenever $B(2u - v) = 2 B(u) - B(v)$ for all $u, v \in H$, the RFB and FRB primal iterate
sequences from any $(x_0, x_{-1}) \in H \times H$ agree for all $k \in \mathbb{N}$. -/
theorem rfbIter_eq_frbIter_of_map_two_smul_sub (A : H → Set H) {B : H → H}
    (hB : ∀ u v : H, B ((2 : ℝ) • u - v) = (2 : ℝ) • B u - B v) (lam : ℝ)
    (x₀ xPrev : H) (k : ℕ) :
    rfbIter A B lam x₀ xPrev k = frbIter A B lam x₀ xPrev k := by
  rw [rfbIter_def, frbIter_def, rfbStateStep_eq_frbStateStep_of_map_two_smul_sub A hB lam]

/-- For every real affine map $B : H \to^{\mathrm{a}}[\mathbb{R}] H$, the RFB and FRB state-space
step operators coincide identically. -/
theorem rfbStateStep_eq_frbStateStep_affineMap (A : H → Set H) (B : H →ᵃ[ℝ] H) (lam : ℝ) :
    rfbStateStep A B lam = frbStateStep A B lam := by
  refine rfbStateStep_eq_frbStateStep_of_map_two_smul_sub A (fun u v ↦ ?_) lam
  have hline : ∀ x y : H, AffineMap.lineMap y x (2 : ℝ) = (2 : ℝ) • x - y := fun x y ↦ by
    rw [AffineMap.lineMap_apply_module, show (1 : ℝ) - 2 = -1 by norm_num, neg_one_smul,
      sub_eq_add_neg, add_comm]
  rw [← hline u v, B.apply_lineMap v u (2 : ℝ), hline (B u) (B v)]

/-- For every real affine map $B : H \to^{\mathrm{a}}[\mathbb{R}] H$, the RFB and FRB primal
iterate sequences coincide identically for all $k \in \mathbb{N}$. -/
theorem rfbIter_eq_frbIter_affineMap (A : H → Set H) (B : H →ᵃ[ℝ] H) (lam : ℝ)
    (x₀ xPrev : H) (k : ℕ) :
    rfbIter A B lam x₀ xPrev k = frbIter A B lam x₀ xPrev k := by
  rw [rfbIter_def, frbIter_def, rfbStateStep_eq_frbStateStep_affineMap A B lam]

/-- For every real linear map $B : H \to_{\mathbb{R}} H$, the RFB and FRB state-space step
operators coincide identically. -/
theorem rfbStateStep_eq_frbStateStep_linearMap (A : H → Set H) (B : H →ₗ[ℝ] H) (lam : ℝ) :
    rfbStateStep A B lam = frbStateStep A B lam :=
  rfbStateStep_eq_frbStateStep_affineMap A B.toAffineMap lam

/-- For every real linear map $B : H \to_{\mathbb{R}} H$, the RFB and FRB primal iterate sequences
coincide identically for all $k \in \mathbb{N}$. -/
theorem rfbIter_eq_frbIter_linearMap (A : H → Set H) (B : H →ₗ[ℝ] H) (lam : ℝ)
    (x₀ xPrev : H) (k : ℕ) :
    rfbIter A B lam x₀ xPrev k = frbIter A B lam x₀ xPrev k :=
  rfbIter_eq_frbIter_affineMap A B.toAffineMap lam x₀ xPrev k

end ModuleCoincidence

section ContinuousLinearCoincidence

variable {H : Type*} [AddCommGroup H] [Module ℝ H] [TopologicalSpace H]

/-- For every continuous real linear map $B : H \to_L[\mathbb{R}] H$, the RFB and FRB state-space
step operators coincide identically. -/
theorem rfbStateStep_eq_frbStateStep_continuousLinearMap
    (A : H → Set H) (B : H →L[ℝ] H) (lam : ℝ) :
    rfbStateStep A B lam = frbStateStep A B lam :=
  rfbStateStep_eq_frbStateStep_linearMap A B.toLinearMap lam

/-- For every continuous real linear map $B : H \to_L[\mathbb{R}] H$, the RFB and FRB primal
iterate sequences coincide identically for all $k \in \mathbb{N}$. -/
theorem rfbIter_eq_frbIter_continuousLinearMap (A : H → Set H) (B : H →L[ℝ] H) (lam : ℝ)
    (x₀ xPrev : H) (k : ℕ) :
    rfbIter A B lam x₀ xPrev k = frbIter A B lam x₀ xPrev k :=
  rfbIter_eq_frbIter_linearMap A B.toLinearMap lam x₀ xPrev k

end ContinuousLinearCoincidence

end AffineCoincidence

/-! ### Malitsky–Tam Lyapunov Energy and Unconditional Weak Convergence -/

section LyapunovInnerProduct

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Malitsky–Tam state-space Lyapunov functional
$V(x_\star; u, v) = \|u - x_\star\|^2 - 2\lambda \langle u - x_\star, B(u) - B(v)\rangle
+ \lambda L \|u - v\|^2$. -/
def frbLyapunov (B : H → H) (L lam : ℝ) (xStar u v : H) : ℝ :=
  ‖u - xStar‖ ^ 2 - 2 * lam * ⟪u - xStar, B u - B v⟫_ℝ + lam * L * ‖u - v‖ ^ 2

/-- Definitional unfolding of `MonotoneOperator.frbLyapunov`. -/
theorem frbLyapunov_def (B : H → H) (L lam : ℝ) (xStar u v : H) :
    frbLyapunov B L lam xStar u v =
      ‖u - xStar‖ ^ 2 - 2 * lam * ⟪u - xStar, B u - B v⟫_ℝ + lam * L * ‖u - v‖ ^ 2 := rfl

/-- Coercivity lower bound on `frbLyapunov`: if $\lambda \ge 0$ and $B$ is $K$-Lipschitz, then
$(1 - 2\lambda K)\|u - x_\star\|^2 + \frac{\lambda K}{2}\|u - v\|^2 \le V(x_\star; u, v)$. -/
theorem frbLyapunov_lower_bound {B : H → H} {K : ℝ≥0} {lam : ℝ}
    (hlam : 0 ≤ lam) (hB_lip : LipschitzWith K B) (xStar u v : H) :
    (1 - 2 * lam * (K : ℝ)) * ‖u - xStar‖ ^ 2 + (lam * (K : ℝ) / 2) * ‖u - v‖ ^ 2 ≤
      frbLyapunov B (K : ℝ) lam xStar u v := by
  rw [frbLyapunov_def]
  have hcs : ⟪u - xStar, B u - B v⟫_ℝ ≤ (K : ℝ) * ‖u - xStar‖ * ‖u - v‖ :=
    calc ⟪u - xStar, B u - B v⟫_ℝ
        ≤ ‖u - xStar‖ * ‖B u - B v‖ := real_inner_le_norm _ _
      _ ≤ ‖u - xStar‖ * ((K : ℝ) * ‖u - v‖) :=
          mul_le_mul_of_nonneg_left (hB_lip.norm_sub_le u v) (norm_nonneg _)
      _ = (K : ℝ) * ‖u - xStar‖ * ‖u - v‖ := by ring
  have hmul : 2 * lam * ⟪u - xStar, B u - B v⟫_ℝ ≤
      2 * lam * ((K : ℝ) * ‖u - xStar‖ * ‖u - v‖) :=
    mul_le_mul_of_nonneg_left hcs (by positivity)
  have hsq : 0 ≤ (lam * (K : ℝ) / 2) * (2 * ‖u - xStar‖ - ‖u - v‖) ^ 2 := by positivity
  linarith

end LyapunovInnerProduct

section MalitskyTamHilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **One-step Malitsky–Tam Lyapunov descent**: for maximally monotone $A$ on a real Hilbert space,
monotone $K$-Lipschitz $B$, $\lambda > 0$, $x_\star \in \mathrm{zer}(A + B)$, and any
$(u, v) \in H \times H$, setting $w := (\Phi_{\mathrm{FRB}}^{A, B, \lambda}(u, v))_1$ gives
$V(x_\star; w, u) + (1 - 2\lambda K)\|w - u\|^2 \le V(x_\star; u, v)$. -/
theorem IsMaximalMonotone.frbLyapunov_step_add_le {A : H → Set H} (hA : IsMaximalMonotone A)
    {B : H → H} {K : ℝ≥0} (hB_mono : IsMonotoneOperator B) (hB_lip : LipschitzWith K B)
    {lam : ℝ} (hlam : 0 < lam) {xStar : H} (hxStar : xStar ∈ zeroSet (opAdd A (ofFun B)))
    (u v : H) :
    frbLyapunov B (K : ℝ) lam xStar (frbStateStep A B lam (u, v)).1 u +
        (1 - 2 * lam * (K : ℝ)) * ‖(frbStateStep A B lam (u, v)).1 - u‖ ^ 2 ≤
      frbLyapunov B (K : ℝ) lam xStar u v := by
  set y : H := u - (2 * lam) • B u + lam • B v
  set w : H := resolvent A lam y
  change frbLyapunov B (K : ℝ) lam xStar w u + (1 - 2 * lam * (K : ℝ)) * ‖w - u‖ ^ 2 ≤
    frbLyapunov B (K : ℝ) lam xStar u v
  have haw : lam⁻¹ • (y - w) ∈ A w := hA.sub_resolvent_mem hlam y
  have hxStarA : -B xStar ∈ A xStar := mem_zeroSet_opAdd_ofFun_iff.mp hxStar
  have hmonoA : 0 ≤ ⟪w - xStar, lam⁻¹ • (y - w) - (-B xStar)⟫_ℝ := hA.isSetMonotone haw hxStarA
  have hvec : lam⁻¹ • (y - w) - (-B xStar) =
      lam⁻¹ • ((u - w) - lam • (B u - B v) - lam • (B w - B xStar) + lam • (B w - B u)) := by
    have hinner : (u - w) - lam • (B u - B v) - lam • (B w - B xStar) + lam • (B w - B u) =
        (y - w) + lam • B xStar := by
      dsimp only [y]
      rw [two_mul, add_smul, smul_sub, smul_sub, smul_sub]
      abel
    symm
    rw [hinner, smul_add, inv_smul_smul₀ hlam.ne', sub_neg_eq_add]
  rw [hvec, real_inner_smul_right] at hmonoA
  have hscaled : 0 ≤ 2 * ⟪w - xStar,
      (u - w) - lam • (B u - B v) - lam • (B w - B xStar) + lam • (B w - B u)⟫_ℝ :=
    mul_nonneg zero_le_two (nonneg_of_mul_nonneg_right hmonoA (inv_pos.mpr hlam))
  rw [inner_add_right, inner_sub_right, inner_sub_right, real_inner_smul_right,
    real_inner_smul_right, real_inner_smul_right] at hscaled
  have h3pt : 2 * ⟪w - xStar, u - w⟫_ℝ = ‖u - xStar‖ ^ 2 - ‖w - xStar‖ ^ 2 - ‖w - u‖ ^ 2 := by
    have hexp : ‖u - xStar‖ ^ 2 = ‖(w - xStar) + (u - w)‖ ^ 2 := by congr 2; abel
    rw [hexp, norm_add_sq_real, norm_sub_rev u w]
    linarith
  have hsplit : ⟪w - xStar, B u - B v⟫_ℝ = ⟪u - xStar, B u - B v⟫_ℝ - ⟪u - w, B u - B v⟫_ℝ := by
    rw [show w - xStar = (u - xStar) - (u - w) by abel, inner_sub_left]
  have hyoung : 2 * lam * ⟪u - w, B u - B v⟫_ℝ ≤
      lam * (K : ℝ) * ‖w - u‖ ^ 2 + lam * (K : ℝ) * ‖u - v‖ ^ 2 := by
    have hcs : ⟪u - w, B u - B v⟫_ℝ ≤ (K : ℝ) * ‖w - u‖ * ‖u - v‖ :=
      calc ⟪u - w, B u - B v⟫_ℝ
          ≤ ‖u - w‖ * ‖B u - B v‖ := real_inner_le_norm _ _
        _ = ‖w - u‖ * ‖B u - B v‖ := by rw [norm_sub_rev]
        _ ≤ ‖w - u‖ * ((K : ℝ) * ‖u - v‖) :=
            mul_le_mul_of_nonneg_left (hB_lip.norm_sub_le u v) (norm_nonneg _)
        _ = (K : ℝ) * ‖w - u‖ * ‖u - v‖ := by ring
    have h1 : 2 * lam * ⟪u - w, B u - B v⟫_ℝ ≤ 2 * lam * ((K : ℝ) * ‖w - u‖ * ‖u - v‖) :=
      mul_le_mul_of_nonneg_left hcs (by positivity)
    have h2 : 0 ≤ lam * (K : ℝ) * (‖w - u‖ - ‖u - v‖) ^ 2 := by positivity
    linarith
  have hmonoB : 0 ≤ lam * ⟪w - xStar, B w - B xStar⟫_ℝ := by
    rw [real_inner_comm]
    exact mul_nonneg hlam.le (hB_mono w xStar)
  rw [hsplit] at hscaled
  have hlin : 2 * (⟪w - xStar, u - w⟫_ℝ - lam * (⟪u - xStar, B u - B v⟫_ℝ - ⟪u - w, B u - B v⟫_ℝ) -
        lam * ⟪w - xStar, B w - B xStar⟫_ℝ + lam * ⟪w - xStar, B w - B u⟫_ℝ) =
      2 * ⟪w - xStar, u - w⟫_ℝ - 2 * lam * ⟪u - xStar, B u - B v⟫_ℝ +
        2 * lam * ⟪u - w, B u - B v⟫_ℝ - 2 * (lam * ⟪w - xStar, B w - B xStar⟫_ℝ) +
        2 * lam * ⟪w - xStar, B w - B u⟫_ℝ := by ring
  rw [hlin] at hscaled
  rw [frbLyapunov_def, frbLyapunov_def,
    show (1 - 2 * lam * (K : ℝ)) * ‖w - u‖ ^ 2 =
      ‖w - u‖ ^ 2 - 2 * (lam * (K : ℝ) * ‖w - u‖ ^ 2) by ring]
  linarith

/-- Private helper bundling Lyapunov antitonicity and boundedness relative to a fixed zero. -/
private lemma frbLyapunov_antitone_and_norm_le {A : H → Set H} (hA : IsMaximalMonotone A)
    {B : H → H} {K : ℝ≥0} (hB_mono : IsMonotoneOperator B) (hB_lip : LipschitzWith K B)
    {lam : ℝ} (hlam : 0 < lam) (hlamK : 2 * lam * (K : ℝ) < 1) {xStar : H}
    (hxStar : xStar ∈ zeroSet (opAdd A (ofFun B))) (x₀ xPrev : H) :
    let p : ℕ → H × H := fun k ↦ (frbStateStep A B lam)^[k] (x₀, xPrev)
    let E : ℕ → ℝ := fun k ↦ frbLyapunov B (K : ℝ) lam xStar (p k).1 (p k).2
    (∀ k, 0 ≤ E k) ∧ Antitone E ∧
      Summable (fun k ↦ ‖frbIter A B lam x₀ xPrev (k + 1) - frbIter A B lam x₀ xPrev k‖ ^ 2) ∧
      (∃ l ≥ 0, Tendsto E atTop (𝓝 l)) ∧
      ∃ M ≥ 0, ∀ k, ‖frbIter A B lam x₀ xPrev k - xStar‖ ≤ M := by
  let p : ℕ → H × H := fun k ↦ (frbStateStep A B lam)^[k] (x₀, xPrev)
  let E : ℕ → ℝ := fun k ↦ frbLyapunov B (K : ℝ) lam xStar (p k).1 (p k).2
  have hc_pos : 0 < 1 - 2 * lam * (K : ℝ) := sub_pos.mpr hlamK
  have hE_nonneg : ∀ k, 0 ≤ E k := fun k ↦ by
    have hlb := frbLyapunov_lower_bound hlam.le hB_lip xStar (p k).1 (p k).2
    have h1 : 0 ≤ (1 - 2 * lam * (K : ℝ)) * ‖(p k).1 - xStar‖ ^ 2 := by positivity
    have h2 : 0 ≤ (lam * (K : ℝ) / 2) * ‖(p k).1 - (p k).2‖ ^ 2 := by positivity
    linarith
  have hE_step : ∀ k, E (k + 1) ≤ E k - (1 - 2 * lam * (K : ℝ)) *
      ‖frbIter A B lam x₀ xPrev (k + 1) - frbIter A B lam x₀ xPrev k‖ ^ 2 + 0 := fun k ↦ by
    have hp_succ : p (k + 1) = (frbIter A B lam x₀ xPrev (k + 1), frbIter A B lam x₀ xPrev k) :=
      frbStateStep_iterate_succ A B lam x₀ xPrev k
    have hp_step : (p (k + 1)).1 = (frbStateStep A B lam ((p k).1, (p k).2)).1 := by
      dsimp only [p]; rw [Function.iterate_succ_apply', Prod.mk.eta]
    have hdesc := hA.frbLyapunov_step_add_le hB_mono hB_lip hlam hxStar (p k).1 (p k).2
    dsimp only [E]
    rw [hp_succ]; dsimp only
    rw [show frbIter A B lam x₀ xPrev k = (p k).1 from rfl,
      show frbIter A B lam x₀ xPrev (k + 1) = (p (k + 1)).1 by rw [hp_succ], hp_step]
    linarith
  have hqf := quasi_fejer_additive hE_nonneg (fun _ ↦ by positivity) (fun _ ↦ le_rfl)
    hE_step summable_zero
  have hsum : Summable
      (fun k ↦ ‖frbIter A B lam x₀ xPrev (k + 1) - frbIter A B lam x₀ xPrev k‖ ^ 2) := by
    simpa only [inv_mul_cancel_left₀ hc_pos.ne'] using
      hqf.1.mul_left (1 - 2 * lam * (K : ℝ))⁻¹
  have hanti : Antitone E := antitone_nat_of_succ_le fun k ↦ by
    have hnn : 0 ≤ (1 - 2 * lam * (K : ℝ)) *
        ‖frbIter A B lam x₀ xPrev (k + 1) - frbIter A B lam x₀ xPrev k‖ ^ 2 := by positivity
    linarith [hE_step k]
  refine ⟨hE_nonneg, hanti, hsum, hqf.2.2,
    ⟨Real.sqrt (E 0 / (1 - 2 * lam * (K : ℝ))), Real.sqrt_nonneg _, fun k ↦ ?_⟩⟩
  have hlb := frbLyapunov_lower_bound hlam.le hB_lip xStar (p k).1 (p k).2
  have h2 : 0 ≤ (lam * (K : ℝ) / 2) * ‖(p k).1 - (p k).2‖ ^ 2 := by positivity
  have hsq_le : ‖frbIter A B lam x₀ xPrev k - xStar‖ ^ 2 ≤ E 0 / (1 - 2 * lam * (K : ℝ)) := by
    rw [le_div_iff₀ hc_pos, mul_comm]
    have hEk_le : E k ≤ E 0 := hanti (Nat.zero_le k)
    change (1 - 2 * lam * (K : ℝ)) * ‖(p k).1 - xStar‖ ^ 2 ≤ E 0
    linarith
  rw [← Real.sqrt_sq (norm_nonneg _)]
  exact Real.sqrt_le_sqrt hsq_le

/-- Along an FRB trajectory with $\lambda > 0$ and $2\lambda K < 1$, the squared step differences
$\|x_{k+1} - x_k\|^2$ are summable. -/
theorem IsMaximalMonotone.summable_norm_frbIter_succ_sub_sq {A : H → Set H}
    (hA : IsMaximalMonotone A) {B : H → H} {K : ℝ≥0} (hB_mono : IsMonotoneOperator B)
    (hB_lip : LipschitzWith K B) (hzer : (zeroSet (opAdd A (ofFun B))).Nonempty)
    {lam : ℝ} (hlam : 0 < lam) (hlamK : 2 * lam * (K : ℝ) < 1) (x₀ xPrev : H) :
    Summable (fun k ↦ ‖frbIter A B lam x₀ xPrev (k + 1) - frbIter A B lam x₀ xPrev k‖ ^ 2) :=
  let ⟨_, hxStar⟩ := hzer
  (frbLyapunov_antitone_and_norm_le hA hB_mono hB_lip hlam hlamK hxStar x₀ xPrev).2.2.1

/-- Asymptotic regularity of FRB: under $\lambda > 0$ and $2\lambda K < 1$, consecutive differences
$x_{k+1} - x_k$ converge strongly to $0$. -/
theorem IsMaximalMonotone.tendsto_frbIter_succ_sub_zero {A : H → Set H}
    (hA : IsMaximalMonotone A) {B : H → H} {K : ℝ≥0} (hB_mono : IsMonotoneOperator B)
    (hB_lip : LipschitzWith K B) (hzer : (zeroSet (opAdd A (ofFun B))).Nonempty)
    {lam : ℝ} (hlam : 0 < lam) (hlamK : 2 * lam * (K : ℝ) < 1) (x₀ xPrev : H) :
    Tendsto (fun k ↦ frbIter A B lam x₀ xPrev (k + 1) - frbIter A B lam x₀ xPrev k)
      atTop (𝓝 0) := by
  have hsum := hA.summable_norm_frbIter_succ_sub_sq hB_mono hB_lip hzer hlam hlamK x₀ xPrev
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
    (Real.continuous_sqrt.tendsto 0).comp hsum.tendsto_atTop_zero

/-- Boundedness of FRB iterates under $\lambda > 0$, $2\lambda K < 1$, and
$\mathrm{zer}(A + B) \neq \varnothing$. -/
theorem IsMaximalMonotone.isBounded_range_frbIter {A : H → Set H} (hA : IsMaximalMonotone A)
    {B : H → H} {K : ℝ≥0} (hB_mono : IsMonotoneOperator B) (hB_lip : LipschitzWith K B)
    (hzer : (zeroSet (opAdd A (ofFun B))).Nonempty) {lam : ℝ} (hlam : 0 < lam)
    (hlamK : 2 * lam * (K : ℝ) < 1) (x₀ xPrev : H) :
    Bornology.IsBounded (Set.range (frbIter A B lam x₀ xPrev)) := by
  obtain ⟨xStar, hxStar⟩ := hzer
  obtain ⟨-, -, -, -, M, _, hM⟩ :=
    frbLyapunov_antitone_and_norm_le hA hB_mono hB_lip hlam hlamK hxStar x₀ xPrev
  rw [isBounded_iff_forall_norm_le]
  refine ⟨M + ‖xStar‖, ?_⟩
  rintro _ ⟨k, rfl⟩
  calc ‖frbIter A B lam x₀ xPrev k‖
      = ‖(frbIter A B lam x₀ xPrev k - xStar) + xStar‖ := by congr 1; abel
    _ ≤ ‖frbIter A B lam x₀ xPrev k - xStar‖ + ‖xStar‖ := norm_add_le _ _
    _ ≤ M + ‖xStar‖ := add_le_add_left (hM k) _

/-- Anchor squared-distance convergence: for every $x_\star \in \mathrm{zer}(A + B)$,
$\|x_k - x_\star\|^2$ converges to a finite nonnegative limit as $k \to \infty$. -/
theorem IsMaximalMonotone.exists_tendsto_norm_frbIter_sub_sq {A : H → Set H}
    (hA : IsMaximalMonotone A) {B : H → H} {K : ℝ≥0} (hB_mono : IsMonotoneOperator B)
    (hB_lip : LipschitzWith K B) {lam : ℝ} (hlam : 0 < lam) (hlamK : 2 * lam * (K : ℝ) < 1)
    {xStar : H} (hxStar : xStar ∈ zeroSet (opAdd A (ofFun B))) (x₀ xPrev : H) :
    ∃ l ≥ 0, Tendsto (fun k ↦ ‖frbIter A B lam x₀ xPrev k - xStar‖ ^ 2) atTop (𝓝 l) := by
  let x := frbIter A B lam x₀ xPrev
  obtain ⟨-, -, hsum, ⟨l, hl_nn, hE_lim⟩, M, hM_nn, hM⟩ :=
    frbLyapunov_antitone_and_norm_le hA hB_mono hB_lip hlam hlamK hxStar x₀ xPrev
  have hdiff_sq : Tendsto (fun k ↦ ‖x (k + 1) - x k‖ ^ 2) atTop (𝓝 0) := hsum.tendsto_atTop_zero
  have hdiff_norm : Tendsto (fun k ↦ ‖x (k + 1) - x k‖) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hdiff_sq
  have hinner_zero : Tendsto (fun k ↦ ⟪x (k + 1) - xStar, B (x (k + 1)) - B (x k)⟫_ℝ)
      atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun k ↦ M * (K : ℝ) * ‖x (k + 1) - x k‖) (fun k ↦ ?_)
      (by simpa using hdiff_norm.const_mul (M * (K : ℝ)))
    rw [Real.norm_eq_abs]
    calc |⟪x (k + 1) - xStar, B (x (k + 1)) - B (x k)⟫_ℝ|
        ≤ ‖x (k + 1) - xStar‖ * ‖B (x (k + 1)) - B (x k)‖ := abs_real_inner_le_norm _ _
      _ ≤ M * ((K : ℝ) * ‖x (k + 1) - x k‖) :=
          mul_le_mul (hM (k + 1)) (hB_lip.norm_sub_le _ _) (norm_nonneg _) hM_nn
      _ = M * (K : ℝ) * ‖x (k + 1) - x k‖ := by ring
  have hE_succ : Tendsto (fun k ↦ frbLyapunov B (K : ℝ) lam xStar (x (k + 1)) (x k))
      atTop (𝓝 l) := by
    have hshift := (tendsto_add_atTop_iff_nat 1).mpr hE_lim
    exact hshift.congr fun k ↦ by
      change frbLyapunov B (K : ℝ) lam xStar
        ((frbStateStep A B lam)^[k + 1] (x₀, xPrev)).1
        ((frbStateStep A B lam)^[k + 1] (x₀, xPrev)).2 = _
      rw [frbStateStep_iterate_succ]
  have hnorm_succ : Tendsto (fun k ↦ ‖x (k + 1) - xStar‖ ^ 2) atTop (𝓝 l) := by
    have hcomb := (hE_succ.add (hinner_zero.const_mul (2 * lam))).sub
      (hdiff_sq.const_mul (lam * (K : ℝ)))
    rw [mul_zero, add_zero, mul_zero, sub_zero] at hcomb
    exact hcomb.congr fun k ↦ by rw [frbLyapunov_def]; ring
  exact ⟨l, hl_nn, (tendsto_add_atTop_iff_nat 1).mp hnorm_succ⟩

/-- Explicit inclusion residual at step $k + 2$: for maximally monotone $A$ on a real Hilbert space
and $\lambda > 0$,
$\lambda^{-1}(x_{k+1} - x_{k+2}) + (B(x_{k+2}) - B(x_{k+1})) - (B(x_{k+1}) - B(x_k))
\in (A + B)(x_{k+2})$. -/
theorem IsMaximalMonotone.frbIter_residual_mem_opAdd {A : H → Set H} (hA : IsMaximalMonotone A)
    (B : H → H) {lam : ℝ} (hlam : 0 < lam) (x₀ xPrev : H) (k : ℕ) :
    lam⁻¹ • (frbIter A B lam x₀ xPrev (k + 1) - frbIter A B lam x₀ xPrev (k + 2)) +
        (B (frbIter A B lam x₀ xPrev (k + 2)) - B (frbIter A B lam x₀ xPrev (k + 1))) -
        (B (frbIter A B lam x₀ xPrev (k + 1)) - B (frbIter A B lam x₀ xPrev k)) ∈
      opAdd A (ofFun B) (frbIter A B lam x₀ xPrev (k + 2)) := by
  set x := frbIter A B lam x₀ xPrev
  have hx2 : x (k + 2) = resolvent A lam (x (k + 1) - (2 * lam) • B (x (k + 1)) + lam • B (x k)) :=
    frbIter_add_two A B lam x₀ xPrev k
  have hmemA : lam⁻¹ • ((x (k + 1) - (2 * lam) • B (x (k + 1)) + lam • B (x k)) - x (k + 2)) ∈
      A (x (k + 2)) :=
    (hA.eq_resolvent_iff_mem hlam).mp hx2
  rw [mem_opAdd_iff]
  refine ⟨lam⁻¹ • ((x (k + 1) - (2 * lam) • B (x (k + 1)) + lam • B (x k)) - x (k + 2)), hmemA,
    B (x (k + 2)), rfl, ?_⟩
  rw [show (x (k + 1) - (2 * lam) • B (x (k + 1)) + lam • B (x k)) - x (k + 2) =
      (x (k + 1) - x (k + 2)) - lam • ((2 : ℝ) • B (x (k + 1))) + lam • B (x k) by
        rw [smul_smul, mul_comm]; abel,
    smul_add, smul_sub, inv_smul_smul₀ hlam.ne', inv_smul_smul₀ hlam.ne', two_smul]
  abel

/-- Under $\lambda > 0$, $2\lambda K < 1$, and $\mathrm{zer}(A + B) \neq \varnothing$, the FRB
inclusion residual at step $k + 2$ converges strongly to $0$ as $k \to \infty$. -/
theorem IsMaximalMonotone.tendsto_frbIter_residual_zero {A : H → Set H}
    (hA : IsMaximalMonotone A) {B : H → H} {K : ℝ≥0} (hB_mono : IsMonotoneOperator B)
    (hB_lip : LipschitzWith K B) (hzer : (zeroSet (opAdd A (ofFun B))).Nonempty)
    {lam : ℝ} (hlam : 0 < lam) (hlamK : 2 * lam * (K : ℝ) < 1) (x₀ xPrev : H) :
    Tendsto (fun k ↦
      lam⁻¹ • (frbIter A B lam x₀ xPrev (k + 1) - frbIter A B lam x₀ xPrev (k + 2)) +
        (B (frbIter A B lam x₀ xPrev (k + 2)) - B (frbIter A B lam x₀ xPrev (k + 1))) -
        (B (frbIter A B lam x₀ xPrev (k + 1)) - B (frbIter A B lam x₀ xPrev k)))
      atTop (𝓝 0) := by
  set x := frbIter A B lam x₀ xPrev
  have hstep : Tendsto (fun k ↦ x (k + 1) - x k) atTop (𝓝 0) :=
    hA.tendsto_frbIter_succ_sub_zero hB_mono hB_lip hzer hlam hlamK x₀ xPrev
  have hstep_succ : Tendsto (fun k ↦ x (k + 2) - x (k + 1)) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).mpr hstep
  have hterm1 : Tendsto (fun k ↦ lam⁻¹ • (x (k + 1) - x (k + 2))) atTop (𝓝 0) := by
    have hneg : Tendsto (fun k ↦ -(x (k + 2) - x (k + 1))) atTop (𝓝 (-(0 : H))) :=
      hstep_succ.neg
    rw [neg_zero] at hneg
    have hsub : Tendsto (fun k ↦ x (k + 1) - x (k + 2)) atTop (𝓝 0) :=
      hneg.congr fun k ↦ neg_sub _ _
    simpa only [smul_zero] using hsub.const_smul lam⁻¹
  have hB_diff : Tendsto (fun k ↦ B (x (k + 1)) - B (x k)) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ hB_lip.norm_sub_le _ _)
      (by simpa using hstep.norm.const_mul (K : ℝ))
  have hB_diff_succ : Tendsto (fun k ↦ B (x (k + 2)) - B (x (k + 1))) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).mpr hB_diff
  simpa using (hterm1.add hB_diff_succ).sub hB_diff

/-- **Malitsky–Tam weak convergence theorem for FRB** (`2 * lam * K < 1` form): let $A$ be
maximally monotone on a real Hilbert space $H$, let $B : H \to H$ be monotone and $K$-Lipschitz
with $\mathrm{zer}(A + B) \neq \varnothing$, and let $\lambda > 0$ satisfy $2\lambda K < 1$. Then
for every initial pair $x_0, x_{-1} \in H$, there exists a unique $x^\star \in \mathrm{zer}(A + B)$
such that `frbIter A B lam x₀ xPrev` converges weakly to $x^\star$. -/
theorem IsMaximalMonotone.existsUnique_mem_zeroSet_and_tendsto_toWeakSpace_frbIter_of_mul_lt_one
    {A : H → Set H} (hA : IsMaximalMonotone A) {B : H → H} {K : ℝ≥0}
    (hB_mono : IsMonotoneOperator B) (hB_lip : LipschitzWith K B)
    (hzer : (zeroSet (opAdd A (ofFun B))).Nonempty)
    {lam : ℝ} (hlam : 0 < lam) (hlamK : 2 * lam * (K : ℝ) < 1) (x₀ xPrev : H) :
    ∃! xStar : H, xStar ∈ zeroSet (opAdd A (ofFun B)) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (frbIter A B lam x₀ xPrev k))
        atTop (𝓝 (toWeakSpace ℝ H xStar)) := by
  let x := frbIter A B lam x₀ xPrev
  let r : ℕ → H := fun k ↦
    lam⁻¹ • (x (k + 1) - x (k + 2)) + (B (x (k + 2)) - B (x (k + 1))) - (B (x (k + 1)) - B (x k))
  have hAB : IsMaximalMonotone (opAdd A (ofFun B)) :=
    hA.add_ofFun_of_lipschitzWith hB_mono hB_lip
  have hbdd : Bornology.IsBounded (Set.range x) :=
    hA.isBounded_range_frbIter hB_mono hB_lip hzer hlam hlamK x₀ xPrev
  have hr_mem : ∀ k, r k ∈ opAdd A (ofFun B) (x (k + 2)) :=
    hA.frbIter_residual_mem_opAdd B hlam x₀ xPrev
  have hr_zero : Tendsto r atTop (𝓝 0) :=
    hA.tendsto_frbIter_residual_zero hB_mono hB_lip hzer hlam hlamK x₀ xPrev
  have hcluster : ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ z : H,
      Tendsto (fun k ↦ toWeakSpace ℝ H (x (φ k))) atTop (𝓝 (toWeakSpace ℝ H z)) →
      z ∈ zeroSet (opAdd A (ofFun B)) := fun φ hφ z hz ↦ by
    let m : ℕ → ℕ := fun k ↦ φ (k + 2) - 2
    have hm_eq : ∀ k, m k + 2 = φ (k + 2) := fun k ↦
      Nat.sub_add_cancel ((Nat.le_add_left 2 k).trans (hφ.id_le (k + 2)))
    have hm_atTop : Tendsto m atTop atTop :=
      tendsto_atTop_mono (fun k ↦ Nat.le_sub_of_add_le (hφ.id_le (k + 2))) tendsto_id
    have hx_sub : Tendsto (fun k ↦ toWeakSpace ℝ H (x (m k + 2)))
        atTop (𝓝 (toWeakSpace ℝ H z)) := by
      simpa only [hm_eq] using (tendsto_add_atTop_iff_nat 2).mpr hz
    exact hAB.mem_of_tendsto_toWeakSpace_of_tendsto hx_sub (hr_zero.comp hm_atTop)
      (fun k ↦ hr_mem (m k))
  have huniq_cl : ∀ {φ ψ : ℕ → ℕ}, StrictMono φ → StrictMono ψ →
      ∀ {z₁ z₂ : H}, z₁ ∈ zeroSet (opAdd A (ofFun B)) → z₂ ∈ zeroSet (opAdd A (ofFun B)) →
      Tendsto (fun k ↦ toWeakSpace ℝ H (x (φ k))) atTop (𝓝 (toWeakSpace ℝ H z₁)) →
      Tendsto (fun k ↦ toWeakSpace ℝ H (x (ψ k))) atTop (𝓝 (toWeakSpace ℝ H z₂)) →
      z₁ = z₂ := fun {φ ψ} hφ hψ {z₁ z₂} hz₁ hz₂ hlim₁ hlim₂ ↦ by
    obtain ⟨l₁, -, hl₁⟩ :=
      hA.exists_tendsto_norm_frbIter_sub_sq hB_mono hB_lip hlam hlamK hz₁ x₀ xPrev
    obtain ⟨l₂, -, hl₂⟩ :=
      hA.exists_tendsto_norm_frbIter_sub_sq hB_mono hB_lip hlam hlamK hz₂ x₀ xPrev
    have hdiff : Tendsto (fun n ↦ ‖x n - z₁‖ ^ 2 - ‖x n - z₂‖ ^ 2) atTop (𝓝 (l₁ - l₂)) :=
      hl₁.sub hl₂
    have hid : ∀ w : H, ‖w - z₁‖ ^ 2 - ‖w - z₂‖ ^ 2 =
        ‖z₁‖ ^ 2 - ‖z₂‖ ^ 2 - 2 * ⟪z₁ - z₂, w⟫_ℝ := fun w ↦ by
      rw [norm_sub_sq_real w z₁, norm_sub_sq_real w z₂]
      have hi : ⟪w, z₁⟫_ℝ - ⟪w, z₂⟫_ℝ = ⟪z₁ - z₂, w⟫_ℝ := by
        rw [← inner_sub_right, real_inner_comm]
      linarith
    have hφ_in : Tendsto (fun k ↦ ⟪z₁ - z₂, x (φ k)⟫_ℝ) atTop (𝓝 ⟪z₁ - z₂, z₁⟫_ℝ) :=
      (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hlim₁) (innerSL ℝ (z₁ - z₂))
    have hψ_in : Tendsto (fun k ↦ ⟪z₁ - z₂, x (ψ k)⟫_ℝ) atTop (𝓝 ⟪z₁ - z₂, z₂⟫_ℝ) :=
      (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hlim₂) (innerSL ℝ (z₁ - z₂))
    have heq₁ : l₁ - l₂ = ‖z₁‖ ^ 2 - ‖z₂‖ ^ 2 - 2 * ⟪z₁ - z₂, z₁⟫_ℝ :=
      tendsto_nhds_unique (hdiff.comp hφ.tendsto_atTop)
        ((tendsto_const_nhds.sub (hφ_in.const_mul 2)).congr fun k ↦ (hid (x (φ k))).symm)
    have heq₂ : l₁ - l₂ = ‖z₁‖ ^ 2 - ‖z₂‖ ^ 2 - 2 * ⟪z₁ - z₂, z₂⟫_ℝ :=
      tendsto_nhds_unique (hdiff.comp hψ.tendsto_atTop)
        ((tendsto_const_nhds.sub (hψ_in.const_mul 2)).congr fun k ↦ (hid (x (ψ k))).symm)
    have hzero : ⟪z₁ - z₂, z₁ - z₂⟫_ℝ = 0 := by rw [inner_sub_right]; linarith
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hzero)
  have hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ H) :=
    TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace
  have hcomp : IsCompact (closure (toWeakSpace ℝ H '' Set.range x)) :=
    TauCeti.isCompact_closure_toWeakSpace_of_isBounded hrefl hbdd
  obtain ⟨xStar, φ₀, hφ₀, hlim₀⟩ :=
    TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure hcomp fun n ↦ mem_range_self n
  have hxStar_mem : xStar ∈ zeroSet (opAdd A (ofFun B)) := hcluster φ₀ hφ₀ xStar hlim₀
  have hfull : Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H xStar)) := by
    refine tendsto_of_subseq_tendsto fun ν hν ↦ ?_
    obtain ⟨σ, -, hνσ⟩ := strictMono_subseq_of_tendsto_atTop hν
    obtain ⟨z, τ, hτ, hlim_z⟩ :=
      TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure hcomp
        (u := fun k ↦ x (ν (σ k))) fun _ ↦ mem_range_self _
    have hψ : StrictMono (fun k ↦ ν (σ (τ k))) := hνσ.comp hτ
    have hz_mem : z ∈ zeroSet (opAdd A (ofFun B)) := hcluster _ hψ z hlim_z
    have hz_eq : z = xStar := huniq_cl hψ hφ₀ hz_mem hxStar_mem hlim_z hlim₀
    exact ⟨fun k ↦ σ (τ k), hz_eq ▸ hlim_z⟩
  refine ⟨xStar, ⟨hxStar_mem, hfull⟩, ?_⟩
  rintro y ⟨-, hy_lim⟩
  exact (toWeakSpace ℝ H).injective (tendsto_nhds_unique hy_lim hfull)

/-- **Malitsky–Tam weak convergence theorem for FRB** (`lam ∈ (0, 1 / (2 * L))` form): let $A$ be
maximally monotone on a real Hilbert space $H$, let $L > 0$, let $B : H \to H$ be monotone and
$L$-Lipschitz with $\mathrm{zer}(A + B) \neq \varnothing$, and let
$\lambda \in (0, \frac{1}{2L})$. Then for every $x_0, x_{-1} \in H$, there exists a unique
$x^\star \in \mathrm{zer}(A + B)$ such that `frbIter A B lam x₀ xPrev` converges weakly to
$x^\star$. -/
theorem IsMaximalMonotone.existsUnique_mem_zeroSet_and_tendsto_toWeakSpace_frbIter
    {A : H → Set H} (hA : IsMaximalMonotone A) {B : H → H} {L : ℝ} (hL : 0 < L)
    (hB_mono : IsMonotoneOperator B) (hB_lip : LipschitzWith L.toNNReal B)
    (hzer : (zeroSet (opAdd A (ofFun B))).Nonempty)
    {lam : ℝ} (hlam : lam ∈ Set.Ioo 0 (1 / (2 * L))) (x₀ xPrev : H) :
    ∃! xStar : H, xStar ∈ zeroSet (opAdd A (ofFun B)) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (frbIter A B lam x₀ xPrev k))
        atTop (𝓝 (toWeakSpace ℝ H xStar)) := by
  have hlamL : 2 * lam * (L.toNNReal : ℝ) < 1 := by
    rw [Real.coe_toNNReal L hL.le]
    have hlt := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * L)).mp hlam.2
    linarith
  exact hA.existsUnique_mem_zeroSet_and_tendsto_toWeakSpace_frbIter_of_mul_lt_one
    hB_mono hB_lip hzer hlam.1 hlamL x₀ xPrev

end MalitskyTamHilbert

section MalitskyTamFiniteDimensional

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/-- Finite-dimensional strong convergence of FRB (`2 * lam * K < 1` form). -/
theorem IsMaximalMonotone.existsUnique_mem_zeroSet_and_tendsto_frbIter_of_mul_lt_one
    {A : H → Set H} (hA : IsMaximalMonotone A) {B : H → H} {K : ℝ≥0}
    (hB_mono : IsMonotoneOperator B) (hB_lip : LipschitzWith K B)
    (hzer : (zeroSet (opAdd A (ofFun B))).Nonempty)
    {lam : ℝ} (hlam : 0 < lam) (hlamK : 2 * lam * (K : ℝ) < 1) (x₀ xPrev : H) :
    ∃! xStar : H, xStar ∈ zeroSet (opAdd A (ofFun B)) ∧
      Tendsto (frbIter A B lam x₀ xPrev) atTop (𝓝 xStar) := by
  obtain ⟨xStar, ⟨hx_mem, hx_weak⟩, _⟩ :=
    hA.existsUnique_mem_zeroSet_and_tendsto_toWeakSpace_frbIter_of_mul_lt_one
      hB_mono hB_lip hzer hlam hlamK x₀ xPrev
  have hx_strong : Tendsto (frbIter A B lam x₀ xPrev) atTop (𝓝 xStar) :=
    tendsto_of_tendsto_toWeakSpace_of_finiteDimensional hx_weak
  exact ⟨xStar, ⟨hx_mem, hx_strong⟩, fun y ⟨_, hy⟩ ↦ tendsto_nhds_unique hy hx_strong⟩

/-- Finite-dimensional strong convergence of FRB (`lam ∈ (0, 1 / (2 * L))` form). -/
theorem IsMaximalMonotone.existsUnique_mem_zeroSet_and_tendsto_frbIter
    {A : H → Set H} (hA : IsMaximalMonotone A) {B : H → H} {L : ℝ} (hL : 0 < L)
    (hB_mono : IsMonotoneOperator B) (hB_lip : LipschitzWith L.toNNReal B)
    (hzer : (zeroSet (opAdd A (ofFun B))).Nonempty)
    {lam : ℝ} (hlam : lam ∈ Set.Ioo 0 (1 / (2 * L))) (x₀ xPrev : H) :
    ∃! xStar : H, xStar ∈ zeroSet (opAdd A (ofFun B)) ∧
      Tendsto (frbIter A B lam x₀ xPrev) atTop (𝓝 xStar) := by
  obtain ⟨xStar, ⟨hx_mem, hx_weak⟩, _⟩ :=
    hA.existsUnique_mem_zeroSet_and_tendsto_toWeakSpace_frbIter
      hL hB_mono hB_lip hzer hlam x₀ xPrev
  have hx_strong : Tendsto (frbIter A B lam x₀ xPrev) atTop (𝓝 xStar) :=
    tendsto_of_tendsto_toWeakSpace_of_finiteDimensional hx_weak
  exact ⟨xStar, ⟨hx_mem, hx_strong⟩, fun y ⟨_, hy⟩ ↦ tendsto_nhds_unique hy hx_strong⟩

end MalitskyTamFiniteDimensional

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Nontrivial Hilbert-space witness instantiating
`IsMaximalMonotone.existsUnique_mem_zeroSet_and_tendsto_toWeakSpace_frbIter` on `A = ofFun id`,
`B = id`, `L = 1`, `lam = 1 / 4`, and a non-equilibrium initial state `x₀ ≠ 0`, with unique weak
limit `0`. -/
theorem exists_nontrivial_frbIter_weak_convergence_witness {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H] :
    ∃ x₀ : H, x₀ ≠ 0 ∧
      IsMaximalMonotone (ofFun (id : H → H)) ∧
      IsMonotoneOperator (id : H → H) ∧
      LipschitzWith (1 : ℝ).toNNReal (id : H → H) ∧
      zeroSet (opAdd (ofFun (id : H → H)) (ofFun (id : H → H))) = {0} ∧
      (1 / 4 : ℝ) ∈ Set.Ioo 0 (1 / (2 * (1 : ℝ))) ∧
      frbIter (ofFun (id : H → H)) (id : H → H) (1 / 4) x₀ 0 0 ≠ 0 ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (frbIter (ofFun (id : H → H)) (id : H → H) (1 / 4) x₀ 0 k))
        atTop (𝓝 (toWeakSpace ℝ H (0 : H))) := by
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : H)
  have hA : IsMaximalMonotone (ofFun (id : H → H)) := isMaximalMonotone_ofFun_id
  have hB_mono : IsMonotoneOperator (id : H → H) :=
    isSetMonotone_ofFun_iff.mp isSetMonotone_ofFun_id
  have hB_lip : LipschitzWith (1 : ℝ).toNNReal (id : H → H) := by
    rw [Real.toNNReal_one]; exact LipschitzWith.id
  have hzer_eq : zeroSet (opAdd (ofFun (id : H → H)) (ofFun (id : H → H))) = {0} := by
    ext z
    rw [mem_zeroSet_opAdd_ofFun_iff, mem_ofFun_iff]
    simp only [id_eq, Set.mem_singleton_iff]
    exact ⟨fun h ↦ smul_eq_zero.mp (show (2 : ℝ) • z = 0 by
        rw [two_smul]; exact add_eq_zero_iff_neg_eq.mpr h) |>.resolve_left two_ne_zero,
      fun hz ↦ by rw [hz, neg_zero]⟩
  have hlam : (1 / 4 : ℝ) ∈ Set.Ioo 0 (1 / (2 * (1 : ℝ))) := by rw [Set.mem_Ioo]; norm_num
  obtain ⟨xStar, ⟨hxStar_mem, hx_weak⟩, _⟩ :=
    hA.existsUnique_mem_zeroSet_and_tendsto_toWeakSpace_frbIter zero_lt_one hB_mono hB_lip
      (hzer_eq ▸ Set.singleton_nonempty (0 : H)) hlam x₀ 0
  rw [hzer_eq, Set.mem_singleton_iff] at hxStar_mem
  subst hxStar_mem
  exact ⟨x₀, hx₀, hA, hB_mono, hB_lip, hzer_eq, hlam, hx₀, hx_weak⟩

/-- Explicit sharpness witness on $\mathbb{R}$ separating `rfbIter` and `frbIter`: for maximally
monotone $A = \{0\}$ and monotone $B(x) = x^3$, `rfbIter A B 1 1 0 1 = -7` whereas
`frbIter A B 1 1 0 1 = -1`, showing that monotonicity of $B$ does not imply coincidence of RFB and
FRB without the reflection-linearity hypothesis of `rfbIter_eq_frbIter_affineMap`. -/
theorem rfbIter_ne_frbIter_cubic_witness :
    let A : ℝ → Set ℝ := ofFun 0
    let B : ℝ → ℝ := fun x ↦ x ^ 3
    IsMaximalMonotone A ∧ IsMonotoneOperator B ∧
      rfbIter A B 1 1 0 1 = -7 ∧
      frbIter A B 1 1 0 1 = -1 ∧
      rfbIter A B 1 1 0 1 ≠ frbIter A B 1 1 0 1 := by
  have hres : ∀ y : ℝ, resolvent (ofFun (0 : ℝ → ℝ)) 1 y = y := fun y ↦ by
    symm; rw [isMaximalMonotone_zero.eq_resolvent_iff_mem zero_lt_one]; simp
  have hB_mono : IsMonotoneOperator (fun x : ℝ ↦ x ^ 3) := by
    rw [isMonotoneOperator_iff]; intro x y; rw [Real.inner_apply]
    have hsq : 0 ≤ (x + y / 2) ^ 2 + 3 / 4 * y ^ 2 := by positivity
    nlinarith [sq_nonneg (x - y)]
  have hrfb : rfbIter (ofFun (0 : ℝ → ℝ)) (fun x : ℝ ↦ x ^ 3) 1 1 0 1 = -7 := by
    rw [rfbIter_one, hres]; norm_num
  have hfrb : frbIter (ofFun (0 : ℝ → ℝ)) (fun x : ℝ ↦ x ^ 3) 1 1 0 1 = -1 := by
    rw [frbIter_one, hres]; norm_num
  exact ⟨isMaximalMonotone_zero, hB_mono, hrfb, hfrb, by rw [hrfb, hfrb]; norm_num⟩

/-- Step-size sharpness witness on $\mathbb{R}$: for $A = \{0\}$ and $B = \mathrm{id}$ ($L = 1$,
$\mathrm{zer}(A + B) = \{0\}$), at step size $\lambda = 1 > \frac{1}{2L} = \frac{1}{2}$ the FRB
sequence from $(1, 0)$ satisfies $1 \le |x_k|$ for all $k$ and fails to converge to $0$. -/
theorem frbIter_not_tendsto_zero_stepsize_one_witness :
    let A : ℝ → Set ℝ := ofFun 0
    let B : ℝ → ℝ := id
    IsMaximalMonotone A ∧ IsMonotoneOperator B ∧ LipschitzWith (1 : ℝ).toNNReal B ∧
      zeroSet (opAdd A (ofFun B)) = {0} ∧
      (∀ k : ℕ, 1 ≤ |frbIter A B 1 1 0 k|) ∧
      ¬ Tendsto (frbIter A B 1 1 0) atTop (𝓝 0) := by
  have hres : ∀ y : ℝ, resolvent (ofFun (0 : ℝ → ℝ)) 1 y = y := fun y ↦ by
    symm; rw [isMaximalMonotone_zero.eq_resolvent_iff_mem zero_lt_one]; simp
  let x : ℕ → ℝ := frbIter (ofFun (0 : ℝ → ℝ)) id 1 1 0
  have hx0 : x 0 = 1 := rfl
  have hx1 : x 1 = -1 := by dsimp only [x]; rw [frbIter_one, hres]; norm_num
  have hx_rec : ∀ k : ℕ, x (k + 2) = -x (k + 1) + x k := fun k ↦ by
    dsimp only [x]; rw [frbIter_add_two, hres]; simp only [id_eq, smul_eq_mul]; ring
  have hsign : ∀ k : ℕ, 1 ≤ (-1 : ℝ) ^ k * x k ∧ 1 ≤ (-1 : ℝ) ^ (k + 1) * x (k + 1) := by
    intro k
    induction k with
    | zero => rw [hx0, hx1]; norm_num
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      have hstep : (-1 : ℝ) ^ (k + 2) * x (k + 2) =
          (-1 : ℝ) ^ (k + 1) * x (k + 1) + (-1 : ℝ) ^ k * x k := by
        rw [hx_rec k, pow_succ (-1 : ℝ) (k + 1), pow_succ (-1 : ℝ) k]; ring
      linarith [ih.1, ih.2]
  have habs : ∀ k : ℕ, 1 ≤ |x k| := fun k ↦ by
    have hk := (hsign k).1
    have heq : |(-1 : ℝ) ^ k * x k| = |x k| := by
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact hk.trans ((le_abs_self _).trans_eq heq)
  refine ⟨isMaximalMonotone_zero, isSetMonotone_ofFun_iff.mp isSetMonotone_ofFun_id,
    by rw [Real.toNNReal_one]; exact LipschitzWith.id, ?_, habs, fun hlim ↦ ?_⟩
  · ext z; simp
  · have habs_lim : Tendsto (fun k ↦ |x k|) atTop (𝓝 |(0 : ℝ)|) := hlim.abs
    rw [abs_zero] at habs_lim
    have hle : (1 : ℝ) ≤ 0 := ge_of_tendsto habs_lim (Eventually.of_forall habs)
    norm_num at hle

end Witnesses

end MonotoneOperator
