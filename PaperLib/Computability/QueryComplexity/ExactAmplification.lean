module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Tactic.Positivity

/-!
# Exact Single-Step Amplitude Amplification and Discrete QFT over $\mathbb{F}_p^n$

This module develops two general unitary primitives on finite-dimensional complex Euclidean spaces
under standard Lean axioms: generalized diagonal phase reflections and Brassard–Høyer–Mosca–Tapp
exact single-step amplitude amplification for success probability $a \ge 1 / 4$, together with the
standard bilinear dot product, orthogonal complements of linear subspaces, additive characters, and
the discrete Quantum Fourier Transform on `Fin n → ZMod p` and `ZMod p` for prime $p$.

## Main definitions

- `PaperLib.QuantumQuery.phaseReflection`: diagonal unitary phase reflection on
  `EuclideanSpace ℂ W` multiplying coordinates satisfying a decidable predicate `P` by
  $e^{i\varphi}$.
- `PaperLib.QuantumQuery.exactAmpOp`: single-step amplitude amplification unitary
  $A S_{w_0}(\varphi) A^{-1} S_{\mathrm{Good}}(\varphi) A$.
- `PaperLib.QuantumQuery.exactAmpAngle`: exact amplification phase angle
  $\varphi(a) = 2 \arcsin(1 / (2 \sqrt{a}))$.
- `PaperLib.QuantumQuery.zmodDot`, `PaperLib.QuantumQuery.zmodOrtho`: standard coordinatewise dot
  product and orthogonal complement $S^\perp$ on `Fin n → ZMod p`.
- `PaperLib.QuantumQuery.zmodChar`: canonical additive character
  $\chi_p(x) = \exp(2\pi i x / p)$ on `ZMod p`.
- `PaperLib.QuantumQuery.qftZMod`, `PaperLib.QuantumQuery.qftZModOne`: $n$-qudit and $1$-qudit
  discrete Quantum Fourier Transforms on `EuclideanSpace ℂ (Fin n → ZMod p)` and
  `EuclideanSpace ℂ (ZMod p)`.

## Main results

- `PaperLib.QuantumQuery.phaseReflection_apply`, `PaperLib.QuantumQuery.phaseReflection_symm`,
  `PaperLib.QuantumQuery.phaseReflection_zero`: coordinate formula, adjoint inversion, and
  zero-angle identity for generalized phase reflections.
- `PaperLib.QuantumQuery.exactAmpOp_bad_eq_zero`,
  `PaperLib.QuantumQuery.exactAmpOp_good_prob_eq_one`: Brassard–Høyer–Mosca–Tapp exact single-step
  amplitude amplification, annihilating every bad amplitude and raising the good measurement
  probability to $1$ whenever $a \ge 1 / 4$.
- `PaperLib.QuantumQuery.finrank_zmodOrtho`, `PaperLib.QuantumQuery.zmodOrtho_zmodOrtho`:
  dimension identity $\dim(S^\perp) = n - \dim(S)$ and involutivity $(S^\perp)^\perp = S$ over
  $\mathbb{F}_p^n$.
- `PaperLib.QuantumQuery.sum_zmodChar_eq`, `PaperLib.QuantumQuery.sum_zmodChar_dot_subspace`,
  `PaperLib.QuantumQuery.sum_zmodChar_dot_eq`, `PaperLib.QuantumQuery.sum_zmodChar_dot_delta`:
  character orthogonality on `ZMod p`, linear subspaces $S \le \mathbb{F}_p^n$, and the full space
  $\mathbb{F}_p^n$.
- `PaperLib.QuantumQuery.qftZMod_apply`, `PaperLib.QuantumQuery.qftZMod_symm_apply`,
  `PaperLib.QuantumQuery.qftZMod_symm_single_zero`, `PaperLib.QuantumQuery.qftZModOne_apply`,
  `PaperLib.QuantumQuery.qftZModOne_symm_apply`, `PaperLib.QuantumQuery.qftZModOne_single`,
  `PaperLib.QuantumQuery.qftZModOne_symm_phaseVec`: coordinate formulas, uniform-superposition
  preparation, and Fourier phase-state inversion for the discrete QFT.

## References

- G. Brassard, P. Høyer, M. Mosca, and A. Tapp, *Quantum Amplitude Amplification and Estimation*,
  Contemporary Mathematics **305** (2002), 53–74, doi:10.1090/conm/305/05215.
- M. A. Nielsen and I. L. Chuang, *Quantum Computation and Quantum Information* (10th Anniversary
  Edition), Cambridge University Press, 2010, ISBN 978-1-107-00217-3.
* Zekun Ye, Yunqi Huang, Lvzhou Li, Yuyi Wang, *Query complexity of generalized Simon's
  problem*, arXiv:1907.07367 (2019) (source licensed under CC BY 4.0).

## Tags

amplitude amplification, phase reflection, quantum Fourier transform, finite fields, characters
-/

public section

namespace PaperLib.QuantumQuery

/-! ### Generalized Phase Reflections and Exact Amplitude Amplification -/

section ExactAmplification

/-- Generalized diagonal phase reflection on `EuclideanSpace ℂ W`, multiplying each coordinate
`w` satisfying `P w` by `Complex.exp ((φ : ℂ) * Complex.I)` and leaving all other coordinates
unchanged. -/
noncomputable def phaseReflection {W : Type*} [Fintype W] (P : W → Prop) [DecidablePred P]
    (φ : ℝ) : EuclideanSpace ℂ W ≃ₗᵢ[ℂ] EuclideanSpace ℂ W := by
  have hexp_inv : Complex.exp (((-φ : ℝ) : ℂ) * Complex.I) * Complex.exp ((φ : ℂ) * Complex.I) =
      1 := by
    rw [← Complex.exp_add]
    have h : (((-φ : ℝ) : ℂ) * Complex.I) + ((φ : ℂ) * Complex.I) = 0 := by
      push_cast
      ring
    rw [h, Complex.exp_zero]
  have hexp_star : Complex.exp ((φ : ℂ) * Complex.I) *
      (starRingEnd ℂ) (Complex.exp ((φ : ℂ) * Complex.I)) = 1 := by
    rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_add]
    have h : ((φ : ℂ) * Complex.I) + ((φ : ℂ) * -Complex.I) = 0 := by ring
    rw [h, Complex.exp_zero]
  let diag (θ : ℝ) : EuclideanSpace ℂ W →ₗ[ℂ] EuclideanSpace ℂ W :=
    { toFun := fun v ↦ WithLp.toLp 2
        (fun w ↦ (if P w then Complex.exp ((θ : ℂ) * Complex.I) else 1) * v.ofLp w)
      map_add' := fun u v ↦ by
        ext w
        simp [mul_add]
      map_smul' := fun c v ↦ by
        ext w
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }
  have hleft : Function.LeftInverse (diag (-φ)) (diag φ) := fun v ↦ by
    ext w
    simp only [diag, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp]
    by_cases hw : P w
    · simp only [hw, ↓reduceIte, ← mul_assoc, hexp_inv, one_mul]
    · simp [hw]
  have hright : Function.RightInverse (diag (-φ)) (diag φ) := fun v ↦ by
    ext w
    simp only [diag, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp]
    by_cases hw : P w
    · simp only [hw, ↓reduceIte, ← mul_assoc]
      rw [mul_comm (Complex.exp ((φ : ℂ) * Complex.I)), hexp_inv, one_mul]
    · simp [hw]
  refine LinearEquiv.isometryOfInner (LinearEquiv.mk (diag φ) (diag (-φ)) hleft hright)
    fun u v ↦ ?_
  simp only [LinearEquiv.coe_mk, diag, LinearMap.coe_mk, AddHom.coe_mk, PiLp.inner_apply,
    RCLike.inner_apply]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  by_cases hw : P w
  · simp only [hw, ↓reduceIte, map_mul]
    calc (Complex.exp ((φ : ℂ) * Complex.I) * v.ofLp w) *
            ((starRingEnd ℂ) (Complex.exp ((φ : ℂ) * Complex.I)) * (starRingEnd ℂ) (u.ofLp w))
        = (Complex.exp ((φ : ℂ) * Complex.I) *
            (starRingEnd ℂ) (Complex.exp ((φ : ℂ) * Complex.I))) *
            (v.ofLp w * (starRingEnd ℂ) (u.ofLp w)) := by ring
      _ = v.ofLp w * (starRingEnd ℂ) (u.ofLp w) := by rw [hexp_star, one_mul]
  · simp [hw]

/-- Coordinate formula for the generalized diagonal phase reflection `phaseReflection P φ`. -/
theorem phaseReflection_apply {W : Type*} [Fintype W] (P : W → Prop) [DecidablePred P]
    (φ : ℝ) (v : EuclideanSpace ℂ W) (w : W) :
    (phaseReflection P φ v).ofLp w =
      (if P w then Complex.exp ((φ : ℂ) * Complex.I) else 1) * v.ofLp w := by
  rfl

/-- The inverse of a generalized diagonal phase reflection negates its phase angle. -/
@[simp, grind =]
theorem phaseReflection_symm {W : Type*} [Fintype W] (P : W → Prop) [DecidablePred P] (φ : ℝ) :
    (phaseReflection P φ).symm = phaseReflection P (-φ) := by
  ext v w
  rfl

/-- A generalized diagonal phase reflection with angle `0` is the identity operator. -/
@[simp, grind =]
theorem phaseReflection_zero {W : Type*} [Fintype W] (P : W → Prop) [DecidablePred P] :
    phaseReflection P 0 = LinearIsometryEquiv.refl ℂ (EuclideanSpace ℂ W) := by
  ext v w
  simp [phaseReflection_apply]

/-- Single-step generalized amplitude amplification operator
$A S_{w_0}(\varphi) A^{-1} S_{\mathrm{Good}}(\varphi) A$ on `EuclideanSpace ℂ W`. -/
noncomputable def exactAmpOp {W : Type*} [Fintype W] [DecidableEq W]
    (A : EuclideanSpace ℂ W ≃ₗᵢ[ℂ] EuclideanSpace ℂ W) (w₀ : W)
    (Good : W → Prop) [DecidablePred Good] (φ : ℝ) :
    EuclideanSpace ℂ W ≃ₗᵢ[ℂ] EuclideanSpace ℂ W :=
  A.trans ((phaseReflection Good φ).trans
    (A.symm.trans ((phaseReflection (· = w₀) φ).trans A)))

/-- Action of the single-step amplitude amplification operator `exactAmpOp` on a state vector. -/
theorem exactAmpOp_apply {W : Type*} [Fintype W] [DecidableEq W]
    (A : EuclideanSpace ℂ W ≃ₗᵢ[ℂ] EuclideanSpace ℂ W) (w₀ : W)
    (Good : W → Prop) [DecidablePred Good] (φ : ℝ) (v : EuclideanSpace ℂ W) :
    exactAmpOp A w₀ Good φ v =
      A (phaseReflection (· = w₀) φ (A.symm (phaseReflection Good φ (A v)))) := by
  rfl

/-- Brassard–Høyer–Mosca–Tapp exact single-step amplification phase angle
$\varphi(a) = 2 \arcsin(1 / (2 \sqrt{a}))$. -/
@[expose] noncomputable def exactAmpAngle (a : ℝ) : ℝ :=
  2 * Real.arcsin (1 / (2 * Real.sqrt a))

/-- For any `a ≥ 1 / 4`, the half-angle `exactAmpAngle a / 2` satisfies
`Real.sin (exactAmpAngle a / 2) = 1 / (2 * Real.sqrt a)`. -/
theorem sin_exactAmpAngle_div_two {a : ℝ} (ha : (1 / 4 : ℝ) ≤ a) :
    Real.sin (exactAmpAngle a / 2) = 1 / (2 * Real.sqrt a) := by
  have hsqrt_ge : (1 / 2 : ℝ) ≤ Real.sqrt a := by
    have h14 : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
      rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [← h14]
    exact Real.sqrt_le_sqrt ha
  have h2sqrt_pos : 0 < 2 * Real.sqrt a := by linarith
  have harg_pos : 0 < 1 / (2 * Real.sqrt a) := by positivity
  have harg_le : 1 / (2 * Real.sqrt a) ≤ 1 := by
    rw [div_le_one h2sqrt_pos]
    linarith
  have hhalf : exactAmpAngle a / 2 = Real.arcsin (1 / (2 * Real.sqrt a)) := by
    dsimp only [exactAmpAngle]
    ring
  rw [hhalf]
  exact Real.sin_arcsin (by linarith) harg_le

private lemma inner_single_one_left {W : Type*} [Fintype W] [DecidableEq W] (w₀ : W)
    (u : EuclideanSpace ℂ W) :
    inner ℂ (EuclideanSpace.single w₀ 1) u = u.ofLp w₀ := by
  simp [PiLp.inner_apply, RCLike.inner_apply, EuclideanSpace.single]

private lemma sum_norm_sq_apply_single {W : Type*} [Fintype W] [DecidableEq W]
    (U : EuclideanSpace ℂ W ≃ₗᵢ[ℂ] EuclideanSpace ℂ W) (w₀ : W) :
    ∑ u : W, ‖(U (EuclideanSpace.single w₀ 1)).ofLp u‖ ^ 2 = 1 := by
  have hsq := EuclideanSpace.norm_sq_eq (U (EuclideanSpace.single w₀ 1))
  have h1 : ‖U (EuclideanSpace.single w₀ 1)‖ = 1 := by
    rw [LinearIsometryEquiv.norm_map]
    simp [EuclideanSpace.single, PiLp.norm_single]
  rw [h1, one_pow] at hsq
  exact hsq.symm

private lemma phaseReflection_singleton_eq {W : Type*} [Fintype W] [DecidableEq W]
    (w₀ : W) (φ : ℝ) (u : EuclideanSpace ℂ W) :
    phaseReflection (· = w₀) φ u =
      u + ((Complex.exp ((φ : ℂ) * Complex.I) - 1) *
        inner ℂ (EuclideanSpace.single w₀ 1) u) • EuclideanSpace.single w₀ 1 := by
  rw [inner_single_one_left]
  ext w
  simp only [phaseReflection_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    EuclideanSpace.single, PiLp.ofLp_single, Pi.single_apply]
  by_cases hw : w = w₀
  · subst hw
    simp only [↓reduceIte, mul_one]
    ring
  · simp [hw]

private lemma exactAmpOp_bad_coeff {W : Type*} [Fintype W] [DecidableEq W]
    (A : EuclideanSpace ℂ W ≃ₗᵢ[ℂ] EuclideanSpace ℂ W) (w₀ : W)
    (Good : W → Prop) [DecidablePred Good] (φ : ℝ) {w : W} (hw : ¬ Good w) :
    ((exactAmpOp A w₀ Good φ) (EuclideanSpace.single w₀ 1)).ofLp w =
      (Complex.exp ((φ : ℂ) * Complex.I) +
        ((∑ u ∈ Finset.univ.filter Good, ‖(A (EuclideanSpace.single w₀ 1)).ofLp u‖ ^ 2 : ℝ) : ℂ) *
          (Complex.exp ((φ : ℂ) * Complex.I) - 1) ^ 2) *
        (A (EuclideanSpace.single w₀ 1)).ofLp w := by
  set ψ : EuclideanSpace ℂ W := A (EuclideanSpace.single w₀ 1)
  set v : EuclideanSpace ℂ W := phaseReflection Good φ ψ
  set c : ℂ := Complex.exp ((φ : ℂ) * Complex.I)
  set a : ℝ := ∑ u ∈ Finset.univ.filter Good, ‖ψ.ofLp u‖ ^ 2
  have hnorm_ψ : ∑ u : W, ‖ψ.ofLp u‖ ^ 2 = 1 := sum_norm_sq_apply_single A w₀
  have hbad_sum : ∑ u ∈ Finset.univ.filter (fun u ↦ ¬ Good u), ‖ψ.ofLp u‖ ^ 2 = 1 - a := by
    have hsplit := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset W))
      (p := Good) (f := fun u ↦ ‖ψ.ofLp u‖ ^ 2)
    rw [hnorm_ψ] at hsplit
    linarith
  have hinner_ψv : inner ℂ ψ v = (a : ℂ) * c + (1 - (a : ℂ)) := by
    rw [PiLp.inner_apply]
    have hterm : ∀ u : W,
        inner ℂ (ψ.ofLp u) (v.ofLp u) =
          (if Good u then c else 1) * ((‖ψ.ofLp u‖ ^ 2 : ℝ) : ℂ) := fun u ↦ by
      rw [RCLike.inner_apply, show v = phaseReflection Good φ ψ from rfl, phaseReflection_apply]
      have hmul : ψ.ofLp u * (starRingEnd ℂ) (ψ.ofLp u) = ((‖ψ.ofLp u‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.conj_mul']
        norm_cast
      calc ((if Good u then c else 1) * ψ.ofLp u) * (starRingEnd ℂ) (ψ.ofLp u)
          = (if Good u then c else 1) * (ψ.ofLp u * (starRingEnd ℂ) (ψ.ofLp u)) := by ring
        _ = (if Good u then c else 1) * ((‖ψ.ofLp u‖ ^ 2 : ℝ) : ℂ) := by rw [hmul]
    simp_rw [hterm]
    rw [← Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset W)) (p := Good)]
    have hgood : ∑ u ∈ Finset.univ.filter Good,
        (if Good u then c else 1) * ((‖ψ.ofLp u‖ ^ 2 : ℝ) : ℂ) = (a : ℂ) * c := by
      have hcongr : ∑ u ∈ Finset.univ.filter Good,
          (if Good u then c else 1) * ((‖ψ.ofLp u‖ ^ 2 : ℝ) : ℂ) =
          ∑ u ∈ Finset.univ.filter Good, c * ((‖ψ.ofLp u‖ ^ 2 : ℝ) : ℂ) :=
        Finset.sum_congr rfl fun u hu ↦ by simp [(Finset.mem_filter.mp hu).2]
      rw [hcongr, ← Finset.mul_sum]
      simp [a, mul_comm]
    have hbad : ∑ u ∈ Finset.univ.filter (fun u ↦ ¬ Good u),
        (if Good u then c else 1) * ((‖ψ.ofLp u‖ ^ 2 : ℝ) : ℂ) = 1 - (a : ℂ) := by
      have hcongr : ∑ u ∈ Finset.univ.filter (fun u ↦ ¬ Good u),
          (if Good u then c else 1) * ((‖ψ.ofLp u‖ ^ 2 : ℝ) : ℂ) =
          ∑ u ∈ Finset.univ.filter (fun u ↦ ¬ Good u), ((‖ψ.ofLp u‖ ^ 2 : ℝ) : ℂ) :=
        Finset.sum_congr rfl fun u hu ↦ by simp [(Finset.mem_filter.mp hu).2]
      rw [hcongr, ← Complex.ofReal_sum, hbad_sum]
      push_cast
      rfl
    rw [hgood, hbad]
  have hstep : A (phaseReflection (· = w₀) φ (A.symm v)) =
      v + ((c - 1) * inner ℂ ψ v) • ψ := by
    rw [phaseReflection_singleton_eq, map_add, map_smul, LinearIsometryEquiv.apply_symm_apply]
    have hinner_eq : inner ℂ (EuclideanSpace.single w₀ 1) (A.symm v) = inner ℂ ψ v := by
      calc inner ℂ (EuclideanSpace.single w₀ 1) (A.symm v)
          = inner ℂ (A (EuclideanSpace.single w₀ 1)) (A (A.symm v)) := (A.inner_map_map _ _).symm
        _ = inner ℂ ψ v := by rw [LinearIsometryEquiv.apply_symm_apply]
    rw [hinner_eq]
  rw [exactAmpOp_apply, show A (EuclideanSpace.single w₀ 1) = ψ from rfl,
    show phaseReflection Good φ ψ = v from rfl, hstep, hinner_ψv]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hvw : v.ofLp w = ψ.ofLp w := by
    rw [show v = phaseReflection Good φ ψ from rfl, phaseReflection_apply]
    simp [hw]
  rw [hvw]
  ring

private lemma exactAmp_phase_poly_eq_zero {a : ℝ} (ha : (1 / 4 : ℝ) ≤ a) :
    let c : ℂ := Complex.exp ((exactAmpAngle a : ℂ) * Complex.I)
    c + (a : ℂ) * (c - 1) ^ 2 = 0 := by
  intro c
  have ha_pos : 0 < a := by linarith
  set θ : ℝ := exactAmpAngle a / 2
  have hsinθ : Real.sin θ = 1 / (2 * Real.sqrt a) := sin_exactAmpAngle_div_two ha
  have h4asin : 4 * a * Real.sin θ ^ 2 = 1 := by
    rw [hsinθ, div_pow, one_pow, mul_pow, Real.sq_sqrt (le_of_lt ha_pos)]
    field_simp [ne_of_gt ha_pos]
    ring
  set z : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  set w : ℂ := Complex.exp (-((θ : ℂ) * Complex.I))
  have hzw : z * w = 1 := by
    dsimp only [z, w]
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hcz : c = z * z := by
    dsimp only [c, z, θ]
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hzsub : z - w = 2 * (Real.sin θ : ℂ) * Complex.I := by
    dsimp only [z, w]
    rw [show -((θ : ℂ) * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]
    push_cast
    ring
  have hfactor : c + (a : ℂ) * (c - 1) ^ 2 =
      z * z * (1 + (a : ℂ) * (z - w) ^ 2) := by
    have hc1 : c - 1 = z * (z - w) := by
      rw [hcz, ← hzw]
      ring
    rw [hc1, hcz]
    ring
  rw [hfactor, hzsub]
  have hvanish : 1 + (a : ℂ) * (2 * (Real.sin θ : ℂ) * Complex.I) ^ 2 = 0 := by
    have h4c : 4 * (a : ℂ) * (Real.sin θ : ℂ) ^ 2 = 1 := by
      exact_mod_cast h4asin
    calc 1 + (a : ℂ) * (2 * (Real.sin θ : ℂ) * Complex.I) ^ 2
        = 1 + 4 * (a : ℂ) * (Real.sin θ : ℂ) ^ 2 * Complex.I ^ 2 := by ring
      _ = 1 - 4 * (a : ℂ) * (Real.sin θ : ℂ) ^ 2 := by rw [Complex.I_sq]; ring
      _ = 0 := by rw [h4c, sub_self]
  rw [hvanish, mul_zero]

/-- Brassard–Høyer–Mosca–Tapp exact single-step amplitude amplification: if the initial good
probability $a = \sum_{w \in \mathrm{Good}} |\langle w | A | w_0 \rangle|^2$ satisfies $a \ge 1/4$,
then applying `exactAmpOp A w₀ Good (exactAmpAngle a)` to $|w_0\rangle$ annihilates every bad
amplitude. -/
theorem exactAmpOp_bad_eq_zero {W : Type*} [Fintype W] [DecidableEq W]
    (A : EuclideanSpace ℂ W ≃ₗᵢ[ℂ] EuclideanSpace ℂ W) (w₀ : W)
    (Good : W → Prop) [DecidablePred Good]
    (ha : (1 / 4 : ℝ) ≤
      ∑ u ∈ Finset.univ.filter Good, ‖(A (EuclideanSpace.single w₀ 1)).ofLp u‖ ^ 2)
    {w : W} (hw : ¬ Good w) :
    ((exactAmpOp A w₀ Good
        (exactAmpAngle
          (∑ u ∈ Finset.univ.filter Good, ‖(A (EuclideanSpace.single w₀ 1)).ofLp u‖ ^ 2)))
      (EuclideanSpace.single w₀ 1)).ofLp w = 0 := by
  rw [exactAmpOp_bad_coeff A w₀ Good _ hw, exactAmp_phase_poly_eq_zero ha, zero_mul]

/-- Exact single-step amplitude amplification boosts any good probability $a \ge 1/4$ to
measurement probability $1$ on `Good`. -/
theorem exactAmpOp_good_prob_eq_one {W : Type*} [Fintype W] [DecidableEq W]
    (A : EuclideanSpace ℂ W ≃ₗᵢ[ℂ] EuclideanSpace ℂ W) (w₀ : W)
    (Good : W → Prop) [DecidablePred Good]
    (ha : (1 / 4 : ℝ) ≤
      ∑ u ∈ Finset.univ.filter Good, ‖(A (EuclideanSpace.single w₀ 1)).ofLp u‖ ^ 2) :
    ∑ w ∈ Finset.univ.filter Good,
      ‖((exactAmpOp A w₀ Good
          (exactAmpAngle
            (∑ u ∈ Finset.univ.filter Good, ‖(A (EuclideanSpace.single w₀ 1)).ofLp u‖ ^ 2)))
        (EuclideanSpace.single w₀ 1)).ofLp w‖ ^ 2 = 1 := by
  set φ : ℝ :=
    exactAmpAngle (∑ u ∈ Finset.univ.filter Good, ‖(A (EuclideanSpace.single w₀ 1)).ofLp u‖ ^ 2)
  set ψ' : EuclideanSpace ℂ W := exactAmpOp A w₀ Good φ (EuclideanSpace.single w₀ 1)
  have htot : ∑ w : W, ‖ψ'.ofLp w‖ ^ 2 = 1 :=
    sum_norm_sq_apply_single (exactAmpOp A w₀ Good φ) w₀
  have hsplit := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset W))
    (p := Good) (f := fun w ↦ ‖ψ'.ofLp w‖ ^ 2)
  have hbad : ∑ w ∈ Finset.univ.filter (fun w ↦ ¬ Good w), ‖ψ'.ofLp w‖ ^ 2 = 0 :=
    Finset.sum_eq_zero fun w hw ↦ by
      rw [show ψ'.ofLp w = 0 from exactAmpOp_bad_eq_zero A w₀ Good ha (Finset.mem_filter.mp hw).2]
      simp
  rw [htot, hbad, add_zero] at hsplit
  exact hsplit

/- Concrete evaluation check: at initial good probability `a = 1 / 2`, the exact amplification
phase angle equals `Real.pi / 2`. -/
example : exactAmpAngle (1 / 2) = Real.pi / 2 := by
  dsimp only [exactAmpAngle]
  have harg : 1 / (2 * Real.sqrt (1 / 2 : ℝ)) = Real.sqrt 2 / 2 := by
    have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hsq : Real.sqrt (1 / 2 : ℝ) = (Real.sqrt 2)⁻¹ := by
      rw [one_div, Real.sqrt_inv]
    rw [hsq, one_div, mul_inv, inv_inv]
    field_simp [ne_of_gt hsqrt2_pos]
  have harcsin : Real.arcsin (Real.sqrt 2 / 2) = Real.pi / 4 := by
    rw [← Real.sin_pi_div_four, Real.arcsin_sin (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos])]
  rw [harg, harcsin]
  ring

end ExactAmplification

/-! ### Dot Product and Orthogonal Complements over `Fin n → ZMod p` -/

section ZModOrthogonality

/-- Standard coordinatewise dot product $\sum_{i=0}^{n-1} g_i h_i$ on `Fin n → ZMod p`. -/
@[expose] def zmodDot {p n : ℕ} (g h : Fin n → ZMod p) : ZMod p :=
  ∑ i : Fin n, g i * h i

/-- Symmetry of the standard dot product on `Fin n → ZMod p`. -/
theorem zmodDot_comm {p n : ℕ} (g h : Fin n → ZMod p) :
    zmodDot g h = zmodDot h g :=
  Finset.sum_congr rfl fun i _ ↦ mul_comm (g i) (h i)

/-- The standard dot product vanishes when its left argument is zero. -/
@[simp, grind =]
theorem zmodDot_zero_left {p n : ℕ} (h : Fin n → ZMod p) :
    zmodDot (0 : Fin n → ZMod p) h = 0 := by
  simp [zmodDot]

/-- The standard dot product vanishes when its right argument is zero. -/
@[simp, grind =]
theorem zmodDot_zero_right {p n : ℕ} (g : Fin n → ZMod p) :
    zmodDot g (0 : Fin n → ZMod p) = 0 := by
  simp [zmodDot]

/-- Additivity of `zmodDot` in its left argument. -/
@[simp, grind =]
theorem zmodDot_add_left {p n : ℕ} (g₁ g₂ h : Fin n → ZMod p) :
    zmodDot (g₁ + g₂) h = zmodDot g₁ h + zmodDot g₂ h := by
  simp [zmodDot, add_mul, Finset.sum_add_distrib]

/-- Additivity of `zmodDot` in its right argument. -/
@[simp, grind =]
theorem zmodDot_add_right {p n : ℕ} (g h₁ h₂ : Fin n → ZMod p) :
    zmodDot g (h₁ + h₂) = zmodDot g h₁ + zmodDot g h₂ := by
  simp [zmodDot, mul_add, Finset.sum_add_distrib]

/-- Scalar homogeneity of `zmodDot` in its left argument. -/
@[simp, grind =]
theorem zmodDot_smul_left {p n : ℕ} (c : ZMod p) (g h : Fin n → ZMod p) :
    zmodDot (c • g) h = c * zmodDot g h := by
  simp [zmodDot, Finset.mul_sum, mul_assoc]

/-- Scalar homogeneity of `zmodDot` in its right argument. -/
@[simp, grind =]
theorem zmodDot_smul_right {p n : ℕ} (c : ZMod p) (g h : Fin n → ZMod p) :
    zmodDot g (c • h) = c * zmodDot g h := by
  rw [zmodDot_comm, zmodDot_smul_left, zmodDot_comm]

/-- Negation property of `zmodDot` in its left argument. -/
@[simp, grind =]
theorem zmodDot_neg_left {p n : ℕ} (g h : Fin n → ZMod p) :
    zmodDot (-g) h = -zmodDot g h := by
  simp [zmodDot]

/-- Negation property of `zmodDot` in its right argument. -/
@[simp, grind =]
theorem zmodDot_neg_right {p n : ℕ} (g h : Fin n → ZMod p) :
    zmodDot g (-h) = -zmodDot g h := by
  simp [zmodDot]

/-- Orthogonal complement $S^\perp = \{g \in (\mathrm{Fin}\, n \to \mathbb{Z}/p\mathbb{Z}) \mid
\forall h \in S,\ g \cdot h = 0\}$ of a submodule `S`. -/
@[expose] def zmodOrtho {p n : ℕ} (S : Submodule (ZMod p) (Fin n → ZMod p)) :
    Submodule (ZMod p) (Fin n → ZMod p) where
  carrier := {g | ∀ h ∈ S, zmodDot g h = 0}
  add_mem' := fun ha hb h hh ↦ by
    rw [zmodDot_add_left, ha h hh, hb h hh, add_zero]
  zero_mem' := fun h _ ↦ zmodDot_zero_left h
  smul_mem' := fun c _ ha h hh ↦ by
    rw [zmodDot_smul_left, ha h hh, mul_zero]

/-- Membership characterization for the orthogonal complement `zmodOrtho S`. -/
theorem mem_zmodOrtho_iff {p n : ℕ} (S : Submodule (ZMod p) (Fin n → ZMod p))
    (g : Fin n → ZMod p) :
    g ∈ zmodOrtho S ↔ ∀ h ∈ S, zmodDot g h = 0 :=
  Iff.rfl

private def zmodDotDualEquiv (p n : ℕ) :
    (Fin n → ZMod p) ≃ₗ[ZMod p] Module.Dual (ZMod p) (Fin n → ZMod p) where
  toFun g :=
    { toFun := fun h ↦ zmodDot g h
      map_add' := fun h₁ h₂ ↦ zmodDot_add_right g h₁ h₂
      map_smul' := fun c h ↦ by simp [zmodDot_smul_right] }
  map_add' g₁ g₂ := LinearMap.ext fun h ↦ zmodDot_add_left g₁ g₂ h
  map_smul' c g := LinearMap.ext fun h ↦ by simp [zmodDot_smul_left]
  invFun f i := f (Pi.single i 1)
  left_inv g := by
    ext i
    simp [zmodDot, Pi.single_apply]
  right_inv f := LinearMap.ext fun h ↦ by
    have hh : h = ∑ i : Fin n, h i • Pi.single i (1 : ZMod p) := by
      ext j
      simp [Pi.single_apply]
    conv_rhs => rw [hh]
    simp only [LinearMap.coe_mk, AddHom.coe_mk, zmodDot, map_sum, map_smul, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- Dimension identity $\dim_{\mathbb{F}_p}(S^\perp) = n - \dim_{\mathbb{F}_p}(S)$ for any linear
subspace $S \le \mathbb{F}_p^n$ with prime $p$. -/
theorem finrank_zmodOrtho {p n : ℕ} [Fact p.Prime] (S : Submodule (ZMod p) (Fin n → ZMod p)) :
    Module.finrank (ZMod p) (zmodOrtho S) = n - Module.finrank (ZMod p) S := by
  let φ : (Fin n → ZMod p) →ₗ[ZMod p] Module.Dual (ZMod p) S :=
    S.subtype.dualMap.comp (zmodDotDualEquiv p n).toLinearMap
  have hker : LinearMap.ker φ = zmodOrtho S := by
    ext g
    simp only [LinearMap.mem_ker, mem_zmodOrtho_iff, φ, LinearMap.comp_apply,
      LinearMap.dualMap_apply, zmodDotDualEquiv, LinearMap.coe_mk, AddHom.coe_mk,
      Submodule.subtype_apply, LinearMap.ext_iff, LinearMap.zero_apply, Subtype.forall]
  have hsurj : Function.Surjective φ := by
    obtain ⟨π, hπ⟩ := LinearMap.exists_leftInverse_of_injective S.subtype S.ker_subtype
    intro ℓ
    refine ⟨(zmodDotDualEquiv p n).symm (ℓ.comp π), ?_⟩
    ext s
    have hs : π s.val = s := DFunLike.congr_fun hπ s
    simp [φ, hs]
  have hrange : LinearMap.range φ = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have hrn := LinearMap.finrank_range_add_finrank_ker φ
  rw [hker, hrange, finrank_top, Subspace.dual_finrank_eq, Module.finrank_fin_fun] at hrn
  omega

/-- Double orthogonal complement identity $(S^\perp)^\perp = S$ for any linear subspace
$S \le \mathbb{F}_p^n$ with prime $p$. -/
@[simp, grind =]
theorem zmodOrtho_zmodOrtho {p n : ℕ} [Fact p.Prime] (S : Submodule (ZMod p) (Fin n → ZMod p)) :
    zmodOrtho (zmodOrtho S) = S := by
  have hle : S ≤ zmodOrtho (zmodOrtho S) := fun h hh g hg ↦ by
    rw [zmodDot_comm]
    exact hg h hh
  have hfin_le : Module.finrank (ZMod p) S ≤ n := by
    simpa [Module.finrank_fin_fun] using Submodule.finrank_le S
  have hfin : Module.finrank (ZMod p) S = Module.finrank (ZMod p) (zmodOrtho (zmodOrtho S)) := by
    rw [finrank_zmodOrtho, finrank_zmodOrtho]
    omega
  exact (Submodule.eq_of_le_of_finrank_eq hle hfin).symm

end ZModOrthogonality

/-! ### Additive Characters and Discrete QFT over `Fin n → ZMod p` and `ZMod p` -/

section ZModQFT

/-- Canonical additive character $\chi_p(x) = \exp(2 \pi i x / p)$ on `ZMod p`. -/
@[expose] noncomputable def zmodChar (p : ℕ) (x : ZMod p) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (x.val : ℂ) / (p : ℂ))

/-- Evaluation of the canonical additive character `zmodChar p` at `0`. -/
@[simp, grind =]
theorem zmodChar_zero (p : ℕ) : zmodChar p 0 = 1 := by
  simp [zmodChar]

/-- Every value of the canonical additive character `zmodChar p` lies on the unit circle. -/
@[simp, grind =]
theorem norm_zmodChar {p : ℕ} (x : ZMod p) : ‖zmodChar p x‖ = 1 := by
  dsimp only [zmodChar]
  have h : 2 * Real.pi * Complex.I * (x.val : ℂ) / (p : ℂ) =
      (((2 * Real.pi * (x.val : ℝ) / (p : ℝ)) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

/-- Multiplicativity of the canonical additive character `zmodChar p` for `p ≠ 0`. -/
theorem zmodChar_add {p : ℕ} [NeZero p] (x y : ZMod p) :
    zmodChar p (x + y) = zmodChar p x * zmodChar p y := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  dsimp only [zmodChar]
  rw [← Complex.exp_add, ZMod.val_add]
  let q : ℕ := (x.val + y.val) / p
  have hdiv : (x.val + y.val) % p + p * q = x.val + y.val := Nat.mod_add_div (x.val + y.val) p
  have hdivC :
      (((x.val + y.val) % p : ℕ) : ℂ) = (x.val : ℂ) + (y.val : ℂ) - (p : ℂ) * (q : ℂ) := by
    have hC : (((x.val + y.val) % p : ℕ) : ℂ) + (p : ℂ) * (q : ℂ) =
        (x.val : ℂ) + (y.val : ℂ) := by
      exact_mod_cast hdiv
    linear_combination hC
  have harg :
      2 * Real.pi * Complex.I * (((x.val + y.val) % p : ℕ) : ℂ) / (p : ℂ) =
        (2 * Real.pi * Complex.I * (x.val : ℂ) / (p : ℂ) +
          2 * Real.pi * Complex.I * (y.val : ℂ) / (p : ℂ)) +
        ((-(q : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [hdivC]
    push_cast
    field_simp [hp0]
    ring
  rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Inversion property `zmodChar p (-x) = (zmodChar p x)⁻¹` for `p ≠ 0`. -/
theorem zmodChar_neg {p : ℕ} [NeZero p] (x : ZMod p) :
    zmodChar p (-x) = (zmodChar p x)⁻¹ := by
  have h := zmodChar_add (-x) x
  rw [neg_add_cancel, zmodChar_zero] at h
  exact eq_inv_of_mul_eq_one_left h.symm

/-- Complex conjugation of `zmodChar p x` negates its argument in `ZMod p`. -/
@[simp, grind =]
theorem star_zmodChar {p : ℕ} [NeZero p] (x : ZMod p) :
    star (zmodChar p x) = zmodChar p (-x) := by
  have h1 : star (zmodChar p x) * zmodChar p x = 1 := by
    rw [Complex.star_def, Complex.conj_mul', norm_zmodChar, Complex.ofReal_one, one_pow]
  have h2 : zmodChar p (-x) * zmodChar p x = 1 := by
    rw [← zmodChar_add, neg_add_cancel, zmodChar_zero]
  exact mul_right_cancel₀ (Complex.exp_ne_zero _) (h1.trans h2.symm)

private lemma zmodChar_ne_one_of_ne_zero {p : ℕ} [NeZero p] {a : ZMod p} (ha : a ≠ 0) :
    zmodChar p a ≠ 1 := by
  intro h1
  rw [zmodChar, Complex.exp_eq_one_iff] at h1
  obtain ⟨k, hk⟩ := h1
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (NeZero.pos p)
  have hpi_ne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hEq : (a.val : ℂ) / (p : ℂ) = (k : ℂ) := by
    have hmul : 2 * Real.pi * Complex.I * ((a.val : ℂ) / (p : ℂ)) =
        2 * Real.pi * Complex.I * (k : ℂ) := by
      calc 2 * Real.pi * Complex.I * ((a.val : ℂ) / (p : ℂ))
          = 2 * Real.pi * Complex.I * (a.val : ℂ) / (p : ℂ) := by ring
        _ = (k : ℂ) * (2 * Real.pi * Complex.I) := hk
        _ = 2 * Real.pi * Complex.I * (k : ℂ) := by ring
    exact mul_left_cancel₀ hpi_ne hmul
  have hreal : (a.val : ℝ) / (p : ℝ) = (k : ℝ) := by
    have hre := congrArg Complex.re hEq
    have hL : ((a.val : ℂ) / (p : ℂ)).re = (a.val : ℝ) / (p : ℝ) := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_div,
        Complex.ofReal_re]
    have hR : (k : ℂ).re = (k : ℝ) := by
      rw [← Complex.ofReal_intCast, Complex.ofReal_re]
    linarith
  have hav_pos : 0 < a.val := Nat.pos_of_ne_zero (fun h0 ↦ ha ((ZMod.val_eq_zero a).mp h0))
  have hav_lt : a.val < p := ZMod.val_lt a
  have h0lt : (0 : ℝ) < (k : ℝ) := by
    rw [← hreal]
    exact div_pos (Nat.cast_pos.mpr hav_pos) hp_pos
  have hlt1 : (k : ℝ) < 1 := by
    rw [← hreal, div_lt_one hp_pos]
    exact_mod_cast hav_lt
  have hk0 : (0 : ℤ) < k := by exact_mod_cast h0lt
  have hk1 : k < 1 := by exact_mod_cast hlt1
  omega

private lemma sum_zmodChar_eq_zero_of_shift {p : ℕ} [NeZero p] {G : Type*} [AddGroup G] [Fintype G]
    (f : G → ZMod p) (x₀ : G) {c : ZMod p} (hc : c ≠ 0)
    (hshift : ∀ x : G, f (x + x₀) = f x + c) :
    ∑ x : G, zmodChar p (f x) = 0 := by
  have hmul : zmodChar p c * ∑ x : G, zmodChar p (f x) = ∑ x : G, zmodChar p (f x) := by
    rw [Finset.mul_sum]
    calc ∑ x : G, zmodChar p c * zmodChar p (f x)
        = ∑ x : G, zmodChar p (f (x + x₀)) := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [hshift, zmodChar_add, mul_comm]
      _ = ∑ x : G, zmodChar p (f x) :=
          Equiv.sum_comp (Equiv.addRight x₀) (fun x ↦ zmodChar p (f x))
  have hzero : (zmodChar p c - 1) * ∑ x : G, zmodChar p (f x) = 0 := by
    linear_combination hmul
  exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr (zmodChar_ne_one_of_ne_zero hc))

/-- Character orthogonality on `ZMod p` for prime `p`. -/
theorem sum_zmodChar_eq {p : ℕ} [Fact p.Prime] (a : ZMod p) :
    ∑ x : ZMod p, zmodChar p (a * x) = if a = 0 then (p : ℂ) else 0 := by
  by_cases ha : a = 0
  · subst ha
    simp [ZMod.card]
  · simp only [ha, ↓reduceIte]
    exact sum_zmodChar_eq_zero_of_shift (fun x : ZMod p ↦ a * x) 1 ha fun x ↦ by
      rw [mul_add, mul_one]

/-- Character orthogonality over any linear subspace `S ≤ (Fin n → ZMod p)` with prime `p`. -/
theorem sum_zmodChar_dot_subspace {p n : ℕ} [Fact p.Prime]
    (S : Submodule (ZMod p) (Fin n → ZMod p)) [Fintype S]
    (h : Fin n → ZMod p) [Decidable (h ∈ zmodOrtho S)] :
    ∑ s : S, zmodChar p (zmodDot h s.val) =
      if h ∈ zmodOrtho S then (Fintype.card S : ℂ) else 0 := by
  by_cases hh : h ∈ zmodOrtho S
  · simp only [hh, ↓reduceIte]
    have h1 : ∀ s : S, zmodChar p (zmodDot h s.val) = 1 := fun s ↦ by
      rw [hh s.val s.property, zmodChar_zero]
    simp [h1]
  · simp only [hh, ↓reduceIte]
    rw [mem_zmodOrtho_iff] at hh
    push Not at hh
    obtain ⟨s₀, hs₀, hdot⟩ := hh
    exact sum_zmodChar_eq_zero_of_shift (fun s : S ↦ zmodDot h s.val) ⟨s₀, hs₀⟩ hdot fun s ↦ by
      rw [Submodule.coe_add, zmodDot_add_right]

/-- Character orthogonality over the full vector space `Fin n → ZMod p` for prime `p`. -/
theorem sum_zmodChar_dot_eq {p n : ℕ} [Fact p.Prime] (a : Fin n → ZMod p) :
    ∑ h : Fin n → ZMod p, zmodChar p (zmodDot a h) =
      if a = 0 then ((p ^ n : ℕ) : ℂ) else 0 := by
  by_cases ha : a = 0
  · subst ha
    simp [ZMod.card]
  · simp only [ha, ↓reduceIte]
    have hex : ∃ i : Fin n, a i ≠ 0 := by
      by_contra hall
      push Not at hall
      exact ha (funext hall)
    obtain ⟨i, hi⟩ := hex
    let e : Fin n → ZMod p := Pi.single i 1
    have hdot : zmodDot a e = a i := by
      simp [zmodDot, e, Pi.single_apply]
    exact sum_zmodChar_eq_zero_of_shift (fun h : Fin n → ZMod p ↦ zmodDot a h) e hi fun h ↦ by
      rw [zmodDot_add_right, hdot]

/-- Pairwise orthogonality of Fourier characters on `Fin n → ZMod p` for prime `p`. -/
theorem sum_zmodChar_dot_delta {p n : ℕ} [Fact p.Prime] (g k : Fin n → ZMod p) :
    ∑ h : Fin n → ZMod p, zmodChar p (-(zmodDot g h)) * zmodChar p (zmodDot h k) =
      if k = g then ((p ^ n : ℕ) : ℂ) else 0 := by
  have hterm : ∀ h : Fin n → ZMod p,
      zmodChar p (-(zmodDot g h)) * zmodChar p (zmodDot h k) =
        zmodChar p (zmodDot (k - g) h) := fun h ↦ by
    rw [← zmodChar_add, sub_eq_add_neg, zmodDot_add_left, zmodDot_neg_left, zmodDot_comm h k,
      add_comm]
  simp_rw [hterm, sum_zmodChar_dot_eq, sub_eq_zero]

private def qftKernelLinearMap {p n : ℕ} [NeZero p] (scale : ℂ)
    (K : (Fin n → ZMod p) → (Fin n → ZMod p) → ℂ) :
    EuclideanSpace ℂ (Fin n → ZMod p) →ₗ[ℂ] EuclideanSpace ℂ (Fin n → ZMod p) where
  toFun v := WithLp.toLp 2 (fun g ↦ scale * ∑ h : Fin n → ZMod p, K g h * v.ofLp h)
  map_add' u v := by
    ext g
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' c v := by
    ext g
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun h _ ↦ by ring

/-- $n$-qudit discrete Quantum Fourier Transform on `EuclideanSpace ℂ (Fin n → ZMod p)` for prime
`p`. -/
noncomputable def qftZMod (p n : ℕ) [Fact p.Prime] :
    EuclideanSpace ℂ (Fin n → ZMod p) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n → ZMod p) := by
  let scale : ℂ := ((Real.sqrt ((p ^ n : ℕ) : ℝ)) : ℂ)⁻¹
  have hscale_sq : scale * scale * (p : ℂ) ^ n = 1 := by
    have hp_pos : (0 : ℝ) < ((p ^ n : ℕ) : ℝ) := by
      exact_mod_cast Nat.pow_pos (Fact.out : p.Prime).pos (n := n)
    have hreal : (Real.sqrt ((p ^ n : ℕ) : ℝ))⁻¹ * (Real.sqrt ((p ^ n : ℕ) : ℝ))⁻¹ *
        ((p ^ n : ℕ) : ℝ) = 1 := by
      rw [← mul_inv, Real.mul_self_sqrt (le_of_lt hp_pos), inv_mul_cancel₀ (ne_of_gt hp_pos)]
    have hC : (((Real.sqrt ((p ^ n : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) *
        (((Real.sqrt ((p ^ n : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) * ((p ^ n : ℕ) : ℂ) = 1 := by
      exact_mod_cast hreal
    simpa [scale, Complex.ofReal_inv, Nat.cast_pow] using hC
  let fwd := qftKernelLinearMap (p := p) (n := n) scale (fun g h ↦ zmodChar p (zmodDot g h))
  let bwd := qftKernelLinearMap (p := p) (n := n) scale (fun g h ↦ zmodChar p (-(zmodDot g h)))
  have hleft : Function.LeftInverse bwd fwd := fun v ↦ by
    ext g
    simp only [fwd, bwd, qftKernelLinearMap, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp]
    have hsum : (∑ h : Fin n → ZMod p, zmodChar p (-(zmodDot g h)) *
        (scale * ∑ k : Fin n → ZMod p, zmodChar p (zmodDot h k) * v.ofLp k)) =
        scale * ∑ k : Fin n → ZMod p,
          (∑ h : Fin n → ZMod p, zmodChar p (-(zmodDot g h)) * zmodChar p (zmodDot h k)) *
            v.ofLp k := by
      calc _ = ∑ h : Fin n → ZMod p, ∑ k : Fin n → ZMod p,
            scale * ((zmodChar p (-(zmodDot g h)) * zmodChar p (zmodDot h k)) * v.ofLp k) :=
          Finset.sum_congr rfl fun h _ ↦ by
            rw [Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun k _ ↦ by ring
        _ = ∑ k : Fin n → ZMod p, ∑ h : Fin n → ZMod p, _ := Finset.sum_comm
        _ = _ := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ ↦ by rw [Finset.sum_mul, Finset.mul_sum]
    rw [hsum]
    simp_rw [sum_zmodChar_dot_delta g]
    simp [← mul_assoc, hscale_sq]
  have hright : Function.RightInverse bwd fwd := fun v ↦ by
    ext g
    simp only [fwd, bwd, qftKernelLinearMap, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp]
    have hsum : (∑ h : Fin n → ZMod p, zmodChar p (zmodDot g h) *
        (scale * ∑ k : Fin n → ZMod p, zmodChar p (-(zmodDot h k)) * v.ofLp k)) =
        scale * ∑ k : Fin n → ZMod p,
          (∑ h : Fin n → ZMod p, zmodChar p (-(zmodDot k h)) * zmodChar p (zmodDot h g)) *
            v.ofLp k := by
      calc _ = ∑ h : Fin n → ZMod p, ∑ k : Fin n → ZMod p,
            scale * ((zmodChar p (-(zmodDot k h)) * zmodChar p (zmodDot h g)) * v.ofLp k) :=
          Finset.sum_congr rfl fun h _ ↦ by
            rw [Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun k _ ↦ by
              rw [zmodDot_comm g h, zmodDot_comm h k]
              ring
        _ = ∑ k : Fin n → ZMod p, ∑ h : Fin n → ZMod p, _ := Finset.sum_comm
        _ = _ := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ ↦ by rw [Finset.sum_mul, Finset.mul_sum]
    rw [hsum]
    simp_rw [sum_zmodChar_dot_delta _ g]
    simp [← mul_assoc, hscale_sq]
  refine LinearEquiv.isometryOfInner (LinearEquiv.mk fwd bwd hleft hright) fun u v ↦ ?_
  simp only [LinearEquiv.coe_mk, fwd, qftKernelLinearMap, LinearMap.coe_mk, AddHom.coe_mk,
    PiLp.inner_apply, RCLike.inner_apply]
  have hstar_scale : (starRingEnd ℂ) scale = scale := by
    dsimp only [scale]
    rw [map_inv₀, Complex.conj_ofReal]
  have hexpand :
      (∑ g : Fin n → ZMod p,
        (scale * ∑ k : Fin n → ZMod p, zmodChar p (zmodDot g k) * v.ofLp k) *
          (starRingEnd ℂ)
            (scale * ∑ j : Fin n → ZMod p, zmodChar p (zmodDot g j) * u.ofLp j)) =
      ∑ j : Fin n → ZMod p, ∑ k : Fin n → ZMod p,
        (scale * scale *
          ∑ g : Fin n → ZMod p, zmodChar p (-(zmodDot j g)) * zmodChar p (zmodDot g k)) *
          (v.ofLp k * (starRingEnd ℂ) (u.ofLp j)) := by
    calc _ = ∑ g : Fin n → ZMod p, ∑ j : Fin n → ZMod p, ∑ k : Fin n → ZMod p,
          (scale * scale) *
            (zmodChar p (-(zmodDot j g)) * zmodChar p (zmodDot g k)) *
            (v.ofLp k * (starRingEnd ℂ) (u.ofLp j)) := by
          refine Finset.sum_congr rfl fun g _ ↦ ?_
          rw [map_mul, hstar_scale, map_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [map_mul, ← Complex.star_def, star_zmodChar, zmodDot_comm g j]
          ring
      _ = ∑ j : Fin n → ZMod p, ∑ g : Fin n → ZMod p, ∑ k : Fin n → ZMod p, _ := Finset.sum_comm
      _ = ∑ j : Fin n → ZMod p, ∑ k : Fin n → ZMod p, ∑ g : Fin n → ZMod p, _ :=
        Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by
        rw [Finset.mul_sum, Finset.sum_mul]
  rw [hexpand]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp_rw [sum_zmodChar_dot_delta j]
  simp [hscale_sq]

/-- Coordinate formula for the $n$-qudit discrete QFT `qftZMod p n`. -/
theorem qftZMod_apply (p n : ℕ) [Fact p.Prime]
    (v : EuclideanSpace ℂ (Fin n → ZMod p)) (g : Fin n → ZMod p) :
    (qftZMod p n v).ofLp g =
      ((Real.sqrt ((p ^ n : ℕ) : ℝ)) : ℂ)⁻¹ *
        ∑ h : Fin n → ZMod p, zmodChar p (zmodDot g h) * v.ofLp h := by
  rfl

/-- Coordinate formula for the inverse $n$-qudit discrete QFT `(qftZMod p n).symm`. -/
theorem qftZMod_symm_apply (p n : ℕ) [Fact p.Prime]
    (v : EuclideanSpace ℂ (Fin n → ZMod p)) (g : Fin n → ZMod p) :
    ((qftZMod p n).symm v).ofLp g =
      ((Real.sqrt ((p ^ n : ℕ) : ℝ)) : ℂ)⁻¹ *
        ∑ h : Fin n → ZMod p, zmodChar p (-(zmodDot g h)) * v.ofLp h := by
  rfl

/-- The inverse $n$-qudit discrete QFT maps $|0\rangle$ to the uniform superposition over
`Fin n → ZMod p`. -/
@[simp, grind =]
theorem qftZMod_symm_single_zero (p n : ℕ) [Fact p.Prime] (g : Fin n → ZMod p) :
    ((qftZMod p n).symm (EuclideanSpace.single 0 1)).ofLp g =
      ((Real.sqrt ((p ^ n : ℕ) : ℝ)) : ℂ)⁻¹ := by
  rw [qftZMod_symm_apply]
  simp [EuclideanSpace.single]

/-- $1$-qudit discrete Quantum Fourier Transform on `EuclideanSpace ℂ (ZMod p)` for prime `p`. -/
noncomputable def qftZModOne (p : ℕ) [Fact p.Prime] :
    EuclideanSpace ℂ (ZMod p) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (ZMod p) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.funUnique (Fin 1) (ZMod p))).symm.trans
    ((qftZMod p 1).trans
      (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.funUnique (Fin 1) (ZMod p))))

/-- Coordinate formula for the $1$-qudit discrete QFT `qftZModOne p`. -/
theorem qftZModOne_apply (p : ℕ) [Fact p.Prime] (v : EuclideanSpace ℂ (ZMod p)) (x : ZMod p) :
    (qftZModOne p v).ofLp x =
      ((Real.sqrt (p : ℝ)) : ℂ)⁻¹ * ∑ y : ZMod p, zmodChar p (x * y) * v.ofLp y := by
  rw [qftZModOne]
  simp only [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.piLpCongrLeft_apply,
    Equiv.piCongrLeft'_apply, Equiv.funUnique_symm_apply, qftZMod_apply, pow_one]
  congr 1
  rw [← Equiv.sum_comp (Equiv.funUnique (Fin 1) (ZMod p)).symm]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  simp [zmodDot, LinearIsometryEquiv.piLpCongrLeft_symm,
    LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply]

/-- Coordinate formula for the inverse $1$-qudit discrete QFT `(qftZModOne p).symm`. -/
theorem qftZModOne_symm_apply (p : ℕ) [Fact p.Prime] (v : EuclideanSpace ℂ (ZMod p)) (x : ZMod p) :
    ((qftZModOne p).symm v).ofLp x =
      ((Real.sqrt (p : ℝ)) : ℂ)⁻¹ * ∑ y : ZMod p, zmodChar p (-(x * y)) * v.ofLp y := by
  rw [qftZModOne, LinearIsometryEquiv.symm_trans, LinearIsometryEquiv.symm_trans,
    LinearIsometryEquiv.symm_symm]
  simp only [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.piLpCongrLeft_apply,
    Equiv.piCongrLeft'_apply, Equiv.funUnique_symm_apply, qftZMod_symm_apply, pow_one]
  congr 1
  rw [← Equiv.sum_comp (Equiv.funUnique (Fin 1) (ZMod p)).symm]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  simp [zmodDot, LinearIsometryEquiv.piLpCongrLeft_symm,
    LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply]

/-- The $1$-qudit discrete QFT maps computational basis vector $|c\rangle$ to the normalized
Fourier phase vector $p^{-1/2} \sum_i \chi_p(ic) |i\rangle$. -/
theorem qftZModOne_single (p : ℕ) [Fact p.Prime] (c : ZMod p) :
    qftZModOne p (EuclideanSpace.single c 1) =
      ((Real.sqrt (p : ℝ) : ℂ)⁻¹ • WithLp.toLp 2 (fun i : ZMod p ↦ zmodChar p (i * c))) := by
  ext i
  rw [qftZModOne_apply]
  simp [EuclideanSpace.single]

/-- The inverse $1$-qudit discrete QFT maps the normalized Fourier phase vector
$p^{-1/2} \sum_i \chi_p(ic) |i\rangle$ to the computational basis vector $|c\rangle$. -/
theorem qftZModOne_symm_phaseVec (p : ℕ) [Fact p.Prime] (c : ZMod p) :
    (qftZModOne p).symm
        ((Real.sqrt (p : ℝ) : ℂ)⁻¹ • WithLp.toLp 2 (fun i : ZMod p ↦ zmodChar p (i * c))) =
      EuclideanSpace.single c 1 := by
  rw [← qftZModOne_single, LinearIsometryEquiv.symm_apply_apply]

/- Concrete evaluation check: on `ZMod 2`, the `0`-coordinate of `qftZModOne 2 v` is the Hadamard
sum `(v 0 + v 1) / √2`. -/
example (v : EuclideanSpace ℂ (ZMod 2)) :
    (qftZModOne 2 v).ofLp 0 = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (v.ofLp 0 + v.ofLp 1) := by
  rw [qftZModOne_apply]
  have hsum : (∑ y : ZMod 2, zmodChar 2 (0 * y) * v.ofLp y) = v.ofLp 0 + v.ofLp 1 := by
    rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide,
      Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)]
    simp
  simpa using congrArg (fun z : ℂ ↦ ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * z) hsum

/- Concrete evaluation check: on `ZMod 2`, the `1`-coordinate of `qftZModOne 2 v` is the Hadamard
difference `(v 0 - v 1) / √2`. -/
example (v : EuclideanSpace ℂ (ZMod 2)) :
    (qftZModOne 2 v).ofLp 1 = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (v.ofLp 0 - v.ofLp 1) := by
  rw [qftZModOne_apply]
  have hchar1 : zmodChar 2 1 = -1 := by
    dsimp only [zmodChar]
    have hv : (1 : ZMod 2).val = 1 := rfl
    rw [hv, Nat.cast_one]
    have harg : 2 * Real.pi * Complex.I * 1 / ((2 : ℕ) : ℂ) = Real.pi * Complex.I := by
      push_cast
      ring
    rw [harg, Complex.exp_pi_mul_I]
  have hsum : (∑ y : ZMod 2, zmodChar 2 (1 * y) * v.ofLp y) = v.ofLp 0 - v.ofLp 1 := by
    rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide,
      Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)]
    simp [hchar1]
    ring
  simpa using congrArg (fun z : ℂ ↦ ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * z) hsum

end ZModQFT

end PaperLib.QuantumQuery
