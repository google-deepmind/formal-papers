module

public import Mathlib.Analysis.Fourier.FourierTransformDeriv
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
public import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
public import TauCeti.Analysis.Distribution.SchwartzSpace.Prod
public import TauCeti.Analysis.Distribution.SchwartzSpace.Slice
public import TauCeti.Analysis.Fourier.Decay
public import TauCeti.Analysis.Pseudodifferential.Quantization
public import TauCeti.MeasureTheory.Measure.Haar.EuclideanSpace

import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Calculus.CoordinateDeriv
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Basic
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Phase-Space Wigner Distributions and τ-Quantization

This module develops the phase-space quadratic-form toolkit used to prove the Fefferman–Phong
lower bound under standard Lean axioms:

* Phase-space splitting `(CoordinateSpace n × CoordinateSpace n) ≃L[ℝ] CoordinateSpace (n + n)`
  preserving Lebesgue measure and Euclidean inner products, together with the symplectic involution
  `sympJ`.
* The `τ`-Wigner distribution `wignerTau τ u v` and quadratic form `quadTau τ f u v`, linking
  Kohn–Nirenberg quantization (`τ = 1`) and Weyl quantization (`τ = 1/2`).
-/

public section

noncomputable section

open MeasureTheory Real FourierTransform Finset Metric Set Filter
open scoped ContDiff RealInnerProductSpace InnerProductSpace SchwartzMap ENNReal Topology

namespace TauCeti.Symbol

section PhaseSpace

/-- Join position `x` and frequency `ζ` into `CoordinateSpace (n + n)` via `finSumFinEquiv`. -/
def phaseJoin (n : ℕ) :
    (CoordinateSpace n × CoordinateSpace n) ≃L[ℝ] CoordinateSpace (n + n) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p ↦ WithLp.toLp 2 (fun i ↦ Sum.elim p.1.ofLp p.2.ofLp (finSumFinEquiv.symm i))
      invFun := fun z ↦
        (WithLp.toLp 2 (fun i : Fin n ↦ z (finSumFinEquiv (Sum.inl i))),
         WithLp.toLp 2 (fun i : Fin n ↦ z (finSumFinEquiv (Sum.inr i))))
      map_add' := fun p q ↦ by
        ext i; cases h : finSumFinEquiv.symm i <;> simp [h]
      map_smul' := fun c p ↦ by
        ext i; cases h : finSumFinEquiv.symm i <;> simp [h]
      left_inv := fun ⟨x, ζ⟩ ↦ Prod.ext
        (by
          ext i
          change Sum.elim x.ofLp ζ.ofLp (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl i))) = _
          rw [finSumFinEquiv.symm_apply_apply]; rfl)
        (by
          ext i
          change Sum.elim x.ofLp ζ.ofLp (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr i))) = _
          rw [finSumFinEquiv.symm_apply_apply]; rfl)
      right_inv := fun z ↦ by
        ext i
        rcases finSumFinEquiv.surjective i with ⟨j | j, rfl⟩ <;>
          (change Sum.elim _ _ (finSumFinEquiv.symm (finSumFinEquiv _)) = _
           rw [finSumFinEquiv.symm_apply_apply]; rfl) }

/-- First (spatial) component of a phase-space point `z : CoordinateSpace (n + n)`. -/
def phaseFst {n : ℕ} (z : CoordinateSpace (n + n)) : CoordinateSpace n :=
  ((phaseJoin n).symm z).1

/-- Second (frequency) component of a phase-space point `z : CoordinateSpace (n + n)`. -/
def phaseSnd {n : ℕ} (z : CoordinateSpace (n + n)) : CoordinateSpace n :=
  ((phaseJoin n).symm z).2

@[fun_prop]
theorem continuous_phaseFst {n : ℕ} :
    Continuous (phaseFst (n := n)) :=
  continuous_fst.comp (phaseJoin n).symm.continuous

@[fun_prop]
theorem continuous_phaseSnd {n : ℕ} :
    Continuous (phaseSnd (n := n)) :=
  continuous_snd.comp (phaseJoin n).symm.continuous

@[fun_prop]
theorem contDiff_phaseFst {n : ℕ} {k : WithTop ℕ∞} :
    ContDiff ℝ k (phaseFst (n := n)) :=
  ((ContinuousLinearMap.fst ℝ (CoordinateSpace n) (CoordinateSpace n)).comp
    (phaseJoin n).symm.toContinuousLinearMap).contDiff

@[fun_prop]
theorem contDiff_phaseSnd {n : ℕ} {k : WithTop ℕ∞} :
    ContDiff ℝ k (phaseSnd (n := n)) :=
  ((ContinuousLinearMap.snd ℝ (CoordinateSpace n) (CoordinateSpace n)).comp
    (phaseJoin n).symm.toContinuousLinearMap).contDiff

@[simp] theorem phaseJoin_apply_castAdd {n : ℕ} (p : CoordinateSpace n × CoordinateSpace n)
    (i : Fin n) : phaseJoin n p (Fin.castAdd n i) = p.1 i := by
  change Sum.elim p.1.ofLp p.2.ofLp (finSumFinEquiv.symm (Fin.castAdd n i)) = p.1.ofLp i
  rw [finSumFinEquiv_symm_apply_castAdd]; rfl

@[simp] theorem phaseJoin_apply_natAdd {n : ℕ} (p : CoordinateSpace n × CoordinateSpace n)
    (i : Fin n) : phaseJoin n p (Fin.natAdd n i) = p.2 i := by
  change Sum.elim p.1.ofLp p.2.ofLp (finSumFinEquiv.symm (Fin.natAdd n i)) = p.2.ofLp i
  rw [finSumFinEquiv_symm_apply_natAdd]; rfl

@[simp] theorem phaseFst_apply {n : ℕ} (z : CoordinateSpace (n + n)) (i : Fin n) :
    phaseFst z i = z (Fin.castAdd n i) := by
  change z (finSumFinEquiv (Sum.inl i)) = z (Fin.castAdd n i)
  rw [finSumFinEquiv_apply_left]

@[simp] theorem phaseSnd_apply {n : ℕ} (z : CoordinateSpace (n + n)) (i : Fin n) :
    phaseSnd z i = z (Fin.natAdd n i) := by
  change z (finSumFinEquiv (Sum.inr i)) = z (Fin.natAdd n i)
  rw [finSumFinEquiv_apply_right]

@[simp] theorem phaseFst_phaseJoin {n : ℕ} (p : CoordinateSpace n × CoordinateSpace n) :
    phaseFst (phaseJoin n p) = p.1 := by
  ext i; simp

@[simp] theorem phaseSnd_phaseJoin {n : ℕ} (p : CoordinateSpace n × CoordinateSpace n) :
    phaseSnd (phaseJoin n p) = p.2 := by
  ext i; simp

@[simp] theorem phaseJoin_phaseFst_phaseSnd {n : ℕ} (z : CoordinateSpace (n + n)) :
    phaseJoin n (phaseFst z, phaseSnd z) = z :=
  (phaseJoin n).apply_symm_apply z

theorem phaseJoin_inner {n : ℕ} (z w : CoordinateSpace (n + n)) :
    ⟪z, w⟫ = ⟪phaseFst z, phaseFst w⟫ + ⟪phaseSnd z, phaseSnd w⟫ := by
  simp only [PiLp.inner_apply, Fin.sum_univ_add, phaseFst_apply, phaseSnd_apply,
    RCLike.inner_apply, conj_trivial]

theorem phaseJoin_norm_sq {n : ℕ} (z : CoordinateSpace (n + n)) :
    ‖z‖ ^ 2 = ‖phaseFst z‖ ^ 2 + ‖phaseSnd z‖ ^ 2 := by
  simpa only [real_inner_self_eq_norm_sq] using phaseJoin_inner z z

theorem norm_phaseFst_le {n : ℕ} (z : CoordinateSpace (n + n)) :
    ‖phaseFst z‖ ≤ ‖z‖ := by
  nlinarith [phaseJoin_norm_sq z, norm_nonneg (phaseFst z), norm_nonneg z,
    sq_nonneg ‖phaseSnd z‖]

theorem norm_phaseSnd_le {n : ℕ} (z : CoordinateSpace (n + n)) :
    ‖phaseSnd z‖ ≤ ‖z‖ := by
  nlinarith [phaseJoin_norm_sq z, norm_nonneg (phaseSnd z), norm_nonneg z,
    sq_nonneg ‖phaseFst z‖]

theorem norm_phaseJoin_le_add {n : ℕ} (x ζ : CoordinateSpace n) :
    ‖phaseJoin n (x, ζ)‖ ≤ ‖x‖ + ‖ζ‖ := by
  have h := phaseJoin_norm_sq (phaseJoin n (x, ζ))
  rw [phaseFst_phaseJoin, phaseSnd_phaseJoin] at h
  nlinarith [norm_nonneg (phaseJoin n (x, ζ)), norm_nonneg x, norm_nonneg ζ]

/-- `phaseJoin n` preserves Lebesgue volume between `ℝⁿ × ℝⁿ` and `ℝⁿ⁺ⁿ`. -/
theorem measurePreserving_phaseJoin (n : ℕ) :
    MeasurePreserving (phaseJoin n) (volume.prod volume) volume := by
  let eSum : Fin n ⊕ Fin n ≃ Fin (n + n) := finSumFinEquiv
  have h1 : MeasurePreserving (fun p : CoordinateSpace n × CoordinateSpace n ↦
      (WithLp.ofLp p.1, WithLp.ofLp p.2)) (volume.prod volume) (volume.prod volume) :=
    (PiLp.volume_preserving_ofLp (Fin n)).prod (PiLp.volume_preserving_ofLp (Fin n))
  have h2 : MeasurePreserving
      (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin n ⊕ Fin n ↦ ℝ)).symm
      (volume.prod volume) volume := by
    simpa [volume_pi] using
      (measurePreserving_sumPiEquivProdPi (fun _ : Fin n ⊕ Fin n ↦ (volume : Measure ℝ))).symm
  have h3 : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : Fin (n + n) ↦ ℝ) eSum)
      volume volume := by
    simpa [volume_pi] using
      measurePreserving_piCongrLeft (fun _ : Fin (n + n) ↦ (volume : Measure ℝ)) eSum
  have h4 := ((PiLp.volume_preserving_toLp (Fin (n + n))).comp (h3.comp h2)).comp h1
  convert h4 using 1
  ext p i
  simp [phaseJoin, eSum, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft, Equiv.piCongrLeft']
  cases finSumFinEquiv.symm i <;> rfl

/-- The inverse equivalence `(phaseJoin n).symm` also preserves Lebesgue volume. -/
theorem measurePreserving_phaseJoin_symm (n : ℕ) :
    MeasurePreserving (phaseJoin n).symm volume (volume.prod volume) :=
  (measurePreserving_phaseJoin n).symm (phaseJoin n).toHomeomorph.toMeasurableEquiv

theorem integral_phaseSpace_eq_prod_measure {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : CoordinateSpace (n + n) → E) :
    ∫ z, f z = ∫ p : CoordinateSpace n × CoordinateSpace n, f (phaseJoin n p) :=
  ((measurePreserving_phaseJoin n).integral_comp
    (phaseJoin n).toHomeomorph.toMeasurableEquiv.measurableEmbedding f).symm

theorem integrable_phaseSpace_iff {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    (f : CoordinateSpace (n + n) → E) :
    Integrable f ↔
      Integrable (fun p : CoordinateSpace n × CoordinateSpace n ↦ f (phaseJoin n p)) :=
  ((measurePreserving_phaseJoin n).integrable_comp_emb
    (phaseJoin n).toHomeomorph.toMeasurableEquiv.measurableEmbedding).symm

theorem integral_phaseSpace_eq_double {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : CoordinateSpace (n + n) → E} (hf : Integrable f) :
    ∫ z, f z = ∫ x, ∫ ζ, f (phaseJoin n (x, ζ)) := by
  have hint := (integrable_phaseSpace_iff f).1 hf
  rw [Measure.volume_eq_prod] at hint
  rw [integral_phaseSpace_eq_prod_measure, Measure.volume_eq_prod,
    MeasureTheory.integral_prod _ hint]

/-- The standard symplectic linear isometry `J (x, ζ) = (-ζ, x)` on `CoordinateSpace (n + n)`. -/
def sympJ (n : ℕ) : CoordinateSpace (n + n) ≃ₗᵢ[ℝ] CoordinateSpace (n + n) :=
  LinearIsometryEquiv.ofBounds
    { toFun := fun z ↦ phaseJoin n (-phaseSnd z, phaseFst z)
      invFun := fun z ↦ phaseJoin n (phaseSnd z, -phaseFst z)
      map_add' := fun z w ↦ by
        rw [← map_add (phaseJoin n)]
        congr 1
        refine Prod.ext ?_ ?_
        · change -((phaseJoin n).symm (z + w)).2 =
            -((phaseJoin n).symm z).2 + -((phaseJoin n).symm w).2
          rw [map_add, Prod.snd_add, neg_add]
        · change ((phaseJoin n).symm (z + w)).1 =
            ((phaseJoin n).symm z).1 + ((phaseJoin n).symm w).1
          rw [map_add, Prod.fst_add]
      map_smul' := fun c z ↦ by
        rw [← map_smul (phaseJoin n)]
        congr 1
        refine Prod.ext ?_ ?_
        · change -((phaseJoin n).symm (c • z)).2 = c • -((phaseJoin n).symm z).2
          rw [map_smul, Prod.smul_snd, smul_neg]
        · change ((phaseJoin n).symm (c • z)).1 = c • ((phaseJoin n).symm z).1
          rw [map_smul, Prod.smul_fst]
      left_inv := fun z ↦ by simp
      right_inv := fun z ↦ by simp }
    (fun z ↦ by
      have h1 := phaseJoin_norm_sq (phaseJoin n (-phaseSnd z, phaseFst z))
      have h2 := phaseJoin_norm_sq z
      rw [phaseFst_phaseJoin, phaseSnd_phaseJoin, norm_neg] at h1
      change ‖phaseJoin n (-phaseSnd z, phaseFst z)‖ ≤ ‖z‖
      nlinarith [norm_nonneg (phaseJoin n (-phaseSnd z, phaseFst z)), norm_nonneg z])
    (fun z ↦ by
      have h1 := phaseJoin_norm_sq (phaseJoin n (phaseSnd z, -phaseFst z))
      have h2 := phaseJoin_norm_sq z
      rw [phaseFst_phaseJoin, phaseSnd_phaseJoin, norm_neg] at h1
      change ‖phaseJoin n (phaseSnd z, -phaseFst z)‖ ≤ ‖z‖
      nlinarith [norm_nonneg (phaseJoin n (phaseSnd z, -phaseFst z)), norm_nonneg z])

@[simp] theorem phaseFst_add {n : ℕ} (z w : CoordinateSpace (n + n)) :
    phaseFst (z + w) = phaseFst z + phaseFst w := by
  simp [phaseFst]

@[simp] theorem phaseSnd_add {n : ℕ} (z w : CoordinateSpace (n + n)) :
    phaseSnd (z + w) = phaseSnd z + phaseSnd w := by
  simp [phaseSnd]

@[simp] theorem phaseFst_sub {n : ℕ} (z w : CoordinateSpace (n + n)) :
    phaseFst (z - w) = phaseFst z - phaseFst w := by
  simp [phaseFst]

@[simp] theorem phaseSnd_sub {n : ℕ} (z w : CoordinateSpace (n + n)) :
    phaseSnd (z - w) = phaseSnd z - phaseSnd w := by
  simp [phaseSnd]

@[simp] theorem phaseFst_neg {n : ℕ} (z : CoordinateSpace (n + n)) :
    phaseFst (-z) = -phaseFst z := by
  simp [phaseFst]

@[simp] theorem phaseSnd_neg {n : ℕ} (z : CoordinateSpace (n + n)) :
    phaseSnd (-z) = -phaseSnd z := by
  simp [phaseSnd]

@[simp] theorem phaseFst_smul {n : ℕ} (c : ℝ) (z : CoordinateSpace (n + n)) :
    phaseFst (c • z) = c • phaseFst z := by
  simp [phaseFst]

@[simp] theorem phaseSnd_smul {n : ℕ} (c : ℝ) (z : CoordinateSpace (n + n)) :
    phaseSnd (c • z) = c • phaseSnd z := by
  simp [phaseSnd]

@[simp] theorem phaseFst_sympJ {n : ℕ} (z : CoordinateSpace (n + n)) :
    phaseFst (sympJ n z) = -phaseSnd z := by
  change phaseFst (phaseJoin n (-phaseSnd z, phaseFst z)) = -phaseSnd z
  exact phaseFst_phaseJoin _

@[simp] theorem phaseSnd_sympJ {n : ℕ} (z : CoordinateSpace (n + n)) :
    phaseSnd (sympJ n z) = phaseFst z := by
  change phaseSnd (phaseJoin n (-phaseSnd z, phaseFst z)) = phaseFst z
  exact phaseSnd_phaseJoin _

@[simp] theorem sympJ_sympJ {n : ℕ} (z : CoordinateSpace (n + n)) :
    sympJ n (sympJ n z) = -z := by
  rw [← phaseJoin_phaseFst_phaseSnd (sympJ n (sympJ n z)), ← phaseJoin_phaseFst_phaseSnd (-z)]
  congr 1; apply Prod.ext <;> simp

/-- The symplectic form `σ(z, w) = ⟪J z, w⟫ = ⟪x_z, ζ_w⟫ - ⟪ζ_z, x_w⟫`. -/
def sympForm {n : ℕ} (z w : CoordinateSpace (n + n)) : ℝ :=
  ⟪sympJ n z, w⟫

theorem sympForm_eq {n : ℕ} (z w : CoordinateSpace (n + n)) :
    sympForm z w = ⟪phaseFst z, phaseSnd w⟫ - ⟪phaseSnd z, phaseFst w⟫ := by
  rw [sympForm, phaseJoin_inner, phaseFst_sympJ, phaseSnd_sympJ, inner_neg_left]; ring

theorem sympForm_antisymm {n : ℕ} (z w : CoordinateSpace (n + n)) :
    sympForm z w = -sympForm w z := by
  rw [sympForm_eq, sympForm_eq, real_inner_comm (phaseFst w), real_inner_comm (phaseSnd w)]; ring

end PhaseSpace

section WignerTau

/-- The linear shear `(x, t) ↦ (x + τ t, x - (1 - τ) t)` on `ℝⁿ × ℝⁿ`, with determinant `(-1)^n`
for every `τ : ℝ`. -/
def wignerShear (n : ℕ) (τ : ℝ) :
    (CoordinateSpace n × CoordinateSpace n) ≃L[ℝ] (CoordinateSpace n × CoordinateSpace n) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p ↦ (p.1 + τ • p.2, p.1 - (1 - τ) • p.2)
      invFun := fun q ↦ ((1 - τ) • q.1 + τ • q.2, q.1 - q.2)
      map_add' := fun ⟨x₁, t₁⟩ ⟨x₂, t₂⟩ ↦ Prod.ext (by dsimp; module) (by dsimp; module)
      map_smul' := fun c ⟨x, t⟩ ↦ Prod.ext (by dsimp; module) (by dsimp; module)
      left_inv := fun ⟨x, t⟩ ↦ Prod.ext (by dsimp; module) (by dsimp; module)
      right_inv := fun ⟨a, b⟩ ↦ Prod.ext (by dsimp; module) (by dsimp; module) }

/-- The `τ`-Wigner distribution
`W_τ(u, v)(x, ζ) = ∫ 𝐞(-⟪t, ζ⟫) u(x + τ t) conj(v(x - (1-τ) t)) dt`.
For `τ = 1` this is the Kohn–Nirenberg distribution `𝐞 ⟪x, ζ⟫ (𝓕 u ζ) conj(v x)`;
for `τ = 1/2` it is the symmetric Wigner distribution. -/
def wignerTau {n : ℕ} (τ : ℝ) (u v : 𝓢(CoordinateSpace n, ℂ))
    (z : CoordinateSpace (n + n)) : ℂ :=
  ∫ t : CoordinateSpace n,
    (𝐞 (-⟪t, phaseSnd z⟫) : ℂ) *
      (u (phaseFst z + τ • t) * starRingEnd ℂ (v (phaseFst z - (1 - τ) • t)))

/-- The `τ`-quantization bilinear form `Q_τ(f; u, v) = ∫ z, f z * W_τ(u, v) z`. -/
def quadTau {n : ℕ} (τ : ℝ) (f : CoordinateSpace (n + n) → ℂ)
    (u v : 𝓢(CoordinateSpace n, ℂ)) : ℂ :=
  ∫ z : CoordinateSpace (n + n), f z * wignerTau τ u v z

theorem wignerTau_def {n : ℕ} (τ : ℝ) (u v : 𝓢(CoordinateSpace n, ℂ))
    (z : CoordinateSpace (n + n)) :
    wignerTau τ u v z = ∫ t : CoordinateSpace n,
      (𝐞 (-⟪t, phaseSnd z⟫) : ℂ) *
        (u (phaseFst z + τ • t) * starRingEnd ℂ (v (phaseFst z - (1 - τ) • t))) := by
  rw [wignerTau]

theorem quadTau_def {n : ℕ} (τ : ℝ) (f : CoordinateSpace (n + n) → ℂ)
    (u v : 𝓢(CoordinateSpace n, ℂ)) :
    quadTau τ f u v = ∫ z : CoordinateSpace (n + n), f z * wignerTau τ u v z := by
  rw [quadTau]

/-- The bilinear product `(a, b) ↦ u a * conj(v b)` as a Schwartz function on `ℝⁿ × ℝⁿ`. -/
def schwartzProdConj {n : ℕ} (u v : 𝓢(CoordinateSpace n, ℂ)) :
    𝓢(CoordinateSpace n × CoordinateSpace n, ℂ) :=
  let vConj := SchwartzMap.postcompCLM Complex.conjCLE.toContinuousLinearMap v
  SchwartzMap.prodSMul (SchwartzMap.postcompCLM Complex.reCLM u) vConj +
    Complex.I • SchwartzMap.prodSMul (SchwartzMap.postcompCLM Complex.imCLM u) vConj

@[simp] theorem schwartzProdConj_apply {n : ℕ} (u v : 𝓢(CoordinateSpace n, ℂ))
    (p : CoordinateSpace n × CoordinateSpace n) :
    schwartzProdConj u v p = u p.1 * starRingEnd ℂ (v p.2) := by
  simp only [schwartzProdConj, add_apply, smul_apply,
    SchwartzMap.prodSMul_apply, SchwartzMap.postcompCLM_apply, Complex.reCLM_apply,
    Complex.imCLM_apply, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, Complex.real_smul,
    smul_eq_mul]
  calc ((u p.1).re : ℂ) * starRingEnd ℂ (v p.2) +
        Complex.I * (((u p.1).im : ℂ) * starRingEnd ℂ (v p.2))
      = ((u p.1).re + (u p.1).im * Complex.I) * starRingEnd ℂ (v p.2) := by ring
    _ = u p.1 * starRingEnd ℂ (v p.2) := by rw [Complex.re_add_im]

/-- The sheared Schwartz function `(x, t) ↦ u(x + τ t) * conj(v(x - (1-τ) t))`. -/
def wignerKernelSchwartz {n : ℕ} (τ : ℝ) (u v : 𝓢(CoordinateSpace n, ℂ)) :
    𝓢(CoordinateSpace n × CoordinateSpace n, ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (wignerShear n τ) (schwartzProdConj u v)

@[simp] theorem wignerKernelSchwartz_apply {n : ℕ} (τ : ℝ) (u v : 𝓢(CoordinateSpace n, ℂ))
    (p : CoordinateSpace n × CoordinateSpace n) :
    wignerKernelSchwartz τ u v p =
      u (p.1 + τ • p.2) * starRingEnd ℂ (v (p.1 - (1 - τ) • p.2)) := by
  simp [wignerKernelSchwartz, wignerShear]

theorem wignerTau_eq_fourier_slice {n : ℕ} (τ : ℝ) (u v : 𝓢(CoordinateSpace n, ℂ))
    (z : CoordinateSpace (n + n)) :
    wignerTau τ u v z =
      𝓕 (SchwartzMap.sliceRightCLM ℂ (phaseFst z) (wignerKernelSchwartz τ u v))
        (phaseSnd z) := by
  rw [SchwartzMap.fourier_coe, Real.fourier_eq, wignerTau]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  simp [Circle.smul_def, smul_eq_mul]

/-- Mixed polynomial decay of `wignerTau τ u v` in `x` and `ζ`: for any `l, k : ℕ`,
`‖phaseFst z‖ ^ l * (‖phaseSnd z‖ ^ k * ‖wignerTau τ u v z‖)` is uniformly bounded. -/
theorem exists_norm_pow_mul_norm_pow_mul_norm_wignerTau_le {n : ℕ} (τ : ℝ)
    (u v : 𝓢(CoordinateSpace n, ℂ)) (l k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : CoordinateSpace (n + n),
      ‖phaseFst z‖ ^ l * (‖phaseSnd z‖ ^ k * ‖wignerTau τ u v z‖) ≤ C := by
  let F := wignerKernelSchwartz τ u v
  obtain ⟨s, c, hc0, hc⟩ :=
    SchwartzMap.exists_seminorm_fourier_le_sum_seminorm (E := CoordinateSpace n) (F := ℂ) k
  refine ⟨c * ∑ i ∈ s, SchwartzMap.seminorm ℂ (l + i.1) i.2 F,
    mul_nonneg hc0 (Finset.sum_nonneg fun _ _ ↦ apply_nonneg _ _), fun z ↦ ?_⟩
  rw [wignerTau_eq_fourier_slice]
  let slice := SchwartzMap.sliceRightCLM ℂ (phaseFst z) F
  have h1 : ‖phaseSnd z‖ ^ k * ‖𝓕 slice (phaseSnd z)‖ ≤
      SchwartzMap.seminorm ℂ k 0 (𝓕 slice) := by
    have h := (𝓕 slice).le_seminorm ℂ k 0 (phaseSnd z)
    rwa [norm_iteratedFDeriv_zero] at h
  calc ‖phaseFst z‖ ^ l * (‖phaseSnd z‖ ^ k * ‖𝓕 slice (phaseSnd z)‖)
      ≤ ‖phaseFst z‖ ^ l *
          (c * ∑ i ∈ s, SchwartzMap.seminorm ℂ i.1 i.2 slice) :=
        mul_le_mul_of_nonneg_left (h1.trans (hc _)) (pow_nonneg (norm_nonneg _) _)
    _ = c * ∑ i ∈ s, ‖phaseFst z‖ ^ l * SchwartzMap.seminorm ℂ i.1 i.2 slice := by
        rw [← mul_assoc, mul_comm _ c, mul_assoc, Finset.mul_sum]
    _ ≤ c * ∑ i ∈ s, SchwartzMap.seminorm ℂ (l + i.1) i.2 F :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
          SchwartzMap.norm_pow_mul_seminorm_sliceRightCLM_le F l i.1 i.2 (phaseFst z)) hc0

/-- Rapid decay of `wignerTau τ u v`: for every `k : ℕ`, there is `C ≥ 0` with
`(1 + ‖z‖) ^ k * ‖wignerTau τ u v z‖ ≤ C`. -/
theorem exists_one_add_norm_pow_mul_norm_wignerTau_le {n : ℕ} (τ : ℝ)
    (u v : 𝓢(CoordinateSpace n, ℂ)) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : CoordinateSpace (n + n),
      (1 + ‖z‖) ^ k * ‖wignerTau τ u v z‖ ≤ C := by
  obtain ⟨C₀, hC₀, h0⟩ := exists_norm_pow_mul_norm_pow_mul_norm_wignerTau_le τ u v 0 0
  obtain ⟨C₁, hC₁, h1⟩ := exists_norm_pow_mul_norm_pow_mul_norm_wignerTau_le τ u v k 0
  obtain ⟨C₂, hC₂, h2⟩ := exists_norm_pow_mul_norm_pow_mul_norm_wignerTau_le τ u v 0 k
  refine ⟨3 ^ k * (C₀ + C₁ + C₂), by positivity, fun z ↦ ?_⟩
  have hz : 1 + ‖z‖ ≤ 3 * max 1 (max ‖phaseFst z‖ ‖phaseSnd z‖) := by
    have hadd := norm_phaseJoin_le_add (phaseFst z) (phaseSnd z)
    rw [phaseJoin_phaseFst_phaseSnd] at hadd
    have hm1 : 1 ≤ max 1 (max ‖phaseFst z‖ ‖phaseSnd z‖) := le_max_left _ _
    have hm2 : ‖phaseFst z‖ ≤ max 1 (max ‖phaseFst z‖ ‖phaseSnd z‖) :=
      (le_max_left _ _).trans (le_max_right _ _)
    have hm3 : ‖phaseSnd z‖ ≤ max 1 (max ‖phaseFst z‖ ‖phaseSnd z‖) :=
      (le_max_right _ _).trans (le_max_right _ _)
    linarith
  have hpow : (1 + ‖z‖) ^ k ≤ 3 ^ k * (1 + ‖phaseFst z‖ ^ k + ‖phaseSnd z‖ ^ k) := by
    calc (1 + ‖z‖) ^ k ≤ (3 * max 1 (max ‖phaseFst z‖ ‖phaseSnd z‖)) ^ k :=
          pow_le_pow_left₀ (by positivity) hz k
      _ = 3 ^ k * (max 1 (max ‖phaseFst z‖ ‖phaseSnd z‖)) ^ k := mul_pow _ _ k
      _ ≤ 3 ^ k * (1 + ‖phaseFst z‖ ^ k + ‖phaseSnd z‖ ^ k) := by
          gcongr
          rcases le_total 1 (max ‖phaseFst z‖ ‖phaseSnd z‖) with hm | hm
          · rw [max_eq_right hm]
            rcases le_total ‖phaseFst z‖ ‖phaseSnd z‖ with h' | h'
            · rw [max_eq_right h']; linarith [pow_nonneg (norm_nonneg (phaseFst z)) k]
            · rw [max_eq_left h']; linarith [pow_nonneg (norm_nonneg (phaseSnd z)) k]
          · rw [max_eq_left hm, one_pow]
            linarith [pow_nonneg (norm_nonneg (phaseFst z)) k,
              pow_nonneg (norm_nonneg (phaseSnd z)) k]
  calc (1 + ‖z‖) ^ k * ‖wignerTau τ u v z‖
      ≤ 3 ^ k * (1 + ‖phaseFst z‖ ^ k + ‖phaseSnd z‖ ^ k) * ‖wignerTau τ u v z‖ := by
        gcongr
    _ = 3 ^ k * (‖wignerTau τ u v z‖ + ‖phaseFst z‖ ^ k * ‖wignerTau τ u v z‖ +
          ‖phaseSnd z‖ ^ k * ‖wignerTau τ u v z‖) := by ring
    _ ≤ 3 ^ k * (C₀ + C₁ + C₂) := by
        gcongr
        · simpa using h0 z
        · simpa using h1 z
        · simpa using h2 z

private theorem finset_sup_seminorm_le_sum {ι 𝕜 E : Type*} [SeminormedRing 𝕜] [AddCommGroup E]
    [Module 𝕜 E] (s : Finset ι) (p : ι → Seminorm 𝕜 E) (x : E) :
    (s.sup p) x ≤ ∑ i ∈ s, p i x := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sup_insert, Seminorm.sup_apply, Finset.sum_insert ha]
    exact max_le (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ apply_nonneg _ _))
      (ih.trans (le_add_of_nonneg_left (apply_nonneg _ _)))

/-- `wignerTau τ u v` is continuous on phase space `CoordinateSpace (n + n)`. -/
@[fun_prop]
theorem continuous_wignerTau {n : ℕ} (τ : ℝ) (u v : 𝓢(CoordinateSpace n, ℂ)) :
    Continuous (wignerTau τ u v) := by
  let F := wignerKernelSchwartz τ u v
  let k : ℕ := (volume : Measure (CoordinateSpace n)).integrablePower
  let M : ℝ := 2 ^ k * ∑ m ∈ Finset.Iic (k, 0), SchwartzMap.seminorm ℂ m.1 m.2 F
  have hbd : ∀ (z : CoordinateSpace (n + n)) (t : CoordinateSpace n),
      ‖(𝐞 (-⟪t, phaseSnd z⟫) : ℂ) * F (phaseFst z, t)‖ ≤ M * (1 + ‖t‖) ^ (-(k : ℝ)) :=
    fun z t ↦ by
      rw [norm_mul, Circle.norm_coe, one_mul]
      let slice := SchwartzMap.sliceRightCLM ℂ (phaseFst z) F
      have h := slice.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (k, 0)) le_rfl le_rfl t
      rw [norm_iteratedFDeriv_zero, SchwartzMap.sliceRightCLM_apply] at h
      have hsup : (Finset.Iic (k, 0)).sup
            (fun m : ℕ × ℕ ↦ SchwartzMap.seminorm ℂ m.1 m.2) slice ≤
          ∑ m ∈ Finset.Iic (k, 0), SchwartzMap.seminorm ℂ m.1 m.2 F :=
        (finset_sup_seminorm_le_sum (𝕜 := ℂ) (Finset.Iic (k, 0))
          (fun m : ℕ × ℕ ↦ SchwartzMap.seminorm ℂ m.1 m.2) slice).trans <|
          Finset.sum_le_sum fun (m : ℕ × ℕ) _ ↦
            SchwartzMap.seminorm_sliceRightCLM_le F m.1 m.2 (phaseFst z)
      have hpos : (0 : ℝ) < (1 + ‖t‖) ^ (k : ℝ) := by positivity
      rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv, le_div_iff₀ hpos, Real.rpow_natCast]
      calc ‖F (phaseFst z, t)‖ * (1 + ‖t‖) ^ k
          = (1 + ‖t‖) ^ k * ‖F (phaseFst z, t)‖ := mul_comm _ _
        _ ≤ 2 ^ k * (Finset.Iic (k, 0)).sup
              (fun m : ℕ × ℕ ↦ SchwartzMap.seminorm ℂ m.1 m.2) slice := h
        _ ≤ M := by dsimp only [M]; gcongr
  have hcont := continuous_of_dominated
    (F := fun z t ↦ (𝐞 (-⟪t, phaseSnd z⟫) : ℂ) * F (phaseFst z, t))
    (fun z ↦ (by fun_prop : Continuous fun t ↦
      (𝐞 (-⟪t, phaseSnd z⟫) : ℂ) * F (phaseFst z, t)).aestronglyMeasurable)
    (fun z ↦ .of_forall (hbd z))
    ((Measure.integrable_pow_neg_integrablePower volume).const_mul M)
    (.of_forall fun t ↦ by fun_prop)
  convert hcont using 1
  ext z; simp [wignerTau, F]

/-- `wignerTau τ u v` multiplied by any polynomial weight `(1 + ‖z‖)^m` is integrable. -/
theorem integrable_one_add_norm_pow_mul_wignerTau {n : ℕ} (τ : ℝ)
    (u v : 𝓢(CoordinateSpace n, ℂ)) (m : ℕ) :
    Integrable (fun z : CoordinateSpace (n + n) ↦
      (1 + ‖z‖) ^ m * ‖wignerTau τ u v z‖) := by
  let k : ℕ := (volume : Measure (CoordinateSpace (n + n))).integrablePower
  obtain ⟨C, hC0, hC⟩ := exists_one_add_norm_pow_mul_norm_wignerTau_le τ u v (m + k)
  refine ((Measure.integrable_pow_neg_integrablePower volume).const_mul C).mono'
    ((by fun_prop : Continuous fun z ↦
      (1 + ‖z‖) ^ m * ‖wignerTau τ u v z‖).aestronglyMeasurable) (.of_forall fun z ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity), Real.rpow_neg (by positivity), ← div_eq_mul_inv,
    le_div_iff₀ (by positivity), Real.rpow_natCast]
  calc (1 + ‖z‖) ^ m * ‖wignerTau τ u v z‖ * (1 + ‖z‖) ^ k
      = (1 + ‖z‖) ^ (m + k) * ‖wignerTau τ u v z‖ := by rw [pow_add]; ring
    _ ≤ C := hC z

/-- `wignerTau τ u v` is integrable on phase space. -/
theorem integrable_wignerTau {n : ℕ} (τ : ℝ) (u v : 𝓢(CoordinateSpace n, ℂ)) :
    Integrable (wignerTau τ u v) := by
  refine (integrable_one_add_norm_pow_mul_wignerTau τ u v 0).mono'
    (continuous_wignerTau τ u v).aestronglyMeasurable (.of_forall fun z ↦ by simp)

/-- For any measurable `f` with polynomial growth `‖f z‖ ≤ C (1 + ‖z‖)^m`,
`f * wignerTau τ u v` is integrable. -/
theorem integrable_mul_wignerTau_of_poly {n : ℕ} (τ : ℝ) (u v : 𝓢(CoordinateSpace n, ℂ))
    {f : CoordinateSpace (n + n) → ℂ} (hf : AEStronglyMeasurable f) {C : ℝ} {m : ℕ}
    (hbd : ∀ z, ‖f z‖ ≤ C * (1 + ‖z‖) ^ m) :
    Integrable (fun z ↦ f z * wignerTau τ u v z) := by
  refine ((integrable_one_add_norm_pow_mul_wignerTau τ u v m).const_mul (max C 0)).mono'
    (hf.mul (continuous_wignerTau τ u v).aestronglyMeasurable) (.of_forall fun z ↦ ?_)
  rw [norm_mul]
  calc ‖f z‖ * ‖wignerTau τ u v z‖
      ≤ (C * (1 + ‖z‖) ^ m) * ‖wignerTau τ u v z‖ := by gcongr; exact hbd z
    _ ≤ (max C 0 * (1 + ‖z‖) ^ m) * ‖wignerTau τ u v z‖ := by
        gcongr; exact le_max_left _ _
    _ = max C 0 * ((1 + ‖z‖) ^ m * ‖wignerTau τ u v z‖) := by ring

/-- At `τ = 1`, `wignerTau 1 u v (x, ζ) = 𝐞 ⟪x, ζ⟫ * 𝓕 u ζ * conj (v x)`. -/
theorem wignerTau_one_eq {n : ℕ} (u v : 𝓢(CoordinateSpace n, ℂ))
    (z : CoordinateSpace (n + n)) :
    wignerTau 1 u v z =
      (𝐞 ⟪phaseFst z, phaseSnd z⟫ : ℂ) * 𝓕 u (phaseSnd z) *
        starRingEnd ℂ (v (phaseFst z)) := by
  rw [wignerTau, SchwartzMap.fourier_coe, Real.fourier_eq]
  trans ∫ t : CoordinateSpace n,
      ((𝐞 ⟪phaseFst z, phaseSnd z⟫ : ℂ) * starRingEnd ℂ (v (phaseFst z))) *
        ((𝐞 (-⟪phaseFst z + t, phaseSnd z⟫) : ℂ) * u (phaseFst z + t))
  · refine integral_congr_ae (.of_forall fun t ↦ ?_)
    dsimp only
    have h0 : (1 : ℝ) - 1 = 0 := by norm_num
    rw [one_smul, h0, zero_smul, sub_zero]
    have he : (𝐞 (-⟪t, phaseSnd z⟫) : ℂ) =
        (𝐞 ⟪phaseFst z, phaseSnd z⟫ : ℂ) *
          (𝐞 (-⟪phaseFst z + t, phaseSnd z⟫) : ℂ) := by
      rw [← Circle.coe_mul, ← AddChar.map_add_eq_mul, inner_add_left]
      congr 2; ring
    rw [he]; ring
  · rw [integral_const_mul,
      integral_add_left_eq_self (f := fun y ↦ (𝐞 (-⟪y, phaseSnd z⟫) : ℂ) * u y)]
    simp only [Circle.smul_def, smul_eq_mul]; ring

/-- At `τ = 1`, the real part of `quadTau 1` matches the Kohn–Nirenberg quadratic form of any
uniform symbol `a ∈ S^m(ℝⁿ; ℂ → ℂ)`. -/
theorem re_quadTau_one_eq_quantize {n : ℕ} {m : ℝ} (a : Symbol n ℂ ℂ m) (ha : a.IsUniform)
    (u : 𝓢(CoordinateSpace n, ℂ)) :
    (∫ x, ⟪quantizeSchwartzValue a.coefficient u x, u x⟫_ℂ).re =
      (quadTau 1 (fun z ↦ a.coefficient (phaseFst z, (2 * π) • phaseSnd z) 1) u u).re := by
  let f : CoordinateSpace (n + n) → ℂ :=
    fun z ↦ a.coefficient (phaseFst z, (2 * π) • phaseSnd z) 1
  obtain ⟨C, hC0, hC⟩ := Symbol.isUniform_iff.1 ha [] []
  let M : ℕ := ⌈max m 0⌉₊
  have hf_bd (z : CoordinateSpace (n + n)) :
      ‖f z‖ ≤ (C * (2 * π) ^ M) * (1 + ‖z‖) ^ M := by
    have h0 := hC (phaseFst z) ((2 * π) • phaseSnd z)
    simp only [mixedDeriv_nil_nil, List.length_nil, Nat.cast_zero, sub_zero] at h0
    have h1 : ‖f z‖ ≤ C * (1 + ‖(2 * π) • phaseSnd z‖ ^ 2) ^ (m / 2) := by
      simpa [f] using ((a.coefficient (phaseFst z, (2 * π) • phaseSnd z)).le_opNorm 1).trans
        (by simpa using h0)
    have h2 : (1 + ‖(2 * π) • phaseSnd z‖ ^ 2) ^ (m / 2) ≤
        (2 * π) ^ M * (1 + ‖z‖) ^ M := by
      have h2π : (1 : ℝ) ≤ 2 * π := by linarith [Real.two_le_pi]
      have hsq : 1 + ‖(2 * π) • phaseSnd z‖ ^ 2 ≤ ((2 * π) * (1 + ‖z‖)) ^ 2 := by
        rw [norm_smul, Real.norm_of_nonneg Real.two_pi_pos.le, mul_pow]
        have hz := norm_phaseSnd_le z
        have hz2 : ‖phaseSnd z‖ ^ 2 ≤ ‖z‖ ^ 2 := by
          nlinarith [norm_nonneg (phaseSnd z), norm_nonneg z]
        have h2π2 : (1 : ℝ) ≤ (2 * π) ^ 2 := by nlinarith
        nlinarith [sq_nonneg (2 * π), norm_nonneg z]
      have hbase : (1 : ℝ) ≤ 1 + ‖(2 * π) • phaseSnd z‖ ^ 2 := by
        nlinarith [sq_nonneg ‖(2 * π) • phaseSnd z‖]
      calc (1 + ‖(2 * π) • phaseSnd z‖ ^ 2) ^ (m / 2)
          ≤ (1 + ‖(2 * π) • phaseSnd z‖ ^ 2) ^ ((M : ℝ) / 2) :=
            Real.rpow_le_rpow_of_exponent_le hbase
              (by linarith [Nat.le_ceil (max m 0), le_max_left m 0])
        _ ≤ (((2 * π) * (1 + ‖z‖)) ^ 2) ^ ((M : ℝ) / 2) :=
            Real.rpow_le_rpow (by positivity) hsq (by positivity)
        _ = ((2 * π) * (1 + ‖z‖)) ^ (M : ℝ) := by
            rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]; ring_nf
        _ = (2 * π) ^ M * (1 + ‖z‖) ^ M := by rw [Real.rpow_natCast, mul_pow]
    exact h1.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h2 hC0)
  have hf_cont : Continuous f :=
    ((ContinuousLinearMap.apply ℂ ℂ (1 : ℂ)).continuous.comp
      (a.contDiff_coefficient.continuous.comp (by fun_prop)))
  have hint := integrable_mul_wignerTau_of_poly 1 u u hf_cont.aestronglyMeasurable hf_bd
  have hconj : starRingEnd ℂ (∫ x, ⟪quantizeSchwartzValue a.coefficient u x, u x⟫_ℂ) =
      quadTau 1 f u u := by
    rw [quadTau, integral_phaseSpace_eq_double hint, ← integral_conj]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [RCLike.inner_apply, map_mul, starRingEnd_self_apply, quantizeSchwartzValue_def,
      ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun ζ ↦ ?_)
    dsimp only
    rw [wignerTau_one_eq, phaseFst_phaseJoin, phaseSnd_phaseJoin, Circle.smul_def, smul_eq_mul,
      real_inner_comm ζ x]
    have hlin : a.coefficient (x, (2 * π) • ζ) (𝓕 u ζ) =
        a.coefficient (x, (2 * π) • ζ) 1 * 𝓕 u ζ := by
      have := (a.coefficient (x, (2 * π) • ζ)).map_smul (𝓕 u ζ) (1 : ℂ)
      simpa [smul_eq_mul, mul_comm] using this
    rw [hlin]; dsimp only [f]; rw [phaseFst_phaseJoin, phaseSnd_phaseJoin]; ring
  rw [← Complex.conj_re, hconj]

/-- At `τ = 1/2`, the Wigner distribution satisfies `conj(W_{1/2}(u, v) z) = W_{1/2}(v, u) z`. -/
theorem starRingEnd_wignerHalf {n : ℕ} (u v : 𝓢(CoordinateSpace n, ℂ))
    (z : CoordinateSpace (n + n)) :
    starRingEnd ℂ (wignerTau (1 / 2) u v z) = wignerTau (1 / 2) v u z := by
  rw [wignerTau, wignerTau, ← integral_conj, ← integral_neg_eq_self]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  simp only [map_mul, starRingEnd_self_apply, ← Circle.coe_inv_eq_conj,
    ← AddChar.map_neg_eq_inv, inner_neg_left, neg_neg, smul_neg,
    show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, sub_neg_eq_add, ← sub_eq_add_neg]
  ring

/-- At `τ = 1/2`, the diagonal Wigner distribution `W_{1/2}(u, u)` is real-valued. -/
theorem im_wignerHalf_self {n : ℕ} (u : 𝓢(CoordinateSpace n, ℂ))
    (z : CoordinateSpace (n + n)) :
    (wignerTau (1 / 2) u u z).im = 0 :=
  Complex.conj_eq_iff_im.1 (starRingEnd_wignerHalf u u z)

/-- At `τ = 1/2`, integrating `W_{1/2}(u, v)` over phase space gives `∫ u(x) conj(v(x)) dx`. -/
theorem quadTau_half_one {n : ℕ} (u v : 𝓢(CoordinateSpace n, ℂ)) :
    quadTau (1 / 2) (fun _ ↦ 1) u v = ∫ x, u x * starRingEnd ℂ (v x) := by
  rw [quadTau, show (fun z ↦ (1 : ℂ) * wignerTau (1 / 2) u v z) = wignerTau (1 / 2) u v from
    funext fun _ ↦ one_mul _, integral_phaseSpace_eq_double (integrable_wignerTau (1 / 2) u v)]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  have hinv := fourierInv_fourier_eq (E := 𝓢(CoordinateSpace n, ℂ)) (F := 𝓢(CoordinateSpace n, ℂ))
    (SchwartzMap.sliceRightCLM ℂ x (wignerKernelSchwartz (1 / 2) u v))
  have h0 := congrArg (fun g : 𝓢(CoordinateSpace n, ℂ) ↦ g 0) hinv
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq, SchwartzMap.sliceRightCLM_apply,
    wignerKernelSchwartz_apply] at h0
  simp only [smul_zero, add_zero, sub_zero, inner_zero_right, AddChar.map_zero_eq_one,
    one_smul] at h0
  simpa only [wignerTau_eq_fourier_slice, phaseFst_phaseJoin, phaseSnd_phaseJoin,
    SchwartzMap.fourier_coe] using h0

/-- At `τ = 1/2`, `quadTau (1/2) 1 u u = ‖u‖_{L²}²`. -/
theorem quadTau_half_one_self {n : ℕ} (u : 𝓢(CoordinateSpace n, ℂ)) :
    quadTau (1 / 2) (fun _ ↦ 1) u u =
      (‖u.toLp 2 (volume : Measure (CoordinateSpace n))‖ ^ 2 : ℂ) := by
  rw [quadTau_half_one, ← Complex.ofReal_pow, ← Lp.integral_norm_sq_eq_norm_sq]
  have hof : ∫ x : CoordinateSpace n,
      ((‖u.toLp 2 (volume : Measure (CoordinateSpace n)) x‖ ^ 2 : ℝ) : ℂ) =
      ((∫ x : CoordinateSpace n,
        ‖u.toLp 2 (volume : Measure (CoordinateSpace n)) x‖ ^ 2 : ℝ) : ℂ) :=
    integral_ofReal
  rw [← hof]
  refine integral_congr_ae ?_
  filter_upwards [u.coeFn_toLp (p := 2) (by norm_num) volume] with x hx
  rw [hx, mul_comm, Complex.conj_mul', Complex.ofReal_pow]

end WignerTau

end TauCeti.Symbol
