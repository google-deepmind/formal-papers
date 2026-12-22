module

public import PaperLib.Analysis.MvPolynomial.ComplexSphericalHarmonic.Basic
public import PaperLib.Analysis.MvPolynomial.ComplexSphericalHarmonic.SphericalBasis
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Geometry.Sphere.LinearIsometry

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-!
# Round Dirac Operator on $S^3$: Frame Flows, Symmetry, and Biharmonic Realization

Differential round Dirac operator on $S^3 \subset \mathbb{C}^2$ via left-invariant orthonormal
frame flows, formal $L^2$-symmetry, polynomial biharmonic spinor realization with the exact
$(D_0 + 1)^2$ algebraic identity, and bridging to spherical evaluation `complexSphereEval 2`.

## Main declarations

* `SphereThreeDirac.S3Point`, `SphereThreeDirac.sphereMeasure3`, `SphereThreeDirac.rotFlow1`,
  `SphereThreeDirac.rotFlow2`, `SphereThreeDirac.rotFlow3`, `SphereThreeDirac.rotFlow`,
  `SphereThreeDirac.measurePreserving_rotFlow`, `SphereThreeDirac.HasFlowDeriv`,
  `SphereThreeDirac.diracZeroDiffOp`, `SphereThreeDirac.diracDiffOp`,
  `SphereThreeDirac.isSymmetric_diracDiffOp`.
* `SphereThreeDirac.Poly4`, `SphereThreeDirac.PolySpinor`, `SphereThreeDirac.polyM1`,
  `SphereThreeDirac.polyMp`, `SphereThreeDirac.polyMm`, `SphereThreeDirac.eulerPolyOp`,
  `SphereThreeDirac.diracZeroPolyOp`, `SphereThreeDirac.diracPolyOp`,
  `SphereThreeDirac.diracZeroPolyOp_add_id_sq_apply`, `SphereThreeDirac.BiharmonicSpinor`,
  `SphereThreeDirac.biharmonicSpinor_eq_sup_eigenspaces`, `SphereThreeDirac.sphereSpinorEval`,
  `SphereThreeDirac.polyFlowDeriv`, `SphereThreeDirac.spinorPolyFlowDeriv`,
  `SphereThreeDirac.hasFlowDeriv_sphereSpinorEval`,
  `SphereThreeDirac.diracDiffOp_sphereSpinorEval`.

## References

* Sanchita Sharma, *Second-Jet Equivariant $η$ Separations on Lens Spaces*, arXiv:2606.06403
  (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal MvPolynomial

namespace SphereThreeDirac

/-! ### Section 1: Ambient $S^3$, Left-Invariant Frame Flows, and Round Dirac Symmetry -/

section FrameFlowsAndDirac

/-- Points of the unit $3$-sphere $S^3 \subset \mathbb{C}^2$. -/
abbrev S3Point : Type := Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1

/-- Unnormalized spherical surface measure on $S^3 \subset \mathbb{C}^2$. -/
def sphereMeasure3 : Measure S3Point := (volume : Measure (EuclideanSpace ℂ (Fin 2))).toSphere

theorem sphereMeasure3_def :
    sphereMeasure3 = (volume : Measure (EuclideanSpace ℂ (Fin 2))).toSphere := by rfl

scoped instance instIsOpenPosMeasureSphereMeasure3 : sphereMeasure3.IsOpenPosMeasure := by
  rw [sphereMeasure3_def]; infer_instance

scoped instance instIsFiniteMeasureSphereMeasure3 : IsFiniteMeasure sphereMeasure3 := by
  refine ⟨?_⟩; rw [sphereMeasure3_def, Measure.toSphere_apply_univ]
  exact ENNReal.mul_lt_top (by simp) measure_ball_lt_top

private lemma ofReal_normSq (z : ℂ) : (Complex.normSq z : ℂ) = z * starRingEnd ℂ z :=
  Complex.ext (by simp [Complex.normSq_apply]) (by simp; ring)

private def mkIsometryFin2 (α : Type*) (inv : α → α) (hinv : ∀ a, inv (inv a) = a)
    (f : α → ℂ → ℂ → ℂ × ℂ)
    (hadd : ∀ a z₁ z₂ w₁ w₂, f a (z₁ + w₁) (z₂ + w₂) =
      ((f a z₁ z₂).1 + (f a w₁ w₂).1, (f a z₁ z₂).2 + (f a w₁ w₂).2))
    (hsmul : ∀ a (c : ℝ) z₁ z₂, f a ((c : ℂ) * z₁) ((c : ℂ) * z₂) =
      ((c : ℂ) * (f a z₁ z₂).1, (c : ℂ) * (f a z₁ z₂).2))
    (hleft : ∀ a z₁ z₂, f (inv a) (f a z₁ z₂).1 (f a z₁ z₂).2 = (z₁, z₂))
    (hnorm : ∀ a z₁ z₂, Complex.normSq (f a z₁ z₂).1 + Complex.normSq (f a z₁ z₂).2 =
      Complex.normSq z₁ + Complex.normSq z₂)
    (a : α) : EuclideanSpace ℂ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin 2) where
  toFun z := WithLp.toLp 2 ![((f a (z 0) (z 1)).1), ((f a (z 0) (z 1)).2)]
  invFun z := WithLp.toLp 2 ![((f (inv a) (z 0) (z 1)).1), ((f (inv a) (z 0) (z 1)).2)]
  map_add' x y := by ext i; fin_cases i <;> simp [hadd]
  map_smul' c x := by ext i; fin_cases i <;> simp [Complex.real_smul, hsmul]
  left_inv z := by ext i; fin_cases i <;> simp [hleft]
  right_inv z := by
    ext i; have h := hleft (inv a) (z 0) (z 1); rw [hinv] at h; fin_cases i <;> simp [h]
  norm_map' z := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simpa [Complex.normSq_eq_norm_sq] using hnorm a (z 0) (z 1)

private def mkDiagIsometry2 (α : Type*) (inv : α → α) (hinv : ∀ a, inv (inv a) = a)
    (d1 d2 : α → ℂ) (hd1 : ∀ a, d1 (inv a) * d1 a = 1) (hd2 : ∀ a, d2 (inv a) * d2 a = 1)
    (hn1 : ∀ a, Complex.normSq (d1 a) = 1) (hn2 : ∀ a, Complex.normSq (d2 a) = 1) (a : α) :
    EuclideanSpace ℂ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin 2) :=
  mkIsometryFin2 α inv hinv (fun a z₁ z₂ ↦ (d1 a * z₁, d2 a * z₂))
    (fun _ _ _ _ _ ↦ by ext <;> ring) (fun _ _ _ _ ↦ by ext <;> dsimp <;> ring)
    (fun a _ _ ↦ by
      ext <;> dsimp <;> [rw [← mul_assoc, hd1, one_mul]; rw [← mul_assoc, hd2, one_mul]])
    (fun a _ _ ↦ by simp [map_mul, hn1, hn2]) a

private def mkRot23 (u v : ℂ) (hu : u * starRingEnd ℂ u = 1)
    (huv : u + starRingEnd ℂ v = 0) (t : ℝ) :
    EuclideanSpace ℂ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin 2) :=
  mkIsometryFin2 ℝ Neg.neg neg_neg
    (fun t z₁ z₂ ↦ ((Real.cos t : ℂ) * z₁ + u * (Real.sin t : ℂ) * z₂,
      v * (Real.sin t : ℂ) * z₁ + (Real.cos t : ℂ) * z₂))
    (fun _ _ _ _ _ ↦ by ext <;> ring) (fun _ _ _ _ ↦ by ext <;> dsimp <;> ring)
    (fun t z₁ z₂ ↦ by
      have hsc : (Real.cos t : ℂ) ^ 2 + (Real.sin t : ℂ) ^ 2 = 1 := by
        exact_mod_cast Real.cos_sq_add_sin_sq t
      have hsuv : starRingEnd ℂ u + v = 0 := by simpa using congrArg (starRingEnd ℂ) huv
      have huv' : u * v = -1 := by linear_combination u * hsuv - hu
      ext <;> dsimp <;> simp only [Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
      · linear_combination z₁ * hsc - (Real.sin t : ℂ) ^ 2 * z₁ * huv'
      · linear_combination z₂ * hsc - (Real.sin t : ℂ) ^ 2 * z₂ * huv')
    (fun t z₁ z₂ ↦ by
      apply Complex.ofReal_inj.mp; dsimp only
      simp only [Complex.ofReal_add, ofReal_normSq, map_add, map_mul, Complex.conj_ofReal]
      have hsc : (Real.cos t : ℂ) ^ 2 + (Real.sin t : ℂ) ^ 2 = 1 := by
        exact_mod_cast Real.cos_sq_add_sin_sq t
      have h1 : starRingEnd ℂ v = -u := eq_neg_of_add_eq_zero_right huv
      have h2 : starRingEnd ℂ u = -v :=
        eq_neg_of_add_eq_zero_left (by simpa using congrArg (starRingEnd ℂ) huv)
      have huv' : u * v = -1 := by rw [h2] at hu; linear_combination -hu
      rw [h1, h2]; linear_combination (z₁ * starRingEnd ℂ z₁ + z₂ * starRingEnd ℂ z₂) * hsc -
        (Real.sin t : ℂ) ^ 2 * (z₁ * starRingEnd ℂ z₁ + z₂ * starRingEnd ℂ z₂) * huv') t

private lemma normSq_cexp_mul_I (t : ℝ) :
    Complex.normSq (Complex.exp ((t : ℂ) * Complex.I)) = 1 := by
  rw [Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I, one_pow]

/-- First left-invariant flow on $\mathbb{C}^2$: $t \mapsto (e^{it} z_1, e^{-it} z_2)$. -/
def rotFlow1 (t : ℝ) : EuclideanSpace ℂ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin 2) :=
  mkDiagIsometry2 ℝ Neg.neg neg_neg (fun t ↦ Complex.exp ((t : ℂ) * Complex.I))
    (fun t ↦ Complex.exp (-((t : ℂ) * Complex.I)))
    (fun _ ↦ by rw [← Complex.exp_add]; simp) (fun _ ↦ by rw [← Complex.exp_add]; simp)
    normSq_cexp_mul_I (fun t ↦ by simpa [Complex.ofReal_neg] using normSq_cexp_mul_I (-t)) t

@[simp] theorem rotFlow1_apply_zero (t : ℝ) (z : EuclideanSpace ℂ (Fin 2)) :
    rotFlow1 t z 0 = Complex.exp ((t : ℂ) * Complex.I) * z 0 := by rfl

@[simp] theorem rotFlow1_apply_one (t : ℝ) (z : EuclideanSpace ℂ (Fin 2)) :
    rotFlow1 t z 1 = Complex.exp (-((t : ℂ) * Complex.I)) * z 1 := by rfl

/-- Second left-invariant flow on $\mathbb{C}^2$:
$t \mapsto (\cos t\,z_1 - \sin t\,z_2, \sin t\,z_1 + \cos t\,z_2)$. -/
def rotFlow2 (t : ℝ) : EuclideanSpace ℂ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin 2) :=
  mkRot23 (-1) 1 (by simp) (by simp) t

@[simp] theorem rotFlow2_apply_zero (t : ℝ) (z : EuclideanSpace ℂ (Fin 2)) :
    rotFlow2 t z 0 = (Real.cos t : ℂ) * z 0 - (Real.sin t : ℂ) * z 1 := by
  change (Real.cos t : ℂ) * z 0 + (-1 : ℂ) * (Real.sin t : ℂ) * z 1 = _; ring

@[simp] theorem rotFlow2_apply_one (t : ℝ) (z : EuclideanSpace ℂ (Fin 2)) :
    rotFlow2 t z 1 = (Real.sin t : ℂ) * z 0 + (Real.cos t : ℂ) * z 1 := by
  change (1 : ℂ) * (Real.sin t : ℂ) * z 0 + (Real.cos t : ℂ) * z 1 = _; ring

/-- Third left-invariant flow on $\mathbb{C}^2$:
$t \mapsto (\cos t\,z_1 + i \sin t\,z_2, i \sin t\,z_1 + \cos t\,z_2)$. -/
def rotFlow3 (t : ℝ) : EuclideanSpace ℂ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin 2) :=
  mkRot23 Complex.I Complex.I (by simp) (by simp) t

@[simp] theorem rotFlow3_apply_zero (t : ℝ) (z : EuclideanSpace ℂ (Fin 2)) :
    rotFlow3 t z 0 = (Real.cos t : ℂ) * z 0 + Complex.I * (Real.sin t : ℂ) * z 1 := by rfl

@[simp] theorem rotFlow3_apply_one (t : ℝ) (z : EuclideanSpace ℂ (Fin 2)) :
    rotFlow3 t z 1 = Complex.I * (Real.sin t : ℂ) * z 0 + (Real.cos t : ℂ) * z 1 := by rfl

/-- Indexed family of the three left-invariant orthonormal frame flows on $\mathbb{C}^2$. -/
def rotFlow (a : Fin 3) (t : ℝ) : EuclideanSpace ℂ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin 2) :=
  match a with | 0 => rotFlow1 t | 1 => rotFlow2 t | 2 => rotFlow3 t

@[simp] theorem rotFlow_zero_idx (t : ℝ) : rotFlow 0 t = rotFlow1 t := by rfl

@[simp] theorem rotFlow_one_idx (t : ℝ) : rotFlow 1 t = rotFlow2 t := by rfl

@[simp] theorem rotFlow_two_idx (t : ℝ) : rotFlow 2 t = rotFlow3 t := by rfl

theorem rotFlow_zero (a : Fin 3) :
    rotFlow a 0 = LinearIsometryEquiv.refl ℝ (EuclideanSpace ℂ (Fin 2)) := by
  fin_cases a <;> ext z i <;> fin_cases i <;> simp

theorem rotFlow_add (a : Fin 3) (s t : ℝ) :
    rotFlow a (s + t) = (rotFlow a t).trans (rotFlow a s) := by
  fin_cases a <;> ext z i <;> fin_cases i <;> dsimp [rotFlow]
  · simp [add_mul, Complex.exp_add]; ring
  · simp [add_mul, Complex.exp_add]; ring
  · simp [Real.cos_add, Real.sin_add]; ring
  · simp [Real.sin_add, Real.cos_add]; ring
  · simp [Real.cos_add, Real.sin_add]; ring_nf; rw [Complex.I_sq]; ring
  · simp [Real.sin_add, Real.cos_add]; ring_nf; rw [Complex.I_sq]; ring

theorem measurePreserving_rotFlow (a : Fin 3) (t : ℝ) :
    MeasurePreserving (fun ζ : S3Point ↦ rotFlow a t • ζ) sphereMeasure3 sphereMeasure3 := by
  have hfn : (fun ζ : S3Point ↦ rotFlow a t • ζ) =
      Subtype.map (rotFlow a t) (fun x hx ↦ by simpa using hx) := by ext ζ i; simp
  refine ⟨(continuous_induced_rng.mpr ?_).measurable, ?_⟩
  · change Continuous (fun ζ : S3Point ↦ ((rotFlow a t • ζ : S3Point) : EuclideanSpace ℂ (Fin 2)))
    simp only [LinearIsometryEquiv.coe_smul_unitSphere]
    exact (rotFlow a t).continuous.comp continuous_subtypeVal
  · rw [sphereMeasure3_def, hfn, (rotFlow a t).map_toSphere,
      (rotFlow a t).measurePreserving.map_eq]

theorem continuous_rotFlow_smul (a : Fin 3) :
    Continuous (fun p : ℝ × S3Point ↦ rotFlow a p.1 • p.2) := by
  refine continuous_induced_rng.mpr ?_
  change Continuous (fun q : ℝ × S3Point ↦ ((rotFlow a q.1 • q.2 : S3Point) :
    EuclideanSpace ℂ (Fin 2)))
  have hz (i : Fin 2) : Continuous (fun q : ℝ × S3Point ↦ (q.2 : EuclideanSpace ℂ (Fin 2)) i) :=
    (EuclideanSpace.proj i).continuous.comp (continuous_subtypeVal.comp continuous_snd)
  have hfst : Continuous (fun q : ℝ × S3Point ↦ q.1) := continuous_fst
  have ht := Complex.continuous_ofReal.comp hfst
  have hc := Complex.continuous_ofReal.comp (Real.continuous_cos.comp hfst)
  have hs := Complex.continuous_ofReal.comp (Real.continuous_sin.comp hfst)
  rw [show (fun q : ℝ × S3Point ↦ ((rotFlow a q.1 • q.2 : S3Point) : EuclideanSpace ℂ (Fin 2))) =
    fun q ↦ WithLp.toLp 2 (fun i : Fin 2 ↦ rotFlow a q.1 (q.2 : EuclideanSpace ℂ (Fin 2)) i) by
      ext q i; simp]
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  match a, i with
  | 0, 0 => simpa [rotFlow, Pi.mul_def] using
      (Complex.continuous_exp.comp (ht.mul continuous_const)).mul (hz 0)
  | 0, 1 => simpa [rotFlow, Pi.mul_def, Pi.neg_def] using
      (Complex.continuous_exp.comp (ht.mul continuous_const).neg).mul (hz 1)
  | 1, 0 => simpa [rotFlow, Pi.mul_def, Pi.sub_def] using (hc.mul (hz 0)).sub (hs.mul (hz 1))
  | 1, 1 => simpa [rotFlow, Pi.mul_def, Pi.add_def] using (hs.mul (hz 0)).add (hc.mul (hz 1))
  | 2, 0 => simpa [rotFlow, Pi.mul_def, Pi.add_def] using
      (hc.mul (hz 0)).add ((continuous_const.mul hs).mul (hz 1))
  | 2, 1 => simpa [rotFlow, Pi.mul_def, Pi.add_def] using
      ((continuous_const.mul hs).mul (hz 0)).add (hc.mul (hz 1))

/-- Flow-derivative predicate along the three left-invariant frame flows on $S^3$. -/
def HasFlowDeriv (ψ : S3Point → ℂ × ℂ) (dψ : Fin 3 → S3Point → ℂ × ℂ) : Prop :=
  ∀ (a : Fin 3) (ζ : S3Point), HasDerivAt (fun t : ℝ ↦ ψ (rotFlow a t • ζ)) (dψ a ζ) 0

theorem hasFlowDeriv_def (ψ : S3Point → ℂ × ℂ) (dψ : Fin 3 → S3Point → ℂ × ℂ) :
    HasFlowDeriv ψ dψ ↔ ∀ a ζ, HasDerivAt (fun t : ℝ ↦ ψ (rotFlow a t • ζ)) (dψ a ζ) 0 := by rfl

theorem HasFlowDeriv.hasDerivAt {ψ : S3Point → ℂ × ℂ} {dψ : Fin 3 → S3Point → ℂ × ℂ}
    (h : HasFlowDeriv ψ dψ) (a : Fin 3) (ζ : S3Point) :
    HasDerivAt (fun t : ℝ ↦ ψ (rotFlow a t • ζ)) (dψ a ζ) 0 := h a ζ

theorem HasFlowDeriv.hasDerivAt_at {ψ : S3Point → ℂ × ℂ} {dψ : Fin 3 → S3Point → ℂ × ℂ}
    (h : HasFlowDeriv ψ dψ) (a : Fin 3) (t : ℝ) (ζ : S3Point) :
    HasDerivAt (fun s : ℝ ↦ ψ (rotFlow a s • ζ)) (dψ a (rotFlow a t • ζ)) t := by
  have hc := (h a (rotFlow a t • ζ)).scomp_of_eq t
    ((hasDerivAt_id t).sub_const t) (sub_self t).symm
  rw [one_smul] at hc
  refine hc.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)
  change ψ (rotFlow a s • ζ) = ψ (rotFlow a (s - t) • (rotFlow a t • ζ))
  congr 1; ext i; simp only [LinearIsometryEquiv.coe_smul_unitSphere]
  simpa [sub_add_cancel] using congrArg
    (fun e : EuclideanSpace ℂ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin 2) ↦
      e (ζ : EuclideanSpace ℂ (Fin 2)) i) (rotFlow_add a (s - t) t)

theorem HasFlowDeriv.add {ψ φ : S3Point → ℂ × ℂ} {dψ dφ : Fin 3 → S3Point → ℂ × ℂ}
    (hψ : HasFlowDeriv ψ dψ) (hφ : HasFlowDeriv φ dφ) :
    HasFlowDeriv (ψ + φ) (dψ + dφ) := fun a ζ ↦ (hψ a ζ).add (hφ a ζ)

theorem HasFlowDeriv.sub {ψ φ : S3Point → ℂ × ℂ} {dψ dφ : Fin 3 → S3Point → ℂ × ℂ}
    (hψ : HasFlowDeriv ψ dψ) (hφ : HasFlowDeriv φ dφ) :
    HasFlowDeriv (ψ - φ) (dψ - dφ) := fun a ζ ↦ (hψ a ζ).sub (hφ a ζ)

theorem HasFlowDeriv.smul (c : ℂ) {ψ : S3Point → ℂ × ℂ} {dψ : Fin 3 → S3Point → ℂ × ℂ}
    (hψ : HasFlowDeriv ψ dψ) : HasFlowDeriv (c • ψ) (fun a ζ ↦ c • dψ a ζ) :=
  fun a ζ ↦ (hψ a ζ).const_smul c

/-- Zero-shifted differential Dirac operator $D_0$ on $S^3$. -/
def diracZeroDiffOp (dψ : Fin 3 → S3Point → ℂ × ℂ) (ζ : S3Point) : ℂ × ℂ :=
  (-Complex.I * (dψ 0 ζ).1 - Complex.I * ((dψ 1 ζ).2 + Complex.I * (dψ 2 ζ).2),
   -Complex.I * ((dψ 1 ζ).1 - Complex.I * (dψ 2 ζ).1) + Complex.I * (dψ 0 ζ).2)

theorem diracZeroDiffOp_def (dψ : Fin 3 → S3Point → ℂ × ℂ) (ζ : S3Point) :
    diracZeroDiffOp dψ ζ =
      (-Complex.I * (dψ 0 ζ).1 - Complex.I * ((dψ 1 ζ).2 + Complex.I * (dψ 2 ζ).2),
       -Complex.I * ((dψ 1 ζ).1 - Complex.I * (dψ 2 ζ).1) + Complex.I * (dψ 0 ζ).2) := by rfl

@[simp] theorem diracZeroDiffOp_fst (dψ : Fin 3 → S3Point → ℂ × ℂ) (ζ : S3Point) :
    (diracZeroDiffOp dψ ζ).1 =
      -Complex.I * (dψ 0 ζ).1 - Complex.I * ((dψ 1 ζ).2 + Complex.I * (dψ 2 ζ).2) := by rfl

@[simp] theorem diracZeroDiffOp_snd (dψ : Fin 3 → S3Point → ℂ × ℂ) (ζ : S3Point) :
    (diracZeroDiffOp dψ ζ).2 =
      -Complex.I * ((dψ 1 ζ).1 - Complex.I * (dψ 2 ζ).1) + Complex.I * (dψ 0 ζ).2 := by rfl

/-- Genuine differential round Dirac operator $D = D_0 + \frac{3}{2} I$ on $S^3$. -/
def diracDiffOp (dψ : Fin 3 → S3Point → ℂ × ℂ) (ψ : S3Point → ℂ × ℂ) (ζ : S3Point) : ℂ × ℂ :=
  diracZeroDiffOp dψ ζ + (3 / 2 : ℂ) • ψ ζ

theorem diracDiffOp_def (dψ : Fin 3 → S3Point → ℂ × ℂ) (ψ : S3Point → ℂ × ℂ) (ζ : S3Point) :
    diracDiffOp dψ ψ ζ = diracZeroDiffOp dψ ζ + (3 / 2 : ℂ) • ψ ζ := by rfl

@[simp] theorem diracDiffOp_fst (dψ : Fin 3 → S3Point → ℂ × ℂ) (ψ : S3Point → ℂ × ℂ)
    (ζ : S3Point) : (diracDiffOp dψ ψ ζ).1 = -Complex.I * (dψ 0 ζ).1 -
      Complex.I * ((dψ 1 ζ).2 + Complex.I * (dψ 2 ζ).2) + (3 / 2 : ℂ) * (ψ ζ).1 := by rfl

@[simp] theorem diracDiffOp_snd (dψ : Fin 3 → S3Point → ℂ × ℂ) (ψ : S3Point → ℂ × ℂ)
    (ζ : S3Point) : (diracDiffOp dψ ψ ζ).2 = -Complex.I * ((dψ 1 ζ).1 -
      Complex.I * (dψ 2 ζ).1) + Complex.I * (dψ 0 ζ).2 + (3 / 2 : ℂ) * (ψ ζ).2 := by rfl

private lemma compact_integrable {u : S3Point → ℂ} (hu : Continuous u) :
    Integrable u sphereMeasure3 :=
  hu.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma exists_norm_bound {u : S3Point → ℂ} (hu : Continuous u) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ζ : S3Point, ‖u ζ‖ ≤ C :=
  let ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hu.continuousOn
  ⟨max C 0, le_max_right _ _, fun ζ ↦ (hC ζ (mem_univ ζ)).trans (le_max_left _ _)⟩

private lemma integral_flow_ibp (a : Fin 3) (c : ℂ) {f g df dg : S3Point → ℂ}
    (hf : Continuous f) (hg : Continuous g) (hdf : Continuous df) (hdg : Continuous dg)
    (hfd : ∀ ζ t, HasDerivAt (fun s ↦ f (rotFlow a s • ζ)) (df (rotFlow a t • ζ)) t)
    (hgd : ∀ ζ t, HasDerivAt (fun s ↦ g (rotFlow a s • ζ)) (dg (rotFlow a t • ζ)) t) :
    Integrable (fun ζ ↦ c * (star (df ζ) * g ζ + star (f ζ) * dg ζ)) sphereMeasure3 ∧
      ∫ ζ, c * (star (df ζ) * g ζ + star (f ζ) * dg ζ) ∂sphereMeasure3 = 0 := by
  let F' : ℝ → S3Point → ℂ := fun t ζ ↦
    star (df (rotFlow a t • ζ)) * g (rotFlow a t • ζ) +
      star (f (rotFlow a t • ζ)) * dg (rotFlow a t • ζ)
  have hfc (t : ℝ) : Continuous (fun ζ : S3Point ↦ rotFlow a t • ζ) :=
    (continuous_rotFlow_smul a).comp (continuous_const.prodMk continuous_id)
  obtain ⟨Cf, hCf0, hCf⟩ := exists_norm_bound hf; obtain ⟨Cg, _, hCg⟩ := exists_norm_bound hg
  obtain ⟨Cdf, hCdf0, hCdf⟩ := exists_norm_bound hdf
  obtain ⟨Cdg, _, hCdg⟩ := exists_norm_bound hdg
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds (0 : ℝ) one_pos)
    (Filter.Eventually.of_forall fun t ↦
      ((continuous_star.comp (hf.comp (hfc t))).mul (hg.comp (hfc t))).aestronglyMeasurable)
    (compact_integrable ((continuous_star.comp (hf.comp (hfc 0))).mul (hg.comp (hfc 0))))
    (((continuous_star.comp (hdf.comp (hfc 0))).mul (hg.comp (hfc 0))).add
      ((continuous_star.comp (hf.comp (hfc 0))).mul (hdg.comp (hfc 0)))).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ζ t _ ↦ (norm_add_le _ _).trans <| by
      simpa [F'] using add_le_add (mul_le_mul (hCdf _) (hCg _) (norm_nonneg _) hCdf0)
        (mul_le_mul (hCf _) (hCdg _) (norm_nonneg _) hCf0))
    (integrable_const _) (Filter.Eventually.of_forall fun ζ t _ ↦ (hfd ζ t).star.mul (hgd ζ t))).2
  have hconst : (fun n : ℝ ↦ ∫ ζ, ((star ∘ f ∘ fun ζ ↦ rotFlow a n • ζ) *
      g ∘ fun ζ ↦ rotFlow a n • ζ) ζ ∂sphereMeasure3) =
      fun _ ↦ ∫ ζ, star (f ζ) * g ζ ∂sphereMeasure3 := by
    ext t
    have hme : ⇑(rotFlow a t).unitSphereIsometryEquiv.toHomeomorph =
        fun ζ : S3Point ↦ rotFlow a t • ζ := by ext ζ i; simp
    simpa [hme] using (show MeasurePreserving _ sphereMeasure3 sphereMeasure3 by
      simpa [hme] using measurePreserving_rotFlow a t).integral_comp
      (rotFlow a t).unitSphereIsometryEquiv.toHomeomorph.toMeasurableEquiv.measurableEmbedding
      (fun ζ ↦ star (f ζ) * g ζ)
  have hval := hmain.unique (by rw [hconst]; exact hasDerivAt_const 0 _)
  have h0 : ∀ ζ : S3Point, rotFlow a 0 • ζ = ζ := fun ζ ↦ Subtype.ext <| by simp [rotFlow_zero]
  simp only [Function.comp_apply, h0] at hval
  exact ⟨compact_integrable (continuous_const.mul (((continuous_star.comp hdf).mul hg).add
    ((continuous_star.comp hf).mul hdg))), by rw [integral_const_mul, hval, mul_zero]⟩

private lemma continuous_diracDiffOp {ψ : S3Point → ℂ × ℂ} {dψ : Fin 3 → S3Point → ℂ × ℂ}
    (hψ : Continuous ψ) (hdψ : ∀ a, Continuous (dψ a)) :
    Continuous (fun ζ ↦ diracDiffOp dψ ψ ζ) := by
  have h1 a := continuous_fst.comp (hdψ a); have h2 a := continuous_snd.comp (hdψ a)
  exact (((continuous_const.mul (h1 0)).sub (continuous_const.mul
    ((h2 1).add (continuous_const.mul (h2 2))))).prodMk ((continuous_const.mul
      ((h1 1).sub (continuous_const.mul (h1 2)))).add (continuous_const.mul (h2 0)))).add
    (hψ.const_smul (3 / 2 : ℂ))

/-- Formal $L^2(S^3)$ symmetry of the differential round Dirac operator `diracDiffOp`. -/
theorem isSymmetric_diracDiffOp
    {ψ φ : S3Point → ℂ × ℂ} {dψ dφ : Fin 3 → S3Point → ℂ × ℂ}
    (hψ_cont : Continuous ψ) (hφ_cont : Continuous φ)
    (hdψ_cont : ∀ a, Continuous (dψ a)) (hdφ_cont : ∀ a, Continuous (dφ a))
    (hψ : HasFlowDeriv ψ dψ) (hφ : HasFlowDeriv φ dφ) :
    ∫ ζ, (star (ψ ζ).1 * (diracDiffOp dφ φ ζ).1 +
        star (ψ ζ).2 * (diracDiffOp dφ φ ζ).2) ∂sphereMeasure3 =
      ∫ ζ, (star (diracDiffOp dψ ψ ζ).1 * (φ ζ).1 +
        star (diracDiffOp dψ ψ ζ).2 * (φ ζ).2) ∂sphereMeasure3 := by
  have cψ₁ := continuous_fst.comp hψ_cont; have cψ₂ := continuous_snd.comp hψ_cont
  have cφ₁ := continuous_fst.comp hφ_cont; have cφ₂ := continuous_snd.comp hφ_cont
  have cdψ₁ a := continuous_fst.comp (hdψ_cont a); have cdψ₂ a := continuous_snd.comp (hdψ_cont a)
  have cdφ₁ a := continuous_fst.comp (hdφ_cont a); have cdφ₂ a := continuous_snd.comp (hdφ_cont a)
  have df (p : ℂ × ℂ →L[ℝ] ℂ) a {u du} (hu : HasFlowDeriv u du) ζ t :
      HasDerivAt (fun s ↦ p (u (rotFlow a s • ζ))) (p (du a (rotFlow a t • ζ))) t :=
    p.hasFDerivAt.comp_hasDerivAt t (hu.hasDerivAt_at a t ζ)
  let p₁ := ContinuousLinearMap.fst ℝ ℂ ℂ; let p₂ := ContinuousLinearMap.snd ℝ ℂ ℂ
  have zadd {f g : S3Point → ℂ} (hf : Integrable f sphereMeasure3 ∧ ∫ ζ, f ζ ∂sphereMeasure3 = 0)
      (hg : Integrable g sphereMeasure3 ∧ ∫ ζ, g ζ ∂sphereMeasure3 = 0) :
      Integrable (fun ζ ↦ f ζ + g ζ) sphereMeasure3 ∧ ∫ ζ, (f ζ + g ζ) ∂sphereMeasure3 = 0 :=
    ⟨hf.1.add hg.1, (integral_add hf.1 hg.1).trans (by rw [hf.2, hg.2, add_zero])⟩
  have hsum := (zadd (zadd (zadd (zadd (zadd
    (integral_flow_ibp 0 (-Complex.I) cψ₁ cφ₁ (cdψ₁ 0) (cdφ₁ 0) (df p₁ 0 hψ) (df p₁ 0 hφ))
    (integral_flow_ibp 0 Complex.I cψ₂ cφ₂ (cdψ₂ 0) (cdφ₂ 0) (df p₂ 0 hψ) (df p₂ 0 hφ)))
    (integral_flow_ibp 1 (-Complex.I) cψ₁ cφ₂ (cdψ₁ 1) (cdφ₂ 1) (df p₁ 1 hψ) (df p₂ 1 hφ)))
    (integral_flow_ibp 1 (-Complex.I) cψ₂ cφ₁ (cdψ₂ 1) (cdφ₁ 1) (df p₂ 1 hψ) (df p₁ 1 hφ)))
    (integral_flow_ibp 2 1 cψ₁ cφ₂ (cdψ₁ 2) (cdφ₂ 2) (df p₁ 2 hψ) (df p₂ 2 hφ)))
    (integral_flow_ibp 2 (-1) cψ₂ cφ₁ (cdψ₂ 2) (cdφ₁ 2) (df p₂ 2 hψ) (df p₁ 2 hφ))).2
  have hpt : ∀ ζ : S3Point, (star (ψ ζ).1 * (diracDiffOp dφ φ ζ).1 +
        star (ψ ζ).2 * (diracDiffOp dφ φ ζ).2) - (star (diracDiffOp dψ ψ ζ).1 * (φ ζ).1 +
        star (diracDiffOp dψ ψ ζ).2 * (φ ζ).2) =
      -Complex.I * (star (dψ 0 ζ).1 * (φ ζ).1 + star (ψ ζ).1 * (dφ 0 ζ).1) +
        Complex.I * (star (dψ 0 ζ).2 * (φ ζ).2 + star (ψ ζ).2 * (dφ 0 ζ).2) +
        -Complex.I * (star (dψ 1 ζ).1 * (φ ζ).2 + star (ψ ζ).1 * (dφ 1 ζ).2) +
        -Complex.I * (star (dψ 1 ζ).2 * (φ ζ).1 + star (ψ ζ).2 * (dφ 1 ζ).1) +
        1 * (star (dψ 2 ζ).1 * (φ ζ).2 + star (ψ ζ).1 * (dφ 2 ζ).2) +
        -1 * (star (dψ 2 ζ).2 * (φ ζ).1 + star (ψ ζ).2 * (dφ 2 ζ).1) := fun ζ ↦ by
    simp only [diracDiffOp_fst, diracDiffOp_snd, star_add, star_sub, star_mul',
      Complex.star_def, map_neg, Complex.conj_I, map_div₀, map_ofNat]
    ring_nf; rw [Complex.I_sq]; ring
  have cdL := continuous_diracDiffOp hφ_cont hdφ_cont
  have cdR := continuous_diracDiffOp hψ_cont hdψ_cont
  exact sub_eq_zero.mp ((integral_sub
    (compact_integrable (((continuous_star.comp cψ₁).mul (continuous_fst.comp cdL)).add
      ((continuous_star.comp cψ₂).mul (continuous_snd.comp cdL))))
    (compact_integrable (((continuous_star.comp (continuous_fst.comp cdR)).mul cφ₁).add
      ((continuous_star.comp (continuous_snd.comp cdR)).mul cφ₂)))).symm.trans
    ((integral_congr_ae (Filter.Eventually.of_forall hpt)).trans hsum))

end FrameFlowsAndDirac

/-! ### Section 2: Biharmonic Polynomial Spinor Realization and $(D_0 + 1)^2$ Identity -/

section PolyDiracRealization

open MvPolynomial

/-- Polynomial algebra in `(z₁, z₂, w₁, w₂)` over `ℂ`. -/
abbrev Poly4 : Type := MvPolynomial (Fin 2 ⊕ Fin 2) ℂ

/-- Polynomial spinors `(p₁, p₂)` over `ℂ`. -/
abbrev PolySpinor : Type := Poly4 × Poly4

private def xDer (i j : Fin 2 ⊕ Fin 2) : Poly4 →ₗ[ℂ] Poly4 :=
  LinearMap.mulLeft ℂ (X i) ∘ₗ (pderiv j).toLinearMap

private lemma xDer_apply (i j : Fin 2 ⊕ Fin 2) (p : Poly4) : xDer i j p = X i * pderiv j p := rfl

private lemma xDer_mul (i j : Fin 2 ⊕ Fin 2) (p q : Poly4) :
    xDer i j (p * q) = p * xDer i j q + xDer i j p * q := by
  simp only [xDer_apply, pderiv_mul]; ring

private lemma xDer_comp (i j k l : Fin 2 ⊕ Fin 2) (p : Poly4) :
    xDer i j (xDer k l p) =
      (if j = k then xDer i l p else 0) + X i * X k * pderiv j (pderiv l p) := by
  simp only [xDer_apply, pderiv_mul, pderiv_X, Pi.single_apply, eq_comm]
  split_ifs with h <;> simp [h] <;> ring

/-- First-component diagonal Dirac polynomial operator $M_1 = -i L_1$. -/
def polyM1 : Poly4 →ₗ[ℂ] Poly4 :=
  xDer (Sum.inl 0) (Sum.inl 0) - xDer (Sum.inr 0) (Sum.inr 0) -
    xDer (Sum.inl 1) (Sum.inl 1) + xDer (Sum.inr 1) (Sum.inr 1)

theorem polyM1_def :
    polyM1 = LinearMap.mulLeft ℂ (X (Sum.inl 0)) ∘ₗ (pderiv (Sum.inl 0)).toLinearMap -
      LinearMap.mulLeft ℂ (X (Sum.inr 0)) ∘ₗ (pderiv (Sum.inr 0)).toLinearMap -
      LinearMap.mulLeft ℂ (X (Sum.inl 1)) ∘ₗ (pderiv (Sum.inl 1)).toLinearMap +
      LinearMap.mulLeft ℂ (X (Sum.inr 1)) ∘ₗ (pderiv (Sum.inr 1)).toLinearMap := by rfl

@[simp] theorem polyM1_apply (p : Poly4) :
    polyM1 p = X (Sum.inl 0) * pderiv (Sum.inl 0) p - X (Sum.inr 0) * pderiv (Sum.inr 0) p -
      X (Sum.inl 1) * pderiv (Sum.inl 1) p + X (Sum.inr 1) * pderiv (Sum.inr 1) p := by
  rw [polyM1_def]; simp

/-- Raising/off-diagonal polynomial operator $M_+ = -i(L_2 + i L_3)$. -/
def polyMp : Poly4 →ₗ[ℂ] Poly4 :=
  (2 * Complex.I) • (xDer (Sum.inl 1) (Sum.inl 0) - xDer (Sum.inr 0) (Sum.inr 1))

theorem polyMp_def :
    polyMp = (2 * Complex.I) •
      (LinearMap.mulLeft ℂ (X (Sum.inl 1)) ∘ₗ (pderiv (Sum.inl 0)).toLinearMap -
       LinearMap.mulLeft ℂ (X (Sum.inr 0)) ∘ₗ (pderiv (Sum.inr 1)).toLinearMap) := by rfl

@[simp] theorem polyMp_apply (p : Poly4) :
    polyMp p = (2 * Complex.I) •
      (X (Sum.inl 1) * pderiv (Sum.inl 0) p - X (Sum.inr 0) * pderiv (Sum.inr 1) p) := by
  rw [polyMp_def]; simp

/-- Lowering/off-diagonal polynomial operator $M_- = -i(L_2 - i L_3)$. -/
def polyMm : Poly4 →ₗ[ℂ] Poly4 :=
  (2 * Complex.I) • (xDer (Sum.inr 1) (Sum.inr 0) - xDer (Sum.inl 0) (Sum.inl 1))

theorem polyMm_def :
    polyMm = (2 * Complex.I) •
      (LinearMap.mulLeft ℂ (X (Sum.inr 1)) ∘ₗ (pderiv (Sum.inr 0)).toLinearMap -
       LinearMap.mulLeft ℂ (X (Sum.inl 0)) ∘ₗ (pderiv (Sum.inl 1)).toLinearMap) := by rfl

@[simp] theorem polyMm_apply (p : Poly4) :
    polyMm p = (2 * Complex.I) •
      (X (Sum.inr 1) * pderiv (Sum.inr 0) p - X (Sum.inl 0) * pderiv (Sum.inl 1) p) := by
  rw [polyMm_def]; simp

/-- Total Euler degree operator $E = \sum_i X_i \partial_i$ on `Poly4`. -/
def eulerPolyOp : Poly4 →ₗ[ℂ] Poly4 := ∑ i : Fin 2 ⊕ Fin 2, xDer i i

theorem eulerPolyOp_def :
    eulerPolyOp =
      ∑ i : Fin 2 ⊕ Fin 2, LinearMap.mulLeft ℂ (X i) ∘ₗ (pderiv i).toLinearMap := by rfl

@[simp] theorem eulerPolyOp_apply (p : Poly4) :
    eulerPolyOp p = ∑ i : Fin 2 ⊕ Fin 2, X i * pderiv i p := by rw [eulerPolyOp_def]; simp

theorem eulerPolyOp_eq_smul_of_isBihomogeneous {j k : ℕ} {p : Poly4}
    (hp : MvPolynomial.IsBihomogeneous j k p) : eulerPolyOp p = ((j + k : ℂ)) • p := by
  rw [eulerPolyOp_apply, hp.isHomogeneous.sum_X_mul_pderiv,
    ← Nat.cast_smul_eq_nsmul ℂ, Nat.cast_add]

private lemma xDer_inl_mem_bihom {j k : ℕ} {p : Poly4} (r₁ r₂ : Fin 2)
    (hp : IsBihomogeneous j k p) :
    xDer (Sum.inl r₁) (Sum.inl r₂) p ∈ bihomogeneousSubmodule 2 j k := by
  rw [mem_bihomogeneousSubmodule_iff]; rcases j with _ | j
  · have h0 : pderiv (Sum.inl r₂) p = 0 := by
      rw [p.as_sum, map_sum]; exact Finset.sum_eq_zero fun s hs ↦ by
        simp [pderiv_monomial, Finset.sum_eq_zero_iff.mp (hp s hs).1 r₂ (Finset.mem_univ r₂)]
    rw [xDer_apply, h0, mul_zero]; exact fun _ hs ↦ by simp at hs
  · simpa [xDer_apply, add_comm 1] using (isBihomogeneous_X_inl r₁).mul (hp.pderiv_inl r₂)

private lemma xDer_inr_mem_bihom {j k : ℕ} {p : Poly4} (r₁ r₂ : Fin 2)
    (hp : IsBihomogeneous j k p) :
    xDer (Sum.inr r₁) (Sum.inr r₂) p ∈ bihomogeneousSubmodule 2 j k := by
  rw [mem_bihomogeneousSubmodule_iff]; rcases k with _ | k
  · have h0 : pderiv (Sum.inr r₂) p = 0 := by
      rw [p.as_sum, map_sum]; exact Finset.sum_eq_zero fun s hs ↦ by
        simp [pderiv_monomial, Finset.sum_eq_zero_iff.mp (hp s hs).2 r₂ (Finset.mem_univ r₂)]
    rw [xDer_apply, h0, mul_zero]; exact fun _ hs ↦ by simp at hs
  · simpa [xDer_apply, add_comm 1] using (isBihomogeneous_X_inr r₁).mul (hp.pderiv_inr r₂)

private lemma complexLaplacian_xDer_comm_term (i j : Fin 2 ⊕ Fin 2) (p : Poly4) :
    complexLaplacian 2 (xDer i j p) = xDer i j (complexLaplacian 2 p) + ∑ r : Fin 2,
      ((if Sum.inr r = i then pderiv (Sum.inl r) (pderiv j p) else 0) +
       (if Sum.inl r = i then pderiv (Sum.inr r) (pderiv j p) else 0)) := by
  rw [complexLaplacian_apply, complexLaplacian_apply, xDer_apply]
  simp only [xDer_apply, map_sum]; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [pderiv_mul, map_add, pderiv_mul, pderiv_mul, pderiv_X, pderiv_X,
    pderiv_comm (Sum.inl r) j, pderiv_comm (Sum.inr r) j]
  simp only [Pi.single_apply, eq_comm]; split_ifs <;> simp [pderiv_comm] <;> ring

theorem polyM1_mem_biharmonic {j k : ℕ} {p : Poly4}
    (hp : p ∈ biharmonicSubmodule 2 j k) : polyM1 p ∈ biharmonicSubmodule 2 j k := by
  rw [mem_biharmonicSubmodule_iff] at hp ⊢
  refine ⟨mem_bihomogeneousSubmodule_iff.mp (Submodule.add_mem _ (Submodule.sub_mem _
    (Submodule.sub_mem _ (xDer_inl_mem_bihom 0 0 hp.1) (xDer_inr_mem_bihom 0 0 hp.1))
    (xDer_inl_mem_bihom 1 1 hp.1)) (xDer_inr_mem_bihom 1 1 hp.1)), ?_⟩
  simp only [polyM1, LinearMap.add_apply, LinearMap.sub_apply, map_add, map_sub,
    complexLaplacian_xDer_comm_term, Fin.sum_univ_two, hp.2, map_zero]; simp [pderiv_comm]

theorem polyMp_mem_biharmonic {j k : ℕ} {p : Poly4}
    (hp : p ∈ biharmonicSubmodule 2 j k) : polyMp p ∈ biharmonicSubmodule 2 j k := by
  rw [mem_biharmonicSubmodule_iff] at hp ⊢
  refine ⟨mem_bihomogeneousSubmodule_iff.mp (Submodule.smul_mem _ _ (Submodule.sub_mem _
    (xDer_inl_mem_bihom 1 0 hp.1) (xDer_inr_mem_bihom 0 1 hp.1))), ?_⟩
  simp only [polyMp, LinearMap.smul_apply, LinearMap.sub_apply, map_smul, map_sub,
    complexLaplacian_xDer_comm_term, Fin.sum_univ_two, hp.2, map_zero]; simp [pderiv_comm]

theorem polyMm_mem_biharmonic {j k : ℕ} {p : Poly4}
    (hp : p ∈ biharmonicSubmodule 2 j k) : polyMm p ∈ biharmonicSubmodule 2 j k := by
  rw [mem_biharmonicSubmodule_iff] at hp ⊢
  refine ⟨mem_bihomogeneousSubmodule_iff.mp (Submodule.smul_mem _ _ (Submodule.sub_mem _
    (xDer_inr_mem_bihom 1 0 hp.1) (xDer_inl_mem_bihom 0 1 hp.1))), ?_⟩
  simp only [polyMm, LinearMap.smul_apply, LinearMap.sub_apply, map_smul, map_sub,
    complexLaplacian_xDer_comm_term, Fin.sum_univ_two, hp.2, map_zero]; simp [pderiv_comm]

/-- Zero-shifted polynomial Dirac operator $D_0$ on `PolySpinor`. -/
def diracZeroPolyOp : PolySpinor →ₗ[ℂ] PolySpinor :=
  (polyM1.comp (LinearMap.fst ℂ Poly4 Poly4) + polyMp.comp (LinearMap.snd ℂ Poly4 Poly4)).prod
    (polyMm.comp (LinearMap.fst ℂ Poly4 Poly4) - polyM1.comp (LinearMap.snd ℂ Poly4 Poly4))

theorem diracZeroPolyOp_def :
    diracZeroPolyOp =
      (polyM1.comp (LinearMap.fst ℂ Poly4 Poly4) +
          polyMp.comp (LinearMap.snd ℂ Poly4 Poly4)).prod
        (polyMm.comp (LinearMap.fst ℂ Poly4 Poly4) -
          polyM1.comp (LinearMap.snd ℂ Poly4 Poly4)) := by rfl

@[simp] theorem diracZeroPolyOp_apply (p : PolySpinor) :
    diracZeroPolyOp p = (polyM1 p.1 + polyMp p.2, polyMm p.1 - polyM1 p.2) := by
  rw [diracZeroPolyOp_def]; rfl

/-- Full polynomial round Dirac operator $D = D_0 + \frac{3}{2} I$ on `PolySpinor`. -/
def diracPolyOp : PolySpinor →ₗ[ℂ] PolySpinor :=
  diracZeroPolyOp + (3 / 2 : ℂ) • (LinearMap.id : PolySpinor →ₗ[ℂ] PolySpinor)

theorem diracPolyOp_def :
    diracPolyOp =
      diracZeroPolyOp + (3 / 2 : ℂ) • (LinearMap.id : PolySpinor →ₗ[ℂ] PolySpinor) := by rfl

@[simp] theorem diracPolyOp_apply (p : PolySpinor) :
    diracPolyOp p = (polyM1 p.1 + polyMp p.2 + (3 / 2 : ℂ) • p.1,
      polyMm p.1 - polyM1 p.2 + (3 / 2 : ℂ) • p.2) := by rw [diracPolyOp_def]; rfl

private abbrev id4 : Poly4 →ₗ[ℂ] Poly4 := LinearMap.id

private abbrev idS : PolySpinor →ₗ[ℂ] PolySpinor := LinearMap.id

private lemma pdc (i j : Fin 2 ⊕ Fin 2) (p : Poly4) :
    pderiv i (pderiv j p) = pderiv j (pderiv i p) := pderiv_comm _ _ p

private lemma poly_casimir_comm (p : Poly4) :
    ((polyM1 + id4) (polyMp p) + polyMp (-polyM1 p + p) = 0) ∧
    (polyMm (polyM1 p + p) + (-polyM1 + id4) (polyMm p) = 0) := by
  constructor <;>
  · simp only [LinearMap.add_apply, LinearMap.neg_apply, id4, LinearMap.id_apply, polyM1, polyMp,
      polyMm, LinearMap.smul_apply, LinearMap.sub_apply, map_add, map_sub, map_smul, map_neg,
      xDer_comp]
    simp only [reduceCtorEq, Sum.inl.injEq, Sum.inr.injEq, zero_ne_one, one_ne_zero, ↓reduceIte,
      zero_add, xDer_apply, pdc (Sum.inr _) (Sum.inl _), pdc (Sum.inl 1) (Sum.inl 0),
      pdc (Sum.inr 1) (Sum.inr 0), Algebra.smul_def]; ring

private lemma poly_casimir_diag (p : Poly4) :
    ((polyM1 + id4) (polyM1 p + p) + polyMp (polyMm p) =
      (eulerPolyOp + id4) (eulerPolyOp p + p) - (4 : ℂ) • (normSqPoly 2 * complexLaplacian 2 p)) ∧
    (polyMm (polyMp p) + (-polyM1 + id4) (-polyM1 p + p) =
      (eulerPolyOp + id4) (eulerPolyOp p + p) -
        (4 : ℂ) • (normSqPoly 2 * complexLaplacian 2 p)) := by
  constructor <;>
  · simp only [LinearMap.add_apply, LinearMap.neg_apply, id4, LinearMap.id_apply, polyM1, polyMp,
      polyMm, eulerPolyOp, LinearMap.smul_apply, LinearMap.sub_apply, Fintype.sum_sum_type,
      Fin.sum_univ_two, map_add, map_sub, map_smul, map_neg, normSqPoly_def,
      complexLaplacian_apply, xDer_comp]
    simp only [reduceCtorEq, Sum.inl.injEq, Sum.inr.injEq, zero_ne_one, one_ne_zero, ↓reduceIte,
      zero_add, xDer_apply, pdc (Sum.inr _) (Sum.inl _), pdc (Sum.inl 1) (Sum.inl 0),
      pdc (Sum.inr 1) (Sum.inr 0), Algebra.smul_def, map_mul, map_ofNat]
    ring_nf; rw [← map_pow, Complex.I_sq, map_neg, map_one]; ring

/-- **Exact algebraic $(D_0 + 1)^2$ identity** on all polynomial spinors `(p₁, p₂)`:
`(D₀ + 1)^2 (p₁, p₂) = ((E + 1)^2 p₁ - 4 r^2 Δ_ℂ p₁, (E + 1)^2 p₂ - 4 r^2 Δ_ℂ p₂)`. -/
theorem diracZeroPolyOp_add_id_sq_apply (p : PolySpinor) :
    ((diracZeroPolyOp + (LinearMap.id : PolySpinor →ₗ[ℂ] PolySpinor)) ^ 2) p =
      (((eulerPolyOp + (LinearMap.id : Poly4 →ₗ[ℂ] Poly4)) ^ 2) p.1 -
          (4 : ℂ) • (normSqPoly 2 * complexLaplacian 2 p.1),
       ((eulerPolyOp + (LinearMap.id : Poly4 →ₗ[ℂ] Poly4)) ^ 2) p.2 -
          (4 : ℂ) • (normSqPoly 2 * complexLaplacian 2 p.2)) := by
  change (diracZeroPolyOp + idS) ((diracZeroPolyOp + idS) p) = _
  refine Prod.ext ?_ ?_
  · calc ((diracZeroPolyOp + idS) ((diracZeroPolyOp + idS) p)).1
      _ = ((polyM1 + id4) (polyM1 p.1 + p.1) + polyMp (polyMm p.1)) +
            ((polyM1 + id4) (polyMp p.2) + polyMp (-polyM1 p.2 + p.2)) := by
          simp only [LinearMap.add_apply, id4, idS, LinearMap.id_apply, diracZeroPolyOp_apply,
            Prod.fst_add, map_add, map_sub, map_neg]; ring
      _ = _ := by rw [(poly_casimir_diag p.1).1, (poly_casimir_comm p.2).1, add_zero]; rfl
  · calc ((diracZeroPolyOp + idS) ((diracZeroPolyOp + idS) p)).2
      _ = (polyMm (polyM1 p.1 + p.1) + (-polyM1 + id4) (polyMm p.1)) +
            (polyMm (polyMp p.2) + (-polyM1 + id4) (-polyM1 p.2 + p.2)) := by
          simp only [LinearMap.add_apply, LinearMap.neg_apply, id4, idS, LinearMap.id_apply,
            diracZeroPolyOp_apply, Prod.snd_add, map_add, map_sub, map_neg]; ring
      _ = _ := by rw [(poly_casimir_comm p.1).2, (poly_casimir_diag p.2).2, zero_add]; rfl

/-- Biharmonic spinor space `H_{j,k} × H_{j,k}` at bidegree `(j, k)`. -/
def BiharmonicSpinor (j k : ℕ) : Submodule ℂ PolySpinor :=
  (biharmonicSubmodule 2 j k).prod (biharmonicSubmodule 2 j k)

theorem BiharmonicSpinor_def (j k : ℕ) :
    BiharmonicSpinor j k = (biharmonicSubmodule 2 j k).prod (biharmonicSubmodule 2 j k) := by rfl

@[simp] theorem mem_BiharmonicSpinor_iff {j k : ℕ} {x : PolySpinor} :
    x ∈ BiharmonicSpinor j k ↔
      x.1 ∈ biharmonicSubmodule 2 j k ∧ x.2 ∈ biharmonicSubmodule 2 j k := by
  rw [BiharmonicSpinor_def]; rfl

theorem diracZeroPolyOp_mem_biharmonicSpinor {j k : ℕ} {x : PolySpinor}
    (hx : x ∈ BiharmonicSpinor j k) : diracZeroPolyOp x ∈ BiharmonicSpinor j k := by
  rw [mem_BiharmonicSpinor_iff] at hx ⊢; rw [diracZeroPolyOp_apply]
  exact ⟨Submodule.add_mem _ (polyM1_mem_biharmonic hx.1) (polyMp_mem_biharmonic hx.2),
    Submodule.sub_mem _ (polyMm_mem_biharmonic hx.1) (polyM1_mem_biharmonic hx.2)⟩

theorem diracPolyOp_mem_biharmonicSpinor {j k : ℕ} {x : PolySpinor}
    (hx : x ∈ BiharmonicSpinor j k) : diracPolyOp x ∈ BiharmonicSpinor j k := by
  rw [diracPolyOp_def]
  exact Submodule.add_mem _ (diracZeroPolyOp_mem_biharmonicSpinor hx) (Submodule.smul_mem _ _ hx)

theorem diracZeroPolyOp_add_id_sq_mem_biharmonicSpinor {j k : ℕ} {x : PolySpinor}
    (hx : x ∈ BiharmonicSpinor j k) :
    ((diracZeroPolyOp + (LinearMap.id : PolySpinor →ₗ[ℂ] PolySpinor)) ^ 2) x =
      (((j + k + 1 : ℂ) ^ 2)) • x := by
  rw [mem_BiharmonicSpinor_iff] at hx
  obtain ⟨h1bi, h1Δ⟩ := mem_biharmonicSubmodule_iff.mp hx.1
  obtain ⟨h2bi, h2Δ⟩ := mem_biharmonicSubmodule_iff.mp hx.2
  have he (p : Poly4) (hp : IsBihomogeneous j k p) :
      ((eulerPolyOp + id4) ^ 2) p = ((j + k + 1 : ℂ) ^ 2) • p := by
    change (eulerPolyOp + id4) (eulerPolyOp p + p) = _
    rw [eulerPolyOp_eq_smul_of_isBihomogeneous hp,
      show ((j + k : ℂ)) • p + p = ((j + k + 1 : ℂ)) • p by module, LinearMap.add_apply,
      map_smul, eulerPolyOp_eq_smul_of_isBihomogeneous hp, id4, LinearMap.id_apply, smul_smul, sq]
    module
  rw [diracZeroPolyOp_add_id_sq_apply, h1Δ, h2Δ, mul_zero, smul_zero, sub_zero, sub_zero,
    he x.1 h1bi, he x.2 h2bi]; exact Prod.ext rfl rfl

private lemma submodule_eq_sup_eigenspaces_of_sq {M : Type*} [AddCommGroup M] [Module ℂ M]
    (S : Submodule ℂ M) (T : M →ₗ[ℂ] M) (lam : ℂ) (hlam : 2 * lam ≠ 0)
    (hS : ∀ x ∈ S, T x ∈ S) (hsq : ∀ x ∈ S, (T ^ 2) x = (lam ^ 2) • x) :
    S = (S ⊓ LinearMap.ker (T - lam • LinearMap.id)) ⊔
        (S ⊓ LinearMap.ker (T + lam • LinearMap.id)) ∧
      Disjoint (S ⊓ LinearMap.ker (T - lam • LinearMap.id))
        (S ⊓ LinearMap.ker (T + lam • LinearMap.id)) := by
  refine ⟨le_antisymm (fun x hx ↦ ?_) (sup_le inf_le_left inf_le_left),
    Submodule.disjoint_def.mpr fun x hx1 hx2 ↦ ?_⟩
  · set xp := (2 * lam)⁻¹ • (T x + lam • x); set xm := (2 * lam)⁻¹ • (lam • x - T x)
    have hT2 : T (T x) = (lam ^ 2) • x := hsq x hx
    have h1 : (2 * lam)⁻¹ * lam ^ 2 = lam * ((2 * lam)⁻¹ * lam) := by ring
    have h2 : (2 * lam)⁻¹ * lam = lam * (2 * lam)⁻¹ := by ring
    refine Submodule.mem_sup.mpr ⟨xp, ⟨Submodule.smul_mem _ _ (Submodule.add_mem _ (hS x hx)
      (Submodule.smul_mem _ _ hx)), LinearMap.mem_ker.mpr <| by
        change T xp - lam • xp = 0; dsimp [xp]
        rw [map_smul, map_add, map_smul, hT2, smul_add, smul_smul, smul_add, smul_smul, h1, h2]
        module⟩, xm, ⟨Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.smul_mem _ _ hx)
      (hS x hx)), LinearMap.mem_ker.mpr <| by
        change T xm + lam • xm = 0; dsimp [xm]
        rw [map_smul, map_sub, map_smul, hT2, smul_sub, smul_smul, smul_sub, smul_smul, h1, h2]
        module⟩, by dsimp [xp, xm]; rw [← smul_add,
          show (T x + lam • x) + (lam • x - T x) = (2 * lam) • x by module,
          smul_smul, inv_mul_cancel₀ hlam, one_smul]⟩
  · have h1 : T x = lam • x := sub_eq_zero.mp (by simpa using LinearMap.mem_ker.mp hx1.2)
    have h2 : T x = (-lam) • x := by
      simpa [add_eq_zero_iff_eq_neg, ← neg_smul] using LinearMap.mem_ker.mp hx2.2
    exact (smul_eq_zero.mp (by rw [two_mul, add_smul]; nth_rw 1 [← h1]; rw [h2, neg_smul,
      neg_add_cancel])).resolve_left hlam

theorem biharmonicSpinor_eq_sup_eigenspaces (j k : ℕ) :
    BiharmonicSpinor j k =
      (BiharmonicSpinor j k ⊓
        LinearMap.ker (diracPolyOp - ((j + k : ℂ) + 3 / 2) • LinearMap.id)) ⊔
      (BiharmonicSpinor j k ⊓
        LinearMap.ker (diracPolyOp + ((j + k : ℂ) + 1 / 2) • LinearMap.id)) ∧
    Disjoint
      (BiharmonicSpinor j k ⊓
        LinearMap.ker (diracPolyOp - ((j + k : ℂ) + 3 / 2) • LinearMap.id))
      (BiharmonicSpinor j k ⊓
        LinearMap.ker (diracPolyOp + ((j + k : ℂ) + 1 / 2) • LinearMap.id)) := by
  set lam : ℂ := j + k + 1
  have hlam : 2 * lam ≠ 0 := mul_ne_zero two_ne_zero <| by
    change ((j : ℂ) + k + 1) ≠ 0; exact_mod_cast (show j + k + 1 ≠ 0 by omega)
  set T : PolySpinor →ₗ[ℂ] PolySpinor := diracZeroPolyOp + idS
  have hk1 : LinearMap.ker (T - lam • LinearMap.id) =
      LinearMap.ker (diracPolyOp - ((j + k : ℂ) + 3 / 2) • LinearMap.id) := by
    congr 1; apply LinearMap.ext; intro x; simp [T, diracPolyOp_def, lam]; module
  have hk2 : LinearMap.ker (T + lam • LinearMap.id) =
      LinearMap.ker (diracPolyOp + ((j + k : ℂ) + 1 / 2) • LinearMap.id) := by
    congr 1; apply LinearMap.ext; intro x; simp [T, diracPolyOp_def, lam]; module
  simpa [hk1, hk2] using submodule_eq_sup_eigenspaces_of_sq (BiharmonicSpinor j k) T lam hlam
    (fun x hx ↦ Submodule.add_mem _ (diracZeroPolyOp_mem_biharmonicSpinor hx) hx)
    (fun x hx ↦ diracZeroPolyOp_add_id_sq_mem_biharmonicSpinor hx)

/-- Spherical spinor evaluation `(p₁, p₂) ↦ (complexSphereEval 2 p₁, complexSphereEval 2 p₂)`. -/
def sphereSpinorEval : PolySpinor →ₗ[ℂ] C(S3Point, ℂ × ℂ) where
  toFun p := (complexSphereEval 2 p.1).prodMk (complexSphereEval 2 p.2)
  map_add' _ _ := by ext ζ <;> simp
  map_smul' _ _ := by ext ζ <;> simp

@[simp] theorem sphereSpinorEval_apply (p : PolySpinor) (ζ : S3Point) :
    sphereSpinorEval p ζ = (complexSphereEval 2 p.1 ζ, complexSphereEval 2 p.2 ζ) := by rfl

/-- Polynomial flow-derivative operator `L_a` (`a = 0, 1, 2`) on `Poly4`. -/
def polyFlowDeriv (a : Fin 3) : Poly4 →ₗ[ℂ] Poly4 :=
  match a with
  | 0 => Complex.I • polyM1 | 1 => (Complex.I / 2) • (polyMp + polyMm)
  | 2 => (1 / 2 : ℂ) • (polyMp - polyMm)

theorem polyFlowDeriv_def (a : Fin 3) : polyFlowDeriv a = match a with
    | 0 => Complex.I • polyM1 | 1 => (Complex.I / 2) • (polyMp + polyMm)
    | 2 => (1 / 2 : ℂ) • (polyMp - polyMm) := by rfl

private lemma polyFlowDeriv_mul (a : Fin 3) (p q : Poly4) :
    polyFlowDeriv a (p * q) = p * polyFlowDeriv a q + polyFlowDeriv a p * q := by
  have hm1 : polyM1 (p * q) = p * polyM1 q + polyM1 p * q := by
    simp only [polyM1, LinearMap.add_apply, LinearMap.sub_apply, xDer_mul]; ring
  have hmp : polyMp (p * q) = p * polyMp q + polyMp p * q := by
    simp only [polyMp, LinearMap.smul_apply, LinearMap.sub_apply, xDer_mul, smul_eq_C_mul]; ring
  have hmm : polyMm (p * q) = p * polyMm q + polyMm p * q := by
    simp only [polyMm, LinearMap.smul_apply, LinearMap.sub_apply, xDer_mul, smul_eq_C_mul]; ring
  fin_cases a <;> simp only [polyFlowDeriv, LinearMap.smul_apply, LinearMap.add_apply,
    LinearMap.sub_apply, hm1, hmp, hmm, smul_eq_C_mul] <;> ring

private lemma hasDerivAt_evalComplexConj_X_inl (a : Fin 3) (r : Fin 2) (ζ : S3Point) :
    HasDerivAt (fun t : ℝ ↦ evalComplexConj (rotFlow a t ↑ζ) (X (Sum.inl r)))
      (evalComplexConj ↑ζ (polyFlowDeriv a (X (Sum.inl r)))) 0 := by
  set z0 := (ζ : EuclideanSpace ℂ (Fin 2)) 0; set z1 := (ζ : EuclideanSpace ℂ (Fin 2)) 1
  have hcos : HasDerivAt (fun t : ℝ ↦ (Real.cos t : ℂ)) (0 : ℂ) 0 := by
    simpa using (Real.hasDerivAt_cos 0).ofReal_comp
  have hsin : HasDerivAt (fun t : ℝ ↦ (Real.sin t : ℂ)) (1 : ℂ) 0 := by
    simpa using (Real.hasDerivAt_sin 0).ofReal_comp
  have hexp1 : HasDerivAt (fun t : ℝ ↦ Complex.exp ((t : ℂ) * Complex.I)) Complex.I 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const Complex.I).cexp
  have hexp2 : HasDerivAt (fun t : ℝ ↦ Complex.exp (-((t : ℂ) * Complex.I))) (-Complex.I) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const Complex.I).neg.cexp
  fin_cases a <;> fin_cases r <;> dsimp only
  · exact ((hexp1.mul_const z0).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ by
      simp [rotFlow, z0])).congr_deriv (by simp [polyFlowDeriv, z0])
  · exact ((hexp2.mul_const z1).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ by
      simp [rotFlow, z1])).congr_deriv (by simp [polyFlowDeriv, z1])
  · exact (((hcos.mul_const z0).sub (hsin.mul_const z1)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ by simp [rotFlow, z0, z1])).congr_deriv
      (by simp [polyFlowDeriv, Algebra.smul_def, z1]; ring_nf; rw [Complex.I_sq]; ring)
  · exact (((hsin.mul_const z0).add (hcos.mul_const z1)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ by simp [rotFlow, z0, z1])).congr_deriv
      (by simp [polyFlowDeriv, Algebra.smul_def, z0]; ring_nf; rw [Complex.I_sq]; ring)
  · exact (((hcos.mul_const z0).add
      ((hsin.const_mul Complex.I).mul_const z1)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ by simp [rotFlow, z0, z1, mul_assoc])).congr_deriv
      (by simp [polyFlowDeriv, Algebra.smul_def, z1]; ring)
  · exact ((((hsin.const_mul Complex.I).mul_const z0).add
      (hcos.mul_const z1)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ by simp [rotFlow, z0, z1, mul_assoc])).congr_deriv
      (by simp [polyFlowDeriv, Algebra.smul_def, z0]; ring)

private lemma hasDerivAt_evalComplexConj_rotFlow (a : Fin 3) (p : Poly4) (ζ : S3Point) :
    HasDerivAt (fun t : ℝ ↦ evalComplexConj (rotFlow a t ↑ζ) p)
      (evalComplexConj ↑ζ (polyFlowDeriv a p)) 0 := by
  induction p using MvPolynomial.induction_on with
  | C c => simpa [show polyFlowDeriv a (C c) = 0 by fin_cases a <;> simp [polyFlowDeriv]]
      using hasDerivAt_const (0 : ℝ) c
  | add p q hp hq =>
    refine ((hp.add hq).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦
      (evalComplexConj (rotFlow a t ↑ζ)).map_add p q)).congr_deriv
      (by rw [(polyFlowDeriv a).map_add, map_add])
  | mul_X p s hp =>
    have h0 : (rotFlow a 0 : EuclideanSpace ℂ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin 2)) ↑ζ =
        ↑ζ := by simp [rotFlow_zero]
    have hX : HasDerivAt (fun t : ℝ ↦ evalComplexConj (rotFlow a t ↑ζ) (X s))
        (evalComplexConj ↑ζ (polyFlowDeriv a (X s))) 0 := by
      rcases s with r | r
      · exact hasDerivAt_evalComplexConj_X_inl a r ζ
      · refine ((hasDerivAt_evalComplexConj_X_inl a r ζ).star.congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun t ↦ by simp)).congr_deriv ?_
        fin_cases a <;> fin_cases r <;> simp [polyFlowDeriv, Algebra.smul_def, star_mul'] <;> ring
    have hprod := hp.mul hX; rw [h0] at hprod
    refine (hprod.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦
      (evalComplexConj (rotFlow a t ↑ζ)).map_mul p (X s))).congr_deriv
      (by simp only [polyFlowDeriv_mul, map_add, map_mul]; ring)

/-- Flow derivatives of polynomial spinors on $S^3$ via `polyFlowDeriv`. -/
def spinorPolyFlowDeriv (a : Fin 3) (p : PolySpinor) : PolySpinor :=
  (polyFlowDeriv a p.1, polyFlowDeriv a p.2)

theorem spinorPolyFlowDeriv_def (a : Fin 3) (p : PolySpinor) :
    spinorPolyFlowDeriv a p = (polyFlowDeriv a p.1, polyFlowDeriv a p.2) := by rfl

@[simp] theorem spinorPolyFlowDeriv_fst (a : Fin 3) (p : PolySpinor) :
    (spinorPolyFlowDeriv a p).1 = polyFlowDeriv a p.1 := by rfl

@[simp] theorem spinorPolyFlowDeriv_snd (a : Fin 3) (p : PolySpinor) :
    (spinorPolyFlowDeriv a p).2 = polyFlowDeriv a p.2 := by rfl

theorem hasFlowDeriv_sphereSpinorEval (p : PolySpinor) :
    HasFlowDeriv (sphereSpinorEval p) (fun a ↦ sphereSpinorEval (spinorPolyFlowDeriv a p)) :=
  fun a ζ ↦ by
    simpa only [sphereSpinorEval_apply, complexSphereEval_apply,
      LinearIsometryEquiv.coe_smul_unitSphere, spinorPolyFlowDeriv_fst, spinorPolyFlowDeriv_snd]
      using HasDerivAt.prodMk (hasDerivAt_evalComplexConj_rotFlow a p.1 ζ)
        (hasDerivAt_evalComplexConj_rotFlow a p.2 ζ)

theorem diracDiffOp_sphereSpinorEval (p : PolySpinor) (ζ : S3Point) :
    diracDiffOp (fun a ↦ sphereSpinorEval (spinorPolyFlowDeriv a p)) (sphereSpinorEval p) ζ =
      sphereSpinorEval (diracPolyOp p) ζ := by
  refine Prod.ext ?_ ?_ <;>
    · first | rw [diracDiffOp_fst, sphereSpinorEval_apply, diracPolyOp_apply] |
        rw [diracDiffOp_snd, sphereSpinorEval_apply, diracPolyOp_apply]
      simp only [sphereSpinorEval_apply, spinorPolyFlowDeriv_fst, spinorPolyFlowDeriv_snd,
        polyFlowDeriv, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply, map_smul,
        map_add, map_sub, smul_apply, add_apply,
        sub_apply, smul_eq_mul, complexSphereEval_apply]
      ring_nf; rw [Complex.I_sq]; ring

end PolyDiracRealization

end SphereThreeDirac
