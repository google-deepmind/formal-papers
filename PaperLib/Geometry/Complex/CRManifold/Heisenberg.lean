module

public import PaperLib.Geometry.SubRiemannian.CayleyHeisenberg.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Real-Analytic Lie Group Structure and CR Operators on the Heisenberg Group

This module equips `CRHeisenberg n` (carrying its Korányi–Cygan metric topology) with its canonical
real-analytic (`C^ω`) manifold and Lie group structures modeled on $\mathbb{R}^{2n+1}$ via the
global chart `CRHeisenberg.euclidCoords n`, specializes `CRHeisenberg 1` to $(z, t) \in \mathbb{C}
\times \mathbb{R}$ and the Korányi complex potential $u = t + i |z|^2$, and develops the
complexified left-invariant CR operators $X_j$, $Y_j$, $T$, $Z_j = \frac{1}{2}(X_j - i Y_j)$, and
$\overline{Z}_j = \frac{1}{2}(X_j + i Y_j)$ with their germ invariance, left-invariance, linearity,
Leibniz, power, quotient, and conjugation rules.

## Main declarations

- `CRHeisenberg.instChartedSpace`, `CRHeisenberg.instIsManifold`, `CRHeisenberg.instLieGroup`,
  `CRHeisenberg.euclidCoordsDiffeomorph`, `CRHeisenberg.measurePreserving_euclidCoords`.
- `CRHeisenberg.mk1`, `CRHeisenberg.zCoord`, `CRHeisenberg.complexPotential`,
  `CRHeisenberg.complexProdDiffeomorph`, `CRHeisenberg.measurePreserving_complexProd`.
- `CRHeisenberg.leftXC`, `CRHeisenberg.leftYC`, `CRHeisenberg.vertTC`, `CRHeisenberg.crZ`,
  `CRHeisenberg.crZBar`, `CRHeisenberg.crZ1`, `CRHeisenberg.crZBar1`.
- `CRHeisenberg.crZ_mul`, `CRHeisenberg.crZBar_mul`, `CRHeisenberg.crZ_pow`,
  `CRHeisenberg.crZBar_pow`, `CRHeisenberg.crZ_div`, `CRHeisenberg.crZBar_div`,
  `CRHeisenberg.star_crZ`, `CRHeisenberg.star_crZBar`, `CRHeisenberg.star_vertTC`.

## References

* Robin Timsit, *Moduli of Legendrian foliations and quadratic differentials in the Heisenberg
  group*, arXiv:2012.02694 (2020) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Manifold NNReal RealInnerProductSpace

namespace CRHeisenberg

/-! ### Real-Analytic Manifold and Lie Group Structure on `CRHeisenberg n` -/

section LieGroupStructure

variable {n : ℕ}
local notation:max "EuclidH" m:max => EuclideanSpace ℝ (Fin (2 * m + 1))

private lemma contDiff_euclideanSpace {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {d : ℕ} {k : ℕ∞ω} {g : X → EuclideanSpace ℝ (Fin d)} :
    ContDiff ℝ k g ↔ ∀ i : Fin d, ContDiff ℝ k (fun x ↦ g x i) := by
  rw [← (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).comp_contDiff_iff, contDiff_pi]; rfl

private lemma contDiff_euclidCoord {d : ℕ} {k : ℕ∞ω} (i : Fin d) :
    ContDiff ℝ k (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) :=
  contDiff_euclideanSpace.mp contDiff_id i

/-- Global Euclidean chart structure on `CRHeisenberg n` induced by `euclidCoords n`. -/
noncomputable instance instChartedSpace (n : ℕ) : ChartedSpace (EuclidH n) (CRHeisenberg n) :=
  (euclidCoords n).toOpenPartialHomeomorph.singletonChartedSpace (by simp)

@[simp] theorem chartAt_eq (p : CRHeisenberg n) :
    chartAt (EuclidH n) p = (euclidCoords n).toOpenPartialHomeomorph := rfl

/-- `CRHeisenberg n` is a real-analytic (`C^ω`) manifold modeled on `ℝ^{2n+1}`. -/
instance instIsManifold (n : ℕ) : IsManifold 𝓘(ℝ, EuclidH n) ω (CRHeisenberg n) :=
  (euclidCoords n).toOpenPartialHomeomorph.isManifold_singleton (by simp)

/-- The global chart `euclidCoords n` is `C^k` for every smoothness order `k : ℕ∞ω`. -/
theorem contMDiff_euclidCoords (n : ℕ) (k : ℕ∞ω) :
    ContMDiff 𝓘(ℝ, EuclidH n) 𝓘(ℝ, EuclidH n) k (euclidCoords n) :=
  contMDiff_iff.mpr ⟨(euclidCoords n).continuous,
    fun _ _ ↦ contDiffOn_id.congr fun v _ ↦ (euclidCoords n).apply_symm_apply v⟩

/-- The inverse global chart `(euclidCoords n).symm` is `C^k` for every `k : ℕ∞ω`. -/
theorem contMDiff_euclidCoords_symm (n : ℕ) (k : ℕ∞ω) :
    ContMDiff 𝓘(ℝ, EuclidH n) 𝓘(ℝ, EuclidH n) k (euclidCoords n).symm :=
  contMDiff_iff.mpr ⟨(euclidCoords n).symm.continuous,
    fun _ _ ↦ contDiffOn_id.congr fun v _ ↦ (euclidCoords n).apply_symm_apply v⟩

/-- Global Euclidean coordinate `C^k` diffeomorphism `CRHeisenberg n ≃ₘ^k ℝ^{2n+1}`. -/
noncomputable def euclidCoordsDiffeomorph (n : ℕ) (k : ℕ∞ω) :
    Diffeomorph 𝓘(ℝ, EuclidH n) 𝓘(ℝ, EuclidH n) (CRHeisenberg n) (EuclidH n) k where
  toEquiv := (euclidCoords n).toEquiv
  contMDiff_toFun := contMDiff_euclidCoords n k
  contMDiff_invFun := contMDiff_euclidCoords_symm n k

/-- Definitional unfolding of `euclidCoordsDiffeomorph`. -/
theorem euclidCoordsDiffeomorph_def (n : ℕ) (k : ℕ∞ω) :
    (euclidCoordsDiffeomorph n k).toEquiv = (euclidCoords n).toEquiv := rfl

@[simp, grind =] theorem euclidCoordsDiffeomorph_apply (n : ℕ) (k : ℕ∞ω) (p : CRHeisenberg n) :
    euclidCoordsDiffeomorph n k p = euclidCoords n p := rfl

@[simp, grind =] theorem euclidCoordsDiffeomorph_symm_apply (n : ℕ) (k : ℕ∞ω) (v : EuclidH n) :
    (euclidCoordsDiffeomorph n k).symm v = (euclidCoords n).symm v := rfl

@[simp] theorem euclidCoordsDiffeomorph_toHomeomorph (n : ℕ) (k : ℕ∞ω) :
    (euclidCoordsDiffeomorph n k).toHomeomorph = euclidCoords n := by ext p; rfl

/-- Pointwise `C^k` regularity on `CRHeisenberg n` is equivalent to `C^k` regularity in
`euclidCoords n`. -/
theorem contMDiffAt_iff_contDiffAt_euclidCoords {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {k : ℕ∞ω} {f : CRHeisenberg n → F} {p : CRHeisenberg n} :
    ContMDiffAt 𝓘(ℝ, EuclidH n) 𝓘(ℝ, F) k f p ↔
      ContDiffAt ℝ k (f ∘ (euclidCoords n).symm) (euclidCoords n p) := by
  refine ⟨fun hf ↦ ((((euclidCoords n).symm_apply_apply p).symm ▸ hf).comp (euclidCoords n p)
    (contMDiff_euclidCoords_symm n k).contMDiffAt).contDiffAt, fun hf ↦ ?_⟩
  rw [show f = (f ∘ (euclidCoords n).symm) ∘ euclidCoords n from
    funext fun q ↦ congrArg f ((euclidCoords n).symm_apply_apply q).symm]
  exact hf.contMDiffAt.comp p (contMDiff_euclidCoords n k).contMDiffAt

/-- Manifold differentiability of `f : CRHeisenberg n → F` at `p` is equivalent to Fréchet
differentiability in `euclidCoords n` at `euclidCoords n p`. -/
theorem mdifferentiableAt_iff_differentiableAt_euclidCoords {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : CRHeisenberg n → F} {p : CRHeisenberg n} :
    MDifferentiableAt 𝓘(ℝ, EuclidH n) 𝓘(ℝ, F) f p ↔
      DifferentiableAt ℝ (f ∘ (euclidCoords n).symm) (euclidCoords n p) := by
  refine ⟨fun hf ↦ ((((euclidCoords n).symm_apply_apply p).symm ▸ hf).comp (euclidCoords n p)
    ((contMDiff_euclidCoords_symm n 1).mdifferentiable one_ne_zero _)).differentiableAt,
    fun hf ↦ ?_⟩
  rw [show f = (f ∘ (euclidCoords n).symm) ∘ euclidCoords n from
    funext fun q ↦ congrArg f ((euclidCoords n).symm_apply_apply q).symm]
  exact hf.mdifferentiableAt.comp p ((contMDiff_euclidCoords n 1).mdifferentiable one_ne_zero p)

/-- Group multiplication on `CRHeisenberg n` is real-analytic (`C^ω`). -/
instance instContMDiffMul (n : ℕ) : ContMDiffMul 𝓘(ℝ, EuclidH n) ω (CRHeisenberg n) where
  contMDiff_mul := by
    let L := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (2 * n + 1) ↦ ℝ)
    let cG := HomogeneousGroup.coords (G := CRHeisenberg n)
    have hmul : ContDiff ℝ ω (fun uv : EuclidH n × EuclidH n ↦
        euclidCoords n ((euclidCoords n).symm uv.1 * (euclidCoords n).symm uv.2)) := by
      rw [show (fun uv : EuclidH n × EuclidH n ↦
          euclidCoords n ((euclidCoords n).symm uv.1 * (euclidCoords n).symm uv.2)) =
          L.symm ∘ (fun ab ↦ cG (cG.symm ab.1 * cG.symm ab.2)) ∘ Prod.map L L by
        funext uv; ext i; simp only [Function.comp_apply, euclidCoords_apply,
          euclidCoords_symm_apply, cG]; rfl]
      exact L.symm.contDiff.comp (SmoothHomogeneousGroup.contDiff_mul_coords.comp
        (L.contDiff.prodMap L.contDiff))
    rw [show (fun pq : CRHeisenberg n × CRHeisenberg n ↦ pq.1 * pq.2) = (euclidCoords n).symm ∘
        (fun uv ↦ euclidCoords n ((euclidCoords n).symm uv.1 * (euclidCoords n).symm uv.2)) ∘
        fun pq ↦ (euclidCoords n pq.1, euclidCoords n pq.2) from funext fun pq ↦
      (((euclidCoords n).symm_apply_apply _).trans <| congr_arg₂ (· * ·)
        ((euclidCoords n).symm_apply_apply pq.1) ((euclidCoords n).symm_apply_apply pq.2)).symm]
    exact (contMDiff_euclidCoords_symm n ω).comp (hmul.contMDiff.comp
      (((contMDiff_euclidCoords n ω).comp contMDiff_fst).prodMk_space
        ((contMDiff_euclidCoords n ω).comp contMDiff_snd)))

/-- `CRHeisenberg n` is a real-analytic (`C^ω`) Lie group modeled on `ℝ^{2n+1}`. -/
instance instLieGroup (n : ℕ) : LieGroup 𝓘(ℝ, EuclidH n) ω (CRHeisenberg n) where
  contMDiff_inv := by
    let L := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (2 * n + 1) ↦ ℝ)
    let cG := HomogeneousGroup.coords (G := CRHeisenberg n)
    have hinv : ContDiff ℝ ω (fun u : EuclidH n ↦ euclidCoords n ((euclidCoords n).symm u)⁻¹) := by
      rw [show (fun u : EuclidH n ↦ euclidCoords n ((euclidCoords n).symm u)⁻¹) =
          L.symm ∘ (fun a ↦ cG (cG.symm a)⁻¹) ∘ L by
        funext u; ext i; simp only [Function.comp_apply, euclidCoords_apply,
          euclidCoords_symm_apply, cG]; rfl]
      exact L.symm.contDiff.comp (SmoothHomogeneousGroup.contDiff_inv_coords.comp L.contDiff)
    rw [show (fun p : CRHeisenberg n ↦ p⁻¹) = (euclidCoords n).symm ∘
        (fun u ↦ euclidCoords n ((euclidCoords n).symm u)⁻¹) ∘ euclidCoords n from funext fun p ↦
      (((euclidCoords n).symm_apply_apply _).trans <|
        congrArg Inv.inv ((euclidCoords n).symm_apply_apply p)).symm]
    exact (contMDiff_euclidCoords_symm n ω).comp (hinv.contMDiff.comp (contMDiff_euclidCoords n ω))

/-- `euclidCoords n` pushes forward `HomogeneousGroup.haarMeasure (CRHeisenberg n)` to `volume`. -/
theorem measurePreserving_euclidCoords (n : ℕ) :
    MeasurePreserving (euclidCoords n) (HomogeneousGroup.haarMeasure (CRHeisenberg n)) volume :=
  MeasurePreserving.symm (e := (euclidCoords n).toMeasurableEquiv.symm)
    ⟨(euclidCoords n).symm.continuous.measurable, map_euclidCoords_symm_volume n⟩
end LieGroupStructure

/-! ### Three-Dimensional Specialization `CRHeisenberg 1` and Complex Potential -/

section DimOne
local notation:max "Euclid3" => EuclideanSpace ℝ (Fin 3)
/-- Global Euclidean chart structure on `CRHeisenberg 1` modeled on `EuclideanSpace ℝ (Fin 3)`. -/
@[reducible] noncomputable instance instChartedSpaceOne : ChartedSpace Euclid3 (CRHeisenberg 1) :=
  instChartedSpace 1

/-- `CRHeisenberg 1` is a real-analytic manifold modeled on `EuclideanSpace ℝ (Fin 3)`. -/
instance instIsManifoldOne : IsManifold 𝓘(ℝ, Euclid3) ω (CRHeisenberg 1) := instIsManifold 1

/-- Group multiplication on `CRHeisenberg 1` is real-analytic (`C^ω`). -/
instance instContMDiffMulOne : ContMDiffMul 𝓘(ℝ, Euclid3) ω (CRHeisenberg 1) := instContMDiffMul 1

/-- `CRHeisenberg 1` is a real-analytic (`C^ω`) Lie group modeled on `EuclideanSpace ℝ (Fin 3)`. -/
instance instLieGroupOne : LieGroup 𝓘(ℝ, Euclid3) ω (CRHeisenberg 1) := instLieGroup 1

/-- Point `(z, t)` of `CRHeisenberg 1` with horizontal `z : ℂ` and vertical `t : ℝ`. -/
noncomputable def mk1 (z : ℂ) (t : ℝ) : CRHeisenberg 1 := ⟨EuclideanSpace.single 0 z, t⟩

theorem mk1_def (z : ℂ) (t : ℝ) : mk1 z t = ⟨EuclideanSpace.single 0 z, t⟩ := rfl

/-- Horizontal complex coordinate `z(p) ∈ ℂ` of `p : CRHeisenberg 1`. -/
def zCoord (p : CRHeisenberg 1) : ℂ := p.horiz 0

theorem zCoord_def (p : CRHeisenberg 1) : p.zCoord = p.horiz 0 := rfl

@[simp, grind =] theorem zCoord_mk1 (z : ℂ) (t : ℝ) : (mk1 z t).zCoord = z := by
  simp [mk1_def, zCoord_def]

@[simp, grind =] theorem vert_mk1 (z : ℂ) (t : ℝ) : (mk1 z t).vert = t := rfl

@[simp, grind =] theorem mk1_zCoord_vert (p : CRHeisenberg 1) : mk1 p.zCoord p.vert = p := by
  ext i; · (fin_cases i; simp [mk1_def, zCoord_def])
  · rfl

/-- Coordinate extensionality on `CRHeisenberg 1`. -/
theorem ext1 {p q : CRHeisenberg 1} (hz : p.zCoord = q.zCoord) (ht : p.vert = q.vert) : p = q := by
  rw [← mk1_zCoord_vert p, ← mk1_zCoord_vert q, hz, ht]

@[simp, grind =] theorem zCoord_one : (1 : CRHeisenberg 1).zCoord = 0 := rfl

@[simp, grind =] theorem zCoord_mul (p q : CRHeisenberg 1) :
    (p * q).zCoord = p.zCoord + q.zCoord := rfl

@[simp, grind =] theorem zCoord_inv (p : CRHeisenberg 1) : p⁻¹.zCoord = -p.zCoord := rfl

@[simp, grind =] theorem zCoord_dilation (r : ℝ) (p : CRHeisenberg 1) :
    (dilation r p).zCoord = r • p.zCoord := rfl

/-- Explicit group law `(p * q).vert = p.vert + q.vert + 2 * (p.zCoord * star q.zCoord).im`. -/
theorem vert_mul_eq_zCoord (p q : CRHeisenberg 1) :
    (p * q).vert = p.vert + q.vert + 2 * (p.zCoord * star q.zCoord).im := by
  rw [mul_vert_eq_sum, Fin.sum_univ_one]
  simp only [zCoord_def, Complex.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring

/-- Coordinate formula `koranyiNorm p = √(√(‖p.zCoord‖ ^ 4 + p.vert ^ 2))` on `CRHeisenberg 1`. -/
theorem koranyiNorm_eq_zCoord (p : CRHeisenberg 1) :
    koranyiNorm p = √(√(‖p.zCoord‖ ^ 4 + p.vert ^ 2)) := by
  rw [koranyiNorm_def, show ‖p.horiz‖ = ‖p.zCoord‖ by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sqrt_sq (norm_nonneg _), zCoord_def]]

@[simp] theorem coordIdxEquiv_one_inl_inl : coordIdxEquiv 1 (Sum.inl (Sum.inl 0)) = 0 := rfl

@[simp] theorem coordIdxEquiv_one_inl_inr : coordIdxEquiv 1 (Sum.inl (Sum.inr 0)) = 1 := rfl

@[simp] theorem coordIdxEquiv_one_inr : coordIdxEquiv 1 (Sum.inr ()) = 2 := rfl

@[simp, grind =] theorem coords_one_zero (p : CRHeisenberg 1) : coords 1 p 0 = p.zCoord.re := by
  rw [← coordIdxEquiv_one_inl_inl, coords_re, zCoord_def]

@[simp, grind =] theorem coords_one_one (p : CRHeisenberg 1) : coords 1 p 1 = p.zCoord.im := by
  rw [← coordIdxEquiv_one_inl_inr, coords_im, zCoord_def]

@[simp, grind =] theorem coords_one_two (p : CRHeisenberg 1) : coords 1 p 2 = p.vert := by
  rw [← coordIdxEquiv_one_inr, coords_vert]

/-- The **Korányi complex potential** $u(p) = t + i |z|^2$ on `CRHeisenberg 1`. -/
noncomputable def complexPotential (p : CRHeisenberg 1) : ℂ :=
  (p.vert : ℂ) + Complex.I * (‖p.zCoord‖ ^ 2 : ℝ)

theorem complexPotential_def (p : CRHeisenberg 1) :
    p.complexPotential = (p.vert : ℂ) + Complex.I * (‖p.zCoord‖ ^ 2 : ℝ) := rfl

@[simp, grind =] theorem complexPotential_re (p : CRHeisenberg 1) :
    p.complexPotential.re = p.vert := by simp [complexPotential_def, sq]

@[simp, grind =] theorem complexPotential_im (p : CRHeisenberg 1) :
    p.complexPotential.im = ‖p.zCoord‖ ^ 2 := by simp [complexPotential_def, sq]

@[simp, grind =] theorem complexPotential_mk1 (z : ℂ) (t : ℝ) :
    (mk1 z t).complexPotential = (t : ℂ) + Complex.I * (‖z‖ ^ 2 : ℝ) := by
  simp [complexPotential_def]

@[simp, grind =] theorem complexPotential_one : (1 : CRHeisenberg 1).complexPotential = 0 := by
  simp [complexPotential_def]

/-- Algebraic expansion `p.complexPotential = p.vert + I * (p.zCoord * star p.zCoord)`. -/
theorem complexPotential_eq_vert_add_mul_conj (p : CRHeisenberg 1) :
    p.complexPotential = (p.vert : ℂ) + Complex.I * (p.zCoord * star p.zCoord) := by
  have hsq : ‖p.zCoord‖ ^ 2 = p.zCoord.re ^ 2 + p.zCoord.im ^ 2 := by
    rw [Complex.norm_eq_sqrt_sq_add_sq, Real.sq_sqrt (by positivity)]
  apply Complex.ext <;> simp [complexPotential_def, hsq, sq]; ring

@[simp, grind =] theorem complexPotential_eq_zero_iff {p : CRHeisenberg 1} :
    p.complexPotential = 0 ↔ p = 1 := by
  refine ⟨fun h ↦ ?_, fun hp ↦ hp ▸ complexPotential_one⟩
  have hre : p.vert = 0 := by simpa using congrArg Complex.re h
  have him : ‖p.zCoord‖ ^ 2 = 0 := by simpa using congrArg Complex.im h
  exact ext1 (by simp [norm_eq_zero.mp (sq_eq_zero_iff.mp him)]) (by simp [hre])

/-- Squared modulus `Complex.normSq p.complexPotential = p.vert ^ 2 + ‖p.zCoord‖ ^ 4`. -/
theorem normSq_complexPotential (p : CRHeisenberg 1) :
    Complex.normSq p.complexPotential = p.vert ^ 2 + ‖p.zCoord‖ ^ 4 := by
  rw [Complex.normSq_apply, complexPotential_re, complexPotential_im]; ring

/-- Global `C^k` diffeomorphism `CRHeisenberg 1 ≃ₘ^k (ℂ × ℝ)` sending `p ↦ (p.zCoord, p.vert)`. -/
noncomputable def complexProdDiffeomorph (k : ℕ∞ω) :
    Diffeomorph 𝓘(ℝ, Euclid3) 𝓘(ℝ, ℂ × ℝ) (CRHeisenberg 1) (ℂ × ℝ) k where
  toFun p := (p.zCoord, p.vert)
  invFun zt := mk1 zt.1 zt.2
  left_inv p := mk1_zCoord_vert p
  right_inv zt := by simp
  contMDiff_toFun := by
    have hcd : ContDiff ℝ ω (fun v : Euclid3 ↦
        (((euclidCoords 1).symm v).zCoord, ((euclidCoords 1).symm v).vert)) := by
      rw [show (fun v : Euclid3 ↦
          (((euclidCoords 1).symm v).zCoord, ((euclidCoords 1).symm v).vert)) =
          fun v ↦ ((v 0 : ℂ) + (v 1 : ℂ) * Complex.I, v 2) by
        funext v; exact Prod.ext (by apply Complex.ext <;> simp [zCoord_def]) (by simp)]
      exact ((Complex.ofRealCLM.contDiff.comp (contDiff_euclidCoord 0)).add
        ((Complex.ofRealCLM.contDiff.comp (contDiff_euclidCoord 1)).mul contDiff_const)).prodMk
        (contDiff_euclidCoord 2)
    change ContMDiff 𝓘(ℝ, Euclid3) 𝓘(ℝ, ℂ × ℝ) k (fun p : CRHeisenberg 1 ↦ (p.zCoord, p.vert))
    rw [show (fun p : CRHeisenberg 1 ↦ (p.zCoord, p.vert)) =
        (fun v ↦ (((euclidCoords 1).symm v).zCoord, ((euclidCoords 1).symm v).vert)) ∘
          euclidCoords 1 from
      funext fun p ↦ by rw [Function.comp_apply, (euclidCoords 1).symm_apply_apply]]
    exact (hcd.of_le le_top).contMDiff.comp (contMDiff_euclidCoords 1 k)
  contMDiff_invFun := by
    have hcd : ContDiff ℝ ω (fun zt : ℂ × ℝ ↦ euclidCoords 1 (mk1 zt.1 zt.2)) := by
      rw [contDiff_euclideanSpace]; intro i; fin_cases i
      · change ContDiff ℝ ω fun zt : ℂ × ℝ ↦ euclidCoords 1 (mk1 zt.1 zt.2) 0
        simp_rw [euclidCoords_apply, coords_one_zero, zCoord_mk1]
        exact Complex.reCLM.contDiff.comp contDiff_fst
      · change ContDiff ℝ ω fun zt : ℂ × ℝ ↦ euclidCoords 1 (mk1 zt.1 zt.2) 1
        simp_rw [euclidCoords_apply, coords_one_one, zCoord_mk1]
        exact Complex.imCLM.contDiff.comp contDiff_fst
      · change ContDiff ℝ ω fun zt : ℂ × ℝ ↦ euclidCoords 1 (mk1 zt.1 zt.2) 2
        simp_rw [euclidCoords_apply, coords_one_two, vert_mk1]; exact contDiff_snd
    change ContMDiff 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, Euclid3) k (fun zt : ℂ × ℝ ↦ mk1 zt.1 zt.2)
    rw [show (fun zt : ℂ × ℝ ↦ mk1 zt.1 zt.2) =
        (euclidCoords 1).symm ∘ fun zt : ℂ × ℝ ↦ euclidCoords 1 (mk1 zt.1 zt.2) from
      funext fun _ ↦ ((euclidCoords 1).symm_apply_apply _).symm]
    exact (contMDiff_euclidCoords_symm 1 k).comp (hcd.of_le le_top).contMDiff

theorem complexProdDiffeomorph_def (k : ℕ∞ω) (p : CRHeisenberg 1) :
    complexProdDiffeomorph k p = (p.zCoord, p.vert) := rfl

@[simp, grind =] theorem complexProdDiffeomorph_apply (k : ℕ∞ω) (p : CRHeisenberg 1) :
    complexProdDiffeomorph k p = (p.zCoord, p.vert) := rfl

@[simp, grind =] theorem complexProdDiffeomorph_symm_apply (k : ℕ∞ω) (zt : ℂ × ℝ) :
    (complexProdDiffeomorph k).symm zt = mk1 zt.1 zt.2 := rfl

/-- Pointwise `C^k` regularity on `CRHeisenberg 1` is equivalent to `C^k` regularity in `(z, t)`. -/
theorem contMDiffAt_iff_contDiffAt_complexProd {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {k : ℕ∞ω} {f : CRHeisenberg 1 → F} {p : CRHeisenberg 1} :
    ContMDiffAt 𝓘(ℝ, Euclid3) 𝓘(ℝ, F) k f p ↔
      ContDiffAt ℝ k (fun zt : ℂ × ℝ ↦ f (mk1 zt.1 zt.2)) (p.zCoord, p.vert) := by
  refine ⟨fun hf ↦ (((mk1_zCoord_vert p).symm ▸ hf : ContMDiffAt 𝓘(ℝ, Euclid3) 𝓘(ℝ, F) k f
      ((complexProdDiffeomorph k).symm (p.zCoord, p.vert))).comp (p.zCoord, p.vert)
    (complexProdDiffeomorph k).symm.contMDiffAt).contDiffAt, fun hf ↦ ?_⟩
  rw [show f = (fun zt : ℂ × ℝ ↦ f (mk1 zt.1 zt.2)) ∘ complexProdDiffeomorph k from
    funext fun q ↦ congrArg f (mk1_zCoord_vert q).symm]
  exact hf.contMDiffAt.comp p (complexProdDiffeomorph k).contMDiffAt

/-- Manifold differentiability on `CRHeisenberg 1` is equivalent to `(z, t)` differentiability. -/
theorem mdifferentiableAt_iff_differentiableAt_complexProd {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : CRHeisenberg 1 → F} {p : CRHeisenberg 1} :
    MDifferentiableAt 𝓘(ℝ, Euclid3) 𝓘(ℝ, F) f p ↔
      DifferentiableAt ℝ (fun zt : ℂ × ℝ ↦ f (mk1 zt.1 zt.2)) (p.zCoord, p.vert) := by
  refine ⟨fun hf ↦ (((mk1_zCoord_vert p).symm ▸ hf : MDifferentiableAt 𝓘(ℝ, Euclid3) 𝓘(ℝ, F) f
      ((complexProdDiffeomorph 1).symm (p.zCoord, p.vert))).comp (p.zCoord, p.vert)
    ((complexProdDiffeomorph 1).symm.mdifferentiable one_ne_zero _)).differentiableAt,
    fun hf ↦ ?_⟩
  rw [show f = (fun zt : ℂ × ℝ ↦ f (mk1 zt.1 zt.2)) ∘ complexProdDiffeomorph 1 from
    funext fun q ↦ congrArg f (mk1_zCoord_vert q).symm]
  exact hf.mdifferentiableAt.comp p ((complexProdDiffeomorph 1).mdifferentiable one_ne_zero p)

/-- `zCoord : CRHeisenberg 1 → ℂ` is `C^k` for every smoothness order `k : ℕ∞ω`. -/
theorem contMDiff_zCoord {k : ℕ∞ω} : ContMDiff 𝓘(ℝ, Euclid3) 𝓘(ℝ, ℂ) k zCoord :=
  contDiff_fst.contMDiff.comp (complexProdDiffeomorph k).contMDiff

/-- `vert : CRHeisenberg 1 → ℝ` is `C^k` for every smoothness order `k : ℕ∞ω`. -/
theorem contMDiff_vert_one {k : ℕ∞ω} :
    ContMDiff 𝓘(ℝ, Euclid3) 𝓘(ℝ, ℝ) k (CRHeisenberg.vert (n := 1)) :=
  contDiff_snd.contMDiff.comp (complexProdDiffeomorph k).contMDiff

/-- `complexPotential : CRHeisenberg 1 → ℂ` is `C^k` for every smoothness order `k : ℕ∞ω`. -/
theorem contMDiff_complexPotential {k : ℕ∞ω} :
    ContMDiff 𝓘(ℝ, Euclid3) 𝓘(ℝ, ℂ) k complexPotential := fun p ↦ by
  rw [contMDiffAt_iff_contDiffAt_complexProd, show (fun zt : ℂ × ℝ ↦
      (mk1 zt.1 zt.2).complexPotential) =
      fun zt : ℂ × ℝ ↦ (zt.2 : ℂ) + Complex.I * (zt.1 * Complex.conjCLE zt.1) by
    funext zt; simp [complexPotential_eq_vert_add_mul_conj]]
  exact ((Complex.ofRealCLM.contDiff.comp contDiff_snd).add
    (contDiff_const.mul (contDiff_fst.mul (Complex.conjCLE.contDiff.comp contDiff_fst)))).contDiffAt

/-- `p ↦ (p.zCoord, p.vert)` pushes forward `HomogeneousGroup.haarMeasure (CRHeisenberg 1)` to
product Lebesgue `volume` on `ℂ × ℝ`. -/
theorem measurePreserving_complexProd :
    MeasurePreserving (fun p : CRHeisenberg 1 ↦ (p.zCoord, p.vert))
      (HomogeneousGroup.haarMeasure (CRHeisenberg 1)) (volume : Measure (ℂ × ℝ)) := by
  rw [Measure.volume_eq_prod]
  let splitEquiv : (Fin 3 → ℝ) ≃ᵐ (Fin 2 → ℝ) × (Fin 1 → ℝ) :=
    (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (finSumFinEquiv (m := 2) (n := 1))).symm.trans
      (MeasurableEquiv.sumPiEquivProdPi (fun _ ↦ ℝ))
  have hsplit : MeasurePreserving splitEquiv volume volume :=
    (volume_measurePreserving_piCongrLeft (fun _ ↦ ℝ)
      (finSumFinEquiv (m := 2) (n := 1))).symm.trans
      (volume_measurePreserving_sumPiEquivProdPi (fun _ ↦ ℝ))
  have hcplx :=
    Complex.volume_preserving_equiv_real_prod.symm.comp (volume_preserving_finTwoArrow ℝ)
  have htot := ((hcplx.prod (volume_preserving_piUnique (fun _ : Fin 1 ↦ ℝ))).comp hsplit).comp
    ((PiLp.volume_preserving_ofLp (Fin 3)).comp (measurePreserving_euclidCoords 1))
  convert htot using 1
  exact funext fun p ↦ Prod.ext (Complex.ext (coords_one_zero p).symm (coords_one_one p).symm)
    (coords_one_two p).symm
end DimOne

/-! ### Complexified Left-Invariant Vector Fields and CR Operators on `CRHeisenberg n` -/

section CROperators
variable {n : ℕ}
/-- Complexified left-invariant horizontal real-part operator $X_j$ on `CRHeisenberg n → ℂ`. -/
noncomputable def leftXC (j : Fin n) (f : CRHeisenberg n → ℂ) (p : CRHeisenberg n) : ℂ :=
  deriv (fun s : ℝ ↦ f (p * horizBasisRe j s)) 0

/-- Complexified left-invariant horizontal imaginary-part operator $Y_j$ on `CRHeisenberg n → ℂ`. -/
noncomputable def leftYC (j : Fin n) (f : CRHeisenberg n → ℂ) (p : CRHeisenberg n) : ℂ :=
  deriv (fun s : ℝ ↦ f (p * horizBasisIm j s)) 0

/-- Complexified bi-invariant vertical Reeb operator $T$ on `CRHeisenberg n → ℂ`. -/
noncomputable def vertTC (f : CRHeisenberg n → ℂ) (p : CRHeisenberg n) : ℂ :=
  deriv (fun s : ℝ ↦ f (p * vertBasis s)) 0

/-- Left-invariant $(1, 0)$ CR operator $Z_j = \frac{1}{2}(X_j - i Y_j)$ on `CRHeisenberg n`. -/
noncomputable def crZ (j : Fin n) (f : CRHeisenberg n → ℂ) (p : CRHeisenberg n) : ℂ :=
  (2 : ℂ)⁻¹ * (leftXC j f p - Complex.I * leftYC j f p)

/-- Left-invariant $(0, 1)$ CR operator $\overline{Z}_j = \frac{1}{2}(X_j + i Y_j)$ on
`CRHeisenberg n`. -/
noncomputable def crZBar (j : Fin n) (f : CRHeisenberg n → ℂ) (p : CRHeisenberg n) : ℂ :=
  (2 : ℂ)⁻¹ * (leftXC j f p + Complex.I * leftYC j f p)

/-- Left-invariant $(1, 0)$ CR operator $Z = Z_0$ on `CRHeisenberg 1`. -/
noncomputable def crZ1 (f : CRHeisenberg 1 → ℂ) (p : CRHeisenberg 1) : ℂ := crZ 0 f p

/-- Left-invariant $(0, 1)$ CR operator $\overline{Z} = \overline{Z}_0$ on `CRHeisenberg 1`. -/
noncomputable def crZBar1 (f : CRHeisenberg 1 → ℂ) (p : CRHeisenberg 1) : ℂ := crZBar 0 f p

theorem leftXC_def (j : Fin n) (f : CRHeisenberg n → ℂ) (p : CRHeisenberg n) :
    leftXC j f p = deriv (fun s : ℝ ↦ f (p * horizBasisRe j s)) 0 := rfl

theorem leftYC_def (j : Fin n) (f : CRHeisenberg n → ℂ) (p : CRHeisenberg n) :
    leftYC j f p = deriv (fun s : ℝ ↦ f (p * horizBasisIm j s)) 0 := rfl

theorem vertTC_def (f : CRHeisenberg n → ℂ) (p : CRHeisenberg n) :
    vertTC f p = deriv (fun s : ℝ ↦ f (p * vertBasis s)) 0 := rfl

theorem crZ_def (j : Fin n) (f : CRHeisenberg n → ℂ) (p : CRHeisenberg n) :
    crZ j f p = (2 : ℂ)⁻¹ * (leftXC j f p - Complex.I * leftYC j f p) := rfl

theorem crZBar_def (j : Fin n) (f : CRHeisenberg n → ℂ) (p : CRHeisenberg n) :
    crZBar j f p = (2 : ℂ)⁻¹ * (leftXC j f p + Complex.I * leftYC j f p) := rfl

theorem crZ1_def (f : CRHeisenberg 1 → ℂ) (p : CRHeisenberg 1) : crZ1 f p = crZ 0 f p := rfl

theorem crZBar1_def (f : CRHeisenberg 1 → ℂ) (p : CRHeisenberg 1) :
    crZBar1 f p = crZBar 0 f p := rfl

@[simp, grind =] theorem crZ_eq_crZ1 (j : Fin 1) (f : CRHeisenberg 1 → ℂ) (p : CRHeisenberg 1) :
    crZ j f p = crZ1 f p := by fin_cases j; rfl

@[simp, grind =] theorem crZBar_eq_crZBar1 (j : Fin 1) (f : CRHeisenberg 1 → ℂ)
    (p : CRHeisenberg 1) : crZBar j f p = crZBar1 f p := by fin_cases j; rfl

/-- Recovery identity `leftXC j f p = crZ j f p + crZBar j f p`. -/
theorem leftXC_eq_crZ_add_crZBar (j : Fin n) (f : CRHeisenberg n → ℂ) (p : CRHeisenberg n) :
    leftXC j f p = crZ j f p + crZBar j f p := by rw [crZ_def, crZBar_def]; ring

/-- Recovery identity `leftYC j f p = Complex.I * (crZ j f p - crZBar j f p)`. -/
theorem leftYC_eq_I_mul_crZ_sub_crZBar (j : Fin n) (f : CRHeisenberg n → ℂ) (p : CRHeisenberg n) :
    leftYC j f p = Complex.I * (crZ j f p - crZBar j f p) := by
  rw [crZ_def, crZBar_def]; linear_combination leftYC j f p * Complex.I_sq

private lemma deriv_ofReal_comp_zero (g : ℝ → ℝ) :
    deriv (fun s : ℝ ↦ (g s : ℂ)) 0 = Complex.ofReal (deriv g 0) := by
  by_cases hg : DifferentiableAt ℝ g 0
  · exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hg.hasDerivAt).deriv
  · have hgC : ¬ DifferentiableAt ℝ (fun s : ℝ ↦ (g s : ℂ)) 0 := fun h ↦ hg <|
      (Complex.reCLM.differentiableAt.comp 0 h).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s ↦ Complex.ofReal_re (g s))
    simp [deriv_zero_of_not_differentiableAt hg, deriv_zero_of_not_differentiableAt hgC]

@[simp] theorem leftXC_ofReal (j : Fin n) (u : CRHeisenberg n → ℝ) (p : CRHeisenberg n) :
    leftXC j (fun q ↦ (u q : ℂ)) p = (leftX j u p : ℂ) := deriv_ofReal_comp_zero _

@[simp] theorem leftYC_ofReal (j : Fin n) (u : CRHeisenberg n → ℝ) (p : CRHeisenberg n) :
    leftYC j (fun q ↦ (u q : ℂ)) p = (leftY j u p : ℂ) := deriv_ofReal_comp_zero _

@[simp] theorem vertTC_ofReal (u : CRHeisenberg n → ℝ) (p : CRHeisenberg n) :
    vertTC (fun q ↦ (u q : ℂ)) p = (vertT u p : ℂ) := deriv_ofReal_comp_zero _

/-- Expansion of `crZ` on a real-valued function `u : CRHeisenberg n → ℝ`. -/
theorem crZ_ofReal (j : Fin n) (u : CRHeisenberg n → ℝ) (p : CRHeisenberg n) :
    crZ j (fun q ↦ (u q : ℂ)) p =
      (2 : ℂ)⁻¹ * ((leftX j u p : ℂ) - Complex.I * (leftY j u p : ℂ)) := by
  rw [crZ_def, leftXC_ofReal, leftYC_ofReal]

/-- Expansion of `crZBar` on a real-valued function `u : CRHeisenberg n → ℝ`. -/
theorem crZBar_ofReal (j : Fin n) (u : CRHeisenberg n → ℝ) (p : CRHeisenberg n) :
    crZBar j (fun q ↦ (u q : ℂ)) p =
      (2 : ℂ)⁻¹ * ((leftX j u p : ℂ) + Complex.I * (leftY j u p : ℂ)) := by
  rw [crZBar_def, leftXC_ofReal, leftYC_ofReal]

end CROperators

/-! ### Germ Congruence, Left-Invariance, Linearity, Leibniz, Quotient, and Conjugation Rules -/

section CurveHelpers

variable {n : ℕ}
local notation "MDiffH" => MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * n + 1))) 𝓘(ℝ, ℂ)

private lemma contDiff_euclidCoords_ray (p : CRHeisenberg n) (u : EuclideanSpace ℂ (Fin n))
    (c : ℝ) : ContDiff ℝ ω (fun s : ℝ ↦ euclidCoords n ⟨p.horiz + s • u, p.vert + c * s⟩) := by
  rw [contDiff_euclideanSpace]; intro i
  generalize h : (coordIdxEquiv n).symm i = idx
  have hi := (Equiv.symm_apply_eq _).mp h; subst hi
  rcases idx with (k | k) | ⟨⟩
  · rw [show (fun s : ℝ ↦ euclidCoords n ⟨p.horiz + s • u, p.vert + c * s⟩
        (coordIdxEquiv n (Sum.inl (Sum.inl k)))) = fun s ↦ (p.horiz k).re + s * (u k).re by
      funext s; simp [Complex.real_smul]]
    exact contDiff_const.add (contDiff_id.mul contDiff_const)
  · rw [show (fun s : ℝ ↦ euclidCoords n ⟨p.horiz + s • u, p.vert + c * s⟩
        (coordIdxEquiv n (Sum.inl (Sum.inr k)))) = fun s ↦ (p.horiz k).im + s * (u k).im by
      funext s; simp [Complex.real_smul]]
    exact contDiff_const.add (contDiff_id.mul contDiff_const)
  · rw [show (fun s : ℝ ↦ euclidCoords n ⟨p.horiz + s • u, p.vert + c * s⟩
        (coordIdxEquiv n (Sum.inr ()))) = fun s : ℝ ↦ p.vert + c * s by funext s; simp]
    exact contDiff_const.add (contDiff_const.mul contDiff_id)

private lemma cdRe (p : CRHeisenberg n) (j : Fin n) :
    ContDiff ℝ ω (fun s : ℝ ↦ euclidCoords n (p * horizBasisRe j s)) := by
  convert contDiff_euclidCoords_ray p (EuclideanSpace.single j (1 : ℂ)) (2 * (p.horiz j).im)
    using 1; funext s; rw [mul_horizBasisRe]; congr 2; ring

private lemma cdIm (p : CRHeisenberg n) (j : Fin n) :
    ContDiff ℝ ω (fun s : ℝ ↦ euclidCoords n (p * horizBasisIm j s)) := by
  convert contDiff_euclidCoords_ray p (EuclideanSpace.single j Complex.I) (-2 * (p.horiz j).re)
    using 1; funext s; rw [mul_horizBasisIm]; congr 2; ring

private lemma cdVert (p : CRHeisenberg n) :
    ContDiff ℝ ω (fun s : ℝ ↦ euclidCoords n (p * vertBasis s)) := by
  convert contDiff_euclidCoords_ray p 0 1 using 1; funext s; rw [mul_vertBasis]; simp

private lemma tendsto_curve {γ : ℝ → CRHeisenberg n} {p : CRHeisenberg n}
    (hγ0 : γ 0 = p) (hγ : ContDiff ℝ ω (euclidCoords n ∘ γ)) : Tendsto γ (𝓝 0) (𝓝 p) := by
  have hc : Continuous γ := by
    rw [show γ = (euclidCoords n).symm ∘ (euclidCoords n ∘ γ) from
      funext fun s ↦ ((euclidCoords n).symm_apply_apply (γ s)).symm]
    exact (euclidCoords n).symm.continuous.comp hγ.continuous
  simpa [hγ0] using hc.tendsto 0

private lemma diffAt_curve {f : CRHeisenberg n → ℂ} {p : CRHeisenberg n} (hf : MDiffH f p)
    {γ : ℝ → CRHeisenberg n} (hγ0 : γ 0 = p) (hγ : ContDiff ℝ ω (euclidCoords n ∘ γ)) :
    DifferentiableAt ℝ (fun s : ℝ ↦ f (γ s)) 0 := by
  have hf' := mdifferentiableAt_iff_differentiableAt_euclidCoords.mp hf
  rw [show (fun s : ℝ ↦ f (γ s)) = (f ∘ (euclidCoords n).symm) ∘ (euclidCoords n ∘ γ) from
    funext fun s ↦ congrArg f ((euclidCoords n).symm_apply_apply (γ s)).symm]
  exact DifferentiableAt.comp 0 (by simpa [hγ0] using hf') (hγ.differentiable (by simp) 0)

end CurveHelpers
end CRHeisenberg

namespace Filter.EventuallyEq
open CRHeisenberg
variable {n : ℕ}

/-- `CRHeisenberg.leftXC j` depends only on the germ of `f` at `p`. -/
theorem leftXC_eq {f g : CRHeisenberg n → ℂ} {p : CRHeisenberg n} (h : f =ᶠ[𝓝 p] g) (j : Fin n) :
    leftXC j f p = leftXC j g p :=
  Filter.EventuallyEq.deriv_eq ((tendsto_curve (by simp) (cdRe p j)).eventually h)

/-- `CRHeisenberg.leftYC j` depends only on the germ of `f` at `p`. -/
theorem leftYC_eq {f g : CRHeisenberg n → ℂ} {p : CRHeisenberg n} (h : f =ᶠ[𝓝 p] g) (j : Fin n) :
    leftYC j f p = leftYC j g p :=
  Filter.EventuallyEq.deriv_eq ((tendsto_curve (by simp) (cdIm p j)).eventually h)

/-- `CRHeisenberg.vertTC` depends only on the germ of `f` at `p`. -/
theorem vertTC_eq {f g : CRHeisenberg n → ℂ} {p : CRHeisenberg n} (h : f =ᶠ[𝓝 p] g) :
    vertTC f p = vertTC g p :=
  Filter.EventuallyEq.deriv_eq ((tendsto_curve (by simp) (cdVert p)).eventually h)

/-- `CRHeisenberg.crZ j` depends only on the germ of `f` at `p`. -/
theorem crZ_eq {f g : CRHeisenberg n → ℂ} {p : CRHeisenberg n} (h : f =ᶠ[𝓝 p] g) (j : Fin n) :
    crZ j f p = crZ j g p := by rw [crZ_def, crZ_def, h.leftXC_eq j, h.leftYC_eq j]

/-- `CRHeisenberg.crZBar j` depends only on the germ of `f` at `p`. -/
theorem crZBar_eq {f g : CRHeisenberg n → ℂ} {p : CRHeisenberg n} (h : f =ᶠ[𝓝 p] g) (j : Fin n) :
    crZBar j f p = crZBar j g p := by rw [crZBar_def, crZBar_def, h.leftXC_eq j, h.leftYC_eq j]

end Filter.EventuallyEq

namespace CRHeisenberg
section CRCalculus

variable {n : ℕ}
local notation "MDiffH" => MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * n + 1))) 𝓘(ℝ, ℂ)
local notation "MDiffH1" => MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, ℂ)

@[simp] theorem leftXC_const (j : Fin n) (c : ℂ) (p : CRHeisenberg n) :
    leftXC j (fun _ ↦ c) p = 0 := by simp [leftXC_def]

@[simp] theorem leftYC_const (j : Fin n) (c : ℂ) (p : CRHeisenberg n) :
    leftYC j (fun _ ↦ c) p = 0 := by simp [leftYC_def]

@[simp] theorem vertTC_const (c : ℂ) (p : CRHeisenberg n) :
    vertTC (fun _ ↦ c) p = 0 := by simp [vertTC_def]

@[simp] theorem crZ_const (j : Fin n) (c : ℂ) (p : CRHeisenberg n) :
    crZ j (fun _ ↦ c) p = 0 := by simp [crZ_def]

@[simp] theorem crZBar_const (j : Fin n) (c : ℂ) (p : CRHeisenberg n) :
    crZBar j (fun _ ↦ c) p = 0 := by simp [crZBar_def]

@[simp] theorem crZ1_const (c : ℂ) (p : CRHeisenberg 1) : crZ1 (fun _ ↦ c) p = 0 := crZ_const 0 c p

@[simp] theorem crZBar1_const (c : ℂ) (p : CRHeisenberg 1) :
    crZBar1 (fun _ ↦ c) p = 0 := crZBar_const 0 c p

/-- Left-translation invariance of `leftXC j`. -/
theorem leftXC_comp_mul_left (j : Fin n) (f : CRHeisenberg n → ℂ) (q p : CRHeisenberg n) :
    leftXC j (fun x ↦ f (q * x)) p = leftXC j f (q * p) := by simp only [leftXC_def, mul_assoc]

/-- Left-translation invariance of `leftYC j`. -/
theorem leftYC_comp_mul_left (j : Fin n) (f : CRHeisenberg n → ℂ) (q p : CRHeisenberg n) :
    leftYC j (fun x ↦ f (q * x)) p = leftYC j f (q * p) := by simp only [leftYC_def, mul_assoc]

/-- Left-translation invariance of `vertTC`. -/
theorem vertTC_comp_mul_left (f : CRHeisenberg n → ℂ) (q p : CRHeisenberg n) :
    vertTC (fun x ↦ f (q * x)) p = vertTC f (q * p) := by simp only [vertTC_def, mul_assoc]

/-- Left-translation invariance of `crZ j`. -/
theorem crZ_comp_mul_left (j : Fin n) (f : CRHeisenberg n → ℂ) (q p : CRHeisenberg n) :
    crZ j (fun x ↦ f (q * x)) p = crZ j f (q * p) := by
  rw [crZ_def, leftXC_comp_mul_left, leftYC_comp_mul_left, crZ_def]

/-- Left-translation invariance of `crZBar j`. -/
theorem crZBar_comp_mul_left (j : Fin n) (f : CRHeisenberg n → ℂ) (q p : CRHeisenberg n) :
    crZBar j (fun x ↦ f (q * x)) p = crZBar j f (q * p) := by
  rw [crZBar_def, leftXC_comp_mul_left, leftYC_comp_mul_left, crZBar_def]

private lemma star_deriv_zero (φ : ℝ → ℂ) :
    star (deriv φ 0) = deriv (fun s : ℝ ↦ star (φ s)) 0 :=
  congrArg (fun L : ℝ →L[ℝ] ℂ ↦ L 1) (Complex.conjCLE.comp_fderiv (x := (0 : ℝ)) (f := φ)).symm

private lemma star_leftXC (j : Fin n) (f : CRHeisenberg n → ℂ) (p : CRHeisenberg n) :
    star (leftXC j f p) = leftXC j (fun q ↦ star (f q)) p := star_deriv_zero _

private lemma star_leftYC (j : Fin n) (f : CRHeisenberg n → ℂ) (p : CRHeisenberg n) :
    star (leftYC j f p) = leftYC j (fun q ↦ star (f q)) p := star_deriv_zero _

/-- Complex conjugation commutes with `vertTC`: $\overline{(T f)(p)} = (T \overline{f})(p)$. -/
theorem star_vertTC (f : CRHeisenberg n → ℂ) (p : CRHeisenberg n) :
    star (vertTC f p) = vertTC (fun q ↦ star (f q)) p := star_deriv_zero _

/-- Conjugation identity $\overline{(Z_j f)(p)} = (\overline{Z}_j \overline{f})(p)$. -/
theorem star_crZ (j : Fin n) (f : CRHeisenberg n → ℂ) (p : CRHeisenberg n) :
    star (crZ j f p) = crZBar j (fun q ↦ star (f q)) p := by
  rw [crZ_def, crZBar_def, ← star_leftXC, ← star_leftYC]
  simp only [star_mul', star_sub, star_inv₀, star_ofNat, Complex.star_def, Complex.conj_I]; ring

/-- Conjugation identity $\overline{(\overline{Z}_j f)(p)} = (Z_j \overline{f})(p)$. -/
theorem star_crZBar (j : Fin n) (f : CRHeisenberg n → ℂ) (p : CRHeisenberg n) :
    star (crZBar j f p) = crZ j (fun q ↦ star (f q)) p := by
  rw [crZBar_def, crZ_def, ← star_leftXC, ← star_leftYC]
  simp only [star_mul', star_add, star_inv₀, star_ofNat, Complex.star_def, Complex.conj_I]; ring

theorem star_crZ1 (f : CRHeisenberg 1 → ℂ) (p : CRHeisenberg 1) :
    star (crZ1 f p) = crZBar1 (fun q ↦ star (f q)) p := star_crZ 0 f p

theorem star_crZBar1 (f : CRHeisenberg 1 → ℂ) (p : CRHeisenberg 1) :
    star (crZBar1 f p) = crZ1 (fun q ↦ star (f q)) p := star_crZBar 0 f p

private lemma leftXC_neg (j : Fin n) (f : CRHeisenberg n → ℂ) (p : CRHeisenberg n) :
    leftXC j (fun q ↦ -f q) p = -leftXC j f p := deriv.neg

private lemma leftYC_neg (j : Fin n) (f : CRHeisenberg n → ℂ) (p : CRHeisenberg n) :
    leftYC j (fun q ↦ -f q) p = -leftYC j f p := deriv.neg

theorem vertTC_neg (f : CRHeisenberg n → ℂ) (p : CRHeisenberg n) :
    vertTC (fun q ↦ -f q) p = -vertTC f p := deriv.neg

theorem crZ_neg (j : Fin n) (f : CRHeisenberg n → ℂ) (p : CRHeisenberg n) :
    crZ j (fun q ↦ -f q) p = -crZ j f p := by rw [crZ_def, leftXC_neg, leftYC_neg, crZ_def]; ring

theorem crZBar_neg (j : Fin n) (f : CRHeisenberg n → ℂ) (p : CRHeisenberg n) :
    crZBar j (fun q ↦ -f q) p = -crZBar j f p := by
  rw [crZBar_def, leftXC_neg, leftYC_neg, crZBar_def]; ring

theorem vertTC_const_mul (c : ℂ) (f : CRHeisenberg n → ℂ) (p : CRHeisenberg n) :
    vertTC (fun q ↦ c * f q) p = c * vertTC f p := deriv_const_mul_field c

/-- `ℂ`-scalar linearity of `crZ j`. -/
theorem crZ_const_mul (j : Fin n) (c : ℂ) (f : CRHeisenberg n → ℂ) (p : CRHeisenberg n) :
    crZ j (fun q ↦ c * f q) p = c * crZ j f p := by
  rw [crZ_def, leftXC_def, leftYC_def, deriv_const_mul_field, deriv_const_mul_field, crZ_def,
    leftXC_def, leftYC_def]; ring

/-- `ℂ`-scalar linearity of `crZBar j`. -/
theorem crZBar_const_mul (j : Fin n) (c : ℂ) (f : CRHeisenberg n → ℂ) (p : CRHeisenberg n) :
    crZBar j (fun q ↦ c * f q) p = c * crZBar j f p := by
  rw [crZBar_def, leftXC_def, leftYC_def, deriv_const_mul_field, deriv_const_mul_field,
    crZBar_def, leftXC_def, leftYC_def]; ring

theorem crZ1_const_mul (c : ℂ) (f : CRHeisenberg 1 → ℂ) (p : CRHeisenberg 1) :
    crZ1 (fun q ↦ c * f q) p = c * crZ1 f p := crZ_const_mul 0 c f p

theorem crZBar1_const_mul (c : ℂ) (f : CRHeisenberg 1 → ℂ) (p : CRHeisenberg 1) :
    crZBar1 (fun q ↦ c * f q) p = c * crZBar1 f p := crZBar_const_mul 0 c f p

section DifferentiableRules
variable {f g : CRHeisenberg n → ℂ} {p : CRHeisenberg n}

private noncomputable def lcDeriv (a b : ℂ) (γ₁ γ₂ : ℝ → CRHeisenberg n)
    (h : CRHeisenberg n → ℂ) : ℂ :=
  a * deriv (fun s : ℝ ↦ h (γ₁ s)) 0 + b * deriv (fun s : ℝ ↦ h (γ₂ s)) 0

private lemma vertTC_eq_lcDeriv (h : CRHeisenberg n → ℂ) :
    vertTC h p = lcDeriv 1 0 (p * vertBasis ·) (p * vertBasis ·) h := by simp [vertTC_def, lcDeriv]

private lemma crZ_eq_lcDeriv (j : Fin n) (h : CRHeisenberg n → ℂ) :
    crZ j h p = lcDeriv (2 : ℂ)⁻¹ (-(2 : ℂ)⁻¹ * Complex.I)
      (p * horizBasisRe j ·) (p * horizBasisIm j ·) h := by
  simp only [crZ_def, leftXC_def, leftYC_def, lcDeriv]; ring

private lemma crZBar_eq_lcDeriv (j : Fin n) (h : CRHeisenberg n → ℂ) :
    crZBar j h p = lcDeriv (2 : ℂ)⁻¹ ((2 : ℂ)⁻¹ * Complex.I)
      (p * horizBasisRe j ·) (p * horizBasisIm j ·) h := by
  simp only [crZBar_def, leftXC_def, leftYC_def, lcDeriv]; ring

private lemma lcDeriv_rules {a b : ℂ} {γ₁ γ₂ : ℝ → CRHeisenberg n} (h₁ : γ₁ 0 = p) (h₂ : γ₂ 0 = p)
    (hc₁ : ContDiff ℝ ω (euclidCoords n ∘ γ₁)) (hc₂ : ContDiff ℝ ω (euclidCoords n ∘ γ₂)) :
    (∀ {u v : CRHeisenberg n → ℂ}, MDiffH u p → MDiffH v p →
      lcDeriv a b γ₁ γ₂ (fun q ↦ u q + v q) = lcDeriv a b γ₁ γ₂ u + lcDeriv a b γ₁ γ₂ v) ∧
    (∀ {u v : CRHeisenberg n → ℂ}, MDiffH u p → MDiffH v p →
      lcDeriv a b γ₁ γ₂ (fun q ↦ u q - v q) = lcDeriv a b γ₁ γ₂ u - lcDeriv a b γ₁ γ₂ v) ∧
    (∀ {u v : CRHeisenberg n → ℂ}, MDiffH u p → MDiffH v p →
      lcDeriv a b γ₁ γ₂ (fun q ↦ u q * v q) =
        u p * lcDeriv a b γ₁ γ₂ v + v p * lcDeriv a b γ₁ γ₂ u) ∧
    (∀ {u : CRHeisenberg n → ℂ} (m : ℕ), MDiffH u p →
      lcDeriv a b γ₁ γ₂ (fun q ↦ u q ^ m) = (m : ℂ) * u p ^ (m - 1) * lcDeriv a b γ₁ γ₂ u) ∧
    (∀ {u : CRHeisenberg n → ℂ}, MDiffH u p → u p ≠ 0 →
      lcDeriv a b γ₁ γ₂ (fun q ↦ (u q)⁻¹) = -lcDeriv a b γ₁ γ₂ u / u p ^ 2) ∧
    (∀ {u v : CRHeisenberg n → ℂ}, MDiffH u p → MDiffH v p → v p ≠ 0 →
      lcDeriv a b γ₁ γ₂ (fun q ↦ u q / v q) =
        (v p * lcDeriv a b γ₁ γ₂ u - u p * lcDeriv a b γ₁ γ₂ v) / v p ^ 2) := by
  refine ⟨fun hf hg ↦ ?_, fun hf hg ↦ ?_, fun hf hg ↦ ?_, fun m hf ↦ ?_, fun hf hfp ↦ ?_,
    fun hf hg hgp ↦ ?_⟩
  · simp only [lcDeriv, deriv_fun_add (diffAt_curve hf h₁ hc₁) (diffAt_curve hg h₁ hc₁),
      deriv_fun_add (diffAt_curve hf h₂ hc₂) (diffAt_curve hg h₂ hc₂)]; ring
  · simp only [lcDeriv, deriv_fun_sub (diffAt_curve hf h₁ hc₁) (diffAt_curve hg h₁ hc₁),
      deriv_fun_sub (diffAt_curve hf h₂ hc₂) (diffAt_curve hg h₂ hc₂)]; ring
  · simp only [lcDeriv, deriv_fun_mul (diffAt_curve hf h₁ hc₁) (diffAt_curve hg h₁ hc₁),
      deriv_fun_mul (diffAt_curve hf h₂ hc₂) (diffAt_curve hg h₂ hc₂), h₁, h₂]; ring
  · simp only [lcDeriv, deriv_fun_pow (diffAt_curve hf h₁ hc₁) m,
      deriv_fun_pow (diffAt_curve hf h₂ hc₂) m, h₁, h₂]; ring
  · simp only [lcDeriv, deriv_fun_inv'' (diffAt_curve hf h₁ hc₁) (h₁ ▸ hfp),
      deriv_fun_inv'' (diffAt_curve hf h₂ hc₂) (h₂ ▸ hfp), h₁, h₂]; field_simp; ring
  · simp only [lcDeriv, deriv_fun_div (diffAt_curve hf h₁ hc₁) (diffAt_curve hg h₁ hc₁) (h₁ ▸ hgp),
      deriv_fun_div (diffAt_curve hf h₂ hc₂) (diffAt_curve hg h₂ hc₂) (h₂ ▸ hgp), h₁, h₂]
    field_simp; ring

private abbrev rulesV (p : CRHeisenberg n) :=
  lcDeriv_rules (a := 1) (b := 0) (p := p) (by simp) (by simp) (cdVert p) (cdVert p)

private abbrev rulesZ (p : CRHeisenberg n) (j : Fin n) :=
  lcDeriv_rules (a := (2 : ℂ)⁻¹) (b := -(2 : ℂ)⁻¹ * Complex.I) (p := p) (by simp) (by simp)
    (cdRe p j) (cdIm p j)

private abbrev rulesZB (p : CRHeisenberg n) (j : Fin n) :=
  lcDeriv_rules (a := (2 : ℂ)⁻¹) (b := (2 : ℂ)⁻¹ * Complex.I) (p := p) (by simp) (by simp)
    (cdRe p j) (cdIm p j)

/-- Additivity of `vertTC` on functions differentiable at `p`. -/
theorem vertTC_add (hf : MDiffH f p) (hg : MDiffH g p) :
    vertTC (fun q ↦ f q + g q) p = vertTC f p + vertTC g p := by
  simp only [vertTC_eq_lcDeriv]; exact (rulesV p).1 hf hg

/-- Additivity of `crZ j` on functions differentiable at `p`. -/
theorem crZ_add (j : Fin n) (hf : MDiffH f p) (hg : MDiffH g p) :
    crZ j (fun q ↦ f q + g q) p = crZ j f p + crZ j g p := by
  simp only [crZ_eq_lcDeriv]; exact (rulesZ p j).1 hf hg

/-- Additivity of `crZBar j` on functions differentiable at `p`. -/
theorem crZBar_add (j : Fin n) (hf : MDiffH f p) (hg : MDiffH g p) :
    crZBar j (fun q ↦ f q + g q) p = crZBar j f p + crZBar j g p := by
  simp only [crZBar_eq_lcDeriv]; exact (rulesZB p j).1 hf hg

theorem vertTC_sub (hf : MDiffH f p) (hg : MDiffH g p) :
    vertTC (fun q ↦ f q - g q) p = vertTC f p - vertTC g p := by
  simp only [vertTC_eq_lcDeriv]; exact (rulesV p).2.1 hf hg

theorem crZ_sub (j : Fin n) (hf : MDiffH f p) (hg : MDiffH g p) :
    crZ j (fun q ↦ f q - g q) p = crZ j f p - crZ j g p := by
  simp only [crZ_eq_lcDeriv]; exact (rulesZ p j).2.1 hf hg

theorem crZBar_sub (j : Fin n) (hf : MDiffH f p) (hg : MDiffH g p) :
    crZBar j (fun q ↦ f q - g q) p = crZBar j f p - crZBar j g p := by
  simp only [crZBar_eq_lcDeriv]; exact (rulesZB p j).2.1 hf hg

/-- Leibniz product rule for `vertTC` on functions differentiable at `p`. -/
theorem vertTC_mul (hf : MDiffH f p) (hg : MDiffH g p) :
    vertTC (fun q ↦ f q * g q) p = f p * vertTC g p + g p * vertTC f p := by
  simp only [vertTC_eq_lcDeriv]; exact (rulesV p).2.2.1 hf hg

/-- Leibniz product rule for `crZ j` on functions differentiable at `p`. -/
theorem crZ_mul (j : Fin n) (hf : MDiffH f p) (hg : MDiffH g p) :
    crZ j (fun q ↦ f q * g q) p = f p * crZ j g p + g p * crZ j f p := by
  simp only [crZ_eq_lcDeriv]; exact (rulesZ p j).2.2.1 hf hg

/-- Leibniz product rule for `crZBar j` on functions differentiable at `p`. -/
theorem crZBar_mul (j : Fin n) (hf : MDiffH f p) (hg : MDiffH g p) :
    crZBar j (fun q ↦ f q * g q) p = f p * crZBar j g p + g p * crZBar j f p := by
  simp only [crZBar_eq_lcDeriv]; exact (rulesZB p j).2.2.1 hf hg

/-- Power rule for `vertTC` on functions differentiable at `p`. -/
theorem vertTC_pow (hf : MDiffH f p) (m : ℕ) :
    vertTC (fun q ↦ f q ^ m) p = (m : ℂ) * f p ^ (m - 1) * vertTC f p := by
  simp only [vertTC_eq_lcDeriv]; exact (rulesV p).2.2.2.1 m hf

/-- Power rule for `crZ j` on functions differentiable at `p`. -/
theorem crZ_pow (j : Fin n) (hf : MDiffH f p) (m : ℕ) :
    crZ j (fun q ↦ f q ^ m) p = (m : ℂ) * f p ^ (m - 1) * crZ j f p := by
  simp only [crZ_eq_lcDeriv]; exact (rulesZ p j).2.2.2.1 m hf

/-- Power rule for `crZBar j` on functions differentiable at `p`. -/
theorem crZBar_pow (j : Fin n) (hf : MDiffH f p) (m : ℕ) :
    crZBar j (fun q ↦ f q ^ m) p = (m : ℂ) * f p ^ (m - 1) * crZBar j f p := by
  simp only [crZBar_eq_lcDeriv]; exact (rulesZB p j).2.2.2.1 m hf

theorem vertTC_inv (hf : MDiffH f p) (hfp : f p ≠ 0) :
    vertTC (fun q ↦ (f q)⁻¹) p = -vertTC f p / f p ^ 2 := by
  simp only [vertTC_eq_lcDeriv]; exact (rulesV p).2.2.2.2.1 hf hfp

theorem crZ_inv (j : Fin n) (hf : MDiffH f p) (hfp : f p ≠ 0) :
    crZ j (fun q ↦ (f q)⁻¹) p = -crZ j f p / f p ^ 2 := by
  simp only [crZ_eq_lcDeriv]; exact (rulesZ p j).2.2.2.2.1 hf hfp

theorem crZBar_inv (j : Fin n) (hf : MDiffH f p) (hfp : f p ≠ 0) :
    crZBar j (fun q ↦ (f q)⁻¹) p = -crZBar j f p / f p ^ 2 := by
  simp only [crZBar_eq_lcDeriv]; exact (rulesZB p j).2.2.2.2.1 hf hfp

/-- Quotient rule for `vertTC` when `g p ≠ 0`. -/
theorem vertTC_div (hf : MDiffH f p) (hg : MDiffH g p) (hgp : g p ≠ 0) :
    vertTC (fun q ↦ f q / g q) p = (g p * vertTC f p - f p * vertTC g p) / g p ^ 2 := by
  simp only [vertTC_eq_lcDeriv]; exact (rulesV p).2.2.2.2.2 hf hg hgp

/-- Quotient rule for `crZ j` when `g p ≠ 0`. -/
theorem crZ_div (j : Fin n) (hf : MDiffH f p) (hg : MDiffH g p) (hgp : g p ≠ 0) :
    crZ j (fun q ↦ f q / g q) p = (g p * crZ j f p - f p * crZ j g p) / g p ^ 2 := by
  simp only [crZ_eq_lcDeriv]; exact (rulesZ p j).2.2.2.2.2 hf hg hgp

/-- Quotient rule for `crZBar j` when `g p ≠ 0`. -/
theorem crZBar_div (j : Fin n) (hf : MDiffH f p) (hg : MDiffH g p) (hgp : g p ≠ 0) :
    crZBar j (fun q ↦ f q / g q) p = (g p * crZBar j f p - f p * crZBar j g p) / g p ^ 2 := by
  simp only [crZBar_eq_lcDeriv]; exact (rulesZB p j).2.2.2.2.2 hf hg hgp

theorem crZ1_add {f g : CRHeisenberg 1 → ℂ} {p : CRHeisenberg 1} (hf : MDiffH1 f p)
    (hg : MDiffH1 g p) : crZ1 (fun q ↦ f q + g q) p = crZ1 f p + crZ1 g p := crZ_add 0 hf hg

theorem crZBar1_add {f g : CRHeisenberg 1 → ℂ} {p : CRHeisenberg 1} (hf : MDiffH1 f p)
    (hg : MDiffH1 g p) : crZBar1 (fun q ↦ f q + g q) p = crZBar1 f p + crZBar1 g p :=
  crZBar_add 0 hf hg

theorem crZ1_sub {f g : CRHeisenberg 1 → ℂ} {p : CRHeisenberg 1} (hf : MDiffH1 f p)
    (hg : MDiffH1 g p) : crZ1 (fun q ↦ f q - g q) p = crZ1 f p - crZ1 g p := crZ_sub 0 hf hg

theorem crZBar1_sub {f g : CRHeisenberg 1 → ℂ} {p : CRHeisenberg 1} (hf : MDiffH1 f p)
    (hg : MDiffH1 g p) : crZBar1 (fun q ↦ f q - g q) p = crZBar1 f p - crZBar1 g p :=
  crZBar_sub 0 hf hg

theorem crZ1_mul {f g : CRHeisenberg 1 → ℂ} {p : CRHeisenberg 1} (hf : MDiffH1 f p)
    (hg : MDiffH1 g p) : crZ1 (fun q ↦ f q * g q) p = f p * crZ1 g p + g p * crZ1 f p :=
  crZ_mul 0 hf hg

theorem crZBar1_mul {f g : CRHeisenberg 1 → ℂ} {p : CRHeisenberg 1} (hf : MDiffH1 f p)
    (hg : MDiffH1 g p) : crZBar1 (fun q ↦ f q * g q) p = f p * crZBar1 g p + g p * crZBar1 f p :=
  crZBar_mul 0 hf hg

theorem crZ1_div {f g : CRHeisenberg 1 → ℂ} {p : CRHeisenberg 1} (hf : MDiffH1 f p)
    (hg : MDiffH1 g p) (hgp : g p ≠ 0) :
    crZ1 (fun q ↦ f q / g q) p = (g p * crZ1 f p - f p * crZ1 g p) / g p ^ 2 :=
  crZ_div 0 hf hg hgp

theorem crZBar1_div {f g : CRHeisenberg 1 → ℂ} {p : CRHeisenberg 1} (hf : MDiffH1 f p)
    (hg : MDiffH1 g p) (hgp : g p ≠ 0) :
    crZBar1 (fun q ↦ f q / g q) p = (g p * crZBar1 f p - f p * crZBar1 g p) / g p ^ 2 :=
  crZBar_div 0 hf hg hgp
end DifferentiableRules
end CRCalculus
end CRHeisenberg
