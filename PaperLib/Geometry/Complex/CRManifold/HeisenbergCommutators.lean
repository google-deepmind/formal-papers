module

public import PaperLib.Geometry.Complex.CRManifold.Heisenberg

import Mathlib.Analysis.Calculus.VectorField

/-!
# Coordinate Evaluations and Commutation Relations on the Three-Dimensional Heisenberg Group

This module expands the left-invariant operators `leftXC 0`, `leftYC 0`, and `vertTC` on
`CRHeisenberg 1` in terms of Euclidean Fréchet and partial derivatives, evaluates `crZ1`, `crZBar1`,
and `vertTC` on the coordinates `zCoord`, `star ∘ zCoord`, `vert`, `complexPotential`, and
`star ∘ complexPotential`, and proves the Heisenberg CR commutation relations
$[Z, \overline{Z}] = -2 i T$, $[T, Z] = 0$, and $[T, \overline{Z}] = 0$ on $C^2$ functions.

## Main declarations

- `CRHeisenberg.leftXC_zero_eq_fderiv_euclidCoords`,
  `CRHeisenberg.leftYC_zero_eq_fderiv_euclidCoords`, `CRHeisenberg.vertTC_eq_fderiv_euclidCoords`,
  `CRHeisenberg.leftXC_zero_eq_partial`, `CRHeisenberg.leftYC_zero_eq_partial`,
  `CRHeisenberg.vertTC_eq_partial`.
- `CRHeisenberg.crZ1_zCoord`, `CRHeisenberg.crZBar1_zCoord`, `CRHeisenberg.vertTC_zCoord`,
  `CRHeisenberg.crZ1_vert`, `CRHeisenberg.crZBar1_vert`, `CRHeisenberg.vertTC_vert`,
  `CRHeisenberg.crZ1_complexPotential`, `CRHeisenberg.crZBar1_complexPotential`,
  `CRHeisenberg.vertTC_complexPotential`.
- `CRHeisenberg.leftXC_leftYC_sub_leftYC_leftXC`, `CRHeisenberg.vertTC_leftXC`,
  `CRHeisenberg.vertTC_leftYC`, `CRHeisenberg.crZ1_crZBar1_sub_crZBar1_crZ1`,
  `CRHeisenberg.vertTC_crZ1`, `CRHeisenberg.vertTC_crZBar1`.

## References

* Robin Timsit, *Moduli of Legendrian foliations and quadratic differentials in the Heisenberg
  group*, arXiv:2012.02694 (2020) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Manifold NNReal RealInnerProductSpace

namespace CRHeisenberg

/-! ### Explicit Partial-Derivative Expansion and Coordinate Evaluations on `CRHeisenberg 1` -/

section DimOnePartialsAndCoords

local notation:max "Euclid3" => EuclideanSpace ℝ (Fin 3)
local notation "MDiffH1" => MDifferentiableAt 𝓘(ℝ, Euclid3) 𝓘(ℝ, ℂ)

private noncomputable def vecXEuclid (v : Euclid3) : Euclid3 :=
  EuclideanSpace.single (0 : Fin 3) (1 : ℝ) + (2 * v 1) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)

private noncomputable def vecYEuclid (v : Euclid3) : Euclid3 :=
  EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
    (-2 * v 0) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)

private noncomputable def vecTEuclid (_ : Euclid3) : Euclid3 :=
  EuclideanSpace.single (2 : Fin 3) (1 : ℝ)

private lemma deriv_comp_euclid_affine {f : CRHeisenberg 1 → ℂ} {p : CRHeisenberg 1}
    (hf : MDiffH1 f p) (γ : ℝ → CRHeisenberg 1) (w : Euclid3)
    (hγ : ∀ s, euclidCoords 1 (γ s) = euclidCoords 1 p + s • w) :
    deriv (fun s : ℝ ↦ f (γ s)) 0 = fderiv ℝ (f ∘ (euclidCoords 1).symm) (euclidCoords 1 p) w := by
  have hf' := ((mdifferentiableAt_iff_differentiableAt_euclidCoords (n := 1)).mp hf).hasFDerivAt
  have hcurve : HasDerivAt (euclidCoords 1 ∘ γ) w 0 := by
    rw [show euclidCoords 1 ∘ γ = fun s : ℝ ↦ euclidCoords 1 p + s • w from funext hγ]
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add (euclidCoords 1 p)
  have h0 : (euclidCoords 1 ∘ γ) 0 = euclidCoords 1 p := by simp [hγ 0]
  rw [show (fun s : ℝ ↦ f (γ s)) = (f ∘ (euclidCoords 1).symm) ∘ (euclidCoords 1 ∘ γ) from
    funext fun s ↦ congrArg f ((euclidCoords 1).symm_apply_apply (γ s)).symm, ← h0]
  exact ((h0.symm ▸ hf').comp_hasDerivAt 0 hcurve).deriv

/-- Euclidean Fréchet-derivative expansion of `leftXC 0` on `CRHeisenberg 1`. -/
theorem leftXC_zero_eq_fderiv_euclidCoords {f : CRHeisenberg 1 → ℂ} {p : CRHeisenberg 1}
    (hf : MDiffH1 f p) : leftXC 0 f p =
      fderiv ℝ (f ∘ (euclidCoords 1).symm) (euclidCoords 1 p) (EuclideanSpace.single 0 1) +
        2 * (p.zCoord.im : ℂ) *
          fderiv ℝ (f ∘ (euclidCoords 1).symm) (euclidCoords 1 p) (EuclideanSpace.single 2 1) := by
  rw [leftXC_def, deriv_comp_euclid_affine hf (fun s ↦ p * horizBasisRe 0 s)
    (vecXEuclid (euclidCoords 1 p)) (fun s ↦ by
      ext i; fin_cases i <;> simp [vecXEuclid, mul_horizBasisRe, zCoord_def]; ring)]
  simp only [vecXEuclid, map_add, map_smul, euclidCoords_apply, coords_one_one, Complex.real_smul,
    Complex.ofReal_mul, Complex.ofReal_ofNat]

/-- Euclidean Fréchet-derivative expansion of `leftYC 0` on `CRHeisenberg 1`. -/
theorem leftYC_zero_eq_fderiv_euclidCoords {f : CRHeisenberg 1 → ℂ} {p : CRHeisenberg 1}
    (hf : MDiffH1 f p) : leftYC 0 f p =
      fderiv ℝ (f ∘ (euclidCoords 1).symm) (euclidCoords 1 p) (EuclideanSpace.single 1 1) -
        2 * (p.zCoord.re : ℂ) *
          fderiv ℝ (f ∘ (euclidCoords 1).symm) (euclidCoords 1 p) (EuclideanSpace.single 2 1) := by
  rw [leftYC_def, deriv_comp_euclid_affine hf (fun s ↦ p * horizBasisIm 0 s)
    (vecYEuclid (euclidCoords 1 p)) (fun s ↦ by
      ext i; fin_cases i <;> simp [vecYEuclid, mul_horizBasisIm, zCoord_def]; ring)]
  simp only [vecYEuclid, map_add, map_smul, euclidCoords_apply, coords_one_zero, Complex.real_smul,
    Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat]; ring

/-- Euclidean Fréchet-derivative expansion of `vertTC` on `CRHeisenberg 1`. -/
theorem vertTC_eq_fderiv_euclidCoords {f : CRHeisenberg 1 → ℂ} {p : CRHeisenberg 1}
    (hf : MDiffH1 f p) : vertTC f p =
      fderiv ℝ (f ∘ (euclidCoords 1).symm) (euclidCoords 1 p) (EuclideanSpace.single 2 1) :=
  deriv_comp_euclid_affine hf (fun s ↦ p * vertBasis s) (EuclideanSpace.single 2 1) fun s ↦ by
    ext i; fin_cases i <;> simp [mul_vertBasis, zCoord_def]

/-- Explicit `(x, y, t)` partial-derivative expansion `X = ∂_x + 2 y ∂_t` on `CRHeisenberg 1`. -/
theorem leftXC_zero_eq_partial {f : CRHeisenberg 1 → ℂ} {p : CRHeisenberg 1} (hf : MDiffH1 f p) :
    leftXC 0 f p = deriv (fun s : ℝ ↦ f (mk1 (p.zCoord + (s : ℂ)) p.vert)) 0 +
      2 * (p.zCoord.im : ℂ) * deriv (fun s : ℝ ↦ f (mk1 p.zCoord (p.vert + s))) 0 := by
  rw [leftXC_zero_eq_fderiv_euclidCoords hf,
    deriv_comp_euclid_affine hf (fun s ↦ mk1 (p.zCoord + (s : ℂ)) p.vert)
      (EuclideanSpace.single 0 1) (fun s ↦ by ext i; fin_cases i <;> simp),
    deriv_comp_euclid_affine hf (fun s ↦ mk1 p.zCoord (p.vert + s))
      (EuclideanSpace.single 2 1) (fun s ↦ by ext i; fin_cases i <;> simp)]

/-- Explicit `(x, y, t)` partial-derivative expansion `Y = ∂_y - 2 x ∂_t` on `CRHeisenberg 1`. -/
theorem leftYC_zero_eq_partial {f : CRHeisenberg 1 → ℂ} {p : CRHeisenberg 1} (hf : MDiffH1 f p) :
    leftYC 0 f p = deriv (fun s : ℝ ↦ f (mk1 (p.zCoord + Complex.I * (s : ℂ)) p.vert)) 0 -
      2 * (p.zCoord.re : ℂ) * deriv (fun s : ℝ ↦ f (mk1 p.zCoord (p.vert + s))) 0 := by
  rw [leftYC_zero_eq_fderiv_euclidCoords hf,
    deriv_comp_euclid_affine hf (fun s ↦ mk1 (p.zCoord + Complex.I * (s : ℂ)) p.vert)
      (EuclideanSpace.single 1 1) (fun s ↦ by ext i; fin_cases i <;> simp),
    deriv_comp_euclid_affine hf (fun s ↦ mk1 p.zCoord (p.vert + s))
      (EuclideanSpace.single 2 1) (fun s ↦ by ext i; fin_cases i <;> simp)]

/-- Explicit `(x, y, t)` partial-derivative expansion `T = ∂_t` on `CRHeisenberg 1`. -/
theorem vertTC_eq_partial {f : CRHeisenberg 1 → ℂ} {p : CRHeisenberg 1} (hf : MDiffH1 f p) :
    vertTC f p = deriv (fun s : ℝ ↦ f (mk1 p.zCoord (p.vert + s))) 0 := by
  rw [vertTC_eq_fderiv_euclidCoords hf,
    deriv_comp_euclid_affine hf (fun s ↦ mk1 p.zCoord (p.vert + s))
      (EuclideanSpace.single 2 1) (fun s ↦ by ext i; fin_cases i <;> simp)]

private lemma leftXC_zero_zCoord (p : CRHeisenberg 1) : leftXC 0 zCoord p = 1 := by
  rw [leftXC_def, show (fun s : ℝ ↦ (p * horizBasisRe (0 : Fin 1) s).zCoord) =
    fun s : ℝ ↦ p.zCoord + (s : ℂ) by funext s; simp [mul_horizBasisRe, zCoord_def]]
  simpa using ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0
    (hasDerivAt_id (0 : ℝ))).const_add p.zCoord).deriv

private lemma leftYC_zero_zCoord (p : CRHeisenberg 1) : leftYC 0 zCoord p = Complex.I := by
  rw [leftYC_def, show (fun s : ℝ ↦ (p * horizBasisIm (0 : Fin 1) s).zCoord) =
    fun s : ℝ ↦ p.zCoord + (s : ℂ) * Complex.I by funext s; simp [mul_horizBasisIm, zCoord_def]]
  simpa using (((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0
    (hasDerivAt_id (0 : ℝ))).mul_const Complex.I).const_add p.zCoord).deriv

/-- Evaluation `(Z z)(p) = 1` on `CRHeisenberg 1`. -/
@[simp, grind =] theorem crZ1_zCoord (p : CRHeisenberg 1) : crZ1 zCoord p = 1 := by
  rw [crZ1_def, crZ_def, leftXC_zero_zCoord, leftYC_zero_zCoord]
  linear_combination -(2 : ℂ)⁻¹ * Complex.I_sq

/-- Evaluation `(Z̄ z)(p) = 0` on `CRHeisenberg 1`. -/
@[simp, grind =] theorem crZBar1_zCoord (p : CRHeisenberg 1) : crZBar1 zCoord p = 0 := by
  rw [crZBar1_def, crZBar_def, leftXC_zero_zCoord, leftYC_zero_zCoord]
  linear_combination (2 : ℂ)⁻¹ * Complex.I_sq

/-- Evaluation `(T z)(p) = 0` on `CRHeisenberg 1`. -/
@[simp, grind =] theorem vertTC_zCoord (p : CRHeisenberg 1) : vertTC zCoord p = 0 := by
  rw [vertTC_def, show (fun s : ℝ ↦ (p * vertBasis (n := 1) s).zCoord) = fun _ : ℝ ↦ p.zCoord by
    funext s; simp [mul_vertBasis, zCoord_def], deriv_const]

/-- Evaluation `(Z z̄)(p) = 0` on `CRHeisenberg 1`. -/
@[grind =] theorem crZ1_star_zCoord (p : CRHeisenberg 1) :
    crZ1 (fun q ↦ star q.zCoord) p = 0 := by rw [← star_crZBar1, crZBar1_zCoord, star_zero]

/-- Evaluation `(Z̄ z̄)(p) = 1` on `CRHeisenberg 1`. -/
@[grind =] theorem crZBar1_star_zCoord (p : CRHeisenberg 1) :
    crZBar1 (fun q ↦ star q.zCoord) p = 1 := by rw [← star_crZ1, crZ1_zCoord, star_one]

/-- Evaluation `(T z̄)(p) = 0` on `CRHeisenberg 1`. -/
@[grind =] theorem vertTC_star_zCoord (p : CRHeisenberg 1) :
    vertTC (fun q ↦ star q.zCoord) p = 0 := by rw [← star_vertTC, vertTC_zCoord, star_zero]

@[simp, grind =] theorem crZ1_conj_zCoord (p : CRHeisenberg 1) :
    crZ1 (fun q ↦ (starRingEnd ℂ) q.zCoord) p = 0 := crZ1_star_zCoord p

@[simp, grind =] theorem crZBar1_conj_zCoord (p : CRHeisenberg 1) :
    crZBar1 (fun q ↦ (starRingEnd ℂ) q.zCoord) p = 1 := crZBar1_star_zCoord p

@[simp, grind =] theorem vertTC_conj_zCoord (p : CRHeisenberg 1) :
    vertTC (fun q ↦ (starRingEnd ℂ) q.zCoord) p = 0 := vertTC_star_zCoord p

@[simp, grind =] theorem crZ1_comp_conj_zCoord (p : CRHeisenberg 1) :
    crZ1 ((starRingEnd ℂ) ∘ zCoord) p = 0 := crZ1_star_zCoord p

@[simp, grind =] theorem crZBar1_comp_conj_zCoord (p : CRHeisenberg 1) :
    crZBar1 ((starRingEnd ℂ) ∘ zCoord) p = 1 := crZBar1_star_zCoord p

@[simp, grind =] theorem vertTC_comp_conj_zCoord (p : CRHeisenberg 1) :
    vertTC ((starRingEnd ℂ) ∘ zCoord) p = 0 := vertTC_star_zCoord p

private lemma leftX_zero_vert (p : CRHeisenberg 1) :
    leftX 0 CRHeisenberg.vert p = 2 * p.zCoord.im := by
  rw [leftX_def, show (fun s : ℝ ↦ (p * horizBasisRe (0 : Fin 1) s).vert) =
    fun s : ℝ ↦ p.vert + 2 * p.zCoord.im * s by funext s; rw [mul_horizBasisRe, zCoord_def]; ring]
  simp

private lemma leftY_zero_vert (p : CRHeisenberg 1) :
    leftY 0 CRHeisenberg.vert p = -2 * p.zCoord.re := by
  rw [leftY_def, show (fun s : ℝ ↦ (p * horizBasisIm (0 : Fin 1) s).vert) =
    fun s : ℝ ↦ p.vert + (-2 * p.zCoord.re) * s by
    funext s; rw [mul_horizBasisIm, zCoord_def]; ring]
  simp

@[simp, grind =] theorem vertT_vert {n : ℕ} (p : CRHeisenberg n) :
    vertT CRHeisenberg.vert p = 1 := by
  rw [vertT_def, show (fun s : ℝ ↦ (p * vertBasis (n := n) s).vert) = fun s : ℝ ↦ p.vert + s by
    funext s; rw [mul_vertBasis]]; simp

/-- Evaluation `(Z t)(p) = i z̄(p)` on `CRHeisenberg 1`. -/
@[simp, grind =] theorem crZ1_vert (p : CRHeisenberg 1) :
    crZ1 (fun q ↦ (q.vert : ℂ)) p = Complex.I * star p.zCoord := by
  rw [crZ1_def, crZ_ofReal, leftX_zero_vert, leftY_zero_vert]; apply Complex.ext <;> simp

/-- Evaluation `(Z̄ t)(p) = -i z(p)` on `CRHeisenberg 1`. -/
@[simp, grind =] theorem crZBar1_vert (p : CRHeisenberg 1) :
    crZBar1 (fun q ↦ (q.vert : ℂ)) p = -Complex.I * p.zCoord := by
  rw [crZBar1_def, crZBar_ofReal, leftX_zero_vert, leftY_zero_vert]; apply Complex.ext <;> simp

/-- Evaluation `(T t)(p) = 1` on `CRHeisenberg n`. -/
@[grind =] theorem vertTC_vert {n : ℕ} (p : CRHeisenberg n) :
    vertTC (fun q ↦ (q.vert : ℂ)) p = 1 := by rw [vertTC_ofReal, vertT_vert, Complex.ofReal_one]

@[simp, grind =] theorem crZ1_comp_ofReal_vert (p : CRHeisenberg 1) :
    crZ1 (Complex.ofReal ∘ CRHeisenberg.vert) p = Complex.I * star p.zCoord := crZ1_vert p

@[simp, grind =] theorem crZBar1_comp_ofReal_vert (p : CRHeisenberg 1) :
    crZBar1 (Complex.ofReal ∘ CRHeisenberg.vert) p = -Complex.I * p.zCoord := crZBar1_vert p

@[simp, grind =] theorem vertTC_comp_ofReal_vert {n : ℕ} (p : CRHeisenberg n) :
    vertTC (Complex.ofReal ∘ CRHeisenberg.vert) p = 1 := vertTC_vert p

private lemma mdifferentiableAt_coord_pieces (p : CRHeisenberg 1) :
    MDiffH1 zCoord p ∧ MDiffH1 (fun q : CRHeisenberg 1 ↦ star q.zCoord) p ∧
      MDiffH1 (fun q : CRHeisenberg 1 ↦ (q.vert : ℂ)) p ∧
      MDiffH1 (fun q : CRHeisenberg 1 ↦ Complex.I * (q.zCoord * star q.zCoord)) p := by
  have hdz := (contMDiff_zCoord (k := 1)).mdifferentiable one_ne_zero p
  have hdsz := (Complex.conjCLE.contDiff.contMDiff.mdifferentiable one_ne_zero _).comp p hdz
  have hdv := (Complex.ofRealCLM.contDiff.contMDiff.mdifferentiable one_ne_zero _).comp p
    ((contMDiff_vert_one (k := 1)).mdifferentiable one_ne_zero p)
  refine ⟨hdz, hdsz, hdv,
    (mdifferentiableAt_iff_differentiableAt_euclidCoords (n := 1)).mpr ?_⟩
  exact (differentiableAt_const _).mul
    (((mdifferentiableAt_iff_differentiableAt_euclidCoords (n := 1)).mp hdz).mul
      ((mdifferentiableAt_iff_differentiableAt_euclidCoords (n := 1)).mp hdsz))

/-- Evaluation `(Z u)(p) = 2 i z̄(p)` for the complex potential `u = t + i |z|^2`. -/
@[simp, grind =] theorem crZ1_complexPotential (p : CRHeisenberg 1) :
    crZ1 complexPotential p = 2 * Complex.I * star p.zCoord := by
  obtain ⟨hdz, hdsz, hdv, hdmul⟩ := mdifferentiableAt_coord_pieces p
  rw [funext complexPotential_eq_vert_add_mul_conj, crZ1_add hdv hdmul, crZ1_vert, crZ1_const_mul,
    crZ1_mul hdz hdsz, crZ1_zCoord, crZ1_star_zCoord]; ring

/-- Evaluation `(Z̄ u)(p) = 0`: `complexPotential` is annihilated by `crZBar1`. -/
@[simp, grind =] theorem crZBar1_complexPotential (p : CRHeisenberg 1) :
    crZBar1 complexPotential p = 0 := by
  obtain ⟨hdz, hdsz, hdv, hdmul⟩ := mdifferentiableAt_coord_pieces p
  rw [funext complexPotential_eq_vert_add_mul_conj, crZBar1_add hdv hdmul, crZBar1_vert,
    crZBar1_const_mul, crZBar1_mul hdz hdsz, crZBar1_zCoord, crZBar1_star_zCoord]; ring

/-- Evaluation `(T u)(p) = 1` for the complex potential `u = t + i |z|^2`. -/
@[simp, grind =] theorem vertTC_complexPotential (p : CRHeisenberg 1) :
    vertTC complexPotential p = 1 := by
  obtain ⟨hdz, hdsz, hdv, hdmul⟩ := mdifferentiableAt_coord_pieces p
  rw [funext complexPotential_eq_vert_add_mul_conj, vertTC_add (n := 1) hdv hdmul, vertTC_vert,
    vertTC_const_mul, vertTC_mul (n := 1) hdz hdsz, vertTC_zCoord, vertTC_star_zCoord]; ring

/-- Evaluation `(Z ū)(p) = 0` for the conjugate complex potential. -/
@[grind =] theorem crZ1_star_complexPotential (p : CRHeisenberg 1) :
    crZ1 (fun q ↦ star q.complexPotential) p = 0 := by
  rw [← star_crZBar1, crZBar1_complexPotential, star_zero]

/-- Evaluation `(Z̄ ū)(p) = -2 i z(p)` for the conjugate complex potential. -/
@[grind =] theorem crZBar1_star_complexPotential (p : CRHeisenberg 1) :
    crZBar1 (fun q ↦ star q.complexPotential) p = -2 * Complex.I * p.zCoord := by
  rw [← star_crZ1, crZ1_complexPotential]
  simp only [star_mul', star_ofNat, Complex.star_def, Complex.conj_I, Complex.conj_conj]; ring

/-- Evaluation `(T ū)(p) = 1` for the conjugate complex potential. -/
@[grind =] theorem vertTC_star_complexPotential (p : CRHeisenberg 1) :
    vertTC (fun q ↦ star q.complexPotential) p = 1 := by
  rw [← star_vertTC, vertTC_complexPotential, star_one]

@[simp, grind =] theorem crZ1_conj_complexPotential (p : CRHeisenberg 1) :
    crZ1 (fun q ↦ (starRingEnd ℂ) q.complexPotential) p = 0 := crZ1_star_complexPotential p

@[simp, grind =] theorem crZBar1_conj_complexPotential (p : CRHeisenberg 1) :
    crZBar1 (fun q ↦ (starRingEnd ℂ) q.complexPotential) p = -2 * Complex.I * p.zCoord :=
  crZBar1_star_complexPotential p

@[simp, grind =] theorem vertTC_conj_complexPotential (p : CRHeisenberg 1) :
    vertTC (fun q ↦ (starRingEnd ℂ) q.complexPotential) p = 1 := vertTC_star_complexPotential p

@[simp, grind =] theorem crZ1_comp_conj_complexPotential (p : CRHeisenberg 1) :
    crZ1 ((starRingEnd ℂ) ∘ complexPotential) p = 0 := crZ1_star_complexPotential p

@[simp, grind =] theorem crZBar1_comp_conj_complexPotential (p : CRHeisenberg 1) :
    crZBar1 ((starRingEnd ℂ) ∘ complexPotential) p = -2 * Complex.I * p.zCoord :=
  crZBar1_star_complexPotential p

@[simp, grind =] theorem vertTC_comp_conj_complexPotential (p : CRHeisenberg 1) :
    vertTC ((starRingEnd ℂ) ∘ complexPotential) p = 1 := vertTC_star_complexPotential p

end DimOnePartialsAndCoords

/-! ### Heisenberg CR Commutation Relations on `CRHeisenberg 1` -/

section CommutationRelations

local notation:max "Euclid3" => EuclideanSpace ℝ (Fin 3)
local notation "MDiffH1" => MDifferentiableAt 𝓘(ℝ, Euclid3) 𝓘(ℝ, ℂ)
local notation "CMDiff2H1" => ContMDiffAt 𝓘(ℝ, Euclid3) 𝓘(ℝ, ℂ) 2

private lemma contDiff_vecXEuclid : ContDiff ℝ ω vecXEuclid :=
  contDiff_const.add
    ((contDiff_const.mul (EuclideanSpace.proj 1 : Euclid3 →L[ℝ] ℝ).contDiff).smul contDiff_const)

private lemma contDiff_vecYEuclid : ContDiff ℝ ω vecYEuclid :=
  contDiff_const.add
    ((contDiff_const.mul (EuclideanSpace.proj 0 : Euclid3 →L[ℝ] ℝ).contDiff).smul contDiff_const)

private lemma contDiff_vecTEuclid : ContDiff ℝ ω vecTEuclid := contDiff_const

private lemma hasFDerivAt_shear (i j : Fin 3) (c : ℝ) (v : Euclid3) :
    HasFDerivAt (fun w : Euclid3 ↦
        EuclideanSpace.single i (1 : ℝ) + (c * w j) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
      ((c • (EuclideanSpace.proj j : Euclid3 →L[ℝ] ℝ)).smulRight
        (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))) v := by
  have hproj : HasFDerivAt (fun w : Euclid3 ↦ c * w j)
      (c • (EuclideanSpace.proj j : Euclid3 →L[ℝ] ℝ)) v := by
    simpa using ((EuclideanSpace.proj j : Euclid3 →L[ℝ] ℝ).hasFDerivAt.const_mul c)
  rw [← zero_add ((c • (EuclideanSpace.proj j : Euclid3 →L[ℝ] ℝ)).smulRight
    (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)))]
  exact (hasFDerivAt_const (EuclideanSpace.single i (1 : ℝ)) v).fun_add
    (hproj.smul_const (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)))

private lemma lieBracket_vecXEuclid_vecYEuclid (v : Euclid3) :
    VectorField.lieBracket ℝ vecXEuclid vecYEuclid v = (-4 : ℝ) • vecTEuclid v := by
  rw [VectorField.lieBracket_eq]; dsimp only
  rw [(show HasFDerivAt vecYEuclid _ v from hasFDerivAt_shear 1 0 (-2) v).fderiv,
    (show HasFDerivAt vecXEuclid _ v from hasFDerivAt_shear 0 1 2 v).fderiv]
  ext i; fin_cases i <;> simp [vecXEuclid, vecYEuclid, vecTEuclid]; ring

private lemma lieBracket_vecTEuclid_vecXEuclid (v : Euclid3) :
    VectorField.lieBracket ℝ vecTEuclid vecXEuclid v = 0 := by
  rw [VectorField.lieBracket_eq]; dsimp only
  rw [(show HasFDerivAt vecXEuclid _ v from hasFDerivAt_shear 0 1 2 v).fderiv,
    show vecTEuclid = fun _ ↦ EuclideanSpace.single (2 : Fin 3) (1 : ℝ) from rfl,
    (hasFDerivAt_const (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) v).fderiv]
  ext i; fin_cases i <;> simp

private lemma lieBracket_vecTEuclid_vecYEuclid (v : Euclid3) :
    VectorField.lieBracket ℝ vecTEuclid vecYEuclid v = 0 := by
  rw [VectorField.lieBracket_eq]; dsimp only
  rw [(show HasFDerivAt vecYEuclid _ v from hasFDerivAt_shear 1 0 (-2) v).fderiv,
    show vecTEuclid = fun _ ↦ EuclideanSpace.single (2 : Fin 3) (1 : ℝ) from rfl,
    (hasFDerivAt_const (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) v).fderiv]
  ext i; fin_cases i <;> simp

private lemma leftXC_zero_eq_fderiv_vecXEuclid {f : CRHeisenberg 1 → ℂ} {p : CRHeisenberg 1}
    (hf : MDiffH1 f p) : leftXC 0 f p =
      fderiv ℝ (f ∘ (euclidCoords 1).symm) (euclidCoords 1 p) (vecXEuclid (euclidCoords 1 p)) := by
  rw [leftXC_zero_eq_fderiv_euclidCoords hf]
  simp only [vecXEuclid, map_add, map_smul, euclidCoords_apply, coords_one_one, Complex.real_smul,
    Complex.ofReal_mul, Complex.ofReal_ofNat]

private lemma leftYC_zero_eq_fderiv_vecYEuclid {f : CRHeisenberg 1 → ℂ} {p : CRHeisenberg 1}
    (hf : MDiffH1 f p) : leftYC 0 f p =
      fderiv ℝ (f ∘ (euclidCoords 1).symm) (euclidCoords 1 p) (vecYEuclid (euclidCoords 1 p)) := by
  rw [leftYC_zero_eq_fderiv_euclidCoords hf]
  simp only [vecYEuclid, map_add, map_smul, euclidCoords_apply, coords_one_zero, Complex.real_smul,
    Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat]; ring

private lemma diffAt_fderiv_vec {f : CRHeisenberg 1 → ℂ} {p : CRHeisenberg 1} (hf : CMDiff2H1 f p)
    {V : Euclid3 → Euclid3} (hV : ContDiff ℝ ω V) :
    DifferentiableAt ℝ (fun w ↦ fderiv ℝ (f ∘ (euclidCoords 1).symm) w (V w))
      (euclidCoords 1 p) :=
  ((((contMDiffAt_iff_contDiffAt_euclidCoords (n := 1)).mp hf).fderiv_right (m := 1)
    (by norm_num)).clm_apply (hV.contDiffAt.of_le le_top)).differentiableAt one_ne_zero

private lemma eval_euclid_commutator {f : CRHeisenberg 1 → ℂ} {p : CRHeisenberg 1}
    (hf : CMDiff2H1 f p) {D₁ D₂ : (CRHeisenberg 1 → ℂ) → CRHeisenberg 1 → ℂ}
    {V₁ V₂ : Euclid3 → Euclid3} (hV₁ : ContDiff ℝ ω V₁) (hV₂ : ContDiff ℝ ω V₂)
    (hgerm₁ : ∀ {g h : CRHeisenberg 1 → ℂ}, g =ᶠ[𝓝 p] h → D₁ g p = D₁ h p)
    (hgerm₂ : ∀ {g h : CRHeisenberg 1 → ℂ}, g =ᶠ[𝓝 p] h → D₂ g p = D₂ h p)
    (heq₁ : ∀ {g : CRHeisenberg 1 → ℂ} {q}, MDiffH1 g q →
      D₁ g q = fderiv ℝ (g ∘ (euclidCoords 1).symm) (euclidCoords 1 q) (V₁ (euclidCoords 1 q)))
    (heq₂ : ∀ {g : CRHeisenberg 1 → ℂ} {q}, MDiffH1 g q →
      D₂ g q = fderiv ℝ (g ∘ (euclidCoords 1).symm) (euclidCoords 1 q) (V₂ (euclidCoords 1 q))) :
    D₁ (D₂ f) p - D₂ (D₁ f) p = fderiv ℝ (f ∘ (euclidCoords 1).symm) (euclidCoords 1 p)
      (VectorField.lieBracket ℝ V₁ V₂ (euclidCoords 1 p)) := by
  have hmd : ∀ᶠ q in 𝓝 p, MDiffH1 f q :=
    ((contMDiffAt_iff_contMDiffAt_nhds (n := 2) (by simp)).mp hf).mono fun _ hq ↦
      (hq.of_le one_le_two).mdifferentiableAt one_ne_zero
  let g₁ : Euclid3 → ℂ := fun w ↦ fderiv ℝ (f ∘ (euclidCoords 1).symm) w (V₁ w)
  let g₂ : Euclid3 → ℂ := fun w ↦ fderiv ℝ (f ∘ (euclidCoords 1).symm) w (V₂ w)
  have hcomp₁ : (fun q ↦ g₁ (euclidCoords 1 q)) ∘ (euclidCoords 1).symm = g₁ :=
    funext fun w ↦ congrArg g₁ ((euclidCoords 1).apply_symm_apply w)
  have hcomp₂ : (fun q ↦ g₂ (euclidCoords 1 q)) ∘ (euclidCoords 1).symm = g₂ :=
    funext fun w ↦ congrArg g₂ ((euclidCoords 1).apply_symm_apply w)
  rw [hgerm₁ (hmd.mono fun _ hq ↦ heq₂ hq),
    heq₁ ((mdifferentiableAt_iff_differentiableAt_euclidCoords (n := 1)).mpr
      (hcomp₂.symm ▸ diffAt_fderiv_vec hf hV₂)), hcomp₂,
    hgerm₂ (hmd.mono fun _ hq ↦ heq₁ hq),
    heq₂ ((mdifferentiableAt_iff_differentiableAt_euclidCoords (n := 1)).mpr
      (hcomp₁.symm ▸ diffAt_fderiv_vec hf hV₁)), hcomp₁]
  exact (VectorField.fderiv_apply_lieBracket
    ((contMDiffAt_iff_contDiffAt_euclidCoords (n := 1)).mp hf) (by simp)
    (hV₁.differentiable (by simp) _) (hV₂.differentiable (by simp) _)).symm

private lemma mdifferentiableAt_leftXCYC_of_contMDiffAt_two {f : CRHeisenberg 1 → ℂ}
    {p : CRHeisenberg 1} (hf : CMDiff2H1 f p) :
    MDiffH1 (leftXC 0 f) p ∧ MDiffH1 (fun q ↦ Complex.I * leftYC 0 f q) p := by
  have hmd : ∀ᶠ q in 𝓝 p, MDiffH1 f q :=
    ((contMDiffAt_iff_contMDiffAt_nhds (n := 2) (by simp)).mp hf).mono fun _ hq ↦
      (hq.of_le one_le_two).mdifferentiableAt one_ne_zero
  have hmk : ∀ {V}, ContDiff ℝ ω V → MDiffH1
      (fun q ↦ fderiv ℝ (f ∘ (euclidCoords 1).symm) (euclidCoords 1 q)
        (V (euclidCoords 1 q))) p := fun hV ↦
    (mdifferentiableAt_iff_differentiableAt_euclidCoords (n := 1)).mpr <|
      (diffAt_fderiv_vec hf hV).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ by
        simp only [Function.comp_apply, Homeomorph.apply_symm_apply])
  have hX_ev : leftXC 0 f =ᶠ[𝓝 p] _ := hmd.mono fun _ hq ↦ leftXC_zero_eq_fderiv_vecXEuclid hq
  have hY_ev : leftYC 0 f =ᶠ[𝓝 p] _ := hmd.mono fun _ hq ↦ leftYC_zero_eq_fderiv_vecYEuclid hq
  have hdY := hY_ev.symm.mdifferentiableAt_iff.mp (hmk contDiff_vecYEuclid)
  refine ⟨hX_ev.symm.mdifferentiableAt_iff.mp (hmk contDiff_vecXEuclid),
    (mdifferentiableAt_iff_differentiableAt_euclidCoords (n := 1)).mpr ?_⟩
  exact (differentiableAt_const _).mul
    ((mdifferentiableAt_iff_differentiableAt_euclidCoords (n := 1)).mp hdY)

/-- Real Heisenberg bracket identity $(X Y f - Y X f)(p) = -4\,(T f)(p)$ for `f` of class `C^2`
in a neighborhood of `p`. -/
theorem leftXC_leftYC_sub_leftYC_leftXC {f : CRHeisenberg 1 → ℂ} {p : CRHeisenberg 1}
    (hf : CMDiff2H1 f p) : leftXC 0 (leftYC 0 f) p - leftYC 0 (leftXC 0 f) p = -4 * vertTC f p := by
  rw [eval_euclid_commutator hf contDiff_vecXEuclid contDiff_vecYEuclid
    (fun h ↦ h.leftXC_eq 0) (fun h ↦ h.leftYC_eq 0)
    (fun hq ↦ leftXC_zero_eq_fderiv_vecXEuclid hq) (fun hq ↦ leftYC_zero_eq_fderiv_vecYEuclid hq),
    lieBracket_vecXEuclid_vecYEuclid, map_smul, vecTEuclid,
    ← vertTC_eq_fderiv_euclidCoords ((hf.of_le one_le_two).mdifferentiableAt one_ne_zero),
    Complex.real_smul]; push_cast; ring

/-- Centrality $(T X f)(p) = (X T f)(p)$ on `CRHeisenberg 1` for `f` of class `C^2` near `p`. -/
theorem vertTC_leftXC {f : CRHeisenberg 1 → ℂ} {p : CRHeisenberg 1} (hf : CMDiff2H1 f p) :
    vertTC (leftXC 0 f) p = leftXC 0 (vertTC f) p := by
  have h := eval_euclid_commutator hf contDiff_vecTEuclid contDiff_vecXEuclid
    (fun h ↦ h.vertTC_eq) (fun h ↦ h.leftXC_eq 0)
    (fun hq ↦ vertTC_eq_fderiv_euclidCoords hq) (fun hq ↦ leftXC_zero_eq_fderiv_vecXEuclid hq)
  rwa [lieBracket_vecTEuclid_vecXEuclid, map_zero, sub_eq_zero] at h

/-- Centrality $(T Y f)(p) = (Y T f)(p)$ on `CRHeisenberg 1` for `f` of class `C^2` near `p`. -/
theorem vertTC_leftYC {f : CRHeisenberg 1 → ℂ} {p : CRHeisenberg 1} (hf : CMDiff2H1 f p) :
    vertTC (leftYC 0 f) p = leftYC 0 (vertTC f) p := by
  have h := eval_euclid_commutator hf contDiff_vecTEuclid contDiff_vecYEuclid
    (fun h ↦ h.vertTC_eq) (fun h ↦ h.leftYC_eq 0)
    (fun hq ↦ vertTC_eq_fderiv_euclidCoords hq) (fun hq ↦ leftYC_zero_eq_fderiv_vecYEuclid hq)
  rwa [lieBracket_vecTEuclid_vecYEuclid, map_zero, sub_eq_zero] at h

/-- Heisenberg CR commutator $(Z \overline{Z} f)(p) - (\overline{Z} Z f)(p) = -2 i\,(T f)(p)$
for `f : CRHeisenberg 1 → ℂ` of class `C^2` in a neighborhood of `p`. -/
theorem crZ1_crZBar1_sub_crZBar1_crZ1 {f : CRHeisenberg 1 → ℂ} {p : CRHeisenberg 1}
    (hf : CMDiff2H1 f p) : crZ1 (crZBar1 f) p - crZBar1 (crZ1 f) p =
      -2 * Complex.I * vertTC f p := by
  obtain ⟨hdX, hIdY⟩ := mdifferentiableAt_leftXCYC_of_contMDiffAt_two hf
  have hZ : crZ1 f = fun q ↦ (2 : ℂ)⁻¹ * (leftXC 0 f q - Complex.I * leftYC 0 f q) := rfl
  have hZB : crZBar1 f = fun q ↦ (2 : ℂ)⁻¹ * (leftXC 0 f q + Complex.I * leftYC 0 f q) := rfl
  rw [hZB, hZ, crZ1_const_mul, crZBar1_const_mul, crZ1_add hdX hIdY, crZBar1_sub hdX hIdY,
    crZ1_const_mul, crZBar1_const_mul, crZ1_def, crZ1_def, crZBar1_def, crZBar1_def,
    crZ_def, crZ_def, crZBar_def, crZBar_def]
  linear_combination (2 : ℂ)⁻¹ * Complex.I * leftXC_leftYC_sub_leftYC_leftXC hf

/-- Commutativity $(T Z f)(p) = (Z T f)(p)$ on `CRHeisenberg 1` for `f` of class `C^2` near `p`. -/
theorem vertTC_crZ1 {f : CRHeisenberg 1 → ℂ} {p : CRHeisenberg 1} (hf : CMDiff2H1 f p) :
    vertTC (crZ1 f) p = crZ1 (vertTC f) p := by
  obtain ⟨hdX, hIdY⟩ := mdifferentiableAt_leftXCYC_of_contMDiffAt_two hf
  have hZ : crZ1 f = fun q ↦ (2 : ℂ)⁻¹ * (leftXC 0 f q - Complex.I * leftYC 0 f q) := rfl
  rw [hZ, vertTC_const_mul, vertTC_sub (n := 1) hdX hIdY, vertTC_const_mul,
    vertTC_leftXC hf, vertTC_leftYC hf, crZ1_def, crZ_def]

/-- Commutativity $(T \overline{Z} f)(p) = (\overline{Z} T f)(p)$ on `CRHeisenberg 1` for `f` of
class `C^2` in a neighborhood of `p`. -/
theorem vertTC_crZBar1 {f : CRHeisenberg 1 → ℂ} {p : CRHeisenberg 1} (hf : CMDiff2H1 f p) :
    vertTC (crZBar1 f) p = crZBar1 (vertTC f) p := by
  have hsf : CMDiff2H1 (fun q ↦ star (f q)) p :=
    (Complex.conjCLE.contDiff.of_le le_top).contMDiff.contMDiffAt.comp p hf
  simpa only [star_vertTC, star_crZ1, star_crZBar1, star_star] using
    congrArg star (vertTC_crZ1 hsf)

end CommutationRelations

end CRHeisenberg
