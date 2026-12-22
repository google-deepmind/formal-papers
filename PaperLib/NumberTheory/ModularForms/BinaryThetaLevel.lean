module

public import PaperLib.NumberTheory.ModularForms.MoonshineGroup.Basic
public import TauCeti.Algebra.Module.ZLattice.ModelShell
public import TauCeti.LinearAlgebra.IntegralLattice.StandardCoordinates
public import TauCeti.NumberTheory.ModularForms.ThetaSeries.GeneralLevel

import TauCeti.LinearAlgebra.IntegralLattice.AntipodalPairs.ModTwo
import TauCeti.LinearAlgebra.IntegralLattice.PosDef.Gram
import TauCeti.LinearAlgebra.Matrix.PosDef.Basic
import TauCeti.NumberTheory.ModularForms.ThetaSeries.Fricke
import TauCeti.NumberTheory.ModularForms.ThetaSeries.Functoriality
import TauCeti.NumberTheory.ModularForms.ThetaSeries.RealModel

/-!
# Even Gram Lattices and Weight-One Theta Series of Binary Quadratic Forms

Every integral binary quadratic form $Q(x, y) = a x^2 + b x y + c y^2$ ($a, b, c \in \mathbb{Z}$)
determines the even symmetric Gram matrix
$G_{a, b, c} = \begin{pmatrix} 2a & b \\ b & 2c \end{pmatrix}$ of determinant $D = 4 a c - b^2$,
presenting an even rank-two rational integral lattice `TauCeti.IntegralLattice.binaryFormLattice`
on $\mathbb{Q}^2$ whose norm on $(x, y) \in \mathbb{Z}^2$ is $2 (a x^2 + b x y + c y^2)$.

When $a > 0$ and $D = 4 a c - b^2 > 0$, `binaryFormLattice a b c` is positive definite, its level
divides $D$ (with equality `level = D` when $\gcd(|a|, |b|, |c|) = 1$), and its real model has
signed discriminant $-D$. Its theta series
$\Theta_{a, b, c}(\tau) = \sum_{(x, y) \in \mathbb{Z}^2} e^{2 \pi i (a x^2 + b x y + c y^2) \tau}$
is a holomorphic weight-one modular form bounded at all cusps, transforming on $\Gamma_0(D)$ by
$\bigl(\frac{-D}{A_{1, 1}}\bigr)$ and satisfying the Fricke eigenform law
$\Theta_{a, b, c} \mid_1 W_D = -i \, \Theta_{a, b, c}$ under `ModularForm.frickeGL`, proved via the
explicit $\mathbb{R}$-linear isometry carrying $\sqrt{D} \cdot L_{\mathbb{R}}^\vee$ onto
$L_{\mathbb{R}}$ induced by $J G_{a, b, c}$ with
$J = \begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix}$.

## Main declarations

- `ZLattice.thetaSeries_map`, `ZLattice.thetaSeries_slash_modularForm_frickeGL`,
  `ZLattice.thetaSeries_slash_frickeGL_of_dual_isometry`.
- `TauCeti.IntegralLattice.representationNumber_zero_eq_one`,
  `TauCeti.IntegralLattice.even_representationNumber_of_ne_zero`,
  `TauCeti.IntegralLattice.even_representationNumber_of_pos`.
- `TauCeti.IntegralLattice.binaryFormGram`, `TauCeti.IntegralLattice.binaryFormLattice`,
  `TauCeti.IntegralLattice.binaryFormGram_isSymm`,
  `TauCeti.IntegralLattice.isEven_binaryFormLattice`,
  `TauCeti.IntegralLattice.norm_binaryFormLattice_intCast`,
  `TauCeti.IntegralLattice.determinant_binaryFormLattice`,
  `TauCeti.IntegralLattice.isPosDef_binaryFormLattice_iff`,
  `TauCeti.IntegralLattice.signedDiscr_binaryFormLattice_realModel`.
- `TauCeti.IntegralLattice.level_binaryFormLattice_dvd`,
  `TauCeti.IntegralLattice.level_realModel_binaryFormLattice_dvd`,
  `TauCeti.IntegralLattice.level_binaryFormLattice_eq_of_ne_zero`,
  `TauCeti.IntegralLattice.level_binaryFormLattice_eq_of_isCoprime`.
- `TauCeti.IntegralLattice.binaryThetaSeries`, `TauCeti.IntegralLattice.binaryThetaForm`,
  `TauCeti.IntegralLattice.binaryThetaSeries_mdifferentiable`,
  `TauCeti.IntegralLattice.binaryThetaSeries_isBoundedAt_cusps`,
  `TauCeti.IntegralLattice.binaryThetaSeries_slash_Gamma0`,
  `TauCeti.IntegralLattice.qExpansion_binaryThetaSeries_coeff`,
  `TauCeti.IntegralLattice.binaryThetaSeries_eq_tsum`,
  `TauCeti.IntegralLattice.binaryFormDualRealModelIsometry`,
  `TauCeti.IntegralLattice.binaryThetaSeries_slash_frickeGL`.
- `TauCeti.IntegralLattice.level_binaryFormLattice_one_one_three`,
  `TauCeti.IntegralLattice.level_binaryFormLattice_one_zero_one`,
  `TauCeti.IntegralLattice.representationNumber_binaryFormLattice_one_zero_one_two`,
  `TauCeti.IntegralLattice.level_binaryFormLattice_two_zero_two_ne_discriminant`.

## References

* Frits Beukers, Wei-Lun Tsai, Dongxi Ye, *Lucas congruences using modular forms*,
  arXiv:2408.16616 (2024) (source licensed under CC BY 4.0).
-/

public section

open Complex Matrix.SpecialLinearGroup Module TensorProduct
open UpperHalfPlane hiding I
open scoped Manifold Matrix MatrixGroups ModularForm Pointwise Real RealInnerProductSpace
  UpperHalfPlane

/-! ### 1. General Fricke Dual-Isometry Law for Lattice Theta Series -/

namespace ZLattice

section MapAndFricke

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]

section NormedSpace

variable [NormedSpace ℝ E] [NormedSpace ℝ F]

/-- Pushing a lattice forward along a linear isometry equivalence preserves its theta series. -/
theorem thetaSeries_map (L : Submodule ℤ F) (e : F ≃ₗᵢ[ℝ] E) :
    thetaSeries (L.map (e.toLinearEquiv.restrictScalars ℤ).toLinearMap) = thetaSeries L := by
  have hcomap : ZLattice.comap ℝ (L.map (e.toLinearEquiv.restrictScalars ℤ).toLinearMap)
      e.toLinearEquiv.toLinearMap = L := by
    ext x; simp only [mem_comap, Submodule.mem_map, LinearEquiv.coe_toLinearMap,
      LinearEquiv.restrictScalars_apply]
    exact ⟨fun ⟨y, hy, hye⟩ ↦ e.injective hye ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩
  ext τ; rw [← thetaSeries_comap _ e τ, hcomap]

end NormedSpace

section InnerProduct

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma modularForm_frickeGL_eq_mul_scalar (N : ℕ) (hN : 0 < N) :
    ModularForm.frickeGL N hN =
      have : NeZero N := ⟨hN.ne'⟩
      TauCeti.frickeGL ℝ N * Matrix.GeneralLinearGroup.scalar (Fin 2)
        (Units.mk0 (√(N : ℝ))⁻¹ (inv_ne_zero (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)).ne')) := by
  have hN0 : NeZero N := ⟨hN.ne'⟩
  have hsq : √(N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)).ne'
  have hN_eq : √(N : ℝ) = (N : ℝ) * (√(N : ℝ))⁻¹ := by
    rw [← div_eq_mul_inv, eq_div_iff hsq]; exact Real.mul_self_sqrt (Nat.cast_nonneg N)
  ext i j
  change (ModularForm.frickeGL N hN : Matrix (Fin 2) (Fin 2) ℝ) i j =
    ((TauCeti.frickeGL ℝ N : Matrix (Fin 2) (Fin 2) ℝ) * ((Matrix.GeneralLinearGroup.scalar (Fin 2)
      (Units.mk0 (√(N : ℝ))⁻¹ (inv_ne_zero hsq)) : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)) i j
  fin_cases i <;> fin_cases j
  · simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.GeneralLinearGroup.coe_scalar,
      Matrix.scalar_apply]
  · simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.GeneralLinearGroup.coe_scalar,
      Matrix.scalar_apply, one_div]
  · simp only [Fin.mk_one, Fin.isValue, Fin.zero_eta, ModularForm.frickeGL_apply_one_zero,
      TauCeti.coe_frickeGL, Matrix.GeneralLinearGroup.coe_scalar, Units.val_mk0,
      Matrix.scalar_apply, Matrix.mul_diagonal, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_fin_one, Matrix.cons_val_one]; exact hN_eq
  · simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.GeneralLinearGroup.coe_scalar,
      Matrix.scalar_apply]

private lemma slash_modularForm_frickeGL_eq_atkinLehnerNormalizer {N : ℕ} (hN : 0 < N)
    (k : ℤ) (f : ℍ → ℂ) :
    f ∣[k] ModularForm.frickeGL N hN =
      have : NeZero N := ⟨hN.ne'⟩
      TauCeti.atkinLehnerNormalizer N k • (f ∣[k] TauCeti.frickeGL ℝ N) := by
  have hN0 : NeZero N := ⟨hN.ne'⟩
  have hsq : √(N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)).ne'
  have hsc : ((((Units.mk0 (√(N : ℝ))⁻¹ (inv_ne_zero hsq) : ℝˣ) : ℝ) : ℂ)) ^ (k - 2) =
      TauCeti.atkinLehnerNormalizer N k := by
    rw [TauCeti.atkinLehnerNormalizer_def, Units.val_mk0, Complex.ofReal_inv, inv_zpow,
      ← zpow_neg, show -(k - 2) = 2 - k by ring]
  rw [modularForm_frickeGL_eq_mul_scalar N hN, SlashAction.slash_mul, ModularForm.slash_scalar, hsc]

/-- Slashing the theta series of a full lattice `L` of rank `2k` by the determinant-one Fricke
matrix `ModularForm.frickeGL N hN` yields `(-I)^k (√N)^k (covolume L)⁻¹ • Θ_{√N • L^∨}`. -/
theorem thetaSeries_slash_modularForm_frickeGL [MeasurableSpace E] [BorelSpace E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] {k : ℕ} (hk : finrank ℝ E = 2 * k)
    (N : ℕ) (hN : 0 < N) :
    thetaSeries L ∣[(k : ℤ)] ModularForm.frickeGL N hN =
      ((-I) ^ k * (√(N : ℝ) : ℂ) ^ k * (covolume L : ℂ)⁻¹) • thetaSeries (√(N : ℝ) • dual L) := by
  have hN0 : NeZero N := ⟨hN.ne'⟩
  rw [slash_modularForm_frickeGL_eq_atkinLehnerNormalizer hN (k : ℤ),
    atkinLehnerNormalizer_smul_thetaSeries_slash_frickeGL L N hk]

/-- **Fricke eigenform law for self-dual-up-to-`√N` lattices.** If `L` is a full lattice in a real
inner product space `E` of dimension `2k` and `e : E ≃ₗᵢ[ℝ] E` carries `√N • L^∨` onto `L`, then
`thetaSeries L ∣[k] ModularForm.frickeGL N hN = (-I)^k • thetaSeries L`. -/
theorem thetaSeries_slash_frickeGL_of_dual_isometry (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] {k : ℕ} (hk : finrank ℝ E = 2 * k) {N : ℕ} (hN : 0 < N) (e : E ≃ₗᵢ[ℝ] E)
    (he : (√(N : ℝ) • dual L).map (e.toLinearEquiv.restrictScalars ℤ).toLinearMap = L) :
    thetaSeries L ∣[(k : ℤ)] ModularForm.frickeGL N hN = (-I) ^ k • thetaSeries L := by
  borelize E
  have hs : 0 < √(N : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)
  have hNs : NeZero √(N : ℝ) := ⟨hs.ne'⟩
  have hmap_eq : ZLattice.comap ℝ L e.toLinearEquiv.toLinearMap = √(N : ℝ) • dual L := by
    ext x; rw [mem_comap]; refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · rw [← he] at hx; obtain ⟨y, hy, hye⟩ := Submodule.mem_map.mp hx
      exact (e.injective hye) ▸ hy
    · rw [← he]; exact Submodule.mem_map.mpr ⟨x, hx, rfl⟩
  have hcov_pos : 0 < covolume L MeasureTheory.volume := covolume_pos L MeasureTheory.volume
  have hcov_eq : covolume L MeasureTheory.volume = √(N : ℝ) ^ k := by
    have hdet1 : det (ZLattice.comap ℝ L e.toLinearEquiv.toLinearMap) = det L := det_comap L e
    rw [hmap_eq, det_smul (dual L), det_dual, hk, det_def L] at hdet1
    have hpow4 : √(N : ℝ) ^ (2 * (2 * k)) = ((√(N : ℝ) ^ k) ^ 2) ^ 2 := by
      rw [mul_comm 2 (2 * k), pow_mul, mul_comm 2 k, pow_mul]
    have hsq_eq : (covolume L MeasureTheory.volume ^ 2) ^ 2 = ((√(N : ℝ) ^ k) ^ 2) ^ 2 := by
      have hne : covolume L MeasureTheory.volume ^ 2 ≠ 0 := pow_ne_zero 2 hcov_pos.ne'
      calc (covolume L MeasureTheory.volume ^ 2) ^ 2
          = covolume L MeasureTheory.volume ^ 2 * covolume L MeasureTheory.volume ^ 2 := sq _
        _ = (√(N : ℝ) ^ (2 * (2 * k)) * (covolume L MeasureTheory.volume ^ 2)⁻¹) *
              covolume L MeasureTheory.volume ^ 2 := by conv_lhs => enter [1]; rw [← hdet1]
        _ = √(N : ℝ) ^ (2 * (2 * k)) := inv_mul_cancel_right₀ hne _
        _ = ((√(N : ℝ) ^ k) ^ 2) ^ 2 := hpow4
    exact (pow_left_inj₀ hcov_pos.le (pow_nonneg hs.le k) two_ne_zero).mp
      ((pow_left_inj₀ (sq_nonneg _) (sq_nonneg _) two_ne_zero).mp hsq_eq)
  have hcovC : (√(N : ℝ) : ℂ) ^ k * (covolume L MeasureTheory.volume : ℂ)⁻¹ = 1 := by
    rw [hcov_eq, Complex.ofReal_pow]
    exact mul_inv_cancel₀ (pow_ne_zero k (Complex.ofReal_ne_zero.mpr hs.ne'))
  rw [thetaSeries_slash_modularForm_frickeGL L hk N hN,
    show thetaSeries (√(N : ℝ) • dual L) = thetaSeries L by
      rw [← thetaSeries_map (√(N : ℝ) • dual L) e, he], mul_assoc, hcovC, mul_one]

end InnerProduct
end MapAndFricke
end ZLattice

/-! ### 2. Parity of Representation Numbers of Positive Definite Integral Lattices -/

namespace TauCeti.IntegralLattice

section GeneralRepresentationParity

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

/-- A positive definite integral lattice represents `0` exactly once (`r_L(0) = 1`). -/
theorem representationNumber_zero_eq_one {L : IntegralLattice V} (hL : L.IsPosDef) :
    L.representationNumber 0 = 1 :=
  representationNumber_zero_of_anisotropic fun x hx ↦
    hL.anisotropic x (by rwa [LinearMap.BilinMap.toQuadraticMap_apply, ← norm_apply])

/-- Every nonzero rational norm shell of a positive definite integral lattice has even
cardinality, via the fixed-point-free antipodal involution `v ↦ -v`. -/
theorem even_representationNumber_of_ne_zero {L : IntegralLattice V} (hL : L.IsPosDef) {q : ℚ}
    (hq : q ≠ 0) : Even (L.representationNumber q) := by
  rw [representationNumber_def,
    ncard_vectorsOfNorm_eq_two_mul_ncard_antipodalPairs hq (hL.finite_vectorsOfNorm q)]
  exact even_two_mul _

/-- For every positive definite integral lattice `L` and positive integer `m > 0`, the
representation number `L.representationNumber m` is even. -/
theorem even_representationNumber_of_pos {L : IntegralLattice V} (hL : L.IsPosDef) {m : ℕ}
    (hm : 0 < m) : Even (L.representationNumber m) :=
  even_representationNumber_of_ne_zero hL (Nat.cast_ne_zero.mpr hm.ne')

end GeneralRepresentationParity

/-! ### 3. Even Gram Matrix and Lattice of an Integral Binary Quadratic Form -/

section BinaryFormLattice

/-- The even symmetric `2 × 2` integer Gram matrix `!![2 * a, b; b, 2 * c]` associated to the
binary quadratic form `a x² + b x y + c y²`. -/
@[expose]
def binaryFormGram (a b c : ℤ) : _root_.Matrix (Fin 2) (Fin 2) ℤ := !![2 * a, b; b, 2 * c]

theorem binaryFormGram_def (a b c : ℤ) : binaryFormGram a b c = !![2 * a, b; b, 2 * c] := (rfl)

@[simp, grind =] theorem binaryFormGram_zero_zero (a b c : ℤ) : binaryFormGram a b c 0 0 = 2 * a :=
  (rfl)

@[simp, grind =] theorem binaryFormGram_zero_one (a b c : ℤ) : binaryFormGram a b c 0 1 = b := (rfl)

@[simp, grind =] theorem binaryFormGram_one_zero (a b c : ℤ) : binaryFormGram a b c 1 0 = b := (rfl)

@[simp, grind =] theorem binaryFormGram_one_one (a b c : ℤ) : binaryFormGram a b c 1 1 = 2 * c :=
  (rfl)

/-- The Gram matrix `binaryFormGram a b c` is symmetric for all `a b c : ℤ`. -/
theorem binaryFormGram_isSymm (a b c : ℤ) : (binaryFormGram a b c).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- The determinant of `binaryFormGram a b c` is `4 * a * c - b ^ 2`. -/
@[simp, grind =] theorem det_binaryFormGram (a b c : ℤ) :
    (binaryFormGram a b c).det = 4 * a * c - b ^ 2 := by
  rw [_root_.Matrix.det_fin_two]
  simp only [binaryFormGram_zero_zero, binaryFormGram_zero_one, binaryFormGram_one_zero,
    binaryFormGram_one_one]; ring

/-- The even rank-two rational integral lattice on `Fin 2 → ℚ` with standard carrier `ℤ²` and
Gram matrix `binaryFormGram a b c = !![2 * a, b; b, 2 * c]`. -/
@[expose] noncomputable def binaryFormLattice (a b c : ℤ) : IntegralLattice (Fin 2 → ℚ) :=
  ofGramMatrix (Pi.basisFun ℚ (Fin 2)) (binaryFormGram a b c) (binaryFormGram_isSymm a b c)

theorem binaryFormLattice_def (a b c : ℤ) :
    binaryFormLattice a b c =
      ofGramMatrix (Pi.basisFun ℚ (Fin 2)) (binaryFormGram a b c) (binaryFormGram_isSymm a b c) :=
  (rfl)

/-- The lattice `binaryFormLattice a b c` is even for all `a b c : ℤ`. -/
theorem isEven_binaryFormLattice (a b c : ℤ) : (binaryFormLattice a b c).IsEven := by
  rw [binaryFormLattice_def, isEven_ofGramMatrix_iff]
  intro i; fin_cases i
  · exact ⟨a, by simp [two_mul]⟩
  · exact ⟨c, by simp [two_mul]⟩

/-- The rank of `binaryFormLattice a b c` over `ℤ` is `2`. -/
@[simp] theorem finrank_binaryFormLattice (a b c : ℤ) :
    Module.finrank ℤ (binaryFormLattice a b c) = 2 := by
  rw [(binaryFormLattice a b c).finrank_carrier, Module.finrank_pi, Fintype.card_fin]

/-- A vector in `Fin 2 → ℚ` lies in `(binaryFormLattice a b c).carrier` iff both coordinates are
integers. -/
theorem mem_binaryFormLattice_carrier_iff (a b c : ℤ) (x : Fin 2 → ℚ) :
    x ∈ (binaryFormLattice a b c).carrier ↔ ∀ i, ∃ z : ℤ, (z : ℚ) = x i :=
  mem_ofGramMatrix_basisFun_carrier_iff (binaryFormGram a b c) (binaryFormGram_isSymm a b c) x

/-- Canonical `ℤ`-linear equivalence `(Fin 2 → ℤ) ≃ₗ[ℤ] binaryFormLattice a b c`. -/
noncomputable def binaryFormLatticeEquiv (a b c : ℤ) :
    (Fin 2 → ℤ) ≃ₗ[ℤ] binaryFormLattice a b c :=
  ofGramMatrixBasisFunEquiv (binaryFormGram a b c) (binaryFormGram_isSymm a b c)

theorem binaryFormLatticeEquiv_def (a b c : ℤ) :
    binaryFormLatticeEquiv a b c =
      ofGramMatrixBasisFunEquiv (binaryFormGram a b c) (binaryFormGram_isSymm a b c) := (rfl)

@[simp, grind =] theorem coe_binaryFormLatticeEquiv_apply (a b c : ℤ) (v : Fin 2 → ℤ) :
    (binaryFormLatticeEquiv a b c v : Fin 2 → ℚ) = fun j ↦ (v j : ℚ) :=
  coe_ofGramMatrixBasisFunEquiv_apply (binaryFormGram a b c) (binaryFormGram_isSymm a b c) v

/-- Explicit formula for the bilinear form of `binaryFormLattice a b c` on `Fin 2 → ℚ`. -/
theorem form_binaryFormLattice_apply (a b c : ℤ) (x y : Fin 2 → ℚ) :
    (binaryFormLattice a b c).form x y =
      2 * (a : ℚ) * x 0 * y 0 + (b : ℚ) * (x 0 * y 1 + x 1 * y 0) + 2 * (c : ℚ) * x 1 * y 1 := by
  rw [binaryFormLattice_def, form_ofGramMatrix_basisFun_apply]
  simp only [Fin.sum_univ_two, Fin.isValue, binaryFormGram_zero_zero, binaryFormGram_zero_one,
    binaryFormGram_one_zero, binaryFormGram_one_one, Int.cast_mul, Int.cast_ofNat]; ring

/-- Explicit formula for the rational norm of `binaryFormLattice a b c` on `Fin 2 → ℚ`. -/
theorem norm_binaryFormLattice_apply (a b c : ℤ) (x : Fin 2 → ℚ) :
    (binaryFormLattice a b c).norm x =
      2 * ((a : ℚ) * x 0 ^ 2 + (b : ℚ) * x 0 * x 1 + (c : ℚ) * x 1 ^ 2) := by
  rw [norm_apply, form_binaryFormLattice_apply]; ring

/-- The rational norm of an integer coordinate vector in `binaryFormLattice a b c` is twice the
binary quadratic form `a v₀² + b v₀ v₁ + c v₁²`. -/
theorem norm_binaryFormLattice_intCast (a b c : ℤ) (v : Fin 2 → ℤ) :
    (binaryFormLattice a b c).norm (fun j ↦ (v j : ℚ)) =
      ((2 * (a * v 0 ^ 2 + b * v 0 * v 1 + c * v 1 ^ 2) : ℤ) : ℚ) := by
  rw [norm_binaryFormLattice_apply]; push_cast; ring

/-- The integral norm of `binaryFormLatticeEquiv a b c v` is
`2 * (a * v 0 ^ 2 + b * v 0 * v 1 + c * v 1 ^ 2)`. -/
@[simp, grind =] theorem integralNorm_binaryFormLatticeEquiv (a b c : ℤ) (v : Fin 2 → ℤ) :
    (binaryFormLattice a b c).integralNorm (binaryFormLatticeEquiv a b c v) =
      2 * (a * v 0 ^ 2 + b * v 0 * v 1 + c * v 1 ^ 2) := by
  apply Int.cast_injective (α := ℚ)
  rw [integralNorm_cast, coe_binaryFormLatticeEquiv_apply, norm_binaryFormLattice_intCast]

/-- The determinant of `binaryFormLattice a b c` is `4 * a * c - b ^ 2`. -/
@[simp, grind =] theorem determinant_binaryFormLattice (a b c : ℤ) :
    (binaryFormLattice a b c).determinant = 4 * a * c - b ^ 2 := by
  rw [binaryFormLattice_def, determinant_ofGramMatrix, det_binaryFormGram]

/-- The nonnegative discriminant of `binaryFormLattice a b c` is `(4 * a * c - b ^ 2).natAbs`. -/
@[simp, grind =] theorem discriminant_binaryFormLattice (a b c : ℤ) :
    (binaryFormLattice a b c).discriminant = (4 * a * c - b ^ 2).natAbs := by
  rw [discriminant_def, determinant_binaryFormLattice]

/-- **Sylvester criterion for `binaryFormLattice a b c`.** The lattice `binaryFormLattice a b c` is
positive definite if and only if `0 < a` and `0 < 4 * a * c - b ^ 2`. -/
@[simp, grind =]
theorem isPosDef_binaryFormLattice_iff (a b c : ℤ) :
    (binaryFormLattice a b c).IsPosDef ↔ 0 < a ∧ 0 < 4 * a * c - b ^ 2 := by
  rw [binaryFormLattice_def,
    isPosDef_iff_posDef_gramMatrix _
      (ofGramMatrix.basis (Pi.basisFun ℚ (Fin 2)) (binaryFormGram a b c)
        (binaryFormGram_isSymm a b c)),
    gramMatrix_ofGramMatrix, ← TauCeti.Matrix.posDef_map_intCast_iff]
  set GQ : _root_.Matrix (Fin 2) (Fin 2) ℚ := (binaryFormGram a b c).map (Int.cast : ℤ → ℚ)
  have hquad (x : Fin 2 → ℚ) :
      star x ⬝ᵥ (GQ *ᵥ x) =
        2 * (a : ℚ) * x 0 ^ 2 + 2 * (b : ℚ) * x 0 * x 1 + 2 * (c : ℚ) * x 1 ^ 2 := by
    simp only [GQ, dotProduct, _root_.Matrix.mulVec, Fin.sum_univ_two, Fin.isValue, star_trivial,
      _root_.Matrix.map_apply, binaryFormGram_zero_zero, binaryFormGram_zero_one,
      binaryFormGram_one_zero, binaryFormGram_one_one, Int.cast_mul, Int.cast_ofNat]
    ring
  have hcomp (x : Fin 2 → ℚ) :
      2 * (a : ℚ) * (star x ⬝ᵥ (GQ *ᵥ x)) =
        (2 * (a : ℚ) * x 0 + (b : ℚ) * x 1) ^ 2 + ((4 * a * c - b ^ 2 : ℤ) : ℚ) * x 1 ^ 2 := by
    rw [hquad]; push_cast; ring
  constructor
  · intro hPD
    have he0 : (![(1 : ℚ), 0] : Fin 2 → ℚ) ≠ 0 := fun h ↦
      (one_ne_zero : (1 : ℚ) ≠ 0) (by simpa using congrFun h (0 : Fin 2))
    have haQ : (0 : ℚ) < 2 * (a : ℚ) := by
      have h0 := hPD.dotProduct_mulVec_pos he0
      rw [hquad] at h0; simpa using h0
    have ha : 0 < a := by exact_mod_cast (show (0 : ℚ) < a by linarith)
    have hv : (![-(b : ℚ), 2 * (a : ℚ)] : Fin 2 → ℚ) ≠ 0 := fun h ↦ by
      have h1 : (2 * (a : ℚ) : ℚ) = 0 := by simpa using congrFun h (1 : Fin 2)
      linarith
    have hdQ : (0 : ℚ) < ((4 * a * c - b ^ 2 : ℤ) : ℚ) := by
      have hvpos := mul_pos haQ (hPD.dotProduct_mulVec_pos hv)
      rw [hcomp] at hvpos
      have hvpos' : (0 : ℚ) < ((4 * a * c - b ^ 2 : ℤ) : ℚ) * (2 * (a : ℚ)) ^ 2 := by
        simp only [_root_.Matrix.cons_val_zero, _root_.Matrix.cons_val_one] at hvpos
        linarith
      exact pos_of_mul_pos_left hvpos' (sq_pos_of_pos haQ).le
    exact ⟨ha, by exact_mod_cast hdQ⟩
  · rintro ⟨ha, hdisc⟩
    refine _root_.Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
    · ext i j; fin_cases i <;> fin_cases j <;> simp [GQ]
    · have haQ : (0 : ℚ) < 2 * (a : ℚ) := by
        have ha' : (0 : ℚ) < a := by exact_mod_cast ha
        linarith
      have hdQ : (0 : ℚ) < ((4 * a * c - b ^ 2 : ℤ) : ℚ) := by exact_mod_cast hdisc
      have hprod_pos : (0 : ℚ) < 2 * (a : ℚ) * (star x ⬝ᵥ (GQ *ᵥ x)) := by
        rw [hcomp]
        by_cases hx1 : x 1 = 0
        · have hx0 : x 0 ≠ 0 := fun hx0 ↦ hx (funext fun i ↦ by fin_cases i <;> assumption)
          rw [hx1]; simpa using sq_pos_of_ne_zero (mul_ne_zero haQ.ne' hx0)
        · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hdQ (sq_pos_of_ne_zero hx1))
      exact pos_of_mul_pos_right hprod_pos haQ.le

/-- Convenience constructor for positive definiteness of `binaryFormLattice a b c`. -/
theorem isPosDef_binaryFormLattice {a b c : ℤ} (ha : 0 < a) (hdisc : 0 < 4 * a * c - b ^ 2) :
    (binaryFormLattice a b c).IsPosDef :=
  (isPosDef_binaryFormLattice_iff a b c).mpr ⟨ha, hdisc⟩

/-- The signed discriminant of the real model of `binaryFormLattice a b c` is
`-(4 * a * c - b ^ 2)`. -/
@[grind =]
theorem signedDiscr_binaryFormLattice_realModel (a b c : ℤ)
    (hPos : (binaryFormLattice a b c).IsPosDef) :
    ZLattice.signedDiscr ((binaryFormLattice a b c).realModel hPos) = -(4 * a * c - b ^ 2) := by
  rw [signedDiscr_realModel, finrank_binaryFormLattice, determinant_binaryFormLattice]; ring

/-! ### 4. Level Divisibility and Exact Level of Primitive Binary Lattices -/

private lemma mul_inv_binaryFormGram_cast {a b c : ℤ} (hdisc : 4 * a * c - b ^ 2 ≠ 0) :
    (((4 * a * c - b ^ 2 : ℤ) : ℚ)) • ((binaryFormGram a b c).map (Int.cast : ℤ → ℚ))⁻¹ =
      (!![2 * c, -b; -b, 2 * a] : _root_.Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ℚ) := by
  set GQ : _root_.Matrix (Fin 2) (Fin 2) ℚ := (binaryFormGram a b c).map (Int.cast : ℤ → ℚ)
  set AdjQ : _root_.Matrix (Fin 2) (Fin 2) ℚ :=
    (!![2 * c, -b; -b, 2 * a] : _root_.Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ℚ)
  have hdet : GQ.det = ((4 * a * c - b ^ 2 : ℤ) : ℚ) := by
    rw [_root_.Matrix.det_fin_two]
    simp only [GQ, _root_.Matrix.map_apply, binaryFormGram_zero_zero, binaryFormGram_zero_one,
      binaryFormGram_one_zero, binaryFormGram_one_one]
    push_cast; ring
  have hdet0 : GQ.det ≠ 0 := hdet ▸ Int.cast_ne_zero.mpr hdisc
  have hprod : AdjQ * GQ = ((4 * a * c - b ^ 2 : ℤ) : ℚ) • 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [AdjQ, GQ, _root_.Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  calc (((4 * a * c - b ^ 2 : ℤ) : ℚ)) • GQ⁻¹
      = (((4 * a * c - b ^ 2 : ℤ) : ℚ) • (1 : _root_.Matrix (Fin 2) (Fin 2) ℚ)) * GQ⁻¹ := by
          rw [smul_mul_assoc, _root_.Matrix.one_mul]
    _ = (AdjQ * GQ) * GQ⁻¹ := by rw [hprod]
    _ = AdjQ * (GQ * GQ⁻¹) := _root_.Matrix.mul_assoc _ _ _
    _ = AdjQ := by rw [_root_.Matrix.mul_nonsing_inv _ hdet0.isUnit, _root_.Matrix.mul_one]

private lemma isNondegenerate_binaryFormLattice_of_ne_zero {a b c : ℤ}
    (hdisc : 4 * a * c - b ^ 2 ≠ 0) : (binaryFormLattice a b c).IsNondegenerate :=
  ⟨(determinant_ne_zero_iff (binaryFormLattice a b c)).mp
    (by rwa [determinant_binaryFormLattice])⟩

/-- **Unconditional level divisibility.** For all `a b c : ℤ`, the level of
`binaryFormLattice a b c` divides `(4 * a * c - b ^ 2).natAbs`. -/
theorem level_binaryFormLattice_dvd (a b c : ℤ) :
    (binaryFormLattice a b c).level ∣ (4 * a * c - b ^ 2).natAbs := by
  by_cases hdisc : 4 * a * c - b ^ 2 = 0
  · rw [hdisc]; exact dvd_zero _
  have hnd := isNondegenerate_binaryFormLattice_of_ne_zero hdisc
  set b₀ := ofGramMatrix.basis (Pi.basisFun ℚ (Fin 2)) (binaryFormGram a b c)
    (binaryFormGram_isSymm a b c)
  rw [← Int.natCast_dvd, (binaryFormLattice a b c).level_dvd_iff_gramMatrix b₀]
  refine ⟨!![2 * c, -b; -b, 2 * a], fun i ↦ ?_, ?_⟩
  · fin_cases i
    · exact ⟨c, by simp [two_mul]⟩
    · exact ⟨a, by simp [two_mul]⟩
  · rw [show (binaryFormLattice a b c).gramMatrix b₀ = binaryFormGram a b c from
      gramMatrix_ofGramMatrix _ _ _, mul_inv_binaryFormGram_cast hdisc]

/-- The level of the real model of `binaryFormLattice a b c` divides `(4 * a * c - b ^ 2).natAbs`.
-/
theorem level_realModel_binaryFormLattice_dvd (a b c : ℤ)
    (hPos : (binaryFormLattice a b c).IsPosDef) :
    ZLattice.level ((binaryFormLattice a b c).realModel hPos) ∣ (4 * a * c - b ^ 2).natAbs := by
  rw [level_realModel]; exact level_binaryFormLattice_dvd a b c

/-- **Exact level of a primitive nondegenerate binary lattice.** Whenever `4 * a * c - b ^ 2 ≠ 0`
and `Nat.gcd a.natAbs (Nat.gcd b.natAbs c.natAbs) = 1`, the level of `binaryFormLattice a b c`
equals `(4 * a * c - b ^ 2).natAbs`. -/
theorem level_binaryFormLattice_eq_of_ne_zero {a b c : ℤ} (hdisc : 4 * a * c - b ^ 2 ≠ 0)
    (hprim : Nat.gcd a.natAbs (Nat.gcd b.natAbs c.natAbs) = 1) :
    (binaryFormLattice a b c).level = (4 * a * c - b ^ 2).natAbs := by
  apply Nat.dvd_antisymm (level_binaryFormLattice_dvd a b c)
  have hnd := isNondegenerate_binaryFormLattice_of_ne_zero hdisc
  set b₀ := ofGramMatrix.basis (Pi.basisFun ℚ (Fin 2)) (binaryFormGram a b c)
    (binaryFormGram_isSymm a b c)
  set N := (binaryFormLattice a b c).level
  set D := 4 * a * c - b ^ 2
  obtain ⟨M, heven, hM⟩ := ((binaryFormLattice a b c).level_dvd_iff_gramMatrix b₀ N).mp dvd_rfl
  rw [show (binaryFormLattice a b c).gramMatrix b₀ = binaryFormGram a b c from
    gramMatrix_ofGramMatrix _ _ _] at hM
  have hDM : (D : ℚ) • M.map (Int.cast : ℤ → ℚ) =
      ((N : ℤ) : ℚ) •
        (!![2 * c, -b; -b, 2 * a] : _root_.Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ℚ) := by
    rw [hM, smul_comm, mul_inv_binaryFormGram_cast hdisc]
  have hentry (i j : Fin 2) :
      D * M i j = (N : ℤ) * (!![2 * c, -b; -b, 2 * a] : _root_.Matrix (Fin 2) (Fin 2) ℤ) i j := by
    apply Int.cast_injective (α := ℚ)
    simpa [_root_.Matrix.smul_apply, smul_eq_mul] using congrFun (congrFun hDM i) j
  obtain ⟨m₀, hm₀⟩ := heven 0
  obtain ⟨m₁, hm₁⟩ := heven 1
  have hdvd_c : D.natAbs ∣ N * c.natAbs := by
    have h00 := hentry 0 0
    simp only [Fin.isValue, _root_.Matrix.of_apply, _root_.Matrix.cons_val',
      _root_.Matrix.cons_val_zero, _root_.Matrix.cons_val_fin_one, hm₀] at h00
    simpa [Int.natAbs_mul] using Int.natAbs_dvd_natAbs.mpr (⟨m₀, by linarith⟩ : D ∣ (N : ℤ) * c)
  have hdvd_a : D.natAbs ∣ N * a.natAbs := by
    have h11 := hentry 1 1
    simp only [Fin.isValue, _root_.Matrix.of_apply, _root_.Matrix.cons_val',
      _root_.Matrix.cons_val_one, _root_.Matrix.cons_val_fin_one, hm₁] at h11
    simpa [Int.natAbs_mul] using Int.natAbs_dvd_natAbs.mpr (⟨m₁, by linarith⟩ : D ∣ (N : ℤ) * a)
  have hdvd_b : D.natAbs ∣ N * b.natAbs := by
    have h01 := hentry 0 1
    simp only [Fin.isValue, _root_.Matrix.of_apply, _root_.Matrix.cons_val',
      _root_.Matrix.cons_val_zero, _root_.Matrix.cons_val_one, _root_.Matrix.cons_val_fin_one]
      at h01
    simpa [Int.natAbs_mul] using
      Int.natAbs_dvd_natAbs.mpr (⟨-M 0 1, by linarith⟩ : D ∣ (N : ℤ) * b)
  have hdvd_gcd : D.natAbs ∣ Nat.gcd (N * a.natAbs) (Nat.gcd (N * b.natAbs) (N * c.natAbs)) :=
    Nat.dvd_gcd hdvd_a (Nat.dvd_gcd hdvd_b hdvd_c)
  rwa [Nat.gcd_mul_left, Nat.gcd_mul_left, hprim, mul_one] at hdvd_gcd

/-- **Exact level of a primitive positive definite binary lattice.** -/
theorem level_binaryFormLattice_eq_of_isCoprime {a b c : ℤ}
    (hPos : (binaryFormLattice a b c).IsPosDef)
    (hprim : Nat.gcd a.natAbs (Nat.gcd b.natAbs c.natAbs) = 1) :
    (binaryFormLattice a b c).level = (4 * a * c - b ^ 2).natAbs :=
  level_binaryFormLattice_eq_of_ne_zero (((isPosDef_binaryFormLattice_iff a b c).mp hPos).2.ne')
    hprim

/-- Real-model specialization of `level_binaryFormLattice_eq_of_isCoprime`. -/
theorem level_realModel_binaryFormLattice_eq_of_isCoprime {a b c : ℤ}
    (hPos : (binaryFormLattice a b c).IsPosDef)
    (hprim : Nat.gcd a.natAbs (Nat.gcd b.natAbs c.natAbs) = 1) :
    ZLattice.level ((binaryFormLattice a b c).realModel hPos) = (4 * a * c - b ^ 2).natAbs := by
  rw [level_realModel, level_binaryFormLattice_eq_of_isCoprime hPos hprim]

/-- A positive definite `binaryFormLattice a b c` represents `0` once. -/
@[grind =]
theorem representationNumber_binaryFormLattice_zero {a b c : ℤ} (ha : 0 < a)
    (hdisc : 0 < 4 * a * c - b ^ 2) : (binaryFormLattice a b c).representationNumber 0 = 1 :=
  representationNumber_zero_eq_one (isPosDef_binaryFormLattice ha hdisc)

/-- Every positive-norm representation number of a positive definite `binaryFormLattice a b c` is
even. -/
theorem even_representationNumber_binaryFormLattice_of_pos {a b c : ℤ} (ha : 0 < a)
    (hdisc : 0 < 4 * a * c - b ^ 2) {m : ℕ} (hm : 0 < m) :
    Even ((binaryFormLattice a b c).representationNumber m) :=
  even_representationNumber_of_pos (isPosDef_binaryFormLattice ha hdisc) hm

end BinaryFormLattice

/-! ### 5. Weight-One Theta Series, Modularity on `Γ₀(D)`, `q`-Expansion, and Fricke Law -/

section BinaryThetaSeries

/-- The theta series `Θ_{a, b, c} : ℍ → ℂ` of a positive definite integral binary quadratic form
`a x² + b x y + c y²` (`0 < a`, `0 < 4 * a * c - b ^ 2`), defined as the theta series of the real
model of `binaryFormLattice a b c`. -/
noncomputable def binaryThetaSeries (a b c : ℤ) (ha : 0 < a) (hdisc : 0 < 4 * a * c - b ^ 2) :
    ℍ → ℂ :=
  ZLattice.thetaSeries ((binaryFormLattice a b c).realModel (isPosDef_binaryFormLattice ha hdisc))

theorem binaryThetaSeries_def (a b c : ℤ) (ha : 0 < a) (hdisc : 0 < 4 * a * c - b ^ 2) :
    binaryThetaSeries a b c ha hdisc =
      ZLattice.thetaSeries
        ((binaryFormLattice a b c).realModel (isPosDef_binaryFormLattice ha hdisc)) := (rfl)

private lemma finrank_realModelSpace_binaryFormLattice (a b c : ℤ)
    (hPos : (binaryFormLattice a b c).IsPosDef) :
    Module.finrank ℝ ((binaryFormLattice a b c).RealModelSpace hPos) = 2 * 1 := by
  rw [RealModelSpace.finrank_eq, finrank_binaryFormLattice]

private lemma isEven_realModel_binaryFormLattice (a b c : ℤ)
    (hPos : (binaryFormLattice a b c).IsPosDef) :
    ZLattice.IsEven ((binaryFormLattice a b c).realModel hPos) :=
  ((binaryFormLattice a b c).isEven_realModel_iff hPos).mpr (isEven_binaryFormLattice a b c)

/-- The weight-one bundled modular form on `Γ₁(|4ac - b²|)` attached to a positive definite
integral binary quadratic form `(a, b, c)`, obtained by restricting `ZLattice.thetaFormOfLevel`
from `Γ₁(level)` along `level ∣ |4ac - b²|`. -/
noncomputable def binaryThetaForm (a b c : ℤ) (ha : 0 < a) (hdisc : 0 < 4 * a * c - b ^ 2) :
    ModularForm ((CongruenceSubgroup.Gamma1 (4 * a * c - b ^ 2).natAbs).map (mapGL ℝ)) 1 :=
  let hPos := isPosDef_binaryFormLattice ha hdisc
  let lvl := ZLattice.level ((binaryFormLattice a b c).realModel hPos)
  (ZLattice.thetaFormOfLevel
    (isEven_realModel_binaryFormLattice a b c hPos)
    (finrank_realModelSpace_binaryFormLattice a b c hPos)).restrict <|
    Subgroup.map_mono fun A hA ↦ by
      rw [CongruenceSubgroup.Gamma1_mem] at hA ⊢
      let φ := ZMod.castHom (level_realModel_binaryFormLattice_dvd a b c hPos) (ZMod lvl)
      exact ⟨(map_intCast φ (A 0 0)).symm.trans ((congrArg φ hA.1).trans (map_one φ)),
        (map_intCast φ (A 1 1)).symm.trans ((congrArg φ hA.2.1).trans (map_one φ)),
        (map_intCast φ (A 1 0)).symm.trans ((congrArg φ hA.2.2).trans (map_zero φ))⟩

@[simp, grind =] theorem coe_binaryThetaForm (a b c : ℤ) (ha : 0 < a)
    (hdisc : 0 < 4 * a * c - b ^ 2) :
    ⇑(binaryThetaForm a b c ha hdisc) = binaryThetaSeries a b c ha hdisc := by
  rw [binaryThetaForm, ModularForm.coe_restrict, ZLattice.coe_thetaFormOfLevel,
    binaryThetaSeries_def]

/-- `binaryThetaSeries a b c ha hdisc` is holomorphic on `ℍ`. -/
theorem binaryThetaSeries_mdifferentiable (a b c : ℤ) (ha : 0 < a)
    (hdisc : 0 < 4 * a * c - b ^ 2) :
    MDiff (binaryThetaSeries a b c ha hdisc) := ZLattice.mdifferentiable_thetaSeries _

/-- `binaryThetaSeries a b c ha hdisc` is bounded at every rational cusp in weight `1`. -/
theorem binaryThetaSeries_isBoundedAt_cusps (a b c : ℤ) (ha : 0 < a)
    (hdisc : 0 < 4 * a * c - b ^ 2) {p : OnePoint ℝ} (hp : IsCusp p 𝒮ℒ) :
    p.IsBoundedAt (binaryThetaSeries a b c ha hdisc) 1 :=
  (isEven_realModel_binaryFormLattice a b c
    (isPosDef_binaryFormLattice ha hdisc)).isBoundedAt_thetaSeries
      (finrank_realModelSpace_binaryFormLattice a b c (isPosDef_binaryFormLattice ha hdisc)) hp

/-- **Weight-one `Γ₀(D)` transformation law.** For every positive definite `(a, b, c)` with
`D = 4 * a * c - b ^ 2 > 0` and every `A ∈ Γ₀(D.natAbs)`, `binaryThetaSeries a b c ha hdisc`
transforms in weight `1` by the Kronecker symbol `kroneckerSym (-D) (A 1 1)`. -/
theorem binaryThetaSeries_slash_Gamma0 (a b c : ℤ) (ha : 0 < a)
    (hdisc : 0 < 4 * a * c - b ^ 2) {A : SL(2, ℤ)}
    (hA : A ∈ CongruenceSubgroup.Gamma0 (4 * a * c - b ^ 2).natAbs) :
    binaryThetaSeries a b c ha hdisc ∣[(1 : ℤ)] A =
      (TauCeti.kroneckerSym (-(4 * a * c - b ^ 2)) (A 1 1) : ℂ) •
        binaryThetaSeries a b c ha hdisc := by
  set hPos := isPosDef_binaryFormLattice ha hdisc
  set Lℝ := (binaryFormLattice a b c).realModel hPos
  have hEven := isEven_realModel_binaryFormLattice a b c hPos
  have hk := finrank_realModelSpace_binaryFormLattice a b c hPos
  have hdvd : (ZLattice.level Lℝ : ℤ) ∣ ((4 * a * c - b ^ 2).natAbs : ℤ) :=
    Int.natCast_dvd_natCast.mpr (level_realModel_binaryFormLattice_dvd a b c hPos)
  have hA_lvl : A ∈ CongruenceSubgroup.Gamma0 (ZLattice.level Lℝ) :=
    CongruenceSubgroup.mem_Gamma0_iff_dvd.mpr
      (hdvd.trans (CongruenceSubgroup.mem_Gamma0_iff_dvd.mp hA))
  have hslash := hEven.thetaSeries_slash_eq_kroneckerSym_smul_of_mem_Gamma0 hk hA_lvl
  rw [Nat.cast_one, signedDiscr_binaryFormLattice_realModel] at hslash
  rw [binaryThetaSeries_def]
  exact hslash

/-- **Fourier / `q`-expansion coefficients.** The `m`-th coefficient of the `q`-expansion of
`binaryThetaSeries a b c ha hdisc` (in `q = exp (2 π i τ)`) is the representation number
`(binaryFormLattice a b c).representationNumber (2 * m)`. -/
@[simp, grind =]
theorem qExpansion_binaryThetaSeries_coeff (a b c : ℤ) (ha : 0 < a)
    (hdisc : 0 < 4 * a * c - b ^ 2) (m : ℕ) :
    (UpperHalfPlane.qExpansion 1 (binaryThetaSeries a b c ha hdisc)).coeff m =
      ((binaryFormLattice a b c).representationNumber (2 * m) : ℂ) :=
  (isEven_binaryFormLattice a b c).qExpansion_thetaSeries_realModel_coeff
    (isPosDef_binaryFormLattice ha hdisc) m

/-- Pointwise `HasSum` `q`-expansion of `binaryThetaSeries a b c ha hdisc` on `ℍ`. -/
theorem hasSum_binaryThetaSeries_qParam (a b c : ℤ) (ha : 0 < a) (hdisc : 0 < 4 * a * c - b ^ 2)
    (τ : ℍ) :
    HasSum
      (fun m : ℕ ↦ ((binaryFormLattice a b c).representationNumber (2 * m) : ℂ) •
        Function.Periodic.qParam 1 τ ^ m)
      (binaryThetaSeries a b c ha hdisc τ) := by
  have hPos := isPosDef_binaryFormLattice ha hdisc
  refine ((isEven_realModel_binaryFormLattice a b c hPos).hasSum_thetaSeries_qParam τ).congr_fun
    fun m ↦ ?_
  have hrep := (binaryFormLattice a b c).representationNumber_realModel hPos (2 * m : ℚ)
  simp only [Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast] at hrep
  rw [hrep]

private noncomputable def binaryFormProdEquivRealModel {a b c : ℤ} (ha : 0 < a)
    (hdisc : 0 < 4 * a * c - b ^ 2) :
    (ℤ × ℤ) ≃ (binaryFormLattice a b c).realModel (isPosDef_binaryFormLattice ha hdisc) :=
  (finTwoArrowEquiv ℤ).symm.trans ((binaryFormLatticeEquiv a b c).toEquiv.trans
    ((binaryFormLattice a b c).realModelCarrierEquiv
      (isPosDef_binaryFormLattice ha hdisc)).toEquiv)

private lemma binaryThetaTerm_eq_realModel {a b c : ℤ} (ha : 0 < a)
    (hdisc : 0 < 4 * a * c - b ^ 2) (p : ℤ × ℤ) (τ : ℍ) :
    cexp (2 * Real.pi * I * ((a * p.1 ^ 2 + b * p.1 * p.2 + c * p.2 ^ 2 : ℤ) : ℂ) * τ) =
      cexp (Real.pi * I *
        (‖(binaryFormProdEquivRealModel ha hdisc p :
          (binaryFormLattice a b c).RealModelSpace
            (isPosDef_binaryFormLattice ha hdisc))‖ ^ 2 : ℝ) * τ) := by
  dsimp only [binaryFormProdEquivRealModel, Equiv.trans_apply, LinearEquiv.coe_toEquiv]
  rw [coe_realModelCarrierEquiv, norm_sq_realModelMap, coe_binaryFormLatticeEquiv_apply,
    norm_binaryFormLattice_intCast]
  simp only [finTwoArrowEquiv_symm_apply, _root_.Matrix.cons_val_zero, _root_.Matrix.cons_val_one,
    Rat.cast_intCast, Complex.ofReal_intCast]
  congr 1; push_cast; ring

/-- The double Gaussian series over `ℤ × ℤ` defining `binaryThetaSeries a b c ha hdisc τ` is
summable for every `τ : ℍ`. -/
theorem summable_binaryThetaSeries_prod (a b c : ℤ) (ha : 0 < a) (hdisc : 0 < 4 * a * c - b ^ 2)
    (τ : ℍ) :
    Summable fun p : ℤ × ℤ ↦
      cexp (2 * Real.pi * I * ((a * p.1 ^ 2 + b * p.1 * p.2 + c * p.2 ^ 2 : ℤ) : ℂ) * τ) := by
  simp_rw [binaryThetaTerm_eq_realModel ha hdisc _ τ]
  exact (binaryFormProdEquivRealModel ha hdisc).summable_iff.mpr
    (ZLattice.summable_thetaSeries _ τ)

/-- **Explicit `ℤ × ℤ` series formula for `binaryThetaSeries`.** -/
theorem binaryThetaSeries_eq_tsum (a b c : ℤ) (ha : 0 < a) (hdisc : 0 < 4 * a * c - b ^ 2)
    (τ : ℍ) :
    binaryThetaSeries a b c ha hdisc τ =
      ∑' p : ℤ × ℤ,
        cexp (2 * Real.pi * I * ((a * p.1 ^ 2 + b * p.1 * p.2 + c * p.2 ^ 2 : ℤ) : ℂ) * τ) := by
  rw [binaryThetaSeries_def, ZLattice.thetaSeries_apply,
    ← (binaryFormProdEquivRealModel ha hdisc).tsum_eq]
  exact tsum_congr fun p ↦ (binaryThetaTerm_eq_realModel ha hdisc p τ).symm

/-! ### 6. Explicit Fricke-Partner Isometry and Fricke Eigenform Law -/

private def binaryFormSymplecticGramMap (a b c : ℤ) : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) where
  toFun x := ![-(b : ℚ) * x 0 - 2 * (c : ℚ) * x 1, 2 * (a : ℚ) * x 0 + (b : ℚ) * x 1]
  map_add' x y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' q x := by ext i; fin_cases i <;> simp <;> ring

private lemma form_binaryFormSymplecticGramMap (a b c : ℤ) (x y : Fin 2 → ℚ) :
    (binaryFormLattice a b c).form (binaryFormSymplecticGramMap a b c x)
      (binaryFormSymplecticGramMap a b c y) =
      ((4 * a * c - b ^ 2 : ℤ) : ℚ) * (binaryFormLattice a b c).form x y := by
  rw [form_binaryFormLattice_apply, form_binaryFormLattice_apply]
  simp only [binaryFormSymplecticGramMap, LinearMap.coe_mk, AddHom.coe_mk,
    _root_.Matrix.cons_val_zero, _root_.Matrix.cons_val_one]
  push_cast; ring

private lemma mem_carrier_binaryFormSymplecticGramMap_iff (a b c : ℤ) (x : Fin 2 → ℚ) :
    binaryFormSymplecticGramMap a b c x ∈ (binaryFormLattice a b c).carrier ↔
      x ∈ (binaryFormLattice a b c).dualCarrier := by
  rw [mem_binaryFormLattice_carrier_iff, binaryFormLattice_def,
    mem_ofGramMatrix_basisFun_dualCarrier_iff]
  constructor
  · intro h i; fin_cases i
    · obtain ⟨z, hz⟩ := h 1
      simp only [Fin.zero_eta, Fin.sum_univ_two, Fin.isValue, binaryFormGram_zero_zero,
        binaryFormGram_zero_one, Int.cast_mul, Int.cast_ofNat]
      exact ⟨z, by simpa [binaryFormSymplecticGramMap] using hz⟩
    · obtain ⟨z, hz⟩ := h 0
      simp only [Fin.mk_one, Fin.sum_univ_two, Fin.isValue, binaryFormGram_one_zero,
        binaryFormGram_one_one, Int.cast_mul, Int.cast_ofNat]
      simp only [binaryFormSymplecticGramMap, LinearMap.coe_mk, AddHom.coe_mk,
        _root_.Matrix.cons_val_zero] at hz
      exact ⟨-z, by push_cast; linarith⟩
  · intro h i; fin_cases i
    · obtain ⟨z, hz⟩ := h 1
      simp only [Fin.sum_univ_two, Fin.isValue, binaryFormGram_one_zero, binaryFormGram_one_one,
        Int.cast_mul, Int.cast_ofNat] at hz
      simp only [Fin.zero_eta, binaryFormSymplecticGramMap, LinearMap.coe_mk, AddHom.coe_mk,
        _root_.Matrix.cons_val_zero]
      exact ⟨-z, by push_cast; linarith⟩
    · obtain ⟨z, hz⟩ := h 0
      simp only [Fin.sum_univ_two, Fin.isValue, binaryFormGram_zero_zero, binaryFormGram_zero_one,
        Int.cast_mul, Int.cast_ofNat] at hz
      exact ⟨z, by simpa [Fin.mk_one, binaryFormSymplecticGramMap] using hz⟩

private lemma binaryFormSymplecticGramMap_surjective {a b c : ℤ}
    (hdisc : 4 * a * c - b ^ 2 ≠ 0) : Function.Surjective (binaryFormSymplecticGramMap a b c) := by
  intro y; let D : ℚ := 4 * (a : ℚ) * c - (b : ℚ) ^ 2
  have hD0 : D ≠ 0 := by dsimp only [D]; exact_mod_cast hdisc
  refine ⟨![((b : ℚ) * y 0 + 2 * (c : ℚ) * y 1) / D,
    (-2 * (a : ℚ) * y 0 - (b : ℚ) * y 1) / D], ?_⟩
  ext i; fin_cases i
  · simp only [Fin.zero_eta, binaryFormSymplecticGramMap, LinearMap.coe_mk, AddHom.coe_mk,
      _root_.Matrix.cons_val_zero, _root_.Matrix.cons_val_one]
    rw [mul_div_assoc', mul_div_assoc', ← sub_div, div_eq_iff hD0]; simp only [D]; ring
  · simp only [Fin.mk_one, binaryFormSymplecticGramMap, LinearMap.coe_mk, AddHom.coe_mk,
      _root_.Matrix.cons_val_zero, _root_.Matrix.cons_val_one]
    rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_iff hD0]; simp only [D]; ring

private lemma baseChange_form_symplecticGramMap (a b c : ℤ) (u v : ℝ ⊗[ℚ] (Fin 2 → ℚ)) :
    (binaryFormLattice a b c).form.baseChange ℝ
      ((binaryFormSymplecticGramMap a b c).baseChange ℝ u)
      ((binaryFormSymplecticGramMap a b c).baseChange ℝ v) =
      ((4 * a * c - b ^ 2 : ℤ) : ℝ) * (binaryFormLattice a b c).form.baseChange ℝ u v := by
  induction u using TensorProduct.inductionOn with
  | add u₁ u₂ hu₁ hu₂ =>
    rw [map_add, map_add, LinearMap.add_apply, map_add, LinearMap.add_apply, hu₁, hu₂, mul_add]
  | tmul r x =>
    induction v using TensorProduct.inductionOn with
    | add v₁ v₂ hv₁ hv₂ => rw [map_add, map_add, map_add, hv₁, hv₂, mul_add]
    | tmul s y =>
      rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul,
        LinearMap.BilinForm.baseChange_tmul, LinearMap.BilinForm.baseChange_tmul,
        form_binaryFormSymplecticGramMap]
      simp only [Algebra.smul_def, eq_ratCast]; push_cast; ring

private noncomputable def binaryFormRealModelEndo {a b c : ℤ}
    (hPos : (binaryFormLattice a b c).IsPosDef) :
    (binaryFormLattice a b c).RealModelSpace hPos →ₗ[ℝ]
      (binaryFormLattice a b c).RealModelSpace hPos :=
  (binaryFormSymplecticGramMap a b c).baseChange ℝ

private lemma inner_binaryFormRealModelEndo {a b c : ℤ} (hPos : (binaryFormLattice a b c).IsPosDef)
    (u v : (binaryFormLattice a b c).RealModelSpace hPos) :
    ⟪binaryFormRealModelEndo hPos u, binaryFormRealModelEndo hPos v⟫ =
      ((4 * a * c - b ^ 2 : ℤ) : ℝ) * ⟪u, v⟫ := by
  rw [RealModelSpace.inner_def, RealModelSpace.inner_def]
  exact baseChange_form_symplecticGramMap a b c u v

private lemma binaryFormRealModelEndo_realModelMap {a b c : ℤ}
    (hPos : (binaryFormLattice a b c).IsPosDef) (x : Fin 2 → ℚ) :
    binaryFormRealModelEndo hPos ((binaryFormLattice a b c).realModelMap hPos x) =
      (binaryFormLattice a b c).realModelMap hPos (binaryFormSymplecticGramMap a b c x) := by
  rw [realModelMap_apply, realModelMap_apply]
  exact LinearMap.baseChange_tmul (binaryFormSymplecticGramMap a b c) (1 : ℝ) x

/-- Explicit `ℝ`-linear isometry equivalence on the real model space of `binaryFormLattice a b c`
induced by `(√D)⁻¹ • (J G_{a, b, c})`, mapping the Fricke partner `√D • dual L_ℝ` onto `L_ℝ`. -/
noncomputable def binaryFormDualRealModelIsometry (a b c : ℤ) (ha : 0 < a)
    (hdisc : 0 < 4 * a * c - b ^ 2) :
    ((binaryFormLattice a b c).RealModelSpace (isPosDef_binaryFormLattice ha hdisc)) ≃ₗᵢ[ℝ]
      ((binaryFormLattice a b c).RealModelSpace (isPosDef_binaryFormLattice ha hdisc)) :=
  let hPos := isPosDef_binaryFormLattice ha hdisc; let D : ℕ := (4 * a * c - b ^ 2).natAbs
  LinearIsometry.toLinearIsometryEquiv
    (LinearMap.isometryOfInner ((√(D : ℝ))⁻¹ • binaryFormRealModelEndo hPos) fun u v ↦ by
      have hDZ : (D : ℤ) = 4 * a * c - b ^ 2 := Int.natAbs_of_nonneg hdisc.le
      have hDR : (D : ℝ) = ((4 * a * c - b ^ 2 : ℤ) : ℝ) := by rw [← Int.cast_natCast, hDZ]
      have hDpos : (0 : ℝ) < D := by rw [hDR]; exact_mod_cast hdisc
      rw [LinearMap.smul_apply, LinearMap.smul_apply, real_inner_smul_left,
        real_inner_smul_right, inner_binaryFormRealModelEndo hPos, ← hDR]
      have hinv : (√(D : ℝ))⁻¹ * ((√(D : ℝ))⁻¹ * (D : ℝ)) = 1 := by
        rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt hDpos.le, inv_mul_cancel₀ hDpos.ne']
      linear_combination ⟪u, v⟫ * hinv) rfl

private lemma binaryFormDualRealModelIsometry_smul_realModelMap (a b c : ℤ) (ha : 0 < a)
    (hdisc : 0 < 4 * a * c - b ^ 2) (x : Fin 2 → ℚ) :
    binaryFormDualRealModelIsometry a b c ha hdisc
      (√((4 * a * c - b ^ 2).natAbs : ℝ) •
        (binaryFormLattice a b c).realModelMap (isPosDef_binaryFormLattice ha hdisc) x) =
      (binaryFormLattice a b c).realModelMap (isPosDef_binaryFormLattice ha hdisc)
        (binaryFormSymplecticGramMap a b c x) := by
  have hDpos : (0 : ℝ) < (4 * a * c - b ^ 2).natAbs :=
    Nat.cast_pos.mpr (Int.natAbs_pos.mpr hdisc.ne')
  rw [binaryFormDualRealModelIsometry, LinearIsometry.coe_toLinearIsometryEquiv,
    LinearMap.coe_isometryOfInner, map_smul, LinearMap.smul_apply,
    binaryFormRealModelEndo_realModelMap, smul_smul,
    mul_inv_cancel₀ (Real.sqrt_pos.mpr hDpos).ne', one_smul]

/-- `binaryFormDualRealModelIsometry` carries the Fricke partner `√D • dual L_ℝ` onto `L_ℝ`. -/
theorem map_sqrt_smul_dual_binaryFormDualRealModelIsometry (a b c : ℤ) (ha : 0 < a)
    (hdisc : 0 < 4 * a * c - b ^ 2) :
    (√((4 * a * c - b ^ 2).natAbs : ℝ) •
        ZLattice.dual
          ((binaryFormLattice a b c).realModel (isPosDef_binaryFormLattice ha hdisc))).map
      ((binaryFormDualRealModelIsometry a b c ha hdisc).toLinearEquiv.restrictScalars
        ℤ).toLinearMap =
      (binaryFormLattice a b c).realModel (isPosDef_binaryFormLattice ha hdisc) := by
  set hPos := isPosDef_binaryFormLattice ha hdisc; set L := binaryFormLattice a b c
  ext y
  simp only [Submodule.mem_map, LinearEquiv.coe_toLinearMap, LinearEquiv.restrictScalars_apply,
    LinearIsometryEquiv.coe_toLinearEquiv, Submodule.mem_smul_pointwise_iff_exists]
  constructor
  · rintro ⟨w, ⟨u, hu, rfl⟩, rfl⟩
    rw [show u = L.realModelMap hPos ((L.realModelDualEquiv hPos).symm ⟨u, hu⟩) from
        (L.realModelMap_realModelDualEquiv_symm hPos ⟨u, hu⟩).symm,
      binaryFormDualRealModelIsometry_smul_realModelMap, L.realModelMap_mem_realModel_iff,
      mem_carrier_binaryFormSymplecticGramMap_iff]
    exact ((L.realModelDualEquiv hPos).symm ⟨u, hu⟩).property
  · intro hy
    obtain ⟨z, hz, rfl⟩ := (L.mem_realModel_iff hPos).mp hy
    obtain ⟨x, rfl⟩ := binaryFormSymplecticGramMap_surjective hdisc.ne' z
    exact ⟨_, ⟨L.realModelMap hPos x, (L.realModelMap_mem_dual_realModel_iff hPos x).mpr
      ((mem_carrier_binaryFormSymplecticGramMap_iff a b c x).mp hz), rfl⟩,
      binaryFormDualRealModelIsometry_smul_realModelMap a b c ha hdisc x⟩

/-- **Universal Fricke eigenform law for positive definite binary theta series.** -/
theorem binaryThetaSeries_slash_frickeGL (a b c : ℤ) (ha : 0 < a) (hdisc : 0 < 4 * a * c - b ^ 2)
    (hD : 0 < (4 * a * c - b ^ 2).natAbs := Int.natAbs_pos.mpr hdisc.ne') :
    binaryThetaSeries a b c ha hdisc ∣[(1 : ℤ)]
      ModularForm.frickeGL (4 * a * c - b ^ 2).natAbs hD =
      (-I) • binaryThetaSeries a b c ha hdisc := by
  have h1 := ZLattice.thetaSeries_slash_frickeGL_of_dual_isometry
    ((binaryFormLattice a b c).realModel (isPosDef_binaryFormLattice ha hdisc))
    (finrank_realModelSpace_binaryFormLattice a b c (isPosDef_binaryFormLattice ha hdisc))
    hD (binaryFormDualRealModelIsometry a b c ha hdisc)
    (map_sqrt_smul_dual_binaryFormDualRealModelIsometry a b c ha hdisc)
  rw [binaryThetaSeries_def]; simpa using h1

end BinaryThetaSeries

/-! ### 7. Concrete Positive and Negative / Sharpness Witnesses -/

section Witnesses

/-- Positive witness `(1, 1, 3)` (`x² + x y + 3 y²`, `D = 11`): positive definite. -/
theorem isPosDef_binaryFormLattice_one_one_three : (binaryFormLattice 1 1 3).IsPosDef := by
  rw [isPosDef_binaryFormLattice_iff]; norm_num

/-- `(1, 1, 3)` has determinant `11`. -/
theorem determinant_binaryFormLattice_one_one_three :
    (binaryFormLattice 1 1 3).determinant = 11 := by rw [determinant_binaryFormLattice]; norm_num

/-- `(1, 1, 3)` has exact level `11`. -/
@[simp] theorem level_binaryFormLattice_one_one_three : (binaryFormLattice 1 1 3).level = 11 := by
  rw [level_binaryFormLattice_eq_of_isCoprime isPosDef_binaryFormLattice_one_one_three (by decide)]
  norm_num

/-- The real model of `binaryFormLattice 1 1 3` has signed discriminant `-11`. -/
theorem signedDiscr_binaryFormLattice_one_one_three :
    ZLattice.signedDiscr
      ((binaryFormLattice 1 1 3).realModel isPosDef_binaryFormLattice_one_one_three) = -11 := by
  rw [signedDiscr_binaryFormLattice_realModel]; norm_num

/-- Positive witness `(1, 0, 1)` (`x² + y²`, `D = 4`): positive definite. -/
theorem isPosDef_binaryFormLattice_one_zero_one : (binaryFormLattice 1 0 1).IsPosDef := by
  rw [isPosDef_binaryFormLattice_iff]; norm_num

/-- `(1, 0, 1)` has determinant `4`. -/
theorem determinant_binaryFormLattice_one_zero_one :
    (binaryFormLattice 1 0 1).determinant = 4 := by rw [determinant_binaryFormLattice]; norm_num

/-- `(1, 0, 1)` has exact level `4`. -/
@[simp] theorem level_binaryFormLattice_one_zero_one : (binaryFormLattice 1 0 1).level = 4 := by
  rw [level_binaryFormLattice_eq_of_isCoprime isPosDef_binaryFormLattice_one_zero_one (by decide)]
  norm_num

/-- In `binaryFormLattice 1 0 1` (where `norm (x, y) = 2(x² + y²)`), the shell of norm `2` has
exact cardinality `4` (`(±1, 0)` and `(0, ±1)`). -/
@[simp]
theorem representationNumber_binaryFormLattice_one_zero_one_two :
    (binaryFormLattice 1 0 1).representationNumber 2 = 4 := by
  let S : Finset (Fin 2 → ℤ) := {![1, 0], ![-1, 0], ![0, 1], ![0, -1]}
  have hS_card : S.card = 4 := by decide
  have himg : (binaryFormLatticeEquiv 1 0 1) '' (S : Set (Fin 2 → ℤ)) =
      (binaryFormLattice 1 0 1).vectorsOfNorm 2 := by
    ext w; constructor
    · rintro ⟨v, hv, rfl⟩
      rw [mem_vectorsOfNorm, ← integralNorm_cast, integralNorm_binaryFormLatticeEquiv]
      simp only [Finset.mem_coe, S, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl <;> norm_num
    · intro hw
      refine ⟨(binaryFormLatticeEquiv 1 0 1).symm w, ?_,
        (binaryFormLatticeEquiv 1 0 1).apply_symm_apply w⟩
      set v := (binaryFormLatticeEquiv 1 0 1).symm w
      have hv_norm : 2 * (1 * v 0 ^ 2 + 0 * v 0 * v 1 + 1 * v 1 ^ 2) = 2 := by
        have hw' : ((binaryFormLattice 1 0 1).integralNorm
            (binaryFormLatticeEquiv 1 0 1 v) : ℚ) = 2 := by
          rw [LinearEquiv.apply_symm_apply, integralNorm_cast]; exact mem_vectorsOfNorm.mp hw
        rw [integralNorm_binaryFormLatticeEquiv] at hw'
        exact_mod_cast hw'
      have hsum : v 0 ^ 2 + v 1 ^ 2 = 1 := by linarith
      have hv0_lo : -1 ≤ v 0 := by nlinarith [sq_nonneg (v 1)]
      have hv0_hi : v 0 ≤ 1 := by nlinarith [sq_nonneg (v 1)]
      have hv1_lo : -1 ≤ v 1 := by nlinarith [sq_nonneg (v 0)]
      have hv1_hi : v 1 ≤ 1 := by nlinarith [sq_nonneg (v 0)]
      simp only [Finset.mem_coe, S, Finset.mem_insert, Finset.mem_singleton]
      interval_cases h0 : v 0 <;> interval_cases h1 : v 1 <;> try omega
      · right; left; ext i; fin_cases i <;> simp [h0, h1]
      · right; right; right; ext i; fin_cases i <;> simp [h0, h1]
      · right; right; left; ext i; fin_cases i <;> simp [h0, h1]
      · left; ext i; fin_cases i <;> simp [h0, h1]
  rw [representationNumber_def, ← himg,
    Set.ncard_image_of_injective _ (binaryFormLatticeEquiv 1 0 1).injective, Set.ncard_coe_finset,
    hS_card]

/-- Negative-definite witness `(-1, 0, -1)`: `4ac - b² = 4 > 0`, yet not positive definite. -/
theorem not_isPosDef_binaryFormLattice_neg_one_zero_neg_one :
    ¬ (binaryFormLattice (-1) 0 (-1)).IsPosDef := by rw [isPosDef_binaryFormLattice_iff]; norm_num

/-- Indefinite witness `(1, 3, 1)`: `a = 1 > 0`, yet not positive definite (`4ac - b² = -5`). -/
theorem not_isPosDef_binaryFormLattice_one_three_one :
    ¬ (binaryFormLattice 1 3 1).IsPosDef := by rw [isPosDef_binaryFormLattice_iff]; norm_num

/-- Imprimitive witness `(2, 0, 2)`: positive definite of discriminant `16` and level `8`. -/
theorem level_binaryFormLattice_two_zero_two : (binaryFormLattice 2 0 2).level = 8 := by
  have hPos : (binaryFormLattice 2 0 2).IsPosDef := by rw [isPosDef_binaryFormLattice_iff]; norm_num
  have hnd : (binaryFormLattice 2 0 2).IsNondegenerate :=
    ⟨((binaryFormLattice 2 0 2).isPosDef_iff_isPosSemidef_and_nondegenerate.mp hPos).2⟩
  set b₀ := ofGramMatrix.basis (Pi.basisFun ℚ (Fin 2)) (binaryFormGram 2 0 2)
    (binaryFormGram_isSymm 2 0 2)
  have hgram : (binaryFormLattice 2 0 2).gramMatrix b₀ = binaryFormGram 2 0 2 :=
    gramMatrix_ofGramMatrix _ _ _
  have hinv8 : ((8 : ℤ) : ℚ) • (((binaryFormGram 2 0 2).map (Int.cast : ℤ → ℚ))⁻¹) =
      (!![2, 0; 0, 2] : _root_.Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ℚ) := by
    have h16 := mul_inv_binaryFormGram_cast (a := 2) (b := 0) (c := 2) (by norm_num)
    ext i j; have hij := congrFun (congrFun h16 i) j
    fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> linarith
  apply Nat.dvd_antisymm
  · rw [← Int.natCast_dvd_natCast,
      (binaryFormLattice 2 0 2).level_dvd_iff_gramMatrix b₀ (8 : ℕ), hgram]
    refine ⟨!![2, 0; 0, 2], fun i ↦ ?_, by simpa using hinv8.symm⟩
    fin_cases i <;> exact ⟨1, by simp⟩
  · obtain ⟨M, heven, hM⟩ := ((binaryFormLattice 2 0 2).level_dvd_iff_gramMatrix b₀
      (binaryFormLattice 2 0 2).level).mp dvd_rfl
    rw [hgram] at hM; obtain ⟨k, hk⟩ := heven 0
    have h00 : (8 : ℚ) * (M 0 0 : ℚ) = ((binaryFormLattice 2 0 2).level : ℚ) * 2 := by
      have h1 := congrFun (congrFun hM 0) 0; have h2 := congrFun (congrFun hinv8 0) 0
      simp only [_root_.Matrix.map_apply, _root_.Matrix.smul_apply, smul_eq_mul, Int.cast_ofNat,
        Int.cast_natCast, Fin.isValue, _root_.Matrix.of_apply, _root_.Matrix.cons_val',
        _root_.Matrix.cons_val_zero, _root_.Matrix.cons_val_fin_one] at h1 h2
      linear_combination 8 * h1 + ((binaryFormLattice 2 0 2).level : ℚ) * h2
    have hZ : 8 * M 0 0 = ((binaryFormLattice 2 0 2).level : ℤ) * 2 := by exact_mod_cast h00
    rw [hk] at hZ; have hk_pos : 0 ≤ k := by linarith [((binaryFormLattice 2 0 2).level_pos)]
    lift k to ℕ using hk_pos; exact ⟨k, by omega⟩

/-- Sharpness of `hprim`: for `(2, 0, 2)`, `level = 8 ≠ 16 = |4ac - b²|`. -/
theorem level_binaryFormLattice_two_zero_two_ne_discriminant :
    (binaryFormLattice 2 0 2).IsPosDef ∧
      (binaryFormLattice 2 0 2).level ≠ (4 * (2 : ℤ) * 2 - 0 ^ 2).natAbs :=
  ⟨by rw [isPosDef_binaryFormLattice_iff]; norm_num, by
    rw [level_binaryFormLattice_two_zero_two]; decide⟩

/-- Sharpness of `0 < m` in `even_representationNumber_of_pos`: `r(0) = 1` is odd. -/
theorem not_even_representationNumber_binaryFormLattice_one_zero_one_zero :
    ¬ Even ((binaryFormLattice 1 0 1).representationNumber 0) := by
  rw [representationNumber_zero_eq_one isPosDef_binaryFormLattice_one_zero_one]; decide

end Witnesses

end TauCeti.IntegralLattice
