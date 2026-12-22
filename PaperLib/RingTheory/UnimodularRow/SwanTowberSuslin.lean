module

public import Mathlib.LinearAlgebra.Unimodular

import Mathlib.Tactic.LinearCombination
import TauCeti.LinearAlgebra.Unimodular

/-!
# Swan–Towber Completion of Squared-Entry Rows and Suslin Matrices

This module develops two explicit characteristic-free matrix constructions over arbitrary
commutative rings governing completion of squared-entry unimodular rows and quadratic orthogonality
of higher-dimensional Suslin matrices:

1. **Swan–Towber $3 \times 3$ matrix and $\mathrm{SL}_3$-completion of squared-entry rows**:
   For any six elements $a, b, c, x, y, z \in R$, the universal Swan–Towber matrix
   `Matrix.swanTowberMatrix` has zeroth row $(a^2, b, c)$ and determinant
   $(a x + b y + c z)^2$ (`Matrix.det_swanTowberMatrix`). Whenever $a x + b y + c z = 1$,
   `Matrix.swanTowberSL3` packages this matrix in $\mathrm{SL}_3(R)$, yielding unconditional
   $\mathrm{SL}_3(R)$-completions for $(a^2, b, c)$, $(a, b^2, c)$, $(a, b, c^2)$, and
   $(a^2, b^2, c^2)$ whenever $(a, b, c) \in R^3$ is unimodular
   (`Matrix.exists_sl3_row_zero_sq_first`, `Matrix.exists_sl3_row_zero_sq_second`,
   `Matrix.exists_sl3_row_zero_sq_third`, `Matrix.exists_sl3_row_zero_sq_all`), explicit rank-$2$
   free syzygy isomorphisms $R^2 \simeq_R \ker(\varphi_v)$ (`Matrix.syzygyEquivOfSL3`,
   `Matrix.swanTowberSyzygyEquiv`, `Matrix.exists_syzygyEquiv_sq_first`), and completion of
   $(x^2, y, z)$ for any unit-sphere triple satisfying $x^2 + y^2 + z^2 = 1$
   (`Matrix.swanTowberSL3OfSqSumEqOne`).
2. **Suslin $2^r \times 2^r$ matrices, quadratic orthogonality, and determinant formula**:
   Indexed cleanly by $k : \mathbb{N}$ for $r = k + 1 \ge 1$, `Matrix.suslinMatrix` constructs
   Suslin's recursive $2^{k + 1} \times 2^{k + 1}$ matrix $S_{k + 1}(v, w)$ attached to two rows
   $v, w : \mathrm{Fin}(k + 2) \to R$ via block induction along `Matrix.finTwoPowSuccEquiv`.
   We establish functoriality along ring homomorphisms (`Matrix.map_suslinMatrix`), the universal
   quadratic orthogonality identities
   $S_{k + 1}(v, w) S_{k + 1}(w, v)^{\mathsf{T}} = (v \cdot w) I_{2^{k + 1}}$ and
   $S_{k + 1}(w, v)^{\mathsf{T}} S_{k + 1}(v, w) = (v \cdot w) I_{2^{k + 1}}$
   (`Matrix.suslinMatrix_mul_transpose_swap`, `Matrix.transpose_swap_mul_suslinMatrix`), the
   unconditional determinant formula $\det S_{k + 1}(v, w) = (v \cdot w)^{2^k}$ over every
   commutative ring via universal polynomial lifting (`Matrix.det_suslinMatrix`), and explicit
   $\mathrm{GL}_{2^{k + 1}}(R)$ and $\mathrm{SL}_{2^{k + 1}}(R)$ packaging when $v \cdot w = 1$
   (`Matrix.suslinGL`, `Matrix.suslinSL`).

## Main declarations

- `Matrix.swanTowberMatrix`, `Matrix.det_swanTowberMatrix`, `Matrix.map_swanTowberMatrix`
- `Matrix.swanTowberSL3`, `Matrix.swanTowberSL3OfSqSumEqOne`
- `Matrix.syzygyEquivOfSL3`, `Matrix.swanTowberSyzygyEquiv`
- `Matrix.exists_sl3_row_zero_sq_first`, `Matrix.exists_sl3_row_zero_sq_second`,
  `Matrix.exists_sl3_row_zero_sq_third`, `Matrix.exists_sl3_row_zero_sq_all`,
  `Matrix.exists_syzygyEquiv_sq_first`
- `Matrix.finTwoPowSuccEquiv`, `Matrix.suslinMatrix`, `Matrix.suslinMatrix_zero`,
  `Matrix.suslinMatrix_succ`, `Matrix.suslinMatrix_zero_zero`, `Matrix.map_suslinMatrix`
- `Matrix.suslinMatrix_mul_transpose_swap`, `Matrix.transpose_swap_mul_suslinMatrix`,
  `Matrix.det_suslinMatrix`
- `Matrix.suslinGL`, `Matrix.inv_suslinGL`, `Matrix.val_inv_suslinGL`,
  `Matrix.inv_suslinMatrix_of_dotProduct_eq_one`, `Matrix.suslinSL`, `Matrix.inv_suslinSL`
-/

public section

namespace Matrix

/-! ### Swan–Towber $3 \times 3$ matrix and completion of squared-entry rows -/

section SwanTowber

variable {R : Type*} [CommRing R]

/-- The universal $3 \times 3$ Swan–Towber matrix attached to $a, b, c, x, y, z \in R$, with zeroth
row `![a ^ 2, b, c]`, first row `![-2 * a * y - c, x - y * z, y ^ 2]`, and second row
`![-2 * a * z + b, -z ^ 2, x + y * z]`. -/
def swanTowberMatrix (a b c x y z : R) : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of
    ![![a ^ 2, b, c], ![-2 * a * y - c, x - y * z, y ^ 2], ![-2 * a * z + b, -z ^ 2, x + y * z]]

/-- Explicit `Matrix.of` representation of `Matrix.swanTowberMatrix`. -/
lemma swanTowberMatrix_def (a b c x y z : R) :
    swanTowberMatrix a b c x y z =
      Matrix.of ![![a ^ 2, b, c], ![-2 * a * y - c, x - y * z, y ^ 2],
        ![-2 * a * z + b, -z ^ 2, x + y * z]] := (rfl)

/-- The zeroth row of the Swan–Towber matrix is `![a ^ 2, b, c]`. -/
@[simp, grind =]
theorem swanTowberMatrix_zero (a b c x y z : R) :
    swanTowberMatrix a b c x y z 0 = ![a ^ 2, b, c] := (rfl)

/-- The first row of the Swan–Towber matrix is `![-2 * a * y - c, x - y * z, y ^ 2]`. -/
@[simp, grind =]
theorem swanTowberMatrix_one (a b c x y z : R) :
    swanTowberMatrix a b c x y z 1 = ![-2 * a * y - c, x - y * z, y ^ 2] := (rfl)

/-- The second row of the Swan–Towber matrix is `![-2 * a * z + b, -z ^ 2, x + y * z]`. -/
@[simp, grind =]
theorem swanTowberMatrix_two (a b c x y z : R) :
    swanTowberMatrix a b c x y z 2 = ![-2 * a * z + b, -z ^ 2, x + y * z] := (rfl)

/-- The $(0, 0)$-entry of `Matrix.swanTowberMatrix a b c x y z` is `a ^ 2`. -/
@[simp, grind =]
theorem swanTowberMatrix_apply_zero_zero (a b c x y z : R) :
    swanTowberMatrix a b c x y z 0 0 = a ^ 2 := (rfl)

/-- The $(0, 1)$-entry of `Matrix.swanTowberMatrix a b c x y z` is `b`. -/
@[simp, grind =]
theorem swanTowberMatrix_apply_zero_one (a b c x y z : R) :
    swanTowberMatrix a b c x y z 0 1 = b := (rfl)

/-- The $(0, 2)$-entry of `Matrix.swanTowberMatrix a b c x y z` is `c`. -/
@[simp, grind =]
theorem swanTowberMatrix_apply_zero_two (a b c x y z : R) :
    swanTowberMatrix a b c x y z 0 2 = c := (rfl)

/-- The $(1, 0)$-entry of `Matrix.swanTowberMatrix a b c x y z` is `-2 * a * y - c`. -/
@[simp, grind =]
theorem swanTowberMatrix_apply_one_zero (a b c x y z : R) :
    swanTowberMatrix a b c x y z 1 0 = -2 * a * y - c := (rfl)

/-- The $(1, 1)$-entry of `Matrix.swanTowberMatrix a b c x y z` is `x - y * z`. -/
@[simp, grind =]
theorem swanTowberMatrix_apply_one_one (a b c x y z : R) :
    swanTowberMatrix a b c x y z 1 1 = x - y * z := (rfl)

/-- The $(1, 2)$-entry of `Matrix.swanTowberMatrix a b c x y z` is `y ^ 2`. -/
@[simp, grind =]
theorem swanTowberMatrix_apply_one_two (a b c x y z : R) :
    swanTowberMatrix a b c x y z 1 2 = y ^ 2 := (rfl)

/-- The $(2, 0)$-entry of `Matrix.swanTowberMatrix a b c x y z` is `-2 * a * z + b`. -/
@[simp, grind =]
theorem swanTowberMatrix_apply_two_zero (a b c x y z : R) :
    swanTowberMatrix a b c x y z 2 0 = -2 * a * z + b := (rfl)

/-- The $(2, 1)$-entry of `Matrix.swanTowberMatrix a b c x y z` is `-z ^ 2`. -/
@[simp, grind =]
theorem swanTowberMatrix_apply_two_one (a b c x y z : R) :
    swanTowberMatrix a b c x y z 2 1 = -z ^ 2 := (rfl)

/-- The $(2, 2)$-entry of `Matrix.swanTowberMatrix a b c x y z` is `x + y * z`. -/
@[simp, grind =]
theorem swanTowberMatrix_apply_two_two (a b c x y z : R) :
    swanTowberMatrix a b c x y z 2 2 = x + y * z := (rfl)

/-- Applying a ring homomorphism entrywise to a Swan–Towber matrix maps its six parameters. -/
@[simp, grind =]
theorem map_swanTowberMatrix {S : Type*} [CommRing S] (f : R →+* S) (a b c x y z : R) :
    (swanTowberMatrix a b c x y z).map f =
      swanTowberMatrix (f a) (f b) (f c) (f x) (f y) (f z) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [swanTowberMatrix_def, map_ofNat]

/-- Universal polynomial determinant identity for the Swan–Towber matrix: over every commutative
ring $R$, $\det M_{\mathrm{ST}}(a, b, c, x, y, z) = (a x + b y + c z)^2$. -/
@[simp, grind =]
theorem det_swanTowberMatrix (a b c x y z : R) :
    (swanTowberMatrix a b c x y z).det = (a * x + b * y + c * z) ^ 2 := by
  rw [det_fin_three]
  simp only [Fin.isValue, swanTowberMatrix_apply_zero_zero, swanTowberMatrix_apply_one_one,
    swanTowberMatrix_apply_two_two, swanTowberMatrix_apply_one_two,
    swanTowberMatrix_apply_two_one, swanTowberMatrix_apply_zero_one,
    swanTowberMatrix_apply_one_zero, swanTowberMatrix_apply_two_zero,
    swanTowberMatrix_apply_zero_two]
  ring

/-- The Swan–Towber matrix packaged as an element of $\mathrm{SL}_3(R)$ whenever
$a x + b y + c z = 1$. -/
def swanTowberSL3 (a b c x y z : R) (h : a * x + b * y + c * z = 1) :
    SpecialLinearGroup (Fin 3) R :=
  ⟨swanTowberMatrix a b c x y z, by rw [det_swanTowberMatrix, h, one_pow]⟩

/-- Definitional unfolding of `Matrix.swanTowberSL3`. -/
lemma swanTowberSL3_def (a b c x y z : R) (h : a * x + b * y + c * z = 1) :
    swanTowberSL3 a b c x y z h =
      ⟨swanTowberMatrix a b c x y z, by rw [det_swanTowberMatrix, h, one_pow]⟩ := (rfl)

/-- Underlying $3 \times 3$ matrix of `Matrix.swanTowberSL3`. -/
@[simp, grind =]
theorem coe_swanTowberSL3 (a b c x y z : R) (h : a * x + b * y + c * z = 1) :
    (swanTowberSL3 a b c x y z h : Matrix (Fin 3) (Fin 3) R) = swanTowberMatrix a b c x y z := (rfl)

/-- The zeroth row of `Matrix.swanTowberSL3 a b c x y z h` is `![a ^ 2, b, c]`. -/
@[simp, grind =]
theorem swanTowberSL3_row_zero (a b c x y z : R) (h : a * x + b * y + c * z = 1) :
    (swanTowberSL3 a b c x y z h : Matrix (Fin 3) (Fin 3) R) 0 = ![a ^ 2, b, c] := (rfl)

/-- Explicit $\mathrm{SL}_3(R)$-completion of `![x ^ 2, y, z]` for any unit-sphere triple satisfying
$x^2 + y^2 + z^2 = 1$, resolving the $2$-sphere completion obstruction upon squaring a single
coordinate. -/
def swanTowberSL3OfSqSumEqOne (x y z : R) (h : x ^ 2 + y ^ 2 + z ^ 2 = 1) :
    SpecialLinearGroup (Fin 3) R :=
  swanTowberSL3 x y z x y z (by linear_combination h)

/-- Definitional unfolding of `Matrix.swanTowberSL3OfSqSumEqOne`. -/
lemma swanTowberSL3OfSqSumEqOne_def (x y z : R) (h : x ^ 2 + y ^ 2 + z ^ 2 = 1) :
    swanTowberSL3OfSqSumEqOne x y z h =
      swanTowberSL3 x y z x y z (by linear_combination h) := (rfl)

/-- Underlying $3 \times 3$ matrix of `Matrix.swanTowberSL3OfSqSumEqOne`. -/
@[simp, grind =]
theorem coe_swanTowberSL3OfSqSumEqOne (x y z : R) (h : x ^ 2 + y ^ 2 + z ^ 2 = 1) :
    (swanTowberSL3OfSqSumEqOne x y z h : Matrix (Fin 3) (Fin 3) R) =
      swanTowberMatrix x y z x y z := (rfl)

/-- The zeroth row of `Matrix.swanTowberSL3OfSqSumEqOne x y z h` is `![x ^ 2, y, z]`. -/
@[simp, grind =]
theorem swanTowberSL3OfSqSumEqOne_row_zero (x y z : R) (h : x ^ 2 + y ^ 2 + z ^ 2 = 1) :
    (swanTowberSL3OfSqSumEqOne x y z h : Matrix (Fin 3) (Fin 3) R) 0 = ![x ^ 2, y, z] := (rfl)

/-- Given $g \in \mathrm{SL}_3(R)$ whose zeroth row is $v$, construct the explicit $R$-linear
isomorphism from $\mathrm{Fin}\,2 \to R$ onto the syzygy module
$\ker(u \mapsto u \cdot v) \le R^3$ sending $c$ to $(0, c_0, c_1) \, (\mathrm{adj}(g))^{\mathsf{T}}$
with inverse $u \mapsto \mathrm{tail}(u \, g^{\mathsf{T}})$. -/
def syzygyEquivOfSL3 {v : Fin 3 → R} (g : SpecialLinearGroup (Fin 3) R)
    (hg : (g : Matrix (Fin 3) (Fin 3) R) 0 = v) :
    (Fin 2 → R) ≃ₗ[R] LinearMap.ker ((dotProductBilin R R).flip v) where
  toFun c :=
    ⟨Fin.cons 0 c ᵥ* (adjugate (g : Matrix (Fin 3) (Fin 3) R))ᵀ, by
      rw [LinearMap.mem_ker, LinearMap.flip_apply, dotProductBilin_apply_apply]
      have hmul :
          (adjugate (g : Matrix (Fin 3) (Fin 3) R))ᵀ * (g : Matrix (Fin 3) (Fin 3) R)ᵀ = 1 := by
        rw [← transpose_mul, mul_adjugate, SpecialLinearGroup.det_coe, one_smul, transpose_one]
      have hrow := congr_fun
        (vecMul_vecMul (Fin.cons 0 c)
          (adjugate (g : Matrix (Fin 3) (Fin 3) R))ᵀ (g : Matrix (Fin 3) (Fin 3) R)ᵀ) 0
      rw [hmul, vecMul_one, Fin.cons_zero] at hrow
      have hg' : (fun j ↦ ((g : Matrix (Fin 3) (Fin 3) R))ᵀ j 0) = v := hg
      simpa only [vecMul, hg'] using hrow⟩
  map_add' c₁ c₂ := by
    ext i
    have hcons :
        (Fin.cons (0 : R) (c₁ + c₂) : Fin 3 → R) =
          (Fin.cons 0 c₁ : Fin 3 → R) + (Fin.cons 0 c₂ : Fin 3 → R) := by
      ext j
      cases j using Fin.cases <;> simp
    simp only [AddMemClass.mk_add_mk, hcons, add_vecMul, Pi.add_apply]
  map_smul' r c := by
    ext i
    have hcons :
        (Fin.cons (0 : R) (r • c) : Fin 3 → R) = r • (Fin.cons 0 c : Fin 3 → R) := by
      ext j
      cases j using Fin.cases <;> simp
    simp only [SetLike.mk_smul_mk, hcons, smul_vecMul, Pi.smul_apply, RingHom.id_apply]
  invFun u := Fin.tail (u.val ᵥ* (g : Matrix (Fin 3) (Fin 3) R)ᵀ)
  left_inv c := by
    have hmul :
        (adjugate (g : Matrix (Fin 3) (Fin 3) R))ᵀ * (g : Matrix (Fin 3) (Fin 3) R)ᵀ = 1 := by
      rw [← transpose_mul, mul_adjugate, SpecialLinearGroup.det_coe, one_smul, transpose_one]
    dsimp only
    rw [vecMul_vecMul, hmul, vecMul_one, Fin.tail_cons]
  right_inv u := by
    ext i
    have hu : (u.val : Fin 3 → R) ⬝ᵥ v = 0 := by
      have hmem := u.property
      rwa [LinearMap.mem_ker, LinearMap.flip_apply, dotProductBilin_apply_apply] at hmem
    have hu0 : (u.val ᵥ* (g : Matrix (Fin 3) (Fin 3) R)ᵀ) 0 = 0 := by
      change (u.val : Fin 3 → R) ⬝ᵥ (fun j ↦ (g : Matrix (Fin 3) (Fin 3) R) 0 j) = 0
      rwa [hg]
    have hcons : Fin.cons 0 (Fin.tail (u.val ᵥ* (g : Matrix (Fin 3) (Fin 3) R)ᵀ)) =
        u.val ᵥ* (g : Matrix (Fin 3) (Fin 3) R)ᵀ := by
      rw [← hu0, Fin.cons_self_tail]
    have hmul :
        (g : Matrix (Fin 3) (Fin 3) R)ᵀ * (adjugate (g : Matrix (Fin 3) (Fin 3) R))ᵀ = 1 := by
      rw [← transpose_mul, adjugate_mul, SpecialLinearGroup.det_coe, one_smul, transpose_one]
    dsimp only
    rw [hcons, vecMul_vecMul, hmul, vecMul_one]

/-- Underlying vector in $R^3$ of `Matrix.syzygyEquivOfSL3 g hg c`. -/
@[simp, grind =]
theorem coe_syzygyEquivOfSL3_apply {v : Fin 3 → R} (g : SpecialLinearGroup (Fin 3) R)
    (hg : (g : Matrix (Fin 3) (Fin 3) R) 0 = v) (c : Fin 2 → R) :
    ((syzygyEquivOfSL3 g hg c : LinearMap.ker ((dotProductBilin R R).flip v)) : Fin 3 → R) =
      Fin.cons 0 c ᵥ* (adjugate (g : Matrix (Fin 3) (Fin 3) R))ᵀ := (rfl)

/-- Inverse evaluation formula for `Matrix.syzygyEquivOfSL3`. -/
@[simp, grind =]
theorem syzygyEquivOfSL3_symm_apply {v : Fin 3 → R} (g : SpecialLinearGroup (Fin 3) R)
    (hg : (g : Matrix (Fin 3) (Fin 3) R) 0 = v)
    (u : LinearMap.ker ((dotProductBilin R R).flip v)) :
    (syzygyEquivOfSL3 g hg).symm u = Fin.tail (u.val ᵥ* (g : Matrix (Fin 3) (Fin 3) R)ᵀ) := (rfl)

/-- Explicit $R$-linear isomorphism from $R^2$ onto the syzygy module of `![a ^ 2, b, c]` induced
by `Matrix.swanTowberSL3` whenever $a x + b y + c z = 1$. -/
def swanTowberSyzygyEquiv (a b c x y z : R) (h : a * x + b * y + c * z = 1) :
    (Fin 2 → R) ≃ₗ[R] LinearMap.ker ((dotProductBilin R R).flip ![a ^ 2, b, c]) :=
  syzygyEquivOfSL3 (swanTowberSL3 a b c x y z h) (swanTowberSL3_row_zero a b c x y z h)

/-- Definitional unfolding of `Matrix.swanTowberSyzygyEquiv`. -/
lemma swanTowberSyzygyEquiv_def (a b c x y z : R) (h : a * x + b * y + c * z = 1) :
    swanTowberSyzygyEquiv a b c x y z h =
      syzygyEquivOfSL3 (swanTowberSL3 a b c x y z h) (swanTowberSL3_row_zero a b c x y z h) := (rfl)

/-- Underlying vector in $R^3$ of `Matrix.swanTowberSyzygyEquiv a b c x y z h w`. -/
@[simp, grind =]
theorem coe_swanTowberSyzygyEquiv_apply (a b c x y z : R) (h : a * x + b * y + c * z = 1)
    (w : Fin 2 → R) :
    ((swanTowberSyzygyEquiv a b c x y z h w :
      LinearMap.ker ((dotProductBilin R R).flip ![a ^ 2, b, c])) : Fin 3 → R) =
      Fin.cons 0 w ᵥ* (adjugate (swanTowberMatrix a b c x y z))ᵀ := (rfl)

/-- Inverse evaluation formula for `Matrix.swanTowberSyzygyEquiv`. -/
@[simp, grind =]
theorem swanTowberSyzygyEquiv_symm_apply (a b c x y z : R) (h : a * x + b * y + c * z = 1)
    (u : LinearMap.ker ((dotProductBilin R R).flip ![a ^ 2, b, c])) :
    (swanTowberSyzygyEquiv a b c x y z h).symm u =
      Fin.tail (u.val ᵥ* (swanTowberMatrix a b c x y z)ᵀ) := (rfl)

private lemma exists_linear_comb_of_isUnimodular_fin_three {a b c : R}
    (h : Module.IsUnimodular R ![a, b, c]) :
    ∃ x y z : R, a * x + b * y + c * z = 1 := by
  obtain ⟨f, hf⟩ := Module.isUnimodular_iff.mp h
  refine ⟨f (Pi.single 0 1), f (Pi.single 1 1), f (Pi.single 2 1), ?_⟩
  have hv :
      (![a, b, c] : Fin 3 → R) =
        a • Pi.single 0 1 + b • Pi.single 1 1 + c • Pi.single 2 1 := by
    ext i
    fin_cases i <;> simp
  conv_rhs => rw [← hf, hv]
  simp [smul_eq_mul]

private lemma sl3_permute_row_zero {v : Fin 3 → R} (g : SpecialLinearGroup (Fin 3) R)
    (hg : (g : Matrix (Fin 3) (Fin 3) R) 0 = v) (σ : Equiv.Perm (Fin 3)) :
    ∃ s : SpecialLinearGroup (Fin 3) R, (s : Matrix (Fin 3) (Fin 3) R) 0 = v ∘ σ := by
  let M : Matrix (Fin 3) (Fin 3) R := (g : Matrix (Fin 3) (Fin 3) R).reindex (Equiv.refl _) σ.symm
  have hMdet : M.det = ↑↑(Equiv.Perm.sign σ.symm) := by
    rw [det_reindex, Equiv.refl_symm, Equiv.trans_refl, SpecialLinearGroup.det_coe, mul_one]
  by_cases hsign : Equiv.Perm.sign σ.symm = 1
  · refine ⟨⟨M, by rw [hMdet, hsign, Units.val_one, Int.cast_one]⟩, ?_⟩
    ext j
    exact congr_fun hg (σ j)
  · have hsign' : Equiv.Perm.sign σ.symm = -1 :=
      (Int.units_eq_one_or (Equiv.Perm.sign σ.symm)).resolve_left hsign
    let D : Matrix (Fin 3) (Fin 3) R := diagonal ![1, -1, 1]
    have hDdet : D.det = -1 := by
      simp [D, det_diagonal, Fin.prod_univ_three]
    refine ⟨⟨D * M, ?_⟩, ?_⟩
    · rw [det_mul, hDdet, hMdet, hsign', Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
      ring
    · ext j
      change (D * M) 0 j = v (σ j)
      rw [Matrix.mul_apply, Fin.sum_univ_three]
      have hgj := congr_fun hg (σ j)
      simpa [D, M] using hgj

/-- If `![a, b, c]` is unimodular over a commutative ring $R$, then `![a ^ 2, b, c]` occurs as the
zeroth row of a matrix in $\mathrm{SL}_3(R)$. -/
theorem exists_sl3_row_zero_sq_first {a b c : R} (h : Module.IsUnimodular R ![a, b, c]) :
    ∃ g : SpecialLinearGroup (Fin 3) R,
      (g : Matrix (Fin 3) (Fin 3) R) 0 = ![a ^ 2, b, c] := by
  obtain ⟨x, y, z, hxyz⟩ := exists_linear_comb_of_isUnimodular_fin_three h
  exact ⟨swanTowberSL3 a b c x y z hxyz, swanTowberSL3_row_zero a b c x y z hxyz⟩

/-- If `![a, b, c]` is unimodular over a commutative ring $R$, then `![a, b ^ 2, c]` occurs as the
zeroth row of a matrix in $\mathrm{SL}_3(R)$. -/
theorem exists_sl3_row_zero_sq_second {a b c : R} (h : Module.IsUnimodular R ![a, b, c]) :
    ∃ g : SpecialLinearGroup (Fin 3) R,
      (g : Matrix (Fin 3) (Fin 3) R) 0 = ![a, b ^ 2, c] := by
  obtain ⟨x, y, z, hxyz⟩ := exists_linear_comb_of_isUnimodular_fin_three h
  have hbac : b * y + a * x + c * z = 1 := by linear_combination hxyz
  obtain ⟨s, hs⟩ := sl3_permute_row_zero (swanTowberSL3 b a c y x z hbac)
    (swanTowberSL3_row_zero b a c y x z hbac) (Equiv.swap 0 1)
  refine ⟨s, hs.trans ?_⟩
  ext j
  fin_cases j <;> rfl

/-- If `![a, b, c]` is unimodular over a commutative ring $R$, then `![a, b, c ^ 2]` occurs as the
zeroth row of a matrix in $\mathrm{SL}_3(R)$. -/
theorem exists_sl3_row_zero_sq_third {a b c : R} (h : Module.IsUnimodular R ![a, b, c]) :
    ∃ g : SpecialLinearGroup (Fin 3) R,
      (g : Matrix (Fin 3) (Fin 3) R) 0 = ![a, b, c ^ 2] := by
  obtain ⟨x, y, z, hxyz⟩ := exists_linear_comb_of_isUnimodular_fin_three h
  have hcab : c * z + b * y + a * x = 1 := by linear_combination hxyz
  obtain ⟨s, hs⟩ := sl3_permute_row_zero (swanTowberSL3 c b a z y x hcab)
    (swanTowberSL3_row_zero c b a z y x hcab) (Equiv.swap 0 2)
  refine ⟨s, hs.trans ?_⟩
  ext j
  fin_cases j <;> rfl

/-- If `![a, b, c]` is unimodular over a commutative ring $R$, then `![a ^ 2, b ^ 2, c ^ 2]` occurs
as the zeroth row of a matrix in $\mathrm{SL}_3(R)$. -/
theorem exists_sl3_row_zero_sq_all {a b c : R} (h : Module.IsUnimodular R ![a, b, c]) :
    ∃ g : SpecialLinearGroup (Fin 3) R,
      (g : Matrix (Fin 3) (Fin 3) R) 0 = ![a ^ 2, b ^ 2, c ^ 2] := by
  obtain ⟨g₁, hg₁⟩ := exists_sl3_row_zero_sq_first h
  have hu₁ : Module.IsUnimodular R ![a ^ 2, b, c] :=
    hg₁ ▸ Matrix.isUnimodular_apply_of_isUnit_det (g₁.prop.symm ▸ isUnit_one) 0
  obtain ⟨g₂, hg₂⟩ := exists_sl3_row_zero_sq_second hu₁
  have hu₂ : Module.IsUnimodular R ![a ^ 2, b ^ 2, c] :=
    hg₂ ▸ Matrix.isUnimodular_apply_of_isUnit_det (g₂.prop.symm ▸ isUnit_one) 0
  exact exists_sl3_row_zero_sq_third hu₂

/-- If `![a, b, c]` is unimodular over a commutative ring $R$, then the syzygy module of
`![a ^ 2, b, c]` is $R$-linearly isomorphic to $R^2$. -/
theorem exists_syzygyEquiv_sq_first {a b c : R} (h : Module.IsUnimodular R ![a, b, c]) :
    Nonempty ((Fin 2 → R) ≃ₗ[R] LinearMap.ker ((dotProductBilin R R).flip ![a ^ 2, b, c])) := by
  obtain ⟨g, hg⟩ := exists_sl3_row_zero_sq_first h
  exact ⟨syzygyEquivOfSL3 g hg⟩

end SwanTowber

/-! ### Suslin $2^r \times 2^r$ matrices, quadratic orthogonality, and determinant formula -/

section SuslinEquiv

/-- Concatenation equivalence identifying $\mathrm{Fin}(2^{k + 1}) \oplus \mathrm{Fin}(2^{k + 1})$
with $\mathrm{Fin}(2^{k + 2})$. -/
def finTwoPowSuccEquiv (k : ℕ) :
    Fin (2 ^ (k + 1)) ⊕ Fin (2 ^ (k + 1)) ≃ Fin (2 ^ (k + 2)) :=
  finSumFinEquiv.trans (finCongr (by ring))

/-- Definitional unfolding of `Matrix.finTwoPowSuccEquiv`. -/
lemma finTwoPowSuccEquiv_def (k : ℕ) :
    finTwoPowSuccEquiv k = finSumFinEquiv.trans (finCongr (by ring)) := (rfl)

/-- Action of `Matrix.finTwoPowSuccEquiv k` on the left summand `Sum.inl i`. -/
@[simp, grind =]
theorem finTwoPowSuccEquiv_apply_inl {k : ℕ} (i : Fin (2 ^ (k + 1))) :
    finTwoPowSuccEquiv k (Sum.inl i) = Fin.cast (by ring) (Fin.castAdd (2 ^ (k + 1)) i) := (rfl)

/-- Action of `Matrix.finTwoPowSuccEquiv k` on the right summand `Sum.inr i`. -/
@[simp, grind =]
theorem finTwoPowSuccEquiv_apply_inr {k : ℕ} (i : Fin (2 ^ (k + 1))) :
    finTwoPowSuccEquiv k (Sum.inr i) = Fin.cast (by ring) (Fin.natAdd (2 ^ (k + 1)) i) := (rfl)

/-- The inverse of `Matrix.finTwoPowSuccEquiv k` maps `0` to `Sum.inl 0`. -/
@[simp, grind =]
theorem finTwoPowSuccEquiv_symm_zero (k : ℕ) :
    (finTwoPowSuccEquiv k).symm 0 = Sum.inl 0 := by
  apply (finTwoPowSuccEquiv k).injective
  ext
  simp

end SuslinEquiv

section Suslin

variable {R : Type*} [CommRing R]

/-- Suslin's recursive $2^{k + 1} \times 2^{k + 1}$ matrix attached to two rows
`v, w : Fin (k + 2) → R` (corresponding to $S_r(v, w)$ for $r = k + 1 \ge 1$). -/
def suslinMatrix :
    ∀ {k : ℕ}, (Fin (k + 2) → R) → (Fin (k + 2) → R) →
      Matrix (Fin (2 ^ (k + 1))) (Fin (2 ^ (k + 1))) R
  | 0, v, w => Matrix.of ![![v 0, v 1], ![-w 1, w 0]]
  | k + 1, v, w =>
    (fromBlocks (v 0 • (1 : Matrix (Fin (2 ^ (k + 1))) (Fin (2 ^ (k + 1))) R))
      (suslinMatrix (Fin.tail v) (Fin.tail w))
      (-(suslinMatrix (Fin.tail w) (Fin.tail v))ᵀ)
      (w 0 • (1 : Matrix (Fin (2 ^ (k + 1))) (Fin (2 ^ (k + 1))) R))).reindex
      (finTwoPowSuccEquiv k) (finTwoPowSuccEquiv k)

/-- Base case $r = 1$ ($k = 0$) of Suslin's matrix: a $2 \times 2$ matrix with rows `![v 0, v 1]`
and `![-w 1, w 0]`. -/
theorem suslinMatrix_zero (v w : Fin 2 → R) :
    suslinMatrix v w = Matrix.of ![![v 0, v 1], ![-w 1, w 0]] := (rfl)

/-- Recursive block step $r = k + 2$ of Suslin's matrix along `Matrix.finTwoPowSuccEquiv`. -/
theorem suslinMatrix_succ {k : ℕ} (v w : Fin (k + 3) → R) :
    suslinMatrix v w =
      (fromBlocks (v 0 • (1 : Matrix (Fin (2 ^ (k + 1))) (Fin (2 ^ (k + 1))) R))
        (suslinMatrix (Fin.tail v) (Fin.tail w))
        (-(suslinMatrix (Fin.tail w) (Fin.tail v))ᵀ)
        (w 0 • (1 : Matrix (Fin (2 ^ (k + 1))) (Fin (2 ^ (k + 1))) R))).reindex
        (finTwoPowSuccEquiv k) (finTwoPowSuccEquiv k) := (rfl)

/-- The $(0, 0)$-entry of any Suslin matrix `suslinMatrix v w` equals `v 0`. -/
@[simp, grind =]
theorem suslinMatrix_zero_zero {k : ℕ} (v w : Fin (k + 2) → R) :
    suslinMatrix v w 0 0 = v 0 := by
  cases k with
  | zero => simp [suslinMatrix_zero]
  | succ k => simp [suslinMatrix_succ]

/-- Functoriality of Suslin matrices: applying a ring homomorphism $f : R \to S$ entrywise to
`suslinMatrix v w` yields `suslinMatrix (f ∘ v) (f ∘ w)`. -/
@[simp, grind =]
theorem map_suslinMatrix {S : Type*} [CommRing S] (f : R →+* S) :
    ∀ {k : ℕ} (v w : Fin (k + 2) → R),
      (suslinMatrix v w).map f = suslinMatrix (f ∘ v) (f ∘ w)
  | 0, v, w => by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [suslinMatrix_zero]
  | k + 1, v, w => by
    have hv : f ∘ Fin.tail v = Fin.tail (f ∘ v) := rfl
    have hw : f ∘ Fin.tail w = Fin.tail (f ∘ w) := rfl
    have ih₁ := map_suslinMatrix f (Fin.tail v) (Fin.tail w)
    have ih₂ := map_suslinMatrix f (Fin.tail w) (Fin.tail v)
    rw [suslinMatrix_succ, suslinMatrix_succ, reindex_apply, reindex_apply,
      ← submatrix_map, fromBlocks_map]
    refine congrArg (submatrix · _ _) ?_
    have h11 : ((v 0 • (1 : Matrix (Fin (2 ^ (k + 1))) (Fin (2 ^ (k + 1))) R))).map f =
        (f ∘ v) 0 • 1 := by
      ext i j
      by_cases hij : i = j <;> simp [hij]
    have h12 : (suslinMatrix (Fin.tail v) (Fin.tail w)).map f =
        suslinMatrix (Fin.tail (f ∘ v)) (Fin.tail (f ∘ w)) := by
      rw [ih₁, hv, hw]
    have h21 : (-(suslinMatrix (Fin.tail w) (Fin.tail v))ᵀ).map f =
        -(suslinMatrix (Fin.tail (f ∘ w)) (Fin.tail (f ∘ v)))ᵀ := by
      rw [← hv, ← hw, ← ih₂]
      ext i j
      simp
    have h22 : ((w 0 • (1 : Matrix (Fin (2 ^ (k + 1))) (Fin (2 ^ (k + 1))) R))).map f =
        (f ∘ w) 0 • 1 := by
      ext i j
      by_cases hij : i = j <;> simp [hij]
    rw [h11, h12, h21, h22]

private lemma dotProduct_fin_succ {n : ℕ} (v w : Fin (n + 1) → R) :
    v ⬝ᵥ w = v 0 * w 0 + Fin.tail v ⬝ᵥ Fin.tail w := by
  simp [dotProduct, Fin.sum_univ_succ, Fin.tail]

private lemma suslinMatrix_zero_orthogonality (v w : Fin 2 → R) :
    suslinMatrix v w * (suslinMatrix w v)ᵀ = (v ⬝ᵥ w) • (1 : Matrix (Fin 2) (Fin 2) R) ∧
      (suslinMatrix w v)ᵀ * suslinMatrix v w = (v ⬝ᵥ w) • (1 : Matrix (Fin 2) (Fin 2) R) := by
  have hdot : v ⬝ᵥ w = v 0 * w 0 + v 1 * w 1 := by
    simp [dotProduct, Fin.sum_univ_two]
  have hL :
      Matrix.of ![![v 0, v 1], ![-w 1, w 0]] * (Matrix.of ![![w 0, w 1], ![-v 1, v 0]])ᵀ =
        (v 0 * w 0 + v 1 * w 1) • (1 : Matrix (Fin 2) (Fin 2) R) := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp <;> ring
  have hR :
      (Matrix.of ![![w 0, w 1], ![-v 1, v 0]])ᵀ * Matrix.of ![![v 0, v 1], ![-w 1, w 0]] =
        (v 0 * w 0 + v 1 * w 1) • (1 : Matrix (Fin 2) (Fin 2) R) := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp <;> ring
  rw [suslinMatrix_zero, suslinMatrix_zero, hdot]
  exact ⟨hL, hR⟩

private lemma suslinMatrix_orthogonality :
    ∀ {k : ℕ} (v w : Fin (k + 2) → R),
      suslinMatrix v w * (suslinMatrix w v)ᵀ =
        (v ⬝ᵥ w) • (1 : Matrix (Fin (2 ^ (k + 1))) (Fin (2 ^ (k + 1))) R) ∧
      (suslinMatrix w v)ᵀ * suslinMatrix v w =
        (v ⬝ᵥ w) • (1 : Matrix (Fin (2 ^ (k + 1))) (Fin (2 ^ (k + 1))) R)
  | 0, v, w => suslinMatrix_zero_orthogonality v w
  | k + 1, v, w => by
    obtain ⟨ih₁, ih₂⟩ := suslinMatrix_orthogonality (Fin.tail v) (Fin.tail w)
    have hdot : v ⬝ᵥ w = v 0 * w 0 + Fin.tail v ⬝ᵥ Fin.tail w := dotProduct_fin_succ v w
    let m := Fin (2 ^ (k + 1))
    have hI : submatrix
        (fromBlocks ((v ⬝ᵥ w) • (1 : Matrix m m R)) 0 0 ((v ⬝ᵥ w) • (1 : Matrix m m R)))
        (finTwoPowSuccEquiv k).symm (finTwoPowSuccEquiv k).symm =
        (v ⬝ᵥ w) • (1 : Matrix (Fin (2 ^ (k + 2))) (Fin (2 ^ (k + 2))) R) := by
      have hfb : fromBlocks ((v ⬝ᵥ w) • (1 : Matrix m m R)) 0 0 ((v ⬝ᵥ w) • (1 : Matrix m m R)) =
          (v ⬝ᵥ w) • (1 : Matrix (m ⊕ m) (m ⊕ m) R) := by
        ext (i | i) (j | j)
        · by_cases hij : i = j <;> simp [hij]
        · simp
        · simp
        · by_cases hij : i = j <;> simp [hij]
      rw [hfb]
      ext i j
      by_cases hij : i = j <;> simp [hij]
    constructor
    · rw [suslinMatrix_succ v w, suslinMatrix_succ w v, reindex_apply, reindex_apply,
        transpose_submatrix, submatrix_mul_equiv, ← hI]
      refine congrArg (submatrix · _ _) ?_
      rw [fromBlocks_transpose, transpose_neg, transpose_transpose, fromBlocks_multiply]
      have h11 : (v 0 • (1 : Matrix m m R)) * (w 0 • 1)ᵀ +
          suslinMatrix (Fin.tail v) (Fin.tail w) * (suslinMatrix (Fin.tail w) (Fin.tail v))ᵀ =
          (v ⬝ᵥ w) • 1 := by
        rw [transpose_smul, transpose_one, smul_mul_smul_comm, one_mul, ih₁, ← add_smul]
        exact congrArg (· • 1) hdot.symm
      have h12 : (v 0 • (1 : Matrix m m R)) * (-suslinMatrix (Fin.tail v) (Fin.tail w)) +
          suslinMatrix (Fin.tail v) (Fin.tail w) * (v 0 • 1)ᵀ = 0 := by
        rw [transpose_smul, transpose_one, mul_neg, smul_mul_assoc, one_mul, mul_smul_comm,
          mul_one, neg_add_cancel]
      have h21 : (-(suslinMatrix (Fin.tail w) (Fin.tail v))ᵀ) * (w 0 • (1 : Matrix m m R))ᵀ +
          (w 0 • 1) * (suslinMatrix (Fin.tail w) (Fin.tail v))ᵀ = 0 := by
        rw [transpose_smul, transpose_one, neg_mul, mul_smul_comm, mul_one, smul_mul_assoc,
          one_mul, neg_add_cancel]
      have h22 : (-(suslinMatrix (Fin.tail w) (Fin.tail v))ᵀ) *
          (-suslinMatrix (Fin.tail v) (Fin.tail w)) +
          (w 0 • (1 : Matrix m m R)) * (v 0 • 1)ᵀ = (v ⬝ᵥ w) • 1 := by
        rw [neg_mul_neg, ih₂, transpose_smul, transpose_one, smul_mul_smul_comm, one_mul,
          ← add_smul]
        exact congrArg (· • 1) (by rw [hdot]; ring)
      rw [h11, h12, h21, h22]
    · rw [suslinMatrix_succ v w, suslinMatrix_succ w v, reindex_apply, reindex_apply,
        transpose_submatrix, submatrix_mul_equiv, ← hI]
      refine congrArg (submatrix · _ _) ?_
      rw [fromBlocks_transpose, transpose_neg, transpose_transpose, fromBlocks_multiply]
      have h11 : (w 0 • (1 : Matrix m m R))ᵀ * (v 0 • 1) +
          (-suslinMatrix (Fin.tail v) (Fin.tail w)) *
          (-(suslinMatrix (Fin.tail w) (Fin.tail v))ᵀ) = (v ⬝ᵥ w) • 1 := by
        rw [transpose_smul, transpose_one, smul_mul_smul_comm, one_mul, neg_mul_neg, ih₁,
          ← add_smul]
        exact congrArg (· • 1) (by rw [hdot]; ring)
      have h12 : (w 0 • (1 : Matrix m m R))ᵀ * suslinMatrix (Fin.tail v) (Fin.tail w) +
          (-suslinMatrix (Fin.tail v) (Fin.tail w)) * (w 0 • 1) = 0 := by
        rw [transpose_smul, transpose_one, smul_mul_assoc, one_mul, neg_mul, mul_smul_comm,
          mul_one, add_neg_cancel]
      have h21 : (suslinMatrix (Fin.tail w) (Fin.tail v))ᵀ * (v 0 • (1 : Matrix m m R)) +
          (v 0 • 1)ᵀ * (-(suslinMatrix (Fin.tail w) (Fin.tail v))ᵀ) = 0 := by
        rw [transpose_smul, transpose_one, mul_smul_comm, mul_one, mul_neg, smul_mul_assoc,
          one_mul, add_neg_cancel]
      have h22 : (suslinMatrix (Fin.tail w) (Fin.tail v))ᵀ *
          suslinMatrix (Fin.tail v) (Fin.tail w) +
          (v 0 • (1 : Matrix m m R))ᵀ * (w 0 • 1) = (v ⬝ᵥ w) • 1 := by
        rw [ih₂, transpose_smul, transpose_one, smul_mul_smul_comm, one_mul, ← add_smul]
        exact congrArg (· • 1) (by rw [hdot]; ring)
      rw [h11, h12, h21, h22]

/-- Universal right quadratic orthogonality of Suslin matrices:
$S_{k + 1}(v, w) S_{k + 1}(w, v)^{\mathsf{T}} = (v \cdot w) I_{2^{k + 1}}$. -/
@[simp, grind =]
theorem suslinMatrix_mul_transpose_swap {k : ℕ} (v w : Fin (k + 2) → R) :
    suslinMatrix v w * (suslinMatrix w v)ᵀ =
      (v ⬝ᵥ w) • (1 : Matrix (Fin (2 ^ (k + 1))) (Fin (2 ^ (k + 1))) R) :=
  (suslinMatrix_orthogonality v w).1

/-- Universal left quadratic orthogonality of Suslin matrices:
$S_{k + 1}(w, v)^{\mathsf{T}} S_{k + 1}(v, w) = (v \cdot w) I_{2^{k + 1}}$. -/
@[simp, grind =]
theorem transpose_swap_mul_suslinMatrix {k : ℕ} (v w : Fin (k + 2) → R) :
    (suslinMatrix w v)ᵀ * suslinMatrix v w =
      (v ⬝ᵥ w) • (1 : Matrix (Fin (2 ^ (k + 1))) (Fin (2 ^ (k + 1))) R) :=
  (suslinMatrix_orthogonality v w).2

/-- Universal determinant formula for Suslin matrices: over every commutative ring $R$,
$\det S_{k + 1}(v, w) = (v \cdot w)^{2^k}$. -/
@[simp, grind =]
theorem det_suslinMatrix {k : ℕ} (v w : Fin (k + 2) → R) :
    (suslinMatrix v w).det = (v ⬝ᵥ w) ^ (2 ^ k) := by
  let P := MvPolynomial (Fin (k + 2) ⊕ Fin (k + 2)) ℤ
  let Xv : Fin (k + 2) → P := fun i ↦ MvPolynomial.X (Sum.inl i)
  let Yw : Fin (k + 2) → P := fun i ↦ MvPolynomial.X (Sum.inr i)
  let φ : P →+* R := (MvPolynomial.aeval (Sum.elim v w)).toRingHom
  have hφv : φ ∘ Xv = v := by
    ext i
    exact MvPolynomial.aeval_X (Sum.elim v w) (Sum.inl i)
  have hφw : φ ∘ Yw = w := by
    ext i
    exact MvPolynomial.aeval_X (Sum.elim v w) (Sum.inr i)
  suffices hP : (suslinMatrix Xv Yw).det = (Xv ⬝ᵥ Yw) ^ (2 ^ k) by
    have hmap := φ.map_det (suslinMatrix Xv Yw)
    change φ (suslinMatrix Xv Yw).det = ((suslinMatrix Xv Yw).map φ).det at hmap
    rw [map_suslinMatrix, hφv, hφw, hP, map_pow, RingHom.map_dotProduct, hφv, hφw] at hmap
    exact hmap.symm
  cases k with
  | zero =>
    have hdot : Xv ⬝ᵥ Yw = Xv 0 * Yw 0 + Xv 1 * Yw 1 := by
      simp [dotProduct, Fin.sum_univ_two]
    rw [suslinMatrix_zero, det_fin_two, hdot]
    simp only [of_apply, Fin.isValue, cons_val_zero, cons_val_one, pow_zero, pow_one]
    ring
  | succ k =>
    let m := Fin (2 ^ (k + 1))
    let A : Matrix m m P := suslinMatrix (Fin.tail Xv) (Fin.tail Yw)
    let B : Matrix m m P := suslinMatrix (Fin.tail Yw) (Fin.tail Xv)
    let S : Matrix (m ⊕ m) (m ⊕ m) P :=
      fromBlocks (Xv 0 • (1 : Matrix m m P)) A (-Bᵀ) (Yw 0 • (1 : Matrix m m P))
    let L : Matrix (m ⊕ m) (m ⊕ m) P :=
      fromBlocks (1 : Matrix m m P) 0 Bᵀ (Xv 0 • (1 : Matrix m m P))
    have hdetS : (suslinMatrix Xv Yw).det = S.det := by
      rw [suslinMatrix_succ, det_reindex_self]
    have hdetL : L.det = Xv 0 ^ (2 ^ (k + 1)) := by
      rw [det_fromBlocks_zero₁₂, det_one, one_mul, det_smul, det_one, Fintype.card_fin, mul_one]
    have hLS :
        L * S = fromBlocks (Xv 0 • (1 : Matrix m m P)) A 0 ((Xv ⬝ᵥ Yw) • (1 : Matrix m m P)) := by
      dsimp only [L, S]
      rw [fromBlocks_multiply]
      have h11 : (1 : Matrix m m P) * (Xv 0 • 1) + 0 * (-Bᵀ) = Xv 0 • 1 := by simp
      have h12 : (1 : Matrix m m P) * A + 0 * (Yw 0 • 1) = A := by simp
      have h21 : Bᵀ * (Xv 0 • (1 : Matrix m m P)) + (Xv 0 • 1) * (-Bᵀ) = 0 := by
        rw [mul_smul_comm, mul_one, mul_neg, smul_mul_assoc, one_mul, add_neg_cancel]
      have h22 : Bᵀ * A + (Xv 0 • (1 : Matrix m m P)) * (Yw 0 • 1) = (Xv ⬝ᵥ Yw) • 1 := by
        have hdot := dotProduct_fin_succ Xv Yw
        rw [(suslinMatrix_orthogonality (Fin.tail Xv) (Fin.tail Yw)).2, smul_mul_smul_comm,
          one_mul, ← add_smul]
        exact congrArg (· • 1) (by rw [hdot]; ring)
      rw [h11, h12, h21, h22]
    have hdetLS : (L * S).det = Xv 0 ^ (2 ^ (k + 1)) * (Xv ⬝ᵥ Yw) ^ (2 ^ (k + 1)) := by
      rw [hLS, det_fromBlocks_zero₂₁, det_smul, det_smul, det_one, Fintype.card_fin, mul_one,
        mul_one]
    have hX0 : Xv 0 ^ (2 ^ (k + 1)) ≠ 0 :=
      pow_ne_zero _ (MvPolynomial.X_ne_zero (Sum.inl 0))
    rw [hdetS]
    apply mul_left_cancel₀ hX0
    calc
      Xv 0 ^ (2 ^ (k + 1)) * S.det = L.det * S.det := by rw [hdetL]
      _ = (L * S).det := (det_mul L S).symm
      _ = Xv 0 ^ (2 ^ (k + 1)) * (Xv ⬝ᵥ Yw) ^ (2 ^ (k + 1)) := hdetLS

/-- Suslin's matrix packaged in $\mathrm{GL}_{2^{k + 1}}(R)$ with explicit inverse
`(suslinMatrix w v)ᵀ` whenever $v \cdot w = 1$. -/
def suslinGL {k : ℕ} (v w : Fin (k + 2) → R) (h : v ⬝ᵥ w = 1) :
    GL (Fin (2 ^ (k + 1))) R where
  val := suslinMatrix v w
  inv := (suslinMatrix w v)ᵀ
  val_inv := by rw [suslinMatrix_mul_transpose_swap, h, one_smul]
  inv_val := by rw [transpose_swap_mul_suslinMatrix, h, one_smul]

/-- Definitional unfolding of `Matrix.suslinGL`. -/
lemma suslinGL_def {k : ℕ} (v w : Fin (k + 2) → R) (h : v ⬝ᵥ w = 1) :
    suslinGL v w h =
      ⟨suslinMatrix v w, (suslinMatrix w v)ᵀ,
        by rw [suslinMatrix_mul_transpose_swap, h, one_smul],
        by rw [transpose_swap_mul_suslinMatrix, h, one_smul]⟩ := (rfl)

/-- Underlying $2^{k + 1} \times 2^{k + 1}$ matrix of `Matrix.suslinGL`. -/
@[simp, grind =]
theorem val_suslinGL {k : ℕ} (v w : Fin (k + 2) → R) (h : v ⬝ᵥ w = 1) :
    ((suslinGL v w h).val : Matrix (Fin (2 ^ (k + 1))) (Fin (2 ^ (k + 1))) R) = suslinMatrix v w :=
  (rfl)

/-- The underlying matrix of `(suslinGL v w h)⁻¹` is `(suslinMatrix w v)ᵀ`. -/
theorem val_inv_suslinGL {k : ℕ} (v w : Fin (k + 2) → R) (h : v ⬝ᵥ w = 1) :
    (((suslinGL v w h)⁻¹).val : Matrix (Fin (2 ^ (k + 1))) (Fin (2 ^ (k + 1))) R) =
      (suslinMatrix w v)ᵀ := (rfl)

/-- Nonsingular matrix inverse of `suslinMatrix v w` when $v \cdot w = 1$. -/
@[simp, grind =]
theorem inv_suslinMatrix_of_dotProduct_eq_one {k : ℕ} {v w : Fin (k + 2) → R} (h : v ⬝ᵥ w = 1) :
    (suslinMatrix v w)⁻¹ = (suslinMatrix w v)ᵀ := by
  simpa only [coe_units_inv, val_suslinGL] using val_inv_suslinGL v w h

/-- The explicit inverse of `suslinGL v w h` in $\mathrm{GL}_{2^{k + 1}}(R)$ is the transpose of
`suslinGL w v`. -/
@[simp, grind =]
theorem inv_suslinGL {k : ℕ} (v w : Fin (k + 2) → R) (h : v ⬝ᵥ w = 1) :
    (suslinGL v w h)⁻¹ =
      (GeneralLinearGroup.transposeMulEquiv (Fin (2 ^ (k + 1)))
        (suslinGL w v (dotProduct_comm v w ▸ h))).unop := by
  ext i j
  rfl

/-- Suslin's matrix packaged in $\mathrm{SL}_{2^{k + 1}}(R)$ whenever $v \cdot w = 1$. -/
def suslinSL {k : ℕ} (v w : Fin (k + 2) → R) (h : v ⬝ᵥ w = 1) :
    SpecialLinearGroup (Fin (2 ^ (k + 1))) R :=
  ⟨suslinMatrix v w, by rw [det_suslinMatrix, h, one_pow]⟩

/-- Definitional unfolding of `Matrix.suslinSL`. -/
lemma suslinSL_def {k : ℕ} (v w : Fin (k + 2) → R) (h : v ⬝ᵥ w = 1) :
    suslinSL v w h = ⟨suslinMatrix v w, by rw [det_suslinMatrix, h, one_pow]⟩ := (rfl)

/-- Underlying $2^{k + 1} \times 2^{k + 1}$ matrix of `Matrix.suslinSL`. -/
@[simp, grind =]
theorem coe_suslinSL {k : ℕ} (v w : Fin (k + 2) → R) (h : v ⬝ᵥ w = 1) :
    (suslinSL v w h : Matrix (Fin (2 ^ (k + 1))) (Fin (2 ^ (k + 1))) R) = suslinMatrix v w := (rfl)

/-- Viewing `Matrix.suslinSL v w h` in $\mathrm{GL}_{2^{k + 1}}(R)$ yields `Matrix.suslinGL`. -/
@[simp, grind =]
theorem toGL_suslinSL {k : ℕ} (v w : Fin (k + 2) → R) (h : v ⬝ᵥ w = 1) :
    SpecialLinearGroup.toGL (suslinSL v w h) = suslinGL v w h := by
  ext i j
  rfl

/-- In $\mathrm{SL}_{2^{k + 1}}(R)$, the inverse of `suslinSL v w h` is the transpose of
`suslinSL w v`. -/
@[simp, grind =]
theorem inv_suslinSL {k : ℕ} (v w : Fin (k + 2) → R) (h : v ⬝ᵥ w = 1) :
    (suslinSL v w h)⁻¹ = (suslinSL w v (dotProduct_comm v w ▸ h)).transpose := by
  apply SpecialLinearGroup.toGL_injective
  rw [map_inv, toGL_suslinSL]
  ext i j
  change (((suslinGL v w h)⁻¹).val : Matrix _ _ R) i j =
    (suslinMatrix w v)ᵀ i j
  rw [val_inv_suslinGL]

end Suslin

/-! ### Concrete `[Nontrivial]` witnesses over $\mathbb{Z}$ -/

section Witnesses

/-- Non-trivial concrete witness over $\mathbb{Z}$: the unimodular row `![2, 3, 5] : Fin 3 → ℤ`
(with $2 \cdot (-1) + 3 \cdot 1 + 5 \cdot 0 = 1$) completes `![4, 3, 5]` to an explicit non-identity
matrix in $\mathrm{SL}_3(\mathbb{Z})$ via `Matrix.swanTowberSL3`. -/
theorem exists_nontrivial_swanTowberSL3_int :
    ∃ g : SpecialLinearGroup (Fin 3) ℤ,
      g ≠ 1 ∧ (g : Matrix (Fin 3) (Fin 3) ℤ) 0 = ![4, 3, 5] := by
  have h : (2 : ℤ) * (-1) + 3 * 1 + 5 * 0 = 1 := by norm_num
  refine ⟨swanTowberSL3 2 3 5 (-1) 1 0 h, ?_, ?_⟩
  · intro h1
    have h00 : (swanTowberSL3 2 3 5 (-1) 1 0 h : Matrix (Fin 3) (Fin 3) ℤ) 0 0 = 1 := by
      rw [h1, SpecialLinearGroup.coe_one, one_apply_eq]
    norm_num at h00
  · rw [swanTowberSL3_row_zero]
    norm_num

/-- Non-trivial concrete witness over $\mathbb{Z}$: the $4 \times 4$ Suslin matrix attached to
`![2, 3, 5]` and `![-1, 1, 0]` defines a non-identity element of $\mathrm{SL}_4(\mathbb{Z})$ with
$(0, 0)$-entry equal to $2$. -/
theorem exists_nontrivial_suslinSL_int :
    ∃ g : SpecialLinearGroup (Fin (2 ^ (1 + 1))) ℤ,
      g ≠ 1 ∧ (g : Matrix (Fin (2 ^ (1 + 1))) (Fin (2 ^ (1 + 1))) ℤ) 0 0 = 2 := by
  have h : (![2, 3, 5] : Fin 3 → ℤ) ⬝ᵥ ![-1, 1, 0] = 1 := by
    simp [dotProduct, Fin.sum_univ_three]
  refine ⟨suslinSL (k := 1) ![2, 3, 5] ![-1, 1, 0] h, ?_, ?_⟩
  · intro h1
    have h00 : (suslinSL (k := 1) ![2, 3, 5] ![-1, 1, 0] h :
        Matrix (Fin (2 ^ (1 + 1))) (Fin (2 ^ (1 + 1))) ℤ) 0 0 = 1 := by
      rw [h1, SpecialLinearGroup.coe_one, one_apply_eq]
    rw [coe_suslinSL, suslinMatrix_zero_zero] at h00
    norm_num at h00
  · rw [coe_suslinSL, suslinMatrix_zero_zero]
    rfl

end Witnesses

end Matrix
