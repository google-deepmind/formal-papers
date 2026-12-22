module

public import PaperLib.LinearAlgebra.Quaternion.EckartYoung
public import PaperLib.LinearAlgebra.Quaternion.RealEmbedding
import PaperLib.LinearAlgebra.Quaternion.SkewHermitian

/-!
# Star-Ordered Structure and Positive Semidefinite Quaternionic Matrices

Equipping Hamilton's division ring $\mathbb{H} = \mathbb{H}[\mathbb{R}]$ with the partial order in
which $q \le r$ holds if and only if $r - q$ is a nonnegative real quaternion
($\mathrm{Re}(q) \le \mathrm{Re}(r)$ and $\mathrm{Im}(q) = \mathrm{Im}(r)$) turns $\mathbb{H}$ into
both a strictly ordered ring and a star-ordered ring whose nonnegative cone consists of the real
nonnegative scalars, equivalently elements of the form $\overline{s}\,s = |s|^2$. Following
`ComplexOrder`, these instances are scoped to `QuaternionOrder` so that
`open scoped QuaternionOrder` activates Mathlib's native `Matrix.PosSemidef` and `Matrix.PosDef`
API directly on `Matrix n n ℍ[ℝ]`.

With `QuaternionOrder` in scope, positive semidefiniteness of a square quaternionic matrix
$H \in M_n(\mathbb{H})$ is characterized simultaneously by:
1. quadratic-form nonnegativity $0 \le x^* H x$ in $\mathbb{H}$ for all $x \in \mathbb{H}^n$
   (which automatically forces $H^* = H$, in contrast to the real case);
2. Hermiticity $H^* = H$ together with $\mathrm{Re}(x^* H x) \ge 0$ for all $x \in \mathbb{H}^n$;
3. positive semidefiniteness of the $4 \times 4$ real block embedding $\Phi_{\mathbb{R}}(H)$;
4. positive semidefiniteness of the $2 \times 2$ complex adjoint matrix $\chi_n(H)$;
5. on `Fin n`, unitary diagonalization with antitone nonnegative real eigenvalues, existence of a
   Hermitian PSD square root, and Gram factorization $H = B^* B$.

Furthermore, a matrix $H \in M_n(\mathbb{H})$ on `Fin n` is positive semidefinite of quaternionic
rank $1$ if and only if $H = v v^*$ (`Matrix.vecMulVec v (star v)`) for some nonzero column vector
$v \in \mathbb{H}^n$, with canonical normalization $v_{i_0} = 1$ whenever $H_{i_0, i_0} = 1$.

## Main declarations

* `Quaternion.partialOrder`, `Quaternion.starOrderedRing`, `Quaternion.isStrictOrderedRing`,
  `Quaternion.isStrictOrderedModule`: scoped `PartialOrder ℍ[ℝ]`, `StarOrderedRing ℍ[ℝ]`,
  `IsStrictOrderedRing ℍ[ℝ]`, and `IsStrictOrderedModule ℝ ℍ[ℝ]` instances in `QuaternionOrder`,
  with `Quaternion.le_def`, `Quaternion.lt_def`, `Quaternion.nonneg_iff`,
  `Quaternion.nonneg_iff_im_eq_zero`, `Quaternion.nonneg_iff_exists_coe`, `Quaternion.pos_iff`,
  `Quaternion.real_le_real`, `Quaternion.real_lt_real`, `Quaternion.zero_le_real`,
  `Quaternion.zero_lt_real`, `Quaternion.eq_re_of_nonneg`, and `Quaternion.re_nonneg_of_nonneg`.
* `Matrix.IsHermitian.posSemidef_iff_re_dotProduct_mulVec_nonneg`,
  `Matrix.isHermitian_of_forall_im_dotProduct_mulVec_eq_zero`,
  `Matrix.posSemidef_iff_forall_dotProduct_mulVec_nonneg`: real-part quadratic criterion for
  Hermitian matrices, automatic Hermiticity when $\mathrm{Im}(x^* A x) = 0$ for all $x$, and
  unconditional quadratic-form characterization of `Matrix.PosSemidef` over `ℍ[ℝ]`.
* `Quaternion.re_star_dotProduct_eq_vecToReal`,
  `Matrix.re_star_dotProduct_mulVec_eq_vecToReal`,
  `Matrix.IsHermitian.star_dotProduct_mulVec_eq_vecToReal`,
  `Matrix.IsHermitian.re_star_dotProduct_mulVec_eq_vecToReal`,
  `Matrix.posSemidef_quatToReal_iff`: real coordinate inner-product identity and exact equivalence
  `H.quatToReal.PosSemidef ↔ H.PosSemidef`.
* `Matrix.posSemidef_quatToComplex_iff`,
  `Matrix.posSemidef_iff_exists_unitary_diagonal_nonneg`,
  `Matrix.PosSemidef.exists_isHermitian_mul_self`,
  `Matrix.posSemidef_iff_exists_conjTranspose_mul`,
  `Matrix.star_dotProduct_vecMulVec_star_mulVec`,
  `Matrix.posSemidef_vecMulVec_star`: complex-adjoint PSD equivalence, spectral/square-root/Gram
  factorizations, and positive semidefiniteness of rank-one outer products $v v^*$.
* `Matrix.posSemidef_and_quatRank_eq_one_iff`,
  `Matrix.exists_vecMulVec_apply_eq_one_of_posSemidef_quatRank_eq_one`: rank-one PSD outer-product
  characterization and unit-entry gauge normalization.
* `Matrix.exists_posSemidef_quatRank_eq_one_im_ne_zero_fin_two`,
  `Matrix.exists_isHermitian_not_posSemidef_fin_two`,
  `Matrix.exists_real_quadForm_nonneg_not_posSemidef_fin_two`: concrete intended-domain and
  sharpness witnesses on `Fin 2`.

## References

* Yanqing Liu, Jie Wang, *Quaternionic Sums of Squares, Moments, and Quaternionic Polynomial
  Optimization*, arXiv:2605.12210 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Quaternion Matrix

namespace Quaternion

/-! ### 1. Star-ordered ring structure on `ℍ[ℝ]` -/

/-- Partial order on the real quaternions `ℍ[ℝ]` in which `q ≤ r` holds if and only if `r - q` is
real and nonnegative, i.e., `q.re ≤ r.re` and the imaginary components agree. Activated via
`open scoped QuaternionOrder`. -/
@[instance_reducible]
protected def partialOrder : PartialOrder ℍ[ℝ] where
  le q r := q.re ≤ r.re ∧ q.imI = r.imI ∧ q.imJ = r.imJ ∧ q.imK = r.imK
  lt q r := q.re < r.re ∧ q.imI = r.imI ∧ q.imJ = r.imJ ∧ q.imK = r.imK
  lt_iff_le_not_ge q r := by
    rw [lt_iff_le_not_ge]
    tauto
  le_refl _ := ⟨le_rfl, rfl, rfl, rfl⟩
  le_trans _ _ _ h₁ h₂ :=
    ⟨h₁.1.trans h₂.1, h₁.2.1.trans h₂.2.1, h₁.2.2.1.trans h₂.2.2.1, h₁.2.2.2.trans h₂.2.2.2⟩
  le_antisymm a b h₁ h₂ :=
    Quaternion.ext a b (h₁.1.antisymm h₂.1) h₁.2.1 h₁.2.2.1 h₁.2.2.2

end Quaternion

namespace QuaternionOrder

scoped[QuaternionOrder] attribute [instance] Quaternion.partialOrder

end QuaternionOrder

namespace Quaternion

open scoped QuaternionOrder

/-- Defining characterization of `q ≤ r` on `ℍ[ℝ]` under `QuaternionOrder`. -/
theorem le_def {q r : ℍ[ℝ]} :
    q ≤ r ↔ q.re ≤ r.re ∧ q.imI = r.imI ∧ q.imJ = r.imJ ∧ q.imK = r.imK :=
  Iff.rfl

/-- Defining characterization of `q < r` on `ℍ[ℝ]` under `QuaternionOrder`. -/
theorem lt_def {q r : ℍ[ℝ]} :
    q < r ↔ q.re < r.re ∧ q.imI = r.imI ∧ q.imJ = r.imJ ∧ q.imK = r.imK :=
  Iff.rfl

/-- Componentwise characterization of `0 ≤ q` in `ℍ[ℝ]`. -/
theorem nonneg_iff {q : ℍ[ℝ]} :
    0 ≤ q ↔ 0 ≤ q.re ∧ q.imI = 0 ∧ q.imJ = 0 ∧ q.imK = 0 := by
  simp [le_def, eq_comm]

/-- A quaternion `q : ℍ[ℝ]` is nonnegative if and only if `0 ≤ q.re` and `q.im = 0`. -/
theorem nonneg_iff_im_eq_zero {q : ℍ[ℝ]} :
    0 ≤ q ↔ 0 ≤ q.re ∧ q.im = 0 := by
  rw [nonneg_iff, Quaternion.ext_iff]
  simp

/-- A quaternion `q : ℍ[ℝ]` is nonnegative if and only if it is the coercion of a nonnegative real
number. -/
theorem nonneg_iff_exists_coe {q : ℍ[ℝ]} :
    0 ≤ q ↔ ∃ r : ℝ, 0 ≤ r ∧ q = (r : ℍ[ℝ]) := by
  rw [nonneg_iff]
  refine ⟨fun ⟨hre, hi, hj, hk⟩ ↦ ⟨q.re, hre, ?_⟩, ?_⟩
  · ext <;> simp [hi, hj, hk]
  · rintro ⟨r, hr, rfl⟩
    simp [hr]

/-- Componentwise characterization of `0 < q` in `ℍ[ℝ]`. -/
theorem pos_iff {q : ℍ[ℝ]} :
    0 < q ↔ 0 < q.re ∧ q.imI = 0 ∧ q.imJ = 0 ∧ q.imK = 0 := by
  simp [lt_def, eq_comm]

@[simp, norm_cast]
theorem real_le_real {x y : ℝ} : (x : ℍ[ℝ]) ≤ (y : ℍ[ℝ]) ↔ x ≤ y := by
  simp [le_def]

@[simp, norm_cast]
theorem real_lt_real {x y : ℝ} : (x : ℍ[ℝ]) < (y : ℍ[ℝ]) ↔ x < y := by
  simp [lt_def]

@[simp, norm_cast]
theorem zero_le_real {x : ℝ} : (0 : ℍ[ℝ]) ≤ (x : ℍ[ℝ]) ↔ 0 ≤ x := by
  simp [nonneg_iff]

@[simp, norm_cast]
theorem zero_lt_real {x : ℝ} : (0 : ℍ[ℝ]) < (x : ℍ[ℝ]) ↔ 0 < x := by
  simp [pos_iff]

/-- Every nonnegative quaternion equals its real part coerced to `ℍ[ℝ]`. -/
theorem eq_re_of_nonneg {q : ℍ[ℝ]} (hq : 0 ≤ q) : (q.re : ℍ[ℝ]) = q := by
  obtain ⟨_, hi, hj, hk⟩ := nonneg_iff.mp hq
  ext <;> simp [hi, hj, hk]

/-- Every nonnegative quaternion has nonnegative real part. -/
theorem re_nonneg_of_nonneg {q : ℍ[ℝ]} (hq : 0 ≤ q) : 0 ≤ q.re :=
  (nonneg_iff.mp hq).1

/-- Under `QuaternionOrder`, `ℍ[ℝ]` is a star-ordered ring whose nonnegative elements are precisely
those of the form `star s * s`. -/
protected theorem starOrderedRing : StarOrderedRing ℍ[ℝ] :=
  StarOrderedRing.of_nonneg_iff'
    (h_add := fun {x y} hxy z ↦ by
      rw [le_def] at hxy ⊢
      exact ⟨add_le_add_right hxy.1 z.re, congrArg (z.imI + ·) hxy.2.1,
        congrArg (z.imJ + ·) hxy.2.2.1, congrArg (z.imK + ·) hxy.2.2.2⟩)
    (h_nonneg_iff := fun q ↦ by
      refine ⟨fun hq ↦ ⟨(Real.sqrt q.re : ℍ[ℝ]), ?_⟩, ?_⟩
      · rw [Quaternion.star_coe, ← Quaternion.coe_mul,
          Real.mul_self_sqrt (re_nonneg_of_nonneg hq), eq_re_of_nonneg hq]
      · rintro ⟨s, rfl⟩
        rw [Quaternion.star_mul_self, zero_le_real]
        exact Quaternion.normSq_nonneg)

scoped[QuaternionOrder] attribute [instance] Quaternion.starOrderedRing

/-- Under `QuaternionOrder`, `ℍ[ℝ]` is a strictly ordered ring. -/
protected theorem isStrictOrderedRing : IsStrictOrderedRing ℍ[ℝ] :=
  IsStrictOrderedRing.of_mul_pos fun a b ha hb ↦ by
    obtain ⟨ha_re, haI, haJ, haK⟩ := pos_iff.mp ha
    obtain ⟨hb_re, hbI, hbJ, hbK⟩ := pos_iff.mp hb
    have ha' : a = (a.re : ℍ[ℝ]) := by ext <;> simp [haI, haJ, haK]
    have hb' : b = (b.re : ℍ[ℝ]) := by ext <;> simp [hbI, hbJ, hbK]
    rw [ha', hb', ← Quaternion.coe_mul, zero_lt_real]
    exact mul_pos ha_re hb_re

scoped[QuaternionOrder] attribute [instance] Quaternion.isStrictOrderedRing

/-- Under `QuaternionOrder`, `ℍ[ℝ]` is a strictly ordered `ℝ`-module (providing both
`PosSMulMono ℝ ℍ[ℝ]` and `PosSMulStrictMono ℝ ℍ[ℝ]`). -/
protected theorem isStrictOrderedModule : IsStrictOrderedModule ℝ ℍ[ℝ] where
  smul_lt_smul_of_pos_left r hr a b hab := by
    rw [lt_def] at hab ⊢
    exact ⟨mul_lt_mul_of_pos_left hab.1 hr, congrArg (r * ·) hab.2.1,
      congrArg (r * ·) hab.2.2.1, congrArg (r * ·) hab.2.2.2⟩
  smul_lt_smul_of_pos_right a ha r₁ r₂ hr := by
    obtain ⟨ha_re, haI, haJ, haK⟩ := pos_iff.mp ha
    rw [lt_def]
    simp [haI, haJ, haK, mul_lt_mul_of_pos_right hr ha_re]

scoped[QuaternionOrder] attribute [instance] Quaternion.isStrictOrderedModule

/-- The real part of the quaternionic Hermitian inner product `star x ⬝ᵥ y` equals the Euclidean
real dot product of `vecToReal x` and `vecToReal y`. -/
theorem re_star_dotProduct_eq_vecToReal {n : Type*} [Fintype n] (x y : n → ℍ[ℝ]) :
    (star x ⬝ᵥ y).re = vecToReal x ⬝ᵥ vecToReal y := by
  rw [dotProduct, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_four]
  simp only [Pi.star_apply, vecToReal_apply_zero, vecToReal_apply_one, vecToReal_apply_two,
    vecToReal_apply_three, ← Finset.sum_add_distrib]
  have hre : (∑ i : n, star (x i) * y i).re = ∑ i : n, (star (x i) * y i).re :=
    map_sum (QuaternionAlgebra.reₗ (-1 : ℝ) (0 : ℝ) (-1 : ℝ)) _ _
  rw [hre]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp

end Quaternion

namespace Matrix

open scoped QuaternionOrder

/-! ### 2. Quadratic-form characterizations and automatic Hermiticity over `ℍ[ℝ]` -/

section QuadraticForm

variable {n : Type*} [Fintype n]

/-- For a quaternionic Hermitian matrix `H`, positive semidefiniteness is equivalent to
nonnegativity of the real part `(star x ⬝ᵥ (H *ᵥ x)).re` for every `x : n → ℍ[ℝ]`. -/
theorem IsHermitian.posSemidef_iff_re_dotProduct_mulVec_nonneg {H : Matrix n n ℍ[ℝ]}
    (hH : H.IsHermitian) :
    H.PosSemidef ↔ ∀ x : n → ℍ[ℝ], 0 ≤ (star x ⬝ᵥ (H *ᵥ x)).re := by
  rw [posSemidef_iff_dotProduct_mulVec, and_iff_right hH]
  refine forall_congr' fun x ↦ ?_
  conv_lhs => rw [hH.star_dotProduct_mulVec_eq_coe_re x, Quaternion.zero_le_real]

/-- **Automatic Hermiticity from real-valued quadratic forms over `ℍ[ℝ]`**: if
`(star x ⬝ᵥ (A *ᵥ x)).im = 0` for every `x : n → ℍ[ℝ]`, then `A` is Hermitian. -/
theorem isHermitian_of_forall_im_dotProduct_mulVec_eq_zero {A : Matrix n n ℍ[ℝ]}
    (h : ∀ x : n → ℍ[ℝ], (star x ⬝ᵥ (A *ᵥ x)).im = 0) : A.IsHermitian := by
  classical
  let H : Matrix n n ℍ[ℝ] := ((2 : ℝ)⁻¹ : ℝ) • (A + Aᴴ)
  let S : Matrix n n ℍ[ℝ] := ((2 : ℝ)⁻¹ : ℝ) • (A - Aᴴ)
  have hH : H.IsHermitian := by
    rw [Matrix.IsHermitian]
    simp [H, add_comm]
  have hS : Sᴴ = -S := by
    refine Matrix.ext fun i j ↦ ?_
    ext <;> simp [S, Matrix.conjTranspose_apply] <;> ring
  have hsplit : A = H + S := by
    refine Matrix.ext fun i j ↦ ?_
    ext <;> simp [H, S, Matrix.conjTranspose_apply] <;> ring
  have hS_quad : ∀ x : n → ℍ[ℝ], star x ⬝ᵥ (S *ᵥ x) = 0 := fun x ↦ by
    have himA := h x
    rw [hsplit, add_mulVec, dotProduct_add] at himA
    have him_add :
        (star x ⬝ᵥ (H *ᵥ x) + star x ⬝ᵥ (S *ᵥ x)).im =
          (star x ⬝ᵥ (H *ᵥ x)).im + (star x ⬝ᵥ (S *ᵥ x)).im := by
      ext <;> simp
    rw [him_add, hH.im_star_dotProduct_mulVec_eq_zero x, zero_add,
      im_star_dotProduct_mulVec_eq_self_of_conjTranspose_eq_neg hS x] at himA
    exact himA
  have hS_diag : ∀ i : n, S i i = 0 := fun i ↦ by
    have hi := hS_quad (Pi.single i 1)
    rw [← Pi.single_star, star_one, single_dotProduct, mulVec_single_one, col_apply,
      one_mul] at hi
    exact hi
  have hS_zero : S = 0 := by
    refine Matrix.ext fun i j ↦ ?_
    rw [Matrix.zero_apply]
    by_cases hij : i = j
    · subst hij
      exact hS_diag i
    · have hpair : ∀ q : ℍ[ℝ], S i j * q + star q * S j i = 0 := fun q ↦ by
        have hq := hS_quad (Pi.single i 1 + Pi.single j q)
        have hmul_q : S *ᵥ Pi.single j q = fun k ↦ S k j * q := by
          funext k
          simp [mulVec, dotProduct, Pi.single_apply]
        have hstar_s :
            star (Pi.single i (1 : ℍ[ℝ]) + Pi.single (M := fun _ : n ↦ ℍ[ℝ]) j q) =
              Pi.single i (1 : ℍ[ℝ]) + Pi.single (M := fun _ : n ↦ ℍ[ℝ]) j (star q) := by
          funext k
          simp [Pi.single_apply, apply_ite star]
        rw [mulVec_add, hstar_s, add_dotProduct, dotProduct_add, dotProduct_add,
          single_dotProduct, single_dotProduct, single_dotProduct, single_dotProduct,
          mulVec_single_one, hmul_q] at hq
        simp only [col_apply, one_mul, hS_diag i, hS_diag j, zero_mul, mul_zero, add_zero,
          zero_add] at hq
        exact hq
      have hskew_ji : S j i = -star (S i j) := by
        have h1 : star (S j i) = -S i j := by
          simpa [conjTranspose_apply] using congr_fun₂ hS i j
        simpa using congrArg star h1
      have h1 := hpair 1
      have hI := hpair ⟨0, 1, 0, 0⟩
      rw [hskew_ji] at h1 hI
      ext
      · simpa using congrArg QuaternionAlgebra.imI hI
      · simpa using congrArg QuaternionAlgebra.imI h1
      · simpa using congrArg QuaternionAlgebra.imJ h1
      · simpa using congrArg QuaternionAlgebra.imK h1
  rw [hsplit, hS_zero, add_zero]
  exact hH

/-- A square quaternionic matrix `H : Matrix n n ℍ[ℝ]` is positive semidefinite if and only if
`0 ≤ star x ⬝ᵥ (H *ᵥ x)` in `ℍ[ℝ]` for every `x : n → ℍ[ℝ]` (no separate Hermiticity hypothesis is
needed). -/
theorem posSemidef_iff_forall_dotProduct_mulVec_nonneg {H : Matrix n n ℍ[ℝ]} :
    H.PosSemidef ↔ ∀ x : n → ℍ[ℝ], 0 ≤ star x ⬝ᵥ (H *ᵥ x) := by
  rw [posSemidef_iff_dotProduct_mulVec]
  exact ⟨fun h ↦ h.2, fun h ↦
    ⟨isHermitian_of_forall_im_dotProduct_mulVec_eq_zero fun x ↦
      (Quaternion.nonneg_iff_im_eq_zero.mp (h x)).2, h⟩⟩

end QuadraticForm

/-! ### 3. Real block embedding and complex adjoint bridges -/

section EmbeddingsFintype

variable {n : Type*} [Fintype n]

/-- Real-part quadratic form identity for `Matrix.quatToReal`: for any square quaternionic matrix
`A` and vector `x`, `(star x ⬝ᵥ (A *ᵥ x)).re` equals the real quadratic form of `A.quatToReal` at
`Quaternion.vecToReal x`. -/
theorem re_star_dotProduct_mulVec_eq_vecToReal (A : Matrix n n ℍ[ℝ]) (x : n → ℍ[ℝ]) :
    (star x ⬝ᵥ (A *ᵥ x)).re =
      Quaternion.vecToReal x ⬝ᵥ (A.quatToReal *ᵥ Quaternion.vecToReal x) := by
  rw [Quaternion.re_star_dotProduct_eq_vecToReal, vecToReal_mulVec]

/-- For a quaternionic Hermitian matrix `H`, the quadratic form `star x ⬝ᵥ (H *ᵥ x)` equals the
real quadratic form `vecToReal x ⬝ᵥ (H.quatToReal *ᵥ vecToReal x)` coerced to `ℍ[ℝ]`. -/
theorem IsHermitian.star_dotProduct_mulVec_eq_vecToReal {H : Matrix n n ℍ[ℝ]}
    (hH : H.IsHermitian) (x : n → ℍ[ℝ]) :
    star x ⬝ᵥ (H *ᵥ x) =
      ((Quaternion.vecToReal x ⬝ᵥ (H.quatToReal *ᵥ Quaternion.vecToReal x) : ℝ) : ℍ[ℝ]) := by
  rw [hH.star_dotProduct_mulVec_eq_coe_re x, re_star_dotProduct_mulVec_eq_vecToReal]

/-- Real-part projection of `Matrix.IsHermitian.star_dotProduct_mulVec_eq_vecToReal` for
dot-notation use on `hH : H.IsHermitian` (see also `Matrix.re_star_dotProduct_mulVec_eq_vecToReal`
for arbitrary square matrices). -/
theorem IsHermitian.re_star_dotProduct_mulVec_eq_vecToReal {H : Matrix n n ℍ[ℝ]}
    (hH : H.IsHermitian) (x : n → ℍ[ℝ]) :
    (star x ⬝ᵥ (H *ᵥ x)).re =
      Quaternion.vecToReal x ⬝ᵥ (H.quatToReal *ᵥ Quaternion.vecToReal x) := by
  simpa only [Quaternion.re_coe] using
    congrArg QuaternionAlgebra.re (hH.star_dotProduct_mulVec_eq_vecToReal x)

end EmbeddingsFintype

section EmbeddingsFinite

variable {n : Type*} [Finite n]

/-- **Real block embedding PSD equivalence**: the $4 \times 4$ real block matrix `H.quatToReal` is
positive semidefinite over `ℝ` if and only if `H` is positive semidefinite over `ℍ[ℝ]`. -/
@[simp, grind =]
theorem posSemidef_quatToReal_iff {H : Matrix n n ℍ[ℝ]} :
    H.quatToReal.PosSemidef ↔ H.PosSemidef := by
  cases nonempty_fintype n
  rw [posSemidef_iff_dotProduct_mulVec, isHermitian_iff_isSymm, isSymm_quatToReal_iff]
  refine ⟨fun ⟨hH, hq⟩ ↦ hH.posSemidef_iff_re_dotProduct_mulVec_nonneg.mpr fun x ↦ ?_,
    fun hpsd ↦ ⟨hpsd.isHermitian, fun v ↦ ?_⟩⟩
  · rw [re_star_dotProduct_mulVec_eq_vecToReal]
    simpa using hq (Quaternion.vecToReal x)
  · obtain ⟨x, rfl⟩ := (Quaternion.vecToRealLinearEquiv ℝ n).surjective v
    have hx := hpsd.isHermitian.posSemidef_iff_re_dotProduct_mulVec_nonneg.mp hpsd x
    rw [re_star_dotProduct_mulVec_eq_vecToReal] at hx
    simpa using hx

open scoped ComplexOrder in
/-- **Complex adjoint PSD equivalence**: the $2 \times 2$ complex block matrix `H.quatToComplex` is
positive semidefinite over `ℂ` if and only if `H` is positive semidefinite over `ℍ[ℝ]`. -/
@[simp, grind =]
theorem posSemidef_quatToComplex_iff {H : Matrix n n ℍ[ℝ]} :
    H.quatToComplex.PosSemidef ↔ H.PosSemidef := by
  cases nonempty_fintype n
  rw [posSemidef_iff_dotProduct_mulVec, isHermitian_quatToComplex_iff]
  refine ⟨fun ⟨hH, hq⟩ ↦ hH.posSemidef_iff_re_dotProduct_mulVec_nonneg.mpr fun x ↦ ?_,
    fun hpsd ↦ ⟨hpsd.isHermitian, fun w ↦ ?_⟩⟩
  · have hx := hq (Quaternion.vecToComplex n x)
    rwa [star_vecToComplex_dotProduct_quatToComplex_mulVec hH x, Complex.zero_le_real] at hx
  · obtain ⟨x, rfl⟩ := (Quaternion.vecToComplex n).surjective w
    rw [star_vecToComplex_dotProduct_quatToComplex_mulVec hpsd.isHermitian x, Complex.zero_le_real]
    exact hpsd.isHermitian.posSemidef_iff_re_dotProduct_mulVec_nonneg.mp hpsd x

end EmbeddingsFinite

/-! ### 4. Spectral, square-root, Gram, and rank-one PSD factorizations -/

section Factorizations

/-- A square quaternionic matrix `H : Matrix (Fin n) (Fin n) ℍ[ℝ]` is positive semidefinite if and
only if it diagonalizes as `Q * diagonal (d · : ℍ[ℝ]) * Qᴴ` with unitary `Q` and antitone
nonnegative `d`. -/
theorem posSemidef_iff_exists_unitary_diagonal_nonneg {n : ℕ} {H : Matrix (Fin n) (Fin n) ℍ[ℝ]} :
    H.PosSemidef ↔
      ∃ (Q : Matrix (Fin n) (Fin n) ℍ[ℝ]) (d : Fin n → ℝ),
        Q ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ]) ∧ Antitone d ∧ (∀ i, 0 ≤ d i) ∧
          H = Q * diagonal (fun i ↦ (d i : ℍ[ℝ])) * Qᴴ := by
  open scoped ComplexOrder in
  rw [← posSemidef_quatToComplex_iff, posSemidef_quatToComplex_iff_exists_unitary_diagonal_nonneg]

/-- Every positive semidefinite quaternionic matrix `H : Matrix (Fin n) (Fin n) ℍ[ℝ]` admits a
Hermitian positive semidefinite square root `B` satisfying `H = B * B`. -/
theorem PosSemidef.exists_isHermitian_mul_self {n : ℕ} {H : Matrix (Fin n) (Fin n) ℍ[ℝ]}
    (hH : H.PosSemidef) :
    ∃ B : Matrix (Fin n) (Fin n) ℍ[ℝ], B.IsHermitian ∧ B.PosSemidef ∧ H = B * B := by
  open scoped ComplexOrder in
  obtain ⟨B, hBh, hBpsd, hBB⟩ :=
    exists_isHermitian_mul_self_of_posSemidef_quatToComplex (posSemidef_quatToComplex_iff.mpr hH)
  exact ⟨B, hBh, posSemidef_quatToComplex_iff.mp hBpsd, hBB⟩

/-- **Quaternionic Gram / Cholesky-type PSD characterization**: `H : Matrix (Fin n) (Fin n) ℍ[ℝ]`
is positive semidefinite if and only if `H = Bᴴ * B` for some `B : Matrix (Fin n) (Fin n) ℍ[ℝ]`. -/
theorem posSemidef_iff_exists_conjTranspose_mul {n : ℕ} {H : Matrix (Fin n) (Fin n) ℍ[ℝ]} :
    H.PosSemidef ↔ ∃ B : Matrix (Fin n) (Fin n) ℍ[ℝ], H = Bᴴ * B := by
  open scoped ComplexOrder in
  rw [← posSemidef_quatToComplex_iff, posSemidef_quatToComplex_iff_exists_conjTranspose_mul]

/-- Quadratic-form identity for a quaternionic rank-one outer product `vecMulVec v (star v)`:
`star x ⬝ᵥ (vecMulVec v (star v) *ᵥ x) = star (star v ⬝ᵥ x) * (star v ⬝ᵥ x)`. -/
theorem star_dotProduct_vecMulVec_star_mulVec {n : Type*} [Fintype n]
    (v x : n → ℍ[ℝ]) :
    star x ⬝ᵥ (vecMulVec v (star v) *ᵥ x) = star (star v ⬝ᵥ x) * (star v ⬝ᵥ x) := by
  rw [dotProduct, dotProduct, star_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [mulVec, dotProduct, vecMulVec_apply, Pi.star_apply, star_mul, star_star,
    Finset.mul_sum, mul_assoc]

/-- For every column vector `v : n → ℍ[ℝ]`, the outer product `vecMulVec v (star v)` ($v v^*$) is
positive semidefinite. -/
theorem posSemidef_vecMulVec_star {n : Type*} [Finite n] (v : n → ℍ[ℝ]) :
    (vecMulVec v (star v)).PosSemidef := by
  cases nonempty_fintype n
  rw [posSemidef_iff_forall_dotProduct_mulVec_nonneg]
  intro x
  rw [star_dotProduct_vecMulVec_star_mulVec]
  exact star_mul_self_nonneg (star v ⬝ᵥ x)

/-- **Rank-one positive semidefinite outer-product characterization**: a square quaternionic matrix
`H : Matrix (Fin n) (Fin n) ℍ[ℝ]` is positive semidefinite of quaternionic rank `1` if and only if
`H = vecMulVec v (star v)` for some nonzero `v : Fin n → ℍ[ℝ]`. -/
theorem posSemidef_and_quatRank_eq_one_iff {n : ℕ} {H : Matrix (Fin n) (Fin n) ℍ[ℝ]} :
    H.PosSemidef ∧ H.quatRank = 1 ↔
      ∃ v : Fin n → ℍ[ℝ], v ≠ 0 ∧ H = vecMulVec v (star v) := by
  refine ⟨fun ⟨hH, hr⟩ ↦ ?_, ?_⟩
  · obtain ⟨Q, d, hQ, hanti, hnn, hHd⟩ :=
      posSemidef_iff_exists_unitary_diagonal_nonneg.mp hH
    have hn : 0 < n := by
      by_contra hn0
      have h0 : n = 0 := by omega
      subst h0
      have hHz : H = 0 := Subsingleton.elim H 0
      rw [hHz, quatRank_zero] at hr
      omega
    have hrect :
        H = Q * rectDiagonal n n (fun i : Fin (min n n) ↦
          (d ⟨i.val, (Nat.lt_min.mp i.isLt).1⟩ : ℍ[ℝ])) * Qᴴ := by
      rw [hHd]
      congr 2
      refine Matrix.ext fun i j ↦ ?_
      by_cases hij : i = j
      · subst hij
        rw [diagonal_apply_eq, rectDiagonal_apply_same n n _ i i rfl (lt_min i.isLt i.isLt)]
      · rw [diagonal_apply_ne _ hij, rectDiagonal_apply_ne n n _ (Fin.val_ne_of_ne hij)]
    have hsvd_d : ∀ i : Fin n, quatSingularValue H i.val = d i := fun i ↦ by
      simpa using quatSingularValue_eq_of_ordered_svd hQ hQ
        (fun a b hab ↦ hanti (show (⟨a.val, _⟩ : Fin n) ≤ ⟨b.val, _⟩ from hab))
        (fun a ↦ hnn _) hrect ⟨i.val, lt_min i.isLt i.isLt⟩
    classical
    have hcard : (Finset.univ.filter fun i : Fin n ↦ 0 < d i).card = 1 := by
      have hrc := quatRank_eq_card_pos_quatSingularValue H
      rw [hr] at hrc
      rw [hrc]
      refine Finset.card_bij (fun (i : Fin n) _ ↦ (⟨i.val, lt_min i.isLt i.isLt⟩ : Fin (min n n)))
        (fun i hi ↦ ?_)
        (fun _ _ _ _ h ↦ Fin.ext (congrArg (fun x : Fin (min n n) ↦ x.val) h))
        (fun j hj ↦ ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        rwa [hsvd_d i]
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        refine ⟨⟨j.val, (Nat.lt_min.mp j.isLt).1⟩, ?_, Fin.ext rfl⟩
        rwa [← hsvd_d ⟨j.val, (Nat.lt_min.mp j.isLt).1⟩]
    have hpos_iff : ∀ i : Fin n, 0 < d i ↔ (i : ℕ) < 1 := by
      intro i
      simpa [hcard] using antitone_pos_iff_lt_card hanti i
    let z : Fin n := ⟨0, hn⟩
    have hz_pos : 0 < d z := (hpos_iff z).mpr (by simp [z])
    have hdz_zero : ∀ k : Fin n, k ≠ z → d k = 0 := fun k hkz ↦ by
      have hk_ge : ¬ (k : ℕ) < 1 := by
        intro hk1
        apply hkz
        ext
        simp only [z]
        omega
      exact le_antisymm (not_lt.mp (mt (hpos_iff k).mp hk_ge)) (hnn k)
    let v : Fin n → ℍ[ℝ] := fun r ↦ Q r z * (Real.sqrt (d z) : ℍ[ℝ])
    have hHv : H = vecMulVec v (star v) := by
      rw [hHd]
      refine Matrix.ext fun r c ↦ ?_
      rw [Matrix.mul_apply, Finset.sum_eq_single z]
      · rw [Matrix.mul_diagonal, conjTranspose_apply, vecMulVec_apply]
        simp only [Pi.star_apply, v, star_mul, Quaternion.star_coe]
        calc
          Q r z * (d z : ℍ[ℝ]) * star (Q c z)
            = Q r z * ((Real.sqrt (d z) * Real.sqrt (d z) : ℝ) : ℍ[ℝ]) * star (Q c z) := by
              rw [Real.mul_self_sqrt hz_pos.le]
          _ = Q r z * (Real.sqrt (d z) : ℍ[ℝ]) * ((Real.sqrt (d z) : ℍ[ℝ]) * star (Q c z)) := by
              rw [Quaternion.coe_mul]
              simp only [mul_assoc]
      · intro k _ hkz
        rw [Matrix.mul_diagonal, hdz_zero k hkz, Quaternion.coe_zero, mul_zero, zero_mul]
      · intro hz_mem
        exact (hz_mem (Finset.mem_univ z)).elim
    refine ⟨v, fun hv0 ↦ ?_, hHv⟩
    have hHz : H = 0 := by
      rw [hHv, hv0]
      exact Matrix.ext fun _ _ ↦ by simp [vecMulVec_apply]
    rw [hHz, quatRank_zero] at hr
    omega
  · rintro ⟨v, hv, rfl⟩
    refine ⟨posSemidef_vecMulVec_star v, ?_⟩
    have hfac :
        vecMulVec v (star v) = replicateCol (Fin 1) v * (replicateCol (Fin 1) v)ᴴ := by
      refine Matrix.ext fun r c ↦ ?_
      simp [Matrix.mul_apply, vecMulVec_apply]
    have hle : (vecMulVec v (star v)).quatRank ≤ 1 := quatRank_le_of_eq_mul _ _ hfac
    have hne : vecMulVec v (star v) ≠ 0 := by
      obtain ⟨i, hvi⟩ := Function.ne_iff.mp hv
      intro h0
      have hii := congr_fun₂ h0 i i
      rw [vecMulVec_apply, Pi.star_apply, Matrix.zero_apply, mul_star_self_eq_zero] at hii
      exact hvi (by simpa using hii)
    have hne0 : (vecMulVec v (star v)).quatRank ≠ 0 :=
      mt quatRank_eq_zero_iff.mp hne
    omega

/-- **Unit-entry gauge normalization for rank-one PSD quaternionic matrices**: if
`H : Matrix (Fin n) (Fin n) ℍ[ℝ]` is positive semidefinite of quaternionic rank `1` and satisfies
`H i₀ i₀ = 1`, there exists `v : Fin n → ℍ[ℝ]` with `v i₀ = 1` and `H = vecMulVec v (star v)`. -/
theorem exists_vecMulVec_apply_eq_one_of_posSemidef_quatRank_eq_one {n : ℕ}
    {H : Matrix (Fin n) (Fin n) ℍ[ℝ]} (hH : H.PosSemidef) (hr : H.quatRank = 1)
    {i₀ : Fin n} (h0 : H i₀ i₀ = 1) :
    ∃ v : Fin n → ℍ[ℝ], v i₀ = 1 ∧ H = vecMulVec v (star v) := by
  obtain ⟨w, _, hHw⟩ := posSemidef_and_quatRank_eq_one_iff.mp ⟨hH, hr⟩
  have hw_mul : w i₀ * star (w i₀) = 1 := by
    simpa [hHw, vecMulVec_apply] using h0
  have hstar_mul : star (w i₀) * w i₀ = 1 := by
    rwa [Quaternion.star_mul_self, ← Quaternion.self_mul_star]
  refine ⟨fun k ↦ w k * star (w i₀), hw_mul, ?_⟩
  rw [hHw]
  refine Matrix.ext fun r c ↦ ?_
  rw [vecMulVec_apply, vecMulVec_apply]
  simp only [Pi.star_apply, star_mul, star_star]
  calc
    w r * star (w c) = w r * (star (w i₀) * w i₀) * star (w c) := by rw [hstar_mul, mul_one]
    _ = w r * star (w i₀) * (w i₀ * star (w c)) := by simp only [mul_assoc]

end Factorizations

/-! ### 5. Concrete `Fin 2` witnesses -/

section Witnesses

/-- Concrete non-real rank-one positive semidefinite witness on `Fin 2`: the matrix
`[[1, i], [-i, 1]]` is positive semidefinite of quaternionic rank `1` and has nonzero imaginary
off-diagonal entries. -/
theorem exists_posSemidef_quatRank_eq_one_im_ne_zero_fin_two :
    ∃ H : Matrix (Fin 2) (Fin 2) ℍ[ℝ],
      H.PosSemidef ∧ H.quatRank = 1 ∧ ∃ r c, (H r c).im ≠ 0 := by
  let iQ : ℍ[ℝ] := ⟨0, 1, 0, 0⟩
  let H : Matrix (Fin 2) (Fin 2) ℍ[ℝ] := Matrix.of fun r c ↦
    if r = c then 1 else if r = 0 then iQ else -iQ
  let v : Fin 2 → ℍ[ℝ] := fun k ↦ if k = 0 then 1 else -iQ
  have hv_ne : v ≠ 0 := fun h0 ↦ by
    have h00 := congr_fun h0 0
    simp [v] at h00
  have hHv : H = vecMulVec v (star v) := by
    refine Matrix.ext fun r c ↦ ?_
    fin_cases r <;> fin_cases c <;> ext <;> simp [H, v, iQ, vecMulVec_apply]
  obtain ⟨hpsd, hrk⟩ := posSemidef_and_quatRank_eq_one_iff.mpr ⟨v, hv_ne, hHv⟩
  refine ⟨H, hpsd, hrk, 0, 1, ?_⟩
  intro him
  have h1 := congrArg QuaternionAlgebra.imI him
  simp [H, iQ] at h1

/-- Concrete indefinite Hermitian witness on `Fin 2`: the Hermitian matrix `[[1, 2i], [-2i, 1]]`
has unit positive diagonal and nonzero imaginary off-diagonal entries yet is not positive
semidefinite. -/
theorem exists_isHermitian_not_posSemidef_fin_two :
    ∃ H : Matrix (Fin 2) (Fin 2) ℍ[ℝ],
      H.IsHermitian ∧ (∀ i, H i i = 1) ∧ (∃ r c, (H r c).im ≠ 0) ∧ ¬ H.PosSemidef := by
  let H : Matrix (Fin 2) (Fin 2) ℍ[ℝ] := Matrix.of fun r c ↦
    if r = c then 1 else if r = 0 then ⟨0, 2, 0, 0⟩ else ⟨0, -2, 0, 0⟩
  have hH : H.IsHermitian := by
    refine Matrix.ext fun r c ↦ ?_
    fin_cases r <;> fin_cases c <;> ext <;> simp [H, conjTranspose_apply]
  have hdiag : ∀ i : Fin 2, H i i = 1 := fun i ↦ by simp [H]
  have him : ∃ r c : Fin 2, (H r c).im ≠ 0 := ⟨0, 1, fun h0 ↦ by
    have h2 := congrArg QuaternionAlgebra.imI h0
    simp [H] at h2⟩
  refine ⟨H, hH, hdiag, him, fun hpsd ↦ ?_⟩
  let x : Fin 2 → ℍ[ℝ] := fun k ↦ if k = 0 then 1 else ⟨0, 1, 0, 0⟩
  have hx := hH.posSemidef_iff_re_dotProduct_mulVec_nonneg.mp hpsd x
  have hval : (star x ⬝ᵥ (H *ᵥ x)).re = -2 := by
    simp [x, H, dotProduct, mulVec, Fin.sum_univ_two]
    norm_num
  linarith

/-- Concrete sharpness witness on `Fin 2`: the real skew-symmetric matrix `[[0, 1], [-1, 0]]`
embedded into `ℍ[ℝ]` has purely real entries, satisfies `Sᵀ = -S` and
`0 ≤ x ⬝ᵥ (S.map QuaternionAlgebra.re *ᵥ x)` for all `x : Fin 2 → ℝ`, yet is not positive
semidefinite over `ℍ[ℝ]`. -/
theorem exists_real_quadForm_nonneg_not_posSemidef_fin_two :
    ∃ S : Matrix (Fin 2) (Fin 2) ℍ[ℝ],
      (∀ i j, (S i j).im = 0) ∧ Sᵀ = -S ∧
        (∀ x : Fin 2 → ℝ, 0 ≤ x ⬝ᵥ (S.map QuaternionAlgebra.re *ᵥ x)) ∧ ¬ S.PosSemidef := by
  let S : Matrix (Fin 2) (Fin 2) ℍ[ℝ] := Matrix.of fun r c ↦
    if r = c then 0 else if r = 0 then 1 else -1
  have hreal : ∀ i j : Fin 2, (S i j).im = 0 := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> ext <;> simp [S]
  have hskew : Sᵀ = -S := Matrix.ext fun i j ↦ by
    fin_cases i <;> fin_cases j <;> ext <;> simp [S]
  refine ⟨S, hreal, hskew, fun x ↦ ?_, fun hpsd ↦ ?_⟩
  · have hzero : x ⬝ᵥ (S.map QuaternionAlgebra.re *ᵥ x) = 0 := by
      simp [S, dotProduct, mulVec, Fin.sum_univ_two]
      ring
    linarith
  · have h10 := congrArg QuaternionAlgebra.re (congr_fun₂ hpsd.isHermitian 1 0)
    simp [S, conjTranspose_apply] at h10
    linarith

end Witnesses

end Matrix

end
