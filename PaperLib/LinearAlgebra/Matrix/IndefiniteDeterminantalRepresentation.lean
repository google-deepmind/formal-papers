module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import PaperLib.LinearAlgebra.Matrix.BlockScalarShift

/-!
# Indefinite Determinantal Representations and the Jackson–Woerdeman Conjecture

Multivariable polynomial determinantal representations of the form
$$p(z_1, \ldots, z_d) = p(0) \det\left(I_N - K \left(\bigoplus_{j=1}^d z_j I_{n_j}\right)\right)$$
for $K \in \mathbb{C}^{N \times N}$ along an ordered partition $N = \sum_{j=1}^d n_j$, strict
$J$-contractions $J - K J K^* > 0$ with respect to diagonal signature matrices $J^* = J = J^{-1}$,
unconditional root-freeness on the $d$-torus $\mathbb{T}^d$, and the open bivariate
Jackson–Woerdeman conjecture.

## Main declarations

- `Matrix.IsDiagonalSignature`, `Matrix.isDiagonalSignature_def`,
  `Matrix.isDiagonalSignature_iff`: diagonal signature matrices $J$ satisfying $J_{ab} = 0$ for
  $a \neq b$, $J^* = J$, and $J^2 = I$.
- `Matrix.IsStrictJContraction`, `Matrix.isStrictJContraction_def`,
  `Matrix.isStrictJContraction_iff`: strict $J$-contractivity $(J - K J K^*).\mathrm{PosDef}$.
- `Matrix.indefDetRepDet`, `Matrix.indefDetRepDet_def`, `Matrix.HasIndefDetRep`,
  `Matrix.hasIndefDetRep_def`: normalized determinantal pencil determinant
  $\det(I_N - K \bigoplus_{j=1}^d z_j I_{n_j})$ and multivariable polynomial determinantal
  representation predicate.
- `Matrix.indefDetRepDet_ne_zero_on_torus`,
  `Matrix.eval_ne_zero_on_torus_of_hasIndefDetRep`: unconditional non-vanishing on $\mathbb{T}^d$
  when $K$ is a strict $J$-contraction for a diagonal signature matrix $J$.
- `Matrix.JacksonWoerdemanConjecture`, `Matrix.jacksonWoerdemanConjecture_def`,
  `Matrix.exists_strictJContraction_detRep_of_torus_zero_free`: canonical statement of Conjecture
  3.1 of Jackson and Woerdeman (2022) and its conditional consequence.

## References

* Gilbert J. Groenewald, Sanne ter Horst, Hugo J. Woerdeman, *Indefinite determinantal
  representations versus nonsingularities on the noncommutative d-torus*, arXiv:2411.05385
  (2024) (source licensed under CC BY 4.0).
-/

public section

open scoped ComplexConjugate ComplexOrder Matrix

namespace Matrix

/-- A square matrix `J` is a *diagonal signature matrix* if it is diagonal (`J.IsDiag`),
Hermitian (`Jᴴ = J`), and involutive (`J * J = 1`). -/
def IsDiagonalSignature {n R : Type*} [Fintype n] [DecidableEq n] [Mul R] [AddCommMonoid R]
    [One R] [Star R] (J : Matrix n n R) : Prop :=
  J.IsDiag ∧ Jᴴ = J ∧ J * J = 1

theorem isDiagonalSignature_def {n R : Type*} [Fintype n] [DecidableEq n] [Mul R]
    [AddCommMonoid R] [One R] [Star R] (J : Matrix n n R) :
    J.IsDiagonalSignature = (J.IsDiag ∧ Jᴴ = J ∧ J * J = 1) := by
  unfold IsDiagonalSignature; rfl

@[grind =]
theorem isDiagonalSignature_iff {n R : Type*} [Fintype n] [DecidableEq n] [Mul R]
    [AddCommMonoid R] [One R] [Star R] {J : Matrix n n R} :
    J.IsDiagonalSignature ↔ J.IsDiag ∧ Jᴴ = J ∧ J * J = 1 := by
  rw [isDiagonalSignature_def]

@[simp]
theorem isDiagonalSignature_one {n R : Type*} [Fintype n] [DecidableEq n] [NonAssocSemiring R]
    [StarRing R] : (1 : Matrix n n R).IsDiagonalSignature := by
  rw [isDiagonalSignature_iff]
  exact ⟨Matrix.isDiag_one, Matrix.conjTranspose_one, Matrix.mul_one 1⟩

/-- A complex square matrix `K` is a *strict `J`-contraction* if `J - K * J * Kᴴ` is positive
definite. -/
def IsStrictJContraction {n : Type*} [Fintype n] (J K : Matrix n n ℂ) : Prop :=
  (J - K * J * Kᴴ).PosDef

theorem isStrictJContraction_def {n : Type*} [Fintype n] (J K : Matrix n n ℂ) :
    IsStrictJContraction J K = (J - K * J * Kᴴ).PosDef := by
  unfold IsStrictJContraction; rfl

@[grind =]
theorem isStrictJContraction_iff {n : Type*} [Fintype n] {J K : Matrix n n ℂ} :
    IsStrictJContraction J K ↔ (J - K * J * Kᴴ).PosDef := by
  rw [isStrictJContraction_def]

@[simp]
theorem isStrictJContraction_one_iff {n : Type*} [Fintype n] [DecidableEq n] {K : Matrix n n ℂ} :
    IsStrictJContraction 1 K ↔ (1 - K * Kᴴ).PosDef := by
  rw [isStrictJContraction_iff, Matrix.mul_one]

/-- Normalized determinantal pencil determinant
$\det(I_N - K \bigoplus_{j=1}^d z_j I_{n_j})$ along an ordered block partition
`hn : N = ∑ j : Fin d, n j`. -/
noncomputable def indefDetRepDet {d N : ℕ} {n : Fin d → ℕ} (hn : N = ∑ j : Fin d, n j)
    (K : Matrix (Fin N) (Fin N) ℂ) (z : Fin d → ℂ) : ℂ :=
  (1 - K * BlockScalar.blockDiagMatrix
    ((BlockScalar.blockIndexEquiv n).trans (finCongr hn.symm))
    (fun j ↦ z j • (1 : Matrix (Fin (n j)) (Fin (n j)) ℂ))).det

theorem indefDetRepDet_def {d N : ℕ} {n : Fin d → ℕ} (hn : N = ∑ j : Fin d, n j)
    (K : Matrix (Fin N) (Fin N) ℂ) (z : Fin d → ℂ) :
    indefDetRepDet hn K z =
      (1 - K * BlockScalar.blockDiagMatrix
        ((BlockScalar.blockIndexEquiv n).trans (finCongr hn.symm))
        (fun j ↦ z j • (1 : Matrix (Fin (n j)) (Fin (n j)) ℂ))).det := by
  unfold indefDetRepDet; rfl

@[simp]
theorem indefDetRepDet_zero {d N : ℕ} {n : Fin d → ℕ} (hn : N = ∑ j : Fin d, n j)
    (K : Matrix (Fin N) (Fin N) ℂ) :
    indefDetRepDet hn K 0 = 1 := by
  rw [indefDetRepDet_def]
  let e : (Σ j : Fin d, Fin (n j)) ≃ Fin N :=
    (BlockScalar.blockIndexEquiv n).trans (finCongr hn.symm)
  have hzero : BlockScalar.blockDiagMatrix e
      (fun j ↦ (0 : Fin d → ℂ) j • (1 : Matrix (Fin (n j)) (Fin (n j)) ℂ)) = 0 := by
    ext x y
    obtain ⟨⟨i, a⟩, rfl⟩ := e.surjective x
    obtain ⟨⟨j, b⟩, rfl⟩ := e.surjective y
    by_cases hij : i = j
    · subst hij; simp
    · simp [BlockScalar.blockDiagMatrix_apply_ne e _ hij]
  rw [hzero, Matrix.mul_zero, sub_zero, Matrix.det_one]

/-- A multivariable complex polynomial `p` has a *determinantal representation* generated by
`K : Matrix (Fin N) (Fin N) ℂ` along `hn : N = ∑ j : Fin d, n j` if
$p(z) = p(0) \det(I_N - K \bigoplus_{j=1}^d z_j I_{n_j})$ for all $z \in \mathbb{C}^d$. -/
def HasIndefDetRep {d N : ℕ} {n : Fin d → ℕ} (hn : N = ∑ j : Fin d, n j)
    (p : MvPolynomial (Fin d) ℂ) (K : Matrix (Fin N) (Fin N) ℂ) : Prop :=
  ∀ z : Fin d → ℂ, MvPolynomial.eval z p = MvPolynomial.eval 0 p * indefDetRepDet hn K z

theorem hasIndefDetRep_def {d N : ℕ} {n : Fin d → ℕ} (hn : N = ∑ j : Fin d, n j)
    (p : MvPolynomial (Fin d) ℂ) (K : Matrix (Fin N) (Fin N) ℂ) :
    HasIndefDetRep hn p K =
      ∀ z : Fin d → ℂ, MvPolynomial.eval z p = MvPolynomial.eval 0 p * indefDetRepDet hn K z := by
  unfold HasIndefDetRep; rfl

private lemma re_dotProduct_diag_of_isDiag {n : Type*} [Fintype n] {J : Matrix n n ℂ}
    (hJ : J.IsDiag) (u : n → ℂ) :
    (star u ⬝ᵥ (J *ᵥ u)).re = ∑ i : n, (J i i).re * Complex.normSq (u i) := by
  classical
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · have hnorm : star (u i) * u i = (Complex.normSq (u i) : ℂ) := by
      rw [RCLike.star_def, mul_comm, Complex.mul_conj]
    have hmul : star (u i) * (J i i * u i) = J i i * (star (u i) * u i) := by ring
    rw [hmul, hnorm, Complex.re_mul_ofReal]
  · intro j _ hji; simp [hJ hji.symm]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

private lemma strictJContraction_re_quad_lt {n : Type*} [Fintype n] {J K : Matrix n n ℂ}
    (hK : IsStrictJContraction J K) {u : n → ℂ} (hu : u ≠ 0) :
    (star (Kᴴ *ᵥ u) ⬝ᵥ (J *ᵥ (Kᴴ *ᵥ u))).re < (star u ⬝ᵥ (J *ᵥ u)).re := by
  have hpos : 0 < (star u ⬝ᵥ ((J - K * J * Kᴴ) *ᵥ u)).re := hK.re_dotProduct_pos hu
  have hku : star u ᵥ* K = star (Kᴴ *ᵥ u) := by
    rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
  have h2 : star u ⬝ᵥ ((K * J * Kᴴ) *ᵥ u) = star (Kᴴ *ᵥ u) ⬝ᵥ (J *ᵥ (Kᴴ *ᵥ u)) := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, hku]
  have hdot : star u ⬝ᵥ ((J - K * J * Kᴴ) *ᵥ u) =
      star u ⬝ᵥ (J *ᵥ u) - star (Kᴴ *ᵥ u) ⬝ᵥ (J *ᵥ (Kᴴ *ᵥ u)) := by
    rw [Matrix.sub_mulVec, dotProduct_sub, h2]
  rw [hdot, Complex.sub_re] at hpos
  linarith

/-- If `K` is a strict `J`-contraction for a diagonal signature matrix `J`, then
$\det(I_N - K \bigoplus_{j=1}^d z_j I_{n_j}) \neq 0$ for every $z$ on the $d$-torus
$\mathbb{T}^d$. -/
theorem indefDetRepDet_ne_zero_on_torus {d N : ℕ} {n : Fin d → ℕ} (hn : N = ∑ j : Fin d, n j)
    {J K : Matrix (Fin N) (Fin N) ℂ} (hJ : J.IsDiagonalSignature)
    (hK : IsStrictJContraction J K) {z : Fin d → ℂ} (hz : ∀ j : Fin d, ‖z j‖ = 1) :
    indefDetRepDet hn K z ≠ 0 := by
  intro hdet0
  rw [indefDetRepDet_def] at hdet0
  let e : (Σ j : Fin d, Fin (n j)) ≃ Fin N :=
    (BlockScalar.blockIndexEquiv n).trans (finCongr hn.symm)
  let D : Matrix (Fin N) (Fin N) ℂ :=
    BlockScalar.blockDiagMatrix e (fun j ↦ z j • (1 : Matrix (Fin (n j)) (Fin (n j)) ℂ))
  have hD_diag : D.IsDiag := by
    intro x y hxy
    obtain ⟨⟨i, a⟩, rfl⟩ := e.surjective x
    obtain ⟨⟨j, b⟩, rfl⟩ := e.surjective y
    by_cases hij : i = j
    · subst hij
      have hab : a ≠ b := fun hab ↦ hxy (by rw [hab])
      simp [D, hab]
    · exact BlockScalar.blockDiagMatrix_apply_ne e _ hij a b
  have hD_self (x : Fin N) : D x x = z (e.symm x).1 := by
    obtain ⟨⟨i, a⟩, rfl⟩ := e.surjective x
    simp [D]
  have hdetT : (1 - K * D)ᵀ.det = 0 := by rw [Matrix.det_transpose]; exact hdet0
  obtain ⟨v, hv_ne, hv_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetT
  let u : Fin N → ℂ := star v
  have hu_ne : u ≠ 0 := fun h0 ↦ hv_ne (by simpa [u] using congrArg star h0)
  have hu_eq (x : Fin N) : u x = star (z (e.symm x).1) * (Kᴴ *ᵥ u) x := by
    have hvx : ((1 - K * D)ᵀ *ᵥ v) x = 0 := congrFun hv_ker x
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.sub_apply,
      Matrix.one_apply, Matrix.mul_apply] at hvx
    have hvx' : v x = ∑ y : Fin N, K y x * (z (e.symm x).1 * v y) := by
      have hterm (y : Fin N) :
          ((if y = x then (1 : ℂ) else 0) - ∑ k : Fin N, K y k * D k x) * v y =
            (if y = x then v x else 0) - K y x * (z (e.symm x).1 * v y) := by
        have hsum_k : ∑ k : Fin N, K y k * D k x = K y x * z (e.symm x).1 := by
          rw [Finset.sum_eq_single x]
          · rw [hD_self]
          · intro k _ hkx; rw [hD_diag hkx, mul_zero]
          · intro hx; exact False.elim (hx (Finset.mem_univ x))
        rw [hsum_k, sub_mul]
        by_cases hyx : y = x
        · subst hyx; simp [mul_assoc]
        · simp [hyx, mul_assoc]
      simp_rw [hterm] at hvx
      rw [Finset.sum_sub_distrib, Finset.sum_ite_eq'] at hvx
      simp only [Finset.mem_univ, ↓reduceIte, sub_eq_zero] at hvx
      exact hvx
    have hstar := congrArg star hvx'
    rw [star_sum] at hstar
    simp only [u, Pi.star_apply, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply] at hstar ⊢
    calc star (v x) = ∑ y : Fin N, star (K y x) * (star (z (e.symm x).1) * star (v y)) := by
          simpa only [star_mul'] using hstar
      _ = star (z (e.symm x).1) * ∑ y : Fin N, star (K y x) * star (v y) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ ↦ by ring
  have hquad_eq : (star u ⬝ᵥ (J *ᵥ u)).re = (star (Kᴴ *ᵥ u) ⬝ᵥ (J *ᵥ (Kᴴ *ᵥ u))).re := by
    rw [re_dotProduct_diag_of_isDiag hJ.1 u, re_dotProduct_diag_of_isDiag hJ.1 (Kᴴ *ᵥ u)]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hnsq : Complex.normSq (star (z (e.symm x).1)) = 1 := by
      rw [RCLike.star_def, Complex.normSq_conj, Complex.normSq_eq_norm_sq, hz (e.symm x).1, one_pow]
    rw [hu_eq x, Complex.normSq_mul, hnsq, one_mul]
  exact ne_of_lt (strictJContraction_re_quad_lt hK hu_ne) hquad_eq.symm

/-- Any polynomial `p` with `p(0) ≠ 0` admitting a strict `J`-contractive determinantal
representation for a diagonal signature matrix `J` has no zeros on the `d`-torus $\mathbb{T}^d$. -/
theorem eval_ne_zero_on_torus_of_hasIndefDetRep {d N : ℕ} {n : Fin d → ℕ}
    (hn : N = ∑ j : Fin d, n j) {p : MvPolynomial (Fin d) ℂ} (hp0 : MvPolynomial.eval 0 p ≠ 0)
    {J K : Matrix (Fin N) (Fin N) ℂ} (hp : HasIndefDetRep hn p K)
    (hJ : J.IsDiagonalSignature) (hK : IsStrictJContraction J K)
    {z : Fin d → ℂ} (hz : ∀ j : Fin d, ‖z j‖ = 1) :
    MvPolynomial.eval z p ≠ 0 := by
  rw [hp z]
  exact mul_ne_zero hp0 (indefDetRepDet_ne_zero_on_torus hn hJ hK hz)

/-- **Jackson–Woerdeman Conjecture** (Conjecture 3.1 of Jackson and Woerdeman, *Minimal
realizations and determinantal representations in the indefinite setting*, Integr. Equ. Oper.
Theory 94:18, 2022): a nonzero bivariate complex polynomial $p(z_1, z_2)$ of bidegree $(n_1, n_2)$
is zero-free on $\{(0, 0)\} \cup \mathbb{T}^2$ if and only if it admits a determinantal
representation $p(z_1, z_2) = p(0, 0) \det(I - K (z_1 I_{n_1} \oplus z_2 I_{n_2}))$ for some
diagonal signature matrix $J$ and strict $J$-contraction $K$. -/
def JacksonWoerdemanConjecture : Prop :=
  ∀ (n : Fin 2 → ℕ) (N : ℕ) (hn : N = ∑ j : Fin 2, n j) (p : MvPolynomial (Fin 2) ℂ),
    p ≠ 0 → p.degreeOf 0 = n 0 → p.degreeOf 1 = n 1 →
      ((MvPolynomial.eval 0 p ≠ 0 ∧
          ∀ z : Fin 2 → ℂ, (∀ j : Fin 2, ‖z j‖ = 1) → MvPolynomial.eval z p ≠ 0) ↔
        ∃ (J K : Matrix (Fin N) (Fin N) ℂ),
          J.IsDiagonalSignature ∧ IsStrictJContraction J K ∧ HasIndefDetRep hn p K)

theorem jacksonWoerdemanConjecture_def :
    JacksonWoerdemanConjecture =
      ∀ (n : Fin 2 → ℕ) (N : ℕ) (hn : N = ∑ j : Fin 2, n j) (p : MvPolynomial (Fin 2) ℂ),
        p ≠ 0 → p.degreeOf 0 = n 0 → p.degreeOf 1 = n 1 →
          ((MvPolynomial.eval 0 p ≠ 0 ∧
              ∀ z : Fin 2 → ℂ, (∀ j : Fin 2, ‖z j‖ = 1) → MvPolynomial.eval z p ≠ 0) ↔
            ∃ (J K : Matrix (Fin N) (Fin N) ℂ),
              J.IsDiagonalSignature ∧ IsStrictJContraction J K ∧ HasIndefDetRep hn p K) := by
  unfold JacksonWoerdemanConjecture; rfl

/-- Conditional existence of a strict `J`-contractive bivariate determinantal representation under
`Matrix.JacksonWoerdemanConjecture`. -/
theorem exists_strictJContraction_detRep_of_torus_zero_free
    (hJW : JacksonWoerdemanConjecture) {n : Fin 2 → ℕ} {N : ℕ} (hn : N = ∑ j : Fin 2, n j)
    {p : MvPolynomial (Fin 2) ℂ} (hp_ne : p ≠ 0) (hd0 : p.degreeOf 0 = n 0)
    (hd1 : p.degreeOf 1 = n 1) (hp0 : MvPolynomial.eval 0 p ≠ 0)
    (htorus : ∀ z : Fin 2 → ℂ, (∀ j : Fin 2, ‖z j‖ = 1) → MvPolynomial.eval z p ≠ 0) :
    ∃ (J K : Matrix (Fin N) (Fin N) ℂ),
      J.IsDiagonalSignature ∧ IsStrictJContraction J K ∧ HasIndefDetRep hn p K :=
  (hJW n N hn p hp_ne hd0 hd1).mp ⟨hp0, htorus⟩

end Matrix
