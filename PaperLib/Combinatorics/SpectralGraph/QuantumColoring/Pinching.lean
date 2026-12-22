module

public import PaperLib.Analysis.Matrix.HermitianSpectralCount

/-!
# Matrix Pinching and Elphick–Wocjan Unitary Averaging

This module develops matrix pinching and the Elphick–Wocjan unitary averaging calculus on top of
`PaperLib.Analysis.Matrix.HermitianSpectralCount`:

1. **Matrix pinching (`Matrix.pinching`, `Matrix.pinchingLinearMap`)**: linearity, preservation of
   `1` by a complete family of idempotents, left/right absorption under pairwise orthogonality,
   commutation with fixed points (`Matrix.commute_of_pinching_eq_self`), and Hermiticity.
2. **Elphick–Wocjan Fourier unitary averaging (`Matrix.elphickWocjanUnitary`)**: the unitary
   `U := ∑ s : Fin c, exp(2πi s / c) • P s`, its spectral powers `U ^ k`, the averaging identity
   `c • pinching P X = ∑ k, (U ^ k) * X * (U ^ k)ᴴ`, and the zero-pinching equivalence
   `pinching P X = 0 ↔ -X = ∑ k ∈ Finset.univ.erase 0, (U ^ k) * X * (U ^ k)ᴴ`.

## Main declarations

- `Matrix.pinching`, `Matrix.pinching_def`, `Matrix.pinching_zero`, `Matrix.pinching_add`,
  `Matrix.pinching_sum`, `Matrix.pinching_neg`, `Matrix.pinching_sub`, `Matrix.pinching_smul`,
  `Matrix.pinchingLinearMap`, `Matrix.pinchingLinearMap_apply`, `Matrix.pinching_one`,
  `Matrix.mul_pinching_of_pairwise`, `Matrix.pinching_mul_of_pairwise`,
  `Matrix.commute_of_pinching_eq_self_of_pairwise`, `Matrix.commute_of_pinching_eq_self`,
  `Matrix.pinching_conjTranspose`, `Matrix.IsHermitian.pinching`.
- `Matrix.elphickWocjanUnitary`, `Matrix.elphickWocjanUnitary_def`,
  `Matrix.elphickWocjanUnitary_apply`, `Matrix.elphickWocjanUnitary_mul_conjTranspose`,
  `Matrix.elphickWocjanUnitary_conjTranspose_mul`, `Matrix.elphickWocjanUnitary_pow_eq`,
  `Matrix.smul_pinching_eq_sum_elphickWocjanUnitary`,
  `Matrix.pinching_eq_zero_iff_neg_eq_sum_unitary`.

## References

* Aida Abiad, Benjamin Jany, *Eigenvalue bounds for the quantum chromatic number of graph
  powers*, arXiv:2503.02367 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Finset Matrix

namespace Matrix

section Pinching

variable {R n ι : Type*}

/-- The matrix pinching operator `X ↦ ∑ s, P s * X * P s` induced by a finite family of square
matrices `P : ι → Matrix n n R`. -/
def pinching [Semiring R] [Fintype n] [Fintype ι] (P : ι → Matrix n n R)
    (X : Matrix n n R) : Matrix n n R :=
  ∑ s : ι, P s * X * P s

/-- Definitional unfolding of `Matrix.pinching`. -/
theorem pinching_def [Semiring R] [Fintype n] [Fintype ι] (P : ι → Matrix n n R)
    (X : Matrix n n R) : pinching P X = ∑ s : ι, P s * X * P s :=
  rfl

/-- Pinching the zero matrix yields `0`. -/
@[simp]
theorem pinching_zero [Semiring R] [Fintype n] [Fintype ι] (P : ι → Matrix n n R) :
    pinching P 0 = 0 := by
  simp [pinching_def]

/-- Matrix pinching is additive in its matrix argument. -/
theorem pinching_add [Semiring R] [Fintype n] [Fintype ι] (P : ι → Matrix n n R)
    (X Y : Matrix n n R) : pinching P (X + Y) = pinching P X + pinching P Y := by
  simp only [pinching_def, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]

/-- Matrix pinching preserves finite sums. -/
theorem pinching_sum [Semiring R] [Fintype n] [Fintype ι] {κ : Type*} (P : ι → Matrix n n R)
    (s : Finset κ) (f : κ → Matrix n n R) :
    pinching P (∑ j ∈ s, f j) = ∑ j ∈ s, pinching P (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, pinching_add, ih, Finset.sum_insert ha]

/-- Matrix pinching respects negation over a ring. -/
@[simp]
theorem pinching_neg [Ring R] [Fintype n] [Fintype ι] (P : ι → Matrix n n R)
    (X : Matrix n n R) : pinching P (-X) = -pinching P X := by
  simp only [pinching_def, Matrix.mul_neg, Matrix.neg_mul, Finset.sum_neg_distrib]

/-- Matrix pinching respects subtraction over a ring. -/
theorem pinching_sub [Ring R] [Fintype n] [Fintype ι] (P : ι → Matrix n n R)
    (X Y : Matrix n n R) : pinching P (X - Y) = pinching P X - pinching P Y := by
  simp only [pinching_def, Matrix.mul_sub, Matrix.sub_mul, Finset.sum_sub_distrib]

/-- Matrix pinching is homogeneous under scalar multiplication over a commutative semiring. -/
theorem pinching_smul [CommSemiring R] [Fintype n] [Fintype ι] (P : ι → Matrix n n R)
    (r : R) (X : Matrix n n R) : pinching P (r • X) = r • pinching P X := by
  simp only [pinching_def, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]

/-- The pinching operator `Matrix.pinching P` bundled as an `R`-linear endomorphism of
`Matrix n n R`. -/
def pinchingLinearMap [CommSemiring R] [Fintype n] [Fintype ι] (P : ι → Matrix n n R) :
    Matrix n n R →ₗ[R] Matrix n n R where
  toFun := pinching P
  map_add' := pinching_add P
  map_smul' := pinching_smul P

/-- Pointwise evaluation of `Matrix.pinchingLinearMap`. -/
@[simp, grind =]
theorem pinchingLinearMap_apply [CommSemiring R] [Fintype n] [Fintype ι]
    (P : ι → Matrix n n R) (X : Matrix n n R) : pinchingLinearMap P X = pinching P X :=
  rfl

/-- Pinching the identity matrix `1` by a family of idempotent matrices summing to `1` yields
`1`. -/
theorem pinching_one [Semiring R] [Fintype n] [DecidableEq n] [Fintype ι]
    {P : ι → Matrix n n R} (hP : ∀ s, IsIdempotentElem (P s)) (hsum : ∑ s : ι, P s = 1) :
    pinching P 1 = 1 := by
  rw [pinching_def]
  calc ∑ s : ι, P s * 1 * P s = ∑ s : ι, P s * P s := by simp
    _ = ∑ s : ι, P s := Finset.sum_congr rfl fun s _ ↦ (hP s).eq
    _ = 1 := hsum

/-- Left multiplication by `P t` absorbs pinching when the family is idempotent and pairwise
orthogonal (`P s * P t = 0` for `s ≠ t`). -/
theorem mul_pinching_of_pairwise [Semiring R] [Fintype n] [Fintype ι]
    {P : ι → Matrix n n R} (hP : ∀ s, IsIdempotentElem (P s))
    (hpair : ∀ s t, s ≠ t → P s * P t = 0) (t : ι) (X : Matrix n n R) :
    P t * pinching P X = P t * X * P t := by
  rw [pinching_def, Finset.mul_sum, Finset.sum_eq_single t]
  · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, (hP t).eq]
  · intro s _ hst
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hpair t s hst.symm, Matrix.zero_mul,
      Matrix.zero_mul]
  · exact fun ht ↦ False.elim (ht (Finset.mem_univ t))

/-- Right multiplication by `P t` absorbs pinching when the family is idempotent and pairwise
orthogonal (`P s * P t = 0` for `s ≠ t`). -/
theorem pinching_mul_of_pairwise [Semiring R] [Fintype n] [Fintype ι]
    {P : ι → Matrix n n R} (hP : ∀ s, IsIdempotentElem (P s))
    (hpair : ∀ s t, s ≠ t → P s * P t = 0) (t : ι) (X : Matrix n n R) :
    pinching P X * P t = P t * X * P t := by
  rw [pinching_def, Finset.sum_mul, Finset.sum_eq_single t]
  · rw [Matrix.mul_assoc, (hP t).eq]
  · intro s _ hst
    rw [Matrix.mul_assoc, hpair s t hst, Matrix.mul_zero]
  · exact fun ht ↦ False.elim (ht (Finset.mem_univ t))

/-- Every fixed point `pinching P D = D` of an idempotent pairwise orthogonal pinching commutes with
every `P t`. -/
theorem commute_of_pinching_eq_self_of_pairwise [Semiring R] [Fintype n] [Fintype ι]
    {P : ι → Matrix n n R} (hP : ∀ s, IsIdempotentElem (P s))
    (hpair : ∀ s t, s ≠ t → P s * P t = 0) {D : Matrix n n R} (hD : pinching P D = D) (t : ι) :
    Commute (P t) D := by
  rw [Commute, SemiconjBy, ← hD, mul_pinching_of_pairwise hP hpair,
    pinching_mul_of_pairwise hP hpair]

/-- Over an `RCLike` scalar field `𝕜`, if `P` is a family of orthogonal projections summing to
`1` and `pinching P D = D`, then every `P t` commutes with `D`. -/
theorem commute_of_pinching_eq_self {𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    [Fintype ι] {P : ι → Matrix n n 𝕜} (hP : ∀ s, IsStarProjection (P s))
    (hsum : ∑ s : ι, P s = 1) {D : Matrix n n 𝕜} (hD : pinching P D = D) (t : ι) :
    Commute (P t) D :=
  commute_of_pinching_eq_self_of_pairwise (fun s ↦ (hP s).isIdempotentElem)
    (fun _ _ hst ↦ mul_eq_zero_of_sum_isStarProjection_eq_one hP hsum hst) hD t

/-- Conjugate-transposing a pinching by star projections commutes with the pinching. -/
theorem pinching_conjTranspose [Semiring R] [StarRing R] [Fintype n] [Fintype ι]
    {P : ι → Matrix n n R} (hP : ∀ s, IsStarProjection (P s)) (X : Matrix n n R) :
    (pinching P X)ᴴ = pinching P Xᴴ := by
  rw [pinching_def, pinching_def, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, (hP s).isHermitian.eq, Matrix.mul_assoc]

/-- Pinching a Hermitian matrix by star projections yields a Hermitian matrix. -/
theorem IsHermitian.pinching [Semiring R] [StarRing R] [Fintype n] [Fintype ι]
    {P : ι → Matrix n n R} (hP : ∀ s, IsStarProjection (P s)) {X : Matrix n n R}
    (hX : X.IsHermitian) : (pinching P X).IsHermitian := by
  rw [Matrix.IsHermitian, pinching_conjTranspose hP, hX.eq]

end Pinching

section ElphickWocjan

variable {n : Type*}

/-- The **Elphick–Wocjan Fourier unitary** associated to a complete family of orthogonal
projections `P : Fin c → Matrix n n ℂ`: `U := ∑ s : Fin c, exp(2πi s / c) • P s`. -/
noncomputable def elphickWocjanUnitary {c : ℕ} (P : Fin c → Matrix n n ℂ) : Matrix n n ℂ :=
  ∑ s : Fin c, Complex.exp (2 * Real.pi * Complex.I * (s.val : ℂ) / (c : ℂ)) • P s

/-- Definitional unfolding of `Matrix.elphickWocjanUnitary`. -/
theorem elphickWocjanUnitary_def {c : ℕ} (P : Fin c → Matrix n n ℂ) :
    elphickWocjanUnitary P =
      ∑ s : Fin c, Complex.exp (2 * Real.pi * Complex.I * (s.val : ℂ) / (c : ℂ)) • P s :=
  rfl

/-- Entrywise evaluation of `Matrix.elphickWocjanUnitary`. -/
@[simp, grind =]
theorem elphickWocjanUnitary_apply {c : ℕ} (P : Fin c → Matrix n n ℂ) (i j : n) :
    elphickWocjanUnitary P i j =
      ∑ s : Fin c, Complex.exp (2 * Real.pi * Complex.I * (s.val : ℂ) / (c : ℂ)) * P s i j := by
  simp [elphickWocjanUnitary_def, Matrix.sum_apply]

variable [Fintype n]

private lemma conj_exp_two_pi_mul_I_div (c : ℕ) (m : ℕ) :
    starRingEnd ℂ (Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (c : ℂ))) =
      Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) / (c : ℂ))) := by
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_natCast]
  ring

private lemma elphickWocjanUnitary_conjTranspose {c : ℕ} {P : Fin c → Matrix n n ℂ}
    (hP : ∀ s, IsStarProjection (P s)) :
    (elphickWocjanUnitary P)ᴴ =
      ∑ s : Fin c, Complex.exp (-(2 * Real.pi * Complex.I * (s.val : ℂ) / (c : ℂ))) • P s := by
  rw [elphickWocjanUnitary_def, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Matrix.conjTranspose_smul, Complex.star_def, conj_exp_two_pi_mul_I_div,
    (hP s).isHermitian.eq]

private lemma sum_smul_mul_sum_smul_of_isStarProjection [DecidableEq n] {ι : Type*} [Fintype ι]
    {P : ι → Matrix n n ℂ} (hP : ∀ s, IsStarProjection (P s)) (hsum : ∑ s, P s = 1)
    (a b : ι → ℂ) :
    (∑ s : ι, a s • P s) * (∑ t : ι, b t • P t) = ∑ s : ι, (a s * b s) • P s := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finset.mul_sum, Finset.sum_eq_single s]
  · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, (hP s).isIdempotentElem.eq]
  · intro t _ hts
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      mul_eq_zero_of_sum_isStarProjection_eq_one hP hsum hts.symm, smul_zero]
  · exact fun hs ↦ False.elim (hs (Finset.mem_univ s))

/-- Right unitarity of `Matrix.elphickWocjanUnitary`: `U * Uᴴ = 1`. -/
theorem elphickWocjanUnitary_mul_conjTranspose [DecidableEq n] {c : ℕ}
    {P : Fin c → Matrix n n ℂ} (hP : ∀ s, IsStarProjection (P s)) (hsum : ∑ s, P s = 1) :
    elphickWocjanUnitary P * (elphickWocjanUnitary P)ᴴ = 1 := by
  rw [elphickWocjanUnitary_conjTranspose hP, elphickWocjanUnitary_def,
    sum_smul_mul_sum_smul_of_isStarProjection hP hsum]
  simpa [← Complex.exp_add] using hsum

/-- Left unitarity of `Matrix.elphickWocjanUnitary`: `Uᴴ * U = 1`. -/
theorem elphickWocjanUnitary_conjTranspose_mul [DecidableEq n] {c : ℕ}
    {P : Fin c → Matrix n n ℂ} (hP : ∀ s, IsStarProjection (P s)) (hsum : ∑ s, P s = 1) :
    (elphickWocjanUnitary P)ᴴ * elphickWocjanUnitary P = 1 := by
  rw [elphickWocjanUnitary_conjTranspose hP, elphickWocjanUnitary_def,
    sum_smul_mul_sum_smul_of_isStarProjection hP hsum]
  simpa [← Complex.exp_add] using hsum

/-- Explicit spectral expansion for powers of `Matrix.elphickWocjanUnitary`. -/
theorem elphickWocjanUnitary_pow_eq [DecidableEq n] {c : ℕ} {P : Fin c → Matrix n n ℂ}
    (hP : ∀ s, IsStarProjection (P s)) (hsum : ∑ s, P s = 1) (k : ℕ) :
    elphickWocjanUnitary P ^ k =
      ∑ s : Fin c,
        Complex.exp (2 * Real.pi * Complex.I * ((k * s.val : ℕ) : ℂ) / (c : ℂ)) • P s := by
  induction k with
  | zero => simpa [pow_zero] using hsum.symm
  | succ k ih =>
    rw [pow_succ, ih, elphickWocjanUnitary_def, sum_smul_mul_sum_smul_of_isStarProjection hP hsum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [← Complex.exp_add]
    congr 2
    push_cast
    ring

private lemma sum_exp_diff_eq_zero_of_ne {c : ℕ} (hc : 0 < c) {s t : Fin c} (hst : s ≠ t) :
    (∑ k : Fin c,
      (Complex.exp (2 * Real.pi * Complex.I * ((s.val : ℂ) - (t.val : ℂ)) / (c : ℂ))) ^ k.val) =
      0 := by
  let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((s.val : ℂ) - (t.val : ℂ)) / (c : ℂ))
  have hc0 : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
  have hω_ne : ω ≠ 1 := by
    intro h1
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp h1
    have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    have hdiv : ((s.val : ℂ) - (t.val : ℂ)) / (c : ℂ) = (m : ℂ) := by
      have hmul := congrArg (· / (2 * (Real.pi : ℂ) * Complex.I)) hm
      have hL : (2 * (Real.pi : ℂ) * Complex.I * ((s.val : ℂ) - (t.val : ℂ)) / (c : ℂ)) /
          (2 * (Real.pi : ℂ) * Complex.I) = ((s.val : ℂ) - (t.val : ℂ)) / (c : ℂ) := by
        field_simp [h2piI]
      have hR : ((m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) /
          (2 * (Real.pi : ℂ) * Complex.I) = (m : ℂ) := by
        field_simp [h2piI]
      exact hL.symm.trans (hmul.trans hR)
    have hcast : (((s.val : ℤ) - (t.val : ℤ) : ℤ) : ℂ) = (((m * (c : ℤ)) : ℤ) : ℂ) := by
      push_cast
      have hmul := congrArg (· * (c : ℂ)) hdiv
      simpa [div_mul_cancel₀ _ hc0] using hmul
    have hint : (s.val : ℤ) - (t.val : ℤ) = m * (c : ℤ) := Int.cast_injective hcast
    have hs_lt : (s.val : ℤ) < (c : ℤ) := by exact_mod_cast s.isLt
    have ht_lt : (t.val : ℤ) < (c : ℤ) := by exact_mod_cast t.isLt
    have hm_zero : m = 0 := by nlinarith [hs_lt, ht_lt, s.isLt, t.isLt]
    rw [hm_zero, zero_mul] at hint
    exact hst (Fin.ext (by omega))
  have hω_pow : ω ^ c = 1 := by
    dsimp [ω]
    rw [← Complex.exp_natCast_mul]
    have hexp : (c : ℂ) * (2 * Real.pi * Complex.I * ((s.val : ℂ) - (t.val : ℂ)) / (c : ℂ)) =
        (((s.val : ℤ) - (t.val : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast
      field_simp [hc0]
    rw [hexp, Complex.exp_int_mul_two_pi_mul_I]
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ ω ^ k), geom_sum_eq hω_ne, hω_pow, sub_self,
    zero_div]

/-- **Elphick–Wocjan unitary averaging identity**: for any complete family of orthogonal projections
`P : Fin c → Matrix n n ℂ` and any matrix `X`,
`c • pinching P X = ∑ k : Fin c, (U ^ k) * X * (U ^ k)ᴴ` where `U = elphickWocjanUnitary P`. -/
theorem smul_pinching_eq_sum_elphickWocjanUnitary [DecidableEq n] {c : ℕ}
    {P : Fin c → Matrix n n ℂ} (hP : ∀ s, IsStarProjection (P s)) (hsum : ∑ s, P s = 1)
    (X : Matrix n n ℂ) :
    (c : ℂ) • pinching P X =
      ∑ k : Fin c, (elphickWocjanUnitary P ^ k.val) * X * (elphickWocjanUnitary P ^ k.val)ᴴ := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · simp [pinching_def]
  have hpow : ∀ k : ℕ, (elphickWocjanUnitary P ^ k)ᴴ =
      ∑ t : Fin c,
        Complex.exp (-(2 * Real.pi * Complex.I * ((k * t.val : ℕ) : ℂ) / (c : ℂ))) • P t := by
    intro k
    rw [elphickWocjanUnitary_pow_eq hP hsum k, Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Matrix.conjTranspose_smul, Complex.star_def, conj_exp_two_pi_mul_I_div,
      (hP t).isHermitian.eq]
  have hexpand : ∀ k : Fin c,
      (elphickWocjanUnitary P ^ k.val) * X * (elphickWocjanUnitary P ^ k.val)ᴴ =
        ∑ s : Fin c, ∑ t : Fin c,
          (Complex.exp (2 * Real.pi * Complex.I * ((s.val : ℂ) - (t.val : ℂ)) / (c : ℂ)) ^ k.val) •
            (P s * X * P t) := by
    intro k
    rw [hpow k.val, elphickWocjanUnitary_pow_eq hP hsum k.val, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
      ← Complex.exp_natCast_mul, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have hsum_eq : (∑ k : Fin c,
      (elphickWocjanUnitary P ^ k.val) * X * (elphickWocjanUnitary P ^ k.val)ᴴ) =
      ∑ s : Fin c, ∑ t : Fin c,
        (∑ k : Fin c,
          Complex.exp (2 * Real.pi * Complex.I * ((s.val : ℂ) - (t.val : ℂ)) / (c : ℂ)) ^ k.val) •
            (P s * X * P t) := by
    calc (∑ k : Fin c, (elphickWocjanUnitary P ^ k.val) * X * (elphickWocjanUnitary P ^ k.val)ᴴ)
        = ∑ k : Fin c, ∑ s : Fin c, ∑ t : Fin c,
            (Complex.exp (2 * Real.pi * Complex.I * ((s.val : ℂ) -
                (t.val : ℂ)) / (c : ℂ)) ^ k.val) •
              (P s * X * P t) := Finset.sum_congr rfl fun k _ ↦ hexpand k
      _ = ∑ s : Fin c, ∑ k : Fin c, ∑ t : Fin c,
            (Complex.exp (2 * Real.pi * Complex.I * ((s.val : ℂ) -
                (t.val : ℂ)) / (c : ℂ)) ^ k.val) •
              (P s * X * P t) := Finset.sum_comm
      _ = ∑ s : Fin c, ∑ t : Fin c,
            (∑ k : Fin c,
              Complex.exp (2 * Real.pi * Complex.I * ((s.val : ℂ) -
                  (t.val : ℂ)) / (c : ℂ)) ^ k.val) •
                (P s * X * P t) := by
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          rw [Finset.sum_smul]
  rw [hsum_eq, pinching_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finset.sum_eq_single s]
  · simp [sub_self, Complex.exp_zero, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  · intro t _ hts
    rw [sum_exp_diff_eq_zero_of_ne hc hts.symm, zero_smul]
  · exact fun hs ↦ False.elim (hs (Finset.mem_univ s))

/-- **Elphick–Wocjan zero-pinching criterion**: for `c ≥ 1` (`[NeZero c]`), `pinching P X = 0`
if and only if `-X = ∑ k ∈ Finset.univ.erase 0, (U ^ k.1) * X * (U ^ k.1)ᴴ` where
`U = elphickWocjanUnitary P`. -/
theorem pinching_eq_zero_iff_neg_eq_sum_unitary [DecidableEq n] {c : ℕ} [NeZero c]
    {P : Fin c → Matrix n n ℂ} (hP : ∀ s, IsStarProjection (P s)) (hsum : ∑ s, P s = 1)
    (X : Matrix n n ℂ) :
    pinching P X = 0 ↔
      -X = ∑ k ∈ (Finset.univ : Finset (Fin c)).erase 0,
        (elphickWocjanUnitary P ^ k.val) * X * (elphickWocjanUnitary P ^ k.val)ᴴ := by
  have hc0 : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne c)
  have hsmul : pinching P X = 0 ↔ (c : ℂ) • pinching P X = 0 :=
    ⟨fun h ↦ by rw [h, smul_zero], fun h ↦ (smul_eq_zero.mp h).resolve_left hc0⟩
  rw [hsmul, smul_pinching_eq_sum_elphickWocjanUnitary hP hsum,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin c))]
  have h0 : (elphickWocjanUnitary P ^ (0 : Fin c).val) * X *
      (elphickWocjanUnitary P ^ (0 : Fin c).val)ᴴ = X := by
    simp
  rw [h0]
  exact ⟨fun h ↦ eq_neg_of_add_eq_zero_right h |>.symm, fun h ↦ by rw [← h, add_neg_cancel]⟩

end ElphickWocjan

end Matrix
