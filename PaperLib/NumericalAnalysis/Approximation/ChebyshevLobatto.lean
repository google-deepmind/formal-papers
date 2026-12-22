module

public import PaperLib.NumericalAnalysis.Approximation.BernsteinEllipse
public import PaperLib.NumericalAnalysis.Approximation.ChebyshevRates.LebesgueConstant
public import PaperLib.NumericalAnalysis.Approximation.Lagrange

/-!
# Chebyshev–Lobatto Discrete Orthogonality, Least Squares, and Lebesgue Constant

This module develops the discrete Chebyshev–Lobatto (Clenshaw–Curtis) orthogonality relations,
discrete Chebyshev–Vandermonde Gram matrix identities, exact nodal interpolation and weighted
least-squares polynomial projection on $[-1, 1]$, and re-exports the sharp Rivlin–Ehlich–Zeller
Chebyshev–Lobatto Lebesgue constant bounds from
`PaperLib.NumericalAnalysis.Approximation.ChebyshevRates.LebesgueConstant`.

## Main declarations

* `Polynomial.Chebyshev.chebyshevLobattoWeight`: the $(N + 1)$-point trapezoidal weights
  $w_0 = w_N = \tfrac{1}{2}$ and $w_i = 1$ for $0 < i < N$.
* `Polynomial.Chebyshev.chebyshevLobattoNormFactor`: the discrete Chebyshev–Lobatto squared norms
  $d_0 = d_N = N$ and $d_j = N / 2$ for $0 < j < N$.
* `Polynomial.Chebyshev.chebyshevLobattoVandermonde`: the $(N + 1) \times (n + 1)$ Chebyshev–Lobatto
  Vandermonde matrix $V_{i, j} = T_j(\cos(i\pi / N))$.
* `Polynomial.Chebyshev.chebyshevLobattoInterpCoeff`: discrete Chebyshev–Lobatto interpolation
  coefficients $c_j = d_j^{-1} \sum_{i=0}^N w_i T_j(x_i) y_i$.
* `Polynomial.Chebyshev.sum_chebyshevLobattoWeight_mul_eval_T`,
  `Polynomial.Chebyshev.chebyshevLobattoVandermonde_transpose_mul_diagonal_mul_self`,
  `Polynomial.Chebyshev.chebyshevLobattoVandermonde_trunc_transpose_mul_diagonal_mul_self`:
  discrete Chebyshev–Lobatto orthogonality and diagonal Gram matrix identities for $N \ge 1$.
* `Polynomial.Chebyshev.chebyshevLobattoVandermonde_mulVec_interpCoeff`,
  `Polynomial.Chebyshev.eq_chebyshevLobattoInterpCoeff_of_mulVec_eq`,
  `Polynomial.Chebyshev.weightedLS_chebyshevLobatto_sub_eq`: exact Chebyshev–Lobatto nodal
  interpolation, uniqueness, and Pythagorean weighted least-squares decomposition.
* `Polynomial.Chebyshev.lebesgueConstant_clenshawCurtisNode_zero`,
  `Polynomial.Chebyshev.lebesgueConstant_clenshawCurtisNode_le_of_pos`,
  `Polynomial.Chebyshev.lebesgueConstant_clenshawCurtisNode_le_add_one`: exact value
  $\Lambda_0^{\mathrm{CC}} = 1$ and the sharp Rivlin–Ehlich–Zeller upper bounds
  $\Lambda_n^{\mathrm{CC}} \le \frac{2}{\pi}\log n + 1$ ($n \ge 1$) and
  $\Lambda_n^{\mathrm{CC}} \le \frac{2}{\pi}\log(n + 1) + 1$ ($n \in \mathbb{N}$).

## References

* Takeru Matsuda, Yuji Nakatsukasa, *Polynomial approximation of noisy functions*,
  arXiv:2410.02317 (2024) (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix Polynomial Real

namespace Polynomial.Chebyshev

/-! ### Discrete Chebyshev–Lobatto weights, Vandermonde matrices, and coefficients -/

/-- The $(N + 1)$-point Chebyshev–Lobatto (Clenshaw–Curtis) discrete quadrature weights
$w_0 = w_N = \tfrac{1}{2}$ and $w_i = 1$ for $0 < i < N$. -/
noncomputable def chebyshevLobattoWeight (N : ℕ) (i : Fin (N + 1)) : ℝ :=
  if i = 0 ∨ i = Fin.last N then 1 / 2 else 1

/-- Definitional formula for `Polynomial.Chebyshev.chebyshevLobattoWeight`. -/
theorem chebyshevLobattoWeight_def (N : ℕ) (i : Fin (N + 1)) :
    chebyshevLobattoWeight N i = if i = 0 ∨ i = Fin.last N then 1 / 2 else 1 := by
  rfl

/-- At the zeroth node, `chebyshevLobattoWeight N 0 = 1 / 2`. -/
@[simp, grind =]
theorem chebyshevLobattoWeight_zero (N : ℕ) : chebyshevLobattoWeight N 0 = 1 / 2 := by
  simp [chebyshevLobattoWeight_def]

/-- At the final node, `chebyshevLobattoWeight N (Fin.last N) = 1 / 2`. -/
@[simp, grind =]
theorem chebyshevLobattoWeight_last (N : ℕ) : chebyshevLobattoWeight N (Fin.last N) = 1 / 2 := by
  simp [chebyshevLobattoWeight_def]

/-- At any interior node `i ≠ 0` and `i ≠ Fin.last N`, `chebyshevLobattoWeight N i = 1`. -/
theorem chebyshevLobattoWeight_of_ne {N : ℕ} {i : Fin (N + 1)} (hi0 : i ≠ 0)
    (hil : i ≠ Fin.last N) : chebyshevLobattoWeight N i = 1 := by
  simp [chebyshevLobattoWeight_def, hi0, hil]

/-- Every Chebyshev–Lobatto weight is strictly positive. -/
theorem chebyshevLobattoWeight_pos (N : ℕ) (i : Fin (N + 1)) :
    0 < chebyshevLobattoWeight N i := by
  rw [chebyshevLobattoWeight_def]
  split_ifs <;> positivity

/-- The discrete Chebyshev–Lobatto squared-norm normalization factors
$d_0 = d_N = N$ and $d_j = N / 2$ for $0 < j < N$. -/
noncomputable def chebyshevLobattoNormFactor (N : ℕ) (j : Fin (N + 1)) : ℝ :=
  if j = 0 ∨ j = Fin.last N then (N : ℝ) else (N : ℝ) / 2

/-- Definitional formula for `Polynomial.Chebyshev.chebyshevLobattoNormFactor`. -/
theorem chebyshevLobattoNormFactor_def (N : ℕ) (j : Fin (N + 1)) :
    chebyshevLobattoNormFactor N j = if j = 0 ∨ j = Fin.last N then (N : ℝ) else (N : ℝ) / 2 := by
  rfl

/-- At degree `0`, `chebyshevLobattoNormFactor N 0 = N`. -/
@[simp, grind =]
theorem chebyshevLobattoNormFactor_zero (N : ℕ) :
    chebyshevLobattoNormFactor N 0 = (N : ℝ) := by
  simp [chebyshevLobattoNormFactor_def]

/-- At top degree `Fin.last N`, `chebyshevLobattoNormFactor N (Fin.last N) = N`. -/
@[simp, grind =]
theorem chebyshevLobattoNormFactor_last (N : ℕ) :
    chebyshevLobattoNormFactor N (Fin.last N) = (N : ℝ) := by
  simp [chebyshevLobattoNormFactor_def]

/-- At any interior degree `j ≠ 0` and `j ≠ Fin.last N`,
`chebyshevLobattoNormFactor N j = N / 2`. -/
theorem chebyshevLobattoNormFactor_of_ne {N : ℕ} {j : Fin (N + 1)} (hj0 : j ≠ 0)
    (hjl : j ≠ Fin.last N) : chebyshevLobattoNormFactor N j = (N : ℝ) / 2 := by
  simp [chebyshevLobattoNormFactor_def, hj0, hjl]

/-- For `1 ≤ N`, every Chebyshev–Lobatto normalization factor is strictly positive. -/
theorem chebyshevLobattoNormFactor_pos {N : ℕ} (hN : 1 ≤ N) (j : Fin (N + 1)) :
    0 < chebyshevLobattoNormFactor N j := by
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [chebyshevLobattoNormFactor_def]
  split_ifs <;> positivity

/-- The $(N + 1) \times (n + 1)$ Chebyshev–Lobatto Vandermonde matrix with $(i, j)$-entry
$T_j(\cos(i\pi / N))$. -/
noncomputable def chebyshevLobattoVandermonde (N n : ℕ) :
    Matrix (Fin (N + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun (i : Fin (N + 1)) (j : Fin (n + 1)) ↦
    (T ℝ (j : ℕ)).eval (clenshawCurtisNode N i)

/-- Definitional matrix formula for `Polynomial.Chebyshev.chebyshevLobattoVandermonde`. -/
theorem chebyshevLobattoVandermonde_def (N n : ℕ) :
    chebyshevLobattoVandermonde N n =
      Matrix.of fun (i : Fin (N + 1)) (j : Fin (n + 1)) ↦
        (T ℝ (j : ℕ)).eval (clenshawCurtisNode N i) := by
  rfl

/-- Entrywise evaluation of `Polynomial.Chebyshev.chebyshevLobattoVandermonde`. -/
@[simp, grind =]
theorem chebyshevLobattoVandermonde_apply (N n : ℕ) (i : Fin (N + 1)) (j : Fin (n + 1)) :
    chebyshevLobattoVandermonde N n i j = (T ℝ (j : ℕ)).eval (clenshawCurtisNode N i) := by
  rfl

/-- The discrete Chebyshev–Lobatto expansion coefficients
$c_j = d_j^{-1} \sum_{i=0}^N w_i T_j(x_i) y_i$ associated with nodal values
`y : Fin (N + 1) → ℝ`. -/
noncomputable def chebyshevLobattoInterpCoeff (N : ℕ) (y : Fin (N + 1) → ℝ) :
    Fin (N + 1) → ℝ :=
  fun j ↦ (1 / chebyshevLobattoNormFactor N j) *
    ∑ i : Fin (N + 1), chebyshevLobattoWeight N i *
      (T ℝ (j : ℕ)).eval (clenshawCurtisNode N i) * y i

/-- Definitional formula for `Polynomial.Chebyshev.chebyshevLobattoInterpCoeff`. -/
theorem chebyshevLobattoInterpCoeff_def (N : ℕ) (y : Fin (N + 1) → ℝ) :
    chebyshevLobattoInterpCoeff N y =
      fun j ↦ (1 / chebyshevLobattoNormFactor N j) *
        ∑ i : Fin (N + 1), chebyshevLobattoWeight N i *
          (T ℝ (j : ℕ)).eval (clenshawCurtisNode N i) * y i := by
  rfl

/-- Coordinate evaluation of `Polynomial.Chebyshev.chebyshevLobattoInterpCoeff`. -/
@[simp, grind =]
theorem chebyshevLobattoInterpCoeff_apply (N : ℕ) (y : Fin (N + 1) → ℝ) (j : Fin (N + 1)) :
    chebyshevLobattoInterpCoeff N y j =
      (1 / chebyshevLobattoNormFactor N j) *
        ∑ i : Fin (N + 1), chebyshevLobattoWeight N i *
          (T ℝ (j : ℕ)).eval (clenshawCurtisNode N i) * y i := by
  rfl

/-! ### Discrete Chebyshev–Lobatto orthogonality and weighted least squares -/

private lemma chebyshevLobattoWeight_eq_nat (n : ℕ) (k : Fin (n + 1)) :
    chebyshevLobattoWeight n k = if k.val = 0 ∨ k.val = n then 1 / 2 else 1 := by
  rw [chebyshevLobattoWeight_def]
  have hiff : (k = 0 ∨ k = Fin.last n) ↔ (k.val = 0 ∨ k.val = n) :=
    ⟨fun h ↦ h.elim (fun h ↦ Or.inl (congrArg Fin.val h)) (fun h ↦ Or.inr (congrArg Fin.val h)),
     fun h ↦ h.elim (fun h ↦ Or.inl (Fin.ext h)) (fun h ↦ Or.inr (Fin.ext h))⟩
  by_cases h : k = 0 ∨ k = Fin.last n
  · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h hn),
      ite_eq_left_iff.mpr (fun hn ↦ absurd (hiff.mp h) hn)]
  · rw [ite_eq_right_iff.mpr (fun hy ↦ absurd hy h),
      ite_eq_right_iff.mpr (fun hy ↦ absurd (hiff.mpr hy) h)]

private noncomputable def trapCosSum (N : ℕ) (m : ℤ) : ℝ :=
  ∑ i : Fin (N + 1), chebyshevLobattoWeight N i *
    Real.cos ((m : ℝ) * (i : ℝ) * Real.pi / (N : ℝ))

private lemma two_mul_trapCosSum_eq_sum_range {N : ℕ} (hN : 1 ≤ N) (m : ℤ) :
    2 * trapCosSum N m =
      ∑ r ∈ Finset.range (2 * N), Real.cos ((m : ℝ) * (r : ℝ) * Real.pi / (N : ℝ)) := by
  have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let f : ℕ → ℝ := fun r ↦ Real.cos ((m : ℝ) * (r : ℝ) * Real.pi / (N : ℝ))
  change 2 * trapCosSum N m = ∑ r ∈ Finset.range (2 * N), f r
  have h1 : ∑ r ∈ Finset.range (2 * N), f r =
      (∑ i ∈ Finset.range N, f i) + ∑ i ∈ Finset.range N, f (N + i) := by
    rw [show 2 * N = N + N by omega, Finset.sum_range_add]
  have h2 : ∑ i ∈ Finset.range N, f (N + i) = f N + ∑ i ∈ Finset.Ico 1 N, f i := by
    rw [Finset.range_eq_Ico, ← Finset.insert_Ico_add_one_left_eq_Ico hN,
      Finset.sum_insert (by simp), Nat.zero_add, add_zero]
    refine congrArg (f N + ·) (Finset.sum_bij (fun i _ ↦ N - i)
      (fun i hi ↦ by simp only [Finset.mem_Ico] at hi ⊢; omega)
      (fun i₁ hi₁ i₂ hi₂ h ↦ by simp only [Finset.mem_Ico] at hi₁ hi₂; omega)
      (fun k hk ↦ ⟨N - k, by simp only [Finset.mem_Ico] at hk ⊢; omega,
        by simp only [Finset.mem_Ico] at hk; omega⟩)
      fun i hi ↦ ?_)
    simp only [Finset.mem_Ico] at hi; dsimp [f]
    rw [show (m : ℝ) * ((N + i : ℕ) : ℝ) * Real.pi / (N : ℝ) =
        (m : ℝ) * (2 * Real.pi) - (m : ℝ) * ((N - i : ℕ) : ℝ) * Real.pi / (N : ℝ) by
        rw [Nat.cast_add, Nat.cast_sub (by omega)]; field_simp [hNR]; ring,
      Real.cos_int_mul_two_pi_sub]
  have h3 : ∑ i ∈ Finset.range N, f i = f 0 + ∑ i ∈ Finset.Ico 1 N, f i := by
    rw [Finset.range_eq_Ico, ← Finset.insert_Ico_add_one_left_eq_Ico hN,
      Finset.sum_insert (by simp), Nat.zero_add]
  have h4 : trapCosSum N m = (1 / 2) * f 0 + (∑ i ∈ Finset.Ico 1 N, f i) + (1 / 2) * f N := by
    have hbij : trapCosSum N m = ∑ r ∈ Finset.range (N + 1),
        (if r = 0 ∨ r = N then (1 / 2 : ℝ) else 1) * f r :=
      Finset.sum_bij (fun (i : Fin (N + 1)) _ ↦ i.val)
        (fun i _ ↦ Finset.mem_range.mpr i.isLt) (fun _ _ _ _ h ↦ Fin.ext h)
        (fun r hr ↦ ⟨⟨r, Finset.mem_range.mp hr⟩, Finset.mem_univ _, rfl⟩)
        fun i _ ↦ by dsimp [f]; rw [chebyshevLobattoWeight_eq_nat]
    rw [hbij, Finset.sum_range_succ, Finset.range_eq_Ico,
      ← Finset.insert_Ico_add_one_left_eq_Ico hN, Finset.sum_insert (by simp), Nat.zero_add,
      ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr rfl) h,
      ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl rfl) h]
    congr 2
    exact Finset.sum_congr rfl fun x hx ↦ by
      simp only [Finset.mem_Ico] at hx; rw [ite_eq_right_iff.mpr (by omega), one_mul]
  rw [h1, h2, h3, h4]; ring

private lemma trapCosSum_eq_ite {N : ℕ} (hN : 1 ≤ N) (m : ℤ) :
    trapCosSum N m = if (2 * (N : ℤ)) ∣ m then (N : ℝ) else 0 := by
  have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  by_cases hm : (2 * (N : ℤ)) ∣ m
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hm h]; obtain ⟨q, rfl⟩ := hm
    have hsum : 2 * trapCosSum N (2 * (N : ℤ) * q) = 2 * (N : ℝ) := by
      rw [two_mul_trapCosSum_eq_sum_range hN]
      have hterm : ∀ r ∈ Finset.range (2 * N),
          Real.cos (((2 * (N : ℤ) * q : ℤ) : ℝ) * (r : ℝ) * Real.pi / (N : ℝ)) = 1 := fun r _ ↦ by
        rw [show (((2 * (N : ℤ) * q : ℤ) : ℝ) * (r : ℝ) * Real.pi / (N : ℝ)) =
            ((q * (r : ℤ) : ℤ) : ℝ) * (2 * Real.pi) by push_cast; field_simp [hNR],
          Real.cos_int_mul_two_pi]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      push_cast; ring
    linarith
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm]
    let θ : ℝ := (m : ℝ) * Real.pi / (N : ℝ)
    let ζ : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
    have hζ_ne : ζ ≠ 1 := by
      intro hζ1; rw [Complex.exp_eq_one_iff] at hζ1; obtain ⟨q, hq⟩ := hζ1
      have hθ_im : θ = (q : ℝ) * (2 * Real.pi) := by simpa [θ] using congrArg Complex.im hq
      have hdiv : (m : ℝ) / (N : ℝ) = 2 * (q : ℝ) :=
        mul_right_cancel₀ Real.pi_ne_zero (by dsimp [θ] at hθ_im; ring_nf at hθ_im ⊢; linarith)
      have hmR : (m : ℝ) = ((2 * (N : ℤ) * q : ℤ) : ℝ) := by
        push_cast; rw [div_eq_iff hNR] at hdiv; linarith
      exact hm ⟨q, Int.cast_injective hmR⟩
    have hζ_pow : ζ ^ (2 * N) = 1 := by
      dsimp [ζ, θ]; rw [← Complex.exp_natCast_mul]
      have hNC : ((N : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hNR
      have hang : ((2 * N : ℕ) : ℂ) * ((((m : ℝ) * Real.pi / (N : ℝ) : ℝ) : ℂ) * Complex.I) =
          (m : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; field_simp [hNC]
      rw [hang, Complex.exp_int_mul_two_pi_mul_I]
    have hgeom : ∑ r ∈ Finset.range (2 * N), ζ ^ r = 0 := by
      rw [geom_sum_eq hζ_ne (2 * N), hζ_pow, sub_self, zero_div]
    have hre : (∑ r ∈ Finset.range (2 * N), ζ ^ r).re =
        ∑ r ∈ Finset.range (2 * N), Real.cos ((m : ℝ) * (r : ℝ) * Real.pi / (N : ℝ)) := by
      rw [Complex.re_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
      dsimp [ζ, θ]; rw [← Complex.exp_natCast_mul]
      have harg : ((r : ℕ) : ℂ) * ((((m : ℝ) * Real.pi / (N : ℝ) : ℝ) : ℂ) * Complex.I) =
          (((m : ℝ) * (r : ℝ) * Real.pi / (N : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [harg, Complex.exp_ofReal_mul_I_re]
    have hsum0 : 2 * trapCosSum N m = 0 := by
      rw [two_mul_trapCosSum_eq_sum_range hN, ← hre, hgeom, Complex.zero_re]
    linarith

/-- **Discrete Chebyshev–Lobatto orthogonality**: for $N \ge 1$ and $0 \le j, k \le N$,
$$\sum_{i=0}^N w_i T_j(x_i) T_k(x_i) = \delta_{j, k}\, d_j,$$
where $w_0 = w_N = \tfrac{1}{2}$, $w_i = 1$ ($0 < i < N$), $d_0 = d_N = N$, and
$d_j = N / 2$ ($0 < j < N$). -/
theorem sum_chebyshevLobattoWeight_mul_eval_T {N : ℕ} (hN : 1 ≤ N) (j k : Fin (N + 1)) :
    ∑ i : Fin (N + 1), chebyshevLobattoWeight N i *
        (T ℝ (j : ℕ)).eval (clenshawCurtisNode N i) *
        (T ℝ (k : ℕ)).eval (clenshawCurtisNode N i) =
      if j = k then chebyshevLobattoNormFactor N j else 0 := by
  have hprod : 2 * ∑ i : Fin (N + 1), chebyshevLobattoWeight N i *
      (T ℝ (j : ℕ)).eval (clenshawCurtisNode N i) *
      (T ℝ (k : ℕ)).eval (clenshawCurtisNode N i) =
      trapCosSum N ((j : ℤ) - (k : ℤ)) + trapCosSum N ((j : ℤ) + (k : ℤ)) := by
    rw [trapCosSum, trapCosSum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [clenshawCurtisNode_eq_cos, T_real_cos, T_real_cos]
    have h2 := Real.two_mul_cos_mul_cos
      (((j : ℕ) : ℤ) * ((i : ℝ) * Real.pi / (N : ℝ)))
      (((k : ℕ) : ℤ) * ((i : ℝ) * Real.pi / (N : ℝ)))
    rw [show (((j : ℕ) : ℤ) : ℝ) * ((i : ℝ) * Real.pi / (N : ℝ)) -
          (((k : ℕ) : ℤ) : ℝ) * ((i : ℝ) * Real.pi / (N : ℝ)) =
          (((j : ℤ) - (k : ℤ) : ℤ) : ℝ) * (i : ℝ) * Real.pi / (N : ℝ) by push_cast; ring,
        show (((j : ℕ) : ℤ) : ℝ) * ((i : ℝ) * Real.pi / (N : ℝ)) +
          (((k : ℕ) : ℤ) : ℝ) * ((i : ℝ) * Real.pi / (N : ℝ)) =
          (((j : ℤ) + (k : ℤ) : ℤ) : ℝ) * (i : ℝ) * Real.pi / (N : ℝ) by push_cast; ring] at h2
    calc 2 * (chebyshevLobattoWeight N i *
            Real.cos (((j : ℕ) : ℤ) * ((i : ℝ) * Real.pi / (N : ℝ))) *
            Real.cos (((k : ℕ) : ℤ) * ((i : ℝ) * Real.pi / (N : ℝ))))
        = chebyshevLobattoWeight N i *
            (2 * Real.cos (((j : ℕ) : ℤ) * ((i : ℝ) * Real.pi / (N : ℝ))) *
              Real.cos (((k : ℕ) : ℤ) * ((i : ℝ) * Real.pi / (N : ℝ)))) := by ring
      _ = _ := by rw [h2]; ring
  rw [trapCosSum_eq_ite hN, trapCosSum_eq_ite hN] at hprod
  have hsub_div : (2 * (N : ℤ)) ∣ ((j : ℤ) - (k : ℤ)) ↔ j = k := by
    refine ⟨fun ⟨q, hq⟩ ↦ ?_, fun h ↦ by subst h; simp⟩
    have hj : (0 : ℤ) ≤ j.val ∧ (j.val : ℤ) ≤ N :=
        ⟨Int.natCast_nonneg _, Int.ofNat_le.mpr (by omega)⟩
    have hk : (0 : ℤ) ≤ k.val ∧ (k.val : ℤ) ≤ N :=
        ⟨Int.natCast_nonneg _, Int.ofNat_le.mpr (by omega)⟩
    have hq0 : q = 0 := by nlinarith
    subst hq0; ext; omega
  have hadd_div : (2 * (N : ℤ)) ∣ ((j : ℤ) + (k : ℤ)) ↔
      (j = 0 ∧ k = 0) ∨ (j = Fin.last N ∧ k = Fin.last N) := by
    refine ⟨fun ⟨q, hq⟩ ↦ ?_, fun h ↦ ?_⟩
    · have hj : (0 : ℤ) ≤ j.val ∧ (j.val : ℤ) ≤ N :=
        ⟨Int.natCast_nonneg _, Int.ofNat_le.mpr (by omega)⟩
      have hk : (0 : ℤ) ≤ k.val ∧ (k.val : ℤ) ≤ N :=
          ⟨Int.natCast_nonneg _, Int.ofNat_le.mpr (by omega)⟩
      have hq_range : q = 0 ∨ q = 1 := by
        have : 0 ≤ q := by nlinarith
        have : q ≤ 1 := by nlinarith
        omega
      rcases hq_range with rfl | rfl
      · left; constructor <;> (ext; simp only [Fin.val_zero]; omega)
      · right; constructor <;> (ext; simp only [Fin.val_last]; omega)
    · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp
      · exact ⟨1, by simp [Fin.last]; ring⟩
  by_cases hjk : j = k
  · subst hjk; simp only [↓reduceIte, sub_self, dvd_zero] at hprod ⊢
    by_cases hbd : j = 0 ∨ j = Fin.last N
    · have h2 : (2 * (N : ℤ)) ∣ ((j : ℤ) + (j : ℤ)) :=
        hadd_div.mpr (by rcases hbd with rfl | rfl <;> simp)
      rw [ite_eq_left_iff.mpr fun h ↦ absurd h2 h] at hprod
      rw [chebyshevLobattoNormFactor_def, ite_eq_left_iff.mpr fun h ↦ absurd hbd h]; linarith
    · have h2 : ¬ ((2 * (N : ℤ)) ∣ ((j : ℤ) + (j : ℤ))) := by
        rw [hadd_div]; rintro (⟨rfl, _⟩ | ⟨rfl, _⟩) <;> exact hbd (by simp)
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h h2] at hprod
      rw [chebyshevLobattoNormFactor_def, ite_eq_right_iff.mpr fun h ↦ absurd h hbd]; linarith
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd (hsub_div.mp h) hjk,
      ite_eq_right_iff.mpr fun h ↦ by
        rcases hadd_div.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact absurd rfl hjk] at hprod
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hjk]; linarith

/-- **Full-square Chebyshev–Lobatto Vandermonde Gram identity**: for $N \ge 1$,
$$V_{N, N}^{\mathsf{T}} \mathrm{diag}(w) V_{N, N} = \mathrm{diag}(d).$$ -/
theorem chebyshevLobattoVandermonde_transpose_mul_diagonal_mul_self {N : ℕ} (hN : 1 ≤ N) :
    (chebyshevLobattoVandermonde N N)ᵀ * Matrix.diagonal (chebyshevLobattoWeight N) *
        chebyshevLobattoVandermonde N N =
      Matrix.diagonal (chebyshevLobattoNormFactor N) := by
  ext j k
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply,
    chebyshevLobattoVandermonde_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]
  rw [show ∑ x : Fin (N + 1), (T ℝ (j : ℕ)).eval (clenshawCurtisNode N x) *
        chebyshevLobattoWeight N x * (T ℝ (k : ℕ)).eval (clenshawCurtisNode N x) =
      ∑ x : Fin (N + 1), chebyshevLobattoWeight N x *
        (T ℝ (j : ℕ)).eval (clenshawCurtisNode N x) *
        (T ℝ (k : ℕ)).eval (clenshawCurtisNode N x) from
      Finset.sum_congr rfl fun _ _ ↦ by ring]
  exact sum_chebyshevLobattoWeight_mul_eval_T hN j k

/-- **Rectangular truncated Chebyshev–Lobatto Vandermonde Gram identity**: for $1 \le N$ and
$n < N$,
$$V_{N, n}^{\mathsf{T}} \mathrm{diag}(w) V_{N, n}
  = \mathrm{diag}(N, N/2, \dots, N/2).$$ -/
theorem chebyshevLobattoVandermonde_trunc_transpose_mul_diagonal_mul_self
    {N n : ℕ} (hN : 1 ≤ N) (hn : n < N) :
    (chebyshevLobattoVandermonde N n)ᵀ * Matrix.diagonal (chebyshevLobattoWeight N) *
        chebyshevLobattoVandermonde N n =
      Matrix.diagonal (fun j : Fin (n + 1) ↦ if j = 0 then (N : ℝ) else (N : ℝ) / 2) := by
  ext j k
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply,
    chebyshevLobattoVandermonde_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]
  let j' : Fin (N + 1) := ⟨j.val, by omega⟩
  let k' : Fin (N + 1) := ⟨k.val, by omega⟩
  rw [show ∑ x : Fin (N + 1), (T ℝ (j : ℕ)).eval (clenshawCurtisNode N x) *
        chebyshevLobattoWeight N x * (T ℝ (k : ℕ)).eval (clenshawCurtisNode N x) =
      ∑ x : Fin (N + 1), chebyshevLobattoWeight N x *
        (T ℝ (j' : ℕ)).eval (clenshawCurtisNode N x) *
        (T ℝ (k' : ℕ)).eval (clenshawCurtisNode N x) from
      Finset.sum_congr rfl fun _ _ ↦ by dsimp [j', k']; ring,
    sum_chebyshevLobattoWeight_mul_eval_T hN j' k']
  have hj'_last : j' ≠ Fin.last N := fun h ↦ by
    have := congrArg (fun x : Fin (N + 1) ↦ x.val) h; simp [j', Fin.last] at this; omega
  have hj'_zero : j' = 0 ↔ j = 0 :=
    ⟨fun h ↦ Fin.ext (congrArg (fun x : Fin (N + 1) ↦ x.val) h), fun h ↦ by subst h; rfl⟩
  have hjk' : j' = k' ↔ j = k :=
    ⟨fun h ↦ Fin.ext (congrArg (fun x : Fin (N + 1) ↦ x.val) h), fun h ↦ by subst h; rfl⟩
  by_cases hjk : j = k
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd (hjk'.mpr hjk) h,
      ite_eq_left_iff.mpr fun h ↦ absurd hjk h, chebyshevLobattoNormFactor_def]
    by_cases hj0 : j = 0
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl (hj'_zero.mpr hj0)) h,
        ite_eq_left_iff.mpr fun h ↦ absurd hj0 h]
    · rw [ite_eq_right_iff.mpr fun h ↦
          absurd h (by rw [hj'_zero]; exact not_or.mpr ⟨hj0, hj'_last⟩),
        ite_eq_right_iff.mpr fun h ↦ absurd h hj0]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd (hjk'.mp h) hjk,
      ite_eq_right_iff.mpr fun h ↦ absurd h hjk]

private lemma diagonal_normFactor_mulVec_interpCoeff {N : ℕ} (hN : 1 ≤ N)
    (y : Fin (N + 1) → ℝ) :
    Matrix.diagonal (chebyshevLobattoNormFactor N) *ᵥ chebyshevLobattoInterpCoeff N y =
      (chebyshevLobattoVandermonde N N)ᵀ *ᵥ
        (Matrix.diagonal (chebyshevLobattoWeight N) *ᵥ y) := by
  ext j
  rw [Matrix.mulVec_diagonal, chebyshevLobattoInterpCoeff_apply, ← mul_assoc,
    mul_one_div_cancel (chebyshevLobattoNormFactor_pos hN j).ne', one_mul]
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, chebyshevLobattoVandermonde_apply,
    Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **Exact discrete Chebyshev–Lobatto nodal interpolation**: for $N \ge 1$ and any nodal vector
$y \in \mathbb{R}^{N+1}$, the discrete Chebyshev coefficients $c = \text{interpCoeff}(N, y)$
satisfy $V_{N, N} c = y$. -/
theorem chebyshevLobattoVandermonde_mulVec_interpCoeff {N : ℕ} (hN : 1 ≤ N)
    (y : Fin (N + 1) → ℝ) :
    chebyshevLobattoVandermonde N N *ᵥ chebyshevLobattoInterpCoeff N y = y := by
  set V := chebyshevLobattoVandermonde N N
  set W := Matrix.diagonal (chebyshevLobattoWeight N)
  set D := Matrix.diagonal (chebyshevLobattoNormFactor N)
  set Dinv := Matrix.diagonal (fun j : Fin (N + 1) ↦ (chebyshevLobattoNormFactor N j)⁻¹)
  set c := chebyshevLobattoInterpCoeff N y
  have hgram := chebyshevLobattoVandermonde_transpose_mul_diagonal_mul_self hN
  have hnorm : Vᵀ *ᵥ (W *ᵥ (V *ᵥ c - y)) = 0 := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_sub,
      show Vᵀ *ᵥ (W *ᵥ (V *ᵥ c)) = (Vᵀ * W * V) *ᵥ c by
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec],
      hgram, diagonal_normFactor_mulVec_interpCoeff hN y, sub_self]
  have hleft_inv : (Dinv * Vᵀ * W) * V = 1 := by
    have hD : Dinv * D = 1 := by
      ext j k; simp only [Dinv, D, Matrix.diagonal_mul_diagonal, Matrix.one_apply]
      by_cases hjk : j = k
      · subst hjk; simp [(chebyshevLobattoNormFactor_pos hN j).ne']
      · simp [hjk]
    calc (Dinv * Vᵀ * W) * V = Dinv * (Vᵀ * W * V) := by simp only [Matrix.mul_assoc]
      _ = Dinv * D := by rw [hgram]
      _ = 1 := hD
  have hdiff0 : V *ᵥ c - y = 0 := by
    calc V *ᵥ c - y = (V * (Dinv * Vᵀ * W)) *ᵥ (V *ᵥ c - y) := by
          rw [mul_eq_one_comm.mp hleft_inv, Matrix.one_mulVec]
      _ = V *ᵥ (Dinv *ᵥ (Vᵀ *ᵥ (W *ᵥ (V *ᵥ c - y)))) := by
          simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = 0 := by rw [hnorm, Matrix.mulVec_zero, Matrix.mulVec_zero]
  exact sub_eq_zero.mp hdiff0

/-- **Uniqueness of discrete Chebyshev–Lobatto interpolation coefficients**: if $N \ge 1$ and
$V_{N, N} c = y$, then $c = \text{interpCoeff}(N, y)$. -/
theorem eq_chebyshevLobattoInterpCoeff_of_mulVec_eq {N : ℕ} (hN : 1 ≤ N)
    {c y : Fin (N + 1) → ℝ} (hc : chebyshevLobattoVandermonde N N *ᵥ c = y) :
    c = chebyshevLobattoInterpCoeff N y := by
  set V := chebyshevLobattoVandermonde N N
  set W := Matrix.diagonal (chebyshevLobattoWeight N)
  set D := Matrix.diagonal (chebyshevLobattoNormFactor N)
  have hDc : D *ᵥ c = D *ᵥ chebyshevLobattoInterpCoeff N y := by
    calc D *ᵥ c = (Vᵀ * W * V) *ᵥ c := by
          rw [chebyshevLobattoVandermonde_transpose_mul_diagonal_mul_self hN]
      _ = Vᵀ *ᵥ (W *ᵥ (V *ᵥ c)) := by rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      _ = Vᵀ *ᵥ (W *ᵥ y) := by rw [hc]
      _ = D *ᵥ chebyshevLobattoInterpCoeff N y :=
          (diagonal_normFactor_mulVec_interpCoeff hN y).symm
  ext j
  have hj := congrFun hDc j
  simp only [D, Matrix.mulVec_diagonal] at hj
  exact mul_left_cancel₀ (chebyshevLobattoNormFactor_pos hN j).ne' hj

/-- **Pythagorean decomposition for weighted discrete Chebyshev–Lobatto least squares**: for
$1 \le N$, $n \le N$, $y \in \mathbb{R}^{N+1}$, and $u \in \mathbb{R}^{n+1}$, letting
$u^*_j = c_j$ ($0 \le j \le n$) be the degree-$n$ truncation of
$c = \text{interpCoeff}(N, y)$,
$$\sum_{i=0}^N w_i \bigl((V_{N, n} u)_i - y_i\bigr)^2
  = \sum_{i=0}^N w_i \bigl((V_{N, n} u^*)_i - y_i\bigr)^2
    + \sum_{j=0}^n d_j (u_j - u^*_j)^2,$$
so $u^*$ is the unique weighted least-squares minimizer. -/
theorem weightedLS_chebyshevLobatto_sub_eq {N n : ℕ} (hN : 1 ≤ N) (hn : n ≤ N)
    (y : Fin (N + 1) → ℝ) (u : Fin (n + 1) → ℝ) :
    let uStar : Fin (n + 1) → ℝ :=
      fun j ↦ chebyshevLobattoInterpCoeff N y ⟨j.val, by omega⟩
    ∑ i : Fin (N + 1), chebyshevLobattoWeight N i *
        ((chebyshevLobattoVandermonde N n *ᵥ u) i - y i) ^ 2 =
      (∑ i : Fin (N + 1), chebyshevLobattoWeight N i *
        ((chebyshevLobattoVandermonde N n *ᵥ uStar) i - y i) ^ 2) +
      ∑ j : Fin (n + 1),
        chebyshevLobattoNormFactor N ⟨j.val, by omega⟩ * (u j - uStar j) ^ 2 := by
  intro uStar
  set V := chebyshevLobattoVandermonde N N
  set W := Matrix.diagonal (chebyshevLobattoWeight N)
  set D := Matrix.diagonal (chebyshevLobattoNormFactor N)
  set c := chebyshevLobattoInterpCoeff N y
  have hparseval : ∀ d : Fin (N + 1) → ℝ,
      ∑ i : Fin (N + 1), chebyshevLobattoWeight N i * ((V *ᵥ d) i) ^ 2 =
        ∑ j : Fin (N + 1), chebyshevLobattoNormFactor N j * (d j) ^ 2 := by
    intro d
    have hmat : d ⬝ᵥ ((Vᵀ * W * V) *ᵥ d) = d ⬝ᵥ (D *ᵥ d) := by
      rw [chebyshevLobattoVandermonde_transpose_mul_diagonal_mul_self hN]
    have hlhs : d ⬝ᵥ ((Vᵀ * W * V) *ᵥ d) =
        ∑ i : Fin (N + 1), chebyshevLobattoWeight N i * ((V *ᵥ d) i) ^ 2 := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec d Vᵀ (W *ᵥ (V *ᵥ d)), Matrix.vecMul_transpose]
      simp only [W, dotProduct, Matrix.mulVec_diagonal]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hrhs : d ⬝ᵥ (D *ᵥ d) =
        ∑ j : Fin (N + 1), chebyshevLobattoNormFactor N j * (d j) ^ 2 := by
      simp only [D, dotProduct, Matrix.mulVec_diagonal]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [← hlhs, ← hrhs, hmat]
  let extVec : (Fin (n + 1) → ℝ) → (Fin (N + 1) → ℝ) :=
    fun v j ↦ if hj : j.val < n + 1 then v ⟨j.val, hj⟩ else 0
  have hext_mul : ∀ v : Fin (n + 1) → ℝ,
      chebyshevLobattoVandermonde N n *ᵥ v = V *ᵥ extVec v := by
    intro v; ext i
    simp only [Matrix.mulVec, dotProduct, chebyshevLobattoVandermonde_apply, V]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin (N + 1) ↦ j.val < n + 1)]
    have htail : ∑ j ∈ Finset.univ.filter (fun j : Fin (N + 1) ↦ ¬ j.val < n + 1),
        (T ℝ (j : ℕ)).eval (clenshawCurtisNode N i) * extVec v j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        dsimp [extVec]; rw [dite_eq_right (Finset.mem_filter.mp hj).2, mul_zero]
    rw [htail, add_zero]
    exact Finset.sum_bij (fun (j : Fin (n + 1)) _ ↦ (⟨j.val, by omega⟩ : Fin (N + 1)))
      (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩)
      (fun _ _ _ _ h ↦ Fin.ext (congrArg (fun x : Fin (N + 1) ↦ x.val) h))
      (fun j hj ↦ ⟨⟨j.val, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      fun j _ ↦ by dsimp [extVec]; rw [ite_eq_left_iff.mpr fun h ↦ absurd j.isLt h]
  have hres : ∀ v : Fin (n + 1) → ℝ,
      ∑ i : Fin (N + 1), chebyshevLobattoWeight N i *
          ((chebyshevLobattoVandermonde N n *ᵥ v) i - y i) ^ 2 =
        ∑ j : Fin (N + 1), chebyshevLobattoNormFactor N j * (extVec v j - c j) ^ 2 := by
    intro v
    have hdiff : (chebyshevLobattoVandermonde N n *ᵥ v) - y = V *ᵥ (extVec v - c) := by
      rw [hext_mul v, Matrix.mulVec_sub, chebyshevLobattoVandermonde_mulVec_interpCoeff hN y]
    simp_rw [show ∀ i, (chebyshevLobattoVandermonde N n *ᵥ v) i - y i =
      (V *ᵥ (extVec v - c)) i from fun i ↦ congrFun hdiff i]
    exact hparseval (extVec v - c)
  have hsplit : ∀ v : Fin (n + 1) → ℝ,
      ∑ j : Fin (N + 1), chebyshevLobattoNormFactor N j * (extVec v j - c j) ^ 2 =
        (∑ j : Fin (n + 1), chebyshevLobattoNormFactor N ⟨j.val, by omega⟩ *
          (v j - c ⟨j.val, by omega⟩) ^ 2) +
        ∑ j ∈ Finset.univ.filter (fun j : Fin (N + 1) ↦ ¬ j.val < n + 1),
          chebyshevLobattoNormFactor N j * (c j) ^ 2 := by
    intro v
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin (N + 1) ↦ j.val < n + 1)]
    refine congrArg₂ (· + ·)
      (Finset.sum_bij
        (fun (j : Fin (N + 1)) hj ↦ (⟨j.val, (Finset.mem_filter.mp hj).2⟩ : Fin (n + 1)))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Fin.ext (congrArg (fun x : Fin (n + 1) ↦ x.val) h))
        (fun (j : Fin (n + 1)) _ ↦ ⟨⟨j.val, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, Fin.ext rfl⟩)
        fun j hj ↦ by dsimp [extVec]; rw [dite_eq_left (Finset.mem_filter.mp hj).2])
      (Finset.sum_congr rfl fun j hj ↦ by
        dsimp [extVec]; rw [dite_eq_right (Finset.mem_filter.mp hj).2]; ring)
  linarith only [hres u, hres uStar, hsplit u, hsplit uStar,
    show ∑ j : Fin (n + 1),
      chebyshevLobattoNormFactor N ⟨j.val, by omega⟩ * (uStar j - c ⟨j.val, by omega⟩) ^ 2 = 0 from
      Finset.sum_eq_zero fun j _ ↦ by dsimp [uStar, c]; ring]

end Polynomial.Chebyshev

end
