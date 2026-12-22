module

public import PaperLib.Analysis.QCalculus.ThreeTermTransform

/-!
# Difference Equations and Dual Recurrences for Basic Hypergeometric Orthogonal Polynomials

This module establishes second-order lattice difference equations in `x : ℕ`, dual three-term
recurrences in `n : ℕ`, boundary normalizations, and parameter-coordinate dualities for the
discrete basic hypergeometric polynomial families of the $q$-Askey scheme (`q`-Racah, `q`-Hahn,
dual `q`-Hahn, dual big `q`-Jacobi, affine `q`-Krawtchouk, `q`-Krawtchouk, quantum `q`-Krawtchouk,
Al-Salam--Carlitz II, `q`-Meixner, `q`-Charlier, and dual big `q`-Laguerre).

All eleven families are derived uniformly from two reusable lower-bidiagonal difference and
two-term recurrence engines over an arbitrary field `K` (`q ≠ 0`), acting on the quadratic
$q$-Pochhammer basis `(q^{-x}; q)_k (d q^x; q)_k` and its `d = 0` linear specialization
`(q^{-x}; q)_k`, under standard Lean axioms.

## Main declarations

* Engines & nonvanishing: `QCalculus.qPochhammer_ne_zero_of_le`,
  `QCalculus.qPochhammer_inv_pow_ne_zero_of_le`, `QCalculus.sum_qQuadratic_diff_eq`,
  `QCalculus.sum_qFalling_diff_eq`, `QCalculus.sum_qQuadratic_rec_eq`,
  `QCalculus.sum_qFalling_rec_eq`.
* Normalizations & symmetries: `QCalculus.basicHypergeom_eq_one_of_one`,
  `QCalculus.phi20_one_left`, `QCalculus.phi20_one_second`, `QCalculus.phi21_one_left`,
  `QCalculus.phi21_one_second`, `QCalculus.phi32_one_left`, `QCalculus.phi32_one_second`,
  `QCalculus.phi32_one_third`, `QCalculus.phi43_one_left`, `QCalculus.phi43_one_second`,
  `QCalculus.phi43_one_third`, `QCalculus.phi43_one_fourth`,
  `QCalculus.phi32_affineQKrawtchouk_symm`, `QCalculus.phi32_dualQHahn_eq_qHahn`,
  `QCalculus.phi43_qRacah_symm`.
* `${}_2\phi_1` / `${}_2\phi_0` families: `QCalculus.phi21_quantumQKrawtchouk_diff_eq`,
  `QCalculus.phi21_quantumQKrawtchouk_rec_eq`, `QCalculus.phi21_qMeixner_diff_eq`,
  `QCalculus.phi21_qMeixner_rec_eq`, `QCalculus.phi21_qCharlier_diff_eq`,
  `QCalculus.phi21_qCharlier_rec_eq`, `QCalculus.phi21_dualBigQLaguerre_diff_eq`,
  `QCalculus.phi21_dualBigQLaguerre_rec_eq`, `QCalculus.phi20_alSalamCarlitzII_diff_eq`,
  `QCalculus.phi20_alSalamCarlitzII_rec_eq`.
* `${}_3\phi_2` / `${}_4\phi_3` families & witness: `QCalculus.phi32_affineQKrawtchouk_diff_eq`,
  `QCalculus.phi32_affineQKrawtchouk_rec_eq`, `QCalculus.phi32_qKrawtchouk_diff_eq`,
  `QCalculus.phi32_qKrawtchouk_rec_eq`, `QCalculus.phi32_qHahn_diff_eq`,
  `QCalculus.phi32_qHahn_rec_eq`, `QCalculus.phi43_qRacah_diff_eq`,
  `QCalculus.phi43_qRacah_rec_eq`, `QCalculus.phi43_qRacah_inv_pow_diff_eq`,
  `QCalculus.phi43_qRacah_inv_pow_rec_eq`, `QCalculus.phi32_dualQHahn_diff_eq`,
  `QCalculus.phi32_dualQHahn_rec_eq`, `QCalculus.phi32_dualBigQJacobi_diff_eq`,
  `QCalculus.phi32_dualBigQJacobi_rec_eq`, `QCalculus.basicHypergeom_askey_diff_rec_witness`.

## References

* Ryu Sasaki, *Exactly solvable discrete time birth and death processes*, arXiv:2106.03284
  (2022) (source licensed under CC BY 4.0).
-/

public section

namespace QCalculus

open TauCeti (qPochhammer)

/-! ### 1. Truncation Nonvanishing and Lower-Bidiagonal / Two-Term Engines -/

section Engines

variable {K : Type*} [Field K]

/-- Prefix nonvanishing of $q$-shifted factorials: if $(a; q)_m \ne 0$ and $k \le m$, then
$(a; q)_k \ne 0$. -/
theorem qPochhammer_ne_zero_of_le {a q : K} {k m : ℕ} (hkm : k ≤ m)
    (hm : qPochhammer a q m ≠ 0) : qPochhammer a q k ≠ 0 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hkm
  exact left_ne_zero_of_mul (TauCeti.qPochhammer_add a q k r ▸ hm)

private lemma one_sub_mul_pow_ne_zero_of_lt {a q : K} {k m : ℕ} (hkm : k < m)
    (hm : qPochhammer a q m ≠ 0) : 1 - a * q ^ k ≠ 0 :=
  right_ne_zero_of_mul (TauCeti.qPochhammer_succ a q k ▸
    qPochhammer_ne_zero_of_le (Nat.succ_le_of_lt hkm) hm)

/-- Lattice denominator nonvanishing: if $q \ne 0$, $(q; q)_N \ne 0$, and $k \le N$, then
$(q^{-N}; q)_k \ne 0$. -/
theorem qPochhammer_inv_pow_ne_zero_of_le {q : K} (hq : q ≠ 0) {k N : ℕ} (hkN : k ≤ N)
    (hqN : qPochhammer q q N ≠ 0) : qPochhammer ((q ^ N)⁻¹) q k ≠ 0 := by
  rw [TauCeti.qPochhammer_ne_zero_iff]; intro j hj hEq
  have hpow : q ^ N = q ^ j := by
    linear_combination -(q ^ N) * hEq + q ^ j * inv_mul_cancel₀ (pow_ne_zero N hq)
  exact TauCeti.qPochhammer_ne_zero_iff.mp hqN (N - j - 1) (by omega)
    (mul_left_cancel₀ (pow_ne_zero j hq) (by
      rw [mul_one, ← pow_succ', ← pow_add, show j + (N - j - 1 + 1) = N by omega, hpow]))

private lemma eq_of_bidiag_congr {R : Type*} [Ring R] {B B' D D' L L' u v w : R}
    (hB : B = B') (hD : D = D') (hL : L = L') (h : B' * u + D' * v = L' * w) :
    B * u + D * v = L * w := by rw [hB, hD, hL]; exact h

private lemma rec_of_dual_diff {R : Type*} [CommRing R] {A B C D L L' p₀ p₁ p₂ : R}
    (hA : A = -B) (hC : C = -D) (hL : L = L') (h : B * (p₀ - p₁) + D * (p₀ - p₂) = L' * p₀) :
    A * (p₁ - p₀) + C * (p₂ - p₀) = L * p₀ := by rw [hA, hC, hL]; linear_combination h

private def qQuadBasis (d q : K) (k x : ℕ) : K :=
  qPochhammer ((q ^ x)⁻¹) q k * qPochhammer (d * q ^ x) q k

private lemma qQuadBasis_succ (d q : K) (m x : ℕ) :
    qQuadBasis d q (m + 1) x =
      qQuadBasis d q m x * (1 - (q ^ x)⁻¹ * q ^ m) * (1 - d * q ^ x * q ^ m) := by
  simp only [qQuadBasis, TauCeti.qPochhammer_succ]; ring

private lemma qPochhammer_inv_pow_shift {q : K} (hq : q ≠ 0) (r s : ℕ) :
    qPochhammer ((q ^ (r + 1))⁻¹) q (s + 1) =
      (1 - (q ^ (r + 1))⁻¹) * qPochhammer ((q ^ r)⁻¹) q s := by
  rw [TauCeti.qPochhammer_succ', show (q ^ (r + 1))⁻¹ * q = (q ^ r)⁻¹ by
    rw [pow_succ]; field_simp [pow_ne_zero r hq]]

private lemma qQuadBasis_fwd_diff {q : K} (hq : q ≠ 0) (d : K) (m x : ℕ) :
    (1 - d * q ^ x) * (qQuadBasis d q (m + 1) x - qQuadBasis d q (m + 1) (x + 1)) =
      (q ^ (x + 1))⁻¹ * (1 - q ^ (m + 1)) * (1 - d * q ^ (2 * x + 1)) *
        qQuadBasis d q m x * (1 - d * q ^ x * q ^ m) := by
  have h1 := qPochhammer_inv_pow_shift hq x m
  have h2 : (1 - d * q ^ x) * qPochhammer (d * q ^ (x + 1)) q (m + 1) =
      qPochhammer (d * q ^ x) q m * (1 - d * q ^ x * q ^ m) * (1 - d * q ^ (x + 1) * q ^ m) := by
    rw [TauCeti.qPochhammer_succ, show d * q ^ (x + 1) = d * q ^ x * q by rw [pow_succ]; ring,
      ← mul_assoc, ← TauCeti.qPochhammer_succ', TauCeti.qPochhammer_succ]
  have hdiff : (1 - d * q ^ x) * (1 - (q ^ x)⁻¹ * q ^ m) -
      (1 - (q ^ (x + 1))⁻¹) * (1 - d * q ^ (x + 1) * q ^ m) =
      (q ^ (x + 1))⁻¹ * (1 - q ^ (m + 1)) * (1 - d * q ^ (2 * x + 1)) := by
    have := pow_ne_zero x hq
    rw [pow_succ q (2 * x), pow_succ q x, pow_succ q m, two_mul, pow_add]; field_simp; ring
  rw [← hdiff, qQuadBasis_succ]; dsimp only [qQuadBasis]
  linear_combination -qPochhammer ((q ^ (x + 1))⁻¹) q (m + 1) * h2 -
    qPochhammer (d * q ^ x) q m * (1 - d * q ^ x * q ^ m) * (1 - d * q ^ (x + 1) * q ^ m) * h1

private lemma qQuadBasis_bwd_diff {q : K} (hq : q ≠ 0) (d : K) (m x : ℕ) :
    (1 - q ^ x) * (qQuadBasis d q (m + 1) x - qQuadBasis d q (m + 1) (x - 1)) =
      (1 - q ^ (m + 1)) * (1 - d * q⁻¹ * q ^ (2 * x)) *
        qQuadBasis d q m x * (1 - (q ^ x)⁻¹ * q ^ m) := by
  rcases x with _ | r
  · rcases m with _ | s <;> simp [qQuadBasis, TauCeti.qPochhammer_succ']
  · simp only [Nat.add_sub_cancel]; have := pow_ne_zero r hq
    have hp1' : (1 - (q ^ (r + 1))⁻¹) * qPochhammer ((q ^ r)⁻¹) q m =
        qPochhammer ((q ^ (r + 1))⁻¹) q m * (1 - (q ^ (r + 1))⁻¹ * q ^ m) := by
      rw [← qPochhammer_inv_pow_shift hq r m, TauCeti.qPochhammer_succ]
    have hp2 : qPochhammer (d * q ^ r) q (m + 1) =
        (1 - d * q ^ r) * qPochhammer (d * q ^ (r + 1)) q m := by
      rw [TauCeti.qPochhammer_succ', show d * q ^ r * q = d * q ^ (r + 1) by
        rw [pow_succ]; ring]
    have hrel : (1 - q ^ (r + 1)) * qPochhammer ((q ^ r)⁻¹) q m =
        -q ^ (r + 1) * (qPochhammer ((q ^ (r + 1))⁻¹) q m * (1 - (q ^ (r + 1))⁻¹ * q ^ m)) := by
      rw [← hp1', show 1 - q ^ (r + 1) = -q ^ (r + 1) * (1 - (q ^ (r + 1))⁻¹) by
        rw [pow_succ]; field_simp; ring, mul_assoc]
    have hcore : (1 - q ^ (r + 1)) * (1 - d * q ^ (r + 1) * q ^ m) +
        q ^ (r + 1) * (1 - (q ^ r)⁻¹ * q ^ m) * (1 - d * q ^ r) =
        (1 - q ^ (m + 1)) * (1 - d * q⁻¹ * q ^ (2 * (r + 1))) := by
      rw [two_mul, pow_succ q r, pow_succ q m, pow_add]; field_simp; ring
    rw [← hcore, qQuadBasis_succ]; dsimp only [qQuadBasis]; rw [TauCeti.qPochhammer_succ (q ^ r)⁻¹]
    linear_combination -qPochhammer (d * q ^ r) q (m + 1) * (1 - (q ^ r)⁻¹ * q ^ m) * hrel +
      q ^ (r + 1) * (1 - (q ^ r)⁻¹ * q ^ m) *
        (qPochhammer ((q ^ (r + 1))⁻¹) q m * (1 - (q ^ (r + 1))⁻¹ * q ^ m)) * hp2

private lemma pointwise_bidiagonal_telescoping (B D : K) (φ : ℕ → ℕ → K) (lam mu c : ℕ → K)
    (n x : ℕ) (hφ0 : φ 0 x = φ 0 (x + 1) ∧ φ 0 x = φ 0 (x - 1)) (hlam0 : lam 0 = 0)
    (hact : ∀ m < n, B * (φ (m + 1) x - φ (m + 1) (x + 1)) +
      D * (φ (m + 1) x - φ (m + 1) (x - 1)) = lam (m + 1) * φ (m + 1) x + mu (m + 1) * φ m x)
    (hrec : ∀ m < n, mu (m + 1) * c (m + 1) = (lam n - lam m) * c m) :
    B * ((∑ k ∈ Finset.range (n + 1), c k * φ k x) -
        (∑ k ∈ Finset.range (n + 1), c k * φ k (x + 1))) +
      D * ((∑ k ∈ Finset.range (n + 1), c k * φ k x) -
        (∑ k ∈ Finset.range (n + 1), c k * φ k (x - 1))) =
      lam n * (∑ k ∈ Finset.range (n + 1), c k * φ k x) := by
  rcases n with _ | n
  · simp [← hφ0.1, ← hφ0.2, hlam0]
  · rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, Finset.sum_range_succ' _ (n + 1),
      show B * (c 0 * φ 0 x - c 0 * φ 0 (x + 1)) + D * (c 0 * φ 0 x - c 0 * φ 0 (x - 1)) = 0 by
        rw [← hφ0.1, ← hφ0.2]; ring, add_zero,
      Finset.sum_congr rfl fun m hm ↦ show B * (c (m + 1) * φ (m + 1) x -
          c (m + 1) * φ (m + 1) (x + 1)) + D * (c (m + 1) * φ (m + 1) x -
          c (m + 1) * φ (m + 1) (x - 1)) = c (m + 1) * lam (m + 1) * φ (m + 1) x +
          (lam (n + 1) - lam m) * c m * φ m x by
        linear_combination c (m + 1) * hact m (Finset.mem_range.mp hm) +
          φ m x * hrec m (Finset.mem_range.mp hm),
      Finset.sum_add_distrib, show (∑ m ∈ Finset.range (n + 1), c (m + 1) * lam (m + 1) *
          φ (m + 1) x) = (∑ k ∈ Finset.range (n + 2), c k * lam k * φ k x) -
          c 0 * lam 0 * φ 0 x by
        rw [Finset.sum_range_succ' (fun k ↦ c k * lam k * φ k x) (n + 1), add_sub_cancel_right],
      hlam0, mul_zero, zero_mul, sub_zero, Finset.sum_range_succ _ (n + 1), Finset.mul_sum,
      Finset.sum_range_succ _ (n + 1), add_right_comm, ← Finset.sum_add_distrib,
      Finset.sum_congr rfl fun k _ ↦ show c k * lam k * φ k x + (lam (n + 1) - lam k) *
          c k * φ k x = lam (n + 1) * (c k * φ k x) by ring]; ring

/-- **Lower-bidiagonal difference engine on the quadratic $q$-Pochhammer basis**: for any
`σ, s₁, s₂, d, dtilde, q ∈ K` with `q ≠ 0`, setting
`P_B(u) = σ - s₁ u + s₂ u^2 - d dtilde q u^3` and
`P_D(u) = dtilde - s₂ q⁻¹ u + s₁ d q⁻¹ u^2 - σ d^2 q⁻¹ u^3`, the forward and backward rates
`B(x) = -P_B(q^x) (1 - d q^x) / ((1 - d q^{2x})(1 - d q^{2x+1}))` and
`D(x) = -(1 - q^x) P_D(q^x) / ((1 - d q⁻¹ q^{2x})(1 - d q^{2x}))` act lower-bidiagonally on
`(q^{-x}; q)_k (d q^x; q)_k` and satisfy the eigenvalue equation with
`λ_n = (1 - q^n)(σ q^{-n} - dtilde)` whenever `-(1 - q^{m+1}) q^{-(m+1)} P_B(q^m) c(m + 1) =
(λ_n - λ_m) c(m)` for all `m < n`. -/
theorem sum_qQuadratic_diff_eq {q : K} (hq : q ≠ 0) (σ s₁ s₂ d dtilde : K) (c : ℕ → K)
    (n x : ℕ) (hd0 : 1 - d * q ^ (2 * x) ≠ 0) (hd1 : 1 - d * q ^ (2 * x + 1) ≠ 0)
    (hd_1 : x ≠ 0 → 1 - d * q⁻¹ * q ^ (2 * x) ≠ 0)
    (hrec : ∀ m < n,
      -(1 - q ^ (m + 1)) * (q ^ (m + 1))⁻¹ *
          (σ - s₁ * q ^ m + s₂ * (q ^ m) ^ 2 - d * dtilde * q * (q ^ m) ^ 3) * c (m + 1) =
        ((1 - q ^ n) * (σ * (q ^ n)⁻¹ - dtilde) -
          (1 - q ^ m) * (σ * (q ^ m)⁻¹ - dtilde)) * c m) :
    let u := q ^ x
    let B := -(σ - s₁ * u + s₂ * u ^ 2 - d * dtilde * q * u ^ 3) * (1 - d * u) /
      ((1 - d * q ^ (2 * x)) * (1 - d * q ^ (2 * x + 1)))
    let D := -(1 - u) * (dtilde - s₂ * q⁻¹ * u + s₁ * d * q⁻¹ * u ^ 2 - σ * d ^ 2 * q⁻¹ * u ^ 3) /
      ((1 - d * q⁻¹ * q ^ (2 * x)) * (1 - d * q ^ (2 * x)))
    let P := fun y : ℕ ↦ ∑ k ∈ Finset.range (n + 1),
      c k * (qPochhammer ((q ^ y)⁻¹) q k * qPochhammer (d * q ^ y) q k)
    B * (P x - P (x + 1)) + D * (P x - P (x - 1)) =
      (1 - q ^ n) * (σ * (q ^ n)⁻¹ - dtilde) * P x := by
  intro u B D P
  refine pointwise_bidiagonal_telescoping B D (qQuadBasis d q)
    (fun k ↦ (1 - q ^ k) * (σ * (q ^ k)⁻¹ - dtilde))
    (fun k ↦ -(1 - q ^ k) * (q ^ k)⁻¹ *
      (σ - s₁ * q ^ (k - 1) + s₂ * (q ^ (k - 1)) ^ 2 - d * dtilde * q * (q ^ (k - 1)) ^ 3))
    c n x ⟨by simp [qQuadBasis], by simp [qQuadBasis]⟩ (by simp) ?_
    (fun m hm ↦ by simpa using hrec m hm)
  intro m _; have := pow_ne_zero x hq; have := pow_ne_zero m hq
  let pB := σ - s₁ * u + s₂ * u ^ 2 - d * dtilde * q * u ^ 3
  let pD := dtilde - s₂ * q⁻¹ * u + s₁ * d * q⁻¹ * u ^ 2 - σ * d ^ 2 * q⁻¹ * u ^ 3
  have hfwd : B * (qQuadBasis d q (m + 1) x - qQuadBasis d q (m + 1) (x + 1)) = -pB *
      (q ^ (x + 1))⁻¹ * (1 - q ^ (m + 1)) * (1 - d * u * q ^ m) * qQuadBasis d q m x /
      (1 - d * q ^ (2 * x)) := by
    rw [← mul_div_mul_right _ _ hd1, show B * _ = -pB * ((1 - d * u) *
        (qQuadBasis d q (m + 1) x - qQuadBasis d q (m + 1) (x + 1))) /
        ((1 - d * q ^ (2 * x)) * (1 - d * q ^ (2 * x + 1))) by dsimp [B, pB]; ring,
      qQuadBasis_fwd_diff hq d m x]; dsimp [u]; congr 1; ring
  have hbwd : D * (qQuadBasis d q (m + 1) x - qQuadBasis d q (m + 1) (x - 1)) = -pD *
      (1 - q ^ (m + 1)) * (1 - u⁻¹ * q ^ m) * qQuadBasis d q m x / (1 - d * q ^ (2 * x)) := by
    rcases eq_or_ne x 0 with rfl | hx0
    · rcases m with _ | r <;> simp [D, u, qQuadBasis, TauCeti.qPochhammer_succ']
    · rw [← mul_div_mul_left _ _ (hd_1 hx0), show D * _ = -pD * ((1 - u) *
          (qQuadBasis d q (m + 1) x - qQuadBasis d q (m + 1) (x - 1))) /
          ((1 - d * q⁻¹ * q ^ (2 * x)) * (1 - d * q ^ (2 * x))) by dsimp [D, pD]; ring,
        qQuadBasis_bwd_diff hq d m x]; dsimp [u]; congr 1; ring
  rw [hfwd, hbwd, ← add_div, div_eq_iff hd0, qQuadBasis_succ, Nat.add_sub_cancel]
  dsimp [pB, pD, u]; rw [pow_succ q x, pow_succ q m, two_mul x, pow_add]; field_simp; ring

/-- **Lower-bidiagonal difference engine on the linear falling basis `(q^{-x}; q)_k`**: for any
`β₀, β₁, δ₀, δ₁, q ∈ K` with `q ≠ 0`, the forward rate
`B(x) = β₀ + β₁ q^x - q δ₁ q^{2x}` and backward rate `D(x) = (1 - q^x)(δ₀ + δ₁ q^x)` satisfy
the eigenvalue equation with `λ_n = (1 - q^n)(δ₀ - β₀ q^{-n})` whenever
`(1 - q^{m+1})(β₀ q^{-(m+1)} + β₁ q⁻¹ - δ₁ q^m) c(m + 1) = (λ_n - λ_m) c(m)` for all `m < n`. -/
theorem sum_qFalling_diff_eq {q : K} (hq : q ≠ 0) (β₀ β₁ δ₀ δ₁ : K) (c : ℕ → K) (n x : ℕ)
    (hrec : ∀ m < n,
      (1 - q ^ (m + 1)) * (β₀ * (q ^ (m + 1))⁻¹ + β₁ * q⁻¹ - δ₁ * q ^ m) * c (m + 1) =
        ((1 - q ^ n) * (δ₀ - β₀ * (q ^ n)⁻¹) -
          (1 - q ^ m) * (δ₀ - β₀ * (q ^ m)⁻¹)) * c m) :
    let B := β₀ + β₁ * q ^ x - q * δ₁ * q ^ (2 * x)
    let D := (1 - q ^ x) * (δ₀ + δ₁ * q ^ x)
    let P := fun y : ℕ ↦ ∑ k ∈ Finset.range (n + 1), c k * qPochhammer ((q ^ y)⁻¹) q k
    B * (P x - P (x + 1)) + D * (P x - P (x - 1)) =
      (1 - q ^ n) * (δ₀ - β₀ * (q ^ n)⁻¹) * P x := by
  have h := sum_qQuadratic_diff_eq hq (-β₀) β₁ (q * δ₁) 0 (-δ₀) c n x
    (by simp) (by simp) (fun _ ↦ by simp) fun m hm ↦ by
      have := pow_ne_zero m hq
      rw [show -(1 - q ^ (m + 1)) * (q ^ (m + 1))⁻¹ * (-β₀ - β₁ * q ^ m + q * δ₁ * (q ^ m) ^ 2 -
            0 * -δ₀ * q * (q ^ m) ^ 3) = (1 - q ^ (m + 1)) * (β₀ * (q ^ (m + 1))⁻¹ + β₁ * q⁻¹ -
            δ₁ * q ^ m) by rw [pow_succ q m]; field_simp; ring, show (1 - q ^ n) *
          (-β₀ * (q ^ n)⁻¹ - -δ₀) - (1 - q ^ m) * (-β₀ * (q ^ m)⁻¹ - -δ₀) = (1 - q ^ n) *
          (δ₀ - β₀ * (q ^ n)⁻¹) - (1 - q ^ m) * (δ₀ - β₀ * (q ^ m)⁻¹) by ring]
      exact hrec m hm
  simp only [zero_mul, TauCeti.qPochhammer_zero_left, mul_one] at h ⊢
  refine eq_of_bidiag_congr (by rw [two_mul, pow_add]; ring) ?_ (by ring) h
  rw [mul_right_comm q δ₁ q⁻¹, mul_inv_cancel₀ hq, one_mul]; ring

private lemma qQuadBasis_eta_mul {q : K} (hq : q ≠ 0) (d : K) (k x : ℕ) :
    ((q ^ x)⁻¹ - 1) * (1 - d * q ^ x) * qQuadBasis d q k x =
      (q ^ k)⁻¹ * ((1 - q ^ k) * (1 - d * q ^ k) * qQuadBasis d q k x -
        qQuadBasis d q (k + 1) x) := by
  have := pow_ne_zero x hq; have := pow_ne_zero k hq; rw [qQuadBasis_succ]; field_simp; ring

/-- **Two-term recurrence engine on the quadratic $q$-Pochhammer basis**: for any `c : ℕ → ℕ → K`
satisfying `c m k = 0` for `m < k`, if the recurrence coefficients `A, C ∈ K` (`C = 0` when
`n = 0`) match the two-term basis expansion of `((q^{-x} - 1)(1 - d q^x))` for `0 ≤ k ≤ n` and
either match the top `k = n + 1` coefficient or satisfy the finite-grid top-mode vanishing
`A = 0 ∧ x ≤ n`, then
`A * (P (n + 1) x - P n x) + C * (P (n - 1) x - P n x) = ((q^x)⁻¹ - 1)(1 - d q^x) P n x`. -/
theorem sum_qQuadratic_rec_eq {q : K} (hq : q ≠ 0) (d A C : K) (c : ℕ → ℕ → K)
    (n x : ℕ) (hc_gt : ∀ m k, m < k → c m k = 0) (hC0 : n = 0 → C = 0)
    (hstep : ∀ m < n,
      A * (c (n + 1) (m + 1) - c n (m + 1)) + C * (c (n - 1) (m + 1) - c n (m + 1)) =
        (q ^ (m + 1))⁻¹ * (1 - q ^ (m + 1)) * (1 - d * q ^ (m + 1)) * c n (m + 1) -
          (q ^ m)⁻¹ * c n m)
    (hc0 : A * (c (n + 1) 0 - c n 0) + C * (c (n - 1) 0 - c n 0) = 0)
    (htop : A * c (n + 1) (n + 1) = -(q ^ n)⁻¹ * c n n ∨ (A = 0 ∧ x ≤ n)) :
    let P := fun m y : ℕ ↦ ∑ k ∈ Finset.range (m + 1),
      c m k * (qPochhammer ((q ^ y)⁻¹) q k * qPochhammer (d * q ^ y) q k)
    A * (P (n + 1) x - P n x) + C * (P (n - 1) x - P n x) =
      ((q ^ x)⁻¹ - 1) * (1 - d * q ^ x) * P n x := by
  intro P
  have hext : ∀ j ≤ n + 1, P j x = ∑ k ∈ Finset.range (n + 2), c j k * qQuadBasis d q k x :=
    fun j hjn ↦ Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hjn)) fun k _ hk ↦ by
      rw [hc_gt j k (by simp only [Finset.mem_range, not_lt] at hk; omega), zero_mul]
  have hdiff : ∀ (X : K) (j : ℕ), j ≤ n + 1 → X * (P j x - P n x) =
      ∑ k ∈ Finset.range (n + 2), X * (c j k - c n k) * qQuadBasis d q k x := fun X j hjn ↦ by
    rw [hext j hjn, hext n (Nat.le_succ n), ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hnm1 : C * (P (n - 1) x - P n x) =
      ∑ k ∈ Finset.range (n + 2), C * (c (n - 1) k - c n k) * qQuadBasis d q k x := by
    rcases eq_or_ne n 0 with rfl | _
    · simp [hC0 rfl]
    · exact hdiff C (n - 1) (by omega)
  have hlhs : A * (P (n + 1) x - P n x) + C * (P (n - 1) x - P n x) = ∑ k ∈ Finset.range (n + 2),
      (A * (c (n + 1) k - c n k) + C * (c (n - 1) k - c n k)) * qQuadBasis d q k x := by
    rw [hdiff A (n + 1) le_rfl, hnm1, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hrhs : ((q ^ x)⁻¹ - 1) * (1 - d * q ^ x) * P n x = (∑ k ∈ Finset.range (n + 1), (q ^ k)⁻¹ *
      (1 - q ^ k) * (1 - d * q ^ k) * c n k * qQuadBasis d q k x) -
      (∑ k ∈ Finset.range (n + 1), (q ^ k)⁻¹ * c n k * qQuadBasis d q (k + 1) x) := by
    dsimp [P, qQuadBasis]; rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by
      have hq := qQuadBasis_eta_mul hq d k x; dsimp [qQuadBasis] at hq
      linear_combination c n k * hq
  have hlast : (A * (c (n + 1) (n + 1) - c n (n + 1)) + C * (c (n - 1) (n + 1) - c n (n + 1))) *
      qQuadBasis d q (n + 1) x = -(q ^ n)⁻¹ * c n n * qQuadBasis d q (n + 1) x := by
    have hcn := hc_gt n (n + 1) (Nat.lt_succ_self n)
    have hcnm1 : C * (c (n - 1) (n + 1) - c n (n + 1)) = 0 := by
      rcases eq_or_ne n 0 with rfl | _
      · simp [hC0 rfl]
      · rw [hc_gt (n - 1) (n + 1) (by omega), hcn, sub_self, mul_zero]
    rw [hcnm1, add_zero, hcn, sub_zero]
    rcases htop with hA | ⟨rfl, hxn⟩
    · rw [hA]
    · simp [qQuadBasis, qPochhammer_inv_pow_eq_zero_of_lt hq (Nat.lt_succ_of_le hxn)]
  rw [hlhs, hrhs, Finset.sum_range_succ' _ (n + 1), hc0, zero_mul, add_zero,
    Finset.sum_range_succ _ n, Finset.sum_range_succ' (fun k ↦ (q ^ k)⁻¹ * (1 - q ^ k) *
      (1 - d * q ^ k) * c n k * qQuadBasis d q k x) n, show (q ^ 0)⁻¹ * (1 - q ^ 0) *
      (1 - d * q ^ 0) * c n 0 * qQuadBasis d q 0 x = 0 by simp, add_zero,
    Finset.sum_range_succ (fun k ↦ (q ^ k)⁻¹ * c n k * qQuadBasis d q (k + 1) x) n, ← sub_sub,
    ← Finset.sum_sub_distrib, Finset.sum_congr rfl fun m hm ↦ by
      simpa [sub_mul] using congrArg (· * qQuadBasis d q (m + 1) x)
        (hstep m (Finset.mem_range.mp hm)), hlast]; ring

/-- **Two-term recurrence engine on the linear falling basis `(q^{-x}; q)_k`**: the `d = 0`
specialization of `QCalculus.sum_qQuadratic_rec_eq`. -/
theorem sum_qFalling_rec_eq {q : K} (hq : q ≠ 0) (A C : K) (c : ℕ → ℕ → K)
    (n x : ℕ) (hc_gt : ∀ m k, m < k → c m k = 0) (hC0 : n = 0 → C = 0)
    (hstep : ∀ m < n,
      A * (c (n + 1) (m + 1) - c n (m + 1)) + C * (c (n - 1) (m + 1) - c n (m + 1)) =
        (q ^ (m + 1))⁻¹ * (1 - q ^ (m + 1)) * c n (m + 1) - (q ^ m)⁻¹ * c n m)
    (hc0 : A * (c (n + 1) 0 - c n 0) + C * (c (n - 1) 0 - c n 0) = 0)
    (htop : A * c (n + 1) (n + 1) = -(q ^ n)⁻¹ * c n n ∨ (A = 0 ∧ x ≤ n)) :
    let P := fun m y : ℕ ↦ ∑ k ∈ Finset.range (m + 1), c m k * qPochhammer ((q ^ y)⁻¹) q k
    A * (P (n + 1) x - P n x) + C * (P (n - 1) x - P n x) = ((q ^ x)⁻¹ - 1) * P n x := by
  simpa using sum_qQuadratic_rec_eq hq 0 A C c n x hc_gt hC0
    (fun m hm ↦ by simpa using hstep m hm) hc0 htop

end Engines

/-! ### 2. Boundary Normalizations and Coordinate-Degree Symmetries -/

section NormalizationsAndSymmetries

variable {𝕜 : Type*} [NormedField 𝕜]

/-- Boundary evaluation of a general basic hypergeometric series ${}_r\phi_s$ when an upper
parameter equals `1`. -/
theorem basicHypergeom_eq_one_of_one {r s : ℕ} {a : Fin r → 𝕜} (b : Fin s → 𝕜)
    (q z : 𝕜) (i₀ : Fin r) (hi : a i₀ = 1) : basicHypergeom a b q z = 1 := by
  rw [basicHypergeom_def, tsum_eq_single 0]
  · exact basicHypergeomTerm_zero a b q z
  · intro k hk; obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    rw [basicHypergeomTerm_def, Finset.prod_eq_zero (Finset.mem_univ i₀)
      (by rw [hi, TauCeti.qPochhammer_succ']; simp), zero_div, zero_mul, zero_mul]

/-- Boundary evaluation of `${}_2\phi_0` at `a₁ = 1`. -/
@[simp, grind =] theorem phi20_one_left (a₂ q z : 𝕜) : phi20 1 a₂ q z = 1 :=
  basicHypergeom_eq_one_of_one ![] q z 0 rfl

/-- Boundary evaluation of `${}_2\phi_0` at `a₂ = 1`. -/
@[simp, grind =] theorem phi20_one_second (a₁ q z : 𝕜) : phi20 a₁ 1 q z = 1 :=
  basicHypergeom_eq_one_of_one ![] q z 1 rfl

/-- Boundary evaluation of `${}_2\phi_1` at `a₁ = 1`. -/
@[simp, grind =] theorem phi21_one_left (a₂ b q z : 𝕜) : phi21 1 a₂ b q z = 1 :=
  basicHypergeom_eq_one_of_one ![b] q z 0 rfl

/-- Boundary evaluation of `${}_2\phi_1` at `a₂ = 1`. -/
@[simp, grind =] theorem phi21_one_second (a₁ b q z : 𝕜) : phi21 a₁ 1 b q z = 1 :=
  basicHypergeom_eq_one_of_one ![b] q z 1 rfl

/-- Boundary evaluation of `${}_3\phi_2` at `a₁ = 1`. -/
@[simp, grind =] theorem phi32_one_left (a₂ a₃ b₁ b₂ q z : 𝕜) : phi32 1 a₂ a₃ b₁ b₂ q z = 1 :=
  basicHypergeom_eq_one_of_one ![b₁, b₂] q z 0 rfl

/-- Boundary evaluation of `${}_3\phi_2` at `a₂ = 1`. -/
@[simp, grind =] theorem phi32_one_second (a₁ a₃ b₁ b₂ q z : 𝕜) : phi32 a₁ 1 a₃ b₁ b₂ q z = 1 :=
  basicHypergeom_eq_one_of_one ![b₁, b₂] q z 1 rfl

/-- Boundary evaluation of `${}_3\phi_2` at `a₃ = 1`. -/
@[simp, grind =] theorem phi32_one_third (a₁ a₂ b₁ b₂ q z : 𝕜) : phi32 a₁ a₂ 1 b₁ b₂ q z = 1 :=
  basicHypergeom_eq_one_of_one ![b₁, b₂] q z 2 rfl

/-- Boundary evaluation of `${}_4\phi_3` at `a₁ = 1`. -/
@[simp, grind =] theorem phi43_one_left (a₂ a₃ a₄ b₁ b₂ b₃ q z : 𝕜) :
    phi43 1 a₂ a₃ a₄ b₁ b₂ b₃ q z = 1 :=
  basicHypergeom_eq_one_of_one ![b₁, b₂, b₃] q z 0 rfl

/-- Boundary evaluation of `${}_4\phi_3` at `a₂ = 1`. -/
@[simp, grind =] theorem phi43_one_second (a₁ a₃ a₄ b₁ b₂ b₃ q z : 𝕜) :
    phi43 a₁ 1 a₃ a₄ b₁ b₂ b₃ q z = 1 :=
  basicHypergeom_eq_one_of_one ![b₁, b₂, b₃] q z 1 rfl

/-- Boundary evaluation of `${}_4\phi_3` at `a₃ = 1`. -/
@[simp, grind =] theorem phi43_one_third (a₁ a₂ a₄ b₁ b₂ b₃ q z : 𝕜) :
    phi43 a₁ a₂ 1 a₄ b₁ b₂ b₃ q z = 1 :=
  basicHypergeom_eq_one_of_one ![b₁, b₂, b₃] q z 2 rfl

/-- Boundary evaluation of `${}_4\phi_3` at `a₄ = 1`. -/
@[simp, grind =] theorem phi43_one_fourth (a₁ a₂ a₃ b₁ b₂ b₃ q z : 𝕜) :
    phi43 a₁ a₂ a₃ 1 b₁ b₂ b₃ q z = 1 :=
  basicHypergeom_eq_one_of_one ![b₁, b₂, b₃] q z 3 rfl

/-- Self-duality `(n ↔ x)` of the affine $q$-Krawtchouk basic hypergeometric function
`${}_3\phi_2(q^{-n}, q^{-x}, 0; p q, q^{-N}; q, q)`. -/
theorem phi32_affineQKrawtchouk_symm (p q : 𝕜) (N n x : ℕ) :
    phi32 ((q ^ n)⁻¹) ((q ^ x)⁻¹) 0 (p * q) ((q ^ N)⁻¹) q q =
      phi32 ((q ^ x)⁻¹) ((q ^ n)⁻¹) 0 (p * q) ((q ^ N)⁻¹) q q := by
  rw [phi32_eq_tsum, phi32_eq_tsum]; exact tsum_congr fun k ↦ by ring

/-- Transpose duality identifying the dual $q$-Hahn series at `(n, x)` with the $q$-Hahn series at
`(x, n)`. -/
theorem phi32_dualQHahn_eq_qHahn (a b q : 𝕜) (N n x : ℕ) :
    phi32 ((q ^ n)⁻¹) (a * b * q ^ x / q) ((q ^ x)⁻¹) a ((q ^ N)⁻¹) q q =
      phi32 ((q ^ x)⁻¹) (a * b * q ^ x / q) ((q ^ n)⁻¹) a ((q ^ N)⁻¹) q q := by
  rw [phi32_eq_tsum, phi32_eq_tsum]; exact tsum_congr fun k ↦ by ring

/-- Dual symmetry `(n, dtilde) ↔ (x, d)` of the $q$-Racah ${}_4\phi_3$ basic hypergeometric
series. -/
theorem phi43_qRacah_symm (a b c d dtilde q : 𝕜) (n x : ℕ) :
    phi43 ((q ^ n)⁻¹) (dtilde * q ^ n) ((q ^ x)⁻¹) (d * q ^ x) a b c q q =
      phi43 ((q ^ x)⁻¹) (d * q ^ x) ((q ^ n)⁻¹) (dtilde * q ^ n) a b c q q := by
  rw [phi43_eq_tsum, phi43_eq_tsum]; exact tsum_congr fun k ↦ by ring

end NormalizationsAndSymmetries

/-! ### 3. Master Reductions and Polynomial Families -/

section MasterAndFamilies

variable {𝕜 : Type*} [NormedField 𝕜]

private lemma choose_two_succ_eq (k : ℕ) : (k + 1).choose 2 = k.choose 2 + k := by
  rw [Nat.choose_succ_succ' k 1, Nat.choose_one_right, add_comm]

private lemma step_mul_eq_of_div {K : Type*} [Field K] {mu a₀ a₁ d₀ d₁ w₀ w₁ lam : K}
    (hd₁ : d₁ ≠ 0) (heq : mu * (a₁ * w₁) = lam * d₁) :
    mu * ((a₀ * a₁ / (d₀ * d₁)) * (w₀ * w₁)) = lam * ((a₀ / d₀) * w₀) := by
  rw [show (a₀ * a₁ / (d₀ * d₁)) * (w₀ * w₁) = ((a₁ * w₁) / d₁) * ((a₀ / d₀) * w₀) by
    rw [← div_mul_div_comm]; ring, ← mul_assoc,
    show mu * ((a₁ * w₁) / d₁) = lam by rw [mul_div_assoc', div_eq_iff hd₁]; exact heq]

private lemma sum_qQuadratic_diff_of_factor {K : Type*} [Field K] {q : K} (hq : q ≠ 0)
    (σ s₁ s₂ d dtilde : K) (num den f_num δ α γ : ℕ → K) (n x : ℕ)
    (hd0 : 1 - d * q ^ (2 * x) ≠ 0) (hd1 : 1 - d * q ^ (2 * x + 1) ≠ 0)
    (hd_1 : x ≠ 0 → 1 - d * q⁻¹ * q ^ (2 * x) ≠ 0)
    (hnum_succ : ∀ m, num (m + 1) = num m * f_num m)
    (hden_succ : ∀ m < n, den (m + 1) = den m * δ m ∧ δ m ≠ 0)
    (hα_succ : ∀ m, α (m + 1) = α m * γ m)
    (hstep : ∀ m < n,
      -(1 - q ^ (m + 1)) * (q ^ (m + 1))⁻¹ *
          (σ - s₁ * q ^ m + s₂ * (q ^ m) ^ 2 - d * dtilde * q * (q ^ m) ^ 3) *
          (f_num m * γ m) =
        ((1 - q ^ n) * (σ * (q ^ n)⁻¹ - dtilde) - (1 - q ^ m) * (σ * (q ^ m)⁻¹ - dtilde)) * δ m) :
    let u := q ^ x
    let B := -(σ - s₁ * u + s₂ * u ^ 2 - d * dtilde * q * u ^ 3) * (1 - d * u) /
      ((1 - d * q ^ (2 * x)) * (1 - d * q ^ (2 * x + 1)))
    let D := -(1 - u) * (dtilde - s₂ * q⁻¹ * u + s₁ * d * q⁻¹ * u ^ 2 - σ * d ^ 2 * q⁻¹ * u ^ 3) /
      ((1 - d * q⁻¹ * q ^ (2 * x)) * (1 - d * q ^ (2 * x)))
    let P := fun y : ℕ ↦ ∑ k ∈ Finset.range (n + 1),
      ((num k / den k) * α k) * (qPochhammer ((q ^ y)⁻¹) q k * qPochhammer (d * q ^ y) q k)
    B * (P x - P (x + 1)) + D * (P x - P (x - 1)) =
      (1 - q ^ n) * (σ * (q ^ n)⁻¹ - dtilde) * P x :=
  sum_qQuadratic_diff_eq hq σ s₁ s₂ d dtilde (fun k ↦ (num k / den k) * α k) n x hd0 hd1 hd_1
    fun m hm ↦ by
      obtain ⟨hdeq, hdne⟩ := hden_succ m hm
      rw [show (num (m + 1) / den (m + 1)) * α (m + 1) =
          (num m * f_num m / (den m * δ m)) * (α m * γ m) by rw [hnum_succ, hdeq, hα_succ]]
      exact step_mul_eq_of_div hdne (hstep m hm)

private lemma phi21_eq_phi32_zero (a₁ a₂ B₁ q z : 𝕜) :
    phi21 a₁ a₂ B₁ q z = phi32 a₁ 0 a₂ B₁ 0 q z := by
  rw [phi21_eq_tsum, phi32_eq_tsum]
  exact tsum_congr fun k ↦ by rw [TauCeti.qPochhammer_zero_left]; ring

private lemma phi32_eq_phi43_zero (a₁ a₂ a₃ b₁ b₂ q z : 𝕜) :
    phi32 a₁ a₂ a₃ b₁ b₂ q z = phi43 a₁ a₂ a₃ 0 b₁ b₂ 0 q z := by
  rw [phi32_eq_tsum, phi43_eq_tsum]
  exact tsum_congr fun k ↦ by rw [TauCeti.qPochhammer_zero_left]; ring

private lemma phi32_swap23 (a₁ a₂ a₃ b₁ b₂ q z : 𝕜) :
    phi32 a₁ a₂ a₃ b₁ b₂ q z = phi32 a₁ a₃ a₂ b₁ b₂ q z := by
  rw [phi32_eq_tsum, phi32_eq_tsum]; exact tsum_congr fun k ↦ by ring

private lemma phi32_rot123 (a₁ a₂ a₃ b₁ b₂ q z : 𝕜) :
    phi32 a₁ a₂ a₃ b₁ b₂ q z = phi32 a₂ a₃ a₁ b₁ b₂ q z := by
  rw [phi32_eq_tsum, phi32_eq_tsum]; exact tsum_congr fun k ↦ by ring

private lemma phi43_zero_second_eq_phi32 (a₁ a₃ a₄ b₁ b₂ q z : 𝕜) :
    phi43 a₁ 0 a₃ a₄ b₁ b₂ 0 q z = phi32 a₁ a₄ a₃ b₁ b₂ q z := by
  rw [phi43_eq_tsum, phi32_eq_tsum]
  exact tsum_congr fun k ↦ by rw [TauCeti.qPochhammer_zero_left]; ring

private lemma sum_qQuadratic_rec_of_qPow {K : Type*} [Field K] {q : K} (hq : q ≠ 0)
    (d A C : K) (den δ α γ : ℕ → K) (n x : ℕ)
    (hα0 : α 0 = 1) (hα_succ : ∀ m, α (m + 1) = α m * γ m) (hC0 : n = 0 → C = 0)
    (hqn : qPochhammer q q n ≠ 0) (hden_ne : ∀ k ≤ n, den k ≠ 0)
    (hden_succ : ∀ m < n, den (m + 1) = den m * δ m)
    (hstep : ∀ r m, n = r + 1 → m < r + 1 →
      ((1 - (q ^ (r + 2))⁻¹) * (1 - (q ^ (r + 1))⁻¹) * A * q ^ m * q ^ m * q ^ 2 -
        (A + C) * (1 - (q ^ (r + 1))⁻¹) * (1 - (q ^ (r + 1))⁻¹ * q ^ m) * q ^ m * q +
        (1 - (q ^ r)⁻¹ * q ^ m) * (1 - (q ^ (r + 1))⁻¹ * q ^ m) * C) * (γ m * q ^ r) =
      (q ^ (m + 1))⁻¹ * (1 - q ^ (m + 1)) * (1 - d * q ^ (m + 1)) *
        (1 - (q ^ (r + 1))⁻¹) * (1 - (q ^ (r + 1))⁻¹ * q ^ m) * (γ m * q ^ r * q ^ m * q) -
        (1 - (q ^ (r + 1))⁻¹) * δ m)
    (htop : (den (n + 1) ≠ 0 ∧ ∃ δn, den (n + 1) = den n * δn ∧
        (1 - (q ^ (n + 1))⁻¹) * A * γ n * q ^ (2 * n + 1) = -(q ^ n)⁻¹ * δn) ∨
      (A = 0 ∧ x ≤ n)) :
    let P := fun m y : ℕ ↦ ∑ k ∈ Finset.range (m + 1),
      ((qPochhammer ((q ^ m)⁻¹) q k / den k) * (α k * (q ^ m) ^ k)) *
        (qPochhammer ((q ^ y)⁻¹) q k * qPochhammer (d * q ^ y) q k)
    A * (P (n + 1) x - P n x) + C * (P (n - 1) x - P n x) =
      ((q ^ x)⁻¹ - 1) * (1 - d * q ^ x) * P n x := by
  let c : ℕ → ℕ → K := fun m k ↦ (qPochhammer ((q ^ m)⁻¹) q k / den k) * (α k * (q ^ m) ^ k)
  refine sum_qQuadratic_rec_eq hq d A C c n x
    (fun m k hmk ↦ by simp [c, qPochhammer_inv_pow_eq_zero_of_lt hq hmk]) hC0 ?_
    (by simp [c, hα0]) (htop.imp (fun ⟨hden_n1, δn, hden_eq, htop_eq⟩ ↦ by
      apply mul_right_cancel₀ hden_n1; have hden_n := hden_ne n le_rfl
      have hl : A * c (n + 1) (n + 1) * den (n + 1) = (1 - (q ^ (n + 1))⁻¹) * A * γ n *
          q ^ (2 * n + 1) * (qPochhammer ((q ^ n)⁻¹) q n * (α n * (q ^ n) ^ n)) := by
        dsimp [c]; rw [qPochhammer_inv_pow_shift hq n n, hα_succ, ← pow_mul, ← pow_mul,
          show (n + 1) * (n + 1) = n * n + (2 * n + 1) by ring, pow_add]; field_simp; ring
      have hr : -(q ^ n)⁻¹ * c n n * den (n + 1) =
          -(q ^ n)⁻¹ * δn * (qPochhammer ((q ^ n)⁻¹) q n * (α n * (q ^ n) ^ n)) := by
        dsimp [c]; rw [hden_eq]; field_simp
      linear_combination hl - hr + (qPochhammer ((q ^ n)⁻¹) q n * (α n * (q ^ n) ^ n)) * htop_eq)
      id)
  intro m hm; rcases n with _ | r
  · omega
  · simp only [Nat.add_sub_cancel]; have hsc := hstep r m rfl hm
    have hden_m1 := hden_ne (m + 1) (Nat.succ_le_of_lt hm); have hden_m := hden_ne m hm.le
    apply mul_right_cancel₀ (mul_ne_zero hden_m1
      (one_sub_mul_pow_ne_zero_of_lt hm (qPochhammer_inv_pow_ne_zero_of_le hq le_rfl hqn)))
    have hp1 := qPochhammer_inv_pow_shift hq r m
    have hp_m : qPochhammer ((q ^ (r + 1))⁻¹) q m * (1 - (q ^ (r + 1))⁻¹ * q ^ m) =
        (1 - (q ^ (r + 1))⁻¹) * qPochhammer ((q ^ r)⁻¹) q m := by
      rw [← TauCeti.qPochhammer_succ, hp1]
    have hp2 : qPochhammer ((q ^ (r + 2))⁻¹) q (m + 1) * (1 - (q ^ (r + 1))⁻¹ * q ^ m) =
        (1 - (q ^ (r + 2))⁻¹) * (1 - (q ^ (r + 1))⁻¹) * qPochhammer ((q ^ r)⁻¹) q m := by
      rw [qPochhammer_inv_pow_shift hq (r + 1) m, mul_assoc, hp_m, mul_assoc]
    let W := qPochhammer ((q ^ r)⁻¹) q m * (α m * (q ^ r) ^ m)
    have hdiv_m1 : ∀ j, qPochhammer ((q ^ j)⁻¹) q (m + 1) / den (m + 1) *
        (den (m + 1) * (1 - (q ^ (r + 1))⁻¹ * q ^ m)) =
        qPochhammer ((q ^ j)⁻¹) q (m + 1) * (1 - (q ^ (r + 1))⁻¹ * q ^ m) := fun j ↦ by
      rw [← mul_assoc, div_mul_cancel₀ _ hden_m1]
    have t_np1 : A * c (r + 2) (m + 1) * (den (m + 1) * (1 - (q ^ (r + 1))⁻¹ * q ^ m)) =
        (1 - (q ^ (r + 2))⁻¹) * (1 - (q ^ (r + 1))⁻¹) * A * q ^ m * q ^ m * q ^ 2 *
          (γ m * q ^ r) * W := by
      dsimp [c, W]; rw [mul_assoc _ _ (den (m + 1) * _), mul_right_comm (_ / _), hdiv_m1, hp2,
        hα_succ, ← pow_mul, ← pow_mul, show (r + 2) * (m + 1) = r * m + r + m + m + 2 by ring,
        pow_add, pow_add, pow_add, pow_add]; ring
    have t_n : c (r + 1) (m + 1) * (den (m + 1) * (1 - (q ^ (r + 1))⁻¹ * q ^ m)) =
        (1 - (q ^ (r + 1))⁻¹) * (1 - (q ^ (r + 1))⁻¹ * q ^ m) *
          (γ m * q ^ r * q ^ m * q) * W := by
      dsimp [c, W]; rw [mul_right_comm (_ / _), hdiv_m1, hp1, hα_succ, ← pow_mul, ← pow_mul,
        show (r + 1) * (m + 1) = r * m + r + m + 1 by ring, pow_add, pow_add, pow_add, pow_one]
      ring
    have t_nm1 : C * c r (m + 1) * (den (m + 1) * (1 - (q ^ (r + 1))⁻¹ * q ^ m)) =
        (1 - (q ^ r)⁻¹ * q ^ m) * (1 - (q ^ (r + 1))⁻¹ * q ^ m) * C * (γ m * q ^ r) * W := by
      dsimp [c, W]; rw [mul_assoc _ _ (den (m + 1) * _), mul_right_comm (_ / _), hdiv_m1,
        TauCeti.qPochhammer_succ, hα_succ, pow_succ (q ^ r) m]; ring
    have t_m : (q ^ m)⁻¹ * c (r + 1) m * (den (m + 1) * (1 - (q ^ (r + 1))⁻¹ * q ^ m)) =
        (1 - (q ^ (r + 1))⁻¹) * δ m * W := by
      have := pow_ne_zero m hq; dsimp [c, W]; rw [hden_succ m hm]
      rw [show (q ^ m)⁻¹ * (qPochhammer ((q ^ (r + 1))⁻¹) q m / den m *
          (α m * (q ^ (r + 1)) ^ m)) * (den m * δ m * (1 - (q ^ (r + 1))⁻¹ * q ^ m)) =
          (qPochhammer ((q ^ (r + 1))⁻¹) q m * (1 - (q ^ (r + 1))⁻¹ * q ^ m)) *
          δ m * α m * ((q ^ m)⁻¹ * (q ^ (r + 1)) ^ m) * (den m / den m) by ring,
        div_self hden_m, hp_m, pow_succ q r, mul_pow]; field_simp
    linear_combination t_np1 - (A + C) * t_n + t_nm1 -
      (q ^ (m + 1))⁻¹ * (1 - q ^ (m + 1)) * (1 - d * q ^ (m + 1)) * t_n + t_m + W * hsc

private lemma phi32_zpow_master_rec_eq {q d B₁ B₂ Z : 𝕜} (hq : q ≠ 0) (hZ : Z ≠ 0)
    (hbal : B₁ * B₂ = d * Z * q) {n x : ℕ}
    (hqn : qPochhammer q q n ≠ 0) (hB₁n : qPochhammer B₁ q n ≠ 0) (hB₂n : qPochhammer B₂ q n ≠ 0)
    (htop_cond : (qPochhammer q q (n + 1) ≠ 0 ∧ qPochhammer B₁ q (n + 1) ≠ 0 ∧
        qPochhammer B₂ q (n + 1) ≠ 0) ∨
      ((1 - B₁ * q ^ n) * (1 - B₂ * q ^ n) = 0 ∧ x ≤ n)) :
    let P := fun m y : ℕ ↦ phi32 ((q ^ m)⁻¹) (d * q ^ y) ((q ^ y)⁻¹) B₁ B₂ q (Z * q ^ (m + 1))
    let A := (1 - B₁ * q ^ n) * (1 - B₂ * q ^ n) / (Z * q ^ (2 * n + 1))
    let C := (1 - q ^ n) * (1 - Z * q ^ n) / (Z * q ^ (2 * n))
    A * (P (n + 1) x - P n x) + C * (P (n - 1) x - P n x) =
      ((q ^ x)⁻¹ - 1) * (1 - d * q ^ x) * P n x := by
  intro P A C
  let den : ℕ → 𝕜 := fun k ↦ qPochhammer q q k * (qPochhammer B₁ q k * qPochhammer B₂ q k)
  let δ : ℕ → 𝕜 := fun m ↦ (1 - q * q ^ m) * ((1 - B₁ * q ^ m) * (1 - B₂ * q ^ m))
  have hden_s : ∀ m : ℕ, den (m + 1) = den m * δ m := fun m ↦ by
    dsimp [den, δ]; simp only [TauCeti.qPochhammer_succ]; ring
  have hexp : ∀ m y : ℕ, P m y = ∑ k ∈ Finset.range (m + 1),
      ((qPochhammer ((q ^ m)⁻¹) q k / den k) * ((Z * q) ^ k * (q ^ m) ^ k)) *
        (qPochhammer ((q ^ y)⁻¹) q k * qPochhammer (d * q ^ y) q k) := fun m y ↦ by
    dsimp [P, den]; rw [phi32_inv_pow_eq_sum_range hq]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [pow_succ' q m, ← mul_assoc, mul_pow]; ring
  have hBB : ∀ u : 𝕜, (1 - B₁ * u) * (1 - B₂ * u) = 1 - (B₁ + B₂) * u + d * Z * q * u ^ 2 :=
    fun u ↦ by linear_combination u ^ 2 * hbal
  have h := sum_qQuadratic_rec_of_qPow hq d A C den δ (fun k ↦ (Z * q) ^ k) (fun _ ↦ Z * q) n x
    (by simp) (fun m ↦ pow_succ (Z * q) m) (fun hn0 ↦ by simp [C, hn0]) hqn
    (fun k hk ↦ mul_ne_zero (qPochhammer_ne_zero_of_le hk hqn)
      (mul_ne_zero (qPochhammer_ne_zero_of_le hk hB₁n) (qPochhammer_ne_zero_of_le hk hB₂n)))
    (fun m _ ↦ hden_s m) (fun r m hnr _ ↦ by
      subst hnr; have := pow_ne_zero r hq; have := pow_ne_zero m hq; dsimp [A, C, δ]
      rw [hBB (q ^ (r + 1)), hBB (q ^ m), two_mul (r + 1), pow_succ q (r + 1 + (r + 1)),
        pow_add q (r + 1) (r + 1), pow_succ q (r + 1), pow_succ q r, pow_succ q m]
      field_simp; ring)
    (htop_cond.imp (fun ⟨hqn1, hB₁n1, hB₂n1⟩ ↦ ⟨mul_ne_zero hqn1 (mul_ne_zero hB₁n1 hB₂n1), δ n,
      hden_s n, by have := pow_ne_zero n hq; dsimp [A, δ]; rw [pow_succ q (2 * n), two_mul n,
        pow_add q n n, pow_succ q n]; field_simp; ring⟩)
      (fun ⟨hB0, hxn⟩ ↦ ⟨by dsimp [A]; rw [hB0, zero_div], hxn⟩))
  dsimp only at h; rw [hexp (n + 1) x, hexp n x, hexp (n - 1) x]; exact h

private lemma phi32_zpow_master_diff_eq {q d B₁ B₂ w : 𝕜} (hq : q ≠ 0)
    (hbal : B₁ * B₂ = d * w * q) {n x : ℕ} (hqn : qPochhammer q q n ≠ 0)
    (hB₁n : qPochhammer B₁ q n ≠ 0) (hB₂n : qPochhammer B₂ q n ≠ 0)
    (hd0 : 1 - d * q ^ (2 * x) ≠ 0) (hd1 : 1 - d * q ^ (2 * x + 1) ≠ 0)
    (hd_1 : x ≠ 0 → 1 - d * q⁻¹ * q ^ (2 * x) ≠ 0) :
    let P := fun y : ℕ ↦ phi32 ((q ^ n)⁻¹) (d * q ^ y) ((q ^ y)⁻¹) B₁ B₂ q (w * q ^ (n + 1))
    let B := -q ^ x * (1 - B₁ * q ^ x) * (1 - B₂ * q ^ x) * (1 - d * q ^ x) /
      ((1 - d * q ^ (2 * x)) * (1 - d * q ^ (2 * x + 1)))
    let D := (1 - q ^ x) * (w - (B₁ + B₂) * q⁻¹ * q ^ x + d * q⁻¹ * (q ^ x) ^ 2) /
      ((1 - d * q⁻¹ * q ^ (2 * x)) * (1 - d * q ^ (2 * x)))
    B * (P x - P (x + 1)) + D * (P x - P (x - 1)) = w * (1 - q ^ n) * P x := by
  have hexp : ∀ y : ℕ, phi32 ((q ^ n)⁻¹) (d * q ^ y) ((q ^ y)⁻¹) B₁ B₂ q (w * q ^ (n + 1)) =
      ∑ k ∈ Finset.range (n + 1), ((qPochhammer ((q ^ n)⁻¹) q k / (qPochhammer q q k *
          (qPochhammer B₁ q k * qPochhammer B₂ q k))) * (w * q ^ (n + 1)) ^ k) *
        (qPochhammer ((q ^ y)⁻¹) q k * qPochhammer (d * q ^ y) q k) := fun y ↦ by
    rw [phi32_inv_pow_eq_sum_range hq]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  have h := sum_qQuadratic_diff_of_factor hq 0 (-1) (-(B₁ + B₂)) d (-w)
    (fun k ↦ qPochhammer ((q ^ n)⁻¹) q k)
    (fun k ↦ qPochhammer q q k * (qPochhammer B₁ q k * qPochhammer B₂ q k))
    (fun m ↦ 1 - (q ^ n)⁻¹ * q ^ m)
    (fun m ↦ (1 - q * q ^ m) * ((1 - B₁ * q ^ m) * (1 - B₂ * q ^ m)))
    (fun k ↦ (w * q ^ (n + 1)) ^ k) (fun _ ↦ w * q ^ (n + 1)) n x hd0 hd1 hd_1
    (fun m ↦ TauCeti.qPochhammer_succ _ q m)
    (fun m hm ↦ ⟨by simp only [TauCeti.qPochhammer_succ]; ring,
      mul_ne_zero (one_sub_mul_pow_ne_zero_of_lt hm hqn)
        (mul_ne_zero (one_sub_mul_pow_ne_zero_of_lt hm hB₁n)
          (one_sub_mul_pow_ne_zero_of_lt hm hB₂n))⟩)
    (fun m ↦ pow_succ _ m) fun m _ ↦ by
      have := pow_ne_zero m hq; have := pow_ne_zero n hq
      have hB : (1 - B₁ * q ^ m) * (1 - B₂ * q ^ m) =
          1 - (B₁ + B₂) * q ^ m + d * w * q * (q ^ m) ^ 2 := by
        linear_combination (q ^ m) ^ 2 * hbal
      rw [hB, pow_succ q n, pow_succ q m]; field_simp; ring
  dsimp only at h ⊢; rw [hexp x, hexp (x + 1), hexp (x - 1)]
  refine eq_of_bidiag_congr
    (by congr 1; linear_combination -q ^ x * (q ^ x) ^ 2 * (1 - d * q ^ x) * hbal)
    (by congr 1; ring) (by ring) h

private lemma qPochhammer_zero_ne_zero (q : 𝕜) (n : ℕ) : qPochhammer (0 : 𝕜) q n ≠ 0 := by
  rw [TauCeti.qPochhammer_zero_left]; exact one_ne_zero

private lemma phi21_master_diff_eq {q B₁ Z : 𝕜} (hq : q ≠ 0) (hZ : Z ≠ 0) {n : ℕ}
    (hqn : qPochhammer q q n ≠ 0) (hB₁n : qPochhammer B₁ q n ≠ 0) (x : ℕ) :
    let P := fun y : ℕ ↦ phi21 ((q ^ n)⁻¹) ((q ^ y)⁻¹) B₁ q (Z * q ^ (n + 1))
    (-Z⁻¹ * q ^ x * (1 - B₁ * q ^ x)) * (P x - P (x + 1)) +
      ((1 - q ^ x) * (1 - Z⁻¹ * B₁ * q⁻¹ * q ^ x)) * (P x - P (x - 1)) = (1 - q ^ n) * P x := by
  have h := congrArg (Z⁻¹ * ·) (phi32_zpow_master_diff_eq (d := 0) (B₂ := 0) (w := Z) (x := x)
    hq (by ring) hqn hB₁n (qPochhammer_zero_ne_zero q n) (by simp) (by simp) (fun _ ↦ by simp))
  dsimp only at h
  simp only [zero_mul, sub_zero, add_zero, mul_one, ← phi21_eq_phi32_zero, mul_add, ← mul_assoc]
    at h
  refine eq_of_bidiag_congr ?_ ?_ ?_ h <;> field_simp

private lemma phi21_master_rec_eq {q B₁ Z : 𝕜} (hq : q ≠ 0) (hZ : Z ≠ 0) {n x : ℕ}
    (hqn : qPochhammer q q n ≠ 0) (hB₁n : qPochhammer B₁ q n ≠ 0)
    (htop_cond : (qPochhammer q q (n + 1) ≠ 0 ∧ qPochhammer B₁ q (n + 1) ≠ 0) ∨
      (1 - B₁ * q ^ n = 0 ∧ x ≤ n)) :
    let P := fun m y : ℕ ↦ phi21 ((q ^ m)⁻¹) ((q ^ y)⁻¹) B₁ q (Z * q ^ (m + 1))
    let A := (1 - B₁ * q ^ n) / (Z * q ^ (2 * n + 1))
    let C := (1 - q ^ n) * (1 - Z * q ^ n) / (Z * q ^ (2 * n))
    A * (P (n + 1) x - P n x) + C * (P (n - 1) x - P n x) = ((q ^ x)⁻¹ - 1) * P n x := by
  have h := phi32_zpow_master_rec_eq (d := 0) (B₂ := 0) (x := x) hq hZ (by ring) hqn hB₁n
    (qPochhammer_zero_ne_zero q n)
    (htop_cond.imp (fun ⟨h1, h2⟩ ↦ ⟨h1, h2, qPochhammer_zero_ne_zero q (n + 1)⟩)
      (fun ⟨h1, h2⟩ ↦ ⟨by rw [h1, zero_mul], h2⟩))
  dsimp only at h ⊢; simp only [zero_mul, sub_zero, mul_one, ← phi21_eq_phi32_zero] at h; exact h

private lemma phi43_qRacah_master_diff_eq {a b c d dtilde q : 𝕜} (hq : q ≠ 0)
    (habc : a * b * c = d * dtilde * q) {n x : ℕ}
    (hqn : qPochhammer q q n ≠ 0) (han : qPochhammer a q n ≠ 0)
    (hbn : qPochhammer b q n ≠ 0) (hcn : qPochhammer c q n ≠ 0)
    (hd0 : 1 - d * q ^ (2 * x) ≠ 0) (hd1 : 1 - d * q ^ (2 * x + 1) ≠ 0)
    (hd_1 : x ≠ 0 → 1 - d * q⁻¹ * q ^ (2 * x) ≠ 0) :
    let P := fun y : ℕ ↦ phi43 ((q ^ n)⁻¹) (dtilde * q ^ n) ((q ^ y)⁻¹) (d * q ^ y) a b c q q
    let B := -(1 - a * q ^ x) * (1 - b * q ^ x) * (1 - c * q ^ x) * (1 - d * q ^ x) /
      ((1 - d * q ^ (2 * x)) * (1 - d * q ^ (2 * x + 1)))
    let D := -(1 - q ^ x) * (dtilde - (a * b + b * c + c * a) * q⁻¹ * q ^ x +
        (a + b + c) * d * q⁻¹ * (q ^ x) ^ 2 - d ^ 2 * q⁻¹ * (q ^ x) ^ 3) /
      ((1 - d * q⁻¹ * q ^ (2 * x)) * (1 - d * q ^ (2 * x)))
    B * (P x - P (x + 1)) + D * (P x - P (x - 1)) =
      ((q ^ n)⁻¹ - 1) * (1 - dtilde * q ^ n) * P x := by
  have hexp : ∀ y : ℕ, phi43 ((q ^ n)⁻¹) (dtilde * q ^ n) ((q ^ y)⁻¹) (d * q ^ y) a b c q q =
      ∑ k ∈ Finset.range (n + 1),
        ((qPochhammer ((q ^ n)⁻¹) q k * qPochhammer (dtilde * q ^ n) q k /
            (qPochhammer q q k * qPochhammer a q k * qPochhammer b q k * qPochhammer c q k)) *
          q ^ k) * (qPochhammer ((q ^ y)⁻¹) q k * qPochhammer (d * q ^ y) q k) := fun y ↦ by
    rw [phi43_inv_pow_eq_sum_range hq]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  have h := sum_qQuadratic_diff_of_factor hq 1 (a + b + c) (a * b + b * c + c * a) d dtilde
    (fun k ↦ qPochhammer ((q ^ n)⁻¹) q k * qPochhammer (dtilde * q ^ n) q k)
    (fun k ↦ qPochhammer q q k * qPochhammer a q k * qPochhammer b q k * qPochhammer c q k)
    (fun m ↦ (1 - (q ^ n)⁻¹ * q ^ m) * (1 - dtilde * q ^ n * q ^ m))
    (fun m ↦ (1 - q * q ^ m) * (1 - a * q ^ m) * (1 - b * q ^ m) * (1 - c * q ^ m))
    (fun k ↦ q ^ k) (fun _ ↦ q) n x hd0 hd1 hd_1
    (fun m ↦ by simp only [TauCeti.qPochhammer_succ]; ring)
    (fun m hm ↦ ⟨by simp only [TauCeti.qPochhammer_succ]; ring,
      mul_ne_zero (mul_ne_zero (mul_ne_zero (one_sub_mul_pow_ne_zero_of_lt hm hqn)
        (one_sub_mul_pow_ne_zero_of_lt hm han)) (one_sub_mul_pow_ne_zero_of_lt hm hbn))
        (one_sub_mul_pow_ne_zero_of_lt hm hcn)⟩)
    (fun m ↦ pow_succ q m) fun m _ ↦ by
      have := pow_ne_zero m hq; have := pow_ne_zero n hq
      rw [← habc, pow_succ q m]; field_simp; ring
  dsimp only at h ⊢; rw [hexp x, hexp (x + 1), hexp (x - 1)]
  refine eq_of_bidiag_congr (by rw [← habc]; congr 1; ring) (by congr 1; ring) ?_ h
  have := pow_ne_zero n hq; field_simp

private lemma phi32_c0_d0_diff_eq {a b dtilde q : 𝕜} (hq : q ≠ 0) {n : ℕ}
    (hqn : qPochhammer q q n ≠ 0) (han : qPochhammer a q n ≠ 0) (hbn : qPochhammer b q n ≠ 0)
    (x : ℕ) :
    let P := fun y : ℕ ↦ phi32 ((q ^ n)⁻¹) (dtilde * q ^ n) ((q ^ y)⁻¹) a b q q
    (-(1 - a * q ^ x) * (1 - b * q ^ x)) * (P x - P (x + 1)) +
      (-(1 - q ^ x) * (dtilde - a * b * q⁻¹ * q ^ x)) * (P x - P (x - 1)) =
      ((q ^ n)⁻¹ - 1) * (1 - dtilde * q ^ n) * P x := by
  have h := phi43_qRacah_master_diff_eq (a := a) (b := b) (c := 0) (d := 0) (dtilde := dtilde)
    (x := x) hq (by ring) hqn han hbn (qPochhammer_zero_ne_zero q n)
    (by simp) (by simp) (fun _ ↦ by simp)
  dsimp only at h ⊢; simp only [phi32_eq_phi43_zero, zero_mul] at h ⊢
  exact eq_of_bidiag_congr (by ring) (by ring) rfl h

private lemma phi32_c0_dtilde0_diff_eq {a b d q : 𝕜} (hq : q ≠ 0) {n x : ℕ}
    (hqn : qPochhammer q q n ≠ 0) (han : qPochhammer a q n ≠ 0) (hbn : qPochhammer b q n ≠ 0)
    (hd0 : 1 - d * q ^ (2 * x) ≠ 0) (hd1 : 1 - d * q ^ (2 * x + 1) ≠ 0)
    (hd_1 : x ≠ 0 → 1 - d * q⁻¹ * q ^ (2 * x) ≠ 0) :
    let P := fun y : ℕ ↦ phi32 ((q ^ n)⁻¹) (d * q ^ y) ((q ^ y)⁻¹) a b q q
    let B := -(1 - a * q ^ x) * (1 - b * q ^ x) * (1 - d * q ^ x) /
      ((1 - d * q ^ (2 * x)) * (1 - d * q ^ (2 * x + 1)))
    let D := (1 - q ^ x) * q ^ x * q⁻¹ * (a - d * q ^ x) * (b - d * q ^ x) /
      ((1 - d * q⁻¹ * q ^ (2 * x)) * (1 - d * q ^ (2 * x)))
    B * (P x - P (x + 1)) + D * (P x - P (x - 1)) = ((q ^ n)⁻¹ - 1) * P x := by
  have h := phi43_qRacah_master_diff_eq (a := a) (b := b) (c := 0) (d := d) (dtilde := 0)
    (x := x) hq (by ring) hqn han hbn (qPochhammer_zero_ne_zero q n) hd0 hd1 hd_1
  dsimp only at h ⊢; simp only [zero_mul, phi43_zero_second_eq_phi32] at h
  exact eq_of_bidiag_congr (by congr 1; ring) (by congr 1; ring) (by ring) h

/-- Difference equation in `x` for the quantum $q$-Krawtchouk basic hypergeometric polynomials
${}_2\phi_1(q^{-n}, q^{-x}; q^{-N}; q, p q^{n+1})$. -/
theorem phi21_quantumQKrawtchouk_diff_eq {p q : 𝕜} (hq : q ≠ 0) (hp : p ≠ 0) {n N : ℕ}
    (hnN : n ≤ N) (hqN : qPochhammer q q N ≠ 0) (x : ℕ) :
    let P := fun y : ℕ ↦ phi21 ((q ^ n)⁻¹) ((q ^ y)⁻¹) ((q ^ N)⁻¹) q (p * q ^ (n + 1))
    (p⁻¹ * q ^ x * (q ^ x / q ^ N - 1)) * (P x - P (x + 1)) +
      ((1 - q ^ x) * (1 - p⁻¹ * q ^ x / q ^ (N + 1))) * (P x - P (x - 1)) =
      (1 - q ^ n) * P x :=
  eq_of_bidiag_congr (by rw [div_eq_mul_inv]; ring)
    (by rw [pow_succ, div_eq_mul_inv, mul_inv]; ring) rfl
    (phi21_master_diff_eq hq hp (qPochhammer_ne_zero_of_le hnN hqN)
      (qPochhammer_inv_pow_ne_zero_of_le hq hnN hqN) x)

/-- Three-term recurrence in `n` for the quantum $q$-Krawtchouk basic hypergeometric polynomials
${}_2\phi_1(q^{-n}, q^{-x}; q^{-N}; q, p q^{n+1})$. -/
theorem phi21_quantumQKrawtchouk_rec_eq {p q : 𝕜} (hq : q ≠ 0) (hp : p ≠ 0) {n x N : ℕ}
    (hnN : n ≤ N) (hnx : n < N ∨ x ≤ N) (hqN : qPochhammer q q N ≠ 0) :
    let P := fun m y : ℕ ↦ phi21 ((q ^ m)⁻¹) ((q ^ y)⁻¹) ((q ^ N)⁻¹) q (p * q ^ (m + 1))
    let A := (1 - q ^ n / q ^ N) / (p * q ^ (2 * n + 1))
    let C := (1 - q ^ n) * (1 - p * q ^ n) / (p * q ^ (2 * n))
    A * (P (n + 1) x - P n x) + C * (P (n - 1) x - P n x) = ((q ^ x)⁻¹ - 1) * P n x := by
  have htop : (qPochhammer q q (n + 1) ≠ 0 ∧ qPochhammer ((q ^ N)⁻¹) q (n + 1) ≠ 0) ∨
      (1 - (q ^ N)⁻¹ * q ^ n = 0 ∧ x ≤ n) := by
    rcases lt_or_eq_of_le hnN with hlt | rfl
    · exact Or.inl ⟨qPochhammer_ne_zero_of_le hlt hqN,
        qPochhammer_inv_pow_ne_zero_of_le hq hlt hqN⟩
    · rcases hnx with hlt | hxN
      · omega
      · exact Or.inr ⟨by rw [inv_mul_cancel₀ (pow_ne_zero n hq), sub_self], hxN⟩
  exact eq_of_bidiag_congr
    (by rw [show 1 - q ^ n / q ^ N = 1 - (q ^ N)⁻¹ * q ^ n by rw [div_eq_mul_inv, mul_comm]])
    rfl rfl (phi21_master_rec_eq hq hp (qPochhammer_ne_zero_of_le hnN hqN)
      (qPochhammer_inv_pow_ne_zero_of_le hq hnN hqN) htop)

/-- Difference equation in `x` for the $q$-Meixner basic hypergeometric polynomials
${}_2\phi_1(q^{-n}, q^{-x}; b q; q, -c^{-1} q^{n+1})$. -/
theorem phi21_qMeixner_diff_eq {b c q : 𝕜} (hq : q ≠ 0) (hc : c ≠ 0) {n : ℕ}
    (hqn : qPochhammer q q n ≠ 0) (hbn : qPochhammer (b * q) q n ≠ 0) (x : ℕ) :
    let P := fun y : ℕ ↦ phi21 ((q ^ n)⁻¹) ((q ^ y)⁻¹) (b * q) q (-c⁻¹ * q ^ (n + 1))
    (c * q ^ x * (1 - b * q ^ (x + 1))) * (P x - P (x + 1)) +
      ((1 - q ^ x) * (1 + b * c * q ^ x)) * (P x - P (x - 1)) = (1 - q ^ n) * P x :=
  eq_of_bidiag_congr (by rw [neg_inv, neg_neg, inv_inv, pow_succ]; ring)
    (by field_simp; ring) rfl
    (phi21_master_diff_eq hq (neg_ne_zero.mpr (inv_ne_zero hc)) hqn hbn x)

/-- Three-term recurrence in `n` for the $q$-Meixner basic hypergeometric polynomials
${}_2\phi_1(q^{-n}, q^{-x}; b q; q, -c^{-1} q^{n+1})$. -/
theorem phi21_qMeixner_rec_eq {b c q : 𝕜} (hq : q ≠ 0) (hc : c ≠ 0) {n : ℕ}
    (hqn1 : qPochhammer q q (n + 1) ≠ 0) (hbn1 : qPochhammer (b * q) q (n + 1) ≠ 0) (x : ℕ) :
    let P := fun m y : ℕ ↦ phi21 ((q ^ m)⁻¹) ((q ^ y)⁻¹) (b * q) q (-c⁻¹ * q ^ (m + 1))
    let A := -c * (1 - b * q ^ (n + 1)) / q ^ (2 * n + 1)
    let C := -(1 - q ^ n) * (c + q ^ n) / q ^ (2 * n)
    A * (P (n + 1) x - P n x) + C * (P (n - 1) x - P n x) = ((q ^ x)⁻¹ - 1) * P n x := by
  have := pow_ne_zero (2 * n) hq; have := pow_ne_zero (2 * n + 1) hq
  exact eq_of_bidiag_congr (by rw [pow_succ q n]; field_simp) (by field_simp; ring) rfl
    (phi21_master_rec_eq (x := x) hq (neg_ne_zero.mpr (inv_ne_zero hc))
      (qPochhammer_ne_zero_of_le (Nat.le_succ n) hqn1)
      (qPochhammer_ne_zero_of_le (Nat.le_succ n) hbn1) (Or.inl ⟨hqn1, hbn1⟩))

/-- Difference equation in `x` for the $q$-Charlier basic hypergeometric polynomials
${}_2\phi_1(q^{-n}, q^{-x}; 0; q, -a^{-1} q^{n+1})$. -/
theorem phi21_qCharlier_diff_eq {a q : 𝕜} (hq : q ≠ 0) (ha : a ≠ 0) {n : ℕ}
    (hqn : qPochhammer q q n ≠ 0) (x : ℕ) :
    let P := fun y : ℕ ↦ phi21 ((q ^ n)⁻¹) ((q ^ y)⁻¹) 0 q (-a⁻¹ * q ^ (n + 1))
    (a * q ^ x) * (P x - P (x + 1)) + (1 - q ^ x) * (P x - P (x - 1)) = (1 - q ^ n) * P x := by
  simpa using phi21_qMeixner_diff_eq (b := 0) hq ha hqn
    (by simp [TauCeti.qPochhammer_zero_left]) x

/-- Three-term recurrence in `n` for the $q$-Charlier basic hypergeometric polynomials
${}_2\phi_1(q^{-n}, q^{-x}; 0; q, -a^{-1} q^{n+1})$. -/
theorem phi21_qCharlier_rec_eq {a q : 𝕜} (hq : q ≠ 0) (ha : a ≠ 0) {n : ℕ}
    (hqn1 : qPochhammer q q (n + 1) ≠ 0) (x : ℕ) :
    let P := fun m y : ℕ ↦ phi21 ((q ^ m)⁻¹) ((q ^ y)⁻¹) 0 q (-a⁻¹ * q ^ (m + 1))
    let A := -a / q ^ (2 * n + 1)
    let C := -(1 - q ^ n) * (a + q ^ n) / q ^ (2 * n)
    A * (P (n + 1) x - P n x) + C * (P (n - 1) x - P n x) = ((q ^ x)⁻¹ - 1) * P n x := by
  simpa using phi21_qMeixner_rec_eq (b := 0) hq ha hqn1
    (by simp [TauCeti.qPochhammer_zero_left]) x

/-- Difference equation in `x` for the Al-Salam--Carlitz II basic hypergeometric polynomials
${}_2\phi_0(q^{-n}, q^{-x}; -; q, a^{-1} q^n)$. -/
theorem phi20_alSalamCarlitzII_diff_eq {a q : 𝕜} (hq : q ≠ 0) (ha : a ≠ 0) {n : ℕ}
    (hqn : qPochhammer q q n ≠ 0) (x : ℕ) :
    let P := fun y : ℕ ↦ phi20 ((q ^ n)⁻¹) ((q ^ y)⁻¹) q (a⁻¹ * q ^ n)
    (a * q ^ (2 * x + 1)) * (P x - P (x + 1)) +
      ((1 - q ^ x) * (1 - a * q ^ x)) * (P x - P (x - 1)) = (1 - q ^ n) * P x := by
  have hexp : ∀ y : ℕ, phi20 ((q ^ n)⁻¹) ((q ^ y)⁻¹) q (a⁻¹ * q ^ n) =
      ∑ k ∈ Finset.range (n + 1),
        ((qPochhammer ((q ^ n)⁻¹) q k / qPochhammer q q k) *
          (((-1 : 𝕜) ^ k * (q ^ (k.choose 2))⁻¹) * (a⁻¹ * q ^ n) ^ k)) *
        (qPochhammer ((q ^ y)⁻¹) q k * qPochhammer (0 * q ^ y) q k) := fun y ↦ by
    rw [phi20_inv_pow_eq_sum_range hq]; exact Finset.sum_congr rfl fun k _ ↦ by
      rw [zero_mul, TauCeti.qPochhammer_zero_left, mul_one]; ring
  have h := sum_qQuadratic_diff_of_factor hq 0 0 (-a * q) 0 (-1)
    (fun k ↦ qPochhammer ((q ^ n)⁻¹) q k) (fun k ↦ qPochhammer q q k)
    (fun m ↦ 1 - (q ^ n)⁻¹ * q ^ m) (fun m ↦ 1 - q * q ^ m)
    (fun k ↦ ((-1 : 𝕜) ^ k * (q ^ (k.choose 2))⁻¹) * (a⁻¹ * q ^ n) ^ k)
    (fun k ↦ -(q ^ k)⁻¹ * (a⁻¹ * q ^ n)) n x (by simp) (by simp) (fun _ ↦ by simp)
    (fun m ↦ TauCeti.qPochhammer_succ _ q m)
    (fun m hm ↦ ⟨TauCeti.qPochhammer_succ q q m, one_sub_mul_pow_ne_zero_of_lt hm hqn⟩)
    (fun m ↦ by rw [pow_succ (-1 : 𝕜) m, choose_two_succ_eq m, pow_add q _ m, mul_inv,
      pow_succ (a⁻¹ * q ^ n) m]; ring)
    fun m _ ↦ by have := pow_ne_zero m hq; have := pow_ne_zero n hq
                 rw [pow_succ q m]; field_simp; ring
  dsimp only at h ⊢; rw [hexp x, hexp (x + 1), hexp (x - 1)]
  exact eq_of_bidiag_congr (by rw [two_mul, pow_add, pow_succ]; ring)
    (by rw [mul_assoc (-a) q q⁻¹, mul_inv_cancel₀ hq, mul_one]; ring) (by ring) h

/-- Three-term recurrence in `n` for the Al-Salam--Carlitz II basic hypergeometric polynomials
${}_2\phi_0(q^{-n}, q^{-x}; -; q, a^{-1} q^n)$. -/
theorem phi20_alSalamCarlitzII_rec_eq {a q : 𝕜} (hq : q ≠ 0) (ha : a ≠ 0) {n : ℕ}
    (hqn1 : qPochhammer q q (n + 1) ≠ 0) (x : ℕ) :
    let P := fun m y : ℕ ↦ phi20 ((q ^ m)⁻¹) ((q ^ y)⁻¹) q (a⁻¹ * q ^ m)
    (-a * (q ^ n)⁻¹) * (P (n + 1) x - P n x) + (1 - (q ^ n)⁻¹) * (P (n - 1) x - P n x) =
      ((q ^ x)⁻¹ - 1) * P n x := by
  let α : ℕ → 𝕜 := fun k ↦ (-1 : 𝕜) ^ k * (q ^ (k.choose 2))⁻¹ * a⁻¹ ^ k
  have hexp : ∀ m y : ℕ, phi20 ((q ^ m)⁻¹) ((q ^ y)⁻¹) q (a⁻¹ * q ^ m) =
      ∑ k ∈ Finset.range (m + 1),
        ((qPochhammer ((q ^ m)⁻¹) q k / qPochhammer q q k) * (α k * (q ^ m) ^ k)) *
        (qPochhammer ((q ^ y)⁻¹) q k * qPochhammer (0 * q ^ y) q k) := fun m y ↦ by
    dsimp [α]; rw [phi20_inv_pow_eq_sum_range hq]; exact Finset.sum_congr rfl fun k _ ↦ by
      rw [zero_mul, TauCeti.qPochhammer_zero_left, mul_one, mul_pow]; ring
  have hqn := qPochhammer_ne_zero_of_le (Nat.le_succ n) hqn1
  have h := sum_qQuadratic_rec_of_qPow hq 0 (-a * (q ^ n)⁻¹) (1 - (q ^ n)⁻¹)
    (fun k ↦ qPochhammer q q k) (fun m ↦ 1 - q * q ^ m) α (fun m ↦ -(q ^ m)⁻¹ * a⁻¹) n x
    (by simp [α]) (fun m ↦ by dsimp [α]; rw [pow_succ (-1 : 𝕜) m, choose_two_succ_eq m,
      pow_add q _ m, mul_inv, pow_succ a⁻¹ m]; ring)
    (fun hn0 ↦ by simp [hn0]) hqn (fun k hk ↦ qPochhammer_ne_zero_of_le hk hqn)
    (fun m _ ↦ TauCeti.qPochhammer_succ q q m)
    (fun r m hnr _ ↦ by
      subst hnr; have := pow_ne_zero r hq; have := pow_ne_zero m hq
      rw [pow_succ q (r + 1), pow_succ q r, pow_succ q m]; field_simp; ring)
    (Or.inl ⟨hqn1, 1 - q * q ^ n, TauCeti.qPochhammer_succ q q n, by
      have := pow_ne_zero n hq
      rw [two_mul n, pow_succ q (n + n), pow_add q n n, pow_succ q n]; field_simp; ring⟩)
  dsimp only at h ⊢; rw [hexp (n + 1) x, hexp n x, hexp (n - 1) x]; simpa using h

/-- Difference equation in `x` for the affine $q$-Krawtchouk basic hypergeometric polynomials
${}_3\phi_2(q^{-n}, q^{-x}, 0; p q, q^{-N}; q, q)$. -/
theorem phi32_affineQKrawtchouk_diff_eq {p q : 𝕜} (hq : q ≠ 0) {n N : ℕ} (hnN : n ≤ N)
    (hqN : qPochhammer q q N ≠ 0) (hpn : qPochhammer (p * q) q n ≠ 0) (x : ℕ) :
    let P := fun y : ℕ ↦ phi32 ((q ^ n)⁻¹) ((q ^ y)⁻¹) 0 (p * q) ((q ^ N)⁻¹) q q
    ((q ^ x / q ^ N - 1) * (1 - p * q ^ (x + 1))) * (P x - P (x + 1)) +
      (p * (q ^ x / q ^ N) * (1 - q ^ x)) * (P x - P (x - 1)) = ((q ^ n)⁻¹ - 1) * P x := by
  have h := phi32_c0_d0_diff_eq (a := p * q) (b := (q ^ N)⁻¹) (dtilde := 0) hq
    (qPochhammer_ne_zero_of_le hnN hqN) hpn (qPochhammer_inv_pow_ne_zero_of_le hq hnN hqN) x
  dsimp only at h ⊢; simp only [zero_mul, phi32_swap23 _ 0 ((q ^ _)⁻¹) _ _ q q] at h ⊢
  exact eq_of_bidiag_congr (by rw [pow_succ q x, div_eq_mul_inv]; ring)
    (by field_simp; ring) (by ring) h

/-- Dual three-term recurrence in `n` for the affine $q$-Krawtchouk basic hypergeometric
polynomials ${}_3\phi_2(q^{-n}, q^{-x}, 0; p q, q^{-N}; q, q)$, deduced via `(n ↔ x)`
self-duality. -/
theorem phi32_affineQKrawtchouk_rec_eq {p q : 𝕜} (hq : q ≠ 0) {x N : ℕ} (hxN : x ≤ N)
    (hqN : qPochhammer q q N ≠ 0) (hpx : qPochhammer (p * q) q x ≠ 0) (n : ℕ) :
    let P := fun m y : ℕ ↦ phi32 ((q ^ m)⁻¹) ((q ^ y)⁻¹) 0 (p * q) ((q ^ N)⁻¹) q q
    (-(q ^ n / q ^ N - 1) * (1 - p * q ^ (n + 1))) * (P (n + 1) x - P n x) +
      (-p * (q ^ n / q ^ N) * (1 - q ^ n)) * (P (n - 1) x - P n x) = ((q ^ x)⁻¹ - 1) * P n x := by
  have h := phi32_affineQKrawtchouk_diff_eq hq hxN hqN hpx n
  dsimp only at h ⊢; simp only [phi32_affineQKrawtchouk_symm p q N _ x]
  exact rec_of_dual_diff (by ring) (by ring) rfl h

/-- Difference equation in `x` for the $q$-Krawtchouk basic hypergeometric polynomials
${}_3\phi_2(q^{-n}, q^{-x}, -p q^n; q^{-N}, 0; q, q)$. -/
theorem phi32_qKrawtchouk_diff_eq {p q : 𝕜} (hq : q ≠ 0) {n N : ℕ} (hnN : n ≤ N)
    (hqN : qPochhammer q q N ≠ 0) (x : ℕ) :
    let P := fun y : ℕ ↦ phi32 ((q ^ n)⁻¹) ((q ^ y)⁻¹) (-p * q ^ n) ((q ^ N)⁻¹) 0 q q
    (q ^ x / q ^ N - 1) * (P x - P (x + 1)) + (p * (1 - q ^ x)) * (P x - P (x - 1)) =
      ((q ^ n)⁻¹ - 1) * (1 + p * q ^ n) * P x := by
  have h := phi32_c0_d0_diff_eq (a := (q ^ N)⁻¹) (b := 0) (dtilde := -p) hq
    (qPochhammer_ne_zero_of_le hnN hqN) (qPochhammer_inv_pow_ne_zero_of_le hq hnN hqN)
    (qPochhammer_zero_ne_zero q n) x
  dsimp only at h ⊢; simp only [phi32_swap23 _ ((q ^ _)⁻¹) _ _ _ q q]
  exact eq_of_bidiag_congr (by rw [div_eq_mul_inv]; ring) (by ring) (by ring) h

/-- Three-term recurrence in `n` for the $q$-Krawtchouk basic hypergeometric polynomials
${}_3\phi_2(q^{-n}, q^{-x}, -p q^n; q^{-N}, 0; q, q)$. -/
theorem phi32_qKrawtchouk_rec_eq {p q : 𝕜} (hq : q ≠ 0) {n x N : ℕ} (hxN : x ≤ N)
    (hqN : qPochhammer q q N ≠ 0)
    (hp0 : 1 + p * q ^ (2 * n) ≠ 0) (hp1 : 1 + p * q ^ (2 * n + 1) ≠ 0)
    (hp_1 : n ≠ 0 → 1 + p * q⁻¹ * q ^ (2 * n) ≠ 0) :
    let P := fun m y : ℕ ↦ phi32 ((q ^ m)⁻¹) ((q ^ y)⁻¹) (-p * q ^ m) ((q ^ N)⁻¹) 0 q q
    let A := (1 - q ^ n / q ^ N) * (1 + p * q ^ n) /
      ((1 + p * q ^ (2 * n)) * (1 + p * q ^ (2 * n + 1)))
    let C := -p * q⁻¹ * (q ^ N)⁻¹ * q ^ (2 * n) * (1 + p * q ^ (n + N)) * (1 - q ^ n) /
      ((1 + p * q⁻¹ * q ^ (2 * n)) * (1 + p * q ^ (2 * n)))
    A * (P (n + 1) x - P n x) + C * (P (n - 1) x - P n x) = ((q ^ x)⁻¹ - 1) * P n x := by
  have h := phi32_c0_dtilde0_diff_eq (a := (q ^ N)⁻¹) (b := 0) (d := -p) (n := x) (x := n) hq
    (qPochhammer_ne_zero_of_le hxN hqN) (qPochhammer_inv_pow_ne_zero_of_le hq hxN hqN)
    (qPochhammer_zero_ne_zero q x) (by rwa [show 1 - -p * q ^ (2 * n) = 1 + p * q ^ (2 * n) by
      ring]) (by rwa [show 1 - -p * q ^ (2 * n + 1) = 1 + p * q ^ (2 * n + 1) by ring])
    (fun hn0 ↦ by rw [show 1 - -p * q⁻¹ * q ^ (2 * n) = 1 + p * q⁻¹ * q ^ (2 * n) by ring]
                  exact hp_1 hn0)
  dsimp only at h ⊢; simp only [phi32_rot123 ((q ^ _)⁻¹) ((q ^ x)⁻¹) _ _ _ q q]
  refine rec_of_dual_diff ?_ ?_ rfl h
  · rw [div_eq_mul_inv (q ^ n) (q ^ N), ← neg_div]; congr 1 <;> ring
  · rw [← neg_div]; congr 1
    · have := pow_ne_zero N hq; rw [two_mul n, pow_add q n n, pow_add q n N]; field_simp; ring
    · ring

/-- Difference equation in `x` for the $q$-Hahn basic hypergeometric polynomials
${}_3\phi_2(q^{-n}, a b q^{n-1}, q^{-x}; a, q^{-N}; q, q)$. -/
theorem phi32_qHahn_diff_eq {a b q : 𝕜} (hq : q ≠ 0) {n N : ℕ} (hnN : n ≤ N)
    (hqN : qPochhammer q q N ≠ 0) (han : qPochhammer a q n ≠ 0) (x : ℕ) :
    let P := fun y : ℕ ↦ phi32 ((q ^ n)⁻¹) (a * b * q ^ n / q) ((q ^ y)⁻¹) a ((q ^ N)⁻¹) q q
    ((1 - a * q ^ x) * (q ^ x / q ^ N - 1)) * (P x - P (x + 1)) +
      (a * q⁻¹ * (1 - q ^ x) * (q ^ x / q ^ N - b)) * (P x - P (x - 1)) =
      ((q ^ n)⁻¹ - 1) * (1 - a * b * q ^ n / q) * P x := by
  have h := phi32_c0_d0_diff_eq (a := a) (b := (q ^ N)⁻¹) (dtilde := a * b / q) hq
    (qPochhammer_ne_zero_of_le hnN hqN) han (qPochhammer_inv_pow_ne_zero_of_le hq hnN hqN) x
  dsimp only at h ⊢; simp only [show a * b * q ^ n / q = (a * b / q) * q ^ n by ring]
  exact eq_of_bidiag_congr (by rw [div_eq_mul_inv]; ring)
    (by rw [div_eq_mul_inv (q ^ x) (q ^ N), div_eq_mul_inv (a * b) q]; ring) rfl h

/-- Difference equation in `x` for the balanced $q$-Racah ${}_4\phi_3$ basic hypergeometric
polynomials ${}_4\phi_3(q^{-n}, \tilde d q^n, q^{-x}, d q^x; a, b, c; q, q)$ under the balance
relation $a b c = d \tilde d q$. -/
theorem phi43_qRacah_diff_eq {a b c d dtilde q : 𝕜} (hq : q ≠ 0) (hd : d ≠ 0)
    (habc : a * b * c = d * dtilde * q) {n x : ℕ}
    (hqn : qPochhammer q q n ≠ 0) (han : qPochhammer a q n ≠ 0)
    (hbn : qPochhammer b q n ≠ 0) (hcn : qPochhammer c q n ≠ 0)
    (hd0 : 1 - d * q ^ (2 * x) ≠ 0) (hd1 : 1 - d * q ^ (2 * x + 1) ≠ 0)
    (hd_1 : x ≠ 0 → 1 - d * q⁻¹ * q ^ (2 * x) ≠ 0) :
    let P := fun y : ℕ ↦ phi43 ((q ^ n)⁻¹) (dtilde * q ^ n) ((q ^ y)⁻¹) (d * q ^ y) a b c q q
    let B := -(1 - a * q ^ x) * (1 - b * q ^ x) * (1 - c * q ^ x) * (1 - d * q ^ x) /
      ((1 - d * q ^ (2 * x)) * (1 - d * q ^ (2 * x + 1)))
    let D := -(1 - q ^ x) * (a - d * q ^ x) * (b - d * q ^ x) * (c - d * q ^ x) /
      (d * q * (1 - d * q⁻¹ * q ^ (2 * x)) * (1 - d * q ^ (2 * x)))
    B * (P x - P (x + 1)) + D * (P x - P (x - 1)) =
      ((q ^ n)⁻¹ - 1) * (1 - dtilde * q ^ n) * P x := by
  refine eq_of_bidiag_congr rfl ?_ rfl
    (phi43_qRacah_master_diff_eq hq habc hqn han hbn hcn hd0 hd1 hd_1)
  have hdtilde' : dtilde = a * b * c * d⁻¹ * q⁻¹ := by rw [habc]; field_simp
  rw [hdtilde']; field_simp; ring

/-- Dual three-term recurrence in `n` for the balanced $q$-Racah ${}_4\phi_3$ basic hypergeometric
polynomials, deduced from `QCalculus.phi43_qRacah_diff_eq` via `(n, dtilde) ↔ (x, d)` symmetry. -/
theorem phi43_qRacah_rec_eq {a b c d dtilde q : 𝕜} (hq : q ≠ 0) (hdtilde : dtilde ≠ 0)
    (habc : a * b * c = d * dtilde * q) {n x : ℕ}
    (hqx : qPochhammer q q x ≠ 0) (hax : qPochhammer a q x ≠ 0)
    (hbx : qPochhammer b q x ≠ 0) (hcx : qPochhammer c q x ≠ 0)
    (hd0 : 1 - dtilde * q ^ (2 * n) ≠ 0) (hd1 : 1 - dtilde * q ^ (2 * n + 1) ≠ 0)
    (hd_1 : n ≠ 0 → 1 - dtilde * q⁻¹ * q ^ (2 * n) ≠ 0) :
    let P := fun m y : ℕ ↦ phi43 ((q ^ m)⁻¹) (dtilde * q ^ m) ((q ^ y)⁻¹) (d * q ^ y) a b c q q
    let A := (1 - a * q ^ n) * (1 - b * q ^ n) * (1 - c * q ^ n) * (1 - dtilde * q ^ n) /
      ((1 - dtilde * q ^ (2 * n)) * (1 - dtilde * q ^ (2 * n + 1)))
    let C := (1 - q ^ n) * (a - dtilde * q ^ n) * (b - dtilde * q ^ n) * (c - dtilde * q ^ n) /
      (dtilde * q * (1 - dtilde * q⁻¹ * q ^ (2 * n)) * (1 - dtilde * q ^ (2 * n)))
    A * (P (n + 1) x - P n x) + C * (P (n - 1) x - P n x) =
      ((q ^ x)⁻¹ - 1) * (1 - d * q ^ x) * P n x := by
  have h := phi43_qRacah_diff_eq (d := dtilde) (dtilde := d) hq hdtilde
    (by linear_combination habc) hqx hax hbx hcx hd0 hd1 hd_1
  dsimp only at h ⊢; simp only [phi43_qRacah_symm a b c d dtilde q _ x]
  exact rec_of_dual_diff (by rw [← neg_div]; congr 1; ring)
    (by rw [← neg_div]; congr 1; ring) rfl h

/-- Finite-grid `{0, ..., N}` specialization (`c = (q ^ N)⁻¹`,
`dtilde = a * b * (q ^ N)⁻¹ / (d * q)`) of the $q$-Racah difference equation in `x`. -/
theorem phi43_qRacah_inv_pow_diff_eq {a b d q : 𝕜} (hq : q ≠ 0) (hd : d ≠ 0) {n x N : ℕ}
    (hnN : n ≤ N) (hqN : qPochhammer q q N ≠ 0)
    (han : qPochhammer a q n ≠ 0) (hbn : qPochhammer b q n ≠ 0)
    (hd0 : 1 - d * q ^ (2 * x) ≠ 0) (hd1 : 1 - d * q ^ (2 * x + 1) ≠ 0)
    (hd_1 : x ≠ 0 → 1 - d * q⁻¹ * q ^ (2 * x) ≠ 0) :
    let dtilde := a * b * (q ^ N)⁻¹ / (d * q)
    let P := fun y : ℕ ↦
      phi43 ((q ^ n)⁻¹) (dtilde * q ^ n) ((q ^ y)⁻¹) (d * q ^ y) a b ((q ^ N)⁻¹) q q
    let B := -(1 - a * q ^ x) * (1 - b * q ^ x) * (1 - (q ^ N)⁻¹ * q ^ x) * (1 - d * q ^ x) /
      ((1 - d * q ^ (2 * x)) * (1 - d * q ^ (2 * x + 1)))
    let D := -(1 - q ^ x) * (a - d * q ^ x) * (b - d * q ^ x) * ((q ^ N)⁻¹ - d * q ^ x) /
      (d * q * (1 - d * q⁻¹ * q ^ (2 * x)) * (1 - d * q ^ (2 * x)))
    B * (P x - P (x + 1)) + D * (P x - P (x - 1)) =
      ((q ^ n)⁻¹ - 1) * (1 - dtilde * q ^ n) * P x :=
  phi43_qRacah_diff_eq hq hd (by have := pow_ne_zero N hq; field_simp)
    (qPochhammer_ne_zero_of_le hnN hqN) han hbn (qPochhammer_inv_pow_ne_zero_of_le hq hnN hqN)
    hd0 hd1 hd_1

/-- Finite-grid `{0, ..., N}` specialization (`c = (q ^ N)⁻¹`,
`dtilde = a * b * (q ^ N)⁻¹ / (d * q)`) of the $q$-Racah dual three-term recurrence in `n`. -/
theorem phi43_qRacah_inv_pow_rec_eq {a b d q : 𝕜} (hq : q ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0)
    (hd : d ≠ 0) {n x N : ℕ} (hxN : x ≤ N) (hqN : qPochhammer q q N ≠ 0)
    (hax : qPochhammer a q x ≠ 0) (hbx : qPochhammer b q x ≠ 0)
    (hd0 : 1 - (a * b * (q ^ N)⁻¹ / (d * q)) * q ^ (2 * n) ≠ 0)
    (hd1 : 1 - (a * b * (q ^ N)⁻¹ / (d * q)) * q ^ (2 * n + 1) ≠ 0)
    (hd_1 : n ≠ 0 → 1 - (a * b * (q ^ N)⁻¹ / (d * q)) * q⁻¹ * q ^ (2 * n) ≠ 0) :
    let dtilde := a * b * (q ^ N)⁻¹ / (d * q)
    let P := fun m y : ℕ ↦
      phi43 ((q ^ m)⁻¹) (dtilde * q ^ m) ((q ^ y)⁻¹) (d * q ^ y) a b ((q ^ N)⁻¹) q q
    let A := (1 - a * q ^ n) * (1 - b * q ^ n) * (1 - (q ^ N)⁻¹ * q ^ n) * (1 - dtilde * q ^ n) /
      ((1 - dtilde * q ^ (2 * n)) * (1 - dtilde * q ^ (2 * n + 1)))
    let C := (1 - q ^ n) * (a - dtilde * q ^ n) * (b - dtilde * q ^ n) *
      ((q ^ N)⁻¹ - dtilde * q ^ n) /
      (dtilde * q * (1 - dtilde * q⁻¹ * q ^ (2 * n)) * (1 - dtilde * q ^ (2 * n)))
    A * (P (n + 1) x - P n x) + C * (P (n - 1) x - P n x) =
      ((q ^ x)⁻¹ - 1) * (1 - d * q ^ x) * P n x :=
  phi43_qRacah_rec_eq hq
    (div_ne_zero (mul_ne_zero (mul_ne_zero ha hb) (inv_ne_zero (pow_ne_zero N hq)))
      (mul_ne_zero hd hq))
    (by have := pow_ne_zero N hq; field_simp)
    (qPochhammer_ne_zero_of_le hxN hqN) hax hbx (qPochhammer_inv_pow_ne_zero_of_le hq hxN hqN)
    hd0 hd1 hd_1

/-- Difference equation in `x` for the dual $q$-Hahn basic hypergeometric polynomials
${}_3\phi_2(q^{-n}, a b q^{x-1}, q^{-x}; a, q^{-N}; q, q)$. -/
theorem phi32_dualQHahn_diff_eq {a b q : 𝕜} (hq : q ≠ 0) {n x N : ℕ} (hnN : n ≤ N)
    (hqN : qPochhammer q q N ≠ 0) (han : qPochhammer a q n ≠ 0)
    (hd0 : 1 - (a * b / q) * q ^ (2 * x) ≠ 0) (hd1 : 1 - (a * b / q) * q ^ (2 * x + 1) ≠ 0)
    (hd_1 : x ≠ 0 → 1 - (a * b / q) * q⁻¹ * q ^ (2 * x) ≠ 0) :
    let d := a * b / q
    let P := fun y : ℕ ↦ phi32 ((q ^ n)⁻¹) (a * b * q ^ y / q) ((q ^ y)⁻¹) a ((q ^ N)⁻¹) q q
    let B := -(1 - a * q ^ x) * (1 - q ^ x / q ^ N) * (1 - d * q ^ x) /
      ((1 - d * q ^ (2 * x)) * (1 - d * q ^ (2 * x + 1)))
    let D := (1 - q ^ x) * q ^ x * q⁻¹ * (a - d * q ^ x) * ((q ^ N)⁻¹ - d * q ^ x) /
      ((1 - d * q⁻¹ * q ^ (2 * x)) * (1 - d * q ^ (2 * x)))
    B * (P x - P (x + 1)) + D * (P x - P (x - 1)) = ((q ^ n)⁻¹ - 1) * P x := by
  have h := phi32_c0_dtilde0_diff_eq (a := a) (b := (q ^ N)⁻¹) (d := a * b / q) hq
    (qPochhammer_ne_zero_of_le hnN hqN) han (qPochhammer_inv_pow_ne_zero_of_le hq hnN hqN)
    hd0 hd1 hd_1
  dsimp only at h ⊢
  simp only [show ∀ y : ℕ, a * b * q ^ y / q = (a * b / q) * q ^ y from fun y ↦ by ring]
  rwa [show 1 - q ^ x / q ^ N = 1 - (q ^ N)⁻¹ * q ^ x by rw [div_eq_mul_inv, mul_comm]]

/-- Dual three-term recurrence in `n` for the dual $q$-Hahn basic hypergeometric polynomials,
deduced from `QCalculus.phi32_qHahn_diff_eq` via `QCalculus.phi32_dualQHahn_eq_qHahn`. -/
theorem phi32_dualQHahn_rec_eq {a b q : 𝕜} (hq : q ≠ 0) {x N : ℕ} (hxN : x ≤ N)
    (hqN : qPochhammer q q N ≠ 0) (hax : qPochhammer a q x ≠ 0) (n : ℕ) :
    let P := fun m y : ℕ ↦ phi32 ((q ^ m)⁻¹) (a * b * q ^ y / q) ((q ^ y)⁻¹) a ((q ^ N)⁻¹) q q
    (-(1 - a * q ^ n) * (q ^ n / q ^ N - 1)) * (P (n + 1) x - P n x) +
      (-a * q⁻¹ * (1 - q ^ n) * (q ^ n / q ^ N - b)) * (P (n - 1) x - P n x) =
      ((q ^ x)⁻¹ - 1) * (1 - a * b * q ^ x / q) * P n x := by
  have h := phi32_qHahn_diff_eq (b := b) hq hxN hqN hax n
  dsimp only at h ⊢; simp only [phi32_dualQHahn_eq_qHahn a b q N _ x]
  exact rec_of_dual_diff (by ring) (by ring) rfl h

/-- Dual three-term recurrence in `n` for the $q$-Hahn basic hypergeometric polynomials, deduced
from `QCalculus.phi32_dualQHahn_diff_eq` via `QCalculus.phi32_dualQHahn_eq_qHahn`. -/
theorem phi32_qHahn_rec_eq {a b q : 𝕜} (hq : q ≠ 0) {n x N : ℕ} (hxN : x ≤ N)
    (hqN : qPochhammer q q N ≠ 0) (hax : qPochhammer a q x ≠ 0)
    (hd0 : 1 - (a * b / q) * q ^ (2 * n) ≠ 0) (hd1 : 1 - (a * b / q) * q ^ (2 * n + 1) ≠ 0)
    (hd_1 : n ≠ 0 → 1 - (a * b / q) * q⁻¹ * q ^ (2 * n) ≠ 0) :
    let d := a * b / q
    let P := fun m y : ℕ ↦ phi32 ((q ^ m)⁻¹) (a * b * q ^ m / q) ((q ^ y)⁻¹) a ((q ^ N)⁻¹) q q
    let A := (1 - a * q ^ n) * (1 - q ^ n / q ^ N) * (1 - d * q ^ n) /
      ((1 - d * q ^ (2 * n)) * (1 - d * q ^ (2 * n + 1)))
    let C := -(1 - q ^ n) * q ^ n * q⁻¹ * (a - d * q ^ n) * ((q ^ N)⁻¹ - d * q ^ n) /
      ((1 - d * q⁻¹ * q ^ (2 * n)) * (1 - d * q ^ (2 * n)))
    A * (P (n + 1) x - P n x) + C * (P (n - 1) x - P n x) = ((q ^ x)⁻¹ - 1) * P n x := by
  have h := phi32_dualQHahn_diff_eq hq hxN hqN hax hd0 hd1 hd_1
  dsimp only at h ⊢; simp only [← phi32_dualQHahn_eq_qHahn a b q N x _]
  exact rec_of_dual_diff (by rw [← neg_div]; congr 1; ring)
    (by rw [← neg_div]; congr 1; ring) rfl h

/-- Difference equation in `x` for the dual big $q$-Jacobi basic hypergeometric polynomials
${}_3\phi_2(q^{-n}, a b q^{x+1}, q^{-x}; a q, a b c^{-1} q; q, a c^{-1} q^{n+1})$. -/
theorem phi32_dualBigQJacobi_diff_eq {a b c q : 𝕜} (hq : q ≠ 0) (hc : c ≠ 0) {n x : ℕ}
    (hqn : qPochhammer q q n ≠ 0) (han : qPochhammer (a * q) q n ≠ 0)
    (habcn : qPochhammer (a * b * c⁻¹ * q) q n ≠ 0)
    (hd0 : 1 - a * b * q ^ (2 * x + 1) ≠ 0) (hd1 : 1 - a * b * q ^ (2 * x + 2) ≠ 0)
    (hd_1 : x ≠ 0 → 1 - a * b * q ^ (2 * x) ≠ 0) :
    let P := fun y : ℕ ↦
      phi32 ((q ^ n)⁻¹) (a * b * q ^ (y + 1)) ((q ^ y)⁻¹) (a * q) (a * b * c⁻¹ * q) q
        (a * c⁻¹ * q ^ (n + 1))
    let B := -c * q ^ (x + 1) * (1 - a * q ^ (x + 1)) * (1 - a * b * c⁻¹ * q ^ (x + 1)) *
      (1 - a * b * q ^ (x + 1)) / ((1 - a * b * q ^ (2 * x + 1)) * (1 - a * b * q ^ (2 * x + 2)))
    let D := a * q * (1 - q ^ x) * (1 - b * q ^ x) * (1 - c * q ^ x) /
      ((1 - a * b * q ^ (2 * x)) * (1 - a * b * q ^ (2 * x + 1)))
    B * (P x - P (x + 1)) + D * (P x - P (x - 1)) = a * q * (1 - q ^ n) * P x := by
  have h := congrArg ((c * q) * ·) (phi32_zpow_master_diff_eq (d := a * b * q) (B₁ := a * q)
    (B₂ := a * b * c⁻¹ * q) (w := a * c⁻¹) (x := x) hq (by ring) hqn han habcn
    (by rwa [show (a * b * q) * q ^ (2 * x) = a * b * q ^ (2 * x + 1) by rw [pow_succ]; ring])
    (by rwa [show (a * b * q) * q ^ (2 * x + 1) = a * b * q ^ (2 * x + 2) by
      rw [pow_succ q (2 * x + 1)]; ring])
    (fun hx0 ↦ by rw [mul_inv_cancel_right₀ hq (a * b)]; exact hd_1 hx0))
  dsimp only at h
  simp only [show ∀ y : ℕ, (a * b * q) * q ^ y = a * b * q ^ (y + 1) from
    fun y ↦ by rw [pow_succ]; ring, mul_add, ← mul_assoc] at h
  refine eq_of_bidiag_congr ?_ ?_ (by field_simp) h
  · rw [pow_succ q x, pow_succ q (2 * x + 1), pow_succ q (2 * x)]; ring
  · rw [mul_inv_cancel_right₀ hq (a * b), pow_succ q (2 * x)]; field_simp; ring

/-- Three-term recurrence in `n` for the dual big $q$-Jacobi basic hypergeometric polynomials
${}_3\phi_2(q^{-n}, a b q^{x+1}, q^{-x}; a q, a b c^{-1} q; q, a c^{-1} q^{n+1})$. -/
theorem phi32_dualBigQJacobi_rec_eq {a b c q : 𝕜} (hq : q ≠ 0) (ha : a ≠ 0) (hc : c ≠ 0) {n : ℕ}
    (hqn1 : qPochhammer q q (n + 1) ≠ 0) (han1 : qPochhammer (a * q) q (n + 1) ≠ 0)
    (habcn1 : qPochhammer (a * b * c⁻¹ * q) q (n + 1) ≠ 0) (x : ℕ) :
    let P := fun m y : ℕ ↦
      phi32 ((q ^ m)⁻¹) (a * b * q ^ (y + 1)) ((q ^ y)⁻¹) (a * q) (a * b * c⁻¹ * q) q
        (a * c⁻¹ * q ^ (m + 1))
    let A := c * a⁻¹ * (1 - a * q ^ (n + 1)) * (1 - a * b * c⁻¹ * q ^ (n + 1)) / q ^ (2 * n + 1)
    let C := c * a⁻¹ * (1 - q ^ n) * (1 - a * c⁻¹ * q ^ n) / q ^ (2 * n)
    A * (P (n + 1) x - P n x) + C * (P (n - 1) x - P n x) =
      ((q ^ x)⁻¹ - 1) * (1 - a * b * q ^ (x + 1)) * P n x := by
  have := pow_ne_zero (2 * n) hq; have := pow_ne_zero (2 * n + 1) hq
  simp only [show a * b * q ^ (x + 1) = a * b * q * q ^ x by rw [pow_succ]; ring]
  exact eq_of_bidiag_congr (by rw [pow_succ q n]; field_simp) (by field_simp) rfl
    (phi32_zpow_master_rec_eq (d := a * b * q) (B₁ := a * q) (B₂ := a * b * c⁻¹ * q)
      (Z := a * c⁻¹) (x := x) hq (mul_ne_zero ha (inv_ne_zero hc)) (by ring)
      (qPochhammer_ne_zero_of_le (Nat.le_succ n) hqn1)
      (qPochhammer_ne_zero_of_le (Nat.le_succ n) han1)
      (qPochhammer_ne_zero_of_le (Nat.le_succ n) habcn1) (Or.inl ⟨hqn1, han1, habcn1⟩))

/-- Difference equation in `x` for the dual big $q$-Laguerre basic hypergeometric polynomials
${}_2\phi_1(q^{-n}, q^{-x}; a q; q, a b^{-1} q^{n+1})$. -/
theorem phi21_dualBigQLaguerre_diff_eq {a b q : 𝕜} (hq : q ≠ 0) (hb : b ≠ 0) {n : ℕ}
    (hqn : qPochhammer q q n ≠ 0) (han : qPochhammer (a * q) q n ≠ 0) (x : ℕ) :
    let P := fun y : ℕ ↦ phi21 ((q ^ n)⁻¹) ((q ^ y)⁻¹) (a * q) q (a * b⁻¹ * q ^ (n + 1))
    (-b * q ^ (x + 1) * (1 - a * q ^ (x + 1))) * (P x - P (x + 1)) +
      (a * q * (1 - q ^ x) * (1 - b * q ^ x)) * (P x - P (x - 1)) =
      a * q * (1 - q ^ n) * P x := by
  have h := phi32_dualBigQJacobi_diff_eq (a := a) (b := 0) (c := b) (x := x) hq hb hqn han
    (by simp [TauCeti.qPochhammer_zero_left]) (by simp) (by simp) (fun _ ↦ by simp)
  dsimp only at h ⊢; simp only [mul_zero, zero_mul, ← phi21_eq_phi32_zero] at h
  exact eq_of_bidiag_congr (by ring) (by ring) rfl h

/-- Three-term recurrence in `n` for the dual big $q$-Laguerre basic hypergeometric polynomials
${}_2\phi_1(q^{-n}, q^{-x}; a q; q, a b^{-1} q^{n+1})$. -/
theorem phi21_dualBigQLaguerre_rec_eq {a b q : 𝕜} (hq : q ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) {n : ℕ}
    (hqn1 : qPochhammer q q (n + 1) ≠ 0) (han1 : qPochhammer (a * q) q (n + 1) ≠ 0) (x : ℕ) :
    let P := fun m y : ℕ ↦ phi21 ((q ^ m)⁻¹) ((q ^ y)⁻¹) (a * q) q (a * b⁻¹ * q ^ (m + 1))
    let A := b * a⁻¹ * (1 - a * q ^ (n + 1)) / q ^ (2 * n + 1)
    let C := (1 - q ^ n) * (b * a⁻¹ - q ^ n) / q ^ (2 * n)
    A * (P (n + 1) x - P n x) + C * (P (n - 1) x - P n x) = ((q ^ x)⁻¹ - 1) * P n x := by
  have := pow_ne_zero (2 * n) hq; have := pow_ne_zero (2 * n + 1) hq
  exact eq_of_bidiag_congr (by rw [pow_succ q n]; field_simp) (by field_simp) rfl
    (phi21_master_rec_eq (x := x) hq (mul_ne_zero ha (inv_ne_zero hb))
      (qPochhammer_ne_zero_of_le (Nat.le_succ n) hqn1)
      (qPochhammer_ne_zero_of_le (Nat.le_succ n) han1) (Or.inl ⟨hqn1, han1⟩))

/-- Concrete non-vacuity witness over `ℝ` at `q = 1 / 2`, `N = 2`, `n = 1`, `x = 1`, verifying a
nontrivial rational evaluation alongside the quantum $q$-Krawtchouk difference equation and
three-term recurrence. -/
theorem basicHypergeom_askey_diff_rec_witness :
    let q : ℝ := 1 / 2
    let P := fun m y : ℕ ↦ phi21 ((q ^ m)⁻¹) ((q ^ y)⁻¹) ((q ^ 2)⁻¹) q ((1 / 2 : ℝ) * q ^ (m + 1))
    P 1 1 = 11 / 12 ∧
      (2 * q ^ 1 * (q ^ 1 / q ^ 2 - 1)) * (P 1 1 - P 1 2) +
        ((1 - q ^ 1) * (1 - 2 * q ^ 1 / q ^ 3)) * (P 1 1 - P 1 0) = (1 - q ^ 1) * P 1 1 ∧
      ((1 - q ^ 1 / q ^ 2) / ((1 / 2 : ℝ) * q ^ 3)) * (P 2 1 - P 1 1) +
        ((1 - q ^ 1) * (1 - (1 / 2 : ℝ) * q ^ 1) / ((1 / 2 : ℝ) * q ^ 2)) * (P 0 1 - P 1 1) =
        ((q ^ 1)⁻¹ - 1) * P 1 1 := by
  intro q P
  have hq : q ≠ 0 := by dsimp [q]; norm_num
  have hq2 : qPochhammer q q 2 ≠ 0 := by
    dsimp [q]; rw [TauCeti.qPochhammer_succ, TauCeti.qPochhammer_one]; norm_num
  refine ⟨?_, ?_, ?_⟩
  · dsimp [P, q]; rw [phi21_inv_pow_eq_sum_range (by norm_num), Finset.sum_range_succ,
      Finset.sum_range_one]
    simp only [TauCeti.qPochhammer_zero, TauCeti.qPochhammer_one]; norm_num
  · exact eq_of_bidiag_congr (by dsimp [q]; norm_num) (by dsimp [q]; norm_num) rfl
      (phi21_quantumQKrawtchouk_diff_eq (p := (1 / 2 : ℝ)) hq (by norm_num) (by omega) hq2 1)
  · simpa [P] using phi21_quantumQKrawtchouk_rec_eq (p := (1 / 2 : ℝ)) (n := 1) (x := 1) (N := 2)
      hq (by norm_num) (by omega) (Or.inl (by omega)) hq2

end MasterAndFamilies

end QCalculus
