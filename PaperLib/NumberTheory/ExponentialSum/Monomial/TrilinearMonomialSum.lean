module

public import PaperLib.NumberTheory.ExponentialSum.Monomial.JetExponentPair

import PaperLib.NumberTheory.ExponentialSum.Monomial.DoubleLargeSieve
import PaperLib.NumberTheory.ExponentialSum.Monomial.MonomialSpacing
import PaperLib.NumberTheory.ExponentialSum.Monomial.PerturbedMonomialJet
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Nat.Log

/-!
# Trilinear Monomial Exponential Sum Bounds

This module proves the Fouvry--Iwaniec and Liu--Wu--Yang trilinear monomial exponential sum
estimate for denominator-perturbed reciprocal monomial phases of the form
$$S(\alpha, \beta, \gamma; X, H, M, N, \delta; a, b) :=
  \sum_{\lfloor H \rfloor_+ < h \le \lfloor 2H \rfloor_+}
    \sum_{\lfloor M \rfloor_+ < m \le \lfloor 2M \rfloor_+}
      \sum_{\lfloor N \rfloor_+ < n \le \lfloor 2N \rfloor_+}
        a(h, n) b(m) \, e\!\left(X \frac{M^\beta N^\gamma}{H^\alpha}
          \frac{h^\alpha}{m^\beta n^\gamma + \delta}\right)$$
with arbitrary positive real exponents $\alpha, \beta, \gamma > 0$, unit-bounded coefficients
$|a(h, n)| \le 1$ and $|b(m)| \le 1$, any finite-jet exponent pair $(\kappa, \lambda)$
(`CircleMethod.IsFiniteJetExponentPair`), and bounded shift $|\delta| \le \varepsilon^{-1}$.
For $H, M, N \ge 0$, the `Nat.floor` intervals match the dyadic boxes
$(H, 2H] \times (M, 2M] \times (N, 2N]$. Any degenerate term with $m^\beta n^\gamma + \delta = 0$
uses Lean's totalized real division ($x / 0 = 0$, giving $e(0) = 1$); non-vanishing denominators
hold automatically whenever $\delta \ge 0$ or $|\delta| \le \frac{1}{2} M^\beta N^\gamma$.

## Main declarations

- `CircleMethod.trilinearMonomialSum`: the denominator-perturbed trilinear monomial exponential
  sum over dyadic boxes $(H, 2H] \times (M, 2M] \times (N, 2N]$.
- `CircleMethod.trilinearMonomialSum_def`: definitional unfolding of
  `CircleMethod.trilinearMonomialSum`.
- `CircleMethod.norm_trilinearMonomialSum_le_eight_mul_of_nonneg`: trivial dyadic box upper bound
  $8 H M N$ for $H, M, N \ge 0$.
- `CircleMethod.norm_trilinearMonomialSum_le_eight_mul`: specialization of the trivial dyadic box
  upper bound to $H, M, N \ge 1$.
- `CircleMethod.exists_norm_trilinearMonomialSum_le_of_le_half`: main trilinear monomial
  exponential sum estimate for all $X > 0$ and $0 < \varepsilon \le 1/2$.
- `CircleMethod.exists_norm_trilinearMonomialSum_le`: corollary for all $X \ge 1$ and
  arbitrary $\varepsilon > 0$.

## References

- E. Fouvry and H. Iwaniec, *Exponential sums with monomials*, J. Number Theory **33** (1989),
  311--333.
- S. W. Graham and G. Kolesnik, *Van der Corput's Method of Exponential Sums*, London Math.
  Soc. Lecture Note Ser. **126**, Cambridge Univ. Press, 1991.
- K. Liu, J. Wu, and Z. S. Yang, *Exponential sums with monomials and applications*.
* Wei Zhang, *On fractional sums of the divisor functions*, arXiv:2207.00923 (2022) (source
  licensed under CC0 1.0).
-/

public section

namespace CircleMethod

/-! ### Definition and trivial dyadic box bound -/

/-- The denominator-perturbed trilinear monomial exponential sum over dyadic boxes
$(H, 2H] \times (M, 2M] \times (N, 2N]$:
$$\sum_{\lfloor H \rfloor_+ < h \le \lfloor 2H \rfloor_+}
  \sum_{\lfloor M \rfloor_+ < m \le \lfloor 2M \rfloor_+}
  \sum_{\lfloor N \rfloor_+ < n \le \lfloor 2N \rfloor_+}
    a(h, n) b(m) \, e\!\left(X \frac{M^\beta N^\gamma}{H^\alpha}
      \frac{h^\alpha}{m^\beta n^\gamma + \delta}\right).$$
For $H, M, N \ge 0$, the index sets coincide with integer points in $(H, 2H]$, $(M, 2M]$, and
$(N, 2N]$. When $m^\beta n^\gamma + \delta = 0$, the quotient follows Lean's totalized real
division convention ($x / 0 = 0$), contributing $a(h, n) b(m) \cdot e(0) = a(h, n) b(m)$. -/
noncomputable def trilinearMonomialSum (α β γ X H M N δ : ℝ)
    (a : ℕ → ℕ → ℂ) (b : ℕ → ℂ) : ℂ :=
  ∑ h ∈ Finset.Ioc ⌊H⌋₊ ⌊2 * H⌋₊,
    ∑ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊,
      ∑ n ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊,
        a h n * b m *
          stdExp (X * (M ^ β * N ^ γ / H ^ α) *
            ((h : ℝ) ^ α / ((m : ℝ) ^ β * (n : ℝ) ^ γ + δ)))

/-- Definitional unfolding of `CircleMethod.trilinearMonomialSum`. -/
theorem trilinearMonomialSum_def (α β γ X H M N δ : ℝ) (a : ℕ → ℕ → ℂ) (b : ℕ → ℂ) :
    trilinearMonomialSum α β γ X H M N δ a b =
      ∑ h ∈ Finset.Ioc ⌊H⌋₊ ⌊2 * H⌋₊,
        ∑ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊,
          ∑ n ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊,
            a h n * b m *
              stdExp (X * (M ^ β * N ^ γ / H ^ α) *
                ((h : ℝ) ^ α / ((m : ℝ) ^ β * (n : ℝ) ^ γ + δ))) := by rfl

private noncomputable def perturbedPhase (α β γ X H M N δ : ℝ) (h n m : ℕ) : ℝ :=
  X * (M ^ β * N ^ γ / H ^ α) * ((h : ℝ) ^ α / ((m : ℝ) ^ β * (n : ℝ) ^ γ + δ))

private noncomputable def pairInnerNorm (α β γ X H M N δ : ℝ) (q : ℕ × ℕ × ℕ × ℕ) : ℝ :=
  ‖∑ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊,
    stdExp (perturbedPhase α β γ X H M N δ q.1 q.2.2.1 m -
      perturbedPhase α β γ X H M N δ q.2.1 q.2.2.2 m)‖

private noncomputable def pairDiff (α γ H N : ℝ) (q : ℕ × ℕ × ℕ × ℕ) : ℝ :=
  ((q.1 : ℝ) / H) ^ α * ((q.2.2.1 : ℝ) / N) ^ (-γ) -
    ((q.2.1 : ℝ) / H) ^ α * ((q.2.2.2 : ℝ) / N) ^ (-γ)

private noncomputable def trilinearBound (κ lam X H M N : ℝ) : ℝ :=
  (X ^ κ * H ^ (2 + κ) * M ^ (1 + κ + lam) * N ^ (2 + κ)) ^ ((2 + 2 * κ)⁻¹) +
    H * M ^ ((1 : ℝ) / 2) * N +
    H ^ ((1 : ℝ) / 2) * M * N ^ ((1 : ℝ) / 2) +
    X ^ (-(1 : ℝ) / 2) * H * M * N

private def PerturbedDiffSmooth (α β γ K₀ ε₀ : ℝ) (P : ℕ) : Prop :=
  ∀ {X' M' N' h' δ' u₁ u₂ v₁ v₂ : ℝ},
    0 < X' → 1 ≤ M' → 1 ≤ N' → 0 ≤ h' → h' ≤ M' →
    |δ'| ≤ (1 / 2 : ℝ) * M' ^ β * N' ^ γ →
    0 ≤ u₁ → u₁ ≤ (2 : ℝ) ^ α → 0 ≤ u₂ → u₂ ≤ (2 : ℝ) ^ α →
    1 ≤ v₁ → v₁ ≤ 2 → 1 ≤ v₂ → v₂ ≤ 2 →
    let Δ := u₁ * v₁ ^ (-γ) - u₂ * v₂ ^ (-γ)
    K₀ * |δ'| / (M' ^ β * N' ^ γ) ≤ |Δ| → Δ ≠ 0 →
    HasMonomialSmoothScaleUpTo P
      (fun x ↦ X' * (u₁ / ((x / M') ^ β * v₁ ^ γ + δ' / (M' ^ β * N' ^ γ)) -
        u₂ / ((x / M') ^ β * v₂ ^ γ + δ' / (M' ^ β * N' ^ γ))))
      M' h' (β + 1) (β * X' * |Δ| / M') ε₀

private def JetExpPairBound (β κ lam ε₀ C_ep : ℝ) (P : ℕ) : Prop :=
  ∀ (B h A : ℝ) (g : ℝ → ℝ), 1 ≤ B → 1 ≤ h → h ≤ B → 0 < A →
    HasMonomialSmoothScaleUpTo P g B h (β + 1) A ε₀ →
    ‖∑ m ∈ Finset.Ioc ⌊B⌋₊ ⌊B + h⌋₊, stdExp (g m)‖ ≤ C_ep * (A ^ κ * B ^ lam + A⁻¹)

private lemma card_Ioc_floor_two_mul_le {X : ℝ} (hX : 0 ≤ X) :
    ((Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊).card : ℝ) ≤ 2 * X :=
  (Nat.cast_le.mpr (by rw [Nat.card_Ioc]; exact Nat.sub_le _ _)).trans (Nat.floor_le (by linarith))

private lemma mem_Ioc_floor_two_mul_bounds {X : ℝ} {n : ℕ} (hX : 0 ≤ X)
    (hn : n ∈ Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊) : X < (n : ℝ) ∧ (n : ℝ) ≤ 2 * X := by
  rw [Finset.mem_Ioc] at hn
  have h1 : (⌊X⌋₊ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn.1
  exact ⟨by linarith [Nat.lt_floor_add_one X],
    (Nat.cast_le.mpr hn.2).trans (Nat.floor_le (by linarith))⟩

private lemma norm_mul_le_one_of_le_one {z w : ℂ} (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    ‖z * w‖ ≤ 1 := by
  rw [norm_mul]; exact (mul_le_mul hz hw (norm_nonneg _) zero_le_one).trans_eq (mul_one _)

private lemma mul_rpow_one_add {x y : ℝ} (hx : 0 < x) : x * x ^ (1 + y) = x ^ (2 + y) := by
  rw [mul_comm, ← Real.rpow_add_one hx.ne']; congr 1; ring

private lemma monomial_coord_bounds {α γ H N : ℝ} {h n : ℕ}
    (hα : 0 < α) (hγ : 0 < γ) (hH : 0 < H) (hN : 0 < N)
    (hh : h ∈ Finset.Ioc ⌊H⌋₊ ⌊2 * H⌋₊) (hn : n ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊) :
    0 ≤ ((h : ℝ) / H) ^ α * ((n : ℝ) / N) ^ (-γ) ∧
      ((h : ℝ) / H) ^ α * ((n : ℝ) / N) ^ (-γ) ≤ (2 : ℝ) ^ α := by
  obtain ⟨_, hh2⟩ := mem_Ioc_floor_two_mul_bounds hH.le hh
  obtain ⟨hn1, _⟩ := mem_Ioc_floor_two_mul_bounds hN.le hn
  have h1 : ((h : ℝ) / H) ^ α ≤ (2 : ℝ) ^ α :=
    Real.rpow_le_rpow (by positivity) ((div_le_iff₀ hH).mpr (by linarith)) hα.le
  have h2 : ((n : ℝ) / N) ^ (-γ) ≤ 1 :=
    (Real.rpow_le_rpow_of_nonpos zero_lt_one ((one_le_div hN).mpr hn1.le) (by linarith)).trans_eq
      (Real.one_rpow _)
  exact ⟨by positivity, (mul_le_mul h1 h2 (by positivity) (by positivity)).trans_eq (mul_one _)⟩

private def quadOfPairs (p : (ℕ × ℕ) × (ℕ × ℕ)) : ℕ × ℕ × ℕ × ℕ :=
  (p.1.1, p.2.1, p.1.2, p.2.2)

private lemma quadOfPairs_injective : Function.Injective quadOfPairs := by
  rintro ⟨⟨a₁, b₁⟩, ⟨c₁, d₁⟩⟩ ⟨⟨a₂, b₂⟩, ⟨c₂, d₂⟩⟩ h
  simp only [quadOfPairs, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩; rfl

/-- Trivial dyadic box upper bound on `CircleMethod.trilinearMonomialSum`: for $H, M, N \ge 0$ and
unit-bounded coefficients $|a(h, n)| \le 1$, $|b(m)| \le 1$,
$|S(\alpha, \beta, \gamma; X, H, M, N, \delta; a, b)| \le 8 H M N$. -/
theorem norm_trilinearMonomialSum_le_eight_mul_of_nonneg
    {α β γ X H M N δ : ℝ} {a : ℕ → ℕ → ℂ} {b : ℕ → ℂ}
    (hH : 0 ≤ H) (hM : 0 ≤ M) (hN : 0 ≤ N)
    (ha : ∀ h ∈ Finset.Ioc ⌊H⌋₊ ⌊2 * H⌋₊, ∀ n ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊, ‖a h n‖ ≤ 1)
    (hb : ∀ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊, ‖b m‖ ≤ 1) :
    ‖trilinearMonomialSum α β γ X H M N δ a b‖ ≤ 8 * H * M * N := by
  rw [trilinearMonomialSum_def]
  have h1 : ‖∑ h ∈ Finset.Ioc ⌊H⌋₊ ⌊2 * H⌋₊, ∑ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊,
      ∑ n ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊, a h n * b m *
        stdExp (X * (M ^ β * N ^ γ / H ^ α) *
          ((h : ℝ) ^ α / ((m : ℝ) ^ β * (n : ℝ) ^ γ + δ)))‖ ≤
      ((Finset.Ioc ⌊H⌋₊ ⌊2 * H⌋₊).card : ℝ) *
        (((Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊).card : ℝ) *
          ((Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊).card : ℝ)) := by
    calc ‖∑ h ∈ Finset.Ioc ⌊H⌋₊ ⌊2 * H⌋₊, _‖
        ≤ ∑ h ∈ Finset.Ioc ⌊H⌋₊ ⌊2 * H⌋₊, ∑ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊,
            ∑ n ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊, (1 : ℝ) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun h hh ↦
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm ↦
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn ↦ ?_)))
          rw [norm_mul, norm_stdExp, mul_one]
          exact norm_mul_le_one_of_le_one (ha h hh n hn) (hb m hm)
      _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]
  have hprod : ((Finset.Ioc ⌊H⌋₊ ⌊2 * H⌋₊).card : ℝ) *
      (((Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊).card : ℝ) *
        ((Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊).card : ℝ)) ≤ (2 * H) * ((2 * M) * (2 * N)) :=
    mul_le_mul (card_Ioc_floor_two_mul_le hH)
      (mul_le_mul (card_Ioc_floor_two_mul_le hM)
        (card_Ioc_floor_two_mul_le hN) (Nat.cast_nonneg _) (by positivity))
      (by positivity) (by positivity)
  linarith [h1.trans hprod]

/-- Trivial dyadic box upper bound on `CircleMethod.trilinearMonomialSum`: for $H, M, N \ge 1$ and
unit-bounded coefficients $|a(h, n)| \le 1$, $|b(m)| \le 1$,
$|S(\alpha, \beta, \gamma; X, H, M, N, \delta; a, b)| \le 8 H M N$. -/
theorem norm_trilinearMonomialSum_le_eight_mul
    {α β γ X H M N δ : ℝ} {a : ℕ → ℕ → ℂ} {b : ℕ → ℂ}
    (hH : 1 ≤ H) (hM : 1 ≤ M) (hN : 1 ≤ N)
    (ha : ∀ h ∈ Finset.Ioc ⌊H⌋₊ ⌊2 * H⌋₊, ∀ n ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊, ‖a h n‖ ≤ 1)
    (hb : ∀ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊, ‖b m‖ ≤ 1) :
    ‖trilinearMonomialSum α β γ X H M N δ a b‖ ≤ 8 * H * M * N :=
  norm_trilinearMonomialSum_le_eight_mul_of_nonneg
    (zero_le_one.trans hH) (zero_le_one.trans hM) (zero_le_one.trans hN) ha hb

/-! ### Private helpers for Regime 3 (double large sieve) -/

private lemma unperturbed_phase_eq {α β γ X H M N : ℝ} {h m n : ℕ}
    (hH : 0 < H) (hM : 0 < M) (hN : 0 < N)
    (hh : 0 < (h : ℝ)) (hm : 0 < (m : ℝ)) (hn : 0 < (n : ℝ)) :
    X * (M ^ β * N ^ γ / H ^ α) * ((h : ℝ) ^ α / ((m : ℝ) ^ β * (n : ℝ) ^ γ)) =
      X * (((h : ℝ) / H) ^ α * ((n : ℝ) / N) ^ (-γ)) * (M / (m : ℝ)) ^ β := by
  rw [Real.div_rpow hh.le hH.le α, Real.div_rpow hn.le hN.le (-γ),
    Real.div_rpow hM.le hm.le β, Real.rpow_neg hn.le, Real.rpow_neg hN.le]
  have h1 : 0 < H ^ α := Real.rpow_pos_of_pos hH α
  have h2 : 0 < (m : ℝ) ^ β := Real.rpow_pos_of_pos hm β
  have h3 : 0 < (n : ℝ) ^ γ := Real.rpow_pos_of_pos hn γ
  have h4 : 0 < N ^ γ := Real.rpow_pos_of_pos hN γ
  field_simp [h1.ne', h2.ne', h3.ne', h4.ne']

private lemma exists_trilinear_unperturbed_regime3 {α β γ ε : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {X H M N : ℝ} {a : ℕ → ℕ → ℂ} {b : ℕ → ℂ},
        1 ≤ X → 1 ≤ H → 1 ≤ M → 1 ≤ N → X < H * N →
        (∀ h ∈ Finset.Ioc ⌊H⌋₊ ⌊2 * H⌋₊, ∀ n ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊, ‖a h n‖ ≤ 1) →
        (∀ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊, ‖b m‖ ≤ 1) →
        ‖∑ h ∈ Finset.Ioc ⌊H⌋₊ ⌊2 * H⌋₊, ∑ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊,
            ∑ n ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊,
            a h n * b m * stdExp (X * (M ^ β * N ^ γ / H ^ α) *
              ((h : ℝ) ^ α / ((m : ℝ) ^ β * (n : ℝ) ^ γ)))‖ ≤
          C * (H * M ^ ((1 : ℝ) / 2) * N + X ^ (-(1 : ℝ) / 2) * H * M * N) * X ^ ε := by
  obtain ⟨C_dls, hC_dls, hdls⟩ :=
    exists_doubleLargeSieve_bound ((2 : ℝ) ^ α) 1 (by positivity) zero_le_one
  obtain ⟨C_s, hC_s, hs⟩ := exists_card_singleMonomialSpacingFinset_le hβ
  obtain ⟨C_lg, hC_lg, hlg⟩ := exists_card_monomialSpacingFinset_neg_large_delta_le hα hγ
  obtain ⟨C_sp, hC_sp, hsp⟩ := exists_card_monomialSpacingFinset_neg_general_rpow hα hγ hε
  let C_sq : ℝ := C_dls * max C_lg (2 * C_sp) * C_s
  have hC_sq_pos : 0 < C_sq := by dsimp [C_sq]; positivity
  refine ⟨Real.sqrt C_sq, Real.sqrt_pos.mpr hC_sq_pos,
    fun {X H M N a b} hX hH hM hN hX_lt ha hb ↦ ?_⟩
  have hX_pos : 0 < X := by linarith
  have hH_pos : 0 < H := by linarith
  have hM_pos : 0 < M := by linarith
  have hN_pos : 0 < N := by linarith
  let I : Finset (ℕ × ℕ) := Finset.Ioc ⌊H⌋₊ ⌊2 * H⌋₊ ×ˢ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊
  let J : Finset ℕ := Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊
  let x : ℕ × ℕ → ℝ := fun p ↦ ((p.1 : ℝ) / H) ^ α * ((p.2 : ℝ) / N) ^ (-γ)
  let y : ℕ → ℝ := fun m ↦ (M / (m : ℝ)) ^ β
  have hx : ∀ p ∈ I, 0 ≤ x p ∧ x p ≤ (2 : ℝ) ^ α := fun p hp ↦ by
    rw [Finset.mem_product] at hp; exact monomial_coord_bounds hα hγ hH_pos hN_pos hp.1 hp.2
  have hy : ∀ m ∈ J, 0 ≤ y m ∧ y m ≤ 1 := fun m hm ↦ by
    obtain ⟨hm1, _⟩ := mem_Ioc_floor_two_mul_bounds hM_pos.le hm
    exact ⟨by positivity, (Real.rpow_le_rpow (by positivity)
      ((div_le_one (hM_pos.trans hm1)).mpr hm1.le) hβ.le).trans_eq (Real.one_rpow _)⟩
  have hu : ∀ p ∈ I, ‖a p.1 p.2‖ ≤ 1 := fun p hp ↦ by
    rw [Finset.mem_product] at hp; exact ha p.1 hp.1 p.2 hp.2
  have hsum_eq :
      ∑ h ∈ Finset.Ioc ⌊H⌋₊ ⌊2 * H⌋₊, ∑ m ∈ J, ∑ n ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊,
        a h n * b m * stdExp (X * (M ^ β * N ^ γ / H ^ α) *
          ((h : ℝ) ^ α / ((m : ℝ) ^ β * (n : ℝ) ^ γ))) =
      ∑ p ∈ I, ∑ m ∈ J, a p.1 p.2 * b m * stdExp (X * x p * y m) := by
    calc ∑ h ∈ Finset.Ioc ⌊H⌋₊ ⌊2 * H⌋₊, ∑ m ∈ J, ∑ n ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊, _
        = ∑ h ∈ Finset.Ioc ⌊H⌋₊ ⌊2 * H⌋₊, ∑ n ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊, ∑ m ∈ J, _ :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ p ∈ I, ∑ m ∈ J, a p.1 p.2 * b m * stdExp (X * (M ^ β * N ^ γ / H ^ α) *
            ((p.1 : ℝ) ^ α / ((m : ℝ) ^ β * (p.2 : ℝ) ^ γ))) := (Finset.sum_product' _ _ _).symm
      _ = _ := Finset.sum_congr rfl fun p hp ↦ Finset.sum_congr rfl fun m hm ↦ by
          rw [Finset.mem_product] at hp
          rw [unperturbed_phase_eq hH_pos hM_pos hN_pos
            (hH_pos.trans (mem_Ioc_floor_two_mul_bounds hH_pos.le hp.1).1)
            (hM_pos.trans (mem_Ioc_floor_two_mul_bounds hM_pos.le hm).1)
            (hN_pos.trans (mem_Ioc_floor_two_mul_bounds hN_pos.le hp.2).1)]
  have hdls_app := hdls I J x y (fun p ↦ a p.1 p.2) b X hX hx hy hu hb
  rw [← hsum_eq] at hdls_app
  have hcardJ : (((J ×ˢ J).filter (fun q ↦ |y q.1 - y q.2| ≤ X⁻¹)).card : ℝ) ≤
      C_s * (M + X⁻¹ * M ^ 2) := by
    rw [show (J ×ˢ J).filter (fun q ↦ |y q.1 - y q.2| ≤ X⁻¹) =
      singleMonomialSpacingFinset β M X⁻¹ by rw [singleMonomialSpacingFinset_def]]
    exact hs M X⁻¹ hM (inv_nonneg.mpr hX_pos.le)
  have hcardI_le : (((I ×ˢ I).filter (fun p ↦ |x p.1 - x p.2| ≤ X⁻¹)).card : ℝ) ≤
      ((monomialSpacingFinset α (-γ) H N X⁻¹).card : ℝ) := by
    have hsub : ((I ×ˢ I).filter (fun p ↦ |x p.1 - x p.2| ≤ X⁻¹)).image quadOfPairs ⊆
        monomialSpacingFinset α (-γ) H N X⁻¹ := fun q hq ↦ by
      rcases Finset.mem_image.mp hq with ⟨⟨⟨h₁, n₁⟩, ⟨h₂, n₂⟩⟩, hp, rfl⟩
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_product, Finset.mem_product] at hp
      exact mem_monomialSpacingFinset.mpr ⟨⟨hp.1.1.1, hp.1.2.1, hp.1.1.2, hp.1.2.2⟩, hp.2⟩
    rw [← Finset.card_image_of_injective _ quadOfPairs_injective]
    exact_mod_cast Finset.card_le_card hsub
  have hcardI : ((monomialSpacingFinset α (-γ) H N X⁻¹).card : ℝ) ≤
      max C_lg (2 * C_sp) * X ^ (2 * ε) * (X⁻¹ * H ^ 2 * N ^ 2) := by
    by_cases hX_max : X ≤ max H N
    · have h1 := (hlg hH hN (inv_pos.mpr hX_pos) (inv_anti₀ hX_pos hX_max)).trans
        (mul_le_mul_of_nonneg_right (le_max_left C_lg (2 * C_sp)) (by positivity))
      nlinarith [Real.one_le_rpow hX (by positivity : 0 ≤ 2 * ε),
        show 0 ≤ max C_lg (2 * C_sp) * (X⁻¹ * H ^ 2 * N ^ 2) by positivity]
    · push Not at hX_max
      have hHN_sq : H * N ≤ X ^ 2 := by
        nlinarith [lt_of_le_of_lt (le_max_left H N) hX_max,
          lt_of_le_of_lt (le_max_right H N) hX_max]
      have hHN_rpow : (H * N) ^ ε ≤ X ^ (2 * ε) :=
        (Real.rpow_le_rpow (by positivity) hHN_sq hε.le).trans_eq
          (by rw [show X ^ (2 : ℕ) = X ^ (2 : ℝ) by norm_cast, ← Real.rpow_mul hX_pos.le])
      have hHN_le : H * N ≤ X⁻¹ * H ^ 2 * N ^ 2 := by
        have h1 : 1 ≤ X⁻¹ * (H * N) := by rw [inv_mul_eq_div, one_le_div hX_pos]; exact hX_lt.le
        nlinarith [mul_pos hH_pos hN_pos]
      calc ((monomialSpacingFinset α (-γ) H N X⁻¹).card : ℝ)
          ≤ C_sp * (H * N) ^ ε * (H * N + X⁻¹ * H ^ 2 * N ^ 2) := hsp hH hN (inv_pos.mpr hX_pos)
        _ ≤ C_sp * X ^ (2 * ε) * (2 * (X⁻¹ * H ^ 2 * N ^ 2)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hHN_rpow hC_sp.le) (by linarith)
              (by positivity) (by positivity)
        _ = (2 * C_sp) * X ^ (2 * ε) * (X⁻¹ * H ^ 2 * N ^ 2) := by ring
        _ ≤ max C_lg (2 * C_sp) * X ^ (2 * ε) * (X⁻¹ * H ^ 2 * N ^ 2) := by
            gcongr; exact le_max_right _ _
  have hstep1 :
      C_dls * X *
        (((I ×ˢ I).filter (fun p ↦ |x p.1 - x p.2| ≤ X⁻¹)).card : ℝ) *
        (((J ×ˢ J).filter (fun q ↦ |y q.1 - y q.2| ≤ X⁻¹)).card : ℝ) ≤
      C_sq * X ^ (2 * ε) * (H ^ 2 * M * N ^ 2 + X⁻¹ * H ^ 2 * M ^ 2 * N ^ 2) := by
    refine (mul_le_mul
      (mul_le_mul_of_nonneg_left (hcardI_le.trans hcardI) (mul_nonneg hC_dls.le hX_pos.le))
      hcardJ (Nat.cast_nonneg _) (by positivity)).trans_eq ?_
    dsimp only [C_sq]; field_simp [hX_pos.ne']
  have hsum_sq : H ^ 2 * M * N ^ 2 + X⁻¹ * H ^ 2 * M ^ 2 * N ^ 2 ≤
      (H * M ^ ((1 : ℝ) / 2) * N + X ^ (-(1 : ℝ) / 2) * H * M * N) ^ 2 := by
    have hsq1 : (H * M ^ ((1 : ℝ) / 2) * N) ^ 2 = H ^ 2 * M * N ^ 2 := by
      rw [mul_pow, mul_pow, ← Real.rpow_natCast (M ^ ((1 : ℝ) / 2)) 2,
        ← Real.rpow_mul hM_pos.le]; norm_num
    have hsq2 : (X ^ (-(1 : ℝ) / 2) * H * M * N) ^ 2 = X⁻¹ * H ^ 2 * M ^ 2 * N ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, ← Real.rpow_natCast (X ^ (-(1 : ℝ) / 2)) 2,
        ← Real.rpow_mul hX_pos.le]; norm_num [Real.rpow_neg_one]
    rw [add_sq, hsq1, hsq2]
    linarith [show 0 ≤ 2 * (H * M ^ ((1 : ℝ) / 2) * N) *
      (X ^ (-(1 : ℝ) / 2) * H * M * N) by positivity]
  have hX_sq : (X ^ ε) ^ 2 = X ^ (2 * ε) := by
    rw [← Real.rpow_natCast (X ^ ε) 2, ← Real.rpow_mul hX_pos.le, Nat.cast_ofNat, mul_comm]
  exact le_of_sq_le_sq
    ((hdls_app.trans hstep1).trans ((mul_le_mul_of_nonneg_left hsum_sq (by positivity)).trans_eq
      (by rw [mul_pow, mul_pow, Real.sq_sqrt hC_sq_pos.le, hX_sq]; ring)))
    (by positivity)

/-! ### Private helpers for Regime 5 (Weyl--van der Corput bucketing and dyadic shells) -/

private lemma norm_trilinearMonomialSum_sq_le_spacing_sum
    {α β γ X H M N δ : ℝ} {a : ℕ → ℕ → ℂ} {b : ℕ → ℂ} {Q : ℕ}
    (hα : 0 < α) (hγ : 0 < γ) (hH : 1 ≤ H) (hM : 1 ≤ M) (hN : 1 ≤ N) (hQ : 1 ≤ Q)
    (ha : ∀ h ∈ Finset.Ioc ⌊H⌋₊ ⌊2 * H⌋₊, ∀ n ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊, ‖a h n‖ ≤ 1)
    (hb : ∀ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊, ‖b m‖ ≤ 1) :
    ‖trilinearMonomialSum α β γ X H M N δ a b‖ ^ 2 ≤
      4 * (Q : ℝ) * M *
        ∑ q ∈ monomialSpacingFinset α (-γ) H N ((2 : ℝ) ^ α / (Q : ℝ)),
          pairInnerNorm α β γ X H M N δ q := by
  have hH_pos : 0 < H := by linarith
  have hM_pos : 0 < M := by linarith
  have hN_pos : 0 < N := by linarith
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ
  have h2α_pos : (0 : ℝ) < (2 : ℝ) ^ α := by positivity
  let φ := perturbedPhase α β γ X H M N δ
  let I : Finset (ℕ × ℕ) := Finset.Ioc ⌊H⌋₊ ⌊2 * H⌋₊ ×ˢ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊
  let J : Finset ℕ := Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊
  let x : ℕ × ℕ → ℝ := fun p ↦ ((p.1 : ℝ) / H) ^ α * ((p.2 : ℝ) / N) ^ (-γ)
  let idx : ℕ × ℕ → ℕ := fun p ↦ ⌊(Q : ℝ) * x p / (2 : ℝ) ^ α⌋₊
  let B : ℕ → Finset (ℕ × ℕ) := fun k ↦ I.filter (fun p ↦ idx p = k)
  have hx : ∀ p ∈ I, 0 ≤ x p ∧ x p ≤ (2 : ℝ) ^ α := fun p hp ↦ by
    rw [Finset.mem_product] at hp; exact monomial_coord_bounds hα hγ hH_pos hN_pos hp.1 hp.2
  have hidx_mem : ∀ p ∈ I, idx p ∈ Finset.range (Q + 1) := fun p hp ↦ by
    rw [Finset.mem_range, Nat.lt_succ_iff]
    exact Nat.floor_le_of_le ((div_le_iff₀ h2α_pos).mpr
      (mul_le_mul_of_nonneg_left (hx p hp).2 hQ_pos.le))
  have hpart : trilinearMonomialSum α β γ X H M N δ a b =
      ∑ k ∈ Finset.range (Q + 1), ∑ m ∈ J, b m * ∑ p ∈ B k, a p.1 p.2 * stdExp (φ p.1 p.2 m) := by
    rw [trilinearMonomialSum_def]
    calc ∑ h ∈ Finset.Ioc ⌊H⌋₊ ⌊2 * H⌋₊, ∑ m ∈ J, ∑ n ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊,
            a h n * b m * stdExp (φ h n m)
        = ∑ m ∈ J, ∑ h ∈ Finset.Ioc ⌊H⌋₊ ⌊2 * H⌋₊, ∑ n ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊,
            b m * (a h n * stdExp (φ h n m)) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
            Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = ∑ m ∈ J, b m * ∑ p ∈ I, a p.1 p.2 * stdExp (φ p.1 p.2 m) :=
          Finset.sum_congr rfl fun _ _ ↦ by
            dsimp only [I]; rw [Finset.sum_product, Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum ..).symm
      _ = ∑ m ∈ J, b m * ∑ k ∈ Finset.range (Q + 1),
            ∑ p ∈ B k, a p.1 p.2 * stdExp (φ p.1 p.2 m) :=
          Finset.sum_congr rfl fun _ _ ↦
            congrArg _ (Finset.sum_fiberwise_of_maps_to hidx_mem _).symm
      _ = _ := by simp_rw [Finset.mul_sum]; exact Finset.sum_comm
  have htri : ‖trilinearMonomialSum α β γ X H M N δ a b‖ ≤
      ∑ pair ∈ Finset.range (Q + 1) ×ˢ J,
        ‖∑ p ∈ B pair.1, a p.1 p.2 * stdExp (φ p.1 p.2 pair.2)‖ := by
    rw [hpart, Finset.sum_product]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm ↦ ?_))
    rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hb m hm)
  have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.range (Q + 1) ×ˢ J)
    (f := fun pair ↦ ‖∑ p ∈ B pair.1, a p.1 p.2 * stdExp (φ p.1 p.2 pair.2)‖)
  have hcard_le : (((Finset.range (Q + 1) ×ˢ J).card : ℕ) : ℝ) ≤ 4 * (Q : ℝ) * M := by
    rw [Finset.card_product, Finset.card_range, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hQ1 : (Q : ℝ) + 1 ≤ 2 * (Q : ℝ) := by
      linarith [show (1 : ℝ) ≤ (Q : ℝ) by exact_mod_cast hQ]
    exact (mul_le_mul hQ1 (card_Ioc_floor_two_mul_le hM_pos.le)
      (Nat.cast_nonneg _) (by positivity)).trans_eq (by ring)
  have hinner_k : ∀ k ∈ Finset.range (Q + 1),
      ∑ m ∈ J, ‖∑ p ∈ B k, a p.1 p.2 * stdExp (φ p.1 p.2 m)‖ ^ 2 ≤
        ∑ p₁ ∈ B k, ∑ p₂ ∈ B k, ‖∑ m ∈ J, stdExp (φ p₁.1 p₁.2 m - φ p₂.1 p₂.2 m)‖ := fun k _ ↦ by
    have hcast : ((∑ m ∈ J, ‖∑ p ∈ B k, a p.1 p.2 * stdExp (φ p.1 p.2 m)‖ ^ 2 : ℝ) : ℂ) =
        ∑ p₁ ∈ B k, ∑ p₂ ∈ B k, a p₁.1 p₁.2 * starRingEnd ℂ (a p₂.1 p₂.2) *
          ∑ m ∈ J, stdExp (φ p₁.1 p₁.2 m - φ p₂.1 p₂.2 m) := by
      push_cast
      have hterm : ∀ m ∈ J, ((‖∑ p ∈ B k, a p.1 p.2 * stdExp (φ p.1 p.2 m)‖ : ℂ) ^ 2) =
          ∑ p₁ ∈ B k, ∑ p₂ ∈ B k, a p₁.1 p₁.2 * starRingEnd ℂ (a p₂.1 p₂.2) *
            stdExp (φ p₁.1 p₁.2 m - φ p₂.1 p₂.2 m) := fun m _ ↦ by
        rw [← Complex.mul_conj', map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun p₁ _ ↦ (Finset.mul_sum ..).trans
          (Finset.sum_congr rfl fun p₂ _ ↦ ?_)
        rw [map_mul, show starRingEnd ℂ (stdExp (φ p₂.1 p₂.2 m)) =
          stdExp (-φ p₂.1 p₂.2 m) from star_stdExp _, sub_eq_add_neg, stdExp_add]; ring
      calc ∑ m ∈ J, ((‖∑ p ∈ B k, a p.1 p.2 * stdExp (φ p.1 p.2 m)‖ : ℂ) ^ 2)
          = ∑ m ∈ J, ∑ p₁ ∈ B k, ∑ p₂ ∈ B k, a p₁.1 p₁.2 * starRingEnd ℂ (a p₂.1 p₂.2) *
              stdExp (φ p₁.1 p₁.2 m - φ p₂.1 p₂.2 m) := Finset.sum_congr rfl hterm
        _ = ∑ p₁ ∈ B k, ∑ p₂ ∈ B k, ∑ m ∈ J, a p₁.1 p₁.2 * starRingEnd ℂ (a p₂.1 p₂.2) *
              stdExp (φ p₁.1 p₁.2 m - φ p₂.1 p₂.2 m) :=
            Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm)
        _ = _ := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
            (Finset.mul_sum ..).symm
    have hnn : 0 ≤ ∑ m ∈ J, ‖∑ p ∈ B k, a p.1 p.2 * stdExp (φ p.1 p.2 m)‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    rw [← abs_of_nonneg hnn, ← Real.norm_eq_abs, ← Complex.norm_real, hcast]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p₁ hp₁ ↦
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun p₂ hp₂ ↦ ?_))
    have hp₁I := Finset.mem_product.mp (Finset.mem_filter.mp hp₁).1
    have hp₂I := Finset.mem_product.mp (Finset.mem_filter.mp hp₂).1
    rw [norm_mul]
    refine mul_le_of_le_one_left (norm_nonneg _)
      (norm_mul_le_one_of_le_one (ha p₁.1 hp₁I.1 p₁.2 hp₁I.2) ?_)
    rw [RCLike.norm_conj]; exact ha p₂.1 hp₂I.1 p₂.2 hp₂I.2
  let U : Finset ((ℕ × ℕ) × (ℕ × ℕ)) := (Finset.range (Q + 1)).biUnion (fun k ↦ B k ×ˢ B k)
  have hdisj : Set.PairwiseDisjoint (Finset.range (Q + 1) : Set ℕ) (fun k ↦ B k ×ˢ B k) := by
    intro k₁ _ k₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    intro ⟨p₁, p₂⟩ hp₁ hp₂; rw [Finset.mem_product] at hp₁ hp₂
    exact hne ((Finset.mem_filter.mp hp₁.1).2.symm.trans (Finset.mem_filter.mp hp₂.1).2)
  have hU_sub : U.image quadOfPairs ⊆
      monomialSpacingFinset α (-γ) H N ((2 : ℝ) ^ α / (Q : ℝ)) := fun q hq ↦ by
    rcases Finset.mem_image.mp hq with ⟨⟨p₁, p₂⟩, hp, rfl⟩
    rcases Finset.mem_biUnion.mp hp with ⟨k, _, hpk⟩; rw [Finset.mem_product] at hpk
    have hp₁ := Finset.mem_filter.mp hpk.1; have hp₂ := Finset.mem_filter.mp hpk.2
    have hdiff_le : |x p₁ - x p₂| ≤ (2 : ℝ) ^ α / (Q : ℝ) := by
      have ht₁_lo : (k : ℝ) ≤ (Q : ℝ) * x p₁ / (2 : ℝ) ^ α := by
        rw [← hp₁.2]; exact Nat.floor_le (by have := (hx p₁ hp₁.1).1; positivity)
      have ht₁_hi : (Q : ℝ) * x p₁ / (2 : ℝ) ^ α < (k : ℝ) + 1 := by
        rw [← hp₁.2]; exact Nat.lt_floor_add_one _
      have ht₂_lo : (k : ℝ) ≤ (Q : ℝ) * x p₂ / (2 : ℝ) ^ α := by
        rw [← hp₂.2]; exact Nat.floor_le (by have := (hx p₂ hp₂.1).1; positivity)
      have ht₂_hi : (Q : ℝ) * x p₂ / (2 : ℝ) ^ α < (k : ℝ) + 1 := by
        rw [← hp₂.2]; exact Nat.lt_floor_add_one _
      have hsc : |(Q : ℝ) * x p₁ / (2 : ℝ) ^ α - (Q : ℝ) * x p₂ / (2 : ℝ) ^ α| ≤ 1 :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      rw [show (Q : ℝ) * x p₁ / (2 : ℝ) ^ α - (Q : ℝ) * x p₂ / (2 : ℝ) ^ α =
          ((Q : ℝ) / (2 : ℝ) ^ α) * (x p₁ - x p₂) by ring,
        abs_mul, abs_of_pos (div_pos hQ_pos h2α_pos)] at hsc
      rw [le_div_iff₀ hQ_pos]
      have hsc2 := mul_le_mul_of_nonneg_left hsc h2α_pos.le
      have hsimp : (2 : ℝ) ^ α * ((Q : ℝ) / (2 : ℝ) ^ α * |x p₁ - x p₂|) =
          |x p₁ - x p₂| * (Q : ℝ) := by field_simp [h2α_pos.ne']
      linarith
    have hp₁I := Finset.mem_product.mp hp₁.1; have hp₂I := Finset.mem_product.mp hp₂.1
    exact mem_monomialSpacingFinset.mpr ⟨⟨hp₁I.1, hp₂I.1, hp₁I.2, hp₂I.2⟩, hdiff_le⟩
  have hsum_buckets :
      ∑ pair ∈ Finset.range (Q + 1) ×ˢ J,
        ‖∑ p ∈ B pair.1, a p.1 p.2 * stdExp (φ p.1 p.2 pair.2)‖ ^ 2 ≤
      ∑ q ∈ monomialSpacingFinset α (-γ) H N ((2 : ℝ) ^ α / (Q : ℝ)),
        pairInnerNorm α β γ X H M N δ q := by
    calc ∑ pair ∈ Finset.range (Q + 1) ×ˢ J, _
        = ∑ k ∈ Finset.range (Q + 1), ∑ m ∈ J,
            ‖∑ p ∈ B k, a p.1 p.2 * stdExp (φ p.1 p.2 m)‖ ^ 2 := Finset.sum_product _ _ _
      _ ≤ ∑ k ∈ Finset.range (Q + 1), ∑ pair ∈ B k ×ˢ B k,
            pairInnerNorm α β γ X H M N δ (quadOfPairs pair) :=
          Finset.sum_le_sum fun k hk ↦ (hinner_k k hk).trans_eq (Finset.sum_product' _ _ _).symm
      _ = ∑ q ∈ U.image quadOfPairs, pairInnerNorm α β γ X H M N δ q := by
          rw [← Finset.sum_biUnion hdisj,
            Finset.sum_image fun _ _ _ _ h ↦ quadOfPairs_injective h]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hU_sub fun _ _ _ ↦ norm_nonneg _
  exact ((pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hcs).trans
    (mul_le_mul hcard_le hsum_buckets (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity))

private lemma nat_log_two_add_one_le_rpow {α ε X : ℝ} {n : ℕ}
    (hε : 0 < ε) (hX : 1 ≤ X) (hn : (n : ℝ) ≤ (2 : ℝ) ^ α * X) :
    ((Nat.log 2 n + 1 : ℕ) : ℝ) ≤
      (1 + (2 : ℝ) ^ (α * ε) / (ε * Real.log 2)) * X ^ ε := by
  have hX_pos : 0 < X := by linarith
  have h1_le_Xε : 1 ≤ X ^ ε := Real.one_le_rpow hX hε.le
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_bd : (Nat.log 2 n : ℝ) ≤ ((2 : ℝ) ^ (α * ε) / (ε * Real.log 2)) * X ^ ε := by
    by_cases hn0 : n = 0
    · subst hn0; simp only [Nat.log_zero_right, Nat.cast_zero]; positivity
    · have hpow_le : ((2 : ℝ) ^ Nat.log 2 n) ≤ (2 : ℝ) ^ α * X :=
        (by exact_mod_cast Nat.pow_log_le_self 2 hn0 : ((2 : ℝ) ^ Nat.log 2 n) ≤ (n : ℝ)).trans hn
      have hpos : 0 < (2 : ℝ) ^ α * X := by positivity
      have hlog_mono : (Nat.log 2 n : ℝ) * Real.log 2 ≤ Real.log ((2 : ℝ) ^ α * X) := by
        rw [← Real.log_pow]; exact Real.log_le_log (by positivity) hpow_le
      have hlog_rpow : ε * Real.log ((2 : ℝ) ^ α * X) ≤ (2 : ℝ) ^ (α * ε) * X ^ ε := by
        have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hpos ε)
        rw [Real.log_rpow hpos, Real.mul_rpow (by positivity) hX_pos.le,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)] at h1; linarith
      have hmul : (Nat.log 2 n : ℝ) * (ε * Real.log 2) ≤ (2 : ℝ) ^ (α * ε) * X ^ ε := by
        linarith [mul_le_mul_of_nonneg_left hlog_mono hε.le]
      exact ((le_div_iff₀ (mul_pos hε hlog2_pos)).mpr hmul).trans_eq (by ring)
  push_cast; linarith

private lemma regime5_Q_bounds {κ lam X H M N : ℝ}
    (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1 / 2)
    (hX : 1 ≤ X) (hH : 1 ≤ H) (hM : 1 ≤ M) (hN : 1 ≤ N)
    (hQ_lt : (X ^ κ * H * M ^ (lam - κ - 1) * N) ^ ((1 + κ)⁻¹) < H * N) :
    let Q : ℕ := max 1 ⌊(X ^ κ * H * M ^ (lam - κ - 1) * N) ^ ((1 + κ)⁻¹)⌋₊
    let R : ℝ := trilinearBound κ lam X H M N
    1 ≤ Q ∧ (Q : ℝ) ≤ H * N ∧ (Q : ℝ) * H * M ^ 2 * N ≤ R ^ 2 ∧
      X ^ κ * (Q : ℝ) ^ (-κ) * H ^ 2 * M ^ (1 + lam - κ) * N ^ 2 ≤ 2 * R ^ 2 := by
  intro Q R
  let Q_opt : ℝ := (X ^ κ * H * M ^ (lam - κ - 1) * N) ^ ((1 + κ)⁻¹)
  have hX_pos : 0 < X := by linarith
  have hH_pos : 0 < H := by linarith
  have hM_pos : 0 < M := by linarith
  have hN_pos : 0 < N := by linarith
  have h1κ_pos : 0 < 1 + κ := by linarith
  have hQ_opt_pos : 0 < Q_opt := by dsimp [Q_opt]; positivity
  have hQ_le_HN : (Q : ℝ) ≤ H * N := by
    dsimp [Q]; rw [Nat.cast_max, Nat.cast_one]
    exact max_le (one_le_mul_of_one_le_of_one_le hH hN)
      ((Nat.floor_le hQ_opt_pos.le).trans hQ_lt.le)
  have hT₁_le_R : (X ^ κ * H ^ (2 + κ) * M ^ (1 + κ + lam) * N ^ (2 + κ)) ^ ((2 + 2 * κ)⁻¹) ≤
      R := by
    dsimp [R, trilinearBound]; linarith [show 0 ≤ H * M ^ ((1 : ℝ) / 2) * N +
      H ^ ((1 : ℝ) / 2) * M * N ^ ((1 : ℝ) / 2) + X ^ (-(1 : ℝ) / 2) * H * M * N by positivity]
  have hT₃_sq : H * M ^ 2 * N ≤ R ^ 2 := by
    have hT₃_le : H ^ ((1 : ℝ) / 2) * M * N ^ ((1 : ℝ) / 2) ≤ R := by
      dsimp [R, trilinearBound]
      linarith [show 0 ≤ (X ^ κ * H ^ (2 + κ) * M ^ (1 + κ + lam) * N ^ (2 + κ)) ^
          ((2 + 2 * κ)⁻¹) by positivity,
        show 0 ≤ H * M ^ ((1 : ℝ) / 2) * N + X ^ (-(1 : ℝ) / 2) * H * M * N by positivity]
    have hsq : (H ^ ((1 : ℝ) / 2) * M * N ^ ((1 : ℝ) / 2)) ^ 2 = H * M ^ 2 * N := by
      rw [mul_pow, mul_pow, ← Real.rpow_natCast (H ^ ((1 : ℝ) / 2)) 2,
        ← Real.rpow_mul hH_pos.le, ← Real.rpow_natCast (N ^ ((1 : ℝ) / 2)) 2,
        ← Real.rpow_mul hN_pos.le]; norm_num
    rw [← hsq]; exact pow_le_pow_left₀ (by positivity) hT₃_le 2
  have hQ_opt_pow : Q_opt ^ (1 + κ) = X ^ κ * H * M ^ (lam - κ - 1) * N := by
    dsimp [Q_opt]; rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ h1κ_pos.ne', Real.rpow_one]
  have hQ_opt_T₁ : Q_opt * H * M ^ 2 * N =
      ((X ^ κ * H ^ (2 + κ) * M ^ (1 + κ + lam) * N ^ (2 + κ)) ^ ((2 + 2 * κ)⁻¹)) ^ 2 := by
    have hpow_eq : (Q_opt * H * M ^ 2 * N) ^ (1 + κ) =
        X ^ κ * H ^ (2 + κ) * M ^ (1 + κ + lam) * N ^ (2 + κ) := by
      rw [Real.mul_rpow (by positivity) hN_pos.le, Real.mul_rpow (by positivity) (sq_nonneg M),
        Real.mul_rpow hQ_opt_pos.le hH_pos.le, hQ_opt_pow,
        show M ^ (2 : ℕ) = M ^ (2 : ℝ) by norm_cast, ← Real.rpow_mul hM_pos.le]
      have hM2 : M ^ (lam - κ - 1) * M ^ (2 * (1 + κ)) = M ^ (1 + κ + lam) := by
        rw [← Real.rpow_add hM_pos]; ring_nf
      calc X ^ κ * H * M ^ (lam - κ - 1) * N * H ^ (1 + κ) * M ^ (2 * (1 + κ)) * N ^ (1 + κ)
          = X ^ κ * (H * H ^ (1 + κ)) * (M ^ (lam - κ - 1) * M ^ (2 * (1 + κ))) *
              (N * N ^ (1 + κ)) := by ring
        _ = _ := by rw [mul_rpow_one_add hH_pos, hM2, mul_rpow_one_add hN_pos]
    calc Q_opt * H * M ^ 2 * N
        = ((Q_opt * H * M ^ 2 * N) ^ (1 + κ)) ^ ((1 + κ)⁻¹) := by
          rw [← Real.rpow_mul (by positivity), mul_inv_cancel₀ h1κ_pos.ne', Real.rpow_one]
      _ = _ := by
          rw [hpow_eq, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity), Nat.cast_ofNat]
          congr 1; field_simp [h1κ_pos.ne']
  have hM_fac : M ^ (lam - κ - 1) * M ^ (2 : ℕ) = M ^ (1 + lam - κ) := by
    rw [show M ^ (2 : ℕ) = M ^ (2 : ℝ) by norm_cast, ← Real.rpow_add hM_pos]; ring_nf
  refine ⟨le_max_left _ _, hQ_le_HN, ?_, ?_⟩
  · by_cases hQ1 : Q_opt ≤ 1
    · rw [show Q = 1 from max_eq_left (Nat.floor_le_of_le (by exact_mod_cast hQ1)),
        Nat.cast_one, one_mul]; exact hT₃_sq
    · push Not at hQ1
      have hQ_le_opt : (Q : ℝ) ≤ Q_opt := by
        dsimp [Q]; rw [max_eq_right (Nat.le_floor (by norm_cast; linarith))]
        exact Nat.floor_le hQ_opt_pos.le
      calc (Q : ℝ) * H * M ^ 2 * N ≤ Q_opt * H * M ^ 2 * N := by gcongr
        _ ≤ R ^ 2 := hQ_opt_T₁.le.trans (pow_le_pow_left₀ (by positivity) hT₁_le_R 2)
  · by_cases hQ1 : Q_opt ≤ 1
    · rw [show Q = 1 from max_eq_left (Nat.floor_le_of_le (by exact_mod_cast hQ1)),
        Nat.cast_one, Real.one_rpow, mul_one]
      have hprod_le : X ^ κ * H * M ^ (lam - κ - 1) * N ≤ 1 := by
        rw [← hQ_opt_pow]
        exact (Real.rpow_le_rpow hQ_opt_pos.le hQ1 h1κ_pos.le).trans_eq (Real.one_rpow _)
      have hle : X ^ κ * H ^ 2 * M ^ (1 + lam - κ) * N ^ 2 ≤ H * M ^ 2 * N := by
        rw [show X ^ κ * H ^ 2 * M ^ (1 + lam - κ) * N ^ 2 =
          (X ^ κ * H * M ^ (lam - κ - 1) * N) * (H * M ^ 2 * N) by rw [← hM_fac]; ring]
        exact (mul_le_mul_of_nonneg_right hprod_le (by positivity)).trans_eq (one_mul _)
      nlinarith [sq_nonneg R]
    · push Not at hQ1
      have hfl_ge : 1 ≤ ⌊Q_opt⌋₊ := Nat.le_floor (by norm_cast; linarith)
      have hhalf_le : (1 / 2 : ℝ) * Q_opt ≤ (Q : ℝ) := by
        have hfl_r : (1 : ℝ) ≤ (⌊Q_opt⌋₊ : ℝ) := by exact_mod_cast hfl_ge
        have hQ_eq : (Q : ℝ) = (⌊Q_opt⌋₊ : ℝ) := by dsimp [Q]; rw [max_eq_right hfl_ge]
        linarith [Nat.lt_floor_add_one Q_opt]
      have hQ_neg : (Q : ℝ) ^ (-κ) ≤ 2 * Q_opt ^ (-κ) := by
        have h1 := Real.rpow_le_rpow_of_nonpos (by positivity) hhalf_le (by linarith : -κ ≤ 0)
        rw [Real.mul_rpow (by norm_num) hQ_opt_pos.le] at h1
        have h2 : ((1 / 2 : ℝ) ^ (-κ)) ≤ 2 := by
          rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv]
          exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans_eq
            (Real.rpow_one 2)
        exact h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity))
      have hQ_opt_id : X ^ κ * Q_opt ^ (-κ) * H ^ 2 * M ^ (1 + lam - κ) * N ^ 2 =
          Q_opt * H * M ^ 2 * N := by
        have hQ_fac : Q_opt ^ (-κ) * Q_opt ^ (1 + κ) = Q_opt := by
          rw [← Real.rpow_add hQ_opt_pos]; ring_nf; exact Real.rpow_one _
        calc X ^ κ * Q_opt ^ (-κ) * H ^ 2 * M ^ (1 + lam - κ) * N ^ 2
            = Q_opt ^ (-κ) * (X ^ κ * H * M ^ (lam - κ - 1) * N) * H * M ^ 2 * N := by
              rw [← hM_fac]; ring
          _ = (Q_opt ^ (-κ) * Q_opt ^ (1 + κ)) * H * M ^ 2 * N := by rw [← hQ_opt_pow]
          _ = Q_opt * H * M ^ 2 * N := by rw [hQ_fac]
      calc X ^ κ * (Q : ℝ) ^ (-κ) * H ^ 2 * M ^ (1 + lam - κ) * N ^ 2
          ≤ X ^ κ * (2 * Q_opt ^ (-κ)) * H ^ 2 * M ^ (1 + lam - κ) * N ^ 2 := by gcongr
        _ = 2 * (Q_opt * H * M ^ 2 * N) := by rw [← hQ_opt_id]; ring
        _ ≤ 2 * R ^ 2 := by
            rw [hQ_opt_T₁]; gcongr

private lemma regime5_phase_diff_eq {α β γ X H M N δ : ℝ} {h₁ h₂ n₁ n₂ m : ℕ}
    (hH : 0 < H) (hM : 0 < M) (hN : 0 < N) :
    perturbedPhase α β γ X H M N δ h₁ n₁ m - perturbedPhase α β γ X H M N δ h₂ n₂ m =
      X * ((((h₁ : ℝ) / H) ^ α) / (((m : ℝ) / M) ^ β * ((n₁ : ℝ) / N) ^ γ + δ / (M ^ β * N ^ γ)) -
        (((h₂ : ℝ) / H) ^ α) /
          (((m : ℝ) / M) ^ β * ((n₂ : ℝ) / N) ^ γ + δ / (M ^ β * N ^ γ))) := by
  dsimp only [perturbedPhase]
  have hMβ : 0 < M ^ β := Real.rpow_pos_of_pos hM β
  have hNγ : 0 < N ^ γ := Real.rpow_pos_of_pos hN γ
  have hHα : 0 < H ^ α := Real.rpow_pos_of_pos hH α
  rw [Real.div_rpow (Nat.cast_nonneg _) hH.le α, Real.div_rpow (Nat.cast_nonneg _) hH.le α,
    Real.div_rpow (Nat.cast_nonneg _) hM.le β, Real.div_rpow (Nat.cast_nonneg _) hN.le γ,
    Real.div_rpow (Nat.cast_nonneg _) hN.le γ]
  have hterm : ∀ (a b : ℝ),
      (a / H ^ α) / ((m : ℝ) ^ β / M ^ β * (b / N ^ γ) + δ / (M ^ β * N ^ γ)) =
        (M ^ β * N ^ γ / H ^ α) * (a / ((m : ℝ) ^ β * b + δ)) := fun a b ↦ by
    rw [show (m : ℝ) ^ β / M ^ β * (b / N ^ γ) + δ / (M ^ β * N ^ γ) =
      ((m : ℝ) ^ β * b + δ) / (M ^ β * N ^ γ) by field_simp [hMβ.ne', hNγ.ne']]
    field_simp [hHα.ne', hMβ.ne', hNγ.ne']
  rw [hterm ((h₁ : ℝ) ^ α) ((n₁ : ℝ) ^ γ), hterm ((h₂ : ℝ) ^ α) ((n₂ : ℝ) ^ γ)]; ring

private lemma regime5_inner_m_sum_bound
    {α β γ κ lam X H M N δ ε₀ C_ep K₀ Δ_j : ℝ} {P : ℕ} {q : ℕ × ℕ × ℕ × ℕ}
    (hα : 0 < α) (hβ : 0 < β) (hκ0 : 0 ≤ κ)
    (hX : 0 < X) (hH : 1 ≤ H) (hM : 1 ≤ M) (hN : 1 ≤ N)
    (hδ_half : |δ| ≤ (1 / 2) * M ^ β * N ^ γ) (hC_ep : 0 < C_ep) (hΔj_pos : 0 < Δ_j)
    (hmem : q.1 ∈ Finset.Ioc ⌊H⌋₊ ⌊2 * H⌋₊ ∧ q.2.1 ∈ Finset.Ioc ⌊H⌋₊ ⌊2 * H⌋₊ ∧
      q.2.2.1 ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊ ∧ q.2.2.2 ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊)
    (hlo : Δ_j / 2 ≤ |pairDiff α γ H N q|) (hhi : |pairDiff α γ H N q| ≤ Δ_j)
    (hgap : K₀ * |δ| / (M ^ β * N ^ γ) ≤ |pairDiff α γ H N q|)
    (hsmooth : PerturbedDiffSmooth α β γ K₀ ε₀ P) (hep : JetExpPairBound β κ lam ε₀ C_ep P) :
    pairInnerNorm α β γ X H M N δ q ≤
      C_ep * (β ^ κ * X ^ κ * Δ_j ^ κ * M ^ (lam - κ) + 2 * β⁻¹ * X⁻¹ * Δ_j⁻¹ * M) := by
  have hH_pos : 0 < H := by linarith
  have hM_pos : 0 < M := by linarith
  have hN_pos : 0 < N := by linarith
  obtain ⟨_, hh1_hi⟩ := mem_Ioc_floor_two_mul_bounds hH_pos.le hmem.1
  obtain ⟨_, hh2_hi⟩ := mem_Ioc_floor_two_mul_bounds hH_pos.le hmem.2.1
  obtain ⟨hn1_lo, hn1_hi⟩ := mem_Ioc_floor_two_mul_bounds hN_pos.le hmem.2.2.1
  obtain ⟨hn2_lo, hn2_hi⟩ := mem_Ioc_floor_two_mul_bounds hN_pos.le hmem.2.2.2
  set Δ := pairDiff α γ H N q
  have hΔ_pos : 0 < |Δ| := lt_of_lt_of_le (by positivity) hlo
  have hsm := hsmooth hX hM hN hM_pos.le le_rfl hδ_half (by positivity)
    (Real.rpow_le_rpow (by positivity) ((div_le_iff₀ hH_pos).mpr (by linarith)) hα.le)
    (by positivity)
    (Real.rpow_le_rpow (by positivity) ((div_le_iff₀ hH_pos).mpr (by linarith)) hα.le)
    ((one_le_div hN_pos).mpr hn1_lo.le) ((div_le_iff₀ hN_pos).mpr (by linarith))
    ((one_le_div hN_pos).mpr hn2_lo.le) ((div_le_iff₀ hN_pos).mpr (by linarith))
    hgap (abs_pos.mp hΔ_pos)
  have hep_app := hep M M (β * X * |Δ| / M) _ hM hM le_rfl (by positivity) hsm
  rw [show M + M = 2 * M by ring] at hep_app
  have hsum_congr : pairInnerNorm α β γ X H M N δ q =
      ‖∑ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊,
        stdExp (X * ((((q.1 : ℝ) / H) ^ α) /
          (((m : ℝ) / M) ^ β * ((q.2.2.1 : ℝ) / N) ^ γ + δ / (M ^ β * N ^ γ)) -
          (((q.2.1 : ℝ) / H) ^ α) /
          (((m : ℝ) / M) ^ β * ((q.2.2.2 : ℝ) / N) ^ γ + δ / (M ^ β * N ^ γ))))‖ :=
    congrArg norm (Finset.sum_congr rfl fun _ _ ↦
      congrArg stdExp (regime5_phase_diff_eq hH_pos hM_pos hN_pos))
  rw [hsum_congr]
  refine hep_app.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hC_ep.le)
  · have hA_rpow : (β * X * |Δ| / M) ^ κ * M ^ lam =
        β ^ κ * X ^ κ * |Δ| ^ κ * M ^ (lam - κ) := by
      rw [Real.div_rpow (by positivity) hM_pos.le, Real.mul_rpow (by positivity) (abs_nonneg _),
        Real.mul_rpow hβ.le hX.le, div_eq_mul_inv, ← Real.rpow_neg hM_pos.le]
      have hM_c : M ^ (-κ) * M ^ lam = M ^ (lam - κ) := by rw [← Real.rpow_add hM_pos]; ring_nf
      calc β ^ κ * X ^ κ * |Δ| ^ κ * M ^ (-κ) * M ^ lam
          = β ^ κ * X ^ κ * |Δ| ^ κ * (M ^ (-κ) * M ^ lam) := by ring
        _ = _ := by rw [hM_c]
    rw [hA_rpow]; gcongr
  · calc (β * X * |Δ| / M)⁻¹ = M / (β * X * |Δ|) := inv_div _ _
      _ ≤ M / (β * X * (Δ_j / 2)) := div_le_div_of_nonneg_left hM_pos.le (by positivity) (by gcongr)
      _ = 2 * β⁻¹ * X⁻¹ * Δ_j⁻¹ * M := by field_simp [hβ.ne', hX.ne', hΔj_pos.ne']

private lemma regime5_shell_bound
    {α β γ κ lam ε X H M N δ R C_ep C_sp Δ_j : ℝ} {Q : ℕ}
    {Shell : Finset (ℕ × ℕ × ℕ × ℕ)}
    (hβ : 0 < β) (hκ0 : 0 ≤ κ) (hε : 0 < ε)
    (hX : 1 ≤ X) (hH : 0 ≤ H) (hM : 1 ≤ M) (hN : 0 ≤ N) (hQ1 : 1 ≤ Q)
    (hC_ep : 0 < C_ep) (hC_sp : 0 < C_sp) (hHN_le : H * N ≤ X) (hQ_le_HN : (Q : ℝ) ≤ H * N)
    (hQ_R1 : (Q : ℝ) * H * M ^ 2 * N ≤ R ^ 2)
    (hQ_R2 : X ^ κ * (Q : ℝ) ^ (-κ) * H ^ 2 * M ^ (1 + lam - κ) * N ^ 2 ≤ 2 * R ^ 2)
    (hΔj_ge : X⁻¹ ≤ Δ_j) (hΔj_le : Δ_j ≤ (2 : ℝ) ^ α / (Q : ℝ))
    (hsub : Shell ⊆ monomialSpacingFinset α (-γ) H N Δ_j)
    (hsp : ((monomialSpacingFinset α (-γ) H N Δ_j).card : ℝ) ≤
      C_sp * (H * N) ^ ε * (H * N + Δ_j * H ^ 2 * N ^ 2))
    (hinner_q : ∀ q ∈ Shell, pairInnerNorm α β γ X H M N δ q ≤
      C_ep * (β ^ κ * X ^ κ * Δ_j ^ κ * M ^ (lam - κ) + 2 * β⁻¹ * X⁻¹ * Δ_j⁻¹ * M)) :
    4 * (Q : ℝ) * M * ∑ q ∈ Shell, pairInnerNorm α β γ X H M N δ q ≤
      C_ep * C_sp *
        (8 * β ^ κ * (2 : ℝ) ^ (α * κ) + 8 * β ^ κ * (2 : ℝ) ^ (α * (1 + κ)) + 16 * β⁻¹) *
        X ^ ε * R ^ 2 := by
  have hX_pos : 0 < X := by linarith
  have hM_pos : 0 < M := by linarith
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ1
  have hΔj_pos : 0 < Δ_j := lt_of_lt_of_le (inv_pos.mpr hX_pos) hΔj_ge
  have hcard_sh : (Shell.card : ℝ) ≤ C_sp * X ^ ε * (H * N + Δ_j * H ^ 2 * N ^ 2) :=
    ((show (Shell.card : ℝ) ≤ _ by exact_mod_cast Finset.card_le_card hsub).trans hsp).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (mul_nonneg hH hN) hHN_le hε.le) hC_sp.le)
        (by positivity))
  have hM_comb : M * M ^ (lam - κ) = M ^ (1 + lam - κ) := by
    rw [mul_comm, ← Real.rpow_add_one hM_pos.ne']; congr 1; ring
  have hΔj_rpow : Δ_j ^ κ ≤ (2 : ℝ) ^ (α * κ) * (Q : ℝ) ^ (-κ) :=
    (Real.rpow_le_rpow hΔj_pos.le hΔj_le hκ0).trans_eq (by
      rw [Real.div_rpow (by positivity) hQ_pos.le,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), div_eq_mul_inv, Real.rpow_neg hQ_pos.le])
  have hterm1 : 4 * (Q : ℝ) * M * (β ^ κ * X ^ κ * Δ_j ^ κ * M ^ (lam - κ)) * (H * N) ≤
      8 * β ^ κ * (2 : ℝ) ^ (α * κ) * R ^ 2 := by
    calc 4 * (Q : ℝ) * M * (β ^ κ * X ^ κ * Δ_j ^ κ * M ^ (lam - κ)) * (H * N)
        = 4 * β ^ κ * (X ^ κ * Δ_j ^ κ * ((Q : ℝ) * (H * N)) * (M * M ^ (lam - κ))) := by ring
      _ ≤ 4 * β ^ κ * (X ^ κ * ((2 : ℝ) ^ (α * κ) * (Q : ℝ) ^ (-κ)) *
            ((H * N) * (H * N)) * M ^ (1 + lam - κ)) := by rw [hM_comb]; gcongr
      _ = 4 * β ^ κ * (2 : ℝ) ^ (α * κ) *
            (X ^ κ * (Q : ℝ) ^ (-κ) * H ^ 2 * M ^ (1 + lam - κ) * N ^ 2) := by ring
      _ ≤ 4 * β ^ κ * (2 : ℝ) ^ (α * κ) * (2 * R ^ 2) := by gcongr
      _ = _ := by ring
  have hterm2 : 4 * (Q : ℝ) * M * (β ^ κ * X ^ κ * Δ_j ^ κ * M ^ (lam - κ)) *
      (Δ_j * H ^ 2 * N ^ 2) ≤ 8 * β ^ κ * (2 : ℝ) ^ (α * (1 + κ)) * R ^ 2 := by
    have hQΔ : (Q : ℝ) * (Δ_j ^ κ * Δ_j) ≤ (2 : ℝ) ^ (α * (1 + κ)) * (Q : ℝ) ^ (-κ) := by
      have h1 : (Q : ℝ) * Δ_j ≤ (2 : ℝ) ^ α := (le_div_iff₀' hQ_pos).mp hΔj_le
      have h2 : (2 : ℝ) ^ α * (2 : ℝ) ^ (α * κ) = (2 : ℝ) ^ (α * (1 + κ)) := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; ring_nf
      calc (Q : ℝ) * (Δ_j ^ κ * Δ_j) = ((Q : ℝ) * Δ_j) * Δ_j ^ κ := by ring
        _ ≤ (2 : ℝ) ^ α * ((2 : ℝ) ^ (α * κ) * (Q : ℝ) ^ (-κ)) :=
            mul_le_mul h1 hΔj_rpow (by positivity) (by positivity)
        _ = _ := by rw [← mul_assoc, h2]
    calc 4 * (Q : ℝ) * M * (β ^ κ * X ^ κ * Δ_j ^ κ * M ^ (lam - κ)) * (Δ_j * H ^ 2 * N ^ 2)
        = 4 * β ^ κ * (X ^ κ * ((Q : ℝ) * (Δ_j ^ κ * Δ_j)) * H ^ 2 *
            (M * M ^ (lam - κ)) * N ^ 2) := by ring
      _ ≤ 4 * β ^ κ * (X ^ κ * ((2 : ℝ) ^ (α * (1 + κ)) * (Q : ℝ) ^ (-κ)) * H ^ 2 *
            M ^ (1 + lam - κ) * N ^ 2) := by rw [hM_comb]; gcongr
      _ = 4 * β ^ κ * (2 : ℝ) ^ (α * (1 + κ)) *
            (X ^ κ * (Q : ℝ) ^ (-κ) * H ^ 2 * M ^ (1 + lam - κ) * N ^ 2) := by ring
      _ ≤ 4 * β ^ κ * (2 : ℝ) ^ (α * (1 + κ)) * (2 * R ^ 2) := by gcongr
      _ = _ := by ring
  have hterm3 : 4 * (Q : ℝ) * M * (2 * β⁻¹ * X⁻¹ * Δ_j⁻¹ * M) * (H * N) ≤ 8 * β⁻¹ * R ^ 2 := by
    have hXΔ : X⁻¹ * Δ_j⁻¹ ≤ 1 :=
      (mul_le_mul_of_nonneg_left ((inv_le_comm₀ hΔj_pos hX_pos).mpr hΔj_ge)
        (by positivity)).trans_eq (inv_mul_cancel₀ hX_pos.ne')
    calc 4 * (Q : ℝ) * M * (2 * β⁻¹ * X⁻¹ * Δ_j⁻¹ * M) * (H * N)
        = 8 * β⁻¹ * (X⁻¹ * Δ_j⁻¹) * ((Q : ℝ) * H * M ^ 2 * N) := by ring
      _ ≤ 8 * β⁻¹ * 1 * R ^ 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hXΔ (by positivity)) hQ_R1
            (by positivity) (by positivity)
      _ = _ := by ring
  have hterm4 : 4 * (Q : ℝ) * M * (2 * β⁻¹ * X⁻¹ * Δ_j⁻¹ * M) * (Δ_j * H ^ 2 * N ^ 2) ≤
      8 * β⁻¹ * R ^ 2 := by
    have hXHN : X⁻¹ * (H * N) ≤ 1 := by rw [inv_mul_eq_div, div_le_one hX_pos]; exact hHN_le
    calc 4 * (Q : ℝ) * M * (2 * β⁻¹ * X⁻¹ * Δ_j⁻¹ * M) * (Δ_j * H ^ 2 * N ^ 2)
        = 8 * β⁻¹ * (X⁻¹ * (H * N)) * (Δ_j⁻¹ * Δ_j) * ((Q : ℝ) * H * M ^ 2 * N) := by ring
      _ = 8 * β⁻¹ * (X⁻¹ * (H * N)) * ((Q : ℝ) * H * M ^ 2 * N) := by
          rw [inv_mul_cancel₀ hΔj_pos.ne', mul_one]
      _ ≤ 8 * β⁻¹ * 1 * R ^ 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hXHN (by positivity)) hQ_R1
            (by positivity) (by positivity)
      _ = _ := by ring
  have hsum_q : ∑ q ∈ Shell, pairInnerNorm α β γ X H M N δ q ≤
      (Shell.card : ℝ) * (C_ep * (β ^ κ * X ^ κ * Δ_j ^ κ * M ^ (lam - κ) +
        2 * β⁻¹ * X⁻¹ * Δ_j⁻¹ * M)) :=
    (Finset.sum_le_sum hinner_q).trans_eq (by simp [Finset.sum_const, nsmul_eq_mul])
  have h4terms : 4 * (Q : ℝ) * M *
      (β ^ κ * X ^ κ * Δ_j ^ κ * M ^ (lam - κ) + 2 * β⁻¹ * X⁻¹ * Δ_j⁻¹ * M) *
      (H * N + Δ_j * H ^ 2 * N ^ 2) ≤
      (8 * β ^ κ * (2 : ℝ) ^ (α * κ) + 8 * β ^ κ * (2 : ℝ) ^ (α * (1 + κ)) + 16 * β⁻¹) *
        R ^ 2 := by linarith
  calc 4 * (Q : ℝ) * M * ∑ q ∈ Shell, pairInnerNorm α β γ X H M N δ q
      ≤ 4 * (Q : ℝ) * M * ((C_sp * X ^ ε * (H * N + Δ_j * H ^ 2 * N ^ 2)) *
          (C_ep * (β ^ κ * X ^ κ * Δ_j ^ κ * M ^ (lam - κ) +
            2 * β⁻¹ * X⁻¹ * Δ_j⁻¹ * M))) := by
        gcongr; exact hsum_q.trans (mul_le_mul_of_nonneg_right hcard_sh (by positivity))
    _ = C_ep * C_sp * X ^ ε * (4 * (Q : ℝ) * M *
          (β ^ κ * X ^ κ * Δ_j ^ κ * M ^ (lam - κ) + 2 * β⁻¹ * X⁻¹ * Δ_j⁻¹ * M) *
          (H * N + Δ_j * H ^ 2 * N ^ 2)) := by ring
    _ ≤ C_ep * C_sp * X ^ ε * ((8 * β ^ κ * (2 : ℝ) ^ (α * κ) +
          8 * β ^ κ * (2 : ℝ) ^ (α * (1 + κ)) + 16 * β⁻¹) * R ^ 2) :=
        mul_le_mul_of_nonneg_left h4terms (by positivity)
    _ = _ := by ring

private lemma regime5_small_bound
    {α β γ ε X H M N δ R C_sp K₀ : ℝ} {Q : ℕ}
    (hε : 0 < ε) (hX : 1 ≤ X) (hH : 1 ≤ H) (hM : 1 ≤ M) (hN : 1 ≤ N)
    (hC_sp : 0 < C_sp) (hK₀ : 0 < K₀) (hδ_eps : |δ| ≤ ε⁻¹)
    (hHN_le : H * N ≤ X) (hHN_le_MN : H * N ≤ M ^ β * N ^ γ)
    (hQ_R1 : (Q : ℝ) * H * M ^ 2 * N ≤ R ^ 2)
    (hsp : ∀ {Δ : ℝ}, 0 < Δ → ((monomialSpacingFinset α (-γ) H N Δ).card : ℝ) ≤
      C_sp * (H * N) ^ ε * (H * N + Δ * H ^ 2 * N ^ 2)) :
    let Δ₀ : ℝ := max X⁻¹ (K₀ * |δ| / (M ^ β * N ^ γ))
    let S_small := (monomialSpacingFinset α (-γ) H N ((2 : ℝ) ^ α / (Q : ℝ))).filter
      (fun q ↦ |pairDiff α γ H N q| ≤ Δ₀)
    4 * (Q : ℝ) * M * ∑ q ∈ S_small, pairInnerNorm α β γ X H M N δ q ≤
      8 * C_sp * (2 + K₀ * ε⁻¹) * X ^ (2 * ε) * R ^ 2 := by
  intro Δ₀ S_small
  have hX_pos : 0 < X := by linarith
  have hM_pos : 0 < M := by linarith
  have hΔ₀_pos : 0 < Δ₀ := lt_of_lt_of_le (inv_pos.mpr hX_pos) (le_max_left _ _)
  have hinner : ∀ q ∈ S_small, pairInnerNorm α β γ X H M N δ q ≤ 2 * M := fun _ _ ↦
    ((norm_sum_le _ _).trans_eq (by simp [norm_stdExp])).trans (card_Ioc_floor_two_mul_le hM_pos.le)
  have hsub : S_small ⊆ monomialSpacingFinset α (-γ) H N Δ₀ := fun q hq ↦ by
    rcases Finset.mem_filter.mp hq with ⟨hq_sp, hq_le⟩
    exact mem_monomialSpacingFinset.mpr ⟨(mem_monomialSpacingFinset.mp hq_sp).1, hq_le⟩
  have hΔ₀_HN : Δ₀ * (H * N) ≤ 1 + K₀ * ε⁻¹ := by
    have h1 : X⁻¹ * (H * N) ≤ 1 := by rw [inv_mul_eq_div, div_le_one hX_pos]; exact hHN_le
    have h2 : K₀ * |δ| / (M ^ β * N ^ γ) * (H * N) ≤ K₀ * ε⁻¹ := by
      calc K₀ * |δ| / (M ^ β * N ^ γ) * (H * N) = K₀ * |δ| * ((H * N) / (M ^ β * N ^ γ)) := by ring
        _ ≤ K₀ * ε⁻¹ * 1 := mul_le_mul (mul_le_mul_of_nonneg_left hδ_eps hK₀.le)
            ((div_le_one (by positivity)).mpr hHN_le_MN) (by positivity) (by positivity)
        _ = K₀ * ε⁻¹ := mul_one _
    dsimp only [Δ₀]; rw [max_mul_of_nonneg _ _ (by positivity)]
    exact max_le (by linarith [show 0 ≤ K₀ * ε⁻¹ by positivity]) (by linarith)
  have hcard_sm : (S_small.card : ℝ) ≤ C_sp * X ^ ε * ((2 + K₀ * ε⁻¹) * (H * N)) := by
    have hc1 : (S_small.card : ℝ) ≤ ((monomialSpacingFinset α (-γ) H N Δ₀).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    have hfac : H * N + Δ₀ * H ^ 2 * N ^ 2 ≤ (2 + K₀ * ε⁻¹) * (H * N) := by
      rw [show H * N + Δ₀ * H ^ 2 * N ^ 2 = (1 + Δ₀ * (H * N)) * (H * N) by ring]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    exact (hc1.trans (hsp hΔ₀_pos)).trans (mul_le_mul (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) hHN_le hε.le) hC_sp.le) hfac
      (by positivity) (by positivity))
  have hX_mon : X ^ ε ≤ X ^ (2 * ε) := Real.rpow_le_rpow_of_exponent_le hX (by linarith)
  calc 4 * (Q : ℝ) * M * ∑ q ∈ S_small, pairInnerNorm α β γ X H M N δ q
      ≤ 4 * (Q : ℝ) * M * ((S_small.card : ℝ) * (2 * M)) := by
        gcongr; exact (Finset.sum_le_sum hinner).trans_eq (by simp [Finset.sum_const, nsmul_eq_mul])
    _ ≤ 4 * (Q : ℝ) * M * (C_sp * X ^ ε * ((2 + K₀ * ε⁻¹) * (H * N)) * (2 * M)) := by gcongr
    _ = 8 * C_sp * (2 + K₀ * ε⁻¹) * X ^ ε * ((Q : ℝ) * H * M ^ 2 * N) := by ring
    _ ≤ 8 * C_sp * (2 + K₀ * ε⁻¹) * X ^ (2 * ε) * R ^ 2 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hX_mon (by positivity)) hQ_R1
          (by positivity) (by positivity)

private lemma regime5_large_bound
    {α β γ κ lam ε X H M N δ R ε₀ C_ep C_sp K₀ : ℝ} {P Q : ℕ}
    (hα : 0 < α) (hβ : 0 < β) (hκ0 : 0 ≤ κ) (hε : 0 < ε)
    (hX : 1 ≤ X) (hH : 1 ≤ H) (hM : 1 ≤ M) (hN : 1 ≤ N) (hQ1 : 1 ≤ Q)
    (hδ_half : |δ| ≤ (1 / 2) * M ^ β * N ^ γ) (hC_ep : 0 < C_ep) (hC_sp : 0 < C_sp)
    (hHN_le : H * N ≤ X) (hQ_le_HN : (Q : ℝ) ≤ H * N)
    (hQ_R1 : (Q : ℝ) * H * M ^ 2 * N ≤ R ^ 2)
    (hQ_R2 : X ^ κ * (Q : ℝ) ^ (-κ) * H ^ 2 * M ^ (1 + lam - κ) * N ^ 2 ≤ 2 * R ^ 2)
    (hsp : ∀ {Δ : ℝ}, 0 < Δ → ((monomialSpacingFinset α (-γ) H N Δ).card : ℝ) ≤
      C_sp * (H * N) ^ ε * (H * N + Δ * H ^ 2 * N ^ 2))
    (hsmooth : PerturbedDiffSmooth α β γ K₀ ε₀ P) (hep : JetExpPairBound β κ lam ε₀ C_ep P) :
    let Δ₀ : ℝ := max X⁻¹ (K₀ * |δ| / (M ^ β * N ^ γ))
    let S_large := (monomialSpacingFinset α (-γ) H N ((2 : ℝ) ^ α / (Q : ℝ))).filter
      (fun q ↦ ¬ (|pairDiff α γ H N q| ≤ Δ₀))
    4 * (Q : ℝ) * M * ∑ q ∈ S_large, pairInnerNorm α β γ X H M N δ q ≤
      C_ep * C_sp *
        (8 * β ^ κ * (2 : ℝ) ^ (α * κ) + 8 * β ^ κ * (2 : ℝ) ^ (α * (1 + κ)) + 16 * β⁻¹) *
        (1 + (2 : ℝ) ^ (α * ε) / (ε * Real.log 2)) * X ^ (2 * ε) * R ^ 2 := by
  intro Δ₀ S_large
  have hX_pos : 0 < X := by linarith
  have hH_pos : 0 < H := by linarith
  have hN_pos : 0 < N := by linarith
  have hQ_ge_one_r : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ1
  have hΔ₀_pos : 0 < Δ₀ := lt_of_lt_of_le (inv_pos.mpr hX_pos) (le_max_left _ _)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let C_log : ℝ := 1 + (2 : ℝ) ^ (α * ε) / (ε * Real.log 2)
  let C_shell : ℝ := C_ep * C_sp *
    (8 * β ^ κ * (2 : ℝ) ^ (α * κ) + 8 * β ^ κ * (2 : ℝ) ^ (α * (1 + κ)) + 16 * β⁻¹)
  by_cases htop : (2 : ℝ) ^ α / (Q : ℝ) ≤ Δ₀
  · have hempty : S_large = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun q hq ↦ by
      rcases Finset.mem_filter.mp hq with ⟨hq_sp, hq_gt⟩
      exact hq_gt ((mem_monomialSpacingFinset.mp hq_sp).2.trans htop)
    rw [hempty, Finset.sum_empty, mul_zero]; positivity
  · push Not at htop
    set ratio : ℝ := ((2 : ℝ) ^ α / (Q : ℝ)) / Δ₀
    set L : ℕ := Nat.log 2 ⌊ratio⌋₊ + 1
    have hratio_lt_pow : ratio < (2 : ℝ) ^ L := by
      have hle : (⌊ratio⌋₊ : ℝ) + 1 ≤ (2 : ℝ) ^ L := by
        exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) ⌊ratio⌋₊
      linarith [Nat.lt_floor_add_one ratio]
    let Δj : ℕ → ℝ := fun j ↦ min ((2 : ℝ) ^ (j + 1) * Δ₀) ((2 : ℝ) ^ α / (Q : ℝ))
    let shellIdx : ℕ × ℕ × ℕ × ℕ → ℕ := fun q ↦ Nat.log 2 ⌊|pairDiff α γ H N q| / Δ₀⌋₊
    have hmaps : ∀ q ∈ S_large, shellIdx q ∈ Finset.range L := fun q hq ↦ by
      rcases Finset.mem_filter.mp hq with ⟨hq_sp, hq_gt⟩; push Not at hq_gt
      have hk_pos : 1 ≤ ⌊|pairDiff α γ H N q| / Δ₀⌋₊ :=
        Nat.le_floor (by rw [Nat.cast_one]; exact ((one_lt_div hΔ₀_pos).mpr hq_gt).le)
      have hk_lt : ⌊|pairDiff α γ H N q| / Δ₀⌋₊ < 2 ^ L := by
        have hle : (⌊|pairDiff α γ H N q| / Δ₀⌋₊ : ℝ) ≤ ratio :=
          (Nat.floor_le (by positivity)).trans
            (div_le_div_of_nonneg_right (mem_monomialSpacingFinset.mp hq_sp).2 hΔ₀_pos.le)
        exact_mod_cast hle.trans_lt hratio_lt_pow
      rw [Finset.mem_range]; by_contra hge; push Not at hge
      have h1 : 2 ^ L ≤ 2 ^ shellIdx q := Nat.pow_le_pow_right (by norm_num) hge
      have h2 : 2 ^ shellIdx q ≤ ⌊|pairDiff α γ H N q| / Δ₀⌋₊ := Nat.pow_log_le_self 2 (by omega)
      omega
    have hshell_bd : ∀ j ∈ Finset.range L,
        4 * (Q : ℝ) * M * ∑ q ∈ S_large.filter (fun q ↦ shellIdx q = j),
          pairInnerNorm α β γ X H M N δ q ≤ C_shell * X ^ ε * R ^ 2 := fun j _ ↦ by
      have h1pow : (1 : ℝ) ≤ (2 : ℝ) ^ (j + 1) := by
        exact_mod_cast Nat.one_le_pow (j + 1) 2 (by norm_num)
      have hΔj_ge_Δ₀ : Δ₀ ≤ Δj j := le_min (le_mul_of_one_le_left hΔ₀_pos.le h1pow) htop.le
      have hΔj_pos : 0 < Δj j := hΔ₀_pos.trans_le hΔj_ge_Δ₀
      have hq_bounds : ∀ q ∈ S_large.filter (fun q ↦ shellIdx q = j),
          (2 : ℝ) ^ j * Δ₀ ≤ |pairDiff α γ H N q| ∧ |pairDiff α γ H N q| ≤ Δj j := fun q hq ↦ by
        rcases Finset.mem_filter.mp hq with ⟨hq_lg, hj_eq⟩
        rcases Finset.mem_filter.mp hq_lg with ⟨hq_sp, hq_gt⟩; push Not at hq_gt
        have hk_pos : 1 ≤ ⌊|pairDiff α γ H N q| / Δ₀⌋₊ :=
          Nat.le_floor (by rw [Nat.cast_one]; exact ((one_lt_div hΔ₀_pos).mpr hq_gt).le)
        refine ⟨?_, le_min ?_ (mem_monomialSpacingFinset.mp hq_sp).2⟩
        · have h1 : (2 : ℝ) ^ j ≤ (⌊|pairDiff α γ H N q| / Δ₀⌋₊ : ℝ) := by
            rw [← hj_eq]; exact_mod_cast Nat.pow_log_le_self 2 (by omega)
          exact (le_div_iff₀ hΔ₀_pos).mp (h1.trans (Nat.floor_le (by positivity)))
        · have h1 : (⌊|pairDiff α γ H N q| / Δ₀⌋₊ : ℝ) + 1 ≤ (2 : ℝ) ^ (j + 1) := by
            rw [← hj_eq]; exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) _
          exact (div_le_iff₀ hΔ₀_pos).mp ((Nat.lt_floor_add_one _).le.trans h1)
      have hsub_sh : S_large.filter (fun q ↦ shellIdx q = j) ⊆
          monomialSpacingFinset α (-γ) H N (Δj j) := fun q hq ↦
        mem_monomialSpacingFinset.mpr
          ⟨(mem_monomialSpacingFinset.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).1,
            (hq_bounds q hq).2⟩
      refine regime5_shell_bound hβ hκ0 hε hX hH_pos.le hM hN_pos.le hQ1 hC_ep hC_sp hHN_le
        hQ_le_HN hQ_R1 hQ_R2 ((le_max_left _ _).trans hΔj_ge_Δ₀) (min_le_right _ _) hsub_sh
        (hsp hΔj_pos) fun q hq ↦ ?_
      obtain ⟨hq_lo, hq_hi⟩ := hq_bounds q hq
      rcases Finset.mem_filter.mp (Finset.mem_filter.mp hq).1 with ⟨hq_sp, hq_gt⟩
      push Not at hq_gt
      have hhalf : Δj j / 2 ≤ |pairDiff α γ H N q| := by
        have h1 : Δj j ≤ (2 : ℝ) ^ (j + 1) * Δ₀ := min_le_left _ _
        rw [pow_succ] at h1; linarith
      exact regime5_inner_m_sum_bound hα hβ hκ0 hX_pos hH hM hN hδ_half hC_ep hΔj_pos
        (mem_monomialSpacingFinset.mp hq_sp).1 hhalf hq_hi
        ((le_max_right _ _).trans hq_gt.le) hsmooth hep
    have hL_le : (L : ℝ) ≤ C_log * X ^ ε := by
      refine nat_log_two_add_one_le_rpow hε hX ((Nat.floor_le (by positivity)).trans ?_)
      dsimp [ratio]
      calc ((2 : ℝ) ^ α / (Q : ℝ)) / Δ₀ ≤ ((2 : ℝ) ^ α / 1) / X⁻¹ :=
            div_le_div₀ (by positivity)
              (div_le_div_of_nonneg_left (by positivity) zero_lt_one hQ_ge_one_r)
              (inv_pos.mpr hX_pos) (le_max_left _ _)
        _ = (2 : ℝ) ^ α * X := by simp [div_inv_eq_mul]
    have hX_mul : X ^ ε * X ^ ε = X ^ (2 * ε) := by rw [← Real.rpow_add hX_pos]; ring_nf
    calc 4 * (Q : ℝ) * M * ∑ q ∈ S_large, pairInnerNorm α β γ X H M N δ q
        = ∑ j ∈ Finset.range L, 4 * (Q : ℝ) * M *
            ∑ q ∈ S_large.filter (fun q ↦ shellIdx q = j),
              pairInnerNorm α β γ X H M N δ q := by
          rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
      _ ≤ (L : ℝ) * (C_shell * X ^ ε * R ^ 2) :=
          (Finset.sum_le_sum hshell_bd).trans_eq (by simp [Finset.sum_const, nsmul_eq_mul])
      _ ≤ (C_log * X ^ ε) * (C_shell * X ^ ε * R ^ 2) :=
          mul_le_mul_of_nonneg_right hL_le (by dsimp [C_shell]; positivity)
      _ = C_shell * C_log * (X ^ ε * X ^ ε) * R ^ 2 := by ring
      _ = C_shell * C_log * X ^ (2 * ε) * R ^ 2 := by rw [hX_mul]

private lemma exists_trilinear_regime5 {α β γ κ lam ε : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (hpair : IsFiniteJetExponentPair κ lam) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {X H M N δ : ℝ} {a : ℕ → ℕ → ℂ} {b : ℕ → ℂ},
        1 ≤ X → 1 ≤ H → 1 ≤ M → 1 ≤ N →
        H ≤ N ^ (γ - 1) * M ^ β → |δ| ≤ ε⁻¹ → |δ| ≤ (1 / 2) * M ^ β * N ^ γ →
        H * N ≤ X → (X ^ κ * H * M ^ (lam - κ - 1) * N) ^ ((1 + κ)⁻¹) < H * N →
        (∀ h ∈ Finset.Ioc ⌊H⌋₊ ⌊2 * H⌋₊, ∀ n ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊, ‖a h n‖ ≤ 1) →
        (∀ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊, ‖b m‖ ≤ 1) →
        ‖trilinearMonomialSum α β γ X H M N δ a b‖ ≤ C * trilinearBound κ lam X H M N * X ^ ε := by
  rcases isFiniteJetExponentPair_iff.mp hpair with ⟨hκ0, hκ1, _, _, hjet⟩
  obtain ⟨P, ε₀, hε₀, _, C_ep, hC_ep, hep⟩ := hjet (β + 1) (by positivity)
  obtain ⟨K₀, hK₀, hsmooth⟩ :=
    hasMonomialSmoothScaleUpTo_perturbed_diff hβ hγ (by positivity : (0 : ℝ) < (2 : ℝ) ^ α) P hε₀
  obtain ⟨C_sp, hC_sp, hsp⟩ := exists_card_monomialSpacingFinset_neg_general_rpow hα hγ hε
  let C_log : ℝ := 1 + (2 : ℝ) ^ (α * ε) / (ε * Real.log 2)
  let C_small : ℝ := 8 * C_sp * (2 + K₀ * ε⁻¹)
  let C_shell : ℝ := C_ep * C_sp *
    (8 * β ^ κ * (2 : ℝ) ^ (α * κ) + 8 * β ^ κ * (2 : ℝ) ^ (α * (1 + κ)) + 16 * β⁻¹)
  let C_sq : ℝ := C_small + C_shell * C_log
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hC_sq_pos : 0 < C_sq := by dsimp [C_sq, C_small, C_shell, C_log]; positivity
  refine ⟨Real.sqrt C_sq, Real.sqrt_pos.mpr hC_sq_pos,
    fun {X H M N δ a b} hX hH hM hN hH_le hδ_eps hδ_half hHN_le hQ_lt ha hb ↦ ?_⟩
  have hX_pos : 0 < X := by linarith
  have hN_pos : 0 < N := by linarith
  have hHN_le_MN : H * N ≤ M ^ β * N ^ γ := by
    calc H * N ≤ (N ^ (γ - 1) * M ^ β) * N := mul_le_mul_of_nonneg_right hH_le hN_pos.le
      _ = M ^ β * (N ^ (γ - 1) * N ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
      _ = M ^ β * N ^ γ := by rw [← Real.rpow_add hN_pos]; ring_nf
  set Q : ℕ := max 1 ⌊(X ^ κ * H * M ^ (lam - κ - 1) * N) ^ ((1 + κ)⁻¹)⌋₊
  obtain ⟨hQ1, hQ_le_HN, hQ_R1, hQ_R2⟩ := regime5_Q_bounds hκ0 hκ1 hX hH hM hN hQ_lt
  have hcs := norm_trilinearMonomialSum_sq_le_spacing_sum (X := X) (β := β) (δ := δ)
    hα hγ hH hM hN hQ1 ha hb
  have hsmall := regime5_small_bound (Q := Q) (R := trilinearBound κ lam X H M N)
    hε hX hH hM hN hC_sp hK₀ hδ_eps hHN_le hHN_le_MN hQ_R1 (fun hΔ ↦ hsp hH hN hΔ)
  have hlarge := regime5_large_bound (Q := Q) (R := trilinearBound κ lam X H M N)
    hα hβ hκ0 hε hX hH hM hN hQ1 hδ_half hC_ep hC_sp hHN_le hQ_le_HN hQ_R1 hQ_R2
    (fun hΔ ↦ hsp hH hN hΔ) hsmooth hep
  dsimp only at hsmall hlarge
  rw [← Finset.sum_filter_add_sum_filter_not _
    (fun q ↦ |pairDiff α γ H N q| ≤ max X⁻¹ (K₀ * |δ| / (M ^ β * N ^ γ))), mul_add] at hcs
  have hX_sq : (X ^ ε) ^ 2 = X ^ (2 * ε) := by
    rw [← Real.rpow_natCast (X ^ ε) 2, ← Real.rpow_mul hX_pos.le, Nat.cast_ofNat, mul_comm]
  have hR_nn : 0 ≤ trilinearBound κ lam X H M N := by dsimp [trilinearBound]; positivity
  exact le_of_sq_le_sq
    ((hcs.trans (add_le_add hsmall hlarge)).trans_eq
      (by rw [mul_pow, mul_pow, Real.sq_sqrt hC_sq_pos.le, hX_sq]
          dsimp only [C_sq, C_small, C_shell, C_log]; ring))
    (by positivity)

/-! ### Main trilinear monomial exponential sum bounds -/

/-- **Trilinear Monomial Exponential Sum Estimate** (Fouvry--Iwaniec 1989; Liu--Wu--Yang):
for positive exponents $\alpha, \beta, \gamma > 0$, any finite-jet exponent pair
$(\kappa, \lambda)$, and any $0 < \varepsilon \le 1/2$, there exists a constant
$C = C(\alpha, \beta, \gamma, \kappa, \lambda, \varepsilon) > 0$ such that for all
$X > 0$, $H, M, N \ge 1$ with $H \le N^{\gamma - 1} M^\beta$, shift $|\delta| \le \varepsilon^{-1}$,
and unit-bounded complex weights $|a(h, n)| \le 1$, $|b(m)| \le 1$,
$$\bigl|S(\alpha, \beta, \gamma; X, H, M, N, \delta; a, b)\bigr| \le
  C \Bigl((X^\kappa H^{2 + \kappa} M^{1 + \kappa + \lambda} N^{2 + \kappa})^{\frac{1}{2 + 2\kappa}}
    + H M^{1/2} N + H^{1/2} M N^{1/2} + X^{-1/2} H M N\Bigr) X^\varepsilon.$$ -/
theorem exists_norm_trilinearMonomialSum_le_of_le_half
    {α β γ κ lam ε : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (hpair : IsFiniteJetExponentPair κ lam)
    (hε : 0 < ε) (hε_half : ε ≤ 1 / 2) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {X H M N δ : ℝ} {a : ℕ → ℕ → ℂ} {b : ℕ → ℂ},
        0 < X → 1 ≤ H → 1 ≤ M → 1 ≤ N →
        H ≤ N ^ (γ - 1) * M ^ β → |δ| ≤ ε⁻¹ →
        (∀ h ∈ Finset.Ioc ⌊H⌋₊ ⌊2 * H⌋₊, ∀ n ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊, ‖a h n‖ ≤ 1) →
        (∀ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊, ‖b m‖ ≤ 1) →
        ‖trilinearMonomialSum α β γ X H M N δ a b‖ ≤
          C * ((X ^ κ * H ^ (2 + κ) * M ^ (1 + κ + lam) * N ^ (2 + κ)) ^ ((2 + 2 * κ)⁻¹) +
            H * M ^ ((1 : ℝ) / 2) * N +
            H ^ ((1 : ℝ) / 2) * M * N ^ ((1 : ℝ) / 2) +
            X ^ (-(1 : ℝ) / 2) * H * M * N) * X ^ ε := by
  rcases isFiniteJetExponentPair_iff.mp hpair with ⟨hκ0, _, _, _, _⟩
  obtain ⟨C₃_unp, hC₃_unp, hreg3⟩ := exists_trilinear_unperturbed_regime3 hα hβ hγ hε
  obtain ⟨C₅, hC₅, hreg5⟩ := exists_trilinear_regime5 hα hβ hγ hpair hε
  let C₂ : ℝ := 8 * (2 * ε⁻¹) ^ ((1 : ℝ) / 2) * (2 * ε⁻¹) ^ ((2 * γ)⁻¹)
  let C₃ : ℝ := Real.exp (4 * Real.pi * (2 : ℝ) ^ α * ε⁻¹) * C₃_unp
  let C : ℝ := max (max 8 C₂) (max C₃ C₅)
  have hC_pos : 0 < C := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 8)
    ((le_max_left 8 C₂).trans (le_max_left _ _))
  refine ⟨C, hC_pos, fun {X H M N δ a b} hX hH hM hN hH_le hδ_eps ha hb ↦ ?_⟩
  change ‖trilinearMonomialSum α β γ X H M N δ a b‖ ≤ C * trilinearBound κ lam X H M N * X ^ ε
  have hH_pos : 0 < H := by linarith
  have hM_pos : 0 < M := by linarith
  have hN_pos : 0 < N := by linarith
  let R := trilinearBound κ lam X H M N
  have hR_nn : 0 ≤ R := by dsimp [R, trilinearBound]; positivity
  have hT₁_nn : 0 ≤ (X ^ κ * H ^ (2 + κ) * M ^ (1 + κ + lam) * N ^ (2 + κ)) ^ ((2 + 2 * κ)⁻¹) := by
    positivity
  have hT₂_nn : 0 ≤ H * M ^ ((1 : ℝ) / 2) * N := by positivity
  have hT₃_nn : 0 ≤ H ^ ((1 : ℝ) / 2) * M * N ^ ((1 : ℝ) / 2) := by positivity
  have hT₄_nn : 0 ≤ X ^ (-(1 : ℝ) / 2) * H * M * N := by positivity
  have hR_eq : R = (X ^ κ * H ^ (2 + κ) * M ^ (1 + κ + lam) * N ^ (2 + κ)) ^ ((2 + 2 * κ)⁻¹) +
      H * M ^ ((1 : ℝ) / 2) * N + H ^ ((1 : ℝ) / 2) * M * N ^ ((1 : ℝ) / 2) +
      X ^ (-(1 : ℝ) / 2) * H * M * N := rfl
  have htriv := norm_trilinearMonomialSum_le_eight_mul (α := α) (β := β) (γ := γ) (X := X) (δ := δ)
    hH hM hN ha hb
  -- Regime 1: 0 < X < 1
  by_cases hX1 : X < 1
  · have hX_exp : 1 ≤ X ^ (-(1 : ℝ) / 2) * X ^ ε := by
      rw [← Real.rpow_add hX]
      exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos hX hX1.le (by linarith)
    have h8_le_C : (8 : ℝ) ≤ C := (le_max_left 8 C₂).trans (le_max_left _ _)
    have hT₄_le : X ^ (-(1 : ℝ) / 2) * H * M * N ≤ R := by linarith
    calc ‖trilinearMonomialSum α β γ X H M N δ a b‖
        ≤ 8 * H * M * N * (X ^ (-(1 : ℝ) / 2) * X ^ ε) :=
          htriv.trans (le_mul_of_one_le_right (by positivity) hX_exp)
      _ = 8 * (X ^ (-(1 : ℝ) / 2) * H * M * N) * X ^ ε := by ring
      _ ≤ C * R * X ^ ε := by gcongr
  · push Not at hX1
    have hXε_ge : 1 ≤ X ^ ε := Real.one_le_rpow hX1 hε.le
    -- Regime 2: M ^ β * N ^ γ < 2 * |δ|
    by_cases hδ_big : M ^ β * N ^ γ < 2 * |δ|
    · have hMN_lt : M ^ β * N ^ γ < 2 * ε⁻¹ := lt_of_lt_of_le hδ_big (by linarith)
      have hNγ_le : N ^ γ ≤ 2 * ε⁻¹ := by
        nlinarith [Real.one_le_rpow hM hβ.le, Real.rpow_pos_of_pos hN_pos γ]
      have hH_lt : H ≤ 2 * ε⁻¹ := by
        have hN_mon : N ^ (γ - 1) ≤ N ^ γ := Real.rpow_le_rpow_of_exponent_le hN (by linarith)
        have h1 : H ≤ M ^ β * N ^ γ :=
          hH_le.trans ((mul_le_mul_of_nonneg_right hN_mon (by positivity)).trans_eq (mul_comm _ _))
        linarith
      have hN_half : N ^ ((1 : ℝ) / 2) ≤ (2 * ε⁻¹) ^ ((2 * γ)⁻¹) := by
        have h1 := Real.rpow_le_rpow (by positivity) hNγ_le (by positivity : 0 ≤ (2 * γ)⁻¹)
        rwa [← Real.rpow_mul hN_pos.le,
          show γ * (2 * γ)⁻¹ = (1 : ℝ) / 2 by field_simp [hγ.ne']] at h1
      have hH_half : H ^ ((1 : ℝ) / 2) ≤ (2 * ε⁻¹) ^ ((1 : ℝ) / 2) :=
        Real.rpow_le_rpow hH_pos.le hH_lt (by norm_num)
      have hHMN_split : 8 * H * M * N =
          (8 * H ^ ((1 : ℝ) / 2) * N ^ ((1 : ℝ) / 2)) *
            (H ^ ((1 : ℝ) / 2) * M * N ^ ((1 : ℝ) / 2)) := by
        have hH_sq : H ^ ((1 : ℝ) / 2) * H ^ ((1 : ℝ) / 2) = H := by
          rw [← Real.rpow_add hH_pos]; norm_num
        have hN_sq : N ^ ((1 : ℝ) / 2) * N ^ ((1 : ℝ) / 2) = N := by
          rw [← Real.rpow_add hN_pos]; norm_num
        calc 8 * H * M * N = 8 * (H ^ ((1 : ℝ) / 2) * H ^ ((1 : ℝ) / 2)) * M *
              (N ^ ((1 : ℝ) / 2) * N ^ ((1 : ℝ) / 2)) := by rw [hH_sq, hN_sq]
          _ = _ := by ring
      have hC₂_le_C : C₂ ≤ C := (le_max_right 8 C₂).trans (le_max_left _ _)
      have hT₃_le : H ^ ((1 : ℝ) / 2) * M * N ^ ((1 : ℝ) / 2) ≤ R := by linarith
      calc ‖trilinearMonomialSum α β γ X H M N δ a b‖
          ≤ (8 * H ^ ((1 : ℝ) / 2) * N ^ ((1 : ℝ) / 2)) *
              (H ^ ((1 : ℝ) / 2) * M * N ^ ((1 : ℝ) / 2)) := htriv.trans_eq hHMN_split
        _ ≤ C₂ * R := by dsimp [C₂]; gcongr
        _ ≤ C * R * X ^ ε :=
            (mul_le_mul_of_nonneg_right hC₂_le_C hR_nn).trans
              (le_mul_of_one_le_right (by positivity) hXε_ge)
    · push Not at hδ_big
      have hδ_half : |δ| ≤ (1 / 2) * M ^ β * N ^ γ := by linarith
      have hHN_le_MN : H * N ≤ M ^ β * N ^ γ := by
        calc H * N ≤ (N ^ (γ - 1) * M ^ β) * N := mul_le_mul_of_nonneg_right hH_le hN_pos.le
          _ = M ^ β * (N ^ (γ - 1) * N ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
          _ = M ^ β * N ^ γ := by rw [← Real.rpow_add hN_pos]; ring_nf
      -- Regime 3: 1 ≤ X < H * N
      by_cases hX_lt : X < H * N
      · have hB : X * |δ| / (M ^ β * N ^ γ) ≤ ε⁻¹ := by
          calc X * |δ| / (M ^ β * N ^ γ) = (X / (M ^ β * N ^ γ)) * |δ| := by ring
            _ ≤ 1 * ε⁻¹ := mul_le_mul ((div_le_one (by positivity)).mpr (hX_lt.le.trans hHN_le_MN))
                hδ_eps (abs_nonneg _) zero_le_one
            _ = ε⁻¹ := one_mul _
        have hpert := norm_trilinear_perturbed_le_mul_of_unperturbed hα hβ hγ hX hH hM hN
          hδ_half hB (fun a' b' ha' hb' ↦ hreg3 hX1 hH hM hN hX_lt ha' hb') a b ha hb
        rw [← trilinearMonomialSum_def] at hpert
        have hC₃_le_C : C₃ ≤ C := (le_max_left C₃ C₅).trans (le_max_right _ _)
        have hT₂₄_le : H * M ^ ((1 : ℝ) / 2) * N + X ^ (-(1 : ℝ) / 2) * H * M * N ≤ R := by linarith
        calc ‖trilinearMonomialSum α β γ X H M N δ a b‖
            ≤ C₃ * (H * M ^ ((1 : ℝ) / 2) * N + X ^ (-(1 : ℝ) / 2) * H * M * N) * X ^ ε := by
              dsimp [C₃]; linarith [hpert]
          _ ≤ C * R * X ^ ε := by gcongr
      · push Not at hX_lt
        -- Regime 4: H * N ≤ Q_opt
        by_cases hQ_ge : H * N ≤ (X ^ κ * H * M ^ (lam - κ - 1) * N) ^ ((1 + κ)⁻¹)
        · have h1κ_pos : 0 < 1 + κ := by linarith
          have h2κ_pos : 0 < 2 + 2 * κ := by linarith
          have hpow1 : (H * N) ^ (1 + κ) ≤ X ^ κ * H * M ^ (lam - κ - 1) * N := by
            have h1 := Real.rpow_le_rpow (by positivity) hQ_ge h1κ_pos.le
            rwa [← Real.rpow_mul (by positivity), inv_mul_cancel₀ h1κ_pos.ne', Real.rpow_one] at h1
          have hpow2 : (H * M * N) ^ (2 + 2 * κ) ≤
              X ^ κ * H ^ (2 + κ) * M ^ (1 + κ + lam) * N ^ (2 + κ) := by
            have hmul := mul_le_mul_of_nonneg_right hpow1
              (show 0 ≤ H ^ (1 + κ) * M ^ (2 + 2 * κ) * N ^ (1 + κ) by positivity)
            have hHa : H ^ (1 + κ) * H ^ (1 + κ) = H ^ (2 + 2 * κ) := by
              rw [← Real.rpow_add hH_pos]; ring_nf
            have hNa : N ^ (1 + κ) * N ^ (1 + κ) = N ^ (2 + 2 * κ) := by
              rw [← Real.rpow_add hN_pos]; ring_nf
            have hMa : M ^ (lam - κ - 1) * M ^ (2 + 2 * κ) = M ^ (1 + κ + lam) := by
              rw [← Real.rpow_add hM_pos]; ring_nf
            have hlhs : (H * N) ^ (1 + κ) * (H ^ (1 + κ) * M ^ (2 + 2 * κ) * N ^ (1 + κ)) =
                (H * M * N) ^ (2 + 2 * κ) := by
              rw [Real.mul_rpow hH_pos.le hN_pos.le, Real.mul_rpow (by positivity) hN_pos.le,
                Real.mul_rpow hH_pos.le hM_pos.le]
              calc H ^ (1 + κ) * N ^ (1 + κ) * (H ^ (1 + κ) * M ^ (2 + 2 * κ) * N ^ (1 + κ))
                  = (H ^ (1 + κ) * H ^ (1 + κ)) * M ^ (2 + 2 * κ) *
                      (N ^ (1 + κ) * N ^ (1 + κ)) := by ring
                _ = _ := by rw [hHa, hNa]
            have hrhs : X ^ κ * H * M ^ (lam - κ - 1) * N *
                (H ^ (1 + κ) * M ^ (2 + 2 * κ) * N ^ (1 + κ)) =
                X ^ κ * H ^ (2 + κ) * M ^ (1 + κ + lam) * N ^ (2 + κ) := by
              calc X ^ κ * H * M ^ (lam - κ - 1) * N *
                    (H ^ (1 + κ) * M ^ (2 + 2 * κ) * N ^ (1 + κ))
                  = X ^ κ * (H * H ^ (1 + κ)) * (M ^ (lam - κ - 1) * M ^ (2 + 2 * κ)) *
                      (N * N ^ (1 + κ)) := by ring
                _ = _ := by rw [mul_rpow_one_add hH_pos, hMa, mul_rpow_one_add hN_pos]
            rwa [hlhs, hrhs] at hmul
          have hHMN_le_T₁ : H * M * N ≤
              (X ^ κ * H ^ (2 + κ) * M ^ (1 + κ + lam) * N ^ (2 + κ)) ^ ((2 + 2 * κ)⁻¹) := by
            have h1 := Real.rpow_le_rpow (by positivity) hpow2 (inv_nonneg.mpr h2κ_pos.le)
            rwa [← Real.rpow_mul (by positivity), mul_inv_cancel₀ h2κ_pos.ne', Real.rpow_one] at h1
          have h8_le_C : (8 : ℝ) ≤ C := (le_max_left 8 C₂).trans (le_max_left _ _)
          have hT₁_le : (X ^ κ * H ^ (2 + κ) * M ^ (1 + κ + lam) * N ^ (2 + κ)) ^
              ((2 + 2 * κ)⁻¹) ≤ R := by linarith
          calc ‖trilinearMonomialSum α β γ X H M N δ a b‖
              ≤ 8 * (H * M * N) := htriv.trans_eq (by ring)
            _ ≤ C * R := mul_le_mul h8_le_C (hHMN_le_T₁.trans hT₁_le) (by positivity) hC_pos.le
            _ ≤ C * R * X ^ ε := le_mul_of_one_le_right (by positivity) hXε_ge
        -- Regime 5: Q_opt < H * N ≤ X
        · push Not at hQ_ge
          have h5 := hreg5 hX1 hH hM hN hH_le hδ_eps hδ_half hX_lt hQ_ge ha hb
          have hC₅_le_C : C₅ ≤ C := (le_max_right C₃ C₅).trans (le_max_right _ _)
          exact h5.trans (by gcongr)

/-- Corollary of `CircleMethod.exists_norm_trilinearMonomialSum_le_of_le_half` for arbitrary
$\varepsilon > 0$ and frequencies $X \ge 1$. -/
theorem exists_norm_trilinearMonomialSum_le
    {α β γ κ lam ε : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (hpair : IsFiniteJetExponentPair κ lam)
    (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {X H M N δ : ℝ} {a : ℕ → ℕ → ℂ} {b : ℕ → ℂ},
        1 ≤ X → 1 ≤ H → 1 ≤ M → 1 ≤ N →
        H ≤ N ^ (γ - 1) * M ^ β → |δ| ≤ ε⁻¹ →
        (∀ h ∈ Finset.Ioc ⌊H⌋₊ ⌊2 * H⌋₊, ∀ n ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊, ‖a h n‖ ≤ 1) →
        (∀ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊, ‖b m‖ ≤ 1) →
        ‖trilinearMonomialSum α β γ X H M N δ a b‖ ≤
          C * ((X ^ κ * H ^ (2 + κ) * M ^ (1 + κ + lam) * N ^ (2 + κ)) ^ ((2 + 2 * κ)⁻¹) +
            H * M ^ ((1 : ℝ) / 2) * N +
            H ^ ((1 : ℝ) / 2) * M * N ^ ((1 : ℝ) / 2) +
            X ^ (-(1 : ℝ) / 2) * H * M * N) * X ^ ε := by
  let ε' : ℝ := min ε (1 / 2)
  have hε' : 0 < ε' := lt_min hε (by norm_num)
  obtain ⟨C, hC, hbd⟩ :=
    exists_norm_trilinearMonomialSum_le_of_le_half hα hβ hγ hpair hε' (min_le_right _ _)
  refine ⟨C, hC, fun {X H M N δ a b} hX hH hM hN hH_le hδ ha hb ↦ ?_⟩
  have hδ' : |δ| ≤ ε'⁻¹ := hδ.trans (inv_anti₀ hε' (min_le_left _ _))
  have hX_mon : X ^ ε' ≤ X ^ ε := Real.rpow_le_rpow_of_exponent_le hX (min_le_left _ _)
  exact (hbd (by linarith) hH hM hN hH_le hδ' ha hb).trans
    (mul_le_mul_of_nonneg_left hX_mon (by positivity))

end CircleMethod
