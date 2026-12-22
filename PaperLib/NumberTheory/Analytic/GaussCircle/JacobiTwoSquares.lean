module

public import PaperLib.NumberTheory.Zsqrtd.GaussianCounting
public import Mathlib.NumberTheory.LegendreSymbol.ZModChar

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.SumTwoSquares

/-!
# Jacobi's Two-Squares Theorem and Exact Gauss Circle Series

Algebraic proof of Jacobi's two-squares theorem for the shell representation count
$r_2(n) = \#\{z \in \mathbb{Z}[i] \mid \mathrm{Nm}(z) = n\}$ and exact divisor-difference series
for the Gauss circle count $N(r) = \#\{z \in \mathbb{Z}[i] \mid \mathrm{Nm}(z) \le r^2\}$
and Gaussian norm annuli.

## Main declarations

- `PaperLib.GaussianInt.twoSquaresCount`: the representation count $r_2(k)$ of $k \in \mathbb{N}$
  as a sum of two integer squares (`(normShellFinset k).card`).
- `PaperLib.GaussianInt.gaussCircleCountNat`: the integer-norm ball count
  $\#\{z \in \mathbb{Z}[i] \mid \mathrm{Nm}(z) \le M\}$.
- `PaperLib.GaussianInt.gaussCircleCount`: the Gauss circle lattice-point count
  $N(r) = \#\{z \in \mathbb{Z}[i] \mid |z| \le r\}$ for $r \ge 0$ (`0` for $r < 0$).
- `PaperLib.GaussianInt.twoSquaresCount_eq_four_mul_sum_divisors`: **Jacobi's Two-Squares Theorem**
  $r_2(n) = 4 \sum_{d \mid n} \chi_4(d)$ for $n \ge 1$.
- `PaperLib.GaussianInt.gaussCircleCountNat_eq_sum_range`,
  `PaperLib.GaussianInt.gaussCircleCountNat_eq_tsum_int`,
  `PaperLib.GaussianInt.gaussCircleCountNat_eq_tsum_real`,
  `PaperLib.GaussianInt.gaussCircleCount_eq_tsum`:
  **Jacobi's Exact Gauss Circle Formula**
  $N(r) = 1 + 4 \sum_{j=0}^\infty (\lfloor r^2 / (4j+1) \rfloor - \lfloor r^2 / (4j+3) \rfloor)$.
- `PaperLib.GaussianInt.card_normIocFinset_scaled_eq_tsum_sub`: exact series formula for the
  cardinality of the scaled Gaussian norm annulus $\{s \in \mathbb{Z}[i] \mid m_{\min} \le
  \mathrm{Nm}(s) \land 4\,\mathrm{Nm}(s) < m_{\max}\}$.

## References

- G. H. Hardy and E. M. Wright, *An Introduction to the Theory of Numbers*, 6th ed.,
  Oxford University Press, Oxford, 2008. DOI `10.1093/oso/9780199219858.001.0001`.
- E. Grosswald, *Representations of Integers as Sums of Squares*, Springer, New York, 1985.
  DOI `10.1007/978-1-4613-8566-0`.
* Diego Munuera-Merayo, *On Mignotte Secret Sharing Schemes over Gaussian Integers*,
  arXiv:2104.06361 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.GaussianInt

open _root_.GaussianInt Zsqrtd

/-! ### Sum-of-two-squares and Gauss circle counting functions -/

/-- The number of representations $r_2(k) = \#\{z \in \mathbb{Z}[i] \mid \mathrm{Nm}(z) = k\}$
of $k \in \mathbb{N}$ as the norm of a Gaussian integer (equivalently, as a sum of two integer
squares). -/
def twoSquaresCount (k : ℕ) : ℕ := (normShellFinset k).card

/-- Definitional formula for `PaperLib.GaussianInt.twoSquaresCount`. -/
theorem twoSquaresCount_def (k : ℕ) : twoSquaresCount k = (normShellFinset k).card := by rfl

/-- `PaperLib.GaussianInt.twoSquaresCount k` is the cardinality of
`GaussianInt.normShellFinset k`. -/
theorem twoSquaresCount_eq_card_normShellFinset (k : ℕ) :
    twoSquaresCount k = (normShellFinset k).card := by rfl

/-- The norm shell at $0$ is the singleton $\{0\}$. -/
@[simp, grind =]
theorem normShellFinset_zero : normShellFinset 0 = {0} := by
  ext z
  simp only [mem_normShellFinset, Nat.cast_zero, _root_.GaussianInt.norm_eq_zero,
    Finset.mem_singleton]

/-- The norm shell at $1$ is the four-element unit finset `GaussianInt.unitFinset`. -/
theorem normShellFinset_one : normShellFinset 1 = unitFinset := by
  ext z
  rw [mem_normShellFinset, Nat.cast_one, mem_unitFinset_iff_isUnit,
    Zsqrtd.norm_eq_one_iff' (by decide)]

/-- There is a unique Gaussian integer of norm $0$, namely $0$. -/
@[simp, grind =]
theorem twoSquaresCount_zero : twoSquaresCount 0 = 1 := by
  rw [twoSquaresCount_def, normShellFinset_zero, Finset.card_singleton]

/-- There are exactly $4$ Gaussian integers of norm $1$, namely $\{\pm 1, \pm i\}$. -/
@[simp, grind =]
theorem twoSquaresCount_one : twoSquaresCount 1 = 4 := by
  rw [twoSquaresCount_def, normShellFinset_one, card_unitFinset]

/-- Distinct norm shells are disjoint. -/
theorem disjoint_normShellFinset {k₁ k₂ : ℕ} (hne : k₁ ≠ k₂) :
    Disjoint (normShellFinset k₁) (normShellFinset k₂) := by
  refine Finset.disjoint_left.mpr fun z hz1 hz2 ↦ hne ?_
  rw [mem_normShellFinset] at hz1 hz2
  exact Int.ofNat.inj (hz1.symm.trans hz2)

/-- For $M \in \mathbb{N}$, `GaussianInt.normBallFinset M` is the disjoint union of
`GaussianInt.normShellFinset k` for $0 \le k \le M$. -/
theorem normBallFinset_natCast_eq_biUnion (M : ℕ) :
    normBallFinset (M : ℝ) = (Finset.range (M + 1)).biUnion normShellFinset := by
  ext z
  simp only [mem_normBallFinset, Finset.mem_biUnion, Finset.mem_range, mem_normShellFinset]
  constructor
  · intro hz
    have hle : z.norm ≤ (M : ℤ) := by exact_mod_cast hz
    refine ⟨z.norm.natAbs, ?_, (Int.natAbs_of_nonneg z.norm_nonneg).symm⟩
    have hnn := z.norm_nonneg
    omega
  · rintro ⟨k, hk, hzk⟩
    have hle : (z.norm : ℝ) = (k : ℝ) := by exact_mod_cast hzk
    rw [hle]
    exact_mod_cast Nat.le_of_lt_succ hk

/-- The integer-threshold Gauss circle count
$\#\{z \in \mathbb{Z}[i] \mid \mathrm{Nm}(z) \le M\}$. -/
noncomputable def gaussCircleCountNat (M : ℕ) : ℕ := (normBallFinset (M : ℝ)).card

/-- Definitional formula for `PaperLib.GaussianInt.gaussCircleCountNat`. -/
theorem gaussCircleCountNat_def (M : ℕ) :
    gaussCircleCountNat M = (normBallFinset (M : ℝ)).card := by rfl

/-- The norm ball at $0$ is the singleton $\{0\}$. -/
@[simp, grind =]
theorem normBallFinset_zero : normBallFinset (0 : ℝ) = {0} := by
  simpa using normBallFinset_natCast_eq_biUnion 0

/-- At threshold $M = 0$, the Gauss circle count is $1$. -/
@[simp, grind =]
theorem gaussCircleCountNat_zero : gaussCircleCountNat 0 = 1 := by
  rw [gaussCircleCountNat_def, Nat.cast_zero, normBallFinset_zero, Finset.card_singleton]

/-- `PaperLib.GaussianInt.gaussCircleCountNat M` is the cumulative sum of
`PaperLib.GaussianInt.twoSquaresCount k` for $0 \le k \le M$. -/
theorem gaussCircleCountNat_eq_sum (M : ℕ) :
    gaussCircleCountNat M = ∑ k ∈ Finset.range (M + 1), twoSquaresCount k := by
  rw [gaussCircleCountNat_def, normBallFinset_natCast_eq_biUnion,
    Finset.card_biUnion fun k₁ _ k₂ _ hne ↦ disjoint_normShellFinset hne]
  rfl

/-- Monotonicity of `PaperLib.GaussianInt.gaussCircleCountNat`. -/
theorem gaussCircleCountNat_mono : Monotone gaussCircleCountNat := fun _ _ h ↦
  Finset.card_le_card (normBallFinset_mono (by exact_mod_cast h))

/-- For $0 \le x$, `GaussianInt.normBallFinset x` depends only on $\lfloor x \rfloor_+$. -/
theorem normBallFinset_eq_normBallFinset_natFloor {x : ℝ} (hx : 0 ≤ x) :
    normBallFinset x = normBallFinset (⌊x⌋₊ : ℝ) := by
  ext z
  simp only [mem_normBallFinset]
  rw [← natCast_natAbs_norm (α := ℝ) z, ← Nat.le_floor_iff hx, Nat.cast_le]

/-- The Gauss circle lattice-point count $N(r) = \#\{z \in \mathbb{Z}[i] \mid |z| \le r\}$
for $r \ge 0$, extended by $0$ for $r < 0$. -/
noncomputable def gaussCircleCount (r : ℝ) : ℕ :=
  if 0 ≤ r then (normBallFinset (r ^ 2)).card else 0

/-- Definitional formula for `PaperLib.GaussianInt.gaussCircleCount`. -/
theorem gaussCircleCount_def (r : ℝ) :
    gaussCircleCount r = if 0 ≤ r then (normBallFinset (r ^ 2)).card else 0 := by rfl

/-- For $r < 0$, `PaperLib.GaussianInt.gaussCircleCount r = 0`. -/
@[simp, grind =]
theorem gaussCircleCount_of_neg {r : ℝ} (hr : r < 0) : gaussCircleCount r = 0 := by
  rw [gaussCircleCount_def, ite_eq_right_iff]
  intro hle
  exact absurd (hle.trans_lt hr) (lt_irrefl 0)

/-- For $0 \le r$,
`PaperLib.GaussianInt.gaussCircleCount r = (normBallFinset (r ^ 2)).card`. -/
theorem gaussCircleCount_of_nonneg {r : ℝ} (hr : 0 ≤ r) :
    gaussCircleCount r = (normBallFinset (r ^ 2)).card := by
  rw [gaussCircleCount_def, ite_eq_left_iff]
  intro hnot
  exact absurd hr hnot

/-- At radius $r = 0$, the Gauss circle count is $1$. -/
@[simp, grind =]
theorem gaussCircleCount_zero : gaussCircleCount 0 = 1 := by
  rw [gaussCircleCount_of_nonneg le_rfl, sq, mul_zero, normBallFinset_zero, Finset.card_singleton]

/-- For $0 \le r$, `PaperLib.GaussianInt.gaussCircleCount r` equals
`PaperLib.GaussianInt.gaussCircleCountNat ⌊r ^ 2⌋₊`. -/
theorem gaussCircleCount_eq_gaussCircleCountNat {r : ℝ} (hr : 0 ≤ r) :
    gaussCircleCount r = gaussCircleCountNat ⌊r ^ 2⌋₊ := by
  rw [gaussCircleCount_of_nonneg hr, normBallFinset_eq_normBallFinset_natFloor (sq_nonneg r),
    gaussCircleCountNat_def]

/-- At radius $r = \sqrt{M}$ for $M \in \mathbb{N}$,
`PaperLib.GaussianInt.gaussCircleCount (√M)` equals
`PaperLib.GaussianInt.gaussCircleCountNat M`. -/
@[simp, grind =]
theorem gaussCircleCount_sqrt (M : ℕ) :
    gaussCircleCount (Real.sqrt M) = gaussCircleCountNat M := by
  rw [gaussCircleCount_of_nonneg (Real.sqrt_nonneg M), Real.sq_sqrt (Nat.cast_nonneg M),
    gaussCircleCountNat_def]

/-! ### First-quadrant Gaussian integers and Jacobi's two-squares theorem -/

section FirstQuadrant

private lemma norm_eq_re_sq_add_im_sq (z : GaussianInt) : z.norm = z.re ^ 2 + z.im ^ 2 := by
  rw [Zsqrtd.norm_def]
  ring

private lemma norm_pow_eq (z : GaussianInt) (k : ℕ) : (z ^ k).norm = z.norm ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, Zsqrtd.norm_mul, ih, pow_succ]

/-- First-quadrant predicate $0 < \mathrm{Re}(z) \land 0 \le \mathrm{Im}(z)$ on $\mathbb{Z}[i]$. -/
private def IsFirstQuad (z : GaussianInt) : Prop := 0 < z.re ∧ 0 ≤ z.im

private instance (z : GaussianInt) : Decidable (IsFirstQuad z) :=
  inferInstanceAs (Decidable (0 < z.re ∧ 0 ≤ z.im))

/-- The first-quadrant norm shell
$\{z \in \mathbb{Z}[i] \mid \mathrm{Nm}(z) = n \land 0 < \mathrm{Re}(z) \land
0 \le \mathrm{Im}(z)\}$. -/
private def firstQuadShell (n : ℕ) : Finset GaussianInt :=
  (normShellFinset n).filter IsFirstQuad

private lemma mem_firstQuadShell {n : ℕ} {z : GaussianInt} :
    z ∈ firstQuadShell n ↔ z.norm = (n : ℤ) ∧ 0 < z.re ∧ 0 ≤ z.im := by
  simp only [firstQuadShell, Finset.mem_filter, mem_normShellFinset, IsFirstQuad]

/-- The four unit rotations $1, i, -1, -i$ indexed by `Fin 4`. -/
private def rotUnit : Fin 4 → GaussianInt
  | 0 => 1
  | 1 => ⟨0, 1⟩
  | 2 => -1
  | 3 => ⟨0, -1⟩

private lemma isUnit_rotUnit (k : Fin 4) : IsUnit (rotUnit k) := by
  fin_cases k
  · exact isUnit_one
  · exact isUnit_iff_dvd_one.mpr ⟨⟨0, -1⟩, by decide⟩
  · exact isUnit_one.neg
  · exact isUnit_iff_dvd_one.mpr ⟨⟨0, 1⟩, by decide⟩

private lemma norm_rotUnit_mul (k : Fin 4) (z : GaussianInt) :
    (rotUnit k * z).norm = z.norm := by
  have hu : (rotUnit k).norm = 1 :=
    (Zsqrtd.norm_eq_one_iff' (by decide) (rotUnit k)).mpr (isUnit_rotUnit k)
  rw [Zsqrtd.norm_mul, hu, one_mul]

private lemma rotUnit_mul_components (k : Fin 4) (z : GaussianInt) :
    (rotUnit k * z).re = (match k with | 0 => z.re | 1 => -z.im | 2 => -z.re | 3 => z.im) ∧
    (rotUnit k * z).im = (match k with | 0 => z.im | 1 => z.re | 2 => -z.im | 3 => -z.re) := by
  fin_cases k <;> simp [rotUnit]

private lemma rotUnit_mul_inj {k₁ k₂ : Fin 4} {z₁ z₂ : GaussianInt}
    (hz₁ : IsFirstQuad z₁) (hz₂ : IsFirstQuad z₂)
    (heq : rotUnit k₁ * z₁ = rotUnit k₂ * z₂) : k₁ = k₂ ∧ z₁ = z₂ := by
  rcases hz₁ with ⟨hre1, him1⟩
  rcases hz₂ with ⟨hre2, him2⟩
  have h1 := rotUnit_mul_components k₁ z₁
  have h2 := rotUnit_mul_components k₂ z₂
  have hre : (rotUnit k₁ * z₁).re = (rotUnit k₂ * z₂).re := congrArg Zsqrtd.re heq
  have him : (rotUnit k₁ * z₁).im = (rotUnit k₂ * z₂).im := congrArg Zsqrtd.im heq
  rw [h1.1, h2.1] at hre
  rw [h1.2, h2.2] at him
  fin_cases k₁ <;> fin_cases k₂ <;> dsimp only at hre him
  · exact ⟨rfl, Zsqrtd.ext hre him⟩
  · omega
  · omega
  · omega
  · omega
  · exact ⟨rfl, Zsqrtd.ext him (by omega)⟩
  · omega
  · omega
  · omega
  · omega
  · exact ⟨rfl, Zsqrtd.ext (by omega) (by omega)⟩
  · omega
  · omega
  · omega
  · omega
  · exact ⟨rfl, Zsqrtd.ext (by omega) hre⟩

/-- Canonical rotation of a Gaussian integer into the first quadrant
$0 < \mathrm{Re}(z) \land 0 \le \mathrm{Im}(z)$ (fixing $0$). -/
private def toFirstQuad (z : GaussianInt) : GaussianInt :=
  if 0 < z.re ∧ 0 ≤ z.im then z
  else if z.re ≤ 0 ∧ 0 < z.im then ⟨z.im, -z.re⟩
  else if z.re < 0 ∧ z.im ≤ 0 then -z
  else ⟨-z.im, z.re⟩

private lemma exists_rotUnit_mul_toFirstQuad (z : GaussianInt) :
    ∃ k : Fin 4, rotUnit k * toFirstQuad z = z := by
  unfold toFirstQuad
  split_ifs with h1 h2 h3
  · exact ⟨0, by simp [rotUnit]⟩
  · exact ⟨1, by ext <;> simp [rotUnit]⟩
  · exact ⟨2, by simp [rotUnit]⟩
  · exact ⟨3, by ext <;> simp [rotUnit]⟩

private lemma isFirstQuad_toFirstQuad {z : GaussianInt} (hz : z ≠ 0) :
    IsFirstQuad (toFirstQuad z) := by
  have hne : z.re ≠ 0 ∨ z.im ≠ 0 := by
    contrapose! hz; exact Zsqrtd.ext hz.1 hz.2
  unfold toFirstQuad IsFirstQuad
  split_ifs with h1 h2 h3
  · exact h1
  · exact ⟨h2.2, Int.neg_nonneg.mpr h2.1⟩
  · rw [Zsqrtd.re_neg, Zsqrtd.im_neg]
    exact ⟨Int.neg_pos.mpr h3.1, Int.neg_nonneg.mpr h3.2⟩
  · have him : z.im < 0 := by
      by_contra! him0
      rcases le_or_gt z.re 0 with hre_le | hre_gt
      · rcases eq_or_lt_of_le him0 with him_eq | him_pos
        · rcases eq_or_lt_of_le hre_le with hre_eq | hre_lt
          · exact hne.elim (fun h ↦ h hre_eq) (fun h ↦ h him_eq.symm)
          · exact h3 ⟨hre_lt, him_eq.symm.le⟩
        · exact h2 ⟨hre_le, him_pos⟩
      · exact h1 ⟨hre_gt, him0⟩
    have hre : 0 ≤ z.re := by
      by_contra! hre_lt
      rcases le_or_gt z.im 0 with him_le | him_pos
      · exact h3 ⟨hre_lt, him_le⟩
      · exact h2 ⟨hre_lt.le, him_pos⟩
    exact ⟨Int.neg_pos.mpr him, hre⟩

private lemma norm_toFirstQuad (z : GaussianInt) : (toFirstQuad z).norm = z.norm := by
  obtain ⟨k, hk⟩ := exists_rotUnit_mul_toFirstQuad z
  conv_rhs => rw [← hk]
  exact (norm_rotUnit_mul k (toFirstQuad z)).symm

private lemma associated_toFirstQuad (z : GaussianInt) : Associated (toFirstQuad z) z := by
  obtain ⟨k, hk⟩ := exists_rotUnit_mul_toFirstQuad z
  conv_rhs => rw [← hk, mul_comm]
  exact associated_mul_unit_right _ _ (isUnit_rotUnit k)

private lemma toFirstQuad_of_isFirstQuad {z : GaussianInt} (hz : IsFirstQuad z) :
    toFirstQuad z = z := by
  unfold toFirstQuad; rw [ite_eq_left_iff]; intro h; exact absurd hz h

private lemma eq_of_isFirstQuad_of_associated {z₁ z₂ : GaussianInt}
    (hz₁ : IsFirstQuad z₁) (hz₂ : IsFirstQuad z₂) (h : Associated z₁ z₂) : z₁ = z₂ := by
  obtain ⟨u, rfl⟩ := h
  have hnorm_u : (u : GaussianInt).norm = 1 :=
    (Zsqrtd.norm_eq_one_iff' (by decide) (u : GaussianInt)).mpr u.isUnit
  rw [norm_eq_re_sq_add_im_sq] at hnorm_u
  have hre_l : -1 ≤ (u : GaussianInt).re := by
    nlinarith [sq_nonneg (u : GaussianInt).im, sq_nonneg ((u : GaussianInt).re + 1)]
  have hre_u : (u : GaussianInt).re ≤ 1 := by
    nlinarith [sq_nonneg (u : GaussianInt).im, sq_nonneg ((u : GaussianInt).re - 1)]
  have him_l : -1 ≤ (u : GaussianInt).im := by
    nlinarith [sq_nonneg (u : GaussianInt).re, sq_nonneg ((u : GaussianInt).im + 1)]
  have him_u : (u : GaussianInt).im ≤ 1 := by
    nlinarith [sq_nonneg (u : GaussianInt).re, sq_nonneg ((u : GaussianInt).im - 1)]
  rcases hz₁ with ⟨hre1, him1⟩
  rcases hz₂ with ⟨hre2, him2⟩
  have hre_mul : (z₁ * (u : GaussianInt)).re =
      z₁.re * (u : GaussianInt).re - z₁.im * (u : GaussianInt).im := by
    rw [Zsqrtd.re_mul]; ring
  have him_mul : (z₁ * (u : GaussianInt)).im =
      z₁.re * (u : GaussianInt).im + z₁.im * (u : GaussianInt).re := by
    rw [Zsqrtd.im_mul]
  rw [hre_mul] at hre2
  rw [him_mul] at him2
  interval_cases ha : (u : GaussianInt).re <;>
    interval_cases hb : (u : GaussianInt).im
  · norm_num at hnorm_u
  · exfalso; linarith
  · norm_num at hnorm_u
  · exfalso; linarith
  · norm_num at hnorm_u
  · exfalso; linarith
  · norm_num at hnorm_u
  · have hu1 : (u : GaussianInt) = 1 := Zsqrtd.ext ha hb
    rw [hu1, mul_one]
  · norm_num at hnorm_u

private lemma toFirstQuad_eq_iff_associated {z₁ z₂ : GaussianInt} (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) :
    toFirstQuad z₁ = toFirstQuad z₂ ↔ Associated z₁ z₂ := by
  refine ⟨fun h ↦ (associated_toFirstQuad z₁).symm.trans (h ▸ associated_toFirstQuad z₂),
    fun h ↦ eq_of_isFirstQuad_of_associated (isFirstQuad_toFirstQuad hz₁)
      (isFirstQuad_toFirstQuad hz₂) ?_⟩
  exact (associated_toFirstQuad z₁).trans (h.trans (associated_toFirstQuad z₂).symm)

/-- For $n \ge 1$, the norm shell of radius $n$ has cardinality $4$ times the cardinality of
its first-quadrant subshell. -/
private lemma twoSquaresCount_eq_four_mul_card_firstQuadShell {n : ℕ} (hn : 1 ≤ n) :
    twoSquaresCount n = 4 * (firstQuadShell n).card := by
  rw [twoSquaresCount_def, ← Fintype.card_fin 4, ← Finset.card_univ, ← Finset.card_product]
  symm
  refine Finset.card_bij (fun p _ ↦ rotUnit p.1 * p.2)
    (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_) (fun z hz ↦ ?_)
  · rw [Finset.mem_product] at hp
    rw [mem_normShellFinset, norm_rotUnit_mul]
    exact (mem_firstQuadShell.mp hp.2).1
  · rw [Finset.mem_product] at hp₁ hp₂
    obtain ⟨hk, hz⟩ := rotUnit_mul_inj (Finset.mem_filter.mp hp₁.2).2
      (Finset.mem_filter.mp hp₂.2).2 heq
    exact Prod.ext hk hz
  · rw [mem_normShellFinset] at hz
    have hz0 : z ≠ 0 := by
      rintro rfl; simp only [Zsqrtd.norm_zero] at hz; omega
    obtain ⟨k, hk⟩ := exists_rotUnit_mul_toFirstQuad z
    refine ⟨(k, toFirstQuad z), Finset.mem_product.mpr ⟨Finset.mem_univ k, ?_⟩, hk⟩
    exact Finset.mem_filter.mpr
      ⟨mem_normShellFinset.mpr ((norm_toFirstQuad z).trans hz), isFirstQuad_toFirstQuad hz0⟩

private lemma firstQuadShell_one : firstQuadShell 1 = {1} := by
  ext z
  simp only [mem_firstQuadShell, Nat.cast_one, Finset.mem_singleton]
  refine ⟨fun ⟨hn, hre, him⟩ ↦ ?_, fun h ↦ by subst h; decide⟩
  have hu : Associated z 1 :=
    associated_one_iff_isUnit.mpr ((Zsqrtd.norm_eq_one_iff' (by decide) z).mp hn)
  exact eq_of_isFirstQuad_of_associated ⟨hre, him⟩ ⟨by decide, by decide⟩ hu

private lemma card_firstQuadShell_one : (firstQuadShell 1).card = 1 := by
  rw [firstQuadShell_one, Finset.card_singleton]

/-! ### Prime divisors of Gaussian norms -/

private lemma exists_dvd_of_two_dvd_norm {z : GaussianInt} (h : (2 : ℤ) ∣ z.norm) :
    ∃ w : GaussianInt, z = ⟨1, 1⟩ * w ∧ z.norm = 2 * w.norm := by
  have hev : Even (z.re ^ 2 + z.im ^ 2) := by
    rw [← norm_eq_re_sq_add_im_sq]
    exact even_iff_two_dvd.mpr h
  simp only [Int.even_add, Int.even_pow] at hev
  rw [Int.even_iff, Int.even_iff] at hev
  let w : GaussianInt := ⟨(z.re + z.im) / 2, (z.im - z.re) / 2⟩
  have hzw : z = ⟨1, 1⟩ * w := by
    ext
    · simp only [w, Zsqrtd.re_mul, one_mul]; omega
    · simp only [w, Zsqrtd.im_mul, one_mul]; omega
  refine ⟨w, hzw, ?_⟩
  conv_lhs => rw [hzw, Zsqrtd.norm_mul]
  rfl

private lemma dvd_or_star_dvd_of_norm_dvd_norm {π z : GaussianInt} (hπ : Prime π)
    (h : π.norm ∣ z.norm) : π ∣ z ∨ star π ∣ z := by
  have hdvd : (π.norm : GaussianInt) ∣ (z.norm : GaussianInt) := by exact_mod_cast h
  rw [Zsqrtd.norm_eq_mul_conj, Zsqrtd.norm_eq_mul_conj] at hdvd
  have hπ_dvd : π ∣ z * star z := (dvd_mul_right π (star π)).trans hdvd
  rcases hπ.dvd_or_dvd hπ_dvd with h1 | h2
  · exact Or.inl h1
  · refine Or.inr ?_
    obtain ⟨c, hc⟩ := h2
    exact ⟨star c, by simpa using congrArg star hc⟩

private lemma exists_dvd_of_prime_mod_four_eq_three_dvd_norm {p : ℕ} (hp : p.Prime)
    (hp3 : p % 4 = 3) {z : GaussianInt} (h : (p : ℤ) ∣ z.norm) :
    ∃ w : GaussianInt, z = (p : GaussianInt) * w ∧ z.norm = (p : ℤ) ^ 2 * w.norm := by
  have : Fact p.Prime := ⟨hp⟩
  have hprime : Prime (p : GaussianInt) := prime_of_nat_prime_of_mod_four_eq_three p hp3
  have hdvd : (p : GaussianInt) ∣ (z.norm : GaussianInt) := by exact_mod_cast h
  rw [Zsqrtd.norm_eq_mul_conj] at hdvd
  have hdiv : (p : GaussianInt) ∣ z := by
    rcases hprime.dvd_or_dvd hdvd with h1 | h2
    · exact h1
    · obtain ⟨c, hc⟩ := h2
      exact ⟨star c, by simpa using congrArg star hc⟩
  obtain ⟨w, rfl⟩ := hdiv
  refine ⟨w, rfl, ?_⟩
  rw [Zsqrtd.norm_mul, Zsqrtd.norm_natCast, sq]

private lemma prime_of_norm_prime {π : GaussianInt} {p : ℕ} (hp : p.Prime)
    (hnorm : π.norm = (p : ℤ)) : Prime π := by
  rw [← UniqueFactorizationMonoid.irreducible_iff_prime]
  refine ⟨fun hu ↦ ?_, fun a b hab ↦ ?_⟩
  · have h1 := (Zsqrtd.norm_eq_one_iff' (by decide) π).mpr hu
    have hp2 := hp.two_le
    omega
  · have hmul : a.norm.natAbs * b.norm.natAbs = p := by
      have h1 : (a * b).norm = (p : ℤ) := hab ▸ hnorm
      rw [Zsqrtd.norm_mul] at h1
      have h2 := congrArg Int.natAbs h1
      rwa [Int.natAbs_mul, Int.natAbs_natCast] at h2
    rcases hp.eq_one_or_self_of_dvd a.norm.natAbs ⟨b.norm.natAbs, hmul.symm⟩ with ha1 | hap
    · refine Or.inl ((Zsqrtd.norm_eq_one_iff' (by decide) a).mp ?_)
      have ha0 := a.norm_nonneg
      omega
    · refine Or.inr ((Zsqrtd.norm_eq_one_iff' (by decide) b).mp ?_)
      have hb1 : b.norm.natAbs = 1 := by nlinarith [hp.pos]
      have hb0 := b.norm_nonneg
      omega

private lemma exists_prime_norm_eq_of_mod_four_eq_one {p : ℕ} (hp : p.Prime) (hp1 : p % 4 = 1) :
    ∃ π : GaussianInt, Prime π ∧ Prime (star π) ∧ π.norm = (p : ℤ) ∧ ¬ Associated π (star π) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨a, b, hab⟩ := Nat.Prime.sq_add_sq (by omega : p % 4 ≠ 3)
  let π : GaussianInt := ⟨(a : ℤ), (b : ℤ)⟩
  have hnorm : π.norm = (p : ℤ) := by
    rw [norm_eq_re_sq_add_im_sq]
    change (a : ℤ) ^ 2 + (b : ℤ) ^ 2 = (p : ℤ)
    exact_mod_cast hab
  have hnorm_star : (star π).norm = (p : ℤ) := by
    rw [Zsqrtd.norm_conj, hnorm]
  have ha0 : 0 < a := by
    by_contra! h0
    obtain rfl : a = 0 := by omega
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add] at hab
    have hbdvd : b ∣ p := ⟨b, by linarith⟩
    rcases (Nat.dvd_prime hp).mp hbdvd with hb1 | hbp
    · rw [hb1, one_pow] at hab; exact absurd hab hp.ne_one.symm
    · rw [hbp] at hab; nlinarith [hp.two_le]
  have hb0 : 0 < b := by
    by_contra! h0
    obtain rfl : b = 0 := by omega
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at hab
    have hadvd : a ∣ p := ⟨a, by linarith⟩
    rcases (Nat.dvd_prime hp).mp hadvd with ha1 | hap
    · rw [ha1, one_pow] at hab; exact absurd hab hp.ne_one.symm
    · rw [hap] at hab; nlinarith [hp.two_le]
  have hab_ne : a ≠ b := by
    rintro rfl
    have hp_eq : p = 2 * a ^ 2 := by linarith
    have hdvd : 2 ∣ p := ⟨a ^ 2, hp_eq⟩
    rcases (Nat.dvd_prime hp).mp hdvd with h21 | h2p
    · exact absurd h21 (by decide)
    · rw [← h2p] at hp1
      exact absurd hp1 (by decide)
  refine ⟨π, prime_of_norm_prime hp hnorm, prime_of_norm_prime hp hnorm_star, hnorm, ?_⟩
  rintro ⟨u, hu⟩
  have his : IsFirstQuad π :=
    ⟨(by exact_mod_cast ha0 : (0 : ℤ) < (a : ℤ)),
      (by exact_mod_cast hb0.le : (0 : ℤ) ≤ (b : ℤ))⟩
  have hstar_def : toFirstQuad (star π) = (⟨(b : ℤ), (a : ℤ)⟩ : GaussianInt) := by
    unfold toFirstQuad
    have _hre : (0 : ℤ) < (a : ℤ) := by exact_mod_cast ha0
    have _him : (0 : ℤ) < (b : ℤ) := by exact_mod_cast hb0
    simp only [π, Zsqrtd.star_mk]
    rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
      ite_eq_right_iff.mpr (by omega)]
    ext <;> simp
  have hπ_assoc : Associated π (star π) := ⟨u, hu⟩
  have hassoc : Associated π (toFirstQuad (star π)) :=
    hπ_assoc.trans (associated_toFirstQuad (star π)).symm
  have his_star : IsFirstQuad (⟨(b : ℤ), (a : ℤ)⟩ : GaussianInt) :=
    ⟨(by exact_mod_cast hb0 : (0 : ℤ) < (b : ℤ)),
      (by exact_mod_cast ha0.le : (0 : ℤ) ≤ (a : ℤ))⟩
  have heq := eq_of_isFirstQuad_of_associated his (hstar_def ▸ his_star) hassoc
  rw [hstar_def, Zsqrtd.ext_iff] at heq
  exact hab_ne (Int.ofNat.inj heq.1)

/-! ### Prime-power shell cardinalities -/

private lemma associated_pow_of_norm_eq_two_pow :
    ∀ (k : ℕ) {z : GaussianInt}, z.norm = (2 : ℤ) ^ k → Associated z (⟨1, 1⟩ ^ k)
  | 0, z, hz => by
    rw [pow_zero] at hz ⊢
    exact associated_one_iff_isUnit.mpr ((Zsqrtd.norm_eq_one_iff' (by decide) z).mp hz)
  | k + 1, z, hz => by
    rw [pow_succ'] at hz
    obtain ⟨w, rfl, hwn⟩ := exists_dvd_of_two_dvd_norm ⟨(2 : ℤ) ^ k, hz⟩
    have hw : w.norm = (2 : ℤ) ^ k := by linarith
    rw [pow_succ']
    exact Associated.mul_left ⟨1, 1⟩ (associated_pow_of_norm_eq_two_pow k hw)

private lemma card_firstQuadShell_two_pow (k : ℕ) : (firstQuadShell (2 ^ k)).card = 1 := by
  have h2k_ne : (⟨1, 1⟩ ^ k : GaussianInt) ≠ 0 :=
    pow_ne_zero k (by decide)
  have hnorm_2k : (⟨1, 1⟩ ^ k : GaussianInt).norm = ((2 ^ k : ℕ) : ℤ) := by
    rw [norm_pow_eq]; rfl
  have heq : firstQuadShell (2 ^ k) = {toFirstQuad (⟨1, 1⟩ ^ k)} := by
    ext z
    simp only [Finset.mem_singleton, Finset.mem_filter, firstQuadShell, mem_normShellFinset]
    refine ⟨fun ⟨hz, hfq⟩ ↦ ?_, fun h ↦ ?_⟩
    · rw [← toFirstQuad_of_isFirstQuad hfq]
      have hz0 : z ≠ 0 := by
        rintro rfl; simp only [Zsqrtd.norm_zero] at hz
        have : (0 : ℤ) < ((2 ^ k : ℕ) : ℤ) := by positivity
        omega
      exact (toFirstQuad_eq_iff_associated hz0 h2k_ne).mpr
        (associated_pow_of_norm_eq_two_pow k (by exact_mod_cast hz))
    · subst h
      exact ⟨(norm_toFirstQuad _).trans hnorm_2k, isFirstQuad_toFirstQuad h2k_ne⟩
  rw [heq, Finset.card_singleton]

private lemma firstQuadShell_prime_mod_four_eq_three_empty {p : ℕ} (hp3 : p % 4 = 3) :
    firstQuadShell p = ∅ := by
  ext z
  simp only [mem_firstQuadShell, Finset.notMem_empty, iff_false, not_and]
  intro hnorm _ _
  have hmod : (z.re : ZMod 4) ^ 2 + (z.im : ZMod 4) ^ 2 = (p : ZMod 4) := by
    have h1 := congrArg (Int.cast : ℤ → ZMod 4) ((norm_eq_re_sq_add_im_sq z).symm.trans hnorm)
    simpa using h1
  have hp4 : (p : ZMod 4) = 3 := by
    rw [← ZMod.natCast_mod p 4, hp3]; rfl
  rw [hp4] at hmod
  have hno : ∀ a b : ZMod 4, a ^ 2 + b ^ 2 ≠ 3 := by decide
  exact hno (z.re : ZMod 4) (z.im : ZMod 4) hmod

private lemma card_firstQuadShell_prime_pow_of_mod_four_eq_three {p : ℕ} (hp : p.Prime)
    (hp3 : p % 4 = 3) :
    ∀ k : ℕ, (firstQuadShell (p ^ k)).card = if Even k then 1 else 0
  | 0 => by simp [card_firstQuadShell_one]
  | 1 => by
    rw [pow_one, firstQuadShell_prime_mod_four_eq_three_empty hp3, Finset.card_empty,
      ite_eq_right_iff.mpr fun h ↦ absurd h Nat.not_even_one]
  | k + 2 => by
    have heven : Even (k + 2) ↔ Even k := by simp [Nat.even_add]
    have hite : (if Even (k + 2) then 1 else 0) = if Even k then 1 else 0 := by
      by_cases hk : Even k
      · simp [heven.mpr hk, hk]
      · simp [mt heven.mp hk, hk]
    rw [hite, ← card_firstQuadShell_prime_pow_of_mod_four_eq_three hp hp3 k]
    symm
    refine Finset.card_bij (fun w _ ↦ (p : GaussianInt) * w)
      (fun w hw ↦ ?_) (fun w₁ _ w₂ _ heq ↦ ?_) (fun z hz ↦ ?_)
    · rw [mem_firstQuadShell] at hw ⊢
      have hp0 : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
      have hre_w : ((p : GaussianInt) * w).re = (p : ℤ) * w.re := by simp
      have him_w : ((p : GaussianInt) * w).im = (p : ℤ) * w.im := by simp
      refine ⟨?_, ?_, ?_⟩
      · rw [Zsqrtd.norm_mul, Zsqrtd.norm_natCast, hw.1]; push_cast; ring
      · rw [hre_w]; exact mul_pos hp0 hw.2.1
      · rw [him_w]; exact mul_nonneg hp0.le hw.2.2
    · exact mul_left_cancel₀ (by exact_mod_cast hp.ne_zero) heq
    · rw [mem_firstQuadShell] at hz
      have hdvd : (p : ℤ) ∣ z.norm := by
        rw [hz.1, Nat.cast_pow, pow_succ']
        exact dvd_mul_right (p : ℤ) _
      obtain ⟨w, rfl, hwn⟩ := exists_dvd_of_prime_mod_four_eq_three_dvd_norm hp hp3 hdvd
      refine ⟨w, mem_firstQuadShell.mpr ?_, rfl⟩
      have hp0 : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
      have hp2_ne : (p : ℤ) ^ 2 ≠ 0 := pow_ne_zero 2 hp0.ne'
      have hw_norm : w.norm = ((p ^ k : ℕ) : ℤ) := by
        apply mul_left_cancel₀ hp2_ne
        rw [← hwn, hz.1]
        push_cast; ring
      have hre_w : ((p : GaussianInt) * w).re = (p : ℤ) * w.re := by simp
      have him_w : ((p : GaussianInt) * w).im = (p : ℤ) * w.im := by simp
      rw [hre_w, him_w] at hz
      exact ⟨hw_norm, pos_of_mul_pos_right hz.2.1 hp0.le, nonneg_of_mul_nonneg_right hz.2.2 hp0⟩

private lemma exists_associated_pow_mul_conj_pow {π : GaussianInt} {p : ℕ}
    (hπ : Prime π) (hnorm : π.norm = (p : ℤ)) :
    ∀ (k : ℕ) {z : GaussianInt}, z.norm = (p : ℤ) ^ k →
      ∃ j ≤ k, Associated z (π ^ j * (star π) ^ (k - j))
  | 0, z, hz => by
    refine ⟨0, le_rfl, ?_⟩
    rw [pow_zero] at hz
    simp only [Nat.sub_zero, pow_zero, mul_one]
    exact associated_one_iff_isUnit.mpr ((Zsqrtd.norm_eq_one_iff' (by decide) z).mp hz)
  | k + 1, z, hz => by
    have hdvd : π.norm ∣ z.norm := by
      rw [hnorm, hz, pow_succ']
      exact dvd_mul_right (p : ℤ) _
    have hp_ne : (p : ℤ) ≠ 0 := by
      rintro h0; rw [h0] at hnorm; exact hπ.ne_zero (_root_.GaussianInt.norm_eq_zero.mp hnorm)
    rcases dvd_or_star_dvd_of_norm_dvd_norm hπ hdvd with ⟨w, rfl⟩ | ⟨w, rfl⟩
    · have hwn : w.norm = (p : ℤ) ^ k := by
        apply mul_left_cancel₀ hp_ne
        calc (p : ℤ) * w.norm = π.norm * w.norm := by rw [hnorm]
          _ = (π * w).norm := (Zsqrtd.norm_mul π w).symm
          _ = (p : ℤ) ^ (k + 1) := hz
          _ = (p : ℤ) * (p : ℤ) ^ k := pow_succ' _ _
      obtain ⟨j, hjk, hj⟩ := exists_associated_pow_mul_conj_pow hπ hnorm k hwn
      refine ⟨j + 1, Nat.succ_le_succ hjk, ?_⟩
      rw [Nat.succ_sub_succ_eq_sub, pow_succ', mul_assoc]
      exact Associated.mul_left π hj
    · have hwn : w.norm = (p : ℤ) ^ k := by
        apply mul_left_cancel₀ hp_ne
        calc (p : ℤ) * w.norm = (star π).norm * w.norm := by rw [Zsqrtd.norm_conj, hnorm]
          _ = (star π * w).norm := (Zsqrtd.norm_mul (star π) w).symm
          _ = (p : ℤ) ^ (k + 1) := hz
          _ = (p : ℤ) * (p : ℤ) ^ k := pow_succ' _ _
      obtain ⟨j, hjk, hj⟩ := exists_associated_pow_mul_conj_pow hπ hnorm k hwn
      refine ⟨j, Nat.le_succ_of_le hjk, ?_⟩
      rw [Nat.succ_sub hjk, pow_succ', mul_left_comm (π ^ j) (star π)]
      exact Associated.mul_left (star π) hj

private lemma card_firstQuadShell_prime_pow_of_mod_four_eq_one {p : ℕ} (hp : p.Prime)
    (hp1 : p % 4 = 1) (k : ℕ) : (firstQuadShell (p ^ k)).card = k + 1 := by
  obtain ⟨π, hπ, hπ_star, hnorm, hnot_assoc⟩ := exists_prime_norm_eq_of_mod_four_eq_one hp hp1
  have hπ_ne : π ≠ 0 := hπ.ne_zero
  have hstar_ne : star π ≠ 0 := hπ_star.ne_zero
  have hprod_norm (j : ℕ) (hj : j ≤ k) :
      (π ^ j * (star π) ^ (k - j)).norm = ((p ^ k : ℕ) : ℤ) := by
    rw [Zsqrtd.norm_mul, norm_pow_eq, norm_pow_eq, Zsqrtd.norm_conj, hnorm,
      ← pow_add, Nat.add_sub_of_le hj, Nat.cast_pow]
  have hprod_ne (j : ℕ) : π ^ j * (star π) ^ (k - j) ≠ 0 :=
    mul_ne_zero (pow_ne_zero j hπ_ne) (pow_ne_zero (k - j) hstar_ne)
  rw [← Finset.card_range (k + 1)]
  symm
  refine Finset.card_bij (fun j _ ↦ toFirstQuad (π ^ j * (star π) ^ (k - j)))
    (fun j hj ↦ ?_) (fun j₁ hj₁ j₂ hj₂ heq ↦ ?_) (fun z hz ↦ ?_)
  · have hle : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    exact Finset.mem_filter.mpr
      ⟨mem_normShellFinset.mpr ((norm_toFirstQuad _).trans (hprod_norm j hle)),
        isFirstQuad_toFirstQuad (hprod_ne j)⟩
  · have hle1 : j₁ ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hj₁)
    have hle2 : j₂ ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hj₂)
    have hassoc := (toFirstQuad_eq_iff_associated (hprod_ne j₁) (hprod_ne j₂)).mp heq
    by_contra hne
    have hlt_or : j₁ < j₂ ∨ j₂ < j₁ := lt_or_gt_of_ne hne
    have hstep {a b : ℕ} (hab : a < b) (hb : b ≤ k)
        (ha : Associated (π ^ a * (star π) ^ (k - a)) (π ^ b * (star π) ^ (k - b))) : False := by
      have hba : b = a + (b - a) := (Nat.add_sub_of_le hab.le).symm
      have hka : k - a = (k - b) + (b - a) := by omega
      have h1 : π ^ a * (star π) ^ (k - a) =
          (π ^ a * (star π) ^ (k - b)) * (star π) ^ (b - a) := by
        rw [hka, pow_add]; ring
      have h2 : π ^ b * (star π) ^ (k - b) =
          (π ^ a * (star π) ^ (k - b)) * π ^ (b - a) := by
        calc π ^ b * (star π) ^ (k - b)
            = π ^ (a + (b - a)) * (star π) ^ (k - b) := by rw [← hba]
          _ = (π ^ a * π ^ (b - a)) * (star π) ^ (k - b) := by rw [pow_add]
          _ = (π ^ a * (star π) ^ (k - b)) * π ^ (b - a) := by ring
      rw [h1, h2] at ha
      have hcancel := Associated.of_mul_left ha (Associated.refl _)
        (mul_ne_zero (pow_ne_zero a hπ_ne) (pow_ne_zero (k - b) hstar_ne))
      have hdvd_pow : π ∣ (star π) ^ (b - a) :=
        (dvd_pow_self π (by omega : b - a ≠ 0)).trans hcancel.symm.dvd
      have hdvd : π ∣ star π := hπ.dvd_of_dvd_pow hdvd_pow
      exact hnot_assoc (hπ.associated_of_dvd hπ_star hdvd)
    rcases hlt_or with h1 | h2
    · exact hstep h1 hle2 hassoc
    · exact hstep h2 hle1 hassoc.symm
  · rw [mem_firstQuadShell] at hz
    have hzn : z.norm = (p : ℤ) ^ k := by exact_mod_cast hz.1
    obtain ⟨j, hjk, hj⟩ := exists_associated_pow_mul_conj_pow hπ hnorm k hzn
    have hz0 : z ≠ 0 := by
      rintro rfl; simp only [Zsqrtd.norm_zero] at hz
      have hpos : (0 : ℤ) < ((p ^ k : ℕ) : ℤ) := by exact_mod_cast pow_pos hp.pos k
      omega
    refine ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hjk), ?_⟩
    rw [← toFirstQuad_of_isFirstQuad ⟨hz.2.1, hz.2.2⟩]
    exact (toFirstQuad_eq_iff_associated (hprod_ne j) hz0).mpr hj.symm

/-! ### Multiplicativity of `firstQuadShell` on coprime factors -/

private lemma isRelPrime_of_norm_coprime {z w : GaussianInt}
    (hcop : Nat.Coprime z.norm.natAbs w.norm.natAbs) : IsRelPrime z w := by
  intro d hdz hdw
  have hd1 : d.norm.natAbs ∣ z.norm.natAbs := by
    obtain ⟨c, rfl⟩ := hdz; rw [Zsqrtd.norm_mul, Int.natAbs_mul]; exact dvd_mul_right _ _
  have hd2 : d.norm.natAbs ∣ w.norm.natAbs := by
    obtain ⟨c, rfl⟩ := hdw; rw [Zsqrtd.norm_mul, Int.natAbs_mul]; exact dvd_mul_right _ _
  have hd_one : d.norm.natAbs = 1 :=
    Nat.eq_one_of_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hd1 hd2)
  have hd_norm : d.norm = 1 := by have := d.norm_nonneg; omega
  exact (Zsqrtd.norm_eq_one_iff' (by decide) d).mp hd_norm

private lemma exists_mul_associated_of_prime_pow_mul {p : ℕ} (hp : p.Prime)
    {m : ℕ} (hm : 1 ≤ m) (hnot_dvd : ¬ p ∣ m) :
    ∀ (k : ℕ) {u : GaussianInt}, u.norm = ((p ^ k * m : ℕ) : ℤ) →
      ∃ z ∈ firstQuadShell (p ^ k), ∃ w ∈ firstQuadShell m, Associated (z * w) u := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro u hu
    rcases k with _ | k'
    · have _hm0 : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
      have hu_m : u.norm = (m : ℤ) := by
        simpa only [pow_zero, one_mul] using hu
      have hu0 : u ≠ 0 := by
        rintro rfl; rw [Zsqrtd.norm_zero] at hu_m; linarith
      refine ⟨1, by simp [firstQuadShell_one], toFirstQuad u, ?_, ?_⟩
      · rw [mem_firstQuadShell, norm_toFirstQuad]
        exact ⟨hu_m, isFirstQuad_toFirstQuad hu0⟩
      · rw [one_mul]; exact associated_toFirstQuad u
    · have hp0 : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
      have hmod : p = 2 ∨ p % 4 = 1 ∨ p % 4 = 3 := by
        rcases hp.eq_two_or_odd with rfl | hodd
        · exact Or.inl rfl
        · right; omega
      have hstep_factor {π u' : GaussianInt} (hu_eq : u = π * u')
          (hπ_norm : π.norm = (p : ℤ)) :
          ∃ z ∈ firstQuadShell (p ^ (k' + 1)), ∃ w ∈ firstQuadShell m, Associated (z * w) u := by
        have hu'_norm : u'.norm = ((p ^ k' * m : ℕ) : ℤ) := by
          apply mul_left_cancel₀ hp0.ne'
          calc (p : ℤ) * u'.norm = π.norm * u'.norm := by rw [hπ_norm]
            _ = (π * u').norm := (Zsqrtd.norm_mul π u').symm
            _ = u.norm := by rw [← hu_eq]
            _ = ((p ^ (k' + 1) * m : ℕ) : ℤ) := hu
            _ = (p : ℤ) * ((p ^ k' * m : ℕ) : ℤ) := by push_cast; ring
        obtain ⟨z', hz', w, hw, hassoc⟩ :=
          ih k' (Nat.lt_succ_self k') hu'_norm
        have hπz_norm : (π * z').norm = ((p ^ (k' + 1) : ℕ) : ℤ) := by
          rw [Zsqrtd.norm_mul, hπ_norm, (mem_firstQuadShell.mp hz').1]
          push_cast; ring
        have hπz_ne : π * z' ≠ 0 := by
          rintro h0
          have h0n := congrArg Zsqrtd.norm h0
          rw [hπz_norm, Zsqrtd.norm_zero] at h0n
          have hpos : (0 : ℤ) < ((p ^ (k' + 1) : ℕ) : ℤ) := by
            exact_mod_cast pow_pos hp.pos (k' + 1)
          linarith
        refine ⟨toFirstQuad (π * z'), Finset.mem_filter.mpr
          ⟨mem_normShellFinset.mpr ((norm_toFirstQuad _).trans hπz_norm),
            isFirstQuad_toFirstQuad hπz_ne⟩, w, hw, ?_⟩
        refine (Associated.mul_right (associated_toFirstQuad (π * z')) w).trans ?_
        rw [mul_assoc, hu_eq]
        exact Associated.mul_left π hassoc
      rcases hmod with rfl | hp1 | hp3
      · have hdvd : (2 : ℤ) ∣ u.norm := by
          rw [hu]; push_cast; rw [pow_succ', mul_assoc]; exact dvd_mul_right (2 : ℤ) _
        obtain ⟨u', hu_eq, _⟩ := exists_dvd_of_two_dvd_norm hdvd
        exact hstep_factor hu_eq rfl
      · obtain ⟨π, hπ, _, hπ_norm, _⟩ := exists_prime_norm_eq_of_mod_four_eq_one hp hp1
        have hdvd : π.norm ∣ u.norm := by
          rw [hπ_norm, hu]; push_cast; rw [pow_succ', mul_assoc]; exact dvd_mul_right (p : ℤ) _
        rcases dvd_or_star_dvd_of_norm_dvd_norm hπ hdvd with ⟨u', hu_eq⟩ | ⟨u', hu_eq⟩
        · exact hstep_factor hu_eq hπ_norm
        · exact hstep_factor hu_eq ((Zsqrtd.norm_conj π).trans hπ_norm)
      · have hdvd : (p : ℤ) ∣ u.norm := by
          rw [hu]; push_cast; rw [pow_succ', mul_assoc]; exact dvd_mul_right (p : ℤ) _
        obtain ⟨u', hu_eq, hu_norm⟩ := exists_dvd_of_prime_mod_four_eq_three_dvd_norm hp hp3 hdvd
        rcases k' with _ | k''
        · exfalso
          rw [hu, zero_add, pow_one, Nat.cast_mul] at hu_norm
          have hpm : (p : ℤ) ∣ (m : ℤ) :=
            ⟨u'.norm, mul_left_cancel₀ hp0.ne' (by linarith)⟩
          exact hnot_dvd (Int.ofNat_dvd.mp hpm)
        · have hu'_norm : u'.norm = ((p ^ k'' * m : ℕ) : ℤ) := by
            apply mul_left_cancel₀ (pow_ne_zero 2 hp0.ne')
            rw [← hu_norm, hu]
            push_cast; ring
          obtain ⟨z', hz', w, hw, hassoc⟩ :=
            ih k'' (by omega) hu'_norm
          have hpz_norm : ((p : GaussianInt) * z').norm = ((p ^ (k'' + 2) : ℕ) : ℤ) := by
            rw [Zsqrtd.norm_mul, Zsqrtd.norm_natCast, (mem_firstQuadShell.mp hz').1]
            push_cast; ring
          have hpz_fq : IsFirstQuad ((p : GaussianInt) * z') := by
            rcases (mem_firstQuadShell.mp hz').2 with ⟨hre, him⟩
            have hre_z : ((p : GaussianInt) * z').re = (p : ℤ) * z'.re := by simp
            have him_z : ((p : GaussianInt) * z').im = (p : ℤ) * z'.im := by simp
            exact ⟨hre_z ▸ mul_pos hp0 hre, him_z ▸ mul_nonneg hp0.le him⟩
          refine ⟨(p : GaussianInt) * z',
            Finset.mem_filter.mpr ⟨mem_normShellFinset.mpr hpz_norm, hpz_fq⟩, w, hw, ?_⟩
          rw [mul_assoc, hu_eq]
          exact Associated.mul_left (p : GaussianInt) hassoc

private lemma card_firstQuadShell_prime_pow_mul {p : ℕ} (hp : p.Prime) (k : ℕ)
    {m : ℕ} (hm : 1 ≤ m) (hnot_dvd : ¬ p ∣ m) :
    (firstQuadShell (p ^ k * m)).card =
      (firstQuadShell (p ^ k)).card * (firstQuadShell m).card := by
  rw [← Finset.card_product]
  symm
  have hcop : Nat.Coprime (p ^ k) m :=
    (hp.coprime_iff_not_dvd.mpr hnot_dvd).pow_left k
  have hprod_ne {z w : GaussianInt} (hz : z ∈ firstQuadShell (p ^ k))
      (hw : w ∈ firstQuadShell m) : z * w ≠ 0 := by
    have hzn := (mem_firstQuadShell.mp hz).1
    have hwn := (mem_firstQuadShell.mp hw).1
    rintro h0
    have h0n := congrArg Zsqrtd.norm h0
    rw [Zsqrtd.norm_mul, hzn, hwn, Zsqrtd.norm_zero] at h0n
    have hpos : (0 : ℤ) < ((p ^ k : ℕ) : ℤ) * (m : ℤ) :=
      mul_pos (by exact_mod_cast pow_pos hp.pos k) (by exact_mod_cast hm)
    omega
  refine Finset.card_bij (fun p _ ↦ toFirstQuad (p.1 * p.2))
    (fun p hp_mem ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_) (fun u hu ↦ ?_)
  · rw [Finset.mem_product] at hp_mem
    have hzn := (mem_firstQuadShell.mp hp_mem.1).1
    have hwn := (mem_firstQuadShell.mp hp_mem.2).1
    refine Finset.mem_filter.mpr ⟨mem_normShellFinset.mpr ?_,
      isFirstQuad_toFirstQuad (hprod_ne hp_mem.1 hp_mem.2)⟩
    rw [norm_toFirstQuad, Zsqrtd.norm_mul, hzn, hwn, Nat.cast_mul]
  · rw [Finset.mem_product] at hp₁ hp₂
    have hassoc := (toFirstQuad_eq_iff_associated
      (hprod_ne hp₁.1 hp₁.2) (hprod_ne hp₂.1 hp₂.2)).mp heq
    have hrel1 : IsRelPrime p₁.1 p₂.2 := by
      apply isRelPrime_of_norm_coprime
      have h1 : p₁.1.norm.natAbs = p ^ k :=
        Int.ofNat.inj ((Int.natAbs_of_nonneg p₁.1.norm_nonneg).trans
          (mem_firstQuadShell.mp hp₁.1).1)
      have h2 : p₂.2.norm.natAbs = m :=
        Int.ofNat.inj ((Int.natAbs_of_nonneg p₂.2.norm_nonneg).trans
          (mem_firstQuadShell.mp hp₂.2).1)
      rwa [h1, h2]
    have hrel2 : IsRelPrime p₂.1 p₁.2 := by
      apply isRelPrime_of_norm_coprime
      have h1 : p₂.1.norm.natAbs = p ^ k :=
        Int.ofNat.inj ((Int.natAbs_of_nonneg p₂.1.norm_nonneg).trans
          (mem_firstQuadShell.mp hp₂.1).1)
      have h2 : p₁.2.norm.natAbs = m :=
        Int.ofNat.inj ((Int.natAbs_of_nonneg p₁.2.norm_nonneg).trans
          (mem_firstQuadShell.mp hp₁.2).1)
      rwa [h1, h2]
    have hdvd1 : p₁.1 ∣ p₂.1 :=
      hrel1.dvd_of_dvd_mul_right ((dvd_mul_right p₁.1 p₁.2).trans hassoc.dvd)
    have hdvd2 : p₂.1 ∣ p₁.1 :=
      hrel2.dvd_of_dvd_mul_right ((dvd_mul_right p₂.1 p₂.2).trans hassoc.symm.dvd)
    have hz_eq : p₁.1 = p₂.1 :=
      eq_of_isFirstQuad_of_associated (Finset.mem_filter.mp hp₁.1).2
        (Finset.mem_filter.mp hp₂.1).2 (associated_of_dvd_dvd hdvd1 hdvd2)
    have hp1_ne : p₁.1 ≠ 0 := left_ne_zero_of_mul (hprod_ne hp₁.1 hp₁.2)
    have hw_assoc : Associated p₁.2 p₂.2 :=
      Associated.of_mul_left hassoc (hz_eq ▸ Associated.refl _) hp1_ne
    have hw_eq : p₁.2 = p₂.2 :=
      eq_of_isFirstQuad_of_associated (Finset.mem_filter.mp hp₁.2).2
        (Finset.mem_filter.mp hp₂.2).2 hw_assoc
    exact Prod.ext hz_eq hw_eq
  · obtain ⟨z, hz, w, hw, hassoc⟩ :=
      exists_mul_associated_of_prime_pow_mul hp hm hnot_dvd k (mem_firstQuadShell.mp hu).1
    have hu0 : u ≠ 0 := by
      rintro rfl
      have h1 := (mem_firstQuadShell.mp hu).1
      rw [Zsqrtd.norm_zero] at h1
      have hpos : (0 : ℤ) < ((p ^ k * m : ℕ) : ℤ) := by
        exact_mod_cast mul_pos (pow_pos hp.pos k) hm
      omega
    refine ⟨(z, w), Finset.mem_product.mpr ⟨hz, hw⟩, ?_⟩
    rw [← toFirstQuad_of_isFirstQuad (Finset.mem_filter.mp hu).2]
    exact (toFirstQuad_eq_iff_associated (hprod_ne hz hw) hu0).mpr hassoc

/-! ### Divisor sum of $\chi_4$ and Jacobi's Two-Squares Theorem -/

/-- The divisor sum $\sum_{d \mid n} \chi_4(d)$ for $n \in \mathbb{N}$. -/
private def chiFourDivisorSum (n : ℕ) : ℤ :=
  ∑ d ∈ n.divisors, ZMod.χ₄ (d : ZMod 4)

private lemma chiFourDivisorSum_one : chiFourDivisorSum 1 = 1 := by decide

private lemma chiFour_natCast_mul (a b : ℕ) :
    ZMod.χ₄ ((a * b : ℕ) : ZMod 4) = ZMod.χ₄ (a : ZMod 4) * ZMod.χ₄ (b : ZMod 4) := by
  rw [Nat.cast_mul, map_mul]

private lemma chiFourDivisorSum_mul_of_coprime {a b : ℕ} (hcop : Nat.Coprime a b) :
    chiFourDivisorSum (a * b) = chiFourDivisorSum a * chiFourDivisorSum b := by
  have hmul : (a * b).divisors = (a.divisors ×ˢ b.divisors).image (fun p ↦ p.1 * p.2) := by
    ext d
    simp only [Nat.mem_divisors, Finset.mem_image, Finset.mem_product, Prod.exists]
    constructor
    · rintro ⟨hd, hab0⟩
      have hd_eq : d = d.gcd a * d.gcd b := by
        have h1 : d.gcd a ∣ a := Nat.gcd_dvd_right d a
        have h2 : d.gcd b ∣ b := Nat.gcd_dvd_right d b
        have hgcd_cop : Nat.Coprime (d.gcd a) (d.gcd b) :=
          (hcop.coprime_dvd_left h1).coprime_dvd_right h2
        have hg1 : d.gcd a ∣ d := Nat.gcd_dvd_left d a
        have hg2 : d.gcd b ∣ d := Nat.gcd_dvd_left d b
        have hmul_dvd : d.gcd a * d.gcd b ∣ d := hgcd_cop.mul_dvd_of_dvd_of_dvd hg1 hg2
        have hpos : 0 < d.gcd a :=
          Nat.gcd_pos_of_pos_left a (Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hab0))
        have hcop_left : Nat.Coprime (d / d.gcd a) (a / d.gcd a) :=
          Nat.coprime_div_gcd_div_gcd hpos
        have hd_div_dvd_b : d / d.gcd a ∣ b := by
          have hd_eq1 : d / d.gcd a * d.gcd a = d := Nat.div_mul_cancel hg1
          have ha_eq1 : a / d.gcd a * d.gcd a = a := Nat.div_mul_cancel h1
          have hmul_eq : (d / d.gcd a) * d.gcd a ∣ (a / d.gcd a * b) * d.gcd a := by
            rw [hd_eq1, mul_assoc, mul_comm b, ← mul_assoc, ha_eq1]; exact hd
          exact hcop_left.dvd_of_dvd_mul_left (Nat.dvd_of_mul_dvd_mul_right hpos hmul_eq)
        have hd_dvd_mul : d ∣ d.gcd a * d.gcd b := by
          have hd_eq1 : d = d.gcd a * (d / d.gcd a) := (Nat.mul_div_cancel' hg1).symm
          have hdiv_dvd_gb : d / d.gcd a ∣ d.gcd b :=
            Nat.dvd_gcd (Nat.div_dvd_of_dvd hg1) hd_div_dvd_b
          calc d = d.gcd a * (d / d.gcd a) := hd_eq1
            _ ∣ d.gcd a * d.gcd b := Nat.mul_dvd_mul_left _ hdiv_dvd_gb
        exact Nat.dvd_antisymm hd_dvd_mul hmul_dvd
      refine ⟨d.gcd a, d.gcd b, ⟨⟨Nat.gcd_dvd_right d a, left_ne_zero_of_mul hab0⟩,
        ⟨Nat.gcd_dvd_right d b, right_ne_zero_of_mul hab0⟩⟩, hd_eq.symm⟩
    · rintro ⟨d₁, d₂, ⟨⟨hd1, ha0⟩, ⟨hd2, hb0⟩⟩, rfl⟩
      exact ⟨Nat.mul_dvd_mul hd1 hd2, mul_ne_zero ha0 hb0⟩
  have hinj : Set.InjOn (fun p : ℕ × ℕ ↦ p.1 * p.2) ↑(a.divisors ×ˢ b.divisors) := by
    rintro ⟨d₁, e₁⟩ h1 ⟨d₂, e₂⟩ h2 heq
    dsimp only at heq
    simp only [Finset.mem_coe, Finset.mem_product, Nat.mem_divisors] at h1 h2
    have hcop12 : Nat.Coprime d₁ e₂ :=
      (hcop.coprime_dvd_left h1.1.1).coprime_dvd_right h2.2.1
    have hcop21 : Nat.Coprime d₂ e₁ :=
      (hcop.coprime_dvd_left h2.1.1).coprime_dvd_right h1.2.1
    have hd12 : d₁ ∣ d₂ := hcop12.dvd_of_dvd_mul_right (heq ▸ dvd_mul_right d₁ e₁)
    have hd21 : d₂ ∣ d₁ := hcop21.dvd_of_dvd_mul_right (heq.symm ▸ dvd_mul_right d₂ e₂)
    obtain rfl : d₁ = d₂ := Nat.dvd_antisymm hd12 hd21
    have hd_pos : 0 < d₁ := Nat.pos_of_dvd_of_pos h1.1.1 (Nat.pos_of_ne_zero h1.1.2)
    exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left hd_pos heq)
  rw [chiFourDivisorSum, hmul, Finset.sum_image hinj, Finset.sum_product]
  simp only [chiFour_natCast_mul]
  rw [← Finset.sum_mul_sum, chiFourDivisorSum, chiFourDivisorSum]

private lemma chiFourDivisorSum_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    chiFourDivisorSum (p ^ k) = ((firstQuadShell (p ^ k)).card : ℤ) := by
  rw [chiFourDivisorSum, Nat.divisors_prime_pow hp, Finset.sum_map]
  have hterm (j : ℕ) :
      ZMod.χ₄ (((Function.Embedding.mk (p ^ ·) (Nat.pow_right_injective hp.two_le)) j : ℕ) :
        ZMod 4) = ZMod.χ₄ (p : ZMod 4) ^ j := by
    change ZMod.χ₄ ((p ^ j : ℕ) : ZMod 4) = ZMod.χ₄ (p : ZMod 4) ^ j
    rw [Nat.cast_pow, map_pow]
  simp_rw [hterm]
  have hmod : p = 2 ∨ p % 4 = 1 ∨ p % 4 = 3 := by
    rcases hp.eq_two_or_odd with rfl | hodd
    · exact Or.inl rfl
    · right; omega
  rcases hmod with rfl | hp1 | hp3
  · rw [card_firstQuadShell_two_pow, Nat.cast_one]
    have h2 : ZMod.χ₄ ((2 : ℕ) : ZMod 4) = 0 := by decide
    rw [h2]
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ih, zero_pow (Nat.succ_ne_zero k), add_zero]
  · rw [card_firstQuadShell_prime_pow_of_mod_four_eq_one hp hp1]
    have h1 : ZMod.χ₄ (p : ZMod 4) = 1 := ZMod.χ₄_nat_one_mod_four hp1
    simp [h1]
  · rw [card_firstQuadShell_prime_pow_of_mod_four_eq_three hp hp3]
    have h3 : ZMod.χ₄ (p : ZMod 4) = -1 := ZMod.χ₄_nat_three_mod_four hp3
    rw [h3]
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      by_cases hk : Even k
      · obtain ⟨m, rfl⟩ := hk
        have hnot : ¬ Even (m + m + 1) := by
          rw [← two_mul]
          exact Nat.not_even_two_mul_add_one m
        have hpow : (-1 : ℤ) ^ (m + m + 1) = -1 := by
          rw [← two_mul, pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul]
        have hk_ev : Even (m + m) := ⟨m, rfl⟩
        simp [hk_ev, hnot, hpow]
      · have hev : Even (k + 1) := Nat.even_add_one.mpr hk
        rw [Nat.not_even_iff_odd] at hk
        obtain ⟨m, rfl⟩ := hk
        have hpow : (-1 : ℤ) ^ (2 * m + 1 + 1) = 1 := by
          rw [show 2 * m + 1 + 1 = 2 * (m + 1) by ring, pow_mul, neg_one_sq, one_pow]
        simp [hev, Nat.not_even_two_mul_add_one m, hpow]

private lemma card_firstQuadShell_eq_chiFourDivisorSum :
    ∀ {n : ℕ}, 1 ≤ n → ((firstQuadShell n).card : ℤ) = chiFourDivisorSum n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    rcases eq_or_lt_of_le hn with rfl | hgt
    · rw [card_firstQuadShell_one, chiFourDivisorSum_one, Nat.cast_one]
    · let p := n.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hn0 : n ≠ 0 := by omega
      let k := n.factorization p
      let m := ordCompl[p] n
      have hpm : p ^ k * m = n := Nat.ordProj_mul_ordCompl_eq_self n p
      have hm1 : 1 ≤ m := Nat.ordCompl_pos p hn0
      have hnot_dvd : ¬ p ∣ m := Nat.not_dvd_ordCompl hp hn0
      have hk1 : 1 ≤ k :=
        (hp.dvd_iff_one_le_factorization hn0).mp (Nat.minFac_dvd n)
      have hpk_gt : 1 < p ^ k :=
        one_lt_pow₀ hp.one_lt (Nat.ne_of_gt hk1)
      have hm_lt : m < n := by
        rw [← hpm]
        exact lt_mul_of_one_lt_left hm1 hpk_gt
      have hcop : Nat.Coprime (p ^ k) m :=
        (hp.coprime_iff_not_dvd.mpr hnot_dvd).pow_left k
      rw [← hpm, card_firstQuadShell_prime_pow_mul hp k hm1 hnot_dvd, Nat.cast_mul,
        ih m hm_lt hm1, ← chiFourDivisorSum_prime_pow hp k,
        chiFourDivisorSum_mul_of_coprime hcop]

/-- **Jacobi's Two-Squares Theorem**: for every positive natural number $n \ge 1$, the number
$r_2(n)$ of representations of $n$ as a sum of two integer squares equals
$4 \sum_{d \mid n} \chi_4(d)$. -/
theorem twoSquaresCount_eq_four_mul_sum_divisors {n : ℕ} (hn : 1 ≤ n) :
    (twoSquaresCount n : ℤ) = 4 * ∑ d ∈ n.divisors, ZMod.χ₄ (d : ZMod 4) := by
  rw [twoSquaresCount_eq_four_mul_card_firstQuadShell hn, Nat.cast_mul, Nat.cast_ofNat,
    card_firstQuadShell_eq_chiFourDivisorSum hn, chiFourDivisorSum]

end FirstQuadrant

/-! ### Jacobi's exact Gauss circle formula -/

private lemma sum_Icc_divisors_chiFour (M : ℕ) :
    ∑ n ∈ Finset.Icc 1 M, ∑ d ∈ n.divisors, ZMod.χ₄ (d : ZMod 4) =
      ∑ d ∈ Finset.range (M + 1), ((M / d : ℕ) : ℤ) * ZMod.χ₄ (d : ZMod 4) := by
  have hfib (n : ℕ) (hn : n ∈ Finset.Icc 1 M) :
      ∑ d ∈ n.divisors, ZMod.χ₄ (d : ZMod 4) =
        ∑ d ∈ Finset.Icc 1 M, if d ∣ n then ZMod.χ₄ (d : ZMod 4) else 0 := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
    ext d
    simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
    have hn_bounds := Finset.mem_Icc.mp hn
    refine ⟨fun ⟨hdn, _hn0⟩ ↦ ⟨⟨Nat.pos_of_dvd_of_pos hdn hn_bounds.1,
      (Nat.le_of_dvd hn_bounds.1 hdn).trans hn_bounds.2⟩, hdn⟩,
      fun ⟨_, hdn⟩ ↦ ⟨hdn, by omega⟩⟩
  rw [Finset.sum_congr rfl hfib, Finset.sum_comm]
  have hinner (d : ℕ) :
      ∑ x ∈ Finset.Icc 1 M, (if d ∣ x then ZMod.χ₄ (d : ZMod 4) else 0) =
        ((M / d : ℕ) : ℤ) * ZMod.χ₄ (d : ZMod 4) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    congr 1
    have hIoc : Finset.Icc 1 M = Finset.Ioc 0 M := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
    rw [hIoc, Nat.Ioc_filter_dvd_card_eq_div]
  simp_rw [hinner]
  refine Finset.sum_subset (fun d hd ↦ ?_) (fun d hd hnot ↦ ?_)
  · simp only [Finset.mem_Icc, Finset.mem_range] at hd ⊢; omega
  · simp only [Finset.mem_range, Finset.mem_Icc, not_and] at hd hnot
    obtain rfl : d = 0 := by omega
    simp

private lemma sum_range_four_mul_chiFour (M K : ℕ) :
    ∑ d ∈ Finset.range (4 * K), ((M / d : ℕ) : ℤ) * ZMod.χ₄ (d : ZMod 4) =
      ∑ j ∈ Finset.range K, (((M / (4 * j + 1) : ℕ) : ℤ) - ((M / (4 * j + 3) : ℕ) : ℤ)) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, Finset.sum_range_succ]
    have h0 : ZMod.χ₄ ((4 * K : ℕ) : ZMod 4) = 0 := by
      rw [ZMod.χ₄_nat_mod_four, Nat.mul_mod_right]; rfl
    have h1 : ZMod.χ₄ ((4 * K + 1 : ℕ) : ZMod 4) = 1 :=
      ZMod.χ₄_nat_one_mod_four (by omega)
    have h2 : ZMod.χ₄ ((4 * K + 2 : ℕ) : ZMod 4) = 0 := by
      rw [ZMod.χ₄_nat_mod_four, show (4 * K + 2) % 4 = 2 by omega]; rfl
    have h3 : ZMod.χ₄ ((4 * K + 3 : ℕ) : ZMod 4) = -1 :=
      ZMod.χ₄_nat_three_mod_four (by omega)
    rw [h0, h1, h2, h3]
    ring

/-- **Jacobi's Exact Gauss Circle Formula (finite range form)**: for every $M \in \mathbb{N}$,
$$\#\{z \in \mathbb{Z}[i] \mid \mathrm{Nm}(z) \le M\} =
  1 + 4 \sum_{j=0}^{M} \left(\left\lfloor \frac{M}{4j+1} \right\rfloor -
    \left\lfloor \frac{M}{4j+3} \right\rfloor\right).$$ -/
theorem gaussCircleCountNat_eq_sum_range (M : ℕ) :
    (gaussCircleCountNat M : ℤ) =
      1 + 4 * ∑ j ∈ Finset.range (M + 1),
        (((M / (4 * j + 1) : ℕ) : ℤ) - ((M / (4 * j + 3) : ℕ) : ℤ)) := by
  rw [gaussCircleCountNat_eq_sum, Nat.cast_sum]
  have hsplit : Finset.range (M + 1) = insert 0 (Finset.Icc 1 M) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  conv_lhs => rw [hsplit, Finset.sum_insert (by simp), twoSquaresCount_zero, Nat.cast_one]
  congr 1
  have hjacobi :
      ∑ x ∈ Finset.Icc 1 M, (twoSquaresCount x : ℤ) =
        4 * ∑ x ∈ Finset.Icc 1 M, ∑ d ∈ x.divisors, ZMod.χ₄ (d : ZMod 4) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun n hn ↦
      twoSquaresCount_eq_four_mul_sum_divisors (Finset.mem_Icc.mp hn).1
  rw [hjacobi, sum_Icc_divisors_chiFour, ← sum_range_four_mul_chiFour M (M + 1)]
  congr 1
  refine Finset.sum_subset (Finset.range_mono (by omega)) (fun d _hd hnot ↦ ?_)
  simp only [Finset.mem_range, not_lt] at hnot
  have hdiv : M / d = 0 := Nat.div_eq_zero_iff.mpr (Or.inr (by omega))
  simp [hdiv]

/-- The $j$-th divisor-difference term in Jacobi's Gauss circle series vanishes for $j > M$. -/
theorem gaussCircleCountNat_term_eq_zero {M j : ℕ} (hj : M < j) :
    (((M / (4 * j + 1) : ℕ) : ℤ) - ((M / (4 * j + 3) : ℕ) : ℤ)) = 0 := by
  have h1 : M / (4 * j + 1) = 0 := Nat.div_eq_zero_iff.mpr (Or.inr (by omega))
  have h2 : M / (4 * j + 3) = 0 := Nat.div_eq_zero_iff.mpr (Or.inr (by omega))
  simp [h1, h2]

/-- `HasSum` for the integer divisor-difference series of
`PaperLib.GaussianInt.gaussCircleCountNat M`. -/
theorem hasSum_gaussCircleCountNat_sub (M : ℕ) :
    HasSum (fun j : ℕ ↦ (((M / (4 * j + 1) : ℕ) : ℤ) - ((M / (4 * j + 3) : ℕ) : ℤ)))
      (∑ j ∈ Finset.range (M + 1),
        (((M / (4 * j + 1) : ℕ) : ℤ) - ((M / (4 * j + 3) : ℕ) : ℤ))) :=
  hasSum_sum_of_ne_finset_zero fun j hj ↦
    gaussCircleCountNat_term_eq_zero (by simp only [Finset.mem_range, not_lt] at hj; omega)

/-- Summability of the integer divisor-difference series of
`PaperLib.GaussianInt.gaussCircleCountNat M`. -/
theorem summable_gaussCircleCountNat_sub (M : ℕ) :
    Summable (fun j : ℕ ↦ (((M / (4 * j + 1) : ℕ) : ℤ) - ((M / (4 * j + 3) : ℕ) : ℤ))) :=
  (hasSum_gaussCircleCountNat_sub M).summable

/-- **Jacobi's Exact Gauss Circle Formula ($\mathbb{Z}$-valued `tsum` form)**. -/
theorem gaussCircleCountNat_eq_tsum_int (M : ℕ) :
    (gaussCircleCountNat M : ℤ) =
      1 + 4 * ∑' j : ℕ, (((M / (4 * j + 1) : ℕ) : ℤ) - ((M / (4 * j + 3) : ℕ) : ℤ)) := by
  rw [gaussCircleCountNat_eq_sum_range M, (hasSum_gaussCircleCountNat_sub M).tsum_eq]

/-- `HasSum` for the real divisor-difference series of
`PaperLib.GaussianInt.gaussCircleCountNat M`. -/
theorem hasSum_gaussCircleCountNat_sub_real (M : ℕ) :
    HasSum (fun j : ℕ ↦ (((M / (4 * j + 1) : ℕ) : ℝ) - ((M / (4 * j + 3) : ℕ) : ℝ)))
      (∑ j ∈ Finset.range (M + 1),
        (((M / (4 * j + 1) : ℕ) : ℝ) - ((M / (4 * j + 3) : ℕ) : ℝ))) :=
  hasSum_sum_of_ne_finset_zero fun j hj ↦ by
    simp only [Finset.mem_range, not_lt] at hj
    have h1 : M / (4 * j + 1) = 0 := Nat.div_eq_zero_iff.mpr (Or.inr (by omega))
    have h2 : M / (4 * j + 3) = 0 := Nat.div_eq_zero_iff.mpr (Or.inr (by omega))
    simp [h1, h2]

/-- **Jacobi's Exact Gauss Circle Formula ($\mathbb{R}$-valued `tsum` form for
$M \in \mathbb{N}$)**. -/
theorem gaussCircleCountNat_eq_tsum_real (M : ℕ) :
    (gaussCircleCountNat M : ℝ) =
      1 + 4 * ∑' j : ℕ, (((M / (4 * j + 1) : ℕ) : ℝ) - ((M / (4 * j + 3) : ℕ) : ℝ)) := by
  have hint : ((gaussCircleCountNat M : ℤ) : ℝ) =
      ((1 + 4 * ∑ j ∈ Finset.range (M + 1),
        (((M / (4 * j + 1) : ℕ) : ℤ) - ((M / (4 * j + 3) : ℕ) : ℤ)) : ℤ) : ℝ) :=
    congrArg (Int.cast : ℤ → ℝ) (gaussCircleCountNat_eq_sum_range M)
  simp only [Int.cast_natCast, Int.cast_add, Int.cast_one, Int.cast_mul, Int.cast_ofNat,
    Int.cast_sum, Int.cast_sub] at hint
  rw [hint, (hasSum_gaussCircleCountNat_sub_real M).tsum_eq]

/-- For $0 \le x$ and $k \in \mathbb{N}$, the integer floor $\lfloor x / k \rfloor$ coincides with
the natural-number quotient $\lfloor x \rfloor_+ / k$. -/
private lemma floor_div_natCast_eq_natFloor_div {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    ⌊x / (k : ℝ)⌋ = ((⌊x⌋₊ / k : ℕ) : ℤ) := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  · have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk0
    rw [Int.floor_eq_iff, Int.cast_natCast]
    have hM_le : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx
    have hx_lt : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
    have hdiv_mod := Nat.div_add_mod ⌊x⌋₊ k
    have hmod_lt : ⌊x⌋₊ % k < k := Nat.mod_lt ⌊x⌋₊ (Nat.pos_of_ne_zero hk0)
    constructor
    · rw [le_div_iff₀ hk_pos]
      have h1 : k * (⌊x⌋₊ / k) ≤ ⌊x⌋₊ := Nat.mul_div_le ⌊x⌋₊ k
      have h1r : ((⌊x⌋₊ / k : ℕ) : ℝ) * (k : ℝ) ≤ (⌊x⌋₊ : ℝ) := by
        rw [mul_comm]
        exact_mod_cast h1
      exact h1r.trans hM_le
    · rw [div_lt_iff₀ hk_pos]
      have h2 : ⌊x⌋₊ + 1 ≤ (⌊x⌋₊ / k + 1) * k := by
        calc ⌊x⌋₊ + 1 = k * (⌊x⌋₊ / k) + (⌊x⌋₊ % k + 1) := by omega
          _ ≤ k * (⌊x⌋₊ / k) + k := Nat.add_le_add_left hmod_lt _
          _ = (⌊x⌋₊ / k + 1) * k := by ring
      exact hx_lt.trans_le (by exact_mod_cast h2)

/-- For $M, k \in \mathbb{N}$, $\lfloor (M : \mathbb{R}) / k \rfloor = (M / k : \mathbb{N})$. -/
private lemma floor_natCast_div_natCast (M k : ℕ) :
    ⌊(M : ℝ) / (k : ℝ)⌋ = ((M / k : ℕ) : ℤ) := by
  simpa using floor_div_natCast_eq_natFloor_div (Nat.cast_nonneg M) k

/-- **Jacobi's Exact Gauss Circle Formula** for real radius $r \ge 0$:
$$N(r) = 1 + 4 \sum_{j=0}^\infty \left(\left\lfloor \frac{r^2}{4j+1} \right\rfloor -
  \left\lfloor \frac{r^2}{4j+3} \right\rfloor\right).$$ -/
theorem gaussCircleCount_eq_tsum {r : ℝ} (hr : 0 ≤ r) :
    (gaussCircleCount r : ℝ) =
      1 + 4 * ∑' j : ℕ,
        ((⌊r ^ 2 / (4 * (j : ℝ) + 1)⌋ : ℝ) - (⌊r ^ 2 / (4 * (j : ℝ) + 3)⌋ : ℝ)) := by
  rw [gaussCircleCount_eq_gaussCircleCountNat hr, gaussCircleCountNat_eq_tsum_real]
  congr 2
  refine tsum_congr fun j ↦ ?_
  have h1 := floor_div_natCast_eq_natFloor_div (sq_nonneg r) (4 * j + 1)
  have h2 := floor_div_natCast_eq_natFloor_div (sq_nonneg r) (4 * j + 3)
  have h1r : (⌊r ^ 2 / (4 * (j : ℝ) + 1)⌋ : ℝ) = ((⌊r ^ 2⌋₊ / (4 * j + 1) : ℕ) : ℝ) := by
    have h1' := congrArg (Int.cast : ℤ → ℝ) h1
    push_cast at h1'
    exact h1'
  have h2r : (⌊r ^ 2 / (4 * (j : ℝ) + 3)⌋ : ℝ) = ((⌊r ^ 2⌋₊ / (4 * j + 3) : ℕ) : ℝ) := by
    have h2' := congrArg (Int.cast : ℤ → ℝ) h2
    push_cast at h2'
    exact h2'
  rw [h1r, h2r]

/-! ### Gaussian norm annuli and scaled annulus series -/

/-- For $a \le b$, the cardinality of `GaussianInt.normIocFinset a b` is the difference of the
corresponding norm-ball cardinalities. -/
theorem card_normIocFinset_of_le {a b : ℝ} (hab : a ≤ b) :
    (normIocFinset a b).card = (normBallFinset b).card - (normBallFinset a).card := by
  rw [normIocFinset_eq_normBallFinset_sdiff, Finset.card_sdiff_of_subset (normBallFinset_mono hab)]

/-- For $1 \le a$ and $1 \le b$, membership in `GaussianInt.normIocFinset (a - 1) (b - 1)` is
equivalent to $a \le \mathrm{Nm}(z) < b$. -/
theorem mem_normIocFinset_nat_sub_one {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) {z : GaussianInt} :
    z ∈ normIocFinset ((a - 1 : ℕ) : ℝ) ((b - 1 : ℕ) : ℝ) ↔
      (a : ℤ) ≤ z.norm ∧ z.norm < (b : ℤ) := by
  rw [mem_normIocFinset]
  have h1 : ((a - 1 : ℕ) : ℝ) < (z.norm : ℝ) ↔ ((a - 1 : ℕ) : ℤ) < z.norm := by
    rw [← Int.cast_natCast (R := ℝ), Int.cast_lt]
  have h2 : (z.norm : ℝ) ≤ ((b - 1 : ℕ) : ℝ) ↔ z.norm ≤ ((b - 1 : ℕ) : ℤ) := by
    rw [← Int.cast_natCast (R := ℝ), Int.cast_le]
  rw [h1, h2]
  omega

/-- For $1 \le a \le b$, the cardinality of the integer norm annulus
$\{z \in \mathbb{Z}[i] \mid a \le \mathrm{Nm}(z) < b\}$ equals
`gaussCircleCountNat (b - 1) - gaussCircleCountNat (a - 1)`. -/
theorem card_normIocFinset_nat_sub_one {a b : ℕ} (hab : a ≤ b) :
    (normIocFinset ((a - 1 : ℕ) : ℝ) ((b - 1 : ℕ) : ℝ)).card =
      gaussCircleCountNat (b - 1) - gaussCircleCountNat (a - 1) := by
  rw [card_normIocFinset_of_le (by exact_mod_cast Nat.sub_le_sub_right hab 1),
    gaussCircleCountNat_def, gaussCircleCountNat_def]

/-- For $1 \le m_{\min}$ and $1 \le m_{\max}$, membership in
`GaussianInt.normIocFinset (mMin - 1) (((mMax : ℝ) - 1) / 4)` is equivalent to
$m_{\min} \le \mathrm{Nm}(s) \land 4\,\mathrm{Nm}(s) < m_{\max}$. -/
theorem mem_normIocFinset_scaled {mMin mMax : ℕ} (hMin : 1 ≤ mMin) (hMax : 1 ≤ mMax)
    {s : GaussianInt} :
    s ∈ normIocFinset ((mMin - 1 : ℕ) : ℝ) (((mMax : ℝ) - 1) / 4) ↔
      (mMin : ℤ) ≤ s.norm ∧ 4 * s.norm < (mMax : ℤ) := by
  rw [mem_normIocFinset]
  have h1 : ((mMin - 1 : ℕ) : ℝ) < (s.norm : ℝ) ↔ ((mMin - 1 : ℕ) : ℤ) < s.norm := by
    rw [← Int.cast_natCast (R := ℝ), Int.cast_lt]
  have h2 : (s.norm : ℝ) ≤ ((mMax : ℝ) - 1) / 4 ↔ 4 * s.norm ≤ (mMax : ℤ) - 1 := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 4), mul_comm]
    exact_mod_cast Iff.rfl
  rw [h1, h2]
  omega

/-- For $1 \le m_{\max}$, `normBallFinset (((mMax : ℝ) - 1) / 4)` coincides with
`normBallFinset (((mMax - 1) / 4 : ℕ) : ℝ)`. -/
theorem normBallFinset_scaled_eq {mMax : ℕ} (hMax : 1 ≤ mMax) :
    normBallFinset (((mMax : ℝ) - 1) / 4) = normBallFinset (((mMax - 1) / 4 : ℕ) : ℝ) := by
  ext s
  simp only [mem_normBallFinset]
  have h1 : (s.norm : ℝ) ≤ ((mMax : ℝ) - 1) / 4 ↔ 4 * s.norm ≤ (mMax : ℤ) - 1 := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 4), mul_comm]
    exact_mod_cast Iff.rfl
  have h2 : (s.norm : ℝ) ≤ (((mMax - 1) / 4 : ℕ) : ℝ) ↔
      s.norm ≤ (((mMax - 1) / 4 : ℕ) : ℤ) := by
    rw [← Int.cast_natCast (R := ℝ), Int.cast_le]
  rw [h1, h2]
  have _hnn := s.norm_nonneg
  omega

/-- For $1 \le m_{\min}$ and $4\,m_{\min} \le m_{\max}$, the cardinality of the scaled norm annulus
$\{s \in \mathbb{Z}[i] \mid m_{\min} \le \mathrm{Nm}(s) \land 4\,\mathrm{Nm}(s) < m_{\max}\}$
equals `gaussCircleCountNat ((mMax - 1) / 4) - gaussCircleCountNat (mMin - 1)`. -/
theorem card_normIocFinset_scaled_eq_sub {mMin mMax : ℕ} (hMin : 1 ≤ mMin)
    (hMax : 4 * mMin ≤ mMax) :
    (normIocFinset ((mMin - 1 : ℕ) : ℝ) (((mMax : ℝ) - 1) / 4)).card =
      gaussCircleCountNat ((mMax - 1) / 4) - gaussCircleCountNat (mMin - 1) := by
  have hle : ((mMin - 1 : ℕ) : ℝ) ≤ ((mMax : ℝ) - 1) / 4 := by
    rw [Nat.cast_sub hMin, Nat.cast_one, le_div_iff₀ (by positivity : (0 : ℝ) < 4)]
    have : (4 : ℝ) * (mMin : ℝ) ≤ (mMax : ℝ) := by exact_mod_cast hMax
    linarith
  rw [card_normIocFinset_of_le hle, normBallFinset_scaled_eq (by omega),
    gaussCircleCountNat_def, gaussCircleCountNat_def]

/-- **Exact Jacobi Series for the Scaled Gaussian Norm Annulus**: for $1 \le m_{\min}$ and
$4\,m_{\min} \le m_{\max}$, the cardinality of
$\{s \in \mathbb{Z}[i] \mid m_{\min} \le \mathrm{Nm}(s) \land 4\,\mathrm{Nm}(s) < m_{\max}\}$
equals
$$4 \sum_{j=0}^\infty \left(\left\lfloor \frac{m_{\max}-1}{16j+4} \right\rfloor -
  \left\lfloor \frac{m_{\max}-1}{16j+12} \right\rfloor\right) -
4 \sum_{j=0}^\infty \left(\left\lfloor \frac{m_{\min}-1}{4j+1} \right\rfloor -
  \left\lfloor \frac{m_{\min}-1}{4j+3} \right\rfloor\right).$$ -/
theorem card_normIocFinset_scaled_eq_tsum_sub {mMin mMax : ℕ} (hMin : 1 ≤ mMin)
    (hMax : 4 * mMin ≤ mMax) :
    ((normIocFinset ((mMin - 1 : ℕ) : ℝ) (((mMax : ℝ) - 1) / 4)).card : ℝ) =
      4 * (∑' j : ℕ,
        ((⌊((mMax : ℝ) - 1) / (16 * (j : ℝ) + 4)⌋ : ℝ) -
          (⌊((mMax : ℝ) - 1) / (16 * (j : ℝ) + 12)⌋ : ℝ))) -
      4 * (∑' j : ℕ,
        ((⌊((mMin : ℝ) - 1) / (4 * (j : ℝ) + 1)⌋ : ℝ) -
          (⌊((mMin : ℝ) - 1) / (4 * (j : ℝ) + 3)⌋ : ℝ))) := by
  have hle_nat : mMin - 1 ≤ (mMax - 1) / 4 := by omega
  rw [card_normIocFinset_scaled_eq_sub hMin hMax,
    Nat.cast_sub (gaussCircleCountNat_mono hle_nat),
    gaussCircleCountNat_eq_tsum_real ((mMax - 1) / 4),
    gaussCircleCountNat_eq_tsum_real (mMin - 1)]
  have hMax1 : (mMax : ℝ) - 1 = ((mMax - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ mMax), Nat.cast_one]
  have hMin1 : (mMin : ℝ) - 1 = ((mMin - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hMin, Nat.cast_one]
  have hterm_max (j : ℕ) :
      ((((mMax - 1) / 4 / (4 * j + 1) : ℕ) : ℝ) - (((mMax - 1) / 4 / (4 * j + 3) : ℕ) : ℝ)) =
        (⌊((mMax : ℝ) - 1) / (16 * (j : ℝ) + 4)⌋ : ℝ) -
          (⌊((mMax : ℝ) - 1) / (16 * (j : ℝ) + 12)⌋ : ℝ) := by
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul,
      show 4 * (4 * j + 1) = 16 * j + 4 by ring,
      show 4 * (4 * j + 3) = 16 * j + 12 by ring, hMax1]
    have hc1 : (16 * (j : ℝ) + 4) = ((16 * j + 4 : ℕ) : ℝ) := by push_cast; ring
    have hc2 : (16 * (j : ℝ) + 12) = ((16 * j + 12 : ℕ) : ℝ) := by push_cast; ring
    have hf1 : (⌊(((mMax - 1 : ℕ) : ℝ) / (16 * (j : ℝ) + 4))⌋ : ℝ) =
        (((mMax - 1) / (16 * j + 4) : ℕ) : ℝ) := by
      rw [hc1]
      have h1 := congrArg (Int.cast : ℤ → ℝ) (floor_natCast_div_natCast (mMax - 1) (16 * j + 4))
      have h1' : (⌊((mMax - 1 : ℕ) : ℝ) / ((16 * j + 4 : ℕ) : ℝ)⌋ : ℝ) =
          (((mMax - 1) / (16 * j + 4) : ℕ) : ℝ) := by
        simpa only [Int.cast_natCast] using h1
      exact h1'
    have hf2 : (⌊(((mMax - 1 : ℕ) : ℝ) / (16 * (j : ℝ) + 12))⌋ : ℝ) =
        (((mMax - 1) / (16 * j + 12) : ℕ) : ℝ) := by
      rw [hc2]
      have h2 := congrArg (Int.cast : ℤ → ℝ) (floor_natCast_div_natCast (mMax - 1) (16 * j + 12))
      have h2' : (⌊((mMax - 1 : ℕ) : ℝ) / ((16 * j + 12 : ℕ) : ℝ)⌋ : ℝ) =
          (((mMax - 1) / (16 * j + 12) : ℕ) : ℝ) := by
        simpa only [Int.cast_natCast] using h2
      exact h2'
    rw [hf1, hf2]
  have hterm_min (j : ℕ) :
      ((((mMin - 1) / (4 * j + 1) : ℕ) : ℝ) - (((mMin - 1) / (4 * j + 3) : ℕ) : ℝ)) =
        (⌊((mMin : ℝ) - 1) / (4 * (j : ℝ) + 1)⌋ : ℝ) -
          (⌊((mMin : ℝ) - 1) / (4 * (j : ℝ) + 3)⌋ : ℝ) := by
    rw [hMin1]
    have hc1 : (4 * (j : ℝ) + 1) = ((4 * j + 1 : ℕ) : ℝ) := by push_cast; ring
    have hc2 : (4 * (j : ℝ) + 3) = ((4 * j + 3 : ℕ) : ℝ) := by push_cast; ring
    have hf1 : (⌊(((mMin - 1 : ℕ) : ℝ) / (4 * (j : ℝ) + 1))⌋ : ℝ) =
        (((mMin - 1) / (4 * j + 1) : ℕ) : ℝ) := by
      rw [hc1]
      have h1 := congrArg (Int.cast : ℤ → ℝ) (floor_natCast_div_natCast (mMin - 1) (4 * j + 1))
      have h1' : (⌊((mMin - 1 : ℕ) : ℝ) / ((4 * j + 1 : ℕ) : ℝ)⌋ : ℝ) =
          (((mMin - 1) / (4 * j + 1) : ℕ) : ℝ) := by
        simpa only [Int.cast_natCast] using h1
      exact h1'
    have hf2 : (⌊(((mMin - 1 : ℕ) : ℝ) / (4 * (j : ℝ) + 3))⌋ : ℝ) =
        (((mMin - 1) / (4 * j + 3) : ℕ) : ℝ) := by
      rw [hc2]
      have h2 := congrArg (Int.cast : ℤ → ℝ) (floor_natCast_div_natCast (mMin - 1) (4 * j + 3))
      have h2' : (⌊((mMin - 1 : ℕ) : ℝ) / ((4 * j + 3 : ℕ) : ℝ)⌋ : ℝ) =
          (((mMin - 1) / (4 * j + 3) : ℕ) : ℝ) := by
        simpa only [Int.cast_natCast] using h2
      exact h2'
    rw [hf1, hf2]
  simp_rw [hterm_max, hterm_min]
  ring

/-! ### Concrete benchmark evaluations -/

/-- Non-vacuity benchmark: $r_2(5) = 8$ ($\pm 1 \pm 2i$ and $\pm 2 \pm i$). -/
theorem twoSquaresCount_five : twoSquaresCount 5 = 8 := by
  have h := twoSquaresCount_eq_four_mul_sum_divisors (n := 5) (by decide)
  have hsum : (4 * ∑ d ∈ (5 : ℕ).divisors, ZMod.χ₄ (d : ZMod 4) : ℤ) = 8 := by decide
  exact Int.ofNat.inj (h.trans hsum)

/-- Non-vacuity benchmark: $\#\{z \in \mathbb{Z}[i] \mid \mathrm{Nm}(z) \le 4\} = 13$. -/
theorem gaussCircleCountNat_four : gaussCircleCountNat 4 = 13 := by
  have h := gaussCircleCountNat_eq_sum_range 4
  have hsum : (1 + 4 * ∑ j ∈ Finset.range 5,
      (((4 / (4 * j + 1) : ℕ) : ℤ) - ((4 / (4 * j + 3) : ℕ) : ℤ)) : ℤ) = 13 := by decide
  exact Int.ofNat.inj (h.trans hsum)

/-- Non-vacuity benchmark: $\#\{z \in \mathbb{Z}[i] \mid \mathrm{Nm}(z) \le 5\} = 21$. -/
theorem gaussCircleCountNat_five : gaussCircleCountNat 5 = 21 := by
  have h := gaussCircleCountNat_eq_sum_range 5
  have hsum : (1 + 4 * ∑ j ∈ Finset.range 6,
      (((5 / (4 * j + 1) : ℕ) : ℤ) - ((5 / (4 * j + 3) : ℕ) : ℤ)) : ℤ) = 21 := by decide
  exact Int.ofNat.inj (h.trans hsum)

end PaperLib.GaussianInt
