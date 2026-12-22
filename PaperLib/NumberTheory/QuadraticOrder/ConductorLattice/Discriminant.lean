module

public import TauCeti.Data.Rat.SquarefreePart
public import TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.OfSquarefree
public import TauCeti.NumberTheory.NumberField.Global.Orders.IntAddMulOrder
public import TauCeti.NumberTheory.QuadraticOrder.Field
import Mathlib.Algebra.QuadraticAlgebra.IsQuadraticExtension
import Mathlib.NumberTheory.NumberField.QuadraticField.Basic
import TauCeti.NumberTheory.NumberField.Global.Orders.Quadratic.OrderOfConductor

/-!
# Quadratic Discriminants and the Fundamental-Conductor Decomposition

This module develops the fundamental-conductor decomposition $D = f^2 D_0$ of nonzero quadratic
discriminants ($D \equiv 0, 1 \pmod{4}$), establishes existence and uniqueness of the fundamental
discriminant part `Int.fundamentalDiscrPart` and conductor part `Int.conductorPart`, and realizes
the canonical quadratic order $\mathbb{Z}[(D + \sqrt{D}) / 2]$ inside $K = \mathbb{Q}(\sqrt{D})$
as $\mathcal{O}_f = \mathbb{Z} + f \mathcal{O}_K$ with index $f$ and conductor $f \mathcal{O}_K$.

## Main declarations

- `Int.IsQuadraticDiscr`, `Int.fundamentalDiscrPart`, `Int.conductorPart`,
  `Int.isFundamentalDiscr_fundamentalDiscrPart`, `Int.conductorPart_pos`,
  `Int.eq_conductorPart_sq_mul_fundamentalDiscrPart`,
  `Int.eq_fundamentalDiscrPart_and_conductorPart_of_eq`,
  `Int.existsUnique_isFundamentalDiscr_mul_sq`, `Int.isSquare_iff_fundamentalDiscrPart_eq_one`,
  `Int.conductorPart_eq_one_iff_isFundamentalDiscr`: quadratic discriminants and $D = f^2 D_0$.
- `TauCeti.QuadraticOrder.discr_quadraticAlgebra_eq_fundamentalDiscrPart`,
  `TauCeti.QuadraticOrder.index_numberFieldOrder`,
  `TauCeti.QuadraticOrder.numberFieldOrder_eq_intAddMulOrder`,
  `TauCeti.QuadraticOrder.conductor_numberFieldOrder`: canonical quadratic order realization.
- `Int.fundamentalDiscrPart_and_conductorPart_neg_twelve`,
  `Int.fundamentalDiscrPart_and_conductorPart_neg_thirty_six`: concrete decomposition witnesses.
-/

@[expose] public section

open scoped _root_.NumberField

namespace Int

/-- An integer $D \in \mathbb{Z}$ is a quadratic discriminant if $D \equiv 0$ or $1 \pmod{4}$. -/
def IsQuadraticDiscr (D : ℤ) : Prop := D % 4 = 0 ∨ D % 4 = 1

/-- Characterization of `Int.IsQuadraticDiscr` as $D \equiv 0 \pmod{4}$ or $D \equiv 1 \pmod{4}$.
-/
@[simp, grind =]
theorem isQuadraticDiscr_iff {D : ℤ} : D.IsQuadraticDiscr ↔ D % 4 = 0 ∨ D % 4 = 1 := Iff.rfl

/-- Decidability of `Int.IsQuadraticDiscr` via residues modulo $4$. -/
instance instDecidablePredIsQuadraticDiscr : DecidablePred IsQuadraticDiscr :=
  fun D ↦ inferInstanceAs (Decidable (D % 4 = 0 ∨ D % 4 = 1))

/-- Every fundamental discriminant is a quadratic discriminant. -/
theorem IsFundamentalDiscr.isQuadraticDiscr {D : ℤ} (hD : D.IsFundamentalDiscr) :
    D.IsQuadraticDiscr := hD.emod_four_eq_zero_or_one

/-- Multiplying a quadratic discriminant by any integer square preserves `Int.IsQuadraticDiscr`. -/
theorem IsQuadraticDiscr.sq_mul {D : ℤ} (hD : D.IsQuadraticDiscr) (f : ℤ) :
    (f ^ 2 * D).IsQuadraticDiscr := by
  rw [isQuadraticDiscr_iff, Int.mul_emod, Int.sq_emod_four]
  rcases hD with h | h <;> simp only [h, mul_zero, mul_one] <;> omega

/-- Positive non-vacuity witness for `Int.IsQuadraticDiscr` on $\mathbb{Z}$. -/
theorem exists_isQuadraticDiscr : ∃ D : ℤ, D ≠ 0 ∧ D.IsQuadraticDiscr := ⟨-3, by decide, Or.inr rfl⟩

/-- Negative non-tautology witness for `Int.IsQuadraticDiscr` on $\mathbb{Z}$. -/
theorem exists_not_isQuadraticDiscr : ∃ D : ℤ, ¬ D.IsQuadraticDiscr := ⟨2, by decide⟩

/-- The fundamental discriminant part $D_0$ of an integer $D \in \mathbb{Z}$, defined as the
fundamental discriminant attached to the rational squarefree part of $D$ ($0$ when $D = 0$). -/
noncomputable def fundamentalDiscrPart (D : ℤ) : ℤ :=
  TauCeti.Multiquadratic.fundamentalDiscriminant (D : ℚ).squarefreePart

/-- Definitional unfolding of `Int.fundamentalDiscrPart`. -/
theorem fundamentalDiscrPart_def (D : ℤ) :
    D.fundamentalDiscrPart =
      TauCeti.Multiquadratic.fundamentalDiscriminant (D : ℚ).squarefreePart := rfl

/-- The fundamental discriminant part of $0$ is $0$. -/
@[simp]
theorem fundamentalDiscrPart_zero : (0 : ℤ).fundamentalDiscrPart = 0 := by
  rw [fundamentalDiscrPart_def, Int.cast_zero, Rat.squarefreePart_zero,
    TauCeti.Multiquadratic.fundamentalDiscriminant_of_mod_four_ne_one (by decide), mul_zero]

/-- The fundamental discriminant part of $1$ is $1$. -/
@[simp]
theorem fundamentalDiscrPart_one : (1 : ℤ).fundamentalDiscrPart = 1 := by
  rw [fundamentalDiscrPart_def, Int.cast_one, Rat.squarefreePart_one,
    TauCeti.Multiquadratic.fundamentalDiscriminant_of_mod_four_eq_one (by decide)]

/-- The conductor part $f \in \mathbb{N}$ of an integer $D \in \mathbb{Z}$, defined as
$\sqrt{|D / D_0|}$ where $D_0$ is `D.fundamentalDiscrPart` ($0$ when $D = 0$). -/
noncomputable def conductorPart (D : ℤ) : ℕ := (D / D.fundamentalDiscrPart).natAbs.sqrt

/-- Definitional unfolding of `Int.conductorPart`. -/
theorem conductorPart_def (D : ℤ) :
    D.conductorPart = (D / D.fundamentalDiscrPart).natAbs.sqrt := rfl

/-- The conductor part of $0$ is $0$. -/
@[simp]
theorem conductorPart_zero : (0 : ℤ).conductorPart = 0 := by
  rw [conductorPart_def, Int.zero_ediv, Int.natAbs_zero, Nat.sqrt_zero]

/-- The conductor part of $1$ is $1$. -/
@[simp]
theorem conductorPart_one : (1 : ℤ).conductorPart = 1 := by
  rw [conductorPart_def, fundamentalDiscrPart_one, Int.ediv_one, Int.natAbs_one, Nat.sqrt_one]

/-- For every nonzero integer $D \neq 0$, `D.fundamentalDiscrPart` is a fundamental discriminant. -/
theorem isFundamentalDiscr_fundamentalDiscrPart {D : ℤ} (hD0 : D ≠ 0) :
    D.fundamentalDiscrPart.IsFundamentalDiscr :=
  TauCeti.Multiquadratic.isFundamentalDiscr_fundamentalDiscriminant
    (Rat.squarefree_squarefreePart (Int.cast_ne_zero.mpr hD0))

/-- For every nonzero integer $D \neq 0$, `D.fundamentalDiscrPart` is nonzero. -/
theorem fundamentalDiscrPart_ne_zero {D : ℤ} (hD0 : D ≠ 0) : D.fundamentalDiscrPart ≠ 0 :=
  (isFundamentalDiscr_fundamentalDiscrPart hD0).ne_zero

/-- The fundamental discriminant part of $D \in \mathbb{Z}$ vanishes if and only if $D = 0$. -/
@[simp]
theorem fundamentalDiscrPart_eq_zero_iff {D : ℤ} : D.fundamentalDiscrPart = 0 ↔ D = 0 :=
  ⟨fun h ↦ by by_contra hD0; exact fundamentalDiscrPart_ne_zero hD0 h,
    fun h ↦ h ▸ fundamentalDiscrPart_zero⟩

/-- A fundamental discriminant equals its own `fundamentalDiscrPart`. -/
theorem IsFundamentalDiscr.fundamentalDiscrPart_eq {D₀ : ℤ} (hD₀ : D₀.IsFundamentalDiscr) :
    D₀.fundamentalDiscrPart = D₀ := by
  rcases Int.isFundamentalDiscr_iff_squarefree.mp hD₀ with ⟨hmod, hsf⟩ | ⟨h4, hsf, hmod⟩
  · rw [fundamentalDiscrPart_def, Rat.squarefreePart_intCast_of_squarefree hsf,
      TauCeti.Multiquadratic.fundamentalDiscriminant_of_mod_four_eq_one hmod]
  · obtain ⟨m, rfl⟩ : (4 : ℤ) ∣ D₀ := Int.dvd_of_emod_eq_zero h4
    rw [Int.mul_ediv_cancel_left m (by decide : (4 : ℤ) ≠ 0)] at hsf hmod
    have hcast : ((4 * m : ℤ) : ℚ) = (m : ℚ) * (2 : ℚ) ^ 2 := by push_cast; ring
    rw [fundamentalDiscrPart_def, hcast, Rat.squarefreePart_mul_sq _ (by decide),
      Rat.squarefreePart_intCast_of_squarefree hsf,
      TauCeti.Multiquadratic.fundamentalDiscriminant_of_mod_four_ne_one (by omega)]

/-- Scaling $D$ by a nonzero integer square leaves `fundamentalDiscrPart` unchanged. -/
theorem fundamentalDiscrPart_sq_mul {D f : ℤ} (hf : f ≠ 0) :
    (f ^ 2 * D).fundamentalDiscrPart = D.fundamentalDiscrPart := by
  rw [fundamentalDiscrPart_def, fundamentalDiscrPart_def]
  have hcast : ((f ^ 2 * D : ℤ) : ℚ) = (D : ℚ) * (f : ℚ) ^ 2 := by push_cast; ring
  rw [hcast, Rat.squarefreePart_mul_sq _ (Int.cast_ne_zero.mpr hf)]

/-- Uniqueness elimination for the fundamental-conductor decomposition: if $D = f^2 D_0$ with
$D_0$ a fundamental discriminant and $f > 0$, then $D_0 = D.\text{fundamentalDiscrPart}$ and
$f = D.\text{conductorPart}$. -/
theorem eq_fundamentalDiscrPart_and_conductorPart_of_eq {D D₀ : ℤ} {f : ℕ}
    (hD₀ : D₀.IsFundamentalDiscr) (hf : 0 < f) (h : D = (f : ℤ) ^ 2 * D₀) :
    D₀ = D.fundamentalDiscrPart ∧ f = D.conductorPart := by
  have h1 : D.fundamentalDiscrPart = D₀ := by
    rw [h, fundamentalDiscrPart_sq_mul (Nat.cast_ne_zero.mpr hf.ne'), hD₀.fundamentalDiscrPart_eq]
  refine ⟨h1.symm, ?_⟩
  rw [conductorPart_def, h1, h, Int.mul_ediv_cancel _ hD₀.ne_zero,
    ← Int.natCast_pow, Int.natAbs_natCast, sq, Nat.sqrt_eq]

private theorem exists_sq_mul_fundamentalDiscrPart {D : ℤ}
    (hD : D.IsQuadraticDiscr) (hD0 : D ≠ 0) :
    ∃ f : ℕ, 0 < f ∧ D = (f : ℤ) ^ 2 * D.fundamentalDiscrPart := by
  let s : ℤ := (D : ℚ).squarefreePart
  have hs : Squarefree s := Rat.squarefree_squarefreePart (Int.cast_ne_zero.mpr hD0)
  obtain ⟨b, hb, hDsb⟩ := Rat.exists_intCast_eq_squarefreePart_mul_sq D
  rw [fundamentalDiscrPart_def, TauCeti.Multiquadratic.fundamentalDiscriminant_def]
  change ∃ f : ℕ, 0 < f ∧ D = (f : ℤ) ^ 2 * if s % 4 = 1 then s else 4 * s
  have hbsq : (b.natAbs : ℤ) ^ 2 = b ^ 2 := Int.natAbs_sq b
  split_ifs with hs4
  · exact ⟨b.natAbs, Int.natAbs_pos.mpr hb, by rw [hbsq, mul_comm]; exact hDsb⟩
  · have h2s := TauCeti.Int.emod_four_eq_two_or_three_of_squarefree hs hs4
    have hbeven : 2 ∣ b.natAbs := by
      by_contra hodd
      have hsq1 : (b.natAbs : ℤ) ^ 2 % 4 = 1 := by
        have hk : (b.natAbs : ℤ) = 2 * ((b.natAbs : ℤ) / 2) + 1 := by omega
        rw [hk]; ring_nf; omega
      have hDmod : D % 4 = s % 4 := by rw [hDsb, ← hbsq, Int.mul_emod, hsq1, mul_one, Int.emod_emod]
      rcases hD with h0 | h1 <;> omega
    obtain ⟨f, hf⟩ := hbeven
    have hfZ : (b.natAbs : ℤ) = 2 * (f : ℤ) := by exact_mod_cast hf
    exact ⟨f, by omega, by rw [hDsb, ← hbsq, hfZ]; ring⟩

/-- Every nonzero quadratic discriminant $D$ has positive conductor part $f \ge 1$. -/
theorem conductorPart_pos {D : ℤ} (hD : D.IsQuadraticDiscr) (hD0 : D ≠ 0) :
    0 < D.conductorPart := by
  obtain ⟨f, hfpos, hfD⟩ := exists_sq_mul_fundamentalDiscrPart hD hD0
  rwa [← (eq_fundamentalDiscrPart_and_conductorPart_of_eq
    (isFundamentalDiscr_fundamentalDiscrPart hD0) hfpos hfD).2]

/-- Every nonzero quadratic discriminant $D$ has nonzero conductor part. -/
theorem conductorPart_ne_zero {D : ℤ} (hD : D.IsQuadraticDiscr) (hD0 : D ≠ 0) :
    D.conductorPart ≠ 0 := (conductorPart_pos hD hD0).ne'

/-- Every nonzero quadratic discriminant $D$ factors as $D = f^2 D_0$ where
$f = D.\text{conductorPart}$ and $D_0 = D.\text{fundamentalDiscrPart}$. -/
theorem eq_conductorPart_sq_mul_fundamentalDiscrPart {D : ℤ}
    (hD : D.IsQuadraticDiscr) (hD0 : D ≠ 0) :
    D = (D.conductorPart : ℤ) ^ 2 * D.fundamentalDiscrPart := by
  obtain ⟨f, hfpos, hfD⟩ := exists_sq_mul_fundamentalDiscrPart hD hD0
  rwa [← (eq_fundamentalDiscrPart_and_conductorPart_of_eq
    (isFundamentalDiscr_fundamentalDiscrPart hD0) hfpos hfD).2]

/-- Existence and uniqueness of the fundamental-conductor decomposition: every nonzero quadratic
discriminant $D \in \mathbb{Z}$ admits a unique pair $(D_0, f) \in \mathbb{Z} \times \mathbb{N}$
such that $D_0$ is a fundamental discriminant, $f \ge 1$, and $D = f^2 D_0$. -/
theorem existsUnique_isFundamentalDiscr_mul_sq {D : ℤ}
    (hD : D.IsQuadraticDiscr) (hD0 : D ≠ 0) :
    ∃! p : ℤ × ℕ, p.1.IsFundamentalDiscr ∧ 0 < p.2 ∧ D = (p.2 : ℤ) ^ 2 * p.1 := by
  refine ⟨(D.fundamentalDiscrPart, D.conductorPart),
    ⟨isFundamentalDiscr_fundamentalDiscrPart hD0, conductorPart_pos hD hD0,
      eq_conductorPart_sq_mul_fundamentalDiscrPart hD hD0⟩, ?_⟩
  rintro ⟨D₀, f⟩ ⟨hD₀, hf, hDeq⟩
  obtain ⟨h1, h2⟩ := eq_fundamentalDiscrPart_and_conductorPart_of_eq hD₀ hf hDeq
  exact Prod.ext h1 h2

/-- A fundamental discriminant has conductor part $1$. -/
theorem IsFundamentalDiscr.conductorPart_eq_one {D₀ : ℤ} (hD₀ : D₀.IsFundamentalDiscr) :
    D₀.conductorPart = 1 :=
  (eq_fundamentalDiscrPart_and_conductorPart_of_eq hD₀ zero_lt_one (by simp)).2.symm

/-- Scaling a nonzero quadratic discriminant $D$ by $f^2$ ($f \ge 1$) multiplies its conductor part
by $f$. -/
theorem conductorPart_sq_mul {D : ℤ} (hD : D.IsQuadraticDiscr) (hD0 : D ≠ 0)
    {f : ℕ} (hf : 0 < f) :
    ((f : ℤ) ^ 2 * D).conductorPart = f * D.conductorPart := by
  have heq : (f : ℤ) ^ 2 * D = ((f * D.conductorPart : ℕ) : ℤ) ^ 2 * D.fundamentalDiscrPart := by
    push_cast; rw [mul_pow, mul_assoc, ← eq_conductorPart_sq_mul_fundamentalDiscrPart hD hD0]
  exact (eq_fundamentalDiscrPart_and_conductorPart_of_eq
    (isFundamentalDiscr_fundamentalDiscrPart hD0)
    (Nat.mul_pos hf (conductorPart_pos hD hD0)) heq).2.symm

/-- For a nonzero quadratic discriminant $D$, $D$ is a square in $\mathbb{Z}$ if and only if its
fundamental discriminant part equals $1$. -/
theorem isSquare_iff_fundamentalDiscrPart_eq_one {D : ℤ}
    (hD : D.IsQuadraticDiscr) (hD0 : D ≠ 0) :
    IsSquare D ↔ D.fundamentalDiscrPart = 1 := by
  constructor
  · rintro ⟨n, rfl⟩
    have hn : n ≠ 0 := by rintro rfl; exact hD0 (by simp)
    have h1 : (1 : ℤ).IsFundamentalDiscr :=
      Int.isFundamentalDiscr_iff_squarefree.mpr (Or.inl ⟨rfl, squarefree_one⟩)
    have heq : n * n = (n.natAbs : ℤ) ^ 2 * 1 := by rw [Int.natAbs_sq, mul_one, sq]
    exact (eq_fundamentalDiscrPart_and_conductorPart_of_eq h1 (Int.natAbs_pos.mpr hn) heq).1.symm
  · intro h1
    rw [eq_conductorPart_sq_mul_fundamentalDiscrPart hD hD0, h1, mul_one]
    exact ⟨D.conductorPart, sq _⟩

/-- For a nonzero quadratic discriminant $D$, its conductor part equals $1$ if and only if $D$ is
itself a fundamental discriminant. -/
theorem conductorPart_eq_one_iff_isFundamentalDiscr {D : ℤ}
    (hD : D.IsQuadraticDiscr) (hD0 : D ≠ 0) :
    D.conductorPart = 1 ↔ D.IsFundamentalDiscr := by
  refine ⟨fun h1 ↦ ?_, IsFundamentalDiscr.conductorPart_eq_one⟩
  rw [eq_conductorPart_sq_mul_fundamentalDiscrPart hD hD0, h1, Nat.cast_one, one_pow, one_mul]
  exact isFundamentalDiscr_fundamentalDiscrPart hD0

/-- Concrete fundamental-conductor witness: $D = -12$ decomposes into fundamental discriminant
$D_0 = -3$ and conductor $f = 2$. -/
theorem fundamentalDiscrPart_and_conductorPart_neg_twelve :
    (-12 : ℤ).fundamentalDiscrPart = -3 ∧ (-12 : ℤ).conductorPart = 2 := by
  have hfund : (-3 : ℤ).IsFundamentalDiscr :=
    Int.isFundamentalDiscr_iff_squarefree.mpr (Or.inl ⟨rfl, Int.prime_three.squarefree.neg⟩)
  obtain ⟨h1, h2⟩ := eq_fundamentalDiscrPart_and_conductorPart_of_eq hfund
    (by decide : 0 < 2) (by decide : (-12 : ℤ) = (2 : ℤ) ^ 2 * (-3))
  exact ⟨h1.symm, h2.symm⟩

/-- Concrete fundamental-conductor witness: $D = -36$ decomposes into fundamental discriminant
$D_0 = -4$ and conductor $f = 3$. -/
theorem fundamentalDiscrPart_and_conductorPart_neg_thirty_six :
    (-36 : ℤ).fundamentalDiscrPart = -4 ∧ (-36 : ℤ).conductorPart = 3 := by
  have hfund : (-4 : ℤ).IsFundamentalDiscr := by
    have h4 : (-4 : ℤ) = 4 * (-1) := rfl
    rw [h4, Int.isFundamentalDiscr_four_mul]
    exact ⟨squarefree_one.neg, Or.inr rfl⟩
  obtain ⟨h1, h2⟩ := eq_fundamentalDiscrPart_and_conductorPart_of_eq hfund
    (by decide : 0 < 3) (by decide : (-36 : ℤ) = (3 : ℤ) ^ 2 * (-4))
  exact ⟨h1.symm, h2.symm⟩

end Int

namespace TauCeti.QuadraticOrder

open TauCeti.GlobalNumberFields

/-- A nonsquare integer is nonzero. -/
theorem ne_zero_of_fact_not_isSquare (D : ℤ) [hnsq : Fact (¬ IsSquare D)] : D ≠ 0 := by
  rintro rfl; exact hnsq.out ⟨0, by simp⟩

private theorem eq_fundamentalDiscrPart_and_index (D : ℤ) (hD : D % 4 = 0 ∨ D % 4 = 1)
    [Fact (¬ IsSquare D)] :
    _root_.NumberField.discr (QuadraticAlgebra ℚ (D : ℚ) 0) = D.fundamentalDiscrPart ∧
      (numberFieldOrder D hD).index = D.conductorPart := by
  have hfund : (_root_.NumberField.discr (QuadraticAlgebra ℚ (D : ℚ) 0)).IsFundamentalDiscr :=
    _root_.NumberField.QuadraticField.isFundamentalDiscr_discr (QuadraticAlgebra ℚ (D : ℚ) 0)
  let O := numberFieldOrder D hD
  exact Int.eq_fundamentalDiscrPart_and_conductorPart_of_eq hfund
    (Nat.pos_of_ne_zero O.index_ne_zero)
    ((numberFieldOrder_discr D hD).symm.trans O.discr_eq_index_sq_mul)

/-- For a nonsquare quadratic discriminant $D \equiv 0, 1 \pmod{4}$, the field discriminant of
$K = \mathbb{Q}(\sqrt{D})$ equals the fundamental discriminant part $D_0$ of $D$. -/
theorem discr_quadraticAlgebra_eq_fundamentalDiscrPart
    (D : ℤ) (hD : D % 4 = 0 ∨ D % 4 = 1) [Fact (¬ IsSquare D)] :
    _root_.NumberField.discr (QuadraticAlgebra ℚ (D : ℚ) 0) = D.fundamentalDiscrPart :=
  (eq_fundamentalDiscrPart_and_index D hD).1

/-- For a nonsquare quadratic discriminant $D \equiv 0, 1 \pmod{4}$, the index
$[\mathcal{O}_K : \mathbb{Z}[(D + \sqrt{D}) / 2]]$ in $K = \mathbb{Q}(\sqrt{D})$ equals
`D.conductorPart`. -/
@[simp]
theorem index_numberFieldOrder (D : ℤ) (hD : D % 4 = 0 ∨ D % 4 = 1) [Fact (¬ IsSquare D)] :
    (numberFieldOrder D hD).index = D.conductorPart :=
  (eq_fundamentalDiscrPart_and_index D hD).2

/-- For a nonsquare quadratic discriminant $D \equiv 0, 1 \pmod{4}$, the canonical quadratic order
$\mathbb{Z}[(D + \sqrt{D}) / 2]$ in $K = \mathbb{Q}(\sqrt{D})$ coincides with
$\mathcal{O}_f = \mathbb{Z} + f \mathcal{O}_K$ for $f = D.\text{conductorPart}$. -/
theorem numberFieldOrder_eq_intAddMulOrder
    (D : ℤ) (hD : D % 4 = 0 ∨ D % 4 = 1) [Fact (¬ IsSquare D)] :
    let _ : NeZero D.conductorPart :=
      ⟨Int.conductorPart_ne_zero hD (ne_zero_of_fact_not_isSquare D)⟩
    numberFieldOrder D hD =
      intAddMulOrder (QuadraticAlgebra ℚ (D : ℚ) 0) D.conductorPart := by
  let _ : NeZero D.conductorPart := ⟨Int.conductorPart_ne_zero hD (ne_zero_of_fact_not_isSquare D)⟩
  exact (NumberFieldOrder.eq_intAddMulOrder_iff
    (QuadraticAlgebra.finrank_eq_two (D : ℚ) 0)).mpr (index_numberFieldOrder D hD)

/-- For a nonsquare quadratic discriminant $D \equiv 0, 1 \pmod{4}$, the conductor of
$\mathbb{Z}[(D + \sqrt{D}) / 2]$ in $\mathcal{O}_K$ is generated by `D.conductorPart`. -/
@[simp]
theorem conductor_numberFieldOrder (D : ℤ) (hD : D % 4 = 0 ∨ D % 4 = 1) [Fact (¬ IsSquare D)] :
    (numberFieldOrder D hD).conductor =
      Ideal.span {(D.conductorPart : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))} := by
  rw [NumberFieldOrder.conductor_eq_span_index _ (QuadraticAlgebra.finrank_eq_two (D : ℚ) 0),
    index_numberFieldOrder]

end TauCeti.QuadraticOrder
