module

public import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Rational and Algebraic Formal Power Series over Arbitrary Semirings

This file develops rational and algebraic formal power series in one central indeterminate `X`
over an arbitrary (possibly non-commutative) semiring `R`, following Salomaa and Soittola (1978)
and Berstel and Reutenauer (2011). Weighted `R[X]`-automata, the Kleene–Schützenberger theorem, and
monomial edge-splitting live in `PaperLib.RingTheory.PowerSeries.WeightedAutomaton`.

## Main declarations

* `PowerSeries.IsProper`, `PowerSeries.properPart`, `PowerSeries.quasiInv`,
  `PowerSeries.quasiInv_eq_one_add_mul_self`, `PowerSeries.quasiInv_eq_one_add_self_mul`,
  `PowerSeries.eq_quasiInv_mul_of_eq_mul_add`, `PowerSeries.one_sub_mul_quasiInv`,
  `PowerSeries.quasiInv_mul_one_sub`, `PowerSeries.map_quasiInv`.
* `PowerSeries.AlgMonomial`, `PowerSeries.ProperAlgEquations`,
  `PowerSeries.ProperAlgEquations.existsUnique_isProper_solution`.
* `PowerSeries.IsSemiringRational`, `PowerSeries.IsSemiringAlgebraic`,
  `PowerSeries.rationalSubsemiring`, `PowerSeries.rationalSubsemiring_le_of_quasiInv_closed`,
  `PowerSeries.isSemiringRational_iff_mem_closed_subsemiring`.

## References

* Pierre Alderic Bagnoud, Corentin Bodart, *Dead ends and rationality of complete growth
  series*, arXiv:2210.07868 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace PowerSeries

section Proper
variable {R : Type*} [Semiring R]

/-- A formal power series is *proper* (or *quasiregular*) if its constant coefficient is zero. -/
def IsProper (f : PowerSeries R) : Prop := constantCoeff f = 0

theorem isProper_def (f : PowerSeries R) : IsProper f ↔ constantCoeff f = 0 := Iff.rfl

@[simp, grind =]
theorem isProper_iff (f : PowerSeries R) : IsProper f ↔ constantCoeff f = 0 := Iff.rfl

theorem isProper_iff_coeff_zero (f : PowerSeries R) : IsProper f ↔ coeff 0 f = 0 := by
  rw [isProper_iff, coeff_zero_eq_constantCoeff_apply]

theorem IsProper.coeff_zero {f : PowerSeries R} (hf : IsProper f) : coeff 0 f = 0 :=
  (isProper_iff_coeff_zero f).mp hf

theorem isProper_zero : IsProper (0 : PowerSeries R) := by simp [isProper_iff]

theorem isProper_X : IsProper (X : PowerSeries R) := by simp [isProper_iff]

/-- Proper formal power series are closed under addition. -/
theorem IsProper.add {f g : PowerSeries R} (hf : IsProper f) (hg : IsProper g) :
    IsProper (f + g) := by rw [isProper_iff, map_add, hf, hg, zero_add]

/-- Right-multiplying a proper series by an arbitrary series preserves properness. -/
theorem IsProper.mul_left {f : PowerSeries R} (hf : IsProper f) (g : PowerSeries R) :
    IsProper (f * g) := by rw [isProper_iff, map_mul, hf, zero_mul]

/-- Left-multiplying a proper series by an arbitrary series preserves properness. -/
theorem IsProper.mul_right (f : PowerSeries R) {g : PowerSeries R} (hg : IsProper g) :
    IsProper (f * g) := by rw [isProper_iff, map_mul, hg, mul_zero]

/-- Positive powers of a proper formal power series are proper. -/
theorem IsProper.pow {f : PowerSeries R} (hf : IsProper f) {k : ℕ} (hk : 0 < k) :
    IsProper (f ^ k) := by rw [isProper_iff, map_pow, hf, zero_pow hk.ne']

/-- Finite sums of proper formal power series are proper. -/
theorem IsProper.sum {ι : Type*} {s : Finset ι} {f : ι → PowerSeries R}
    (h : ∀ i ∈ s, IsProper (f i)) : IsProper (∑ i ∈ s, f i) := by
  rw [isProper_iff, map_sum]; exact Finset.sum_eq_zero fun i hi ↦ h i hi

/-- List sums of proper formal power series are proper. -/
theorem IsProper.list_sum {l : List (PowerSeries R)} (h : ∀ f ∈ l, IsProper f) :
    IsProper l.sum := by
  rw [isProper_iff, map_list_sum]
  exact List.sum_eq_zero fun _ hr ↦ by rcases List.mem_map.mp hr with ⟨f, hf, rfl⟩; exact h f hf

/-- Coefficient semiring homomorphisms preserve properness. -/
theorem IsProper.map {S : Type*} [Semiring S] (φ : R →+* S) {f : PowerSeries R}
    (hf : IsProper f) : IsProper (PowerSeries.map φ f) := by
  rw [isProper_iff_coeff_zero, coeff_map, hf.coeff_zero, map_zero]

/-- The `n`-th coefficient of `f ^ k` vanishes whenever `f` is proper and `n < k`. -/
theorem IsProper.coeff_pow_eq_zero_of_lt {f : PowerSeries R} (hf : IsProper f)
    {n k : ℕ} (h : n < k) : coeff n (f ^ k) = 0 := by
  induction k generalizing n with
  | zero => exact (Nat.not_lt_zero n h).elim
  | succ k ih =>
    rw [pow_succ, coeff_mul]; refine Finset.sum_eq_zero fun p hp ↦ ?_
    rw [Finset.mem_antidiagonal] at hp
    rcases Nat.eq_zero_or_pos p.2 with h0 | _
    · rw [h0, hf.coeff_zero, mul_zero]
    · rw [ih (by omega), zero_mul]

/-- The proper part of a formal power series, obtained by zeroing out its constant term. -/
noncomputable def properPart (f : PowerSeries R) : PowerSeries R :=
  mk fun n ↦ if n = 0 then 0 else coeff n f

theorem properPart_def (f : PowerSeries R) :
    properPart f = mk fun n ↦ if n = 0 then 0 else coeff n f := rfl

@[simp, grind =]
theorem coeff_properPart (f : PowerSeries R) (n : ℕ) :
    coeff n (properPart f) = if n = 0 then 0 else coeff n f := coeff_mk n _

@[simp]
theorem constantCoeff_properPart (f : PowerSeries R) : constantCoeff (properPart f) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_properPart, ite_eq_left rfl]

theorem isProper_properPart (f : PowerSeries R) : IsProper (properPart f) :=
  constantCoeff_properPart f

/-- Decomposition of any formal power series into its constant term and proper part. -/
theorem C_constantCoeff_add_properPart (f : PowerSeries R) :
    C (constantCoeff f) + properPart f = f := by ext (_ | n) <;> simp

/-- Uniqueness of the proper-part decomposition over a semiring. -/
theorem properPart_eq_of_isProper {f g : PowerSeries R} (hg : IsProper g)
    (h : f = C (constantCoeff f) + g) : g = properPart f := by
  ext (_ | n); · simp [(isProper_iff g).mp hg]
  · simpa using (congrArg (coeff (n + 1)) h).symm

/-- A proper formal power series coincides with its proper part. -/
theorem properPart_of_isProper {f : PowerSeries R} (hf : IsProper f) : properPart f = f := by
  ext (_ | n) <;> simp [(isProper_iff f).mp hf]

@[simp] theorem properPart_C (r : R) : properPart (C r) = 0 := by ext (_ | n) <;> simp

/-- Taking the proper part is additive. -/
theorem properPart_add (f g : PowerSeries R) :
    properPart (f + g) = properPart f + properPart g := by ext (_ | n) <;> simp

/-- Taking the proper part commutes with coefficient semiring homomorphisms. -/
theorem map_properPart {S : Type*} [Semiring S] (φ : R →+* S) (f : PowerSeries R) :
    PowerSeries.map φ (properPart f) = properPart (PowerSeries.map φ f) := by ext (_ | n) <;> simp

private theorem coeff_mul_congr_of_le {f₁ f₂ g₁ g₂ : PowerSeries R} {d : ℕ}
    (hf : ∀ k ≤ d, coeff k f₁ = coeff k f₂) (hg : ∀ k ≤ d, coeff k g₁ = coeff k g₂) :
    coeff d (f₁ * g₁) = coeff d (f₂ * g₂) := by
  rw [coeff_mul, coeff_mul]; exact Finset.sum_congr rfl fun p hp ↦ by
    rw [Finset.mem_antidiagonal] at hp; rw [hf p.1 (by omega), hg p.2 (by omega)]

private theorem coeff_mul_congr_of_lt_proper {f₁ f₂ g₁ g₂ : PowerSeries R} {d : ℕ}
    (hf₁ : IsProper f₁) (hf₂ : IsProper f₂) (hg₁ : IsProper g₁) (hg₂ : IsProper g₂)
    (hf : ∀ k < d, coeff k f₁ = coeff k f₂) (hg : ∀ k < d, coeff k g₁ = coeff k g₂) :
    coeff d (f₁ * g₁) = coeff d (f₂ * g₂) := by
  rw [coeff_mul, coeff_mul]; refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [Finset.mem_antidiagonal] at hp
  rcases Nat.eq_zero_or_pos p.1 with h1 | _
  · rw [h1, hf₁.coeff_zero, hf₂.coeff_zero, zero_mul, zero_mul]
  · rcases Nat.eq_zero_or_pos p.2 with h2 | _
    · rw [h2, hg₁.coeff_zero, hg₂.coeff_zero, mul_zero, mul_zero]
    · rw [hf p.1 (by omega), hg p.2 (by omega)]

private theorem coeff_list_prod_congr_of_le {l₁ l₂ : List (PowerSeries R)} {d : ℕ}
    (hlen : l₁.length = l₂.length)
    (h : ∀ i (hi₁ : i < l₁.length) (hi₂ : i < l₂.length) k, k ≤ d →
      coeff k l₁[i] = coeff k l₂[i]) :
    ∀ k ≤ d, coeff k l₁.prod = coeff k l₂.prod := by
  induction l₁ generalizing l₂ with
  | nil => cases l₂ <;> simp_all
  | cons a₁ t₁ ih =>
    cases l₂ with
    | nil => simp at hlen
    | cons a₂ t₂ =>
      intro k hk; simp only [List.prod_cons]
      exact coeff_mul_congr_of_le (fun j hj ↦ h 0 (by simp) (by simp) j (le_trans hj hk))
        fun j hj ↦ ih (Nat.succ.inj hlen)
          (fun i hi₁ hi₂ t ht ↦ h (i + 1) (Nat.succ_lt_succ hi₁) (Nat.succ_lt_succ hi₂) t ht)
          j (le_trans hj hk)

end Proper

/-- Over a ring, the proper part of `f` equals `f - C (constantCoeff f)`. -/
theorem properPart_eq_sub {R : Type*} [Ring R] (f : PowerSeries R) :
    properPart f = f - C (constantCoeff f) := by
  rw [eq_sub_iff_add_eq', C_constantCoeff_add_properPart]

section QuasiInv
variable {R : Type*} [Semiring R]

/-- The formal quasi-inverse `∑_{k ≥ 0} f^k` of a formal power series, defined via the finite
truncation `∑_{k ≤ n} coeff n (f^k)` at degree `n`. -/
noncomputable def quasiInv (f : PowerSeries R) : PowerSeries R :=
  mk fun n ↦ ∑ k ∈ Finset.range (n + 1), coeff n (f ^ k)

theorem quasiInv_def (f : PowerSeries R) :
    quasiInv f = mk fun n ↦ ∑ k ∈ Finset.range (n + 1), coeff n (f ^ k) := rfl

@[simp, grind =]
theorem coeff_quasiInv (f : PowerSeries R) (n : ℕ) :
    coeff n (quasiInv f) = ∑ k ∈ Finset.range (n + 1), coeff n (f ^ k) := coeff_mk n _

@[simp] theorem constantCoeff_quasiInv (f : PowerSeries R) : constantCoeff (quasiInv f) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_quasiInv]; simp

@[simp] theorem quasiInv_zero : quasiInv (0 : PowerSeries R) = 1 := by
  ext (_ | n); · simp
  · rw [coeff_quasiInv, coeff_one, ite_eq_right (Nat.succ_ne_zero n)]
    exact Finset.sum_eq_zero fun k _ ↦ by cases k <;> simp [zero_pow (Nat.succ_ne_zero _)]

/-- For a proper series `f`, summing `coeff n (f^k)` up to any `m ≥ n` recovers `coeff n f*`. -/
theorem coeff_quasiInv_eq_sum_of_le {f : PowerSeries R} (hf : IsProper f) {n m : ℕ} (h : n ≤ m) :
    coeff n (quasiInv f) = ∑ k ∈ Finset.range (m + 1), coeff n (f ^ k) := by
  rw [coeff_quasiInv]
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ h)) fun k _ hk ↦ ?_
  rw [Finset.mem_range, not_lt] at hk; exact hf.coeff_pow_eq_zero_of_lt (by omega)

/-- Left quasi-inverse identity `1 + f * f* = f*` for any proper series `f`. -/
theorem quasiInv_eq_one_add_mul_self {f : PowerSeries R} (hf : IsProper f) :
    1 + f * quasiInv f = quasiInv f := by
  ext (_ | n); · simp [(isProper_iff f).mp hf]
  · rw [map_add, coeff_one, ite_eq_right (Nat.succ_ne_zero n), zero_add, coeff_mul,
      show ∑ p ∈ Finset.antidiagonal (n + 1), coeff p.1 f * coeff p.2 (quasiInv f) =
        ∑ p ∈ Finset.antidiagonal (n + 1),
          coeff p.1 f * ∑ k ∈ Finset.range (n + 1), coeff p.2 (f ^ k) from
        Finset.sum_congr rfl fun p hp ↦ by
          rw [Finset.mem_antidiagonal] at hp
          rcases Nat.eq_zero_or_pos p.1 with h0 | _
          · rw [h0, hf.coeff_zero, zero_mul, zero_mul]
          · rw [coeff_quasiInv_eq_sum_of_le hf (m := n) (by omega)]]
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm,
      Finset.sum_congr rfl fun k _ ↦ by rw [← coeff_mul, ← pow_succ'], coeff_quasiInv,
      Finset.sum_range_succ' (fun k ↦ coeff (n + 1) (f ^ k)) (n + 1), pow_zero, coeff_one,
      ite_eq_right (Nat.succ_ne_zero n), add_zero]

/-- Right quasi-inverse identity `1 + f* * f = f*` for any proper series `f`. -/
theorem quasiInv_eq_one_add_self_mul {f : PowerSeries R} (hf : IsProper f) :
    1 + quasiInv f * f = quasiInv f := by
  ext (_ | n); · simp [(isProper_iff f).mp hf]
  · rw [map_add, coeff_one, ite_eq_right (Nat.succ_ne_zero n), zero_add, coeff_mul,
      show ∑ p ∈ Finset.antidiagonal (n + 1), coeff p.1 (quasiInv f) * coeff p.2 f =
        ∑ p ∈ Finset.antidiagonal (n + 1),
          (∑ k ∈ Finset.range (n + 1), coeff p.1 (f ^ k)) * coeff p.2 f from
        Finset.sum_congr rfl fun p hp ↦ by
          rw [Finset.mem_antidiagonal] at hp
          rcases Nat.eq_zero_or_pos p.2 with h0 | _
          · rw [h0, hf.coeff_zero, mul_zero, mul_zero]
          · rw [coeff_quasiInv_eq_sum_of_le hf (m := n) (by omega)]]
    simp_rw [Finset.sum_mul]; rw [Finset.sum_comm,
      Finset.sum_congr rfl fun k _ ↦ by rw [← coeff_mul, ← pow_succ], coeff_quasiInv,
      Finset.sum_range_succ' (fun k ↦ coeff (n + 1) (f ^ k)) (n + 1), pow_zero, coeff_one,
      ite_eq_right (Nat.succ_ne_zero n), add_zero]

/-- Quasi-inversion commutes with coefficient ring homomorphisms. -/
theorem map_quasiInv {S : Type*} [Semiring S] (φ : R →+* S) (f : PowerSeries R) :
    PowerSeries.map φ (quasiInv f) = quasiInv (PowerSeries.map φ f) := by
  ext n; simp [coeff_quasiInv, map_sum, ← map_pow]

/-- **Arden's lemma** over an arbitrary semiring: if `A` is proper and `S = A * S + B`, then
`S = A.quasiInv * B`. -/
theorem eq_quasiInv_mul_of_eq_mul_add {A B S : PowerSeries R} (hA : IsProper A)
    (hS : S = A * S + B) : S = quasiInv A * B := by
  have hY : quasiInv A * B = A * (quasiInv A * B) + B := by
    nth_rw 1 [← quasiInv_eq_one_add_mul_self hA]; rw [add_mul, one_mul, mul_assoc, add_comm]
  ext d; induction d using Nat.strongRecOn with
  | ind d ih =>
    rw [hS, hY, map_add, map_add]; congr 1; rw [coeff_mul, coeff_mul]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [Finset.mem_antidiagonal] at hp
    rcases Nat.eq_zero_or_pos p.1 with h0 | _
    · rw [h0, hA.coeff_zero, zero_mul, zero_mul]
    · rw [ih p.2 (by omega)]

end QuasiInv

section QuasiInvRing
variable {R : Type*} [Ring R]

/-- Left inverse identity `(1 - f) * f* = 1` for a proper series over a ring. -/
theorem one_sub_mul_quasiInv {f : PowerSeries R} (hf : IsProper f) :
    (1 - f) * quasiInv f = 1 := by
  rw [sub_mul, one_mul]; nth_rw 1 [← quasiInv_eq_one_add_mul_self hf]; rw [add_sub_cancel_right]

/-- Right inverse identity `f* * (1 - f) = 1` for a proper series over a ring. -/
theorem quasiInv_mul_one_sub {f : PowerSeries R} (hf : IsProper f) :
    quasiInv f * (1 - f) = 1 := by
  rw [mul_sub, mul_one]; nth_rw 1 [← quasiInv_eq_one_add_self_mul hf]; rw [add_sub_cancel_right]

/-- For a proper formal power series `f` over a ring, `1 - f` is a unit in `R⟦X⟧`. -/
theorem isUnit_one_sub {f : PowerSeries R} (hf : IsProper f) : IsUnit (1 - f) :=
  ⟨⟨1 - f, quasiInv f, one_sub_mul_quasiInv hf, quasiInv_mul_one_sub hf⟩, rfl⟩

end QuasiInvRing

/-- A non-commutative monomial `r₀ X_{i₁} r₁ ⋯ X_{i_d} r_d · X^k` in `n` power-series
indeterminates over `R[X]`. -/
@[ext]
structure AlgMonomial (R : Type*) (n : ℕ) where
  /-- Leading scalar coefficient `r₀ ∈ R`. -/
  prefixCoeff : R
  /-- Alternating list of indeterminate indices and trailing scalar factors `(i_t, r_t)`. -/
  factors : List (Fin n × R)
  /-- Exponent `k` of the central indeterminate `X`. -/
  sDeg : ℕ

namespace AlgMonomial

/-- Evaluate a non-commutative algebraic monomial on an `n`-tuple of formal power series. -/
noncomputable def eval {R : Type*} [Semiring R] {n : ℕ} (m : AlgMonomial R n)
    (S : Fin n → PowerSeries R) : PowerSeries R :=
  C m.prefixCoeff * (m.factors.map fun p ↦ S p.1 * C p.2).prod * X ^ m.sDeg

theorem eval_def {R : Type*} [Semiring R] {n : ℕ} (m : AlgMonomial R n)
    (S : Fin n → PowerSeries R) :
    m.eval S = C m.prefixCoeff * (m.factors.map fun p ↦ S p.1 * C p.2).prod * X ^ m.sDeg := rfl

/-- An algebraic monomial is *proper* if it is neither a scalar constant (`factors = []`,
`sDeg = 0`) nor an unguarded degree-1 term (`factors.length = 1`, `sDeg = 0`). -/
def IsProperMonomial {R : Type*} {n : ℕ} (m : AlgMonomial R n) : Prop :=
  ¬ (m.factors = [] ∧ m.sDeg = 0) ∧ ¬ (m.factors.length = 1 ∧ m.sDeg = 0)

theorem isProperMonomial_def {R : Type*} {n : ℕ} (m : AlgMonomial R n) :
    m.IsProperMonomial ↔ ¬ (m.factors = [] ∧ m.sDeg = 0) ∧ ¬ (m.factors.length = 1 ∧ m.sDeg = 0) :=
  Iff.rfl

@[simp, grind =]
theorem isProperMonomial_iff {R : Type*} {n : ℕ} (m : AlgMonomial R n) :
    m.IsProperMonomial ↔ 0 < m.sDeg ∨ 2 ≤ m.factors.length := by
  rw [isProperMonomial_def]; cases m.factors with
  | nil => simp [Nat.pos_iff_ne_zero]
  | cons _ t => cases t <;> simp [Nat.pos_iff_ne_zero]

/-- An algebraic monomial is *left-linear* if it has either zero indeterminate factors or a single
right-monic indeterminate factor `X_j`. -/
def IsLinearMonomial {R : Type*} [One R] {n : ℕ} (m : AlgMonomial R n) : Prop :=
  m.factors = [] ∨ (m.factors.length = 1 ∧ ∀ p ∈ m.factors, p.2 = 1)

theorem isLinearMonomial_def {R : Type*} [One R] {n : ℕ} (m : AlgMonomial R n) :
    m.IsLinearMonomial ↔ m.factors = [] ∨ (m.factors.length = 1 ∧ ∀ p ∈ m.factors, p.2 = 1) :=
  Iff.rfl

@[simp, grind =]
theorem isLinearMonomial_iff {R : Type*} [One R] {n : ℕ} (m : AlgMonomial R n) :
    m.IsLinearMonomial ↔ m.factors = [] ∨ ∃ j : Fin n, m.factors = [(j, 1)] := by
  rw [isLinearMonomial_def]; constructor
  · rintro (h | ⟨hlen, h1⟩); · exact Or.inl h
    · rcases hf : m.factors with _ | ⟨⟨j, r⟩, _ | _⟩ <;> simp_all
  · rintro (h | ⟨j, h⟩); · exact Or.inl h
    · exact Or.inr ⟨by simp [h], fun p hp ↦ by rw [h, List.mem_singleton] at hp; rw [hp]⟩

/-- Push forward an algebraic monomial along a semiring homomorphism `φ : R →+* S`. -/
def map {R S : Type*} [Semiring R] [Semiring S] {n : ℕ} (φ : R →+* S) (m : AlgMonomial R n) :
    AlgMonomial S n := ⟨φ m.prefixCoeff, m.factors.map fun p ↦ (p.1, φ p.2), m.sDeg⟩

@[simp] theorem map_prefixCoeff {R S : Type*} [Semiring R] [Semiring S] {n : ℕ} (φ : R →+* S)
    (m : AlgMonomial R n) : (m.map φ).prefixCoeff = φ m.prefixCoeff := rfl

@[simp] theorem map_factors {R S : Type*} [Semiring R] [Semiring S] {n : ℕ} (φ : R →+* S)
    (m : AlgMonomial R n) : (m.map φ).factors = m.factors.map fun p ↦ (p.1, φ p.2) := rfl

@[simp] theorem map_sDeg {R S : Type*} [Semiring R] [Semiring S] {n : ℕ} (φ : R →+* S)
    (m : AlgMonomial R n) : (m.map φ).sDeg = m.sDeg := rfl

/-- Coefficient semiring homomorphisms preserve proper monomials. -/
theorem isProperMonomial_map {R S : Type*} [Semiring R] [Semiring S] {n : ℕ} (φ : R →+* S)
    {m : AlgMonomial R n} (hm : m.IsProperMonomial) : (m.map φ).IsProperMonomial := by
  simpa [isProperMonomial_iff] using (isProperMonomial_iff m).mp hm

/-- Coefficient semiring homomorphisms preserve left-linear monomials. -/
theorem isLinearMonomial_map {R S : Type*} [Semiring R] [Semiring S] {n : ℕ} (φ : R →+* S)
    {m : AlgMonomial R n} (hm : m.IsLinearMonomial) : (m.map φ).IsLinearMonomial := by
  rcases (isLinearMonomial_iff m).mp hm with h | ⟨j, h⟩
  · exact (isLinearMonomial_iff _).mpr (Or.inl (by simp [h]))
  · exact (isLinearMonomial_iff _).mpr (Or.inr ⟨j, by simp [h]⟩)

/-- Monomial evaluation commutes with coefficient semiring homomorphisms. -/
theorem eval_map {R S : Type*} [Semiring R] [Semiring S] {n : ℕ} (φ : R →+* S)
    (m : AlgMonomial R n) (F : Fin n → PowerSeries R) :
    PowerSeries.map φ (m.eval F) = (m.map φ).eval (fun i ↦ PowerSeries.map φ (F i)) := by
  simp only [eval_def, map_mul, map_C, map_pow, map_X, map_list_prod, List.map_map, map_prefixCoeff,
    map_factors, map_sDeg]
  congr 2; exact congrArg List.prod (List.map_congr_left fun _ _ ↦ by simp)

/-- Evaluating a proper monomial on proper formal power series yields a proper series. -/
theorem isProper_eval {R : Type*} [Semiring R] {n : ℕ} {m : AlgMonomial R n}
    (hm : m.IsProperMonomial) {F : Fin n → PowerSeries R} (hF : ∀ i, IsProper (F i)) :
    IsProper (m.eval F) := by
  rcases (isProperMonomial_iff m).mp hm with hdeg | hlen
  · exact IsProper.mul_right _ (isProper_X.pow hdeg)
  · rcases hf : m.factors with _ | ⟨p, _⟩
    · simp [hf] at hlen
    · rw [eval_def, hf, List.map_cons, List.prod_cons]
      exact ((((hF p.1).mul_left _).mul_left _).mul_right _).mul_left _

private theorem coeff_factors_congr_of_lt {R : Type*} [Semiring R] {n : ℕ}
    (l : List (Fin n × R)) {F₁ F₂ : Fin n → PowerSeries R} {d : ℕ}
    (hagree : ∀ i, ∀ k < d, coeff k (F₁ i) = coeff k (F₂ i)) :
    ∀ k < d, coeff k (l.map fun x ↦ F₁ x.1 * C x.2).prod =
      coeff k (l.map fun x ↦ F₂ x.1 * C x.2).prod := fun k hk ↦
  coeff_list_prod_congr_of_le (by simp) (fun _ _ _ _ ht ↦ by
    simp only [List.getElem_map]
    exact coeff_mul_congr_of_le (fun s hs ↦ hagree _ s (by omega)) fun _ _ ↦ rfl) k le_rfl

/-- Strict contractivity of proper monomial evaluation: `coeff d (m.eval F)` depends only on the
coefficients of `F` in degrees `< d` whenever `F` consists of proper series. -/
theorem coeff_eval_congr {R : Type*} [Semiring R] {n : ℕ} {m : AlgMonomial R n}
    (hm : m.IsProperMonomial) {F₁ F₂ : Fin n → PowerSeries R}
    (hF₁ : ∀ i, IsProper (F₁ i)) (hF₂ : ∀ i, IsProper (F₂ i)) {d : ℕ}
    (hagree : ∀ i, ∀ k < d, coeff k (F₁ i) = coeff k (F₂ i)) :
    coeff d (m.eval F₁) = coeff d (m.eval F₂) := by
  rcases (isProperMonomial_iff m).mp hm with hdeg | hlen
  · rw [eval_def, eval_def, coeff_mul_X_pow', coeff_mul_X_pow']
    split_ifs with hle
    · exact coeff_mul_congr_of_le (fun _ _ ↦ rfl) fun k hk ↦
        coeff_factors_congr_of_lt m.factors (fun i t ht ↦ hagree i t (by omega)) k (by omega)
    · rfl
  · rcases hf : m.factors with _ | ⟨p, _ | ⟨q, tail⟩⟩
    · simp [hf] at hlen
    · simp [hf] at hlen
    · rw [eval_def, eval_def]
      refine coeff_mul_congr_of_le (fun k hk ↦ coeff_mul_congr_of_le (fun _ _ ↦ rfl) fun j hj ↦ ?_)
        (fun _ _ ↦ rfl)
      have hq1 : IsProper ((q :: tail).map fun x ↦ F₁ x.1 * C x.2).prod := by
        rw [List.map_cons, List.prod_cons]; exact ((hF₁ q.1).mul_left _).mul_left _
      have hq2 : IsProper ((q :: tail).map fun x ↦ F₂ x.1 * C x.2).prod := by
        rw [List.map_cons, List.prod_cons]; exact ((hF₂ q.1).mul_left _).mul_left _
      rw [hf, List.map_cons, List.prod_cons, List.map_cons, List.prod_cons]
      exact coeff_mul_congr_of_lt_proper ((hF₁ p.1).mul_left _) ((hF₂ p.1).mul_left _) hq1 hq2
        (fun t ht ↦ coeff_mul_congr_of_le (fun s hs ↦ hagree _ s (by omega)) fun _ _ ↦ rfl)
        (fun t ht ↦ coeff_factors_congr_of_lt (q :: tail) hagree t (by omega))

end AlgMonomial

/-- A proper algebraic equation family `X_i = ∑_{m ∈ rhs i} m(X_1, …, X_n)` in `n` indeterminates
over `R[X]`. -/
@[ext]
structure ProperAlgEquations (R : Type*) (n : ℕ) where
  /-- Right-hand side sum of monomials for each equation `i : Fin n`. -/
  rhs : Fin n → List (AlgMonomial R n)
  /-- Every monomial appearing on the right-hand side is proper. -/
  proper : ∀ i, ∀ m ∈ rhs i, m.IsProperMonomial

namespace ProperAlgEquations

/-- Evaluate the `i`-th right-hand side of `E` on an `n`-tuple `S` of formal power series. -/
noncomputable def evalRow {R : Type*} [Semiring R] {n : ℕ} (E : ProperAlgEquations R n)
    (i : Fin n) (S : Fin n → PowerSeries R) : PowerSeries R :=
  ((E.rhs i).map fun m ↦ m.eval S).sum

theorem evalRow_def {R : Type*} [Semiring R] {n : ℕ} (E : ProperAlgEquations R n)
    (i : Fin n) (S : Fin n → PowerSeries R) :
    E.evalRow i S = ((E.rhs i).map fun m ↦ m.eval S).sum := rfl

/-- A proper algebraic equation family is *left-linear* if all its monomials are left-linear. -/
def IsLinear {R : Type*} [One R] {n : ℕ} (E : ProperAlgEquations R n) : Prop :=
  ∀ i, ∀ m ∈ E.rhs i, m.IsLinearMonomial

theorem isLinear_def {R : Type*} [One R] {n : ℕ} (E : ProperAlgEquations R n) :
    E.IsLinear ↔ ∀ i, ∀ m ∈ E.rhs i, m.IsLinearMonomial := Iff.rfl

@[simp, grind =]
theorem isLinear_iff {R : Type*} [One R] {n : ℕ} (E : ProperAlgEquations R n) :
    E.IsLinear ↔ ∀ i, ∀ m ∈ E.rhs i, m.IsLinearMonomial := Iff.rfl

/-- Push forward a proper algebraic equation family along `φ : R →+* S`. -/
def map {R S : Type*} [Semiring R] [Semiring S] {n : ℕ} (φ : R →+* S)
    (E : ProperAlgEquations R n) : ProperAlgEquations S n where
  rhs i := (E.rhs i).map (AlgMonomial.map φ)
  proper i m hm := by
    rcases List.mem_map.mp hm with ⟨m', hm', rfl⟩
    exact AlgMonomial.isProperMonomial_map φ (E.proper i m' hm')

/-- Coefficient semiring homomorphisms preserve linearity of proper algebraic equations. -/
theorem isLinear_map {R S : Type*} [Semiring R] [Semiring S] {n : ℕ} (φ : R →+* S)
    {E : ProperAlgEquations R n} (hE : E.IsLinear) : (E.map φ).IsLinear := fun i m hm ↦ by
  rcases List.mem_map.mp hm with ⟨m', hm', rfl⟩
  exact AlgMonomial.isLinearMonomial_map φ (hE i m' hm')

/-- Right-hand side evaluation commutes with coefficient semiring homomorphisms. -/
theorem evalRow_map {R S : Type*} [Semiring R] [Semiring S] {n : ℕ} (φ : R →+* S)
    (E : ProperAlgEquations R n) (i : Fin n) (F : Fin n → PowerSeries R) :
    PowerSeries.map φ (E.evalRow i F) = (E.map φ).evalRow i (fun j ↦ PowerSeries.map φ (F j)) := by
  simp only [evalRow_def, map, map_list_sum, List.map_map]
  exact congrArg List.sum (List.map_congr_left fun m _ ↦ AlgMonomial.eval_map φ m F)

/-- Evaluating any row of a proper algebraic equation family on proper series yields a proper
series. -/
theorem isProper_evalRow {R : Type*} [Semiring R] {n : ℕ} (E : ProperAlgEquations R n)
    (i : Fin n) {F : Fin n → PowerSeries R} (hF : ∀ j, IsProper (F j)) :
    IsProper (E.evalRow i F) :=
  IsProper.list_sum fun _ hf ↦ by
    rcases List.mem_map.mp hf with ⟨m, hm, rfl⟩
    exact AlgMonomial.isProper_eval (E.proper i m hm) hF

/-- Strict contractivity of row evaluation on proper formal power series. -/
theorem coeff_evalRow_congr {R : Type*} [Semiring R] {n : ℕ} (E : ProperAlgEquations R n)
    (i : Fin n) {F₁ F₂ : Fin n → PowerSeries R}
    (hF₁ : ∀ j, IsProper (F₁ j)) (hF₂ : ∀ j, IsProper (F₂ j)) {d : ℕ}
    (hagree : ∀ j, ∀ k < d, coeff k (F₁ j) = coeff k (F₂ j)) :
    coeff d (E.evalRow i F₁) = coeff d (E.evalRow i F₂) := by
  simp only [evalRow_def, map_list_sum, List.map_map]
  exact congrArg List.sum (List.map_congr_left fun m hm ↦
    AlgMonomial.coeff_eval_congr (E.proper i m hm) hF₁ hF₂ hagree)

/-- Single recursion step computing degree-`d` coefficients of the canonical proper solution. -/
noncomputable def solStep {R : Type*} [Semiring R] {n : ℕ} (E : ProperAlgEquations R n)
    (d : ℕ) (prev : (k : ℕ) → k < d → Fin n → R) (i : Fin n) : R :=
  coeff d (E.evalRow i fun j ↦ PowerSeries.mk fun k ↦ if h : k < d then prev k h j else 0)

/-- Degree-`d` coefficient vector of the canonical proper solution of `E`. -/
noncomputable def solCoeff {R : Type*} [Semiring R] {n : ℕ} (E : ProperAlgEquations R n) :
    ℕ → Fin n → R := fun d ↦ Nat.strongRecOn (motive := fun _ ↦ Fin n → R) d (solStep E)

private theorem solCoeff_eq {R : Type*} [Semiring R] {n : ℕ} (E : ProperAlgEquations R n)
    (d : ℕ) (i : Fin n) :
    solCoeff E d i = coeff d (E.evalRow i fun j ↦
      PowerSeries.mk fun k ↦ if k < d then solCoeff E k j else 0) := by
  have hrec := Nat.strongRecOn_eq (motive := fun _ ↦ Fin n → R) (solStep E) d
  change Nat.strongRecOn (motive := fun _ ↦ Fin n → R) d (solStep E) i = _; rw [hrec, solStep]; rfl

/-- The canonical proper solution of a proper algebraic equation family over `R[X]`. -/
noncomputable def solution {R : Type*} [Semiring R] {n : ℕ} (E : ProperAlgEquations R n) :
    Fin n → PowerSeries R := fun i ↦ PowerSeries.mk fun d ↦ solCoeff E d i

/-- Every component of `E.solution` is a proper formal power series. -/
theorem isProper_solution {R : Type*} [Semiring R] {n : ℕ} (E : ProperAlgEquations R n)
    (i : Fin n) : IsProper (E.solution i) := by
  rw [isProper_iff_coeff_zero, solution, coeff_mk, solCoeff_eq]
  exact (E.isProper_evalRow i fun _ ↦ by
    rw [isProper_iff_coeff_zero, coeff_mk, ite_eq_right]; omega).coeff_zero

/-- The canonical tuple `E.solution` satisfies every equation of `E`. -/
theorem solution_eq_evalRow {R : Type*} [Semiring R] {n : ℕ} (E : ProperAlgEquations R n)
    (i : Fin n) : E.solution i = E.evalRow i E.solution := by
  ext d; rw [solution, coeff_mk, solCoeff_eq]
  refine E.coeff_evalRow_congr i (fun j ↦ ?_) E.isProper_solution fun j k hk ↦ ?_
  · cases d with
    | zero => rw [isProper_iff_coeff_zero, coeff_mk, ite_eq_right]; omega
    | succ d =>
      rw [isProper_iff_coeff_zero, coeff_mk, ite_eq_left (Nat.zero_lt_succ d)]
      have h := E.isProper_solution j; rwa [isProper_iff_coeff_zero, solution, coeff_mk] at h
  · rw [coeff_mk, ite_eq_left hk, solution, coeff_mk]

/-- Any proper solution of `E` coincides with `E.solution`. -/
theorem eq_solution_of_isProper {R : Type*} [Semiring R] {n : ℕ} (E : ProperAlgEquations R n)
    {S : Fin n → PowerSeries R} (hproper : ∀ i, IsProper (S i))
    (heq : ∀ i, S i = E.evalRow i S) : S = E.solution := by
  funext i; ext d; revert i; induction d using Nat.strongRecOn with
  | ind d ih =>
    intro i; rw [heq i, E.solution_eq_evalRow i]
    exact E.coeff_evalRow_congr i hproper E.isProper_solution fun j k hk ↦ ih k hk j

/-- **Salomaa–Soittola theorem**: every proper algebraic equation family over `R[X]` admits a
unique solution consisting of proper formal power series. -/
theorem existsUnique_isProper_solution {R : Type*} [Semiring R] {n : ℕ}
    (E : ProperAlgEquations R n) :
    ∃! S : Fin n → PowerSeries R, (∀ i, IsProper (S i)) ∧ ∀ i, S i = E.evalRow i S :=
  ⟨E.solution, ⟨E.isProper_solution, E.solution_eq_evalRow⟩,
    fun _ ⟨hp, he⟩ ↦ E.eq_solution_of_isProper hp he⟩

/-- Pushing forward a proper algebraic equation family along `φ : R →+* S` maps its canonical
proper solution componentwise via `PowerSeries.map φ`. -/
theorem map_solution {R S : Type*} [Semiring R] [Semiring S] {n : ℕ} (φ : R →+* S)
    (E : ProperAlgEquations R n) (i : Fin n) :
    PowerSeries.map φ (E.solution i) = (E.map φ).solution i :=
  congrFun ((E.map φ).eq_solution_of_isProper
    (S := fun j ↦ PowerSeries.map φ (E.solution j))
    (fun j ↦ (E.isProper_solution j).map φ)
    (fun j ↦ by rw [← E.evalRow_map φ j E.solution, ← E.solution_eq_evalRow j])) i

end ProperAlgEquations

section RationalAndAlgebraic

/-- A formal power series `f ∈ R⟦X⟧` is *`R`-rational* if its proper part is the first component
of the proper solution of a linear proper algebraic equation family over `R[X]`. -/
def IsSemiringRational {R : Type*} [Semiring R] (f : PowerSeries R) : Prop :=
  ∃ n : ℕ, ∃ _ : NeZero n, ∃ E : ProperAlgEquations R n,
    E.IsLinear ∧ E.solution 0 = properPart f

theorem isSemiringRational_def {R : Type*} [Semiring R] (f : PowerSeries R) :
    IsSemiringRational f ↔ ∃ n : ℕ, ∃ _ : NeZero n, ∃ E : ProperAlgEquations R n,
      E.IsLinear ∧ E.solution 0 = properPart f := Iff.rfl

@[simp, grind =]
theorem isSemiringRational_iff {R : Type*} [Semiring R] (f : PowerSeries R) :
    IsSemiringRational f ↔ ∃ n : ℕ, ∃ _ : NeZero n, ∃ E : ProperAlgEquations R n,
      E.IsLinear ∧ E.solution 0 = properPart f := Iff.rfl

/-- A formal power series `f ∈ R⟦X⟧` is *`R`-algebraic* if its proper part is the first component
of the proper solution of a proper algebraic equation family over `R[X]`. -/
def IsSemiringAlgebraic {R : Type*} [Semiring R] (f : PowerSeries R) : Prop :=
  ∃ n : ℕ, ∃ _ : NeZero n, ∃ E : ProperAlgEquations R n, E.solution 0 = properPart f

theorem isSemiringAlgebraic_def {R : Type*} [Semiring R] (f : PowerSeries R) :
    IsSemiringAlgebraic f ↔
      ∃ n : ℕ, ∃ _ : NeZero n, ∃ E : ProperAlgEquations R n, E.solution 0 = properPart f := Iff.rfl

@[simp, grind =]
theorem isSemiringAlgebraic_iff {R : Type*} [Semiring R] (f : PowerSeries R) :
    IsSemiringAlgebraic f ↔
      ∃ n : ℕ, ∃ _ : NeZero n, ∃ E : ProperAlgEquations R n, E.solution 0 = properPart f := Iff.rfl

/-- Every `R`-rational formal power series is `R`-algebraic. -/
theorem IsSemiringRational.isSemiringAlgebraic {R : Type*} [Semiring R] {f : PowerSeries R}
    (hf : IsSemiringRational f) : IsSemiringAlgebraic f :=
  let ⟨n, hn, E, _, hsol⟩ := hf; ⟨n, hn, E, hsol⟩

/-- Over a ring, `R`-rationality is characterized using `f - C (constantCoeff f)`. -/
theorem isSemiringRational_iff_sub {R : Type*} [Ring R] (f : PowerSeries R) :
    IsSemiringRational f ↔ ∃ n : ℕ, ∃ _ : NeZero n, ∃ E : ProperAlgEquations R n,
      E.IsLinear ∧ E.solution 0 = f - C (constantCoeff f) := by
  rw [isSemiringRational_iff, properPart_eq_sub]

/-- Over a ring, `R`-algebraicity is characterized using `f - C (constantCoeff f)`. -/
theorem isSemiringAlgebraic_iff_sub {R : Type*} [Ring R] (f : PowerSeries R) :
    IsSemiringAlgebraic f ↔ ∃ n : ℕ, ∃ _ : NeZero n, ∃ E : ProperAlgEquations R n,
      E.solution 0 = f - C (constantCoeff f) := by
  rw [isSemiringAlgebraic_iff, properPart_eq_sub]

/-- Coefficient semiring homomorphisms map `R`-rational series to `S`-rational series. -/
theorem IsSemiringRational.map {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S)
    {f : PowerSeries R} (hf : IsSemiringRational f) :
    IsSemiringRational (PowerSeries.map φ f) := by
  rcases hf with ⟨n, hn, E, hlin, hsol⟩
  exact ⟨n, hn, E.map φ, ProperAlgEquations.isLinear_map φ hlin, by
    rw [← ProperAlgEquations.map_solution, hsol, map_properPart]⟩

/-- Coefficient semiring homomorphisms map `R`-algebraic series to `S`-algebraic series. -/
theorem IsSemiringAlgebraic.map {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S)
    {f : PowerSeries R} (hf : IsSemiringAlgebraic f) :
    IsSemiringAlgebraic (PowerSeries.map φ f) := by
  rcases hf with ⟨n, hn, E, hsol⟩
  exact ⟨n, hn, E.map φ, by rw [← ProperAlgEquations.map_solution, hsol, map_properPart]⟩

/-- A formal power series is `R`-rational if and only if its proper part is `R`-rational. -/
theorem isSemiringRational_iff_properPart {R : Type*} [Semiring R] (f : PowerSeries R) :
    IsSemiringRational f ↔ IsSemiringRational (properPart f) := by
  simp [properPart_of_isProper (isProper_properPart f)]

/-- A formal power series is `R`-algebraic if and only if its proper part is `R`-algebraic. -/
theorem isSemiringAlgebraic_iff_properPart {R : Type*} [Semiring R] (f : PowerSeries R) :
    IsSemiringAlgebraic f ↔ IsSemiringAlgebraic (properPart f) := by
  simp [properPart_of_isProper (isProper_properPart f)]

private theorem coe_polynomial_eq_sum_range {R : Type*} [Semiring R] (p : Polynomial R) :
    (p : PowerSeries R) = ∑ d ∈ Finset.range (p.natDegree + 1), C (p.coeff d) * X ^ d := by
  ext k; rw [Polynomial.coeff_coe, map_sum]
  by_cases hk : k ≤ p.natDegree
  · rw [Finset.sum_eq_single k]; · simp
    · intro d _ hdk; rw [coeff_C_mul_X_pow]; split_ifs with h <;> [exact (hdk h.symm).elim; rfl]
    · exact fun h ↦ (h (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))).elim
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    exact (Finset.sum_eq_zero fun d hd ↦ by
      rw [Finset.mem_range] at hd; rw [coeff_C_mul_X_pow]; split_ifs <;> [omega; rfl]).symm

/-- Expand the positive-degree terms of `p : Polynomial R` into `AlgMonomial`s with factor list
`fac`. -/
noncomputable def polyMonomials {R : Type*} [Semiring R] {n : ℕ}
    (p : Polynomial R) (fac : List (Fin n × R)) : List (AlgMonomial R n) :=
  (List.range p.natDegree).map fun d ↦ ⟨p.coeff (d + 1), fac, d + 1⟩

private theorem polyMonomials_sum {R : Type*} [Semiring R] {n : ℕ}
    (p : Polynomial R) (hp : p.coeff 0 = 0) (fac : List (Fin n × R)) (S : Fin n → PowerSeries R) :
    ((polyMonomials p fac).map fun m ↦ m.eval S).sum =
      (p : PowerSeries R) * (fac.map fun x ↦ S x.1 * C x.2).prod := by
  have hlist : ∀ d : ℕ, ((List.range d).map fun i ↦ C (p.coeff (i + 1)) * X ^ (i + 1)).sum =
      ∑ i ∈ Finset.range d, C (p.coeff (i + 1)) * X ^ (i + 1) := fun d ↦ by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp
  have hmul : ∀ l : List (PowerSeries R), l.sum * (fac.map fun x ↦ S x.1 * C x.2).prod =
      (l.map fun u ↦ u * (fac.map fun x ↦ S x.1 * C x.2).prod).sum := fun l ↦ by
    induction l with | nil => simp | cons _ _ ih => simp [add_mul, ih]
  rw [show ((polyMonomials p fac).map fun m ↦ m.eval S).sum =
      (∑ d ∈ Finset.range p.natDegree, C (p.coeff (d + 1)) * X ^ (d + 1)) *
        (fac.map fun x ↦ S x.1 * C x.2).prod by
    rw [← hlist, hmul, polyMonomials, List.map_map, List.map_map]
    exact congrArg List.sum (List.map_congr_left fun _ _ ↦ by
      simp [AlgMonomial.eval_def, mul_assoc, PowerSeries.X_pow_mul])]
  congr 1; rw [coe_polynomial_eq_sum_range p, Finset.sum_range_succ', hp, map_zero, zero_mul,
    add_zero]

/-- Build a left-linear proper algebraic equation family from polynomial matrices `M` and `B`. -/
noncomputable def mkLinearProperEquations {R : Type*} [Semiring R] {n : ℕ}
    (M : Fin n → Fin n → Polynomial R) (B : Fin n → Polynomial R) : ProperAlgEquations R n where
  rhs i := ((List.finRange n).flatMap fun j ↦ polyMonomials (M i j) [(j, 1)]) ++
    polyMonomials (B i) []
  proper _ m hm := by
    rcases List.mem_append.mp hm with hm | hm
    · rcases List.mem_flatMap.mp hm with ⟨_, _, hm⟩
      rcases List.mem_map.mp hm with ⟨d, _, rfl⟩
      exact (AlgMonomial.isProperMonomial_iff _).mpr (Or.inl (Nat.succ_pos d))
    · rcases List.mem_map.mp hm with ⟨d, _, rfl⟩
      exact (AlgMonomial.isProperMonomial_iff _).mpr (Or.inl (Nat.succ_pos d))

/-- The equation family `mkLinearProperEquations M B` is left-linear. -/
theorem mkLinearProperEquations_isLinear {R : Type*} [Semiring R] {n : ℕ}
    (M : Fin n → Fin n → Polynomial R) (B : Fin n → Polynomial R) :
    (mkLinearProperEquations M B).IsLinear := fun _ m hm ↦ by
  rcases List.mem_append.mp hm with hm | hm
  · rcases List.mem_flatMap.mp hm with ⟨j, _, hm⟩
    rcases List.mem_map.mp hm with ⟨_, _, rfl⟩
    exact (AlgMonomial.isLinearMonomial_iff _).mpr (Or.inr ⟨j, rfl⟩)
  · rcases List.mem_map.mp hm with ⟨_, _, rfl⟩
    exact (AlgMonomial.isLinearMonomial_iff _).mpr (Or.inl rfl)

/-- Evaluating row `i` of `mkLinearProperEquations M B` computes `∑_j M_{i,j} Y_j + B_i` whenever
`M` and `B` have zero constant coefficients. -/
theorem evalRow_mkLinearProperEquations {R : Type*} [Semiring R] {n : ℕ}
    (M : Fin n → Fin n → Polynomial R) (B : Fin n → Polynomial R)
    (hM : ∀ i j, (M i j).coeff 0 = 0) (hB : ∀ i, (B i).coeff 0 = 0)
    (i : Fin n) (Y : Fin n → PowerSeries R) :
    (mkLinearProperEquations M B).evalRow i Y =
      (∑ j : Fin n, (M i j : PowerSeries R) * Y j) + (B i : PowerSeries R) := by
  have hflat : ∀ (l : List (Fin n)) (g : Fin n → List (AlgMonomial R n)),
      ((l.flatMap g).map fun m ↦ m.eval Y).sum =
        (l.map fun a ↦ ((g a).map fun m ↦ m.eval Y).sum).sum := fun l g ↦ by
    induction l with
    | nil => simp
    | cons _ _ ih => rw [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
        List.sum_cons, ih]
  rw [ProperAlgEquations.evalRow_def, mkLinearProperEquations, List.map_append, List.sum_append,
    hflat]
  congr 1
  · rw [show ((List.finRange n).map fun j ↦
        ((polyMonomials (M i j) [(j, 1)]).map fun m ↦ m.eval Y).sum) =
        (List.finRange n).map fun j ↦ (M i j : PowerSeries R) * Y j from
      List.map_congr_left fun j _ ↦ by rw [polyMonomials_sum (M i j) (hM i j) [(j, 1)] Y]; simp,
      ← List.ofFn_eq_map, Fin.sum_ofFn]
  · simpa using polyMonomials_sum (B i) (hB i) [] Y

/-- Any proper tuple `Y : Fin n → R⟦X⟧` solving a proper polynomial linear equation family has
`R`-rational `0`-th component. -/
theorem isSemiringRational_of_linear_system {R : Type*} [Semiring R] {n : ℕ} [NeZero n]
    (M : Fin n → Fin n → Polynomial R) (B : Fin n → Polynomial R)
    (hM : ∀ i j, (M i j).coeff 0 = 0) (hB : ∀ i, (B i).coeff 0 = 0)
    (Y : Fin n → PowerSeries R) (hYp : ∀ i, IsProper (Y i))
    (hY : ∀ i, Y i = (∑ j : Fin n, (M i j : PowerSeries R) * Y j) + (B i : PowerSeries R)) :
    IsSemiringRational (Y 0) :=
  let E := mkLinearProperEquations M B
  have hrow : ∀ i, Y i = E.evalRow i Y := fun i ↦ by
    rw [evalRow_mkLinearProperEquations M B hM hB i Y, ← hY i]
  ⟨n, inferInstance, E, mkLinearProperEquations_isLinear M B,
    by rw [← congrFun (E.eq_solution_of_isProper hYp hrow) 0, properPart_of_isProper (hYp 0)]⟩

/-- Any proper tuple `Y : V → R⟦X⟧` indexed by a `Fintype` solving a proper polynomial linear
equation family has `R`-rational components. -/
theorem isSemiringRational_of_fintype_linear_system {R V : Type*} [Semiring R] [Fintype V]
    (M : V → V → Polynomial R) (B : V → Polynomial R)
    (hM : ∀ u v, (M u v).coeff 0 = 0) (hB : ∀ u, (B u).coeff 0 = 0)
    (Y : V → PowerSeries R) (hYp : ∀ u, IsProper (Y u))
    (hY : ∀ u, Y u = (∑ v : V, (M u v : PowerSeries R) * Y v) + (B u : PowerSeries R))
    (v₀ : V) : IsSemiringRational (Y v₀) := by
  classical
  let N := Fintype.card V
  have _ : NeZero N := ⟨(Fintype.card_pos_iff.mpr ⟨v₀⟩).ne'⟩
  let eV : V ≃ Fin N := Fintype.equivFin V
  let inv : Fin N ≃ V := (Equiv.swap 0 (eV v₀)).trans eV.symm
  have h0 : inv 0 = v₀ := by dsimp [inv]; rw [Equiv.swap_apply_left, Equiv.symm_apply_apply]
  have hrat := isSemiringRational_of_linear_system (fun i j ↦ M (inv i) (inv j))
    (fun i ↦ B (inv i)) (fun _ _ ↦ hM _ _) (fun _ ↦ hB _) (fun i ↦ Y (inv i))
    (fun _ ↦ hYp _) fun i ↦ by
      rw [hY (inv i)]; congr 1
      exact (Fintype.sum_equiv inv _ (fun v ↦ (M (inv i) v : PowerSeries R) * Y v) fun _ ↦ rfl).symm
  rwa [h0] at hrat

/-- Every `R`-rational formal power series arises from a proper `R[X]`-linear equation family. -/
theorem IsSemiringRational.exists_linear_system {R : Type*} [Semiring R]
    {f : PowerSeries R} (hf : IsSemiringRational f) :
    ∃ (n : ℕ) (_ : NeZero n) (M : Fin n → Fin n → Polynomial R) (B : Fin n → Polynomial R)
      (Y : Fin n → PowerSeries R),
      (∀ i j, (M i j).coeff 0 = 0) ∧ (∀ i, (B i).coeff 0 = 0) ∧ (∀ i, IsProper (Y i)) ∧
      (∀ i, Y i = (∑ j : Fin n, (M i j : PowerSeries R) * Y j) + (B i : PowerSeries R)) ∧
      Y 0 = properPart f := by
  classical
  rcases hf with ⟨n, hn, E, hlin, hsol⟩
  let tp : AlgMonomial R n → Polynomial R := fun m ↦
    Polynomial.C m.prefixCoeff * Polynomial.X ^ m.sDeg
  have hcoeff0 : ∀ (p : AlgMonomial R n → Prop) [DecidablePred p] (i : Fin n),
      (((E.rhs i).map fun m ↦ if p m then tp m else 0).sum).coeff 0 = 0 := by
    intro p _ i
    suffices ∀ l : List (AlgMonomial R n), (∀ m ∈ l, m.IsProperMonomial ∧ m.IsLinearMonomial) →
        ((l.map fun m ↦ if p m then tp m else 0).sum).coeff 0 = 0 from
      this _ fun m hm ↦ ⟨E.proper i m hm, hlin i m hm⟩
    intro l hl; induction l with
    | nil => simp
    | cons m ms ih =>
      simp only [List.map_cons, List.sum_cons, Polynomial.coeff_add,
        ih fun m' hm' ↦ hl m' (by simp [hm']), add_zero]
      split_ifs
      · rcases (AlgMonomial.isProperMonomial_iff m).mp (hl m (by simp)).1 with h | h
        · simp [tp, Polynomial.coeff_X_pow, h.ne]
        · rcases (AlgMonomial.isLinearMonomial_iff m).mp (hl m (by simp)).2 with hf | ⟨_, hf⟩ <;>
            simp [hf] at h
      · simp
  let M : Fin n → Fin n → Polynomial R := fun i j ↦
    ((E.rhs i).map fun m ↦ if m.factors = [(j, 1)] then tp m else 0).sum
  let B : Fin n → Polynomial R := fun i ↦
    ((E.rhs i).map fun m ↦ if m.factors = [] then tp m else 0).sum
  have hY : ∀ i, E.solution i =
      (∑ j : Fin n, (M i j : PowerSeries R) * E.solution j) + (B i : PowerSeries R) := fun i ↦ by
    nth_rw 1 [E.solution_eq_evalRow i, ProperAlgEquations.evalRow_def]
    suffices ∀ l : List (AlgMonomial R n), (∀ m ∈ l, m.IsLinearMonomial) →
        (l.map fun m ↦ m.eval E.solution).sum =
          (∑ j : Fin n,
            (((l.map fun m ↦ if m.factors = [(j, 1)] then tp m else 0).sum :
              Polynomial R) : PowerSeries R) * E.solution j) +
          (((l.map fun m ↦ if m.factors = [] then tp m else 0).sum :
            Polynomial R) : PowerSeries R) from this (E.rhs i) (hlin i)
    intro l hl; induction l with
    | nil => simp
    | cons m ms ih =>
      simp only [List.map_cons, List.sum_cons, ih fun m' hm' ↦ hl m' (by simp [hm']),
        Polynomial.coe_add]
      rcases (AlgMonomial.isLinearMonomial_iff m).mp (hl m (by simp)) with h0 | ⟨j0, hj0⟩
      · simp only [h0, reduceCtorEq, ↓reduceIte, Polynomial.coe_zero, zero_add,
          AlgMonomial.eval_def, List.map_nil, List.prod_nil, mul_one, tp, Polynomial.coe_mul,
          Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_X]
        abel
      · have hne0 : m.factors ≠ [] := by simp [hj0]
        simp only [hne0, ↓reduceIte, Polynomial.coe_zero, zero_add, add_mul, Finset.sum_add_distrib]
        have hsum : ∑ j : Fin n,
            ((if m.factors = [(j, 1)] then tp m else 0 : Polynomial R) : PowerSeries R) *
              E.solution j = C m.prefixCoeff * X ^ m.sDeg * E.solution j0 := by
          rw [Finset.sum_eq_single j0]; · simp [hj0, tp]
          · intro j _ hne; simp [hj0, Ne.symm hne]
          · exact fun h ↦ (h (Finset.mem_univ j0)).elim
        rw [hsum, AlgMonomial.eval_def, hj0]
        simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, map_one]
        rw [mul_assoc, ← PowerSeries.X_pow_mul, ← mul_assoc]; abel
  exact ⟨n, hn, M, B, E.solution, fun i _ ↦ hcoeff0 _ i, fun i ↦ hcoeff0 _ i,
    E.isProper_solution, hY, hsol⟩

end RationalAndAlgebraic

section RationalClosure

/-- Every polynomial coerced to `PowerSeries R` is `R`-rational. -/
theorem isSemiringRational_coe_polynomial {R : Type*} [Semiring R] (p : Polynomial R) :
    IsSemiringRational (p : PowerSeries R) := by
  rw [isSemiringRational_iff_properPart]
  exact isSemiringRational_of_fintype_linear_system (V := Unit) (fun _ _ ↦ 0)
    (fun _ ↦ p.erase 0) (fun _ _ ↦ by simp) (fun _ ↦ by simp)
    (fun _ ↦ properPart (p : PowerSeries R)) (fun _ ↦ isProper_properPart _)
    (fun _ ↦ by
      simp only [Polynomial.coe_zero, zero_mul, Finset.sum_const_zero, zero_add]
      ext (_ | d); · simp
      · rw [coeff_properPart, ite_eq_right (Nat.succ_ne_zero d), Polynomial.coeff_coe,
          Polynomial.coeff_coe]
        simp) ()

/-- The zero power series is `R`-rational. -/
theorem isSemiringRational_zero {R : Type*} [Semiring R] :
    IsSemiringRational (0 : PowerSeries R) := by
  simpa using isSemiringRational_coe_polynomial (0 : Polynomial R)

/-- The multiplicative identity `1` is `R`-rational. -/
theorem isSemiringRational_one {R : Type*} [Semiring R] :
    IsSemiringRational (1 : PowerSeries R) := by
  simpa using isSemiringRational_coe_polynomial (1 : Polynomial R)

/-- Every scalar constant formal power series `C r` is `R`-rational. -/
theorem isSemiringRational_C {R : Type*} [Semiring R] (r : R) :
    IsSemiringRational (C r) := by
  simpa using isSemiringRational_coe_polynomial (Polynomial.C r)

/-- The indeterminate `X` is `R`-rational. -/
theorem isSemiringRational_X {R : Type*} [Semiring R] :
    IsSemiringRational (X : PowerSeries R) := by
  simpa using isSemiringRational_coe_polynomial (Polynomial.X : Polynomial R)

/-- Sum of two `R`-rational power series is `R`-rational. -/
theorem IsSemiringRational.add {R : Type*} [Semiring R] {f g : PowerSeries R}
    (hf : IsSemiringRational f) (hg : IsSemiringRational g) :
    IsSemiringRational (f + g) := by
  rcases hf.exists_linear_system with ⟨n₁, _, M₁, B₁, Y₁, hM₁, hB₁, hYp₁, hY₁, h0₁⟩
  rcases hg.exists_linear_system with ⟨n₂, _, M₂, B₂, Y₂, hM₂, hB₂, hYp₂, hY₂, h0₂⟩
  rw [isSemiringRational_iff_properPart]
  let V := Unit ⊕ Fin n₁ ⊕ Fin n₂
  let M : V → V → Polynomial R := fun u v ↦ match u, v with
    | .inl _, .inr (.inl j) => M₁ 0 j | .inl _, .inr (.inr j) => M₂ 0 j
    | .inr (.inl i), .inr (.inl j) => M₁ i j | .inr (.inr i), .inr (.inr j) => M₂ i j
    | _, _ => 0
  let B : V → Polynomial R := Sum.elim (fun _ ↦ B₁ 0 + B₂ 0) (Sum.elim B₁ B₂)
  let Y : V → PowerSeries R := Sum.elim (fun _ ↦ properPart (f + g)) (Sum.elim Y₁ Y₂)
  exact isSemiringRational_of_fintype_linear_system M B
    (by rintro (_ | _ | _) (_ | _ | _) <;> simp [M, hM₁, hM₂])
    (by rintro (_ | _ | _) <;> simp [B, hB₁, hB₂]) Y
    (fun | .inl _ => isProper_properPart _ | .inr (.inl i) => hYp₁ i | .inr (.inr i) => hYp₂ i)
    (fun
      | .inl _ => by
        rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique]
        dsimp only [Y, B, M, Sum.elim_inl, Sum.elim_inr]
        rw [Polynomial.coe_zero, zero_mul, zero_add, Polynomial.coe_add, properPart_add, ← h0₁,
          ← h0₂, hY₁ 0, hY₂ 0]; abel
      | .inr (.inl i) => by
        rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique]
        dsimp only [Y, B, M, Sum.elim_inl, Sum.elim_inr]; simp [hY₁ i]
      | .inr (.inr i) => by
        rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique]
        dsimp only [Y, B, M, Sum.elim_inl, Sum.elim_inr]; simp [hY₂ i]) (.inl ())

/-- Left scalar multiple of an `R`-rational power series by `C a` is `R`-rational. -/
theorem IsSemiringRational.C_mul {R : Type*} [Semiring R] (a : R) {f : PowerSeries R}
    (hf : IsSemiringRational f) : IsSemiringRational (C a * f) := by
  rcases hf.exists_linear_system with ⟨n, _, M₁, B₁, Y₁, hM₁, hB₁, hYp₁, hY₁, h0₁⟩
  rw [isSemiringRational_iff_properPart]
  have hpart : properPart (C a * f) = C a * properPart f := by
    ext (_ | d); · simp [(IsProper.mul_right (C a) (isProper_properPart f)).coeff_zero]
    · have hc : C a * f = C (a * constantCoeff f) + C a * properPart f := by
        rw [map_mul, ← mul_add, C_constantCoeff_add_properPart]
      simp [hc]
  rw [hpart, ← h0₁]
  let V := Unit ⊕ Fin n
  let M : V → V → Polynomial R := fun u v ↦ match u, v with
    | .inl _, .inr j => Polynomial.C a * M₁ 0 j | .inr i, .inr j => M₁ i j | _, _ => 0
  let B : V → Polynomial R := Sum.elim (fun _ ↦ Polynomial.C a * B₁ 0) B₁
  let Y : V → PowerSeries R := Sum.elim (fun _ ↦ C a * Y₁ 0) Y₁
  exact isSemiringRational_of_fintype_linear_system M B
    (by rintro (_ | _) (_ | _) <;> simp [M, Polynomial.mul_coeff_zero, hM₁])
    (by rintro (_ | _) <;> simp [B, Polynomial.mul_coeff_zero, hB₁]) Y
    (fun | .inl _ => (hYp₁ 0).mul_right (C a) | .inr i => hYp₁ i)
    (fun
      | .inl _ => by
        rw [Fintype.sum_sum_type, Fintype.sum_unique]
        dsimp only [Y, B, M, Sum.elim_inl, Sum.elim_inr]
        rw [Polynomial.coe_zero, zero_mul, zero_add, Polynomial.coe_mul, Polynomial.coe_C,
          hY₁ 0, mul_add, Finset.mul_sum]
        congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by
          rw [Polynomial.coe_mul, Polynomial.coe_C, mul_assoc]
      | .inr i => by
        rw [Fintype.sum_sum_type, Fintype.sum_unique]
        dsimp only [Y, B, M, Sum.elim_inl, Sum.elim_inr]; simp [hY₁ i]) (.inl ())

/-- Product of two `R`-rational power series is `R`-rational. -/
theorem IsSemiringRational.mul {R : Type*} [Semiring R] {f g : PowerSeries R}
    (hf : IsSemiringRational f) (hg : IsSemiringRational g) :
    IsSemiringRational (f * g) := by
  rw [show f * g = C (constantCoeff f) * g + properPart f * g by
    rw [← add_mul, C_constantCoeff_add_properPart]]
  refine (hg.C_mul (constantCoeff f)).add ?_
  rcases hf.exists_linear_system with ⟨n₁, _, M₁, B₁, Y₁, hM₁, hB₁, hYp₁, hY₁, h0₁⟩
  rcases hg.exists_linear_system with ⟨n₂, _, M₂, B₂, Y₂, hM₂, hB₂, hYp₂, hY₂, h0₂⟩
  let V := Fin n₁ ⊕ Fin n₂
  let M : V → V → Polynomial R := fun u v ↦ match u, v with
    | .inl i, .inl j => M₁ i j
    | .inl i, .inr l => B₁ i * M₂ 0 l
    | .inr l, .inr m => M₂ l m
    | .inr _, .inl _ => 0
  let B : V → Polynomial R := Sum.elim
    (fun i ↦ B₁ i * Polynomial.C (constantCoeff g) + B₁ i * B₂ 0) B₂
  let Z : V → PowerSeries R := Sum.elim (fun i ↦ Y₁ i * g) Y₂
  simpa [Z, h0₁] using isSemiringRational_of_fintype_linear_system M B
    (by rintro (i | l) (j | m) <;> simp [M, Polynomial.mul_coeff_zero, hM₁, hB₁, hM₂])
    (by rintro (i | l) <;> simp [B, Polynomial.mul_coeff_zero, hB₁, hB₂]) Z
    (fun | .inl i => (hYp₁ i).mul_left g | .inr l => hYp₂ l)
    (fun
      | .inl i => by
        rw [Fintype.sum_sum_type]; dsimp only [Z, B, M, Sum.elim_inl, Sum.elim_inr]
        have hg_eq : g = C (constantCoeff g) + (∑ l : Fin n₂, (M₂ 0 l : PowerSeries R) * Y₂ l +
            (B₂ 0 : PowerSeries R)) := by
          nth_rw 1 [← C_constantCoeff_add_properPart g, ← h0₂, hY₂ 0]
        nth_rw 1 [hY₁ i]; rw [add_mul, Finset.sum_mul]; nth_rw 2 [hg_eq]
        simp only [Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_C, mul_add,
          Finset.mul_sum, mul_assoc]; abel
      | .inr l => by
        rw [Fintype.sum_sum_type]; dsimp only [Z, B, M, Sum.elim_inl, Sum.elim_inr]
        simp [hY₂ l]) (.inl 0)

/-- Multiplying an `R`-rational power series by `X ^ k` preserves `R`-rationality. -/
theorem IsSemiringRational.mul_X_pow {R : Type*} [Semiring R] {f : PowerSeries R}
    (hf : IsSemiringRational f) (k : ℕ) : IsSemiringRational (f * X ^ k) := by
  simpa using hf.mul (isSemiringRational_coe_polynomial (Polynomial.X ^ k : Polynomial R))

/-- Quasi-inversion of a proper `R`-rational power series is `R`-rational. -/
theorem IsSemiringRational.quasiInv {R : Type*} [Semiring R] {f : PowerSeries R}
    (hf : IsSemiringRational f) (hfprop : IsProper f) :
    IsSemiringRational (PowerSeries.quasiInv f) := by
  rcases hf.exists_linear_system with ⟨n, _, M₁, B₁, Y₁, hM₁, hB₁, hYp₁, hY₁, h0₁⟩
  rw [isSemiringRational_iff_properPart]
  have hf_eq : Y₁ 0 = f := by rw [h0₁, properPart_of_isProper hfprop]
  let q := PowerSeries.quasiInv f
  let Y : Fin n → PowerSeries R := fun i ↦ Y₁ i * q
  have hq : q = 1 + Y 0 := by
    dsimp only [q, Y]; rw [hf_eq]; exact (quasiInv_eq_one_add_mul_self hfprop).symm
  have hpart : properPart q = Y 0 := by
    ext (_ | d); · rw [coeff_properPart, ite_eq_left rfl, ((hYp₁ 0).mul_left q).coeff_zero]
    · simpa using congrArg (coeff (d + 1)) hq
  rw [hpart]
  let M : Fin n → Fin n → Polynomial R := fun i j ↦ M₁ i j + (if j = 0 then B₁ i else 0)
  exact isSemiringRational_of_linear_system M B₁
    (fun i j ↦ by dsimp only [M]; split_ifs <;> simp [hM₁, hB₁]) hB₁ Y
    (fun i ↦ (hYp₁ i).mul_left q) fun i ↦ by
      dsimp only [Y, M]; rw [hY₁ i, add_mul, Finset.sum_mul]; nth_rw 2 [hq]; rw [mul_add, mul_one]
      simp only [Polynomial.coe_add, add_mul, Finset.sum_add_distrib, mul_assoc]
      have h0 : ∑ j : Fin n, ((if j = 0 then B₁ i else 0 : Polynomial R) : PowerSeries R) *
          (Y₁ j * q) = (B₁ i : PowerSeries R) * (Y₁ 0 * q) := by
        rw [Finset.sum_eq_single 0]; · simp
        · intro j _ hne; simp [hne]
        · exact fun h ↦ (h (Finset.mem_univ 0)).elim
      rw [h0]; abel

/-- The subsemiring of `R`-rational formal power series over `R`. -/
def rationalSubsemiring (R : Type*) [Semiring R] : Subsemiring (PowerSeries R) where
  carrier := {f | IsSemiringRational f}
  zero_mem' := isSemiringRational_zero
  one_mem' := isSemiringRational_one
  add_mem' hf hg := hf.add hg
  mul_mem' hf hg := hf.mul hg

theorem rationalSubsemiring_def (R : Type*) [Semiring R] :
    (rationalSubsemiring R : Set (PowerSeries R)) = {f | IsSemiringRational f} := rfl

@[simp, grind =]
theorem mem_rationalSubsemiring_iff {R : Type*} [Semiring R] (f : PowerSeries R) :
    f ∈ rationalSubsemiring R ↔ IsSemiringRational f := Iff.rfl

/-- Elimination of proper linear equations inside any subsemiring of `R⟦X⟧` closed under
quasi-inversion of proper series. -/
theorem mem_subsemiring_of_proper_linear_eqs {R : Type*} [Semiring R]
    (S : Subsemiring (PowerSeries R))
    (hq : ∀ f ∈ S, IsProper f → PowerSeries.quasiInv f ∈ S) :
    ∀ (n : ℕ) (A : Fin n → Fin n → PowerSeries R) (B : Fin n → PowerSeries R),
      (∀ i j, A i j ∈ S) → (∀ i j, IsProper (A i j)) → (∀ i, B i ∈ S) →
      ∀ (Y : Fin n → PowerSeries R),
      (∀ i, Y i = (∑ j : Fin n, A i j * Y j) + B i) → ∀ i, Y i ∈ S := by
  intro n; induction n with
  | zero => intro _ _ _ _ _ _ _ i; exact Fin.elim0 i
  | succ n ih =>
    intro A B hAS hAprop hBS Y hYeq
    have hY0 : Y 0 = PowerSeries.quasiInv (A 0 0) *
        ((∑ j : Fin n, A 0 j.succ * Y j.succ) + B 0) :=
      eq_quasiInv_mul_of_eq_mul_add (hAprop 0 0)
        (by have h0 := hYeq 0; rwa [Fin.sum_univ_succ, add_assoc] at h0)
    have hq00 : PowerSeries.quasiInv (A 0 0) ∈ S := hq _ (hAS 0 0) (hAprop 0 0)
    let A' : Fin n → Fin n → PowerSeries R := fun i j ↦
      A i.succ j.succ + A i.succ 0 * PowerSeries.quasiInv (A 0 0) * A 0 j.succ
    let B' : Fin n → PowerSeries R := fun i ↦
      A i.succ 0 * PowerSeries.quasiInv (A 0 0) * B 0 + B i.succ
    have hsucc : ∀ i : Fin n, Y i.succ ∈ S := ih A' B'
      (fun _ _ ↦ S.add_mem (hAS _ _) (S.mul_mem (S.mul_mem (hAS _ _) hq00) (hAS _ _)))
      (fun _ _ ↦ (hAprop _ _).add (((hAprop _ _).mul_left _).mul_left _))
      (fun _ ↦ S.add_mem (S.mul_mem (S.mul_mem (hAS _ _) hq00) (hBS 0)) (hBS _))
      (fun i ↦ Y i.succ) fun i ↦ by
        rw [hYeq i.succ, Fin.sum_univ_succ, hY0]
        simp only [A', B', add_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
        abel
    intro i; cases i using Fin.cases with
    | zero =>
      rw [hY0]
      exact S.mul_mem hq00 (S.add_mem (S.sum_mem fun j _ ↦ S.mul_mem (hAS _ _) (hsucc j)) (hBS 0))
    | succ j => exact hsucc j

/-- **Salomaa–Soittola characterization**: `rationalSubsemiring R` is the smallest subsemiring of
`PowerSeries R` containing `Polynomial R` and closed under `quasiInv` of proper series. -/
theorem rationalSubsemiring_le_of_quasiInv_closed {R : Type*} [Semiring R]
    (S : Subsemiring (PowerSeries R)) (hpoly : ∀ p : Polynomial R, (p : PowerSeries R) ∈ S)
    (hq : ∀ f ∈ S, IsProper f → PowerSeries.quasiInv f ∈ S) :
    rationalSubsemiring R ≤ S := by
  intro f hf; rw [mem_rationalSubsemiring_iff] at hf
  rcases hf.exists_linear_system with ⟨n, _, M, B, Y, hM0, _, _, hYeq, h0⟩
  have hY0 : properPart f ∈ S := by
    rw [← h0]
    exact mem_subsemiring_of_proper_linear_eqs S hq n (fun i j ↦ (M i j : PowerSeries R))
      (fun i ↦ (B i : PowerSeries R)) (fun i j ↦ hpoly (M i j))
      (fun i j ↦ by rw [isProper_iff_coeff_zero, Polynomial.coeff_coe, hM0 i j])
      (fun i ↦ hpoly (B i)) Y hYeq 0
  rw [← C_constantCoeff_add_properPart f]
  exact S.add_mem (by simpa using hpoly (Polynomial.C (constantCoeff f))) hY0

/-- A formal power series is `R`-rational if and only if it belongs to every subsemiring of `R⟦X⟧`
containing `R[X]` and closed under `quasiInv` of proper series. -/
theorem isSemiringRational_iff_mem_closed_subsemiring {R : Type*} [Semiring R]
    (f : PowerSeries R) :
    IsSemiringRational f ↔
      ∀ S : Subsemiring (PowerSeries R),
        (∀ p : Polynomial R, (p : PowerSeries R) ∈ S) →
        (∀ g ∈ S, IsProper g → PowerSeries.quasiInv g ∈ S) → f ∈ S :=
  ⟨fun hf S hp hq ↦ rationalSubsemiring_le_of_quasiInv_closed S hp hq
     ((mem_rationalSubsemiring_iff f).mpr hf),
   fun h ↦ (mem_rationalSubsemiring_iff f).mp (h (rationalSubsemiring R)
     isSemiringRational_coe_polynomial fun _ hg hgp ↦ hg.quasiInv hgp)⟩

end RationalClosure

section Witnesses

example : IsProper (X : PowerSeries ℤ) := isProper_X

example : ¬ IsProper (1 : PowerSeries ℤ) := by simp [isProper_iff]

example : IsSemiringRational (quasiInv (X : PowerSeries ℤ)) :=
  isSemiringRational_X.quasiInv isProper_X

example : IsSemiringAlgebraic (X : PowerSeries ℤ) :=
  isSemiringRational_X.isSemiringAlgebraic

end Witnesses

end PowerSeries
