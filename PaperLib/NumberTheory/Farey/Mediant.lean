module

public import PaperLib.NumberTheory.Farey.DyadicSubdivision
public import PaperLib.NumberTheory.Modular.FordCircle

/-!
# Rational Mediants, Unimodular Adjacency, and Denominator Minimality

This module develops the arithmetic and geometric theory of Farey adjacency and rational mediants on
reduced rational numbers $\mathbb{Q}$, bridging the canonical reduced-pair formalism of
`PaperLib.NumberTheory.Farey.DyadicSubdivision` (and `PaperLib.NumberTheory.Sieve.Basic`) with
positive-bottom-row matrices in $\mathrm{SL}_2(\mathbb{Z})$, Euclidean Ford circle tangency from
`PaperLib.NumberTheory.Modular.FordCircle`, and Cauchy--Haros denominator minimality:

- **Reduced-fraction reconstruction and injectivity**: `Rat.reducedPair_injective`,
  `Rat.num_div_eq_of_isCoprime`, and `Rat.den_div_eq_of_isCoprime` complement `Rat.reducedPair`
  from `PaperLib.NumberTheory.Farey.DyadicSubdivision`.
- **Rational Farey adjacency and symmetries**: `Rat.AreFareyNeighbors p q` characterizes unimodular
  determinant $q.\mathrm{num} \cdot p.\mathrm{den} - p.\mathrm{num} \cdot q.\mathrm{den} = 1$,
  proving strict ordering $p < q$, exact gap $q - p = 1 / (p.\mathrm{den} \cdot q.\mathrm{den})$,
  invariance under integer shifts, negation, reflection $x \mapsto 1 - x$, and positive inversion,
  together with concrete positive and negative witnesses.
- **Rational mediants and three-term neighbor identity**: `Rat.mediant p q` forms
  $(p.\mathrm{num} + q.\mathrm{num}) / (p.\mathrm{den} + q.\mathrm{den})$, establishing strict
  interleaving $p < \mathrm{mediant}(p, q) < q$ for $p < q$, coprimality and exact numerator and
  denominator formulas for Farey neighbors, sub-interval neighbor preservation, and the three-term
  identity showing that any $r$ with `AreFareyNeighbors p r` and `AreFareyNeighbors r q` satisfies
  $r = \mathrm{mediant}(p, q)$.
- **$\mathrm{SL}_2(\mathbb{Z})$ bijection and Ford circle tangency bridge**:
  `Rat.areFareyNeighborsEquivPosSL2Z` establishes the explicit equivalence between Farey neighbor
  pairs in $\mathbb{Q} \times \mathbb{Q}$ and matrices $\gamma \in \mathrm{SL}_2(\mathbb{Z})$ with
  $\gamma_{1, 0} > 0$ and $\gamma_{1, 1} > 0$, while `Rat.nonempty_sphere_fordCenter_inter_iff`
  characterizes tangency of distinct Euclidean Ford circles via unordered Farey adjacency.
- **Cauchy--Haros mediant denominator minimality**: unimodular barycentric expansion of any
  $r \in \mathbb{Q}$ relative to a Farey neighbor pair $(p, q)$, positivity of the barycentric
  integer coordinates for $p < r < q$, the sharp lower bound $p.\mathrm{den} + q.\mathrm{den} \le
  r.\mathrm{den}$, and uniqueness $r.\mathrm{den} = p.\mathrm{den} + q.\mathrm{den} \iff r =
  \mathrm{mediant}(p, q)$.

## Main declarations

- `Rat.reducedPair_injective`, `Rat.num_div_eq_of_isCoprime`, `Rat.den_div_eq_of_isCoprime`:
  injectivity of `Rat.reducedPair` and reduced-quotient numerator/denominator recovery.
- `Rat.AreFareyNeighbors`, `Rat.areFareyNeighbors_iff_int`, `Rat.AreFareyNeighbors.lt`,
  `Rat.AreFareyNeighbors.sub_eq`, `Rat.areFareyNeighbors_add_intCast_iff`,
  `Rat.areFareyNeighbors_neg_iff`, `Rat.areFareyNeighbors_one_sub_iff`,
  `Rat.AreFareyNeighbors.inv`: rational Farey adjacency, interval width, and modular symmetries.
- `Rat.mediant`, `Rat.lt_mediant`, `Rat.mediant_lt`, `Rat.AreFareyNeighbors.num_mediant`,
  `Rat.AreFareyNeighbors.den_mediant`, `Rat.AreFareyNeighbors.left_mediant`,
  `Rat.AreFareyNeighbors.mediant_right`, `Rat.AreFareyNeighbors.eq_mediant_of_right`,
  `Rat.AreFareyNeighbors.exists_pos_mul_of_right`: rational mediant, reducedness for Farey
  neighbors, and three-term Farey neighbor identity.
- `Rat.AreFareyNeighbors.toSL2Z`, `Rat.areFareyNeighbors_of_sl2z`,
  `Rat.areFareyNeighborsEquivPosSL2Z`, `Rat.nonempty_sphere_fordCenter_inter_iff`: bijection with
  positive-bottom-row $\mathrm{SL}_2(\mathbb{Z})$ matrices and Ford circle tangency equivalence.
- `Rat.AreFareyNeighbors.num_eq_barycentric`, `Rat.AreFareyNeighbors.den_eq_barycentric`,
  `Rat.between_iff_pos_barycentric`, `Rat.AreFareyNeighbors.add_den_le_of_between`,
  `Rat.AreFareyNeighbors.den_eq_add_den_iff_eq_mediant`: Cauchy--Haros denominator minimality and
  mediant uniqueness on Farey intervals.

## References

* Boris Springborn, *The worst approximable rational numbers*, arXiv:2209.15542 (2022) (source
  licensed under CC BY 4.0).
-/

public section

namespace Rat

/-! ### Reduced-Fraction Reconstruction and Injectivity -/

/-- `Rat.reducedPair` is injective on `ℚ`. -/
lemma reducedPair_injective : Function.Injective reducedPair := by
  intro p q h
  rw [← pairToRat_reducedPair p, ← pairToRat_reducedPair q, h]

/-- If `a, b : ℤ` satisfy `0 < b` and `IsCoprime a b`, then the reduced numerator of `(a : ℚ) / b`
is `a`. -/
lemma num_div_eq_of_isCoprime {a b : ℤ} (hb : 0 < b) (h : IsCoprime a b) :
    ((a : ℚ) / (b : ℚ)).num = a := by
  have hcop : Nat.Coprime a.natAbs b.natAbs := by
    rw [Nat.coprime_iff_gcd_eq_one, ← Int.gcd_def]
    exact Int.isCoprime_iff_gcd_eq_one.mp h
  exact Rat.num_div_eq_of_coprime hb hcop

/-- If `a, b : ℤ` satisfy `0 < b` and `IsCoprime a b`, then the reduced denominator of
`(a : ℚ) / b` (cast to `ℤ`) is `b`. -/
lemma den_div_eq_of_isCoprime {a b : ℤ} (hb : 0 < b) (h : IsCoprime a b) :
    (((a : ℚ) / (b : ℚ)).den : ℤ) = b := by
  have hcop : Nat.Coprime a.natAbs b.natAbs := by
    rw [Nat.coprime_iff_gcd_eq_one, ← Int.gcd_def]
    exact Int.isCoprime_iff_gcd_eq_one.mp h
  exact Rat.den_div_eq_of_coprime hb hcop

private lemma num_add_intCast (p : ℚ) (k : ℤ) :
    (p + k).num = p.num + k * (p.den : ℤ) := by
  have hden_pos : (0 : ℤ) < p.den := Int.natCast_pos.mpr p.den_pos
  have hcop : IsCoprime (p.num + k * (p.den : ℤ)) (p.den : ℤ) := by
    rcases p.isCoprime_num_den with ⟨u, v, huv⟩
    exact ⟨u, v - u * k, by linear_combination huv⟩
  have heq : p + k = ((p.num + k * (p.den : ℤ) : ℤ) : ℚ) / ((p.den : ℤ) : ℚ) := by
    conv_lhs => rw [← p.num_div_den]
    rw [div_add' _ _ _ (Nat.cast_ne_zero.mpr p.den_pos.ne')]
    push_cast
    ring
  rw [heq]
  exact num_div_eq_of_isCoprime hden_pos hcop

private lemma num_inv_of_pos {r : ℚ} (hr : 0 < r) : r⁻¹.num = (r.den : ℤ) := by
  have hnum : 0 < r.num := Rat.num_pos.mpr hr
  rw [Rat.num_inv, Int.sign_eq_one_of_pos hnum, one_mul]

private lemma den_inv_of_pos {r : ℚ} (hr : 0 < r) : (r⁻¹.den : ℤ) = r.num := by
  have hnum : 0 < r.num := Rat.num_pos.mpr hr
  simp only [Rat.den_inv, hnum.ne', ↓reduceIte, Int.natAbs_of_nonneg hnum.le]

/-! ### Rational Farey Adjacency and Modular Symmetries -/

/-- Two rational numbers `p, q : ℚ` are (ordered) Farey neighbors if their reduced integer
representations satisfy the unimodular determinant identity
`q.num * (p.den : ℤ) - p.num * (q.den : ℤ) = 1`. -/
def AreFareyNeighbors (p q : ℚ) : Prop :=
  q.num * (p.den : ℤ) - p.num * (q.den : ℤ) = 1

/-- Definitional characterization of `Rat.AreFareyNeighbors`. -/
lemma areFareyNeighbors_def (p q : ℚ) :
    AreFareyNeighbors p q ↔ q.num * (p.den : ℤ) - p.num * (q.den : ℤ) = 1 :=
  Iff.rfl

/-- Unfolding characterization of `Rat.AreFareyNeighbors`. -/
@[simp, grind =]
lemma areFareyNeighbors_iff {p q : ℚ} :
    AreFareyNeighbors p q ↔ q.num * (p.den : ℤ) - p.num * (q.den : ℤ) = 1 :=
  Iff.rfl

/-- Equivalence between `Rat.AreFareyNeighbors p q` and `Int.AreFareyNeighbors` applied to
`p.reducedPair` and `q.reducedPair`. -/
lemma areFareyNeighbors_iff_int {p q : ℚ} :
    AreFareyNeighbors p q ↔ Int.AreFareyNeighbors p.reducedPair q.reducedPair := by
  simp only [areFareyNeighbors_iff, Int.areFareyNeighbors_iff, reducedPair_fst, reducedPair_snd]

/-- Decidability instance for `Rat.AreFareyNeighbors`. -/
instance instDecidableAreFareyNeighbors (p q : ℚ) : Decidable (AreFareyNeighbors p q) :=
  inferInstanceAs (Decidable (q.num * (p.den : ℤ) - p.num * (q.den : ℤ) = 1))

/-- Irreflexivity of `Rat.AreFareyNeighbors`: no rational number is a Farey neighbor of itself. -/
lemma not_areFareyNeighbors_self (p : ℚ) : ¬ AreFareyNeighbors p p := by
  rw [areFareyNeighbors_iff_int]
  exact Int.not_areFareyNeighbors_self p.reducedPair

/-- Asymmetry of `Rat.AreFareyNeighbors`: if `p` and `q` are Farey neighbors, then `q` and `p` are
not Farey neighbors. -/
lemma AreFareyNeighbors.not_symm {p q : ℚ} (h : AreFareyNeighbors p q) :
    ¬ AreFareyNeighbors q p := by
  rw [areFareyNeighbors_iff_int] at h ⊢
  exact h.not_symm

/-- Distinctness of Farey neighbors: if `AreFareyNeighbors p q`, then `p ≠ q`. -/
lemma AreFareyNeighbors.ne {p q : ℚ} (h : AreFareyNeighbors p q) : p ≠ q := by
  rintro rfl
  exact not_areFareyNeighbors_self p h

/-- Strict ordering of Farey neighbors: if `AreFareyNeighbors p q`, then `p < q`. -/
lemma AreFareyNeighbors.lt {p q : ℚ} (h : AreFareyNeighbors p q) : p < q := by
  rw [Rat.lt_iff]
  rw [areFareyNeighbors_iff] at h
  omega

/-- Exact Farey interval-width identity in `ℚ`: if `AreFareyNeighbors p q`, then
`q - p = 1 / (p.den * q.den)`. -/
lemma AreFareyNeighbors.sub_eq {p q : ℚ} (h : AreFareyNeighbors p q) :
    q - p = 1 / ((p.den : ℚ) * (q.den : ℚ)) := by
  have hint : Int.AreFareyNeighbors p.reducedPair q.reducedPair := areFareyNeighbors_iff_int.mp h
  have hsub := hint.div_sub_div_eq (K := ℚ) p.reducedPair_snd_pos q.reducedPair_snd_pos
  have hp : (p.reducedPair.1 : ℚ) / (p.reducedPair.2 : ℚ) = p := by
    simpa only [Int.pairToRat_def] using pairToRat_reducedPair p
  have hq : (q.reducedPair.1 : ℚ) / (q.reducedPair.2 : ℚ) = q := by
    simpa only [Int.pairToRat_def] using pairToRat_reducedPair q
  rwa [hp, hq, reducedPair_snd, reducedPair_snd, Int.cast_natCast, Int.cast_natCast] at hsub

/-- Exact Farey interval-width identity in `ℝ`: if `AreFareyNeighbors p q`, then
`(q : ℝ) - (p : ℝ) = 1 / (p.den * q.den)`. -/
lemma AreFareyNeighbors.cast_sub_eq {p q : ℚ} (h : AreFareyNeighbors p q) :
    (q : ℝ) - (p : ℝ) = 1 / ((p.den : ℝ) * (q.den : ℝ)) := by
  rw [← Rat.cast_sub, h.sub_eq]
  push_cast
  rfl

/-- Translation by any integer `k : ℤ` preserves `Rat.AreFareyNeighbors`. -/
lemma areFareyNeighbors_add_intCast_iff (p q : ℚ) (k : ℤ) :
    AreFareyNeighbors (p + k) (q + k) ↔ AreFareyNeighbors p q := by
  simp only [areFareyNeighbors_iff, num_add_intCast, Rat.add_intCast_den]
  constructor <;> intro h <;> linear_combination h

/-- Negation reverses the order and preserves `Rat.AreFareyNeighbors`. -/
lemma areFareyNeighbors_neg_iff (p q : ℚ) :
    AreFareyNeighbors (-q) (-p) ↔ AreFareyNeighbors p q := by
  simp only [areFareyNeighbors_iff, Rat.neg_num, Rat.neg_den]
  constructor <;> intro h <;> linear_combination h

/-- Reflection `x ↦ 1 - x` reverses the order and preserves `Rat.AreFareyNeighbors`. -/
lemma areFareyNeighbors_one_sub_iff (p q : ℚ) :
    AreFareyNeighbors (1 - q) (1 - p) ↔ AreFareyNeighbors p q := by
  have hq : (1 : ℚ) - q = -q + (1 : ℤ) := by push_cast; ring
  have hp : (1 : ℚ) - p = -p + (1 : ℤ) := by push_cast; ring
  rw [hq, hp, areFareyNeighbors_add_intCast_iff, areFareyNeighbors_neg_iff]

/-- Positive multiplicative inversion reverses the order and preserves `Rat.AreFareyNeighbors`
whenever `0 < p`. -/
lemma AreFareyNeighbors.inv {p q : ℚ} (hp : 0 < p) (h : AreFareyNeighbors p q) :
    AreFareyNeighbors q⁻¹ p⁻¹ := by
  have hq : 0 < q := hp.trans h.lt
  rw [areFareyNeighbors_iff, num_inv_of_pos hp, den_inv_of_pos hq,
    num_inv_of_pos hq, den_inv_of_pos hp]
  rw [areFareyNeighbors_iff] at h
  linear_combination h

/-- Concrete positive witness: `0` and `1` are Farey neighbors. -/
lemma areFareyNeighbors_zero_one : AreFareyNeighbors 0 1 := by
  rw [areFareyNeighbors_iff]
  norm_num

/-- Concrete positive witness with distinct denominators `> 1`: `1 / 3` and `1 / 2` are Farey
neighbors. -/
lemma areFareyNeighbors_one_third_one_half : AreFareyNeighbors (1 / 3) (1 / 2) := by
  rw [areFareyNeighbors_iff]
  norm_num

/-- Non-vacuity satisfiability witness for `Rat.AreFareyNeighbors`. -/
lemma exists_areFareyNeighbors : ∃ p q : ℚ, AreFareyNeighbors p q :=
  ⟨1 / 3, 1 / 2, areFareyNeighbors_one_third_one_half⟩

/-- Concrete negative witness from orientation reversal: `1 / 2` and `1 / 3` are not ordered Farey
neighbors. -/
lemma not_areFareyNeighbors_one_half_one_third : ¬ AreFareyNeighbors (1 / 2) (1 / 3) :=
  areFareyNeighbors_one_third_one_half.not_symm

/-- Concrete negative witness with `p < q`: `0` and `2` are not Farey neighbors. -/
lemma not_areFareyNeighbors_zero_two : ¬ AreFareyNeighbors 0 2 := by
  rw [areFareyNeighbors_iff]
  norm_num

/-- Non-tautology witness for `Rat.AreFareyNeighbors`. -/
lemma exists_not_areFareyNeighbors : ∃ p q : ℚ, ¬ AreFareyNeighbors p q :=
  ⟨0, 2, not_areFareyNeighbors_zero_two⟩

/-! ### Rational Mediant and the Three-Term Farey Neighbor Identity -/

/-- The Farey mediant `(p.num + q.num) / (p.den + q.den)` of two rational numbers `p, q : ℚ`,
computed from their canonical reduced numerators and denominators. -/
def mediant (p q : ℚ) : ℚ :=
  ((p.num + q.num : ℤ) : ℚ) / ((p.den + q.den : ℕ) : ℚ)

/-- Explicit quotient formula for `Rat.mediant`. -/
lemma mediant_def (p q : ℚ) :
    mediant p q = ((p.num + q.num : ℤ) : ℚ) / ((p.den + q.den : ℕ) : ℚ) := by
  rfl

/-- Commutativity of `Rat.mediant`. -/
lemma mediant_comm (p q : ℚ) : mediant p q = mediant q p := by
  simp only [mediant_def, add_comm]

/-- Idempotence of `Rat.mediant`: the mediant of `p` with itself equals `p`. -/
@[simp, grind =]
lemma mediant_self (p : ℚ) : mediant p p = p := by
  rw [mediant_def]
  have h2 : (2 : ℚ) ≠ 0 := two_ne_zero
  calc
    ((p.num + p.num : ℤ) : ℚ) / ((p.den + p.den : ℕ) : ℚ)
      = (2 * (p.num : ℚ)) / (2 * (p.den : ℚ)) := by push_cast; ring
    _ = (p.num : ℚ) / (p.den : ℚ) := mul_div_mul_left _ _ h2
    _ = p := p.num_div_den

/-- For arbitrary rationals `p, q : ℚ`, the reduced denominator of `mediant p q` is at most
`p.den + q.den`. -/
lemma den_mediant_le (p q : ℚ) : (mediant p q).den ≤ p.den + q.den := by
  have hD_pos : 0 < p.den + q.den := add_pos p.den_pos q.den_pos
  have hD_ne : ((p.den + q.den : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
  have hm_ne : ((mediant p q).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (mediant p q).den_pos.ne'
  have hmulQ : ((mediant p q).num : ℚ) * ((p.den + q.den : ℕ) : ℚ) =
      ((p.num + q.num : ℤ) : ℚ) * ((mediant p q).den : ℚ) := by
    exact (div_eq_div_iff hm_ne hD_ne).mp ((mediant p q).num_div_den.trans (mediant_def p q))
  have hmulZ : (mediant p q).num * ((p.den + q.den : ℕ) : ℤ) =
      (p.num + q.num) * ((mediant p q).den : ℤ) := by
    exact_mod_cast hmulQ
  have hdvdZ : ((mediant p q).den : ℤ) ∣ ((p.den + q.den : ℕ) : ℤ) :=
    (mediant p q).isCoprime_num_den.symm.dvd_of_dvd_mul_left
      ⟨p.num + q.num, by linear_combination hmulZ⟩
  exact Nat.le_of_dvd hD_pos (Int.ofNat_dvd.mp hdvdZ)

/-- Strict lower mediant inequality on `ℚ`: if `p < q`, then `p < mediant p q`. -/
lemma lt_mediant {p q : ℚ} (h : p < q) : p < mediant p q := by
  have hp : (0 : ℚ) < p.den := Nat.cast_pos.mpr p.den_pos
  have hq : (0 : ℚ) < q.den := Nat.cast_pos.mpr q.den_pos
  have hpq : (0 : ℚ) < ((p.den + q.den : ℕ) : ℚ) := Nat.cast_pos.mpr (add_pos p.den_pos q.den_pos)
  have hcross : (p.num : ℚ) * q.den < (q.num : ℚ) * p.den := by
    rwa [← p.num_div_den, ← q.num_div_den, div_lt_div_iff₀ hp hq] at h
  conv_lhs => rw [← p.num_div_den]
  rw [mediant_def, div_lt_div_iff₀ hp hpq]
  push_cast
  linarith

/-- Strict upper mediant inequality on `ℚ`: if `p < q`, then `mediant p q < q`. -/
lemma mediant_lt {p q : ℚ} (h : p < q) : mediant p q < q := by
  have hp : (0 : ℚ) < p.den := Nat.cast_pos.mpr p.den_pos
  have hq : (0 : ℚ) < q.den := Nat.cast_pos.mpr q.den_pos
  have hpq : (0 : ℚ) < ((p.den + q.den : ℕ) : ℚ) := Nat.cast_pos.mpr (add_pos p.den_pos q.den_pos)
  have hcross : (p.num : ℚ) * q.den < (q.num : ℚ) * p.den := by
    rwa [← p.num_div_den, ← q.num_div_den, div_lt_div_iff₀ hp hq] at h
  conv_rhs => rw [← q.num_div_den]
  rw [mediant_def, div_lt_div_iff₀ hpq hq]
  push_cast
  linarith

/-- Non-strict lower mediant inequality on `ℚ`: if `p ≤ q`, then `p ≤ mediant p q`. -/
lemma le_mediant {p q : ℚ} (h : p ≤ q) : p ≤ mediant p q := by
  rcases h.lt_or_eq with hlt | rfl
  · exact (lt_mediant hlt).le
  · simp

/-- Non-strict upper mediant inequality on `ℚ`: if `p ≤ q`, then `mediant p q ≤ q`. -/
lemma mediant_le {p q : ℚ} (h : p ≤ q) : mediant p q ≤ q := by
  rcases h.lt_or_eq with hlt | rfl
  · exact (mediant_lt hlt).le
  · simp

/-- Integer translation covariance of `Rat.mediant`. -/
lemma mediant_add_intCast (p q : ℚ) (k : ℤ) :
    mediant (p + k) (q + k) = mediant p q + k := by
  have hpq : ((p.den + q.den : ℕ) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (add_pos p.den_pos q.den_pos).ne'
  rw [mediant_def, mediant_def, num_add_intCast, num_add_intCast,
    Rat.add_intCast_den, Rat.add_intCast_den, div_add' _ _ _ hpq]
  push_cast
  ring

/-- Odd symmetry of `Rat.mediant` under negation. -/
lemma mediant_neg (p q : ℚ) : mediant (-q) (-p) = -mediant p q := by
  simp only [mediant_def, Rat.neg_num, Rat.neg_den, add_comm q.den p.den]
  push_cast
  ring

/-- Reflection symmetry of `Rat.mediant` under `x ↦ 1 - x`. -/
lemma mediant_one_sub (p q : ℚ) : mediant (1 - q) (1 - p) = 1 - mediant p q := by
  have hq : (1 : ℚ) - q = -q + (1 : ℤ) := by push_cast; ring
  have hp : (1 : ℚ) - p = -p + (1 : ℤ) := by push_cast; ring
  rw [hq, hp, mediant_add_intCast, mediant_neg]
  push_cast
  ring

/-- Concrete evaluation: the mediant of `0` and `1` is `1 / 2`. -/
lemma mediant_zero_one : mediant 0 1 = 1 / 2 := by
  rw [mediant_def]
  norm_num

/-- Concrete evaluation: the mediant of `1 / 3` and `1 / 2` is `2 / 5`. -/
lemma mediant_one_third_one_half : mediant (1 / 3) (1 / 2) = 2 / 5 := by
  rw [mediant_def]
  norm_num

/-- For Farey neighbors `p` and `q`, the mediant numerator `p.num + q.num` and denominator
`p.den + q.den` are coprime in `ℤ`. -/
lemma AreFareyNeighbors.isCoprime_mediant {p q : ℚ} (h : AreFareyNeighbors p q) :
    IsCoprime (p.num + q.num) ((p.den + q.den : ℕ) : ℤ) := by
  simpa only [Int.fareyMediant_fst, Int.fareyMediant_snd, reducedPair_fst, reducedPair_snd,
    Nat.cast_add] using (areFareyNeighbors_iff_int.mp h).isCoprime_fareyMediant

/-- For Farey neighbors `p` and `q`, the reduced numerator of `mediant p q` is `p.num + q.num`. -/
lemma AreFareyNeighbors.num_mediant {p q : ℚ} (h : AreFareyNeighbors p q) :
    (mediant p q).num = p.num + q.num := by
  have hpos : (0 : ℤ) < ((p.den + q.den : ℕ) : ℤ) :=
    Int.natCast_pos.mpr (add_pos p.den_pos q.den_pos)
  rw [mediant_def, ← Int.cast_natCast (R := ℚ) (p.den + q.den)]
  exact num_div_eq_of_isCoprime hpos h.isCoprime_mediant

/-- For Farey neighbors `p` and `q`, the reduced denominator of `mediant p q` is
`p.den + q.den`. -/
lemma AreFareyNeighbors.den_mediant {p q : ℚ} (h : AreFareyNeighbors p q) :
    (mediant p q).den = p.den + q.den := by
  have hpos : (0 : ℤ) < ((p.den + q.den : ℕ) : ℤ) :=
    Int.natCast_pos.mpr (add_pos p.den_pos q.den_pos)
  apply Int.ofNat_inj.mp
  rw [mediant_def, ← Int.cast_natCast (R := ℚ) (p.den + q.den)]
  exact den_div_eq_of_isCoprime hpos h.isCoprime_mediant

/-- For Farey neighbors `p` and `q`, `Rat.reducedPair` commutes with `mediant` and
`Int.fareyMediant`. -/
lemma AreFareyNeighbors.reducedPair_mediant {p q : ℚ} (h : AreFareyNeighbors p q) :
    (mediant p q).reducedPair = Int.fareyMediant p.reducedPair q.reducedPair := by
  ext
  · simp only [reducedPair_fst, h.num_mediant, Int.fareyMediant_fst]
  · simp only [reducedPair_snd, h.den_mediant, Nat.cast_add, Int.fareyMediant_snd]

/-- Left mediant neighbor preservation: if `AreFareyNeighbors p q`, then
`AreFareyNeighbors p (mediant p q)`. -/
lemma AreFareyNeighbors.left_mediant {p q : ℚ} (h : AreFareyNeighbors p q) :
    AreFareyNeighbors p (mediant p q) := by
  rw [areFareyNeighbors_iff_int, h.reducedPair_mediant]
  exact (areFareyNeighbors_iff_int.mp h).left_fareyMediant

/-- Right mediant neighbor preservation: if `AreFareyNeighbors p q`, then
`AreFareyNeighbors (mediant p q) q`. -/
lemma AreFareyNeighbors.mediant_right {p q : ℚ} (h : AreFareyNeighbors p q) :
    AreFareyNeighbors (mediant p q) q := by
  rw [areFareyNeighbors_iff_int, h.reducedPair_mediant]
  exact (areFareyNeighbors_iff_int.mp h).fareyMediant_right

/-- Exact left mediant sub-interval width: if `AreFareyNeighbors p q`, then
`mediant p q - p = 1 / (p.den * (p.den + q.den))`. -/
lemma AreFareyNeighbors.mediant_sub_left {p q : ℚ} (h : AreFareyNeighbors p q) :
    mediant p q - p = 1 / ((p.den : ℚ) * (p.den + q.den)) := by
  rw [h.left_mediant.sub_eq, h.den_mediant]
  push_cast
  rfl

/-- Exact right mediant sub-interval width: if `AreFareyNeighbors p q`, then
`q - mediant p q = 1 / (q.den * (p.den + q.den))`. -/
lemma AreFareyNeighbors.right_sub_mediant {p q : ℚ} (h : AreFareyNeighbors p q) :
    q - mediant p q = 1 / ((q.den : ℚ) * (p.den + q.den)) := by
  rw [h.mediant_right.sub_eq, h.den_mediant]
  push_cast
  ring

/-- Three-term Farey neighbor identity: if `AreFareyNeighbors p r` and `AreFareyNeighbors r q`,
then the middle fraction `r` equals `mediant p q`. -/
lemma AreFareyNeighbors.eq_mediant_of_right {p r q : ℚ} (hpr : AreFareyNeighbors p r)
    (hrq : AreFareyNeighbors r q) : r = mediant p q := by
  have hr_ne : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_pos.ne'
  have hpq_ne : ((p.den + q.den : ℕ) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (add_pos p.den_pos q.den_pos).ne'
  have hcrossZ : r.num * ((p.den + q.den : ℕ) : ℤ) = (p.num + q.num) * (r.den : ℤ) := by
    rw [areFareyNeighbors_iff] at hpr hrq
    push_cast
    linear_combination hpr - hrq
  have hcrossQ : (r.num : ℚ) * ((p.den + q.den : ℕ) : ℚ) =
      ((p.num + q.num : ℤ) : ℚ) * (r.den : ℚ) := by
    exact_mod_cast hcrossZ
  rw [← r.num_div_den, mediant_def, div_eq_div_iff hr_ne hpq_ne]
  exact hcrossQ

/-- Multiplicative three-term Farey neighbor identity: if `AreFareyNeighbors p r` and
`AreFareyNeighbors r q`, there exists a positive integer multiplier `k ≥ 1` such that
`p.num + q.num = k * r.num` and `p.den + q.den = k * r.den`. -/
lemma AreFareyNeighbors.exists_pos_mul_of_right {p r q : ℚ} (hpr : AreFareyNeighbors p r)
    (hrq : AreFareyNeighbors r q) :
    ∃ k : ℕ, 1 ≤ k ∧ p.num + q.num = (k : ℤ) * r.num ∧ p.den + q.den = k * r.den := by
  have hcrossZ : r.num * ((p.den + q.den : ℕ) : ℤ) = (p.num + q.num) * (r.den : ℤ) := by
    rw [areFareyNeighbors_iff] at hpr hrq
    push_cast
    linear_combination hpr - hrq
  have hdvdZ : (r.den : ℤ) ∣ ((p.den + q.den : ℕ) : ℤ) :=
    r.isCoprime_num_den.symm.dvd_of_dvd_mul_left ⟨p.num + q.num, by linear_combination hcrossZ⟩
  rcases Int.ofNat_dvd.mp hdvdZ with ⟨k, hk⟩
  have hk_comm : p.den + q.den = k * r.den := by
    rw [hk, mul_comm]
  have hk_pos : 1 ≤ k := by
    have hsum_pos : 0 < p.den + q.den := add_pos p.den_pos q.den_pos
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · rw [zero_mul] at hk_comm
      omega
    · exact hpos
  have hr_ne : (r.den : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr r.den_pos.ne'
  have hnum : p.num + q.num = (k : ℤ) * r.num := by
    apply mul_right_cancel₀ hr_ne
    calc
      (p.num + q.num) * (r.den : ℤ) = r.num * ((p.den + q.den : ℕ) : ℤ) := hcrossZ.symm
      _ = ((k : ℤ) * r.num) * (r.den : ℤ) := by rw [hk_comm]; push_cast; ring
  exact ⟨k, hk_pos, hnum, hk_comm⟩

/-! ### $\mathrm{SL}_2(\mathbb{Z})$ Bijection and Ford Circle Tangency Bridge -/

/-- The unimodular matrix $\begin{pmatrix} q.\mathrm{num} & p.\mathrm{num} \\ q.\mathrm{den} &
p.\mathrm{den} \end{pmatrix} \in \mathrm{SL}_2(\mathbb{Z})$ associated to a Farey neighbor pair
`AreFareyNeighbors p q`. -/
def AreFareyNeighbors.toSL2Z {p q : ℚ} (h : AreFareyNeighbors p q) :
    Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  ⟨Matrix.of ![![q.num, p.num], ![(q.den : ℤ), (p.den : ℤ)]], by
    rw [Matrix.det_fin_two]
    simpa using areFareyNeighbors_iff.mp h⟩

/-- Explicit underlying $2 \times 2$ integer matrix of `Rat.AreFareyNeighbors.toSL2Z`. -/
lemma AreFareyNeighbors.toSL2Z_def {p q : ℚ} (h : AreFareyNeighbors p q) :
    (h.toSL2Z : Matrix (Fin 2) (Fin 2) ℤ) =
      Matrix.of ![![q.num, p.num], ![(q.den : ℤ), (p.den : ℤ)]] := by
  rfl

/-- Top-left `(0, 0)` entry of `Rat.AreFareyNeighbors.toSL2Z`. -/
@[simp, grind =]
lemma AreFareyNeighbors.toSL2Z_apply_zero_zero {p q : ℚ} (h : AreFareyNeighbors p q) :
    h.toSL2Z 0 0 = q.num := by
  rfl

/-- Top-right `(0, 1)` entry of `Rat.AreFareyNeighbors.toSL2Z`. -/
@[simp, grind =]
lemma AreFareyNeighbors.toSL2Z_apply_zero_one {p q : ℚ} (h : AreFareyNeighbors p q) :
    h.toSL2Z 0 1 = p.num := by
  rfl

/-- Bottom-left `(1, 0)` entry of `Rat.AreFareyNeighbors.toSL2Z`. -/
@[simp, grind =]
lemma AreFareyNeighbors.toSL2Z_apply_one_zero {p q : ℚ} (h : AreFareyNeighbors p q) :
    h.toSL2Z 1 0 = (q.den : ℤ) := by
  rfl

/-- Bottom-right `(1, 1)` entry of `Rat.AreFareyNeighbors.toSL2Z`. -/
@[simp, grind =]
lemma AreFareyNeighbors.toSL2Z_apply_one_one {p q : ℚ} (h : AreFareyNeighbors p q) :
    h.toSL2Z 1 1 = (p.den : ℤ) := by
  rfl

/-- Positivity of the `(1, 0)` entry of `Rat.AreFareyNeighbors.toSL2Z`. -/
lemma AreFareyNeighbors.toSL2Z_pos_one_zero {p q : ℚ} (h : AreFareyNeighbors p q) :
    0 < h.toSL2Z 1 0 := by
  simp only [toSL2Z_apply_one_zero, Int.natCast_pos]
  exact q.den_pos

/-- Positivity of the `(1, 1)` entry of `Rat.AreFareyNeighbors.toSL2Z`. -/
lemma AreFareyNeighbors.toSL2Z_pos_one_one {p q : ℚ} (h : AreFareyNeighbors p q) :
    0 < h.toSL2Z 1 1 := by
  simp only [toSL2Z_apply_one_one, Int.natCast_pos]
  exact p.den_pos

private lemma isCoprime_col_zero_of_sl2z (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    IsCoprime (γ 0 0) (γ 1 0) := by
  have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    rw [← Matrix.det_fin_two]
    exact γ.prop
  exact ⟨γ 1 1, -γ 0 1, by linear_combination hdet⟩

private lemma isCoprime_col_one_of_sl2z (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    IsCoprime (γ 0 1) (γ 1 1) := by
  have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    rw [← Matrix.det_fin_two]
    exact γ.prop
  exact ⟨-γ 1 0, γ 0 0, by linear_combination hdet⟩

/-- Every matrix `γ : Matrix.SpecialLinearGroup (Fin 2) ℤ` with positive bottom row `0 < γ 1 0`
and `0 < γ 1 1` induces the Farey neighbor pair `(γ 0 1 / γ 1 1, γ 0 0 / γ 1 0)`. -/
theorem areFareyNeighbors_of_sl2z (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (h10 : 0 < γ 1 0) (h11 : 0 < γ 1 1) :
    AreFareyNeighbors ((γ 0 1 : ℚ) / (γ 1 1 : ℚ)) ((γ 0 0 : ℚ) / (γ 1 0 : ℚ)) := by
  have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    rw [← Matrix.det_fin_two]
    exact γ.prop
  rw [areFareyNeighbors_iff,
    num_div_eq_of_isCoprime h10 (isCoprime_col_zero_of_sl2z γ),
    den_div_eq_of_isCoprime h11 (isCoprime_col_one_of_sl2z γ),
    num_div_eq_of_isCoprime h11 (isCoprime_col_one_of_sl2z γ),
    den_div_eq_of_isCoprime h10 (isCoprime_col_zero_of_sl2z γ)]
  exact hdet

/-- Explicit bijection between Farey neighbor pairs `{pq : ℚ × ℚ // AreFareyNeighbors pq.1 pq.2}`
and matrices in `Matrix.SpecialLinearGroup (Fin 2) ℤ` with strictly positive bottom-row entries
`0 < γ 1 0` and `0 < γ 1 1`. -/
def areFareyNeighborsEquivPosSL2Z :
    {pq : ℚ × ℚ // AreFareyNeighbors pq.1 pq.2} ≃
      {γ : Matrix.SpecialLinearGroup (Fin 2) ℤ // 0 < γ 1 0 ∧ 0 < γ 1 1} where
  toFun pq := ⟨pq.property.toSL2Z, pq.property.toSL2Z_pos_one_zero, pq.property.toSL2Z_pos_one_one⟩
  invFun γ := ⟨((γ.val 0 1 : ℚ) / (γ.val 1 1 : ℚ), (γ.val 0 0 : ℚ) / (γ.val 1 0 : ℚ)),
    areFareyNeighbors_of_sl2z γ.val γ.property.1 γ.property.2⟩
  left_inv := by
    rintro ⟨⟨p, q⟩, h⟩
    ext <;> simp [Rat.num_div_den]
  right_inv := by
    rintro ⟨γ, h10, h11⟩
    ext i j
    fin_cases i <;> fin_cases j
    · exact num_div_eq_of_isCoprime h10 (isCoprime_col_zero_of_sl2z γ)
    · exact num_div_eq_of_isCoprime h11 (isCoprime_col_one_of_sl2z γ)
    · exact den_div_eq_of_isCoprime h10 (isCoprime_col_zero_of_sl2z γ)
    · exact den_div_eq_of_isCoprime h11 (isCoprime_col_one_of_sl2z γ)

/-- Forward evaluation of `Rat.areFareyNeighborsEquivPosSL2Z`. -/
@[simp, grind =]
lemma areFareyNeighborsEquivPosSL2Z_apply
    (pq : {pq : ℚ × ℚ // AreFareyNeighbors pq.1 pq.2}) :
    areFareyNeighborsEquivPosSL2Z pq =
      ⟨pq.property.toSL2Z, pq.property.toSL2Z_pos_one_zero, pq.property.toSL2Z_pos_one_one⟩ := by
  rfl

/-- Inverse evaluation of `Rat.areFareyNeighborsEquivPosSL2Z`. -/
@[simp, grind =]
lemma areFareyNeighborsEquivPosSL2Z_symm_apply
    (γ : {γ : Matrix.SpecialLinearGroup (Fin 2) ℤ // 0 < γ 1 0 ∧ 0 < γ 1 1}) :
    areFareyNeighborsEquivPosSL2Z.symm γ =
      ⟨((γ.val 0 1 : ℚ) / (γ.val 1 1 : ℚ), (γ.val 0 0 : ℚ) / (γ.val 1 0 : ℚ)),
        areFareyNeighbors_of_sl2z γ.val γ.property.1 γ.property.2⟩ := by
  rfl

/-- Underlying $\mathrm{SL}_2(\mathbb{Z})$ matrix of `Rat.areFareyNeighborsEquivPosSL2Z pq`. -/
lemma coe_areFareyNeighborsEquivPosSL2Z_apply
    (pq : {pq : ℚ × ℚ // AreFareyNeighbors pq.1 pq.2}) :
    (areFareyNeighborsEquivPosSL2Z pq).val = pq.property.toSL2Z := by
  rfl

/-- Underlying rational pair of `Rat.areFareyNeighborsEquivPosSL2Z.symm γ`. -/
lemma coe_areFareyNeighborsEquivPosSL2Z_symm_apply
    (γ : {γ : Matrix.SpecialLinearGroup (Fin 2) ℤ // 0 < γ 1 0 ∧ 0 < γ 1 1}) :
    (areFareyNeighborsEquivPosSL2Z.symm γ).val =
      ((γ.val 0 1 : ℚ) / (γ.val 1 1 : ℚ), (γ.val 0 0 : ℚ) / (γ.val 1 0 : ℚ)) := by
  rfl

/-- Rational Ford circle tangency bridge: for distinct rationals `p ≠ q`, the Euclidean Ford
circles centered at `ModularGroup.fordCenter p.num p.den` and `ModularGroup.fordCenter q.num q.den`
have nonempty intersection if and only if `p` and `q` are Farey neighbors in either order. -/
theorem nonempty_sphere_fordCenter_inter_iff {p q : ℚ} (hne : p ≠ q) :
    (Metric.sphere (ModularGroup.fordCenter p.num p.den) (ModularGroup.fordRadius p.den) ∩
        Metric.sphere (ModularGroup.fordCenter q.num q.den)
          (ModularGroup.fordRadius q.den)).Nonempty ↔
      AreFareyNeighbors p q ∨ AreFareyNeighbors q p := by
  have hpair_ne : (p.num, (p.den : ℤ)) ≠ (q.num, (q.den : ℤ)) := fun h ↦
    hne (reducedPair_injective h)
  rw [ModularGroup.nonempty_sphere_fordCenter_inter_iff
    (Int.natCast_pos.mpr p.den_pos) (Int.natCast_pos.mpr q.den_pos)
      p.isCoprime_num_den q.isCoprime_num_den hpair_ne,
    abs_eq (zero_le_one' ℤ), areFareyNeighbors_iff, areFareyNeighbors_iff]
  constructor
  · rintro (h | h)
    · exact Or.inr h
    · exact Or.inl (by linear_combination -h)
  · rintro (h | h)
    · exact Or.inr (by linear_combination -h)
    · exact Or.inl h

/-! ### Cauchy--Haros Mediant Denominator Minimality -/

/-- Unimodular barycentric expansion of the numerator `r.num` of any rational `r : ℚ` with respect
to a Farey neighbor pair `AreFareyNeighbors p q`. -/
lemma AreFareyNeighbors.num_eq_barycentric {p q : ℚ} (h : AreFareyNeighbors p q) (r : ℚ) :
    r.num = (r.num * (p.den : ℤ) - p.num * (r.den : ℤ)) * q.num +
      (q.num * (r.den : ℤ) - r.num * (q.den : ℤ)) * p.num := by
  rw [areFareyNeighbors_iff] at h
  linear_combination -r.num * h

/-- Unimodular barycentric expansion of the denominator `(r.den : ℤ)` of any rational `r : ℚ` with
respect to a Farey neighbor pair `AreFareyNeighbors p q`. -/
lemma AreFareyNeighbors.den_eq_barycentric {p q : ℚ} (h : AreFareyNeighbors p q) (r : ℚ) :
    (r.den : ℤ) = (r.num * (p.den : ℤ) - p.num * (r.den : ℤ)) * (q.den : ℤ) +
      (q.num * (r.den : ℤ) - r.num * (q.den : ℤ)) * (p.den : ℤ) := by
  rw [areFareyNeighbors_iff] at h
  linear_combination -(r.den : ℤ) * h

/-- Strict betweenness `p < r ∧ r < q` is equivalent to strict positivity (`≥ 1`) of both integer
cross-determinant coordinates `r.num * p.den - p.num * r.den` and
`q.num * r.den - r.num * q.den`. -/
lemma between_iff_pos_barycentric {p q r : ℚ} :
    p < r ∧ r < q ↔
      1 ≤ r.num * (p.den : ℤ) - p.num * (r.den : ℤ) ∧
        1 ≤ q.num * (r.den : ℤ) - r.num * (q.den : ℤ) := by
  rw [Rat.lt_iff, Rat.lt_iff]
  omega

/-- Cauchy--Haros denominator lower bound: for Farey neighbors `AreFareyNeighbors p q`, every
rational `r` strictly between `p` and `q` satisfies `p.den + q.den ≤ r.den`. -/
theorem AreFareyNeighbors.add_den_le_of_between {p q r : ℚ} (h : AreFareyNeighbors p q)
    (hpr : p < r) (hrq : r < q) : p.den + q.den ≤ r.den := by
  rcases Rat.between_iff_pos_barycentric.mp ⟨hpr, hrq⟩ with ⟨hu, hv⟩
  have hp : (0 : ℤ) ≤ p.den := Nat.cast_nonneg p.den
  have hq : (0 : ℤ) ≤ q.den := Nat.cast_nonneg q.den
  have hden := h.den_eq_barycentric r
  have hle : ((p.den + q.den : ℕ) : ℤ) ≤ (r.den : ℤ) := by
    push_cast
    nlinarith
  exact Int.ofNat_le.mp hle

/-- Cauchy--Haros mediant uniqueness: for Farey neighbors `AreFareyNeighbors p q` and any rational
`r` with `p < r` and `r < q`, the minimal denominator `r.den = p.den + q.den` is attained if and
only if `r = mediant p q`. -/
theorem AreFareyNeighbors.den_eq_add_den_iff_eq_mediant {p q r : ℚ} (h : AreFareyNeighbors p q)
    (hpr : p < r) (hrq : r < q) : r.den = p.den + q.den ↔ r = mediant p q := by
  constructor
  · intro hden
    rcases Rat.between_iff_pos_barycentric.mp ⟨hpr, hrq⟩ with ⟨hu, hv⟩
    have hp : (0 : ℤ) < p.den := Int.natCast_pos.mpr p.den_pos
    have hq : (0 : ℤ) < q.den := Int.natCast_pos.mpr q.den_pos
    have hdenZ : (r.den : ℤ) = (p.den : ℤ) + (q.den : ℤ) := by
      exact_mod_cast hden
    have hbary := h.den_eq_barycentric r
    set u : ℤ := r.num * (p.den : ℤ) - p.num * (r.den : ℤ)
    set v : ℤ := q.num * (r.den : ℤ) - r.num * (q.den : ℤ)
    have hu_eq : u = 1 := by nlinarith
    have hv_eq : v = 1 := by nlinarith
    have hnum : r.num = p.num + q.num := by
      have hn := h.num_eq_barycentric r
      change r.num = u * q.num + v * p.num at hn
      rw [hu_eq, hv_eq] at hn
      omega
    rw [← r.num_div_den, hnum, hden, mediant_def]
  · rintro rfl
    exact h.den_mediant

end Rat
