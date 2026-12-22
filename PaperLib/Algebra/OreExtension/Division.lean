module

public import PaperLib.Algebra.OreExtension.Opposite
public import Mathlib.RingTheory.Ideal.Span
public import Mathlib.RingTheory.Localization.FractionRing

import Mathlib.Algebra.Field.Opposite
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Skew Euclidean Division, Lam–Leroy Evaluation, and Left vs. Right Principal Ideal Domains

This module develops right Euclidean division, Lam–Leroy skew polynomial evaluation, and the
left-versus-right principal ideal domain theory for an Ore extension `R[X; σ, δ]`
(`TauCeti.OreExtension σ δ`):

1. **Monic polynomials and unique right division (`Monic`, `divByUnit`, `modByUnit`)**: an Ore
   polynomial `q` is monic (`q.Monic`) when `q.leadingCoeff = 1`. Over any nontrivial `k`-algebra
   semiring `R`, every monic polynomial is nonzero, and over any `k`-algebra semiring `R`, right
   multiplication by a monic polynomial preserves nonvanishing, leading coefficients, and natural
   degrees without any injectivity or domain assumptions on `R` or `σ`.
   Over any `k`-algebra ring `R` (allowing `1 = 0` or `1 ≠ 0`, with no hypotheses on `σ`), every
   unit-leading divisor `q` (`IsUnit q.leadingCoeff`) admits unique right Euclidean division
   `p = divByUnit p hq * q + modByUnit p hq` with `modByUnit p hq = 0` or
   `(modByUnit p hq).natDegree < q.natDegree`, and `modByUnit p hq = 0 ↔ p ∈ Ideal.span {q}`.
2. **Lam–Leroy skew powers, evaluation, remainder, and factor theorem (`normPower`, `skewEval`,
   `divByXSubC`)**: recursively defining `normPower σ δ a n` by `normPower σ δ a 0 = 1` and
   `normPower σ δ a (n + 1) = σ (normPower σ δ a n) * a + δ (normPower σ δ a n)` produces the
   left `R`-linear skew evaluation map `skewEval a : OreExtension σ δ →ₗ[R] R`. Every `p` admits a
   unique quotient `divByXSubC a p` satisfying
   `p = divByXSubC a p * (X - C a) + C (skewEval a p)`, left multiplication by `X` satisfies
   `skewEval a (X * p) = σ (skewEval a p) * a + δ (skewEval a p)`, and `skewEval a p = 0` holds if
   and only if `p` is a left multiple of `X - C a` (`p ∈ Ideal.span {X - C a}`).
3. **Left vs. right principal ideal domains over division rings (`instIsDomainOfDivisionRing`,
   `instIsPrincipalIdealRing`, `isPrincipalIdealRing_mulOpposite_iff`,
   `ratFuncSqTwist`)**: over any division ring `D`, `OreExtension σ δ` is unconditionally a domain
   and a left principal ideal ring (every nonzero left ideal has a monic generator), whereas the
   opposite ring `(OreExtension σ δ)ᵐᵒᵖ` is a left principal ideal ring if and only if `σ` is
   surjective. Over `FractionRing (Polynomial ℚ)` with the `ℚ`-algebra endomorphism
   `ratFuncSqTwist` sending `T` to `T ^ 2`, `OreExtension ratFuncSqTwist 0` is a domain and a left
   principal ideal ring whose opposite ring is not a left principal ideal ring.

## Main declarations

- `TauCeti.OreExtension.Monic`, `TauCeti.OreExtension.Monic.ne_zero`,
  `TauCeti.OreExtension.Monic.mul_ne_zero`, `TauCeti.OreExtension.Monic.natDegree_mul`,
  `TauCeti.OreExtension.Monic.leadingCoeff_mul`, `TauCeti.OreExtension.Monic.mul`,
  `TauCeti.OreExtension.monic_X_sub_C`,
  `TauCeti.OreExtension.exists_monic_and_not_monic_int`: monic Ore polynomials, degree preservation
  under right multiplication, and nontrivial positive and negative witnesses over `ℤ`.
- `TauCeti.OreExtension.exists_div_mod_of_isUnit_leadingCoeff`,
  `TauCeti.OreExtension.div_mod_unique_of_isUnit_leadingCoeff`,
  `TauCeti.OreExtension.divByUnit`, `TauCeti.OreExtension.modByUnit`,
  `TauCeti.OreExtension.divByUnit_mul_add_modByUnit`,
  `TauCeti.OreExtension.modByUnit_eq_zero_or_natDegree_lt`,
  `TauCeti.OreExtension.existsUnique_div_mod_of_isUnit_leadingCoeff`,
  `TauCeti.OreExtension.modByUnit_eq_zero_iff`: existence, uniqueness, and divisibility
  characterization for right Euclidean division by unit-leading Ore polynomials.
- `TauCeti.OreExtension.normPower`, `TauCeti.OreExtension.skewEval`,
  `TauCeti.OreExtension.divByXSubC`,
  `TauCeti.OreExtension.existsUnique_mul_X_sub_C_add_C_skewEval`,
  `TauCeti.OreExtension.skewEval_X_mul`,
  `TauCeti.OreExtension.skewEval_eq_zero_iff_exists_mul_X_sub_C`,
  `TauCeti.OreExtension.skewEval_eq_zero_iff_mem_span`,
  `TauCeti.OreExtension.skewEval_id_zero_apply`: Lam–Leroy skew powers, left-linear skew evaluation,
  skew remainder formula, and skew factor theorem.
- `TauCeti.OreExtension.instIsDomainOfDivisionRing`,
  `TauCeti.OreExtension.exists_monic_span_singleton_of_ne_bot`,
  `TauCeti.OreExtension.instIsPrincipalIdealRing`,
  `TauCeti.OreExtension.isPrincipalIdealRing_mulOpposite_iff`: unconditional left PID structure and
  surjectivity criterion for `(OreExtension σ δ)ᵐᵒᵖ` over division rings.
- `TauCeti.OreExtension.ratFuncSqTwist`,
  `TauCeti.OreExtension.not_surjective_ratFuncSqTwist`,
  `TauCeti.OreExtension.isPrincipalIdealRing_and_not_mulOpposite_ratFuncSqTwist`: explicit
  one-sided PID witness over `FractionRing (Polynomial ℚ)`.

## References

* Priyanka Sharma, Ashutosh Singh, Om Prakash, *DNA codes from $(\text{\textbaro}, \mathfrak{d},
  \gamma)$-constacyclic codes over $\mathbb{Z}_4+\omega\mathbb{Z}_4$*, arXiv:2412.10212 (2024)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

namespace TauCeti.OreExtension

/-! ### 1. Monic Ore polynomials and unique right division by unit-leading divisors -/

section Monic

variable {k R : Type*} [CommSemiring k] [Semiring R] [Algebra k R]
  {σ : R →ₐ[k] R} {δ : SigmaDerivation σ}

/-- An Ore polynomial `q : OreExtension σ δ` is *monic* if its leading coefficient equals `1`. -/
def Monic (q : OreExtension σ δ) : Prop :=
  q.leadingCoeff = 1

/-- Definitional unfolding of `TauCeti.OreExtension.Monic`. -/
@[simp, grind =]
theorem monic_iff {q : OreExtension σ δ} : q.Monic ↔ q.leadingCoeff = 1 :=
  Iff.rfl

/-- The multiplicative identity `1` in `OreExtension σ δ` is monic. -/
theorem monic_one : (1 : OreExtension σ δ).Monic := by
  simp

/-- The indeterminate `X` in `OreExtension σ δ` is monic. -/
theorem monic_X : (X : OreExtension σ δ).Monic := by
  simp

/-- Every power `X ^ n` in `OreExtension σ δ` is monic. -/
theorem monic_X_pow (n : ℕ) : (X (σ := σ) (δ := δ) ^ n).Monic := by
  simp

/-- The leading coefficient of a monic Ore polynomial is a unit in `R`. -/
theorem Monic.isUnit_leadingCoeff {q : OreExtension σ δ} (hq : q.Monic) :
    IsUnit q.leadingCoeff := by
  rw [monic_iff.mp hq]
  exact isUnit_one

/-- Over a nontrivial coefficient semiring `R`, every monic Ore polynomial is nonzero. -/
theorem Monic.ne_zero [Nontrivial R] {q : OreExtension σ δ} (hq : q.Monic) : q ≠ 0 := by
  rintro rfl
  simp at hq

/-- Over any coefficient semiring `R` (with no injectivity or domain hypothesis on `σ` or `R`),
right multiplication by a monic Ore polynomial preserves nonvanishing. -/
theorem Monic.mul_ne_zero {p q : OreExtension σ δ} (hq : q.Monic) (hp : p ≠ 0) :
    p * q ≠ 0 := by
  intro hpq
  have h := congrArg (fun r ↦ coeff r (p.natDegree + q.natDegree)) hpq
  rw [coeff_mul_degree_add_degree, monic_iff.mp hq, iterate_map_one σ, mul_one, coeff_zero] at h
  exact hp (leadingCoeff_eq_zero.mp h)

/-- Over any coefficient semiring `R` (with no injectivity or domain hypothesis on `σ` or `R`),
right multiplication of a nonzero Ore polynomial by a monic Ore polynomial adds natural degrees. -/
theorem Monic.natDegree_mul {p q : OreExtension σ δ} (hq : q.Monic) (hp : p ≠ 0) :
    (p * q).natDegree = p.natDegree + q.natDegree := by
  refine (natDegree_mul_le p q).antisymm (le_natDegree_of_ne_zero ?_)
  rw [coeff_mul_degree_add_degree, monic_iff.mp hq, iterate_map_one σ, mul_one]
  exact leadingCoeff_eq_zero.not.mpr hp

/-- Over any coefficient semiring `R`, right multiplication by a monic Ore polynomial `q` preserves
the leading coefficient of every Ore polynomial `p` (including `p = 0`). -/
theorem Monic.leadingCoeff_mul {q : OreExtension σ δ} (hq : q.Monic)
    (p : OreExtension σ δ) : (p * q).leadingCoeff = p.leadingCoeff := by
  by_cases hp : p = 0
  · simp [hp]
  · rw [leadingCoeff_def, hq.natDegree_mul hp, coeff_mul_degree_add_degree,
      monic_iff.mp hq, iterate_map_one σ, mul_one]

/-- The product of two monic Ore polynomials is monic. -/
theorem Monic.mul {p q : OreExtension σ δ} (hp : p.Monic) (hq : q.Monic) : (p * q).Monic := by
  rw [monic_iff, hq.leadingCoeff_mul p, monic_iff.mp hp]

end Monic

section RightDivision

variable {k R : Type*} [CommSemiring k] [Ring R] [Algebra k R]
  {σ : R →ₐ[k] R} {δ : SigmaDerivation σ}

/-- Negation preserves the natural degree of an Ore polynomial. -/
@[simp, grind =]
theorem natDegree_neg (p : OreExtension σ δ) : (-p).natDegree = p.natDegree := by
  refine le_antisymm (natDegree_le_iff.mpr fun i hi ↦ ?_) (natDegree_le_iff.mpr fun i hi ↦ ?_)
  · rw [coeff_neg, coeff_eq_zero_of_natDegree_lt hi, neg_zero]
  · have h := coeff_eq_zero_of_natDegree_lt hi
    rwa [coeff_neg, neg_eq_zero] at h

/-- Subtracting Ore polynomials does not exceed the maximum of their natural degrees. -/
theorem natDegree_sub_le (p q : OreExtension σ δ) :
    (p - q).natDegree ≤ max p.natDegree q.natDegree := by
  rw [sub_eq_add_neg, ← natDegree_neg q]
  exact natDegree_add_le p (-q)

/-- Over a nontrivial ring `R`, the linear Ore polynomial `X - C a` has natural degree `1`. -/
@[simp, grind =]
theorem natDegree_X_sub_C [Nontrivial R] (a : R) :
    (X (σ := σ) (δ := δ) - C a).natDegree = 1 := by
  refine le_antisymm ?_ (le_natDegree_of_ne_zero ?_)
  · exact (natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
  · rw [coeff_sub, coeff_X, coeff_C]
    simp

/-- For every `a : R`, the leading coefficient of `X - C a` is `1`. -/
@[simp, grind =]
theorem leadingCoeff_X_sub_C (a : R) :
    (X (σ := σ) (δ := δ) - C a).leadingCoeff = 1 := by
  rcases subsingleton_or_nontrivial R with hsub | hnontriv
  · exact Subsingleton.elim _ _
  · rw [leadingCoeff_def, natDegree_X_sub_C, coeff_sub, coeff_X, coeff_C]
    simp

/-- For every `a : R`, the linear Ore polynomial `X - C a` is monic. -/
theorem monic_X_sub_C (a : R) : (X (σ := σ) (δ := δ) - C a).Monic := by
  simp

private theorem mul_ne_zero_and_natDegree_mul_of_isUnit_leadingCoeff
    {p q : OreExtension σ δ} (hq : IsUnit q.leadingCoeff) (hp : p ≠ 0) :
    p * q ≠ 0 ∧ (p * q).natDegree = p.natDegree + q.natDegree := by
  rcases hq with ⟨u, hu⟩
  have htop : coeff (p * q) (p.natDegree + q.natDegree) ≠ 0 := by
    rw [coeff_mul_degree_add_degree, ← hu]
    intro h0
    have hinv : p.leadingCoeff * ((σ : R → R)^[p.natDegree] (u : R) *
        (σ : R → R)^[p.natDegree] (↑u⁻¹ : R)) = 0 := by
      rw [← mul_assoc, h0, zero_mul]
    have h1 : (σ : R → R)^[p.natDegree] (u : R) * (σ : R → R)^[p.natDegree] (↑u⁻¹ : R) = 1 := by
      rw [← iterate_map_mul σ, Units.mul_inv, iterate_map_one σ]
    rw [h1, mul_one] at hinv
    exact hp (leadingCoeff_eq_zero.mp hinv)
  refine ⟨fun hpq ↦ htop (by rw [hpq, coeff_zero]), ?_⟩
  exact (natDegree_mul_le p q).antisymm (le_natDegree_of_ne_zero htop)

/-- Existence of right Euclidean division in `OreExtension σ δ` by any divisor `q` whose leading
coefficient is a unit in `R` (requiring no hypotheses on `σ` and allowing both trivial and
nontrivial coefficient rings `R`). -/
theorem exists_div_mod_of_isUnit_leadingCoeff {q : OreExtension σ δ}
    (hq : IsUnit q.leadingCoeff) (p : OreExtension σ δ) :
    ∃ s r : OreExtension σ δ, p = s * q + r ∧ (r = 0 ∨ r.natDegree < q.natDegree) := by
  rcases subsingleton_or_nontrivial R with hsub | hnontriv
  · have : Subsingleton (OreExtension σ δ) := toFinsupp_injective.subsingleton
    exact ⟨0, 0, Subsingleton.elim _ _, Or.inl rfl⟩
  · rcases hq with ⟨u, hu⟩
    by_cases hqd : q.natDegree = 0
    · have hq0 : coeff q 0 = (u : R) := by
        rw [← hqd, ← leadingCoeff_def, hu]
      have hqC : q = C (u : R) :=
        (eq_C_coeff_zero_of_natDegree_eq_zero hqd).trans (congrArg C hq0)
      refine ⟨p * C (↑u⁻¹ : R), 0, ?_, Or.inl rfl⟩
      rw [add_zero, mul_assoc, hqC, ← C_mul, Units.inv_mul, C_one, mul_one]
    · have hd_pos : 0 < q.natDegree := Nat.pos_of_ne_zero hqd
      suffices ∀ m (p : OreExtension σ δ), p.natDegree ≤ m →
          ∃ s r : OreExtension σ δ, p = s * q + r ∧ (r = 0 ∨ r.natDegree < q.natDegree) from
        this p.natDegree p le_rfl
      intro m
      induction m using Nat.strong_induction_on with
      | ind m ih =>
        intro p hpm
        by_cases hlt : p.natDegree < q.natDegree
        · exact ⟨0, p, by simp, Or.inr hlt⟩
        · push Not at hlt
          have hm_pos : 0 < m := lt_of_lt_of_le hd_pos (hlt.trans hpm)
          by_cases hpdeg : p.natDegree < m
          · exact ih p.natDegree hpdeg p le_rfl
          · have hp_eq : p.natDegree = m := le_antisymm hpm (not_lt.mp hpdeg)
            let n : ℕ := m - q.natDegree
            have hn_add : n + q.natDegree = m := Nat.sub_add_cancel (hp_eq ▸ hlt)
            let t : OreExtension σ δ :=
              monomial n (p.leadingCoeff * (σ : R → R)^[n] (↑u⁻¹ : R))
            have ht_le : t.natDegree ≤ n := natDegree_monomial_le n _
            have htq_le : (t * q).natDegree ≤ m := by
              calc
                (t * q).natDegree ≤ t.natDegree + q.natDegree := natDegree_mul_le t q
                _ ≤ n + q.natDegree := Nat.add_le_add_right ht_le _
                _ = m := hn_add
            have htq_top : coeff (t * q) m = coeff p m := by
              rw [← hn_add, coeff_mul_add_eq_of_natDegree_le ht_le le_rfl]
              simp only [t, coeff_monomial, ↓reduceIte, ← leadingCoeff_def, ← hu, mul_assoc,
                ← iterate_map_mul σ, Units.inv_mul, iterate_map_one σ, mul_one]
              rw [hn_add, ← hp_eq, leadingCoeff_def]
            let p' : OreExtension σ δ := p - t * q
            have hp'_le : p'.natDegree ≤ m - 1 := by
              refine natDegree_le_iff.mpr fun j hj ↦ ?_
              rw [coeff_sub]
              by_cases hjm : j = m
              · subst j
                rw [htq_top, sub_self]
              · have hjm_gt : m < j := by omega
                rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hpm hjm_gt),
                  coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt htq_le hjm_gt), sub_zero]
            obtain ⟨s', r, hp', hr⟩ := ih (m - 1) (Nat.sub_lt hm_pos Nat.one_pos) p' hp'_le
            refine ⟨t + s', r, ?_, hr⟩
            calc
              p = t * q + p' := (add_sub_cancel (t * q) p).symm
              _ = t * q + (s' * q + r) := by rw [hp']
              _ = (t + s') * q + r := by rw [add_mul, add_assoc]

/-- Uniqueness of quotient and remainder in right Euclidean division by a unit-leading Ore
polynomial `q`. -/
theorem div_mod_unique_of_isUnit_leadingCoeff {q p s₁ r₁ s₂ r₂ : OreExtension σ δ}
    (hq : IsUnit q.leadingCoeff)
    (h₁ : p = s₁ * q + r₁) (hr₁ : r₁ = 0 ∨ r₁.natDegree < q.natDegree)
    (h₂ : p = s₂ * q + r₂) (hr₂ : r₂ = 0 ∨ r₂.natDegree < q.natDegree) :
    s₁ = s₂ ∧ r₁ = r₂ := by
  rcases subsingleton_or_nontrivial R with hsub | hnontriv
  · have : Subsingleton (OreExtension σ δ) := toFinsupp_injective.subsingleton
    exact ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  · have hs : s₁ = s₂ := by
      by_contra hne
      have hdiff : s₁ - s₂ ≠ 0 := sub_ne_zero.mpr hne
      have heq : (s₁ - s₂) * q = r₂ - r₁ := by
        have hsum : s₁ * q + r₁ = s₂ * q + r₂ := h₁.symm.trans h₂
        rw [sub_mul, sub_eq_iff_eq_add, add_comm (r₂ - r₁), ← add_sub_assoc, ← hsum,
          add_sub_cancel_right]
      obtain ⟨hmul_ne, hmul_deg⟩ :=
        mul_ne_zero_and_natDegree_mul_of_isUnit_leadingCoeff hq hdiff
      by_cases hqd : q.natDegree = 0
      · have hr₁0 : r₁ = 0 := hr₁.resolve_right (by omega)
        have hr₂0 : r₂ = 0 := hr₂.resolve_right (by omega)
        rw [heq, hr₁0, hr₂0, sub_self] at hmul_ne
        exact hmul_ne rfl
      · have hd_pos : 0 < q.natDegree := Nat.pos_of_ne_zero hqd
        have hr₁_lt : r₁.natDegree < q.natDegree := by
          rcases hr₁ with rfl | h
          · simpa using hd_pos
          · exact h
        have hr₂_lt : r₂.natDegree < q.natDegree := by
          rcases hr₂ with rfl | h
          · simpa using hd_pos
          · exact h
        have hsub_lt : (r₂ - r₁).natDegree < q.natDegree :=
          (natDegree_sub_le r₂ r₁).trans_lt (max_lt hr₂_lt hr₁_lt)
        rw [heq] at hmul_deg
        omega
    subst hs
    exact ⟨rfl, add_left_cancel (h₁.symm.trans h₂)⟩

/-- The unique left quotient `s` in right Euclidean division `p = s * q + r` of `p` by an Ore
polynomial `q` with unit leading coefficient `hq : IsUnit q.leadingCoeff`. -/
def divByUnit (p : OreExtension σ δ) {q : OreExtension σ δ} (hq : IsUnit q.leadingCoeff) :
    OreExtension σ δ :=
  (exists_div_mod_of_isUnit_leadingCoeff hq p).choose

/-- The unique remainder `r` in right Euclidean division `p = s * q + r` of `p` by an Ore
polynomial `q` with unit leading coefficient `hq : IsUnit q.leadingCoeff`. -/
def modByUnit (p : OreExtension σ δ) {q : OreExtension σ δ} (hq : IsUnit q.leadingCoeff) :
    OreExtension σ δ :=
  (exists_div_mod_of_isUnit_leadingCoeff hq p).choose_spec.choose

/-- Right Euclidean division identity `divByUnit p hq * q + modByUnit p hq = p`. -/
@[simp, grind =]
theorem divByUnit_mul_add_modByUnit (p : OreExtension σ δ) {q : OreExtension σ δ}
    (hq : IsUnit q.leadingCoeff) :
    divByUnit p hq * q + modByUnit p hq = p :=
  (exists_div_mod_of_isUnit_leadingCoeff hq p).choose_spec.choose_spec.1.symm

/-- The remainder `modByUnit p hq` is either `0` or has natural degree strictly smaller than
`q.natDegree`. -/
theorem modByUnit_eq_zero_or_natDegree_lt (p : OreExtension σ δ) {q : OreExtension σ δ}
    (hq : IsUnit q.leadingCoeff) :
    modByUnit p hq = 0 ∨ (modByUnit p hq).natDegree < q.natDegree :=
  (exists_div_mod_of_isUnit_leadingCoeff hq p).choose_spec.choose_spec.2

/-- Characterization of `divByUnit p hq` and `modByUnit p hq` by the Euclidean division equation
and degree bound. -/
theorem eq_divByUnit_and_modByUnit_of_eq {p q s r : OreExtension σ δ}
    (hq : IsUnit q.leadingCoeff) (hp : p = s * q + r)
    (hr : r = 0 ∨ r.natDegree < q.natDegree) :
    s = divByUnit p hq ∧ r = modByUnit p hq :=
  div_mod_unique_of_isUnit_leadingCoeff hq hp hr
    (divByUnit_mul_add_modByUnit p hq).symm (modByUnit_eq_zero_or_natDegree_lt p hq)

/-- Combined existence and uniqueness of the quotient-remainder pair `(s, r)` in right Euclidean
division by an Ore polynomial `q` with unit leading coefficient. -/
theorem existsUnique_div_mod_of_isUnit_leadingCoeff {q : OreExtension σ δ}
    (hq : IsUnit q.leadingCoeff) (p : OreExtension σ δ) :
    ∃! sr : OreExtension σ δ × OreExtension σ δ,
      p = sr.1 * q + sr.2 ∧ (sr.2 = 0 ∨ sr.2.natDegree < q.natDegree) := by
  refine ⟨(divByUnit p hq, modByUnit p hq),
    ⟨(divByUnit_mul_add_modByUnit p hq).symm, modByUnit_eq_zero_or_natDegree_lt p hq⟩, ?_⟩
  rintro ⟨s, r⟩ ⟨hsr, hr⟩
  obtain ⟨rfl, rfl⟩ := eq_divByUnit_and_modByUnit_of_eq hq hsr hr
  rfl

/-- The right-division remainder `modByUnit p hq` vanishes if and only if `p` is a left multiple
`s * q` of `q`. -/
theorem modByUnit_eq_zero_iff_exists_mul (p : OreExtension σ δ) {q : OreExtension σ δ}
    (hq : IsUnit q.leadingCoeff) :
    modByUnit p hq = 0 ↔ ∃ s : OreExtension σ δ, p = s * q := by
  refine ⟨fun hr ↦ ⟨divByUnit p hq, ?_⟩, ?_⟩
  · have h := (divByUnit_mul_add_modByUnit p hq).symm
    rwa [hr, add_zero] at h
  · rintro ⟨s, hp⟩
    exact (eq_divByUnit_and_modByUnit_of_eq hq (by rw [hp, add_zero]) (Or.inl rfl)).2.symm

/-- The right-division remainder `modByUnit p hq` vanishes if and only if `p` lies in the principal
left ideal `Ideal.span {q}`. -/
@[simp, grind =]
theorem modByUnit_eq_zero_iff (p : OreExtension σ δ) {q : OreExtension σ δ}
    (hq : IsUnit q.leadingCoeff) :
    modByUnit p hq = 0 ↔ p ∈ Ideal.span ({q} : Set (OreExtension σ δ)) := by
  rw [modByUnit_eq_zero_iff_exists_mul, Ideal.mem_span_singleton']
  exact ⟨fun ⟨s, hs⟩ ↦ ⟨s, hs.symm⟩, fun ⟨s, hs⟩ ↦ ⟨s, hs.symm⟩⟩

end RightDivision

/-! ### 2. Lam–Leroy skew powers, left-linear evaluation, remainder, and factor theorem -/

section SkewEval

variable {k R : Type*} [CommSemiring k] [Ring R] [Algebra k R]

/-- The sequence of Lam–Leroy `(σ, δ)`-powers `N_n(a)` of `a : R`, defined recursively by
`normPower σ δ a 0 = 1` and
`normPower σ δ a (n + 1) = σ (normPower σ δ a n) * a + δ (normPower σ δ a n)`. -/
def normPower (σ : R →ₐ[k] R) (δ : SigmaDerivation σ) (a : R) : ℕ → R
  | 0 => 1
  | n + 1 => σ (normPower σ δ a n) * a + δ (normPower σ δ a n)

/-- Defining recursion for `normPower`. -/
theorem normPower_def (σ : R →ₐ[k] R) (δ : SigmaDerivation σ) (a : R) :
    normPower σ δ a 0 = 1 ∧
      ∀ n, normPower σ δ a (n + 1) = σ (normPower σ δ a n) * a + δ (normPower σ δ a n) :=
  ⟨rfl, fun _ ↦ rfl⟩

/-- The zeroth Lam–Leroy `(σ, δ)`-power `normPower σ δ a 0` is `1`. -/
@[simp, grind =]
theorem normPower_zero (σ : R →ₐ[k] R) (δ : SigmaDerivation σ) (a : R) :
    normPower σ δ a 0 = 1 :=
  rfl

/-- Successor recursion step for Lam–Leroy `(σ, δ)`-powers:
`normPower σ δ a (n + 1) = σ (normPower σ δ a n) * a + δ (normPower σ δ a n)`. -/
@[simp, grind =]
theorem normPower_succ (σ : R →ₐ[k] R) (δ : SigmaDerivation σ) (a : R) (n : ℕ) :
    normPower σ δ a (n + 1) = σ (normPower σ δ a n) * a + δ (normPower σ δ a n) :=
  rfl

/-- The first Lam–Leroy `(σ, δ)`-power `normPower σ δ a 1` equals `a`. -/
theorem normPower_one (σ : R →ₐ[k] R) (δ : SigmaDerivation σ) (a : R) :
    normPower σ δ a 1 = a := by
  simp

/-- When `σ = AlgHom.id k R` and `δ = 0`, the `n`-th Lam–Leroy skew power `normPower` coincides
with the ordinary power `a ^ n`. -/
@[simp, grind =]
theorem normPower_id_zero (a : R) (n : ℕ) :
    normPower (AlgHom.id k R) 0 a n = a ^ n := by
  induction n with
  | zero => simp
  | succ n ih => simp [ih, pow_succ]

section FixedTwist

variable {σ : R →ₐ[k] R} {δ : SigmaDerivation σ}

/-- Left `R`-linear Lam–Leroy skew evaluation map `OreExtension σ δ →ₗ[R] R` at `a : R`, sending
`∑ C(p_n) X^n` to `∑ p_n * normPower σ δ a n`. -/
def skewEval (a : R) : OreExtension σ δ →ₗ[R] R :=
  (Finsupp.lsum ℕ fun n ↦ LinearMap.mulRight R (normPower σ δ a n)).comp
    leftCoeffLinearEquiv.toLinearMap

/-- Explicit finite-support sum formula for `skewEval a p`. -/
theorem skewEval_def (a : R) (p : OreExtension σ δ) :
    skewEval a p = ∑ n ∈ p.toFinsupp.support, coeff p n * normPower σ δ a n := by
  simp [skewEval, Finsupp.sum, coeff_def]

/-- Lam–Leroy skew evaluation of `monomial n r` at `a` equals `r * normPower σ δ a n`. -/
@[simp, grind =]
theorem skewEval_monomial (a : R) (n : ℕ) (r : R) :
    skewEval (σ := σ) (δ := δ) a (monomial n r) = r * normPower σ δ a n := by
  simp [skewEval]

/-- Lam–Leroy skew evaluation of a constant Ore polynomial `C r` returns `r`. -/
@[simp, grind =]
theorem skewEval_C (a r : R) :
    skewEval (σ := σ) (δ := δ) a (C r) = r := by
  rw [← monomial_zero_left, skewEval_monomial, normPower_zero, mul_one]

/-- Lam–Leroy skew evaluation of `1` returns `1`. -/
@[simp, grind =]
theorem skewEval_one (a : R) :
    skewEval (σ := σ) (δ := δ) a 1 = 1 := by
  rw [← C_one, skewEval_C]

/-- Lam–Leroy skew evaluation of `X ^ n` at `a` returns `normPower σ δ a n`. -/
@[simp, grind =]
theorem skewEval_X_pow (a : R) (n : ℕ) :
    skewEval (σ := σ) (δ := δ) a (X ^ n) = normPower σ δ a n := by
  rw [X_pow_eq_monomial, skewEval_monomial, one_mul]

/-- Lam–Leroy skew evaluation of `X` at `a` returns `a`. -/
@[simp, grind =]
theorem skewEval_X (a : R) :
    skewEval (σ := σ) (δ := δ) a X = a := by
  simpa using skewEval_X_pow (σ := σ) (δ := δ) a 1

/-- Left `R`-linearity of `skewEval a` written using constant multiplication `C r * p`. -/
@[simp, grind =]
theorem skewEval_C_mul (a r : R) (p : OreExtension σ δ) :
    skewEval a (C r * p) = r * skewEval a p := by
  rw [← smul_eq_C_mul, map_smul, smul_eq_mul]

private theorem exists_X_pow_eq_mul_X_sub_C_add (a : R) (n : ℕ) :
    ∃ s : OreExtension σ δ, X ^ n = s * (X - C a) + C (normPower σ δ a n) := by
  induction n with
  | zero =>
    exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨s, hs⟩ := ih
    refine ⟨X * s + C (σ (normPower σ δ a n)), ?_⟩
    calc
      X ^ (n + 1) = X * X ^ n := pow_succ' X n
      _ = X * (s * (X - C a) + C (normPower σ δ a n)) := by rw [hs]
      _ = X * s * (X - C a) + X * C (normPower σ δ a n) := by rw [mul_add, mul_assoc]
      _ = X * s * (X - C a) + (C (σ (normPower σ δ a n)) * X + C (δ (normPower σ δ a n))) := by
        rw [X_mul_C]
      _ = (X * s + C (σ (normPower σ δ a n))) * (X - C a) +
          C (σ (normPower σ δ a n) * a + δ (normPower σ δ a n)) := by
        rw [add_mul, mul_sub (C (σ (normPower σ δ a n))), ← C_mul, map_add]
        abel
      _ = (X * s + C (σ (normPower σ δ a n))) * (X - C a) + C (normPower σ δ a (n + 1)) := rfl

private theorem exists_mul_X_sub_C_add_C_skewEval (a : R) (p : OreExtension σ δ) :
    ∃ s : OreExtension σ δ, p = s * (X - C a) + C (skewEval a p) := by
  induction p using induction_on with
  | zero =>
    exact ⟨0, by simp⟩
  | add n r p hn hr ih =>
    obtain ⟨sp, hsp⟩ := ih
    obtain ⟨sn, hsn⟩ := exists_X_pow_eq_mul_X_sub_C_add (σ := σ) (δ := δ) a n
    refine ⟨C r * sn + sp, ?_⟩
    calc
      monomial n r + p = C r * X ^ n + p := by rw [C_mul_X_pow_eq_monomial]
      _ = C r * (sn * (X - C a) + C (normPower σ δ a n)) + p := by rw [hsn]
      _ = C r * (sn * (X - C a) + C (normPower σ δ a n)) + (sp * (X - C a) + C (skewEval a p)) :=
        congrArg (C r * (sn * (X - C a) + C (normPower σ δ a n)) + ·) hsp
      _ = (C r * sn + sp) * (X - C a) + C (r * normPower σ δ a n + skewEval a p) := by
        rw [mul_add, ← mul_assoc, ← C_mul, add_mul, map_add]
        abel
      _ = (C r * sn + sp) * (X - C a) + C (skewEval a (monomial n r + p)) := by
        rw [map_add (skewEval a), skewEval_monomial]

/-- **Lam–Leroy Skew Remainder Formula**: for every `a : R` and `p : OreExtension σ δ`, there
exists a unique quotient `s : OreExtension σ δ` such that `p = s * (X - C a) + C (skewEval a p)`. -/
theorem existsUnique_mul_X_sub_C_add_C_skewEval (a : R) (p : OreExtension σ δ) :
    ∃! s : OreExtension σ δ, p = s * (X - C a) + C (skewEval a p) := by
  obtain ⟨s, hs⟩ := exists_mul_X_sub_C_add_C_skewEval a p
  refine ⟨s, hs, fun s' hs' ↦ ?_⟩
  rcases subsingleton_or_nontrivial R with hsub | hnontriv
  · have : Subsingleton (OreExtension σ δ) := toFinsupp_injective.subsingleton
    exact Subsingleton.elim _ _
  · have hdeg : (C (σ := σ) (δ := δ) (skewEval a p)).natDegree <
        (X (σ := σ) (δ := δ) - C a).natDegree := by
      simp
    exact (div_mod_unique_of_isUnit_leadingCoeff (monic_X_sub_C a).isUnit_leadingCoeff
      hs' (Or.inr hdeg) hs (Or.inr hdeg)).1

/-- The unique quotient `s` in `p = s * (X - C a) + C (skewEval a p)`. -/
def divByXSubC (a : R) (p : OreExtension σ δ) : OreExtension σ δ :=
  (existsUnique_mul_X_sub_C_add_C_skewEval a p).choose

/-- Explicit remainder identity `divByXSubC a p * (X - C a) + C (skewEval a p) = p`. -/
@[simp, grind =]
theorem divByXSubC_mul_X_sub_C_add (a : R) (p : OreExtension σ δ) :
    divByXSubC a p * (X - C a) + C (skewEval a p) = p :=
  (existsUnique_mul_X_sub_C_add_C_skewEval a p).choose_spec.1.symm

/-- Uniqueness of `divByXSubC a p` for any decomposition `p = s * (X - C a) + C (skewEval a p)`. -/
theorem eq_divByXSubC_of_eq {a : R} {p s : OreExtension σ δ}
    (h : p = s * (X - C a) + C (skewEval a p)) :
    s = divByXSubC a p :=
  (existsUnique_mul_X_sub_C_add_C_skewEval a p).choose_spec.2 s h

/-- Action of left multiplication by `X` under Lam–Leroy skew evaluation:
`skewEval a (X * p) = σ (skewEval a p) * a + δ (skewEval a p)`. -/
@[simp, grind =]
theorem skewEval_X_mul (a : R) (p : OreExtension σ δ) :
    skewEval a (X * p) = σ (skewEval a p) * a + δ (skewEval a p) := by
  induction p using induction_on with
  | zero => simp
  | add n r p hn hr ih =>
    rw [mul_add, map_add, map_add, ih, X_mul_monomial, map_add,
      skewEval_monomial, skewEval_monomial, skewEval_monomial,
      normPower_succ, map_add σ, map_mul σ, map_add δ, δ.leibniz]
    simp only [add_mul, mul_add, mul_assoc]
    abel

/-- **Lam–Leroy Skew Factor Theorem** (multiplicative form): `skewEval a p = 0` if and only if
`p = s * (X - C a)` for some `s : OreExtension σ δ`. -/
theorem skewEval_eq_zero_iff_exists_mul_X_sub_C (a : R) (p : OreExtension σ δ) :
    skewEval a p = 0 ↔ ∃ s : OreExtension σ δ, p = s * (X - C a) := by
  refine ⟨fun h0 ↦ ⟨divByXSubC a p, ?_⟩, ?_⟩
  · have h := (divByXSubC_mul_X_sub_C_add a p).symm
    rwa [h0, map_zero, add_zero] at h
  · rintro ⟨s, hs⟩
    rcases subsingleton_or_nontrivial R with hsub | hnontriv
    · exact Subsingleton.elim _ _
    · have h1 : p = s * (X - C a) + 0 := by rw [hs, add_zero]
      have h2 : p = divByXSubC a p * (X - C a) + C (skewEval a p) :=
        (divByXSubC_mul_X_sub_C_add a p).symm
      have hdeg : (C (σ := σ) (δ := δ) (skewEval a p)).natDegree <
          (X (σ := σ) (δ := δ) - C a).natDegree := by
        simp
      have hrem := (div_mod_unique_of_isUnit_leadingCoeff (monic_X_sub_C a).isUnit_leadingCoeff
        h1 (Or.inl rfl) h2 (Or.inr hdeg)).2
      exact C_injective (by rw [← hrem, map_zero])

/-- **Lam–Leroy Skew Factor Theorem** (ideal form): `skewEval a p = 0` if and only if `p` belongs
to the principal left ideal `Ideal.span {X - C a}`. -/
@[simp, grind =]
theorem skewEval_eq_zero_iff_mem_span (a : R) (p : OreExtension σ δ) :
    skewEval a p = 0 ↔ p ∈ Ideal.span ({X - C a} : Set (OreExtension σ δ)) := by
  rw [skewEval_eq_zero_iff_exists_mul_X_sub_C, Ideal.mem_span_singleton']
  exact ⟨fun ⟨s, hs⟩ ↦ ⟨s, hs.symm⟩, fun ⟨s, hs⟩ ↦ ⟨s, hs.symm⟩⟩

end FixedTwist

/-- For the untwisted Ore extension `OreExtension (AlgHom.id k R) 0`, `skewEval a p` evaluates the
left-coefficient polynomial `∑ p_n a^n`. -/
theorem skewEval_id_zero_apply (a : R) (p : OreExtension (AlgHom.id k R) 0) :
    skewEval a p = ∑ n ∈ p.toFinsupp.support, coeff p n * a ^ n := by
  rw [skewEval_def]
  exact Finset.sum_congr rfl fun n _ ↦ by rw [normPower_id_zero]

end SkewEval

/-! ### 3. Left vs. right principal ideal domains over division rings -/

section DivisionRingPID

variable {k D : Type*} [CommSemiring k] [DivisionRing D] [Algebra k D]
  {σ : D →ₐ[k] D} {δ : SigmaDerivation σ}

/-- Over any division ring `D`, `OreExtension σ δ` is a domain without any extra hypothesis on `σ`
(since every ring endomorphism of `D` is automatically injective). -/
instance instIsDomainOfDivisionRing : IsDomain (OreExtension σ δ) :=
  isDomain σ.toRingHom.injective

/-- Over a division ring `D`, every nonzero left ideal `I` of `OreExtension σ δ` is generated by a
monic Ore polynomial. -/
theorem exists_monic_span_singleton_of_ne_bot {I : Ideal (OreExtension σ δ)} (hI : I ≠ ⊥) :
    ∃ q : OreExtension σ δ, q.Monic ∧ I = Ideal.span {q} := by
  classical
  obtain ⟨p₀, hp₀I, hp₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  let P : ℕ → Prop := fun d ↦ ∃ q₀ : OreExtension σ δ, q₀ ∈ I ∧ q₀ ≠ 0 ∧ q₀.natDegree = d
  have hP : ∃ d, P d := ⟨p₀.natDegree, p₀, hp₀I, hp₀_ne, rfl⟩
  let d := Nat.find hP
  obtain ⟨q₀, hq₀I, hq₀_ne, hq₀_deg⟩ : P d := Nat.find_spec hP
  have hmin : ∀ r : OreExtension σ δ, r ∈ I → r ≠ 0 → d ≤ r.natDegree :=
    fun r hrI hr_ne ↦ Nat.find_min' hP ⟨r, hrI, hr_ne, rfl⟩
  have hlc_ne : q₀.leadingCoeff ≠ 0 := leadingCoeff_eq_zero.not.mpr hq₀_ne
  let q : OreExtension σ δ := C q₀.leadingCoeff⁻¹ * q₀
  have hqI : q ∈ I := I.mul_mem_left (C q₀.leadingCoeff⁻¹) hq₀I
  have hC_ne : C (σ := σ) (δ := δ) q₀.leadingCoeff⁻¹ ≠ 0 := by
    intro h0
    exact inv_ne_zero hlc_ne (by simpa using congrArg (fun x ↦ coeff x 0) h0)
  have hq_deg : q.natDegree = d := by
    rw [natDegree_mul σ.toRingHom.injective hC_ne hq₀_ne, natDegree_C, zero_add, hq₀_deg]
  have hq_monic : q.Monic := by
    rw [monic_iff, leadingCoeff_mul σ.toRingHom.injective, leadingCoeff_C,
      natDegree_C, Function.iterate_zero_apply, inv_mul_cancel₀ hlc_ne]
  refine ⟨q, hq_monic, le_antisymm (fun p hpI ↦ ?_) ((Ideal.span_singleton_le_iff_mem I).mpr hqI)⟩
  have hr_eq : modByUnit p hq_monic.isUnit_leadingCoeff =
      p - divByUnit p hq_monic.isUnit_leadingCoeff * q := by
    rw [eq_sub_iff_add_eq', divByUnit_mul_add_modByUnit]
  have hrI : modByUnit p hq_monic.isUnit_leadingCoeff ∈ I := by
    rw [hr_eq]
    exact I.sub_mem hpI (I.mul_mem_left _ hqI)
  have hr0 : modByUnit p hq_monic.isUnit_leadingCoeff = 0 := by
    by_contra hr_ne
    have hr_lt := (modByUnit_eq_zero_or_natDegree_lt p hq_monic.isUnit_leadingCoeff).resolve_left
      hr_ne
    have hle := hmin (modByUnit p hq_monic.isUnit_leadingCoeff) hrI hr_ne
    omega
  exact (modByUnit_eq_zero_iff p hq_monic.isUnit_leadingCoeff).mp hr0

/-- Over any division ring `D`, every Ore extension `OreExtension σ δ` is unconditionally a left
principal ideal ring. -/
instance instIsPrincipalIdealRing : IsPrincipalIdealRing (OreExtension σ δ) where
  principal I := by
    by_cases hI : I = ⊥
    · subst hI
      exact bot_isPrincipal
    · obtain ⟨q, _, hIq⟩ := exists_monic_span_singleton_of_ne_bot hI
      exact ⟨⟨q, hIq⟩⟩

private theorem add_X_mul_C_X_mul_ne_zero_and_natDegree {c : D}
    (hc : c ∉ Set.range σ) {u v : OreExtension σ δ} (huv : u ≠ 0 ∨ v ≠ 0) :
    X * u + C c * (X * v) ≠ 0 ∧
      (X * u + C c * (X * v)).natDegree = max u.natDegree v.natDegree + 1 := by
  let N : ℕ := max u.natDegree v.natDegree
  have hu_le : u.natDegree ≤ N := le_max_left _ _
  have hv_le : v.natDegree ≤ N := le_max_right _ _
  have hle : (X * u + C c * (X * v)).natDegree ≤ N + 1 := by
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact (natDegree_X_mul_le u).trans (Nat.add_le_add_right hu_le 1)
    · calc
        (C c * (X * v)).natDegree ≤ (C (σ := σ) (δ := δ) c).natDegree + (X * v).natDegree :=
          natDegree_mul_le _ _
        _ = (X * v).natDegree := by simp
        _ ≤ v.natDegree + 1 := natDegree_X_mul_le v
        _ ≤ N + 1 := Nat.add_le_add_right hv_le 1
  have hXu : coeff (X * u) (N + 1) = σ (coeff u N) := by
    rw [coeff_X_mul_succ, coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le hu_le),
      map_zero, add_zero]
  have hXv : coeff (C c * (X * v)) (N + 1) = c * σ (coeff v N) := by
    rw [coeff_C_mul, coeff_X_mul_succ, coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le hv_le),
      map_zero, add_zero]
  have hN_nz : coeff u N ≠ 0 ∨ coeff v N ≠ 0 := by
    rcases le_total u.natDegree v.natDegree with huv_le | hvu_le
    · have hN : N = v.natDegree := max_eq_right huv_le
      rcases eq_or_ne v 0 with rfl | hv_ne
      · have hu_ne : u ≠ 0 := huv.resolve_right (not_not.mpr rfl)
        have hu0 : u.natDegree = 0 := Nat.eq_zero_of_le_zero (by simpa using huv_le)
        left
        rw [hN, natDegree_zero, ← hu0, ← leadingCoeff_def]
        exact leadingCoeff_eq_zero.not.mpr hu_ne
      · right
        rw [hN, ← leadingCoeff_def]
        exact leadingCoeff_eq_zero.not.mpr hv_ne
    · have hN : N = u.natDegree := max_eq_left hvu_le
      rcases eq_or_ne u 0 with rfl | hu_ne
      · have hv_ne : v ≠ 0 := huv.resolve_left (not_not.mpr rfl)
        have hv0 : v.natDegree = 0 := Nat.eq_zero_of_le_zero (by simpa using hvu_le)
        right
        rw [hN, natDegree_zero, ← hv0, ← leadingCoeff_def]
        exact leadingCoeff_eq_zero.not.mpr hv_ne
      · left
        rw [hN, ← leadingCoeff_def]
        exact leadingCoeff_eq_zero.not.mpr hu_ne
  have htop_ne : coeff (X * u + C c * (X * v)) (N + 1) ≠ 0 := by
    rw [coeff_add, hXu, hXv]
    intro hsum
    by_cases hvN : coeff v N = 0
    · have huN : coeff u N ≠ 0 := hN_nz.resolve_right (not_not.mpr hvN)
      rw [hvN, map_zero, mul_zero, add_zero] at hsum
      exact huN (σ.toRingHom.injective (hsum.trans (map_zero σ).symm))
    · have hσv : σ (coeff v N) ≠ 0 := fun h0 ↦
        hvN (σ.toRingHom.injective (h0.trans (map_zero σ).symm))
      have hc_eq : c = σ (-coeff u N * (coeff v N)⁻¹) := by
        have h1 : c * σ (coeff v N) = -σ (coeff u N) := eq_neg_of_add_eq_zero_right hsum
        calc
          c = c * (σ (coeff v N) * (σ (coeff v N))⁻¹) := by rw [mul_inv_cancel₀ hσv, mul_one]
          _ = -σ (coeff u N) * (σ (coeff v N))⁻¹ := by rw [← mul_assoc, h1]
          _ = σ (-coeff u N) * σ ((coeff v N)⁻¹) := by rw [map_neg, map_inv₀]
          _ = σ (-coeff u N * (coeff v N)⁻¹) := (map_mul σ _ _).symm
      exact hc ⟨-coeff u N * (coeff v N)⁻¹, hc_eq.symm⟩
  refine ⟨fun h0 ↦ htop_ne (by rw [h0, coeff_zero]), ?_⟩
  exact hle.antisymm (le_natDegree_of_ne_zero htop_ne)

/-- Over a division ring `D`, the opposite ring `(OreExtension σ δ)ᵐᵒᵖ` is a left principal ideal
ring (equivalently, every right ideal of `OreExtension σ δ` is principal) if and only if the twist
endomorphism `σ : D →ₐ[k] D` is surjective. -/
theorem isPrincipalIdealRing_mulOpposite_iff :
    IsPrincipalIdealRing (OreExtension σ δ)ᵐᵒᵖ ↔ Function.Surjective σ := by
  refine ⟨fun hpir ↦ ?_, fun hsurj ↦ ?_⟩
  · by_contra hnsurj
    have ⟨c, hc⟩ : ∃ c : D, c ∉ Set.range σ := by
      by_contra hall
      push Not at hall
      exact hnsurj fun y ↦ hall y
    have hc_ne : c ≠ 0 := fun h0 ↦ hc ⟨0, by rw [h0, map_zero]⟩
    let J : Ideal (OreExtension σ δ)ᵐᵒᵖ :=
      Ideal.span {MulOpposite.op X, MulOpposite.op (C c * X)}
    have hprin : J.IsPrincipal := IsPrincipalIdealRing.principal J
    obtain ⟨g, hgJ⟩ := hprin.principal
    let q : OreExtension σ δ := g.unop
    have hX_mem : MulOpposite.op (X : OreExtension σ δ) ∈ J :=
      Ideal.subset_span (Set.mem_insert _ _)
    have hcX_mem : MulOpposite.op (C c * X : OreExtension σ δ) ∈ J :=
      Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    rw [hgJ] at hX_mem hcX_mem
    obtain ⟨f_op, hf_eq⟩ := Ideal.mem_span_singleton'.mp hX_mem
    obtain ⟨w_op, hw_eq⟩ := Ideal.mem_span_singleton'.mp hcX_mem
    let f : OreExtension σ δ := f_op.unop
    let w : OreExtension σ δ := w_op.unop
    have hqf : q * f = X := by
      simpa only [MulOpposite.unop_mul, MulOpposite.unop_op, q, f] using
        congrArg MulOpposite.unop hf_eq
    have hqw : q * w = C c * X := by
      simpa only [MulOpposite.unop_mul, MulOpposite.unop_op, q, w] using
        congrArg MulOpposite.unop hw_eq
    have hX_ne : (X : OreExtension σ δ) ≠ 0 := monic_X.ne_zero
    have hq_ne : q ≠ 0 := fun h0 ↦ hX_ne (by rw [← hqf, h0, zero_mul])
    have hf_ne : f ≠ 0 := fun h0 ↦ hX_ne (by rw [← hqf, h0, mul_zero])
    have hq_mem : g ∈ J := by
      rw [hgJ]
      exact Ideal.mem_span_singleton_self g
    obtain ⟨u_op, v_op, huv_eq⟩ := Submodule.mem_span_pair.mp hq_mem
    have hq_decomp : q = X * u_op.unop + C c * (X * v_op.unop) := by
      simpa [q, smul_eq_mul, mul_assoc] using congrArg MulOpposite.unop huv_eq.symm
    have huv_nz : u_op.unop ≠ 0 ∨ v_op.unop ≠ 0 := by
      by_contra! hh
      rcases hh with ⟨hu0, hv0⟩
      rw [hu0, hv0, mul_zero, mul_zero, add_zero] at hq_decomp
      exact hq_ne hq_decomp
    have hq_deg_ge : 1 ≤ q.natDegree := by
      have ⟨_, hdeg⟩ := add_X_mul_C_X_mul_ne_zero_and_natDegree (δ := δ) hc huv_nz
      rw [← hq_decomp] at hdeg
      omega
    have hdeg_qf : q.natDegree + f.natDegree = 1 := by
      have h := natDegree_mul σ.toRingHom.injective hq_ne hf_ne
      rwa [hqf, natDegree_X, eq_comm] at h
    have hf_deg : f.natDegree = 0 := by omega
    have hfC : f = C (coeff f 0) := eq_C_coeff_zero_of_natDegree_eq_zero hf_deg
    have hf0_ne : coeff f 0 ≠ 0 := fun h0 ↦ hf_ne (by rw [hfC, h0, map_zero])
    have hq_in_XA : q = X * C (coeff f 0)⁻¹ := by
      calc
        q = q * 1 := (mul_one q).symm
        _ = q * (C (coeff f 0) * C (coeff f 0)⁻¹) := by
          rw [← C_mul, mul_inv_cancel₀ hf0_ne, C_one]
        _ = (q * f) * C (coeff f 0)⁻¹ := by rw [← mul_assoc, ← hfC]
        _ = X * C (coeff f 0)⁻¹ := by rw [hqf]
    have hrel : X * (C (coeff f 0)⁻¹ * w) + C c * (X * (-1)) = 0 := by
      calc
        X * (C (coeff f 0)⁻¹ * w) + C c * (X * (-1))
          = (X * C (coeff f 0)⁻¹) * w - C c * X := by
            rw [mul_assoc X, mul_neg, mul_one, mul_neg, ← sub_eq_add_neg]
        _ = q * w - C c * X := by rw [← hq_in_XA]
        _ = 0 := by rw [hqw, sub_self]
    have hneg1_ne : (-1 : OreExtension σ δ) ≠ 0 := neg_ne_zero.mpr one_ne_zero
    exact (add_X_mul_C_X_mul_ne_zero_and_natDegree (δ := δ) hc (Or.inr hneg1_ne)).1 hrel
  · have hbij : Function.Bijective σ := ⟨σ.toRingHom.injective, hsurj⟩
    exact IsPrincipalIdealRing.of_surjective
      (mulOppositeAlgEquivOfBijective hbij δ).symm.toRingEquiv
      (mulOppositeAlgEquivOfBijective hbij δ).symm.surjective

end DivisionRingPID

/-! ### 4. Explicit one-sided principal ideal domain witness over `FractionRing (Polynomial ℚ)` -/

section RatFuncWitness

private theorem poly_comp_X_sq_ne_zero {g : Polynomial ℚ} (hg : g ≠ 0) :
    g.comp (Polynomial.X ^ 2) ≠ 0 := by
  intro h0
  rcases Polynomial.comp_eq_zero_iff.mp h0 with hg0 | ⟨_, hX2⟩
  · exact hg hg0
  · have hdeg := congrArg Polynomial.natDegree hX2
    simp at hdeg

private noncomputable def polyCompXSqAlgHom : Polynomial ℚ →ₐ[ℚ] FractionRing (Polynomial ℚ) :=
  ((Algebra.ofId (Polynomial ℚ) (FractionRing (Polynomial ℚ))).restrictScalars ℚ).comp
    (Polynomial.aeval (Polynomial.X ^ 2 : Polynomial ℚ))

private theorem polyCompXSqAlgHom_apply (p : Polynomial ℚ) :
    polyCompXSqAlgHom p =
      algebraMap (Polynomial ℚ) (FractionRing (Polynomial ℚ)) (p.comp (Polynomial.X ^ 2)) := by
  simp [polyCompXSqAlgHom, ← Polynomial.comp_eq_aeval]

private theorem polyCompXSqAlgHom_injective : Function.Injective polyCompXSqAlgHom := by
  intro p q hpq
  rw [polyCompXSqAlgHom_apply, polyCompXSqAlgHom_apply] at hpq
  have hpq' := IsFractionRing.injective (Polynomial ℚ) (FractionRing (Polynomial ℚ)) hpq
  by_contra hne
  exact poly_comp_X_sq_ne_zero (sub_ne_zero.mpr hne) (by rw [Polynomial.sub_comp, hpq', sub_self])

/-- The `ℚ`-algebra endomorphism `f(T)/g(T) ↦ f(T^2)/g(T^2)` of the rational function field
`FractionRing (Polynomial ℚ)`. -/
@[no_expose]
def ratFuncSqTwist : FractionRing (Polynomial ℚ) →ₐ[ℚ] FractionRing (Polynomial ℚ) :=
  IsFractionRing.liftAlgHom (R := ℚ) (A := Polynomial ℚ) polyCompXSqAlgHom_injective

/-- Definitional characterization of `ratFuncSqTwist` on embedded polynomials. -/
@[simp, grind =]
theorem ratFuncSqTwist_algebraMap (p : Polynomial ℚ) :
    ratFuncSqTwist (algebraMap (Polynomial ℚ) (FractionRing (Polynomial ℚ)) p) =
      algebraMap (Polynomial ℚ) (FractionRing (Polynomial ℚ)) (p.comp (Polynomial.X ^ 2)) := by
  rw [ratFuncSqTwist, IsFractionRing.liftAlgHom_apply,
    IsFractionRing.lift_algebraMap (g := polyCompXSqAlgHom.toRingHom)]
  exact polyCompXSqAlgHom_apply p

/-- The `ℚ`-algebra endomorphism `ratFuncSqTwist` sending `T` to `T ^ 2` on
`FractionRing (Polynomial ℚ)` is not surjective (in particular, `T` has no preimage). -/
theorem not_surjective_ratFuncSqTwist : ¬ Function.Surjective ratFuncSqTwist := by
  intro hsurj
  obtain ⟨z, hz⟩ := hsurj (algebraMap (Polynomial ℚ) (FractionRing (Polynomial ℚ)) Polynomial.X)
  obtain ⟨f, g, hg_mem, rfl⟩ := IsFractionRing.div_surjective (Polynomial ℚ) z
  have hg_ne : g ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hg_mem
  rw [map_div₀, ratFuncSqTwist_algebraMap, ratFuncSqTwist_algebraMap] at hz
  have hgx2_ne : g.comp (Polynomial.X ^ 2) ≠ 0 := poly_comp_X_sq_ne_zero hg_ne
  have hgx2_map_ne :
      algebraMap (Polynomial ℚ) (FractionRing (Polynomial ℚ)) (g.comp (Polynomial.X ^ 2)) ≠ 0 :=
    (IsFractionRing.to_map_eq_zero_iff (R := Polynomial ℚ)
      (K := FractionRing (Polynomial ℚ))).not.mpr hgx2_ne
  rw [div_eq_iff hgx2_map_ne, ← map_mul] at hz
  have hpoly : f.comp (Polynomial.X ^ 2) = Polynomial.X * g.comp (Polynomial.X ^ 2) :=
    IsFractionRing.injective (Polynomial ℚ) (FractionRing (Polynomial ℚ)) hz
  have hdeg := congrArg Polynomial.natDegree hpoly
  rw [Polynomial.natDegree_comp, Polynomial.natDegree_mul Polynomial.X_ne_zero hgx2_ne,
    Polynomial.natDegree_comp] at hdeg
  simp only [Polynomial.natDegree_pow, Polynomial.natDegree_X, mul_one] at hdeg
  omega

/-- Over `FractionRing (Polynomial ℚ)` with `σ = ratFuncSqTwist` (`T ↦ T ^ 2`) and `δ = 0`, the
skew polynomial ring `OreExtension ratFuncSqTwist 0` is a domain and a left principal ideal ring
whose opposite ring `(OreExtension ratFuncSqTwist 0)ᵐᵒᵖ` is not a left principal ideal ring. -/
theorem isPrincipalIdealRing_and_not_mulOpposite_ratFuncSqTwist :
    IsDomain (OreExtension ratFuncSqTwist 0) ∧
      IsPrincipalIdealRing (OreExtension ratFuncSqTwist 0) ∧
      ¬ IsPrincipalIdealRing (OreExtension ratFuncSqTwist 0)ᵐᵒᵖ :=
  ⟨inferInstance, inferInstance,
    isPrincipalIdealRing_mulOpposite_iff.not.mpr not_surjective_ratFuncSqTwist⟩

end RatFuncWitness

/-- Over `ℤ`, `X - C 1` is monic in `OreExtension (AlgHom.id ℤ ℤ) 0` whereas `C 2 * X` is not
monic. -/
theorem exists_monic_and_not_monic_int :
    (X (σ := AlgHom.id ℤ ℤ) (δ := 0) - C (1 : ℤ)).Monic ∧
      ¬ (C (σ := AlgHom.id ℤ ℤ) (δ := 0) (2 : ℤ) * X).Monic := by
  refine ⟨monic_X_sub_C 1, fun h ↦ ?_⟩
  have hterm : (C (2 : ℤ) * X : OreExtension (AlgHom.id ℤ ℤ) 0) = monomial 1 (2 : ℤ) := by
    simpa using C_mul_X_pow_eq_monomial (σ := AlgHom.id ℤ ℤ) (δ := 0) (2 : ℤ) 1
  rw [hterm, monic_iff, leadingCoeff_monomial] at h
  omega

end TauCeti.OreExtension
